#!/usr/bin/env python3
"""Portable stdlib-only strict RUP replay of the fixed 194751-step M9 prefix.

This checks external data, not Lean proof terms and not a terminal UNSAT claim.
The two-mask propagation follows M9ReplayDirect.prop; retained normalized hints
are checked strictly for a unit or a final conflict, never an already true hint.
"""
import argparse
import hashlib
import io
import json
import lzma
from pathlib import Path
import struct
import sys
import time

HERE = Path(__file__).resolve().parent
CNF_SHA256 = '60a4066791a228d32dd3d01590dbc0a78267c4c3ec4f233bdcc29c824edc7cfe'
CNF_BYTES = 256325
XZ_SHA256 = '682a2bf65e58601c5ff53b6576c6ae20be775b5331ff9a584712c9960f7788ee'
XZ_BYTES = 17799244
RAW_SHA256 = '8e7fe80acb729cfe0841ea92e82525023375a28530833b9616d39fae1211c810'
RAW_BYTES = 58286319
RECORDS = 194751
HINTS = 10094523
NINITIAL = 17601
NVARS = 2278
LAST_GID = 212352
SLOT_LIMIT = 1 << 18
LAST_LITERALS = (10, 14, 15, 16, 25, 29, 31, 61, 70, 77, 101, 106, 107,
                 -1, -40, -112, -118, -176, -1920)


class Reject(Exception):
    def __init__(self, code, **details):
        self.code = code
        self.details = details
        super().__init__(code)


def require(condition, code, **details):
    if not condition:
        raise Reject(code, **details)


def file_seal(path, expected_bytes, expected_sha):
    require(path.stat().st_size == expected_bytes, 'file_size_mismatch', file=path.name)
    digest = hashlib.sha256()
    with path.open('rb') as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b''):
            digest.update(chunk)
    require(digest.hexdigest() == expected_sha, 'file_sha256_mismatch', file=path.name)


def masks(literals):
    positive = negative = 0
    for literal in literals:
        require(1 <= abs(literal) <= NVARS, 'literal_out_of_bounds')
        if literal > 0:
            positive |= 1 << literal
        else:
            negative |= 1 << -literal
    require(not positive & negative, 'tautological_clause')
    return positive, negative


def initial_clauses():
    """Preserve every CNF clause in input order, including repeated clauses."""
    path = HERE / 'm9.cnf'
    file_seal(path, CNF_BYTES, CNF_SHA256)
    database = [None] * SLOT_LIMIT
    header = False
    pending = []
    count = 0
    for row in path.read_text(encoding='ascii').splitlines():
        tokens = row.split()
        if not tokens or tokens[0] == 'c':
            continue
        if tokens[0] == 'p':
            require(not header and tokens == ['p', 'cnf', str(NVARS), str(NINITIAL)], 'bad_cnf_header')
            header = True
            continue
        require(header, 'cnf_clause_before_header')
        for token in tokens:
            literal = int(token)
            if literal:
                require(1 <= abs(literal) <= NVARS, 'cnf_literal_out_of_bounds')
                pending.append(literal)
            else:
                count += 1
                require(count <= NINITIAL and pending, 'bad_initial_clause_count_or_empty')
                database[count] = (*masks(pending), count)
                pending = []
    require(header and not pending and count == NINITIAL, 'cnf_incomplete_or_wrong_count')
    return database


class Reader:
    def __init__(self, stream):
        self.stream = stream
        self.offset = 0
        self.digest = hashlib.sha256()

    def take(self, size):
        data = self.stream.read(size)
        require(len(data) == size, 'unexpected_eof', offset=self.offset, expected=size)
        self.offset += size
        require(self.offset <= RAW_BYTES, 'stream_too_long')
        self.digest.update(data)
        return data


def replay(stream, database):
    reader = Reader(stream)
    require(struct.unpack('<4I', reader.take(16)) == (0x4C524154, 1, NINITIAL, NVARS), 'bad_steps_header')
    total_hints = 0
    overwritten = 0
    units = 0
    last_masks = None
    max_hint_count = max_width = 0
    for index in range(RECORDS):
        gid = NINITIAL + index + 1
        kind, slot, width = struct.unpack('<BII', reader.take(9))
        require(kind == 0 and 0 < slot < SLOT_LIMIT and 0 < width <= 90,
                'invalid_nonterminal_record', gid=gid)
        literals = struct.unpack(f'<{width}i', reader.take(4 * width))
        target_p, target_n = masks(literals)
        hint_count, = struct.unpack('<I', reader.take(4))
        require(0 < hint_count <= 4096, 'hint_count_out_of_bounds', gid=gid)
        hint_slots = struct.unpack(f'<{hint_count}I', reader.take(4 * hint_count))
        # Resolve EVERY hint against the old database, even the reused target
        # slot, before any target write. Owners are original ids or earlier gids.
        hints = []
        for hint_slot in hint_slots:
            require(0 < hint_slot < SLOT_LIMIT, 'hint_slot_out_of_bounds', gid=gid)
            clause = database[hint_slot]
            require(clause is not None and clause[2] < gid,
                    'hint_slot_not_old', gid=gid, hint_slot=hint_slot)
            hints.append(clause)
        false_positive, false_negative = target_p, target_n
        conflict = False
        for position, (positive, negative, _) in enumerate(hints):
            require(not ((positive & false_negative) or (negative & false_positive)),
                    'already_satisfied_hint', gid=gid, hint=position)
            rp = positive & ~false_positive
            rn = negative & ~false_negative
            if not (rp or rn):
                require(position == hint_count - 1, 'unused_hint_after_conflict', gid=gid)
                conflict = True
                break
            remaining = rp | rn
            require(not remaining & (remaining - 1), 'nonunit_hint', gid=gid, hint=position)
            if rp:
                false_negative |= rp
            else:
                false_positive |= rn
            units += 1
        require(conflict, 'no_rup_conflict', gid=gid)
        overwritten += database[slot] is not None
        database[slot] = (target_p, target_n, gid)
        total_hints += hint_count
        max_hint_count = max(max_hint_count, hint_count)
        max_width = max(max_width, width)
        last_masks = (target_p, target_n)
    require(stream.read(1) == b'', 'trailing_data_after_fixed_record_count')
    require(reader.offset == RAW_BYTES, 'wrong_uncompressed_length')
    require(reader.digest.hexdigest() == RAW_SHA256, 'uncompressed_sha256_mismatch')
    require(total_hints == HINTS, 'wrong_hint_total')
    require(NINITIAL + RECORDS == LAST_GID and last_masks == masks(LAST_LITERALS), 'wrong_last_clause')
    require(last_masks[0] or last_masks[1], 'last_clause_is_empty')
    return {'status': 'PASS', 'scope': 'external strict-RUP prefix replay; not terminal UNSAT',
            'cnf_sha256': CNF_SHA256, 'compressed_sha256': XZ_SHA256,
            'uncompressed_sha256': RAW_SHA256, 'uncompressed_bytes': reader.offset,
            'initial_clauses': NINITIAL, 'variables': NVARS, 'records': RECORDS,
            'hints': total_hints, 'unit_propagations': units, 'conflicts': RECORDS,
            'all_hints_from_old_slots': True, 'all_hints_consumed': True,
            'slot_overwrites': overwritten, 'max_clause_width': max_width,
            'max_hints_per_record': max_hint_count, 'last_gid': LAST_GID,
            'last_clause_canonical_literals': list(LAST_LITERALS),
            'last_clause_nonempty': True, 'prefix_eof': True, 'terminal': False}


def negative_test():
    """Mutate one actual hint; require semantic rejection before final hashes."""
    database = initial_clauses()
    file_seal(HERE / 'prefix.steps.xz', XZ_BYTES, XZ_SHA256)
    with lzma.open(HERE / 'prefix.steps.xz', 'rb') as stream:
        raw = bytearray(stream.read(RAW_BYTES + 1))
    require(len(raw) == RAW_BYTES and hashlib.sha256(raw).hexdigest() == RAW_SHA256,
            'negative_test_input_not_fixed_prefix')
    width, = struct.unpack_from('<I', raw, 21)
    count_offset = 25 + 4 * width
    count, = struct.unpack_from('<I', raw, count_offset)
    require(count > 0, 'negative_test_has_no_hint')
    offset = count_offset + 4
    original, = struct.unpack_from('<I', raw, offset)
    replacement = NINITIAL + 1  # Absent before the first target can be installed.
    struct.pack_into('<I', raw, offset, replacement)
    changed_sha = hashlib.sha256(raw).hexdigest()
    try:
        # The same parser and RUP checker run on the complete altered prefix.
        # No seal-bypass option is exposed by the normal verification command.
        replay(io.BytesIO(raw), database)
    except Reject as error:
        require(error.code == 'hint_slot_not_old' and error.details.get('gid') == NINITIAL + 1,
                'negative_test_wrong_rejection', observed_code=error.code)
        return {'status': 'PASS', 'test': 'one_actual_first_record_hint_changed',
                'mutation_uncompressed_byte_offset': offset, 'old_hint_slot': original,
                'new_hint_slot': replacement, 'mutated_sha256': changed_sha,
                'expected_rejection': error.code, 'rejection_details': error.details,
                'rejected_before_final_sha_check': True, 'files_modified': 0}
    raise Reject('negative_test_accepted_mutated_prefix')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--negative-test', action='store_true',
                        help='change one actual hint in memory and require semantic rejection')
    args = parser.parse_args()
    started = time.perf_counter()
    try:
        if args.negative_test:
            result = negative_test()
        else:
            database = initial_clauses()
            file_seal(HERE / 'prefix.steps.xz', XZ_BYTES, XZ_SHA256)
            with lzma.open(HERE / 'prefix.steps.xz', 'rb') as stream:
                result = replay(stream, database)
        result['seconds'] = time.perf_counter() - started
        print(json.dumps(result, indent=2, sort_keys=True))
        return 0
    except Reject as error:
        print(json.dumps({'status': 'REJECT', 'code': error.code, **error.details}), file=sys.stderr)
        return 1
    except (OSError, EOFError, lzma.LZMAError, UnicodeError, ValueError) as error:
        print(json.dumps({'status': 'REJECT', 'code': 'io_or_encoding_error',
                          'error_type': type(error).__name__}), file=sys.stderr)
        return 1


if __name__ == '__main__':
    raise SystemExit(main())
