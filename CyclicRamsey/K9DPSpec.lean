module

public import CyclicRamsey.ThreeCut

@[expose] public section

namespace CyclicRamsey

/-!
### Shared CNF specification for the `k = 9, ℓ = 4` exact-DP (variant 2c) certificate

Faithful Lean mirror of the Python encoder `sat/test_odd_p5_adaptive_153.py:run_mode(9, "2c")`
(using `encode_states` / `encode_pair_red` / `encode_exact_dp_ge`), including

* the exact `VarManager` allocation order (1-based DIMACS variable ids),
* the exact clause emission order (position `i` of `k9Cnf2c` ↔ DIMACS line `i + 1`),
* the intra-clause literal ordering (`tuple(sorted(set(lits)))` over signed DIMACS ints).

`k9Cnf2c` is an explicit concatenation of independently specified segments
(states / constants / per-arc red gates / per-arc DP Horn / forbid roots), so
membership proofs decompose clause-family-wise via `List.mem_append`.

Binding evidence: the Python generator's canonical DIMACS bytes have
`sha256 = 60a4066791a228d32dd3d01590dbc0a78267c4c3ec4f233bdcc29c824edc7cfe`
(2278 variables, 17601 clauses, 256325 bytes); the Lean generator emits
byte-identical output, machine-checked via
`Research/twocut_k9_round/odd_certificate/ExportK9.lean` (stdout sha256 matches).
-/

/-- Literal of the K9 2c CNF: `(dimacs variable id, polarity)`, 1-based ids;
`true` = positive literal. -/
abbrev K9Lit := ℕ × Bool

/-- Clause of the K9 2c CNF. -/
abbrev K9Clause := List K9Lit

/-- A literal is satisfied when the assignment matches its polarity. -/
def K9SatLit (a : ℕ → Bool) (l : K9Lit) : Prop := a l.1 = l.2

/-- A clause is satisfied when at least one of its literals is satisfied. -/
def K9SatClause (a : ℕ → Bool) (c : K9Clause) : Prop := ∃ l ∈ c, K9SatLit a l

/-- Satisfaction of a clause list (order and duplicates irrelevant semantically). -/
def K9SatAll (a : ℕ → Bool) (cs : List K9Clause) : Prop := ∀ c ∈ cs, K9SatClause a c

/-- Signed DIMACS integer of a literal, mirroring Python ordering. -/
def k9LitInt (l : K9Lit) : Int := if l.2 then (l.1 : Int) else -(l.1 : Int)

/-- `tuple(sorted(set(lits)))` over the signed-integer order, as in `VarManager.add_clause`. -/
def k9CanonClause (lits : List K9Lit) : K9Clause :=
  ((lits.map k9LitInt).dedup.mergeSort (fun x y => x ≤ y)).map fun z =>
    (z.natAbs, decide (0 < z))

/-! #### Static parameters of the `M = 9` instance -/

def k9M : ℕ := 9
def k9N : ℕ := 28

/-- The three rotation arcs as global-vertex sequences: `A++B`, `B++C`, `C++A`. -/
def k9ArcSeq : ℕ → List ℕ
  | 0 => List.range 9 ++ (List.range 9).map (· + 9)
  | 1 => (List.range 9).map (· + 9) ++ (List.range 10).map (· + 18)
  | _ => (List.range 10).map (· + 18) ++ List.range 9

/-- Length of each arc: `18, 19, 19`. -/
def k9ArcLen : ℕ → ℕ
  | 0 => 18
  | _ => 19

/-- Split position inside each arc (`len X`): `9, 9, 10`. -/
def k9ArcSplit : ℕ → ℕ
  | 0 => 9
  | 1 => 9
  | _ => 10

/-- Length of the middle block `Y` per rotation (`len B`, `len C`, `len A`): `9, 10, 9`. -/
def k9ArcYLen : ℕ → ℕ
  | 0 => 9
  | 1 => 10
  | _ => 9

/-- The vertex at arc-local position `p` of arc `idx` (meaningful for `p < k9ArcLen idx`). -/
def k9ArcVertex (idx p : ℕ) : ℕ := (k9ArcSeq idx).getD p 0

/-- Same-block test for arc-local positions `(i, j)` with split `sp`. -/
def k9SameBlock (sp i j : ℕ) : Bool :=
  decide ((i < sp ∧ j < sp) ∨ (sp ≤ i ∧ sp ≤ j))

/-! #### Red-pair truth tables (exactly `p5SameRed`/`p5NextRed` on raw state values) -/

/-- `is_red_pair("P5_clean", su, sv, same)`: same-block iff
`su = 2 ∨ sv = 2 ∨ p5Out[sv] ≤ p5Out[su]`; next-block iff `p5In[sv] ≤ p5Out[su]`. -/
def k9RedPair (su sv : ℕ) (same : Bool) : Bool :=
  if same then
    su == 2 || sv == 2 ||
      decide ([0, 1, 1, 2, 3].getD sv 99 ≤ [0, 1, 1, 2, 3].getD su 99)
  else
    decide ([0, 1, 2, 2, 3].getD sv 99 ≤ [0, 1, 1, 2, 3].getD su 99)

/-- Bridge to the mathlib-side red predicates: same-block case. -/
theorem k9RedPair_same_eq (su sv : Fin 5) :
    k9RedPair su.val sv.val true = p5SameRed su sv := by
  fin_cases su <;> fin_cases sv <;> rfl

/-- Bridge to the mathlib-side red predicates: next-block case. -/
theorem k9RedPair_next_eq (su sv : Fin 5) :
    k9RedPair su.val sv.val false = p5NextRed su sv := by
  fin_cases su <;> fin_cases sv <;> rfl

/-! #### Variable id schema -/

/-- State one-hot variable ids (allocated first, row-major): `5*v + s + 1`. -/
def k9StateVarId (v s : ℕ) : ℕ := 5 * v + s + 1

/-- Global true/false sentinel ids (allocated immediately after the 140 state vars). -/
def k9TTrueId : ℕ := 141
def k9TFalseId : ℕ := 142

/-- The red-gate keys encountered by the scan of arc `idx`, in scan order.
Keys are `(u, v, same)` with endpoints in arc-local orientation `u = seq[i]`,
`v = seq[j]`, `i < j`; duplicates within the arc are impossible. -/
def k9ArcRedKeysScan (idx : ℕ) : List (ℕ × ℕ × Bool) :=
  let m := k9ArcLen idx
  let sp := k9ArcSplit idx
  let seq := k9ArcSeq idx
  (List.range m).flatMap fun i =>
    ((List.range m).drop (i + 1)).map fun j =>
      (seq.getD i 0, seq.getD j 0, k9SameBlock sp i j)

/-- All distinct red-gate keys in first-encounter order across arcs 0, 1, 2
(dedup keeps the earliest occurrence). -/
def k9RedKeysAll : List (ℕ × ℕ × Bool) :=
  ((List.range 3).flatMap k9ArcRedKeysScan).foldl
    (fun acc k => if acc.contains k then acc else acc ++ [k]) []

/-- Position (0-based) of a red key in `k9RedKeysAll`, or `none` if never allocated. -/
def k9RedKeyPos (u v : ℕ) (same : Bool) : Option ℕ :=
  k9RedKeysAll.findIdx? (fun k => k == (u, v, same))

/-- Red-gate variable id of the ordered global pair key, or `none` if not allocated.
The `VarManager` allocates arc-0 keys contiguously from 143, arc-1-new keys from 822,
arc-2-new keys from 1573 (in first-encounter order within each arc's scan). -/
def k9RedVarIdOfKey (u v : ℕ) (same : Bool) : Option ℕ :=
  (k9RedKeyPos u v same).map fun pos =>
    if pos < 153 then 143 + pos
    else if pos < 288 then 822 + pos - 153
    else 1573 + pos - 288

/-- Inverse: the red key at scan position `pos`, if any. -/
def k9RedKeyAtPos (pos : ℕ) : Option (ℕ × ℕ × Bool) :=
  if h : pos < k9RedKeysAll.length then some (k9RedKeysAll[pos]) else none

/-- Per-arc false sentinel ids: 296, 957, 1663. -/
def k9ArcSentinelId : ℕ → ℕ
  | 0 => 296
  | 1 => 957
  | _ => 1663

/-- First DP variable id of each arc: 297, 958, 1664. -/
def k9DpBase : ℕ → ℕ
  | 0 => 297
  | 1 => 958
  | _ => 1664

/-- The DP keys of one arc in exact creation order: `d` ascending from `2` to `m`,
`i` ascending in `[0, m - d]`, `t` ascending in `[1, min(9, d/2)]` — exactly the
`encode_exact_dp_ge` loop nest. -/
def k9DpKeys (m : ℕ) : List (ℕ × ℕ × ℕ) :=
  ((List.range (m + 1)).drop 2).flatMap fun d =>
    (List.range (m - d + 1)).flatMap fun i =>
      let j := i + d - 1
      (List.range (min 9 (d / 2))).map fun tOff => (i, j, tOff + 1)

/-- Whether `(i, j, t)` is a created DP key in an arc of length `m`. -/
def k9DpKeyMem (m i j t : ℕ) : Prop :=
  (i, j, t) ∈ k9DpKeys m

/-- Position (0-based) of a DP key in `k9DpKeys m`, or `none` if absent. -/
def k9DpKeyPos (m i j t : ℕ) : Option ℕ :=
  (k9DpKeys m).findIdx? (fun k => k == (i, j, t))

/-- DP variable id: `k9DpBase arc + position` in the arc's key scan, or `none`. -/
def k9DpVarIdOfKey (arc i j t : ℕ) : Option ℕ :=
  match k9DpKeyPos (k9ArcLen arc) i j t with
  | some pos => some (k9DpBase arc + pos)
  | none => none

/-- Inverse: the DP key at scan position `pos` in an arc of length `m`. -/
def k9DpKeyAtPos (m pos : ℕ) : Option (ℕ × ℕ × ℕ) :=
  if h : pos < (k9DpKeys m).length then some ((k9DpKeys m)[pos]) else none

/-- Total number of DIMACS variables: 2278. -/
def k9NumVars : ℕ := 2278

/-! #### Segment 1: state one-hot clauses (`encode_states`) — positions `[0, 308)` -/

/-- The 11 clauses of one vertex: one ALO clause then the 10 AMO pairs in
`itertools.combinations` order, each canonicalized. -/
def k9StateVertexClauses (v : ℕ) : List K9Clause :=
  let alo := k9CanonClause ((List.range 5).map fun s => (k9StateVarId v s, true))
  let amo := (List.range 5).flatMap fun s1 =>
    ((List.range 5).drop (s1 + 1)).map fun s2 =>
      k9CanonClause [(k9StateVarId v s1, false), (k9StateVarId v s2, false)]
  alo :: amo

/-- All 308 state clauses. -/
def k9StateClauses : List K9Clause :=
  (List.range 28).flatMap k9StateVertexClauses

/-! #### Segment 2: constant clauses — positions `[308, 310)` -/

/-- `[+141], [-142]`. -/
def k9ConstClauses : List K9Clause :=
  [k9CanonClause [(k9TTrueId, true)], k9CanonClause [(k9TFalseId, false)]]

/-! #### Segment 3: red-gate clauses (`encode_pair_red`) -/

/-- The 25 clauses emitted for one ordered pair `(u, v)` with gate variable `z`:
for `(su, sv)` row-major, first all red combinations (carrying `+z`), then all
blue ones (carrying `-z`); each clause canonicalized. -/
def k9RedGateClauses (u v z : ℕ) (same : Bool) : List K9Clause :=
  let redCs := (List.range 5).flatMap fun su =>
    ((List.range 5).filter fun sv => k9RedPair su sv same).map fun sv =>
      k9CanonClause
        [(k9StateVarId u su, false), (k9StateVarId v sv, false), (z, true)]
  let blueCs := (List.range 5).flatMap fun su =>
    ((List.range 5).filter fun sv => !(k9RedPair su sv same)).map fun sv =>
      k9CanonClause
        [(k9StateVarId u su, false), (k9StateVarId v sv, false), (z, false)]
  redCs ++ blueCs

/-- All red-gate clauses of arc `idx`, in scan order: every arc-local pair emits
its 25 clauses, including re-emissions for keys shared across arcs. -/
def k9ArcRedClauses (idx : ℕ) : List K9Clause :=
  (k9ArcRedKeysScan idx).flatMap fun (u, v, same) =>
    k9RedGateClauses u v ((k9RedVarIdOfKey u v same).getD 0) same

/-! #### Segment 4: exact-DP Horn clauses (`encode_exact_dp_ge`) -/

/-- The clauses emitted for one DP key `(i, j, t)` in arc `idx`, in exact emission
order: mono1, mono2, step — each conditional on the sub-key existing in the scan
(existence in `k9DpKeys` is equivalent because keys are unique and creation order
is monotone in `d`). -/
def k9DpKeyClauses (idx i j t : ℕ) : List K9Clause :=
  let sp := k9ArcSplit idx
  let seq := k9ArcSeq idx
  let cur := (k9DpVarIdOfKey idx i j t).getD 0
  let mono1 :=
    match k9DpVarIdOfKey idx (i + 1) j t with
    | some sub => [k9CanonClause [(sub, false), (cur, true)]]
    | none => []
  let mono2 :=
    match k9DpVarIdOfKey idx i (j - 1) t with
    | some sub => [k9CanonClause [(sub, false), (cur, true)]]
    | none => []
  let u := seq.getD i 0
  let v := seq.getD j 0
  let same := k9SameBlock sp i j
  let rij := (k9RedVarIdOfKey u v same).getD 0
  let step :=
    if t == 1 then
      [k9CanonClause [(rij, false), (cur, true)]]
    else
      match k9DpVarIdOfKey idx (i + 1) (j - 1) (t - 1) with
      | some sub => [k9CanonClause [(rij, false), (sub, false), (cur, true)]]
      | none => []
  mono1 ++ mono2 ++ step

/-- All DP Horn clauses of arc `idx`: the sentinel unit first, then per key in
creation order. -/
def k9ArcDpClauses (idx : ℕ) : List K9Clause :=
  k9CanonClause [(k9ArcSentinelId idx, false)] ::
    (k9DpKeys (k9ArcLen idx)).flatMap fun (i, j, t) => k9DpKeyClauses idx i j t

/-! #### Segment 5: forbid root clauses — positions `[17431, 17601)` -/

/-- The left (prefix) DP literal for rotation `idx`, cut `k`, threshold `a`:
`none` ↔ false sentinel (combination skipped), `some 0` ↔ true sentinel
(literal omitted), `some id` ↔ the DP variable. -/
def k9ForbidLeftLit (idx k a : ℕ) : Option ℕ :=
  if a == 0 then some 0
  else
    match k9DpVarIdOfKey idx 0 (k9ArcSplit idx + k - 1) a with
    | some id => some id
    | none => none

/-- The right (suffix) DP literal for rotation `idx` (suffix in arc `nxt`),
cut `k`, threshold `b`. -/
def k9ForbidRightLit (idx k b : ℕ) : Option ℕ :=
  if b == 0 then some 0
  else
    let nxt := (idx + 1) % 3
    match k9DpVarIdOfKey nxt k (k9ArcLen nxt - 1) b with
    | some id => some id
    | none => none

/-- The forbid clause for `(idx, k, a)` with `a + b = 9`, or `none` when the
combination is skipped because a side is the false sentinel. -/
def k9ForbidClauseAt (idx k a : ℕ) : Option K9Clause :=
  let b := 9 - a
  match k9ForbidLeftLit idx k a, k9ForbidRightLit idx k b with
  | none, _ => none
  | _, none => none
  | some la, some lb =>
    let lits :=
      (if la == 0 then [] else [(la, false)]) ++
      (if lb == 0 then [] else [(lb, false)])
    some (k9CanonClause lits)

/-- All forbid clauses in emission order: `idx` ascending, `k` ascending,
`a` ascending — 170 clauses total. -/
def k9ForbidClauses : List K9Clause :=
  (List.range 3).flatMap fun idx =>
    let byLen := k9ArcYLen idx
    (List.range (byLen + 1)).flatMap fun k =>
      (List.range 10).filterMap fun a => k9ForbidClauseAt idx k a

/-! #### The complete CNF -/

/-- The complete generated CNF of variant 2c at `M = 9`: 17601 clauses in exact
DIMACS emission order; clause at position `p` ↔ DIMACS line `p + 1`.
Segment layout (0-based positions):
`states [0,308)`, constants `[308,310)`, arc0 red `[310,4135)`, arc0 dp `[4135,5549)`,
arc1 red `[5549,9824)`, arc1 dp `[9824,11490)`, arc2 red `[11490,15765)`,
arc2 dp `[15765,17431)`, forbid `[17431,17601)`. -/
def k9Cnf2c : List K9Clause :=
  k9StateClauses ++ k9ConstClauses ++
    k9ArcRedClauses 0 ++ k9ArcDpClauses 0 ++
    k9ArcRedClauses 1 ++ k9ArcDpClauses 1 ++
    k9ArcRedClauses 2 ++ k9ArcDpClauses 2 ++
    k9ForbidClauses

/-! #### Inverse key lookup for assignment construction -/

/-- Semantic keys of the 2278 DIMACS variables. -/
inductive K9Key where
  | st (v s : ℕ)
  | red (u v : ℕ) (same : Bool)
  | edp (arc i j t : ℕ)
  | auxTrue
  | auxFalse
  | auxFalseArc (arc : ℕ)
  deriving Repr, DecidableEq, BEq

/-- Forward lookup: the DIMACS id allocated to a semantic key, or `none` if the
key is out of range / never allocated. -/
def k9IdOfKey : K9Key → Option ℕ
  | .st v s => if v < 28 ∧ s < 5 then some (k9StateVarId v s) else none
  | .red u v same => k9RedVarIdOfKey u v same
  | .edp arc i j t => if arc < 3 then k9DpVarIdOfKey arc i j t else none
  | .auxTrue => some k9TTrueId
  | .auxFalse => some k9TFalseId
  | .auxFalseArc arc => if arc < 3 then some (k9ArcSentinelId arc) else none

/-- Inverse lookup: the semantic key of a DIMACS id (1-based), or `none` for
out-of-range ids. Mirrors the allocation layout:
`[1,140]` st row-major, `141/142` global sentinels, `[143,295]` red keys of arc 0
in scan order, `296`/`957`/`1663` arc sentinels, `[297,821]` arc-0 DP keys,
`[822,956]` arc-1-new red keys, `[958,1572]` arc-1 DP keys,
`[1573,1662]` arc-2-new red keys, `[1664,2278]` arc-2 DP keys. -/
def k9KeyOfId (id : ℕ) : Option K9Key :=
  if id == 0 || id > 2278 then none
  else if id ≤ 140 then some (.st ((id - 1) / 5) ((id - 1) % 5))
  else if id == 141 then some .auxTrue
  else if id == 142 then some .auxFalse
  else if id ≤ 295 then
    match k9RedKeyAtPos (id - 143) with
    | some (u, v, same) => some (.red u v same)
    | none => none
  else if id == 296 then some (.auxFalseArc 0)
  else if id ≤ 821 then
    match k9DpKeyAtPos 18 (id - 297) with
    | some (i, j, t) => some (.edp 0 i j t)
    | none => none
  else if id ≤ 956 then
    match k9RedKeyAtPos (id - 822 + 153) with
    | some (u, v, same) => some (.red u v same)
    | none => none
  else if id == 957 then some (.auxFalseArc 1)
  else if id ≤ 1572 then
    match k9DpKeyAtPos 19 (id - 958) with
    | some (i, j, t) => some (.edp 1 i j t)
    | none => none
  else if id ≤ 1662 then
    match k9RedKeyAtPos (id - 1573 + 288) with
    | some (u, v, same) => some (.red u v same)
    | none => none
  else if id == 1663 then some (.auxFalseArc 2)
  else
    match k9DpKeyAtPos 19 (id - 1664) with
    | some (i, j, t) => some (.edp 2 i j t)
    | none => none

end CyclicRamsey

end
