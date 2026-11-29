# Replaying the certificate for `k = 9`, `l = 4`

The proposed exact cyclic Ramsey number for a nested matching of size 9 versus a monotone path on 4 vertices is 28. Lean has checked the reduction to an explicit CNF and a prefix of its refutation. The audited prefix contains **194,751 of 3,094,001 inference steps** (6.29%). It ends at the nonempty clause `c212352`. The remaining formal obligation is to derive the empty clause from the same CNF.

## From a graph to a Boolean formula

A counterexample to the upper bound would yield a labeling of 28 cyclically ordered vertices by five states. `k9_sat_of_no_redNM` constructs a satisfying assignment for the exact DP formula `k9Cnf2c` from such a labeling with no red nested matching. The canonical DIMACS file has **2,278 variables and 17,601 clauses**. Its SHA-256 is `60a4066791a228d32dd3d01590dbc0a78267c4c3ec4f233bdcc29c824edc7cfe`. [Graph-to-CNF proof](../../CyclicRamsey/K9DPSound.lean) · [Formula](m9.cnf)

The theorem `exact_nine_four_of_cnf_unsat` combines the reduction with the matching lower bound. It takes `∀ a, ¬ K9SatAll a k9Cnf2c` as an explicit premise. Discharging that premise would give `IsExactRamseyNumber 9 4 28` and, through `exact_nine_all_of_cnf_unsat`, the value `9 * (l - 1) + 1` for every `l ≥ 3`. [Conditional theorems](../../Research/M9Closure/Conditional.lean)

## What the prefix proves

| Audited quantity | Value |
| --- | ---: |
| Inference steps | 194,751 |
| Hint references | 10,094,523 |
| Compiled batches | 1,827 |
| Last derived clause ID | 212,352 |

The first 17,601 clause IDs belong to the input. Each subsequent step derives a clause by reverse unit propagation. Assuming the target clause is false, the checker uses earlier clauses to force variable values until it reaches a conflict. This proves that every assignment satisfying the input also satisfies the target. The Lean replay composes these implications across batches. [Lean propagation rule and soundness proof](../../Research/M9Replay/Direct.lean)

The audited boundary theorem has the following type (namespaces shortened).

```lean
last_sat_of_cnf {a : ℕ → Bool} (h : K9SatAll a k9Cnf2c) :
  k9SatBitClause a c212352
```

A fresh Lean process reported `propext`, `Classical.choice`, and `Quot.sound` for this theorem. The batch index gives half-open step intervals and SHA-256 digests of the original batch records. The final batch and binding sources are preserved byte-for-byte as evidence. Importing this boundary theorem directly requires the generated modules from the earlier batches. Their source and build tree are outside this snapshot. [Kernel output](evidence/kernel-audit.txt) · [Boundary proof](evidence/BoundFrozen194751.lean.txt) · [Batch index](evidence/batches.tsv)

The complete external certificate has also been checked. `drat-trim -U` verified the original DRUP trace. A separate streaming checker reached the empty clause and EOF on the trimmed trace. Its attempt on the untrimmed trace timed out. The Lean milestone reported here covers the prefix above. [External check results and input digests](evidence/external-checks.json)

## Reproduce the checks

To check the entire published prefix directly from the exact CNF, run the following command from the repository root with Python 3.8 or later (standard library with `lzma`). The checker verifies the compressed and decompressed digests, performs unit propagation for every step, and checks the exact final clause and end of the prefix. The `--negative-test` command changes a hint in memory and checks that the verifier rejects it. These commands reproduce the external RUP check of this prefix.

```sh
python3 verification/m9/check.py
python3 verification/m9/check.py --negative-test
```

[Compressed prefix, 17,799,244 bytes](prefix.steps.xz) · [Prefix digests](evidence/prefix.json)

For the Lean checks, use the pinned Lean toolchain and Mathlib revision to build the graph reduction, conditional theorems, and RUP soundness proof. The last two commands regenerate the exact formula and compare it with the supplied DIMACS file.

```sh
lake exe cache get
lake build Research
lake env lean -j 1 -M 2048 verification/m9/CheckClosure.lean
lake env lean --run verification/m9/ExportK9.lean > exported.cnf
cmp exported.cnf verification/m9/m9.cnf
```

The frozen checkpoint SHA-256 is `35278c4e7c46aca1e931787c19bf5d598f367d70f8aad1e29708968793483664`. The final batch record digest is `a06eeb0c9443948af9deeff67e2215f23e60720a511b590fb0d74c9ec80b216f`. [Chain audit](evidence/chain-audit.json) · [Link to the preceding checkpoint](evidence/cross-anchor.json) · [Import configuration audit](evidence/setup-audit.json)
