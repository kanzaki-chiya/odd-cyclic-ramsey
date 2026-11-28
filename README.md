# Exact cyclic Ramsey numbers for odd nested matchings versus monotone paths

This repository contains the Lean 4 formalization of the exact cyclic Ramsey number for a nested matching of odd size `k` and a monotone path on `l >= 5` vertices. Its value is `k * (l - 1) + 1`. It also includes the result for `k = 7` and all `l >= 3`.

The main declaration is `CyclicRamsey.exact_ramsey_odd_ge_five` in [OddExactMilestone.lean](CyclicRamsey/OddExactMilestone.lean). The single-cut sequence lemma is `CyclicRamsey.singleCut_hasRedNM_of_ge_four` in [SingleCutOdd.lean](CyclicRamsey/SingleCutOdd.lean).

## Reproduce the checks

With Git and [elan](https://github.com/leanprover/elan) installed, run from the repository root:

```sh
lake exe cache get
lake build CyclicRamsey
lake env lean verification/OddMilestoneCheck.lean
```

The toolchain and Mathlib revision are pinned. The final command checks the expanded definitions of cyclic order, nested matching, monotone path, and exact Ramsey number, and prints the axioms of the audited results. The expected axioms are `propext`, `Classical.choice`, and `Quot.sound`.
