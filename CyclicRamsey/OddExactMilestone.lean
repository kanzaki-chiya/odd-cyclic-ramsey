module

public import CyclicRamsey.SingleCutOdd
public import CyclicRamsey.LowerBounds
public import CyclicRamsey.LThree
public import CyclicRamsey.KSeven

@[expose] public section

namespace CyclicRamsey

/-!
### Solidified Odd-Parameter Milestone Theorems & `k = 7` Corollaries

This module packages the exact cyclic Ramsey theorems proved across `SingleCutOdd.lean`,
`LowerBounds.lean`, `LThree.lean`, and `KSeven.lean` without modifying any audited upstream file:
1. For every positive odd integer `k` (`k % 2 = 1`) and every `ℓ ≥ 5`,
   `R_cyc(NM_{2k}, MP_ℓ) = k * (ℓ - 1) + 1` (`exact_ramsey_odd_ge_five`).
2. Standalone corollaries for `k = 7, ℓ = 3` (`R_cyc(NM_{14}, MP_3) = 15`),
   `k = 7, ℓ = 4` (`R_cyc(NM_{14}, MP_4) = 22`), and consequently all `ℓ ≥ 3`.
-/

/-- Upper bound for all positive odd `k` (`k % 2 = 1`) and all `ℓ ≥ 5`:
every graph on `k * (ℓ - 1) + 1` cyclic vertices has a red `NM_{2k}` or a blue `MP_ℓ`. -/
theorem upper_bound_odd_k_ge_five (k ℓ : ℕ) (hk_odd : k % 2 = 1) (hℓ : 5 ≤ ℓ) :
    UpperBound k ℓ := by
  have hm : 1 ≤ (k + 1) / 2 := by omega
  have hkm : 2 * ((k + 1) / 2) - 1 = k := by omega
  rw [← hkm]
  exact upper_bound_odd_ge_five ((k + 1) / 2) ℓ hm hℓ

/-- Matching lower bound for all positive odd `k` (`k % 2 = 1`) and all `ℓ ≥ 3`:
there exists a graph on `k * (ℓ - 1)` cyclic vertices with neither red `NM_{2k}` nor blue `MP_ℓ`. -/
theorem lower_bound_odd_k (k ℓ : ℕ) (hk_odd : k % 2 = 1) (hℓ : 3 ≤ ℓ) :
    ∃ G : SimpleGraph (Fin (k * (ℓ - 1))), ¬ HasRedNM G k ∧ ¬ HasBlueMP G ℓ := by
  have hk : 1 ≤ k := by omega
  have hb : ramseyBound k ℓ - 1 = k * (ℓ - 1) := by
    simp only [ramseyBound, hk_odd, ↓reduceIte, Nat.add_sub_cancel]
  rw [← hb]
  exact lower_bound_exact k ℓ hk hℓ

/-- **Main Odd-Parameter Exact Cyclic Ramsey Theorem (`ℓ ≥ 5`)**:
For every positive odd `k` (`k % 2 = 1`) and every `ℓ ≥ 5`,
`R_cyc(NM_{2k}, MP_ℓ) = k * (ℓ - 1) + 1`. -/
theorem exact_ramsey_odd_ge_five (k ℓ : ℕ) (hk_odd : k % 2 = 1) (hℓ : 5 ≤ ℓ) :
    IsExactRamseyNumber k ℓ (k * (ℓ - 1) + 1) := by
  have hk : 1 ≤ k := by omega
  have hℓ3 : 3 ≤ ℓ := by omega
  have hb : ramseyBound k ℓ = k * (ℓ - 1) + 1 := by
    simp only [ramseyBound, hk_odd, ↓reduceIte]
  rw [← hb]
  exact isExactRamseyNumber_of_upperBound hk hℓ3 (upper_bound_odd_k_ge_five k ℓ hk_odd hℓ)

/-- Standalone corollary (`k = 7, ℓ = 3` upper bound): `R_cyc(NM_{14}, MP_3) ≤ 15`. -/
theorem corollary_upper_seven_three : UpperBound 7 3 :=
  upper_bound_l_three 7 (by decide)

/-- Standalone corollary (`k = 7, ℓ = 3` exact value): `R_cyc(NM_{14}, MP_3) = 15`. -/
theorem corollary_exact_ramsey_seven_three : IsExactRamseyNumber 7 3 15 := by
  have hb : ramseyBound 7 3 = 15 := by decide
  rw [← hb]
  exact isExactRamseyNumber_of_upperBound (by decide) (by decide) corollary_upper_seven_three

/-- Standalone corollary (`k = 7, ℓ = 4` upper bound): `R_cyc(NM_{14}, MP_4) ≤ 22`. -/
theorem corollary_upper_seven_four : UpperBound 7 4 :=
  upper_bound_seven_four

/-- Standalone corollary (`k = 7, ℓ = 4` exact value): `R_cyc(NM_{14}, MP_4) = 22`. -/
theorem corollary_exact_ramsey_seven_four : IsExactRamseyNumber 7 4 22 := by
  have hb : ramseyBound 7 4 = 22 := by decide
  rw [← hb]
  exact isExactRamseyNumber_of_upperBound (by decide) (by decide) corollary_upper_seven_four

/-- Unified corollary (`k = 7, ∀ ℓ ≥ 3`): `R_cyc(NM_{14}, MP_ℓ) = 7 * (ℓ - 1) + 1`. -/
theorem corollary_exact_ramsey_seven_all (ℓ : ℕ) (hℓ : 3 ≤ ℓ) :
    IsExactRamseyNumber 7 ℓ (7 * (ℓ - 1) + 1) :=
  exact_ramsey_k_seven ℓ hℓ

end CyclicRamsey
