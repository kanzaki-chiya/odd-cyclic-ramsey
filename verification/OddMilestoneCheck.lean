import CyclicRamsey

/-!
### Independent Specification & Definition Consistency Audit (`OddMilestoneCheck.lean`)

This standalone verification file re-states the cyclic Ramsey definitions directly from scratch
following Bašić et al. (arXiv:2604.16188) and Kucheriya–Petr–Yan (arXiv:2611.08375) without
referencing `CyclicRamsey`'s internal abbreviations, proves definitional equality (`Iff.rfl`),
and checks the unfolded upper bound, lower bound, and `IsExactRamseyNumber` theorems together
with `#print axioms`.
-/

namespace OddMilestoneAudit

/-- Paper definition of clockwise cyclic order on `Fin N`: starting from `f 0`, clockwise
distances `(f i - f 0) mod N` are strictly increasing. -/
def PaperCyclicOrdered {m N : ℕ} (f : Fin m → Fin N) : Prop :=
  ∃ hm : 0 < m, StrictMono (fun i : Fin m => ((f i).val + N - (f ⟨0, hm⟩).val) % N)

/-- Paper definition of a red cyclic nested matching `NM_{2k}` in `G` (red = `G.Adj`). -/
def PaperHasRedNM {N : ℕ} (G : SimpleGraph (Fin N)) (k : ℕ) : Prop :=
  ∃ f : Fin (2 * k) → Fin N, PaperCyclicOrdered f ∧
    ∀ i : Fin k, G.Adj (f ⟨i.val, by have := i.isLt; omega⟩)
      (f ⟨2 * k - 1 - i.val, by have := i.isLt; omega⟩)

/-- Paper definition of a blue cyclic monotone path `MP_ℓ` in `G` (blue = `Gᶜ.Adj`). -/
def PaperHasBlueMP {N : ℕ} (G : SimpleGraph (Fin N)) (ℓ : ℕ) : Prop :=
  ∃ f : Fin ℓ → Fin N, PaperCyclicOrdered f ∧
    ∀ i : Fin (ℓ - 1), Gᶜ.Adj (f ⟨i.val, by have := i.isLt; omega⟩)
      (f ⟨i.val + 1, by have := i.isLt; omega⟩)

/-- Paper definition of `R_cyc(NM_{2k}, MP_ℓ) = N`:
(1) every red/blue `K_N` has red `NM_{2k}` or blue `MP_ℓ`, AND
(2) some red/blue `K_{N-1}` avoids both red `NM_{2k}` and blue `MP_ℓ`. -/
def PaperIsExactCyclicRamsey (k ℓ N : ℕ) : Prop :=
  (∀ G : SimpleGraph (Fin N), PaperHasRedNM G k ∨ PaperHasBlueMP G ℓ) ∧
  (∃ G : SimpleGraph (Fin (N - 1)), ¬ PaperHasRedNM G k ∧ ¬ PaperHasBlueMP G ℓ)

-- 1. Strict definitional equivalence (`Iff.rfl`) between `CyclicRamsey` and paper definitions:
theorem def_eq_cyclicOrdered {m N : ℕ} (f : Fin m → Fin N) :
    CyclicRamsey.IsCyclicOrdered f ↔ PaperCyclicOrdered f :=
  Iff.rfl

theorem def_eq_hasRedNM {N : ℕ} (G : SimpleGraph (Fin N)) (k : ℕ) :
    CyclicRamsey.HasRedNM G k ↔ PaperHasRedNM G k :=
  Iff.rfl

theorem def_eq_hasBlueMP {N : ℕ} (G : SimpleGraph (Fin N)) (ℓ : ℕ) :
    CyclicRamsey.HasBlueMP G ℓ ↔ PaperHasBlueMP G ℓ :=
  Iff.rfl

theorem def_eq_upperBound (k ℓ : ℕ) :
    CyclicRamsey.UpperBound k ℓ ↔
      (∀ G : SimpleGraph (Fin (CyclicRamsey.ramseyBound k ℓ)),
        PaperHasRedNM G k ∨ PaperHasBlueMP G ℓ) :=
  Iff.rfl

theorem def_eq_isExactRamseyNumber (k ℓ N : ℕ) :
    CyclicRamsey.IsExactRamseyNumber k ℓ N ↔ PaperIsExactCyclicRamsey k ℓ N :=
  Iff.rfl

-- 2. Unfolded verification of odd-parameter upper bound, lower bound, and exact Ramsey formula:
theorem check_odd_upper_bound_ge_five (k ℓ : ℕ) (hk_odd : k % 2 = 1) (hℓ : 5 ≤ ℓ) :
    ∀ G : SimpleGraph (Fin (k * (ℓ - 1) + 1)), PaperHasRedNM G k ∨ PaperHasBlueMP G ℓ :=
  (CyclicRamsey.exact_ramsey_odd_ge_five k ℓ hk_odd hℓ).1

theorem check_odd_lower_bound (k ℓ : ℕ) (hk_odd : k % 2 = 1) (hℓ : 3 ≤ ℓ) :
    ∃ G : SimpleGraph (Fin (k * (ℓ - 1))), ¬ PaperHasRedNM G k ∧ ¬ PaperHasBlueMP G ℓ :=
  CyclicRamsey.lower_bound_odd_k k ℓ hk_odd hℓ

theorem check_odd_exact_ramsey_ge_five (k ℓ : ℕ) (hk_odd : k % 2 = 1) (hℓ : 5 ≤ ℓ) :
    PaperIsExactCyclicRamsey k ℓ (k * (ℓ - 1) + 1) :=
  CyclicRamsey.exact_ramsey_odd_ge_five k ℓ hk_odd hℓ

-- 3. Unfolded verification of standalone `k = 7` corollaries (`ℓ = 3, 4` and all `ℓ ≥ 3`):
theorem check_k7_l3_exact : PaperIsExactCyclicRamsey 7 3 15 :=
  CyclicRamsey.corollary_exact_ramsey_seven_three

theorem check_k7_l4_exact : PaperIsExactCyclicRamsey 7 4 22 :=
  CyclicRamsey.corollary_exact_ramsey_seven_four

theorem check_k7_all_exact (ℓ : ℕ) (hℓ : 3 ≤ ℓ) :
    PaperIsExactCyclicRamsey 7 ℓ (7 * (ℓ - 1) + 1) :=
  CyclicRamsey.corollary_exact_ramsey_seven_all ℓ hℓ

-- 4. Axiom audits (must contain ONLY propext, Classical.choice, Quot.sound):
#print axioms def_eq_isExactRamseyNumber
#print axioms check_odd_upper_bound_ge_five
#print axioms check_odd_lower_bound
#print axioms check_odd_exact_ramsey_ge_five
#print axioms check_k7_l3_exact
#print axioms check_k7_l4_exact
#print axioms check_k7_all_exact

end OddMilestoneAudit
