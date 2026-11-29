module

public import CyclicRamsey.K9DPSound
public import CyclicRamsey.LowerBounds

@[expose] public section

namespace CyclicRamsey.M9Closure

/-!
The graph-theoretic closure of the actual M9 CNF. The unsatisfiability argument is
an explicit theorem parameter, not an axiom or a claimed certificate result.
The unconditional slices below use only existing graph-theoretic proofs.
-/

/-- The actual CNF's unsatisfiability forces a red NM9 in every P5 labeling. -/
theorem p5_red_of_cnf_unsat
    (hunsat : ∀ a : ℕ → Bool, ¬ K9SatAll a k9Cnf2c)
    (st : Fin 28 → Fin 5) : HasRedNM (p5Graph 9 18 st) 9 := by
  classical
  by_contra hno
  exact hunsat (k9Model st) (k9_sat_of_no_redNM st hno)

/-- Conditional upper bound on 28 cyclic vertices, using the existing P5 reduction. -/
theorem upper_nine_four_of_cnf_unsat
    (hunsat : ∀ a : ℕ → Bool, ¬ K9SatAll a k9Cnf2c) : UpperBound 9 4 := by
  exact upper_bound_l_four_of_p5 9 (by decide) (by decide)
    (p5_red_of_cnf_unsat hunsat)

/-- The matching lower bound is already unconditional for every k=9 slice. -/
theorem lower_nine_all (ℓ : ℕ) (hℓ : 3 ≤ ℓ) :
    ∃ G : SimpleGraph (Fin (9 * (ℓ - 1))),
      ¬ HasRedNM G 9 ∧ ¬ HasBlueMP G ℓ := by
  have hb : ramseyBound 9 ℓ - 1 = 9 * (ℓ - 1) := by simp [ramseyBound]
  rw [← hb]
  exact lower_bound_exact 9 ℓ (by decide) hℓ

/-- Conditional exact value: R_cyc(NM18, MP4) = 28. -/
theorem exact_nine_four_of_cnf_unsat
    (hunsat : ∀ a : ℕ → Bool, ¬ K9SatAll a k9Cnf2c) :
    IsExactRamseyNumber 9 4 28 := by
  have hb : ramseyBound 9 4 = 28 := by decide
  rw [← hb]
  exact isExactRamseyNumber_of_upperBound (by decide) (by decide)
    (upper_nine_four_of_cnf_unsat hunsat)

/-- Unconditional upper bound for the ell=3 slice. -/
theorem upper_nine_three : UpperBound 9 3 :=
  upper_bound_l_three 9 (by decide)

/-- Unconditional exact value: R_cyc(NM18, MP3) = 19. -/
theorem exact_nine_three : IsExactRamseyNumber 9 3 19 := by
  have hb : ramseyBound 9 3 = 19 := by decide
  rw [← hb]
  exact isExactRamseyNumber_of_upperBound (by decide) (by decide) upper_nine_three

/-- Unconditional upper bounds for every ell >= 5, specializing the odd-k theorem. -/
theorem upper_nine_ge_five (ℓ : ℕ) (hℓ : 5 ≤ ℓ) : UpperBound 9 ℓ := by
  exact upper_bound_odd_ge_five 5 ℓ (by decide) hℓ

/-- Unconditional exact values for every ell >= 5. -/
theorem exact_nine_ge_five (ℓ : ℕ) (hℓ : 5 ≤ ℓ) :
    IsExactRamseyNumber 9 ℓ (9 * (ℓ - 1) + 1) := by
  have hb : ramseyBound 9 ℓ = 9 * (ℓ - 1) + 1 := by simp [ramseyBound]
  rw [← hb]
  exact isExactRamseyNumber_of_upperBound (by decide) (by omega)
    (upper_nine_ge_five ℓ hℓ)

/-- All k=9 upper bounds follow from the one actual M9 CNF unsatisfiability theorem. -/
theorem upper_nine_all_of_cnf_unsat
    (hunsat : ∀ a : ℕ → Bool, ¬ K9SatAll a k9Cnf2c)
    (ℓ : ℕ) (hℓ : 3 ≤ ℓ) : UpperBound 9 ℓ := by
  by_cases hlarge : 5 ≤ ℓ
  · exact upper_nine_ge_five ℓ hlarge
  · have hsmall : ℓ = 3 ∨ ℓ = 4 := by omega
    rcases hsmall with rfl | rfl
    · exact upper_nine_three
    · exact upper_nine_four_of_cnf_unsat hunsat

/-- Conditional complete k=9 slice; no further graph-theoretic assumption is needed. -/
theorem exact_nine_all_of_cnf_unsat
    (hunsat : ∀ a : ℕ → Bool, ¬ K9SatAll a k9Cnf2c)
    (ℓ : ℕ) (hℓ : 3 ≤ ℓ) :
    IsExactRamseyNumber 9 ℓ (9 * (ℓ - 1) + 1) := by
  have hb : ramseyBound 9 ℓ = 9 * (ℓ - 1) + 1 := by simp [ramseyBound]
  rw [← hb]
  exact isExactRamseyNumber_of_upperBound (by decide) hℓ
    (upper_nine_all_of_cnf_unsat hunsat ℓ hℓ)

end CyclicRamsey.M9Closure
