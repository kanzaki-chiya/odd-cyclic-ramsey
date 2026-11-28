module

public import CyclicRamsey.ChordGaps
public import CyclicRamsey.KTwo
public import CyclicRamsey.KThree
public import CyclicRamsey.LThree

@[expose] public section

namespace CyclicRamsey

/-! ### Part 1: Short-chord circulant lower-bound graphs (repairing Proposition 3.9) -/

/-- Circulant graph on `Fin N` whose red edges are all pairs at shortest cyclic distance `≤ d`. -/
def shortChordGraph (N d : ℕ) : SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧ edgeDistance u v ≤ d
  symm := by
    constructor
    intro u v ⟨hne, hd⟩
    refine ⟨hne.symm, ?_⟩
    unfold edgeDistance at hd ⊢
    rwa [min_comm]
  loopless := by
    constructor
    intro u ⟨hne, _⟩
    exact hne rfl

/-- By the clockwise chord-gap inequality (`card_nm_edgeDistance_le_two_mul`),
`shortChordGraph N (2 * r)` avoids cyclic red `NM_{2(2r + 1)}` for every `N, r`. -/
theorem shortChordGraph_no_redNM (N r : ℕ) :
    ¬ HasRedNM (shortChordGraph N (2 * r)) (2 * r + 1) := by
  rintro ⟨f, hf, he⟩
  have hcard := card_nm_edgeDistance_le_two_mul hf r
  have hall : Finset.univ.filter (fun i : Fin (2 * r + 1) =>
      edgeDistance (f (nmLeft i)) (f (nmRight i)) ≤ 2 * r) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (he i).2
  rw [hall, Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- Every blue step in `shortChordGraph N d` advances clockwise by at least `d + 1`, so
`N ≤ (d + 1) * (ℓ - 1)` forbids any cyclic blue `MP_ℓ`. -/
theorem shortChordGraph_no_blueMP {N d ℓ : ℕ}
    (hN : N ≤ (d + 1) * (ℓ - 1)) :
    ¬ HasBlueMP (shortChordGraph N d) ℓ := by
  rintro ⟨f, ⟨hm, hmono⟩, he⟩
  have hstep : ∀ i : Fin (ℓ - 1),
      d + 1 ≤ cyclicDist (f (mpLeft i)) (f (mpRight i)) := by
    intro i
    have hblue := he i
    rw [SimpleGraph.compl_adj] at hblue
    have hgt : d < edgeDistance (f (mpLeft i)) (f (mpRight i)) := by
      by_contra hle
      exact hblue.2 ⟨hblue.1, by omega⟩
    have hmin : edgeDistance (f (mpLeft i)) (f (mpRight i)) ≤
        cyclicDist (f (mpLeft i)) (f (mpRight i)) :=
      min_le_left _ _
    omega
  have hind : ∀ j : ℕ, ∀ (hj : j < ℓ),
      j * (d + 1) ≤ cyclicDist (f ⟨0, hm⟩) (f ⟨j, hj⟩) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp
    | succ j ih =>
      intro hj
      have hj' : j < ℓ := by omega
      have hih := ih hj'
      let idx : Fin (ℓ - 1) := ⟨j, by omega⟩
      have hs := hstep idx
      have hle : mpLeft idx ≤ mpRight idx := by
        change j ≤ j + 1
        omega
      have hsub := cyclicDist_eq_sub_of_strictMono hm hmono hle
      have hmon : cyclicDist (f ⟨0, hm⟩) (f (mpLeft idx)) ≤
          cyclicDist (f ⟨0, hm⟩) (f (mpRight idx)) :=
        hmono.monotone hle
      have hL : f (mpLeft idx) = f ⟨j, hj'⟩ := rfl
      have hR : f (mpRight idx) = f ⟨j + 1, hj⟩ := rfl
      rw [hL, hR] at hs hsub hmon
      have hmul : (j + 1) * (d + 1) = j * (d + 1) + (d + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
  have hlast := hind (ℓ - 1) (by omega)
  have hlt := cyclicDist_lt (f ⟨0, hm⟩) (f ⟨ℓ - 1, by omega⟩)
  rw [Nat.mul_comm] at hN
  omega

/-! ### Part 2: Exact matching lower bounds for all odd and even `k ≥ 1, ℓ ≥ 3` -/

/-- Odd-`k` extremal lower-bound graph on `(2m - 1)(ℓ - 1)` vertices. -/
def oddLowerGraph (m ℓ : ℕ) : SimpleGraph (Fin ((2 * m - 1) * (ℓ - 1))) :=
  shortChordGraph ((2 * m - 1) * (ℓ - 1)) (2 * m - 2)

theorem oddLowerGraph_avoids {m ℓ : ℕ} (hm : 1 ≤ m) :
    ¬ HasRedNM (oddLowerGraph m ℓ) (2 * m - 1) ∧
    ¬ HasBlueMP (oddLowerGraph m ℓ) ℓ := by
  have h1 : 2 * (m - 1) = 2 * m - 2 := by omega
  have h2 : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
  constructor
  · unfold oddLowerGraph
    rw [← h1, ← h2]
    exact shortChordGraph_no_redNM _ (m - 1)
  · unfold oddLowerGraph
    refine shortChordGraph_no_blueMP ?_
    have h3 : 2 * m - 2 + 1 = 2 * m - 1 := by omega
    rw [h3]

/-- Even-`k` extremal lower-bound graph on `(2m - 1)(ℓ - 1) + 1` vertices via a red-universal apex
over `oddLowerGraph m ℓ`. -/
def evenLowerGraph (m ℓ : ℕ) : SimpleGraph (Fin ((2 * m - 1) * (ℓ - 1) + 1)) :=
  addRedApex (oddLowerGraph m ℓ) (Fin.last ((2 * m - 1) * (ℓ - 1)))

theorem evenLowerGraph_avoids {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 2 ≤ ℓ) :
    ¬ HasRedNM (evenLowerGraph m ℓ) (2 * m) ∧
    ¬ HasBlueMP (evenLowerGraph m ℓ) ℓ := by
  obtain ⟨hred, hblue⟩ := oddLowerGraph_avoids (ℓ := ℓ) hm
  have hapex := apex_avoids_nm_and_mp (by omega : 1 ≤ 2 * m - 1) hℓ hred hblue
    (Fin.last ((2 * m - 1) * (ℓ - 1)))
  have h2m : 2 * m - 1 + 1 = 2 * m := by omega
  rw [h2m] at hapex
  exact hapex

/-- Exact matching lower bound for Conjecture 4.32 for ALL `k ≥ 1` and ALL `ℓ ≥ 3`. -/
theorem lower_bound_exact (k ℓ : ℕ) (hk : 1 ≤ k) (hℓ : 3 ≤ ℓ) :
    ∃ G : SimpleGraph (Fin (ramseyBound k ℓ - 1)),
      ¬ HasRedNM G k ∧ ¬ HasBlueMP G ℓ := by
  by_cases hpar : k % 2 = 1
  · let m := (k + 1) / 2
    have hm : 1 ≤ m := by omega
    have hkm : k = 2 * m - 1 := by omega
    rw [hkm, ramseyBound_odd m ℓ hm, Nat.add_sub_cancel]
    exact ⟨oddLowerGraph m ℓ, oddLowerGraph_avoids hm⟩
  · let m := k / 2
    have hm : 1 ≤ m := by omega
    have hkm : k = 2 * m := by omega
    rw [hkm, ramseyBound_even m ℓ]
    have hsub : (2 * m - 1) * (ℓ - 1) + 2 - 1 = (2 * m - 1) * (ℓ - 1) + 1 := by omega
    rw [hsub]
    exact ⟨evenLowerGraph m ℓ, evenLowerGraph_avoids hm (by omega)⟩

/-! ### Part 3: Exact cyclic Ramsey number tightness corollaries -/

/-- `N` is the exact cyclic Ramsey number for `(NM_{2k}, MP_ℓ)`. -/
def IsExactRamseyNumber (k ℓ N : ℕ) : Prop :=
  (∀ G : SimpleGraph (Fin N), HasRedNM G k ∨ HasBlueMP G ℓ) ∧
  (∃ G : SimpleGraph (Fin (N - 1)), ¬ HasRedNM G k ∧ ¬ HasBlueMP G ℓ)

theorem isExactRamseyNumber_of_upperBound {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 3 ≤ ℓ)
    (hupper : UpperBound k ℓ) :
    IsExactRamseyNumber k ℓ (ramseyBound k ℓ) :=
  ⟨hupper, lower_bound_exact k ℓ hk hℓ⟩

theorem exact_ramsey_k_one (ℓ : ℕ) (hℓ : 3 ≤ ℓ) :
    IsExactRamseyNumber 1 ℓ ℓ := by
  have hb : ramseyBound 1 ℓ = ℓ := by simp [ramseyBound]; omega
  simpa only [hb] using isExactRamseyNumber_of_upperBound (by omega) hℓ (base_upper_one ℓ hℓ)

theorem exact_ramsey_k_two (ℓ : ℕ) (hℓ : 3 ≤ ℓ) :
    IsExactRamseyNumber 2 ℓ (ℓ + 1) := by
  have hb : ramseyBound 2 ℓ = ℓ + 1 := by simp [ramseyBound]; omega
  rw [← hb]
  exact isExactRamseyNumber_of_upperBound (by omega) hℓ (base_upper_two ℓ hℓ)

theorem exact_ramsey_k_three (ℓ : ℕ) (hℓ : 3 ≤ ℓ) :
    IsExactRamseyNumber 3 ℓ (3 * (ℓ - 1) + 1) := by
  have hb : ramseyBound 3 ℓ = 3 * (ℓ - 1) + 1 := by simp [ramseyBound]
  rw [← hb]
  exact isExactRamseyNumber_of_upperBound (by omega) hℓ (upper_bound_three ℓ hℓ)

theorem exact_ramsey_l_three (k : ℕ) (hk : 1 ≤ k) :
    IsExactRamseyNumber k 3 (ramseyBound k 3) :=
  isExactRamseyNumber_of_upperBound hk (by omega) (upper_bound_l_three k hk)

#print axioms shortChordGraph_no_redNM
#print axioms shortChordGraph_no_blueMP
#print axioms lower_bound_exact
#print axioms exact_ramsey_k_three
#print axioms exact_ramsey_l_three

end CyclicRamsey
