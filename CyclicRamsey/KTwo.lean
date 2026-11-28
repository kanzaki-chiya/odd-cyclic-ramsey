module

public import CyclicRamsey.BaseCases

@[expose] public section

namespace CyclicRamsey

private def quad {N : ℕ} (a b c d : Fin N) (i : Fin 4) : Fin N :=
  if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d

private theorem quad_strictMono {N : ℕ} {a b c d : Fin N}
    (hab : a < b) (hbc : b < c) (hcd : c < d) : StrictMono (quad a b c d) := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  change i.val < j.val at hij
  have hab' : a.val < b.val := hab
  have hbc' : b.val < c.val := hbc
  have hcd' : c.val < d.val := hcd
  change (quad a b c d i).val < (quad a b c d j).val
  unfold quad
  split_ifs <;> simp_all <;> omega

private theorem cyclicDist_of_le {N : ℕ} {a b : Fin N} (h : a ≤ b) :
    cyclicDist a b = b.val - a.val := by
  have ha := a.isLt
  have hb := b.isLt
  change a.val ≤ b.val at h
  unfold cyclicDist
  rw [show b.val + N - a.val = (b.val - a.val) + N by omega]
  simp [Nat.mod_eq_of_lt (show b.val - a.val < N by omega)]

private theorem cyclicDist_of_lt {N : ℕ} {a b : Fin N} (h : b < a) :
    cyclicDist a b = b.val + N - a.val := by
  have ha := a.isLt
  have hb := b.isLt
  change b.val < a.val at h
  unfold cyclicDist
  exact Nat.mod_eq_of_lt (by omega)

private theorem quad_rot_cyclic {N : ℕ} {a b c d : Fin N}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    IsCyclicOrdered (quad b c d a) := by
  have hab' : a.val < b.val := hab
  have hbc' : b.val < c.val := hbc
  have hcd' : c.val < d.val := hcd
  have hd := d.isLt
  have h0 : cyclicDist b b = 0 := by rw [cyclicDist_of_le le_rfl]; omega
  have h1 : cyclicDist b c = c.val - b.val := cyclicDist_of_le (le_of_lt hbc)
  have h2 : cyclicDist b d = d.val - b.val := cyclicDist_of_le (by omega)
  have h3 : cyclicDist b a = a.val + N - b.val := cyclicDist_of_lt hab
  refine ⟨by decide, ?_⟩
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  change i.val < j.val at hij
  change cyclicDist b (quad b c d a i) < cyclicDist b (quad b c d a j)
  unfold quad
  split_ifs <;> simp_all <;> omega

theorem hasRedNM_two_of_separated {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b c d : Fin N} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (he₁ : G.Adj a b) (he₂ : G.Adj c d) : HasRedNM G 2 := by
  refine ⟨quad b c d a, quad_rot_cyclic hab hbc hcd, ?_⟩
  intro i
  have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
  rcases hi with hi | hi
  · simpa [quad, nmLeft, nmRight, hi] using he₁.symm
  · simpa [quad, nmLeft, nmRight, hi] using he₂

theorem hasRedNM_two_of_nested {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b c d : Fin N} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (he₁ : G.Adj a d) (he₂ : G.Adj b c) : HasRedNM G 2 := by
  refine ⟨quad a b c d, isCyclicOrdered_of_strictMono (by decide)
    (quad_strictMono hab hbc hcd), ?_⟩
  intro i
  have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
  rcases hi with hi | hi
  · simpa [quad, nmLeft, nmRight, hi] using he₁
  · simpa [quad, nmLeft, nmRight, hi] using he₂

private theorem boundary_after_two_blue {N : ℕ} (hN : 4 ≤ N)
    (G : SimpleGraph (Fin N)) (hnm : ¬ HasRedNM G 2)
    (h01 : G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩)
    (i : Fin (N - 1)) (hi : 2 ≤ i.val) :
    ¬ G.Adj ⟨i.val, by have := i.isLt; omega⟩
      ⟨i.val + 1, by have := i.isLt; omega⟩ := by
  intro he
  apply hnm
  exact hasRedNM_two_of_separated (by change 0 < 1; omega)
    (by change 1 < i.val; omega) (by change i.val < i.val + 1; omega) h01 he

private theorem blue_path_of_zero_red {N : ℕ} (hN : 4 ≤ N)
    (G : SimpleGraph (Fin N)) (hnm : ¬ HasRedNM G 2)
    (h01 : G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩) : HasBlueMP G (N - 1) := by
  classical
  by_cases h12 : G.Adj (⟨1, by omega⟩ : Fin N) ⟨2, by omega⟩
  · have hlast : ¬ G.Adj (⟨N - 1, by omega⟩ : Fin N) ⟨0, by omega⟩ := by
      intro he
      apply hnm
      exact hasRedNM_two_of_nested (by change 0 < 1; omega)
        (by change 1 < 2; omega) (by change 2 < N - 1; omega) he.symm h12
    let f : Fin (N - 1) → Fin N := fun i =>
      if h : i.val < N - 2 then ⟨i.val + 2, by omega⟩ else ⟨0, by omega⟩
    have hf0 : f ⟨0, by omega⟩ = ⟨2, by omega⟩ := by simp [f, show 0 < N - 2 by omega]
    have hd (i : Fin (N - 1)) : cyclicDist (f ⟨0, by omega⟩) (f i) = i.val := by
      rw [hf0]
      dsimp [f]
      split_ifs with hi
      · unfold cyclicDist
        rw [show i.val + 2 + N - 2 = i.val + N by omega]
        simp [Nat.mod_eq_of_lt (show i.val < N by have := i.isLt; omega)]
      · have he : i.val = N - 2 := by have := i.isLt; omega
        rw [he]
        unfold cyclicDist
        simp [Nat.mod_eq_of_lt (show N - 2 < N by omega)]
    have hf : IsCyclicOrdered f := by
      refine ⟨by omega, ?_⟩
      intro i j hij
      change cyclicDist (f ⟨0, by omega⟩) (f i) < cyclicDist (f ⟨0, by omega⟩) (f j)
      rw [hd, hd]
      exact hij
    refine ⟨f, hf, ?_⟩
    intro i
    have hi := i.isLt
    refine ⟨?_, ?_⟩
    · intro he
      have he' := hf.injective he
      have hv := congrArg Fin.val he'
      simp [mpLeft, mpRight] at hv
    · have hleft : f (mpLeft i) = ⟨i.val + 2, by omega⟩ := by
        simp [f, mpLeft, show i.val < N - 2 by omega]
      rw [hleft]
      by_cases hnext : i.val + 1 < N - 2
      · have hright : f (mpRight i) = ⟨i.val + 3, by omega⟩ := by
          simp [f, mpRight, hnext, Nat.add_assoc]
        rw [hright]
        exact boundary_after_two_blue hN G hnm h01 ⟨i.val + 2, by omega⟩
          (by change 2 ≤ i.val + 2; omega)
      · have hright : f (mpRight i) = ⟨0, by omega⟩ := by simp [f, mpRight, hnext]
        rw [hright]
        have he : (⟨i.val + 2, by omega⟩ : Fin N) = ⟨N - 1, by omega⟩ := by
          apply Fin.ext
          simp only
          omega
        rw [he]
        exact hlast
  · let f : Fin (N - 1) → Fin N := fun i => ⟨i.val + 1, by have := i.isLt; omega⟩
    have hf : IsCyclicOrdered f := isCyclicOrdered_of_strictMono (by omega) (by
      intro i j hij
      change i.val + 1 < j.val + 1
      change i.val < j.val at hij
      omega)
    refine ⟨f, hf, ?_⟩
    intro i
    have hi := i.isLt
    refine ⟨?_, ?_⟩
    · intro he
      have he' := hf.injective he
      have hv := congrArg Fin.val he'
      simp [mpLeft, mpRight] at hv
    · change ¬ G.Adj ⟨i.val + 1, by omega⟩ ⟨i.val + 1 + 1, by omega⟩
      by_cases hz : i.val = 0
      · simpa [hz] using h12
      · exact boundary_after_two_blue hN G hnm h01 ⟨i.val + 1, by omega⟩
          (by change 2 ≤ i.val + 1; omega)

theorem base_k_two (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (G : SimpleGraph (Fin (ℓ + 1))) :
    HasRedNM G 2 ∨ HasBlueMP G ℓ := by
  classical
  by_cases hnm : HasRedNM G 2
  · exact Or.inl hnm
  right
  by_cases he : ∃ a : Fin (ℓ + 1), G.Adj a (a + 1)
  · obtain ⟨a, ha⟩ := he
    have hn : ¬ HasRedNM (shiftGraph G a) 2 := by
      intro h
      exact hnm ((hasRedNM_shift_iff G a).mp h)
    have h01 : (shiftGraph G a).Adj (⟨0, by omega⟩ : Fin (ℓ + 1)) ⟨1, by omega⟩ := by
      have hz : (⟨0, by omega⟩ : Fin (ℓ + 1)) = 0 := by apply Fin.ext; simp
      have ho : (⟨1, by omega⟩ : Fin (ℓ + 1)) = 1 := by
        apply Fin.ext
        simp [Nat.mod_eq_of_lt (show 1 < ℓ + 1 by omega)]
      change G.Adj ((⟨0, by omega⟩ : Fin (ℓ + 1)) + a)
        ((⟨1, by omega⟩ : Fin (ℓ + 1)) + a)
      rw [hz, ho, zero_add, add_comm (1 : Fin (ℓ + 1)) a]
      exact ha
    have hb := blue_path_of_zero_red (N := ℓ + 1) (by omega) (shiftGraph G a) hn h01
    have hb' : HasBlueMP (shiftGraph G a) ℓ := by simpa using hb
    exact (hasBlueMP_shift_iff G a).mp hb'
  · let f : Fin ℓ → Fin (ℓ + 1) := fun i => ⟨i.val, by have := i.isLt; omega⟩
    have hf : IsCyclicOrdered f := isCyclicOrdered_of_strictMono (by omega) (by
      intro i j hij
      exact hij)
    refine ⟨f, hf, ?_⟩
    intro i
    have hi := i.isLt
    refine ⟨?_, ?_⟩
    · intro h
      have h' := hf.injective h
      have hv := congrArg Fin.val h'
      simp [mpLeft, mpRight] at hv
    · intro h
      apply he
      refine ⟨f (mpLeft i), ?_⟩
      have hh : f (mpRight i) = f (mpLeft i) + 1 := by
        apply Fin.ext
        simp [f, mpLeft, mpRight, Fin.add_def, Nat.mod_eq_of_lt (show i.val + 1 < ℓ + 1 by omega)]
      rw [← hh]
      exact h

theorem base_upper_two (ℓ : ℕ) (hℓ : 3 ≤ ℓ) : UpperBound 2 ℓ := by
  have hb : ramseyBound 2 ℓ = ℓ + 1 := by simp [ramseyBound]; omega
  unfold UpperBound
  rw [hb]
  exact base_k_two ℓ hℓ

#print axioms base_upper_two

end CyclicRamsey
