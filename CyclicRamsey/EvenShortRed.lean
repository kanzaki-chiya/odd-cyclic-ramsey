module

public import CyclicRamsey.BaseCases
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Ring

@[expose] public section

namespace CyclicRamsey

instance instNeZeroRamseyBound (k ℓ : ℕ) : NeZero (ramseyBound k ℓ) := by
  unfold ramseyBound
  split_ifs <;> exact ⟨by omega⟩

private theorem fin_ofNat_add {N : ℕ} [NeZero N] (a b : ℕ) :
    Fin.ofNat N a + Fin.ofNat N b = Fin.ofNat N (a + b) := by
  apply Fin.ext
  change (a % N + b % N) % N = (a + b) % N
  simp [Nat.add_mod]

private theorem cyclicDist_add_rev {N : ℕ} [NeZero N] {a b : Fin N} (hab : a ≠ b) :
    cyclicDist a b + cyclicDist b a = N := by
  rw [cyclicDist_eq_sub, cyclicDist_eq_sub]
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hpos : 0 < (b - a).val := by
    have : (b - a).val ≠ 0 := fun h => hne (Fin.ext h)
    omega
  have hba : a - b = -(b - a) := by abel
  rw [hba]
  have h0 : ((b - a) + -(b - a)).val = 0 := by simp
  rw [Fin.val_add] at h0
  have h1 := (b - a).isLt
  have h2 := (-(b - a)).isLt
  have hpos2 : 0 < (-(b - a)).val := by
    have hne2 : -(b - a) ≠ 0 := neg_ne_zero.mpr hne
    have : (-(b - a)).val ≠ 0 := fun h => hne2 (Fin.ext h)
    omega
  by_cases hltN : (b - a).val + (-(b - a)).val < N
  · rw [Nat.mod_eq_of_lt hltN] at h0
    omega
  · have hmod : ((b - a).val + (-(b - a)).val) % N =
        (b - a).val + (-(b - a)).val - N := by
      have heq : (b - a).val + (-(b - a)).val =
          ((b - a).val + (-(b - a)).val - N) + N := by omega
      conv_lhs => rw [heq]
      rw [Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod] at h0
    omega

private theorem cyclicDist_sub_of_le {N : ℕ} [NeZero N] {o x y : Fin N}
    (hle : cyclicDist o x ≤ cyclicDist o y) :
    cyclicDist x y = cyclicDist o y - cyclicDist o x := by
  simp only [cyclicDist_eq_sub] at hle ⊢
  have hsub : y - x = (y - o) - (x - o) := by abel
  rw [hsub]
  exact Fin.sub_val_of_le hle

/-! ### Step 1: No two red distance-`d` arcs are disjoint -/

theorem no_disjoint_red_d_arcs {m N : ℕ} [NeZero N] (hm : 1 ≤ m)
    (hN : 4 * m ≤ N) (G : SimpleGraph (Fin N))
    (hshort : ∀ a : Fin N, ∀ j : ℕ, j < m - 1 →
      G.Adj (a + Fin.ofNat N (j + 1)) (a + Fin.ofNat N (2 * m - 1 - 1 - j)))
    (hno : ¬ HasRedNM G (2 * m))
    {a b : Fin N}
    (ha : G.Adj a (a + Fin.ofNat N (2 * m - 1)))
    (hb : G.Adj b (b + Fin.ofNat N (2 * m - 1))) :
    cyclicDist a b ≤ 2 * m - 1 ∨ cyclicDist b a ≤ 2 * m - 1 := by
  by_contra h
  have hab : 2 * m - 1 < cyclicDist a b := by
    have : ¬ cyclicDist a b ≤ 2 * m - 1 := fun h1 => h (Or.inl h1)
    omega
  have hba : 2 * m - 1 < cyclicDist b a := by
    have : ¬ cyclicDist b a ≤ 2 * m - 1 := fun h1 => h (Or.inr h1)
    omega
  have hab_ne : a ≠ b := by
    rintro rfl
    have h0 : cyclicDist a a = 0 := by
      rw [cyclicDist_eq_sub, sub_self]
      rfl
    omega
  have hsum := cyclicDist_add_rev hab_ne
  let c : Fin N := b - a
  have hc_val : c.val = cyclicDist a b := (cyclicDist_eq_sub a b).symm
  have hc_lo : 2 * m - 1 < c.val := by omega
  have hc_hi : c.val + (2 * m - 1) < N := by omega
  let s : Fin N := a + Fin.ofNat N m
  let H : SimpleGraph (Fin N) := shiftGraph G s
  let f : Fin (2 * (2 * m)) → Fin N := fun i =>
    if h1 : i.val < m then
      ⟨i.val, by omega⟩
    else if h2 : i.val < 3 * m then
      ⟨(c.val - m) + (i.val - m), by omega⟩
    else
      ⟨(N - m) + (i.val - 3 * m), by have := i.isLt; omega⟩
  have hf_mono : StrictMono f := by
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    change i.val < j.val at hij
    change (f i).val < (f j).val
    dsimp only [f]
    split_ifs <;> simp only <;> omega
  have hshift_add (k : ℕ) (hk : k < N) :
      (⟨k, hk⟩ : Fin N) + s = a + Fin.ofNat N (k + m) := by
    have hkf : (⟨k, hk⟩ : Fin N) = Fin.ofNat N k := by
      apply Fin.ext
      change k = k % N
      exact (Nat.mod_eq_of_lt hk).symm
    rw [hkf]
    dsimp only [s]
    rw [← fin_ofNat_add]
    abel
  have hshift_sub (k : ℕ) (hk : k < m) :
      (⟨(N - m) + k, by omega⟩ : Fin N) + s = a + Fin.ofNat N k := by
    rw [hshift_add ((N - m) + k) (by omega)]
    congr 1
    apply Fin.ext
    change ((N - m) + k + m) % N = k % N
    rw [show (N - m) + k + m = k + N by omega, Nat.add_mod_right]
  have hshift_b (k : ℕ) (hk : k < 2 * m) :
      (⟨(c.val - m) + k, by omega⟩ : Fin N) + s = b + Fin.ofNat N k := by
    rw [hshift_add ((c.val - m) + k) (by omega)]
    have hck : Fin.ofNat N ((c.val - m) + k + m) = c + Fin.ofNat N k := by
      apply Fin.ext
      change ((c.val - m) + k + m) % N = (c.val + k % N) % N
      rw [show (c.val - m) + k + m = c.val + k by omega, Nat.add_mod_mod]
    rw [hck]
    dsimp only [c]
    abel
  have hnmH : HasRedNM H (2 * m) := by
    refine ⟨f, isCyclicOrdered_of_strictMono (by omega) hf_mono, ?_⟩
    intro i
    have hi := i.isLt
    change G.Adj (f (nmLeft i) + s) (f (nmRight i) + s)
    by_cases hlt : i.val < m
    · have hL : f (nmLeft i) = ⟨i.val, by omega⟩ := by
        simp [f, nmLeft, hlt]
      have hR : f (nmRight i) = ⟨(N - m) + (m - 1 - i.val), by omega⟩ := by
        have h1 : ¬ (2 * (2 * m) - 1 - i.val < m) := by omega
        have h2 : ¬ (2 * (2 * m) - 1 - i.val < 3 * m) := by omega
        dsimp only [f, nmRight]
        rw [dite_eq_right h1, dite_eq_right h2]
        apply Fin.ext
        simp only
        omega
      rw [hL, hR, hshift_add i.val (by omega), hshift_sub (m - 1 - i.val) (by omega)]
      by_cases hlast : i.val = m - 1
      · have h1 : i.val + m = 2 * m - 1 := by omega
        have h2 : m - 1 - i.val = 0 := by omega
        rw [h1, h2]
        simpa using ha.symm
      · let j : ℕ := m - 2 - i.val
        have hj : j < m - 1 := by omega
        have h1 : j + 1 = m - 1 - i.val := by omega
        have h2 : 2 * m - 1 - 1 - j = i.val + m := by omega
        have hadj := hshort a j hj
        rw [h1, h2] at hadj
        exact hadj.symm
    · let r : ℕ := i.val - m
      have hr : r < m := by omega
      have hL : f (nmLeft i) = ⟨(c.val - m) + r, by omega⟩ := by
        have h1 : ¬ (i.val < m) := hlt
        have h2 : i.val < 3 * m := by omega
        dsimp only [f, nmLeft]
        rw [dite_eq_right h1, dite_eq_left h2]
      have hR : f (nmRight i) = ⟨(c.val - m) + (2 * m - 1 - r), by omega⟩ := by
        have h1 : ¬ (2 * (2 * m) - 1 - i.val < m) := by omega
        have h2 : 2 * (2 * m) - 1 - i.val < 3 * m := by omega
        dsimp only [f, nmRight]
        rw [dite_eq_right h1, dite_eq_left h2]
        apply Fin.ext
        simp only
        omega
      rw [hL, hR, hshift_b r (by omega), hshift_b (2 * m - 1 - r) (by omega)]
      by_cases hr0 : r = 0
      · rw [hr0]
        simpa using hb
      · let j : ℕ := r - 1
        have hj : j < m - 1 := by omega
        have h1 : j + 1 = r := by omega
        have h2 : 2 * m - 1 - 1 - j = 2 * m - 1 - r := by omega
        have hadj := hshort b j hj
        rw [h1, h2] at hadj
        exact hadj
  exact hno ((hasRedNM_shift_iff G s).mp hnmH)

/-! ### Step 2: Circular Helly property (`N > 3 * d`) -/

theorem exists_window_of_pairwise_close {N d : ℕ} [NeZero N] (hN : 3 * d < N)
    (S : Finset (Fin N))
    (hclose : ∀ a ∈ S, ∀ b ∈ S, cyclicDist a b ≤ d ∨ cyclicDist b a ≤ d) :
    ∃ s : Fin N, ∀ x ∈ S, cyclicDist s x ≤ d := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨0, fun _ hx => absurd hx (Finset.notMem_empty _)⟩
  obtain ⟨a₀, ha₀⟩ := hS
  have hS_ne : S.Nonempty := ⟨a₀, ha₀⟩
  let o : Fin N := a₀ - Fin.ofNat N d
  let φ : Fin N → ℕ := fun x => cyclicDist o x
  have hd_val : (Fin.ofNat N d).val = d := Nat.mod_eq_of_lt (by omega)
  have hφ_le : ∀ x ∈ S, cyclicDist o x ≤ 2 * d := by
    intro x hx
    rw [cyclicDist_eq_sub]
    rcases hclose a₀ ha₀ x hx with h1 | h2
    · rw [cyclicDist_eq_sub] at h1
      have hxo : x - o = (x - a₀) + Fin.ofNat N d := by dsimp only [o]; abel
      rw [hxo, Fin.val_add, hd_val, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [cyclicDist_eq_sub] at h2
      have hxo : x - o = Fin.ofNat N d - (a₀ - x) := by dsimp only [o]; abel
      have hle : a₀ - x ≤ Fin.ofNat N d := by
        change (a₀ - x).val ≤ (Fin.ofNat N d).val
        omega
      rw [hxo, Fin.sub_val_of_le hle, hd_val]
      omega
  obtain ⟨s, hsS, hs_min⟩ := Finset.exists_min_image S φ hS_ne
  obtain ⟨t, htS, ht_max⟩ := Finset.exists_max_image S φ hS_ne
  have hst_le_2d : cyclicDist s t ≤ 2 * d := by
    have hmin_t : cyclicDist o s ≤ cyclicDist o t := hs_min t htS
    rw [cyclicDist_sub_of_le hmin_t]
    have := hφ_le t htS
    omega
  have hst_le_d : cyclicDist s t ≤ d := by
    by_cases hst : s = t
    · subst hst
      rw [cyclicDist_eq_sub, sub_self]
      exact Nat.zero_le d
    · have hsum := cyclicDist_add_rev hst
      have hts_gt : d < cyclicDist t s := by omega
      rcases hclose s hsS t htS with h1 | h2
      · exact h1
      · omega
  refine ⟨s, fun x hx => ?_⟩
  have hmin_x : cyclicDist o s ≤ cyclicDist o x := hs_min x hx
  have hmin_t : cyclicDist o s ≤ cyclicDist o t := hs_min t htS
  have hmax_x : cyclicDist o x ≤ cyclicDist o t := ht_max x hx
  rw [cyclicDist_sub_of_le hmin_x]
  have hst_eq := cyclicDist_sub_of_le hmin_t
  omega

/-! ### Step 3: Explicit blue `MP_ℓ` construction and main theorem -/

theorem even_all_odd_short_red_aux (m ℓ : ℕ) (hm : 1 ≤ m) (hℓ : 4 ≤ ℓ)
    (G : SimpleGraph (Fin ((2 * m - 1) * (ℓ - 1) + 2)))
    (hshort : ∀ a : Fin ((2 * m - 1) * (ℓ - 1) + 2), ∀ j : ℕ, j < m - 1 →
      G.Adj (a + Fin.ofNat ((2 * m - 1) * (ℓ - 1) + 2) (j + 1))
        (a + Fin.ofNat ((2 * m - 1) * (ℓ - 1) + 2) (2 * m - 1 - 1 - j))) :
    HasRedNM G (2 * m) ∨ HasBlueMP G ℓ := by
  classical
  by_cases hred : HasRedNM G (2 * m)
  · exact Or.inl hred
  right
  let d := 2 * m - 1
  let N := d * (ℓ - 1) + 2
  have hd_pos : 1 ≤ d := by omega
  have hN3d : 3 * d + 2 ≤ N := by
    have hmul : d * 3 ≤ d * (ℓ - 1) := Nat.mul_le_mul_left d (by omega)
    omega
  have hN4m : 4 * m ≤ N := by omega
  let S : Finset (Fin N) := Finset.univ.filter (fun a => G.Adj a (a + Fin.ofNat N d))
  have hclose : ∀ a ∈ S, ∀ b ∈ S, cyclicDist a b ≤ d ∨ cyclicDist b a ≤ d := by
    intro a ha b hb
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact no_disjoint_red_d_arcs hm hN4m G hshort hred ha hb
  obtain ⟨s, hs⟩ := exists_window_of_pairwise_close (by omega : 3 * d < N) S hclose
  let H : SimpleGraph (Fin N) := shiftGraph G s
  have hH_window : ∀ x : Fin N, H.Adj x (x + Fin.ofNat N d) → x.val ≤ d := by
    intro x hx
    have hx' : G.Adj (x + s) ((x + Fin.ofNat N d) + s) := hx
    have hcomm : (x + Fin.ofNat N d) + s = (x + s) + Fin.ofNat N d := by abel
    have hxG : G.Adj (x + s) ((x + s) + Fin.ofNat N d) := hcomm ▸ hx'
    have hmem : x + s ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hxG
    have hdist := hs (x + s) hmem
    rw [cyclicDist_eq_sub, add_sub_cancel_right] at hdist
    exact hdist
  let g : Fin ℓ → Fin N := fun i => Fin.ofNat N (d + 1 + i.val * d)
  have hg_dist (i : Fin ℓ) : cyclicDist (g ⟨0, by omega⟩) (g i) = i.val * d := by
    rw [cyclicDist_eq_sub]
    have h0 : g ⟨0, by omega⟩ = Fin.ofNat N (d + 1) := by
      simp [g]
    have hsub : g i - g ⟨0, by omega⟩ = Fin.ofNat N (i.val * d) := by
      rw [h0]
      dsimp only [g]
      rw [← fin_ofNat_add, add_sub_cancel_left]
    rw [hsub]
    have hlt : i.val * d < N := by
      have hi : i.val ≤ ℓ - 1 := by have := i.isLt; omega
      have hmul : i.val * d ≤ (ℓ - 1) * d := Nat.mul_le_mul_right d hi
      have hcomm : (ℓ - 1) * d = d * (ℓ - 1) := Nat.mul_comm _ _
      omega
    exact Nat.mod_eq_of_lt hlt
  have hg_ord : IsCyclicOrdered g := by
    refine ⟨by omega, ?_⟩
    intro i j hij
    change cyclicDist (g ⟨0, by omega⟩) (g i) < cyclicDist (g ⟨0, by omega⟩) (g j)
    rw [hg_dist, hg_dist]
    exact Nat.mul_lt_mul_of_pos_right hij (by omega)
  have hblueH : HasBlueMP H ℓ := by
    refine ⟨g, hg_ord, ?_⟩
    intro i
    have hi : i.val < ℓ - 1 := i.isLt
    have hstep : g (mpRight i) = g (mpLeft i) + Fin.ofNat N d := by
      dsimp only [g, mpLeft, mpRight]
      rw [fin_ofNat_add]
      congr 1
      ring
    have hleft_lt : d + 1 + i.val * d < N := by
      have hi2 : i.val + 1 ≤ ℓ - 1 := by omega
      have hmul : (i.val + 1) * d ≤ (ℓ - 1) * d := Nat.mul_le_mul_right d hi2
      have hcomm : (ℓ - 1) * d = d * (ℓ - 1) := Nat.mul_comm _ _
      have hexp : (i.val + 1) * d = i.val * d + d := by ring
      omega
    have hleft_val : (g (mpLeft i)).val = d + 1 + i.val * d :=
      Nat.mod_eq_of_lt hleft_lt
    rw [SimpleGraph.compl_adj, hstep]
    refine ⟨?_, ?_⟩
    · intro heq
      have hzero : Fin.ofNat N d = 0 := by
        have := congrArg (· - g (mpLeft i)) heq
        simpa using this.symm
      have hv := congrArg Fin.val hzero
      change d % N = 0 at hv
      rw [Nat.mod_eq_of_lt (by omega)] at hv
      omega
    · intro hadj
      have hle := hH_window (g (mpLeft i)) hadj
      omega
  exact (hasBlueMP_shift_iff G s).mp hblueH

private theorem even_all_odd_short_red_of_eq {m ℓ N : ℕ} [NeZero N]
    (hm : 1 ≤ m) (hℓ : 4 ≤ ℓ) (hN : N = (2 * m - 1) * (ℓ - 1) + 2)
    (G : SimpleGraph (Fin N))
    (hshort : ∀ a : Fin N, ∀ j : ℕ, j < m - 1 →
      G.Adj (a + Fin.ofNat N (j + 1)) (a + Fin.ofNat N (2 * m - 1 - 1 - j))) :
    HasRedNM G (2 * m) ∨ HasBlueMP G ℓ := by
  subst hN
  exact even_all_odd_short_red_aux m ℓ hm hℓ G hshort

theorem even_all_odd_short_red (m ℓ : ℕ) (hm : 1 ≤ m) (hℓ : 4 ≤ ℓ)
    (G : SimpleGraph (Fin (ramseyBound (2 * m) ℓ)))
    (hshort : ∀ a : Fin (ramseyBound (2 * m) ℓ), ∀ j : ℕ, j < m - 1 →
      G.Adj (a + Fin.ofNat (ramseyBound (2 * m) ℓ) (j + 1))
        (a + Fin.ofNat (ramseyBound (2 * m) ℓ) (2 * m - 1 - 1 - j))) :
    HasRedNM G (2 * m) ∨ HasBlueMP G ℓ :=
  even_all_odd_short_red_of_eq hm hℓ (ramseyBound_even m ℓ) G hshort

theorem k_four_of_all_step_one_red (ℓ : ℕ) (hℓ : 4 ≤ ℓ)
    (G : SimpleGraph (Fin (ramseyBound 4 ℓ)))
    (hstep : ∀ a : Fin (ramseyBound 4 ℓ), G.Adj a (a + 1)) :
    HasRedNM G 4 ∨ HasBlueMP G ℓ := by
  refine even_all_odd_short_red 2 ℓ (by omega) hℓ G ?_
  intro a j hj
  have hj0 : j = 0 := by omega
  subst hj0
  have h1 : Fin.ofNat (ramseyBound 4 ℓ) 1 = (1 : Fin (ramseyBound 4 ℓ)) := rfl
  have h2 : Fin.ofNat (ramseyBound 4 ℓ) 2 = (1 : Fin (ramseyBound 4 ℓ)) + 1 := by
    have hN2 : 2 < ramseyBound 4 ℓ := by
      have : ramseyBound 4 ℓ = 3 * (ℓ - 1) + 2 := ramseyBound_even 2 ℓ
      omega
    apply Fin.ext
    change 2 % ramseyBound 4 ℓ = (1 % ramseyBound 4 ℓ + 1 % ramseyBound 4 ℓ) % ramseyBound 4 ℓ
    rw [Nat.mod_eq_of_lt (show 1 < ramseyBound 4 ℓ by omega), Nat.mod_eq_of_lt hN2]
  change G.Adj (a + Fin.ofNat (ramseyBound 4 ℓ) 1) (a + Fin.ofNat (ramseyBound 4 ℓ) 2)
  rw [h1, h2, ← add_assoc]
  exact hstep (a + 1)

theorem exists_blue_step_one_of_k_four (ℓ : ℕ) (hℓ : 4 ≤ ℓ)
    (G : SimpleGraph (Fin (ramseyBound 4 ℓ)))
    (hred : ¬ HasRedNM G 4) (hblue : ¬ HasBlueMP G ℓ) :
    ∃ a : Fin (ramseyBound 4 ℓ), Gᶜ.Adj a (a + 1) := by
  classical
  have hnot : ¬ ∀ a : Fin (ramseyBound 4 ℓ), G.Adj a (a + 1) := fun hall =>
    (k_four_of_all_step_one_red ℓ hℓ G hall).elim hred hblue
  by_contra hnone
  apply hnot
  intro a
  by_contra hna
  apply hnone
  refine ⟨a, ?_, hna⟩
  intro heq
  have hzero : (1 : Fin (ramseyBound 4 ℓ)) = 0 := by
    have := congrArg (· - a) heq
    simpa using this.symm
  have hv := congrArg Fin.val hzero
  have hN2 : 2 ≤ ramseyBound 4 ℓ := by
    have : ramseyBound 4 ℓ = 3 * (ℓ - 1) + 2 := ramseyBound_even 2 ℓ
    omega
  change 1 % ramseyBound 4 ℓ = 0 at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

end CyclicRamsey
