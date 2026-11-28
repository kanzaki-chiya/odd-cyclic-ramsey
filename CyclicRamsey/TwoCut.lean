module

public import CyclicRamsey.EvenShortRed
public import CyclicRamsey.ForcedRed

@[expose] public section

namespace CyclicRamsey

/-! ### Part 1: Two-cut blue-edge reduction for `k = 4`, all `ℓ ≥ 4` -/

def TwoCutBlueEdgeHyp (L : ℕ) (G : SimpleGraph (Fin (3 * L + 2)))
    (r₀ r₂ : Fin (3 * L + 2) → Fin L) : Prop :=
  (∀ u v : Fin (3 * L + 2), 2 ≤ u.val → u < v → (r₀ v ≤ r₀ u ∨ r₂ v ≤ r₂ u) → G.Adj u v) ∧
  (∀ v : Fin (3 * L + 2), 2 ≤ v.val → (r₀ v).val ≤ 1 → G.Adj ⟨1, by omega⟩ v) ∧
  (∀ v : Fin (3 * L + 2), 2 ≤ v.val → L - 2 ≤ (r₂ v).val → G.Adj ⟨0, by omega⟩ v)

private theorem cyclicDist_zero {N : ℕ} [NeZero N] (x : Fin N) :
    cyclicDist ⟨0, NeZero.pos N⟩ x = x.val := by
  unfold cyclicDist
  have hx := x.isLt
  rw [show x.val + N - 0 = x.val + N by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt hx

private theorem cyclicDist_cut_of_ge {N : ℕ} {M : ℕ} (hM : M < N)
    {x : Fin N} (hx : M ≤ x.val) :
    cyclicDist ⟨M, hM⟩ x = x.val - M := by
  unfold cyclicDist
  have hlt := x.isLt
  rw [show x.val + N - M = (x.val - M) + N by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

private theorem cyclicDist_cut_of_lt {N : ℕ} {M : ℕ} (hM : M < N)
    {x : Fin N} (hx : x.val < M) :
    cyclicDist ⟨M, hM⟩ x = x.val + N - M := by
  unfold cyclicDist
  simp only
  exact Nat.mod_eq_of_lt (by omega)

theorem twoCutBlueEdgeHyp_of_rankCertificate {ℓ : ℕ} (hℓ : 4 ≤ ℓ)
    {G : SimpleGraph (Fin (3 * (ℓ - 1) + 2))}
    {r : Fin (3 * (ℓ - 1) + 2) → Fin (3 * (ℓ - 1) + 2) → Fin (ℓ - 1)}
    (hr : RankCertificate G ℓ r)
    (h01 : Gᶜ.Adj ⟨0, by omega⟩ ⟨1, by omega⟩) :
    TwoCutBlueEdgeHyp (ℓ - 1) G (r ⟨0, by omega⟩) (r ⟨2, by omega⟩) := by
  let N := 3 * (ℓ - 1) + 2
  let c0 : Fin N := ⟨0, by omega⟩
  let c1 : Fin N := ⟨1, by omega⟩
  let c2 : Fin N := ⟨2, by omega⟩
  have hN3 : 2 < N := by omega
  have hr0_1 : 1 ≤ (r c0 c1).val := by
    have hd : cyclicDist c0 c0 < cyclicDist c0 c1 := by
      rw [cyclicDist_zero, cyclicDist_zero]
      change 0 < 1
      omega
    have hlt : r c0 c0 < r c0 c1 := hr c0 c0 c1 hd h01
    change (r c0 c0).val < (r c0 c1).val at hlt
    omega
  have hr2_0 : (r c2 c0).val + 1 < ℓ - 1 := by
    have hd : cyclicDist c2 c0 < cyclicDist c2 c1 := by
      rw [cyclicDist_cut_of_lt hN3 (by change 0 < 2; omega),
        cyclicDist_cut_of_lt hN3 (by change 1 < 2; omega)]
      change 0 + N - 2 < 1 + N - 2
      omega
    have hlt : r c2 c0 < r c2 c1 := hr c2 c0 c1 hd h01
    change (r c2 c0).val < (r c2 c1).val at hlt
    have hbd := (r c2 c1).isLt
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro u v hu huv hle
    classical
    by_contra hna
    have hne : u ≠ v := ne_of_lt huv
    have hblue : Gᶜ.Adj u v := ⟨hne, hna⟩
    rcases hle with h0 | h2
    · have hd : cyclicDist c0 u < cyclicDist c0 v := by
        rw [cyclicDist_zero, cyclicDist_zero]
        exact huv
      exact not_lt_of_ge h0 (hr c0 u v hd hblue)
    · have hv : 2 ≤ v.val := by
        change u.val < v.val at huv
        omega
      have hd : cyclicDist c2 u < cyclicDist c2 v := by
        rw [cyclicDist_cut_of_ge hN3 hu, cyclicDist_cut_of_ge hN3 hv]
        change u.val < v.val at huv
        omega
      exact not_lt_of_ge h2 (hr c2 u v hd hblue)
  · intro v hv hle
    classical
    by_contra hna
    have hne : c1 ≠ v := by
      intro h
      have := congrArg Fin.val h
      change 1 = v.val at this
      omega
    have hblue : Gᶜ.Adj c1 v := ⟨hne, hna⟩
    have hd : cyclicDist c0 c1 < cyclicDist c0 v := by
      rw [cyclicDist_zero, cyclicDist_zero]
      change 1 < v.val
      omega
    have hlt : r c0 c1 < r c0 v := hr c0 c1 v hd hblue
    change (r c0 c1).val < (r c0 v).val at hlt
    dsimp only [c0] at hlt hr0_1
    omega
  · intro v hv hge
    classical
    by_contra hna
    have hne : v ≠ c0 := by
      intro h
      have := congrArg Fin.val h
      change v.val = 0 at this
      omega
    have hblue : Gᶜ.Adj v c0 := ⟨hne, fun hadj => hna hadj.symm⟩
    have hd : cyclicDist c2 v < cyclicDist c2 c0 := by
      rw [cyclicDist_cut_of_ge hN3 hv, cyclicDist_cut_of_lt hN3 (by change 0 < 2; omega)]
      have hvt := v.isLt
      change v.val - 2 < 0 + N - 2
      omega
    have hlt : r c2 v < r c2 c0 := hr c2 v c0 hd hblue
    change (r c2 v).val < (r c2 c0).val at hlt
    dsimp only [c2] at hlt hr2_0
    omega

theorem k_four_of_two_cut_blue_edge (ℓ : ℕ) (hℓ : 4 ≤ ℓ)
    (hcut : ∀ (G : SimpleGraph (Fin (3 * (ℓ - 1) + 2)))
      (r₀ r₂ : Fin (3 * (ℓ - 1) + 2) → Fin (ℓ - 1)),
      TwoCutBlueEdgeHyp (ℓ - 1) G r₀ r₂ → HasRedNM G 4) :
    UpperBound 4 ℓ := by
  intro G
  classical
  by_contra h
  obtain ⟨hred, hblue⟩ := not_or.mp h
  obtain ⟨a, ha⟩ := exists_blue_step_one_of_k_four ℓ hℓ G hred hblue
  let H : SimpleGraph (Fin (ramseyBound 4 ℓ)) := shiftGraph G a
  have hredH : ¬ HasRedNM H 4 := fun h1 => hred ((hasRedNM_shift_iff G a).mp h1)
  have hblueH : ¬ HasBlueMP H ℓ := fun h1 => hblue ((hasBlueMP_shift_iff G a).mp h1)
  have hN2 : 2 < ramseyBound 4 ℓ := by
    have : ramseyBound 4 ℓ = 3 * (ℓ - 1) + 2 := ramseyBound_even 2 ℓ
    omega
  have h01 : Hᶜ.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    have hz : (⟨0, by omega⟩ : Fin (ramseyBound 4 ℓ)) = 0 := Fin.ext rfl
    have ho : (⟨1, by omega⟩ : Fin (ramseyBound 4 ℓ)) = 1 := by
      apply Fin.ext
      change 1 = 1 % ramseyBound 4 ℓ
      exact (Nat.mod_eq_of_lt (by omega)).symm
    rw [hz, ho, SimpleGraph.compl_adj]
    refine ⟨?_, ?_⟩
    · intro h01_eq
      have := congrArg (· + a) h01_eq
      simp only [zero_add] at this
      rw [add_comm (1 : Fin (ramseyBound 4 ℓ)) a] at this
      exact ha.ne this
    · change ¬ G.Adj (0 + a) (1 + a)
      rw [zero_add, add_comm (1 : Fin (ramseyBound 4 ℓ)) a]
      exact ha.2
  obtain ⟨r, hr⟩ := exists_rank_certificate H (by omega) hblueH
  have hhyp := twoCutBlueEdgeHyp_of_rankCertificate hℓ hr h01
  exact hredH (hcut H (r ⟨0, by omega⟩) (r ⟨2, by omega⟩) hhyp)

/-! ### Part 2: Two-cut forced-red graph and antipodal sum/difference potentials -/

def twoCutForcedRed {N L : ℕ} (c₁ c₂ : Fin N)
    (r₁ r₂ : Fin N → Fin L) : SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧
    ((cyclicDist c₁ u < cyclicDist c₁ v ∧ r₁ v ≤ r₁ u) ∨
     (cyclicDist c₁ v < cyclicDist c₁ u ∧ r₁ u ≤ r₁ v) ∨
     (cyclicDist c₂ u < cyclicDist c₂ v ∧ r₂ v ≤ r₂ u) ∨
     (cyclicDist c₂ v < cyclicDist c₂ u ∧ r₂ u ≤ r₂ v))
  symm := by
    constructor
    intro u v h
    obtain ⟨hne, h1 | h2 | h3 | h4⟩ := h
    · exact ⟨hne.symm, Or.inr (Or.inl h1)⟩
    · exact ⟨hne.symm, Or.inl h2⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr h3))⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (Or.inl h4))⟩
  loopless := by
    constructor
    intro u h
    exact h.1 rfl

theorem twoCutForcedRed_le_forcedRed {N L : ℕ} (c₁ c₂ : Fin N)
    (r : Fin N → Fin N → Fin L) :
    twoCutForcedRed c₁ c₂ (r c₁) (r c₂) ≤ forcedRed r := by
  intro u v h
  obtain ⟨hne, h1 | h2 | h3 | h4⟩ := h
  · exact ⟨hne, c₁, Or.inl h1⟩
  · exact ⟨hne, c₁, Or.inr h2⟩
  · exact ⟨hne, c₂, Or.inl h3⟩
  · exact ⟨hne, c₂, Or.inr h4⟩

theorem twoCutForcedRed_le_of_rankCertificate {N ℓ : ℕ}
    {G : SimpleGraph (Fin N)} {r : Fin N → Fin N → Fin (ℓ - 1)}
    (hr : RankCertificate G ℓ r) (c₁ c₂ : Fin N) :
    twoCutForcedRed c₁ c₂ (r c₁) (r c₂) ≤ G :=
  le_trans (twoCutForcedRed_le_forcedRed c₁ c₂ r) (forcedRed_le hr)

def antipodalForcedRed {N L : ℕ} [NeZero N]
    (r₀ rM : Fin N → Fin L) : SimpleGraph (Fin N) :=
  twoCutForcedRed ⟨0, NeZero.pos N⟩ ⟨N / 2, Nat.div_lt_self (NeZero.pos N) (by decide)⟩ r₀ rM

theorem antipodalForcedRed_le_forcedRed {N L : ℕ} [NeZero N]
    (r : Fin N → Fin N → Fin L) :
    antipodalForcedRed (r ⟨0, NeZero.pos N⟩)
      (r ⟨N / 2, Nat.div_lt_self (NeZero.pos N) (by decide)⟩) ≤ forcedRed r :=
  twoCutForcedRed_le_forcedRed _ _ r

theorem twoCut_sum_potential_left {N L M : ℕ} [NeZero N] (hM : M < N)
    {r₀ rM : Fin N → Fin L} {u v : Fin N}
    (huv : u < v) (hvM : v.val < M)
    (hblue : (twoCutForcedRed ⟨0, NeZero.pos N⟩ ⟨M, hM⟩ r₀ rM)ᶜ.Adj u v) :
    (r₀ u).val + (rM u).val + 2 ≤ (r₀ v).val + (rM v).val := by
  have huM : u.val < M := by
    change u.val < v.val at huv
    omega
  have hd0 : cyclicDist ⟨0, NeZero.pos N⟩ u < cyclicDist ⟨0, NeZero.pos N⟩ v := by
    rw [cyclicDist_zero, cyclicDist_zero]
    exact huv
  have hdM : cyclicDist ⟨M, hM⟩ u < cyclicDist ⟨M, hM⟩ v := by
    rw [cyclicDist_cut_of_lt hM huM, cyclicDist_cut_of_lt hM hvM]
    change u.val < v.val at huv
    omega
  have h1 : (r₀ u).val < (r₀ v).val := by
    by_contra hge
    exact hblue.2 ⟨hblue.1, Or.inl ⟨hd0, by show (r₀ v).val ≤ (r₀ u).val; omega⟩⟩
  have h2 : (rM u).val < (rM v).val := by
    by_contra hge
    exact hblue.2 ⟨hblue.1, Or.inr (Or.inr (Or.inl ⟨hdM, by show (rM v).val ≤ (rM u).val; omega⟩))⟩
  omega

theorem twoCut_sum_potential_right {N L M : ℕ} [NeZero N] (hM : M < N)
    {r₀ rM : Fin N → Fin L} {u v : Fin N}
    (hMu : M ≤ u.val) (huv : u < v)
    (hblue : (twoCutForcedRed ⟨0, NeZero.pos N⟩ ⟨M, hM⟩ r₀ rM)ᶜ.Adj u v) :
    (r₀ u).val + (rM u).val + 2 ≤ (r₀ v).val + (rM v).val := by
  have hMv : M ≤ v.val := by
    change u.val < v.val at huv
    omega
  have hd0 : cyclicDist ⟨0, NeZero.pos N⟩ u < cyclicDist ⟨0, NeZero.pos N⟩ v := by
    rw [cyclicDist_zero, cyclicDist_zero]
    exact huv
  have hdM : cyclicDist ⟨M, hM⟩ u < cyclicDist ⟨M, hM⟩ v := by
    rw [cyclicDist_cut_of_ge hM hMu, cyclicDist_cut_of_ge hM hMv]
    change u.val < v.val at huv
    omega
  have h1 : (r₀ u).val < (r₀ v).val := by
    by_contra hge
    exact hblue.2 ⟨hblue.1, Or.inl ⟨hd0, by show (r₀ v).val ≤ (r₀ u).val; omega⟩⟩
  have h2 : (rM u).val < (rM v).val := by
    by_contra hge
    exact hblue.2 ⟨hblue.1, Or.inr (Or.inr (Or.inl ⟨hdM, by show (rM v).val ≤ (rM u).val; omega⟩))⟩
  omega

theorem twoCut_diff_potential_cross {N L M : ℕ} [NeZero N] (hM : M < N)
    {r₀ rM : Fin N → Fin L} {a b : Fin N}
    (haM : a.val < M) (hMb : M ≤ b.val)
    (hblue : (twoCutForcedRed ⟨0, NeZero.pos N⟩ ⟨M, hM⟩ r₀ rM)ᶜ.Adj a b) :
    (r₀ a).val + (rM b).val + 2 ≤ (r₀ b).val + (rM a).val := by
  have hd0 : cyclicDist ⟨0, NeZero.pos N⟩ a < cyclicDist ⟨0, NeZero.pos N⟩ b := by
    rw [cyclicDist_zero, cyclicDist_zero]
    omega
  have hdM : cyclicDist ⟨M, hM⟩ b < cyclicDist ⟨M, hM⟩ a := by
    rw [cyclicDist_cut_of_ge hM hMb, cyclicDist_cut_of_lt hM haM]
    have hb := b.isLt
    omega
  have h1 : (r₀ a).val < (r₀ b).val := by
    by_contra hge
    exact hblue.2 ⟨hblue.1, Or.inl ⟨hd0, by show (r₀ b).val ≤ (r₀ a).val; omega⟩⟩
  have h2 : (rM b).val < (rM a).val := by
    by_contra hge
    exact hblue.2 ⟨hblue.1,
      Or.inr (Or.inr (Or.inr ⟨hdM, by show (rM a).val ≤ (rM b).val; omega⟩))⟩
  omega

theorem antipodal_sum_potential_left {N ℓ : ℕ} [NeZero N]
    {G : SimpleGraph (Fin N)} {r : Fin N → Fin N → Fin (ℓ - 1)}
    (hr : RankCertificate G ℓ r) {u v : Fin N}
    (huv : u < v) (hvM : v.val < N / 2) (hblue : Gᶜ.Adj u v) :
    (r ⟨0, NeZero.pos N⟩ u).val +
      (r ⟨N / 2, Nat.div_lt_self (NeZero.pos N) (by decide)⟩ u).val + 2 ≤
    (r ⟨0, NeZero.pos N⟩ v).val +
      (r ⟨N / 2, Nat.div_lt_self (NeZero.pos N) (by decide)⟩ v).val := by
  have hle := twoCutForcedRed_le_of_rankCertificate hr
    ⟨0, NeZero.pos N⟩ ⟨N / 2, Nat.div_lt_self (NeZero.pos N) (by decide)⟩
  exact twoCut_sum_potential_left (Nat.div_lt_self (NeZero.pos N) (by decide))
    huv hvM ⟨hblue.1, fun hadj => hblue.2 (hle hadj)⟩

theorem antipodal_sum_potential_right {N ℓ : ℕ} [NeZero N]
    {G : SimpleGraph (Fin N)} {r : Fin N → Fin N → Fin (ℓ - 1)}
    (hr : RankCertificate G ℓ r) {u v : Fin N}
    (hMu : N / 2 ≤ u.val) (huv : u < v) (hblue : Gᶜ.Adj u v) :
    (r ⟨0, NeZero.pos N⟩ u).val +
      (r ⟨N / 2, Nat.div_lt_self (NeZero.pos N) (by decide)⟩ u).val + 2 ≤
    (r ⟨0, NeZero.pos N⟩ v).val +
      (r ⟨N / 2, Nat.div_lt_self (NeZero.pos N) (by decide)⟩ v).val := by
  have hle := twoCutForcedRed_le_of_rankCertificate hr
    ⟨0, NeZero.pos N⟩ ⟨N / 2, Nat.div_lt_self (NeZero.pos N) (by decide)⟩
  exact twoCut_sum_potential_right (Nat.div_lt_self (NeZero.pos N) (by decide))
    hMu huv ⟨hblue.1, fun hadj => hblue.2 (hle hadj)⟩

theorem antipodal_diff_potential_cross {N ℓ : ℕ} [NeZero N]
    {G : SimpleGraph (Fin N)} {r : Fin N → Fin N → Fin (ℓ - 1)}
    (hr : RankCertificate G ℓ r) {a b : Fin N}
    (haM : a.val < N / 2) (hMb : N / 2 ≤ b.val) (hblue : Gᶜ.Adj a b) :
    (r ⟨0, NeZero.pos N⟩ a).val +
      (r ⟨N / 2, Nat.div_lt_self (NeZero.pos N) (by decide)⟩ b).val + 2 ≤
    (r ⟨0, NeZero.pos N⟩ b).val +
      (r ⟨N / 2, Nat.div_lt_self (NeZero.pos N) (by decide)⟩ a).val := by
  have hle := twoCutForcedRed_le_of_rankCertificate hr
    ⟨0, NeZero.pos N⟩ ⟨N / 2, Nat.div_lt_self (NeZero.pos N) (by decide)⟩
  exact twoCut_diff_potential_cross (Nat.div_lt_self (NeZero.pos N) (by decide))
    haM hMb ⟨hblue.1, fun hadj => hblue.2 (hle hadj)⟩

end CyclicRamsey
