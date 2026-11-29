module

public import CyclicRamsey.ForcedRed
public import CyclicRamsey.SingleCut
public import CyclicRamsey.SingleCutOdd

@[expose] public section

namespace CyclicRamsey

/-! ### Part 1: General 3-Cut Forced-Red Graph & Equidistant 3-Cut Specialization -/

/-- The forced-red subgraph determined by three cuts `c₀, c₁, c₂` and their rank functions
`r₀, r₁, r₂ : Fin N → Fin L`. -/
def threeCutForcedRed {N L : ℕ} (c₀ c₁ c₂ : Fin N)
    (r₀ r₁ r₂ : Fin N → Fin L) : SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧
    ((cyclicDist c₀ u < cyclicDist c₀ v ∧ r₀ v ≤ r₀ u) ∨
     (cyclicDist c₀ v < cyclicDist c₀ u ∧ r₀ u ≤ r₀ v) ∨
     (cyclicDist c₁ u < cyclicDist c₁ v ∧ r₁ v ≤ r₁ u) ∨
     (cyclicDist c₁ v < cyclicDist c₁ u ∧ r₁ u ≤ r₁ v) ∨
     (cyclicDist c₂ u < cyclicDist c₂ v ∧ r₂ v ≤ r₂ u) ∨
     (cyclicDist c₂ v < cyclicDist c₂ u ∧ r₂ u ≤ r₂ v))
  symm := by
    constructor
    intro u v h
    obtain ⟨hne, h1 | h2 | h3 | h4 | h5 | h6⟩ := h
    · exact ⟨hne.symm, Or.inr (Or.inl h1)⟩
    · exact ⟨hne.symm, Or.inl h2⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr (Or.inl h3)))⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (Or.inl h4))⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5))))⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))⟩
  loopless := by
    constructor
    intro u h
    exact h.1 rfl

theorem threeCutForcedRed_le_forcedRed {N L : ℕ} (c₀ c₁ c₂ : Fin N)
    (r : Fin N → Fin N → Fin L) :
    threeCutForcedRed c₀ c₁ c₂ (r c₀) (r c₁) (r c₂) ≤ forcedRed r := by
  intro u v h
  obtain ⟨hne, h1 | h2 | h3 | h4 | h5 | h6⟩ := h
  · exact ⟨hne, c₀, Or.inl h1⟩
  · exact ⟨hne, c₀, Or.inr h2⟩
  · exact ⟨hne, c₁, Or.inl h3⟩
  · exact ⟨hne, c₁, Or.inr h4⟩
  · exact ⟨hne, c₂, Or.inl h5⟩
  · exact ⟨hne, c₂, Or.inr h6⟩

theorem threeCutForcedRed_le_of_rankCertificate {N ℓ : ℕ}
    {G : SimpleGraph (Fin N)} {r : Fin N → Fin N → Fin (ℓ - 1)}
    (hr : RankCertificate G ℓ r) (c₀ c₁ c₂ : Fin N) :
    threeCutForcedRed c₀ c₁ c₂ (r c₀) (r c₁) (r c₂) ≤ G :=
  le_trans (threeCutForcedRed_le_forcedRed c₀ c₁ c₂ r) (forcedRed_le hr)

/-- Equidistant 3-cut vertices `0`, `N / 3`, `2 * N / 3` on `Fin N` (`3 ≤ N`). -/
def equiCut0 (N : ℕ) (hN : 3 ≤ N) : Fin N := ⟨0, by omega⟩
def equiCut1 (N : ℕ) (hN : 3 ≤ N) : Fin N := ⟨N / 3, by omega⟩
def equiCut2 (N : ℕ) (hN : 3 ≤ N) : Fin N := ⟨2 * N / 3, by omega⟩

/-- The equidistant 3-cut forced-red graph using cuts `0`, `N / 3`, `2 * N / 3`. -/
def equidistantThreeCutRed {N L : ℕ} (hN : 3 ≤ N)
    (r₀ r₁ r₂ : Fin N → Fin L) : SimpleGraph (Fin N) :=
  threeCutForcedRed (equiCut0 N hN) (equiCut1 N hN) (equiCut2 N hN) r₀ r₁ r₂

theorem equidistantThreeCutRed_le_forcedRed {N L : ℕ} (hN : 3 ≤ N)
    (r : Fin N → Fin N → Fin L) :
    equidistantThreeCutRed hN (r (equiCut0 N hN)) (r (equiCut1 N hN)) (r (equiCut2 N hN)) ≤
      forcedRed r :=
  threeCutForcedRed_le_forcedRed _ _ _ r

theorem equidistantThreeCutRed_le_of_rankCertificate {N ℓ : ℕ} (hN : 3 ≤ N)
    {G : SimpleGraph (Fin N)} {r : Fin N → Fin N → Fin (ℓ - 1)}
    (hr : RankCertificate G ℓ r) :
    equidistantThreeCutRed hN (r (equiCut0 N hN)) (r (equiCut1 N hN)) (r (equiCut2 N hN)) ≤ G :=
  threeCutForcedRed_le_of_rankCertificate hr _ _ _

/-! ### Part 2: Cyclic 3-Block Partition `(A, B, C)` and Block-Local Rank Triples -/

private theorem cyclicDist_zero' {N : ℕ} (hN : 0 < N) (x : Fin N) :
    cyclicDist ⟨0, hN⟩ x = x.val := by
  unfold cyclicDist
  have hx := x.isLt
  rw [show x.val + N - 0 = x.val + N by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt hx

private theorem cyclicDist_cut_of_ge' {N M : ℕ} (hM : M < N)
    {x : Fin N} (hx : M ≤ x.val) :
    cyclicDist ⟨M, hM⟩ x = x.val - M := by
  unfold cyclicDist
  have hlt := x.isLt
  rw [show x.val + N - M = (x.val - M) + N by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

private theorem cyclicDist_cut_of_lt' {N M : ℕ} (hM : M < N)
    {x : Fin N} (hx : x.val < M) :
    cyclicDist ⟨M, hM⟩ x = x.val + N - M := by
  unfold cyclicDist
  simp only
  exact Nat.mod_eq_of_lt (by omega)

/-- The three cyclic blocks induced by cuts `0 ≤ c₁ ≤ c₂ < N`:
`A = [0, c₁)`, `B = [c₁, c₂)`, `C = [c₂, N)`. -/
inductive ThreeBlock where
  | A | B | C
  deriving DecidableEq

/-- Block membership of vertex index `x` relative to cuts `c₁, c₂`. -/
def blockOf (c₁ c₂ x : ℕ) : ThreeBlock :=
  if x < c₁ then .A else if x < c₂ then .B else .C

/-- Cyclic successor block `A → B → C → A`. -/
def nextBlock : ThreeBlock → ThreeBlock
  | .A => .B
  | .B => .C
  | .C => .A

/-- Block-local rank triple `(own, prev, next)` for vertex `x` under cuts `0, c₁, c₂`:
- on `A`: `(r₀ x, r₂ x, r₁ x)`
- on `B`: `(r₁ x, r₀ x, r₂ x)`
- on `C`: `(r₂ x, r₁ x, r₀ x)`. -/
def localTriple {N L : ℕ} (c₁ c₂ : ℕ)
    (r₀ r₁ r₂ : Fin N → Fin L) (x : Fin N) : Fin L × Fin L × Fin L :=
  match blockOf c₁ c₂ x.val with
  | .A => (r₀ x, r₂ x, r₁ x)
  | .B => (r₁ x, r₀ x, r₂ x)
  | .C => (r₂ x, r₁ x, r₀ x)

/-- Same-block inversion lemma: if `u < v` lie in the same block and any of the three
block-local ranks fails to strictly increase, then `{u, v}` is forced red in `threeCutForcedRed`. -/
theorem threeCutForcedRed_sameBlock_of_inv {N L c₁ c₂ : ℕ}
    (hc₁ : c₁ < N) (hc₂ : c₂ < N) (h12 : c₁ ≤ c₂)
    {r₀ r₁ r₂ : Fin N → Fin L} {u v : Fin N}
    (huv : u < v) (hsame : blockOf c₁ c₂ u.val = blockOf c₁ c₂ v.val)
    (hinv :
      (localTriple c₁ c₂ r₀ r₁ r₂ v).1 ≤ (localTriple c₁ c₂ r₀ r₁ r₂ u).1 ∨
      (localTriple c₁ c₂ r₀ r₁ r₂ v).2.1 ≤ (localTriple c₁ c₂ r₀ r₁ r₂ u).2.1 ∨
      (localTriple c₁ c₂ r₀ r₁ r₂ v).2.2 ≤ (localTriple c₁ c₂ r₀ r₁ r₂ u).2.2) :
    (threeCutForcedRed ⟨0, by omega⟩ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ r₀ r₁ r₂).Adj u v := by
  have hne : u ≠ v := ne_of_lt huv
  have huv_val : u.val < v.val := huv
  have hN : 0 < N := by omega
  unfold localTriple at hinv
  unfold blockOf at hsame hinv
  by_cases hu1 : u.val < c₁
  · have hv1 : v.val < c₁ := by
      by_contra hnv
      rw [ite_eq_left hu1, ite_eq_right hnv] at hsame
      split_ifs at hsame
    rw [ite_eq_left hu1, ite_eq_left hv1] at hinv
    dsimp only at hinv
    have hd0 : cyclicDist ⟨0, hN⟩ u < cyclicDist ⟨0, hN⟩ v := by
      rw [cyclicDist_zero' hN, cyclicDist_zero' hN]; exact huv_val
    have hd1 : cyclicDist ⟨c₁, hc₁⟩ u < cyclicDist ⟨c₁, hc₁⟩ v := by
      rw [cyclicDist_cut_of_lt' hc₁ hu1, cyclicDist_cut_of_lt' hc₁ hv1]; omega
    have hd2 : cyclicDist ⟨c₂, hc₂⟩ u < cyclicDist ⟨c₂, hc₂⟩ v := by
      rw [cyclicDist_cut_of_lt' hc₂ (by omega), cyclicDist_cut_of_lt' hc₂ (by omega)]; omega
    refine ⟨hne, ?_⟩
    rcases hinv with h0 | h2 | h1
    · exact Or.inl ⟨hd0, h0⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hd2, h2⟩))))
    · exact Or.inr (Or.inr (Or.inl ⟨hd1, h1⟩))
  · have hv1 : ¬ v.val < c₁ := by omega
    by_cases hu2 : u.val < c₂
    · have hv2 : v.val < c₂ := by
        by_contra hnv2
        rw [ite_eq_right hu1, ite_eq_left hu2, ite_eq_right hv1, ite_eq_right hnv2] at hsame
        cases hsame
      rw [ite_eq_right hu1, ite_eq_left hu2, ite_eq_right hv1, ite_eq_left hv2] at hinv
      dsimp only at hinv
      have hd0 : cyclicDist ⟨0, hN⟩ u < cyclicDist ⟨0, hN⟩ v := by
        rw [cyclicDist_zero' hN, cyclicDist_zero' hN]; exact huv_val
      have hd1 : cyclicDist ⟨c₁, hc₁⟩ u < cyclicDist ⟨c₁, hc₁⟩ v := by
        rw [cyclicDist_cut_of_ge' hc₁ (by omega), cyclicDist_cut_of_ge' hc₁ (by omega)]; omega
      have hd2 : cyclicDist ⟨c₂, hc₂⟩ u < cyclicDist ⟨c₂, hc₂⟩ v := by
        rw [cyclicDist_cut_of_lt' hc₂ hu2, cyclicDist_cut_of_lt' hc₂ hv2]; omega
      refine ⟨hne, ?_⟩
      rcases hinv with h1 | h0 | h2
      · exact Or.inr (Or.inr (Or.inl ⟨hd1, h1⟩))
      · exact Or.inl ⟨hd0, h0⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hd2, h2⟩))))
    · have hv2 : ¬ v.val < c₂ := by omega
      rw [ite_eq_right hu1, ite_eq_right hu2, ite_eq_right hv1, ite_eq_right hv2] at hinv
      dsimp only at hinv
      have hd0 : cyclicDist ⟨0, hN⟩ u < cyclicDist ⟨0, hN⟩ v := by
        rw [cyclicDist_zero' hN, cyclicDist_zero' hN]; exact huv_val
      have hd1 : cyclicDist ⟨c₁, hc₁⟩ u < cyclicDist ⟨c₁, hc₁⟩ v := by
        rw [cyclicDist_cut_of_ge' hc₁ (by omega), cyclicDist_cut_of_ge' hc₁ (by omega)]; omega
      have hd2 : cyclicDist ⟨c₂, hc₂⟩ u < cyclicDist ⟨c₂, hc₂⟩ v := by
        rw [cyclicDist_cut_of_ge' hc₂ (by omega), cyclicDist_cut_of_ge' hc₂ (by omega)]; omega
      refine ⟨hne, ?_⟩
      rcases hinv with h2 | h1 | h0
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hd2, h2⟩))))
      · exact Or.inr (Or.inr (Or.inl ⟨hd1, h1⟩))
      · exact Or.inl ⟨hd0, h0⟩

/-- Next-block inversion lemma (`A → B`, `B → C`, `C → A`): if `v` lies in the cyclic
successor block of `u`, and `a_u ≥ b_v ∨ b_u ≥ c_v ∨ c_u ≤ a_v` for their block-local
triples, then `{u, v}` is forced red in `threeCutForcedRed`. -/
theorem threeCutForcedRed_nextBlock_of_inv {N L c₁ c₂ : ℕ}
    (hc₁ : c₁ < N) (hc₂ : c₂ < N) (h12 : c₁ ≤ c₂)
    {r₀ r₁ r₂ : Fin N → Fin L} {u v : Fin N}
    (hnext : blockOf c₁ c₂ v.val = nextBlock (blockOf c₁ c₂ u.val))
    (hinv :
      (localTriple c₁ c₂ r₀ r₁ r₂ v).2.1 ≤ (localTriple c₁ c₂ r₀ r₁ r₂ u).1 ∨
      (localTriple c₁ c₂ r₀ r₁ r₂ v).2.2 ≤ (localTriple c₁ c₂ r₀ r₁ r₂ u).2.1 ∨
      (localTriple c₁ c₂ r₀ r₁ r₂ u).2.2 ≤ (localTriple c₁ c₂ r₀ r₁ r₂ v).1) :
    (threeCutForcedRed ⟨0, by omega⟩ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ r₀ r₁ r₂).Adj u v := by
  have hN : 0 < N := by omega
  have hu_lt := u.isLt
  have hv_lt := v.isLt
  unfold localTriple at hinv
  unfold blockOf at hnext hinv
  by_cases hu1 : u.val < c₁
  · rw [ite_eq_left hu1] at hnext hinv
    dsimp only [nextBlock] at hnext
    have hv1 : ¬ v.val < c₁ := by
      intro h; rw [ite_eq_left h] at hnext; cases hnext
    have hv2 : v.val < c₂ := by
      by_contra h; rw [ite_eq_right hv1, ite_eq_right h] at hnext; cases hnext
    rw [ite_eq_right hv1, ite_eq_left hv2] at hinv
    dsimp only at hinv
    have hne : u ≠ v := fun h => by subst h; omega
    have hd0 : cyclicDist ⟨0, hN⟩ u < cyclicDist ⟨0, hN⟩ v := by
      rw [cyclicDist_zero' hN, cyclicDist_zero' hN]; omega
    have hd2 : cyclicDist ⟨c₂, hc₂⟩ u < cyclicDist ⟨c₂, hc₂⟩ v := by
      rw [cyclicDist_cut_of_lt' hc₂ (by omega), cyclicDist_cut_of_lt' hc₂ hv2]; omega
    have hd1 : cyclicDist ⟨c₁, hc₁⟩ v < cyclicDist ⟨c₁, hc₁⟩ u := by
      rw [cyclicDist_cut_of_ge' hc₁ (by omega), cyclicDist_cut_of_lt' hc₁ hu1]; omega
    refine ⟨hne, ?_⟩
    rcases hinv with h0 | h2 | h1
    · exact Or.inl ⟨hd0, h0⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hd2, h2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hd1, h1⟩)))
  · by_cases hu2 : u.val < c₂
    · rw [ite_eq_right hu1, ite_eq_left hu2] at hnext hinv
      dsimp only [nextBlock] at hnext
      have hv1 : ¬ v.val < c₁ := by
        intro h; rw [ite_eq_left h] at hnext; cases hnext
      have hv2 : ¬ v.val < c₂ := by
        intro h; rw [ite_eq_right hv1, ite_eq_left h] at hnext; cases hnext
      rw [ite_eq_right hv1, ite_eq_right hv2] at hinv
      dsimp only at hinv
      have hne : u ≠ v := fun h => by subst h; omega
      have hd1 : cyclicDist ⟨c₁, hc₁⟩ u < cyclicDist ⟨c₁, hc₁⟩ v := by
        rw [cyclicDist_cut_of_ge' hc₁ (by omega), cyclicDist_cut_of_ge' hc₁ (by omega)]; omega
      have hd0 : cyclicDist ⟨0, hN⟩ u < cyclicDist ⟨0, hN⟩ v := by
        rw [cyclicDist_zero' hN, cyclicDist_zero' hN]; omega
      have hd2 : cyclicDist ⟨c₂, hc₂⟩ v < cyclicDist ⟨c₂, hc₂⟩ u := by
        rw [cyclicDist_cut_of_ge' hc₂ (by omega), cyclicDist_cut_of_lt' hc₂ hu2]; omega
      refine ⟨hne, ?_⟩
      rcases hinv with h1 | h0 | h2
      · exact Or.inr (Or.inr (Or.inl ⟨hd1, h1⟩))
      · exact Or.inl ⟨hd0, h0⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hd2, h2⟩))))
    · rw [ite_eq_right hu1, ite_eq_right hu2] at hnext hinv
      dsimp only [nextBlock] at hnext
      have hv1 : v.val < c₁ := by
        by_contra h
        rw [ite_eq_right h] at hnext
        split_ifs at hnext
      rw [ite_eq_left hv1] at hinv
      dsimp only at hinv
      have hne : u ≠ v := fun h => by subst h; omega
      have hd2 : cyclicDist ⟨c₂, hc₂⟩ u < cyclicDist ⟨c₂, hc₂⟩ v := by
        rw [cyclicDist_cut_of_ge' hc₂ (by omega), cyclicDist_cut_of_lt' hc₂ (by omega)]; omega
      have hd1 : cyclicDist ⟨c₁, hc₁⟩ u < cyclicDist ⟨c₁, hc₁⟩ v := by
        rw [cyclicDist_cut_of_ge' hc₁ (by omega), cyclicDist_cut_of_lt' hc₁ hv1]; omega
      have hd0 : cyclicDist ⟨0, hN⟩ v < cyclicDist ⟨0, hN⟩ u := by
        rw [cyclicDist_zero' hN, cyclicDist_zero' hN]; omega
      refine ⟨hne, ?_⟩
      rcases hinv with h2 | h1 | h0
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hd2, h2⟩))))
      · exact Or.inr (Or.inr (Or.inl ⟨hd1, h1⟩))
      · exact Or.inr (Or.inl ⟨hd0, h0⟩)

/-- Same-block blue potential: a blue edge `u < v` within one block strictly increases all
three coordinates of `localTriple`, raising their sum by at least `3`. -/
theorem threeCut_sameBlock_blue_lt {N L c₁ c₂ : ℕ}
    (hc₁ : c₁ < N) (hc₂ : c₂ < N) (h12 : c₁ ≤ c₂)
    {r₀ r₁ r₂ : Fin N → Fin L} {u v : Fin N}
    (huv : u < v) (hsame : blockOf c₁ c₂ u.val = blockOf c₁ c₂ v.val)
    (hblue : (threeCutForcedRed ⟨0, by omega⟩ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ r₀ r₁ r₂)ᶜ.Adj u v) :
    (localTriple c₁ c₂ r₀ r₁ r₂ u).1 < (localTriple c₁ c₂ r₀ r₁ r₂ v).1 ∧
    (localTriple c₁ c₂ r₀ r₁ r₂ u).2.1 < (localTriple c₁ c₂ r₀ r₁ r₂ v).2.1 ∧
    (localTriple c₁ c₂ r₀ r₁ r₂ u).2.2 < (localTriple c₁ c₂ r₀ r₁ r₂ v).2.2 := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra hle
    exact hblue.2 (threeCutForcedRed_sameBlock_of_inv hc₁ hc₂ h12 huv hsame
      (Or.inl (le_of_not_gt hle)))
  · by_contra hle
    exact hblue.2 (threeCutForcedRed_sameBlock_of_inv hc₁ hc₂ h12 huv hsame
      (Or.inr (Or.inl (le_of_not_gt hle))))
  · by_contra hle
    exact hblue.2 (threeCutForcedRed_sameBlock_of_inv hc₁ hc₂ h12 huv hsame
      (Or.inr (Or.inr (le_of_not_gt hle))))

/-- Next-block blue potential: a blue edge from block `X` to `nextBlock X` forces
`a_u < b_v ∧ b_u < c_v ∧ a_v < c_u`. -/
theorem threeCut_nextBlock_blue_lt {N L c₁ c₂ : ℕ}
    (hc₁ : c₁ < N) (hc₂ : c₂ < N) (h12 : c₁ ≤ c₂)
    {r₀ r₁ r₂ : Fin N → Fin L} {u v : Fin N}
    (hnext : blockOf c₁ c₂ v.val = nextBlock (blockOf c₁ c₂ u.val))
    (hblue : (threeCutForcedRed ⟨0, by omega⟩ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ r₀ r₁ r₂)ᶜ.Adj u v) :
    (localTriple c₁ c₂ r₀ r₁ r₂ u).1 < (localTriple c₁ c₂ r₀ r₁ r₂ v).2.1 ∧
    (localTriple c₁ c₂ r₀ r₁ r₂ u).2.1 < (localTriple c₁ c₂ r₀ r₁ r₂ v).2.2 ∧
    (localTriple c₁ c₂ r₀ r₁ r₂ v).1 < (localTriple c₁ c₂ r₀ r₁ r₂ u).2.2 := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra hle
    exact hblue.2 (threeCutForcedRed_nextBlock_of_inv hc₁ hc₂ h12 hnext
      (Or.inl (le_of_not_gt hle)))
  · by_contra hle
    exact hblue.2 (threeCutForcedRed_nextBlock_of_inv hc₁ hc₂ h12 hnext
      (Or.inr (Or.inl (le_of_not_gt hle))))
  · by_contra hle
    exact hblue.2 (threeCutForcedRed_nextBlock_of_inv hc₁ hc₂ h12 hnext
      (Or.inr (Or.inr (le_of_not_gt hle))))

/-! ### Part 3: Sound 5-State Reduction `P5_clean` (`27 → 5` Dominance Map for `L = 3`) -/

/-- Outgoing threshold of the 5 states `{0, 1, 2(K), 3, 4}` in `P5_clean`: `[0, 1, 1, 2, 3]`.
Also coincides with the same-block rank value `[0, 1, -, 2, 3]` on non-`K` states. -/
def p5Out : Fin 5 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 3

/-- Incoming threshold of the 5 states `{0, 1, 2(K), 3, 4}` in `P5_clean`: `[0, 1, 2, 2, 3]`. -/
def p5In : Fin 5 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 3

/-- Same-block red predicate in `P5_clean` (`u < v`): red iff `u = 2(K)`, `v = 2(K)`, or
`val[u] ≥ val[v]`. -/
def p5SameRed (x y : Fin 5) : Bool :=
  x.val == 2 || y.val == 2 || decide (p5Out y ≤ p5Out x)

/-- Next-block red predicate in `P5_clean` (`X → nextBlock X`): red iff `out[u] ≥ in[v]`. -/
def p5NextRed (x y : Fin 5) : Bool :=
  decide (p5In y ≤ p5Out x)

/-- Sound 27-to-5 dominance map `(Fin 3)³ → Fin 5` (`P5_clean`) for `L = 3`. -/
def p5Map (t : Fin 3 × Fin 3 × Fin 3) : Fin 5 :=
  let a := t.1.val
  let b := t.2.1.val
  let c := t.2.2.val
  if a = 2 ∨ b = 2 then ⟨4, by decide⟩
  else if a = 1 ∨ (b = 1 ∧ c = 0) then ⟨3, by decide⟩
  else if b = 1 ∧ c = 2 then ⟨2, by decide⟩
  else if b = 0 ∧ 1 ≤ c then ⟨0, by decide⟩
  else ⟨1, by decide⟩

theorem p5Map_sameRed_sound (x y : Fin 3 × Fin 3 × Fin 3) :
    p5SameRed (p5Map x) (p5Map y) = true →
    (y.1 ≤ x.1 ∨ y.2.1 ≤ x.2.1 ∨ y.2.2 ≤ x.2.2) := by
  revert x y
  decide

theorem p5Map_nextRed_sound (x y : Fin 3 × Fin 3 × Fin 3) :
    p5NextRed (p5Map x) (p5Map y) = true →
    (y.2.1 ≤ x.1 ∨ y.2.2 ≤ x.2.1 ∨ x.2.2 ≤ y.1) := by
  revert x y
  decide

/-- The 3-block `P5_clean` graph on `Fin N` with cuts `0 ≤ c₁ ≤ c₂ < N` and state
assignment `st : Fin N → Fin 5`. -/
def p5Graph {N : ℕ} (c₁ c₂ : ℕ) (st : Fin N → Fin 5) : SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧
    ((blockOf c₁ c₂ u.val = blockOf c₁ c₂ v.val ∧ u < v ∧ p5SameRed (st u) (st v) = true) ∨
     (blockOf c₁ c₂ u.val = blockOf c₁ c₂ v.val ∧ v < u ∧ p5SameRed (st v) (st u) = true) ∨
     (blockOf c₁ c₂ v.val = nextBlock (blockOf c₁ c₂ u.val) ∧ p5NextRed (st u) (st v) = true) ∨
     (blockOf c₁ c₂ u.val = nextBlock (blockOf c₁ c₂ v.val) ∧ p5NextRed (st v) (st u) = true))
  symm := by
    constructor
    intro u v h
    obtain ⟨hne, h1 | h2 | h3 | h4⟩ := h
    · exact ⟨hne.symm, Or.inr (Or.inl ⟨h1.1.symm, h1.2⟩)⟩
    · exact ⟨hne.symm, Or.inl ⟨h2.1.symm, h2.2⟩⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr h3))⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (Or.inl h4))⟩
  loopless := by
    constructor
    intro u h
    exact h.1 rfl

/-- Soundness of the `P5_clean` reduction: every edge of `p5Graph` induced by `p5Map ∘ localTriple`
is forced red in `threeCutForcedRed`. -/
theorem p5Graph_le_threeCutForcedRed {N c₁ c₂ : ℕ}
    (hc₁ : c₁ < N) (hc₂ : c₂ < N) (h12 : c₁ ≤ c₂)
    (r₀ r₁ r₂ : Fin N → Fin 3) :
    p5Graph c₁ c₂ (fun x => p5Map (localTriple c₁ c₂ r₀ r₁ r₂ x)) ≤
      threeCutForcedRed ⟨0, by omega⟩ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ r₀ r₁ r₂ := by
  intro u v h
  obtain ⟨_, h1 | h2 | h3 | h4⟩ := h
  · exact threeCutForcedRed_sameBlock_of_inv hc₁ hc₂ h12 h1.2.1 h1.1
      (p5Map_sameRed_sound _ _ h1.2.2)
  · exact (threeCutForcedRed_sameBlock_of_inv hc₁ hc₂ h12 h2.2.1 h2.1.symm
      (p5Map_sameRed_sound _ _ h2.2.2)).symm
  · exact threeCutForcedRed_nextBlock_of_inv hc₁ hc₂ h12 h3.1
      (p5Map_nextRed_sound _ _ h3.2)
  · exact (threeCutForcedRed_nextBlock_of_inv hc₁ hc₂ h12 h4.1
      (p5Map_nextRed_sound _ _ h4.2)).symm

theorem p5Graph_le_forcedRed {N c₁ c₂ : ℕ}
    (hc₁ : c₁ < N) (hc₂ : c₂ < N) (h12 : c₁ ≤ c₂)
    (r : Fin N → Fin N → Fin 3) :
    p5Graph c₁ c₂
        (fun x => p5Map (localTriple c₁ c₂ (r ⟨0, by omega⟩) (r ⟨c₁, hc₁⟩) (r ⟨c₂, hc₂⟩) x)) ≤
      forcedRed r :=
  le_trans (p5Graph_le_threeCutForcedRed hc₁ hc₂ h12 _ _ _)
    (threeCutForcedRed_le_forcedRed _ _ _ r)

/-- Cyclic shift invariance of `p5Graph`: shifting `Fin N` by `+ c₁` rotates blocks
`(A, B, C) ↦ (B, C, A)` and turns `p5Graph c₁ c₂ st` into `p5Graph (c₂ - c₁) (N - c₁)`. -/
theorem shiftGraph_p5Graph {N c₁ c₂ : ℕ} [NeZero N]
    (hc₁ : c₁ < N) (hc₂ : c₂ < N) (h12 : c₁ ≤ c₂)
    (st : Fin N → Fin 5) :
    p5Graph (c₂ - c₁) (N - c₁) (fun x : Fin N => st (x + ⟨c₁, hc₁⟩)) ≤
      shiftGraph (p5Graph c₁ c₂ st) ⟨c₁, hc₁⟩ := by
  have hblk (x : Fin N) :
      blockOf c₁ c₂ (x + ⟨c₁, hc₁⟩).val =
        nextBlock (blockOf (c₂ - c₁) (N - c₁) x.val) := by
    have hx := x.isLt
    have hval : (x + ⟨c₁, hc₁⟩).val = (x.val + c₁) % N := rfl
    unfold blockOf nextBlock
    by_cases hlt1 : x.val < c₂ - c₁
    · have hmod : (x.val + c₁) % N = x.val + c₁ := Nat.mod_eq_of_lt (by omega)
      rw [hval, hmod, ite_eq_left hlt1]
      rw [ite_eq_right (by omega : ¬ (x.val + c₁ < c₁)),
          ite_eq_left (by omega : x.val + c₁ < c₂)]
    · by_cases hlt2 : x.val < N - c₁
      · have hmod : (x.val + c₁) % N = x.val + c₁ := Nat.mod_eq_of_lt (by omega)
        rw [hval, hmod, ite_eq_right hlt1, ite_eq_left hlt2]
        rw [ite_eq_right (by omega : ¬ (x.val + c₁ < c₁)),
            ite_eq_right (by omega : ¬ (x.val + c₁ < c₂))]
      · have hmod : (x.val + c₁) % N = x.val + c₁ - N := by
          have heq : x.val + c₁ = (x.val + c₁ - N) + N := by omega
          conv_lhs => rw [heq]
          rw [Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hval, hmod, ite_eq_right hlt1, ite_eq_right hlt2]
        rw [ite_eq_left (by omega : x.val + c₁ - N < c₁)]
  have hord (u v : Fin N) (huv : u < v)
      (hsame : blockOf (c₂ - c₁) (N - c₁) u.val = blockOf (c₂ - c₁) (N - c₁) v.val) :
      u + ⟨c₁, hc₁⟩ < v + ⟨c₁, hc₁⟩ := by
    have hu := u.isLt
    have hv := v.isLt
    have huv_val : u.val < v.val := huv
    change (u.val + c₁) % N < (v.val + c₁) % N
    unfold blockOf at hsame
    by_cases h1 : u.val < c₂ - c₁
    · have hv1 : v.val < c₂ - c₁ := by
        by_contra hnv
        rw [ite_eq_left h1, ite_eq_right hnv] at hsame
        split_ifs at hsame
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · by_cases h2 : u.val < N - c₁
      · have hv1 : ¬ v.val < c₂ - c₁ := by omega
        have hv2 : v.val < N - c₁ := by
          by_contra hnv2
          rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right hv1, ite_eq_right hnv2] at hsame
          cases hsame
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · have hm1 : (u.val + c₁) % N = u.val + c₁ - N := by
          have heq : u.val + c₁ = (u.val + c₁ - N) + N := by omega
          conv_lhs => rw [heq]
          rw [Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        have hm2 : (v.val + c₁) % N = v.val + c₁ - N := by
          have heq : v.val + c₁ = (v.val + c₁ - N) + N := by omega
          conv_lhs => rw [heq]
          rw [Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hm1, hm2]; omega
  intro u v h
  have hne' : u + ⟨c₁, hc₁⟩ ≠ v + ⟨c₁, hc₁⟩ := fun heq => h.1 (add_right_cancel heq)
  rcases h.2 with h1 | h2 | h3 | h4
  · refine ⟨hne', Or.inl ⟨?_, hord u v h1.2.1 h1.1, h1.2.2⟩⟩
    rw [hblk u, hblk v, h1.1]
  · refine ⟨hne', Or.inr (Or.inl ⟨?_, hord v u h2.2.1 h2.1.symm, h2.2.2⟩)⟩
    rw [hblk u, hblk v, h2.1]
  · refine ⟨hne', Or.inr (Or.inr (Or.inl ⟨?_, h3.2⟩))⟩
    rw [hblk u, hblk v, h3.1]
  · refine ⟨hne', Or.inr (Or.inr (Or.inr ⟨?_, h4.2⟩))⟩
    rw [hblk u, hblk v, h4.1]

/-! ### Part 4: Two-Block Linear Arc Graph & Cyclic 3-Arc Split Extraction -/

private theorem nmLeft_lt_nmRight' {t : ℕ} (i : Fin t) : nmLeft i < nmRight i := by
  change i.val < 2 * t - 1 - i.val
  have := i.isLt
  omega

/-- Linear 2-block `P5_clean` graph on `Fin m` with block boundary `split`:
vertices `< split` form the first block and vertices `≥ split` form the next block. -/
def twoBlockP5Graph (m split : ℕ) (st : Fin m → Fin 5) : SimpleGraph (Fin m) where
  Adj u v := u ≠ v ∧
    ((u < v ∧ (if (u.val < split ∧ v.val < split) ∨ (split ≤ u.val ∧ split ≤ v.val)
               then p5SameRed (st u) (st v) else p5NextRed (st u) (st v)) = true) ∨
     (v < u ∧ (if (v.val < split ∧ u.val < split) ∨ (split ≤ v.val ∧ split ≤ u.val)
               then p5SameRed (st v) (st u) else p5NextRed (st v) (st u)) = true))
  symm := by
    constructor
    intro u v ⟨hne, h⟩
    rcases h with h | h
    · exact ⟨hne.symm, Or.inr h⟩
    · exact ⟨hne.symm, Or.inl h⟩
  loopless := by
    constructor
    intro u h
    exact h.1 rfl

instance instDecidableRelTwoBlockP5Graph (m split : ℕ) (st : Fin m → Fin 5) :
    DecidableRel (twoBlockP5Graph m split st).Adj := by
  intro u v
  unfold twoBlockP5Graph
  dsimp only
  infer_instance

/-- Splitting block `B = [c₁, c₂)` at `k ≤ c₂ - c₁` into two 2-block arcs
`A ++ B[:k]` and `B[k:] ++ C` lifts linear nested matchings of sizes `a` and `b`
(`a + b = M ≥ 1`) directly to a cyclic red `NM_{2M}` in `p5Graph`. -/
theorem hasRedNM_p5Graph_of_split_B {N c₁ c₂ k a b M : ℕ}
    (_hc₁ : c₁ < N) (hc₂ : c₂ < N) (h12 : c₁ ≤ c₂)
    (hk : k ≤ c₂ - c₁) (hM : 1 ≤ M) (hab : a + b = M)
    (st : Fin N → Fin 5)
    (hL : HasLinearNM
      (twoBlockP5Graph (c₁ + k) c₁ (fun i => st ⟨i.val, by have := i.isLt; omega⟩))
      Finset.univ a)
    (hR : HasLinearNM
      (twoBlockP5Graph (N - (c₁ + k)) (c₂ - (c₁ + k))
        (fun i => st ⟨c₁ + k + i.val, by have := i.isLt; omega⟩))
      Finset.univ b) :
    HasRedNM (p5Graph c₁ c₂ st) M := by
  let p := c₁ + k
  have hp_le : p ≤ c₂ := by omega
  have hp_N : p ≤ N := by omega
  apply HasSplitLinearNM.hasRedNM hM
  refine ⟨a, b, p, hab, ?_, ?_⟩
  · obtain ⟨f, hf_mono, _, hf_adj⟩ := hL
    let g : Fin (2 * a) → Fin N := fun i => ⟨(f i).val, by have := (f i).isLt; omega⟩
    refine ⟨g, fun i j hij => hf_mono hij, ?_, ?_⟩
    · intro i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
      exact (f i).isLt
    · intro i
      have hadj := hf_adj i
      have hlt : f (nmLeft i) < f (nmRight i) := hf_mono (nmLeft_lt_nmRight' i)
      have hlt_val : (f (nmLeft i)).val < (f (nmRight i)).val := hlt
      have hlt_g : g (nmLeft i) < g (nmRight i) := hlt_val
      have hne_g : g (nmLeft i) ≠ g (nmRight i) := ne_of_lt hlt_g
      rcases hadj.2 with ⟨_, hcond⟩ | ⟨hgt, _⟩
      · have hfr_lt : (f (nmRight i)).val < c₂ := by have := (f (nmRight i)).isLt; omega
        by_cases h1 : (f (nmLeft i)).val < c₁
        · by_cases h2 : (f (nmRight i)).val < c₁
          · have hif : ((f (nmLeft i)).val < c₁ ∧ (f (nmRight i)).val < c₁) ∨
                (c₁ ≤ (f (nmLeft i)).val ∧ c₁ ≤ (f (nmRight i)).val) := Or.inl ⟨h1, h2⟩
            rw [ite_eq_left hif] at hcond
            refine ⟨hne_g, Or.inl ⟨?_, hlt_g, hcond⟩⟩
            simp [blockOf, g, h1, h2]
          · have hif : ¬ (((f (nmLeft i)).val < c₁ ∧ (f (nmRight i)).val < c₁) ∨
                (c₁ ≤ (f (nmLeft i)).val ∧ c₁ ≤ (f (nmRight i)).val)) := by omega
            rw [ite_eq_right hif] at hcond
            refine ⟨hne_g, Or.inr (Or.inr (Or.inl ⟨?_, hcond⟩))⟩
            simp [blockOf, nextBlock, g, h1, h2, hfr_lt]
        · have h2 : c₁ ≤ (f (nmRight i)).val := by omega
          have hif : ((f (nmLeft i)).val < c₁ ∧ (f (nmRight i)).val < c₁) ∨
              (c₁ ≤ (f (nmLeft i)).val ∧ c₁ ≤ (f (nmRight i)).val) := Or.inr ⟨by omega, h2⟩
          rw [ite_eq_left hif] at hcond
          refine ⟨hne_g, Or.inl ⟨?_, hlt_g, hcond⟩⟩
          have hfl_lt : (f (nmLeft i)).val < c₂ := by omega
          simp [blockOf, g, h1, show ¬ (f (nmRight i)).val < c₁ by omega, hfl_lt, hfr_lt]
      · exact absurd hlt (not_lt_of_gt hgt)
  · obtain ⟨f, hf_mono, _, hf_adj⟩ := hR
    let g : Fin (2 * b) → Fin N := fun i => ⟨p + (f i).val, by have := (f i).isLt; omega⟩
    refine ⟨g, fun i j hij => by
        change p + (f i).val < p + (f j).val
        have : (f i).val < (f j).val := hf_mono hij
        omega, ?_, ?_⟩
    · intro i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
      omega
    · intro i
      have hadj := hf_adj i
      have hlt : f (nmLeft i) < f (nmRight i) := hf_mono (nmLeft_lt_nmRight' i)
      have hlt_val : (f (nmLeft i)).val < (f (nmRight i)).val := hlt
      have hlt_g : g (nmLeft i) < g (nmRight i) := by
        change p + (f (nmLeft i)).val < p + (f (nmRight i)).val; omega
      have hne_g : g (nmLeft i) ≠ g (nmRight i) := ne_of_lt hlt_g
      rcases hadj.2 with ⟨_, hcond⟩ | ⟨hgt, _⟩
      · by_cases h1 : (f (nmLeft i)).val < c₂ - p
        · by_cases h2 : (f (nmRight i)).val < c₂ - p
          · have hif : ((f (nmLeft i)).val < c₂ - p ∧ (f (nmRight i)).val < c₂ - p) ∨
                (c₂ - p ≤ (f (nmLeft i)).val ∧ c₂ - p ≤ (f (nmRight i)).val) := Or.inl ⟨h1, h2⟩
            rw [ite_eq_left hif] at hcond
            refine ⟨hne_g, Or.inl ⟨?_, hlt_g, hcond⟩⟩
            simp [blockOf, g, show ¬ p + (f (nmLeft i)).val < c₁ by omega,
              show ¬ p + (f (nmRight i)).val < c₁ by omega,
              show p + (f (nmLeft i)).val < c₂ by omega,
              show p + (f (nmRight i)).val < c₂ by omega]
          · have hif : ¬ (((f (nmLeft i)).val < c₂ - p ∧ (f (nmRight i)).val < c₂ - p) ∨
                (c₂ - p ≤ (f (nmLeft i)).val ∧ c₂ - p ≤ (f (nmRight i)).val)) := by omega
            rw [ite_eq_right hif] at hcond
            refine ⟨hne_g, Or.inr (Or.inr (Or.inl ⟨?_, hcond⟩))⟩
            simp [blockOf, nextBlock, g, show ¬ p + (f (nmLeft i)).val < c₁ by omega,
              show ¬ p + (f (nmRight i)).val < c₁ by omega,
              show p + (f (nmLeft i)).val < c₂ by omega,
              show ¬ p + (f (nmRight i)).val < c₂ by omega]
        · have h2 : c₂ - p ≤ (f (nmRight i)).val := by omega
          have hif : ((f (nmLeft i)).val < c₂ - p ∧ (f (nmRight i)).val < c₂ - p) ∨
              (c₂ - p ≤ (f (nmLeft i)).val ∧ c₂ - p ≤ (f (nmRight i)).val) := Or.inr ⟨by omega, h2⟩
          rw [ite_eq_left hif] at hcond
          refine ⟨hne_g, Or.inl ⟨?_, hlt_g, hcond⟩⟩
          simp [blockOf, g, show ¬ p + (f (nmLeft i)).val < c₁ by omega,
            show ¬ p + (f (nmRight i)).val < c₁ by omega,
            show ¬ p + (f (nmLeft i)).val < c₂ by omega,
            show ¬ p + (f (nmRight i)).val < c₂ by omega]
      · exact absurd hlt (not_lt_of_gt hgt)

/-- Splitting block `C = [c₂, N)` at `k ≤ N - c₂` (`B ++ C[:k]` vs `C[k:] ++ A`) via
cyclic rotation `shiftGraph_p5Graph`. -/
theorem hasRedNM_p5Graph_of_split_C {N c₁ c₂ k a b M : ℕ} [NeZero N]
    (hc₁ : c₁ < N) (hc₂ : c₂ < N) (h12 : c₁ ≤ c₂)
    (hk : k ≤ N - c₂) (hM : 1 ≤ M) (hab : a + b = M)
    (st : Fin N → Fin 5)
    (hL : HasLinearNM
      (twoBlockP5Graph (c₂ - c₁ + k) (c₂ - c₁)
        (fun i => st (⟨i.val, by have := i.isLt; omega⟩ + ⟨c₁, hc₁⟩)))
      Finset.univ a)
    (hR : HasLinearNM
      (twoBlockP5Graph (N - (c₂ - c₁ + k)) (N - c₁ - (c₂ - c₁ + k))
        (fun i => st (⟨c₂ - c₁ + k + i.val, by have := i.isLt; omega⟩ + ⟨c₁, hc₁⟩)))
      Finset.univ b) :
    HasRedNM (p5Graph c₁ c₂ st) M := by
  by_cases hc1_0 : c₁ = 0
  · subst hc1_0
    have hL' : HasLinearNM
        (twoBlockP5Graph (c₂ + k) c₂ (fun i => st ⟨i.val, by have := i.isLt; omega⟩))
        Finset.univ a := by
      simpa using hL
    have hR' : HasLinearNM
        (twoBlockP5Graph (N - (c₂ + k)) (N - (c₂ + k))
          (fun i => st ⟨c₂ + k + i.val, by have := i.isLt; omega⟩))
        Finset.univ b := by
      simpa using hR
    -- When c₁ = 0, block A is empty; shift by c₂ sends C to A and B to C.
    -- Even simpler: direct lift via `shiftGraph_p5Graph` works for c₁ = 0? No, N - 0 = N ≮ N!
    -- Handle directly: c₁ = 0 means `blockOf 0 c₂` has B = [0, c₂), C = [c₂, N), A = ∅.
    let p := c₂ + k
    apply HasSplitLinearNM.hasRedNM hM
    refine ⟨a, b, p, hab, ?_, ?_⟩
    · obtain ⟨f, hf_mono, _, hf_adj⟩ := hL'
      let g : Fin (2 * a) → Fin N := fun i => ⟨(f i).val, by have := (f i).isLt; omega⟩
      refine ⟨g, fun i j hij => hf_mono hij, ?_, ?_⟩
      · intro i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
        exact (f i).isLt
      · intro i
        have hadj := hf_adj i
        have hlt : f (nmLeft i) < f (nmRight i) := hf_mono (nmLeft_lt_nmRight' i)
        have hlt_val : (f (nmLeft i)).val < (f (nmRight i)).val := hlt
        have hlt_g : g (nmLeft i) < g (nmRight i) := hlt_val
        have hne_g : g (nmLeft i) ≠ g (nmRight i) := ne_of_lt hlt_g
        rcases hadj.2 with ⟨_, hcond⟩ | ⟨hgt, _⟩
        · by_cases h1 : (f (nmLeft i)).val < c₂
          · by_cases h2 : (f (nmRight i)).val < c₂
            · rw [ite_eq_left (Or.inl ⟨h1, h2⟩)] at hcond
              refine ⟨hne_g, Or.inl ⟨?_, hlt_g, hcond⟩⟩
              simp [blockOf, g, h1, h2]
            · rw [ite_eq_right (by omega)] at hcond
              refine ⟨hne_g, Or.inr (Or.inr (Or.inl ⟨?_, hcond⟩))⟩
              simp [blockOf, nextBlock, g, h1, h2]
          · rw [ite_eq_left (Or.inr ⟨by omega, by omega⟩)] at hcond
            refine ⟨hne_g, Or.inl ⟨?_, hlt_g, hcond⟩⟩
            simp [blockOf, g, h1, show ¬ (f (nmRight i)).val < c₂ by omega]
        · exact absurd hlt (not_lt_of_gt hgt)
    · obtain ⟨f, hf_mono, _, hf_adj⟩ := hR'
      let g : Fin (2 * b) → Fin N := fun i => ⟨p + (f i).val, by have := (f i).isLt; omega⟩
      refine ⟨g, fun i j hij => by
          change p + (f i).val < p + (f j).val
          have : (f i).val < (f j).val := hf_mono hij
          omega, ?_, ?_⟩
      · intro i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
        omega
      · intro i
        have hadj := hf_adj i
        have hlt : f (nmLeft i) < f (nmRight i) := hf_mono (nmLeft_lt_nmRight' i)
        have hlt_val : (f (nmLeft i)).val < (f (nmRight i)).val := hlt
        have hlt_g : g (nmLeft i) < g (nmRight i) := by
          change p + (f (nmLeft i)).val < p + (f (nmRight i)).val; omega
        have hne_g : g (nmLeft i) ≠ g (nmRight i) := ne_of_lt hlt_g
        rcases hadj.2 with ⟨_, hcond⟩ | ⟨hgt, _⟩
        · have h1 := (f (nmLeft i)).isLt
          have h2 := (f (nmRight i)).isLt
          rw [ite_eq_left (Or.inl ⟨h1, h2⟩)] at hcond
          refine ⟨hne_g, Or.inl ⟨?_, hlt_g, hcond⟩⟩
          simp [blockOf, g, show ¬ p + (f (nmLeft i)).val < c₂ by omega,
            show ¬ p + (f (nmRight i)).val < c₂ by omega]
        · exact absurd hlt (not_lt_of_gt hgt)
  · have hrot := hasRedNM_p5Graph_of_split_B (N := N) (c₁ := c₂ - c₁) (c₂ := N - c₁)
      (k := k) (by omega) (by omega) (by omega) (by omega) hM hab
      (fun x : Fin N => st (x + ⟨c₁, hc₁⟩)) hL hR
    have hshift : HasRedNM (shiftGraph (p5Graph c₁ c₂ st) ⟨c₁, hc₁⟩) M :=
      hrot.mono (shiftGraph_p5Graph hc₁ hc₂ h12 st)
    exact (hasRedNM_shift_iff (p5Graph c₁ c₂ st) ⟨c₁, hc₁⟩).mp hshift

private theorem hasLinearNM_twoBlockP5_cast {m₁ m₂ s₁ s₂ a : ℕ}
    (hm : m₁ = m₂) (hs : s₁ = s₂)
    {st₁ : Fin m₁ → Fin 5} {st₂ : Fin m₂ → Fin 5}
    (hst : ∀ i : Fin m₁, st₁ i = st₂ ⟨i.val, hm ▸ i.isLt⟩)
    (h : HasLinearNM (twoBlockP5Graph m₁ s₁ st₁) Finset.univ a) :
    HasLinearNM (twoBlockP5Graph m₂ s₂ st₂) Finset.univ a := by
  subst hm hs
  have hst_eq : st₁ = st₂ := funext fun i => hst i
  subst hst_eq
  exact h

/-- Splitting block `A = [0, c₁)` at `k ≤ c₁` (`C ++ A[:k]` vs `A[k:] ++ B`) via
double cyclic rotation (`shiftGraph` by `c₂`). -/
theorem hasRedNM_p5Graph_of_split_A {N c₁ c₂ k a b M : ℕ} [NeZero N]
    (hc₁_pos : 0 < c₁) (hc₁ : c₁ < N) (hc₂ : c₂ < N) (h12 : c₁ < c₂)
    (hk : k ≤ c₁) (hM : 1 ≤ M) (hab : a + b = M)
    (st : Fin N → Fin 5)
    (hL : HasLinearNM
      (twoBlockP5Graph (N - c₂ + k) (N - c₂)
        (fun i => st (⟨i.val, by have := i.isLt; omega⟩ + ⟨c₂, hc₂⟩)))
      Finset.univ a)
    (hR : HasLinearNM
      (twoBlockP5Graph (N - (N - c₂ + k)) (N - c₂ + c₁ - (N - c₂ + k))
        (fun i => st (⟨N - c₂ + k + i.val, by have := i.isLt; omega⟩ + ⟨c₂, hc₂⟩)))
      Finset.univ b) :
    HasRedNM (p5Graph c₁ c₂ st) M := by
  let st1 : Fin N → Fin 5 := fun x => st (x + ⟨c₁, hc₁⟩)
  let st2 : Fin N → Fin 5 := fun x => st1 (x + ⟨c₂ - c₁, by omega⟩)
  have hst2_eq : ∀ x : Fin N, st2 x = st (x + ⟨c₂, hc₂⟩) := by
    intro x
    dsimp only [st2, st1]
    rw [add_assoc]
    congr 2
    apply Fin.ext
    change ((c₂ - c₁) + c₁) % N = c₂
    rw [show c₂ - c₁ + c₁ = c₂ by omega]
    exact Nat.mod_eq_of_lt hc₂
  have hL' : HasLinearNM
      (twoBlockP5Graph (N - c₁ - (c₂ - c₁) + k) (N - c₁ - (c₂ - c₁))
        (fun i => st2 ⟨i.val, by have := i.isLt; omega⟩))
      Finset.univ a := by
    refine hasLinearNM_twoBlockP5_cast (by omega) (by omega) (fun i => ?_) hL
    exact (hst2_eq ⟨i.val, by have := i.isLt; omega⟩).symm
  have hR' : HasLinearNM
      (twoBlockP5Graph (N - (N - c₁ - (c₂ - c₁) + k))
        (N - (c₂ - c₁) - (N - c₁ - (c₂ - c₁) + k))
        (fun i => st2 ⟨N - c₁ - (c₂ - c₁) + k + i.val, by have := i.isLt; omega⟩))
      Finset.univ b := by
    refine hasLinearNM_twoBlockP5_cast (by omega) (by omega) (fun i => ?_) hR
    have hidx : (⟨N - c₂ + k + i.val, by have := i.isLt; omega⟩ : Fin N) =
        ⟨N - c₁ - (c₂ - c₁) + k + i.val, by have := i.isLt; omega⟩ := by
      apply Fin.ext; simp only; omega
    rw [hidx, hst2_eq]
  have hnm2 : HasRedNM (p5Graph (N - c₁ - (c₂ - c₁)) (N - (c₂ - c₁)) st2) M :=
    hasRedNM_p5Graph_of_split_B (N := N) (c₁ := N - c₁ - (c₂ - c₁)) (c₂ := N - (c₂ - c₁))
      (k := k) (by omega) (by omega) (by omega) (by omega) hM hab st2 hL' hR'
  have hle2 : p5Graph (N - c₁ - (c₂ - c₁)) (N - (c₂ - c₁)) st2 ≤
      shiftGraph (p5Graph (c₂ - c₁) (N - c₁) st1) ⟨c₂ - c₁, by omega⟩ :=
    shiftGraph_p5Graph (c₁ := c₂ - c₁) (c₂ := N - c₁) (by omega) (by omega) (by omega) st1
  have hnm1 : HasRedNM (p5Graph (c₂ - c₁) (N - c₁) st1) M :=
    (hasRedNM_shift_iff _ _).mp (hnm2.mono hle2)
  have hle1 : p5Graph (c₂ - c₁) (N - c₁) st1 ≤
      shiftGraph (p5Graph c₁ c₂ st) ⟨c₁, hc₁⟩ :=
    shiftGraph_p5Graph hc₁ hc₂ (le_of_lt h12) st
  exact (hasRedNM_shift_iff _ _).mp (hnm1.mono hle1)

/-! ### Part 5: Universal Soundness of Deterministic Two-Pointer Greedy Rules -/

/-- Helper: prepending `l` and appending `r` (`l < S < r`, `G.Adj l r`) adds 1 to `HasLinearNM`. -/
theorem hasLinearNM_wrap {m t : ℕ} {G : SimpleGraph (Fin m)} {S : Finset (Fin m)}
    {l r : Fin m} (hlr : l < r) (hadj : G.Adj l r)
    (hlS : ∀ x ∈ S, l < x) (hSr : ∀ x ∈ S, x < r)
    (hinner : HasLinearNM G S t) :
    HasLinearNM G (insert l (insert r S)) (t + 1) := by
  obtain ⟨f, hf_mono, hf_mem, hf_adj⟩ := hinner
  let g : Fin (2 * (t + 1)) → Fin m := fun i =>
    if h0 : i.val = 0 then l
    else if hlt : i.val < 2 * t + 1 then f ⟨i.val - 1, by omega⟩
    else r
  refine ⟨g, ?_, ?_, ?_⟩
  · intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    change i.val < j.val at hij
    dsimp only [g]
    split_ifs with h1 h2 h3 h4 h5 h6
    · omega
    · exact hlS _ (hf_mem _)
    · exact hlr
    · omega
    · exact hf_mono (by change i.val - 1 < j.val - 1; omega)
    · exact hSr _ (hf_mem _)
    · omega
    · omega
    · omega
  · intro i
    dsimp only [g]
    split_ifs with h1 h2
    · exact Finset.mem_insert_self l _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hf_mem _))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self r _)
  · intro i
    have hi := i.isLt
    by_cases hi0 : i.val = 0
    · have hL : g (nmLeft i) = l := by dsimp only [g, nmLeft]; simp [hi0]
      have hR : g (nmRight i) = r := by
        dsimp only [g, nmRight]
        rw [dite_eq_right (by omega : ¬ (2 * (t + 1) - 1 - i.val = 0)),
            dite_eq_right (by omega : ¬ (2 * (t + 1) - 1 - i.val < 2 * t + 1))]
      rw [hL, hR]
      exact hadj
    · let j : Fin t := ⟨i.val - 1, by omega⟩
      have hL : g (nmLeft i) = f (nmLeft j) := by
        dsimp only [g, nmLeft]
        rw [dite_eq_right hi0, dite_eq_left (by omega)]
      have hR : g (nmRight i) = f (nmRight j) := by
        dsimp only [g, nmRight]
        rw [dite_eq_right (by omega), dite_eq_left (by omega)]
        congr 1
        apply Fin.ext
        change 2 * (t + 1) - 1 - i.val - 1 = 2 * t - 1 - (i.val - 1)
        omega
      rw [hL, hR]
      exact hf_adj j

/-- Generic deterministic two-pointer greedy matching counter on half-open interval `[lo, hi)`
inside `Fin m`, parameterized by an arbitrary tie-breaker `dropLeft l r` for blue pairs. -/
def greedyTwoPtr {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (dropLeft : Fin m → Fin m → Bool) : ℕ → ℕ → ℕ
  | lo, hi =>
      if h : lo + 1 < hi ∧ hi ≤ m then
        let l : Fin m := ⟨lo, by omega⟩
        let r : Fin m := ⟨hi - 1, by omega⟩
        if G.Adj l r then
          1 + greedyTwoPtr G dropLeft (lo + 1) (hi - 1)
        else if dropLeft l r then
          greedyTwoPtr G dropLeft (lo + 1) hi
        else
          greedyTwoPtr G dropLeft lo (hi - 1)
      else 0
termination_by lo hi => hi - lo

/-- Universal soundness of `greedyTwoPtr`: for EVERY graph `G` on `Fin m`, EVERY blue
drop policy `dropLeft`, and EVERY interval `[lo, hi)` with `hi ≤ m`, `G` contains a linear
nested matching inside `[lo, hi)` of size `greedyTwoPtr G dropLeft lo hi`. -/
theorem hasLinearNM_of_greedyTwoPtr {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (dropLeft : Fin m → Fin m → Bool) (lo hi : ℕ) :
    HasLinearNM G (Finset.univ.filter (fun x : Fin m => lo ≤ x.val ∧ x.val < hi))
      (greedyTwoPtr G dropLeft lo hi) := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | _ d ih =>
    unfold greedyTwoPtr
    by_cases hcond : lo + 1 < hi ∧ hi ≤ m
    · rw [dite_eq_left hcond]
      obtain ⟨hlo, hhi⟩ := hcond
      dsimp only
      let l : Fin m := ⟨lo, by omega⟩
      let r : Fin m := ⟨hi - 1, by omega⟩
      by_cases hadj : G.Adj l r
      · rw [ite_eq_left hadj]
        have hinner := ih (hi - 1 - (lo + 1)) (by omega) (lo + 1) (hi - 1) rfl
        have hwrap := hasLinearNM_wrap (l := l) (r := r) (by change lo < hi - 1; omega) hadj
          (fun x hx => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            change lo < x.val; omega)
          (fun x hx => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            change x.val < hi - 1; omega)
          hinner
        rw [Nat.add_comm 1]
        refine hwrap.mono_set ?_
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rcases hx with rfl | rfl | ⟨h1, h2⟩
        · simp only [l]; exact ⟨le_rfl, by omega⟩
        · simp only [r]; exact ⟨by omega, by omega⟩
        · exact ⟨by omega, by omega⟩
      · rw [ite_eq_right hadj]
        by_cases hdrop : dropLeft l r = true
        · rw [ite_eq_left hdrop]
          have hsub := ih (hi - (lo + 1)) (by omega) (lo + 1) hi rfl
          refine hsub.mono_set ?_
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          omega
        · rw [ite_eq_right hdrop]
          have hsub := ih (hi - 1 - lo) (by omega) lo (hi - 1) rfl
          refine hsub.mono_set ?_
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          omega
    · rw [dite_eq_right hcond]
      exact hasLinearNM_zero G _

/-- Named two-pointer greedy rules (`R_0`, `R_63`, `R_52`, `R_56`) on `twoBlockP5Graph`. -/
def p5GreedyR0 (m split : ℕ) (st : Fin m → Fin 5) : ℕ :=
  greedyTwoPtr (twoBlockP5Graph m split st) (fun _ _ => true) 0 m

def p5GreedyR63 (m split : ℕ) (st : Fin m → Fin 5) : ℕ :=
  greedyTwoPtr (twoBlockP5Graph m split st) (fun _ _ => false) 0 m

def p5GreedyR52 (m split : ℕ) (st : Fin m → Fin 5) : ℕ :=
  greedyTwoPtr (twoBlockP5Graph m split st) (fun _ r => (st r).val != 4) 0 m

def p5GreedyR56 (m split : ℕ) (st : Fin m → Fin 5) : ℕ :=
  greedyTwoPtr (twoBlockP5Graph m split st) (fun l _ => (st l).val == 0) 0 m

private theorem filter_full_eq_univ (m : ℕ) :
    Finset.univ.filter (fun x : Fin m => 0 ≤ x.val ∧ x.val < m) = Finset.univ := by
  ext x
  simp

theorem hasLinearNM_p5GreedyR0 (m split : ℕ) (st : Fin m → Fin 5) :
    HasLinearNM (twoBlockP5Graph m split st) Finset.univ (p5GreedyR0 m split st) := by
  simpa only [p5GreedyR0, filter_full_eq_univ] using
    hasLinearNM_of_greedyTwoPtr (twoBlockP5Graph m split st) (fun _ _ => true) 0 m

theorem hasLinearNM_p5GreedyR63 (m split : ℕ) (st : Fin m → Fin 5) :
    HasLinearNM (twoBlockP5Graph m split st) Finset.univ (p5GreedyR63 m split st) := by
  simpa only [p5GreedyR63, filter_full_eq_univ] using
    hasLinearNM_of_greedyTwoPtr (twoBlockP5Graph m split st) (fun _ _ => false) 0 m

theorem hasLinearNM_p5GreedyR52 (m split : ℕ) (st : Fin m → Fin 5) :
    HasLinearNM (twoBlockP5Graph m split st) Finset.univ (p5GreedyR52 m split st) := by
  simpa only [p5GreedyR52, filter_full_eq_univ] using
    hasLinearNM_of_greedyTwoPtr (twoBlockP5Graph m split st) (fun _ r => (st r).val != 4) 0 m

theorem hasLinearNM_p5GreedyR56 (m split : ℕ) (st : Fin m → Fin 5) :
    HasLinearNM (twoBlockP5Graph m split st) Finset.univ (p5GreedyR56 m split st) := by
  simpa only [p5GreedyR56, filter_full_eq_univ] using
    hasLinearNM_of_greedyTwoPtr (twoBlockP5Graph m split st) (fun l _ => (st l).val == 0) 0 m

/-- Clique extraction on `twoBlockP5Graph`: any fiber `st = 0` or `st = 4` (across BOTH blocks!)
is a red clique, yielding `HasLinearNM` of size `⌊|fiber| / 2⌋`. -/
theorem hasLinearNM_twoBlockP5_clq0 (m split : ℕ) (st : Fin m → Fin 5) :
    HasLinearNM (twoBlockP5Graph m split st) Finset.univ
      ((Finset.univ.filter (fun x : Fin m => (st x).val = 0)).card / 2) := by
  refine (hasLinearNM_of_clique (S := Finset.univ.filter (fun x : Fin m => (st x).val = 0))
    (by omega) ?_).mono_set (Finset.filter_subset _ _)
  intro u hu v hv hne
  simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hu hv
  have h0u : st u = ⟨0, by decide⟩ := Fin.ext hu.2
  have h0v : st v = ⟨0, by decide⟩ := Fin.ext hv.2
  refine ⟨hne, ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    refine ⟨hlt, ?_⟩
    rw [h0u, h0v]
    split_ifs <;> decide
  · right
    refine ⟨hgt, ?_⟩
    rw [h0u, h0v]
    split_ifs <;> decide

theorem hasLinearNM_twoBlockP5_clq4 (m split : ℕ) (st : Fin m → Fin 5) :
    HasLinearNM (twoBlockP5Graph m split st) Finset.univ
      ((Finset.univ.filter (fun x : Fin m => (st x).val = 4)).card / 2) := by
  refine (hasLinearNM_of_clique (S := Finset.univ.filter (fun x : Fin m => (st x).val = 4))
    (by omega) ?_).mono_set (Finset.filter_subset _ _)
  intro u hu v hv hne
  simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hu hv
  have h4u : st u = ⟨4, by decide⟩ := Fin.ext hu.2
  have h4v : st v = ⟨4, by decide⟩ := Fin.ext hv.2
  refine ⟨hne, ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    refine ⟨hlt, ?_⟩
    rw [h4u, h4v]
    split_ifs <;> decide
  · right
    refine ⟨hgt, ?_⟩
    rw [h4u, h4v]
    split_ifs <;> decide

/-! ### Part 6: Direct Reduction Bridges to `OddStep` (`ℓ = 4`) -/

/-- Direct rank-extraction bridge: proving `HasRedNM (p5Graph M (2 * M) st) M` for arbitrary
5-state labelings `st : Fin (3 * M + 1) → Fin 5` immediately yields `HasRedNM (forcedRed r) M`
for every `L = 3` rank table `r`. -/
theorem odd_rank_extraction_of_p5 (M : ℕ) (hM : 1 ≤ M)
    (hP5 : ∀ st : Fin (3 * M + 1) → Fin 5, HasRedNM (p5Graph M (2 * M) st) M)
    (r : Fin (3 * M + 1) → Fin (3 * M + 1) → Fin 3) :
    HasRedNM (forcedRed r) M := by
  have hc1 : M < 3 * M + 1 := by omega
  have hc2 : 2 * M < 3 * M + 1 := by omega
  have h12 : M ≤ 2 * M := by omega
  let st : Fin (3 * M + 1) → Fin 5 :=
    fun x => p5Map (localTriple M (2 * M) (r ⟨0, by omega⟩) (r ⟨M, hc1⟩) (r ⟨2 * M, hc2⟩) x)
  exact (hP5 st).mono (p5Graph_le_forcedRed hc1 hc2 h12 r)

/-- Direct `UpperBound k 4` bridge for any odd `k ≥ 1` from `P5_clean` extraction. -/
theorem upper_bound_l_four_of_p5 (k : ℕ) (hk : 1 ≤ k) (hodd : k % 2 = 1)
    (hP5 : ∀ st : Fin (3 * k + 1) → Fin 5, HasRedNM (p5Graph k (2 * k) st) k) :
    UpperBound k 4 := by
  rw [upperBound_iff_rank_extraction k 4 (by decide)]
  have hb : ramseyBound k 4 = 3 * k + 1 := by
    unfold ramseyBound
    simp only [hodd, ↓reduceIte]
    omega
  rw [hb]
  exact odd_rank_extraction_of_p5 k hk hP5

end CyclicRamsey
