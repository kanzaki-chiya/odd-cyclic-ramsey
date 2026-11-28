module

public import CyclicRamsey.KThree

@[expose] public section

namespace CyclicRamsey

/-! ### Part 1: Linear nested matchings (`HasLinearNM`) -/

/-- A linear (strictly increasing in `Fin N`) nested matching of `p` red edges inside `S`. -/
def HasLinearNM {N : ℕ} (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (p : ℕ) : Prop :=
  ∃ f : Fin (2 * p) → Fin N, StrictMono f ∧ (∀ i, f i ∈ S) ∧
    ∀ i : Fin p, G.Adj (f (nmLeft i)) (f (nmRight i))

theorem hasLinearNM_zero {N : ℕ} (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) :
    HasLinearNM G S 0 := by
  refine ⟨Fin.elim0, ?_, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  intro i
  exact Fin.elim0 i

theorem HasLinearNM.hasRedNM {N p : ℕ} {G : SimpleGraph (Fin N)} {S : Finset (Fin N)}
    (hp : 1 ≤ p) (h : HasLinearNM G S p) : HasRedNM G p := by
  obtain ⟨f, hf_mono, _, he⟩ := h
  exact ⟨f, isCyclicOrdered_of_strictMono (by omega) hf_mono, he⟩

theorem HasLinearNM.mono_graph {N p : ℕ} {G H : SimpleGraph (Fin N)} {S : Finset (Fin N)}
    (hGH : G ≤ H) (h : HasLinearNM G S p) : HasLinearNM H S p := by
  obtain ⟨f, hf_mono, hf_mem, he⟩ := h
  exact ⟨f, hf_mono, hf_mem, fun i => hGH (he i)⟩

theorem HasLinearNM.mono_set {N p : ℕ} {G : SimpleGraph (Fin N)} {S T : Finset (Fin N)}
    (hST : S ⊆ T) (h : HasLinearNM G S p) : HasLinearNM G T p := by
  obtain ⟨f, hf_mono, hf_mem, he⟩ := h
  exact ⟨f, hf_mono, fun i => hST (hf_mem i), he⟩

theorem HasLinearNM.of_le {N p q : ℕ} {G : SimpleGraph (Fin N)} {S : Finset (Fin N)}
    (hpq : p ≤ q) (h : HasLinearNM G S q) : HasLinearNM G S p := by
  obtain ⟨f, hf_mono, hf_mem, he⟩ := h
  let ι : Fin (2 * p) → Fin (2 * q) := fun i =>
    if hi : i.val < p then ⟨i.val, by omega⟩
    else ⟨2 * q - 2 * p + i.val, by have := i.isLt; omega⟩
  have hι_mono : StrictMono ι := by
    intro i j hij
    have hi_lt := i.isLt
    have hj_lt := j.isLt
    change i.val < j.val at hij
    change (ι i).val < (ι j).val
    dsimp only [ι]
    split_ifs <;> simp only <;> omega
  refine ⟨fun i => f (ι i), hf_mono.comp hι_mono, fun i => hf_mem (ι i), ?_⟩
  intro i
  have hi := i.isLt
  have hL : ι (nmLeft i) = nmLeft ⟨i.val, by omega⟩ := by
    apply Fin.ext
    dsimp only [ι, nmLeft]
    exact congrArg Fin.val (dite_eq_left hi)
  have hR : ι (nmRight i) = nmRight ⟨i.val, by omega⟩ := by
    apply Fin.ext
    dsimp only [ι, nmRight]
    rw [dite_eq_right (by omega)]
    dsimp only
    omega
  dsimp only
  rw [hL, hR]
  exact he ⟨i.val, by omega⟩

theorem HasLinearNM.card_le {N p : ℕ} {G : SimpleGraph (Fin N)} {S : Finset (Fin N)}
    (h : HasLinearNM G S p) : 2 * p ≤ S.card := by
  obtain ⟨f, hf_mono, hf_mem, _⟩ := h
  have hmaps : Set.MapsTo f (Finset.univ : Finset (Fin (2 * p))) (S : Set (Fin N)) :=
    fun i _ => hf_mem i
  have hinj : Set.InjOn f (Finset.univ : Finset (Fin (2 * p))) :=
    fun _ _ _ _ heq => hf_mono.injective heq
  have hle := Finset.card_le_card_of_injOn f hmaps hinj
  simpa using hle

theorem hasLinearNM_of_clique {N p : ℕ} {G : SimpleGraph (Fin N)} {S : Finset (Fin N)}
    (hcard : 2 * p ≤ S.card) (hclique : G.IsClique (S : Set (Fin N))) :
    HasLinearNM G S p := by
  let emb : Fin S.card ↪o Fin N := S.orderEmbOfFin rfl
  let f : Fin (2 * p) → Fin N := fun i => emb ⟨i.val, by have := i.isLt; omega⟩
  have hf_mono : StrictMono f := fun i j hij =>
    emb.strictMono (by change i.val < j.val; exact hij)
  have hf_mem (i : Fin (2 * p)) : f i ∈ S :=
    Finset.orderEmbOfFin_mem S rfl ⟨i.val, by have := i.isLt; omega⟩
  refine ⟨f, hf_mono, hf_mem, ?_⟩
  intro i
  refine hclique (hf_mem (nmLeft i)) (hf_mem (nmRight i)) ?_
  intro h
  have hv := congrArg Fin.val (hf_mono.injective h)
  simp only [nmLeft, nmRight] at hv
  have := i.isLt
  omega

/-- A complete red bipartite graph between two strictly separated sets `U < V` of size `≥ s`
yields a linear nested matching of size `s` inside `U ∪ V`. -/
theorem hasLinearNM_of_bipartite {N s : ℕ} {G : SimpleGraph (Fin N)}
    {U V : Finset (Fin N)} (hU : s ≤ U.card) (hV : s ≤ V.card)
    (hsep : ∀ u ∈ U, ∀ v ∈ V, u < v)
    (hadj : ∀ u ∈ U, ∀ v ∈ V, G.Adj u v) :
    HasLinearNM G (U ∪ V) s := by
  let eU : Fin U.card ↪o Fin N := U.orderEmbOfFin rfl
  let eV : Fin V.card ↪o Fin N := V.orderEmbOfFin rfl
  let u : Fin s → Fin N := fun i => eU ⟨i.val, by have := i.isLt; omega⟩
  let v : Fin s → Fin N := fun j => eV ⟨j.val, by have := j.isLt; omega⟩
  have hu_mem (i : Fin s) : u i ∈ U :=
    Finset.orderEmbOfFin_mem U rfl ⟨i.val, by have := i.isLt; omega⟩
  have hv_mem (j : Fin s) : v j ∈ V :=
    Finset.orderEmbOfFin_mem V rfl ⟨j.val, by have := j.isLt; omega⟩
  have hu_mono : StrictMono u := fun i j hij =>
    eU.strictMono (by change i.val < j.val; exact hij)
  have hv_mono : StrictMono v := fun i j hij =>
    eV.strictMono (by change i.val < j.val; exact hij)
  let f : Fin (2 * s) → Fin N := fun i =>
    if hi : i.val < s then u ⟨i.val, hi⟩
    else v ⟨i.val - s, by have := i.isLt; omega⟩
  have hf_mono : StrictMono f := by
    intro i j hij
    have hi_lt := i.isLt
    have hj_lt := j.isLt
    change i.val < j.val at hij
    dsimp only [f]
    split_ifs
    all_goals first
      | omega
      | exact hu_mono (by change i.val < j.val; exact hij)
      | exact hsep (u _) (hu_mem _) (v _) (hv_mem _)
      | exact hv_mono (by change i.val - s < j.val - s; omega)
  have hf_mem (i : Fin (2 * s)) : f i ∈ U ∪ V := by
    dsimp only [f]
    split_ifs
    · exact Finset.mem_union_left V (hu_mem _)
    · exact Finset.mem_union_right U (hv_mem _)
  refine ⟨f, hf_mono, hf_mem, ?_⟩
  intro i
  have hi := i.isLt
  have hL : f (nmLeft i) = u i := by
    dsimp only [f, nmLeft]
    exact dite_eq_left hi
  have hR : f (nmRight i) = v ⟨s - 1 - i.val, by omega⟩ := by
    dsimp only [f, nmRight]
    rw [dite_eq_right (by omega)]
    exact congrArg v (Fin.ext (by dsimp only; omega))
  rw [hL, hR]
  exact hadj (u i) (hu_mem i) (v ⟨s - 1 - i.val, by omega⟩) (hv_mem _)

/-! ### Part 2: Two-arc separated concatenation (`hasRedNM_add_of_separated`) -/

/-- Two linear nested matchings of sizes `p` and `q` on strictly separated arcs `A < B`
combine into a cyclic red nested matching of size `p + q`. -/
theorem hasRedNM_add_of_separated {N p q : ℕ} (hpq : 1 ≤ p + q)
    {G : SimpleGraph (Fin N)} {A B : Finset (Fin N)}
    (hsep : ∀ a ∈ A, ∀ b ∈ B, a < b)
    (hA : HasLinearNM G A p) (hB : HasLinearNM G B q) :
    HasRedNM G (p + q) := by
  by_cases hp : p = 0
  · subst hp
    simpa using hB.hasRedNM (by omega)
  · have hp_pos : 1 ≤ p := by omega
    obtain ⟨f₁, hf₁_mono, hf₁_mem, he₁⟩ := hA
    obtain ⟨f₂, hf₂_mono, hf₂_mem, he₂⟩ := hB
    let f : Fin (2 * (p + q)) → Fin N := fun i =>
      if h1 : i.val < p then
        f₁ ⟨p + i.val, by omega⟩
      else if h2 : i.val < p + 2 * q then
        f₂ ⟨i.val - p, by omega⟩
      else
        f₁ ⟨i.val - (p + 2 * q), by have := i.isLt; omega⟩
    have hmono_lo : ∀ {i j : Fin (2 * (p + q))},
        i < j → j.val < p + 2 * q → f i < f j := by
      intro i j hij hj
      change i.val < j.val at hij
      dsimp only [f]
      split_ifs
      all_goals first
        | omega
        | exact hf₁_mono (by change p + i.val < p + j.val; omega)
        | exact hsep (f₁ _) (hf₁_mem _) (f₂ _) (hf₂_mem _)
        | exact hf₂_mono (by change i.val - p < j.val - p; omega)
    have hmono_hi : ∀ {i j : Fin (2 * (p + q))},
        i < j → p + 2 * q ≤ i.val → f i < f j := by
      intro i j hij hi
      change i.val < j.val at hij
      dsimp only [f]
      split_ifs
      all_goals first
        | omega
        | exact hf₁_mono (by change i.val - (p + 2 * q) < j.val - (p + 2 * q); omega)
    have hge : ∀ {i : Fin (2 * (p + q))},
        i.val < p + 2 * q → f ⟨0, by omega⟩ ≤ f i := by
      intro i hi
      by_cases h0 : i.val = 0
      · have heq : i = ⟨0, by omega⟩ := Fin.ext h0
        rw [heq]
      · exact le_of_lt (hmono_lo (by change 0 < i.val; omega) hi)
    have hlt : ∀ {i : Fin (2 * (p + q))},
        p + 2 * q ≤ i.val → f i < f ⟨0, by omega⟩ := by
      intro i hi
      have hi_lt := i.isLt
      have hf0 : f ⟨0, by omega⟩ = f₁ ⟨p, by omega⟩ := by
        dsimp only [f]
        exact dite_eq_left (by omega)
      have hfi : f i = f₁ ⟨i.val - (p + 2 * q), by omega⟩ := by
        dsimp only [f]
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      rw [hf0, hfi]
      exact hf₁_mono (by change i.val - (p + 2 * q) < p; omega)
    have hf_cyc : IsCyclicOrdered f := by
      refine ⟨by omega, ?_⟩
      intro i j hij
      change cyclicDist (f ⟨0, by omega⟩) (f i) < cyclicDist (f ⟨0, by omega⟩) (f j)
      rw [cyclicDist_lt_iff]
      by_cases hi : i.val < p + 2 * q
      · by_cases hj : j.val < p + 2 * q
        · exact Or.inl ⟨hge hi, hmono_lo hij hj⟩
        · exact Or.inr (Or.inl ⟨hge hi, hlt (by omega)⟩)
      · exact Or.inr (Or.inr ⟨hmono_hi hij (by omega),
          hlt (by change i.val < j.val at hij; omega)⟩)
    refine ⟨f, hf_cyc, ?_⟩
    intro i
    have hi := i.isLt
    by_cases h1 : i.val < p
    · let idx : Fin p := ⟨p - 1 - i.val, by omega⟩
      have hL : f (nmLeft i) = f₁ (nmRight idx) := by
        dsimp only [f, nmLeft]
        rw [dite_eq_left h1]
        exact congrArg f₁ (Fin.ext (by simp only [nmRight, idx]; omega))
      have hR : f (nmRight i) = f₁ (nmLeft idx) := by
        dsimp only [f, nmRight]
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        exact congrArg f₁ (Fin.ext (by simp only [nmLeft, idx]; omega))
      rw [hL, hR]
      exact (he₁ idx).symm
    · let idx : Fin q := ⟨i.val - p, by omega⟩
      have hL : f (nmLeft i) = f₂ (nmLeft idx) := by
        dsimp only [f, nmLeft]
        rw [dite_eq_right h1, dite_eq_left (by omega)]
      have hR : f (nmRight i) = f₂ (nmRight idx) := by
        dsimp only [f, nmRight]
        rw [dite_eq_right (by omega), dite_eq_left (by omega)]
        exact congrArg f₂ (Fin.ext (by simp only [idx]; omega))
      rw [hL, hR]
      exact he₂ idx

theorem not_hasLinearNM_add_of_separated {N p q k : ℕ} (hk : 1 ≤ k)
    {G : SimpleGraph (Fin N)} (havoid : ¬ HasRedNM G k)
    {A B : Finset (Fin N)} (hsep : ∀ a ∈ A, ∀ b ∈ B, a < b)
    (hA : HasLinearNM G A p) (hB : HasLinearNM G B q) :
    p + q ≤ k - 1 := by
  by_contra h
  have hge : k ≤ p + q := by omega
  have hnm := hasRedNM_add_of_separated (by omega) hsep hA hB
  exact havoid (hnm.of_le hk hge)

/-! ### Part 3: Single-cut inversion graph and `K_{s,s}` threshold-split lemma -/

/-- Single-cut inversion graph: two vertices `u < v` are adjacent iff `r u ≥ r v`. -/
def singleCutRed {N L : ℕ} (r : Fin N → Fin L) : SimpleGraph (Fin N) where
  Adj u v := (u < v ∧ r v ≤ r u) ∨ (v < u ∧ r u ≤ r v)
  symm := by
    constructor
    intro u v h
    exact h.symm
  loopless := by
    constructor
    intro u h
    rcases h with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> exact lt_irrefl u hlt

theorem singleCutRed_adj_of_le {N L : ℕ} {r : Fin N → Fin L}
    {u v : Fin N} (huv : u < v) (hr : r v ≤ r u) :
    (singleCutRed r).Adj u v :=
  Or.inl ⟨huv, hr⟩

theorem singleCutRed_adj_of_eq {N L : ℕ} {r : Fin N → Fin L}
    {u v : Fin N} (hne : u ≠ v) (hr : r u = r v) :
    (singleCutRed r).Adj u v := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl ⟨hlt, le_of_eq hr.symm⟩
  · exact Or.inr ⟨hgt, le_of_eq hr⟩

theorem singleCutRed_le_shift_forcedRed {N L : ℕ} [NeZero N]
    (r : Fin N → Fin N → Fin L) (a : Fin N) :
    singleCutRed (fun x => r a (x + a)) ≤ shiftGraph (forcedRed r) a := by
  intro x y hxy
  have hdx : cyclicDist a (x + a) = x.val := by
    rw [cyclicDist_eq_sub, add_sub_cancel_right]
  have hdy : cyclicDist a (y + a) = y.val := by
    rw [cyclicDist_eq_sub, add_sub_cancel_right]
  rcases hxy with ⟨hlt, hr⟩ | ⟨hlt, hr⟩
  · have hne : x + a ≠ y + a := fun h => ne_of_lt hlt (add_right_cancel h)
    have hlt' : cyclicDist a (x + a) < cyclicDist a (y + a) := by
      rw [hdx, hdy]; exact hlt
    exact ⟨hne, a, Or.inl ⟨hlt', hr⟩⟩
  · have hne : x + a ≠ y + a := fun h => ne_of_gt hlt (add_right_cancel h)
    have hlt' : cyclicDist a (y + a) < cyclicDist a (x + a) := by
      rw [hdx, hdy]; exact hlt
    exact ⟨hne, a, Or.inr ⟨hlt', hr⟩⟩

theorem singleCutRed_le_forcedRed_zero {N L : ℕ} [NeZero N]
    (r : Fin N → Fin N → Fin L) :
    singleCutRed (r 0) ≤ forcedRed r := by
  have h := singleCutRed_le_shift_forcedRed r 0
  intro x y hxy
  have h' : (shiftGraph (forcedRed r) 0).Adj x y := h (by simpa only [add_zero] using hxy)
  simpa only [shiftGraph, SimpleGraph.comap_adj, add_zero] using h'

/-- Any cyclic red `NM_{2k}` in the single-cut inversion graph at cut `a` lifts directly to
`forcedRed r`. -/
theorem hasRedNM_forcedRed_of_singleCut {N L k : ℕ} [NeZero N]
    {r : Fin N → Fin N → Fin L} (a : Fin N)
    (h : HasRedNM (singleCutRed (fun x => r a (x + a))) k) :
    HasRedNM (forcedRed r) k :=
  (hasRedNM_shift_iff (forcedRed r) a).mp
    (h.mono (singleCutRed_le_shift_forcedRed r a))

def rankBelow {N L : ℕ} (r : Fin N → Fin L) (c : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun v => (r v).val < c)

def rankAtLeast {N L : ℕ} (r : Fin N → Fin L) (c : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun v => c ≤ (r v).val)

theorem disjoint_rankBelow_rankAtLeast {N L : ℕ} (r : Fin N → Fin L) (c : ℕ) :
    Disjoint (rankBelow r c) (rankAtLeast r c) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  simp only [rankBelow, rankAtLeast, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  omega

theorem union_rankBelow_rankAtLeast {N L : ℕ} (r : Fin N → Fin L) (c : ℕ) :
    rankBelow r c ∪ rankAtLeast r c = Finset.univ := by
  ext v
  simp only [rankBelow, rankAtLeast, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and, iff_true]
  omega

theorem card_rankBelow_add_rankAtLeast {N L : ℕ} (r : Fin N → Fin L) (c : ℕ) :
    (rankBelow r c).card + (rankAtLeast r c).card = N := by
  rw [← Finset.card_union_of_disjoint (disjoint_rankBelow_rankAtLeast r c),
    union_rankBelow_rankAtLeast, Finset.card_univ, Fintype.card_fin]

theorem singleCutRed_adj_of_threshold {N L : ℕ} {r : Fin N → Fin L} {c : ℕ}
    {u v : Fin N} (hu : u ∈ rankAtLeast r c) (hv : v ∈ rankBelow r c) (huv : u < v) :
    (singleCutRed r).Adj u v := by
  simp only [rankAtLeast, rankBelow, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  exact Or.inl ⟨huv, show (r v).val ≤ (r u).val by omega⟩

/-- General `K_{s,s}` bipartite-inversion dichotomy for any two disjoint vertex sets `S_lo, S_hi`
where every forward pair `u ∈ S_hi, v ∈ S_lo` with `u < v` is red: either `G` contains a linear
nested matching of size `s` inside `S_hi ∪ S_lo`, or removing at most `s - 1` boundary elements
from each of `S_lo` and `S_hi` yields strictly separated subsets `A' < B'`. -/
theorem bipartite_inversion_dichotomy {N s : ℕ} (hs : 1 ≤ s)
    {G : SimpleGraph (Fin N)} {S_lo S_hi : Finset (Fin N)}
    (hdisj : Disjoint S_lo S_hi)
    (hinv : ∀ u ∈ S_hi, ∀ v ∈ S_lo, u < v → G.Adj u v) :
    HasLinearNM G (S_hi ∪ S_lo) s ∨
      ∃ A' B' : Finset (Fin N),
        A' ⊆ S_lo ∧ B' ⊆ S_hi ∧
        A'.card = S_lo.card - (s - 1) ∧
        B'.card = S_hi.card - (s - 1) ∧
        (∀ a ∈ A', ∀ b ∈ B', a < b) := by
  let eLo : Fin S_lo.card ↪o Fin N := S_lo.orderEmbOfFin rfl
  let eHi : Fin S_hi.card ↪o Fin N := S_hi.orderEmbOfFin rfl
  by_cases hcross : ∃ (h1 : s ≤ S_hi.card) (h2 : s ≤ S_lo.card),
      eHi ⟨s - 1, by omega⟩ < eLo ⟨S_lo.card - s, by omega⟩
  · obtain ⟨h1, h2, hlt⟩ := hcross
    left
    let U : Finset (Fin N) :=
      (Finset.univ : Finset (Fin s)).image (fun i => eHi ⟨i.val, by have := i.isLt; omega⟩)
    let V : Finset (Fin N) :=
      (Finset.univ : Finset (Fin s)).image
        (fun j => eLo ⟨S_lo.card - s + j.val, by have := j.isLt; omega⟩)
    have hU_sub : U ⊆ S_hi := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact Finset.orderEmbOfFin_mem S_hi rfl _
    have hV_sub : V ⊆ S_lo := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      exact Finset.orderEmbOfFin_mem S_lo rfl _
    have hU_card : U.card = s := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_fin s
      · intro i j hij
        have hv := congrArg Fin.val (eHi.injective hij)
        exact Fin.ext hv
    have hV_card : V.card = s := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_fin s
      · intro i j hij
        have hv := congrArg Fin.val (eLo.injective hij)
        dsimp only at hv
        exact Fin.ext (by omega)
    have hsep : ∀ u ∈ U, ∀ v ∈ V, u < v := by
      intro u hu v hv
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
      have hu_le : eHi ⟨i.val, by have := i.isLt; omega⟩ ≤ eHi ⟨s - 1, by omega⟩ :=
        eHi.monotone (by change i.val ≤ s - 1; have := i.isLt; omega)
      have hv_le : eLo ⟨S_lo.card - s, by omega⟩ ≤
          eLo ⟨S_lo.card - s + j.val, by have := j.isLt; omega⟩ :=
        eLo.monotone (by change S_lo.card - s ≤ S_lo.card - s + j.val; omega)
      exact lt_of_le_of_lt hu_le (lt_of_lt_of_le hlt hv_le)
    have hadj : ∀ u ∈ U, ∀ v ∈ V, G.Adj u v :=
      fun u hu v hv => hinv u (hU_sub hu) v (hV_sub hv) (hsep u hu v hv)
    have hlin := hasLinearNM_of_bipartite (by omega : s ≤ U.card) (by omega : s ≤ V.card) hsep hadj
    exact hlin.mono_set (Finset.union_subset_union hU_sub hV_sub)
  · right
    let A' : Finset (Fin N) :=
      (Finset.univ : Finset (Fin (S_lo.card - (s - 1)))).image
        (fun i => eLo ⟨i.val, by have := i.isLt; omega⟩)
    let B' : Finset (Fin N) :=
      (Finset.univ : Finset (Fin (S_hi.card - (s - 1)))).image
        (fun j => eHi ⟨j.val + (s - 1), by have := j.isLt; omega⟩)
    have hA'_sub : A' ⊆ S_lo := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
      exact Finset.orderEmbOfFin_mem S_lo rfl _
    have hB'_sub : B' ⊆ S_hi := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
      exact Finset.orderEmbOfFin_mem S_hi rfl _
    have hA'_card : A'.card = S_lo.card - (s - 1) := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_fin _
      · intro i j hij
        have hv := congrArg Fin.val (eLo.injective hij)
        exact Fin.ext hv
    have hB'_card : B'.card = S_hi.card - (s - 1) := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_fin _
      · intro i j hij
        have hv := congrArg Fin.val (eHi.injective hij)
        dsimp only at hv
        exact Fin.ext (by omega)
    refine ⟨A', B', hA'_sub, hB'_sub, hA'_card, hB'_card, ?_⟩
    intro a ha b hb
    rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
    have hi_lt := i.isLt
    have hj_lt := j.isLt
    have h1 : s ≤ S_hi.card := by omega
    have h2 : s ≤ S_lo.card := by omega
    have hnotlt : ¬ eHi ⟨s - 1, by omega⟩ < eLo ⟨S_lo.card - s, by omega⟩ :=
      fun hlt => hcross ⟨h1, h2, hlt⟩
    have hle : eLo ⟨S_lo.card - s, by omega⟩ ≤ eHi ⟨s - 1, by omega⟩ :=
      le_of_not_gt hnotlt
    have hne : eLo ⟨S_lo.card - s, by omega⟩ ≠ eHi ⟨s - 1, by omega⟩ := by
      intro heq
      have hmemLo := Finset.orderEmbOfFin_mem S_lo rfl ⟨S_lo.card - s, by omega⟩
      have hmemHi := Finset.orderEmbOfFin_mem S_hi rfl ⟨s - 1, by omega⟩
      rw [heq] at hmemLo
      exact Finset.disjoint_left.mp hdisj hmemLo hmemHi
    have hstrict : eLo ⟨S_lo.card - s, by omega⟩ < eHi ⟨s - 1, by omega⟩ :=
      lt_of_le_of_ne hle hne
    have ha_le : eLo ⟨i.val, by omega⟩ ≤ eLo ⟨S_lo.card - s, by omega⟩ :=
      eLo.monotone (by change i.val ≤ S_lo.card - s; omega)
    have hb_le : eHi ⟨s - 1, by omega⟩ ≤ eHi ⟨j.val + (s - 1), by omega⟩ :=
      eHi.monotone (by change s - 1 ≤ j.val + (s - 1); omega)
    exact lt_of_le_of_lt ha_le (lt_of_lt_of_le hstrict hb_le)

/-- Single-cut `K_{s,s}` threshold dichotomy for `singleCutRed r`: at any threshold `c` and
size `s ≥ 1`, either `singleCutRed r` has a linear nested matching of size `s` (hence `HasRedNM`),
or deleting `s - 1` boundary vertices from `rankBelow r c` and `rankAtLeast r c` yields strictly
separated subsets `A' < B'`. -/
theorem singleCut_threshold_dichotomy {N L s : ℕ} (hs : 1 ≤ s)
    (r : Fin N → Fin L) (c : ℕ) :
    HasLinearNM (singleCutRed r) Finset.univ s ∨
      ∃ A' B' : Finset (Fin N),
        A' ⊆ rankBelow r c ∧ B' ⊆ rankAtLeast r c ∧
        A'.card = (rankBelow r c).card - (s - 1) ∧
        B'.card = (rankAtLeast r c).card - (s - 1) ∧
        (∀ a ∈ A', ∀ b ∈ B', a < b) := by
  have h := bipartite_inversion_dichotomy (G := singleCutRed r) hs
    (disjoint_rankBelow_rankAtLeast r c)
    (fun u hu v hv huv => singleCutRed_adj_of_threshold hu hv huv)
  have hunion : rankAtLeast r c ∪ rankBelow r c = Finset.univ := by
    rw [Finset.union_comm, union_rankBelow_rankAtLeast]
  rwa [hunion] at h

/-- Full `K_{s,s}`-Split Lemma under `¬ HasRedNM (singleCutRed r) k`: for any threshold `c`,
there exists a crossing count `t ≤ k - 1` with `HasLinearNM (singleCutRed r) univ t` and
strictly separated subsets `A' ⊆ rankBelow r c`, `B' ⊆ rankAtLeast r c` losing at most `t`
vertices on each side, whose linear nested matching capacities sum to at most `k - 1`. -/
theorem singleCut_threshold_split {N L k : ℕ} (hk : 1 ≤ k)
    (r : Fin N → Fin L) (havoid : ¬ HasRedNM (singleCutRed r) k) (c : ℕ) :
    ∃ t : ℕ, t ≤ k - 1 ∧
      HasLinearNM (singleCutRed r) Finset.univ t ∧
      ∃ A' B' : Finset (Fin N),
        A' ⊆ rankBelow r c ∧ B' ⊆ rankAtLeast r c ∧
        A'.card = (rankBelow r c).card - t ∧
        B'.card = (rankAtLeast r c).card - t ∧
        (∀ a ∈ A', ∀ b ∈ B', a < b) ∧
        (∀ p q : ℕ, HasLinearNM (singleCutRed r) A' p →
          HasLinearNM (singleCutRed r) B' q → p + q ≤ k - 1) := by
  classical
  let T : Finset ℕ :=
    (Finset.range k).filter (fun t => HasLinearNM (singleCutRed r) Finset.univ t)
  have hT_ne : T.Nonempty := by
    refine ⟨0, ?_⟩
    simp only [T, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hasLinearNM_zero _ _⟩
  let t : ℕ := T.max' hT_ne
  have ht_mem : t ∈ T := Finset.max'_mem T hT_ne
  have ht_lt : t < k := (Finset.mem_range.mp (Finset.mem_filter.mp ht_mem).1)
  have ht_lin : HasLinearNM (singleCutRed r) Finset.univ t := (Finset.mem_filter.mp ht_mem).2
  have ht_not_succ : ¬ HasLinearNM (singleCutRed r) Finset.univ (t + 1) := by
    intro hsucc
    by_cases hlt : t + 1 < k
    · have hmem : t + 1 ∈ T := by
        simp only [T, Finset.mem_filter, Finset.mem_range]
        exact ⟨hlt, hsucc⟩
      have hle : t + 1 ≤ t := Finset.le_max' T (t + 1) hmem
      omega
    · have heq : t + 1 = k := by omega
      rw [heq] at hsucc
      exact havoid (hsucc.hasRedNM hk)
  rcases singleCut_threshold_dichotomy (s := t + 1) (by omega) r c with hlin | ⟨A', B', hA', hB', hcA, hcB, hsep⟩
  · exact absurd hlin ht_not_succ
  · refine ⟨t, by omega, ht_lin, A', B', hA', hB', ?_, ?_, hsep, ?_⟩
    · simpa using hcA
    · simpa using hcB
    · intro p q hp hq
      exact not_hasLinearNM_add_of_separated hk havoid hsep hp hq

#print axioms hasLinearNM_of_bipartite
#print axioms hasRedNM_add_of_separated
#print axioms hasRedNM_forcedRed_of_singleCut
#print axioms bipartite_inversion_dichotomy
#print axioms singleCut_threshold_split

end CyclicRamsey
