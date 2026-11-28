module

public import CyclicRamsey.ForcedRed
public import CyclicRamsey.ChordGaps
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace CyclicRamsey

private theorem cyclicDist_inj {N : ℕ} (a : Fin N) :
    Function.Injective (cyclicDist a) := by
  have hN : N ≠ 0 := by have := a.isLt; omega
  let : NeZero N := ⟨hN⟩
  intro x y h
  rw [cyclicDist_eq_sub, cyclicDist_eq_sub] at h
  have hsub : x - a = y - a := Fin.ext h
  simpa using congrArg (· + a) hsub

/-! ### Part 1: Downward monotonicity of `HasRedNM` and the general chord-splits-clique lemma -/

/-- Any cyclic nested matching of size `m` contains one of every positive size `k ≤ m`. -/
theorem HasRedNM.of_le {N k m : ℕ} {G : SimpleGraph (Fin N)}
    (hk : 1 ≤ k) (hkm : k ≤ m) (h : HasRedNM G m) : HasRedNM G k := by
  obtain ⟨f, hf, he⟩ := h
  let ι : Fin (2 * k) → Fin (2 * m) := fun p =>
    if hp : p.val < k then ⟨p.val, by omega⟩
    else ⟨2 * m - 2 * k + p.val, by have := p.isLt; omega⟩
  have hι_mono : StrictMono ι := by
    intro p q hpq
    have hp_lt := p.isLt
    have hq_lt := q.isLt
    change p.val < q.val at hpq
    change (ι p).val < (ι q).val
    dsimp only [ι]
    split_ifs <;> simp only <;> omega
  refine ⟨fun p => f (ι p), isCyclicOrdered_comp_right (by omega) hι_mono hf, ?_⟩
  intro i
  have hi := i.isLt
  have hL : ι (nmLeft i) = nmLeft ⟨i.val, by omega⟩ := by
    apply Fin.ext
    dsimp only [ι, nmLeft]
    rw [dite_eq_left hi]
  have hR : ι (nmRight i) = nmRight ⟨i.val, by omega⟩ := by
    apply Fin.ext
    dsimp only [ι, nmRight]
    rw [dite_eq_right (by omega)]
    dsimp only
    omega
  dsimp only
  rw [hL, hR]
  exact he ⟨i.val, by omega⟩

theorem chord_splits_clique_card_add {N : ℕ} {X : Finset (Fin N)}
    {u v : Fin N} (hv : v ∉ X) :
    (X.filter (fun x => cyclicDist u x < cyclicDist u v)).card +
      (X.filter (fun x => cyclicDist u v < cyclicDist u x)).card = X.card := by
  let A := X.filter (fun x => cyclicDist u x < cyclicDist u v)
  let B := X.filter (fun x => cyclicDist u v < cyclicDist u x)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [A, B, Finset.mem_filter] at h1 h2
    omega
  have hunion : A ∪ B = X := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      have hxv : x ≠ v := fun h => hv (h ▸ hx)
      have hne : cyclicDist u x ≠ cyclicDist u v := fun h => hxv (cyclicDist_inj u h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hx, hlt⟩
      · exact Or.inr ⟨hx, hgt⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private theorem chord_splits_clique_nm_zero {N : ℕ} [NeZero N]
    {H : SimpleGraph (Fin N)} {v : Fin N} (h0v : H.Adj 0 v)
    {A B : Finset (Fin N)}
    (hA_lt : ∀ x ∈ A, 0 < x.val ∧ x.val < v.val)
    (hB_gt : ∀ y ∈ B, v.val < y.val)
    (hA_clique : H.IsClique (A : Set (Fin N)))
    (hB_clique : H.IsClique (B : Set (Fin N))) :
    HasRedNM H (A.card / 2 + B.card / 2 + 1) := by
  let p := A.card / 2
  let q := B.card / 2
  let eA : Fin A.card ↪o Fin N := A.orderEmbOfFin rfl
  let eB : Fin B.card ↪o Fin N := B.orderEmbOfFin rfl
  let a : Fin (2 * p) → Fin N := fun i => eA ⟨i.val, by have := i.isLt; omega⟩
  let b : Fin (2 * q) → Fin N := fun j => eB ⟨j.val, by have := j.isLt; omega⟩
  have ha_mem (i : Fin (2 * p)) : a i ∈ A :=
    Finset.orderEmbOfFin_mem A rfl ⟨i.val, by have := i.isLt; omega⟩
  have hb_mem (j : Fin (2 * q)) : b j ∈ B :=
    Finset.orderEmbOfFin_mem B rfl ⟨j.val, by have := j.isLt; omega⟩
  have ha_mono : StrictMono a := fun i j hij =>
    eA.strictMono (by change i.val < j.val; exact hij)
  have hb_mono : StrictMono b := fun i j hij =>
    eB.strictMono (by change i.val < j.val; exact hij)
  have ha_pos (i : Fin (2 * p)) : (0 : Fin N) < a i := by
    change (0 : Fin N).val < (a i).val
    simp only [Fin.val_zero]
    exact (hA_lt (a i) (ha_mem i)).1
  have ha_lt_v (i : Fin (2 * p)) : a i < v := (hA_lt (a i) (ha_mem i)).2
  have hv_lt_b (j : Fin (2 * q)) : v < b j := hB_gt (b j) (hb_mem j)
  have h0_lt_v : (0 : Fin N) < v := by
    change (0 : Fin N).val < v.val
    simp only [Fin.val_zero]
    have hne : v.val ≠ 0 := fun h => h0v.ne.symm (Fin.ext (by simpa using h))
    omega
  let f : Fin (2 * (p + q + 1)) → Fin N := fun i =>
    if h1 : i.val < p then
      a ⟨p + i.val, by omega⟩
    else if h2 : i.val = p then
      v
    else if h3 : i.val < p + 2 * q + 1 then
      b ⟨i.val - (p + 1), by omega⟩
    else if h4 : i.val = p + 2 * q + 1 then
      0
    else
      a ⟨i.val - (p + 2 * q + 2), by have := i.isLt; omega⟩
  have hmono_lo : ∀ {i j : Fin (2 * (p + q + 1))},
      i < j → j.val < p + 2 * q + 1 → f i < f j := by
    intro i j hij hj
    change i.val < j.val at hij
    dsimp only [f]
    split_ifs
    all_goals first
      | omega
      | exact ha_mono (by change p + i.val < p + j.val; omega)
      | exact ha_lt_v _
      | exact lt_trans (ha_lt_v _) (hv_lt_b _)
      | exact hv_lt_b _
      | exact hb_mono (by change i.val - (p + 1) < j.val - (p + 1); omega)
  have hmono_hi : ∀ {i j : Fin (2 * (p + q + 1))},
      i < j → p + 2 * q + 1 ≤ i.val → f i < f j := by
    intro i j hij hi
    change i.val < j.val at hij
    dsimp only [f]
    split_ifs
    all_goals first
      | omega
      | exact ha_pos _
      | exact ha_mono (by change i.val - (p + 2 * q + 2) < j.val - (p + 2 * q + 2); omega)
  have hge : ∀ {i : Fin (2 * (p + q + 1))},
      i.val < p + 2 * q + 1 → f ⟨0, by omega⟩ ≤ f i := by
    intro i hi
    by_cases h0 : i.val = 0
    · have heq : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [heq]
    · exact le_of_lt (hmono_lo (by change 0 < i.val; omega) hi)
  have hlt : ∀ {i : Fin (2 * (p + q + 1))},
      p + 2 * q + 1 ≤ i.val → f i < f ⟨0, by omega⟩ := by
    intro i hi
    have hi_lt := i.isLt
    by_cases hp : 0 < p
    · have hf0 : f ⟨0, by omega⟩ = a ⟨p, by omega⟩ := by
        dsimp only [f]
        exact dite_eq_left hp
      rw [hf0]
      by_cases heq : i.val = p + 2 * q + 1
      · have hfi : f i = 0 := by
          dsimp only [f]
          rw [dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right (by omega), dite_eq_left heq]
        rw [hfi]
        exact ha_pos _
      · have hfi : f i = a ⟨i.val - (p + 2 * q + 2), by omega⟩ := by
          dsimp only [f]
          rw [dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right (by omega), dite_eq_right heq]
        rw [hfi]
        exact ha_mono (by change i.val - (p + 2 * q + 2) < p; omega)
    · have heq : i.val = p + 2 * q + 1 := by omega
      have hf0 : f ⟨0, by omega⟩ = v := by
        dsimp only [f]
        rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      have hfi : f i = 0 := by
        dsimp only [f]
        rw [dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_right (by omega), dite_eq_left heq]
      rw [hf0, hfi]
      exact h0_lt_v
  have hf_cyc : IsCyclicOrdered f := by
    refine ⟨by omega, ?_⟩
    intro i j hij
    change cyclicDist (f ⟨0, by omega⟩) (f i) < cyclicDist (f ⟨0, by omega⟩) (f j)
    rw [cyclicDist_lt_iff]
    by_cases hi : i.val < p + 2 * q + 1
    · by_cases hj : j.val < p + 2 * q + 1
      · exact Or.inl ⟨hge hi, hmono_lo hij hj⟩
      · exact Or.inr (Or.inl ⟨hge hi, hlt (by omega)⟩)
    · exact Or.inr (Or.inr ⟨hmono_hi hij (by omega),
        hlt (by change i.val < j.val at hij; omega)⟩)
  refine ⟨f, hf_cyc, ?_⟩
  intro i
  have hi := i.isLt
  by_cases h1 : i.val < p
  · have hL : f (nmLeft i) = a ⟨p + i.val, by omega⟩ := by
      dsimp only [f, nmLeft]
      exact dite_eq_left h1
    have hR : f (nmRight i) = a ⟨p - 1 - i.val, by omega⟩ := by
      dsimp only [f, nmRight]
      rw [dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_right (by omega)]
      exact congrArg a (Fin.ext (by dsimp only; omega))
    rw [hL, hR]
    refine hA_clique (ha_mem _) (ha_mem _) ?_
    intro h
    have hv := congrArg Fin.val (ha_mono.injective h)
    dsimp only at hv
    omega
  · by_cases h2 : i.val = p
    · have hL : f (nmLeft i) = v := by
        dsimp only [f, nmLeft]
        rw [dite_eq_right (by omega), dite_eq_left h2]
      have hR : f (nmRight i) = 0 := by
        dsimp only [f, nmRight]
        rw [dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_right (by omega), dite_eq_left (by omega)]
      rw [hL, hR]
      exact h0v.symm
    · have hL : f (nmLeft i) = b ⟨i.val - (p + 1), by omega⟩ := by
        dsimp only [f, nmLeft]
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      have hR : f (nmRight i) = b ⟨p + 2 * q - i.val, by omega⟩ := by
        dsimp only [f, nmRight]
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
        exact congrArg b (Fin.ext (by dsimp only; omega))
      rw [hL, hR]
      refine hB_clique (hb_mem _) (hb_mem _) ?_
      intro h
      have hv := congrArg Fin.val (hb_mono.injective h)
      dsimp only at hv
      omega

/-- General chord-splits-clique lemma: a red edge `{u, v}` outside a red clique `X` splitting
`X` into open-arc halves `A` and `B` yields a cyclic nested matching of size
`A.card / 2 + B.card / 2 + 1`. -/
theorem chord_splits_clique_nm {N : ℕ} {G : SimpleGraph (Fin N)}
    {X : Finset (Fin N)} (hclique : G.IsClique (X : Set (Fin N)))
    {u v : Fin N} (hu : u ∉ X) (hv : v ∉ X) (huv : G.Adj u v) :
    HasRedNM G
      ((X.filter (fun x => cyclicDist u x < cyclicDist u v)).card / 2 +
       (X.filter (fun x => cyclicDist u v < cyclicDist u x)).card / 2 + 1) := by
  have hN : N ≠ 0 := by have := u.isLt; omega
  let : NeZero N := ⟨hN⟩
  let A := X.filter (fun x => cyclicDist u x < cyclicDist u v)
  let B := X.filter (fun x => cyclicDist u v < cyclicDist u x)
  let A' := A.image (fun x => x - u)
  let B' := B.image (fun x => x - u)
  have hsub_inj : Function.Injective (fun x : Fin N => x - u) := by
    intro x y h
    simpa using congrArg (· + u) h
  have hA_card : A'.card = A.card := Finset.card_image_of_injective A hsub_inj
  have hB_card : B'.card = B.card := Finset.card_image_of_injective B hsub_inj
  have h0v : (shiftGraph G u).Adj 0 (v - u) := by
    change G.Adj (0 + u) ((v - u) + u)
    simpa only [zero_add, sub_add_cancel] using huv
  have hA'_lt : ∀ x' ∈ A', 0 < x'.val ∧ x'.val < (v - u).val := by
    intro x' hx'
    rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
    simp only [A, Finset.mem_filter] at hx
    have hxu : u ≠ x := fun h => hu (h ▸ hx.1)
    have hpos := cyclicDist_pos_of_ne hxu
    rw [cyclicDist_eq_sub] at hpos
    have hlt := hx.2
    rw [cyclicDist_eq_sub, cyclicDist_eq_sub] at hlt
    exact ⟨hpos, hlt⟩
  have hB'_gt : ∀ y' ∈ B', (v - u).val < y'.val := by
    intro y' hy'
    rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
    simp only [B, Finset.mem_filter] at hy
    have hgt := hy.2
    rw [cyclicDist_eq_sub, cyclicDist_eq_sub] at hgt
    exact hgt
  have hA'_clique : (shiftGraph G u).IsClique (A' : Set (Fin N)) := by
    intro x' hx' y' hy' hne
    rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
    change G.Adj ((x - u) + u) ((y - u) + u)
    rw [sub_add_cancel, sub_add_cancel]
    have hxy : x ≠ y := fun h => hne (by rw [h])
    exact hclique (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
  have hB'_clique : (shiftGraph G u).IsClique (B' : Set (Fin N)) := by
    intro x' hx' y' hy' hne
    rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
    change G.Adj ((x - u) + u) ((y - u) + u)
    rw [sub_add_cancel, sub_add_cancel]
    have hxy : x ≠ y := fun h => hne (by rw [h])
    exact hclique (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
  have _ := hv
  rw [← hasRedNM_shift_iff G u, ← hA_card, ← hB_card]
  exact chord_splits_clique_nm_zero h0v hA'_lt hB'_gt hA'_clique hB'_clique

/-! ### Part 2: Complement independence and bipartiteness corollaries (all `k ≥ 1`) -/

/-- If `¬ HasRedNM G k` and `X` is a red clique of size `≥ 2k - 1`, then `V \ X` is a
red independent set. -/
theorem clique_compl_indep_of_card_ge {N k : ℕ} (hk : 1 ≤ k)
    {G : SimpleGraph (Fin N)} (havoid : ¬ HasRedNM G k)
    {X : Finset (Fin N)} (hclique : G.IsClique (X : Set (Fin N)))
    (hcard : 2 * k - 1 ≤ X.card)
    {u v : Fin N} (hu : u ∉ X) (hv : v ∉ X) :
    ¬ G.Adj u v := by
  intro huv
  have hnm := chord_splits_clique_nm hclique hu hv huv
  have hsum := chord_splits_clique_card_add (u := u) hv
  exact havoid (hnm.of_le hk (by omega))

def countBefore {N : ℕ} (X : Finset (Fin N)) (v : Fin N) : ℕ :=
  (X.filter (fun x => x.val < v.val)).card

def complEven {N : ℕ} (X : Finset (Fin N)) : Finset (Fin N) :=
  (Finset.univ \ X).filter (fun v => countBefore X v % 2 = 0)

def complOdd {N : ℕ} (X : Finset (Fin N)) : Finset (Fin N) :=
  (Finset.univ \ X).filter (fun v => countBefore X v % 2 = 1)

theorem disjoint_complEven_complOdd {N : ℕ} (X : Finset (Fin N)) :
    Disjoint (complEven X) (complOdd X) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  simp only [complEven, complOdd, Finset.mem_filter] at h1 h2
  omega

theorem union_complEven_complOdd {N : ℕ} (X : Finset (Fin N)) :
    complEven X ∪ complOdd X = Finset.univ \ X := by
  ext v
  simp only [complEven, complOdd, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    by_cases hp : countBefore X v % 2 = 0
    · exact Or.inl ⟨h, hp⟩
    · exact Or.inr ⟨h, by omega⟩

theorem card_complEven_add_complOdd {N : ℕ} (X : Finset (Fin N)) :
    (complEven X).card + (complOdd X).card = (Finset.univ \ X).card := by
  rw [← Finset.card_union_of_disjoint (disjoint_complEven_complOdd X),
    union_complEven_complOdd]

private theorem card_filter_cyclicDist_of_lt {N : ℕ} {X : Finset (Fin N)}
    {u v : Fin N} (hu : u ∉ X) (hv : v ∉ X) (huv : u < v) :
    countBefore X u + (X.filter (fun x => cyclicDist u x < cyclicDist u v)).card =
      countBefore X v := by
  let L := X.filter (fun x => x.val < u.val)
  let A := X.filter (fun x => cyclicDist u x < cyclicDist u v)
  let R := X.filter (fun x => x.val < v.val)
  have hA_iff (x : Fin N) (hx : x ∈ X) :
      cyclicDist u x < cyclicDist u v ↔ u.val < x.val ∧ x.val < v.val := by
    rw [cyclicDist_lt_iff]
    have hxu : x ≠ u := fun h => hu (h ▸ hx)
    have hxu_val : x.val ≠ u.val := fun h => hxu (Fin.ext h)
    have huv_val : u.val < v.val := huv
    change (u.val ≤ x.val ∧ x.val < v.val) ∨ (u.val ≤ x.val ∧ v.val < u.val) ∨
      (x.val < v.val ∧ v.val < u.val) ↔ u.val < x.val ∧ x.val < v.val
    omega
  have hdisj : Disjoint L A := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [L, A, Finset.mem_filter] at h1 h2
    have h2' := (hA_iff x h2.1).mp h2.2
    omega
  have hunion : L ∪ A = R := by
    ext x
    simp only [L, A, R, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, hlt⟩ | ⟨hx, hlt⟩)
      · have huv_val : u.val < v.val := huv
        exact ⟨hx, by omega⟩
      · exact ⟨hx, ((hA_iff x hx).mp hlt).2⟩
    · rintro ⟨hx, hlt⟩
      have hxu : x ≠ u := fun h => hu (h ▸ hx)
      have hxu_val : x.val ≠ u.val := fun h => hxu (Fin.ext h)
      by_cases h : x.val < u.val
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, (hA_iff x hx).mpr ⟨by omega, hlt⟩⟩
  have _ := hv
  change L.card + A.card = R.card
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

theorem clique_compl_same_parity_not_adj {N k : ℕ} (hk : 1 ≤ k)
    {G : SimpleGraph (Fin N)} (havoid : ¬ HasRedNM G k)
    {X : Finset (Fin N)} (hclique : G.IsClique (X : Set (Fin N)))
    (hcard : X.card = 2 * k - 2)
    {u v : Fin N} (hu : u ∉ X) (hv : v ∉ X)
    (hpar : countBefore X u % 2 = countBefore X v % 2) :
    ¬ G.Adj u v := by
  intro huv
  have hAux : ∀ a b : Fin N, a ∉ X → b ∉ X → a < b →
      countBefore X a % 2 = countBefore X b % 2 → G.Adj a b → False := by
    intro a b ha hb hab hpb hab_adj
    have hnm := chord_splits_clique_nm hclique ha hb hab_adj
    have hsum := chord_splits_clique_card_add (u := a) hb
    have hdiff := card_filter_cyclicDist_of_lt ha hb hab
    exact havoid (hnm.of_le hk (by omega))
  rcases lt_or_gt_of_ne huv.ne with hlt | hgt
  · exact hAux u v hu hv hlt hpar huv
  · exact hAux v u hv hu hgt hpar.symm huv.symm

/-- If `¬ HasRedNM G k` and `X` is a red clique of size `2k - 2`, then `V \ X` splits into
two red independent sets `complEven X` and `complOdd X`. -/
theorem clique_compl_bipartite_of_card_eq {N k : ℕ} (hk : 1 ≤ k)
    {G : SimpleGraph (Fin N)} (havoid : ¬ HasRedNM G k)
    {X : Finset (Fin N)} (hclique : G.IsClique (X : Set (Fin N)))
    (hcard : X.card = 2 * k - 2) :
    (∀ u ∈ complEven X, ∀ v ∈ complEven X, ¬ G.Adj u v) ∧
    (∀ u ∈ complOdd X, ∀ v ∈ complOdd X, ¬ G.Adj u v) := by
  constructor
  · intro u hu v hv
    simp only [complEven, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hu hv
    exact clique_compl_same_parity_not_adj hk havoid hclique hcard hu.1 hv.1 (by omega)
  · intro u hu v hv
    simp only [complOdd, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hu hv
    exact clique_compl_same_parity_not_adj hk havoid hclique hcard hu.1 hv.1 (by omega)

/-! ### Part 3: Clique-cover theorem for `k = 3`, `odd_rank_extraction_two`, and `UpperBound 3 ℓ` -/

private theorem card_indep_disjoint_fiber_le {N L : ℕ}
    {G : SimpleGraph (Fin N)}
    {f : Fin N → Fin L}
    (hfib : ∀ u v : Fin N, u ≠ v → f u = f v → G.Adj u v)
    (q : Fin L) {S : Finset (Fin N)}
    (hdisj : ∀ u ∈ S, f u ≠ q)
    (hindep : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) :
    S.card ≤ L - 1 := by
  have hmaps : Set.MapsTo f (S : Set (Fin N)) ((Finset.univ.erase q : Finset (Fin L)) : Set (Fin L)) := by
    intro u hu
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
    exact hdisj u hu
  have hinj : Set.InjOn f (S : Set (Fin N)) := by
    intro u hu v hv hfu
    by_contra hne
    exact hindep u hu v hv (hfib u v hne hfu)
  have hle := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_fin] at hle
  exact hle

private theorem card_add_compl_sdiff {N : ℕ} (X : Finset (Fin N)) :
    X.card + (Finset.univ \ X).card = N := by
  have hdisj : Disjoint X (Finset.univ \ X) := Finset.disjoint_sdiff
  have hunion : X ∪ (Finset.univ \ X) = Finset.univ := by
    ext x
    simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

/-- Any graph on `3L + 1` vertices (`L ≥ 2`) whose vertices are covered by `L` red cliques
contains a cyclic red nested matching `NM_6`. -/
theorem clique_cover_nm_three {L : ℕ} (hL : 2 ≤ L)
    (G : SimpleGraph (Fin (3 * L + 1)))
    (f : Fin (3 * L + 1) → Fin L)
    (hfib : ∀ u v : Fin (3 * L + 1), u ≠ v → f u = f v → G.Adj u v) :
    HasRedNM G 3 := by
  by_contra havoid
  let V : Fin L → Finset (Fin (3 * L + 1)) := fun q => Finset.univ.filter (fun v => f v = q)
  have hV_clique (q : Fin L) : G.IsClique ((V q : Finset _) : Set (Fin (3 * L + 1))) := by
    intro u hu v hv hne
    simp only [V, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact hfib u v hne (hu.trans hv.symm)
  have hsum : 3 * L + 1 = ∑ q : Fin L, (V q).card := by
    simpa [V] using
      (Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _))
  have hex : ∃ q : Fin L, 4 ≤ (V q).card := by
    by_contra hall
    have hle : ∑ q : Fin L, (V q).card ≤ ∑ _q : Fin L, 3 :=
      Finset.sum_le_sum (fun q _ => by
        by_contra hgt
        exact hall ⟨q, by omega⟩)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    omega
  obtain ⟨q, hq4⟩ := hex
  have htot := card_add_compl_sdiff (V q)
  by_cases hq6 : 6 ≤ (V q).card
  · exact havoid (hasRedNM_of_clique (by decide) (by omega) (hV_clique q))
  · by_cases hq5 : (V q).card = 5
    · have hindep : ∀ u ∈ Finset.univ \ V q, ∀ v ∈ Finset.univ \ V q, ¬ G.Adj u v := by
        intro u hu v hv
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hu hv
        exact clique_compl_indep_of_card_ge (k := 3) (by decide) havoid (hV_clique q)
          (by omega) hu hv
      have hdisj : ∀ u ∈ Finset.univ \ V q, f u ≠ q := by
        intro u hu
        simp only [V, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact hu
      have hcard_le := card_indep_disjoint_fiber_le hfib q hdisj hindep
      omega
    · have hq4_eq : (V q).card = 4 := by omega
      obtain ⟨heven, hodd⟩ :=
        clique_compl_bipartite_of_card_eq (k := 3) (by decide) havoid (hV_clique q) (by omega)
      have hdisjE : ∀ u ∈ complEven (V q), f u ≠ q := by
        intro u hu
        simp only [complEven, V, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
          true_and] at hu
        exact hu.1
      have hdisjO : ∀ u ∈ complOdd (V q), f u ≠ q := by
        intro u hu
        simp only [complOdd, V, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
          true_and] at hu
        exact hu.1
      have hE_le := card_indep_disjoint_fiber_le hfib q hdisjE heven
      have hO_le := card_indep_disjoint_fiber_le hfib q hdisjO hodd
      have hEO := card_complEven_add_complOdd (V q)
      omega

/-- Extremal stability for `k = 3`: on `3L` vertices (`L ≥ 3`), any `NM_6`-free graph with
an `L`-clique cover must have every clique fiber of size exactly `3`. -/
theorem clique_cover_nm_three_extremal_card {L : ℕ} (hL : 3 ≤ L)
    {G : SimpleGraph (Fin (3 * L))} (havoid : ¬ HasRedNM G 3)
    (f : Fin (3 * L) → Fin L)
    (hfib : ∀ u v : Fin (3 * L), u ≠ v → f u = f v → G.Adj u v)
    (q : Fin L) :
    (Finset.univ.filter (fun v => f v = q)).card = 3 := by
  let V : Fin L → Finset (Fin (3 * L)) := fun r => Finset.univ.filter (fun v => f v = r)
  have hV_clique (r : Fin L) : G.IsClique ((V r : Finset _) : Set (Fin (3 * L))) := by
    intro u hu v hv hne
    simp only [V, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact hfib u v hne (hu.trans hv.symm)
  have hle3 (r : Fin L) : (V r).card ≤ 3 := by
    by_contra hgt
    have h4 : 4 ≤ (V r).card := by omega
    have htot := card_add_compl_sdiff (V r)
    by_cases h6 : 6 ≤ (V r).card
    · exact havoid (hasRedNM_of_clique (by decide) (by omega) (hV_clique r))
    · by_cases h5 : (V r).card = 5
      · have hindep : ∀ u ∈ Finset.univ \ V r, ∀ v ∈ Finset.univ \ V r, ¬ G.Adj u v := by
          intro u hu v hv
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hu hv
          exact clique_compl_indep_of_card_ge (k := 3) (by decide) havoid (hV_clique r)
            (by omega) hu hv
        have hdisj : ∀ u ∈ Finset.univ \ V r, f u ≠ r := by
          intro u hu
          simp only [V, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          exact hu
        have hcard_le := card_indep_disjoint_fiber_le hfib r hdisj hindep
        omega
      · have h4_eq : (V r).card = 4 := by omega
        obtain ⟨heven, hodd⟩ :=
          clique_compl_bipartite_of_card_eq (k := 3) (by decide) havoid (hV_clique r) (by omega)
        have hdisjE : ∀ u ∈ complEven (V r), f u ≠ r := by
          intro u hu
          simp only [complEven, V, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
            true_and] at hu
          exact hu.1
        have hdisjO : ∀ u ∈ complOdd (V r), f u ≠ r := by
          intro u hu
          simp only [complOdd, V, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
            true_and] at hu
          exact hu.1
        have hE_le := card_indep_disjoint_fiber_le hfib r hdisjE heven
        have hO_le := card_indep_disjoint_fiber_le hfib r hdisjO hodd
        have hEO := card_complEven_add_complOdd (V r)
        omega
  have hsum : ∑ r : Fin L, (V r).card = ∑ _r : Fin L, 3 := by
    have h1 : 3 * L = ∑ r : Fin L, (V r).card := by
      simpa [V] using
        (Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  exact (Finset.sum_eq_sum_iff_of_le (fun r _ => hle3 r)).mp hsum q (Finset.mem_univ q)

/-- Resolves `odd_rank_extraction 2 ℓ` for all `ℓ ≥ 3`. -/
theorem odd_rank_extraction_two (ℓ : ℕ) (hℓ : 3 ≤ ℓ)
    (r : Fin (3 * (ℓ - 1) + 1) → Fin (3 * (ℓ - 1) + 1) → Fin (ℓ - 1)) :
    HasRedNM (forcedRed r) 3 := by
  have hL : 2 ≤ ℓ - 1 := by omega
  let z : Fin (3 * (ℓ - 1) + 1) := ⟨0, by omega⟩
  refine clique_cover_nm_three hL (forcedRed r) (r z) ?_
  intro u v huv hr
  have hd : cyclicDist z u ≠ cyclicDist z v := fun h => huv (cyclicDist_inj z h)
  rcases lt_or_gt_of_ne hd with hlt | hgt
  · exact ⟨huv, z, Or.inl ⟨hlt, le_of_eq hr.symm⟩⟩
  · exact ⟨huv, z, Or.inr ⟨hgt, le_of_eq hr⟩⟩

/-- Conjecture 4.32 upper bound for `k = 3` and ALL `ℓ ≥ 3`. -/
theorem upper_bound_three (ℓ : ℕ) (hℓ : 3 ≤ ℓ) : UpperBound 3 ℓ := by
  rw [upperBound_iff_rank_extraction 3 ℓ hℓ]
  have hb : ramseyBound 3 ℓ = 3 * (ℓ - 1) + 1 := by simp [ramseyBound]
  rw [hb]
  exact odd_rank_extraction_two ℓ hℓ

#print axioms chord_splits_clique_nm
#print axioms clique_compl_indep_of_card_ge
#print axioms clique_compl_bipartite_of_card_eq
#print axioms clique_cover_nm_three
#print axioms odd_rank_extraction_two
#print axioms upper_bound_three

end CyclicRamsey
