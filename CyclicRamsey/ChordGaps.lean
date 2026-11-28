module

public import CyclicRamsey.Regression
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Sort

@[expose] public section

namespace CyclicRamsey

/-! ### Part 1: Clockwise chord-gap inequality and semicircle bounds -/

theorem cyclicDist_lt {N : ℕ} (a b : Fin N) : cyclicDist a b < N := by
  have hN : 0 < N := by have := a.isLt; omega
  exact Nat.mod_lt _ hN

theorem cyclicDist_self {N : ℕ} (a : Fin N) : cyclicDist a a = 0 := by
  have ha := a.isLt
  unfold cyclicDist
  rw [show a.val + N - a.val = N by omega, Nat.mod_self]

theorem cyclicDist_pos_of_ne {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    0 < cyclicDist a b := by
  have hN : N ≠ 0 := by have := a.isLt; omega
  let : NeZero N := ⟨hN⟩
  rw [cyclicDist_eq_sub]
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hv : (b - a).val ≠ 0 := fun h => hne (Fin.ext (by simpa using h))
  omega

theorem cyclicDist_add_symm {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    cyclicDist a b + cyclicDist b a = N := by
  have hN : N ≠ 0 := by have := a.isLt; omega
  let : NeZero N := ⟨hN⟩
  have hpos : 0 < cyclicDist a b := cyclicDist_pos_of_ne hab
  rw [cyclicDist_eq_sub, cyclicDist_eq_sub]
  have hpos' : 0 < (b - a).val := by rwa [← cyclicDist_eq_sub]
  have hlt := (b - a).isLt
  have hneg : a - b = 0 - (b - a) := by abel
  rw [hneg, Fin.sub_def]
  change (b - a).val + (N - (b - a).val + 0) % N = N
  rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  omega

theorem edgeDistance_pos_of_ne {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    0 < edgeDistance a b := by
  unfold edgeDistance
  exact lt_min (cyclicDist_pos_of_ne hab) (cyclicDist_pos_of_ne hab.symm)

theorem cyclicDist_eq_sub_of_strictMono {m N : ℕ} {f : Fin m → Fin N}
    (hm : 0 < m) (hmono : StrictMono (fun i => cyclicDist (f ⟨0, hm⟩) (f i)))
    {p q : Fin m} (hpq : p ≤ q) :
    cyclicDist (f p) (f q) =
      cyclicDist (f ⟨0, hm⟩) (f q) - cyclicDist (f ⟨0, hm⟩) (f p) := by
  have hN : N ≠ 0 := by have := (f ⟨0, hm⟩).isLt; omega
  let : NeZero N := ⟨hN⟩
  rw [cyclicDist_eq_sub, cyclicDist_eq_sub, cyclicDist_eq_sub]
  have heq : f q - f p = (f q - f ⟨0, hm⟩) - (f p - f ⟨0, hm⟩) := by abel
  rw [heq]
  have hle : f p - f ⟨0, hm⟩ ≤ f q - f ⟨0, hm⟩ := by
    change (f p - f ⟨0, hm⟩).val ≤ (f q - f ⟨0, hm⟩).val
    rw [← cyclicDist_eq_sub, ← cyclicDist_eq_sub]
    exact hmono.monotone hpq
  exact Fin.sub_val_of_le hle

private theorem strictMono_add_le {m : ℕ} {g : Fin m → ℕ} (hg : StrictMono g)
    {p q : Fin m} (hpq : p ≤ q) :
    g p + (q.val - p.val) ≤ g q := by
  have haux : ∀ d : ℕ, ∀ (hp : p.val + d < m),
      g p + d ≤ g ⟨p.val + d, hp⟩ := by
    intro d
    induction d with
    | zero =>
      intro hp
      have heq : (⟨p.val + 0, hp⟩ : Fin m) = p := Fin.ext (by simp)
      rw [heq]
      omega
    | succ d ih =>
      intro hp
      have hp' : p.val + d < m := by omega
      have hih := ih hp'
      have hlt : g ⟨p.val + d, hp'⟩ < g ⟨p.val + (d + 1), hp⟩ :=
        hg (by change p.val + d < p.val + (d + 1); omega)
      omega
  have hle : p.val ≤ q.val := hpq
  have hq : p.val + (q.val - p.val) < m := by have := q.isLt; omega
  have h := haux (q.val - p.val) hq
  have heq : (⟨p.val + (q.val - p.val), hq⟩ : Fin m) = q := Fin.ext (by dsimp only; omega)
  rwa [heq] at h

/-- Clockwise chord-gap inequality replacing the flawed Lemma 3.1(b) of arXiv:2611.08375:
inner chords in a cyclic nested matching have clockwise arc length at least `2 * (j - i)` shorter
than outer chords. -/
theorem nm_chord_gap_le {N k : ℕ} {f : Fin (2 * k) → Fin N}
    (hf : IsCyclicOrdered f) {i j : Fin k} (hij : i ≤ j) :
    cyclicDist (f (nmLeft j)) (f (nmRight j)) + 2 * (j.val - i.val) ≤
      cyclicDist (f (nmLeft i)) (f (nmRight i)) := by
  obtain ⟨hm, hmono⟩ := hf
  have hi := i.isLt
  have hj := j.isLt
  have hij_val : i.val ≤ j.val := hij
  have hLi_Lj : nmLeft i ≤ nmLeft j := by change i.val ≤ j.val; omega
  have hLj_Rj : nmLeft j ≤ nmRight j := by change j.val ≤ 2 * k - 1 - j.val; omega
  have hRj_Ri : nmRight j ≤ nmRight i := by change 2 * k - 1 - j.val ≤ 2 * k - 1 - i.val; omega
  have hLi_Ri : nmLeft i ≤ nmRight i := le_trans (le_trans hLi_Lj hLj_Rj) hRj_Ri
  rw [cyclicDist_eq_sub_of_strictMono hm hmono hLj_Rj,
    cyclicDist_eq_sub_of_strictMono hm hmono hLi_Ri]
  have h1 := strictMono_add_le hmono hLi_Lj
  have h2 := strictMono_add_le hmono hRj_Ri
  have h3 := hmono.monotone hLj_Rj
  have hdiffL : (nmLeft j).val - (nmLeft i).val = j.val - i.val := rfl
  have hdiffR : (nmRight i).val - (nmRight j).val = j.val - i.val := by
    change (2 * k - 1 - i.val) - (2 * k - 1 - j.val) = j.val - i.val
    omega
  rw [hdiffL] at h1
  rw [hdiffR] at h2
  omega

theorem nm_chord_gap_lt {N k : ℕ} {f : Fin (2 * k) → Fin N}
    (hf : IsCyclicOrdered f) {i j : Fin k} (hij : i < j) :
    cyclicDist (f (nmLeft j)) (f (nmRight j)) + 2 ≤
      cyclicDist (f (nmLeft i)) (f (nmRight i)) := by
  have h := nm_chord_gap_le hf (le_of_lt hij)
  have hij_val : i.val < j.val := hij
  omega

theorem nm_chord_gap_succ {N k : ℕ} {f : Fin (2 * k) → Fin N}
    (hf : IsCyclicOrdered f) {i j : Fin k} (hij : j.val = i.val + 1) :
    cyclicDist (f (nmLeft j)) (f (nmRight j)) + 2 ≤
      cyclicDist (f (nmLeft i)) (f (nmRight i)) :=
  nm_chord_gap_lt hf (by change i.val < j.val; omega)

theorem nm_chord_strictAnti {N k : ℕ} {f : Fin (2 * k) → Fin N}
    (hf : IsCyclicOrdered f) :
    StrictAnti (fun i : Fin k => cyclicDist (f (nmLeft i)) (f (nmRight i))) := by
  intro i j hij
  dsimp only
  have h := nm_chord_gap_lt hf hij
  omega

private theorem nmLeft_ne_nmRight {k : ℕ} (i : Fin k) : nmLeft i ≠ nmRight i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [nmLeft, nmRight] at hv
  have := i.isLt
  omega

theorem nm_rev_chord_gap_le {N k : ℕ} {f : Fin (2 * k) → Fin N}
    (hf : IsCyclicOrdered f) {i j : Fin k} (hij : i ≤ j) :
    cyclicDist (f (nmRight i)) (f (nmLeft i)) + 2 * (j.val - i.val) ≤
      cyclicDist (f (nmRight j)) (f (nmLeft j)) := by
  have hgap := nm_chord_gap_le hf hij
  have hne_i : f (nmLeft i) ≠ f (nmRight i) := fun h =>
    nmLeft_ne_nmRight i (hf.injective h)
  have hne_j : f (nmLeft j) ≠ f (nmRight j) := fun h =>
    nmLeft_ne_nmRight j (hf.injective h)
  have hsum_i := cyclicDist_add_symm hne_i
  have hsum_j := cyclicDist_add_symm hne_j
  omega

theorem card_nm_chord_interval_le_one {N k : ℕ} {f : Fin (2 * k) → Fin N}
    (hf : IsCyclicOrdered f) (a : ℕ) :
    (Finset.univ.filter (fun i : Fin k =>
      a ≤ cyclicDist (f (nmLeft i)) (f (nmRight i)) ∧
      cyclicDist (f (nmLeft i)) (f (nmRight i)) ≤ a + 1)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro i hi j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := nm_chord_gap_lt hf hlt; omega
  · have h := nm_chord_gap_lt hf hgt; omega

theorem card_nm_rev_chord_interval_le_one {N k : ℕ} {f : Fin (2 * k) → Fin N}
    (hf : IsCyclicOrdered f) (a : ℕ) :
    (Finset.univ.filter (fun i : Fin k =>
      a ≤ cyclicDist (f (nmRight i)) (f (nmLeft i)) ∧
      cyclicDist (f (nmRight i)) (f (nmLeft i)) ≤ a + 1)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro i hi j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := nm_rev_chord_gap_le hf (le_of_lt hlt)
    have : i.val < j.val := hlt
    omega
  · have h := nm_rev_chord_gap_le hf (le_of_lt hgt)
    have : j.val < i.val := hgt
    omega

/-- Any consecutive pair `{a, a + 1}` of shortest cyclic distances (e.g. `{2s - 1, 2s}`)
contains at most 2 chords of a cyclic nested matching (at most 1 per semicircle). -/
theorem card_nm_edgeDistance_pair_le_two {N k : ℕ} {f : Fin (2 * k) → Fin N}
    (hf : IsCyclicOrdered f) (a : ℕ) :
    (Finset.univ.filter (fun i : Fin k =>
      a ≤ edgeDistance (f (nmLeft i)) (f (nmRight i)) ∧
      edgeDistance (f (nmLeft i)) (f (nmRight i)) ≤ a + 1)).card ≤ 2 := by
  let S₁ := Finset.univ.filter (fun i : Fin k =>
    a ≤ cyclicDist (f (nmLeft i)) (f (nmRight i)) ∧
    cyclicDist (f (nmLeft i)) (f (nmRight i)) ≤ a + 1)
  let S₂ := Finset.univ.filter (fun i : Fin k =>
    a ≤ cyclicDist (f (nmRight i)) (f (nmLeft i)) ∧
    cyclicDist (f (nmRight i)) (f (nmLeft i)) ≤ a + 1)
  have hsub : Finset.univ.filter (fun i : Fin k =>
      a ≤ edgeDistance (f (nmLeft i)) (f (nmRight i)) ∧
      edgeDistance (f (nmLeft i)) (f (nmRight i)) ≤ a + 1) ⊆ S₁ ∪ S₂ := by
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    unfold edgeDistance at hi'
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases min_cases (cyclicDist (f (nmLeft i)) (f (nmRight i)))
      (cyclicDist (f (nmRight i)) (f (nmLeft i))) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · left; rw [hmin] at hi'; exact hi'
    · right; rw [hmin] at hi'; exact hi'
  calc
    (Finset.univ.filter (fun i : Fin k =>
        a ≤ edgeDistance (f (nmLeft i)) (f (nmRight i)) ∧
        edgeDistance (f (nmLeft i)) (f (nmRight i)) ≤ a + 1)).card
        ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
    _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
    _ ≤ 1 + 1 := Nat.add_le_add (card_nm_chord_interval_le_one hf a)
        (card_nm_rev_chord_interval_le_one hf a)
    _ = 2 := rfl

theorem card_nm_edgeDistance_le_two_mul {N k : ℕ} {f : Fin (2 * k) → Fin N}
    (hf : IsCyclicOrdered f) (r : ℕ) :
    (Finset.univ.filter (fun i : Fin k =>
      edgeDistance (f (nmLeft i)) (f (nmRight i)) ≤ 2 * r)).card ≤ 2 * r := by
  induction r with
  | zero =>
    have hempty : Finset.univ.filter (fun i : Fin k =>
        edgeDistance (f (nmLeft i)) (f (nmRight i)) ≤ 0) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have hne : f (nmLeft i) ≠ f (nmRight i) := fun h =>
        nmLeft_ne_nmRight i (hf.injective h)
      have hpos := edgeDistance_pos_of_ne hne
      omega
    simpa using congrArg Finset.card hempty
  | succ r ih =>
    let A := Finset.univ.filter (fun i : Fin k =>
      edgeDistance (f (nmLeft i)) (f (nmRight i)) ≤ 2 * r)
    let B := Finset.univ.filter (fun i : Fin k =>
      2 * r + 1 ≤ edgeDistance (f (nmLeft i)) (f (nmRight i)) ∧
      edgeDistance (f (nmLeft i)) (f (nmRight i)) ≤ (2 * r + 1) + 1)
    have hsub : Finset.univ.filter (fun i : Fin k =>
        edgeDistance (f (nmLeft i)) (f (nmRight i)) ≤ 2 * (r + 1)) ⊆ A ∪ B := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    calc
      (Finset.univ.filter (fun i : Fin k =>
          edgeDistance (f (nmLeft i)) (f (nmRight i)) ≤ 2 * (r + 1))).card
          ≤ (A ∪ B).card := Finset.card_le_card hsub
      _ ≤ A.card + B.card := Finset.card_union_le A B
      _ ≤ 2 * r + 2 := Nat.add_le_add ih (card_nm_edgeDistance_pair_le_two hf (2 * r + 1))
      _ = 2 * (r + 1) := by omega

/-! ### Part 2: Red clique extraction -/

theorem hasRedNM_of_clique {N k : ℕ} (hk : 1 ≤ k)
    {G : SimpleGraph (Fin N)} {S : Finset (Fin N)}
    (hcard : 2 * k ≤ S.card)
    (hclique : G.IsClique (S : Set (Fin N))) :
    HasRedNM G k := by
  let emb : Fin S.card ↪o Fin N := S.orderEmbOfFin rfl
  let f : Fin (2 * k) → Fin N := fun i => emb ⟨i.val, by have := i.isLt; omega⟩
  have hf_mono : StrictMono f := by
    intro i j hij
    exact emb.strictMono (by change i.val < j.val; exact hij)
  refine ⟨f, isCyclicOrdered_of_strictMono (by omega) hf_mono, ?_⟩
  intro i
  have hL_mem : f (nmLeft i) ∈ (S : Set (Fin N)) :=
    Finset.orderEmbOfFin_mem S rfl ⟨(nmLeft i).val, by have := (nmLeft i).isLt; omega⟩
  have hR_mem : f (nmRight i) ∈ (S : Set (Fin N)) :=
    Finset.orderEmbOfFin_mem S rfl ⟨(nmRight i).val, by have := (nmRight i).isLt; omega⟩
  have hne : f (nmLeft i) ≠ f (nmRight i) := fun h =>
    nmLeft_ne_nmRight i (hf_mono.injective h)
  exact hclique hL_mem hR_mem hne

theorem hasRedNM_of_pairwise_adj {N k : ℕ} (hk : 1 ≤ k)
    {G : SimpleGraph (Fin N)} {S : Finset (Fin N)}
    (hcard : 2 * k ≤ S.card)
    (hadj : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) :
    HasRedNM G k :=
  hasRedNM_of_clique hk hcard (fun u hu v hv hne => hadj u hu v hv hne)

/-! ### Part 3: Cyclic order under strict monotone maps, vertex deletion, and apex step -/

theorem cyclicDist_lt_iff {N : ℕ} (a x y : Fin N) :
    cyclicDist a x < cyclicDist a y ↔
      (a ≤ x ∧ x < y) ∨ (a ≤ x ∧ y < a) ∨ (x < y ∧ y < a) := by
  have hdx : cyclicDist a x = if a ≤ x then x.val - a.val else x.val + N - a.val := by
    have ha := a.isLt; have hx := x.isLt
    unfold cyclicDist
    split_ifs with h
    · have h' : a.val ≤ x.val := h
      rw [show x.val + N - a.val = (x.val - a.val) + N by omega]
      simp [Nat.mod_eq_of_lt (show x.val - a.val < N by omega)]
    · have h' : x.val < a.val := not_le.mp h
      exact Nat.mod_eq_of_lt (by omega)
  have hdy : cyclicDist a y = if a ≤ y then y.val - a.val else y.val + N - a.val := by
    have ha := a.isLt; have hy := y.isLt
    unfold cyclicDist
    split_ifs with h
    · have h' : a.val ≤ y.val := h
      rw [show y.val + N - a.val = (y.val - a.val) + N by omega]
      simp [Nat.mod_eq_of_lt (show y.val - a.val < N by omega)]
    · have h' : y.val < a.val := not_le.mp h
      exact Nat.mod_eq_of_lt (by omega)
  rw [hdx, hdy]
  have ha := a.isLt; have hx := x.isLt; have hy := y.isLt
  change _ ↔ (a.val ≤ x.val ∧ x.val < y.val) ∨ (a.val ≤ x.val ∧ y.val < a.val) ∨
    (x.val < y.val ∧ y.val < a.val)
  split_ifs with hax hay hay
  · have hax' : a.val ≤ x.val := hax
    have hay' : a.val ≤ y.val := hay
    omega
  · have hax' : a.val ≤ x.val := hax
    have hay' : y.val < a.val := not_le.mp hay
    omega
  · have hax' : x.val < a.val := not_le.mp hax
    have hay' : a.val ≤ y.val := hay
    omega
  · have hax' : x.val < a.val := not_le.mp hax
    have hay' : y.val < a.val := not_le.mp hay
    omega

theorem isCyclicOrdered_comp_left_iff {m N M : ℕ} {e : Fin N → Fin M}
    (he : StrictMono e) (g : Fin m → Fin N) :
    IsCyclicOrdered (fun i => e (g i)) ↔ IsCyclicOrdered g := by
  have hlt (a x y : Fin N) :
      cyclicDist (e a) (e x) < cyclicDist (e a) (e y) ↔ cyclicDist a x < cyclicDist a y := by
    simp only [cyclicDist_lt_iff, he.le_iff_le, he.lt_iff_lt]
  constructor
  · rintro ⟨hm, hmono⟩
    exact ⟨hm, fun i j hij => (hlt _ _ _).mp (hmono hij)⟩
  · rintro ⟨hm, hmono⟩
    exact ⟨hm, fun i j hij => (hlt _ _ _).mpr (hmono hij)⟩

theorem isCyclicOrdered_comp_right {m' m N : ℕ} (hm' : 0 < m')
    {ι : Fin m' → Fin m} (hι : StrictMono ι)
    {f : Fin m → Fin N} (hf : IsCyclicOrdered f) :
    IsCyclicOrdered (fun i => f (ι i)) := by
  obtain ⟨hm, hmono⟩ := hf
  have hN : N ≠ 0 := by have := (f ⟨0, hm⟩).isLt; omega
  let : NeZero N := ⟨hN⟩
  have hs : StrictMono (fun i : Fin m' => f (ι i) - f ⟨0, hm⟩) := by
    intro i j hij
    change (f (ι i) - f ⟨0, hm⟩).val < (f (ι j) - f ⟨0, hm⟩).val
    rw [← cyclicDist_eq_sub, ← cyclicDist_eq_sub]
    exact hmono (hι hij)
  have hc := isCyclicOrdered_of_strictMono hm' hs
  have ht := (isCyclicOrdered_add_iff (fun i => f (ι i) - f ⟨0, hm⟩) (f ⟨0, hm⟩)).mpr hc
  simpa only [sub_add_cancel] using ht

def deleteVertex {N : ℕ} (G : SimpleGraph (Fin (N + 1))) (u : Fin (N + 1)) :
    SimpleGraph (Fin N) :=
  SimpleGraph.comap u.succAbove G

theorem HasBlueMP.anti {N ℓ : ℕ} {G H : SimpleGraph (Fin N)}
    (hGH : G ≤ H) (h : HasBlueMP H ℓ) : HasBlueMP G ℓ := by
  obtain ⟨f, hf, he⟩ := h
  refine ⟨f, hf, fun i => ?_⟩
  have hi := he i
  rw [SimpleGraph.compl_adj] at hi ⊢
  exact ⟨hi.1, fun hG => hi.2 (hGH hG)⟩

private def skipPair {k : ℕ} (i₀ : Fin (k + 1)) (p : Fin (2 * k)) : Fin (2 * (k + 1)) :=
  if hp : p.val < k then
    nmLeft (i₀.succAbove ⟨p.val, hp⟩)
  else
    nmRight (i₀.succAbove ⟨2 * k - 1 - p.val, by have := p.isLt; omega⟩)

private theorem skipPair_strictMono {k : ℕ} (i₀ : Fin (k + 1)) :
    StrictMono (skipPair i₀) := by
  intro p q hpq
  have hp_lt := p.isLt
  have hq_lt := q.isLt
  change p.val < q.val at hpq
  dsimp only [skipPair]
  split_ifs with hp hq hq
  · have hstep : i₀.succAbove ⟨p.val, hp⟩ < i₀.succAbove ⟨q.val, hq⟩ :=
      Fin.strictMono_succAbove i₀ (by change p.val < q.val; exact hpq)
    exact hstep
  · change (i₀.succAbove ⟨p.val, hp⟩).val <
      2 * (k + 1) - 1 - (i₀.succAbove ⟨2 * k - 1 - q.val, by omega⟩).val
    have h1 := (i₀.succAbove ⟨p.val, hp⟩).isLt
    have h2 := (i₀.succAbove ⟨2 * k - 1 - q.val, by omega⟩).isLt
    omega
  · omega
  · have hstep : i₀.succAbove ⟨2 * k - 1 - q.val, by omega⟩ <
        i₀.succAbove ⟨2 * k - 1 - p.val, by omega⟩ :=
      Fin.strictMono_succAbove i₀ (by change 2 * k - 1 - q.val < 2 * k - 1 - p.val; omega)
    change (i₀.succAbove ⟨2 * k - 1 - q.val, by omega⟩).val <
      (i₀.succAbove ⟨2 * k - 1 - p.val, by omega⟩).val at hstep
    have h1 := (i₀.succAbove ⟨2 * k - 1 - p.val, by omega⟩).isLt
    change 2 * (k + 1) - 1 - (i₀.succAbove ⟨2 * k - 1 - p.val, by omega⟩).val <
      2 * (k + 1) - 1 - (i₀.succAbove ⟨2 * k - 1 - q.val, by omega⟩).val
    omega

private theorem skipPair_nmLeft {k : ℕ} (i₀ : Fin (k + 1)) (j : Fin k) :
    skipPair i₀ (nmLeft j) = nmLeft (i₀.succAbove j) := by
  dsimp only [skipPair, nmLeft]
  exact dite_eq_left j.isLt

private theorem skipPair_nmRight {k : ℕ} (i₀ : Fin (k + 1)) (j : Fin k) :
    skipPair i₀ (nmRight j) = nmRight (i₀.succAbove j) := by
  have hj := j.isLt
  dsimp only [skipPair, nmRight]
  rw [dite_eq_right (by omega)]
  exact congrArg (fun r => nmRight (i₀.succAbove r)) (Fin.ext (by dsimp only; omega))

private theorem skipPair_ne_nmLeft {k : ℕ} (i₀ : Fin (k + 1)) (p : Fin (2 * k)) :
    skipPair i₀ p ≠ nmLeft i₀ := by
  dsimp only [skipPair]
  split_ifs with hp
  · intro h
    have hv := congrArg Fin.val h
    simp only [nmLeft] at hv
    exact Fin.succAbove_ne i₀ ⟨p.val, hp⟩ (Fin.ext hv)
  · intro h
    have hv := congrArg Fin.val h
    simp only [nmLeft, nmRight] at hv
    have h1 := (i₀.succAbove ⟨2 * k - 1 - p.val, by have := p.isLt; omega⟩).isLt
    have h2 := i₀.isLt
    omega

private theorem skipPair_ne_nmRight {k : ℕ} (i₀ : Fin (k + 1)) (p : Fin (2 * k)) :
    skipPair i₀ p ≠ nmRight i₀ := by
  dsimp only [skipPair]
  split_ifs with hp
  · intro h
    have hv := congrArg Fin.val h
    simp only [nmLeft, nmRight] at hv
    have h1 := (i₀.succAbove ⟨p.val, hp⟩).isLt
    have h2 := i₀.isLt
    omega
  · intro h
    have hv := congrArg Fin.val h
    simp only [nmRight] at hv
    have h1 := (i₀.succAbove ⟨2 * k - 1 - p.val, by have := p.isLt; omega⟩).isLt
    have h2 := i₀.isLt
    exact Fin.succAbove_ne i₀ ⟨2 * k - 1 - p.val, by have := p.isLt; omega⟩ (Fin.ext (by omega))

/-- Deleting any single vertex `u` reduces a red `NM_{2(k+1)}` to a red `NM_{2k}`. -/
theorem hasRedNM_deleteVertex {N k : ℕ} (hk : 1 ≤ k)
    {G : SimpleGraph (Fin (N + 1))} (u : Fin (N + 1))
    (h : HasRedNM G (k + 1)) :
    HasRedNM (deleteVertex G u) k := by
  classical
  obtain ⟨f, hf, he⟩ := h
  have hex : ∃ i₀ : Fin (k + 1), ∀ p : Fin (2 * k), f (skipPair i₀ p) ≠ u := by
    by_cases hu : ∃ q : Fin (2 * (k + 1)), f q = u
    · obtain ⟨q, hq⟩ := hu
      let i₀ : Fin (k + 1) :=
        if hlt : q.val < k + 1 then ⟨q.val, hlt⟩
        else ⟨2 * (k + 1) - 1 - q.val, by have := q.isLt; omega⟩
      have hq_pair : q = nmLeft i₀ ∨ q = nmRight i₀ := by
        dsimp only [i₀]
        split_ifs with hlt
        · left; exact Fin.ext rfl
        · right; apply Fin.ext; simp only [nmRight]; have := q.isLt; omega
      refine ⟨i₀, fun p hp => ?_⟩
      have hpeq : skipPair i₀ p = q := hf.injective (hp.trans hq.symm)
      rcases hq_pair with hL | hR
      · exact skipPair_ne_nmLeft i₀ p (hpeq.trans hL)
      · exact skipPair_ne_nmRight i₀ p (hpeq.trans hR)
    · refine ⟨⟨0, by omega⟩, fun p hp => hu ⟨skipPair ⟨0, by omega⟩ p, hp⟩⟩
  obtain ⟨i₀, hne⟩ := hex
  have hlift (p : Fin (2 * k)) : ∃ y : Fin N, u.succAbove y = f (skipPair i₀ p) :=
    Fin.exists_succAbove_eq (hne p)
  let g : Fin (2 * k) → Fin N := fun p => Classical.choose (hlift p)
  have hg (p : Fin (2 * k)) : u.succAbove (g p) = f (skipPair i₀ p) :=
    Classical.choose_spec (hlift p)
  have hgc : IsCyclicOrdered g := by
    rw [← isCyclicOrdered_comp_left_iff (Fin.strictMono_succAbove u) g]
    have hsub : IsCyclicOrdered (fun p => f (skipPair i₀ p)) :=
      isCyclicOrdered_comp_right (by omega) (skipPair_strictMono i₀) hf
    simpa only [hg] using hsub
  refine ⟨g, hgc, ?_⟩
  intro j
  change G.Adj (u.succAbove (g (nmLeft j))) (u.succAbove (g (nmRight j)))
  rw [hg (nmLeft j), hg (nmRight j), skipPair_nmLeft, skipPair_nmRight]
  exact he (i₀.succAbove j)

/-- Deleting a blue-isolated (red-universal) vertex preserves any blue `MP_ℓ` (`ℓ ≥ 2`). -/
theorem hasBlueMP_deleteVertex_of_blueIsolated {N ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {G : SimpleGraph (Fin (N + 1))} {u : Fin (N + 1)}
    (hiso : ∀ v : Fin (N + 1), ¬ Gᶜ.Adj u v)
    (h : HasBlueMP G ℓ) :
    HasBlueMP (deleteVertex G u) ℓ := by
  obtain ⟨f, hf, he⟩ := h
  have hne (p : Fin ℓ) : f p ≠ u := by
    intro hpu
    by_cases hlt : p.val < ℓ - 1
    · let idx : Fin (ℓ - 1) := ⟨p.val, hlt⟩
      have hadj := he idx
      have hL : mpLeft idx = p := Fin.ext rfl
      rw [hL, hpu] at hadj
      exact hiso (f (mpRight idx)) hadj
    · have hp_eq : p.val = ℓ - 1 := by have := p.isLt; omega
      let idx : Fin (ℓ - 1) := ⟨ℓ - 2, by omega⟩
      have hadj := he idx
      have hR : mpRight idx = p := Fin.ext (by simp only [mpRight, idx]; omega)
      rw [hR, hpu] at hadj
      exact hiso (f (mpLeft idx)) hadj.symm
  have hlift (p : Fin ℓ) : ∃ y : Fin N, u.succAbove y = f p :=
    Fin.exists_succAbove_eq (hne p)
  let g : Fin ℓ → Fin N := fun p => Classical.choose (hlift p)
  have hg (p : Fin ℓ) : u.succAbove (g p) = f p := Classical.choose_spec (hlift p)
  have hgc : IsCyclicOrdered g := by
    rw [← isCyclicOrdered_comp_left_iff (Fin.strictMono_succAbove u) g]
    simpa only [hg] using hf
  refine ⟨g, hgc, ?_⟩
  intro i
  have hadj := he i
  rw [← hg (mpLeft i), ← hg (mpRight i), SimpleGraph.compl_adj] at hadj
  rw [SimpleGraph.compl_adj]
  exact ⟨fun heq => hadj.1 (congrArg u.succAbove heq), hadj.2⟩

/-- Vertex-deletion apex step: if `u` is blue-isolated in `G` on `Fin (N + 1)` and its deletion
equals `G₀` on `Fin N` avoiding red `NM_{2k}` and blue `MP_ℓ`, then `G` avoids red `NM_{2(k+1)}`
and blue `MP_ℓ`. -/
theorem deleteVertex_apex_avoids {N k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 2 ≤ ℓ)
    {G : SimpleGraph (Fin (N + 1))} {G₀ : SimpleGraph (Fin N)}
    {u : Fin (N + 1)}
    (hiso : ∀ v : Fin (N + 1), ¬ Gᶜ.Adj u v)
    (hdel : deleteVertex G u = G₀)
    (hred : ¬ HasRedNM G₀ k) (hblue : ¬ HasBlueMP G₀ ℓ) :
    ¬ HasRedNM G (k + 1) ∧ ¬ HasBlueMP G ℓ := by
  constructor
  · intro hnm
    have h' := hasRedNM_deleteVertex hk u hnm
    rw [hdel] at h'
    exact hred h'
  · intro hmp
    have h' := hasBlueMP_deleteVertex_of_blueIsolated hℓ hiso hmp
    rw [hdel] at h'
    exact hblue h'

/-- Insert a red-universal (blue-isolated) apex vertex at position `u : Fin (N + 1)`. -/
def addRedApex {N : ℕ} (G₀ : SimpleGraph (Fin N)) (u : Fin (N + 1)) :
    SimpleGraph (Fin (N + 1)) where
  Adj x y :=
    x ≠ y ∧ (x = u ∨ y = u ∨
      ∃ a b : Fin N, u.succAbove a = x ∧ u.succAbove b = y ∧ G₀.Adj a b)
  symm := by
    constructor
    intro x y ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with rfl | rfl | ⟨a, b, ha, hb, hab⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨b, a, hb, ha, hab.symm⟩)
  loopless := by
    constructor
    intro x ⟨hne, _⟩
    exact hne rfl

theorem addRedApex_blueIsolated {N : ℕ} (G₀ : SimpleGraph (Fin N)) (u v : Fin (N + 1)) :
    ¬ (addRedApex G₀ u)ᶜ.Adj u v := by
  rw [SimpleGraph.compl_adj]
  rintro ⟨hne, hnot⟩
  exact hnot ⟨hne, Or.inl rfl⟩

theorem deleteVertex_addRedApex {N : ℕ} (G₀ : SimpleGraph (Fin N)) (u : Fin (N + 1)) :
    deleteVertex (addRedApex G₀ u) u = G₀ := by
  ext a b
  change (addRedApex G₀ u).Adj (u.succAbove a) (u.succAbove b) ↔ G₀.Adj a b
  simp only [addRedApex]
  constructor
  · rintro ⟨_, h | h | ⟨a', b', ha, hb, hab⟩⟩
    · exact absurd h (Fin.succAbove_ne u a)
    · exact absurd h (Fin.succAbove_ne u b)
    · have ha' : a' = a := (Fin.strictMono_succAbove u).injective ha
      have hb' : b' = b := (Fin.strictMono_succAbove u).injective hb
      rwa [← ha', ← hb']
  · intro hab
    refine ⟨fun h => hab.ne ((Fin.strictMono_succAbove u).injective h),
      Or.inr (Or.inr ⟨a, b, rfl, rfl, hab⟩)⟩

/-- Adding a red-universal apex lifts any `(k, ℓ)` lower-bound witness on `N` vertices to a
`(k + 1, ℓ)` lower-bound witness on `N + 1` vertices. -/
theorem apex_avoids_nm_and_mp {N k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 2 ≤ ℓ)
    {G₀ : SimpleGraph (Fin N)}
    (hred : ¬ HasRedNM G₀ k) (hblue : ¬ HasBlueMP G₀ ℓ)
    (u : Fin (N + 1)) :
    ¬ HasRedNM (addRedApex G₀ u) (k + 1) ∧ ¬ HasBlueMP (addRedApex G₀ u) ℓ :=
  deleteVertex_apex_avoids hk hℓ (addRedApex_blueIsolated G₀ u)
    (deleteVertex_addRedApex G₀ u) hred hblue

theorem exists_lower_witness_succ {N k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 2 ≤ ℓ)
    (h : ∃ G₀ : SimpleGraph (Fin N), ¬ HasRedNM G₀ k ∧ ¬ HasBlueMP G₀ ℓ) :
    ∃ G : SimpleGraph (Fin (N + 1)), ¬ HasRedNM G (k + 1) ∧ ¬ HasBlueMP G ℓ := by
  obtain ⟨G₀, hred, hblue⟩ := h
  exact ⟨addRedApex G₀ (Fin.last N), apex_avoids_nm_and_mp hk hℓ hred hblue (Fin.last N)⟩

#print axioms nm_chord_gap_le
#print axioms card_nm_edgeDistance_pair_le_two
#print axioms hasRedNM_of_clique
#print axioms deleteVertex_apex_avoids
#print axioms apex_avoids_nm_and_mp

end CyclicRamsey
