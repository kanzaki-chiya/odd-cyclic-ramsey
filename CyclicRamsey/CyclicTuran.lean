module

public import CyclicRamsey.CyclicApi
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Sort

@[expose] public section

namespace CyclicRamsey

theorem fin_add_comm {N : ℕ} (a b : Fin N) : a + b = b + a := by
  apply Fin.ext
  change (a.val + b.val) % N = (b.val + a.val) % N
  rw [Nat.add_comm]

private theorem fin_add_left_cancel {N : ℕ} {u v w : Fin N}
    (h : u + v = u + w) : v = w := by
  have hN : N ≠ 0 := by have := u.isLt; omega
  let : NeZero N := ⟨hN⟩
  exact add_left_cancel h

/-! ### Endpoint-sum fibers on `Sym2 (Fin N)` -/

def endpointSum {N : ℕ} (e : Sym2 (Fin N)) : Fin N :=
  Sym2.lift ⟨fun u v => u + v, fun u v => fin_add_comm u v⟩ e

@[simp] theorem endpointSum_mk {N : ℕ} (u v : Fin N) :
    endpointSum s(u, v) = u + v := rfl

theorem endpointSum_val_mk {N : ℕ} (u v : Fin N) :
    (endpointSum s(u, v)).val = (u.val + v.val) % N := rfl

def sumFiber {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (s : Fin N) :
    Finset (Sym2 (Fin N)) :=
  G.edgeFinset.filter (fun e => endpointSum e = s)

theorem mem_sumFiber {N : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    {s : Fin N} {e : Sym2 (Fin N)} :
    e ∈ sumFiber G s ↔ e ∈ G.edgeFinset ∧ endpointSum e = s :=
  Finset.mem_filter

theorem mk_mem_sumFiber {N : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    {s u v : Fin N} :
    s(u, v) ∈ sumFiber G s ↔ G.Adj u v ∧ u + v = s := by
  simp [sumFiber, SimpleGraph.mem_edgeFinset]

theorem sumFiber_subset_edgeFinset {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin N) :
    sumFiber G s ⊆ G.edgeFinset :=
  Finset.filter_subset _ _

theorem sumFiber_mono {N : ℕ} {G H : SimpleGraph (Fin N)}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hGH : G ≤ H) (s : Fin N) :
    sumFiber G s ⊆ sumFiber H s := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    rw [mk_mem_sumFiber] at he ⊢
    exact ⟨hGH he.1, he.2⟩

theorem disjoint_sumFiber_of_ne {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {s t : Fin N} (hst : s ≠ t) :
    Disjoint (sumFiber G s) (sumFiber G t) := by
  rw [Finset.disjoint_left]
  intro e hs ht
  exact hst ((mem_sumFiber.mp hs).2.symm.trans (mem_sumFiber.mp ht).2)

theorem biUnion_sumFiber {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    Finset.univ.biUnion (sumFiber G) = G.edgeFinset := by
  ext e
  simp [sumFiber]

theorem card_edgeFinset_eq_sum_sumFiber {N : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    G.edgeFinset.card = ∑ s : Fin N, (sumFiber G s).card := by
  simpa [sumFiber] using
    (Finset.card_eq_sum_card_fiberwise (f := endpointSum) (s := G.edgeFinset)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _))

theorem sum_edgeFinset_eq_sum_sumFiber {N : ℕ} {α : Type*} [AddCommMonoid α]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (w : Sym2 (Fin N) → α) :
    ∑ e ∈ G.edgeFinset, w e = ∑ s : Fin N, ∑ e ∈ sumFiber G s, w e := by
  simpa [sumFiber] using
    (Finset.sum_fiberwise_of_maps_to (s := G.edgeFinset) (t := Finset.univ)
      (g := endpointSum) (f := w) (fun _ _ => Finset.mem_univ _)).symm

theorem sum_endpointSum_edgeFinset {N : ℕ} [NeZero N]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    ∑ e ∈ G.edgeFinset, endpointSum e = ∑ s : Fin N, (sumFiber G s).card • s := by
  rw [sum_edgeFinset_eq_sum_sumFiber]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  have hc : ∀ e ∈ sumFiber G s, endpointSum e = s := fun e he => (mem_sumFiber.mp he).2
  rw [Finset.sum_congr rfl hc, Finset.sum_const]

theorem disjoint_sumFiber_compl {N : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (s : Fin N) :
    Disjoint (sumFiber G s) (sumFiber Gᶜ s) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  induction e using Sym2.ind with
  | _ u v =>
    exact (mk_mem_sumFiber.mp h2).1.2 (mk_mem_sumFiber.mp h1).1

theorem union_sumFiber_compl {N : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj]
    [DecidableRel (⊤ : SimpleGraph (Fin N)).Adj] (s : Fin N) :
    sumFiber G s ∪ sumFiber Gᶜ s = sumFiber (⊤ : SimpleGraph (Fin N)) s := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Finset.mem_union, mk_mem_sumFiber, SimpleGraph.compl_adj, SimpleGraph.top_adj]
    by_cases hG : G.Adj u v
    · simp [hG, hG.ne]
    · simp [hG]

theorem card_sumFiber_add_compl {N : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj]
    [DecidableRel (⊤ : SimpleGraph (Fin N)).Adj] (s : Fin N) :
    (sumFiber G s).card + (sumFiber Gᶜ s).card =
      (sumFiber (⊤ : SimpleGraph (Fin N)) s).card := by
  rw [← Finset.card_union_of_disjoint (disjoint_sumFiber_compl G s),
    union_sumFiber_compl G s]

/-! ### Matching property and left-endpoint bijection within each fiber -/

theorem sumFiber_adj_unique {N : ℕ} {s u v w : Fin N}
    (huv : u + v = s) (huw : u + w = s) : v = w :=
  fin_add_left_cancel (huv.trans huw.symm)

theorem sumFiber_matching {N : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    {s : Fin N} {e₁ e₂ : Sym2 (Fin N)}
    (he₁ : e₁ ∈ sumFiber G s) (he₂ : e₂ ∈ sumFiber G s)
    {u : Fin N} (hu₁ : u ∈ e₁) (hu₂ : u ∈ e₂) :
    e₁ = e₂ := by
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      have hs₁ : a + b = s := (mk_mem_sumFiber.mp he₁).2
      have hs₂ : c + d = s := (mk_mem_sumFiber.mp he₂).2
      have h1 : u = a ∨ u = b := by simpa [Sym2.mem_iff] using hu₁
      have h2 : u = c ∨ u = d := by simpa [Sym2.mem_iff] using hu₂
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · have hbd : b = d := sumFiber_adj_unique hs₁ hs₂
        rw [hbd]
      · have hbc : b = c := sumFiber_adj_unique hs₁ (by rw [fin_add_comm]; exact hs₂)
        rw [hbc, Sym2.eq_swap]
      · have had : a = d := sumFiber_adj_unique (by rw [fin_add_comm]; exact hs₁) hs₂
        rw [had, Sym2.eq_swap]
      · have hs₁' : u + a = s := by rw [fin_add_comm]; exact hs₁
        have hs₂' : u + c = s := by rw [fin_add_comm]; exact hs₂
        have hac : a = c := sumFiber_adj_unique hs₁' hs₂'
        rw [hac]

def sumFiberLeftVertices {N : ℕ} [NeZero N] (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun x => x < s - x ∧ G.Adj x (s - x))

theorem card_sumFiber_eq_card_sumFiberLeftVertices {N : ℕ} [NeZero N]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (s : Fin N) :
    (sumFiber G s).card = (sumFiberLeftVertices G s).card := by
  symm
  refine Finset.card_bij (fun x _ => s(x, s - x)) ?_ ?_ ?_
  · intro x hx
    simp only [sumFiberLeftVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [mk_mem_sumFiber]
    exact ⟨hx.2, by abel⟩
  · intro x hx y hy hxy
    simp only [sumFiberLeftVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    rw [Sym2.eq_iff] at hxy
    rcases hxy with ⟨rfl, _⟩ | ⟨h1, h2⟩
    · rfl
    · exfalso
      have hlt : x < x := calc
        x < s - x := hx.1
        _ = y := h2
        _ < s - y := hy.1
        _ = x := h1.symm
      exact lt_irrefl x hlt
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mk_mem_sumFiber] at he
      obtain ⟨hadj, hsum⟩ := he
      have hv : s - u = v := by rw [← hsum]; abel
      have hu : s - v = u := by rw [← hsum]; abel
      rcases lt_or_gt_of_ne hadj.ne with huv | hvu
      · refine ⟨u, ?_, by rw [hv]⟩
        simp only [sumFiberLeftVertices, Finset.mem_filter, Finset.mem_univ, true_and, hv]
        exact ⟨huv, hadj⟩
      · refine ⟨v, ?_, by rw [hu, Sym2.eq_swap]⟩
        simp only [sumFiberLeftVertices, Finset.mem_filter, Finset.mem_univ, true_and, hu]
        exact ⟨hvu, hadj.symm⟩

theorem card_sumFiber_top_double {N : ℕ} [NeZero N]
    [DecidableRel (⊤ : SimpleGraph (Fin N)).Adj] (s : Fin N) :
    2 * (sumFiber (⊤ : SimpleGraph (Fin N)) s).card +
      (Finset.univ.filter (fun x : Fin N => x + x = s)).card = N := by
  let L : Finset (Fin N) := Finset.univ.filter (fun x => x < s - x)
  let R : Finset (Fin N) := Finset.univ.filter (fun x => s - x < x)
  let F : Finset (Fin N) := Finset.univ.filter (fun x => x + x = s)
  have hL_eq : L = sumFiberLeftVertices (⊤ : SimpleGraph (Fin N)) s := by
    ext x
    simp only [L, sumFiberLeftVertices, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.top_adj]
    exact ⟨fun h => ⟨h, ne_of_lt h⟩, fun h => h.1⟩
  have hLR_card : R.card = L.card := by
    refine Finset.card_bij (fun x _ => s - x) ?_ ?_ ?_
    · intro x hx
      simp only [R, L, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hss : s - (s - x) = x := by abel
      rwa [hss]
    · intro x _ y _ hxy
      have hx : s - (s - x) = x := by abel
      have hy : s - (s - y) = y := by abel
      rw [← hx, ← hy, hxy]
    · intro y hy
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨s - y, ?_, by abel⟩
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
      have hss : s - (s - y) = y := by abel
      rwa [hss]
  have hF_iff (x : Fin N) : x + x = s ↔ x = s - x := by
    constructor
    · intro h; rw [← h]; abel
    · intro h
      calc
        x + x = x + (s - x) := congrArg (x + ·) h
        _ = s := by abel
  have hdisj_LR : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hdisj_LR_F : Disjoint (L ∪ R) F := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [L, R, F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [hF_iff] at h2
    rcases h1 with h1 | h1 <;> exact lt_irrefl x (by rwa [← h2] at h1)
  have hunion : (L ∪ R) ∪ F = Finset.univ := by
    ext x
    simp only [L, R, F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rw [hF_iff]
    rcases lt_trichotomy x (s - x) with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hcard : ((L ∪ R) ∪ F).card = N := by
    rw [hunion, Finset.card_univ, Fintype.card_fin]
  have hLcard : L.card = (sumFiber (⊤ : SimpleGraph (Fin N)) s).card := by
    rw [hL_eq, ← card_sumFiber_eq_card_sumFiberLeftVertices]
  rw [Finset.card_union_of_disjoint hdisj_LR_F, Finset.card_union_of_disjoint hdisj_LR,
    hLR_card, hLcard] at hcard
  dsimp only [F] at hcard
  omega

theorem card_sumFiber_top_odd_of_even {k : ℕ} (hk : 1 ≤ k)
    [DecidableRel (⊤ : SimpleGraph (Fin (2 * k))).Adj]
    (s : Fin (2 * k)) (hs : s.val % 2 = 1) :
    (sumFiber (⊤ : SimpleGraph (Fin (2 * k))) s).card = k := by
  let : NeZero (2 * k) := ⟨by omega⟩
  have hdouble := card_sumFiber_top_double s
  have hempty : (Finset.univ.filter (fun x : Fin (2 * k) => x + x = s)) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hx
    have hv := congrArg Fin.val hx
    change (x.val + x.val) % (2 * k) = s.val at hv
    have hlt := x.isLt
    by_cases h : x.val + x.val < 2 * k
    · rw [Nat.mod_eq_of_lt h] at hv
      omega
    · have hsub : (x.val + x.val) % (2 * k) = x.val + x.val - 2 * k := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at hv
      omega
  rw [hempty, Finset.card_empty] at hdouble
  omega

/-! ### Shift invariance and nested matching extraction -/

theorem card_sumFiber_shift {N : ℕ} [NeZero N]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (t s : Fin N) [DecidableRel (shiftGraph G t).Adj] :
    (sumFiber (shiftGraph G t) (s - (t + t))).card = (sumFiber G s).card := by
  refine Finset.card_bij (fun e _ => Sym2.map (fun x => x + t) e) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mk_mem_sumFiber] at he
      change s(u + t, v + t) ∈ sumFiber G s
      rw [mk_mem_sumFiber]
      refine ⟨he.1, ?_⟩
      calc
        (u + t) + (v + t) = (u + v) + (t + t) := by abel
        _ = (s - (t + t)) + (t + t) := by rw [he.2]
        _ = s := by abel
  · intro e₁ _ e₂ _ h
    induction e₁ using Sym2.ind with
    | _ a b =>
      induction e₂ using Sym2.ind with
      | _ c d =>
        change s(a + t, b + t) = s(c + t, d + t) at h
        rw [Sym2.eq_iff] at h ⊢
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨add_right_cancel h1, add_right_cancel h2⟩
        · exact Or.inr ⟨add_right_cancel h1, add_right_cancel h2⟩
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mk_mem_sumFiber] at he
      refine ⟨s(u - t, v - t), ?_, ?_⟩
      · rw [mk_mem_sumFiber]
        refine ⟨?_, ?_⟩
        · change G.Adj ((u - t) + t) ((v - t) + t)
          simpa only [sub_add_cancel] using he.1
        · calc
            (u - t) + (v - t) = (u + v) - (t + t) := by abel
            _ = s - (t + t) := by rw [he.2]
      · change s((u - t) + t, (v - t) + t) = s(u, v)
        simp only [sub_add_cancel]

theorem hasRedNM_of_antitone_pairs {N k : ℕ} (hk : 1 ≤ k)
    {H : SimpleGraph (Fin N)} {A : Finset (Fin N)} {b : Fin N → Fin N}
    (hcard : k ≤ A.card)
    (hpair : ∀ x ∈ A, x < b x)
    (hanti : ∀ x ∈ A, ∀ y ∈ A, x < y → b y < b x)
    (hadj : ∀ x ∈ A, H.Adj x (b x)) :
    HasRedNM H k := by
  let emb : Fin A.card ↪o Fin N := A.orderEmbOfFin rfl
  let a : Fin k → Fin N := fun i => emb ⟨i.val, by have := i.isLt; omega⟩
  have ha_mem (i : Fin k) : a i ∈ A :=
    Finset.orderEmbOfFin_mem A rfl ⟨i.val, by have := i.isLt; omega⟩
  have ha_mono : StrictMono a := by
    intro i j hij
    exact emb.strictMono (by change i.val < j.val; exact hij)
  have hb_anti : StrictAnti (fun i => b (a i)) := by
    intro i j hij
    exact hanti (a i) (ha_mem i) (a j) (ha_mem j) (ha_mono hij)
  have hab_lt (i j : Fin k) : a i < b (a j) := by
    rcases le_or_gt i j with hij | hji
    · exact lt_of_le_of_lt (ha_mono.monotone hij) (hpair (a j) (ha_mem j))
    · exact lt_trans (hpair (a i) (ha_mem i)) (hb_anti hji)
  let f : Fin (2 * k) → Fin N := fun p =>
    if hp : p.val < k then a ⟨p.val, hp⟩
    else b (a ⟨2 * k - 1 - p.val, by have := p.isLt; omega⟩)
  have hf_mono : StrictMono f := by
    intro p q hpq
    have hp_lt := p.isLt
    have hq_lt := q.isLt
    change p.val < q.val at hpq
    dsimp only [f]
    split_ifs with hp hq hq
    · exact ha_mono (by change p.val < q.val; exact hpq)
    · exact hab_lt _ _
    · omega
    · exact hb_anti (by change 2 * k - 1 - q.val < 2 * k - 1 - p.val; omega)
  refine ⟨f, isCyclicOrdered_of_strictMono (by omega) hf_mono, ?_⟩
  intro i
  have hi := i.isLt
  have hL : f (nmLeft i) = a i := by
    dsimp only [f, nmLeft]
    exact dite_eq_left hi
  have hR : f (nmRight i) = b (a i) := by
    dsimp only [f, nmRight]
    rw [dite_eq_right (by omega)]
    exact congrArg (fun j => b (a j)) (Fin.ext (by dsimp only; omega))
  rw [hL, hR]
  exact hadj (a i) (ha_mem i)

private theorem val_zero_sub_of_pos {N : ℕ} [NeZero N] {z : Fin N} (hz : 0 < z.val) :
    (0 - z).val = N - z.val := by
  have hlt := z.isLt
  rw [Fin.sub_def]
  change (N - z.val + 0) % N = N - z.val
  rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]

private theorem val_last_sub {N : ℕ} [NeZero N] (hN : 1 ≤ N) (z : Fin N) :
    ((⟨N - 1, by omega⟩ : Fin N) - z).val = N - 1 - z.val := by
  have hlt := z.isLt
  rw [Fin.sub_def]
  change (N - z.val + (N - 1)) % N = N - 1 - z.val
  rw [show N - z.val + (N - 1) = N + (N - 1 - z.val) by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

theorem hasRedNM_of_card_sumFiber_ge {N k : ℕ}
    (hk : 1 ≤ k)
    (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj]
    (s : Fin N)
    (hcard : k ≤ (sumFiber G s).card) :
    HasRedNM G k := by
  have hNpos : 0 < N := by have := s.isLt; omega
  let : NeZero N := ⟨by omega⟩
  let t : Fin N := ⟨(s.val + 1) / 2, by have := s.isLt; omega⟩
  let : DecidableRel (shiftGraph G t).Adj :=
    fun x y => inferInstanceAs (Decidable (G.Adj (x + t) (y + t)))
  rw [← hasRedNM_shift_iff G t]
  have hcard' : k ≤ (sumFiberLeftVertices (shiftGraph G t) (s - (t + t))).card := by
    rw [← card_sumFiber_eq_card_sumFiberLeftVertices, card_sumFiber_shift G t s]
    exact hcard
  by_cases hpar : s.val % 2 = 0
  · have hzero : s - (t + t) = 0 := by
      have htt : t + t = s := by
        apply Fin.ext
        change (t.val + t.val) % N = s.val
        have hlt := s.isLt
        have h2t : t.val + t.val = s.val := by dsimp [t]; omega
        rw [h2t, Nat.mod_eq_of_lt hlt]
      rw [htt, sub_self]
    rw [hzero] at hcard'
    refine hasRedNM_of_antitone_pairs hk hcard' (b := fun x => 0 - x) ?_ ?_ ?_
    · intro x hx
      exact (Finset.mem_filter.mp hx).2.1
    · intro x hx y _ hxy
      have hx_lt : x < 0 - x := (Finset.mem_filter.mp hx).2.1
      have hx_pos : 0 < x.val := by
        by_contra h
        have hx0 : x = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        rw [hx0, sub_zero] at hx_lt
        exact lt_irrefl 0 hx_lt
      have hy_pos : 0 < y.val := by
        change x.val < y.val at hxy
        omega
      change (0 - y).val < (0 - x).val
      rw [val_zero_sub_of_pos hy_pos, val_zero_sub_of_pos hx_pos]
      change x.val < y.val at hxy
      have := y.isLt
      omega
    · intro x hx
      exact (Finset.mem_filter.mp hx).2.2
  · have hs_odd : s.val % 2 = 1 := by omega
    have hN2 : 2 ≤ N := by have := s.isLt; omega
    let last : Fin N := ⟨N - 1, by omega⟩
    have hlast : s - (t + t) = last := by
      apply Fin.ext
      have hlt := s.isLt
      have h2t : t.val + t.val = s.val + 1 := by dsimp [t]; omega
      by_cases htop : s.val + 1 < N
      · have htt_val : (t + t).val = s.val + 1 := by
          change (t.val + t.val) % N = s.val + 1
          rw [h2t, Nat.mod_eq_of_lt htop]
        rw [Fin.sub_def]
        change (N - (t + t).val + s.val) % N = N - 1
        rw [htt_val, show N - (s.val + 1) + s.val = N - 1 by omega,
          Nat.mod_eq_of_lt (by omega)]
      · have hs_eq : s.val = N - 1 := by omega
        have htt_val : (t + t).val = 0 := by
          change (t.val + t.val) % N = 0
          rw [h2t, show s.val + 1 = N by omega, Nat.mod_self]
        rw [Fin.sub_def]
        change (N - (t + t).val + s.val) % N = N - 1
        rw [htt_val, hs_eq, Nat.sub_zero, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hlast] at hcard'
    refine hasRedNM_of_antitone_pairs hk hcard' (b := fun x => last - x) ?_ ?_ ?_
    · intro x hx
      exact (Finset.mem_filter.mp hx).2.1
    · intro x _ y _ hxy
      change (last - y).val < (last - x).val
      rw [val_last_sub (by omega) y, val_last_sub (by omega) x]
      change x.val < y.val at hxy
      have := y.isLt
      omega
    · intro x hx
      exact (Finset.mem_filter.mp hx).2.2

theorem card_sumFiber_le {N k : ℕ}
    (hk : 1 ≤ k)
    (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj]
    (havoid : ¬ HasRedNM G k)
    (s : Fin N) :
    (sumFiber G s).card ≤ k - 1 := by
  by_contra h
  have hge : k ≤ (sumFiber G s).card := by omega
  exact havoid (hasRedNM_of_card_sumFiber_ge hk G s hge)

theorem card_filter_add_eq_le {N k : ℕ}
    (hk : 1 ≤ k)
    (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj]
    (havoid : ¬ HasRedNM G k)
    (f : Sym2 (Fin N) → Fin N)
    (hf : ∀ u v : Fin N, f s(u, v) = u + v)
    (s : Fin N) :
    (G.edgeFinset.filter (fun e => f e = s)).card ≤ k - 1 := by
  have heq : G.edgeFinset.filter (fun e => f e = s) = sumFiber G s := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp [sumFiber, hf u v]
  rw [heq]
  exact card_sumFiber_le hk G havoid s

/-! ### Proposition 3.2: Cyclic Turán bound for nested matchings -/

theorem cyclic_turan {N k : ℕ}
    (hk : 1 ≤ k)
    (hN : 2 * k ≤ N)
    (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj]
    (havoid : ¬ HasRedNM G k) :
    G.edgeFinset.card ≤ (k - 1) * N := by
  have _ := hN
  rw [card_edgeFinset_eq_sum_sumFiber]
  calc
    ∑ s : Fin N, (sumFiber G s).card
        ≤ ∑ _s : Fin N, (k - 1) :=
          Finset.sum_le_sum (fun s _ => card_sumFiber_le hk G havoid s)
    _ = (k - 1) * N := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]

#print axioms cyclic_turan

end CyclicRamsey
