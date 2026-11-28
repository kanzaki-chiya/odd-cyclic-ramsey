module

public import CyclicRamsey.CyclicApi
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

@[expose] public section

namespace CyclicRamsey

/-! ### Part 1: Blue `MP_3` avoidance forces blue degree `≤ 1` -/

private def triple {N : ℕ} (a b c : Fin N) (i : Fin 3) : Fin N :=
  if i.val = 0 then a else if i.val = 1 then b else c

private theorem triple_cyclic_of_zero {N : ℕ} {u w : Fin N}
    (hu : 0 < u.val) (huw : u.val < w.val) :
    IsCyclicOrdered (triple w ⟨0, by have := w.isLt; omega⟩ u) := by
  have hw := w.isLt
  have h0 : cyclicDist w w = 0 := by
    unfold cyclicDist
    rw [show w.val + N - w.val = N by omega]
    exact Nat.mod_self N
  have h1 : cyclicDist w ⟨0, by omega⟩ = N - w.val := by
    unfold cyclicDist
    simp only [Nat.zero_add]
    exact Nat.mod_eq_of_lt (by omega)
  have h2 : cyclicDist w u = u.val + N - w.val := by
    unfold cyclicDist
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨by decide, ?_⟩
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  change i.val < j.val at hij
  change cyclicDist w (triple w ⟨0, by omega⟩ u i) <
    cyclicDist w (triple w ⟨0, by omega⟩ u j)
  unfold triple
  split_ifs <;> simp_all <;> omega

theorem blue_adj_unique {N : ℕ} {G : SimpleGraph (Fin N)}
    (hblue : ¬ HasBlueMP G 3) {v u w : Fin N}
    (hu : Gᶜ.Adj v u) (hw : Gᶜ.Adj v w) : u = w := by
  by_contra hneq
  have hN : N ≠ 0 := by have := v.isLt; omega
  let : NeZero N := ⟨hN⟩
  have hblue' : ¬ HasBlueMP (shiftGraph G v) 3 := fun h =>
    hblue ((hasBlueMP_shift_iff G v).mp h)
  let u' : Fin N := u - v
  let w' : Fin N := w - v
  have hzu : (shiftGraph G v)ᶜ.Adj (⟨0, by omega⟩ : Fin N) u' := by
    have hz : (⟨0, by omega⟩ : Fin N) = 0 := Fin.ext rfl
    rw [hz, SimpleGraph.compl_adj]
    refine ⟨?_, ?_⟩
    · intro h
      have := congrArg (· + v) h
      simp only [zero_add, u', sub_add_cancel] at this
      exact hu.ne this
    · simpa [shiftGraph, u'] using hu.2
  have hzw : (shiftGraph G v)ᶜ.Adj (⟨0, by omega⟩ : Fin N) w' := by
    have hz : (⟨0, by omega⟩ : Fin N) = 0 := Fin.ext rfl
    rw [hz, SimpleGraph.compl_adj]
    refine ⟨?_, ?_⟩
    · intro h
      have := congrArg (· + v) h
      simp only [zero_add, w', sub_add_cancel] at this
      exact hw.ne this
    · simpa [shiftGraph, w'] using hw.2
  have hu0 : 0 < u'.val := by
    have hne : u' ≠ ⟨0, by omega⟩ := hzu.ne.symm
    have hv : u'.val ≠ 0 := fun h => hne (Fin.ext h)
    omega
  have hw0 : 0 < w'.val := by
    have hne : w' ≠ ⟨0, by omega⟩ := hzw.ne.symm
    have hv : w'.val ≠ 0 := fun h => hne (Fin.ext h)
    omega
  have huw_ne : u'.val ≠ w'.val := by
    intro h
    have heq : u' = w' := Fin.ext h
    apply hneq
    have := congrArg (· + v) heq
    simpa [u', w'] using this
  have hmp : ∀ a b : Fin N, 0 < a.val → a.val < b.val →
      (shiftGraph G v)ᶜ.Adj ⟨0, by omega⟩ a →
      (shiftGraph G v)ᶜ.Adj ⟨0, by omega⟩ b →
      HasBlueMP (shiftGraph G v) 3 := by
    intro a b ha hab hza hzb
    refine ⟨triple b ⟨0, by omega⟩ a, triple_cyclic_of_zero ha hab, ?_⟩
    intro i
    have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
    rcases hi with hi | hi
    · simpa [triple, mpLeft, mpRight, hi] using hzb.symm
    · simpa [triple, mpLeft, mpRight, hi] using hza
  rcases lt_or_gt_of_ne huw_ne with hlt | hgt
  · exact hblue' (hmp u' w' hu0 hlt hzu hzw)
  · exact hblue' (hmp w' u' hw0 hgt hzw hzu)

theorem blue_degree_le_one {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel Gᶜ.Adj] (hblue : ¬ HasBlueMP G 3) (v : Fin N) :
    Gᶜ.degree v ≤ 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_le_one]
  intro u hu w hw
  rw [SimpleGraph.mem_neighborFinset] at hu hw
  exact blue_adj_unique hblue hu hw

/-! ### Part 2: Matching bounds, handshaking, and complement edge counting -/

theorem twice_card_edges_le_of_degree_le_one {N : ℕ}
    (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (hdeg : ∀ v, H.degree v ≤ 1) :
    2 * H.edgeFinset.card ≤ N := by
  calc
    2 * H.edgeFinset.card = ∑ v : Fin N, H.degree v :=
      (SimpleGraph.sum_degrees_eq_twice_card_edges H).symm
    _ ≤ ∑ _v : Fin N, 1 := Finset.sum_le_sum (fun v _ => hdeg v)
    _ = N := by simp

theorem card_edges_le_div_two_of_degree_le_one {N : ℕ}
    (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (hdeg : ∀ v, H.degree v ≤ 1) :
    H.edgeFinset.card ≤ N / 2 := by
  have h := twice_card_edges_le_of_degree_le_one H hdeg
  omega

theorem blue_edge_card_le {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel Gᶜ.Adj] (hblue : ¬ HasBlueMP G 3) :
    Gᶜ.edgeFinset.card ≤ N / 2 :=
  card_edges_le_div_two_of_degree_le_one Gᶜ (blue_degree_le_one G hblue)

theorem degree_eq_one_of_twice_card_edges_eq {N : ℕ}
    (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (hdeg : ∀ v, H.degree v ≤ 1)
    (hcard : 2 * H.edgeFinset.card = N) (v : Fin N) :
    H.degree v = 1 := by
  have hsum : ∑ x : Fin N, H.degree x = ∑ _x : Fin N, 1 := by
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges, hcard]
    simp
  exact (Finset.sum_eq_sum_iff_of_le (fun x _ => hdeg x)).mp hsum v (Finset.mem_univ v)

theorem disjoint_edgeFinset_compl {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    Disjoint G.edgeFinset Gᶜ.edgeFinset := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  rw [SimpleGraph.mem_edgeFinset] at h1 h2
  refine Sym2.ind (fun u v h1 h2 => ?_) e h1 h2
  rw [SimpleGraph.mem_edgeSet] at h1 h2
  exact h2.2 h1

theorem union_edgeFinset_compl {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph (Fin N)).edgeFinset := by
  ext e
  rw [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset,
    SimpleGraph.mem_edgeFinset]
  refine Sym2.ind (fun u v => ?_) e
  simp only [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj, SimpleGraph.top_adj]
  constructor
  · rintro (h | ⟨hne, _⟩)
    · exact h.ne
    · exact hne
  · intro hne
    by_cases h : G.Adj u v
    · exact Or.inl h
    · exact Or.inr ⟨hne, h⟩

theorem card_edgeFinset_add_compl_eq_top {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    G.edgeFinset.card + Gᶜ.edgeFinset.card = (⊤ : SimpleGraph (Fin N)).edgeFinset.card := by
  rw [← Finset.card_union_of_disjoint (disjoint_edgeFinset_compl G), union_edgeFinset_compl]

theorem twice_card_edgeFinset_top (N : ℕ) :
    2 * (⊤ : SimpleGraph (Fin N)).edgeFinset.card = N * (N - 1) := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  have hdeg (v : Fin N) : (⊤ : SimpleGraph (Fin N)).degree v = N - 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : (⊤ : SimpleGraph (Fin N)).neighborFinset v = Finset.univ.erase v := by
      ext u
      simp [ne_comm]
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
  simp [hdeg]

theorem twice_card_edgeFinset_add_compl {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    2 * (G.edgeFinset.card + Gᶜ.edgeFinset.card) = N * (N - 1) := by
  rw [card_edgeFinset_add_compl_eq_top, twice_card_edgeFinset_top]

/-! ### Part 3: Endpoint-sum fibers and weighted handshaking -/

def edgeSumFin {N : ℕ} [NeZero N] (e : Sym2 (Fin N)) : Fin N :=
  Sym2.lift ⟨fun u v => u + v, fun u v => add_comm u v⟩ e

@[simp] theorem edgeSumFin_mk {N : ℕ} [NeZero N] (u v : Fin N) :
    edgeSumFin s(u, v) = u + v := rfl

theorem edgeSumFin_val_mk {N : ℕ} [NeZero N] (u v : Fin N) :
    (edgeSumFin s(u, v)).val = (u.val + v.val) % N := by
  simp [edgeSumFin, Fin.val_add]

def edgeFiber {N : ℕ} [NeZero N] (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (s : Fin N) : Finset (Sym2 (Fin N)) :=
  H.edgeFinset.filter (fun e => edgeSumFin e = s)

theorem card_edgeFiber_add_compl {N : ℕ} [NeZero N] (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (s : Fin N) :
    (edgeFiber G s).card + (edgeFiber Gᶜ s).card =
      (edgeFiber (⊤ : SimpleGraph (Fin N)) s).card := by
  have hdisj : Disjoint (edgeFiber G s) (edgeFiber Gᶜ s) :=
    (disjoint_edgeFinset_compl G).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext e
  simp only [edgeFiber, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨h1, hs⟩ | ⟨h2, hs⟩)
    · exact ⟨by rw [← union_edgeFinset_compl G]; exact Finset.mem_union_left _ h1, hs⟩
    · exact ⟨by rw [← union_edgeFinset_compl G]; exact Finset.mem_union_right _ h2, hs⟩
  · rintro ⟨htop, hs⟩
    rw [← union_edgeFinset_compl G, Finset.mem_union] at htop
    rcases htop with h1 | h2
    · exact Or.inl ⟨h1, hs⟩
    · exact Or.inr ⟨h2, hs⟩

theorem card_incident_edges_eq_degree {N : ℕ}
    (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] (v : Fin N) :
    (H.edgeFinset.filter (fun e => v ∈ e)).card = H.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  symm
  refine Finset.card_bij (fun u _ => s(v, u)) ?_ ?_ ?_
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact ⟨hu, Sym2.mem_mk_left v u⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    rw [SimpleGraph.mem_neighborFinset] at hu₁ hu₂
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨h1, _⟩
    · exact h
    · exact absurd h1 hu₂.ne
  · intro e he
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    obtain ⟨hadj, hv⟩ := he
    refine Sym2.ind (fun a b hadj hv => ?_) e hadj hv
    rw [SimpleGraph.mem_edgeSet] at hadj
    rw [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact ⟨b, (SimpleGraph.mem_neighborFinset H v b).mpr hadj, rfl⟩
    · exact ⟨a, (SimpleGraph.mem_neighborFinset H v a).mpr hadj.symm, Sym2.eq_swap⟩

theorem sum_edgeSumFin_eq_sum_degree_smul {N : ℕ} [NeZero N]
    (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] :
    ∑ e ∈ H.edgeFinset, edgeSumFin e = ∑ v : Fin N, H.degree v • v := by
  have hedge : ∀ e ∈ H.edgeFinset,
      edgeSumFin e = ∑ v : Fin N, if v ∈ e then v else 0 := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    refine Sym2.ind (fun u w hadj => ?_) e he
    rw [SimpleGraph.mem_edgeSet] at hadj
    have hset : Finset.univ.filter (fun v : Fin N => v ∈ s(u, w)) = {u, w} := by
      ext v
      simp [Sym2.mem_iff]
    rw [← Finset.sum_filter, hset, Finset.sum_pair hadj.ne, edgeSumFin_mk]
  calc
    ∑ e ∈ H.edgeFinset, edgeSumFin e
        = ∑ e ∈ H.edgeFinset, ∑ v : Fin N, if v ∈ e then v else 0 :=
          Finset.sum_congr rfl hedge
    _ = ∑ v : Fin N, ∑ e ∈ H.edgeFinset, if v ∈ e then v else 0 := Finset.sum_comm
    _ = ∑ v : Fin N, (H.edgeFinset.filter (fun e => v ∈ e)).card • v := by
          refine Finset.sum_congr rfl (fun v _ => ?_)
          rw [← Finset.sum_filter, Finset.sum_const]
    _ = ∑ v : Fin N, H.degree v • v := by
          refine Finset.sum_congr rfl (fun v _ => ?_)
          rw [card_incident_edges_eq_degree]

theorem sum_edgeSumFin_of_perfect_matching {N : ℕ} [NeZero N]
    (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (hdeg : ∀ v, H.degree v = 1) :
    ∑ e ∈ H.edgeFinset, edgeSumFin e = ∑ v : Fin N, v := by
  rw [sum_edgeSumFin_eq_sum_degree_smul]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [hdeg v, one_smul]

/-! ### Part 4: Arithmetic on `Fin (2 * k)`, odd fibers, and modular contradiction -/

theorem fin_sum_val_eq_sum_val_mod {α : Type*} {N : ℕ} [NeZero N]
    (s : Finset α) (f : α → Fin N) :
    (∑ x ∈ s, f x).val = (∑ x ∈ s, (f x).val) % N := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Fin.val_add, ih, Nat.add_mod_mod]

private theorem twice_sum_range (n : ℕ) :
    2 * ∑ i ∈ Finset.range n, i = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    cases m with
    | zero => simp
    | succ r =>
      change (r + 1) * r + 2 * (r + 1) = (r + 1 + 1) * (r + 1)
      ring

theorem sum_fin_val_two_mul (k : ℕ) :
    ∑ v : Fin (2 * k), v.val = k * (2 * k - 1) := by
  have h1 : ∑ v : Fin (2 * k), v.val = ∑ i ∈ Finset.range (2 * k), i :=
    Fin.sum_univ_eq_sum_range (fun i => i) (2 * k)
  have h2 := twice_sum_range (2 * k)
  have h3 : (2 * k) * (2 * k - 1) = 2 * (k * (2 * k - 1)) := by ring
  rw [h1]
  omega

theorem sum_fin_val_two_mul_mod {k : ℕ} (hk : 1 ≤ k) :
    (∑ v : Fin (2 * k), v.val) % (2 * k) = k := by
  rw [sum_fin_val_two_mul]
  cases k with
  | zero => omega
  | succ m =>
    have h : (m + 1) * (2 * (m + 1) - 1) = (m + 1) + 2 * (m + 1) * m := by
      change (m + 1) * (2 * m + 1) = (m + 1) + 2 * (m + 1) * m
      ring
    rw [h, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)

def oddSums (k : ℕ) : Finset (Fin (2 * k)) :=
  Finset.univ.filter (fun s => s.val % 2 = 1)

theorem card_oddSums (k : ℕ) : (oddSums k).card = k := by
  conv_rhs => rw [← Finset.card_fin k]
  symm
  refine Finset.card_bij (fun i _ => (⟨2 * i.val + 1, by have := i.isLt; omega⟩ : Fin (2 * k)))
    ?_ ?_ ?_
  · intro i _
    simp only [oddSums, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro i _ j _ h
    have hv := congrArg Fin.val h
    simp only at hv
    exact Fin.ext (by omega)
  · intro s hs
    simp only [oddSums, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine ⟨⟨s.val / 2, by have := s.isLt; omega⟩, Finset.mem_univ _, ?_⟩
    exact Fin.ext (by simp only; omega)

private theorem sum_range_odd (k : ℕ) :
    ∑ i ∈ Finset.range k, (2 * i + 1) = k * k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem sum_oddSums_val (k : ℕ) :
    ∑ s ∈ oddSums k, s.val = k * k := by
  have hbij : ∑ i : Fin k, (2 * i.val + 1) = ∑ s ∈ oddSums k, s.val := by
    refine Finset.sum_bij
      (fun i _ => (⟨2 * i.val + 1, by have := i.isLt; omega⟩ : Fin (2 * k))) ?_ ?_ ?_ ?_
    · intro i _
      simp only [oddSums, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro i _ j _ h
      have hv := congrArg Fin.val h
      simp only at hv
      exact Fin.ext (by omega)
    · intro s hs
      simp only [oddSums, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine ⟨⟨s.val / 2, by have := s.isLt; omega⟩, Finset.mem_univ _, ?_⟩
      exact Fin.ext (by simp only; omega)
    · intro i _
      rfl
  rw [← hbij, Fin.sum_univ_eq_sum_range (fun i => 2 * i + 1) k, sum_range_odd]

theorem sum_oddSums_val_mod_even {k : ℕ} (heven : k % 2 = 0) :
    (∑ s ∈ oddSums k, s.val) % (2 * k) = 0 := by
  rw [sum_oddSums_val]
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
  have h : (2 * m) * (2 * m) = (2 * (2 * m)) * m := by ring
  rw [h]
  exact Nat.mul_mod_right _ _

theorem card_edgeFiber_top_odd {k : ℕ} [NeZero (2 * k)]
    {s : Fin (2 * k)} (hs : s.val % 2 = 1) :
    (edgeFiber (⊤ : SimpleGraph (Fin (2 * k))) s).card = k := by
  let p : Fin (2 * k) → Sym2 (Fin (2 * k)) := fun v => s(v, s - v)
  have hne (v : Fin (2 * k)) : v ≠ s - v := by
    intro h
    have hsum : v + v = s := by
      have := congrArg (v + ·) h
      simpa [add_sub_cancel] using this
    have hval : (v.val + v.val) % (2 * k) = s.val := by
      have := congrArg Fin.val hsum
      simpa [Fin.val_add] using this
    have hmod2 : ((v.val + v.val) % (2 * k)) % 2 = 0 := by
      have hdiv : 2 ∣ 2 * k := ⟨k, rfl⟩
      rw [Nat.mod_mod_of_dvd _ hdiv]
      omega
    omega
  have hmaps : ∀ v ∈ (Finset.univ : Finset (Fin (2 * k))),
      p v ∈ edgeFiber (⊤ : SimpleGraph (Fin (2 * k))) s := by
    intro v _
    simp only [edgeFiber, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet, SimpleGraph.top_adj, p, edgeSumFin_mk]
    exact ⟨hne v, add_sub_cancel v s⟩
  have hpre : ∀ e ∈ edgeFiber (⊤ : SimpleGraph (Fin (2 * k))) s,
      (Finset.univ.filter (fun v : Fin (2 * k) => p v = e)).card = 2 := by
    intro e he
    simp only [edgeFiber, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    obtain ⟨htop, hsum⟩ := he
    refine Sym2.ind (fun u w htop hsum => ?_) e htop hsum
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at htop
    simp only [edgeSumFin_mk] at hsum
    have hwu : s - u = w := (eq_sub_of_add_eq' hsum).symm
    have huw : s - w = u := (eq_sub_of_add_eq hsum).symm
    have hset : Finset.univ.filter (fun v : Fin (2 * k) => p v = s(u, w)) = {u, w} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, p, Sym2.eq_iff]
      constructor
      · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact Or.inl ⟨rfl, hwu⟩
        · exact Or.inr ⟨rfl, huw⟩
    rw [hset, Finset.card_pair htop]
  have hcount : (Finset.univ : Finset (Fin (2 * k))).card =
      ∑ e ∈ edgeFiber (⊤ : SimpleGraph (Fin (2 * k))) s,
        (Finset.univ.filter (fun v : Fin (2 * k) => p v = e)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.card_fin, Finset.sum_congr rfl hpre, Finset.sum_const, smul_eq_mul] at hcount
  omega

theorem no_matching_covering_odd_fibers {k : ℕ} (hk : 1 ≤ k) (heven : k % 2 = 0)
    [NeZero (2 * k)]
    (H : SimpleGraph (Fin (2 * k))) [DecidableRel H.Adj]
    (hdeg : ∀ v, H.degree v ≤ 1)
    (hodd : ∀ s ∈ oddSums k, 1 ≤ (edgeFiber H s).card) :
    False := by
  have hle : H.edgeFinset.card ≤ k := by
    have := twice_card_edges_le_of_degree_le_one H hdeg
    omega
  have htotal : H.edgeFinset.card = ∑ s : Fin (2 * k), (edgeFiber H s).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have hodd_sum_ge : k ≤ ∑ s ∈ oddSums k, (edgeFiber H s).card := by
    calc
      k = (oddSums k).card := (card_oddSums k).symm
      _ = ∑ _s ∈ oddSums k, 1 := by simp
      _ ≤ ∑ s ∈ oddSums k, (edgeFiber H s).card := Finset.sum_le_sum hodd
  have hsub_le : ∑ s ∈ oddSums k, (edgeFiber H s).card ≤
      ∑ s : Fin (2 * k), (edgeFiber H s).card :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hcard_eq : H.edgeFinset.card = k := by omega
  have hodd_sum_eq : ∑ s ∈ oddSums k, (edgeFiber H s).card = k := by omega
  have hdeg1 : ∀ v, H.degree v = 1 :=
    degree_eq_one_of_twice_card_edges_eq H hdeg (by omega)
  have hodd_card_one : ∀ s ∈ oddSums k, (edgeFiber H s).card = 1 := by
    intro s hs
    have hsum : ∑ x ∈ oddSums k, (1 : ℕ) = ∑ x ∈ oddSums k, (edgeFiber H x).card := by
      rw [hodd_sum_eq]
      simp [card_oddSums]
    exact ((Finset.sum_eq_sum_iff_of_le hodd).mp hsum s hs).symm
  have hsplit := Finset.sum_add_sum_compl (oddSums k) (fun s => (edgeFiber H s).card)
  have hcompl_zero : ∑ s ∈ (oddSums k)ᶜ, (edgeFiber H s).card = 0 := by
    omega
  have hcompl_card_zero : ∀ s ∈ (oddSums k)ᶜ, (edgeFiber H s).card = 0 := by
    intro s hs
    exact (Finset.sum_eq_zero_iff.mp hcompl_zero) s hs
  have hsum_edges : ∑ e ∈ H.edgeFinset, edgeSumFin e = ∑ s ∈ oddSums k, s := by
    have hfib : ∑ s : Fin (2 * k), ∑ e ∈ edgeFiber H s, edgeSumFin e =
        ∑ e ∈ H.edgeFinset, edgeSumFin e :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) edgeSumFin
    rw [← hfib]
    have hterm (s : Fin (2 * k)) :
        ∑ e ∈ edgeFiber H s, edgeSumFin e = (edgeFiber H s).card • s := by
      have hc : ∀ e ∈ edgeFiber H s, edgeSumFin e = s := fun e he =>
        (Finset.mem_filter.mp he).2
      rw [Finset.sum_congr rfl hc, Finset.sum_const]
    rw [Finset.sum_congr rfl (fun s _ => hterm s)]
    rw [← Finset.sum_add_sum_compl (oddSums k) (fun s => (edgeFiber H s).card • s)]
    have h1 : ∑ s ∈ oddSums k, (edgeFiber H s).card • s = ∑ s ∈ oddSums k, s := by
      refine Finset.sum_congr rfl (fun s hs => ?_)
      rw [hodd_card_one s hs, one_smul]
    have h2 : ∑ s ∈ (oddSums k)ᶜ, (edgeFiber H s).card • s = 0 := by
      refine Finset.sum_eq_zero (fun s hs => ?_)
      rw [hcompl_card_zero s hs, zero_smul]
    rw [h1, h2, add_zero]
  have hmatch := sum_edgeSumFin_of_perfect_matching H hdeg1
  have heq : ∑ v : Fin (2 * k), v = ∑ s ∈ oddSums k, s := by
    rw [← hmatch, hsum_edges]
  have hval := congrArg Fin.val heq
  rw [fin_sum_val_eq_sum_val_mod, fin_sum_val_eq_sum_val_mod,
    sum_fin_val_two_mul_mod hk, sum_oddSums_val_mod_even heven] at hval
  omega

end CyclicRamsey
