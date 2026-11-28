module

public import CyclicRamsey.ForcedRed
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Sort
public import Mathlib.Combinatorics.SimpleGraph.Clique

@[expose] public section

namespace CyclicRamsey

/-! ### Part 1: Canonical DP rank `cutRankNat` and `canonicalRank` -/

private theorem cyclicDist_self' {N : ℕ} (a : Fin N) : cyclicDist a a = 0 := by
  have ha := a.isLt
  unfold cyclicDist
  rw [show a.val + N - a.val = N by omega]
  exact Nat.mod_self N

theorem cyclicDist_eq_zero_iff {N : ℕ} (a b : Fin N) :
    cyclicDist a b = 0 ↔ a = b := by
  have hN : N ≠ 0 := by have := a.isLt; omega
  let : NeZero N := ⟨hN⟩
  rw [cyclicDist_eq_sub]
  constructor
  · intro h
    have hz : b - a = 0 := Fin.ext h
    exact (sub_eq_zero.mp hz).symm
  · rintro rfl
    simp

theorem cyclicDist_inj_right {N : ℕ} (a : Fin N) :
    Function.Injective (cyclicDist a) := by
  have hN : N ≠ 0 := by have := a.isLt; omega
  let : NeZero N := ⟨hN⟩
  intro u v h
  rw [cyclicDist_eq_sub, cyclicDist_eq_sub] at h
  have hsub : u - a = v - a := Fin.ext h
  have := congrArg (· + a) hsub
  simpa using this

theorem cutPath_len_lt {N ℓ q : ℕ} {G : SimpleGraph (Fin N)}
    (hℓ : 1 ≤ ℓ) (hblue : ¬ HasBlueMP G ℓ) {a v : Fin N}
    (h : CutPath G a q v) : q + 1 < ℓ := by
  by_contra hge
  have hle : ℓ ≤ q + 1 := by omega
  obtain ⟨f, hf, _, hedges⟩ := h
  let g : Fin ℓ → Fin N := fun i => f ⟨i.val, by have := i.isLt; omega⟩
  have hg_mono : StrictMono (fun i => cyclicDist a (g i)) := by
    intro i j hij
    exact hf (show (⟨i.val, by have := i.isLt; omega⟩ : Fin (q + 1)) <
      ⟨j.val, by have := j.isLt; omega⟩ from hij)
  apply hblue
  refine ⟨g, isCyclicOrdered_of_cut (by omega) a hg_mono, ?_⟩
  intro i
  exact hedges ⟨i.val, by have := i.isLt; omega⟩

noncomputable def cutRankSet {N : ℕ} (G : SimpleGraph (Fin N)) (ℓ : ℕ)
    (a v : Fin N) : Finset ℕ :=
  @Finset.filter ℕ (fun q => CutPath G a q v) (fun _ => Classical.propDecidable _)
    (Finset.range ℓ)

theorem mem_cutRankSet {N : ℕ} {G : SimpleGraph (Fin N)} {ℓ : ℕ} {a v : Fin N} {q : ℕ} :
    q ∈ cutRankSet G ℓ a v ↔ q < ℓ ∧ CutPath G a q v := by
  simp [cutRankSet]

theorem cutRankSet_nonempty {N : ℕ} (G : SimpleGraph (Fin N)) {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (a v : Fin N) : (cutRankSet G ℓ a v).Nonempty :=
  ⟨0, mem_cutRankSet.mpr ⟨by omega, cutPath_zero G a v⟩⟩

noncomputable def cutRankNat {N ℓ : ℕ} (G : SimpleGraph (Fin N))
    (hℓ : 3 ≤ ℓ) (_hblue : ¬ HasBlueMP G ℓ) (a v : Fin N) : ℕ :=
  (cutRankSet G ℓ a v).max' (cutRankSet_nonempty G hℓ a v)

theorem cutRankNat_mem {N ℓ : ℕ} (G : SimpleGraph (Fin N))
    (hℓ : 3 ≤ ℓ) (hblue : ¬ HasBlueMP G ℓ) (a v : Fin N) :
    cutRankNat G hℓ hblue a v ∈ cutRankSet G ℓ a v :=
  Finset.max'_mem _ _

theorem cutRankNat_cutPath {N ℓ : ℕ} (G : SimpleGraph (Fin N))
    (hℓ : 3 ≤ ℓ) (hblue : ¬ HasBlueMP G ℓ) (a v : Fin N) :
    CutPath G a (cutRankNat G hℓ hblue a v) v :=
  (mem_cutRankSet.mp (cutRankNat_mem G hℓ hblue a v)).2

theorem cutRankNat_lt {N ℓ : ℕ} (G : SimpleGraph (Fin N))
    (hℓ : 3 ≤ ℓ) (hblue : ¬ HasBlueMP G ℓ) (a v : Fin N) :
    cutRankNat G hℓ hblue a v < ℓ - 1 := by
  have hlt := cutPath_len_lt (by omega) hblue (cutRankNat_cutPath G hℓ hblue a v)
  omega

theorem le_cutRankNat_of_cutPath {N ℓ q : ℕ} {G : SimpleGraph (Fin N)}
    {hℓ : 3 ≤ ℓ} {hblue : ¬ HasBlueMP G ℓ} {a v : Fin N}
    (h : CutPath G a q v) : q ≤ cutRankNat G hℓ hblue a v := by
  have hlt := cutPath_len_lt (by omega) hblue h
  exact Finset.le_max' _ _ (mem_cutRankSet.mpr ⟨by omega, h⟩)

noncomputable def canonicalRank {N ℓ : ℕ} (G : SimpleGraph (Fin N))
    (hℓ : 3 ≤ ℓ) (hblue : ¬ HasBlueMP G ℓ) (a v : Fin N) : Fin (ℓ - 1) :=
  ⟨cutRankNat G hℓ hblue a v, cutRankNat_lt G hℓ hblue a v⟩

theorem canonicalRank_certificate {N ℓ : ℕ} (G : SimpleGraph (Fin N))
    (hℓ : 3 ≤ ℓ) (hblue : ¬ HasBlueMP G ℓ) :
    RankCertificate G ℓ (canonicalRank G hℓ hblue) := by
  intro a u v huv he
  change cutRankNat G hℓ hblue a u < cutRankNat G hℓ hblue a v
  have hpath := cutPath_extend (cutRankNat_cutPath G hℓ hblue a u) huv he
  have hle := le_cutRankNat_of_cutPath (hℓ := hℓ) (hblue := hblue) hpath
  omega

/-! ### Part 2: Diagonal zero and predecessor existence -/

theorem cutRankNat_diag {N ℓ : ℕ} (G : SimpleGraph (Fin N))
    (hℓ : 3 ≤ ℓ) (hblue : ¬ HasBlueMP G ℓ) (a : Fin N) :
    cutRankNat G hℓ hblue a a = 0 := by
  set q := cutRankNat G hℓ hblue a a
  obtain ⟨f, hf, hlast, _⟩ := cutRankNat_cutPath G hℓ hblue a a
  by_contra hq
  have hlt : (⟨0, by omega⟩ : Fin (q + 1)) < ⟨q, by omega⟩ := by
    change 0 < q
    omega
  have hd := hf hlt
  change cyclicDist a (f ⟨0, by omega⟩) < cyclicDist a (f ⟨cutRankNat G hℓ hblue a a, by omega⟩) at hd
  rw [hlast, cyclicDist_self'] at hd
  omega

theorem canonicalRank_diag {N ℓ : ℕ} (G : SimpleGraph (Fin N))
    (hℓ : 3 ≤ ℓ) (hblue : ¬ HasBlueMP G ℓ) (a : Fin N) :
    canonicalRank G hℓ hblue a a = ⟨0, by omega⟩ :=
  Fin.ext (cutRankNat_diag G hℓ hblue a)

theorem cutRankNat_pred {N ℓ q : ℕ} (G : SimpleGraph (Fin N))
    (hℓ : 3 ≤ ℓ) (hblue : ¬ HasBlueMP G ℓ) {a v : Fin N}
    (hq : cutRankNat G hℓ hblue a v = q + 1) :
    ∃ u : Fin N, cyclicDist a u < cyclicDist a v ∧ Gᶜ.Adj u v ∧
      cutRankNat G hℓ hblue a u = q := by
  have hpath : CutPath G a (q + 1) v := hq ▸ cutRankNat_cutPath G hℓ hblue a v
  obtain ⟨f, hf, hlast, hedges⟩ := hpath
  let u : Fin N := f ⟨q, by omega⟩
  have huv : cyclicDist a u < cyclicDist a v := by
    have hlt : (⟨q, by omega⟩ : Fin (q + 1 + 1)) < ⟨q + 1, by omega⟩ := by
      change q < q + 1
      omega
    simpa [u, hlast] using hf hlt
  have hadj : Gᶜ.Adj u v := by
    simpa [u, hlast] using hedges ⟨q, by omega⟩
  have hge : q ≤ cutRankNat G hℓ hblue a u := by
    apply le_cutRankNat_of_cutPath (hℓ := hℓ) (hblue := hblue)
    refine ⟨fun i => f ⟨i.val, by have := i.isLt; omega⟩, ?_, rfl, ?_⟩
    · intro i j hij
      exact hf (show (⟨i.val, by have := i.isLt; omega⟩ : Fin (q + 1 + 1)) <
        ⟨j.val, by have := j.isLt; omega⟩ from hij)
    · intro i
      exact hedges ⟨i.val, by have := i.isLt; omega⟩
  have hlt_rank : cutRankNat G hℓ hblue a u < cutRankNat G hℓ hblue a v :=
    canonicalRank_certificate G hℓ hblue a u v huv hadj
  refine ⟨u, huv, hadj, ?_⟩
  omega

/-! ### Part 3: Adjacent-cut staircase step laws and cyclic conservation -/

theorem cyclicDist_succ_of_ne {N : ℕ} [NeZero N] {a x : Fin N} (hx : x ≠ a) :
    cyclicDist (a + 1) x + 1 = cyclicDist a x := by
  rw [cyclicDist_eq_sub, cyclicDist_eq_sub]
  have hne : x - a ≠ 0 := sub_ne_zero.mpr hx
  have hpos : 0 < (x - a).val := by
    have : (x - a).val ≠ 0 := fun h => hne (Fin.ext h)
    omega
  have hN2 : 2 ≤ N := by
    by_contra hlt
    have hN1 : N = 1 := by
      have := NeZero.ne N
      omega
    apply hx
    apply Fin.ext
    have := a.isLt
    have := x.isLt
    omega
  have hone : (1 : Fin N).val = 1 := by
    change 1 % N = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hle : (1 : Fin N) ≤ x - a := by
    change (1 : Fin N).val ≤ (x - a).val
    omega
  have hsub : x - (a + 1) = (x - a) - 1 := by abel
  rw [hsub, Fin.sub_val_of_le hle, hone]
  omega

theorem cyclicDist_succ_self {N : ℕ} [NeZero N] (a : Fin N) :
    cyclicDist (a + 1) a = N - 1 := by
  rw [cyclicDist_eq_sub]
  have hsub : a - (a + 1) = -1 := by abel
  rw [hsub]
  by_cases hN1 : N = 1
  · subst hN1
    have := (-1 : Fin 1).isLt
    omega
  · have hN2 : 2 ≤ N := by
      have := NeZero.ne N
      omega
    have hone : (1 : Fin N).val = 1 := by
      change 1 % N = 1
      exact Nat.mod_eq_of_lt (by omega)
    have h0 : ((-1 : Fin N) + 1).val = 0 := by simp
    rw [Fin.val_add, hone] at h0
    have hlt := (-1 : Fin N).isLt
    by_cases hlt' : (-1 : Fin N).val + 1 < N
    · rw [Nat.mod_eq_of_lt hlt'] at h0; omega
    · omega

theorem cyclicDist_lt_N {N : ℕ} (a x : Fin N) : cyclicDist a x < N := by
  have hN : 0 < N := by have := a.isLt; omega
  unfold cyclicDist
  exact Nat.mod_lt _ hN

theorem cutRankNat_succ_le {N ℓ : ℕ} [NeZero N] (G : SimpleGraph (Fin N))
    (hℓ : 3 ≤ ℓ) (hblue : ¬ HasBlueMP G ℓ) {a v : Fin N} (hv : v ≠ a) :
    cutRankNat G hℓ hblue (a + 1) v ≤ cutRankNat G hℓ hblue a v := by
  set q := cutRankNat G hℓ hblue (a + 1) v
  obtain ⟨f, hf, hlast, hedges⟩ := cutRankNat_cutPath G hℓ hblue (a + 1) v
  have hne (i : Fin (q + 1)) : f i ≠ a := by
    intro hfa
    have hle : i ≤ ⟨q, by omega⟩ := by
      change i.val ≤ q
      have := i.isLt
      omega
    have hdist_le : cyclicDist (a + 1) (f i) ≤ cyclicDist (a + 1) v := by
      rw [← hlast]
      exact hf.monotone hle
    rw [hfa, cyclicDist_succ_self] at hdist_le
    have h1 := cyclicDist_succ_of_ne hv
    have h2 := cyclicDist_lt_N a v
    omega
  apply le_cutRankNat_of_cutPath (hℓ := hℓ) (hblue := hblue)
  refine ⟨f, ?_, hlast, hedges⟩
  intro i j hij
  have h1 : cyclicDist (a + 1) (f i) < cyclicDist (a + 1) (f j) := hf hij
  have h2 := cyclicDist_succ_of_ne (hne i)
  have h3 := cyclicDist_succ_of_ne (hne j)
  change cyclicDist a (f i) < cyclicDist a (f j)
  omega

theorem cutRankNat_le_succ_add_one {N ℓ : ℕ} [NeZero N] (G : SimpleGraph (Fin N))
    (hℓ : 3 ≤ ℓ) (hblue : ¬ HasBlueMP G ℓ) {a v : Fin N} (_hv : v ≠ a) :
    cutRankNat G hℓ hblue a v ≤ cutRankNat G hℓ hblue (a + 1) v + 1 := by
  set q := cutRankNat G hℓ hblue a v
  cases hq : q with
  | zero => omega
  | succ r =>
    have hpath : CutPath G a (r + 1) v := hq ▸ cutRankNat_cutPath G hℓ hblue a v
    obtain ⟨f, hf, hlast, hedges⟩ := hpath
    let g : Fin (r + 1) → Fin N := fun i => f ⟨i.val + 1, by have := i.isLt; omega⟩
    have hne (i : Fin (r + 1)) : g i ≠ a := by
      intro hga
      have hlt : (⟨0, by omega⟩ : Fin (r + 1 + 1)) < ⟨i.val + 1, by have := i.isLt; omega⟩ := by
        change 0 < i.val + 1
        omega
      have hd := hf hlt
      change cyclicDist a (f ⟨0, by omega⟩) < cyclicDist a (g i) at hd
      rw [hga, cyclicDist_self'] at hd
      omega
    have hcut : CutPath G (a + 1) r v := by
      refine ⟨g, ?_, ?_, ?_⟩
      · intro i j hij
        have hd : cyclicDist a (g i) < cyclicDist a (g j) :=
          hf (show (⟨i.val + 1, by have := i.isLt; omega⟩ : Fin (r + 1 + 1)) <
            ⟨j.val + 1, by have := j.isLt; omega⟩ by
              change i.val + 1 < j.val + 1
              change i.val < j.val at hij
              omega)
        have h1 := cyclicDist_succ_of_ne (hne i)
        have h2 := cyclicDist_succ_of_ne (hne j)
        change cyclicDist (a + 1) (g i) < cyclicDist (a + 1) (g j)
        omega
      · exact hlast
      · intro i
        exact hedges ⟨i.val + 1, by have := i.isLt; omega⟩
    have hle := le_cutRankNat_of_cutPath (hℓ := hℓ) (hblue := hblue) hcut
    omega

theorem sum_cutRankNat_succ_diag {N ℓ : ℕ} [NeZero N] (G : SimpleGraph (Fin N))
    (hℓ : 3 ≤ ℓ) (hblue : ¬ HasBlueMP G ℓ) :
    ∑ a : Fin N, cutRankNat G hℓ hblue (a + 1) a =
      ∑ a : Fin N, ∑ v ∈ Finset.univ.erase a,
        (cutRankNat G hℓ hblue a v - cutRankNat G hℓ hblue (a + 1) v) := by
  let R : Fin N → ℕ := fun a => ∑ v : Fin N, cutRankNat G hℓ hblue a v
  have hstep (a : Fin N) :
      (∑ v ∈ Finset.univ.erase a,
        (cutRankNat G hℓ hblue a v - cutRankNat G hℓ hblue (a + 1) v)) + R (a + 1) =
      R a + cutRankNat G hℓ hblue (a + 1) a := by
    have hRa : R a = ∑ v ∈ Finset.univ.erase a, cutRankNat G hℓ hblue a v := by
      dsimp only [R]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
        cutRankNat_diag G hℓ hblue a, zero_add]
    have hRsucc : R (a + 1) = cutRankNat G hℓ hblue (a + 1) a +
        ∑ v ∈ Finset.univ.erase a, cutRankNat G hℓ hblue (a + 1) v := by
      dsimp only [R]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    have hdiff :
        (∑ v ∈ Finset.univ.erase a,
          (cutRankNat G hℓ hblue a v - cutRankNat G hℓ hblue (a + 1) v)) +
        (∑ v ∈ Finset.univ.erase a, cutRankNat G hℓ hblue (a + 1) v) =
        ∑ v ∈ Finset.univ.erase a, cutRankNat G hℓ hblue a v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun v hv => ?_)
      have hne : v ≠ a := (Finset.mem_erase.mp hv).1
      have hle := cutRankNat_succ_le G hℓ hblue hne
      omega
    omega
  have hsum :
      (∑ a : Fin N, ∑ v ∈ Finset.univ.erase a,
        (cutRankNat G hℓ hblue a v - cutRankNat G hℓ hblue (a + 1) v)) +
      (∑ a : Fin N, R (a + 1)) =
      (∑ a : Fin N, R a) + ∑ a : Fin N, cutRankNat G hℓ hblue (a + 1) a := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun a _ => hstep a)
  have hshift : ∑ a : Fin N, R (a + 1) = ∑ a : Fin N, R a :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin N)) R
  omega

/-! ### Part 4: Level-clique and backward-edge lemmas in `forcedRed r` -/

theorem forcedRed_adj_of_le {N L : ℕ} {r : Fin N → Fin N → Fin L}
    {a u v : Fin N} (huv : cyclicDist a u < cyclicDist a v)
    (hr : r a v ≤ r a u) : (forcedRed r).Adj u v := by
  have hne : u ≠ v := by
    rintro rfl
    exact lt_irrefl _ huv
  exact ⟨hne, a, Or.inl ⟨huv, hr⟩⟩

theorem forcedRed_adj_of_eq {N L : ℕ} {r : Fin N → Fin N → Fin L}
    {a u v : Fin N} (hne : u ≠ v) (hr : r a u = r a v) :
    (forcedRed r).Adj u v := by
  have hd : cyclicDist a u ≠ cyclicDist a v := fun h => hne (cyclicDist_inj_right a h)
  rcases lt_or_gt_of_ne hd with hlt | hgt
  · exact ⟨hne, a, Or.inl ⟨hlt, le_of_eq hr.symm⟩⟩
  · exact ⟨hne, a, Or.inr ⟨hgt, le_of_eq hr⟩⟩

theorem forcedRed_isClique_rankFiber {N L : ℕ} (r : Fin N → Fin N → Fin L)
    (a : Fin N) (q : Fin L) :
    (forcedRed r).IsClique {v : Fin N | r a v = q} := by
  intro u hu v hv hne
  exact forcedRed_adj_of_eq hne (hu.trans hv.symm)

theorem hasRedNM_of_finset_clique {N k : ℕ} (hk : 1 ≤ k)
    {G : SimpleGraph (Fin N)} {S : Finset (Fin N)}
    (hcard : 2 * k ≤ S.card) (hclique : G.IsClique (S : Set (Fin N))) :
    HasRedNM G k := by
  let e : Fin S.card ↪o Fin N := S.orderEmbOfFin rfl
  let f : Fin (2 * k) → Fin N := fun i => e ⟨i.val, by have := i.isLt; omega⟩
  have hf_mono : StrictMono f := by
    intro i j hij
    exact e.strictMono (show (⟨i.val, by have := i.isLt; omega⟩ : Fin S.card) <
      ⟨j.val, by have := j.isLt; omega⟩ from hij)
  refine ⟨f, isCyclicOrdered_of_strictMono (by omega) hf_mono, ?_⟩
  intro i
  have hl_mem : f (nmLeft i) ∈ (S : Set (Fin N)) := Finset.orderEmbOfFin_mem S rfl _
  have hr_mem : f (nmRight i) ∈ (S : Set (Fin N)) := Finset.orderEmbOfFin_mem S rfl _
  have hne : f (nmLeft i) ≠ f (nmRight i) := by
    intro heq
    have hidx := hf_mono.injective heq
    have hv := congrArg Fin.val hidx
    simp only [nmLeft, nmRight] at hv
    have := i.isLt
    omega
  exact hclique hl_mem hr_mem hne

theorem hasRedNM_of_rankFiber_card {N L k : ℕ} (hk : 1 ≤ k)
    (r : Fin N → Fin N → Fin L) (a : Fin N) (q : Fin L)
    (hcard : 2 * k ≤ (Finset.univ.filter (fun v => r a v = q)).card) :
    HasRedNM (forcedRed r) k := by
  refine hasRedNM_of_finset_clique hk hcard ?_
  intro u hu v hv hne
  simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hu hv
  exact forcedRed_adj_of_eq hne (hu.trans hv.symm)

end CyclicRamsey
