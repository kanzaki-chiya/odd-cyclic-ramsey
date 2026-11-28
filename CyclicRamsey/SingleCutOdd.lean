module

public import CyclicRamsey.SingleCut
public import CyclicRamsey.LThree
public import CyclicRamsey.KFiveSmall
public import CyclicRamsey.LowerBounds
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace CyclicRamsey

/-! ### Part 1: Separated Linear Split (`HasSplitLinearNM`), Lift, and Knaster-Tarski -/

/-- A graph `G` on `Fin n` has a separated linear split of total size `M` if some prefix
`{u | u.val < p}` and complementary suffix `{v | p ≤ v.val}` carry linear nested matchings
of sizes `a` and `b` with `a + b = M`. -/
def HasSplitLinearNM {n : ℕ} (G : SimpleGraph (Fin n)) (M : ℕ) : Prop :=
  ∃ a b p : ℕ, a + b = M ∧
    HasLinearNM G (Finset.univ.filter (fun u : Fin n => u.val < p)) a ∧
    HasLinearNM G (Finset.univ.filter (fun v : Fin n => p ≤ v.val)) b

theorem HasSplitLinearNM.hasRedNM {n M : ℕ} (hM : 1 ≤ M) {G : SimpleGraph (Fin n)}
    (h : HasSplitLinearNM G M) : HasRedNM G M := by
  obtain ⟨a, b, p, hab, hA, hB⟩ := h
  have hsep : ∀ u ∈ Finset.univ.filter (fun u : Fin n => u.val < p),
      ∀ v ∈ Finset.univ.filter (fun v : Fin n => p ≤ v.val), u < v := by
    intro u hu v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    change u.val < v.val
    omega
  rw [← hab]
  exact hasRedNM_add_of_separated (by omega) hsep hA hB

private theorem hasLinearNM_singleCut_bipartite' {n L t lo s hi : ℕ}
    {r : Fin n → Fin L} (q : Fin L) (hlos : lo ≤ s) (hshi : s ≤ hi)
    (hU : t ≤ (Finset.univ.filter (fun u : Fin n => lo ≤ u.val ∧ u.val < s ∧ q ≤ r u)).card)
    (hV : t ≤ (Finset.univ.filter (fun v : Fin n => s ≤ v.val ∧ v.val < hi ∧ r v ≤ q)).card) :
    HasLinearNM (singleCutRed r)
      (Finset.univ.filter (fun x : Fin n => lo ≤ x.val ∧ x.val < hi)) t := by
  let U := Finset.univ.filter (fun u : Fin n => lo ≤ u.val ∧ u.val < s ∧ q ≤ r u)
  let V := Finset.univ.filter (fun v : Fin n => s ≤ v.val ∧ v.val < hi ∧ r v ≤ q)
  have hsep : ∀ u ∈ U, ∀ v ∈ V, u < v := by
    intro u hu v hv
    simp only [U, V, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    change u.val < v.val
    omega
  have hadj : ∀ u ∈ U, ∀ v ∈ V, (singleCutRed r).Adj u v := by
    intro u hu v hv
    have huv := hsep u hu v hv
    simp only [U, V, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact singleCutRed_adj_of_le huv (le_trans hv.2.2 hu.2.2)
  have hlin := hasLinearNM_of_bipartite hU hV hsep hadj
  refine hlin.mono_set ?_
  intro x hx
  rw [Finset.mem_union] at hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  rcases hx with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega

private theorem hasLinearNM_singleCut_fiber {n L t : ℕ} {r : Fin n → Fin L}
    {S : Finset (Fin n)} (q : Fin L)
    (hcard : 2 * t ≤ (S.filter (fun x => r x = q)).card) :
    HasLinearNM (singleCutRed r) S t := by
  have hclique : (singleCutRed r).IsClique (S.filter (fun x => r x = q) : Set (Fin n)) := by
    intro u hu v hv hne
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hu hv
    exact singleCutRed_adj_of_eq hne (hu.2.trans hv.2.symm)
  exact (hasLinearNM_of_clique hcard hclique).mono_set (Finset.filter_subset _ _)

private theorem hasLinearNM_singleCut_map {n N L' L t : ℕ}
    (e : Fin n ↪o Fin N) {r' : Fin n → Fin L'} {r : Fin N → Fin L}
    (hmono : ∀ x y : Fin n, r' y ≤ r' x → r (e y) ≤ r (e x))
    {S : Finset (Fin n)} (h : HasLinearNM (singleCutRed r') S t) :
    HasLinearNM (singleCutRed r) (S.image e) t := by
  obtain ⟨f, hf_mono, hf_mem, hf_adj⟩ := h
  refine ⟨fun i => e (f i), e.strictMono.comp hf_mono,
    fun i => Finset.mem_image_of_mem e (hf_mem i), ?_⟩
  intro i
  rcases hf_adj i with ⟨hlt, hle⟩ | ⟨hlt, hle⟩
  · exact singleCutRed_adj_of_le (e.strictMono hlt) (hmono _ _ hle)
  · exact (singleCutRed_adj_of_le (e.strictMono hlt) (hmono _ _ hle)).symm

theorem hasSplitLinearNM_lift_orderEmb {n N L' L M : ℕ}
    (e : Fin n ↪o Fin N) {r' : Fin n → Fin L'} {r : Fin N → Fin L}
    (hmono : ∀ x y : Fin n, r' y ≤ r' x → r (e y) ≤ r (e x))
    (h : HasSplitLinearNM (singleCutRed r') M) :
    HasSplitLinearNM (singleCutRed r) M := by
  obtain ⟨a, b, p, hab, hA, hB⟩ := h
  by_cases hp : p < n
  · let p' : ℕ := (e ⟨p, hp⟩).val
    refine ⟨a, b, p', hab, ?_, ?_⟩
    · refine (hasLinearNM_singleCut_map e hmono hA).mono_set ?_
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact e.strictMono (show u < ⟨p, hp⟩ from hu)
    · refine (hasLinearNM_singleCut_map e hmono hB).mono_set ?_
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact e.monotone (show (⟨p, hp⟩ : Fin n) ≤ v from hv)
  · have hB_empty : Finset.univ.filter (fun v : Fin n => p ≤ v.val) = ∅ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have := v.isLt
      omega
    have hb0 : b = 0 := by
      have hc := hB.card_le
      rw [hB_empty, Finset.card_empty] at hc
      omega
    subst hb0
    refine ⟨a, 0, N, hab, ?_, hasLinearNM_zero _ _⟩
    refine (hasLinearNM_singleCut_map e hmono hA).mono_set ?_
    intro x _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact x.isLt

/-- Discrete Knaster-Tarski fixed point theorem on `{0, ..., M}`. -/
theorem knaster_tarski_nat (M : ℕ) (F : ℕ → ℕ)
    (hbound : ∀ d ≤ M, F d ≤ M)
    (hmono : ∀ d₁ d₂, d₁ ≤ d₂ → d₂ ≤ M → F d₁ ≤ F d₂) :
    ∃ d : ℕ, d ≤ M ∧ F d = d := by
  let S : Finset ℕ := (Finset.range (M + 1)).filter (fun d => d ≤ F d)
  have h0 : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, Nat.zero_le _⟩
  have hSne : S.Nonempty := ⟨0, h0⟩
  let d : ℕ := S.max' hSne
  have hd_mem : d ∈ S := Finset.max'_mem S hSne
  simp only [S, Finset.mem_filter, Finset.mem_range] at hd_mem
  have hd_le_M : d ≤ M := by omega
  have hFd_le_M : F d ≤ M := hbound d hd_le_M
  have hFd_mem : F d ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hmono d (F d) hd_mem.2 hFd_le_M⟩
  have hFd_le_d : F d ≤ d := Finset.le_max' S (F d) hFd_mem
  exact ⟨d, hd_le_M, by omega⟩

/-! ### Part 2: Theorem 1 (`L = 4` Knaster-Tarski Linear Split Theorem) -/

private def cntGe1 {n : ℕ} (r : Fin n → Fin 4) (p : ℕ) : ℕ :=
  (Finset.univ.filter (fun u : Fin n => u.val < p ∧ 1 ≤ (r u).val)).card

private def cntLe2 {n : ℕ} (r : Fin n → Fin 4) (p : ℕ) : ℕ :=
  (Finset.univ.filter (fun v : Fin n => p ≤ v.val ∧ (r v).val ≤ 2)).card

private theorem cntGe1_zero {n : ℕ} (r : Fin n → Fin 4) : cntGe1 r 0 = 0 := by
  simp [cntGe1]

private theorem cntLe2_top {n : ℕ} (r : Fin n → Fin 4) : cntLe2 r n = 0 := by
  rw [cntLe2, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
  have := v.isLt
  omega

private theorem cntGe1_mono {n : ℕ} (r : Fin n → Fin 4) {p₁ p₂ : ℕ} (h : p₁ ≤ p₂) :
    cntGe1 r p₁ ≤ cntGe1 r p₂ := by
  refine Finset.card_le_card (fun u hu => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact ⟨by omega, hu.2⟩

private theorem cntLe2_anti {n : ℕ} (r : Fin n → Fin 4) {p₁ p₂ : ℕ} (h : p₁ ≤ p₂) :
    cntLe2 r p₂ ≤ cntLe2 r p₁ := by
  refine Finset.card_le_card (fun v hv => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact ⟨by omega, hv.2⟩

private theorem cntGe1_succ_le {n : ℕ} (r : Fin n → Fin 4) (p : ℕ) :
    cntGe1 r (p + 1) ≤ cntGe1 r p + 1 := by
  by_cases hp : p < n
  · have hsub : Finset.univ.filter (fun u : Fin n => u.val < p + 1 ∧ 1 ≤ (r u).val) ⊆
        insert ⟨p, hp⟩ (Finset.univ.filter (fun u : Fin n => u.val < p ∧ 1 ≤ (r u).val)) := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hu ⊢
      by_cases heq : u.val = p
      · exact Or.inl (Fin.ext heq)
      · exact Or.inr ⟨by omega, hu.2⟩
    exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
  · have heq : cntGe1 r (p + 1) = cntGe1 r p := by
      unfold cntGe1
      congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := u.isLt
      omega
    omega

private theorem cntLe2_le_succ_add_one {n : ℕ} (r : Fin n → Fin 4) (p : ℕ) :
    cntLe2 r p ≤ cntLe2 r (p + 1) + 1 := by
  by_cases hp : p < n
  · have hsub : Finset.univ.filter (fun v : Fin n => p ≤ v.val ∧ (r v).val ≤ 2) ⊆
        insert ⟨p, hp⟩ (Finset.univ.filter (fun v : Fin n => p + 1 ≤ v.val ∧ (r v).val ≤ 2)) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hv ⊢
      by_cases heq : v.val = p
      · exact Or.inl (Fin.ext heq)
      · exact Or.inr ⟨by omega, hv.2⟩
    exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
  · have heq : cntLe2 r p = 0 := by
      rw [cntLe2, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have := v.isLt
      omega
    omega

private def cutLeft {n : ℕ} (r : Fin n → Fin 4) (d : ℕ) : ℕ :=
  if h : ((Finset.range (n + 1)).filter (fun p => d ≤ cntGe1 r p)).Nonempty then
    ((Finset.range (n + 1)).filter (fun p => d ≤ cntGe1 r p)).min' h
  else n

private def cutRight {n : ℕ} (r : Fin n → Fin 4) (b : ℕ) : ℕ :=
  if h : ((Finset.range (n + 1)).filter (fun p => b ≤ cntLe2 r p)).Nonempty then
    ((Finset.range (n + 1)).filter (fun p => b ≤ cntLe2 r p)).max' h
  else 0

private theorem cutLeft_le_n {n : ℕ} (r : Fin n → Fin 4) (d : ℕ) : cutLeft r d ≤ n := by
  unfold cutLeft
  split_ifs with h
  · have hm := Finset.min'_mem _ h
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    omega
  · exact le_rfl

private theorem cutRight_le_n {n : ℕ} (r : Fin n → Fin 4) (b : ℕ) : cutRight r b ≤ n := by
  unfold cutRight
  split_ifs with h
  · have hm := Finset.max'_mem _ h
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    omega
  · exact Nat.zero_le n

private theorem cutLeft_mono {n : ℕ} (r : Fin n → Fin 4) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    cutLeft r d₁ ≤ cutLeft r d₂ := by
  unfold cutLeft
  split_ifs with h1 h2 h2
  · have hm := Finset.min'_mem _ h2
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    refine Finset.min'_le _ _ ?_
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hm.1, le_trans hd hm.2⟩
  · have hm := Finset.min'_mem _ h1
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    omega
  · exfalso
    obtain ⟨p, hp⟩ := h2
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    exact h1 ⟨p, by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨hp.1, le_trans hd hp.2⟩⟩
  · exact le_rfl

private theorem cutRight_anti {n : ℕ} (r : Fin n → Fin 4) {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) :
    cutRight r b₂ ≤ cutRight r b₁ := by
  unfold cutRight
  split_ifs with h2 h1
  · have hm := Finset.max'_mem _ h2
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    refine Finset.le_max' _ _ ?_
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hm.1, le_trans hb hm.2⟩
  · exfalso
    obtain ⟨p, hp⟩ := h2
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    exact h1 ⟨p, by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨hp.1, le_trans hb hp.2⟩⟩
  · exact Nat.zero_le _
  · exact le_rfl

private theorem cntGe1_cutLeft_le {n : ℕ} (r : Fin n → Fin 4) (d : ℕ) :
    cntGe1 r (cutLeft r d) ≤ d := by
  unfold cutLeft
  split_ifs with h
  · generalize hp_eq : ((Finset.range (n + 1)).filter (fun p => d ≤ cntGe1 r p)).min' h = p
    have hp_mem : p ∈ (Finset.range (n + 1)).filter (fun p => d ≤ cntGe1 r p) := by
      rw [← hp_eq]
      exact Finset.min'_mem _ h
    simp only [Finset.mem_filter, Finset.mem_range] at hp_mem
    cases p with
    | zero => rw [cntGe1_zero]; exact Nat.zero_le d
    | succ q =>
      have hq_not : q ∉ (Finset.range (n + 1)).filter (fun p => d ≤ cntGe1 r p) := by
        intro hq
        have hle := Finset.min'_le _ q hq
        rw [hp_eq] at hle
        omega
      simp only [Finset.mem_filter, Finset.mem_range, not_and, not_le] at hq_not
      have hlt : cntGe1 r q < d := hq_not (by omega)
      have hstep := cntGe1_succ_le r q
      omega
  · by_contra hgt
    apply h
    refine ⟨n, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by omega⟩

private theorem cntLe2_cutRight_le {n : ℕ} (r : Fin n → Fin 4) (b : ℕ) :
    cntLe2 r (cutRight r b) ≤ b := by
  unfold cutRight
  split_ifs with h
  · set p := ((Finset.range (n + 1)).filter (fun p => b ≤ cntLe2 r p)).max' h
    have hp_mem : p ∈ (Finset.range (n + 1)).filter (fun p => b ≤ cntLe2 r p) :=
      Finset.max'_mem _ h
    simp only [Finset.mem_filter, Finset.mem_range] at hp_mem
    by_cases hpn : p = n
    · rw [hpn, cntLe2_top]
      exact Nat.zero_le b
    · have hq_not : p + 1 ∉ (Finset.range (n + 1)).filter (fun p => b ≤ cntLe2 r p) := by
        intro hq
        have hle := Finset.le_max' _ (p + 1) hq
        omega
      simp only [Finset.mem_filter, Finset.mem_range, not_and, not_le] at hq_not
      have hlt : cntLe2 r (p + 1) < b := hq_not (by omega)
      have hstep := cntLe2_le_succ_add_one r p
      omega
  · by_contra hgt
    apply h
    refine ⟨0, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by omega⟩

private theorem le_cntGe1_cutLeft_of_lt {n : ℕ} (r : Fin n → Fin 4) {d : ℕ}
    (hlt : cutLeft r d < n) : d ≤ cntGe1 r (cutLeft r d) := by
  unfold cutLeft at hlt ⊢
  split_ifs at hlt ⊢ with h
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
  · omega

private theorem le_cntLe2_cutRight_of_pos {n : ℕ} (r : Fin n → Fin 4) {b : ℕ}
    (hpos : 0 < cutRight r b) : b ≤ cntLe2 r (cutRight r b) := by
  unfold cutRight at hpos ⊢
  split_ifs at hpos ⊢ with h
  · exact (Finset.mem_filter.mp (Finset.max'_mem _ h)).2
  · omega

private theorem card_filter_lt_eq {n p : ℕ} (hp : p ≤ n) :
    (Finset.univ.filter (fun u : Fin n => u.val < p)).card = p := by
  conv_rhs => rw [← Finset.card_fin p]
  symm
  refine Finset.card_bij (fun i _ => (⟨i.val, by have := i.isLt; omega⟩ : Fin n)) ?_ ?_ ?_
  · intro i _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact i.isLt
  · intro i _ j _ h
    exact Fin.ext (congrArg (Fin.val (n := n)) h)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact ⟨⟨u.val, hu⟩, Finset.mem_univ _, Fin.ext rfl⟩

private theorem card_filter_ge_eq {n p : ℕ} (hp : p ≤ n) :
    (Finset.univ.filter (fun v : Fin n => p ≤ v.val)).card = n - p := by
  conv_rhs => rw [← Finset.card_fin (n - p)]
  symm
  refine Finset.card_bij (fun i _ => (⟨p + i.val, by have := i.isLt; omega⟩ : Fin n)) ?_ ?_ ?_
  · intro i _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro i _ j _ h
    have hv := congrArg Fin.val h
    simp only at hv
    exact Fin.ext (by omega)
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact ⟨⟨v.val - p, by have := v.isLt; omega⟩, Finset.mem_univ _, Fin.ext (by simp only; omega)⟩

private theorem card_filter_Ico_eq {n p₁ p₂ : ℕ} (h12 : p₁ ≤ p₂) (h2n : p₂ ≤ n) :
    (Finset.univ.filter (fun x : Fin n => p₁ ≤ x.val ∧ x.val < p₂)).card = p₂ - p₁ := by
  conv_rhs => rw [← Finset.card_fin (p₂ - p₁)]
  symm
  refine Finset.card_bij (fun i _ => (⟨p₁ + i.val, by have := i.isLt; omega⟩ : Fin n)) ?_ ?_ ?_
  · intro i _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := i.isLt
    omega
  · intro i _ j _ h
    have hv := congrArg Fin.val h
    simp only at hv
    exact Fin.ext (by omega)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact ⟨⟨x.val - p₁, by omega⟩, Finset.mem_univ _, Fin.ext (by simp only; omega)⟩

private theorem card_split_binary {α : Type*} [DecidableEq α]
    (S : Finset α) (p : α → Prop) [DecidablePred p] :
    S.card = (S.filter p).card + (S.filter (fun x => ¬ p x)).card := by
  have hdisj : Disjoint (S.filter p) (S.filter (fun x => ¬ p x)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  tauto

/-- **Theorem 1 (`L = 4` Knaster-Tarski Linear Split Theorem)**:
For every `M ≥ 1`, `n ≥ 4 * M + 1`, and `r : Fin n → Fin 4`,
`singleCutRed r` has a separated linear split of total size `M`. -/
theorem singleCut_split_four {M n : ℕ} (hM : 1 ≤ M) (hn : 4 * M + 1 ≤ n)
    (r : Fin n → Fin 4) :
    HasSplitLinearNM (singleCutRed r) M := by
  by_contra hno
  -- Step 1: Boundary fiber caps |V₀|, |V₃| ≤ 2 * M - 1
  have hV0 : (Finset.univ.filter (fun u : Fin n => r u = 0)).card ≤ 2 * M - 1 := by
    by_contra hgt
    have hlin : HasLinearNM (singleCutRed r)
        (Finset.univ.filter (fun u : Fin n => u.val < n)) M := by
      refine hasLinearNM_singleCut_fiber 0 ?_
      have heq : (Finset.univ.filter (fun u : Fin n => u.val < n)).filter (fun u => r u = 0) =
          Finset.univ.filter (fun u : Fin n => r u = 0) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, u.isLt]
      rw [heq]
      omega
    exact hno ⟨M, 0, n, by omega, hlin, hasLinearNM_zero _ _⟩
  have hV3 : (Finset.univ.filter (fun v : Fin n => r v = 3)).card ≤ 2 * M - 1 := by
    by_contra hgt
    have hlin : HasLinearNM (singleCutRed r)
        (Finset.univ.filter (fun v : Fin n => 0 ≤ v.val)) M := by
      refine hasLinearNM_singleCut_fiber 3 ?_
      have heq : (Finset.univ.filter (fun v : Fin n => 0 ≤ v.val)).filter (fun v => r v = 3) =
          Finset.univ.filter (fun v : Fin n => r v = 3) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le]
      rw [heq]
      omega
    exact hno ⟨0, M, 0, by omega, hasLinearNM_zero _ _, hlin⟩
  -- Step 3: Monotone coupling a(d), c(b), F(d) = M - c(M - a(d))
  let aFn (d : ℕ) : ℕ :=
    (Finset.univ.filter (fun u : Fin n => u.val < cutLeft r d ∧ r u = 0)).card / 2
  let cFn (b : ℕ) : ℕ :=
    (Finset.univ.filter (fun v : Fin n => cutRight r b ≤ v.val ∧ r v = 3)).card / 2
  have ha_le (d : ℕ) : aFn d ≤ M - 1 := by
    have hsub : Finset.univ.filter (fun u : Fin n => u.val < cutLeft r d ∧ r u = 0) ⊆
        Finset.univ.filter (fun u : Fin n => r u = 0) := by
      intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu.2
    have hc := le_trans (Finset.card_le_card hsub) hV0
    dsimp only [aFn]
    omega
  have hc_le (b : ℕ) : cFn b ≤ M - 1 := by
    have hsub : Finset.univ.filter (fun v : Fin n => cutRight r b ≤ v.val ∧ r v = 3) ⊆
        Finset.univ.filter (fun v : Fin n => r v = 3) := by
      intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hv.2
    have hc := le_trans (Finset.card_le_card hsub) hV3
    dsimp only [cFn]
    omega
  have ha_mono : ∀ d₁ d₂, d₁ ≤ d₂ → aFn d₁ ≤ aFn d₂ := by
    intro d₁ d₂ hd
    have hp := cutLeft_mono r hd
    have hsub : Finset.univ.filter (fun u : Fin n => u.val < cutLeft r d₁ ∧ r u = 0) ⊆
        Finset.univ.filter (fun u : Fin n => u.val < cutLeft r d₂ ∧ r u = 0) := by
      intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨by omega, hu.2⟩
    exact Nat.div_le_div_right (Finset.card_le_card hsub)
  have hc_mono : ∀ b₁ b₂, b₁ ≤ b₂ → cFn b₁ ≤ cFn b₂ := by
    intro b₁ b₂ hb
    have hp := cutRight_anti r hb
    have hsub : Finset.univ.filter (fun v : Fin n => cutRight r b₁ ≤ v.val ∧ r v = 3) ⊆
        Finset.univ.filter (fun v : Fin n => cutRight r b₂ ≤ v.val ∧ r v = 3) := by
      intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact ⟨by omega, hv.2⟩
    exact Nat.div_le_div_right (Finset.card_le_card hsub)
  let F (d : ℕ) : ℕ := M - cFn (M - aFn d)
  have hF_bound : ∀ d ≤ M, F d ≤ M := fun d _ => Nat.sub_le M _
  have hF_mono : ∀ d₁ d₂, d₁ ≤ d₂ → d₂ ≤ M → F d₁ ≤ F d₂ := by
    intro d₁ d₂ hd _
    have h1 := ha_mono d₁ d₂ hd
    have h2 : M - aFn d₂ ≤ M - aFn d₁ := Nat.sub_le_sub_left h1 M
    have h3 := hc_mono _ _ h2
    exact Nat.sub_le_sub_left h3 M
  obtain ⟨dStar, hdStar_le, hfix⟩ := knaster_tarski_nat M F hF_bound hF_mono
  let aStar := aFn dStar
  let bStar := M - aStar
  let cStar := cFn bStar
  have haStar_le : aStar ≤ M - 1 := ha_le dStar
  have hcStar_le : cStar ≤ M - 1 := hc_le bStar
  have habStar : aStar + bStar = M := by omega
  have hcdStar : cStar + dStar = M := by
    have : M - cStar = dStar := hfix
    omega
  let p₁ := cutLeft r dStar
  let p₂ := cutRight r bStar
  have hp₁_le : p₁ ≤ n := cutLeft_le_n r dStar
  have hp₂_le : p₂ ≤ n := cutRight_le_n r bStar
  -- Step 4: Prefix and suffix cardinality bounds
  have hp₁_bound : p₁ ≤ 2 * aStar + 1 + dStar := by
    have hcard := card_filter_lt_eq (n := n) hp₁_le
    have hsplit := card_split_binary
      (Finset.univ.filter (fun u : Fin n => u.val < p₁)) (fun u => r u = 0)
    have h0_eq : (Finset.univ.filter (fun u : Fin n => u.val < p₁)).filter (fun u => r u = 0) =
        Finset.univ.filter (fun u : Fin n => u.val < p₁ ∧ r u = 0) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h1_eq : (Finset.univ.filter (fun u : Fin n => u.val < p₁)).filter (fun u => ¬ r u = 0) =
        Finset.univ.filter (fun u : Fin n => u.val < p₁ ∧ 1 ≤ (r u).val) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hu, hne⟩
        refine ⟨hu, ?_⟩
        have : (r u).val ≠ 0 := fun h => hne (Fin.ext h)
        omega
      · rintro ⟨hu, hge⟩
        refine ⟨hu, fun heq => by have := congrArg Fin.val heq; change (r u).val = 0 at this; omega⟩
    have hge1_le : cntGe1 r p₁ ≤ dStar := cntGe1_cutLeft_le r dStar
    rw [hcard, h0_eq, h1_eq] at hsplit
    change (Finset.univ.filter (fun u : Fin n => u.val < p₁ ∧ 1 ≤ (r u).val)).card ≤ dStar at hge1_le
    have ha_def : aStar = (Finset.univ.filter (fun u : Fin n => u.val < p₁ ∧ r u = 0)).card / 2 := rfl
    omega
  have hp₂_bound : n - p₂ ≤ 2 * cStar + 1 + bStar := by
    have hcard := card_filter_ge_eq (n := n) hp₂_le
    have hsplit := card_split_binary
      (Finset.univ.filter (fun v : Fin n => p₂ ≤ v.val)) (fun v => r v = 3)
    have h3_eq : (Finset.univ.filter (fun v : Fin n => p₂ ≤ v.val)).filter (fun v => r v = 3) =
        Finset.univ.filter (fun v : Fin n => p₂ ≤ v.val ∧ r v = 3) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h2_eq : (Finset.univ.filter (fun v : Fin n => p₂ ≤ v.val)).filter (fun v => ¬ r v = 3) =
        Finset.univ.filter (fun v : Fin n => p₂ ≤ v.val ∧ (r v).val ≤ 2) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hlt4 := (r v).isLt
      constructor
      · rintro ⟨hv, hne⟩
        refine ⟨hv, ?_⟩
        have : (r v).val ≠ 3 := fun h => hne (Fin.ext h)
        omega
      · rintro ⟨hv, hle⟩
        refine ⟨hv, fun heq => by have := congrArg Fin.val heq; change (r v).val = 3 at this; omega⟩
    have hle2_le : cntLe2 r p₂ ≤ bStar := cntLe2_cutRight_le r bStar
    rw [hcard, h3_eq, h2_eq] at hsplit
    change (Finset.univ.filter (fun v : Fin n => p₂ ≤ v.val ∧ (r v).val ≤ 2)).card ≤ bStar at hle2_le
    have hc_def : cStar = (Finset.univ.filter (fun v : Fin n => p₂ ≤ v.val ∧ r v = 3)).card / 2 := rfl
    omega
  -- Step 5: Two-case conclusion
  by_cases hcross : p₂ ≤ p₁
  · omega
  · have hp₁_lt_p₂ : p₁ < p₂ := by omega
    have hge1_ge : dStar ≤ cntGe1 r p₁ := le_cntGe1_cutLeft_of_lt r (by omega)
    have hle2_ge : bStar ≤ cntLe2 r p₂ := le_cntLe2_cutRight_of_pos r (by omega)
    let Mid := Finset.univ.filter (fun x : Fin n => p₁ ≤ x.val ∧ x.val < p₂)
    have hMid_card : Mid.card = p₂ - p₁ := card_filter_Ico_eq (le_of_lt hp₁_lt_p₂) hp₂_le
    have hMid_split := card_split_binary Mid (fun x => 2 ≤ (r x).val)
    have hMid_hi_le : (Mid.filter (fun x => 2 ≤ (r x).val)).card ≤ bStar - 1 := by
      by_contra hgt
      have hLeft : HasLinearNM (singleCutRed r)
          (Finset.univ.filter (fun u : Fin n => u.val < p₁)) aStar := by
        refine hasLinearNM_singleCut_fiber 0 ?_
        have heq : (Finset.univ.filter (fun u : Fin n => u.val < p₁)).filter (fun u => r u = 0) =
            Finset.univ.filter (fun u : Fin n => u.val < p₁ ∧ r u = 0) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [heq]
        have ha_def : aStar = (Finset.univ.filter (fun u : Fin n => u.val < p₁ ∧ r u = 0)).card / 2 := rfl
        omega
      have hRight : HasLinearNM (singleCutRed r)
          (Finset.univ.filter (fun v : Fin n => p₁ ≤ v.val)) bStar := by
        have heq_I : Finset.univ.filter (fun v : Fin n => p₁ ≤ v.val) =
            Finset.univ.filter (fun v : Fin n => p₁ ≤ v.val ∧ v.val < n) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, v.isLt, and_true]
        rw [heq_I]
        refine hasLinearNM_singleCut_bipartite' (lo := p₁) (s := p₂) (hi := n)
          (2 : Fin 4) (le_of_lt hp₁_lt_p₂) hp₂_le ?_ ?_
        · have heqU : Finset.univ.filter (fun u : Fin n => p₁ ≤ u.val ∧ u.val < p₂ ∧ (2 : Fin 4) ≤ r u) =
              Mid.filter (fun x => 2 ≤ (r x).val) := by
            ext u; simp only [Mid, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; tauto
          rw [heqU]; omega
        · have heqV : Finset.univ.filter (fun v : Fin n => p₂ ≤ v.val ∧ v.val < n ∧ r v ≤ (2 : Fin 4)) =
              Finset.univ.filter (fun v : Fin n => p₂ ≤ v.val ∧ (r v).val ≤ 2) := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, v.isLt, true_and]; rfl
          rw [heqV]; exact hle2_ge
      exact hno ⟨aStar, bStar, p₁, habStar, hLeft, hRight⟩
    have hMid_lo_le : (Mid.filter (fun x => ¬ 2 ≤ (r x).val)).card ≤ dStar - 1 := by
      by_contra hgt
      have hLeft : HasLinearNM (singleCutRed r)
          (Finset.univ.filter (fun u : Fin n => u.val < p₂)) dStar := by
        have heq_I : Finset.univ.filter (fun u : Fin n => u.val < p₂) =
            Finset.univ.filter (fun u : Fin n => 0 ≤ u.val ∧ u.val < p₂) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le]
        rw [heq_I]
        refine hasLinearNM_singleCut_bipartite' (lo := 0) (s := p₁) (hi := p₂)
          (1 : Fin 4) (Nat.zero_le p₁) (le_of_lt hp₁_lt_p₂) ?_ ?_
        · have heqU : Finset.univ.filter (fun u : Fin n => 0 ≤ u.val ∧ u.val < p₁ ∧ (1 : Fin 4) ≤ r u) =
              Finset.univ.filter (fun u : Fin n => u.val < p₁ ∧ 1 ≤ (r u).val) := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le]; rfl
          rw [heqU]; exact hge1_ge
        · have heqV : Finset.univ.filter (fun v : Fin n => p₁ ≤ v.val ∧ v.val < p₂ ∧ r v ≤ (1 : Fin 4)) =
              Mid.filter (fun x => ¬ 2 ≤ (r x).val) := by
            ext v; simp only [Mid, Finset.mem_filter, Finset.mem_univ, true_and]
            change (p₁ ≤ v.val ∧ v.val < p₂ ∧ (r v).val ≤ 1) ↔
              ((p₁ ≤ v.val ∧ v.val < p₂) ∧ ¬ 2 ≤ (r v).val)
            omega
          rw [heqV]; omega
      have hRight : HasLinearNM (singleCutRed r)
          (Finset.univ.filter (fun v : Fin n => p₂ ≤ v.val)) cStar := by
        refine hasLinearNM_singleCut_fiber 3 ?_
        have heq : (Finset.univ.filter (fun v : Fin n => p₂ ≤ v.val)).filter (fun v => r v = 3) =
            Finset.univ.filter (fun v : Fin n => p₂ ≤ v.val ∧ r v = 3) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [heq]
        have hc_def : cStar = (Finset.univ.filter (fun v : Fin n => p₂ ≤ v.val ∧ r v = 3)).card / 2 := rfl
        omega
      exact hno ⟨dStar, cStar, p₂, by omega, hLeft, hRight⟩
    omega

/-! ### Part 3: Theorem 2 (`L ≥ 4` Universal Single-Cut Theorem via Cyclic 4-Windows) -/

/-- **Theorem 2 (`L ≥ 4` Universal Single-Cut Linear Split Theorem)**:
For every `M ≥ 1`, `L ≥ 4`, `N ≥ M * L + 1`, and `r : Fin N → Fin L`,
`singleCutRed r` has a separated linear split of total size `M`. -/
theorem singleCut_split_of_ge_four {M L N : ℕ} (hM : 1 ≤ M) (hL : 4 ≤ L)
    (hN : M * L + 1 ≤ N) (r : Fin N → Fin L) :
    HasSplitLinearNM (singleCutRed r) M := by
  have hLpos : 0 < L := by omega
  let : NeZero L := ⟨by omega⟩
  let cnt (q : Fin L) : ℕ := (Finset.univ.filter (fun v : Fin N => r v = q)).card
  have hsum_cnt : ∑ q : Fin L, cnt q = N := by
    have hfib : (Finset.univ : Finset (Fin N)).card = ∑ q : Fin L, cnt q :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    simpa using hfib.symm
  let shift4 (i : Fin L) (j : Fin 4) : Fin L := i + Fin.ofNat L j.val
  have hshift_inj (i : Fin L) : Function.Injective (shift4 i) := by
    intro j₁ j₂ heq
    have hsub : Fin.ofNat L j₁.val = Fin.ofNat L j₂.val := add_left_cancel heq
    have hv := congrArg Fin.val hsub
    change j₁.val % L = j₂.val % L at hv
    rw [Nat.mod_eq_of_lt (by have := j₁.isLt; omega),
      Nat.mod_eq_of_lt (by have := j₂.isLt; omega)] at hv
    exact Fin.ext hv
  let W (i : Fin L) : Finset (Fin L) := Finset.univ.image (shift4 i)
  have hW_card (i : Fin L) : (W i).card = 4 := by
    rw [Finset.card_image_of_injective _ (hshift_inj i), Finset.card_fin]
  have hW_sum (i : Fin L) : ∑ q ∈ W i, cnt q = ∑ j : Fin 4, cnt (shift4 i j) :=
    Finset.sum_image (fun j₁ _ j₂ _ h => hshift_inj i h)
  have hdouble : ∑ i : Fin L, ∑ q ∈ W i, cnt q = 4 * N := by
    calc
      ∑ i : Fin L, ∑ q ∈ W i, cnt q
          = ∑ i : Fin L, ∑ j : Fin 4, cnt (shift4 i j) :=
            Finset.sum_congr rfl (fun i _ => hW_sum i)
      _ = ∑ j : Fin 4, ∑ i : Fin L, cnt (i + Fin.ofNat L j.val) := Finset.sum_comm
      _ = ∑ _j : Fin 4, ∑ q : Fin L, cnt q := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            exact Equiv.sum_comp (Equiv.addRight (Fin.ofNat L j.val)) cnt
      _ = 4 * N := by simp [hsum_cnt]
  have hex_i : ∃ i₀ : Fin L, 4 * M + 1 ≤ ∑ q ∈ W i₀, cnt q := by
    by_contra hnone
    have hle : ∑ i : Fin L, ∑ q ∈ W i, cnt q ≤ L * (4 * M) := by
      calc
        ∑ i : Fin L, ∑ q ∈ W i, cnt q
            ≤ ∑ _i : Fin L, 4 * M := by
              refine Finset.sum_le_sum (fun i _ => ?_)
              by_contra hgt
              exact hnone ⟨i, by omega⟩
        _ = L * (4 * M) := by simp
    have hmul : 4 * (M * L) = L * (4 * M) := by ring
    omega
  obtain ⟨i₀, hi₀⟩ := hex_i
  let U : Finset (Fin N) := Finset.univ.filter (fun v => r v ∈ W i₀)
  have hU_card : U.card = ∑ q ∈ W i₀, cnt q := by
    have hfib : U.card = ∑ q ∈ W i₀, (U.filter (fun v => r v = q)).card :=
      Finset.card_eq_sum_card_fiberwise (fun v hv => (Finset.mem_filter.mp hv).2)
    rw [hfib]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    congr 1
    ext v
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hq, h⟩⟩
  have hU_ge : 4 * M + 1 ≤ U.card := by omega
  let eV : Fin U.card ↪o Fin N := U.orderEmbOfFin rfl
  let eQ : Fin 4 ↪o Fin L := (W i₀).orderEmbOfFin (hW_card i₀)
  have hex_q (x : Fin U.card) : ∃ q : Fin 4, eQ q = r (eV x) := by
    have hmem : r (eV x) ∈ W i₀ :=
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem U rfl x)).2
    have hrange : r (eV x) ∈ Set.range eQ := by
      rw [Finset.range_orderEmbOfFin]
      exact hmem
    exact hrange
  let r' : Fin U.card → Fin 4 := fun x => Classical.choose (hex_q x)
  have hr'_spec (x : Fin U.card) : eQ (r' x) = r (eV x) :=
    Classical.choose_spec (hex_q x)
  have hmono : ∀ x y : Fin U.card, r' y ≤ r' x → r (eV y) ≤ r (eV x) := by
    intro x y hle
    rw [← hr'_spec x, ← hr'_spec y]
    exact eQ.monotone hle
  have hsplit' := singleCut_split_four hM hU_ge r'
  exact hasSplitLinearNM_lift_orderEmb eV hmono hsplit'

theorem singleCut_hasRedNM_of_ge_four {M L N : ℕ} (hM : 1 ≤ M) (hL : 4 ≤ L)
    (hN : M * L + 1 ≤ N) (r : Fin N → Fin L) :
    HasRedNM (singleCutRed r) M :=
  (singleCut_split_of_ge_four hM hL hN r).hasRedNM hM

/-! ### Part 4: Corollaries closing ALL odd `k` for `ℓ ≥ 5` and ALL `k = 5, ℓ ≥ 3` -/

theorem odd_rank_extraction_of_ge_five (m ℓ : ℕ) (hm : 1 ≤ m) (hℓ : 5 ≤ ℓ)
    (r : Fin ((2 * m - 1) * (ℓ - 1) + 1) →
      Fin ((2 * m - 1) * (ℓ - 1) + 1) → Fin (ℓ - 1)) :
    HasRedNM (forcedRed r) (2 * m - 1) := by
  have h1 := singleCut_hasRedNM_of_ge_four (M := 2 * m - 1) (L := ℓ - 1)
    (N := (2 * m - 1) * (ℓ - 1) + 1) (by omega) (by omega) le_rfl (r 0)
  exact h1.mono (singleCutRed_le_forcedRed_zero r)

theorem upper_bound_odd_ge_five (m ℓ : ℕ) (hm : 1 ≤ m) (hℓ : 5 ≤ ℓ) :
    UpperBound (2 * m - 1) ℓ := by
  rw [upperBound_iff_rank_extraction (2 * m - 1) ℓ (by omega)]
  have hb : ramseyBound (2 * m - 1) ℓ = (2 * m - 1) * (ℓ - 1) + 1 :=
    ramseyBound_odd m ℓ hm
  rw [hb]
  exact odd_rank_extraction_of_ge_five m ℓ hm hℓ

theorem upper_bound_five (ℓ : ℕ) (hℓ : 3 ≤ ℓ) : UpperBound 5 ℓ := by
  by_cases h3 : ℓ = 3
  · subst h3
    exact upper_bound_l_three 5 (by decide)
  · by_cases h4 : ℓ = 4
    · subst h4
      exact upper_bound_five_four
    · exact upper_bound_odd_ge_five 3 ℓ (by decide) (by omega)

theorem exact_ramsey_k_five (ℓ : ℕ) (hℓ : 3 ≤ ℓ) :
    IsExactRamseyNumber 5 ℓ (5 * (ℓ - 1) + 1) := by
  have hb : ramseyBound 5 ℓ = 5 * (ℓ - 1) + 1 := by simp [ramseyBound]
  rw [← hb]
  exact isExactRamseyNumber_of_upperBound (by decide) hℓ (upper_bound_five ℓ hℓ)

end CyclicRamsey
