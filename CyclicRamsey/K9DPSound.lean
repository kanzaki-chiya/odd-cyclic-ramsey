module

public import CyclicRamsey.K9DPSpec

@[expose] public section

namespace CyclicRamsey

/-!
### Semantic assignment for the actual M=9 exact-DP CNF

This module owns the graph-to-CNF bridge. The CNF, 1-based variable IDs, and ordered
clause generator are imported from `K9DPSpec`; this file deliberately does not define a
second formula. The intended model assigns each interval DP bit the proposition that
the corresponding `twoBlockP5Graph` interval really contains a `HasLinearNM`.
-/

/-- Pull a labeling back along one of the three oriented arc sequences. -/
def k9ArcState (st : Fin 28 → Fin 5) (arc : ℕ)
    (p : Fin (k9ArcLen arc)) : Fin 5 :=
  if h : k9ArcVertex arc p.val < 28 then st ⟨k9ArcVertex arc p.val, h⟩ else 0

/-- The actual oriented two-block P5 graph on one cyclic arc. -/
def k9ArcGraph (st : Fin 28 → Fin 5) (arc : ℕ) :
    SimpleGraph (Fin (k9ArcLen arc)) :=
  twoBlockP5Graph (k9ArcLen arc) (k9ArcSplit arc) (k9ArcState st arc)

private theorem k9ArcVertex_lt_28 {arc p : ℕ} (ha : arc < 3)
    (hp : p < k9ArcLen arc) : k9ArcVertex arc p < 28 := by
  have hall : ∀ a : Fin 3, ∀ i : Fin (k9ArcLen a.val),
      k9ArcVertex a.val i.val < 28 := by decide
  exact hall ⟨arc, ha⟩ ⟨p, hp⟩

private theorem k9ArcState_eq (st : Fin 28 → Fin 5) (arc : ℕ) (ha : arc < 3)
    (p : Fin (k9ArcLen arc)) :
    k9ArcState st arc p = st ⟨k9ArcVertex arc p.val, k9ArcVertex_lt_28 ha p.isLt⟩ := by
  simp [k9ArcState, k9ArcVertex_lt_28 ha p.isLt]

private theorem k9RedPair_same (x y : Fin 5) :
    k9RedPair x.val y.val true = p5SameRed x y := by
  revert x y
  decide

private theorem k9RedPair_next (x y : Fin 5) :
    k9RedPair x.val y.val false = p5NextRed x y := by
  revert x y
  decide

/-- Semantic meaning of an interval threshold bit: the selected nested matching exists
on the closed arc-local interval `[i,j]`. -/
def k9ArcDPProp (st : Fin 28 → Fin 5) (arc i j t : ℕ) : Prop :=
  if ha : arc < 3 then
    if hij : i < j ∧ j < k9ArcLen arc then
      HasLinearNM (k9ArcGraph st arc)
        (Finset.Icc ⟨i, by omega⟩ ⟨j, by omega⟩) t
    else False
  else False

theorem hasLinearNM_threshold_add_left {m t : ℕ} {G : SimpleGraph (Fin m)}
    (i j : Fin m) (hij : i < j)
    (h : HasLinearNM G
      (Finset.Icc ⟨i.val + 1, by have := j.isLt; omega⟩ j) t) :
    HasLinearNM G (Finset.Icc i j) t := by
  apply HasLinearNM.mono_set ?_ h
  intro x hx
  have hx' := Finset.mem_Icc.mp hx
  apply Finset.mem_Icc.mpr
  constructor
  · apply Fin.le_iff_val_le_val.mpr
    have hlo : i.val + 1 ≤ x.val := by
      simpa using (Fin.le_iff_val_le_val.mp hx'.1)
    change i.val ≤ x.val
    omega
  · exact hx'.2

theorem hasLinearNM_threshold_add_right {m t : ℕ} {G : SimpleGraph (Fin m)}
    (i j : Fin m) (hij : i < j)
    (h : HasLinearNM G (Finset.Icc i ⟨j.val - 1, by omega⟩) t) :
    HasLinearNM G (Finset.Icc i j) t := by
  apply HasLinearNM.mono_set ?_ h
  intro x hx
  have hx' := Finset.mem_Icc.mp hx
  apply Finset.mem_Icc.mpr
  constructor
  · exact hx'.1
  · apply Fin.le_iff_val_le_val.mpr
    have hhi : x.val ≤ j.val - 1 := by
      simpa using (Fin.le_iff_val_le_val.mp hx'.2)
    change x.val ≤ j.val
    omega

theorem hasLinearNM_threshold_wrap {m t : ℕ} {G : SimpleGraph (Fin m)}
    (i j : Fin m) (hij : i < j) (hadj : G.Adj i j)
    (h : HasLinearNM G
      (Finset.Icc ⟨i.val + 1, by have := j.isLt; omega⟩
        ⟨j.val - 1, by omega⟩) t) :
    HasLinearNM G (Finset.Icc i j) (t + 1) := by
  let l : Fin m := i
  let r : Fin m := j
  let S : Finset (Fin m) := Finset.Icc
    (⟨i.val + 1, by have := j.isLt; omega⟩ : Fin m)
    (⟨j.val - 1, by omega⟩ : Fin m)
  have hwrap := hasLinearNM_wrap hij hadj
    (fun x hx => by
      have hx' := Finset.mem_Icc.mp hx
      apply Fin.lt_iff_val_lt_val.mpr
      have : i.val + 1 ≤ x.val := by
        simpa using (Fin.le_iff_val_le_val.mp hx'.1)
      omega)
    (fun x hx => by
      have hx' := Finset.mem_Icc.mp hx
      apply Fin.lt_iff_val_lt_val.mpr
      have : x.val ≤ j.val - 1 := by
        simpa using (Fin.le_iff_val_le_val.mp hx'.2)
      omega)
    h
  have hsub : insert l (insert r S) ⊆ Finset.Icc i j := by
    intro x hx
    simp only [Finset.mem_insert] at hx
    rcases hx with hxi | hx
    · subst x
      exact Finset.mem_Icc.mpr ⟨le_rfl, le_of_lt hij⟩
    rcases hx with hxj | hx
    · subst x
      exact Finset.mem_Icc.mpr ⟨le_of_lt hij, le_rfl⟩
    · have hx' := Finset.mem_Icc.mp hx
      apply Finset.mem_Icc.mpr
      constructor
      · apply Fin.le_iff_val_le_val.mpr
        have : i.val + 1 ≤ x.val := by
          simpa using (Fin.le_iff_val_le_val.mp hx'.1)
        omega
      · apply Fin.le_iff_val_le_val.mpr
        have : x.val ≤ j.val - 1 := by
          simpa using (Fin.le_iff_val_le_val.mp hx'.2)
        omega
  exact hwrap.mono_set hsub

theorem hasLinearNM_edge_interval {m : ℕ} {G : SimpleGraph (Fin m)}
    (i j : Fin m) (hij : i < j) (hadj : G.Adj i j) :
    HasLinearNM G (Finset.Icc i j) 1 := by
  let f : Fin 2 → Fin m := fun x => if x.val = 0 then i else j
  refine ⟨f, ?_, ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f]
  · intro x
    fin_cases x <;> simp [f, Finset.mem_Icc, hij.le]
  · intro x
    fin_cases x
    simpa [nmLeft, nmRight, f] using hadj

theorem k9ArcDPProp_mono_left (st : Fin 28 → Fin 5) (arc i j t : ℕ)
    (ha : arc < 3) (hij : i < j) (hj : j < k9ArcLen arc)
    (hchild : k9ArcDPProp st arc (i + 1) j t) :
    k9ArcDPProp st arc i j t := by
  have hp : i < j ∧ j < k9ArcLen arc := ⟨hij, hj⟩
  have hci : i + 1 < j := by
    by_contra hc
    have hf : k9ArcDPProp st arc (i + 1) j t = False := by
      simp [k9ArcDPProp, ha, hc, hj]
    rw [hf] at hchild
    exact hchild
  have hpc : i + 1 < j ∧ j < k9ArcLen arc := ⟨hci, hj⟩
  unfold k9ArcDPProp at hchild ⊢
  rw [dif_pos ha, dif_pos hpc] at hchild
  rw [dif_pos ha, dif_pos hp]
  exact hasLinearNM_threshold_add_left
    ⟨i, by omega⟩ ⟨j, by omega⟩ hij hchild

theorem k9ArcDPProp_mono_right (st : Fin 28 → Fin 5) (arc i j t : ℕ)
    (ha : arc < 3) (hij : i < j) (hj : j < k9ArcLen arc)
    (hchild : k9ArcDPProp st arc i (j - 1) t) :
    k9ArcDPProp st arc i j t := by
  have hp : i < j ∧ j < k9ArcLen arc := ⟨hij, hj⟩
  have hj' : j - 1 < k9ArcLen arc := by omega
  have hci : i < j - 1 := by
    by_contra hc
    have hf : k9ArcDPProp st arc i (j - 1) t = False := by
      simp [k9ArcDPProp, ha, hc, hj']
    rw [hf] at hchild
    exact hchild
  have hpc : i < j - 1 ∧ j - 1 < k9ArcLen arc := ⟨hci, hj'⟩
  unfold k9ArcDPProp at hchild ⊢
  rw [dif_pos ha, dif_pos hpc] at hchild
  rw [dif_pos ha, dif_pos hp]
  exact hasLinearNM_threshold_add_right
    ⟨i, by omega⟩ ⟨j, by omega⟩ hij hchild

theorem k9ArcDPProp_step_one (st : Fin 28 → Fin 5) (arc i j : ℕ)
    (ha : arc < 3) (hij : i < j) (hj : j < k9ArcLen arc)
    (hedge : (k9ArcGraph st arc).Adj ⟨i, by omega⟩ ⟨j, by omega⟩) :
    k9ArcDPProp st arc i j 1 := by
  have hp : i < j ∧ j < k9ArcLen arc := ⟨hij, hj⟩
  unfold k9ArcDPProp
  rw [dif_pos ha, dif_pos hp]
  exact hasLinearNM_edge_interval ⟨i, by omega⟩ ⟨j, by omega⟩ hij hedge

theorem k9ArcDPProp_step_wrap (st : Fin 28 → Fin 5) (arc i j t : ℕ)
    (ha : arc < 3) (hij : i < j) (hj : j < k9ArcLen arc) (ht : 1 < t)
    (hedge : (k9ArcGraph st arc).Adj ⟨i, by omega⟩ ⟨j, by omega⟩)
    (hinner : k9ArcDPProp st arc (i + 1) (j - 1) (t - 1)) :
    k9ArcDPProp st arc i j t := by
  have hp : i < j ∧ j < k9ArcLen arc := ⟨hij, hj⟩
  have hj' : j - 1 < k9ArcLen arc := by omega
  have hci : i + 1 < j - 1 := by
    by_contra hc
    have hf : k9ArcDPProp st arc (i + 1) (j - 1) (t - 1) = False := by
      simp [k9ArcDPProp, ha, hc, hj']
    rw [hf] at hinner
    exact hinner
  have hpi : i + 1 < j - 1 ∧ j - 1 < k9ArcLen arc := ⟨hci, hj'⟩
  unfold k9ArcDPProp at hinner ⊢
  rw [dif_pos ha, dif_pos hpi] at hinner
  rw [dif_pos ha, dif_pos hp]
  have hw := hasLinearNM_threshold_wrap
    (⟨i, by omega⟩ : Fin (k9ArcLen arc)) ⟨j, by omega⟩ hij hedge hinner
  have htsub : t - 1 + 1 = t := by omega
  simpa [htsub] using hw

/-- The threshold-semantic DIMACS assignment for a fixed 28-vertex labeling. -/
noncomputable def k9ModelBit (st : Fin 28 → Fin 5) (id : ℕ) : Bool :=
  match k9KeyOfId id with
  | none => false
  | some (.st v s) =>
      if hv : v < 28 then decide ((st ⟨v, hv⟩).val = s) else false
  | some (.red u v same) =>
      if hu : u < 28 then
        if hv : v < 28 then
          k9RedPair (st ⟨u, hu⟩).val (st ⟨v, hv⟩).val same
        else false
      else false
  | some (.edp arc i j t) =>
      @decide (k9ArcDPProp st arc i j t) (Classical.propDecidable _)
  | some .auxTrue => true
  | some .auxFalse => false
  | some (.auxFalseArc _) => false

/-- The complete Boolean assignment built from a state labeling. -/
noncomputable def k9Model (st : Fin 28 → Fin 5) : ℕ → Bool := k9ModelBit st

theorem k9KeyOfId_state (v s : ℕ) (hv : v < 28) (hs : s < 5) :
    k9KeyOfId (k9StateVarId v s) = some (.st v s) := by
  have hid0 : k9StateVarId v s ≠ 0 := by dsimp [k9StateVarId]; omega
  have hid140 : k9StateVarId v s ≤ 140 := by dsimp [k9StateVarId]; omega
  have houter : ¬(k9StateVarId v s == 0 || k9StateVarId v s > 2278) := by
    simp [hid0]
    omega
  rw [k9KeyOfId, if_neg houter, if_pos (show k9StateVarId v s ≤ 140 from hid140)]
  congr 1
  all_goals
    simp [k9StateVarId]
    omega

theorem k9DpKeyAtPos_of_key_pos {m i j t pos : ℕ}
    (h : k9DpKeyPos m i j t = some pos) :
    k9DpKeyAtPos m pos = some (i, j, t) := by
  change (k9DpKeys m).findIdx? (fun k => k == (i, j, t)) = some pos at h
  rcases (List.findIdx?_eq_some_iff_getElem.mp h) with ⟨hlt, heq, _⟩
  have hget : (k9DpKeys m)[pos] = (i, j, t) := LawfulBEq.eq_of_beq heq
  unfold k9DpKeyAtPos
  simp [hlt, hget]

/-- One key per unordered vertex pair, in the actual arc-local orientation.
Only the C/A pairs are oriented across the global zero cut. -/
private def k9CanonicalRedKey (u v : ℕ) : ℕ × ℕ × Bool :=
  if u < 9 ∧ 18 ≤ v then (v, u, false)
  else (u, v, decide ((u < 9 ∧ v < 9) ∨ (9 ≤ u ∧ v < 18) ∨ 18 ≤ u))

private def k9RedUniverse : List (ℕ × ℕ × Bool) :=
  (List.range 28).flatMap fun u =>
    ((List.range 28).filter fun v => decide (u < v)).map (k9CanonicalRedKey u)

set_option maxRecDepth 10000 in
private theorem k9RedUniverse_length : k9RedUniverse.length = 378 := by decide

private theorem k9RedScan_mem_universe {arc i j : ℕ} (ha : arc < 3)
    (hi : i < k9ArcLen arc) (hij : i < j) (hj : j < k9ArcLen arc) :
    (k9ArcVertex arc i, k9ArcVertex arc j, k9SameBlock (k9ArcSplit arc) i j) ∈
      k9RedUniverse := by
  have htable : ∀ arc : Fin 3, ∀ i j : Fin (k9ArcLen arc.val), i < j →
      let u := k9ArcVertex arc.val i.val
      let v := k9ArcVertex arc.val j.val
      u ≠ v ∧ (u, v, k9SameBlock (k9ArcSplit arc.val) i.val j.val) =
        k9CanonicalRedKey (min u v) (max u v) := by decide
  obtain ⟨hne, heq⟩ := htable ⟨arc, ha⟩ ⟨i, hi⟩ ⟨j, hj⟩ hij
  change k9ArcVertex arc i ≠ k9ArcVertex arc j at hne
  rw [heq]
  have hu := k9ArcVertex_lt_28 ha hi
  have hv := k9ArcVertex_lt_28 ha hj
  apply List.mem_flatMap.mpr
  refine ⟨min (k9ArcVertex arc i) (k9ArcVertex arc j), List.mem_range.mpr (by omega), ?_⟩
  apply List.mem_map.mpr
  refine ⟨max (k9ArcVertex arc i) (k9ArcVertex arc j), ?_, rfl⟩
  apply List.mem_filter.mpr
  exact ⟨List.mem_range.mpr (by omega), decide_eq_true (by omega)⟩

private theorem k9_fold_unique_bound {α : Type} [BEq α] [LawfulBEq α]
    (xs bounds : List α) (hsub : xs ⊆ bounds) :
    (xs.foldl (fun acc k => if acc.contains k then acc else acc ++ [k]) []).length ≤
      bounds.length := by
  have hacc : (xs.foldl (fun acc k => if acc.contains k then acc else acc ++ [k]) []).Nodup ∧
      xs.foldl (fun acc k => if acc.contains k then acc else acc ++ [k]) [] ⊆ bounds := by
    apply List.foldlRecOn (motive := fun acc : List α => acc.Nodup ∧ acc ⊆ bounds)
      xs (fun acc k => if acc.contains k then acc else acc ++ [k])
    · exact ⟨by simp, by simp⟩
    · intro acc hacc x hx
      by_cases hmem : acc.contains x
      · rw [if_pos hmem]
        exact hacc
      · rw [if_neg hmem]
        have hnot : x ∉ acc := by simpa only [List.contains_iff_mem] using hmem
        constructor
        · apply List.nodup_append.mpr
          refine ⟨hacc.1, by simp, ?_⟩
          intro a ha b hb
          have hbx : b = x := by simpa using hb
          subst b
          intro heq
          exact hnot (heq ▸ ha)
        · intro a ha
          rcases List.mem_append.mp ha with ha | ha
          · exact hacc.2 ha
          · have hax : a = x := by simpa using ha
            exact hax ▸ hsub hx
  exact hacc.1.length_le_of_subset hacc.2

/-- The lookup only needs this upper bound.  Its proof treats the dedup fold
abstractly; no kernel evaluation of the quadratic red-key dedup is performed. -/
theorem k9RedKeysAll_length_le : k9RedKeysAll.length ≤ 378 := by
  have hsub : (List.range 3).flatMap k9ArcRedKeysScan ⊆ k9RedUniverse := by
    intro key hkey
    obtain ⟨arc, ha, hkey⟩ := List.mem_flatMap.mp hkey
    unfold k9ArcRedKeysScan at hkey
    obtain ⟨i, hi, hkey⟩ := List.mem_flatMap.mp hkey
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hkey
    have hjmem : j ∈ List.range (k9ArcLen arc) := List.mem_of_mem_drop hj
    obtain ⟨off, hoff, heq⟩ := List.getElem_of_mem hj
    rw [List.getElem_drop (h := hoff)] at heq
    simp only [List.getElem_range] at heq
    exact k9RedScan_mem_universe (List.mem_range.mp ha) (List.mem_range.mp hi)
      (by omega) (List.mem_range.mp hjmem)
  have hbound := k9_fold_unique_bound ((List.range 3).flatMap k9ArcRedKeysScan)
    k9RedUniverse hsub
  rw [k9RedUniverse_length] at hbound
  exact hbound

set_option maxRecDepth 10000 in
theorem k9DpKeys_length_18 : (k9DpKeys 18).length = 525 := by decide

set_option maxRecDepth 10000 in
theorem k9DpKeys_length_19 : (k9DpKeys 19).length = 615 := by decide

theorem k9RedKeyAtPos_of_key_pos {u v : ℕ} {same : Bool} {pos : ℕ}
    (h : k9RedKeyPos u v same = some pos) :
    k9RedKeyAtPos pos = some (u, v, same) := by
  change k9RedKeysAll.findIdx? (fun k => k == (u, v, same)) = some pos at h
  rcases (List.findIdx?_eq_some_iff_getElem.mp h) with ⟨hlt, heq, _⟩
  have hget : k9RedKeysAll[pos] = (u, v, same) := LawfulBEq.eq_of_beq heq
  unfold k9RedKeyAtPos
  simp [hlt, hget]

private theorem k9KeyOfId_redPos (u v : ℕ) (same : Bool) (id pos : ℕ)
    (hid : (if pos < 153 then 143 + pos
      else if pos < 288 then 822 + pos - 153 else 1573 + pos - 288) = id)
    (hbound : pos < 378) (hred : k9RedKeyAtPos pos = some (u, v, same)) :
    k9KeyOfId id = some (.red u v same) := by
    by_cases hp0 : pos < 153
    · have hidpos : id = 143 + pos := by simpa [hp0] using hid.symm
      clear hid
      subst id
      have hidx : 143 + pos - 143 = pos := by omega
      have hnz : 143 + pos ≠ 0 := by omega
      have hnum : 143 + pos ≤ 2278 := by omega
      have hst : ¬(143 + pos ≤ 140) := by omega
      have h141 : 143 + pos ≠ 141 := by omega
      have h142 : 143 + pos ≠ 142 := by omega
      have hredhi : 143 + pos ≤ 295 := by omega
      simp [k9KeyOfId, hnz, hnum, hst, h141, h142, hredhi, hidx, hred]
    · by_cases hp1 : pos < 288
      · have hidpos : id = 822 + pos - 153 := by
          simpa [hp0, hp1] using hid.symm
        clear hid
        subst id
        have hidx : 822 + pos - 153 - 822 + 153 = pos := by omega
        have hnz : 822 + pos - 153 ≠ 0 := by omega
        have hnum : 822 + pos - 153 ≤ 2278 := by omega
        have hst : ¬(822 + pos - 153 ≤ 140) := by omega
        have h141 : 822 + pos - 153 ≠ 141 := by omega
        have h142 : 822 + pos - 153 ≠ 142 := by omega
        have hred0 : ¬(822 + pos - 153 ≤ 295) := by omega
        have h296 : 822 + pos - 153 ≠ 296 := by omega
        have hdp0 : ¬(822 + pos - 153 ≤ 821) := by omega
        have hredhi : 822 + pos - 153 ≤ 956 := by omega
        simp [k9KeyOfId, hnz, hnum, hst, h141, h142, hred0, h296, hdp0,
          hredhi, hidx, hred]
      · have hidpos : id = 1573 + pos - 288 := by
          simpa [hp0, hp1] using hid.symm
        clear hid
        subst id
        have hidx : 1573 + pos - 288 - 1573 + 288 = pos := by omega
        have hnz : 1573 + pos - 288 ≠ 0 := by omega
        have hnum : 1573 + pos - 288 ≤ 2278 := by omega
        have hst : ¬(1573 + pos - 288 ≤ 140) := by omega
        have h141 : 1573 + pos - 288 ≠ 141 := by omega
        have h142 : 1573 + pos - 288 ≠ 142 := by omega
        have hred0 : ¬(1573 + pos - 288 ≤ 295) := by omega
        have h296 : 1573 + pos - 288 ≠ 296 := by omega
        have hdp0 : ¬(1573 + pos - 288 ≤ 821) := by omega
        have hred1 : ¬(1573 + pos - 288 ≤ 956) := by omega
        have h957 : 1573 + pos - 288 ≠ 957 := by omega
        have hdp1 : ¬(1573 + pos - 288 ≤ 1572) := by omega
        have hredhi : 1573 + pos - 288 ≤ 1662 := by omega
        simp [k9KeyOfId, hnz, hnum, hst, h141, h142, hred0, h296, hdp0,
          hred1, h957, hdp1, hredhi, hidx, hred]

private theorem k9_option_map_witness {α β : Type} (o : Option α) (f : α → β)
    (b : β) (h : (match o with | none => none | some a => some (f a)) = some b) :
    ∃ a, o = some a ∧ f a = b := by
  cases ho : o with
  | none => rw [ho] at h; cases h
  | some a =>
    refine ⟨a, rfl, ?_⟩
    rw [ho] at h
    exact Option.some.inj h

private theorem k9_option_map_exists {α β : Type} (o : Option α) (f : α → β)
    {a : α} (h : o = some a) :
    ∃ b, (match o with | none => none | some x => some (f x)) = some b := by
  refine ⟨f a, ?_⟩
  rw [h]

theorem k9RedVarId_lookup (u v : ℕ) (same : Bool) (id : ℕ)
    (h : k9RedVarIdOfKey u v same = some id) :
    k9KeyOfId id = some (.red u v same) := by
  unfold k9RedVarIdOfKey at h
  generalize ho : k9RedKeyPos u v same = o at h
  cases o with
  | none => cases h
  | some pos =>
    have hfind : k9RedKeysAll.findIdx? (fun k => k == (u, v, same)) = some pos := ho
    rcases List.findIdx?_eq_some_iff_getElem.mp hfind with ⟨hlt, _, _⟩
    apply k9KeyOfId_redPos u v same id pos
    · exact Option.some.inj h
    · exact lt_of_lt_of_le hlt k9RedKeysAll_length_le
    · exact k9RedKeyAtPos_of_key_pos ho

theorem k9DpVarId_lookup (arc i j t id : ℕ) (ha : arc < 3)
    (h : k9DpVarIdOfKey arc i j t = some id) :
    k9KeyOfId id = some (.edp arc i j t) := by
  have harc : arc = 0 ∨ arc = 1 ∨ arc = 2 := by omega
  rcases harc with rfl | h1 | h2
  · unfold k9DpVarIdOfKey at h
    simp only [k9ArcLen, k9DpBase] at h
    cases hp : k9DpKeyPos 18 i j t with
    | none => simp [hp] at h
    | some pos =>
      simp only [hp] at h
      have hid : id = 297 + pos := by exact Option.some.inj h.symm
      have hposlt : pos < 525 := by
        have hf := List.findIdx?_eq_some_iff_getElem.mp (by simpa [k9DpKeyPos] using hp)
        simpa [k9DpKeys_length_18] using hf.1
      have hkey := k9DpKeyAtPos_of_key_pos hp
      rw [hid]
      have hnz : 297 + pos ≠ 0 := by omega
      have hnum : 297 + pos ≤ 2278 := by omega
      have hst : ¬(297 + pos ≤ 140) := by omega
      have h141 : 297 + pos ≠ 141 := by omega
      have h142 : 297 + pos ≠ 142 := by omega
      have hred : ¬(297 + pos ≤ 295) := by omega
      have h296 : 297 + pos ≠ 296 := by omega
      have hhi : 297 + pos ≤ 821 := by omega
      have hidx : 297 + pos - 297 = pos := by omega
      simp [k9KeyOfId, hnz, hnum, hst, h141, h142, hred, h296, hhi, hidx, hkey]
  · subst arc
    unfold k9DpVarIdOfKey at h
    simp only [k9ArcLen, k9DpBase] at h
    cases hp : k9DpKeyPos 19 i j t with
    | none => simp [hp] at h
    | some pos =>
      simp only [hp] at h
      have hid : id = 958 + pos := by exact Option.some.inj h.symm
      have hposlt : pos < 615 := by
        have hf := List.findIdx?_eq_some_iff_getElem.mp (by simpa [k9DpKeyPos] using hp)
        simpa [k9DpKeys_length_19] using hf.1
      have hkey := k9DpKeyAtPos_of_key_pos hp
      rw [hid]
      have hnz : 958 + pos ≠ 0 := by omega
      have hnum : 958 + pos ≤ 2278 := by omega
      have hst : ¬(958 + pos ≤ 140) := by omega
      have h141 : 958 + pos ≠ 141 := by omega
      have h142 : 958 + pos ≠ 142 := by omega
      have hred0 : ¬(958 + pos ≤ 295) := by omega
      have h296 : 958 + pos ≠ 296 := by omega
      have hdp0 : ¬(958 + pos ≤ 821) := by omega
      have hred1 : ¬(958 + pos ≤ 956) := by omega
      have h957 : 958 + pos ≠ 957 := by omega
      have hhi : 958 + pos ≤ 1572 := by omega
      have hidx : 958 + pos - 958 = pos := by omega
      simp [k9KeyOfId, hnz, hnum, hst, h141, h142, hred0, h296, hdp0,
        hred1, h957, hhi, hidx, hkey]
  · subst arc
    unfold k9DpVarIdOfKey at h
    simp only [k9ArcLen, k9DpBase] at h
    cases hp : k9DpKeyPos 19 i j t with
    | none => simp [hp] at h
    | some pos =>
      simp only [hp] at h
      have hid : id = 1664 + pos := by exact Option.some.inj h.symm
      have hposlt : pos < 615 := by
        have hf := List.findIdx?_eq_some_iff_getElem.mp (by simpa [k9DpKeyPos] using hp)
        simpa [k9DpKeys_length_19] using hf.1
      have hkey := k9DpKeyAtPos_of_key_pos hp
      rw [hid]
      have hnz : 1664 + pos ≠ 0 := by omega
      have hnum : 1664 + pos ≤ 2278 := by omega
      have hst : ¬(1664 + pos ≤ 140) := by omega
      have h141 : 1664 + pos ≠ 141 := by omega
      have h142 : 1664 + pos ≠ 142 := by omega
      have hred0 : ¬(1664 + pos ≤ 295) := by omega
      have h296 : 1664 + pos ≠ 296 := by omega
      have hdp0 : ¬(1664 + pos ≤ 821) := by omega
      have hred1 : ¬(1664 + pos ≤ 956) := by omega
      have h957 : 1664 + pos ≠ 957 := by omega
      have hdp1 : ¬(1664 + pos ≤ 1572) := by omega
      have hred2 : ¬(1664 + pos ≤ 1662) := by omega
      have h1663 : 1664 + pos ≠ 1663 := by omega
      have hidx : 1664 + pos - 1664 = pos := by omega
      simp [k9KeyOfId, hnz, hnum, hst, h141, h142, hred0, h296, hdp0,
        hred1, h957, hdp1, hred2, h1663, hidx, hkey]

theorem k9ModelBit_red (st : Fin 28 → Fin 5) (u v id : ℕ) (same : Bool)
    (hu : u < 28) (hv : v < 28)
    (h : k9RedVarIdOfKey u v same = some id) :
    k9ModelBit st id = k9RedPair (st ⟨u, hu⟩).val (st ⟨v, hv⟩).val same := by
  simp [k9ModelBit, k9RedVarId_lookup u v same id h, hu, hv]

theorem k9ModelBit_dp (st : Fin 28 → Fin 5) (arc i j t id : ℕ)
    (ha : arc < 3)
    (h : k9DpVarIdOfKey arc i j t = some id) :
    k9ModelBit st id = @decide (k9ArcDPProp st arc i j t) (Classical.propDecidable _) := by
  simp [k9ModelBit, k9DpVarId_lookup arc i j t id ha h]

theorem k9ArcGraph_adj_iff_redpair (st : Fin 28 → Fin 5) (arc i j : ℕ)
    (ha : arc < 3) (hi : i < j) (hj : j < k9ArcLen arc) :
    (k9ArcGraph st arc).Adj ⟨i, by omega⟩ ⟨j, by omega⟩ ↔
      k9RedPair (k9ArcState st arc ⟨i, by omega⟩).val
        (k9ArcState st arc ⟨j, by omega⟩).val (k9SameBlock (k9ArcSplit arc) i j) = true := by
  let u : Fin (k9ArcLen arc) := ⟨i, by omega⟩
  let v : Fin (k9ArcLen arc) := ⟨j, by omega⟩
  have huv : u < v := Fin.mk_lt_mk.mpr hi
  have hne : u ≠ v := ne_of_lt huv
  change (twoBlockP5Graph (k9ArcLen arc) (k9ArcSplit arc) (k9ArcState st arc)).Adj u v ↔ _
  unfold twoBlockP5Graph
  simp only [hne, huv, not_lt_of_ge (le_of_lt huv), true_and, false_and, or_false]
  rw [k9ArcState_eq st arc ha u, k9ArcState_eq st arc ha v]
  let sameProp := ((i < k9ArcSplit arc ∧ j < k9ArcSplit arc) ∨
    (k9ArcSplit arc ≤ i ∧ k9ArcSplit arc ≤ j))
  have hblock : (u.val < k9ArcSplit arc ∧ v.val < k9ArcSplit arc ∨
      k9ArcSplit arc ≤ u.val ∧ k9ArcSplit arc ≤ v.val) ↔ sameProp := by
    simp [sameProp, u, v]
  simp only [hblock]
  by_cases hs : sameProp
  · have hsame : k9SameBlock (k9ArcSplit arc) i j = true := by
      simp [k9SameBlock, sameProp, hs]
    simp [sameProp, hs, hsame, k9RedPair_same_eq]
    intro _
    exact hne
  · have hsame : k9SameBlock (k9ArcSplit arc) i j = false := by
      simp [k9SameBlock, sameProp, hs]
    simp [sameProp, hs, hsame, k9RedPair_next_eq]
    intro _
    exact hne

theorem k9LitInt_decode (l : K9Lit) (hl : 0 < l.1) :
    (k9LitInt l).natAbs = l.1 ∧ decide (0 < k9LitInt l) = l.2 := by
  rcases l with ⟨id, sign⟩
  cases sign <;> simp [k9LitInt] <;> omega

theorem k9CanonClause_mem {lits : List K9Lit} {l : K9Lit}
    (hl : l ∈ lits) (hpos : 0 < l.1) : l ∈ k9CanonClause lits := by
  unfold k9CanonClause
  apply List.mem_map.mpr
  refine ⟨k9LitInt l, ?_, ?_⟩
  · apply List.mem_mergeSort.mpr
    apply List.mem_dedup.mpr
    exact List.mem_map.mpr ⟨l, hl, rfl⟩
  · exact Prod.ext (k9LitInt_decode l hpos).1 (k9LitInt_decode l hpos).2

theorem k9SatClause_of_raw_lit {a : ℕ → Bool} {raw : List K9Lit} {l : K9Lit}
    (hl : l ∈ raw) (hpos : 0 < l.1) (hsat : K9SatLit a l) :
    K9SatClause a (k9CanonClause raw) := by
  exact ⟨l, k9CanonClause_mem hl hpos, hsat⟩

private def k9RedKeyInsert {α : Type} [BEq α] (acc : List α) (key : α) : List α :=
  if acc.contains key then acc else acc ++ [key]

private theorem k9_mem_foldl_redKeyInsert {α : Type} [BEq α] [LawfulBEq α]
    (xs : List α) (acc : List α) (x : α) (hx : x ∈ acc) :
    x ∈ xs.foldl k9RedKeyInsert acc := by
  induction xs generalizing acc with
  | nil => simpa
  | cons y ys ih =>
    change x ∈ List.foldl k9RedKeyInsert (k9RedKeyInsert acc y) ys
    by_cases hy : acc.contains y
    · have hstep : k9RedKeyInsert acc y = acc := by
        change (if acc.contains y then acc else acc ++ [y]) = acc
        rw [if_pos hy]
      rw [hstep]
      exact ih acc hx
    · have hacc : x ∈ acc ++ [y] := List.mem_append.mpr (Or.inl hx)
      have hstep : k9RedKeyInsert acc y = acc ++ [y] := by
        change (if acc.contains y then acc else acc ++ [y]) = acc ++ [y]
        rw [if_neg hy]
      rw [hstep]
      exact ih (acc ++ [y]) hacc

private theorem k9_mem_foldl_inserted {α : Type} [BEq α] [LawfulBEq α]
    (xs : List α) (acc : List α) (x : α) (hx : x ∈ xs) :
    x ∈ xs.foldl k9RedKeyInsert acc := by
  induction xs generalizing acc with
  | nil => simp at hx
  | cons y ys ih =>
    change x ∈ List.foldl k9RedKeyInsert (k9RedKeyInsert acc y) ys
    rcases List.mem_cons.mp hx with hxy | htail
    · subst x
      by_cases hy : acc.contains y
      · have hmem : y ∈ acc := List.contains_iff_mem.mp hy
        have hkeep := k9_mem_foldl_redKeyInsert ys acc y hmem
        have hstep : k9RedKeyInsert acc y = acc := by
          change (if acc.contains y then acc else acc ++ [y]) = acc
          rw [if_pos hy]
        rw [hstep]
        exact hkeep
      · have hmem : y ∈ acc ++ [y] := by
          exact List.mem_append.mpr (Or.inr (by simp))
        have hkeep := k9_mem_foldl_redKeyInsert ys (acc ++ [y]) y hmem
        have hstep : k9RedKeyInsert acc y = acc ++ [y] := by
          change (if acc.contains y then acc else acc ++ [y]) = acc ++ [y]
          rw [if_neg hy]
        rw [hstep]
        exact hkeep
    · by_cases hy : acc.contains y
      · have htail' := ih acc htail
        have hstep : k9RedKeyInsert acc y = acc := by
          change (if acc.contains y then acc else acc ++ [y]) = acc
          rw [if_pos hy]
        rw [hstep]
        exact htail'
      · have htail' := ih (acc ++ [y]) htail
        have hstep : k9RedKeyInsert acc y = acc ++ [y] := by
          change (if acc.contains y then acc else acc ++ [y]) = acc ++ [y]
          rw [if_neg hy]
        rw [hstep]
        exact htail'

private theorem k9_findIdx_some_of_any {α : Type} (xs : List α) (p : α → Bool)
    (h : xs.any p = true) : ∃ pos, xs.findIdx? p = some pos := by
  cases hf : xs.findIdx? p with
  | none =>
    have hsome := congrArg Option.isSome hf
    rw [List.findIdx?_isSome] at hsome
    simp [h] at hsome
  | some pos => exact ⟨pos, rfl⟩

private theorem mem_drop_range_iff (skip x bound : ℕ) :
    x ∈ (List.range bound).drop skip ↔ skip ≤ x ∧ x < bound := by
  constructor
  · intro hx
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hx
    have hidx' : idx < ((List.range bound).drop skip).length := by simpa using hidx
    have hidx'' : idx < bound - skip := by
      simpa [List.length_drop, List.length_range] using hidx'
    rw [List.getElem_drop (h := hidx')] at heq
    simp only [List.getElem_range] at heq
    constructor
    · omega
    · omega
  · rintro ⟨hskip, hbound⟩
    have hidx : x - skip < ((List.range bound).drop skip).length := by
      simp only [List.length_drop, List.length_range]
      omega
    have hx : ((List.range bound).drop skip)[x - skip] ∈ (List.range bound).drop skip :=
      List.getElem_mem (h := hidx)
    have heq : ((List.range bound).drop skip)[x - skip] = x := by
      rw [List.getElem_drop (h := hidx)]
      simp only [List.getElem_range]
      omega
    simpa [heq] using hx

theorem k9RedKeyPos_of_mem (u v : ℕ) (same : Bool)
    (hmem : (u, v, same) ∈ k9RedKeysAll) :
    ∃ pos, k9RedKeyPos u v same = some pos := by
  have hany : k9RedKeysAll.any (fun k => k == (u, v, same)) = true := by
    apply List.any_eq_true.mpr
    exact ⟨(u, v, same), hmem, BEq.rfl⟩
  obtain ⟨pos, hp⟩ := k9_findIdx_some_of_any k9RedKeysAll
    (fun k => k == (u, v, same)) hany
  exact ⟨pos, hp⟩

theorem k9DpKey_mem {m i j t : ℕ} (hij : i < j) (hj : j < m)
    (ht : 1 ≤ t) (ht9 : t ≤ 9) (htd : 2 * t ≤ j - i + 1) :
    (i, j, t) ∈ k9DpKeys m := by
  let d := j - i + 1
  have hdlo : 2 ≤ d := by dsimp [d]; omega
  have hdhi : d < m + 1 := by dsimp [d]; omega
  have hdm : d ≤ m := by omega
  have hdi : d ∈ (List.range (m + 1)).drop 2 :=
    (mem_drop_range_iff 2 d (m + 1)).2 ⟨hdlo, hdhi⟩
  have himem : i ∈ List.range (m - d + 1) := by
    apply List.mem_range.mpr
    dsimp [d]
    omega
  have htoff : t - 1 ∈ List.range (min 9 (d / 2)) := by
    apply List.mem_range.mpr
    have htd' : 2 * t ≤ d := by dsimp [d]; exact htd
    have hhalf : t ≤ d / 2 := by omega
    omega
  have hcalc : i + d - 1 = j := by dsimp [d]; omega
  unfold k9DpKeys
  simp only [List.mem_flatMap]
  refine ⟨d, hdi, i, himem, ?_⟩
  apply List.mem_map.mpr
  refine ⟨t - 1, htoff, ?_⟩
  apply Prod.ext
  · rfl
  change (i + d - 1, t - 1 + 1) = (j, t)
  exact Prod.ext hcalc (by omega)

theorem k9DpKeyPos_of_mem (m i j t : ℕ) (hmem : (i, j, t) ∈ k9DpKeys m) :
    ∃ pos, k9DpKeyPos m i j t = some pos := by
  have hany : (k9DpKeys m).any (fun k => k == (i, j, t)) = true := by
    apply List.any_eq_true.mpr
    exact ⟨(i, j, t), hmem, BEq.rfl⟩
  obtain ⟨pos, hp⟩ := k9_findIdx_some_of_any (k9DpKeys m)
    (fun k => k == (i, j, t)) hany
  exact ⟨pos, hp⟩

theorem k9DpVarId_exists {arc i j t : ℕ} (ha : arc < 3)
    (hij : i < j) (hj : j < k9ArcLen arc) (ht : 1 ≤ t) (ht9 : t ≤ 9)
    (htd : 2 * t ≤ j - i + 1) :
    ∃ id, k9DpVarIdOfKey arc i j t = some id := by
  obtain ⟨pos, hp⟩ := k9DpKeyPos_of_mem (k9ArcLen arc) i j t
    (k9DpKey_mem hij hj ht ht9 htd)
  unfold k9DpVarIdOfKey
  rw [hp]
  exact ⟨_, rfl⟩

theorem k9RedKey_mem_of_arcScan {arc i j : ℕ} (ha : arc < 3)
    (hij : i < j) (hj : j < k9ArcLen arc) :
    (k9ArcVertex arc i, k9ArcVertex arc j, k9SameBlock (k9ArcSplit arc) i j) ∈
      k9ArcRedKeysScan arc := by
  unfold k9ArcRedKeysScan
  apply List.mem_flatMap.mpr
  refine ⟨i, List.mem_range.mpr (by omega), ?_⟩
  apply List.mem_map.mpr
  refine ⟨j, ?_, rfl⟩
  have hlen : j - (i + 1) < ((List.range (k9ArcLen arc)).drop (i + 1)).length := by
    simp
    omega
  have hmem : ((List.range (k9ArcLen arc)).drop (i + 1))[j - (i + 1)] ∈
      (List.range (k9ArcLen arc)).drop (i + 1) := List.getElem_mem (h := hlen)
  have hval : ((List.range (k9ArcLen arc)).drop (i + 1))[j - (i + 1)] = j := by
    rw [List.getElem_drop (h := hlen)]
    simp only [List.getElem_range]
    omega
  rw [hval] at hmem
  exact hmem

theorem k9RedKey_mem_of_arcScan_all {arc i j : ℕ} (ha : arc < 3)
    (hij : i < j) (hj : j < k9ArcLen arc) :
    (k9ArcVertex arc i, k9ArcVertex arc j, k9SameBlock (k9ArcSplit arc) i j) ∈
      k9RedKeysAll := by
  unfold k9RedKeysAll
  have hscan := k9RedKey_mem_of_arcScan ha hij hj
  have hflat : (k9ArcVertex arc i, k9ArcVertex arc j,
      k9SameBlock (k9ArcSplit arc) i j) ∈ (List.range 3).flatMap k9ArcRedKeysScan := by
    apply List.mem_flatMap.mpr
    exact ⟨arc, List.mem_range.mpr ha, hscan⟩
  change (k9ArcVertex arc i, k9ArcVertex arc j,
      k9SameBlock (k9ArcSplit arc) i j) ∈
    ((List.range 3).flatMap k9ArcRedKeysScan).foldl k9RedKeyInsert []
  exact k9_mem_foldl_inserted ((List.range 3).flatMap k9ArcRedKeysScan) []
    (k9ArcVertex arc i, k9ArcVertex arc j, k9SameBlock (k9ArcSplit arc) i j) hflat

theorem k9RedVarId_exists_of_arcScan {arc i j : ℕ} (ha : arc < 3)
    (hij : i < j) (hj : j < k9ArcLen arc) :
    ∃ id, k9RedVarIdOfKey (k9ArcVertex arc i) (k9ArcVertex arc j)
      (k9SameBlock (k9ArcSplit arc) i j) = some id := by
  obtain ⟨pos, hpos⟩ := k9RedKeyPos_of_mem _ _ _
    (k9RedKey_mem_of_arcScan_all ha hij hj)
  unfold k9RedVarIdOfKey
  generalize ho : k9RedKeyPos (k9ArcVertex arc i) (k9ArcVertex arc j)
    (k9SameBlock (k9ArcSplit arc) i j) = o at hpos ⊢
  rw [hpos]
  exact ⟨_, rfl⟩

theorem k9ModelBit_state (st : Fin 28 → Fin 5) (v s : ℕ)
    (hv : v < 28) (hs : s < 5) :
    k9ModelBit st (k9StateVarId v s) = decide ((st ⟨v, hv⟩).val = s) := by
  simp [k9ModelBit, k9KeyOfId_state v s hv hs, hv]

theorem k9SatAll_append {a : ℕ → Bool} {xs ys : List K9Clause}
    (hx : K9SatAll a xs) (hy : K9SatAll a ys) : K9SatAll a (xs ++ ys) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact hx c hc
  · exact hy c hc

theorem k9Model_stateVertex (st : Fin 28 → Fin 5) (v : ℕ) (hv : v < 28) :
    K9SatAll (k9ModelBit st) (k9StateVertexClauses v) := by
  intro c hc
  unfold k9StateVertexClauses at hc
  rcases List.mem_cons.mp hc with hc | hc
  · subst c
    apply k9SatClause_of_raw_lit (l := (k9StateVarId v (st ⟨v, hv⟩).val, true))
    · exact List.mem_map.mpr ⟨(st ⟨v, hv⟩).val, List.mem_range.mpr (st ⟨v, hv⟩).isLt, rfl⟩
    · dsimp [k9StateVarId]; omega
    · unfold K9SatLit
      rw [k9ModelBit_state st v _ hv (st ⟨v, hv⟩).isLt]
      exact decide_eq_true rfl
  · obtain ⟨s1, hs1, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨s2, hs2, rfl⟩ := List.mem_map.mp hc
    have hs1' := List.mem_range.mp hs1
    have hs2' := (mem_drop_range_iff (s1 + 1) s2 5).mp hs2
    by_cases heq : (st ⟨v, hv⟩).val = s1
    · apply k9SatClause_of_raw_lit (l := (k9StateVarId v s2, false))
      · simp
      · dsimp [k9StateVarId]; omega
      · unfold K9SatLit
        rw [k9ModelBit_state st v s2 hv hs2'.2]
        have hne : (st ⟨v, hv⟩).val ≠ s2 := by omega
        exact decide_eq_false hne
    · apply k9SatClause_of_raw_lit (l := (k9StateVarId v s1, false))
      · exact List.mem_cons_self
      · dsimp [k9StateVarId]; omega
      · unfold K9SatLit
        rw [k9ModelBit_state st v s1 hv hs1']
        exact decide_eq_false heq

theorem k9Model_states (st : Fin 28 → Fin 5) :
    K9SatAll (k9ModelBit st) k9StateClauses := by
  intro c hc
  obtain ⟨v, hv, hc⟩ := List.mem_flatMap.mp hc
  exact k9Model_stateVertex st v (List.mem_range.mp hv) c hc

theorem k9Model_constants (st : Fin 28 → Fin 5) :
    K9SatAll (k9ModelBit st) k9ConstClauses := by
  intro c hc
  simp only [k9ConstClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · apply k9SatClause_of_raw_lit (l := (k9TTrueId, true)) (by simp) (by decide)
    simp [K9SatLit, k9ModelBit, k9TTrueId, k9KeyOfId]
  · apply k9SatClause_of_raw_lit (l := (k9TFalseId, false)) (by simp) (by decide)
    simp [K9SatLit, k9ModelBit, k9TFalseId, k9KeyOfId]

theorem k9RedVarId_pos {u v id : ℕ} {same : Bool}
    (h : k9RedVarIdOfKey u v same = some id) : 0 < id := by
  have hk := k9RedVarId_lookup u v same id h
  by_contra hn
  have hz : id = 0 := by omega
  rw [hz] at hk
  have hzero : k9KeyOfId 0 = none := rfl
  rw [hzero] at hk
  cases hk

theorem k9DpVarId_pos {arc i j t id : ℕ} (ha : arc < 3)
    (h : k9DpVarIdOfKey arc i j t = some id) : 0 < id := by
  have hk := k9DpVarId_lookup arc i j t id ha h
  by_contra hn
  have hz : id = 0 := by omega
  rw [hz] at hk
  have hzero : k9KeyOfId 0 = none := rfl
  rw [hzero] at hk
  cases hk

theorem k9Model_redGate_raw (st : Fin 28 → Fin 5) (u v z su sv : ℕ) (same : Bool)
    (hu : u < 28) (hv : v < 28) (hsu : su < 5) (hsv : sv < 5)
    (hz : k9RedVarIdOfKey u v same = some z) :
    K9SatClause (k9ModelBit st) (k9CanonClause
      [(k9StateVarId u su, false), (k9StateVarId v sv, false),
        (z, k9RedPair su sv same)]) := by
  by_cases hequ : (st ⟨u, hu⟩).val = su
  · by_cases heqv : (st ⟨v, hv⟩).val = sv
    · apply k9SatClause_of_raw_lit (l := (z, k9RedPair su sv same))
      · simp
      · exact k9RedVarId_pos hz
      · unfold K9SatLit
        rw [k9ModelBit_red st u v z same hu hv hz, hequ, heqv]
    · apply k9SatClause_of_raw_lit (l := (k9StateVarId v sv, false))
      · simp
      · dsimp [k9StateVarId]; omega
      · unfold K9SatLit
        rw [k9ModelBit_state st v sv hv hsv]
        exact decide_eq_false heqv
  · apply k9SatClause_of_raw_lit (l := (k9StateVarId u su, false))
    · exact List.mem_cons_self
    · dsimp [k9StateVarId]; omega
    · unfold K9SatLit
      rw [k9ModelBit_state st u su hu hsu]
      exact decide_eq_false hequ

theorem k9Model_redGate (st : Fin 28 → Fin 5) (u v z : ℕ) (same : Bool)
    (hu : u < 28) (hv : v < 28) (hz : k9RedVarIdOfKey u v same = some z) :
    K9SatAll (k9ModelBit st) (k9RedGateClauses u v z same) := by
  intro c hc
  unfold k9RedGateClauses at hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨su, hsu, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨sv, hsv, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hsv, hred⟩ := List.mem_filter.mp hsv
    have hr := k9Model_redGate_raw st u v z su sv same hu hv
      (List.mem_range.mp hsu) (List.mem_range.mp hsv) hz
    rwa [hred] at hr
  · obtain ⟨su, hsu, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨sv, hsv, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hsv, hblue⟩ := List.mem_filter.mp hsv
    have hred : k9RedPair su sv same = false := by
      cases hh : k9RedPair su sv same <;> simp_all only [Bool.not_false, Bool.not_true,
        Bool.false_eq_true, Bool.true_eq_false]
    have hr := k9Model_redGate_raw st u v z su sv same hu hv
      (List.mem_range.mp hsu) (List.mem_range.mp hsv) hz
    rwa [hred] at hr

theorem k9Model_arcRed (st : Fin 28 → Fin 5) (arc : ℕ) (ha : arc < 3) :
    K9SatAll (k9ModelBit st) (k9ArcRedClauses arc) := by
  intro c hc
  obtain ⟨⟨u, v, same⟩, hkey, hc⟩ := List.mem_flatMap.mp hc
  unfold k9ArcRedKeysScan at hkey
  obtain ⟨i, hi, hkey⟩ := List.mem_flatMap.mp hkey
  obtain ⟨j, hj, heq⟩ := List.mem_map.mp hkey
  have hi' := List.mem_range.mp hi
  have hj' := (mem_drop_range_iff (i + 1) j (k9ArcLen arc)).mp hj
  change (k9ArcVertex arc i, k9ArcVertex arc j,
    k9SameBlock (k9ArcSplit arc) i j) = (u, v, same) at heq
  cases heq
  obtain ⟨id, hid⟩ := k9RedVarId_exists_of_arcScan (arc := arc) (i := i) (j := j)
    ha (by omega) hj'.2
  have hu := k9ArcVertex_lt_28 ha hi'
  have hv := k9ArcVertex_lt_28 ha hj'.2
  have hc' : c ∈ k9RedGateClauses (k9ArcVertex arc i) (k9ArcVertex arc j) id
      (k9SameBlock (k9ArcSplit arc) i j) := by
    simpa only [hid, Option.getD_some] using hc
  exact k9Model_redGate st _ _ id _ hu hv hid c hc'

theorem k9DpKey_bounds {m i j t : ℕ} (hmem : (i, j, t) ∈ k9DpKeys m) :
    i < j ∧ j < m ∧ 1 ≤ t ∧ t ≤ 9 ∧ 2 * t ≤ j - i + 1 := by
  unfold k9DpKeys at hmem
  obtain ⟨d, hd, hmem⟩ := List.mem_flatMap.mp hmem
  obtain ⟨a, ha, hmem⟩ := List.mem_flatMap.mp hmem
  obtain ⟨off, hoff, heq⟩ := List.mem_map.mp hmem
  have hd' := (mem_drop_range_iff 2 d (m + 1)).mp hd
  have ha' := List.mem_range.mp ha
  have hoff' := List.mem_range.mp hoff
  have hcalc : a + d - 1 < m := by omega
  cases heq
  change i < i + d - 1 ∧ i + d - 1 < m ∧ 1 ≤ off + 1 ∧
    off + 1 ≤ 9 ∧ 2 * (off + 1) ≤ i + d - 1 - i + 1
  omega

theorem k9DpKey_mem_of_id {arc i j t id : ℕ}
    (hid : k9DpVarIdOfKey arc i j t = some id) :
    (i, j, t) ∈ k9DpKeys (k9ArcLen arc) := by
  unfold k9DpVarIdOfKey at hid
  cases hp : k9DpKeyPos (k9ArcLen arc) i j t with
  | none => simp only [hp] at hid; contradiction
  | some pos =>
    rcases List.findIdx?_eq_some_iff_getElem.mp hp with ⟨hpos, hget, _⟩
    have heq : (k9DpKeys (k9ArcLen arc))[pos] = (i, j, t) := by
      exact LawfulBEq.eq_of_beq hget
    rw [← heq]
    exact List.getElem_mem hpos

theorem k9Model_arcSentinel (st : Fin 28 → Fin 5) (arc : ℕ) (ha : arc < 3) :
    k9ModelBit st (k9ArcSentinelId arc) = false := by
  have hcases : arc = 0 ∨ arc = 1 ∨ arc = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;>
    simp [k9ModelBit, k9ArcSentinelId, k9KeyOfId]

private theorem k9Sat_binary_imp {a : ℕ → Bool} {x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (himp : a x = true → a y = true) :
    K9SatClause a (k9CanonClause [(x, false), (y, true)]) := by
  cases hb : a x with
  | false =>
    exact k9SatClause_of_raw_lit (l := (x, false)) (by simp) hx hb
  | true =>
    exact k9SatClause_of_raw_lit (l := (y, true)) (by simp) hy (himp hb)

private theorem k9Sat_ternary_imp {a : ℕ → Bool} {x y z : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (himp : a x = true → a y = true → a z = true) :
    K9SatClause a (k9CanonClause [(x, false), (y, false), (z, true)]) := by
  cases hbx : a x with
  | false => exact k9SatClause_of_raw_lit (l := (x, false)) (by simp) hx hbx
  | true =>
    cases hby : a y with
    | false => exact k9SatClause_of_raw_lit (l := (y, false)) (by simp) hy hby
    | true => exact k9SatClause_of_raw_lit (l := (z, true)) (by simp) hz (himp hbx hby)

theorem k9Model_dp_true (st : Fin 28 → Fin 5) {arc i j t id : ℕ}
    (ha : arc < 3) (hid : k9DpVarIdOfKey arc i j t = some id) :
    k9ModelBit st id = true ↔ k9ArcDPProp st arc i j t := by
  classical
  rw [k9ModelBit_dp st arc i j t id ha hid]
  constructor
  · exact of_decide_eq_true
  · exact decide_eq_true

theorem k9Model_arcRed_true (st : Fin 28 → Fin 5) {arc i j id : ℕ}
    (ha : arc < 3) (hij : i < j) (hj : j < k9ArcLen arc)
    (hid : k9RedVarIdOfKey (k9ArcVertex arc i) (k9ArcVertex arc j)
      (k9SameBlock (k9ArcSplit arc) i j) = some id) :
    k9ModelBit st id = true →
      (k9ArcGraph st arc).Adj ⟨i, by omega⟩ ⟨j, by omega⟩ := by
  intro hm
  rw [k9ModelBit_red st _ _ id _ (k9ArcVertex_lt_28 ha (by omega))
    (k9ArcVertex_lt_28 ha hj) hid] at hm
  apply (k9ArcGraph_adj_iff_redpair st arc i j ha hij hj).mpr
  rw [k9ArcState_eq st arc ha _, k9ArcState_eq st arc ha _]
  exact hm

theorem k9Model_dpKey (st : Fin 28 → Fin 5) (arc i j t : ℕ) (ha : arc < 3)
    (hmem : (i, j, t) ∈ k9DpKeys (k9ArcLen arc)) :
    K9SatAll (k9ModelBit st) (k9DpKeyClauses arc i j t) := by
  obtain ⟨hij, hj, ht, ht9, htd⟩ := k9DpKey_bounds hmem
  obtain ⟨cur, hcur⟩ := k9DpVarId_exists ha hij hj ht ht9 htd
  obtain ⟨rij, hrij⟩ := k9RedVarId_exists_of_arcScan ha hij hj
  have hcurpos := k9DpVarId_pos ha hcur
  have hrijpos := k9RedVarId_pos hrij
  intro c hc
  change k9RedVarIdOfKey ((k9ArcSeq arc).getD i 0) ((k9ArcSeq arc).getD j 0)
      (k9SameBlock (k9ArcSplit arc) i j) = some rij at hrij
  simp only [k9DpKeyClauses, hcur, hrij, Option.getD_some, List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · cases hsub : k9DpVarIdOfKey arc (i + 1) j t with
    | none => simp only [hsub, List.not_mem_nil] at hc
    | some sub =>
      simp only [hsub, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst c
      apply k9Sat_binary_imp (k9DpVarId_pos ha hsub) hcurpos
      intro hb
      apply (k9Model_dp_true st ha hcur).mpr
      exact k9ArcDPProp_mono_left st arc i j t ha hij hj
        ((k9Model_dp_true st ha hsub).mp hb)
  · cases hsub : k9DpVarIdOfKey arc i (j - 1) t with
    | none => simp only [hsub, List.not_mem_nil] at hc
    | some sub =>
      simp only [hsub, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst c
      apply k9Sat_binary_imp (k9DpVarId_pos ha hsub) hcurpos
      intro hb
      apply (k9Model_dp_true st ha hcur).mpr
      exact k9ArcDPProp_mono_right st arc i j t ha hij hj
        ((k9Model_dp_true st ha hsub).mp hb)
  · by_cases ht1 : t = 1
    · simp only [ht1, beq_self_eq_true, ite_true, List.mem_cons,
        List.not_mem_nil, or_false] at hc
      subst c
      apply k9Sat_binary_imp hrijpos hcurpos
      intro hb
      apply (k9Model_dp_true st ha hcur).mpr
      rw [ht1]
      exact k9ArcDPProp_step_one st arc i j ha hij hj
        (k9Model_arcRed_true st ha hij hj hrij hb)
    · have htne : (t == 1) = false := beq_eq_false_iff_ne.mpr ht1
      simp only [htne, Bool.false_eq_true, ite_false] at hc
      cases hsub : k9DpVarIdOfKey arc (i + 1) (j - 1) (t - 1) with
      | none => simp only [hsub, List.not_mem_nil] at hc
      | some sub =>
        simp only [hsub, List.mem_cons, List.not_mem_nil, or_false] at hc
        subst c
        apply k9Sat_ternary_imp hrijpos (k9DpVarId_pos ha hsub) hcurpos
        intro hb hi
        apply (k9Model_dp_true st ha hcur).mpr
        exact k9ArcDPProp_step_wrap st arc i j t ha hij hj (by omega)
          (k9Model_arcRed_true st ha hij hj hrij hb)
          ((k9Model_dp_true st ha hsub).mp hi)

theorem k9Model_arcDP (st : Fin 28 → Fin 5) (arc : ℕ) (ha : arc < 3) :
    K9SatAll (k9ModelBit st) (k9ArcDpClauses arc) := by
  intro c hc
  unfold k9ArcDpClauses at hc
  rcases List.mem_cons.mp hc with hc | hc
  · subst c
    apply k9SatClause_of_raw_lit (l := (k9ArcSentinelId arc, false)) (by simp)
    · have hcases : arc = 0 ∨ arc = 1 ∨ arc = 2 := by omega
      rcases hcases with rfl | rfl | rfl <;> decide
    · exact k9Model_arcSentinel st arc ha
  · obtain ⟨⟨i, j, t⟩, hmem, hc⟩ := List.mem_flatMap.mp hc
    exact k9Model_dpKey st arc i j t ha hmem c hc

/-- Translate a closed interval in a two-block graph to a zero-based graph.
The old block boundary must be at or to the right of the interval's left end.
This lemma is independent of the K9 numbering and certificate. -/
theorem hasLinearNM_twoBlockP5_interval {m sp lo hi n q t : ℕ}
    (hlohi : lo ≤ hi) (hhi : hi < m) (hn : n = hi - lo + 1)
    (hlo : lo ≤ sp) (hq : q = sp - lo)
    {st : Fin m → Fin 5} {st' : Fin n → Fin 5}
    (hst : ∀ x : Fin m, ∀ hxlo : lo ≤ x.val, ∀ hxhi : x.val ≤ hi,
      st x = st' ⟨x.val - lo, by omega⟩)
    (h : HasLinearNM (twoBlockP5Graph m sp st)
      (Finset.Icc ⟨lo, by omega⟩ ⟨hi, hhi⟩) t) :
    HasLinearNM (twoBlockP5Graph n q st') Finset.univ t := by
  obtain ⟨f, hfmono, hfmem, hfadj⟩ := h
  have hlof (x) : lo ≤ (f x).val := (Finset.mem_Icc.mp (hfmem x)).1
  have hhif (x) : (f x).val ≤ hi := (Finset.mem_Icc.mp (hfmem x)).2
  let g : Fin (2 * t) → Fin n := fun x => ⟨(f x).val - lo, by
    have := hlof x
    have := hhif x
    omega⟩
  have hgmono : StrictMono g := by
    intro x y hxy
    have hxy' : (f x).val < (f y).val := hfmono hxy
    have := hlof x
    have := hlof y
    change (f x).val - lo < (f y).val - lo
    omega
  refine ⟨g, hgmono, fun _ => Finset.mem_univ _, ?_⟩
  intro x
  have hindex : nmLeft x < nmRight x := by
    change x.val < 2 * t - 1 - x.val
    have := x.isLt
    omega
  have hfg : f (nmLeft x) < f (nmRight x) := hfmono hindex
  have hgg : g (nmLeft x) < g (nmRight x) := hgmono hindex
  have hadj := hfadj x
  rcases hadj.2 with ⟨_, hcol⟩ | ⟨hrev, _⟩
  · refine ⟨ne_of_lt hgg, Or.inl ⟨hgg, ?_⟩⟩
    have hstateL := hst (f (nmLeft x)) (hlof _) (hhif _)
    have hstateR := hst (f (nmRight x)) (hlof _) (hhif _)
    have hpred :
        (((f (nmLeft x)).val < sp ∧ (f (nmRight x)).val < sp) ∨
          (sp ≤ (f (nmLeft x)).val ∧ sp ≤ (f (nmRight x)).val)) ↔
        (((g (nmLeft x)).val < q ∧ (g (nmRight x)).val < q) ∨
          (q ≤ (g (nmLeft x)).val ∧ q ≤ (g (nmRight x)).val)) := by
      have := hlof (nmLeft x)
      have := hlof (nmRight x)
      dsimp only [g]
      omega
    simpa only [hstateL, hstateR, hpred] using hcol
  · exact (not_lt_of_gt hfg hrev).elim

private theorem k9ArcState_rotation (st : Fin 28 → Fin 5) (arc : ℕ) (ha : arc < 3)
    (p : Fin (k9ArcLen arc)) :
    k9ArcState st arc p = st (⟨p.val, by
      have hp := p.isLt
      have hlen : k9ArcLen arc ≤ 28 := by
        cases arc <;> simp only [k9ArcLen] <;> omega
      omega⟩ + ⟨9 * arc, by omega⟩) := by
  rw [k9ArcState_eq st arc ha p]
  congr 1
  apply Fin.ext
  have htable : ∀ arc : Fin 3, ∀ p : Fin (k9ArcLen arc.val),
      k9ArcVertex arc.val p.val = (p.val + 9 * arc.val) % 28 := by decide
  exact htable ⟨arc, ha⟩ p

private theorem k9Root_to_interval (st : Fin 28 → Fin 5)
    {arc lo hi n q t : ℕ} (ha : arc < 3) (hlohi : lo < hi)
    (hhi : hi < k9ArcLen arc) (hn : n = hi - lo + 1)
    (hlo : lo ≤ k9ArcSplit arc) (hq : q = k9ArcSplit arc - lo)
    {st' : Fin n → Fin 5}
    (hst : ∀ x : Fin (k9ArcLen arc), ∀ hxlo : lo ≤ x.val, ∀ hxhi : x.val ≤ hi,
      k9ArcState st arc x = st' ⟨x.val - lo, by omega⟩)
    (hroot : t = 0 ∨ k9ArcDPProp st arc lo hi t) :
    HasLinearNM (twoBlockP5Graph n q st') Finset.univ t := by
  rcases hroot with rfl | hroot
  · exact hasLinearNM_zero _ _
  · apply hasLinearNM_twoBlockP5_interval hlohi.le hhi hn hlo hq hst
    have hbounds : lo < hi ∧ hi < k9ArcLen arc := ⟨hlohi, hhi⟩
    simpa only [k9ArcDPProp, dif_pos ha, dif_pos hbounds, k9ArcGraph] using hroot

/-- The two actual threshold roots in a forbid clause produce a red NM9.
All three rotations use the existing B/C/A split theorems, including endpoint cuts. -/
theorem k9RedNM_of_roots (st : Fin 28 → Fin 5) {arc k a b : ℕ}
    (ha : arc < 3) (hk : k ≤ k9ArcYLen arc) (hab : a + b = 9)
    (hL : a = 0 ∨ k9ArcDPProp st arc 0 (k9ArcSplit arc + k - 1) a)
    (hR : b = 0 ∨ k9ArcDPProp st ((arc + 1) % 3) k
      (k9ArcLen ((arc + 1) % 3) - 1) b) :
    HasRedNM (p5Graph 9 18 st) 9 := by
  have hcases : arc = 0 ∨ arc = 1 ∨ arc = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · change k ≤ 9 at hk
    change a = 0 ∨ k9ArcDPProp st 0 0 (9 + k - 1) a at hL
    change b = 0 ∨ k9ArcDPProp st 1 k 18 b at hR
    apply hasRedNM_p5Graph_of_split_B (N := 28) (c₁ := 9) (c₂ := 18)
      (k := k) (a := a) (b := b) (by omega) (by omega) (by omega)
      (by omega) (by omega) hab st
    · apply k9Root_to_interval st (arc := 0) (lo := 0) (hi := 9 + k - 1)
        (by omega) (by omega) (by change 9 + k - 1 < 18; omega)
        (by omega) (by change 0 ≤ 9; omega) (by change 9 = 9 - 0; omega) ?_ hL
      intro x hxlo hxhi
      rw [k9ArcState_rotation st 0 (by omega) x]
      congr 1
      apply Fin.ext
      change (x.val + 9 * 0) % 28 = x.val - 0
      have := x.isLt
      change x.val < 18 at this
      omega
    · apply k9Root_to_interval st (arc := 1) (lo := k) (hi := 18)
        (by omega) (by omega) (by change 18 < 19; omega)
        (by omega) (by change k ≤ 9; omega) (by change 18 - (9 + k) = 9 - k; omega)
        ?_ hR
      intro x hxlo hxhi
      rw [k9ArcState_rotation st 1 (by omega) x]
      congr 1
      apply Fin.ext
      change (x.val + 9 * 1) % 28 = 9 + k + (x.val - k)
      omega
  · change k ≤ 10 at hk
    change a = 0 ∨ k9ArcDPProp st 1 0 (9 + k - 1) a at hL
    change b = 0 ∨ k9ArcDPProp st 2 k 18 b at hR
    apply hasRedNM_p5Graph_of_split_C (N := 28) (c₁ := 9) (c₂ := 18)
      (k := k) (a := a) (b := b) (by omega) (by omega) (by omega)
      (by omega) (by omega) hab st
    · apply k9Root_to_interval st (arc := 1) (lo := 0) (hi := 9 + k - 1)
        (by omega) (by omega) (by change 9 + k - 1 < 19; omega)
        (by omega) (by change 0 ≤ 9; omega) (by change 18 - 9 = 9 - 0; omega) ?_ hL
      intro x hxlo hxhi
      rw [k9ArcState_rotation st 1 (by omega) x]
      congr 1
    · apply k9Root_to_interval st (arc := 2) (lo := k) (hi := 18)
        (by omega) (by omega) (by change 18 < 19; omega)
        (by omega) (by change k ≤ 10; omega)
        (by change 28 - 9 - (18 - 9 + k) = 10 - k; omega) ?_ hR
      intro x hxlo hxhi
      rw [k9ArcState_rotation st 2 (by omega) x]
      congr 1
      apply Fin.ext
      change (x.val + 9 * 2) % 28 = (18 - 9 + k + (x.val - k) + 9) % 28
      omega
  · change k ≤ 9 at hk
    change a = 0 ∨ k9ArcDPProp st 2 0 (10 + k - 1) a at hL
    change b = 0 ∨ k9ArcDPProp st 0 k 17 b at hR
    apply hasRedNM_p5Graph_of_split_A (N := 28) (c₁ := 9) (c₂ := 18)
      (k := k) (a := a) (b := b) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hab st
    · apply k9Root_to_interval st (arc := 2) (lo := 0) (hi := 10 + k - 1)
        (by omega) (by omega) (by change 10 + k - 1 < 19; omega)
        (by omega) (by change 0 ≤ 10; omega) (by change 28 - 18 = 10 - 0; omega) ?_ hL
      intro x hxlo hxhi
      rw [k9ArcState_rotation st 2 (by omega) x]
      congr 1
    · apply k9Root_to_interval st (arc := 0) (lo := k) (hi := 17)
        (by omega) (by omega) (by change 17 < 18; omega)
        (by omega) (by change k ≤ 9; omega)
        (by change 28 - 18 + 9 - (28 - 18 + k) = 9 - k; omega) ?_ hR
      intro x hxlo hxhi
      rw [k9ArcState_rotation st 0 (by omega) x]
      congr 1
      apply Fin.ext
      change (x.val + 9 * 0) % 28 = (28 - 18 + k + (x.val - k) + 18) % 28
      omega

theorem k9ForbidLeft_model (st : Fin 28 → Fin 5) {arc k a la : ℕ}
    (ha : arc < 3) (hl : k9ForbidLeftLit arc k a = some la)
    (hm : la = 0 ∨ k9ModelBit st la = true) :
    a = 0 ∨ k9ArcDPProp st arc 0 (k9ArcSplit arc + k - 1) a := by
  by_cases ha0 : a = 0
  · exact Or.inl ha0
  · right
    have hane : (a == 0) = false := beq_eq_false_iff_ne.mpr ha0
    simp only [k9ForbidLeftLit, hane, Bool.false_eq_true, ite_false] at hl
    cases hid : k9DpVarIdOfKey arc 0 (k9ArcSplit arc + k - 1) a with
    | none => simp only [hid] at hl; cases hl
    | some id =>
      simp only [hid, Option.some.injEq] at hl
      subst la
      rcases hm with hz | hb
      · have := k9DpVarId_pos ha hid
        omega
      · exact (k9Model_dp_true st ha hid).mp hb

theorem k9ForbidRight_model (st : Fin 28 → Fin 5) {arc k b lb : ℕ}
    (hl : k9ForbidRightLit arc k b = some lb)
    (hm : lb = 0 ∨ k9ModelBit st lb = true) :
    b = 0 ∨ k9ArcDPProp st ((arc + 1) % 3) k
      (k9ArcLen ((arc + 1) % 3) - 1) b := by
  have ha : (arc + 1) % 3 < 3 := Nat.mod_lt _ (by omega)
  by_cases hb0 : b = 0
  · exact Or.inl hb0
  · right
    have hbne : (b == 0) = false := beq_eq_false_iff_ne.mpr hb0
    simp only [k9ForbidRightLit, hbne, Bool.false_eq_true, ite_false] at hl
    cases hid : k9DpVarIdOfKey ((arc + 1) % 3) k (k9ArcLen ((arc + 1) % 3) - 1) b with
    | none => simp only [hid] at hl; cases hl
    | some id =>
      simp only [hid, Option.some.injEq] at hl
      subst lb
      rcases hm with hz | hb
      · have := k9DpVarId_pos ha hid
        omega
      · exact (k9Model_dp_true st ha hid).mp hb

private theorem k9Sat_forbid_raw {model : ℕ → Bool} {la lb : ℕ}
    (hno : ¬ ((la = 0 ∨ model la = true) ∧ (lb = 0 ∨ model lb = true))) :
    K9SatClause model (k9CanonClause
      ((if la == 0 then [] else [(la, false)]) ++
       (if lb == 0 then [] else [(lb, false)]))) := by
  by_contra hsat
  apply hno
  constructor
  · by_cases hz : la = 0
    · exact Or.inl hz
    · right
      cases hb : model la with
      | true => rfl
      | false =>
        exfalso
        apply hsat
        apply k9SatClause_of_raw_lit (l := (la, false))
        · simp [hz]
        · omega
        · exact hb
  · by_cases hz : lb = 0
    · exact Or.inl hz
    · right
      cases hb : model lb with
      | true => rfl
      | false =>
        exfalso
        apply hsat
        apply k9SatClause_of_raw_lit (l := (lb, false))
        · simp [hz]
        · omega
        · exact hb

theorem k9Model_forbidAt (st : Fin 28 → Fin 5)
    (hno : ¬ HasRedNM (p5Graph 9 18 st) 9) {arc k a : ℕ} {c : K9Clause}
    (ha : arc < 3) (hk : k ≤ k9ArcYLen arc) (ha9 : a ≤ 9)
    (hc : k9ForbidClauseAt arc k a = some c) : K9SatClause (k9ModelBit st) c := by
  unfold k9ForbidClauseAt at hc
  cases hl : k9ForbidLeftLit arc k a with
  | none => simp only [hl] at hc; cases hc
  | some la =>
    cases hr : k9ForbidRightLit arc k (9 - a) with
    | none => simp only [hl, hr] at hc; cases hc
    | some lb =>
      simp only [hl, hr, Option.some.injEq] at hc
      rw [← hc]
      apply k9Sat_forbid_raw
      intro hboth
      apply hno
      exact k9RedNM_of_roots st ha hk (by omega)
        (k9ForbidLeft_model st ha hl hboth.1) (k9ForbidRight_model st hr hboth.2)

theorem k9Model_forbid (st : Fin 28 → Fin 5)
    (hno : ¬ HasRedNM (p5Graph 9 18 st) 9) :
    K9SatAll (k9ModelBit st) k9ForbidClauses := by
  intro c hc
  unfold k9ForbidClauses at hc
  obtain ⟨arc, ha, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨k, hk, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨a, ha9, hc⟩ := List.mem_filterMap.mp hc
  exact k9Model_forbidAt st hno (List.mem_range.mp ha)
    (by have := List.mem_range.mp hk; omega)
    (by have := List.mem_range.mp ha9; omega) hc

/-- Semantic soundness for the actual 2278-variable, 17601-clause M9 2c CNF.
The proof composes clause families and never evaluates the complete generated CNF. -/
theorem k9_sat_of_no_redNM (st : Fin 28 → Fin 5)
    (hno : ¬ HasRedNM (p5Graph 9 18 st) 9) : K9SatAll (k9Model st) k9Cnf2c := by
  change K9SatAll (k9ModelBit st) k9Cnf2c
  unfold k9Cnf2c
  have hstates := k9SatAll_append (k9Model_states st) (k9Model_constants st)
  have h0 := k9SatAll_append (k9SatAll_append hstates
    (k9Model_arcRed st 0 (by omega))) (k9Model_arcDP st 0 (by omega))
  have h1 := k9SatAll_append (k9SatAll_append h0
    (k9Model_arcRed st 1 (by omega))) (k9Model_arcDP st 1 (by omega))
  have h2 := k9SatAll_append (k9SatAll_append h1
    (k9Model_arcRed st 2 (by omega))) (k9Model_arcDP st 2 (by omega))
  exact k9SatAll_append h2 (k9Model_forbid st hno)

end CyclicRamsey

end
