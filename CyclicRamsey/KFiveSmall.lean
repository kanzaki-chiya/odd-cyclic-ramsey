module

public import CyclicRamsey.TwoCut
public import CyclicRamsey.LowerBounds

@[expose] public section

namespace CyclicRamsey

/-! ### Antipodal 2-cut `(k = 5, L = 3, N = 16)` bitmask RUP checker (`decide +kernel`) -/

private def k5EVar (u v : ℕ) : ℕ :=
  if u < v then u * 16 + v else v * 16 + u

private def k5R0Var (v q : ℕ) : ℕ := 256 + v * 3 + q

private def k5R8Var (v q : ℕ) : ℕ := 304 + v * 3 + q

private inductive K5CoreClause where
  | r0ALO (v : ℕ)
  | r8ALO (v : ℕ)
  | r0Inv (u v p q : ℕ)
  | r8Inv (u v p q : ℕ)
  | nmForbid (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : ℕ)

private def k5ToCNFLits : K5CoreClause → List (ℕ × Bool)
  | .r0ALO v => [(k5R0Var v 0, true), (k5R0Var v 1, true), (k5R0Var v 2, true)]
  | .r8ALO v => [(k5R8Var v 0, true), (k5R8Var v 1, true), (k5R8Var v 2, true)]
  | .r0Inv u v p q => [(k5R0Var u p, false), (k5R0Var v q, false), (k5EVar u v, true)]
  | .r8Inv u v p q => [(k5R8Var u p, false), (k5R8Var v q, false), (k5EVar u v, true)]
  | .nmForbid v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 =>
      [(k5EVar v0 v9, false), (k5EVar v1 v8, false), (k5EVar v2 v7, false),
       (k5EVar v3 v6, false), (k5EVar v4 v5, false)]

private def k5LitsToMask (ls : List (ℕ × Bool)) : ℕ × ℕ :=
  ls.foldl
    (fun acc lit => if lit.2 then (acc.1 ||| (1 <<< lit.1), acc.2)
                    else (acc.1, acc.2 ||| (1 <<< lit.1)))
    (0, 0)

private def k5ClauseMask (c : K5CoreClause) : ℕ × ℕ :=
  k5LitsToMask (k5ToCNFLits c)

private def isCyclic10Nat (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : ℕ) : Bool :=
  let d (x : ℕ) : ℕ := (x + 16 - v0) % 16
  decide (v0 < 16 ∧ v1 < 16 ∧ v2 < 16 ∧ v3 < 16 ∧ v4 < 16 ∧
    v5 < 16 ∧ v6 < 16 ∧ v7 < 16 ∧ v8 < 16 ∧ v9 < 16 ∧
    0 < d v1 ∧ d v1 < d v2 ∧ d v2 < d v3 ∧ d v3 < d v4 ∧
    d v4 < d v5 ∧ d v5 < d v6 ∧ d v6 < d v7 ∧ d v7 < d v8 ∧ d v8 < d v9)

private def k5ValidClause : K5CoreClause → Bool
  | .r0ALO v => decide (v < 16)
  | .r8ALO v => decide (v < 16)
  | .r0Inv u v p q => decide (u < v ∧ v < 16 ∧ q ≤ p ∧ p < 3)
  | .r8Inv u v p q =>
      decide (u < 16 ∧ v < 16 ∧ (u + 16 - 8) % 16 < (v + 16 - 8) % 16 ∧ q ≤ p ∧ p < 3)
  | .nmForbid v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 =>
      isCyclic10Nat v0 v1 v2 v3 v4 v5 v6 v7 v8 v9

/-! ### Self-contained binary trie + bitmask RUP checker and soundness proof -/

private inductive K5Trie where
  | empty
  | leaf (c : ℕ × ℕ)
  | node (l r : K5Trie)

private def k5TrieGet : ℕ → K5Trie → ℕ → Option (ℕ × ℕ)
  | _, .empty, _ => none
  | 0, .leaf c, _ => some c
  | 0, .node _ _, _ => none
  | d + 1, .node l r, k =>
      if k.testBit d then k5TrieGet d r k else k5TrieGet d l k
  | _ + 1, .leaf _, _ => none

private def k5TrieSet : ℕ → K5Trie → ℕ → ℕ × ℕ → K5Trie
  | 0, _, _, c => .leaf c
  | d + 1, .empty, k, c =>
      if k.testBit d then .node .empty (k5TrieSet d .empty k c)
      else .node (k5TrieSet d .empty k c) .empty
  | d + 1, .leaf _, k, c =>
      if k.testBit d then .node .empty (k5TrieSet d .empty k c)
      else .node (k5TrieSet d .empty k c) .empty
  | d + 1, .node l r, k, c =>
      if k.testBit d then .node l (k5TrieSet d r k c)
      else .node (k5TrieSet d l k c) r

private def k5BuildInitTrie (depth : ℕ) (cs : List K5CoreClause) : K5Trie :=
  let rec go (t : K5Trie) (cid : ℕ) : List K5CoreClause → K5Trie
    | [] => t
    | c :: rest => go (k5TrieSet depth t cid (k5ClauseMask c)) (cid + 1) rest
  go .empty 1 cs

private structure K5RupStep where
  cid : ℕ
  cPos : ℕ
  cNeg : ℕ
  hints : List ℕ

private def k5RupPropagate (depth : ℕ) (t : K5Trie) : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => false
  | fPos, fNeg, h :: hs =>
      match k5TrieGet depth t h with
      | none => false
      | some (cPos, cNeg) =>
          let rPos := cPos ^^^ (cPos &&& fPos)
          let rNeg := cNeg ^^^ (cNeg &&& fNeg)
          if rPos == 0 && rNeg == 0 then
            true
          else if rNeg == 0 && rPos != 0 && (rPos &&& (rPos - 1)) == 0 then
            k5RupPropagate depth t fPos (fNeg ||| rPos) hs
          else if rPos == 0 && rNeg != 0 && (rNeg &&& (rNeg - 1)) == 0 then
            k5RupPropagate depth t (fPos ||| rNeg) fNeg hs
          else
            false

private def k5CheckSteps (depth : ℕ) : K5Trie → List K5RupStep → Bool
  | _, [] => false
  | t, s :: ss =>
      if k5RupPropagate depth t s.cPos s.cNeg s.hints then
        if s.cPos == 0 && s.cNeg == 0 then
          true
        else
          k5CheckSteps depth (k5TrieSet depth t s.cid (s.cPos, s.cNeg)) ss
      else
        false

private def k5CheckCoreBitRup (depth : ℕ) (cs : List K5CoreClause) (steps : List K5RupStep) :
    Bool :=
  cs.all k5ValidClause && k5CheckSteps depth (k5BuildInitTrie depth cs) steps

private def k5SatBitClause (a : ℕ → Bool) (c : ℕ × ℕ) : Prop :=
  (∃ v, c.1.testBit v = true ∧ a v = true) ∨
  (∃ v, c.2.testBit v = true ∧ a v = false)

private def K5TrieSat (a : ℕ → Bool) : K5Trie → Prop
  | .empty => True
  | .leaf c => k5SatBitClause a c
  | .node l r => K5TrieSat a l ∧ K5TrieSat a r

private theorem k5TrieGet_sat {a : ℕ → Bool} {d : ℕ} {t : K5Trie} {k : ℕ} {c : ℕ × ℕ}
    (ht : K5TrieSat a t) (hget : k5TrieGet d t k = some c) : k5SatBitClause a c := by
  induction d generalizing t with
  | zero =>
    cases t with
    | empty => simp [k5TrieGet] at hget
    | leaf c' =>
      simp only [k5TrieGet, Option.some.injEq] at hget
      subst hget
      exact ht
    | node _ _ => simp [k5TrieGet] at hget
  | succ d ih =>
    cases t with
    | empty => simp [k5TrieGet] at hget
    | leaf _ => simp [k5TrieGet] at hget
    | node l r =>
      simp only [k5TrieGet] at hget
      split_ifs at hget
      · exact ih ht.2 hget
      · exact ih ht.1 hget

private theorem k5TrieSet_sat {a : ℕ → Bool} {d : ℕ} {t : K5Trie} {k : ℕ} {c : ℕ × ℕ}
    (ht : K5TrieSat a t) (hc : k5SatBitClause a c) : K5TrieSat a (k5TrieSet d t k c) := by
  induction d generalizing t with
  | zero =>
    simpa [k5TrieSet, K5TrieSat] using hc
  | succ d ih =>
    cases t with
    | empty =>
      simp only [k5TrieSet]
      split_ifs
      · exact ⟨trivial, ih trivial⟩
      · exact ⟨ih trivial, trivial⟩
    | leaf _ =>
      simp only [k5TrieSet]
      split_ifs
      · exact ⟨trivial, ih trivial⟩
      · exact ⟨ih trivial, trivial⟩
    | node l r =>
      simp only [k5TrieSet]
      split_ifs
      · exact ⟨ht.1, ih ht.2⟩
      · exact ⟨ih ht.1, ht.2⟩

private theorem k5TestBit_mask_diff (x y v : ℕ) :
    (x ^^^ (x &&& y)).testBit v = (x.testBit v && !y.testBit v) := by
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases x.testBit v <;> cases y.testBit v <;> rfl

private theorem k5TestBit_eq_false_of_odd_land_pred {n : ℕ}
    (h : n &&& (n - 1) = 0) (h0 : n.testBit 0 = true) (k : ℕ) :
    n.testBit (k + 1) = false := by
  have hodd : n % 2 = 1 := by
    have hb := Nat.testBit_zero n
    rw [h0] at hb
    rcases Nat.mod_two_eq_zero_or_one n with hm | hm
    · rw [hm] at hb; cases hb
    · exact hm
  have hdiv : (n - 1) / 2 = n / 2 := by omega
  have hbit := congrArg (fun x => x.testBit (k + 1)) h
  rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, hdiv, Nat.zero_testBit] at hbit
  rw [Nat.testBit_succ]
  cases h : (n / 2).testBit k <;> simp_all

private theorem k5TestBit_unique_of_land_pred_eq_zero {n : ℕ}
    (h : n &&& (n - 1) = 0) {v w : ℕ}
    (hv : n.testBit v = true) (hw : n.testBit w = true) : v = w := by
  induction v generalizing n w with
  | zero =>
    cases w with
    | zero => rfl
    | succ k =>
      have hf := k5TestBit_eq_false_of_odd_land_pred h hv k
      rw [hw] at hf
      exact Bool.noConfusion hf
  | succ v' ih =>
    cases w with
    | zero =>
      have hf := k5TestBit_eq_false_of_odd_land_pred h hw v'
      rw [hv] at hf
      exact Bool.noConfusion hf
    | succ w' =>
      have h0 : n.testBit 0 = false := by
        cases hb : n.testBit 0
        · rfl
        · have hf := k5TestBit_eq_false_of_odd_land_pred h hb v'
          rw [hv] at hf
          exact Bool.noConfusion hf
      have heven : n % 2 = 0 := by
        have hb := Nat.testBit_zero n
        rw [h0] at hb
        rcases Nat.mod_two_eq_zero_or_one n with hm | hm
        · exact hm
        · rw [hm] at hb; cases hb
      have hnpos : 0 < n := by
        by_contra hz
        have : n = 0 := by omega
        subst this
        simp at hv
      have hdiv_pred : (n - 1) / 2 = n / 2 - 1 := by omega
      have hland_half : (n / 2) &&& (n / 2 - 1) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro k
        have hbit := congrArg (fun x => x.testBit (k + 1)) h
        rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, hdiv_pred,
          Nat.zero_testBit] at hbit
        rw [Nat.testBit_and, Nat.zero_testBit]
        exact hbit
      rw [Nat.testBit_succ] at hv hw
      exact congrArg Nat.succ (ih hland_half hv hw)

private theorem k5RupPropagate_sound {a : ℕ → Bool} {depth : ℕ} {t : K5Trie}
    (ht : K5TrieSat a t) :
    ∀ {fPos fNeg : ℕ} {hints : List ℕ},
      (∀ v, fPos.testBit v = true → a v = false) →
      (∀ v, fNeg.testBit v = true → a v = true) →
      k5RupPropagate depth t fPos fNeg hints = true → False := by
  intro fPos fNeg hints
  induction hints generalizing fPos fNeg with
  | nil =>
    intro _ _ h
    simp [k5RupPropagate] at h
  | cons cid hs ih =>
    intro hfPos hfNeg hrup
    simp only [k5RupPropagate] at hrup
    cases hget : k5TrieGet depth t cid with
    | none =>
      rw [hget] at hrup
      exact Bool.noConfusion hrup
    | some c =>
      rw [hget] at hrup
      have hsat : k5SatBitClause a c := k5TrieGet_sat ht hget
      let rPos := c.1 ^^^ (c.1 &&& fPos)
      let rNeg := c.2 ^^^ (c.2 &&& fNeg)
      have hrPos_eq (v : ℕ) : rPos.testBit v = (c.1.testBit v && !fPos.testBit v) :=
        k5TestBit_mask_diff c.1 fPos v
      have hrNeg_eq (v : ℕ) : rNeg.testBit v = (c.2.testBit v && !fNeg.testBit v) :=
        k5TestBit_mask_diff c.2 fNeg v
      have hrem : (∃ v, rPos.testBit v = true ∧ a v = true) ∨
          (∃ v, rNeg.testBit v = true ∧ a v = false) := by
        rcases hsat with ⟨v, hv, hav⟩ | ⟨v, hv, hav⟩
        · left
          refine ⟨v, ?_, hav⟩
          rw [hrPos_eq, hv]
          cases hf : fPos.testBit v
          · rfl
          · have := hfPos v hf
            rw [hav] at this
            exact Bool.noConfusion this
        · right
          refine ⟨v, ?_, hav⟩
          rw [hrNeg_eq, hv]
          cases hf : fNeg.testBit v
          · rfl
          · have := hfNeg v hf
            rw [hav] at this
            exact Bool.noConfusion this
      dsimp only at hrup
      by_cases h1 : (rPos == 0 && rNeg == 0) = true
      · simp only [beq_iff_eq, Bool.and_eq_true] at h1
        rcases hrem with ⟨v, hv, _⟩ | ⟨v, hv, _⟩
        · rw [h1.1, Nat.zero_testBit] at hv
          exact Bool.noConfusion hv
        · rw [h1.2, Nat.zero_testBit] at hv
          exact Bool.noConfusion hv
      · change (if (rPos == 0 && rNeg == 0) = true then true
          else if (rNeg == 0 && rPos != 0 && (rPos &&& (rPos - 1)) == 0) = true then
            k5RupPropagate depth t fPos (fNeg ||| rPos) hs
          else if (rPos == 0 && rNeg != 0 && (rNeg &&& (rNeg - 1)) == 0) = true then
            k5RupPropagate depth t (fPos ||| rNeg) fNeg hs
          else false) = true at hrup
        rw [ite_eq_right h1] at hrup
        by_cases h2 : (rNeg == 0 && rPos != 0 && (rPos &&& (rPos - 1)) == 0) = true
        · rw [ite_eq_left h2] at hrup
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h2
          obtain ⟨⟨hrNeg0, _⟩, hpow⟩ := h2
          have hex : ∃ v, rPos.testBit v = true ∧ a v = true := by
            rcases hrem with hpos | ⟨v, hv, _⟩
            · exact hpos
            · rw [hrNeg0, Nat.zero_testBit] at hv
              exact Bool.noConfusion hv
          obtain ⟨v₀, hv₀, hav₀⟩ := hex
          refine ih hfPos ?_ hrup
          intro v hv
          rw [Nat.testBit_or, Bool.or_eq_true] at hv
          rcases hv with hv1 | hv2
          · exact hfNeg v hv1
          · have heq := k5TestBit_unique_of_land_pred_eq_zero hpow hv2 hv₀
            rw [heq]
            exact hav₀
        · rw [ite_eq_right h2] at hrup
          by_cases h3 : (rPos == 0 && rNeg != 0 && (rNeg &&& (rNeg - 1)) == 0) = true
          · rw [ite_eq_left h3] at hrup
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h3
            obtain ⟨⟨hrPos0, _⟩, hpow⟩ := h3
            have hex : ∃ v, rNeg.testBit v = true ∧ a v = false := by
              rcases hrem with ⟨v, hv, _⟩ | hneg
              · rw [hrPos0, Nat.zero_testBit] at hv
                exact Bool.noConfusion hv
              · exact hneg
            obtain ⟨v₀, hv₀, hav₀⟩ := hex
            refine ih ?_ hfNeg hrup
            intro v hv
            rw [Nat.testBit_or, Bool.or_eq_true] at hv
            rcases hv with hv1 | hv2
            · exact hfPos v hv1
            · have heq := k5TestBit_unique_of_land_pred_eq_zero hpow hv2 hv₀
              rw [heq]
              exact hav₀
          · rw [ite_eq_right h3] at hrup
            exact Bool.noConfusion hrup

private theorem k5Rup_implies_sat {a : ℕ → Bool} {depth : ℕ} {t : K5Trie}
    (ht : K5TrieSat a t) {cPos cNeg : ℕ} {hints : List ℕ}
    (hrup : k5RupPropagate depth t cPos cNeg hints = true) :
    k5SatBitClause a (cPos, cNeg) := by
  by_contra hnsat
  refine k5RupPropagate_sound ht ?_ ?_ hrup
  · intro v hv
    cases hav : a v
    · rfl
    · exfalso
      exact hnsat (Or.inl ⟨v, hv, hav⟩)
  · intro v hv
    cases hav : a v
    · exfalso
      exact hnsat (Or.inr ⟨v, hv, hav⟩)
    · rfl

private theorem k5CheckSteps_sound {a : ℕ → Bool} {depth : ℕ} :
    ∀ {t : K5Trie} {steps : List K5RupStep},
      K5TrieSat a t → k5CheckSteps depth t steps = true → False := by
  intro t steps
  induction steps generalizing t with
  | nil =>
    intro _ h
    simp [k5CheckSteps] at h
  | cons s ss ih =>
    intro ht hcheck
    simp only [k5CheckSteps] at hcheck
    split_ifs at hcheck with hrup hempty
    · have hsat := k5Rup_implies_sat ht hrup
      simp only [Bool.and_eq_true, beq_iff_eq] at hempty
      rcases hsat with ⟨v, hv, _⟩ | ⟨v, hv, _⟩
      · rw [hempty.1, Nat.zero_testBit] at hv
        exact Bool.noConfusion hv
      · rw [hempty.2, Nat.zero_testBit] at hv
        exact Bool.noConfusion hv
    · have hsat := k5Rup_implies_sat ht hrup
      exact ih (k5TrieSet_sat ht hsat) hcheck

/-! ### Semantic bridge from `antipodalForcedRed r₀ r₈` + `¬HasRedNM · 5` to `K5TrieSat` -/

private def decFin (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Fin 16) (i : Fin 10) : Fin 16 :=
  match i with
  | ⟨0, _⟩ => v0 | ⟨1, _⟩ => v1 | ⟨2, _⟩ => v2 | ⟨3, _⟩ => v3 | ⟨4, _⟩ => v4
  | ⟨5, _⟩ => v5 | ⟨6, _⟩ => v6 | ⟨7, _⟩ => v7 | ⟨8, _⟩ => v8 | ⟨9, _⟩ => v9

private theorem isCyclicOrdered_decFin
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : ℕ}
    (h : isCyclic10Nat v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 = true) :
    ∃ hv : v0 < 16 ∧ v1 < 16 ∧ v2 < 16 ∧ v3 < 16 ∧ v4 < 16 ∧
           v5 < 16 ∧ v6 < 16 ∧ v7 < 16 ∧ v8 < 16 ∧ v9 < 16,
      IsCyclicOrdered (decFin ⟨v0, hv.1⟩ ⟨v1, hv.2.1⟩ ⟨v2, hv.2.2.1⟩ ⟨v3, hv.2.2.2.1⟩
        ⟨v4, hv.2.2.2.2.1⟩ ⟨v5, hv.2.2.2.2.2.1⟩ ⟨v6, hv.2.2.2.2.2.2.1⟩
        ⟨v7, hv.2.2.2.2.2.2.2.1⟩ ⟨v8, hv.2.2.2.2.2.2.2.2.1⟩ ⟨v9, hv.2.2.2.2.2.2.2.2.2⟩) := by
  unfold isCyclic10Nat at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9⟩ := h
  refine ⟨⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, ⟨by decide, ?_⟩⟩
  have hd0 : (v0 + 16 - v0) % 16 = 0 := by
    rw [show v0 + 16 - v0 = 16 by omega]
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  change cyclicDist ⟨v0, h0⟩ (decFin _ _ _ _ _ _ _ _ _ _ i.castSucc) <
    cyclicDist ⟨v0, h0⟩ (decFin _ _ _ _ _ _ _ _ _ _ i.succ)
  match i with
  | ⟨0, _⟩ => simpa [decFin, cyclicDist, hd0] using hd1
  | ⟨1, _⟩ => simpa [decFin, cyclicDist] using hd2
  | ⟨2, _⟩ => simpa [decFin, cyclicDist] using hd3
  | ⟨3, _⟩ => simpa [decFin, cyclicDist] using hd4
  | ⟨4, _⟩ => simpa [decFin, cyclicDist] using hd5
  | ⟨5, _⟩ => simpa [decFin, cyclicDist] using hd6
  | ⟨6, _⟩ => simpa [decFin, cyclicDist] using hd7
  | ⟨7, _⟩ => simpa [decFin, cyclicDist] using hd8
  | ⟨8, _⟩ => simpa [decFin, cyclicDist] using hd9

private def k5Assign (G : SimpleGraph (Fin 16)) [DecidableRel G.Adj]
    (r₀ r₈ : Fin 16 → Fin 3) (x : ℕ) : Bool :=
  if x < 256 then
    let u := x / 16
    let v := x % 16
    if hu : u < 16 then
      if hv : v < 16 then decide (G.Adj ⟨u, hu⟩ ⟨v, hv⟩) else false
    else false
  else if x < 304 then
    let y := x - 256
    let v := y / 3
    let q := y % 3
    if hv : v < 16 then decide ((r₀ ⟨v, hv⟩).val = q) else false
  else if x < 352 then
    let y := x - 304
    let v := y / 3
    let q := y % 3
    if hv : v < 16 then decide ((r₈ ⟨v, hv⟩).val = q) else false
  else false

private theorem k5Assign_eVar (G : SimpleGraph (Fin 16)) [DecidableRel G.Adj]
    (r₀ r₈ : Fin 16 → Fin 3) {u v : ℕ} (hu : u < 16) (hv : v < 16) :
    k5Assign G r₀ r₈ (k5EVar u v) = decide (G.Adj ⟨u, hu⟩ ⟨v, hv⟩) := by
  unfold k5EVar
  split_ifs with hlt
  · have h1 : u * 16 + v < 256 := by omega
    have hdiv : (u * 16 + v) / 16 = u := by omega
    have hmod : (u * 16 + v) % 16 = v := by omega
    unfold k5Assign
    simp only [h1, ↓reduceIte, hdiv, hmod, hu, hv, dite_eq_left]
  · have h1 : v * 16 + u < 256 := by omega
    have hdiv : (v * 16 + u) / 16 = v := by omega
    have hmod : (v * 16 + u) % 16 = u := by omega
    unfold k5Assign
    simp only [h1, ↓reduceIte, hdiv, hmod, hv, hu, dite_eq_left]
    by_cases hadj : G.Adj ⟨u, hu⟩ ⟨v, hv⟩
    · simp [hadj, hadj.symm]
    · have hna : ¬ G.Adj ⟨v, hv⟩ ⟨u, hu⟩ := fun h => hadj h.symm
      simp [hadj, hna]

private theorem k5Assign_r0Var (G : SimpleGraph (Fin 16)) [DecidableRel G.Adj]
    (r₀ r₈ : Fin 16 → Fin 3) {v q : ℕ} (hv : v < 16) (hq : q < 3) :
    k5Assign G r₀ r₈ (k5R0Var v q) = decide ((r₀ ⟨v, hv⟩).val = q) := by
  have hge : ¬ (256 + v * 3 + q < 256) := by omega
  have hlt : 256 + v * 3 + q < 304 := by omega
  have hsub : 256 + v * 3 + q - 256 = v * 3 + q := by omega
  have hdiv : (v * 3 + q) / 3 = v := by omega
  have hmod : (v * 3 + q) % 3 = q := by omega
  unfold k5Assign k5R0Var
  simp only [hge, ↓reduceIte, hlt, hsub, hdiv, hmod, hv, dite_eq_left]

private theorem k5Assign_r8Var (G : SimpleGraph (Fin 16)) [DecidableRel G.Adj]
    (r₀ r₈ : Fin 16 → Fin 3) {v q : ℕ} (hv : v < 16) (hq : q < 3) :
    k5Assign G r₀ r₈ (k5R8Var v q) = decide ((r₈ ⟨v, hv⟩).val = q) := by
  have hge1 : ¬ (304 + v * 3 + q < 256) := by omega
  have hge2 : ¬ (304 + v * 3 + q < 304) := by omega
  have hlt : 304 + v * 3 + q < 352 := by omega
  have hsub : 304 + v * 3 + q - 304 = v * 3 + q := by omega
  have hdiv : (v * 3 + q) / 3 = v := by omega
  have hmod : (v * 3 + q) % 3 = q := by omega
  unfold k5Assign k5R8Var
  simp only [hge1, hge2, ↓reduceIte, hlt, hsub, hdiv, hmod, hv, dite_eq_left]

private theorem k5Foldl_mask_mono_pos (ls : List (ℕ × Bool)) (acc : ℕ × ℕ) (v : ℕ)
    (h : acc.1.testBit v = true) :
    (ls.foldl
      (fun a lit => if lit.2 then (a.1 ||| (1 <<< lit.1), a.2)
                    else (a.1, a.2 ||| (1 <<< lit.1))) acc).1.testBit v = true := by
  induction ls generalizing acc with
  | nil => exact h
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    split_ifs
    · exact ih _ (by rw [Nat.testBit_or, h]; rfl)
    · exact ih _ h

private theorem k5Foldl_mask_mono_neg (ls : List (ℕ × Bool)) (acc : ℕ × ℕ) (v : ℕ)
    (h : acc.2.testBit v = true) :
    (ls.foldl
      (fun a lit => if lit.2 then (a.1 ||| (1 <<< lit.1), a.2)
                    else (a.1, a.2 ||| (1 <<< lit.1))) acc).2.testBit v = true := by
  induction ls generalizing acc with
  | nil => exact h
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    split_ifs
    · exact ih _ h
    · exact ih _ (by rw [Nat.testBit_or, h]; rfl)

private theorem k5SatBitClause_of_mem_lits {a : ℕ → Bool} {ls : List (ℕ × Bool)}
    {lit : ℕ × Bool} (hmem : lit ∈ ls) (heval : a lit.1 = lit.2) :
    k5SatBitClause a (k5LitsToMask ls) := by
  have hgen : ∀ acc : ℕ × ℕ,
      k5SatBitClause a (ls.foldl
        (fun ac l => if l.2 then (ac.1 ||| (1 <<< l.1), ac.2)
                     else (ac.1, ac.2 ||| (1 <<< l.1))) acc) := by
    induction ls with
    | nil => cases hmem
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [List.mem_cons] at hmem
      rcases hmem with rfl | htl
      · cases hpol : lit.2
        · simp only [Bool.false_eq_true, ↓reduceIte]
          right
          refine ⟨lit.1, ?_, by rw [heval, hpol]⟩
          exact k5Foldl_mask_mono_neg tl _ lit.1
            (by rw [Nat.testBit_or, Nat.testBit_shiftLeft]; simp)
        · simp only [↓reduceIte]
          left
          refine ⟨lit.1, ?_, by rw [heval, hpol]⟩
          exact k5Foldl_mask_mono_pos tl _ lit.1
            (by rw [Nat.testBit_or, Nat.testBit_shiftLeft]; simp)
      · exact ih htl _
  exact hgen (0, 0)

private theorem k5SatBitClause_clauseMask {r₀ r₈ : Fin 16 → Fin 3}
    [DecidableRel (antipodalForcedRed r₀ r₈).Adj]
    (hno : ¬ HasRedNM (antipodalForcedRed r₀ r₈) 5)
    {c : K5CoreClause} (hvalid : k5ValidClause c = true) :
    k5SatBitClause (k5Assign (antipodalForcedRed r₀ r₈) r₀ r₈) (k5ClauseMask c) := by
  unfold k5ClauseMask
  cases c with
  | r0ALO v =>
    simp only [k5ValidClause, decide_eq_true_eq] at hvalid
    have hq := (r₀ ⟨v, hvalid⟩).isLt
    match hval : (r₀ ⟨v, hvalid⟩).val with
    | 0 =>
      apply k5SatBitClause_of_mem_lits (lit := (k5R0Var v 0, true))
      · simp [k5ToCNFLits]
      · rw [k5Assign_r0Var _ r₀ r₈ hvalid (by decide : 0 < 3)]; simp [hval]
    | 1 =>
      apply k5SatBitClause_of_mem_lits (lit := (k5R0Var v 1, true))
      · simp [k5ToCNFLits]
      · rw [k5Assign_r0Var _ r₀ r₈ hvalid (by decide : 1 < 3)]; simp [hval]
    | 2 =>
      apply k5SatBitClause_of_mem_lits (lit := (k5R0Var v 2, true))
      · simp [k5ToCNFLits]
      · rw [k5Assign_r0Var _ r₀ r₈ hvalid (by decide : 2 < 3)]; simp [hval]
    | n + 3 => omega
  | r8ALO v =>
    simp only [k5ValidClause, decide_eq_true_eq] at hvalid
    have hq := (r₈ ⟨v, hvalid⟩).isLt
    match hval : (r₈ ⟨v, hvalid⟩).val with
    | 0 =>
      apply k5SatBitClause_of_mem_lits (lit := (k5R8Var v 0, true))
      · simp [k5ToCNFLits]
      · rw [k5Assign_r8Var _ r₀ r₈ hvalid (by decide : 0 < 3)]; simp [hval]
    | 1 =>
      apply k5SatBitClause_of_mem_lits (lit := (k5R8Var v 1, true))
      · simp [k5ToCNFLits]
      · rw [k5Assign_r8Var _ r₀ r₈ hvalid (by decide : 1 < 3)]; simp [hval]
    | 2 =>
      apply k5SatBitClause_of_mem_lits (lit := (k5R8Var v 2, true))
      · simp [k5ToCNFLits]
      · rw [k5Assign_r8Var _ r₀ r₈ hvalid (by decide : 2 < 3)]; simp [hval]
    | n + 3 => omega
  | r0Inv u v p q =>
    simp only [k5ValidClause, decide_eq_true_eq] at hvalid
    obtain ⟨huv, hv, hqp, hp⟩ := hvalid
    have hu : u < 16 := by omega
    have hq : q < 3 := by omega
    by_cases hup : (r₀ ⟨u, hu⟩).val = p
    · by_cases hvq : (r₀ ⟨v, hv⟩).val = q
      · apply k5SatBitClause_of_mem_lits (lit := (k5EVar u v, true))
        · simp [k5ToCNFLits]
        · rw [k5Assign_eVar _ r₀ r₈ hu hv, decide_eq_true_eq]
          refine ⟨fun h => by have := congrArg Fin.val h; simp at this; omega, Or.inl ⟨?_, ?_⟩⟩
          · unfold cyclicDist
            simp only
            rw [show u + 16 - 0 = u + 16 by omega, show v + 16 - 0 = v + 16 by omega,
              Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv]
            exact huv
          · show (r₀ ⟨v, hv⟩).val ≤ (r₀ ⟨u, hu⟩).val
            omega
      · apply k5SatBitClause_of_mem_lits (lit := (k5R0Var v q, false))
        · simp [k5ToCNFLits]
        · rw [k5Assign_r0Var _ r₀ r₈ hv hq]; simp [hvq]
    · apply k5SatBitClause_of_mem_lits (lit := (k5R0Var u p, false))
      · simp [k5ToCNFLits]
      · rw [k5Assign_r0Var _ r₀ r₈ hu hp]; simp [hup]
  | r8Inv u v p q =>
    simp only [k5ValidClause, decide_eq_true_eq] at hvalid
    obtain ⟨hu, hv, hd8, hqp, hp⟩ := hvalid
    have hq : q < 3 := by omega
    by_cases hup : (r₈ ⟨u, hu⟩).val = p
    · by_cases hvq : (r₈ ⟨v, hv⟩).val = q
      · apply k5SatBitClause_of_mem_lits (lit := (k5EVar u v, true))
        · simp [k5ToCNFLits]
        · rw [k5Assign_eVar _ r₀ r₈ hu hv, decide_eq_true_eq]
          refine ⟨fun h => by have := congrArg Fin.val h; simp at this; omega,
            Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))⟩
          · exact hd8
          · show (r₈ ⟨v, hv⟩).val ≤ (r₈ ⟨u, hu⟩).val
            omega
      · apply k5SatBitClause_of_mem_lits (lit := (k5R8Var v q, false))
        · simp [k5ToCNFLits]
        · rw [k5Assign_r8Var _ r₀ r₈ hv hq]; simp [hvq]
    · apply k5SatBitClause_of_mem_lits (lit := (k5R8Var u p, false))
      · simp [k5ToCNFLits]
      · rw [k5Assign_r8Var _ r₀ r₈ hu hp]; simp [hup]
  | nmForbid v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 =>
    obtain ⟨⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, hord⟩ := isCyclicOrdered_decFin hvalid
    by_cases he0 : (antipodalForcedRed r₀ r₈).Adj ⟨v0, h0⟩ ⟨v9, h9⟩
    · by_cases he1 : (antipodalForcedRed r₀ r₈).Adj ⟨v1, h1⟩ ⟨v8, h8⟩
      · by_cases he2 : (antipodalForcedRed r₀ r₈).Adj ⟨v2, h2⟩ ⟨v7, h7⟩
        · by_cases he3 : (antipodalForcedRed r₀ r₈).Adj ⟨v3, h3⟩ ⟨v6, h6⟩
          · by_cases he4 : (antipodalForcedRed r₀ r₈).Adj ⟨v4, h4⟩ ⟨v5, h5⟩
            · exfalso
              apply hno
              refine ⟨decFin ⟨v0, h0⟩ ⟨v1, h1⟩ ⟨v2, h2⟩ ⟨v3, h3⟩ ⟨v4, h4⟩
                ⟨v5, h5⟩ ⟨v6, h6⟩ ⟨v7, h7⟩ ⟨v8, h8⟩ ⟨v9, h9⟩, hord, ?_⟩
              intro i
              match i with
              | ⟨0, _⟩ => exact he0
              | ⟨1, _⟩ => exact he1
              | ⟨2, _⟩ => exact he2
              | ⟨3, _⟩ => exact he3
              | ⟨4, _⟩ => exact he4
            · apply k5SatBitClause_of_mem_lits (lit := (k5EVar v4 v5, false))
              · simp [k5ToCNFLits]
              · rw [k5Assign_eVar _ r₀ r₈ h4 h5]; simp [he4]
          · apply k5SatBitClause_of_mem_lits (lit := (k5EVar v3 v6, false))
            · simp [k5ToCNFLits]
            · rw [k5Assign_eVar _ r₀ r₈ h3 h6]; simp [he3]
        · apply k5SatBitClause_of_mem_lits (lit := (k5EVar v2 v7, false))
          · simp [k5ToCNFLits]
          · rw [k5Assign_eVar _ r₀ r₈ h2 h7]; simp [he2]
      · apply k5SatBitClause_of_mem_lits (lit := (k5EVar v1 v8, false))
        · simp [k5ToCNFLits]
        · rw [k5Assign_eVar _ r₀ r₈ h1 h8]; simp [he1]
    · apply k5SatBitClause_of_mem_lits (lit := (k5EVar v0 v9, false))
      · simp [k5ToCNFLits]
      · rw [k5Assign_eVar _ r₀ r₈ h0 h9]; simp [he0]

private theorem k5BuildInitTrie_sat {a : ℕ → Bool} {depth : ℕ}
    {cs : List K5CoreClause} (hsat : ∀ c ∈ cs, k5SatBitClause a (k5ClauseMask c)) :
    K5TrieSat a (k5BuildInitTrie depth cs) := by
  have hgo : ∀ (t : K5Trie) (cid : ℕ) (xs : List K5CoreClause),
      K5TrieSat a t → (∀ c ∈ xs, k5SatBitClause a (k5ClauseMask c)) →
      K5TrieSat a (k5BuildInitTrie.go depth t cid xs) := by
    intro t cid xs
    induction xs generalizing t cid with
    | nil =>
      intro ht _
      exact ht
    | cons hd tl ih =>
      intro ht hxs
      exact ih _ (cid + 1)
        (k5TrieSet_sat ht (hxs hd (List.mem_cons_self ..)))
        (fun c hc => hxs c (List.mem_cons_of_mem hd hc))
  exact hgo .empty 1 cs trivial hsat

private theorem antipodal_five_four_of_bitRup {depth : ℕ}
    (cs : List K5CoreClause) (steps : List K5RupStep)
    (hcheck : k5CheckCoreBitRup depth cs steps = true)
    (r₀ r₈ : Fin 16 → Fin 3) :
    HasRedNM (antipodalForcedRed r₀ r₈) 5 := by
  classical
  by_contra hno
  simp only [k5CheckCoreBitRup, Bool.and_eq_true, List.all_eq_true] at hcheck
  obtain ⟨hvalid, hrup⟩ := hcheck
  have ht : K5TrieSat (k5Assign (antipodalForcedRed r₀ r₈) r₀ r₈) (k5BuildInitTrie depth cs) :=
    k5BuildInitTrie_sat (fun c hc => k5SatBitClause_clauseMask hno (hvalid c hc))
  exact k5CheckSteps_sound ht hrup


/-! ### Kernel-certified proof of UpperBound 5 4 and IsExactRamseyNumber 5 4 16 -/

private def k5L4Clauses_0 : List K5CoreClause := [
  .r0ALO 0,
  .r8ALO 0,
  .r8ALO 1,
  .r0ALO 2,
  .r8ALO 2,
  .r8ALO 3,
  .r8ALO 4,
  .r0ALO 5,
  .r8ALO 5,
  .r8ALO 6,
  .r8ALO 7,
  .r0ALO 8,
  .r8ALO 8,
  .r0ALO 9,
  .r8ALO 9,
  .r0ALO 10,
  .r8ALO 10,
  .r0ALO 11,
  .r8ALO 11,
  .r8ALO 12,
  .r0ALO 13,
  .r8ALO 13,
  .r0ALO 14,
  .r8ALO 14,
  .r8ALO 15,
  .r0Inv 0 5 0 0,
  .r0Inv 0 5 1 0,
  .r0Inv 0 5 1 1,
  .r0Inv 0 5 2 0,
  .r0Inv 0 5 2 1,
  .r0Inv 0 8 0 0,
  .r0Inv 0 9 0 0,
  .r0Inv 2 5 0 0,
  .r0Inv 2 5 1 0,
  .r0Inv 2 5 2 0,
  .r0Inv 5 8 1 0,
  .r0Inv 5 8 1 1,
  .r0Inv 5 8 2 0,
  .r0Inv 5 8 2 1,
  .r0Inv 5 8 2 2,
  .r0Inv 5 9 1 0,
  .r0Inv 5 9 1 1,
  .r0Inv 5 10 1 0,
  .r0Inv 5 10 1 1,
  .r0Inv 5 11 1 0,
  .r0Inv 5 11 1 1,
  .r0Inv 5 13 1 0,
  .r0Inv 5 13 1 1,
  .r0Inv 5 14 1 0,
  .r0Inv 5 14 1 1,
  .r0Inv 8 11 2 2,
  .r0Inv 9 10 2 2,
  .r0Inv 9 13 2 2,
  .r0Inv 9 14 2 2,
  .r8Inv 8 9 0 0,
  .r8Inv 8 9 1 0,
  .r8Inv 8 9 1 1,
  .r8Inv 8 9 2 0,
  .r8Inv 8 9 2 1,
  .r8Inv 8 10 0 0,
  .r8Inv 8 11 0 0,
  .r8Inv 8 11 1 0,
  .r8Inv 8 11 1 1,
  .r8Inv 8 11 2 0,
  .r8Inv 8 11 2 1,
  .r8Inv 8 11 2 2,
  .r8Inv 8 12 0 0,
  .r8Inv 8 12 1 0,
  .r8Inv 8 12 1 1,
  .r8Inv 8 12 2 0,
  .r8Inv 8 12 2 1,
  .r8Inv 8 13 0 0,
  .r8Inv 8 13 1 0,
  .r8Inv 8 13 1 1,
  .r8Inv 8 13 2 0,
  .r8Inv 8 14 0 0,
  .r8Inv 8 14 1 0,
  .r8Inv 8 14 1 1,
  .r8Inv 8 14 2 0,
  .r8Inv 8 14 2 1
]

private def k5L4Clauses_1 : List K5CoreClause := [
  .r8Inv 8 15 0 0,
  .r8Inv 8 15 1 0,
  .r8Inv 8 15 1 1,
  .r8Inv 8 0 0 0,
  .r8Inv 8 0 1 0,
  .r8Inv 8 0 1 1,
  .r8Inv 8 0 2 0,
  .r8Inv 8 0 2 1,
  .r8Inv 8 0 2 2,
  .r8Inv 8 1 0 0,
  .r8Inv 8 1 1 0,
  .r8Inv 8 1 1 1,
  .r8Inv 8 1 2 0,
  .r8Inv 8 1 2 1,
  .r8Inv 8 1 2 2,
  .r8Inv 8 2 0 0,
  .r8Inv 8 2 1 0,
  .r8Inv 8 2 1 1,
  .r8Inv 8 2 2 0,
  .r8Inv 8 2 2 1,
  .r8Inv 8 3 0 0,
  .r8Inv 8 3 1 0,
  .r8Inv 8 3 1 1,
  .r8Inv 8 3 2 0,
  .r8Inv 8 3 2 1,
  .r8Inv 8 3 2 2,
  .r8Inv 8 4 0 0,
  .r8Inv 8 4 1 0,
  .r8Inv 8 4 1 1,
  .r8Inv 8 4 2 1,
  .r8Inv 8 4 2 2,
  .r8Inv 8 5 0 0,
  .r8Inv 8 5 1 1,
  .r8Inv 8 5 2 1,
  .r8Inv 8 5 2 2,
  .r8Inv 8 6 0 0,
  .r8Inv 9 10 0 0,
  .r8Inv 9 10 1 0,
  .r8Inv 9 10 1 1,
  .r8Inv 9 10 2 0,
  .r8Inv 9 10 2 1,
  .r8Inv 9 10 2 2,
  .r8Inv 9 11 0 0,
  .r8Inv 9 11 1 0,
  .r8Inv 9 11 1 1,
  .r8Inv 9 12 0 0,
  .r8Inv 9 12 1 0,
  .r8Inv 9 12 2 0,
  .r8Inv 9 13 0 0,
  .r8Inv 9 13 1 0,
  .r8Inv 9 13 1 1,
  .r8Inv 9 13 2 0,
  .r8Inv 9 13 2 1,
  .r8Inv 9 14 0 0,
  .r8Inv 9 14 1 0,
  .r8Inv 9 14 1 1,
  .r8Inv 9 14 2 0,
  .r8Inv 9 14 2 1,
  .r8Inv 9 15 0 0,
  .r8Inv 9 15 1 0,
  .r8Inv 9 15 1 1,
  .r8Inv 9 15 2 0,
  .r8Inv 9 15 2 1,
  .r8Inv 9 15 2 2,
  .r8Inv 9 0 0 0,
  .r8Inv 9 0 1 0,
  .r8Inv 9 0 1 1,
  .r8Inv 9 0 2 0,
  .r8Inv 9 0 2 1,
  .r8Inv 9 0 2 2,
  .r8Inv 9 1 0 0,
  .r8Inv 9 1 1 0,
  .r8Inv 9 1 1 1,
  .r8Inv 9 1 2 0,
  .r8Inv 9 1 2 1,
  .r8Inv 9 2 0 0,
  .r8Inv 9 2 1 1,
  .r8Inv 9 2 2 2,
  .r8Inv 9 3 0 0,
  .r8Inv 9 3 1 1
]

private def k5L4Clauses_2 : List K5CoreClause := [
  .r8Inv 9 3 2 0,
  .r8Inv 9 3 2 1,
  .r8Inv 9 3 2 2,
  .r8Inv 9 4 0 0,
  .r8Inv 9 4 1 0,
  .r8Inv 9 4 1 1,
  .r8Inv 9 4 2 0,
  .r8Inv 9 4 2 1,
  .r8Inv 9 4 2 2,
  .r8Inv 9 5 1 1,
  .r8Inv 9 5 2 2,
  .r8Inv 9 6 1 0,
  .r8Inv 9 6 1 1,
  .r8Inv 9 6 2 1,
  .r8Inv 9 7 0 0,
  .r8Inv 9 7 1 0,
  .r8Inv 9 7 1 1,
  .r8Inv 9 7 2 0,
  .r8Inv 9 7 2 1,
  .r8Inv 9 7 2 2,
  .r8Inv 10 11 0 0,
  .r8Inv 10 11 1 0,
  .r8Inv 10 11 1 1,
  .r8Inv 10 11 2 0,
  .r8Inv 10 11 2 1,
  .r8Inv 10 11 2 2,
  .r8Inv 10 12 0 0,
  .r8Inv 10 12 1 0,
  .r8Inv 10 12 1 1,
  .r8Inv 10 13 0 0,
  .r8Inv 10 13 1 0,
  .r8Inv 10 13 1 1,
  .r8Inv 10 13 2 0,
  .r8Inv 10 13 2 1,
  .r8Inv 10 13 2 2,
  .r8Inv 10 14 0 0,
  .r8Inv 10 14 1 0,
  .r8Inv 10 14 1 1,
  .r8Inv 10 14 2 0,
  .r8Inv 10 14 2 1,
  .r8Inv 10 14 2 2,
  .r8Inv 10 15 0 0,
  .r8Inv 10 15 1 0,
  .r8Inv 10 15 1 1,
  .r8Inv 10 15 2 0,
  .r8Inv 10 15 2 1,
  .r8Inv 10 0 0 0,
  .r8Inv 10 0 1 0,
  .r8Inv 10 0 1 1,
  .r8Inv 10 0 2 0,
  .r8Inv 10 0 2 1,
  .r8Inv 10 0 2 2,
  .r8Inv 10 1 0 0,
  .r8Inv 10 1 1 0,
  .r8Inv 10 1 1 1,
  .r8Inv 10 1 2 0,
  .r8Inv 10 1 2 1,
  .r8Inv 10 1 2 2,
  .r8Inv 10 2 0 0,
  .r8Inv 10 2 1 0,
  .r8Inv 10 2 1 1,
  .r8Inv 10 2 2 1,
  .r8Inv 10 2 2 2,
  .r8Inv 10 3 0 0,
  .r8Inv 10 3 1 0,
  .r8Inv 10 3 1 1,
  .r8Inv 10 3 2 1,
  .r8Inv 10 3 2 2,
  .r8Inv 10 4 1 0,
  .r8Inv 10 4 1 1,
  .r8Inv 10 4 2 1,
  .r8Inv 10 5 0 0,
  .r8Inv 10 5 1 0,
  .r8Inv 10 5 1 1,
  .r8Inv 10 5 2 0,
  .r8Inv 10 5 2 1,
  .r8Inv 10 5 2 2,
  .r8Inv 10 6 1 0,
  .r8Inv 10 6 1 1,
  .r8Inv 10 6 2 1
]

private def k5L4Clauses_3 : List K5CoreClause := [
  .r8Inv 10 6 2 2,
  .r8Inv 10 7 0 0,
  .r8Inv 10 7 1 0,
  .r8Inv 10 7 1 1,
  .r8Inv 10 7 2 2,
  .r8Inv 11 12 0 0,
  .r8Inv 11 12 1 0,
  .r8Inv 11 12 1 1,
  .r8Inv 11 12 2 0,
  .r8Inv 11 12 2 1,
  .r8Inv 11 12 2 2,
  .r8Inv 11 13 0 0,
  .r8Inv 11 13 1 0,
  .r8Inv 11 13 1 1,
  .r8Inv 11 13 2 2,
  .r8Inv 11 14 0 0,
  .r8Inv 11 14 1 0,
  .r8Inv 11 14 1 1,
  .r8Inv 11 14 2 0,
  .r8Inv 11 14 2 1,
  .r8Inv 11 15 0 0,
  .r8Inv 11 15 1 0,
  .r8Inv 11 15 1 1,
  .r8Inv 11 15 2 0,
  .r8Inv 11 15 2 1,
  .r8Inv 11 15 2 2,
  .r8Inv 11 0 0 0,
  .r8Inv 11 0 1 0,
  .r8Inv 11 0 1 1,
  .r8Inv 11 0 2 0,
  .r8Inv 11 0 2 1,
  .r8Inv 11 0 2 2,
  .r8Inv 11 1 0 0,
  .r8Inv 11 1 1 0,
  .r8Inv 11 1 1 1,
  .r8Inv 11 1 2 0,
  .r8Inv 11 1 2 1,
  .r8Inv 11 1 2 2,
  .r8Inv 11 2 0 0,
  .r8Inv 11 2 1 1,
  .r8Inv 11 2 2 0,
  .r8Inv 11 2 2 1,
  .r8Inv 11 2 2 2,
  .r8Inv 11 3 0 0,
  .r8Inv 11 3 1 0,
  .r8Inv 11 3 1 1,
  .r8Inv 11 3 2 1,
  .r8Inv 11 3 2 2,
  .r8Inv 11 4 0 0,
  .r8Inv 11 4 1 0,
  .r8Inv 11 4 1 1,
  .r8Inv 11 4 2 0,
  .r8Inv 11 4 2 1,
  .r8Inv 11 4 2 2,
  .r8Inv 11 5 0 0,
  .r8Inv 11 5 1 0,
  .r8Inv 11 5 1 1,
  .r8Inv 11 5 2 1,
  .r8Inv 11 5 2 2,
  .r8Inv 11 6 0 0,
  .r8Inv 11 6 1 0,
  .r8Inv 11 6 1 1,
  .r8Inv 11 6 2 0,
  .r8Inv 11 6 2 1,
  .r8Inv 11 6 2 2,
  .r8Inv 11 7 1 0,
  .r8Inv 11 7 1 1,
  .r8Inv 11 7 2 2,
  .r8Inv 12 13 0 0,
  .r8Inv 12 13 1 0,
  .r8Inv 12 13 1 1,
  .r8Inv 12 13 2 0,
  .r8Inv 12 13 2 1,
  .r8Inv 12 14 0 0,
  .r8Inv 12 14 1 0,
  .r8Inv 12 14 1 1,
  .r8Inv 12 15 0 0,
  .r8Inv 12 15 1 0,
  .r8Inv 12 15 1 1,
  .r8Inv 12 15 2 0
]

private def k5L4Clauses_4 : List K5CoreClause := [
  .r8Inv 12 15 2 1,
  .r8Inv 12 15 2 2,
  .r8Inv 12 0 0 0,
  .r8Inv 12 0 1 0,
  .r8Inv 12 0 1 1,
  .r8Inv 12 0 2 1,
  .r8Inv 12 1 0 0,
  .r8Inv 12 1 1 0,
  .r8Inv 12 1 1 1,
  .r8Inv 12 1 2 1,
  .r8Inv 12 2 0 0,
  .r8Inv 12 2 1 0,
  .r8Inv 12 2 1 1,
  .r8Inv 12 2 2 1,
  .r8Inv 12 2 2 2,
  .r8Inv 12 3 0 0,
  .r8Inv 12 3 1 0,
  .r8Inv 12 3 1 1,
  .r8Inv 12 3 2 0,
  .r8Inv 12 3 2 1,
  .r8Inv 12 3 2 2,
  .r8Inv 12 4 0 0,
  .r8Inv 12 4 1 0,
  .r8Inv 12 4 1 1,
  .r8Inv 12 4 2 0,
  .r8Inv 12 4 2 1,
  .r8Inv 12 4 2 2,
  .r8Inv 12 5 1 0,
  .r8Inv 12 5 1 1,
  .r8Inv 12 5 2 0,
  .r8Inv 12 5 2 1,
  .r8Inv 12 5 2 2,
  .r8Inv 12 6 1 0,
  .r8Inv 12 6 1 1,
  .r8Inv 12 6 2 2,
  .r8Inv 12 7 0 0,
  .r8Inv 12 7 1 0,
  .r8Inv 12 7 1 1,
  .r8Inv 12 7 2 0,
  .r8Inv 12 7 2 1,
  .r8Inv 12 7 2 2,
  .r8Inv 13 14 0 0,
  .r8Inv 13 14 1 0,
  .r8Inv 13 14 1 1,
  .r8Inv 13 14 2 0,
  .r8Inv 13 14 2 1,
  .r8Inv 13 14 2 2,
  .r8Inv 13 15 1 0,
  .r8Inv 13 15 1 1,
  .r8Inv 13 0 0 0,
  .r8Inv 13 0 1 0,
  .r8Inv 13 0 1 1,
  .r8Inv 13 0 2 1,
  .r8Inv 13 1 0 0,
  .r8Inv 13 1 1 0,
  .r8Inv 13 1 1 1,
  .r8Inv 13 1 2 0,
  .r8Inv 13 1 2 1,
  .r8Inv 13 1 2 2,
  .r8Inv 13 2 0 0,
  .r8Inv 13 2 1 0,
  .r8Inv 13 2 1 1,
  .r8Inv 13 2 2 0,
  .r8Inv 13 2 2 1,
  .r8Inv 13 2 2 2,
  .r8Inv 13 3 0 0,
  .r8Inv 13 3 1 0,
  .r8Inv 13 3 1 1,
  .r8Inv 13 3 2 0,
  .r8Inv 13 3 2 1,
  .r8Inv 13 3 2 2,
  .r8Inv 13 4 0 0,
  .r8Inv 13 4 1 0,
  .r8Inv 13 4 1 1,
  .r8Inv 13 4 2 1,
  .r8Inv 13 4 2 2,
  .r8Inv 13 5 0 0,
  .r8Inv 13 5 1 0,
  .r8Inv 13 5 1 1,
  .r8Inv 13 5 2 1
]

private def k5L4Clauses_5 : List K5CoreClause := [
  .r8Inv 13 5 2 2,
  .r8Inv 13 6 2 2,
  .r8Inv 13 7 0 0,
  .r8Inv 13 7 1 0,
  .r8Inv 13 7 1 1,
  .r8Inv 13 7 2 0,
  .r8Inv 13 7 2 1,
  .r8Inv 13 7 2 2,
  .r8Inv 14 15 0 0,
  .r8Inv 14 15 1 0,
  .r8Inv 14 15 1 1,
  .r8Inv 14 15 2 0,
  .r8Inv 14 15 2 1,
  .r8Inv 14 15 2 2,
  .r8Inv 14 0 0 0,
  .r8Inv 14 0 1 1,
  .r8Inv 14 1 0 0,
  .r8Inv 14 1 1 0,
  .r8Inv 14 1 1 1,
  .r8Inv 14 1 2 1,
  .r8Inv 14 1 2 2,
  .r8Inv 14 2 0 0,
  .r8Inv 14 2 1 0,
  .r8Inv 14 2 1 1,
  .r8Inv 14 2 2 0,
  .r8Inv 14 2 2 1,
  .r8Inv 14 2 2 2,
  .r8Inv 14 3 0 0,
  .r8Inv 14 3 1 0,
  .r8Inv 14 3 1 1,
  .r8Inv 14 3 2 0,
  .r8Inv 14 3 2 1,
  .r8Inv 14 3 2 2,
  .r8Inv 14 4 0 0,
  .r8Inv 14 4 1 0,
  .r8Inv 14 4 1 1,
  .r8Inv 14 4 2 0,
  .r8Inv 14 4 2 1,
  .r8Inv 14 4 2 2,
  .r8Inv 14 5 0 0,
  .r8Inv 14 5 1 0,
  .r8Inv 14 5 1 1,
  .r8Inv 14 5 2 2,
  .r8Inv 14 6 0 0,
  .r8Inv 14 6 1 1,
  .r8Inv 14 6 2 2,
  .r8Inv 14 7 1 0,
  .r8Inv 14 7 1 1,
  .r8Inv 14 7 2 0,
  .r8Inv 14 7 2 1,
  .r8Inv 14 7 2 2,
  .r8Inv 15 0 0 0,
  .r8Inv 15 0 1 0,
  .r8Inv 15 0 1 1,
  .r8Inv 15 0 2 0,
  .r8Inv 15 0 2 1,
  .r8Inv 15 0 2 2,
  .r8Inv 15 1 2 1,
  .r8Inv 15 1 2 2,
  .r8Inv 15 2 0 0,
  .r8Inv 15 2 1 0,
  .r8Inv 15 2 1 1,
  .r8Inv 15 2 2 0,
  .r8Inv 15 2 2 1,
  .r8Inv 15 2 2 2,
  .r8Inv 15 3 0 0,
  .r8Inv 15 3 1 0,
  .r8Inv 15 3 1 1,
  .r8Inv 15 3 2 1,
  .r8Inv 15 3 2 2,
  .r8Inv 15 4 1 0,
  .r8Inv 15 4 1 1,
  .r8Inv 15 4 2 1,
  .r8Inv 15 4 2 2,
  .r8Inv 15 5 1 0,
  .r8Inv 15 5 1 1,
  .r8Inv 15 5 2 2,
  .r8Inv 15 6 0 0,
  .r8Inv 15 6 1 0,
  .r8Inv 15 6 1 1
]

private def k5L4Clauses_6 : List K5CoreClause := [
  .r8Inv 15 6 2 0,
  .r8Inv 15 6 2 1,
  .r8Inv 15 6 2 2,
  .r8Inv 15 7 0 0,
  .r8Inv 15 7 1 0,
  .r8Inv 15 7 1 1,
  .r8Inv 15 7 2 2,
  .r8Inv 0 1 0 0,
  .r8Inv 0 1 1 0,
  .r8Inv 0 1 1 1,
  .r8Inv 0 1 2 0,
  .r8Inv 0 1 2 1,
  .r8Inv 0 1 2 2,
  .r8Inv 0 2 1 1,
  .r8Inv 0 3 0 0,
  .r8Inv 0 3 1 0,
  .r8Inv 0 3 1 1,
  .r8Inv 0 3 2 2,
  .r8Inv 0 4 1 1,
  .r8Inv 0 4 2 1,
  .r8Inv 0 4 2 2,
  .r8Inv 0 5 1 0,
  .r8Inv 0 5 1 1,
  .r8Inv 0 5 2 2,
  .r8Inv 0 6 0 0,
  .r8Inv 0 6 1 0,
  .r8Inv 0 6 1 1,
  .r8Inv 0 6 2 0,
  .r8Inv 0 6 2 1,
  .r8Inv 0 6 2 2,
  .r8Inv 0 7 1 0,
  .r8Inv 0 7 1 1,
  .r8Inv 0 7 2 0,
  .r8Inv 0 7 2 1,
  .r8Inv 0 7 2 2,
  .r8Inv 1 2 0 0,
  .r8Inv 1 2 1 0,
  .r8Inv 1 2 1 1,
  .r8Inv 1 2 2 0,
  .r8Inv 1 2 2 1,
  .r8Inv 1 2 2 2,
  .r8Inv 1 3 2 0,
  .r8Inv 1 3 2 2,
  .r8Inv 1 4 0 0,
  .r8Inv 1 4 1 0,
  .r8Inv 1 4 1 1,
  .r8Inv 1 4 2 1,
  .r8Inv 1 4 2 2,
  .r8Inv 1 5 0 0,
  .r8Inv 1 5 1 0,
  .r8Inv 1 5 1 1,
  .r8Inv 1 5 2 0,
  .r8Inv 1 5 2 1,
  .r8Inv 1 5 2 2,
  .r8Inv 1 6 0 0,
  .r8Inv 1 6 1 0,
  .r8Inv 1 6 1 1,
  .r8Inv 1 6 2 0,
  .r8Inv 1 6 2 1,
  .r8Inv 1 6 2 2,
  .r8Inv 1 7 0 0,
  .r8Inv 1 7 1 0,
  .r8Inv 1 7 1 1,
  .r8Inv 1 7 2 0,
  .r8Inv 1 7 2 1,
  .r8Inv 1 7 2 2,
  .r8Inv 2 3 0 0,
  .r8Inv 2 3 1 0,
  .r8Inv 2 3 1 1,
  .r8Inv 2 3 2 0,
  .r8Inv 2 3 2 1,
  .r8Inv 2 3 2 2,
  .r8Inv 2 4 1 0,
  .r8Inv 2 4 1 1,
  .r8Inv 2 4 2 2,
  .r8Inv 2 5 1 0,
  .r8Inv 2 5 1 1,
  .r8Inv 2 5 2 0,
  .r8Inv 2 5 2 1,
  .r8Inv 2 5 2 2
]

private def k5L4Clauses_7 : List K5CoreClause := [
  .r8Inv 2 6 0 0,
  .r8Inv 2 6 1 0,
  .r8Inv 2 6 1 1,
  .r8Inv 2 6 2 0,
  .r8Inv 2 6 2 1,
  .r8Inv 2 6 2 2,
  .r8Inv 2 7 1 0,
  .r8Inv 2 7 1 1,
  .r8Inv 2 7 2 0,
  .r8Inv 2 7 2 1,
  .r8Inv 2 7 2 2,
  .r8Inv 3 4 0 0,
  .r8Inv 3 4 1 0,
  .r8Inv 3 4 1 1,
  .r8Inv 3 4 2 0,
  .r8Inv 3 4 2 1,
  .r8Inv 3 4 2 2,
  .r8Inv 3 5 1 1,
  .r8Inv 3 5 2 0,
  .r8Inv 3 5 2 1,
  .r8Inv 3 5 2 2,
  .r8Inv 3 6 0 0,
  .r8Inv 3 6 1 0,
  .r8Inv 3 6 1 1,
  .r8Inv 3 6 2 0,
  .r8Inv 3 6 2 1,
  .r8Inv 3 6 2 2,
  .r8Inv 3 7 0 0,
  .r8Inv 3 7 1 0,
  .r8Inv 3 7 1 1,
  .r8Inv 3 7 2 2,
  .r8Inv 4 5 0 0,
  .r8Inv 4 5 1 0,
  .r8Inv 4 5 1 1,
  .r8Inv 4 5 2 0,
  .r8Inv 4 5 2 1,
  .r8Inv 4 5 2 2,
  .r8Inv 4 6 1 1,
  .r8Inv 4 6 2 1,
  .r8Inv 4 6 2 2,
  .r8Inv 4 7 1 0,
  .r8Inv 4 7 1 1,
  .r8Inv 4 7 2 0,
  .r8Inv 4 7 2 1,
  .r8Inv 4 7 2 2,
  .r8Inv 5 6 0 0,
  .r8Inv 5 6 1 0,
  .r8Inv 5 6 1 1,
  .r8Inv 5 6 2 0,
  .r8Inv 5 6 2 1,
  .r8Inv 5 6 2 2,
  .r8Inv 5 7 2 2,
  .r8Inv 6 7 2 0,
  .r8Inv 6 7 2 1,
  .r8Inv 6 7 2 2,
  .nmForbid 2 3 4 5 6 7 8 12 0 1,
  .nmForbid 1 2 3 4 5 6 7 8 14 0,
  .nmForbid 1 2 3 4 5 6 7 9 14 0,
  .nmForbid 2 3 4 5 6 7 10 12 0 1,
  .nmForbid 1 2 3 4 5 6 7 10 13 0,
  .nmForbid 2 3 4 5 6 7 10 13 0 1,
  .nmForbid 1 2 3 4 5 6 7 10 14 0,
  .nmForbid 2 3 4 5 6 7 11 12 0 1,
  .nmForbid 1 2 3 4 5 6 7 11 13 0,
  .nmForbid 1 2 3 4 5 6 7 11 14 0,
  .nmForbid 1 2 3 4 5 6 7 11 15 0,
  .nmForbid 1 2 3 4 5 6 7 12 13 0,
  .nmForbid 1 2 3 4 5 6 7 12 14 0,
  .nmForbid 2 3 4 5 6 7 12 14 0 1,
  .nmForbid 0 1 2 3 4 5 6 7 12 15,
  .nmForbid 1 2 3 4 5 6 7 12 15 0,
  .nmForbid 0 1 2 3 4 5 6 7 13 14,
  .nmForbid 1 2 3 4 5 6 7 13 14 0,
  .nmForbid 0 1 2 3 4 5 6 7 13 15,
  .nmForbid 1 2 3 4 5 6 7 13 15 0,
  .nmForbid 1 2 3 4 5 6 7 14 15 0,
  .nmForbid 4 5 6 8 10 11 0 1 2 3,
  .nmForbid 0 1 2 3 4 5 6 8 10 15,
  .nmForbid 4 5 6 8 12 13 0 1 2 3,
  .nmForbid 0 1 2 3 4 5 6 8 12 14
]

private def k5L4Clauses_8 : List K5CoreClause := [
  .nmForbid 0 1 2 3 4 5 6 8 12 15,
  .nmForbid 0 1 2 3 4 5 6 8 13 14,
  .nmForbid 0 1 2 3 4 5 6 8 13 15,
  .nmForbid 0 1 2 3 4 5 6 8 14 15,
  .nmForbid 1 2 3 4 5 6 9 10 13 0,
  .nmForbid 1 2 3 4 5 6 9 11 13 0,
  .nmForbid 1 2 3 4 5 6 9 12 13 0,
  .nmForbid 1 2 3 4 5 6 10 11 13 0,
  .nmForbid 0 1 2 3 4 5 6 10 11 15,
  .nmForbid 1 2 3 4 5 6 10 12 13 0,
  .nmForbid 4 5 6 10 12 13 0 1 2 3,
  .nmForbid 0 1 2 3 4 5 6 10 12 15,
  .nmForbid 1 2 3 4 5 6 10 12 15 0,
  .nmForbid 0 1 2 3 4 5 6 11 12 13,
  .nmForbid 1 2 3 4 5 6 11 12 13 0,
  .nmForbid 4 5 6 11 12 13 0 1 2 3,
  .nmForbid 0 1 2 3 4 5 6 11 12 15,
  .nmForbid 0 1 2 3 4 5 6 11 13 14,
  .nmForbid 0 1 2 3 4 5 6 11 13 15,
  .nmForbid 1 2 3 4 5 6 11 13 15 0,
  .nmForbid 0 1 2 3 4 5 6 11 14 15,
  .nmForbid 1 2 3 4 5 6 11 14 15 0,
  .nmForbid 0 1 2 3 4 5 6 12 13 14,
  .nmForbid 1 2 3 4 5 6 12 13 14 0,
  .nmForbid 0 1 2 3 4 5 6 12 13 15,
  .nmForbid 1 2 3 4 5 6 12 13 15 0,
  .nmForbid 4 5 6 12 13 15 0 1 2 3,
  .nmForbid 0 1 2 3 4 5 6 12 14 15,
  .nmForbid 1 2 3 4 5 6 12 14 15 0,
  .nmForbid 4 5 6 12 14 15 0 1 2 3,
  .nmForbid 0 1 2 3 4 5 6 13 14 15,
  .nmForbid 4 5 7 8 11 12 0 1 2 3,
  .nmForbid 4 5 7 8 12 13 0 1 2 3,
  .nmForbid 4 5 7 10 11 12 0 1 2 3,
  .nmForbid 4 5 7 10 12 13 0 1 2 3,
  .nmForbid 4 5 7 11 12 13 0 1 2 3,
  .nmForbid 1 2 3 4 5 7 12 13 15 0,
  .nmForbid 3 4 5 8 9 10 11 0 1 2,
  .nmForbid 3 4 5 8 9 10 12 0 1 2,
  .nmForbid 4 5 8 9 12 13 0 1 2 3,
  .nmForbid 2 3 4 5 8 9 14 15 0 1,
  .nmForbid 4 5 8 10 11 12 0 1 2 3,
  .nmForbid 0 1 2 3 4 5 8 10 12 13,
  .nmForbid 4 5 8 10 12 13 0 1 2 3,
  .nmForbid 2 3 4 5 8 11 12 14 0 1,
  .nmForbid 4 5 8 12 14 15 0 1 2 3,
  .nmForbid 2 3 4 5 9 10 12 14 0 1,
  .nmForbid 2 3 4 5 9 10 12 15 0 1,
  .nmForbid 3 4 5 10 11 12 13 0 1 2,
  .nmForbid 4 5 10 11 12 13 0 1 2 3,
  .nmForbid 1 2 3 4 5 10 11 12 15 0,
  .nmForbid 1 2 3 4 5 10 11 13 14 0,
  .nmForbid 4 5 10 11 13 14 0 1 2 3,
  .nmForbid 3 4 5 10 12 13 14 0 1 2,
  .nmForbid 4 5 10 12 13 14 0 1 2 3,
  .nmForbid 4 5 10 12 13 15 0 1 2 3,
  .nmForbid 4 5 10 12 14 15 0 1 2 3,
  .nmForbid 4 5 10 13 14 15 0 1 2 3,
  .nmForbid 4 5 11 12 13 14 0 1 2 3,
  .nmForbid 3 4 5 11 12 13 15 0 1 2,
  .nmForbid 4 5 11 12 13 15 0 1 2 3,
  .nmForbid 4 5 11 12 14 15 0 1 2 3,
  .nmForbid 4 5 11 13 14 15 0 1 2 3,
  .nmForbid 4 5 12 13 14 15 0 1 2 3,
  .nmForbid 1 2 3 4 6 7 8 9 13 0,
  .nmForbid 1 2 3 4 6 7 8 10 13 0,
  .nmForbid 1 2 3 4 6 7 8 11 13 0,
  .nmForbid 1 2 3 4 6 7 8 12 13 0,
  .nmForbid 3 4 6 7 8 12 13 0 1 2,
  .nmForbid 1 2 3 4 6 7 8 12 14 0,
  .nmForbid 4 6 7 8 12 15 0 1 2 3,
  .nmForbid 3 4 6 7 9 10 12 0 1 2,
  .nmForbid 3 4 6 7 9 10 13 0 1 2,
  .nmForbid 1 2 3 4 6 7 9 11 13 0,
  .nmForbid 2 3 4 6 7 9 11 13 0 1,
  .nmForbid 1 2 3 4 6 7 9 12 13 0,
  .nmForbid 1 2 3 4 6 7 9 12 14 0,
  .nmForbid 3 4 6 7 10 11 12 0 1 2,
  .nmForbid 1 2 3 4 6 7 10 11 13 0,
  .nmForbid 1 2 3 4 6 7 10 12 13 0
]

private def k5L4Clauses_9 : List K5CoreClause := [
  .nmForbid 1 2 3 4 6 7 10 12 14 0,
  .nmForbid 3 4 6 7 10 13 14 0 1 2,
  .nmForbid 1 2 3 4 6 7 11 12 13 0,
  .nmForbid 1 2 3 4 6 7 11 12 14 0,
  .nmForbid 1 2 3 4 6 7 11 12 15 0,
  .nmForbid 1 2 3 4 6 7 11 13 14 0,
  .nmForbid 1 2 3 4 6 7 11 13 15 0,
  .nmForbid 1 2 3 4 6 7 12 13 14 0,
  .nmForbid 4 6 7 12 13 14 0 1 2 3,
  .nmForbid 1 2 3 4 6 7 12 13 15 0,
  .nmForbid 1 2 3 4 6 7 12 14 15 0,
  .nmForbid 4 6 7 12 14 15 0 1 2 3,
  .nmForbid 3 4 6 8 9 10 11 0 1 2,
  .nmForbid 3 4 6 8 9 10 12 0 1 2,
  .nmForbid 3 4 6 8 9 10 13 0 1 2,
  .nmForbid 3 4 6 8 9 10 14 0 1 2,
  .nmForbid 4 6 8 9 12 13 0 1 2 3,
  .nmForbid 3 4 6 8 9 12 14 0 1 2,
  .nmForbid 4 6 8 10 11 12 0 1 2 3,
  .nmForbid 2 3 4 6 8 10 12 13 0 1,
  .nmForbid 3 4 6 8 12 13 14 0 1 2,
  .nmForbid 4 6 8 12 13 14 0 1 2 3,
  .nmForbid 2 3 4 6 9 10 11 12 0 1,
  .nmForbid 1 2 3 4 6 9 10 12 13 0,
  .nmForbid 3 4 6 10 11 12 13 0 1 2,
  .nmForbid 4 6 10 11 12 13 0 1 2 3,
  .nmForbid 4 6 10 11 12 14 0 1 2 3,
  .nmForbid 4 6 10 11 13 14 0 1 2 3,
  .nmForbid 3 4 6 10 12 13 14 0 1 2,
  .nmForbid 4 6 10 12 13 14 0 1 2 3,
  .nmForbid 3 4 6 10 12 13 15 0 1 2,
  .nmForbid 4 6 10 12 14 15 0 1 2 3,
  .nmForbid 3 4 6 11 12 13 14 0 1 2,
  .nmForbid 4 7 8 9 12 13 0 1 2 3,
  .nmForbid 2 3 4 7 8 12 13 14 0 1,
  .nmForbid 1 2 3 4 7 9 10 12 13 0,
  .nmForbid 2 3 4 7 9 10 12 14 0 1,
  .nmForbid 1 2 3 4 7 9 11 13 14 0,
  .nmForbid 1 2 3 4 7 9 12 13 14 0,
  .nmForbid 1 2 3 4 7 9 12 13 15 0,
  .nmForbid 1 2 3 4 7 9 13 14 15 0,
  .nmForbid 4 7 10 11 12 13 0 1 2 3,
  .nmForbid 2 3 4 7 10 11 12 14 0 1,
  .nmForbid 4 7 10 11 13 14 0 1 2 3,
  .nmForbid 2 3 4 7 11 12 13 14 0 1,
  .nmForbid 2 3 4 8 9 10 11 12 0 1,
  .nmForbid 3 4 8 9 10 11 12 0 1 2,
  .nmForbid 3 4 8 9 10 11 13 0 1 2,
  .nmForbid 2 3 4 8 9 10 11 14 0 1,
  .nmForbid 2 3 4 8 9 10 11 15 0 1,
  .nmForbid 1 2 3 4 8 9 10 12 13 0,
  .nmForbid 2 3 4 8 9 10 12 13 0 1,
  .nmForbid 2 3 4 8 9 10 12 14 0 1,
  .nmForbid 2 3 4 8 9 10 12 15 0 1,
  .nmForbid 3 4 8 9 11 12 13 0 1 2,
  .nmForbid 4 8 9 11 12 13 0 1 2 3,
  .nmForbid 3 4 8 9 11 12 14 0 1 2,
  .nmForbid 3 4 8 9 12 13 14 0 1 2,
  .nmForbid 4 8 10 11 12 13 0 1 2 3,
  .nmForbid 3 4 8 10 11 12 14 0 1 2,
  .nmForbid 3 4 8 10 11 12 15 0 1 2,
  .nmForbid 4 8 10 11 13 14 0 1 2 3,
  .nmForbid 4 8 10 12 13 14 0 1 2 3,
  .nmForbid 1 2 3 4 8 11 12 13 14 0,
  .nmForbid 1 2 3 4 9 10 11 12 13 0,
  .nmForbid 3 4 9 10 11 12 13 0 1 2,
  .nmForbid 4 9 10 11 12 13 0 1 2 3,
  .nmForbid 1 2 3 4 9 10 11 12 14 0,
  .nmForbid 1 2 3 4 9 10 11 12 15 0,
  .nmForbid 3 4 9 10 11 12 15 0 1 2,
  .nmForbid 2 3 4 9 10 11 13 14 0 1,
  .nmForbid 1 2 3 4 9 10 12 13 14 0,
  .nmForbid 4 9 10 12 13 14 0 1 2 3,
  .nmForbid 1 2 3 4 9 10 12 13 15 0,
  .nmForbid 1 2 3 4 9 10 12 14 15 0,
  .nmForbid 1 2 3 4 9 10 13 14 15 0,
  .nmForbid 2 3 4 9 11 12 13 14 0 1,
  .nmForbid 1 2 3 4 10 11 12 13 14 0,
  .nmForbid 2 3 4 10 11 12 13 14 0 1,
  .nmForbid 3 4 10 11 12 13 14 0 1 2
]

private def k5L4Clauses_10 : List K5CoreClause := [
  .nmForbid 1 2 3 4 10 11 12 13 15 0,
  .nmForbid 1 2 3 4 10 11 12 14 15 0,
  .nmForbid 3 4 10 11 13 14 15 0 1 2,
  .nmForbid 2 3 4 11 12 13 14 15 0 1,
  .nmForbid 3 4 11 12 13 14 15 0 1 2,
  .nmForbid 0 1 2 3 5 6 7 8 10 12,
  .nmForbid 0 1 2 3 5 6 7 8 11 13,
  .nmForbid 0 1 2 3 5 6 7 8 12 13,
  .nmForbid 1 2 3 5 6 7 8 12 13 0,
  .nmForbid 3 5 6 7 8 12 13 0 1 2,
  .nmForbid 1 2 3 5 6 7 8 12 14 0,
  .nmForbid 3 5 6 7 9 10 12 0 1 2,
  .nmForbid 3 5 6 7 9 10 13 0 1 2,
  .nmForbid 3 5 6 7 9 10 14 0 1 2,
  .nmForbid 1 2 3 5 6 7 10 12 13 0,
  .nmForbid 1 2 3 5 6 7 10 12 14 0,
  .nmForbid 0 1 2 3 5 6 7 10 12 15,
  .nmForbid 1 2 3 5 6 7 10 12 15 0,
  .nmForbid 1 2 3 5 6 7 10 13 14 0,
  .nmForbid 3 5 6 7 10 13 14 0 1 2,
  .nmForbid 5 6 7 10 13 14 0 1 2 3,
  .nmForbid 0 1 2 3 5 6 7 10 13 15,
  .nmForbid 1 2 3 5 6 7 10 13 15 0,
  .nmForbid 0 1 2 3 5 6 7 11 12 13,
  .nmForbid 1 2 3 5 6 7 11 12 13 0,
  .nmForbid 1 2 3 5 6 7 11 12 14 0,
  .nmForbid 0 1 2 3 5 6 7 11 12 15,
  .nmForbid 1 2 3 5 6 7 11 12 15 0,
  .nmForbid 0 1 2 3 5 6 7 11 13 14,
  .nmForbid 0 1 2 3 5 6 7 11 14 15,
  .nmForbid 1 2 3 5 6 7 12 13 14 0,
  .nmForbid 3 5 6 7 12 13 14 0 1 2,
  .nmForbid 5 6 7 12 13 14 0 1 2 3,
  .nmForbid 1 2 3 5 6 7 12 13 15 0,
  .nmForbid 0 1 2 3 5 6 7 12 14 15,
  .nmForbid 3 5 6 8 9 10 12 0 1 2,
  .nmForbid 3 5 6 8 9 10 13 0 1 2,
  .nmForbid 3 5 6 8 9 10 14 0 1 2,
  .nmForbid 3 5 6 8 9 13 14 0 1 2,
  .nmForbid 3 5 6 8 10 13 14 0 1 2,
  .nmForbid 3 5 6 8 12 13 14 0 1 2,
  .nmForbid 5 6 8 12 13 14 0 1 2 3,
  .nmForbid 2 3 5 6 9 10 11 12 0 1,
  .nmForbid 1 2 3 5 6 9 10 11 13 0,
  .nmForbid 1 2 3 5 6 9 10 12 13 0,
  .nmForbid 1 2 3 5 6 9 10 12 14 0,
  .nmForbid 1 2 3 5 6 9 10 12 15 0,
  .nmForbid 1 2 3 5 6 9 10 13 14 0,
  .nmForbid 1 2 3 5 6 9 10 13 15 0,
  .nmForbid 3 5 6 9 11 12 13 0 1 2,
  .nmForbid 3 5 6 9 12 13 15 0 1 2,
  .nmForbid 3 5 6 10 11 12 13 0 1 2,
  .nmForbid 5 6 10 11 12 13 0 1 2 3,
  .nmForbid 3 5 6 10 12 13 14 0 1 2,
  .nmForbid 5 6 10 12 13 14 0 1 2 3,
  .nmForbid 3 5 6 11 12 13 14 0 1 2,
  .nmForbid 5 6 11 12 13 14 0 1 2 3,
  .nmForbid 1 2 3 5 7 9 10 13 14 0,
  .nmForbid 1 2 3 5 7 9 10 13 15 0,
  .nmForbid 1 2 3 5 7 9 12 13 15 0,
  .nmForbid 5 7 10 12 13 14 0 1 2 3,
  .nmForbid 2 3 5 8 9 10 11 12 0 1,
  .nmForbid 3 5 8 9 10 11 12 0 1 2,
  .nmForbid 1 2 3 5 8 9 10 11 13 0,
  .nmForbid 1 2 3 5 8 9 10 12 13 0,
  .nmForbid 2 3 5 8 9 10 12 13 0 1,
  .nmForbid 1 2 3 5 8 9 10 12 14 0,
  .nmForbid 2 3 5 8 9 10 12 14 0 1,
  .nmForbid 3 5 8 9 10 12 14 0 1 2,
  .nmForbid 1 2 3 5 8 9 10 12 15 0,
  .nmForbid 1 2 3 5 8 9 10 13 14 0,
  .nmForbid 2 3 5 8 9 10 13 14 0 1,
  .nmForbid 1 2 3 5 8 9 10 13 15 0,
  .nmForbid 1 2 3 5 8 9 10 14 15 0,
  .nmForbid 2 3 5 8 9 10 14 15 0 1,
  .nmForbid 3 5 8 9 11 12 13 0 1 2,
  .nmForbid 3 5 8 9 12 13 14 0 1 2,
  .nmForbid 3 5 8 10 11 12 13 0 1 2,
  .nmForbid 3 5 8 10 11 12 15 0 1 2,
  .nmForbid 5 8 10 12 13 14 0 1 2 3
]

private def k5L4Clauses_11 : List K5CoreClause := [
  .nmForbid 1 2 3 5 8 11 12 13 14 0,
  .nmForbid 1 2 3 5 8 11 12 13 15 0,
  .nmForbid 3 5 9 10 11 12 14 0 1 2,
  .nmForbid 1 2 3 5 9 10 12 13 14 0,
  .nmForbid 1 2 3 5 9 10 12 13 15 0,
  .nmForbid 1 2 3 5 9 10 12 14 15 0,
  .nmForbid 2 3 5 10 11 12 13 14 0 1,
  .nmForbid 3 5 10 11 12 13 14 0 1 2,
  .nmForbid 1 2 3 5 10 11 12 14 15 0,
  .nmForbid 3 5 10 11 13 14 15 0 1 2,
  .nmForbid 3 5 11 12 13 14 15 0 1 2,
  .nmForbid 2 3 6 7 9 10 11 15 0 1,
  .nmForbid 2 3 6 7 9 10 12 15 0 1,
  .nmForbid 2 3 6 7 9 10 13 15 0 1,
  .nmForbid 2 3 6 7 9 10 14 15 0 1,
  .nmForbid 3 6 7 11 12 13 15 0 1 2,
  .nmForbid 2 3 6 7 12 13 14 15 0 1,
  .nmForbid 2 3 6 8 9 10 11 12 0 1,
  .nmForbid 2 3 6 8 9 10 11 15 0 1,
  .nmForbid 1 2 3 6 8 9 10 12 15 0,
  .nmForbid 2 3 6 8 9 10 14 15 0 1,
  .nmForbid 1 2 3 6 9 10 11 12 14 0,
  .nmForbid 2 3 6 9 12 13 14 15 0 1,
  .nmForbid 2 3 6 10 12 13 14 15 0 1,
  .nmForbid 2 3 6 11 12 13 14 15 0 1,
  .nmForbid 2 3 7 8 9 10 11 12 0 1,
  .nmForbid 1 2 3 7 8 9 10 11 13 0,
  .nmForbid 2 3 7 8 9 10 11 13 0 1,
  .nmForbid 2 3 7 8 9 10 12 13 0 1,
  .nmForbid 3 7 8 9 12 13 14 0 1 2,
  .nmForbid 2 3 7 8 10 11 12 13 0 1,
  .nmForbid 3 7 8 10 11 12 14 0 1 2,
  .nmForbid 3 7 10 11 12 13 14 0 1 2,
  .nmForbid 1 2 3 8 9 10 11 12 13 0,
  .nmForbid 1 2 3 8 9 10 11 12 14 0,
  .nmForbid 3 8 9 10 11 12 14 0 1 2,
  .nmForbid 1 2 3 8 9 10 11 12 15 0,
  .nmForbid 2 3 8 9 10 11 12 15 0 1,
  .nmForbid 3 8 9 10 11 12 15 0 1 2,
  .nmForbid 2 3 8 9 10 11 13 14 0 1,
  .nmForbid 2 3 8 9 10 11 13 15 0 1,
  .nmForbid 1 2 3 8 9 10 12 13 14 0,
  .nmForbid 3 8 9 10 12 13 14 0 1 2,
  .nmForbid 1 2 3 8 9 10 12 13 15 0,
  .nmForbid 1 2 3 8 9 10 12 14 15 0,
  .nmForbid 1 2 3 8 9 10 13 14 15 0,
  .nmForbid 2 3 8 9 11 12 13 14 0 1,
  .nmForbid 1 2 3 8 10 11 12 13 14 0,
  .nmForbid 2 3 8 10 11 12 13 14 0 1,
  .nmForbid 3 8 10 11 12 13 14 0 1 2,
  .nmForbid 1 2 3 8 10 11 12 13 15 0,
  .nmForbid 2 3 9 10 11 12 14 15 0 1,
  .nmForbid 2 3 9 11 12 13 14 15 0 1,
  .nmForbid 1 2 3 10 11 12 13 14 15 0,
  .nmForbid 2 3 10 11 12 13 14 15 0 1,
  .nmForbid 5 6 7 8 9 10 0 1 2 4,
  .nmForbid 5 6 7 8 9 12 0 1 2 4,
  .nmForbid 5 6 7 8 10 13 0 1 2 4,
  .nmForbid 1 2 4 5 6 7 8 12 13 0,
  .nmForbid 5 6 7 8 12 13 0 1 2 4,
  .nmForbid 1 2 4 5 6 7 8 12 14 0,
  .nmForbid 5 6 7 8 12 15 0 1 2 4,
  .nmForbid 4 5 6 7 9 10 13 0 1 2,
  .nmForbid 5 6 7 9 11 12 0 1 2 4,
  .nmForbid 1 2 4 5 6 7 9 12 13 0,
  .nmForbid 1 2 4 5 6 7 9 12 14 0,
  .nmForbid 5 6 7 10 11 12 0 1 2 4,
  .nmForbid 1 2 4 5 6 7 10 11 13 0,
  .nmForbid 4 5 6 7 10 11 13 0 1 2,
  .nmForbid 1 2 4 5 6 7 10 12 13 0,
  .nmForbid 5 6 7 10 12 13 0 1 2 4,
  .nmForbid 1 2 4 5 6 7 10 12 14 0,
  .nmForbid 1 2 4 5 6 7 10 12 15 0,
  .nmForbid 5 6 7 10 13 14 0 1 2 4,
  .nmForbid 1 2 4 5 6 7 10 13 15 0,
  .nmForbid 1 2 4 5 6 7 11 12 13 0,
  .nmForbid 4 5 6 7 11 12 13 0 1 2,
  .nmForbid 5 6 7 11 12 13 0 1 2 4,
  .nmForbid 1 2 4 5 6 7 11 12 14 0,
  .nmForbid 5 6 7 12 13 14 0 1 2 4
]

private def k5L4Clauses_12 : List K5CoreClause := [
  .nmForbid 0 1 2 4 5 6 7 12 13 15,
  .nmForbid 5 6 7 12 14 15 0 1 2 4,
  .nmForbid 0 1 2 4 5 6 7 13 14 15,
  .nmForbid 4 5 6 8 9 10 11 0 1 2,
  .nmForbid 4 5 6 8 9 10 12 0 1 2,
  .nmForbid 4 5 6 8 9 10 13 0 1 2,
  .nmForbid 4 5 6 8 9 10 14 0 1 2,
  .nmForbid 5 6 8 9 11 12 0 1 2 4,
  .nmForbid 2 4 5 6 8 9 11 13 0 1,
  .nmForbid 5 6 8 9 12 13 0 1 2 4,
  .nmForbid 4 5 6 8 9 12 14 0 1 2,
  .nmForbid 5 6 8 10 11 12 0 1 2 4,
  .nmForbid 5 6 8 10 11 13 0 1 2 4,
  .nmForbid 5 6 8 11 12 13 0 1 2 4,
  .nmForbid 4 5 6 8 12 13 14 0 1 2,
  .nmForbid 5 6 8 12 14 15 0 1 2 4,
  .nmForbid 5 6 8 13 14 15 0 1 2 4,
  .nmForbid 5 6 9 10 11 12 0 1 2 4,
  .nmForbid 1 2 4 5 6 9 10 11 13 0,
  .nmForbid 5 6 9 10 11 13 0 1 2 4,
  .nmForbid 1 2 4 5 6 9 10 12 13 0,
  .nmForbid 5 6 9 10 12 13 0 1 2 4,
  .nmForbid 5 6 9 11 12 13 0 1 2 4,
  .nmForbid 5 6 9 11 13 14 0 1 2 4,
  .nmForbid 5 6 9 12 14 15 0 1 2 4,
  .nmForbid 5 6 10 11 12 13 0 1 2 4,
  .nmForbid 5 6 10 11 13 14 0 1 2 4,
  .nmForbid 0 1 2 4 5 6 10 11 13 15,
  .nmForbid 0 1 2 4 5 6 10 12 13 14,
  .nmForbid 4 5 6 10 12 13 14 0 1 2,
  .nmForbid 5 6 10 12 13 14 0 1 2 4,
  .nmForbid 5 6 10 12 14 15 0 1 2 4,
  .nmForbid 5 6 10 13 14 15 0 1 2 4,
  .nmForbid 5 6 11 12 14 15 0 1 2 4,
  .nmForbid 5 6 11 13 14 15 0 1 2 4,
  .nmForbid 0 1 2 4 5 6 12 13 14 15,
  .nmForbid 4 5 6 12 13 14 15 0 1 2,
  .nmForbid 5 6 12 13 14 15 0 1 2 4,
  .nmForbid 1 2 4 5 7 9 10 11 13 0,
  .nmForbid 1 2 4 5 7 9 10 12 13 0,
  .nmForbid 0 1 2 4 5 7 11 12 13 15,
  .nmForbid 1 2 4 5 8 9 10 11 13 0,
  .nmForbid 1 2 4 5 8 9 10 12 13 0,
  .nmForbid 2 4 5 8 9 10 12 13 0 1,
  .nmForbid 2 4 5 8 9 10 12 14 0 1,
  .nmForbid 4 5 8 9 11 12 14 0 1 2,
  .nmForbid 5 8 10 11 12 13 0 1 2 4,
  .nmForbid 1 2 4 5 9 10 11 12 13 0,
  .nmForbid 1 2 4 5 9 10 11 12 14 0,
  .nmForbid 1 2 4 5 9 10 11 12 15 0,
  .nmForbid 1 2 4 5 10 11 12 14 15 0,
  .nmForbid 0 1 2 4 6 7 8 11 13 14,
  .nmForbid 1 2 4 6 7 9 10 12 13 0,
  .nmForbid 1 2 4 6 7 9 11 12 13 0,
  .nmForbid 0 1 2 4 6 7 11 12 13 15,
  .nmForbid 0 1 2 4 6 7 11 13 14 15,
  .nmForbid 1 2 4 6 8 9 10 12 14 0,
  .nmForbid 1 2 4 6 8 9 11 12 13 0,
  .nmForbid 1 2 4 6 9 10 11 12 13 0,
  .nmForbid 1 2 4 6 9 10 11 12 14 0,
  .nmForbid 1 2 4 6 9 10 11 12 15 0,
  .nmForbid 1 2 4 6 10 11 12 14 15 0,
  .nmForbid 1 2 4 7 8 9 10 12 13 0,
  .nmForbid 1 2 4 7 8 9 10 12 14 0,
  .nmForbid 4 7 8 9 11 12 14 0 1 2,
  .nmForbid 1 2 4 7 8 12 13 14 15 0,
  .nmForbid 1 2 4 7 9 10 11 12 13 0,
  .nmForbid 1 2 4 7 9 10 11 12 14 0,
  .nmForbid 1 2 4 7 9 10 11 12 15 0,
  .nmForbid 1 2 4 7 9 10 12 13 14 0,
  .nmForbid 1 2 4 7 9 10 12 13 15 0,
  .nmForbid 1 2 4 7 10 11 12 13 14 0,
  .nmForbid 1 2 4 7 10 11 12 14 15 0,
  .nmForbid 1 2 4 8 9 10 11 12 13 0,
  .nmForbid 2 4 8 9 10 11 12 13 0 1,
  .nmForbid 1 2 4 8 9 10 11 12 14 0,
  .nmForbid 1 2 4 8 9 10 11 12 15 0,
  .nmForbid 1 2 4 8 9 10 12 13 14 0,
  .nmForbid 1 2 4 8 9 10 12 13 15 0,
  .nmForbid 1 2 4 8 9 10 12 14 15 0
]

private def k5L4Clauses_13 : List K5CoreClause := [
  .nmForbid 1 2 4 8 10 11 12 14 15 0,
  .nmForbid 2 4 9 10 11 12 13 14 0 1,
  .nmForbid 2 4 9 10 11 12 13 15 0 1,
  .nmForbid 1 2 4 9 10 11 13 14 15 0,
  .nmForbid 1 2 4 9 11 12 13 14 15 0,
  .nmForbid 0 1 2 4 10 11 12 13 14 15,
  .nmForbid 1 2 4 10 11 12 13 14 15 0,
  .nmForbid 0 1 2 5 6 7 8 10 12 13,
  .nmForbid 6 7 8 12 13 14 0 1 2 5,
  .nmForbid 6 7 8 12 14 15 0 1 2 5,
  .nmForbid 6 7 10 11 13 14 0 1 2 5,
  .nmForbid 0 1 2 5 6 7 10 11 13 15,
  .nmForbid 6 7 10 12 14 15 0 1 2 5,
  .nmForbid 6 7 11 12 13 14 0 1 2 5,
  .nmForbid 6 7 11 12 14 15 0 1 2 5,
  .nmForbid 5 6 8 9 10 11 13 0 1 2,
  .nmForbid 1 2 5 6 8 9 10 12 14 0,
  .nmForbid 5 6 8 9 12 13 14 0 1 2,
  .nmForbid 5 6 8 10 12 13 14 0 1 2,
  .nmForbid 5 6 8 11 12 13 14 0 1 2,
  .nmForbid 1 2 5 6 9 10 11 12 13 0,
  .nmForbid 1 2 5 6 9 10 11 12 15 0,
  .nmForbid 6 9 10 11 13 14 0 1 2 5,
  .nmForbid 6 10 11 12 13 14 0 1 2 5,
  .nmForbid 5 6 10 11 12 13 15 0 1 2,
  .nmForbid 5 7 8 10 11 12 13 0 1 2,
  .nmForbid 1 2 5 7 9 10 11 12 15 0,
  .nmForbid 1 2 5 8 9 10 11 12 13 0,
  .nmForbid 1 2 5 8 9 10 11 12 15 0,
  .nmForbid 0 1 2 5 8 9 10 11 13 15,
  .nmForbid 1 2 5 8 9 10 12 13 14 0,
  .nmForbid 1 2 5 10 11 12 13 14 15 0,
  .nmForbid 2 6 7 8 9 10 11 12 0 1,
  .nmForbid 2 6 7 8 9 10 12 13 0 1,
  .nmForbid 2 6 7 8 9 10 12 14 0 1,
  .nmForbid 2 6 7 8 9 10 12 15 0 1,
  .nmForbid 2 6 7 8 9 11 12 13 0 1,
  .nmForbid 2 6 7 8 10 11 12 13 0 1,
  .nmForbid 6 7 8 10 12 13 15 0 1 2,
  .nmForbid 6 7 8 11 12 13 14 0 1 2,
  .nmForbid 6 7 8 12 13 14 15 0 1 2,
  .nmForbid 2 6 7 10 11 12 13 14 0 1,
  .nmForbid 2 6 8 9 10 11 12 13 0 1,
  .nmForbid 2 6 8 9 10 11 13 14 0 1,
  .nmForbid 2 6 8 9 10 11 13 15 0 1,
  .nmForbid 2 6 8 9 11 12 13 14 0 1,
  .nmForbid 2 6 8 10 11 12 13 14 0 1,
  .nmForbid 2 6 9 10 11 12 14 15 0 1,
  .nmForbid 2 6 10 11 12 13 14 15 0 1,
  .nmForbid 1 2 7 8 9 10 11 12 15 0,
  .nmForbid 1 2 7 8 9 10 12 14 15 0,
  .nmForbid 1 2 7 8 9 10 13 14 15 0,
  .nmForbid 1 2 8 9 10 11 12 13 14 0,
  .nmForbid 2 8 9 10 11 12 13 14 0 1,
  .nmForbid 1 2 8 9 10 11 13 14 15 0,
  .nmForbid 1 2 8 9 11 12 13 14 15 0,
  .nmForbid 0 1 2 8 10 11 12 13 14 15,
  .nmForbid 1 2 8 10 11 12 13 14 15 0,
  .nmForbid 1 2 9 10 11 12 13 14 15 0,
  .nmForbid 5 6 7 8 9 10 0 1 3 4,
  .nmForbid 5 6 7 8 9 12 0 1 3 4,
  .nmForbid 5 6 7 8 10 13 0 1 3 4,
  .nmForbid 1 3 4 5 6 7 8 11 12 0,
  .nmForbid 4 5 6 7 8 12 13 0 1 3,
  .nmForbid 5 6 7 8 12 13 0 1 3 4,
  .nmForbid 1 3 4 5 6 7 8 12 14 0,
  .nmForbid 0 1 3 4 5 6 7 8 12 15,
  .nmForbid 5 6 7 8 13 14 0 1 3 4,
  .nmForbid 0 1 3 4 5 6 7 8 13 15,
  .nmForbid 4 5 6 7 9 10 11 0 1 3,
  .nmForbid 4 5 6 7 9 10 12 0 1 3,
  .nmForbid 4 5 6 7 9 10 13 0 1 3,
  .nmForbid 4 5 6 7 9 10 14 0 1 3,
  .nmForbid 1 3 4 5 6 7 9 11 12 0,
  .nmForbid 1 3 4 5 6 7 9 12 13 0,
  .nmForbid 1 3 4 5 6 7 10 11 12 0,
  .nmForbid 4 5 6 7 10 11 13 0 1 3,
  .nmForbid 1 3 4 5 6 7 10 11 14 0,
  .nmForbid 1 3 4 5 6 7 10 12 13 0,
  .nmForbid 5 6 7 10 12 13 0 1 3 4
]

private def k5L4Clauses_14 : List K5CoreClause := [
  .nmForbid 1 3 4 5 6 7 10 12 14 0,
  .nmForbid 1 3 4 5 6 7 10 12 15 0,
  .nmForbid 1 3 4 5 6 7 10 13 14 0,
  .nmForbid 4 5 6 7 10 13 14 0 1 3,
  .nmForbid 1 3 4 5 6 7 10 13 15 0,
  .nmForbid 0 1 3 4 5 6 7 11 12 13,
  .nmForbid 4 5 6 7 11 12 13 0 1 3,
  .nmForbid 5 6 7 11 12 13 0 1 3 4,
  .nmForbid 1 3 4 5 6 7 11 12 14 0,
  .nmForbid 1 3 4 5 6 7 11 13 14 0,
  .nmForbid 5 6 7 11 13 14 0 1 3 4,
  .nmForbid 0 1 3 4 5 6 7 11 13 15,
  .nmForbid 1 3 4 5 6 7 11 13 15 0,
  .nmForbid 0 1 3 4 5 6 7 11 14 15,
  .nmForbid 4 5 6 7 12 13 14 0 1 3,
  .nmForbid 5 6 7 12 13 14 0 1 3 4,
  .nmForbid 0 1 3 4 5 6 7 12 13 15,
  .nmForbid 1 3 4 5 6 7 12 13 15 0,
  .nmForbid 0 1 3 4 5 6 7 12 14 15,
  .nmForbid 0 1 3 4 5 6 7 13 14 15,
  .nmForbid 4 5 6 8 9 10 11 0 1 3,
  .nmForbid 4 5 6 8 9 10 12 0 1 3,
  .nmForbid 5 6 8 9 10 12 0 1 3 4,
  .nmForbid 4 5 6 8 9 10 13 0 1 3,
  .nmForbid 4 5 6 8 9 10 14 0 1 3,
  .nmForbid 5 6 8 9 12 13 0 1 3 4,
  .nmForbid 5 6 8 10 12 13 0 1 3 4,
  .nmForbid 4 5 6 8 10 13 14 0 1 3,
  .nmForbid 5 6 8 11 12 13 0 1 3 4,
  .nmForbid 4 5 6 8 12 13 14 0 1 3,
  .nmForbid 1 3 4 5 6 9 10 12 13 0,
  .nmForbid 5 6 9 10 12 13 0 1 3 4,
  .nmForbid 1 3 4 5 6 9 11 12 13 0,
  .nmForbid 0 1 3 4 5 6 9 11 13 15,
  .nmForbid 5 6 9 12 14 15 0 1 3 4,
  .nmForbid 4 5 6 10 11 12 13 0 1 3,
  .nmForbid 5 6 10 11 12 13 0 1 3 4,
  .nmForbid 5 6 10 11 12 14 0 1 3 4,
  .nmForbid 5 6 10 11 13 14 0 1 3 4,
  .nmForbid 5 6 10 11 14 15 0 1 3 4,
  .nmForbid 4 5 6 10 12 13 14 0 1 3,
  .nmForbid 5 6 10 12 13 14 0 1 3 4,
  .nmForbid 0 1 3 4 5 6 10 12 13 15,
  .nmForbid 5 6 10 12 14 15 0 1 3 4,
  .nmForbid 4 5 6 11 12 13 14 0 1 3,
  .nmForbid 0 1 3 4 5 6 12 13 14 15,
  .nmForbid 4 5 6 12 13 14 15 0 1 3,
  .nmForbid 5 6 12 13 14 15 0 1 3 4,
  .nmForbid 4 5 7 8 9 10 12 0 1 3,
  .nmForbid 4 5 7 8 9 12 14 0 1 3,
  .nmForbid 4 5 7 9 12 13 15 0 1 3,
  .nmForbid 4 5 7 10 11 12 13 0 1 3,
  .nmForbid 5 7 10 11 13 14 0 1 3 4,
  .nmForbid 5 7 10 11 14 15 0 1 3 4,
  .nmForbid 4 5 8 9 10 11 12 0 1 3,
  .nmForbid 4 5 8 9 10 11 13 0 1 3,
  .nmForbid 1 3 4 5 8 9 10 14 15 0,
  .nmForbid 1 3 4 5 8 9 11 12 13 0,
  .nmForbid 4 5 8 9 11 12 13 0 1 3,
  .nmForbid 4 5 8 9 11 12 14 0 1 3,
  .nmForbid 4 5 8 9 11 12 15 0 1 3,
  .nmForbid 4 5 8 9 12 13 14 0 1 3,
  .nmForbid 4 5 8 9 12 13 15 0 1 3,
  .nmForbid 3 4 5 8 10 11 12 13 0 1,
  .nmForbid 4 5 8 10 11 12 13 0 1 3,
  .nmForbid 5 8 10 11 12 13 0 1 3 4,
  .nmForbid 5 8 10 11 13 14 0 1 3 4,
  .nmForbid 4 5 8 10 12 13 14 0 1 3,
  .nmForbid 5 8 10 12 13 14 0 1 3 4,
  .nmForbid 1 3 4 5 8 11 12 14 15 0,
  .nmForbid 1 3 4 5 9 10 11 12 13 0,
  .nmForbid 1 3 4 5 9 10 12 13 14 0,
  .nmForbid 4 5 9 10 12 13 14 0 1 3,
  .nmForbid 4 5 9 11 13 14 15 0 1 3,
  .nmForbid 5 10 11 12 13 14 0 1 3 4,
  .nmForbid 4 5 10 11 12 13 15 0 1 3,
  .nmForbid 4 5 11 12 13 14 15 0 1 3,
  .nmForbid 1 3 4 6 7 9 11 13 14 0,
  .nmForbid 1 3 4 6 7 10 11 12 13 0,
  .nmForbid 0 1 3 4 6 7 11 12 13 15
]

private def k5L4Clauses_15 : List K5CoreClause := [
  .nmForbid 0 1 3 4 6 7 12 13 14 15,
  .nmForbid 1 3 4 6 8 9 10 12 13 0,
  .nmForbid 1 3 4 6 8 9 11 12 13 0,
  .nmForbid 1 3 4 6 9 10 11 12 13 0,
  .nmForbid 1 3 4 6 9 10 11 12 14 0,
  .nmForbid 1 3 4 6 9 10 11 13 14 0,
  .nmForbid 1 3 4 6 9 10 12 13 14 0,
  .nmForbid 4 7 8 9 10 11 12 0 1 3,
  .nmForbid 1 3 4 7 8 9 10 11 13 0,
  .nmForbid 1 3 4 7 8 9 10 12 14 0,
  .nmForbid 4 7 8 9 10 12 14 0 1 3,
  .nmForbid 4 7 8 9 10 13 14 0 1 3,
  .nmForbid 4 7 8 9 11 12 13 0 1 3,
  .nmForbid 4 7 8 9 12 13 14 0 1 3,
  .nmForbid 4 7 8 9 12 13 15 0 1 3,
  .nmForbid 1 3 4 7 8 9 12 14 15 0,
  .nmForbid 4 7 8 10 11 12 13 0 1 3,
  .nmForbid 7 8 10 11 12 13 0 1 3 4,
  .nmForbid 4 7 8 10 11 12 14 0 1 3,
  .nmForbid 4 7 8 10 11 12 15 0 1 3,
  .nmForbid 4 7 8 10 12 13 14 0 1 3,
  .nmForbid 4 7 8 10 12 13 15 0 1 3,
  .nmForbid 1 3 4 7 8 11 12 14 15 0,
  .nmForbid 4 7 8 12 13 14 15 0 1 3,
  .nmForbid 1 3 4 7 9 10 11 12 13 0,
  .nmForbid 4 7 9 10 11 12 14 0 1 3,
  .nmForbid 4 7 9 10 11 12 15 0 1 3,
  .nmForbid 1 3 4 7 10 11 12 13 14 0,
  .nmForbid 4 7 10 11 12 13 14 0 1 3,
  .nmForbid 1 3 4 7 10 11 12 14 15 0,
  .nmForbid 1 3 4 8 9 10 11 12 13 0,
  .nmForbid 4 8 9 10 11 12 13 0 1 3,
  .nmForbid 1 3 4 8 9 10 11 12 14 0,
  .nmForbid 4 8 9 10 11 12 15 0 1 3,
  .nmForbid 1 3 4 8 9 10 11 13 14 0,
  .nmForbid 1 3 4 8 9 10 11 14 15 0,
  .nmForbid 1 3 4 8 9 10 12 13 14 0,
  .nmForbid 4 8 9 10 12 13 14 0 1 3,
  .nmForbid 1 3 4 8 9 10 12 13 15 0,
  .nmForbid 1 3 4 8 9 10 12 14 15 0,
  .nmForbid 1 3 4 8 9 11 12 13 14 0,
  .nmForbid 0 1 3 4 8 9 11 13 14 15,
  .nmForbid 1 3 4 8 10 11 12 13 14 0,
  .nmForbid 4 8 10 11 12 13 14 0 1 3,
  .nmForbid 4 8 10 12 13 14 15 0 1 3,
  .nmForbid 1 3 4 9 10 11 12 13 14 0,
  .nmForbid 0 1 3 4 9 10 11 12 13 15,
  .nmForbid 1 3 4 9 10 11 13 14 15 0,
  .nmForbid 0 1 3 4 10 11 12 13 14 15,
  .nmForbid 1 3 4 10 11 12 13 14 15 0,
  .nmForbid 6 7 8 9 12 13 0 1 3 5,
  .nmForbid 6 7 8 10 12 13 0 1 3 5,
  .nmForbid 6 7 10 11 12 13 0 1 3 5,
  .nmForbid 6 7 10 11 13 14 0 1 3 5,
  .nmForbid 6 7 10 12 13 14 0 1 3 5,
  .nmForbid 0 1 3 5 6 7 10 12 13 15,
  .nmForbid 0 1 3 5 6 7 10 12 14 15,
  .nmForbid 6 7 11 12 13 14 0 1 3 5,
  .nmForbid 5 6 8 9 11 12 14 0 1 3,
  .nmForbid 6 8 9 12 13 14 0 1 3 5,
  .nmForbid 6 8 10 11 12 13 0 1 3 5,
  .nmForbid 6 8 10 11 13 14 0 1 3 5,
  .nmForbid 6 8 10 12 13 14 0 1 3 5,
  .nmForbid 0 1 3 5 6 8 10 12 13 15,
  .nmForbid 6 8 11 12 13 14 0 1 3 5,
  .nmForbid 0 1 3 5 6 9 10 12 13 15,
  .nmForbid 5 7 8 9 11 12 14 0 1 3,
  .nmForbid 5 7 8 9 12 13 15 0 1 3,
  .nmForbid 5 7 8 11 12 13 14 0 1 3,
  .nmForbid 1 3 5 7 9 10 11 12 13 0,
  .nmForbid 1 3 5 7 9 10 11 12 14 0,
  .nmForbid 1 3 5 7 9 10 11 12 15 0,
  .nmForbid 1 3 5 7 9 10 12 13 14 0,
  .nmForbid 0 1 3 5 7 9 10 12 13 15,
  .nmForbid 5 7 10 12 13 14 15 0 1 3,
  .nmForbid 1 3 5 8 9 10 11 12 13 0,
  .nmForbid 1 3 5 8 9 10 11 12 14 0,
  .nmForbid 5 8 9 10 11 12 14 0 1 3,
  .nmForbid 1 3 5 8 9 10 11 12 15 0,
  .nmForbid 1 3 5 8 9 10 12 13 14 0
]

private def k5L4Clauses_16 : List K5CoreClause := [
  .nmForbid 0 1 3 5 8 9 10 12 13 15,
  .nmForbid 1 3 5 8 9 10 12 13 15 0,
  .nmForbid 0 1 3 5 8 9 10 12 14 15,
  .nmForbid 1 3 5 8 9 10 12 14 15 0,
  .nmForbid 0 1 3 5 9 10 11 12 13 15,
  .nmForbid 3 6 7 8 10 11 12 13 0 1,
  .nmForbid 6 7 8 10 11 12 13 0 1 3,
  .nmForbid 7 8 10 11 12 13 0 1 3 6,
  .nmForbid 6 8 9 10 11 12 13 0 1 3,
  .nmForbid 1 3 7 8 9 10 12 13 14 0,
  .nmForbid 0 1 3 7 8 9 11 13 14 15,
  .nmForbid 1 3 7 8 10 11 12 13 14 0,
  .nmForbid 9 10 11 12 13 14 0 1 3 7,
  .nmForbid 1 3 8 9 10 11 12 13 14 0,
  .nmForbid 0 1 3 8 9 10 11 12 13 15,
  .nmForbid 0 1 3 8 9 10 12 13 14 15,
  .nmForbid 0 1 3 8 10 11 12 13 14 15,
  .nmForbid 5 6 7 8 9 10 12 0 1 4,
  .nmForbid 5 6 7 8 9 10 13 0 1 4,
  .nmForbid 5 6 7 8 9 10 14 0 1 4,
  .nmForbid 5 6 7 8 9 12 14 0 1 4,
  .nmForbid 5 6 7 8 10 13 14 0 1 4,
  .nmForbid 6 7 8 10 13 14 0 1 4 5,
  .nmForbid 6 7 8 11 12 13 0 1 4 5,
  .nmForbid 0 1 4 5 6 7 8 11 13 15,
  .nmForbid 0 1 4 5 6 7 8 11 14 15,
  .nmForbid 5 6 7 8 12 13 14 0 1 4,
  .nmForbid 6 7 8 12 13 14 0 1 4 5,
  .nmForbid 0 1 4 5 6 7 8 12 13 15,
  .nmForbid 0 1 4 5 6 7 8 12 14 15,
  .nmForbid 6 7 9 10 13 14 0 1 4 5,
  .nmForbid 0 1 4 5 6 7 9 11 13 15,
  .nmForbid 0 1 4 5 6 7 9 11 14 15,
  .nmForbid 6 7 9 12 13 14 0 1 4 5,
  .nmForbid 0 1 4 5 6 7 9 12 13 15,
  .nmForbid 0 1 4 5 6 7 9 12 14 15,
  .nmForbid 5 6 7 10 11 12 13 0 1 4,
  .nmForbid 6 7 10 11 12 13 0 1 4 5,
  .nmForbid 6 7 10 11 12 14 0 1 4 5,
  .nmForbid 6 7 10 11 13 14 0 1 4 5,
  .nmForbid 0 1 4 5 6 7 10 11 13 15,
  .nmForbid 6 7 10 12 13 14 0 1 4 5,
  .nmForbid 0 1 4 5 6 7 10 12 13 15,
  .nmForbid 6 7 11 12 13 14 0 1 4 5,
  .nmForbid 0 1 4 5 6 7 11 12 13 15,
  .nmForbid 5 6 8 9 10 11 14 0 1 4,
  .nmForbid 5 6 8 9 11 12 13 0 1 4,
  .nmForbid 5 6 8 9 11 12 14 0 1 4,
  .nmForbid 5 6 8 9 11 12 15 0 1 4,
  .nmForbid 5 6 8 9 11 13 14 0 1 4,
  .nmForbid 6 8 9 12 13 14 0 1 4 5,
  .nmForbid 5 6 8 10 11 12 13 0 1 4,
  .nmForbid 5 6 8 10 11 12 14 0 1 4,
  .nmForbid 5 6 8 10 11 12 15 0 1 4,
  .nmForbid 5 6 8 10 12 13 14 0 1 4,
  .nmForbid 5 6 8 10 12 13 15 0 1 4,
  .nmForbid 5 6 8 11 12 13 14 0 1 4,
  .nmForbid 5 6 8 12 13 14 15 0 1 4,
  .nmForbid 6 9 10 11 13 14 0 1 4 5,
  .nmForbid 5 6 9 10 12 13 14 0 1 4,
  .nmForbid 6 9 10 12 13 14 0 1 4 5,
  .nmForbid 0 1 4 5 6 9 10 12 13 15,
  .nmForbid 5 6 9 10 12 13 15 0 1 4,
  .nmForbid 6 9 11 12 13 14 0 1 4 5,
  .nmForbid 5 6 10 11 12 13 14 0 1 4,
  .nmForbid 6 10 11 12 13 14 0 1 4 5,
  .nmForbid 5 6 10 11 12 13 15 0 1 4,
  .nmForbid 5 6 10 11 13 14 15 0 1 4,
  .nmForbid 5 6 11 12 13 14 15 0 1 4,
  .nmForbid 5 7 8 9 11 12 14 0 1 4,
  .nmForbid 5 7 8 9 11 12 15 0 1 4,
  .nmForbid 5 7 8 9 12 13 14 0 1 4,
  .nmForbid 5 7 8 10 11 12 13 0 1 4,
  .nmForbid 7 8 10 11 12 13 0 1 4 5,
  .nmForbid 5 7 8 11 12 13 14 0 1 4,
  .nmForbid 5 7 8 12 13 14 15 0 1 4,
  .nmForbid 5 7 9 10 11 12 13 0 1 4,
  .nmForbid 0 1 4 5 7 9 10 11 13 14,
  .nmForbid 0 1 4 5 7 9 10 12 13 15,
  .nmForbid 5 7 10 12 13 14 15 0 1 4
]

private def k5L4Clauses_17 : List K5CoreClause := [
  .nmForbid 5 7 11 12 13 14 15 0 1 4,
  .nmForbid 5 8 9 10 11 12 13 0 1 4,
  .nmForbid 0 1 4 5 8 9 10 11 13 15,
  .nmForbid 1 4 5 8 9 10 12 13 14 0,
  .nmForbid 5 8 9 10 12 13 14 0 1 4,
  .nmForbid 0 1 4 5 8 9 10 12 13 15,
  .nmForbid 1 4 5 8 9 10 12 14 15 0,
  .nmForbid 5 8 10 11 13 14 15 0 1 4,
  .nmForbid 5 8 11 12 13 14 15 0 1 4,
  .nmForbid 0 1 4 5 9 10 11 12 13 15,
  .nmForbid 5 9 10 11 13 14 15 0 1 4,
  .nmForbid 5 10 11 12 13 14 15 0 1 4,
  .nmForbid 1 4 6 7 8 9 12 13 14 0,
  .nmForbid 1 4 6 7 9 10 12 13 14 0,
  .nmForbid 0 1 4 6 7 9 10 12 13 15,
  .nmForbid 0 1 4 6 7 9 11 12 13 15,
  .nmForbid 1 4 6 7 10 11 12 13 14 0,
  .nmForbid 0 1 4 6 8 9 10 11 13 15,
  .nmForbid 1 4 6 8 9 10 12 13 15 0,
  .nmForbid 0 1 4 6 8 9 11 12 13 15,
  .nmForbid 1 4 6 8 10 11 12 13 14 0,
  .nmForbid 1 4 6 8 10 11 12 13 15 0,
  .nmForbid 0 1 4 6 9 10 11 12 13 15,
  .nmForbid 1 4 7 8 9 10 11 12 13 0,
  .nmForbid 1 4 7 8 9 10 11 13 14 0,
  .nmForbid 1 4 7 8 9 10 12 13 14 0,
  .nmForbid 0 1 4 7 8 9 10 12 13 15,
  .nmForbid 1 4 7 8 10 11 12 13 14 0,
  .nmForbid 0 1 4 7 9 10 11 12 13 15,
  .nmForbid 1 4 8 9 10 11 12 13 14 0,
  .nmForbid 0 1 4 8 9 10 11 12 13 15,
  .nmForbid 0 1 4 8 9 10 11 12 14 15,
  .nmForbid 1 4 8 9 10 11 13 14 15 0,
  .nmForbid 0 1 4 8 9 10 12 13 14 15,
  .nmForbid 1 4 8 9 11 12 13 14 15 0,
  .nmForbid 1 4 9 10 11 12 13 14 15 0,
  .nmForbid 6 7 8 9 10 11 12 0 1 5,
  .nmForbid 6 7 8 9 12 13 15 0 1 5,
  .nmForbid 6 7 8 9 13 14 15 0 1 5,
  .nmForbid 6 7 8 10 12 13 15 0 1 5,
  .nmForbid 6 7 8 12 13 14 15 0 1 5,
  .nmForbid 6 7 9 12 13 14 15 0 1 5,
  .nmForbid 7 10 11 12 13 14 0 1 5 6,
  .nmForbid 6 7 10 11 12 13 15 0 1 5,
  .nmForbid 6 7 10 12 13 14 15 0 1 5,
  .nmForbid 6 7 11 12 13 14 15 0 1 5,
  .nmForbid 0 1 5 6 9 10 11 12 13 15,
  .nmForbid 6 10 11 12 13 14 15 0 1 5,
  .nmForbid 1 5 7 8 9 10 12 13 14 0,
  .nmForbid 9 10 11 12 13 14 0 1 5 7,
  .nmForbid 0 1 5 8 9 10 11 12 13 15,
  .nmForbid 7 8 10 11 12 13 14 0 1 6,
  .nmForbid 1 6 7 8 10 11 12 13 15 0,
  .nmForbid 1 6 7 9 10 11 12 13 14 0,
  .nmForbid 0 1 6 8 10 11 12 13 14 15,
  .nmForbid 9 10 11 12 13 14 15 0 1 7,
  .nmForbid 1 8 9 10 11 12 13 14 15 0,
  .nmForbid 5 6 7 8 9 10 0 2 3 4,
  .nmForbid 0 2 3 4 5 6 7 8 11 13,
  .nmForbid 4 5 6 7 8 12 13 0 2 3,
  .nmForbid 5 6 7 8 12 13 0 2 3 4,
  .nmForbid 5 6 7 8 13 14 0 2 3 4,
  .nmForbid 4 5 6 7 9 10 11 0 2 3,
  .nmForbid 4 5 6 7 9 10 12 0 2 3,
  .nmForbid 4 5 6 7 9 10 13 0 2 3,
  .nmForbid 4 5 6 7 9 10 14 0 2 3,
  .nmForbid 4 5 6 7 9 10 15 0 2 3,
  .nmForbid 0 2 3 4 5 6 7 9 13 14,
  .nmForbid 0 2 3 4 5 6 7 9 13 15,
  .nmForbid 4 5 6 7 10 11 12 0 2 3,
  .nmForbid 4 5 6 7 10 11 13 0 2 3,
  .nmForbid 0 2 3 4 5 6 7 10 12 13,
  .nmForbid 5 6 7 10 12 13 0 2 3 4,
  .nmForbid 0 2 3 4 5 6 7 10 12 14,
  .nmForbid 4 5 6 7 10 13 14 0 2 3,
  .nmForbid 4 5 6 7 11 12 13 0 2 3,
  .nmForbid 5 6 7 11 12 13 0 2 3 4,
  .nmForbid 0 2 3 4 5 6 7 11 13 15,
  .nmForbid 0 2 3 4 5 6 7 11 14 15,
  .nmForbid 4 5 6 7 12 13 14 0 2 3
]

private def k5L4Clauses_18 : List K5CoreClause := [
  .nmForbid 5 6 7 12 13 14 0 2 3 4,
  .nmForbid 0 2 3 4 5 6 7 12 13 15,
  .nmForbid 0 2 3 4 5 6 7 12 14 15,
  .nmForbid 0 2 3 4 5 6 7 13 14 15,
  .nmForbid 4 5 6 8 9 10 11 0 2 3,
  .nmForbid 4 5 6 8 9 10 12 0 2 3,
  .nmForbid 5 6 8 9 10 12 0 2 3 4,
  .nmForbid 4 5 6 8 9 10 14 0 2 3,
  .nmForbid 5 6 8 9 11 12 0 2 3 4,
  .nmForbid 5 6 8 9 12 13 0 2 3 4,
  .nmForbid 4 5 6 8 9 12 14 0 2 3,
  .nmForbid 5 6 8 10 12 13 0 2 3 4,
  .nmForbid 4 5 6 8 10 13 14 0 2 3,
  .nmForbid 5 6 8 11 12 13 0 2 3 4,
  .nmForbid 3 4 5 6 8 11 14 15 0 2,
  .nmForbid 5 6 8 12 14 15 0 2 3 4,
  .nmForbid 4 5 6 9 10 12 14 0 2 3,
  .nmForbid 4 5 6 10 11 12 13 0 2 3,
  .nmForbid 4 5 6 10 12 13 14 0 2 3,
  .nmForbid 0 2 3 4 5 6 10 12 13 15,
  .nmForbid 4 5 6 10 12 13 15 0 2 3,
  .nmForbid 4 5 6 11 12 13 14 0 2 3,
  .nmForbid 5 6 11 12 13 14 0 2 3 4,
  .nmForbid 4 5 6 11 12 13 15 0 2 3,
  .nmForbid 0 2 3 4 5 6 11 12 14 15,
  .nmForbid 5 6 11 12 14 15 0 2 3 4,
  .nmForbid 0 2 3 4 5 6 12 13 14 15,
  .nmForbid 4 5 7 11 12 13 15 0 2 3,
  .nmForbid 3 4 5 8 9 10 12 13 0 2,
  .nmForbid 4 5 8 9 10 12 15 0 2 3,
  .nmForbid 4 5 8 9 10 13 14 0 2 3,
  .nmForbid 4 5 8 9 10 13 15 0 2 3,
  .nmForbid 3 4 5 8 9 11 12 13 0 2,
  .nmForbid 4 5 8 9 11 12 13 0 2 3,
  .nmForbid 4 5 8 9 11 12 14 0 2 3,
  .nmForbid 4 5 8 9 12 13 14 0 2 3,
  .nmForbid 4 5 8 10 11 12 13 0 2 3,
  .nmForbid 5 8 10 11 12 13 0 2 3 4,
  .nmForbid 4 5 8 10 11 12 15 0 2 3,
  .nmForbid 4 5 8 11 12 13 14 0 2 3,
  .nmForbid 4 5 8 11 12 13 15 0 2 3,
  .nmForbid 0 2 3 4 5 8 12 13 14 15,
  .nmForbid 4 5 9 10 11 12 13 0 2 3,
  .nmForbid 4 5 9 10 11 12 14 0 2 3,
  .nmForbid 4 5 9 10 12 13 14 0 2 3,
  .nmForbid 4 5 10 11 12 13 14 0 2 3,
  .nmForbid 4 5 10 11 12 13 15 0 2 3,
  .nmForbid 0 2 3 4 5 11 12 13 14 15,
  .nmForbid 4 6 7 8 9 10 12 0 2 3,
  .nmForbid 4 6 7 8 10 11 13 0 2 3,
  .nmForbid 3 4 6 7 9 10 12 14 0 2,
  .nmForbid 4 6 7 10 12 13 15 0 2 3,
  .nmForbid 4 6 7 11 12 13 14 0 2 3,
  .nmForbid 0 2 3 4 6 7 11 12 13 15,
  .nmForbid 0 2 3 4 6 7 11 12 14 15,
  .nmForbid 0 2 3 4 6 7 12 13 14 15,
  .nmForbid 4 6 8 9 10 11 13 0 2 3,
  .nmForbid 3 4 6 8 9 10 11 14 0 2,
  .nmForbid 4 6 8 9 10 11 15 0 2 3,
  .nmForbid 3 4 6 8 9 10 12 13 0 2,
  .nmForbid 4 6 8 9 10 12 14 0 2 3,
  .nmForbid 4 6 8 9 10 13 14 0 2 3,
  .nmForbid 4 6 8 9 11 12 13 0 2 3,
  .nmForbid 4 6 8 9 11 12 14 0 2 3,
  .nmForbid 4 6 8 9 11 12 15 0 2 3,
  .nmForbid 4 6 8 9 12 13 14 0 2 3,
  .nmForbid 3 4 6 8 10 11 12 13 0 2,
  .nmForbid 4 6 8 10 11 12 13 0 2 3,
  .nmForbid 4 6 8 10 11 12 15 0 2 3,
  .nmForbid 4 6 8 10 12 13 15 0 2 3,
  .nmForbid 4 6 8 11 12 13 14 0 2 3,
  .nmForbid 4 6 8 12 13 14 15 0 2 3,
  .nmForbid 4 6 9 10 11 12 15 0 2 3,
  .nmForbid 4 6 9 11 12 13 14 0 2 3,
  .nmForbid 4 6 10 11 12 13 14 0 2 3,
  .nmForbid 0 2 3 4 6 11 12 13 14 15,
  .nmForbid 4 7 8 9 10 12 14 0 2 3,
  .nmForbid 4 7 8 9 10 13 14 0 2 3,
  .nmForbid 4 7 8 9 10 13 15 0 2 3,
  .nmForbid 4 7 8 10 11 12 13 0 2 3
]

private def k5L4Clauses_19 : List K5CoreClause := [
  .nmForbid 4 7 8 10 12 13 15 0 2 3,
  .nmForbid 4 7 8 10 13 14 15 0 2 3,
  .nmForbid 4 7 8 11 12 13 14 0 2 3,
  .nmForbid 0 2 3 4 7 9 11 13 14 15,
  .nmForbid 0 2 3 4 7 9 12 13 14 15,
  .nmForbid 4 8 9 10 11 12 13 0 2 3,
  .nmForbid 4 8 9 10 11 12 15 0 2 3,
  .nmForbid 0 2 3 4 8 9 10 11 14 15,
  .nmForbid 4 8 9 10 12 13 14 0 2 3,
  .nmForbid 0 2 3 4 8 11 12 13 14 15,
  .nmForbid 3 4 9 10 11 12 13 15 0 2,
  .nmForbid 0 2 3 4 9 10 11 12 14 15,
  .nmForbid 0 2 3 4 9 10 12 13 14 15,
  .nmForbid 0 2 3 4 10 11 12 13 14 15,
  .nmForbid 5 6 7 8 9 10 12 0 2 3,
  .nmForbid 6 7 8 9 11 12 0 2 3 5,
  .nmForbid 5 6 7 8 9 12 13 0 2 3,
  .nmForbid 0 2 3 5 6 7 8 11 14 15,
  .nmForbid 0 2 3 5 6 7 8 12 14 15,
  .nmForbid 5 6 7 10 11 12 13 0 2 3,
  .nmForbid 0 2 3 5 6 7 10 12 14 15,
  .nmForbid 0 2 3 5 6 7 10 13 14 15,
  .nmForbid 0 2 3 5 6 7 11 12 13 15,
  .nmForbid 0 2 3 5 6 7 11 12 14 15,
  .nmForbid 3 5 6 8 9 10 12 13 0 2,
  .nmForbid 5 6 8 10 11 12 13 0 2 3,
  .nmForbid 5 6 9 10 11 12 13 0 2 3,
  .nmForbid 0 2 3 5 6 9 10 12 14 15,
  .nmForbid 0 2 3 5 7 9 10 13 14 15,
  .nmForbid 5 8 9 10 11 12 13 0 2 3,
  .nmForbid 5 8 9 10 11 12 14 0 2 3,
  .nmForbid 0 2 3 5 8 9 10 12 14 15,
  .nmForbid 0 2 3 5 9 10 11 12 14 15,
  .nmForbid 0 2 3 5 9 10 12 13 14 15,
  .nmForbid 3 5 10 11 12 13 14 15 0 2,
  .nmForbid 6 7 8 9 11 12 13 0 2 3,
  .nmForbid 6 7 8 10 11 12 13 0 2 3,
  .nmForbid 0 2 3 6 7 9 11 13 14 15,
  .nmForbid 3 6 8 9 11 12 13 14 0 2,
  .nmForbid 3 6 9 10 11 12 13 15 0 2,
  .nmForbid 3 6 9 10 11 12 14 15 0 2,
  .nmForbid 3 6 10 11 12 13 14 15 0 2,
  .nmForbid 0 2 3 7 8 9 10 11 14 15,
  .nmForbid 0 2 3 7 8 9 11 13 14 15,
  .nmForbid 0 2 3 7 9 10 12 13 14 15,
  .nmForbid 3 7 10 11 12 13 14 15 0 2,
  .nmForbid 0 2 3 8 9 10 11 12 13 14,
  .nmForbid 0 2 3 8 9 10 11 12 13 15,
  .nmForbid 3 8 9 10 11 12 13 15 0 2,
  .nmForbid 0 2 3 8 9 10 11 12 14 15,
  .nmForbid 3 8 9 10 11 12 14 15 0 2,
  .nmForbid 0 2 3 8 9 10 12 13 14 15,
  .nmForbid 0 2 3 8 10 11 12 13 14 15,
  .nmForbid 5 6 7 8 9 10 11 0 2 4,
  .nmForbid 5 6 7 8 9 10 12 0 2 4,
  .nmForbid 5 6 7 8 9 10 13 0 2 4,
  .nmForbid 5 6 7 8 9 10 14 0 2 4,
  .nmForbid 5 6 7 8 9 10 15 0 2 4,
  .nmForbid 5 6 7 8 9 11 12 0 2 4,
  .nmForbid 5 6 7 8 9 12 14 0 2 4,
  .nmForbid 5 6 7 8 10 11 12 0 2 4,
  .nmForbid 6 7 8 10 11 12 0 2 4 5,
  .nmForbid 6 7 8 10 13 14 0 2 4 5,
  .nmForbid 0 2 4 5 6 7 8 11 13 15,
  .nmForbid 0 2 4 5 6 7 8 11 14 15,
  .nmForbid 6 7 8 11 14 15 0 2 4 5,
  .nmForbid 0 2 4 5 6 7 8 12 14 15,
  .nmForbid 6 7 8 12 14 15 0 2 4 5,
  .nmForbid 5 6 7 9 10 11 13 0 2 4,
  .nmForbid 5 6 7 9 10 12 13 0 2 4,
  .nmForbid 6 7 9 10 13 14 0 2 4 5,
  .nmForbid 5 6 7 9 11 12 13 0 2 4,
  .nmForbid 0 2 4 5 6 7 9 11 13 15,
  .nmForbid 0 2 4 5 6 7 9 11 14 15,
  .nmForbid 0 2 4 5 6 7 9 12 14 15,
  .nmForbid 5 6 7 10 11 12 13 0 2 4,
  .nmForbid 5 6 7 10 12 13 14 0 2 4,
  .nmForbid 5 6 7 10 12 13 15 0 2 4,
  .nmForbid 0 2 4 5 6 7 10 12 14 15,
  .nmForbid 5 6 7 11 12 13 14 0 2 4
]

private def k5L4Clauses_20 : List K5CoreClause := [
  .nmForbid 6 7 11 12 13 14 0 2 4 5,
  .nmForbid 5 6 7 11 12 13 15 0 2 4,
  .nmForbid 0 2 4 5 6 7 11 12 14 15,
  .nmForbid 6 7 11 12 14 15 0 2 4 5,
  .nmForbid 5 6 7 12 13 14 15 0 2 4,
  .nmForbid 5 6 8 9 10 11 12 0 2 4,
  .nmForbid 5 6 8 9 10 11 13 0 2 4,
  .nmForbid 5 6 8 9 10 12 13 0 2 4,
  .nmForbid 5 6 8 9 10 13 14 0 2 4,
  .nmForbid 5 6 8 9 11 12 13 0 2 4,
  .nmForbid 5 6 8 9 11 12 14 0 2 4,
  .nmForbid 5 6 8 9 11 13 14 0 2 4,
  .nmForbid 5 6 8 9 12 13 14 0 2 4,
  .nmForbid 5 6 8 9 12 13 15 0 2 4,
  .nmForbid 5 6 8 10 11 12 13 0 2 4,
  .nmForbid 5 6 8 10 11 12 14 0 2 4,
  .nmForbid 5 6 8 10 11 12 15 0 2 4,
  .nmForbid 5 6 8 10 12 13 15 0 2 4,
  .nmForbid 5 6 8 11 12 13 14 0 2 4,
  .nmForbid 5 6 8 12 13 14 15 0 2 4,
  .nmForbid 5 6 9 10 11 12 14 0 2 4,
  .nmForbid 6 9 10 12 14 15 0 2 4 5,
  .nmForbid 5 6 10 11 12 13 14 0 2 4,
  .nmForbid 5 6 10 11 12 13 15 0 2 4,
  .nmForbid 5 6 10 11 13 14 15 0 2 4,
  .nmForbid 5 6 11 12 13 14 15 0 2 4,
  .nmForbid 5 7 8 9 11 12 15 0 2 4,
  .nmForbid 5 7 8 10 12 13 15 0 2 4,
  .nmForbid 5 7 8 10 13 14 15 0 2 4,
  .nmForbid 5 7 8 11 12 13 14 0 2 4,
  .nmForbid 5 8 9 10 11 12 13 0 2 4,
  .nmForbid 5 8 9 10 11 12 14 0 2 4,
  .nmForbid 2 4 5 8 9 10 12 13 15 0,
  .nmForbid 5 8 9 11 12 13 14 0 2 4,
  .nmForbid 5 8 10 11 13 14 15 0 2 4,
  .nmForbid 0 2 4 5 9 10 11 12 14 15,
  .nmForbid 5 10 11 12 13 14 15 0 2 4,
  .nmForbid 4 6 7 8 9 10 12 13 0 2,
  .nmForbid 4 6 7 8 9 10 12 14 0 2,
  .nmForbid 4 6 7 8 9 10 12 15 0 2,
  .nmForbid 4 6 7 8 9 10 14 15 0 2,
  .nmForbid 4 6 8 9 10 11 12 14 0 2,
  .nmForbid 4 6 8 9 10 11 12 15 0 2,
  .nmForbid 4 6 8 9 11 12 13 14 0 2,
  .nmForbid 4 6 9 10 11 12 13 15 0 2,
  .nmForbid 0 2 4 6 9 10 11 12 14 15,
  .nmForbid 4 6 9 10 11 12 14 15 0 2,
  .nmForbid 4 6 10 11 12 13 14 15 0 2,
  .nmForbid 0 2 4 7 9 10 11 12 14 15,
  .nmForbid 4 7 10 11 12 13 14 15 0 2,
  .nmForbid 0 2 4 8 9 10 11 12 13 15,
  .nmForbid 4 8 9 10 11 12 13 15 0 2,
  .nmForbid 0 2 4 8 9 10 11 12 14 15,
  .nmForbid 2 4 8 9 10 11 13 14 15 0,
  .nmForbid 0 2 4 8 9 10 12 13 14 15,
  .nmForbid 0 2 4 8 10 11 12 13 14 15,
  .nmForbid 4 8 10 11 12 13 14 15 0 2,
  .nmForbid 5 6 7 8 9 10 12 13 0 2,
  .nmForbid 5 6 7 8 9 10 12 14 0 2,
  .nmForbid 6 7 8 9 10 13 14 0 2 5,
  .nmForbid 6 7 8 9 11 12 14 0 2 5,
  .nmForbid 6 7 8 9 12 13 14 0 2 5,
  .nmForbid 6 7 8 10 11 12 13 0 2 5,
  .nmForbid 6 7 8 10 11 13 14 0 2 5,
  .nmForbid 6 7 8 10 12 13 14 0 2 5,
  .nmForbid 6 7 8 10 13 14 15 0 2 5,
  .nmForbid 6 7 8 11 12 13 14 0 2 5,
  .nmForbid 6 7 8 12 13 14 15 0 2 5,
  .nmForbid 6 7 9 12 13 14 15 0 2 5,
  .nmForbid 7 10 11 12 13 14 0 2 5 6,
  .nmForbid 6 7 10 12 13 14 15 0 2 5,
  .nmForbid 6 7 11 12 13 14 15 0 2 5,
  .nmForbid 5 6 8 10 11 12 13 14 0 2,
  .nmForbid 9 10 11 12 13 14 0 2 5 7,
  .nmForbid 0 2 5 8 9 10 11 12 13 15,
  .nmForbid 0 2 5 8 9 10 12 13 14 15,
  .nmForbid 7 8 10 11 12 13 14 0 2 6,
  .nmForbid 6 7 9 11 12 13 14 15 0 2,
  .nmForbid 6 7 10 11 12 13 14 15 0 2,
  .nmForbid 6 8 9 10 11 12 13 15 0 2
]

private def k5L4Clauses_21 : List K5CoreClause := [
  .nmForbid 0 2 7 8 9 10 11 12 13 15,
  .nmForbid 0 2 8 9 10 11 12 13 14 15,
  .nmForbid 5 6 7 8 9 10 11 0 3 4,
  .nmForbid 5 6 7 8 9 10 12 0 3 4,
  .nmForbid 5 6 7 8 9 10 13 0 3 4,
  .nmForbid 5 6 7 8 9 10 14 0 3 4,
  .nmForbid 6 7 8 9 12 13 0 3 4 5,
  .nmForbid 5 6 7 8 9 12 14 0 3 4,
  .nmForbid 6 7 8 10 13 14 0 3 4 5,
  .nmForbid 6 7 8 11 12 13 0 3 4 5,
  .nmForbid 6 7 8 12 13 14 0 3 4 5,
  .nmForbid 6 7 8 13 14 15 0 3 4 5,
  .nmForbid 6 7 9 10 13 14 0 3 4 5,
  .nmForbid 5 6 7 9 11 13 15 0 3 4,
  .nmForbid 6 7 9 12 13 14 0 3 4 5,
  .nmForbid 5 6 7 9 12 13 15 0 3 4,
  .nmForbid 6 7 9 13 14 15 0 3 4 5,
  .nmForbid 5 6 7 10 11 12 13 0 3 4,
  .nmForbid 6 7 10 12 13 14 0 3 4 5,
  .nmForbid 6 7 11 12 13 14 0 3 4 5,
  .nmForbid 6 7 11 12 14 15 0 3 4 5,
  .nmForbid 5 6 7 12 13 14 15 0 3 4,
  .nmForbid 6 7 12 13 14 15 0 3 4 5,
  .nmForbid 5 6 8 9 10 11 12 0 3 4,
  .nmForbid 5 6 8 9 10 11 13 0 3 4,
  .nmForbid 4 5 6 8 9 10 12 13 0 3,
  .nmForbid 5 6 8 9 10 12 13 0 3 4,
  .nmForbid 5 6 8 9 10 13 14 0 3 4,
  .nmForbid 5 6 8 9 11 12 13 0 3 4,
  .nmForbid 5 6 8 9 11 12 14 0 3 4,
  .nmForbid 5 6 8 9 11 12 15 0 3 4,
  .nmForbid 5 6 8 9 12 13 14 0 3 4,
  .nmForbid 5 6 8 9 12 13 15 0 3 4,
  .nmForbid 4 5 6 8 10 11 12 13 0 3,
  .nmForbid 5 6 8 10 11 12 13 0 3 4,
  .nmForbid 5 6 8 10 11 12 14 0 3 4,
  .nmForbid 5 6 8 10 11 12 15 0 3 4,
  .nmForbid 5 6 8 10 12 13 14 0 3 4,
  .nmForbid 5 6 8 10 12 13 15 0 3 4,
  .nmForbid 5 6 8 11 12 13 14 0 3 4,
  .nmForbid 6 8 11 12 13 14 0 3 4 5,
  .nmForbid 5 6 8 11 12 13 15 0 3 4,
  .nmForbid 5 6 8 12 13 14 15 0 3 4,
  .nmForbid 5 6 9 10 11 12 15 0 3 4,
  .nmForbid 5 6 9 10 12 13 14 0 3 4,
  .nmForbid 5 6 9 10 12 13 15 0 3 4,
  .nmForbid 6 9 10 12 14 15 0 3 4 5,
  .nmForbid 6 9 11 12 13 14 0 3 4 5,
  .nmForbid 6 9 11 12 14 15 0 3 4 5,
  .nmForbid 6 10 11 12 13 14 0 3 4 5,
  .nmForbid 5 6 10 11 12 13 15 0 3 4,
  .nmForbid 6 10 11 12 14 15 0 3 4 5,
  .nmForbid 5 6 10 11 13 14 15 0 3 4,
  .nmForbid 5 6 11 12 13 14 15 0 3 4,
  .nmForbid 5 7 8 9 10 11 13 0 3 4,
  .nmForbid 5 7 8 9 10 12 13 0 3 4,
  .nmForbid 5 7 8 9 11 12 13 0 3 4,
  .nmForbid 5 7 9 10 11 12 14 0 3 4,
  .nmForbid 5 7 10 11 13 14 15 0 3 4,
  .nmForbid 5 7 11 12 13 14 15 0 3 4,
  .nmForbid 7 11 12 13 14 15 0 3 4 5,
  .nmForbid 5 8 9 10 11 12 13 0 3 4,
  .nmForbid 5 8 9 10 11 12 14 0 3 4,
  .nmForbid 5 8 9 10 11 12 15 0 3 4,
  .nmForbid 5 8 9 10 12 13 14 0 3 4,
  .nmForbid 5 8 9 11 12 13 14 0 3 4,
  .nmForbid 5 8 10 11 13 14 15 0 3 4,
  .nmForbid 5 8 11 12 13 14 15 0 3 4,
  .nmForbid 0 3 4 5 9 10 11 12 14 15,
  .nmForbid 5 9 10 11 13 14 15 0 3 4,
  .nmForbid 4 6 7 8 9 10 11 12 0 3,
  .nmForbid 4 6 7 8 9 10 11 13 0 3,
  .nmForbid 4 6 7 8 9 10 12 13 0 3,
  .nmForbid 4 6 7 8 9 10 12 14 0 3,
  .nmForbid 4 6 7 8 9 10 12 15 0 3,
  .nmForbid 4 6 7 8 9 10 13 15 0 3,
  .nmForbid 4 6 7 8 9 10 14 15 0 3,
  .nmForbid 4 6 7 8 9 11 12 13 0 3,
  .nmForbid 4 6 7 8 10 11 12 13 0 3,
  .nmForbid 7 8 12 13 14 15 0 3 4 6
]

private def k5L4Clauses_22 : List K5CoreClause := [
  .nmForbid 7 9 12 13 14 15 0 3 4 6,
  .nmForbid 4 6 7 10 11 12 13 14 0 3,
  .nmForbid 4 6 7 10 12 13 14 15 0 3,
  .nmForbid 7 11 12 13 14 15 0 3 4 6,
  .nmForbid 4 6 8 9 10 11 13 14 0 3,
  .nmForbid 4 6 8 9 10 12 14 15 0 3,
  .nmForbid 4 6 8 9 11 12 13 14 0 3,
  .nmForbid 4 6 8 10 11 12 13 14 0 3,
  .nmForbid 0 3 4 6 8 10 11 12 14 15,
  .nmForbid 4 6 9 10 11 12 13 14 0 3,
  .nmForbid 4 6 9 10 11 12 13 15 0 3,
  .nmForbid 0 3 4 6 9 10 11 12 14 15,
  .nmForbid 4 6 9 10 11 12 14 15 0 3,
  .nmForbid 4 6 9 11 12 13 14 15 0 3,
  .nmForbid 4 6 10 11 12 13 14 15 0 3,
  .nmForbid 0 3 4 7 8 9 10 11 13 15,
  .nmForbid 4 7 9 10 11 12 13 15 0 3,
  .nmForbid 0 3 4 7 9 10 11 12 14 15,
  .nmForbid 4 7 9 10 11 12 14 15 0 3,
  .nmForbid 4 7 9 11 12 13 14 15 0 3,
  .nmForbid 4 8 9 10 11 12 13 14 0 3,
  .nmForbid 4 8 9 10 11 12 13 15 0 3,
  .nmForbid 0 3 4 8 9 10 11 12 14 15,
  .nmForbid 4 8 9 10 11 12 14 15 0 3,
  .nmForbid 0 3 4 8 9 10 12 13 14 15,
  .nmForbid 4 8 9 11 12 13 14 15 0 3,
  .nmForbid 0 3 4 8 10 11 12 13 14 15,
  .nmForbid 4 8 10 11 12 13 14 15 0 3,
  .nmForbid 6 7 8 9 10 11 12 0 3 5,
  .nmForbid 6 7 8 9 10 11 14 0 3 5,
  .nmForbid 5 6 7 8 9 10 12 13 0 3,
  .nmForbid 5 6 7 8 9 10 12 14 0 3,
  .nmForbid 6 7 8 9 10 12 14 0 3 5,
  .nmForbid 6 7 8 9 10 13 15 0 3 5,
  .nmForbid 6 7 8 9 11 12 13 0 3 5,
  .nmForbid 6 7 8 9 11 12 14 0 3 5,
  .nmForbid 6 7 8 9 11 13 15 0 3 5,
  .nmForbid 6 7 8 9 12 13 14 0 3 5,
  .nmForbid 6 7 8 10 11 12 13 0 3 5,
  .nmForbid 6 7 8 10 11 12 15 0 3 5,
  .nmForbid 6 7 8 10 12 13 14 0 3 5,
  .nmForbid 6 7 8 11 12 13 14 0 3 5,
  .nmForbid 6 7 8 11 12 13 15 0 3 5,
  .nmForbid 6 7 9 10 11 12 15 0 3 5,
  .nmForbid 6 7 10 11 12 13 15 0 3 5,
  .nmForbid 7 10 11 12 14 15 0 3 5 6,
  .nmForbid 7 10 12 13 14 15 0 3 5 6,
  .nmForbid 7 11 12 13 14 15 0 3 5 6,
  .nmForbid 6 8 9 10 11 12 13 0 3 5,
  .nmForbid 5 6 8 9 10 11 12 14 0 3,
  .nmForbid 6 8 9 10 11 12 15 0 3 5,
  .nmForbid 5 6 8 9 11 12 13 14 0 3,
  .nmForbid 9 10 12 13 14 15 0 3 5 6,
  .nmForbid 7 8 9 11 12 13 14 0 3 5,
  .nmForbid 9 10 12 13 14 15 0 3 5 7,
  .nmForbid 0 3 5 8 9 10 12 13 14 15,
  .nmForbid 9 10 12 13 14 15 0 3 5 8,
  .nmForbid 5 8 9 11 12 13 14 15 0 3,
  .nmForbid 7 8 9 10 11 12 13 0 3 6,
  .nmForbid 7 8 9 10 12 13 15 0 3 6,
  .nmForbid 7 8 10 11 12 13 14 0 3 6,
  .nmForbid 6 8 9 10 11 12 13 14 0 3,
  .nmForbid 0 3 7 8 9 10 12 13 14 15,
  .nmForbid 6 7 8 9 10 11 12 0 4 5,
  .nmForbid 5 6 7 8 9 10 11 13 0 4,
  .nmForbid 6 7 8 9 10 11 13 0 4 5,
  .nmForbid 5 6 7 8 9 10 12 13 0 4,
  .nmForbid 5 6 7 8 9 10 12 14 0 4,
  .nmForbid 5 6 7 8 9 10 12 15 0 4,
  .nmForbid 5 6 7 8 9 10 14 15 0 4,
  .nmForbid 6 7 8 9 11 12 13 0 4 5,
  .nmForbid 6 7 8 9 11 12 14 0 4 5,
  .nmForbid 6 7 8 9 12 13 14 0 4 5,
  .nmForbid 5 6 7 8 9 12 14 15 0 4,
  .nmForbid 5 6 7 8 10 11 12 13 0 4,
  .nmForbid 6 7 8 10 11 12 13 0 4 5,
  .nmForbid 6 7 8 10 11 12 14 0 4 5,
  .nmForbid 6 7 8 10 11 12 15 0 4 5,
  .nmForbid 6 7 8 11 12 13 14 0 4 5,
  .nmForbid 6 7 8 11 13 14 15 0 4 5
]

private def k5L4Clauses_23 : List K5CoreClause := [
  .nmForbid 6 7 8 12 13 14 15 0 4 5,
  .nmForbid 7 8 12 13 14 15 0 4 5 6,
  .nmForbid 5 6 7 9 10 11 12 13 0 4,
  .nmForbid 6 7 9 10 11 12 15 0 4 5,
  .nmForbid 5 6 7 10 11 12 13 14 0 4,
  .nmForbid 6 7 10 11 12 13 14 0 4 5,
  .nmForbid 7 10 11 12 13 14 0 4 5 6,
  .nmForbid 5 6 7 10 11 12 13 15 0 4,
  .nmForbid 6 7 10 11 13 14 15 0 4 5,
  .nmForbid 6 7 10 12 13 14 15 0 4 5,
  .nmForbid 6 7 11 12 13 14 15 0 4 5,
  .nmForbid 7 11 12 13 14 15 0 4 5 6,
  .nmForbid 5 6 8 9 10 11 12 14 0 4,
  .nmForbid 5 6 8 9 11 12 13 14 0 4,
  .nmForbid 5 6 8 10 11 12 13 14 0 4,
  .nmForbid 6 9 10 11 12 13 14 0 4 5,
  .nmForbid 5 6 9 10 11 12 13 15 0 4,
  .nmForbid 5 6 9 10 11 12 14 15 0 4,
  .nmForbid 5 6 10 11 12 13 14 15 0 4,
  .nmForbid 0 4 5 7 9 10 12 13 14 15,
  .nmForbid 5 8 9 10 11 12 13 14 0 4,
  .nmForbid 0 4 5 8 9 10 12 13 14 15,
  .nmForbid 9 10 12 13 14 15 0 4 5 8,
  .nmForbid 0 4 5 8 10 11 12 13 14 15,
  .nmForbid 5 8 10 11 12 13 14 15 0 4,
  .nmForbid 7 8 10 11 13 14 15 0 4 6,
  .nmForbid 7 9 10 11 12 13 14 0 4 6,
  .nmForbid 0 4 7 8 9 10 12 13 14 15,
  .nmForbid 10 11 12 13 14 15 0 4 8 9,
  .nmForbid 0 5 6 7 8 9 11 13 14 15,
  .nmForbid 7 8 10 11 13 14 15 0 5 6,
  .nmForbid 7 10 11 12 13 14 15 0 5 6,
  .nmForbid 0 5 6 8 9 10 12 13 14 15,
  .nmForbid 6 8 9 10 12 13 14 15 0 5,
  .nmForbid 6 9 10 11 12 13 14 15 0 5,
  .nmForbid 10 11 12 13 14 15 0 5 8 9,
  .nmForbid 7 8 10 11 12 13 14 15 0 6,
  .nmForbid 4 5 6 7 8 11 13 1 2 3,
  .nmForbid 2 3 4 5 6 7 8 12 13 1,
  .nmForbid 4 5 6 7 8 12 13 1 2 3,
  .nmForbid 4 5 6 7 9 10 13 1 2 3,
  .nmForbid 4 5 6 7 9 12 13 1 2 3,
  .nmForbid 1 2 3 4 5 6 7 10 11 13,
  .nmForbid 2 3 4 5 6 7 10 11 13 1,
  .nmForbid 4 5 6 7 10 11 13 1 2 3,
  .nmForbid 5 6 7 10 11 14 1 2 3 4,
  .nmForbid 2 3 4 5 6 7 10 12 13 1,
  .nmForbid 5 6 7 10 12 13 1 2 3 4,
  .nmForbid 5 6 7 10 13 14 1 2 3 4,
  .nmForbid 2 3 4 5 6 7 11 12 13 1,
  .nmForbid 4 5 6 7 11 12 13 1 2 3,
  .nmForbid 1 2 3 4 5 6 7 12 13 15,
  .nmForbid 4 5 6 8 9 10 11 1 2 3,
  .nmForbid 4 5 6 8 9 10 12 1 2 3,
  .nmForbid 4 5 6 8 9 10 13 1 2 3,
  .nmForbid 5 6 8 10 11 14 1 2 3 4,
  .nmForbid 5 6 8 10 12 13 1 2 3 4,
  .nmForbid 2 3 4 5 6 9 10 11 13 1,
  .nmForbid 5 6 9 10 12 13 1 2 3 4,
  .nmForbid 2 3 4 5 6 9 11 13 14 1,
  .nmForbid 5 6 10 12 14 15 1 2 3 4,
  .nmForbid 5 6 11 12 13 14 1 2 3 4,
  .nmForbid 5 6 11 12 14 15 1 2 3 4,
  .nmForbid 5 6 11 13 14 15 1 2 3 4,
  .nmForbid 4 5 7 8 9 10 12 1 2 3,
  .nmForbid 4 5 7 8 9 10 13 1 2 3,
  .nmForbid 4 5 7 8 11 12 14 1 2 3,
  .nmForbid 4 5 7 8 12 13 14 1 2 3,
  .nmForbid 5 7 8 13 14 15 1 2 3 4,
  .nmForbid 2 3 4 5 7 9 10 11 13 1,
  .nmForbid 2 3 4 5 7 9 10 12 13 1,
  .nmForbid 5 7 11 13 14 15 1 2 3 4,
  .nmForbid 5 8 9 10 11 12 1 2 3 4,
  .nmForbid 3 4 5 8 9 10 12 13 1 2,
  .nmForbid 4 5 8 9 11 12 13 1 2 3,
  .nmForbid 4 5 8 9 11 12 14 1 2 3,
  .nmForbid 3 4 5 10 11 12 13 14 1 2,
  .nmForbid 4 5 10 11 12 13 14 1 2 3,
  .nmForbid 4 5 10 11 13 14 15 1 2 3,
  .nmForbid 4 5 10 12 13 14 15 1 2 3
]

private def k5L4Clauses_24 : List K5CoreClause := [
  .nmForbid 2 3 4 6 7 9 11 13 14 1,
  .nmForbid 4 6 7 12 13 14 15 1 2 3,
  .nmForbid 4 6 8 9 10 11 12 1 2 3,
  .nmForbid 2 3 4 6 8 9 10 12 13 1,
  .nmForbid 2 3 4 6 8 9 11 12 13 1,
  .nmForbid 3 4 6 8 10 11 12 13 1 2,
  .nmForbid 4 6 8 12 13 14 15 1 2 3,
  .nmForbid 2 3 4 6 9 10 11 12 13 1,
  .nmForbid 4 6 10 11 12 13 14 1 2 3,
  .nmForbid 4 6 10 11 12 13 15 1 2 3,
  .nmForbid 4 6 10 12 13 14 15 1 2 3,
  .nmForbid 4 7 10 11 12 13 14 1 2 3,
  .nmForbid 2 3 4 8 9 10 11 12 13 1,
  .nmForbid 2 3 4 8 9 10 11 12 15 1,
  .nmForbid 3 4 8 9 10 11 12 15 1 2,
  .nmForbid 3 4 8 9 10 11 13 15 1 2,
  .nmForbid 2 3 4 8 9 10 12 13 15 1,
  .nmForbid 2 3 4 8 9 10 13 14 15 1,
  .nmForbid 4 8 10 11 12 13 14 1 2 3,
  .nmForbid 3 4 9 10 11 12 13 15 1 2,
  .nmForbid 5 6 7 8 9 10 12 1 2 3,
  .nmForbid 5 6 7 8 9 12 13 1 2 3,
  .nmForbid 6 7 8 10 12 13 1 2 3 5,
  .nmForbid 5 6 7 10 11 12 13 1 2 3,
  .nmForbid 6 7 11 12 13 14 1 2 3 5,
  .nmForbid 6 7 11 12 14 15 1 2 3 5,
  .nmForbid 3 5 6 8 9 10 12 13 1 2,
  .nmForbid 5 6 8 10 11 12 13 1 2 3,
  .nmForbid 2 3 5 6 9 10 11 12 13 1,
  .nmForbid 5 7 10 11 12 13 15 1 2 3,
  .nmForbid 2 3 5 8 9 10 11 12 13 1,
  .nmForbid 2 3 5 8 9 10 12 13 14 1,
  .nmForbid 2 3 5 8 9 11 12 13 14 1,
  .nmForbid 3 5 9 10 11 12 13 15 1 2,
  .nmForbid 3 5 9 10 11 12 14 15 1 2,
  .nmForbid 3 6 7 8 9 10 11 15 1 2,
  .nmForbid 3 6 7 8 9 10 12 13 1 2,
  .nmForbid 2 3 6 8 9 10 11 12 15 1,
  .nmForbid 2 3 7 8 9 10 11 12 15 1,
  .nmForbid 2 3 7 8 10 11 12 13 14 1,
  .nmForbid 3 7 9 10 11 12 13 15 1 2,
  .nmForbid 3 7 9 10 11 12 14 15 1 2,
  .nmForbid 9 10 11 13 14 15 1 2 3 7,
  .nmForbid 3 7 10 11 12 13 14 15 1 2,
  .nmForbid 3 8 9 10 11 12 13 14 1 2,
  .nmForbid 1 2 3 8 9 10 11 12 13 15,
  .nmForbid 3 8 9 10 11 12 13 15 1 2,
  .nmForbid 3 8 9 10 11 12 14 15 1 2,
  .nmForbid 5 6 7 8 9 10 11 1 2 4,
  .nmForbid 5 6 7 8 9 10 12 1 2 4,
  .nmForbid 5 6 7 8 9 10 13 1 2 4,
  .nmForbid 5 6 7 8 9 10 14 1 2 4,
  .nmForbid 5 6 7 8 9 12 14 1 2 4,
  .nmForbid 5 6 7 8 10 11 12 1 2 4,
  .nmForbid 1 2 4 5 6 7 8 12 13 15,
  .nmForbid 6 7 9 10 13 14 1 2 4 5,
  .nmForbid 5 6 7 9 11 12 14 1 2 4,
  .nmForbid 5 6 7 9 11 12 15 1 2 4,
  .nmForbid 2 4 5 6 7 9 11 13 14 1,
  .nmForbid 6 7 9 12 13 14 1 2 4 5,
  .nmForbid 1 2 4 5 6 7 9 12 13 15,
  .nmForbid 5 6 7 10 11 12 13 1 2 4,
  .nmForbid 5 6 7 10 11 12 14 1 2 4,
  .nmForbid 5 6 7 10 11 12 15 1 2 4,
  .nmForbid 6 7 10 11 13 14 1 2 4 5,
  .nmForbid 5 6 7 10 12 13 14 1 2 4,
  .nmForbid 1 2 4 5 6 7 10 12 13 15,
  .nmForbid 5 6 7 11 12 13 14 1 2 4,
  .nmForbid 1 2 4 5 6 7 11 12 13 15,
  .nmForbid 5 6 7 11 12 13 15 1 2 4,
  .nmForbid 6 7 11 13 14 15 1 2 4 5,
  .nmForbid 5 6 7 12 13 14 15 1 2 4,
  .nmForbid 4 5 6 8 9 10 12 13 1 2,
  .nmForbid 5 6 8 9 11 12 13 1 2 4,
  .nmForbid 5 6 8 9 11 12 14 1 2 4,
  .nmForbid 5 6 8 9 11 12 15 1 2 4,
  .nmForbid 2 4 5 6 8 9 11 13 15 1,
  .nmForbid 5 6 8 9 12 13 14 1 2 4,
  .nmForbid 5 6 8 10 11 12 14 1 2 4,
  .nmForbid 5 6 9 10 11 12 13 1 2 4
]

private def k5L4Clauses_25 : List K5CoreClause := [
  .nmForbid 5 6 9 10 11 12 14 1 2 4,
  .nmForbid 5 6 9 10 12 13 14 1 2 4,
  .nmForbid 5 6 9 12 13 14 15 1 2 4,
  .nmForbid 5 6 10 11 12 13 14 1 2 4,
  .nmForbid 5 6 10 11 12 13 15 1 2 4,
  .nmForbid 5 6 10 12 13 14 15 1 2 4,
  .nmForbid 5 6 11 12 13 14 15 1 2 4,
  .nmForbid 5 7 8 11 12 13 14 1 2 4,
  .nmForbid 5 7 10 11 12 13 14 1 2 4,
  .nmForbid 2 4 5 8 9 10 12 13 14 1,
  .nmForbid 2 4 5 8 9 10 12 13 15 1,
  .nmForbid 2 4 5 8 9 10 13 14 15 1,
  .nmForbid 2 4 5 8 10 11 12 13 14 1,
  .nmForbid 5 8 10 11 12 13 14 1 2 4,
  .nmForbid 7 9 11 13 14 15 1 2 4 6,
  .nmForbid 2 4 7 8 10 11 12 13 14 1,
  .nmForbid 4 7 9 10 11 12 13 15 1 2,
  .nmForbid 4 8 9 10 11 12 13 15 1 2,
  .nmForbid 4 8 9 10 11 12 14 15 1 2,
  .nmForbid 5 6 7 8 9 10 11 13 1 2,
  .nmForbid 5 6 7 8 9 10 12 13 1 2,
  .nmForbid 5 6 7 8 10 11 12 13 1 2,
  .nmForbid 6 7 10 11 13 14 15 1 2 5,
  .nmForbid 7 10 11 13 14 15 1 2 5 6,
  .nmForbid 7 10 12 13 14 15 1 2 5 6,
  .nmForbid 5 6 8 9 11 12 13 14 1 2,
  .nmForbid 9 10 11 13 14 15 1 2 5 6,
  .nmForbid 9 10 12 13 14 15 1 2 5 6,
  .nmForbid 9 10 11 12 13 14 1 2 5 7,
  .nmForbid 9 10 11 13 14 15 1 2 5 8,
  .nmForbid 9 10 12 13 14 15 1 2 5 8,
  .nmForbid 6 7 8 10 11 12 13 14 1 2,
  .nmForbid 9 10 11 12 13 14 1 2 6 7,
  .nmForbid 9 10 11 13 14 15 1 2 7 8,
  .nmForbid 5 6 7 8 9 10 11 1 3 4,
  .nmForbid 5 6 7 8 9 10 12 1 3 4,
  .nmForbid 5 6 7 8 9 10 13 1 3 4,
  .nmForbid 5 6 7 8 9 10 14 1 3 4,
  .nmForbid 5 6 7 8 9 12 14 1 3 4,
  .nmForbid 5 6 7 8 10 11 14 1 3 4,
  .nmForbid 6 7 8 10 12 13 1 3 4 5,
  .nmForbid 6 7 8 10 13 14 1 3 4 5,
  .nmForbid 5 6 7 8 11 12 14 1 3 4,
  .nmForbid 6 7 8 11 13 14 1 3 4 5,
  .nmForbid 6 7 8 12 13 14 1 3 4 5,
  .nmForbid 4 5 6 7 8 12 13 15 1 3,
  .nmForbid 4 5 6 7 9 10 11 13 1 3,
  .nmForbid 4 5 6 7 9 10 12 13 1 3,
  .nmForbid 4 5 6 7 9 10 13 15 1 3,
  .nmForbid 6 7 9 12 13 14 1 3 4 5,
  .nmForbid 5 6 7 9 12 13 15 1 3 4,
  .nmForbid 5 6 7 10 11 12 13 1 3 4,
  .nmForbid 4 5 6 7 10 11 13 15 1 3,
  .nmForbid 5 6 7 10 12 13 14 1 3 4,
  .nmForbid 5 6 7 11 12 13 14 1 3 4,
  .nmForbid 6 7 11 12 13 14 1 3 4 5,
  .nmForbid 4 5 6 7 11 12 13 15 1 3,
  .nmForbid 5 6 7 12 13 14 15 1 3 4,
  .nmForbid 6 7 12 13 14 15 1 3 4 5,
  .nmForbid 5 6 8 9 10 11 12 1 3 4,
  .nmForbid 4 5 6 8 9 10 11 13 1 3,
  .nmForbid 4 5 6 8 9 10 12 13 1 3,
  .nmForbid 4 5 6 8 9 10 12 14 1 3,
  .nmForbid 4 5 6 8 9 10 14 15 1 3,
  .nmForbid 5 6 8 9 12 13 15 1 3 4,
  .nmForbid 4 5 6 8 10 11 12 13 1 3,
  .nmForbid 5 6 8 10 11 12 13 1 3 4,
  .nmForbid 5 6 8 10 11 12 14 1 3 4,
  .nmForbid 5 6 8 10 12 13 14 1 3 4,
  .nmForbid 5 6 9 10 12 13 15 1 3 4,
  .nmForbid 5 6 10 11 12 13 14 1 3 4,
  .nmForbid 5 6 10 11 12 13 15 1 3 4,
  .nmForbid 5 6 10 12 13 14 15 1 3 4,
  .nmForbid 4 5 7 8 9 10 12 13 1 3,
  .nmForbid 4 5 7 8 9 10 13 14 1 3,
  .nmForbid 4 5 7 8 9 11 12 13 1 3,
  .nmForbid 4 5 7 8 10 11 12 13 1 3,
  .nmForbid 3 4 5 8 9 10 11 12 13 1,
  .nmForbid 5 8 9 10 11 12 13 1 3 4,
  .nmForbid 4 5 8 9 10 11 12 14 1 3
]

private def k5L4Clauses_26 : List K5CoreClause := [
  .nmForbid 4 5 8 9 10 11 12 15 1 3,
  .nmForbid 4 5 8 9 10 11 13 15 1 3,
  .nmForbid 4 5 8 9 11 12 13 14 1 3,
  .nmForbid 4 5 8 9 11 12 13 15 1 3,
  .nmForbid 5 8 10 11 12 13 14 1 3 4,
  .nmForbid 5 8 10 11 12 13 15 1 3 4,
  .nmForbid 5 8 10 12 13 14 15 1 3 4,
  .nmForbid 4 5 9 10 11 12 13 14 1 3,
  .nmForbid 5 9 10 11 12 13 14 1 3 4,
  .nmForbid 4 5 9 10 11 12 13 15 1 3,
  .nmForbid 4 5 9 10 11 12 14 15 1 3,
  .nmForbid 4 5 9 11 12 13 14 15 1 3,
  .nmForbid 4 6 7 8 9 10 12 13 1 3,
  .nmForbid 4 6 7 8 10 11 12 13 1 3,
  .nmForbid 4 6 7 9 10 11 12 13 1 3,
  .nmForbid 6 8 10 11 12 13 14 1 3 4,
  .nmForbid 3 4 7 8 9 10 11 13 14 1,
  .nmForbid 3 4 7 8 9 10 12 13 14 1,
  .nmForbid 4 7 8 10 11 12 13 14 1 3,
  .nmForbid 4 7 9 10 11 12 13 15 1 3,
  .nmForbid 4 7 9 10 11 12 14 15 1 3,
  .nmForbid 4 7 9 11 12 13 14 15 1 3,
  .nmForbid 4 7 10 11 12 13 14 15 1 3,
  .nmForbid 4 8 9 10 11 12 13 15 1 3,
  .nmForbid 4 8 9 10 11 12 14 15 1 3,
  .nmForbid 4 8 9 11 12 13 14 15 1 3,
  .nmForbid 10 11 12 13 14 15 1 3 4 9,
  .nmForbid 6 7 8 9 10 11 12 1 3 5,
  .nmForbid 5 6 7 8 9 10 11 13 1 3,
  .nmForbid 5 6 7 8 9 10 12 13 1 3,
  .nmForbid 6 7 8 9 11 13 15 1 3 5,
  .nmForbid 5 6 7 8 10 11 12 13 1 3,
  .nmForbid 6 7 10 11 12 13 14 1 3 5,
  .nmForbid 6 7 10 11 12 13 15 1 3 5,
  .nmForbid 6 7 10 12 13 14 15 1 3 5,
  .nmForbid 7 10 12 13 14 15 1 3 5 6,
  .nmForbid 6 7 11 12 13 14 15 1 3 5,
  .nmForbid 6 8 9 10 11 12 13 1 3 5,
  .nmForbid 6 8 9 11 12 13 15 1 3 5,
  .nmForbid 6 8 9 12 13 14 15 1 3 5,
  .nmForbid 6 8 10 11 12 13 14 1 3 5,
  .nmForbid 6 8 11 12 13 14 15 1 3 5,
  .nmForbid 7 8 9 10 12 13 15 1 3 6,
  .nmForbid 7 8 10 11 12 13 14 1 3 6,
  .nmForbid 7 8 10 11 12 13 15 1 3 6,
  .nmForbid 7 8 10 12 13 14 15 1 3 6,
  .nmForbid 10 11 12 13 14 15 1 3 6 9,
  .nmForbid 10 11 12 13 14 15 1 3 8 9,
  .nmForbid 5 6 7 8 9 10 11 13 1 4,
  .nmForbid 5 6 7 8 9 10 12 13 1 4,
  .nmForbid 6 7 8 9 10 12 13 1 4 5,
  .nmForbid 5 6 7 8 9 10 12 14 1 4,
  .nmForbid 5 6 7 8 10 11 12 13 1 4,
  .nmForbid 6 7 8 11 12 13 14 1 4 5,
  .nmForbid 6 7 8 12 13 14 15 1 4 5,
  .nmForbid 5 6 7 10 11 12 13 14 1 4,
  .nmForbid 6 7 10 11 12 13 14 1 4 5,
  .nmForbid 6 7 10 11 12 13 15 1 4 5,
  .nmForbid 6 7 10 12 13 14 15 1 4 5,
  .nmForbid 6 7 11 12 13 14 15 1 4 5,
  .nmForbid 5 6 8 9 10 11 12 14 1 4,
  .nmForbid 5 6 8 9 11 12 13 14 1 4,
  .nmForbid 5 6 9 10 11 12 13 15 1 4,
  .nmForbid 5 6 9 10 11 12 14 15 1 4,
  .nmForbid 6 9 10 12 13 14 15 1 4 5,
  .nmForbid 6 9 11 12 13 14 15 1 4 5,
  .nmForbid 6 10 11 12 13 14 15 1 4 5,
  .nmForbid 5 7 8 9 10 11 12 14 1 4,
  .nmForbid 5 7 8 9 10 11 13 15 1 4,
  .nmForbid 5 7 8 9 10 11 14 15 1 4,
  .nmForbid 5 7 8 10 11 12 13 14 1 4,
  .nmForbid 5 7 10 11 12 13 14 15 1 4,
  .nmForbid 5 8 9 10 11 12 13 14 1 4,
  .nmForbid 5 8 10 11 12 13 14 15 1 4,
  .nmForbid 5 9 10 11 12 13 14 15 1 4,
  .nmForbid 6 7 10 11 12 13 14 15 1 5,
  .nmForbid 7 10 11 12 13 14 15 1 5 6,
  .nmForbid 6 9 10 11 12 13 14 15 1 5,
  .nmForbid 10 11 12 13 14 15 1 5 8 9,
  .nmForbid 7 8 10 11 12 13 14 15 1 6
]

private def k5L4Clauses_27 : List K5CoreClause := [
  .nmForbid 5 6 7 8 9 10 11 2 3 4,
  .nmForbid 5 6 7 8 9 10 12 2 3 4,
  .nmForbid 5 6 7 8 9 10 13 2 3 4,
  .nmForbid 5 6 7 8 9 10 14 2 3 4,
  .nmForbid 5 6 7 8 9 12 14 2 3 4,
  .nmForbid 6 7 8 12 13 14 2 3 4 5,
  .nmForbid 4 5 6 7 8 12 13 15 2 3,
  .nmForbid 6 7 9 12 13 14 2 3 4 5,
  .nmForbid 5 6 7 9 12 13 15 2 3 4,
  .nmForbid 2 3 4 5 6 7 10 11 13 15,
  .nmForbid 6 7 10 12 13 14 2 3 4 5,
  .nmForbid 5 6 7 11 12 13 14 2 3 4,
  .nmForbid 6 7 11 12 13 14 2 3 4 5,
  .nmForbid 5 6 7 12 13 14 15 2 3 4,
  .nmForbid 4 5 6 8 9 10 12 13 2 3,
  .nmForbid 4 5 6 8 9 10 12 14 2 3,
  .nmForbid 5 6 8 9 10 12 14 2 3 4,
  .nmForbid 4 5 6 8 9 10 12 15 2 3,
  .nmForbid 4 5 6 8 9 10 13 14 2 3,
  .nmForbid 4 5 6 8 9 10 13 15 2 3,
  .nmForbid 5 6 8 9 12 13 14 2 3 4,
  .nmForbid 4 5 6 8 10 11 12 13 2 3,
  .nmForbid 5 6 8 10 11 12 14 2 3 4,
  .nmForbid 5 6 8 11 12 13 14 2 3 4,
  .nmForbid 4 5 6 8 12 13 14 15 2 3,
  .nmForbid 5 6 8 12 13 14 15 2 3 4,
  .nmForbid 2 3 4 5 6 9 10 11 13 15,
  .nmForbid 4 5 6 10 11 12 13 14 2 3,
  .nmForbid 5 6 11 12 13 14 15 2 3 4,
  .nmForbid 4 5 7 8 9 10 12 13 2 3,
  .nmForbid 4 5 7 8 9 10 12 14 2 3,
  .nmForbid 4 5 7 8 9 10 12 15 2 3,
  .nmForbid 4 5 7 8 10 11 12 13 2 3,
  .nmForbid 4 5 7 8 11 12 14 15 2 3,
  .nmForbid 4 5 8 9 10 11 12 14 2 3,
  .nmForbid 2 3 4 5 8 9 10 11 13 15,
  .nmForbid 4 5 8 9 11 12 13 14 2 3,
  .nmForbid 4 5 8 10 11 12 13 14 2 3,
  .nmForbid 4 5 9 10 11 12 13 15 2 3,
  .nmForbid 4 5 9 10 11 12 14 15 2 3,
  .nmForbid 4 5 10 11 12 13 14 15 2 3,
  .nmForbid 4 6 7 8 9 10 12 13 2 3,
  .nmForbid 4 6 7 8 9 10 12 14 2 3,
  .nmForbid 4 6 7 8 9 10 13 14 2 3,
  .nmForbid 4 6 7 8 9 10 13 15 2 3,
  .nmForbid 4 6 7 8 9 11 12 13 2 3,
  .nmForbid 4 6 7 8 10 11 12 13 2 3,
  .nmForbid 4 6 7 8 10 11 13 14 2 3,
  .nmForbid 4 6 7 8 10 11 13 15 2 3,
  .nmForbid 4 6 7 8 11 12 13 14 2 3,
  .nmForbid 4 6 7 11 12 13 14 15 2 3,
  .nmForbid 7 11 12 13 14 15 2 3 4 6,
  .nmForbid 4 6 8 9 10 11 12 15 2 3,
  .nmForbid 4 6 8 9 10 12 14 15 2 3,
  .nmForbid 3 4 6 8 10 11 12 13 14 2,
  .nmForbid 4 6 8 10 11 12 13 14 2 3,
  .nmForbid 4 6 9 10 11 12 13 14 2 3,
  .nmForbid 4 6 9 11 12 13 14 15 2 3,
  .nmForbid 4 6 10 11 12 13 14 15 2 3,
  .nmForbid 2 3 4 7 8 9 10 11 13 14,
  .nmForbid 2 3 4 7 8 9 10 11 13 15,
  .nmForbid 4 7 9 10 11 12 13 15 2 3,
  .nmForbid 6 7 8 9 10 11 12 2 3 5,
  .nmForbid 5 6 7 8 9 10 11 13 2 3,
  .nmForbid 6 7 8 9 11 13 14 2 3 5,
  .nmForbid 6 7 8 11 12 13 14 2 3 5,
  .nmForbid 5 6 7 10 11 12 13 14 2 3,
  .nmForbid 6 7 11 12 13 14 15 2 3 5,
  .nmForbid 5 6 8 9 10 11 12 13 2 3,
  .nmForbid 5 6 9 10 11 12 13 14 2 3,
  .nmForbid 5 6 9 10 11 12 13 15 2 3,
  .nmForbid 2 3 7 8 9 10 12 13 14 15,
  .nmForbid 5 6 7 8 9 10 11 12 2 4,
  .nmForbid 6 7 8 9 10 11 12 2 4 5,
  .nmForbid 5 6 7 8 9 10 11 13 2 4,
  .nmForbid 5 6 7 8 9 10 12 13 2 4,
  .nmForbid 5 6 7 8 9 10 12 14 2 4,
  .nmForbid 5 6 7 8 9 10 12 15 2 4,
  .nmForbid 5 6 7 8 9 10 13 14 2 4,
  .nmForbid 5 6 7 8 9 10 13 15 2 4
]

private def k5L4Clauses_28 : List K5CoreClause := [
  .nmForbid 5 6 7 8 9 11 12 13 2 4,
  .nmForbid 5 6 7 8 9 11 12 14 2 4,
  .nmForbid 5 6 7 8 9 11 12 15 2 4,
  .nmForbid 6 7 8 9 12 13 15 2 4 5,
  .nmForbid 5 6 7 8 10 11 12 13 2 4,
  .nmForbid 5 6 7 8 10 11 12 14 2 4,
  .nmForbid 5 6 7 8 10 11 13 14 2 4,
  .nmForbid 5 6 7 8 11 12 13 14 2 4,
  .nmForbid 5 6 7 10 11 12 13 14 2 4,
  .nmForbid 5 6 7 10 11 12 13 15 2 4,
  .nmForbid 5 6 7 11 12 13 14 15 2 4,
  .nmForbid 5 6 8 9 10 11 12 13 2 4,
  .nmForbid 5 6 8 9 10 11 12 14 2 4,
  .nmForbid 5 6 8 9 10 11 12 15 2 4,
  .nmForbid 5 6 8 9 10 11 13 14 2 4,
  .nmForbid 5 6 8 9 10 11 13 15 2 4,
  .nmForbid 5 6 8 9 10 12 13 15 2 4,
  .nmForbid 5 6 8 9 11 12 13 14 2 4,
  .nmForbid 4 5 6 8 9 11 12 13 15 2,
  .nmForbid 5 6 9 10 11 12 13 14 2 4,
  .nmForbid 5 6 9 10 11 12 13 15 2 4,
  .nmForbid 5 6 9 10 11 12 14 15 2 4,
  .nmForbid 5 6 9 11 12 13 14 15 2 4,
  .nmForbid 5 6 10 11 12 13 14 15 2 4,
  .nmForbid 5 7 8 10 11 12 13 14 2 4,
  .nmForbid 5 7 8 11 12 13 14 15 2 4,
  .nmForbid 5 7 9 11 12 13 14 15 2 4,
  .nmForbid 5 7 10 11 12 13 14 15 2 4,
  .nmForbid 6 7 8 9 10 11 13 14 2 5,
  .nmForbid 6 7 10 11 12 13 14 15 2 5,
  .nmForbid 7 10 11 12 13 14 15 2 5 6,
  .nmForbid 9 10 11 12 13 14 15 2 5 8,
  .nmForbid 5 6 7 8 9 10 11 12 3 4,
  .nmForbid 6 7 8 9 10 11 12 3 4 5,
  .nmForbid 5 6 7 8 9 10 11 13 3 4,
  .nmForbid 6 7 8 9 10 11 13 3 4 5,
  .nmForbid 5 6 7 8 9 10 12 13 3 4,
  .nmForbid 6 7 8 9 10 12 13 3 4 5,
  .nmForbid 5 6 7 8 9 10 12 14 3 4,
  .nmForbid 5 6 7 8 9 10 12 15 3 4,
  .nmForbid 5 6 7 8 9 10 13 14 3 4,
  .nmForbid 5 6 7 8 9 10 14 15 3 4,
  .nmForbid 6 7 8 9 11 12 13 3 4 5,
  .nmForbid 5 6 7 8 10 11 12 13 3 4,
  .nmForbid 6 7 8 11 12 13 14 3 4 5,
  .nmForbid 6 7 8 12 13 14 15 3 4 5,
  .nmForbid 5 6 7 9 10 11 12 13 3 4,
  .nmForbid 6 7 9 11 12 13 14 3 4 5,
  .nmForbid 5 6 7 10 11 12 13 14 3 4,
  .nmForbid 6 7 10 11 12 13 14 3 4 5,
  .nmForbid 5 6 7 10 11 12 13 15 3 4,
  .nmForbid 6 7 10 12 13 14 15 3 4 5,
  .nmForbid 6 7 11 12 13 14 15 3 4 5,
  .nmForbid 5 6 8 9 10 11 12 14 3 4,
  .nmForbid 5 6 8 9 10 11 12 15 3 4,
  .nmForbid 5 6 8 9 10 11 13 15 3 4,
  .nmForbid 5 6 8 9 11 12 13 14 3 4,
  .nmForbid 4 5 6 8 10 11 12 13 14 3,
  .nmForbid 6 8 11 12 13 14 15 3 4 5,
  .nmForbid 5 6 9 10 11 12 13 15 3 4,
  .nmForbid 5 6 9 10 11 12 14 15 3 4,
  .nmForbid 6 9 11 12 13 14 15 3 4 5,
  .nmForbid 5 6 10 11 12 13 14 15 3 4,
  .nmForbid 6 10 11 12 13 14 15 3 4 5,
  .nmForbid 4 5 7 8 9 10 12 13 14 3,
  .nmForbid 5 8 9 10 11 12 13 14 3 4,
  .nmForbid 5 9 10 11 12 13 14 15 3 4,
  .nmForbid 4 6 7 8 10 11 12 13 14 3,
  .nmForbid 7 8 11 12 13 14 15 3 4 6,
  .nmForbid 7 9 11 12 13 14 15 3 4 6,
  .nmForbid 4 8 9 10 11 12 13 14 15 3,
  .nmForbid 6 7 8 9 10 11 12 14 3 5,
  .nmForbid 6 7 8 9 10 11 12 15 3 5,
  .nmForbid 6 7 8 9 11 12 14 15 3 5,
  .nmForbid 6 7 8 10 11 12 13 15 3 5,
  .nmForbid 6 7 8 11 12 13 14 15 3 5,
  .nmForbid 7 10 11 12 13 14 15 3 5 6,
  .nmForbid 6 8 9 10 11 12 13 14 3 5,
  .nmForbid 7 8 9 10 11 12 14 15 3 6,
  .nmForbid 7 8 10 11 12 13 14 15 3 6
]

private def k5L4Clauses_29 : List K5CoreClause := [
  .nmForbid 6 7 8 9 10 11 12 14 4 5,
  .nmForbid 6 7 9 10 11 12 13 15 4 5,
  .nmForbid 6 7 9 10 11 12 14 15 4 5,
  .nmForbid 6 7 10 11 12 13 14 15 4 5,
  .nmForbid 9 10 11 12 13 14 15 4 5 6,
  .nmForbid 9 10 11 12 13 14 15 4 5 8,
  .nmForbid 7 8 10 11 12 13 14 15 5 6
]

private def k5L4Clauses : List K5CoreClause :=
  k5L4Clauses_0 ++ k5L4Clauses_1 ++ k5L4Clauses_2 ++ k5L4Clauses_3 ++ k5L4Clauses_4 ++ k5L4Clauses_5 ++ k5L4Clauses_6 ++ k5L4Clauses_7 ++ k5L4Clauses_8 ++ k5L4Clauses_9 ++ k5L4Clauses_10 ++ k5L4Clauses_11 ++ k5L4Clauses_12 ++ k5L4Clauses_13 ++ k5L4Clauses_14 ++ k5L4Clauses_15 ++ k5L4Clauses_16 ++ k5L4Clauses_17 ++ k5L4Clauses_18 ++ k5L4Clauses_19 ++ k5L4Clauses_20 ++ k5L4Clauses_21 ++ k5L4Clauses_22 ++ k5L4Clauses_23 ++ k5L4Clauses_24 ++ k5L4Clauses_25 ++ k5L4Clauses_26 ++ k5L4Clauses_27 ++ k5L4Clauses_28 ++ k5L4Clauses_29

private def k5L4Steps_0 : List K5RupStep := [
  ⟨2328, 273406340597876490546562778389702670669146178861651554553221325801244124899921990402939147127881856, 65185151242703554760590262029100101153646988597309960020356494379340201592426774597868716032, [511, 512, 11]⟩,
  ⟨2329, 2, 130370302485407109521180524058200202307293977194619920040712988758680403184853549195737432064, [491, 492, 493, 3]⟩,
  ⟨2330, 70368744177664, 716718317496897347378381529781902168998926559115087851167996512308413398777651502521880797846914277048320, [422, 426, 427, 5]⟩,
  ⟨2331, 17498005798264095394980017816940970922825355447145699514242127934574982090527582896980027598308376576, 34996011596528190789960035633881941845650710894291398982812329702559247987190014771576210832368861184, [117, 118, 15]⟩,
  ⟨2332, 22835963083295358096932575511191922182123945984, 34996011596528190789960035633881941845650710894291398982812329702559247987190014771576210832368861184, [120, 2331]⟩,
  ⟨2333, 174224571863520493293247799005065324265472, 4374501449566023848745004454235242730706338861786424872851541212819905998398751846447026354046107648, [55, 56, 58, 13]⟩,
  ⟨2334, 1119872371088902105278721140284222139060822748617324767495666476648486651783945623712822591000051449856, 8749002899132047697490008908470485461412677723572849745703082425639811996797503692894052708092215296, [124, 125, 19]⟩,
  ⟨2335, 22835963083295358096932575511191922182123945984, 17498005798264095394980017816940970922825355447145699491406164851279623993595007385788105416184430592, [121, 122, 2332, 17]⟩,
  ⟨2336, 21267647932558653966460912964485513216, 8958978968711216842229769122273777112486581988938598139599956403855167484720643781523509973086428463104, [359, 360, 361, 11]⟩,
  ⟨2337, 21267647932558653966460912964485513216, 68351585149469122636640694597425667667286544715412888638305331450311031224980497600734786781970432, [356, 357, 2336, 20]⟩,
  ⟨2338, 2993155353253689176481146537402947624255349848014848, 139984046386112763159840142535527767382602843577165595931249318810236991948760059086304843329475444736, [184, 185, 186, 19]⟩,
  ⟨2339, 1393796574908163946345982392040522594123776, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115776, [67, 68, 70, 13]⟩,
  ⟨2340, 0, 273406340597876490546562778389702670669146178861651554554615122376152288846267975100893047679909888, [1572, 1573, 2332, 2335, 2338, 17, 119, 182, 183, 15, 19, 308, 1564, 2333]⟩,
  ⟨2341, 2305843009213693952, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, [389, 390, 391, 6]⟩,
  ⟨2342, 4271974071841820164790043412339104229205409044713305539894083215644439528932533555382191355068416, 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746304, [606, 607, 9]⟩,
  ⟨2343, 4271974071841820164790043412339104229205409044713305539894083215644444403321438241567023770370048, 4479489484355608421114884561136888556243290994469299069799978201927583742360321890761754986543214231552, [348, 349, 9]⟩,
  ⟨2344, 77371252455336267181195264, 4271974071841820164790043412339104229205409044713305539894083215644439451561281100045924173873152, [609, 610, 611, 10]⟩,
  ⟨2345, 18044818479459848376073143373720376264163647804869002600512781727453975763888144614392988775764459520, 0, [2333, 15, 57, 59, 13]⟩,
  ⟨2346, 71671831749689734737838152978190216899892655911508785116982338935507702742540610856277615162148419272704, 8749002899132047697490008908470485461412677723572849745703082425639811996797503692894052708092215296, [130, 131, 22]⟩,
  ⟨2347, 66749594872528440074844428317798503581334516323645399060845050244444366430647323031226778910720, 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852416, [387, 388, 6]⟩,
  ⟨2348, 4271974071841820164790043412339104229205409044713305539894083215644439451561871395856282879524864, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734144, [595, 596, 9]⟩,
  ⟨2349, 8543948143683640329580086824678208458410818089426611079788166431288878903122562218106246857228288, 66749594872528440074844428317798503581334516323645399060845050244444366430645017188217565216768, [586, 587, 10]⟩,
  ⟨2350, 16777216, 2187250724783011924372502227117621365353169430893212436425770606409952999199375923223513177023053824, [93, 94, 95, 3]⟩,
  ⟨2351, 139984046386112763159840142535527767382602843577177568552662333566942916534909670876801864728867504128, 17917957937422433684459538244547554224973163977877196279199912807710334969441287563047019946172856926208, [190, 191, 17]⟩,
  ⟨2352, 71671831749689734737838152978190216899892655911508785116982338935507702742540610856277615162148419272704, 17498005798264095394980017816940970922825355447145699491406164851279623993595007385788105416184430592, [132, 133, 22]⟩,
  ⟨2353, 8543948143683640329580086824678208458410818089426611079788166431370008541537168881787637352890368, 139984046386112763159840142535527767382602843577165595931249318810236991948760059086304843329475444736, [240, 241, 10]⟩,
  ⟨2354, 1119872371088902105278721140284222139060822748617324767449995247380183389672053645681634766897100619776, 1093625362391505962186251113558810682676584715446606218212885303204976499599687961611756588511526912, [62, 63, 19]⟩,
  ⟨2355, 71671831749689734737838152978190216899892655912293422833722986326320813555666108554200874215249432018944, 559936185544451052639360570142111069530411374308662383724997275240947967795040236345219373317901778944, [253, 254, 22]⟩,
  ⟨2356, 22835963083295358096932575511191922182123945984, 69992290191435871693680370645477154885315747126648092547220902785319473751845752123797705656046223360, [119, 121, 230, 1528, 2333, 15]⟩,
  ⟨2357, 71689329755487998833233132996007157870815481266955930816473745100358982366534205863663403267564603703296, 17917957937422433684459538244547554224973163977877196279199912807710334969441287563047019946172856926208, [129, 130, 15]⟩,
  ⟨2358, 34996011596528190789960035633881941845650710894294392138165583391735729133727417719200466182216876032, 559936185544451052639360570142111069530411374308662383724997275240947967795040236345219373317901778944, [183, 185, 17]⟩,
  ⟨2359, 590295810358705651712, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734144, [597, 2348]⟩,
  ⟨2360, 34996011596528190789960035633881941845650710894294392138165583391735729133727417719200466182216876032, 279968092772225526319680285071055534765205687154331191862498637620473983897520118172609686658950889472, [182, 2338, 17]⟩,
  ⟨2361, 2993155353253689176481146537402947624255349848014848, 279968092772225526319680285071055534765205687154331191862498637620473983897520118172609686658950889472, [181, 2360]⟩,
  ⟨2362, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252190385627700641398784, 16687398718132110018711107079449625895333629080911349765211262561111091607661254297054391304192, [386, 387, 22]⟩,
  ⟨2363, 71671831749689734737838152978190216899892655911508785116799651230841339877765150403303807236520074543104, 133499189745056880149688856635597007162669032647290798121690100488888732861290034376435130433536, [392, 393, 22]⟩,
  ⟨2364, 4951760157141521099596496896, 8958978968711216842229769122273777112486581988938598139599956403855167484720643781523509973086428463104, [350, 351, 352, 9]⟩,
  ⟨2365, 71671831749689734737838152978190216899892655911508785116982338935507702742540610856277615162148419272704, 17917957937422433684459538244547554224973163977877196279199912807710334969441287563047019946172856926208, [132, 2357]⟩,
  ⟨2366, 18014398509481984, 66749594872528440074844428317798503581334516323645399060845050244444366430645017188217565216768, [585, 2349]⟩,
  ⟨2367, 279968092772225526319680285071055534765205687546650050324166185360210822847999269179006901937953046528, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115776, [247, 249, 19]⟩,
  ⟨2368, 16687398718132110018711107079449625895333629080911349765211262561111091607661326354648429232128, 2187250724783011924372502227117621365353169430893212436425770606409952999199375923223513177023053824, [105, 106, 6]⟩,
  ⟨2369, 279968092772225526319680285071055534765205687154331191862499334518761437979493291163805706920247951360, 2187250724783011924372502227117621365353169430893212436425770606409952999199375923223513177023053824, [65, 66, 19]⟩,
  ⟨2370, 2240018148518402087047988843346833980792314643413511186454542322310860763237619521337741345383220510720, 0, [2336, 2337, 11, 20, 358]⟩,
  ⟨2371, 71671831749689734737838152978190216899892655911508785116799651230883875173630267560121001610620398731264, 68351585149469122636640694597425667667286544715412888638305331450311031224980497600734786781970432, [403, 404, 22]⟩,
  ⟨2372, 16687398718132110018711107079449625895333632074089538981983734400354561586120070474586363265024, 136703170298938245273281389194851335334573089430825777276610662900622062449960995201539942308151296, [2332, 2335, 2338, 2358, 2361, 17, 19, 119, 244, 15, 2333, 1563, 287, 288, 6]⟩,
  ⟨2373, 273406340597876490546562778389702670669146178861651554553221410871835855134537856246591005069934592, 573374653997517877902705223825521735199141247292070280934397209846730719022121202017504638277531421638656, [449, 450, 11]⟩,
  ⟨2374, 273423027996594622656581489496782120295041512493725644092203309535644479461508110473413733491146752, 70368744210432, [2332, 2335, 2338, 2358, 2361, 2372, 11, 17, 19, 119, 243, 15, 2333, 1563, 287, 288, 6]⟩,
  ⟨2375, 273406340597876490546562778389702670669146178861651554553221331118156108039585482018167388249260032, 69992023193056381579920071267763883691301421788582797965624659405118495974380029543152421664737722368, [243, 244, 11]⟩,
  ⟨2376, 16687398718132110018711107079449625895333629080911349765211262561111091607661830757806694727680, 1119872371088902105278721140284222139060822748617324767449994550481895935590080472690438746635803557888, [287, 288, 6]⟩,
  ⟨2377, 273406340597876490546562778389702670669146178861651554553221328459700116469753736210553267688570880, 8749002899132047697490008908470485461412677723572849745703082425639811996797503692894052708092215296, [176, 177, 11]⟩,
  ⟨2378, 273406340597876490546562778389702670669146178861651554553221328459700116469753736210553267688570880, 17498005798264095394980017816940970922825355447145699491406164851279623993595007385788105416184430592, [178, 179, 11]⟩,
  ⟨2379, 2787593149816327892691964784081045188247552, 17917957937422433684459538244547554224973163977877196279199912807710334969441287563047019946172856926208, [72, 73, 75, 13]⟩,
  ⟨2380, 533996758980227520598755426542388028650676130589163192486760401955554931445160142009340149104640, 33374797436264220037422214158899251790667258161822699530422525122222183215322508594108782608384, [573, 574, 7]⟩,
  ⟨2381, 533996758980227520598755426542388028650676130589163192486760401955554931520718001231654845153280, 4479489484355608421114884561136888556243290994469299069799978201927583742360321890761754986543214231552, [343, 344, 7]⟩,
  ⟨2382, 71671832300373892436197783595656750521730310457518547780052382699585476233674643283468287765018312704000, 273406340597876490546562778389702670669146178861651554553221325801244124899921990403009515872092160, [2332, 2335, 2338, 2358, 2361, 17, 19, 119, 2376, 15, 2333, 2356, 7, 229, 1528]⟩,
  ⟨2383, 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456514, 65185151242703554760590262029100101153646988597309960020356494379340201592426774597868716032, [489, 490, 3]⟩,
  ⟨2384, 8343699359066055009355553539724812947666814540455674882605631280555545803830627289264684007424, 4586997231980143023221641790604173881593129978336562247475177678773845752176969616140037106220251373109248, [463, 464, 5]⟩,
  ⟨2385, 1042962419883256876169444192465601618458351817556959360325703910069443225478828393566436327424, 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852416, [375, 376, 3]⟩,
  ⟨2386, 9007199254740992, 66749594872528440074844428317798503581334516323645399060845050244444366430645017188217565216768, [579, 580, 581, 9]⟩,
  ⟨2387, 2239745276174563190784962879323870820509674147910780124063181587724193826735092390541014999012128849920, 22835963083295358096932575513497835560081850368, [1533, 1565, 2336, 2381, 20]⟩,
  ⟨2388, 0, 22835963083295358096932575513497835560081850368, [1554, 1565, 1572, 2336, 2339, 2370, 2387, 20, 605, 1444, 2343, 2344]⟩,
  ⟨2389, 536870912, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, [377, 378, 379, 3]⟩,
  ⟨2390, 0, 4479762890696206297605431123915278258913960140648160721354531423253384986485299186956092313751588470784, [961, 1137, 332, 333, 337, 338, 5, 6, 571, 634, 2366]⟩,
  ⟨2391, 0, 4479762890696206297605431123915278258913960140648160721354531423253384986485221813342471750448094150656, [634, 665, 332, 333, 571, 5]⟩,
  ⟨2392, 1122063893787756959023258432554752099530405123457262693191960912069808987113489947974350431616820576256, 0, [2354, 13, 61, 112, 9, 19, 297]⟩,
  ⟨2393, 34996011596528190789960035633881941845650710894291398982812329702559247988427954810861591107267985408, 2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936576, [234, 236, 17]⟩,
  ⟨2394, 17498005798264095394980017816940970922825355447145699491406164851279623993595007385788105416184430592, 1237940040438301780042874880, [1256, 1264, 1266, 1274, 1281, 2333, 2345, 15, 116, 173, 2377, 10, 615]⟩,
  ⟨2395, 4271974071841820164790043412339104229205409044713328375857166511002536384136792291968106297819136, 1152921505143750656, [2332, 2335, 2394, 2393, 9, 233, 235, 17]⟩,
  ⟨2396, 1119872371088902105278721140284222139060822748617324767449994550481895935592556352769009507185601806336, 1067993517960455041197510853084776057301352261178326384973520803911109862890320275011481043468288, [295, 296, 19]⟩,
  ⟨2397, 4271974071841820164790043412339104229205409044713305539894083215644439451561281100045924173873152, 533996758980227520598755426542388028650676130589163192486760401955554931445161290427245665484800, [2395, 1247, 1285, 1295, 294, 2354, 2396, 9, 297, 19, 61, 64, 13]⟩,
  ⟨2398, 42535295865117307932921825928971026432, 68351585149469122636640694597425667667286544715412888638305331450311031224980497600734786781970432, [406, 2371]⟩,
  ⟨2399, 34996011596528190789960035633881941845650710894291398982812329702559247987190014771576210832368861184, 182687704666362864775460604679867216612716183808, [1735, 1736, 1737, 2338, 2358, 2361, 2367, 17, 19, 189, 251, 20]⟩,
  ⟨2400, 34996011596528190789960035633881941845650710894291398982812329702559247987190014771576210832368861184, 182687704666362864775460604679831188090575126656, [1589, 1590, 1592, 2338, 2358, 2361, 2367, 17, 19, 189, 251, 20]⟩,
  ⟨2401, 34996011596528190789960035633881941845650710894291398982812329702559247987190014771576210832368861184, 182687704666362864775460604679831188090575126784, [1607, 1608, 1610, 2338, 2358, 2361, 2367, 17, 19, 189, 251, 20]⟩,
  ⟨2402, 256, 32592575621351777380295131014550050576823494298654980010178247189670100796213387298934358016, [84, 85, 87, 13]⟩,
  ⟨2403, 71707169519212010274241296217297085970076643055126653580225655087243685976773582477380581495386677444608, 590295810633583558656, [11, 405, 22, 2365, 2400, 2401, 2402, 512, 514, 2]⟩,
  ⟨2404, 2239744742177804210557442280568444278121645497626968393361656648703528710130640096387274708550609272832, 1119872371088902105278721140284222139060822748617324767449994550481895935590080472690438746635803557888, [250, 251, 20]⟩,
  ⟨2405, 74226540596236292665505235579463598654625157807184376101006618846867901819780500481519540390733356728320, 35840563782635031269258368056327733395347703440795040634827231771755865997169820146503577709003065524480, [2404, 19, 248, 254, 1612, 2358, 20, 134, 313, 1619, 2246, 258, 451, 24]⟩,
  ⟨2406, 34996011596528190789960035633881941845650710894303371604225344459265172573339626562073232231760920576, 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852416, [192, 194, 17]⟩,
  ⟨2407, 71986795854058488454947793298895154376503512309949726566106629745904109948600339536138662897461749612544, 35840563782635031269258368056327733395347703440795040634827231771755865997169820146503577709003065524480, [2367, 2405]⟩
]

private def k5L4Steps_1 : List K5RupStep := [
  ⟨2408, 34996011596528190789960035633881941845650710894291398982812329702559247987190014771576210832435970048, 521481209941628438084722096232800809229175908778479680162851955034721612739414196782949728256, [215, 217, 17]⟩,
  ⟨2409, 71671831749689734737838152978190216899892655911508785116822487193924635235862082827699271706873551650816, 273406373190452111898340158684833685219196755685145853209595132554399478516369359304177602239922176, [2332, 2335, 2402, 2401, 2346, 2357, 15, 22, 2406, 938, 1609, 1615, 2407, 123, 134, 267, 546, 2242, 451, 24, 364, 984, 987, 2408, 3, 151]⟩,
  ⟨2410, 34996011596528190789960035633881941845650710894291398982812329702559247987190014771576210832435970048, 260740604970814219042361048116400404614587954389239840081425977517360806369707098391474864128, [214, 216, 17]⟩,
  ⟨2411, 17498005798264095394980017816940970922825355447145699491406164851279623993595007385788105416217985024, 260740604970814219042361048116400404614587954389239840081425977517360806369707098391474864128, [151, 152, 15]⟩,
  ⟨2412, 32592575621351777380295131014550050576823494298654980010178247189670100796213387298934359040, 139984046386112763159840142535527767382602843577165595931249318810236991948760059086304843329475444736, [211, 212, 2]⟩,
  ⟨2413, 71671831749689734737838152978190216899892655911508785116822487193924635235862082827699271706873551651840, 273406340597876490546562778389702670669146178861651554554615122376152288846268563090790303339118592, [2332, 2335, 2409, 2412, 17, 119, 209, 2, 15, 515, 1581, 2358, 2361, 2400, 19, 129, 22, 192, 1596, 2367, 2404]⟩,
  ⟨2414, 839904278316676578959040855213166604295617061855312434049163460601158790643039505524226275255854825472, 0, [19, 249, 2404]⟩,
  ⟨2415, 71671831749689734737838152978190216899892655911508785116822487193924635235862082827699271706873551650816, 273406340597876490546562778389702670669146178861651554554615122376152288846268563090790303339118592, [2413, 978, 980, 982, 2355, 2414, 246, 252, 22, 311, 313, 20]⟩,
  ⟨2416, 2239744742177804210557442280568444278121696919252065822588806443750746788383441655876678542642336759808, 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852416, [311, 313, 20]⟩,
  ⟨2417, 5162611630719838705334904456710264061070392871125867177944474877721540263070270979102922621991054401863680, 36115883967682278046481460328926754246740633744062370738859634213061500417159435446449372164236184126464, [372, 993, 2416, 1623, 1624, 256, 261, 24, 25, 411]⟩,
  ⟨2418, 5234318458481124968263532569724088159912131177748270254460257341282084162196023319369882277986578198429696, 279968092837410677562383839831645796794305788307978180459808597640830478276860320355332271890470274048, [2361, 2417, 22, 252, 973, 2350, 2365, 2401, 86, 2255, 2256, 13, 76, 81, 24, 25, 411, 992, 325, 326, 20]⟩,
  ⟨2419, 71706827761318855504249464791204393972752856672979900010081118540554077372942010367755869382822730924032, 284616001083870636600600290388402576399381981424155177068384474118521997219486751321561700099252290560, [123, 1579, 2242, 2243, 2361, 2408, 451, 487, 515, 2, 2418, 126, 246, 972, 2252, 2253, 2254, 2350, 2379, 22, 74, 372, 993, 13, 76, 81, 24, 25, 411]⟩,
  ⟨2420, 32592575621351777380295131014550050576823494298654980010178247189670100796213387298934358016, 35840563782635031269258368056327733395347703441187371465910310940455733852542502563318079905158932725760, [1596, 2249, 2250, 2260, 2261, 134, 139, 451, 487, 515, 2, 24, 25, 372, 411, 993]⟩,
  ⟨2421, 314964104401346292730992098085232607625406448625446085143965947333211479074380233740399284790254108672, 35840563782635031269258368056327733395347703440795040634827231771755865997169820146503577709003132633088, [2406, 2420, 2367, 2414, 2416, 2004, 2358, 257, 258, 2246, 24, 451]⟩,
  ⟨2422, 279968092772225526319680285071055534765205687154331191862498637620473983897520118172609686658950891520, 65185151242703554760590262029100101153646988597309960020356494379340201592426774597868716032, [269, 271, 19]⟩,
  ⟨2423, 51422017416287688817342786954917203280710495801049370729644032, 17917957937422433684459538244547554224973163977877196279199912807710334969441287563047019946172856926208, [309, 310, 312, 20]⟩,
  ⟨2424, 71986795854091081030569145076275449507518062360134231201943617178174551356839530485928479069481681813504, 4647907790163900339291567232624945401375485040648076427406156335196058287245020409537816657418780672, [2421, 22, 129, 2400, 2423, 515, 986, 2422, 2]⟩,
  ⟨2425, 71671831749689734737838152978190216899892655911508785116822487193924635235862082827699271706873551650816, 273406862079086432175000863111798903469955408037560333034295285228107323567881302504987086255292416, [2332, 2335, 2408, 2409, 2415, 153, 15, 2424, 123, 1579, 2419, 515, 2412, 2, 17, 209]⟩,
  ⟨2426, 71671831749689734737838152978190216899892655911508785116822487193924635235862082827699271706873551650816, 1393796574908163946346572687851156186071040, [1974, 2332, 2338, 2358, 2361, 2414, 1982, 2351, 2406, 22]⟩,
  ⟨2427, 71671831749689734737838152978190216899892655911508785116822487193924635235862082827699271706873551650816, 273406340597876490546562778389702670669146178861651554554615122376152288846268563090790303305564160, [2335, 2415, 2425, 2426, 546, 2411, 3]⟩,
  ⟨2428, 71811815796075847500997993120725744667275258755085962685352313564408282794300059923064881649420295208960, 69992023193056381579920071267763883691301421788582797965624659405118495974380029543152421664737722368, [191, 192, 22]⟩,
  ⟨2429, 71671900101274884206960789618884814325560323198053500529711125499256085546893307808196872441660333621248, 1393796574908163946346572687851156177682432, [2332, 2335, 2426, 2427, 11, 543, 545, 2403, 3, 2245, 2338, 2358, 2361, 2411, 2414, 17, 2000, 2428]⟩,
  ⟨2430, 34996011596528190789960035633881941845650710894294392138165583391735729133727417719200466182216876032, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252778375595325044817920, [2338, 2358, 2361, 2414, 17, 19, 978, 2001, 197, 198, 208, 209, 2, 24, 272, 367, 984]⟩,
  ⟨2431, 68351585149469122636640694597425667667286544715412888638305373985606896342288430522560715752996864, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, [407, 408, 11]⟩,
  ⟨2432, 37778931862957161709568, 1119872371088902105278721140284222139060822748617324767449994550481895935590080472690438746635803557888, [292, 293, 294, 7]⟩,
  ⟨2433, 2, 70128726428540471067896907417548997055736096423979470801878777828112451366649343727473691748756094976, [209, 947, 2383, 545]⟩,
  ⟨2434, 32768, 32592575621351777380295131014550050576823494298654980010178247189670100796213387298934358016, [452, 453, 455, 25]⟩,
  ⟨2435, 341757925747345613183203472987128338336432723577064443191526657251555156124902488003673933909852160, 69992023193056381579920071267763883691301422180901656427292381369427198445352512168882158609023107072, [11, 244, 1209, 1776, 2329, 2433, 2434, 2]⟩,
  ⟨2436, 260740604970814219042361048116400404614587954389239840081425977517360806369707098391474864128, 74639931015812857540563415880683960107226958583010944076687045183762234105065584771239530426892550144, [145, 944, 1621, 2333, 2434, 197, 198, 546, 1291, 3, 24, 420]⟩,
  ⟨2437, 573409650009146998669116535638535912272001448053541395827678677156443456517298062133072427875663798599680, 72796352029090281953397794123791786080587654954788252727917197771764445757463730163051475719523940696064, [419, 2408, 24, 365, 987, 271, 272, 2]⟩,
  ⟨2438, 34996011857268795760774254676242989962051115508879353372052169783985225504550821141283309223843725312, 72866344051761857125036085756974827868046155567347659617104342751006712298403388579855213944405728722944, [255, 308, 2333, 2341, 2389, 2432, 2436, 1242, 1363, 1378, 2393, 233, 238, 239, 9, 10, 402, 1870, 443, 2437, 3, 546, 1977, 1983, 134, 198, 24]⟩,
  ⟨2439, 32592575621351777380295131014550050576823494298654980010178247189670100796213387298934390784, 74366524642622405428665075721999126422007761042688081300143748357675240923257932986292473931377934336, [947, 1978, 1984, 139, 204, 209, 2, 25, 457]⟩,
  ⟨2440, 6739986666787659948666753771754907668409286105635143120275902562304, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, [365, 366, 367, 24]⟩,
  ⟨2441, 68351585149469122636640694597425667667286544715412911474268414745669128157556008792656968905916416, 1393796574908163946346572687851156177682432, [2332, 2335, 2429, 2431, 2440, 2245, 2338, 2341, 2358, 2361, 2414, 2430, 17, 19, 119, 2411, 2432, 15, 2333, 2435, 2438, 2434, 2439, 546, 3, 215, 987, 2422, 2, 272]⟩,
  ⟨2442, 64, 130370302485407109521180524058200202307293977194619920040712988758680403184853549195737432064, [508, 509, 510, 10]⟩,
  ⟨2443, 34996011629120766411311813014177072860200761471114893281467309712737495176860115567789598131303220224, 65185151242703554760590262029100101153646988597309960020356494379340201592426774597868716032, [209, 211, 17]⟩,
  ⟨2444, 2239744742177804210557442280568444278121851185304314685655258472111611539993283787364081690754525691904, 1146749307995035755805410447651043470398282494584140561868794419693461438044242404035009276555062843277312, [318, 320, 20]⟩,
  ⟨2445, 66749594872528440074844428317798503581334516323645399060845050244444366430645053217014584180736, 68351585149469122636640694597425667667286544715412888638305331450311031224980497600734786781970432, [588, 589, 6]⟩,
  ⟨2446, 2187250724783011924372502227117621365353169430893212436425770606409952999199375923295570771060981760, 16687398718132110018711107079449625895333629080911349765211262561111091607661254297054391304192, [101, 102, 13]⟩,
  ⟨2447, 0, 6739986669926210816360094153672802380013119314276616652866625471488, [1348, 1368, 1371, 1625, 1635, 1733, 1739, 1747, 1750, 2350, 2366, 2445, 2446, 6, 103, 162, 583, 584, 590, 2411, 10, 11, 13, 96, 540, 566, 615, 1866, 1871, 3, 5, 107, 112, 549, 803, 890, 526, 531, 7, 9, 605, 1849, 2344]⟩,
  ⟨2448, 205688069665150755269371147819668813122841983204197482918576128, 1146749307995035755805410447651043470398282494584140561868794419693461438044242404035009276555062843277312, [317, 2444]⟩,
  ⟨2449, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607119872, 65185151242703554760590262029100101153646988597309960020356494379340201592426774597868716032, [325, 326, 20]⟩,
  ⟨2450, 2239744742177804210557442280568444278121851185304314685655258472111611539993283787364081690754525691904, 581022435234284990963476171604642076311303467822017418668537677968883811020843132737509155154427904, [497, 2448, 2449, 1322, 1324, 2408, 275, 277, 2332, 19, 61, 899, 906, 2336, 20, 319, 483, 25]⟩,
  ⟨2451, 8343699359066055009355553539725018635736479691210944253753450949368668645813831346010114228224, 4479489517730405857379104598559102715142542785136557231622677732350108864582582479697902158354000642050, [318, 319, 338, 631, 2384, 25]⟩,
  ⟨2452, 205688069665150755269371147819668813122841983204197482918576128, 8958978968711216842229769122273777112486581988938598139599956403855167484720643781523509973086428463104, [320, 321, 322, 25]⟩,
  ⟨2453, 2239744742308174513042849390089624802180051387611608662849878392152324528751964190548935239950263123968, 4955527991464837130032430543026392640324015009368723922047560173247935707852295302071335174929383424, [518, 2448, 2450, 2452, 2, 20, 84, 319, 324, 333, 1324, 1840, 2434, 25, 266, 275, 961, 2389, 19, 376, 2361, 22, 129, 1826]⟩,
  ⟨2454, 3359617123957071119639546401589469389955090523119745583064086465931972553795157321212511471440798679040, 4955523298133947655376487780527526545116731946785544915730438877721523855827012379030867844265934848, [5, 549, 2452, 20, 333, 2171, 2173, 2451, 226, 227, 286, 2329, 2453, 3, 17, 19, 61, 117, 540, 1956]⟩,
  ⟨2455, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115776, 307615507970047316084920547902581143741246906137468488325676168959190272059107400789408985913492480, [1303, 1311, 1583, 1689, 1693, 1849, 1850, 2350, 2448, 2452, 20, 103, 160, 162, 319, 338, 2411, 13, 15, 25, 96, 266, 487, 2454, 465, 566, 631, 954, 2329, 546, 2383, 2, 3, 324, 455, 991, 1137, 2385, 2389, 2408, 22, 72, 117, 2240]⟩,
  ⟨2456, 1119872372392605130132792235496027379642824771690264539396193750889025823176884504538974238593177878528, 4591476721506217128438086950212088537854737320736153279195922785160556399990517030529200778647408471965696, [3, 329, 338, 458, 465, 631, 1892, 1980, 2050, 2056, 2329, 2383, 2, 158, 160, 286, 385, 455, 1137, 2385, 2402, 15, 19, 22, 129, 1826, 2361]⟩,
  ⟨2457, 2239753286125947894197771860655268956330103908052738961511068889130223160059064067943077585119954862080, 33374797436264220037422214165639238457454918110512289962159015602810452443073678234530110243840, [1850, 2448, 2452, 20, 319, 25, 469, 1934, 1958, 1959, 2370, 2381, 354, 2359, 2455, 10]⟩,
  ⟨2458, 130370302485407109521180524058200202307293977194619920040712988758680403184853549195737436160, 4479489484355608421114884561136888556243290994469299069799978201927583742360321890761754986543214231552, [324, 325, 2]⟩,
  ⟨2459, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115776, 41718496795330275046777767705364051405121732650945128184783064071187092498401917440613884625920, [1303, 1311, 1591, 1689, 1693, 1849, 1850, 2350, 2448, 2452, 20, 103, 158, 160, 319, 338, 2411, 13, 15, 25, 266, 465, 469, 631, 2329, 2456, 2458, 521, 1322, 1699, 1700, 218, 226, 286, 17, 19, 61, 117, 1958, 2457, 353]⟩,
  ⟨2460, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115776, 4759457610502631383698784883630158256647735139078548372174766801707073329068294452008042907732275364864, [1850, 2448, 2457, 319, 353, 1958, 25, 469]⟩,
  ⟨2461, 645063983753005876735938356821528893069956728559026211750688267242423338523879947277078506167639033774080, 4374505686600854624476063892602274622212913848843676876200006579350599292525776435376249770266853376, [2149, 2150, 2357, 22, 134, 382, 1567, 24, 416]⟩,
  ⟨2462, 2239744742308174513042849390089624802179845699541943512094609021004504859938841348565731042467344547840, 4759457615717443483115069264477379218975743231370307459936726943354010067236604830899796933118351376384, [333, 338, 520, 2166, 2168, 2171, 2361, 103, 105, 160, 162, 226, 227, 13, 15, 17, 61, 117, 2460, 207, 2, 497, 766, 769, 770, 898, 906, 908, 2337, 2370, 2381, 2431, 353, 354, 439, 474, 546, 2359, 10, 600, 2461, 81, 25, 454, 1442, 1443, 382, 424, 22, 24, 76, 129, 920]⟩,
  ⟨2463, 2239744742308174513042849390089624802179845699541943512094609021004504859938841348565731042467344547842, 4759457614674481063231812388307935026510141612911955642379767583028306157167161605420968539552451919872, [333, 2166, 2168, 2171, 2458, 2462, 103, 105, 160, 162, 226, 227, 1314, 2383, 2411, 2, 3, 13, 15, 17, 61, 117, 207, 518, 2460]⟩,
  ⟨2464, 2239744742308174513042849390089624802179845699541943512094609021004504859938841348566307503219647971330, 4479489517730405857379104598559102721882529451924217180289431504105016532991868585333045278629903204352, [286, 287, 2458, 19, 1308, 1601, 1691, 1695, 1699, 2350, 2463, 103, 160, 162, 226, 227, 279, 5, 13, 15, 17, 61, 117, 2459, 207, 2, 497, 2383, 521, 766, 898, 906, 2370, 2381, 353, 354, 546, 2359, 10, 566, 960]⟩,
  ⟨2465, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115776, 1042962419883256876169444192465601618458351817579796020307286722248348974571530160766535598080, [2035, 2273, 2370, 546]⟩,
  ⟨2466, 8388608, 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456512, [544, 545, 546, 11]⟩,
  ⟨2467, 274877906944, 8343699359066055009355553539724812947666814540455674882605631280555545803830627148527195652096, [564, 565, 566, 10]⟩,
  ⟨2468, 2305843009213693952, 16687398718132110018711107079449625895333629080911349765211262561111091607661254297054391304192, [2341, 2362]⟩,
  ⟨2469, 8343699359066055009355553539724812947666814540455674882605631280555545803830627148527195914240, 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456512, [519, 520, 5]⟩,
  ⟨2470, 0, 16752583869374813573471697341478725996487282056002053937276334882559044592852103537510951419904, [2131, 2278, 2350, 2446]⟩,
  ⟨2471, 5232043717727350635862185167407885833692163881540141313526374539851417811076855968409729824282474222452736, 2274740774698765950255243394351800331308428678449624273642135257182368627114538793437474870165258633216, [187, 2470, 2346, 2352, 2357, 15, 22, 159, 372, 382, 1428, 1429, 1697, 416, 454, 24, 25, 409]⟩,
  ⟨2472, 5241002696696061852704414936530159610804650463529079911665974496255272978561576612191253334255560650916000, 34996566517720719925321712538782595574811831891105327905338642978978711489231919603096304932169449472, [224, 502, 503, 2328, 9, 605, 2344, 2471, 20, 325, 333, 1432, 1434, 1699, 372, 416, 22, 24, 362]⟩,
  ⟨2473, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115776, 16687398718132110018711107079449625895333629080934186425192845373289997356163642274682184433664, [1568, 1681, 2336, 20, 337]⟩,
  ⟨2474, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945382030414776213962752, 16687398718132110018711107079449625895333629080911349765211262561111091607661254297054391304192, [337, 339, 20]⟩,
  ⟨2475, 2239744742242989361800145835329034540150745598388296523497299060984148365559501146973304267869475831808, 16687398718132110018711107079449625895333629080934186425192845373289997356163642274682184400896, [2473, 2474, 914, 2329, 2434, 2]⟩,
  ⟨2476, 2239744742242989361800145835329034540150745598388296523497299060984148365559501146973304267869475831808, 35835915891532266087051186507806215529395953851088021639334012040613515312172572482847977942202231816192, [2474, 2475, 381, 382, 5, 2467, 1574, 1969, 2233, 2370, 2466, 515, 2385, 2, 1295, 2434]⟩,
  ⟨2477, 4586997231980143023221641790604173881593129978336562247475177679470744039631051589313028302240512670171136, 4479489484355608421114884561136888556243342416486715357511631507797834017660535177359043768729651380352, [1575, 1578, 1602, 69, 71, 13, 61, 81, 25, 263, 265, 19]⟩,
  ⟨2478, 17498539795023075622500616572367513310854006123276288654598651611681579548526452545925611156706164736, 34192479973452693428339058405792283510963761953942737826642581837345433895387709560830083547005088, [700, 896, 1468, 2119, 2411, 540, 572, 3, 7, 526]⟩,
  ⟨2479, 4588397072978000909833467712628284585809344035423010034023653365145606811668355874058343422331675754889216, 273431502066256174118700366230845903359613504015537805015131970362991753498522720802709209505333248, [19, 65, 296, 297, 301, 302, 515, 550, 2329, 2446, 2468, 9, 10, 504, 560, 615, 1115, 2344, 171, 2478, 262, 263, 25]⟩,
  ⟨2480, 4589236976722320827432199232884742325871251623833796897010077668571729099150164308912375640646748762800128, 25161468379683572137587841143232690467325153886273297873727857105725531100683727966330177978368, [2329, 2336, 2370, 2467, 2468, 20, 515, 2477, 2359, 2381, 1191, 1204, 1225, 308, 2354, 2479, 61, 64, 13]⟩,
  ⟨2481, 4586999419764864565213793683705156425756883360156669271276777297728110851539605720134111663259430214959104, 273431502066256174118700366230845903359613504015537827851095053658349850431098231994631391629279232, [2329, 2468, 1191, 1204, 1225, 308, 2354, 2479, 13, 61]⟩,
  ⟨2482, 2239745276174563190784962879323870820509674147910780124063181587724193826735092466098878724926452269056, 0, [2381, 20, 345, 346, 7]⟩,
  ⟨2483, 2187784721541992151893100982544163753381820107023801599618257366811908554130821083361018917544787968, 273431502066256174118700366230845903359613504015537827851095053658349850431098231994631391629279232, [2329, 2468, 794, 1231, 2481, 465]⟩,
  ⟨2484, 22835963083295358096932575511191922182123945984, 273406340597876490546562778389702670669146178861651554553221325801406384176826763935899648675282946, [1199, 1203, 2332, 2333, 2335, 15, 119, 245, 17]⟩,
  ⟨2485, 162259276829213363391578010288128, 1119872371088902105278721140284222139060822748617324767449994550481895935590080472690438746635803557888, [303, 304, 305, 10]⟩,
  ⟨2486, 17498005798264095394980017816940970922825355447145699491406164851279623993595007385788105416184430592, 17087896287367280659160173649356416916821636178853222159576332862577760282200763140513170030854146, [1153, 1178, 2333, 15, 173]⟩,
  ⟨2487, 1067993517960455041197510853084776057301352261178349220936604099269206795465831466933663167414272, 8766090795419414978149169082119841878329499359751702967862658758502389754603824377463805328324820994, [118, 119, 173, 1151, 2393, 9, 17, 237]⟩
]

private def k5L4Steps_2 : List K5RupStep := [
  ⟨2488, 1119872371088902105278721140284222139060822748617324767472830513565191293687013048201630668817927503872, 290494236885243771205722952039059087585967815040504776712797658663821882706242674972691767360487426, [2332, 2335, 2484, 2486, 302, 2396, 2487, 15, 19, 300, 2333, 1202, 2353, 17, 239]⟩,
  ⟨2489, 1119872371088902105278721140284222139060822748617324767449994550481896097849357301903802138213813846016, 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746304, [300, 301, 19]⟩,
  ⟨2490, 550684157698359630617466533621837654546009759670074542251971664516666023052821396306394540408832, 0, [2380, 6, 575, 576, 7]⟩,
  ⟨2491, 8343699359066055009355553539724812947666814540455674882605631280555545803830627289264684007424, 2293498615990071511610820895302086940796564989168281123737588839386922876088484808070018553110125686554624, [461, 462, 5]⟩,
  ⟨2492, 1237940039285380274899124224, 1067993517960455041197510853084776057301352261178326384973520803911109862890320275011481043468288, [232, 233, 235, 17]⟩,
  ⟨2493, 18014398509481984, 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746304, [582, 583, 2366, 6]⟩,
  ⟨2494, 1146749308003379455164476502660399023938007307531807376409250094576067069324797949838839903844327527284736, 0, [2384, 2491, 25]⟩,
  ⟨2495, 66749594872528440074844428317798503581334516323645399060845050244444366430645017188217565216776, 65185151242703554760590262029100101153646988597309960020356494379340201592426774597868716032, [496, 497, 6]⟩,
  ⟨2496, 1146749307995035755805410447651043470398282494584140561868794419693461440640390833302423090820311007887360, 17087896287367280659160173649356416916821636178853222159576332862577757806245124400183696695492608, [480, 482, 25]⟩,
  ⟨2497, 533996758980227520598755426542388028650676130589163192486760401955554932049623047313055109087232, 2293498615990071511610820895302086940796564989168281123737588839386922876088484808070018553110125686554624, [471, 472, 7]⟩,
  ⟨2498, 73911576491867538948395595258758661178014352830760850939388457674592086666148591908064758327333764464640, 0, [2416, 2423, 22]⟩,
  ⟨2499, 2239744742177804210557442280568444278121851185304314685655258472111611539993283787364081690754525691904, 2293498615990071511610820895302086940796564989168281123737588839386922876088484808070018553110125686554624, [319, 321, 20]⟩,
  ⟨2500, 4280578511805857034018441326926945442557690447208150454616770272902512358171481434292842844389376, 34996011596528190789960035633881948585843065751616498404835472605286585209598965341402580384718260224, [1349, 1361, 1369, 1637, 1734, 1740, 1748, 1851, 2342, 2350, 2366, 2445, 2446, 2466, 3, 6, 219, 537, 543, 5, 10, 11, 549, 615, 891, 1872, 2492, 9, 531]⟩,
  ⟨2501, 71671831749689734737838152978190216906632642578296445065466405002596247546174436357823222904967330267136, 143343663499379469475676305956380433799785311823017570233599302461682679755530300504376159569382855409664, [362, 363, 22]⟩,
  ⟨2502, 4280317771200886219799398965878829042153075859253761214776688846924994997365111727194451369525248, 34996011596528190789960035633881948585843065751616498404835472605286585209598965341402580384718260224, [1372, 2500, 213]⟩,
  ⟨2503, 34996011596528190789960035633881941845650710894291398982812329702559247987190014771576210832368862208, 65185151242703554760590262029100101153646988597309960020356494379340201592426774597868716032, [209, 211, 17]⟩,
  ⟨2504, 35000283570600032610124825677294280949879916303336112288352223785774892427879516091961637031441858560, 0, [2393, 2492, 9]⟩,
  ⟨2505, 145583408308306868558762188311793306395705460901586736092144690623491521871154827880402054250872027742208, 10142442741865120732986013122562, [818, 823, 2341, 2362, 6, 338, 340, 20]⟩,
  ⟨2506, 136703170298938245273281389194851335334573089430825777276610662900632203654762821036681547189583872, 34175792574734561318320347298712833833643272357706444319152665725155515612490248800367393390985216, [613, 615, 11]⟩,
  ⟨2507, 0, 16687398718132110018711107079449883005420710519355436479146037147127572533753898121610043328512, [1304, 1690, 2350, 2446]⟩,
  ⟨2508, 34996011596528190789960035633881941845650710894291398982812329702559247987190014771576210832368861184, 257110087081438444086713934774586016403554249964735523803105280, [1186, 1478, 2408, 2410, 3, 218, 2466, 17, 220, 221, 958, 2467, 5]⟩,
  ⟨2509, 72057594037927936, 16687398718132110018711107079449625895333629080911349765211262561111091607661254297054391304192, [104, 2446]⟩,
  ⟨2510, 205688069665150755269371147819668813122841983204338220406931456, 4479489484355608421114884561136888556243290994469299069799978201927583742360321890761754986543214231552, [318, 319, 2494, 25, 465]⟩,
  ⟨2511, 71706827761286262928628113013824098841738306622403076515782463560543899125752340266959655995523796576256, 22397720844806038700197079387174822986869139206023777730216165455432896269128481535394909374900344979456, [337, 2116, 2365, 2400, 374, 515, 2458, 962, 992, 2408, 2466, 3]⟩,
  ⟨2512, 71706827761286262928628113013824098841738306622403076515782463560543899125752340266959655995523796568064, 291167089906142543967090153055388136361466804562251387068970126942235740479560917823084565686480724295680, [1807, 2116, 2511, 22, 364, 1992, 2385, 2466]⟩,
  ⟨2513, 143378659510975997666466265992014315741630962533911861632582114791385239003517490519147736026505828894720, 4479762915727304374803596151981938878088398983648604342721556071070278838294301966700608695383766335488, [385, 427, 465, 2467, 2510, 24, 2512, 410, 411, 25]⟩,
  ⟨2514, 143378659510975997666466265992014315741630962533911861632582114791385239003517490519147736026505828894720, 4479762907383605015737541142626385338363586035981789802265881188464647557738756162869981546856570683392, [2513, 2494, 460, 5, 424, 426, 24]⟩,
  ⟨2515, 145618404253153801877023708272582760019752608031146511167482103892349030874697651464528613414224319741952, 307598820571329183974901836795494954128684784848438910222139202788960752841959939742983869809295362, [615, 2468, 2474, 2509, 815, 816, 1119, 2482, 347, 600, 2359, 20, 2510, 2514, 1748, 2440, 2498, 2508]⟩,
  ⟨2516, 143343663499379469475676305956380433799785311823017570233599302461682679755530300504376159639751599587328, 4171849679533027504677776769862406473833407270227837441302815640277772901915313574263597826048, [424, 426, 24]⟩,
  ⟨2517, 12515549038599082514033330309587219421500221810683512323908446920833318705745940863528281833472, 0, [5, 460, 2494]⟩,
  ⟨2518, 1119872371088902105278721140284222139060822751755875635143334932399790647193913680741616468867820814336, 1146749307995035755805410447651043470398282494584140561868794419693461438044242404035009276555062843277312, [261, 262, 19]⟩,
  ⟨2519, 4271974071841820164790043412339104229205409044713305539894083215644459258601909666130322559860736, 286687326998758938951352611912760867599570623646035140467198604923365359511060601008752319138765710819328, [441, 442, 9]⟩,
  ⟨2520, 145583408241557273686233748236948878077906957320252219768499291562646471626710461449757037203391950880768, 8958979002086014278493989159695991271385833779605856301422655934277692617085269738711139159443735838722, [340, 816, 2516, 2517, 427, 24, 430, 1121, 2482, 347]⟩,
  ⟨2521, 34996011596528190789960035633881941845650710894291398982812329702559247987190014771576210832368861184, 273406340597876490546562778389702670720571334828806936710946030650872932013841127677521383458340864, [1990, 2005, 2408, 2410, 2466, 3]⟩,
  ⟨2522, 34996011596528190789960035633881941845650710894291398982812329702559247987190014771576210832368861184, 279968092772225526319680285071938958297594879319122840612870096878387735988400670107086892641705529344, [962, 992, 2408, 2410, 2466, 3]⟩,
  ⟨2523, 145618404319903396749552148347427188337551111612481027491127502953194081119142017895173630602441884958720, 307582133172611051864883125688415504502789451219357998872373991526399641750352278488686815417991170, [615, 2515, 6, 2520, 20, 338, 815, 816, 1116, 2432, 2510, 2516, 2517, 385, 427, 465, 2467, 2498, 24, 430, 1121, 2381, 2359, 2521, 2518, 25, 263, 411, 19, 2361, 2522, 2458, 515, 1589, 1605, 2352, 2357, 22, 364]⟩,
  ⟨2524, 4589236976722320827432199232884742325871251623833796897010077667874809544048149777085417983713522980225024, 4479489484355608421114884561136888556243496682538964220578083536158698769270377308846446916841840312448, [1574, 1605, 2440, 2477, 2498]⟩,
  ⟨2525, 2239744808927399083085882355412872595920149078569165858545388161808842115624527376027047602993779179520, 4479489484355608421114884561136888556243290994469299069799978201927583742360321890761754986543214231552, [337, 338, 6]⟩,
  ⟨2526, 1119872371088902105278721140284222139060822748617324767449994550481895935590080472691015207388106981376, 16687398718132110018711107079449625895333629080911349765211262561111091607661254297054391304192, [284, 285, 19]⟩,
  ⟨2527, 4586997231980143023221641790604174765016662367528727039123928050233103665918918053949516167023352019419136, 286687326998758938951352611912760867599570623646035140467198604923365359511060601008752319138765710819328, [410, 411, 25]⟩,
  ⟨2528, 4662028680909849059147844547078061193228003606075257523217972712716977830105949374240941519433067776704512, 291202085901051673439748003072310027800330440185647257738291218047469123424488578420714673875653448695808, [2332, 2524, 2525, 2527, 515, 1807, 2116, 2458, 962, 976, 985, 992, 1806, 2350, 2466, 2526, 6, 213, 286, 2385, 3, 19, 22, 92, 155, 370, 419, 1257, 2357, 2361, 2, 13, 454, 2256, 25, 81]⟩,
  ⟨2529, 66749594872528440074844428317798503581334516323645399060845050244444366430649628874235992604672, 286687326998758938951352611912760867599570623646035140467198604923365359511060601008752319138765710819328, [429, 430, 6]⟩,
  ⟨2530, 145583408308306868558762188311793306395705460901586736092144690623491521871154827880402054391609516097536, 286722596416696065018633118511173139244086943503108293517735970474393720013315133687379418880993732329474, [2529, 1118, 1121, 1123, 2432, 2482, 347, 396, 2359, 20, 2510, 2525, 816, 2516, 2517, 465, 2467, 2528]⟩,
  ⟨2531, 143343663499379469475676305956380433799785311823017570233599302461682679755530300504376159780489087942656, 573374653997517877902705223825521735199141247292070280934397209846730719022121202017504638277531421638656, [426, 427, 2517]⟩,
  ⟨2532, 2239744808927399083085882355412872595920149078569165858545388161808842115624527376025894681489172332544, 10142442741865120662617268944898, [816, 819, 2341, 2362, 2525, 6, 20, 340]⟩,
  ⟨2533, 2239744808927399083085882355412872595920149078569165858545388161808842115624527376027047602993779179520, 0, [2474, 2525, 6, 20, 340]⟩,
  ⟨2534, 2239744742177804210557442280568444278121645497234649534899989100963791871180161020938741219185930534912, 8958978968711216842229769122273777112486581988938598139599956403855167484720643781523509973086428463104, [347, 2482]⟩,
  ⟨2535, 0, 1146749581401376353681900994213821860100953215157044666109577800830451036272976334480162542937562310246400, [2264, 2521, 202]⟩,
  ⟨2536, 83730326771252716089978191576379079931859556853244643646147917030262488945472191970962365743104, 1147064272136951156638317335513848398803655060670276541613225755166255714311637219360460111862871583883264, [202, 549, 1562, 1964, 2442, 2466, 2, 3, 497, 518, 935]⟩,
  ⟨2537, 34996011629120766411311813014177072860200761471114893281467309712737495176860115567789598131303220224, 1146749307995035755805410447651043470398282546007727253590329907227207340317247601350120962275908287201280, [2412, 2443, 2, 17, 203, 1859, 2442]⟩,
  ⟨2538, 85816251611019229842317079961310283168776260488358562366799324850401375396429848758094164656128, 1147029549527523376644484894536315129801357659301653915411929752770248943047510275679449945859430664896512, [2447, 2535, 2537, 2467, 2536, 5]⟩,
  ⟨2539, 69128852892887119823605972881860657273442631407447212601588062289290283788768594461039773351936, 273439715395312754766600200603861569972360432859425398392344521052337698194285845898475396248109056, [1775, 2103, 2219, 2442, 2466, 2467, 2, 3, 5, 497, 518, 935]⟩,
  ⟨2540, 47890485652059026823698344598447161988085597568237568, 1146749307995035755805410447651043470398282494584140561868794419693461438044242404035009276555062843277312, [202, 203, 205, 17]⟩,
  ⟨2541, 2239744808927399083085882355412872595920149078569165858545388161808842115624527376025894822226660687872, 8959252408426612154984535722474380974056502925784717952977209155603493861210169660701542098590863720450, [340, 816, 1116, 2364, 2432, 2452, 2520, 2534, 422, 1119, 1122, 2341, 2362, 2498, 2501, 468, 469, 1872, 2157, 2317, 25, 286, 2518, 2540, 19, 256, 267, 273, 289, 2160, 2320, 2327, 2350, 2538, 103, 2359, 2380, 2539, 7, 13, 112, 594, 2344, 9]⟩,
  ⟨2542, 2239744808927399083085882355412872595920149078569165858545388161808842115624527376025894822226660687872, 8959252375051814718720315685052166815157251135117459791154509625180968738987986445379033504482081112066, [2534, 2541, 6, 1119, 2341, 2362]⟩,
  ⟨2543, 145583408308306868558762188311793306395705460901586736092144690623491521871154827880402054391609516097536, 307582133172611051864883125688415504502789451219357998872373991526399641750352278488686815417991170, [615, 2523, 2530, 2532, 24, 426, 427, 2517]⟩,
  ⟨2544, 1119872456905153716297950982601302100371105917393585255808556917281220785991455869120287504729968214016, 1151509039512500946609563079658785230741089727152993536041376883546596508911594560831250714703915298848768, [6, 261, 605, 2359, 2538, 2540, 2324, 2343, 2344]⟩,
  ⟨2545, 72791704206594888454136103960791519000263761828902370372608208148122560663756606121308367430158884274176, 148103395016844660279828937964122194135852557723513609023668342352103895598672492530997304038622905761792, [6, 256, 2359, 2361, 2501, 2544, 2494, 465, 571, 2008, 2172, 2266, 2267, 2350, 2467, 2493, 25, 83, 143, 584, 1600, 1988, 2466, 3, 10, 13, 76, 515, 615, 2255, 2357, 2, 22, 376, 454, 1256]⟩,
  ⟨2546, 73911576558617133820924035333603089495812804990077950975345039392650181993389677628213974606918088392704, 143343936905720067352166852519158823502455980969196431885153855683008481009797643168231683100778508058626, [2498, 2501, 2532, 2533, 2542, 20, 422, 1116, 2432, 2510, 1872, 2157, 2317, 2526, 6, 286, 19, 256, 267, 273, 289, 2545, 7, 344, 574, 1122, 468, 469, 25, 2540, 1775, 2103, 2219, 2442, 2466, 2467, 2517, 2, 3, 497, 518, 619]⟩,
  ⟨2547, 2239744808927399083085882355412872595920149078569165858545388161808842115624527376025894822226660687872, 307582133172611051864883125688415504502789451219357998872373991526399641750352278488686815417991170, [615, 2533, 2543, 2546, 815, 384, 385, 2517]⟩,
  ⟨2548, 8543948143683640329580086824678208458410818089426611079788166431299020107924388035303821973389312, 34175792574734561318320347298712833833643272357706444319152665725155515612490248800367393390985216, [614, 2506]⟩,
  ⟨2549, 143343663499379469475676305956381317223317701015182361882349673920940593497478738313855220583589734252544, 0, [2516, 2517, 2531, 24, 465, 2527]⟩,
  ⟨2550, 2240018215267996959576428918192145722123207416912819158850312842392557101697865107495358564474434879488, 10142442741865120592248524767234, [2532, 2533, 2549, 409, 815, 1116, 2432, 2494, 385, 465, 2467, 2498, 2501, 25, 2499, 2317, 2526, 6, 286, 468, 1122, 2482, 19, 256, 2359, 2251, 485, 486, 11]⟩,
  ⟨2551, 3359617113266706315836163420852666417182468245851974302349983651445687806770241418071316239907410673664, 2436842416225996077461006694577278783613324925443860459195143689104232844184054751308708487505360923394050, [468, 486, 1122, 2482, 2499, 2317, 2359, 286, 2251, 19, 256]⟩,
  ⟨2552, 4589236976805757821022859782978297861268499753310465042414634416700865856853705235123724255198794936745984, 143343834378342343148482897558116927370694518128184435002176469339553168128863372513616226168519845216258, [6, 2533, 1116, 2432, 2551, 25, 2448, 2540, 2317, 286, 19, 256, 2219, 2264, 2359, 2380]⟩,
  ⟨2553, 3359617113266706315836163420852666417182468245851974302349983651445687806770241418071316380644899028992, 16687398718132110018711107086189612562121289029578103536966170239662820455161518009578818633730, [2526, 2317, 2452, 2510, 20]⟩,
  ⟨2554, 4589236976722320827432199232884742325871251829521866562160832937245957363716962899927401187911005898801152, 0, [2448, 2499, 25]⟩,
  ⟨2555, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115776, 2293498684375031458516207751980203752381131959669079789033835664756422753804885856322225172942031392079874, [485, 2211, 2251, 2359, 2380]⟩,
  ⟨2556, 2239744808927399083085882355412872595920149078569165858545388161808842115624527376025894822226660687872, 143343697683515743569303679286083286052343958413956742480499296496954036201743901540320707677551966814210, [465, 2467, 2533, 2547, 2550, 2554, 1116, 2116, 2389, 2432, 2498, 2501, 2553, 6, 2317, 2552, 11, 286, 19, 256, 2555, 25, 484, 2211, 2251, 2359, 2380]⟩,
  ⟨2557, 2239744808927399083085882355412872595920149078569165858545388161808842115624527376025894822226660687872, 143343697675172044210237624276727732512619145466289927940043621614348404921188355736490080529024771162114, [2533, 2547, 2550, 2556, 815, 1116, 1807, 2116, 2384, 2389, 2432, 2494, 2498, 2501, 2517, 2540, 2553, 2554, 6, 382, 549, 2271, 22, 280, 370, 19, 256, 1562, 1566, 2328, 2442, 2]⟩,
  ⟨2558, 273406340597876490546562778389702670669146178861651554553221325801244124899921990402939147127881728, 154266052296753552104087387688449954440579239687044343340728320, [1598, 1618, 2328, 2402, 2, 513, 514, 11]⟩,
  ⟨2559, 273406340597876490546562778389702670669146178861651554553221325801244124899921990402939147127881856, 130370302485407109521180524058200202307293977194619920040712988758680403184853549195737432064, [513, 514, 11]⟩,
  ⟨2560, 2239744808927399083085882355412872595920149078569165858545388161808842115624527376025894822226660687872, 34175792574734561318320347298712833833643272357706444319152665725165658055232113920959641915752450, [2532, 2533, 2547, 2550, 2557, 1807, 2116, 2389, 2498, 2516, 2517, 2531, 24, 465, 2467, 2529, 2554, 1121, 2482, 2534, 20, 316, 2359, 2558, 2540, 25, 204, 206, 17, 2332, 2524, 2559, 2328, 2, 370, 371, 22]⟩,
  ⟨2561, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877634009095471104, 136703202891513866625058769489982350090311735919470831200961820898538065242904364914864989000433664, [2402, 942, 1620, 2440, 2466, 2498, 543, 1614, 1618, 2540, 3, 2494, 465, 25, 143, 204, 206, 2411, 17, 207, 982]⟩,
  ⟨2562, 2239744742177804210557442280568444278121851185304314685655258472111611539993283787364081831492014047232, 0, [2452, 2510, 20]⟩,
  ⟨2563, 2240018148518402087047988843346833980792314643413511186454542322289593115305060867371280573156223352832, 32592575621351777380295131014550050576823494298654980010178247189670101386509197932517916672, [2402, 2562, 942, 2466, 2561, 11, 541, 542, 3]⟩,
  ⟨2564, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734144, 68352139223254685616856159614652915223834420379966721042336652300192209944413400131454514411601920, [542, 2402, 2434, 711, 1081, 2440, 2490, 2501, 2362, 1201, 419, 420, 24]⟩,
  ⟨2565, 2239745276174563190784962879323870820509674147910780124063181587724193826735092390541015139749617205248, 68352660704464627245294244336749147818955579890724744252645667332478431543108598477727900119334912, [544, 2337, 2398, 2402, 2434, 2482, 2562, 711, 1081, 2440, 2490, 2498, 2501, 495, 572, 1079, 1080, 2362, 2540, 7, 1496, 2494, 2531, 24, 258, 436, 521, 763, 765, 2361, 2414]⟩,
  ⟨2566, 2239745276174563190784962879323870820509674147910780124063181587724193826735092390541015139749617205248, 68351617742044743988418074892556682217337121538907187293285341628568362099883119649334334219878400, [2402, 2434, 2482, 2562, 2564, 2565, 3, 488, 541, 711, 1081, 2440, 2490, 2501, 2362, 728, 1201, 2531, 24, 418]⟩,
  ⟨2567, 215015769256156155942760966170948895262535169112715863914762098461455273077419648554359797127916986302464, 573374653997517877902705223825521735199141247292070280934397209846730719032262406894888337215694248640512, [2373, 2531, 1496, 2347, 2362, 2490, 22, 2379, 2204, 2208, 2374]⟩
]

private def k5L4Steps_3 : List K5RupStep := [
  ⟨2568, 71672105756776686467084660214568461469489843956485953629829549771527500990298634155618780678810033455104, 136703463632118837439277811851030466336450298258562153988773541459774113966456040621942797529776128, [2402, 2434, 2501, 2567, 24, 364, 418, 1201, 2362, 2490, 22, 1511, 2365, 258, 1497, 1503, 2361, 2414]⟩,
  ⟨2569, 67108864, 260740604970814219042361048116400404614587954389239840081425977517360806369707098391474864128, [213, 2410]⟩,
  ⟨2570, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734144, 6740192354857325099422023142902727347363613749444182530007391797504, [1512, 2126, 2490, 2509]⟩,
  ⟨2571, 2240018215267996959576428918191262298590818224748027510099941383134643359749427298016297761373788569600, 293333180592165996422656179130950455191411448687894820091604234848235708991755697938912772096, [2402, 2562, 2563, 2569, 2359, 2482, 2566, 2570, 11, 2440, 2498, 2568]⟩,
  ⟨2572, 0, 286687326998758938951352611912760867599570675068052556754887425053830534836322009027078752424914076041472, [2204, 2208, 2210, 2332, 2358, 2361, 2414]⟩,
  ⟨2573, 71672106290773445447312180813323888011877872607162084218992742258287902945853565601369213994909260840960, 136703202891513866625058769489982349936045683670607764748933460033796596605649672067765910661758976, [2359, 2402, 2434, 2501, 2567, 24, 364, 448, 22, 370, 2379, 2572, 2490, 2509, 386, 572, 1496, 2549, 7, 594, 602, 1692, 2344, 9]⟩,
  ⟨2574, 260740604970814219042361048116400404614587954389239840081425977517360806369707098391483252736, 136703170298938245273281389194851335334573089430825777276610662900622062449960995201469573563940864, [543, 545, 3]⟩,
  ⟨2575, 2240019283261514920031470115702115383366875526100288688426326356655447270859290188336572772854832037888, 32592575621351777380295131014550050576823494298654980010178257330874902622048599547437907968, [2402, 2533, 2562, 2563, 2571, 2359, 2482, 2566, 11, 2574, 1081, 2440, 2498, 2573]⟩,
  ⟨2576, 2239744742177804210557442280568444284861632164022309483566742872718699539589447051016020613547509678080, 4171849679533027504677776769862406473833455160713489500329639348763576150903136872384547553536, [2440, 2498, 2501, 2516, 1521, 1628, 2359, 2482, 2490, 1496, 2362]⟩,
  ⟨2577, 2239745810171322171012483478079297362897702798586910713226374074484595782290023835701152504752650584064, 4171849679533027504677776769862612161903120311468758871477459017576698992886341069867466129664, [2576, 1522, 1629, 1666, 2344, 2359, 2490, 9, 572, 594, 7]⟩,
  ⟨2578, 2240019283261514920031470115702115383366875526100288688426326356655447270859290188336572772854832037888, 32592575621351777380295131014550050576823494298654980010178257330874902622048599272560001024, [2402, 2434, 2562, 2575, 2467, 2494, 2517, 2540, 2577, 567, 568, 11]⟩,
  ⟨2579, 8388608, 68351585149469122636640694597425667667286544715412888638305331450311031224980497600734786781970432, [541, 542, 544, 3]⟩,
  ⟨2580, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877634009095471104, 4503599635759360, [2562, 711, 1224, 2440, 2467, 2494, 2498, 2540, 1222]⟩,
  ⟨2581, 4658669064330579111812235904255963953353209166480081679504785921552292544254734064268030340698900887764992, 25031098077198165028066660619174695953087525059811111361772936085756804495321046543287736860674, [2362, 2509, 728, 730, 2124, 2125, 2126, 2501, 2531, 24, 258, 260, 429, 2518, 19, 25, 467, 2361, 1228, 1230, 2363, 7, 436]⟩,
  ⟨2582, 73911849898240729400507493598917346011699520605499119797552848533141111240259881220355573815515329593344, 8343699359066055009355553539724812947666814540455674882605631280555545803830631652126890131456, [427, 465, 2467, 2498, 2554, 1929, 1931, 2501, 2549, 24, 258, 260, 364, 752, 2449, 2, 19, 22, 2361, 2379, 2559, 1490]⟩,
  ⟨2583, 73911850498987083253263454272517200871886052837509766710361440080746563440259179096160728439104672366592, 8343699359066055009355553539724812947666814540455674882605631290696750605656462360500888403970, [465, 2370, 2467, 2482, 2498, 2533, 2554, 2581, 6, 2380, 2582, 724, 728, 1930, 2347, 2432, 2518, 22, 25, 263, 2379, 19, 2361, 1490, 2328, 2559, 2]⟩,
  ⟨2584, 0, 2787678220408058127307830632236777635577856, [2204, 2208, 2210, 2332, 2358, 2361, 2414]⟩,
  ⟨2585, 143343936905720067352166852519158823502455980969196431885153855683093551591385435042232406160387925344256, 0, [2373, 24, 447, 448, 11]⟩,
  ⟨2586, 71672105222779927486857139615813034927101815305809823040666357284767099034743702710458643032332023365632, 8343699359066055009355553539724812947666814540455674882605631290696750681214330590014772084738, [2467, 2501, 2585, 2584, 2379, 22, 364, 2347, 24, 427, 728]⟩,
  ⟨2587, 273406601338481461360781820750750787069550793449605943793061407227221642260728360110037538611134464, 0, [2574, 2579, 11]⟩,
  ⟨2588, 71672105222779927486857139615813034920361828639022163091999603513012191366334416604823499912056120803328, 8343699359066055009355553539725018635736479691210944253753450959509873523197534787497699049474, [2467, 2586, 1922]⟩,
  ⟨2589, 273406340597876490546562778389702670669146178861651554553221325801244124899924351586180581950488576, 266998379490113760299377713271194014325338065294581596243380200977777465722580068752870260867072, [601, 602, 11]⟩,
  ⟨2590, 1067993517960455041197510853084776057301352261178326384973520803911109862890320275011481043468288, 266998379490113760299377713277934206680195390394003619386282928314999874672559671369932828835840, [1992, 2286, 2344, 9, 594]⟩,
  ⟨2591, 4271974071841820164790043412339104229205409044713305539894083215644440689501320385426199072997376, 266998379490113760299377713271194014325338065294581599030973350794105358414544852834190335410176, [2492, 2504, 9, 594, 1971, 2332]⟩,
  ⟨2592, 73911850498954490677642102495136905740871502786932943216062785100736385193070746935403800432080637132800, 8343699359066055009355553539724812947666814540455674882605631290696750605656462360500821295106, [465, 2467, 2482, 2492, 2498, 2554, 2578, 2583, 2569, 2587, 2588, 2490, 2509, 572, 2362, 7, 728, 2589, 2590, 427, 2501, 24, 364, 22, 2365, 2379, 2591, 2344, 2276, 2283, 2285, 2361, 2414, 258]⟩,
  ⟨2593, 1569275433846670190958947355801916604025588861116008628224, 143343663499379469475676305956380433799785311823017570233599302461682679755530300504376159569382855409664, [256, 257, 259, 19]⟩,
  ⟨2594, 0, 4171849679533027504677776769862457895850871448402306843116594255825729433187894208438506356738, [628, 2324, 2516, 2593]⟩,
  ⟨2595, 273406340597876490546562778389702670669146178861651554553221325801244124899921990402939147127881728, 266998379490113760299377713271194065748924804906602735836152926959268466286089281960996912496640, [1648, 1650, 1657, 2328, 2402, 2442, 2]⟩,
  ⟨2596, 273406340597876490546562778389702670669146178861651554553221325801244126137862029688319422027005952, 271170229169646787804055490041056472221188936742983903086496795243744322583980159595580389064706, [554, 2589, 2594, 2595, 2344, 2504, 2593, 2332, 2516, 710, 724, 811, 826, 915, 2432, 110, 2392]⟩,
  ⟨2597, 0, 133499189745056880149688856635597007162669032647290798121711368146962496468199210945075239452674, [724, 1030, 1032, 2332, 2358, 2361, 2432, 19]⟩,
  ⟨2598, 73911850498954490677642102495136905740871502786932943216062785100736385193070746935403800432080637132800, 10141204801825835211973625643010, [2370, 2492, 2498, 2533, 2578, 2592, 2494, 2517, 2540, 2596, 7, 553, 2363, 2597, 2516, 2593, 1648, 1650, 2328, 2442, 2]⟩,
  ⟨2599, 3713820117856140824697372672, 21268296969666273051369382933820342274, [1373, 1374, 1377, 2332, 2333, 2335, 2338, 15, 17, 119]⟩,
  ⟨2600, 1067993517960455041197510853084776057301352261178326384973520803911112338770398845772030841716736, 1119872371088902105278721140284222139060822748617324767449994550481895935590080472690438746635803557888, [298, 299, 9]⟩,
  ⟨2601, 4271974071841820164790043412339104229205409044713305539894083215644443474866408777531817596026880, 21267647932558805082188364793132351490, [2492, 2504, 2600, 9, 114, 2332, 2392, 1384]⟩,
  ⟨2602, 175921860444160, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, [384, 385, 2517]⟩,
  ⟨2603, 573374653997517877902705223825521735199141247292070280934397209846730719022121202319736093181188715315200, 133499189745056880149688856635597007162669032647290798121690100488888732861290034376435130433536, [434, 435, 24]⟩,
  ⟨2604, 273406340597876490546562778389702670669146178861651554553221325801244128923227118080425040550035456, 71671832016688114227951913277567930171086670236846850411381247474242808503475174628735762407215153020930, [395, 2589, 2601, 627, 2344]⟩,
  ⟨2605, 302231454903657293676544, 133499189745056880149688856635597007162669032647290798121690100488888732861290034376435130433536, [437, 2603]⟩,
  ⟨2606, 2240018749264755939803949516946688840978846875424158099263133869895045315304358743176435267114310303744, 34175792574734561318320347298712833833643272357706444319152665725165656817292074635579367016628226, [2370, 2533, 2560, 2598, 2602, 402, 809, 825, 2599, 2604, 2605, 7]⟩,
  ⟨2607, 66749594872528440074844428317798503581334516323645399060845050244444366430649628874235992604672, 573374653997517877902705223825521735199141247292070280934397209846730719022121202017504638277531421638656, [431, 432, 6]⟩,
  ⟨2608, 273406340597876490546562778389702670669146178861651554553221325801244124899921990403079884616237056, 6740243778444016820957510676648629610227606262730177153792340918272, [2089, 2307, 2540, 2569, 2587, 1988, 2467, 2494]⟩,
  ⟨2609, 17771412138861971885526580595330673593494501626007351045959386177080868118494929376191044563312312320, 6740192354857325099422023142902727337222408948208643128392404697088, [1992, 2003, 2411, 2587]⟩,
  ⟨2610, 17771412138861971885526580595330673593494501626007351045959386177080868118494929376191185300800667648, 6740243778444016820957510676648629620368811064555868250577890705408, [2609, 2467, 2494, 2540, 2152, 2155, 2411, 2587]⟩,
  ⟨2611, 71672105222779927486857139615813034920361828639022163091999603513012191366334416604823500052793609158656, 143343663499379469475676305956380433799785568933104651672043389175617454351687908859271295838568834924544, [2501, 2593, 2608, 2610, 161, 162, 6]⟩,
  ⟨2612, 273406340597876490546562778389702670669146178861651554553221325801244124899924351586180581950488576, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734144, [603, 604, 11]⟩,
  ⟨2613, 1237940039285380274899124224, 533996758980227520598755426542388028650676130589163192486781669613628694903314769863986806521858, [628, 710, 724, 811, 826, 2344, 2432, 2504, 111, 2332, 2392, 915]⟩,
  ⟨2614, 71671836021663806579658317768233629238996885116917829830105191124924555522205839753508465210890500702208, 106338239662793270427212061474438512642, [2492, 2504, 9, 2332, 1273, 2239, 2379, 22, 399]⟩,
  ⟨2615, 0, 2787678220408058127308420923543536713859072, [2239, 2247, 2248, 2332, 2358, 2361, 2414]⟩,
  ⟨2616, 73911849964957731697414581896381479198483474136256812626899592613975983237515815490243662996708859576320, 10141204804777314263767153901570, [2370, 2498, 2533, 2562, 2611, 2516, 2517, 2531, 2549, 2585, 24, 2467, 2529, 2614, 2615, 2344, 2379, 22, 364, 1992, 2059, 2385, 2466]⟩,
  ⟨2617, 2240018215267996959576428918191262298590818224748027510099941383134643359749427298016297761373788569600, 34175792574734561318320347298712833833643272357706444319152665725165656817292074635579367016628226, [2370, 2533, 2560, 2606, 2612, 2613, 2359, 2616, 396, 2602, 627, 809, 825, 2344, 2601]⟩,
  ⟨2618, 5339967589802275205987554265423880286506761305891631924867604019555549314451601375057405217341440, 533996758980227520598755426542388028650676130589186028449843697323793068822498317596585250258946, [708, 723, 809, 825, 914, 2432, 111, 2392]⟩,
  ⟨2619, 2239749014151876052377607070611856617225874702643694248205528995047007515624564266819119060295377485824, 0, [2343, 2364, 20]⟩,
  ⟨2620, 72791704187528231715645314193318867356751982241460626207895044842168286057799597155523535754729168568320, 280244169096618303947829841626577949376069508731262076944668295516822745325420286944865879396060233730, [596, 1069, 1276, 1277, 1279, 2347, 2362, 2529, 2607, 6, 22, 24, 256, 362, 468, 469, 25, 261, 409, 1876, 2159, 2447, 2535, 370, 374, 2467, 2517, 2536, 2537]⟩,
  ⟨2621, 72791704187528231715645314193318867356751982241460626207895044842168286057799597155523535754729168568320, 280244169096618303947829841626577949376069508731262076944667598618535291243447113953669859134763171842, [2620, 61, 62, 64, 13]⟩,
  ⟨2622, 71671832884432847570821634250545498302467216794195562618771435265207194033321855453231942780124206727168, 276076324392777628149556555522414610863821576930885082168960998061307345926995781060172475812282370, [297, 298, 2621, 19]⟩,
  ⟨2623, 74051560605003246584083875476138617263195407833655116571276288711460418985338437687300279309510075482112, 1120148447413294882906870696839744553671635148176839364843346168693002325732726759156289490458297499650, [308, 1067, 1270, 1271, 1272, 2347, 2362, 2376, 2404, 2432, 2529, 2533, 2562, 2607, 6, 22, 24, 362, 468, 469, 1103, 1114, 2309, 2310, 2351, 25, 111, 113, 169, 170, 13, 15, 81, 134, 1417]⟩,
  ⟨2624, 0, 560209591885048929129907132920500778941324297362289367633217011769843315517929040621060533026948120576, [1986, 2006, 2007, 2466, 2569, 3, 275]⟩,
  ⟨2625, 71671836021663806579658317768233629238996885116917829830105191124924555522204601813469179971353089933312, 143938869102861046595596173124934816513832300164486467106305752001886762801453834234094434012044841713664, [196, 2501, 2593, 2624, 2467, 2494, 2502, 2540, 268, 269, 1859, 2442, 2]⟩,
  ⟨2626, 2239749080901470924906047145456284935024378283978210571850928055892057760065216877346280248425733685248, 273940337356856718067161533816245058697796854992240717745708086203209821036170156967277578686562306, [605, 2359, 2492, 2504, 2533, 2562, 2619, 9, 236, 2332, 2618, 2602, 2623, 2498, 2621, 2622, 19, 826, 2625, 2516, 2517, 2531, 2549, 24, 258, 571, 2009, 2467, 2529, 2569, 1129, 1600, 1988, 2466, 2534, 3, 20, 275, 515, 994, 2458]⟩,
  ⟨2627, 2519712901699624609405562640483928130685354765723497050407886799429316099522047494198504368148123222016, 8408884510308758564117027225286559351072334616247443015818676102899804740994758550781362700288, [2422, 2449, 2507, 6, 1701, 2376, 19, 286]⟩,
  ⟨2628, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 286687326998758938951352611912760867599570829334104805617976710257596474537970656426837011069064336900224, [1576, 1605, 2379, 22, 364]⟩,
  ⟨2629, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427713024, 32592575621351777380295131014550050576823494298654980010178247189670100796213387298934358016, [370, 371, 22]⟩,
  ⟨2630, 217255240057996603296600341289983523295598116813095521208944341854332861748919978132590134246669687980032, 273406340597876490546562778389702670669146178861651577389184409096602221909872886120870107372584960, [2498, 2516, 2517, 2531, 2533, 2549, 2562, 24, 465, 1703, 2059, 2467, 2628, 2629, 515, 2, 372, 2449, 2627, 22, 374, 962, 976, 2350, 2361, 2365, 2466, 3, 92, 419, 1139, 2256, 13, 81, 454, 25]⟩,
  ⟨2631, 71671831816439329610366593053034645217691159492843301440445050291686390122209516682833097113646481276928, 143343936905720067352166852519158823502456238079283513323597942396943255585671681353050655064948947812352, [2501, 2593, 1839, 1846, 2134, 2137, 2285, 2288, 2290, 2293, 2324, 2350, 2402, 2412, 2509, 2540, 2569, 6, 103, 160, 162, 226, 286, 287, 2494, 13, 15, 17, 19, 61, 76, 117, 465, 2361, 2467, 25, 1574, 1969, 2255, 2357, 2466, 3, 22, 376, 515, 1137, 2, 454]⟩,
  ⟨2632, 2239744808927399083085882355412872595920149078569165858545388161808842115624527376025894822226660687872, 34709789333714788838919102725255221862293948488295607511639426127121211748737234773085107538362370, [600, 2359, 2533, 2560, 2562, 2617, 2626, 237, 605, 2344, 627, 628, 2602, 2498, 2631, 2516, 2517, 2531, 2549, 2630, 24, 1703, 2332, 2335, 2467, 2629, 17, 198, 1597, 1986, 2002, 2411, 2466, 3, 215, 515, 992, 2449, 2]⟩,
  ⟨2633, 66749594872528440074844428317798503581334516323645399060845050244444366430645017328955053572096, 143343936914128951862475611083274967310950137794891634801317681011324151029015853536714083860966103060482, [571, 1049, 1668, 1669, 1671, 1672, 2350, 2402, 2422, 2443, 86, 149, 2332, 2361, 13, 61, 76, 1231, 2269, 2341, 2347, 2357, 22]⟩,
  ⟨2634, 71671831816439329610366593053034645217691159492843301440445050291686390122209516682833097113646481276928, 143343936905785252503409556073919413764485338180437160312195252356963612090192226429074148804136630489090, [2495, 2501, 2593, 2633, 2494, 2517, 2540, 935, 1875, 2156, 2158, 2466, 149, 518, 2411, 3]⟩,
  ⟨2635, 9077944902663867850178842251220596487061494220015774272274926833244433834638557834840633547685888, 4374501449566023848745004454235242730706338861786424872851541212819905998398751847600018227397132290, [164, 2432, 7, 109, 110, 230, 231, 291, 13, 17, 19, 61, 117, 915]⟩,
  ⟨2636, 533996758980227520598755426542388028650676130589163192486760401955554931454604870471479812161536, 8749002899132047697490008908470485461412677723572849745703082425639811996797503692894052708092215296, [165, 166, 7]⟩,
  ⟨2637, 9077944902663867850178842251220596487061494220015774272274926833244433834638557834840633547685888, 1152991873351024642, [2635, 2636, 15, 167, 168, 7]⟩,
  ⟨2638, 9077944902663867850178842251220596487061494220015774272274926833244433834567722337597588869480448, 10141204801826988203846976667650, [710, 717, 721, 724, 2637]⟩,
  ⟨2639, 533996758980227520598755426542388028650676130589163192486760401955554931454604870471479812161536, 17498005798264095394980017816940970922825355447145699491406164851279623993595007385788105416184430592, [167, 168, 7]⟩,
  ⟨2640, 1294852963068302039456041917209058390677104953764912351527248685755094131082199931747742686813135831040, 275407264000422518863494740496480367988340734760073769888051057411864147619230439864733882388480, [17, 209, 214, 215, 230, 1732, 2504, 2526, 3, 560, 2466, 2490, 675]⟩,
  ⟨2641, 72791704654775395823344394717229865581341507310802240473412838268083637768911400119522674383081942548480, 286687600413508421338151917039656284527527852143286336735000601160509836858085305744938772799192129605642, [571, 669, 1050, 1053, 1055, 2350, 2569, 2636, 2639, 15, 164, 465, 2333, 7, 1210, 245, 2640, 117, 1233, 2354, 13, 61, 19, 258, 275, 2270, 2540, 3, 25, 472, 521, 804]⟩,
  ⟨2642, 71671832350436088590594113651790071760079188143519432029608242778446792077765686068032520070030646312960, 273406405783027733250117538979964700026357419590078595949895280932334661925924697989234753775079426, [2492, 2495, 2634, 2516, 2517, 2531, 2549, 24, 571, 1050, 1053, 2350, 2467, 2529, 2569, 1129, 2600, 2641, 1622, 1727, 1729, 2526, 6, 223, 226, 286, 2380, 17, 19, 732, 2332, 2466, 3, 92, 1233, 13, 61]⟩,
  ⟨2643, 5339967589802275205987554265423880286506761305891631924867604019555549314451601375057405217341440, 22835963083295368243089213056644067188096892930, [9, 1106, 1129, 1205, 1233, 2485, 114, 2392]⟩,
  ⟨2644, 71671832350436088590594113651790071760079188143519432029608242778446792077764448127997846375774174576640, 34996020005412701098718599750025743599820869801834366479883886263321608943431332830776901910677950496, [427, 2467, 2529, 24, 196, 428, 2490, 2501, 6, 551, 694, 729, 750, 2466, 2569, 3, 525, 526, 7]⟩,
  ⟨2645, 73911577092613892801151555932358516038200833640754081564508231879410583948945847013413397563302253428736, 273406405783027733250117538979964699769247332508640151863181346157748645444925408664925718622240770, [2449, 2482, 2492, 2498, 2562, 2642, 2344, 2504, 2619, 9, 503, 2332, 2643, 2644, 2494, 2517, 2529, 2540, 2607, 24, 428, 2593, 6, 549, 1555]⟩,
  ⟨2646, 71671832350436088590594113651790071760079188143519432029608242778446792077764448127997846305405430398976, 257110087081438444086713934774596157608354304840458827273863424, [2529, 2607, 24, 428, 2490, 2593, 1511, 1788, 2467, 2494, 2540]⟩,
  ⟨2647, 72791704654775395823344394717229865581341507310802240473412838964981925222994920708118244303685061443584, 143343663499379469475676305956380433799785568933104651672043389175617454351687908858681000028210129274112, [2593, 1412, 1821, 1867, 1877, 2350, 2392, 2509, 2540, 2636, 2639, 15, 134, 2490, 2494, 560, 1476]⟩
]

private def k5L4Steps_4 : List K5RupStep := [
  ⟨2648, 72791704654775395823344394717229865581341507310802240473412838964981925222994920708118244374053805621248, 34996011629120766411311813014177072860457871558196331725554023647512091334468469873782978463183929344, [207, 2354, 2402, 2629, 2647, 2549, 1760, 1761, 1764, 2636, 2639, 15, 164, 7, 110, 291, 13, 19, 61]⟩,
  ⟨2649, 71671832283686493718065673576945643442280684562184915705962844414500029287406078175467091007692901187584, 273406373190452111898340158684833685476306842766584297294915270754087472178377092609706777942949888, [2402, 2492, 2600, 2648, 2354, 2504, 115, 237, 2344, 13, 17, 61, 208, 2647, 19, 2355, 2516, 2517, 2531, 24, 198, 571, 1664]⟩,
  ⟨2650, 143343663499379469475676305956380433799785311823017570233599302461682679755530300504376159780489087942656, 70265429533654258070466634046153586362021989984860737208995223517874657302638033281811746449776443648, [2516, 2517, 2531, 24, 198, 571, 1665]⟩,
  ⟨2651, 71671832350436088590594113651790071760079188143519432029608242778446792077765686068032520070030646312960, 273406373190452111898340158684833685476306842766584297294915270754087472178452650473432692266369026, [2402, 2646, 1106, 1129, 2649, 1233, 2332, 2335, 2504, 237, 2344, 17, 119, 2428, 2650, 15, 134, 197, 1660, 1874, 139, 571, 2494]⟩,
  ⟨2652, 1601990276940682561796266279627164085952028391767489577460281205866664794335480412657959053557760, 273406340597876490546562778389709410912924622878472512063897974430864493710985955975379366312935680, [1877, 2540, 2494, 571, 1523, 1630, 1667, 2344, 2490, 9, 572, 594, 7]⟩,
  ⟨2653, 2187784721541992151893100982544163753381820107023801599618257366811908554130821083361159655033143296, 273414814667538042008681655123766453733719739661890740335557718047786444323519085137273271122657280, [465, 515, 2467, 1493, 1678, 1679, 2490, 2540, 25, 141, 143, 204, 206, 2483, 15, 17, 117]⟩,
  ⟨2654, 71671833351680011678520714774456496527056741863537176884289228691122545744429944587668492442650481262592, 143343936905850437654652259628680004026514438281590807300792562316983968584571489259414120242467318005760, [2442, 2501, 2593, 2652, 89, 2653, 2494, 2540, 1775, 2320, 2490, 2509]⟩,
  ⟨2655, 1122060155810444097430614241266766302814204568724348569049612807848707844144211293773799765553348345856, 1146749615585642998078013774653045892877570061945583306032132404212886263640541628242143460546584973934592, [510, 515, 2467, 2518, 2540, 1492, 2490, 2509, 550, 572, 751, 2125, 2569, 7, 526, 527, 3]⟩,
  ⟨2656, 2187784721541992151893100982544163753381820107023801599618257366811908554130821083361018917544787968, 273414814667538042008681655123766453733718170434347379317425785924139128210164047371709726307909632, [515, 2442, 2467, 1492, 2490, 2509, 550, 572, 751, 1820, 2123, 7, 150, 526, 527, 2411, 3]⟩,
  ⟨2657, 1122060155810444097430614241266766302814204568724348569049612807848707844144211293773799906290836701184, 286687634589366181223955938914763290078858191007477884630536589442790185107359825215891114816306268864514, [465, 2653, 2655, 2656, 25, 204, 206, 258, 17, 19, 2332, 1233, 2354, 13, 61]⟩,
  ⟨2658, 73911576558617133820924035333603089495812804990077950975345039392650181993389677628213974677286832570368, 34175792574734561318320347298712833833643272357706444319152665725165656817292074635579367016628226, [2498, 2533, 2560, 2562, 2617, 2632, 2645, 2482, 2492, 2651, 2, 2654, 2516, 2517, 2531, 24, 2529, 1106, 1129, 2600, 2657, 114, 115, 9]⟩,
  ⟨2659, 2239753352875542766726211935499697274128607489387255285156467949975273404503430498588094914075008434176, 34175792574734561318320347298712833833643272357706444319152665725155515612490248800367393390985218, [2533, 2548, 2632, 2638, 2658, 2602, 708, 716, 720, 723, 2432, 2636, 2639, 15, 164, 7, 109, 110, 230, 231, 291, 13, 17, 19, 61, 117, 914]⟩,
  ⟨2660, 2196328669685675792222681069368841961840230925113228210698045533243197433033943645561110765892534272, 10141204877387157737586141691906, [708, 716, 720, 723, 2432, 2636, 2639, 15, 164, 7, 109, 230, 231, 291, 13, 17, 19, 61, 117, 914]⟩,
  ⟨2661, 1122060222560038969959054316111194620612708150058864892695011868693758088591363089507209200126924947456, 73911576525242336384659815296180875336913553199410692813545175825310952878301534380813979590079933317122, [390, 1231, 2339, 2354, 2392, 2602, 13, 61, 401, 1280, 1364, 1706, 2175, 2344, 2367, 2529, 2605, 2607, 7, 19, 24, 286, 504, 560, 646, 648, 2494, 2517, 2636, 2639, 15, 139, 230, 231, 549, 1469, 17, 196, 499, 1571, 2402, 2]⟩,
  ⟨2662, 2196395419280548320662755913797159760343812259629551856097106378293441877400374290578439720946106368, 71671865925482309472399471298537515612726489554781142823243970383507065033280762817994743877999142109186, [402, 2341, 2548, 2602, 2659, 2660, 336, 939, 950, 956, 2339, 2490, 2492, 2600, 6, 2661, 2332, 2335, 2504, 237, 401, 2344, 17, 119, 226, 620, 645, 15, 164, 7, 230, 395, 601, 648, 2431, 286, 19, 123, 246, 1241, 1758, 2206, 2442, 2467, 2494, 2517, 2529, 2607, 24, 139, 197, 549, 1473, 1571, 2402, 2, 499]⟩,
  ⟨2663, 9144694497536396290253686679538394990642828736339419671335771883488878200998367354926543923052544, 71671865925482309472399471298537515612726489554781142823243970383507065033280762817994743877999142109186, [2548, 2602, 2662, 939, 950, 2492, 114, 115, 9]⟩,
  ⟨2664, 600746353852755960673599854860186532232010646912808591547605452199999297875805154834695575306240, 73913764009590701450433728060363492070573668903512393158717662345791743338900288414751538322295985537026, [110, 395, 2350, 2602, 705, 706, 707, 708, 336, 2376, 2490, 6, 160, 162, 226, 227, 286, 15, 17, 19, 64, 117, 126, 246, 1235, 2361, 2529, 2607, 24, 196, 1923, 2105, 2467, 2494, 139]⟩,
  ⟨2665, 0, 279968359770605016433440584448768812699412367349721585866119417699977866239653253032706576130653552640, [2361, 1507, 1926, 2215, 436, 438, 499, 500, 526, 527, 2, 3, 24, 417, 1415, 2434]⟩,
  ⟨2666, 600746353852755960673599854860186532232010646912808591547605452199999297875805154834695575306240, 279968359770605016433440584448768812699206679280056435110850046552158197426530562165229830442022076418, [2361, 1243, 1382, 2497, 2529, 2607, 24, 428, 473, 6, 25, 2448, 2665, 549, 551, 2517]⟩,
  ⟨2667, 600746353852755960673599854860186532232010646912808591547605452199999297875805154834695575306240, 74471512944410369491148716128278485518738727108390162330006233850426281353696129275173534182436864262146, [247, 291, 395, 2339, 2602, 723, 336, 2490, 6, 286, 714, 719, 2636, 2639, 15, 230, 231, 2333, 17, 117, 907, 1237, 1239, 1379, 2497, 2529, 2607, 24, 196, 242, 469, 2431, 25, 139, 1753, 1784, 2202, 2402, 2442, 2467, 2517, 2, 499, 549, 1500]⟩,
  ⟨2668, 9144694497536396290253686679538394990642828736339419671335771883488878200998367354926543923052544, 71671865925482309472399471298537515612726489554781142823243970383507065033280762742436880152084818690050, [402, 2440, 2548, 2602, 2659, 2663, 342, 2339, 7, 395, 2664, 2666, 2667, 19, 249, 293, 723, 948, 2492, 2600, 336, 1130, 1133, 2376, 2490, 2529, 2607, 6, 24, 468, 469, 707, 714, 719, 2636, 2639, 15, 25, 109, 134, 139, 230, 231, 13, 17, 81, 117, 187, 196, 1766, 1784, 2214, 2402, 2442, 2467, 2517, 2, 499, 549, 1500]⟩,
  ⟨2669, 279968092772225526319680285071055534765205687154331191862498637620473983897520118172609695455043911680, 4171849679533027504677776769862406473833407270227837441302815640277772901915313574263597826048, [280, 282, 19]⟩,
  ⟨2670, 3138550867693340381917894711603833208051177722232017256448, 1146749307995035755805410447651043470398282494584140561868794419693461438044242404035009276555062843277312, [264, 2518]⟩,
  ⟨2671, 279968092772225526319680285071055534765205687154331191862498637620473983897520155951541549616112599040, 266998379490113760299377713271194014325338065294581596243380200977777465722580068752870260867072, [291, 293, 19]⟩,
  ⟨2672, 4611686018427387904, 573374653997517877902705223825521735199141247292070280934397209846730719022121202017504638277531421638656, [433, 2607]⟩,
  ⟨2673, 4374501449566023848745004454235242730706338861786425603602359878271365100241168204588536182012379136, 1146749307995035755805410447651043470398282494584140561868794419693461438044242404035009276555062843277312, [140, 142, 15]⟩,
  ⟨2674, 8749002899132047697490008908470485461412677723572849745703082425639811996797503692894052708092215808, 32592575621351777380295131014550050576823494298654980010178247189670100796213387298934358016, [145, 148, 15]⟩,
  ⟨2675, 33374797436264220037422214158899251790667258161822699530422525122222183215322508594108782608384, 266998379490113760299377713271194014325730432043528915850146761515072620692000909390014012457728, [1800, 1811, 1838, 2509, 2589, 6, 591]⟩,
  ⟨2676, 2169361833357174302432443920328451366393371780518475469477464132944441908995963058617070869544960, 266998379490113760299377713271194014325730432043528915850146761515072543320748454053746831262464, [2675, 2344, 9, 593, 1717, 1744, 2366, 2509, 6]⟩,
  ⟨2677, 4271974071841820164790043412339104229205409044713305539894083215644439451561281100045924175970304, 521481209941628438084722096232800809229175908778479680162851955034721612739414196782949728256, [530, 531, 9]⟩,
  ⟨2678, 16777216, 260740604970814219042361048116400404614587954389239840081425977517360806369707098391474864128, [90, 91, 2350, 13]⟩,
  ⟨2679, 0, 300373176926377980336799927430093266116397690205351615380569286637294726536070962647855613870848, [574, 1220, 1234, 1509, 1527, 2350, 2466, 2467, 2678, 3, 92, 526, 781, 13, 96, 549, 5]⟩,
  ⟨2680, 33374797436264220037422214158899251790667258161822699530422525122222183215322508594108782608384, 266998379490113760299377713271194014325730432043528915850146761515072543320748454053746831262464, [2676, 594, 1717, 1744, 2366, 2509, 6]⟩,
  ⟨2681, 0, 266998379490113760299377713271194014325730432043528915850146761515072543320748454053746831262464, [2679, 2680]⟩,
  ⟨2682, 8749002899132047697490008908470485461412677723572849745703082425639811996797503692894052708092215296, 267030972065735112076758008402208564376307255537827570830156939762262213421544667441045765619712, [2402, 2674, 2681]⟩,
  ⟨2683, 33374797436264220037422214158899251790667258161822699530422525122222183215322508594108782608384, 392366748947319606766560537295077598758681111235276046848, [1724, 1744, 2366, 2509, 6]⟩,
  ⟨2684, 33374797436264220037422214158899251790667258161822699530422525122222183215322508594108782608384, 266998379490113760299377713271194014325730432043528915850146761515072543320748454053746831262208, [2683, 593, 594, 9, 2344, 1804, 1811, 1844, 2509, 2589, 6, 591]⟩,
  ⟨2685, 0, 266998379490113760299377713271194014325730432043528915850146761515072543320748454053746831262208, [2684, 574, 1227, 1234, 1513, 1527, 2350, 2466, 2467, 2678, 3, 92, 526, 790, 13, 96, 549, 5]⟩,
  ⟨2686, 1075554995504608653549739323480151669035175311855614340335882157259113326275041780864833814530, 0, [2329, 2383, 2]⟩,
  ⟨2687, 11972621413014756705924586149611790497021399392059392, 17917957937422433684459538244547554224973163977877196279199912807710334969441287563047019946172856926208, [193, 2351]⟩,
  ⟨2688, 23945242826029513411849172299223580994042798784118784, 139984046386112763159840142535527767382602843577165595931249318810236991948760059086304843329475444736, [199, 200, 201, 24]⟩,
  ⟨2689, 17917957937422433684459538244547554224973163977877196279199912807710334969441287714162747398001503764480, 266998379490113760299377713271194014325338065294581596243380200977777465722580068752870260867072, [394, 395, 22]⟩,
  ⟨2690, 143343663499379469475676305956380433799785311823017570233599302461682679755530300504380771255401282797568, 33374797436264220037422214158899251790667258161822699530422525122222183215322508594108782608384, [430, 432, 24]⟩,
  ⟨2691, 33554432, 260740604970814219042361048116400404614587954389239840081425977517360806369707098391474864128, [154, 2411]⟩,
  ⟨2692, 32592575621351777380295131014550050576823494298654980010178247189670100796213387298934358528, 17498005798264095394980017816940970922825355447145699491406164851279623993595007385788105416184430592, [149, 150, 2]⟩,
  ⟨2693, 23945242826029513411849172299223580994042798784118784, 143343663499379469475676305956380433799785311823017570233599302461682679755530300504376159569382855409664, [196, 197, 199, 17]⟩,
  ⟨2694, 546812681195752981093125556779405341338292357723303109106442651602488249799843980805878294255763712, 65185151242703554760590262029100101153646988597309960020356494379340201592426774597868716032, [86, 88, 13]⟩,
  ⟨2695, 1146749307995035755805410447651043470398282494584140561868794419693461438044242404035009276555062843310080, 65185151242703554760590262029100101153646988597309960020356494379340201592426774597868716032, [454, 456, 25]⟩,
  ⟨2696, 144743503963501337712245521600778072521727740664973089581147705680825423008337178505634503962185093349376, 4479489488527458100647912065814665326105697468302706340027815643230399382638172163929559925871012249600, [19, 258, 280, 827, 830, 24, 329, 421, 3]⟩,
  ⟨2697, 91343852333181432387730302044767688728495783936, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115776, [126, 127, 128, 15]⟩,
  ⟨2698, 533996758980227520598755426542388028650676130589186028449843697313651864171787056879751292518400, 2240018148518402087047988843346833980792314643413511186454542322289593115305060867371280502787479207936, [2339, 2340, 2341, 2362, 2363, 2382, 2697, 7, 1682, 2379, 2689]⟩,
  ⟨2699, 2361183241434822606848, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734144, [605, 2612]⟩,
  ⟨2700, 10141204801825835211973625643008, 34175792574734561318320347298712833833643272357706444319152665725155515612490248800367393390985216, [614, 2506]⟩,
  ⟨2701, 35030187389102925351278355981180654679484354166649105427131482368284403502802505020376578225759846400, 2362336233308173664256, [1443, 2344, 2504, 1548, 1552, 2333, 2342, 10, 173, 174, 15]⟩,
  ⟨2702, 71706827761286262928628113013824098841738306622403088488403876575300605050338489878750153016923188625408, 0, [2406, 2687, 22]⟩,
  ⟨2703, 34996011857268795760774254676242989962051115508879353372052169783985225504550821141283309223843725312, 17917957945766133043525593253903107764697976925936341650830012105145590445921192431719336041704706801664, [2379, 2423, 2467, 1537, 1546, 1942, 2229, 2338, 2361, 2402, 2466, 2587, 3, 17, 215, 515, 853, 2422, 2]⟩,
  ⟨2704, 5575186299632655785383929568162090376495104, 143343663499379469475676305956380433799785311823017570233599302461682679755530300504376159569382855409664, [76, 77, 79, 13]⟩,
  ⟨2705, 34996012639490610673216911803326134311252329352643216539771690028263158056633240250404604398335426560, 0, [2408, 2569, 3]⟩,
  ⟨2706, 0, 51423586691721535487533745902273005197314521461968080843309056, [2085, 2096, 2121, 2124, 2344, 2359, 2700, 2342, 10, 598, 608, 7, 9, 592]⟩,
  ⟨2707, 533996758980227520598755426542388028650676130589163192486760401955554931445750433316099227385856, 1067993517960455041197510853084776057301352261178326384973520803911109862890320275011481043468288, [592, 593, 7]⟩,
  ⟨2708, 535039721400110777474924870734853630269134482406720151847086105865624452042481717045932308037632, 2239744742177804210557442280568444278121645497234649534899989100963791871181398885423621638060863651840, [2344, 2707, 9, 594, 607, 608, 7, 10, 342, 2548, 1119, 1256, 2434, 2686]⟩,
  ⟨2709, 365375409332725729550921208179070754913983135744, 143343663499379469475676305956380433799785311823017570233599302461682679755530300504376159569382855409664, [134, 135, 137, 15]⟩,
  ⟨2710, 71706827762329225348511369889993543034203908240861428333339422920869603035821783492438484389089696022528, 143343663516066868193808415975091540879234937718743518172972319774633679155591871263043811081716248870912, [2362, 2509, 2593, 2702, 2705, 2706, 2709, 2306, 2318, 2344, 2359, 2423, 2498, 2504, 22, 336, 2385, 2708]⟩,
  ⟨2711, 392318858461667547739736838950479151006397215279002157056, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115776, [246, 2367]⟩,
  ⟨2712, 535039721400110777474924870734853630269134482406720151847086105865624374670638965899306421190656, 71671831749689734737838152978190216899892655911901115948248107202670508370852777594416504616150613622784, [1770, 1781, 2217, 2311, 2402, 2442, 2467, 2686, 2, 1099, 2494, 2694, 81]⟩,
  ⟨2713, 260740604970814219042361048116400404614587954389239840081425977517360806369707239128971608064, 71671831816504514761609296607795235479720259593996948429042361645503321524752880601660375627896331436032, [2440, 2587, 408, 591, 1254, 2115, 2422, 2448, 2494, 2361, 2467, 2207]⟩,
  ⟨2714, 140737488355328, 66749594872528440074844428324538490248122182258988234749311036604697648550354479574107155334144, [2386, 821, 1275, 2448, 2467, 2494]⟩,
  ⟨2715, 533996758980227520598755426542388028650676130589163192486760401955554931445160137646478010089536, 73911576491932724099638298813519251440043401509897087626973032208536566935168724784488163158041458377730, [506, 507, 2339, 2440, 2711, 10, 2668, 2714, 2713, 2678, 739, 1245, 2448, 2467, 2494]⟩,
  ⟨2716, 137438953472, 8343699359066055009355553539724812947666814540455674882605631280555545803830627148527195652096, [558, 559, 560, 9]⟩,
  ⟨2717, 34996545593287171017480634389308484233679361570421988146004816462961203542121459931713857310378950912, 73911576491932724099638298813519251440043401509897087626973032208536566935168724784488163158041458376706, [2402, 2443, 2694, 2715, 1457, 1766, 2716, 81, 2494]⟩,
  ⟨2718, 34996545625879746638832411769603615248229412147245482444659796473139450731791560727927244609313308928, 73911576491867538948395595258758661178014301408743440638375722248516210440789384582895736383443589660674, [2717, 2, 89, 2442, 1457, 1766, 2716, 2494, 81, 82, 13]⟩,
  ⟨2719, 34996545625879746638832411769603615248229412147245482444659796473139450731791560727927244609313308672, 73911576491867538948395595258758661178014301408743440638375722248516210440789384582895736383443589660674, [2718, 1211, 1501, 1517, 1793, 2467, 2517, 2579, 562, 563, 568, 10, 11, 591, 2668]⟩,
  ⟨2720, 34996546668842166522089287939047807713831030605597300001619156798843360801234786206755497437724409856, 73911576491867538948395595258758661178014301408743434652065015741137857478496309777000487872743826522112, [2339, 2341, 2686, 2705, 2711, 2712, 195, 17, 188, 2719, 660, 931, 2358, 2361, 2432, 19]⟩,
  ⟨2721, 34996563323648309032847529269859756148906875362402886614313941999927674722656293071796407193181356032, 73911576491867538948395595258758661178014301408743434652065015741137857478496309777000483369144199151616, [2339, 2389, 2440, 2490, 2705, 2711, 2712, 2720, 195, 323, 695, 750, 793, 1341, 2402, 2434, 2467, 2636, 2639, 2674, 15, 17, 156, 164, 5, 7, 230, 554, 556, 557, 562, 563, 988, 2669, 2681, 9, 10, 123, 203, 204, 402, 2259, 25, 477]⟩,
  ⟨2722, 34996546636249590900737510558752676699280980028773805702964176788665113611564685410542110138790051840, 73911576491867538948395595258758661178014301408743434652065015741137857478496309777000483369144199151616, [2440, 2705, 2711, 2721, 336, 2509, 1263, 2318, 195, 323, 2686, 2720, 17, 572, 7, 230, 650, 653, 2602]⟩,
  ⟨2723, 1146749317139730253341806737904730149936677485226969298208214091029233321533120605033376631483805789585408, 71671831749689734737838152978190216899892655911508785116799651230841339877766388211117984017949514530818, [2494, 2602, 2668, 10, 158, 744, 771, 2333, 15, 173]⟩,
  ⟨2724, 34996546636249590900737510558752676699280980028773805702964176788665113611642056663001950005598617600, 73911576491867538948395595258758661178014301408743434652065015741137857478496232405748028032877085065216, [2339, 2341, 2344, 2389, 2440, 2490, 2504, 2509, 2711, 336, 572, 2342, 2708, 7, 576, 1189, 1913, 2087, 2306, 2448, 195, 323, 2686, 17, 230, 2723, 691, 931, 2361, 2671]⟩,
  ⟨2725, 883423532389192164791648750371459257913741948437809479060803100646309888, 1146749307995035755805410447651043470398282494584140561868794419693461438044242404035009276555062843277312, [409, 410, 412, 24]⟩,
  ⟨2726, 4374501482158599470096781834530373745256389438609919171506521222998153188068852642660413652980466176, 65185151242703554760590262029100101153646988597309960020356494379340201592426774597868716032, [147, 149, 15]⟩,
  ⟨2727, 2658455991569831745807614120560689152, 17498005798264095394980017816940970922825355447145699491406164851279623993595007385788105416184430592, [180, 2378]⟩
]

private def k5L4Steps_5 : List K5RupStep := [
  ⟨2728, 0, 1237940040438301780042874880, [1274, 2394, 2727]⟩,
  ⟨2729, 0, 71671831749754919889080856532950807161921756012662432105396961190861696372145728393820944861068802392064, [373, 2389, 2728, 2695, 2725, 1807, 1813, 1815, 1817, 2333, 2700, 2727, 15, 172, 173, 10]⟩,
  ⟨2730, 0, 71671831749689734737838152978190216899892655911508785116799651230841339887907592994054353298444559319040, [2389, 2728, 2729, 2434, 2, 2329, 815, 818, 2602]⟩,
  ⟨2731, 34175792574734561318320347298712833833643272357706444319152665725196080431697552141215287893557248, 8749002899132047697490008908470485461412677723572849745703082425639811996797503692894052708092215296, [172, 173, 10]⟩,
  ⟨2732, 0, 71671831749689734737838152978190216899892655911508785116799651230841339918331207399531858934365436248064, [2389, 2728, 2729, 2434, 2, 2329, 845, 847, 2602]⟩,
  ⟨2733, 17498005798264095394980017816940970922825355447145699491406164851279623993595007385788105416184430592, 71671831749689734737838152978190216899892655911508785116799651230841339877766388192228518086470933676032, [2389, 2728, 2729, 2730, 2732, 2434, 2700, 2731, 2, 15, 2329, 2333, 865, 870, 2602]⟩,
  ⟨2734, 35184372088832, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, [383, 384, 385, 5]⟩,
  ⟨2735, 17532181590838829956298338164239683756658998719503405935725317517004779509207497634588472809575415808, 1237940041591364021601173506, [849, 873, 2333, 2731, 15]⟩,
  ⟨2736, 34175792574734561318320347298712833833643272357706444319152668383611507182321994607981513951674368, 1218425514250346906246630373138365699310768263308344540680694759906818413468284963880998402320646814040066, [175, 384, 2333, 2341, 2389, 2431, 2725, 864, 871, 1002, 2030, 2031, 2432, 2516, 2526, 2669, 123, 333, 334, 2361, 20, 126, 1414, 2339, 444, 10, 563, 2206, 2241, 2359, 2490]⟩,
  ⟨2737, 17532189934538189022353347519793223481471946386317946391400200125294516056323133211023235457331757056, 71671831749689734737838152978190216899892655911508785116799651230841339877766388192227365164966326829058, [2341, 2389, 2734, 2735, 2494, 2517, 2725, 2736, 15, 176, 2431, 2731, 844, 848, 979, 2027, 2028, 2432, 2516, 2526, 2669, 124, 333, 334, 2361, 20, 127, 1414, 2339, 444, 10, 563, 2206, 2241, 2359, 2490]⟩,
  ⟨2738, 0, 9022409239729924188036571686860194872274178759759600722279446654168393344106373891940120797380608000, [1992, 2003, 2006, 2466, 2569, 3, 153]⟩,
  ⟨2739, 550684157698359630617466533621837654546009759670074542251971664516666023128379255528709236457472, 45671926209126012058982458955305670568096825344, [2482, 2490, 2206, 2339]⟩,
  ⟨2740, 4586997266155935597956203108924521180305963811979834605181621997926514135788476798462031714201765324783616, 71680580760932566144601697996454240925078881536899172507001029195872610970318731499750886366201614696450, [176, 385, 2377, 2431, 2440, 2467, 2731, 571, 844, 979, 981, 2432, 2526, 2334, 2739, 2359, 2738, 2241, 2339, 2554]⟩,
  ⟨2741, 4589236976722320827432199232884742325871251623833796897010077667874809544048149777085419136635027587072000, 6739986666787659948666753771754907668409286106225438931184364027904, [2533, 2554, 2174, 2366]⟩,
  ⟨2742, 68351585149469122636640694597425667667286544715412888638305331450311031224980497600734786781970432, 1393839110204029063654505609677085148708864, [2236, 2441]⟩,
  ⟨2743, 4587014798337526436786159407262685419989720470978554108587557723244028482111994436127921647981958946357248, 8343699359066055009355553546464799614454474489122428654403074244829949217988987905090774892544, [2467, 2742, 2339, 2554, 2609, 2741, 571]⟩,
  ⟨2744, 17532181590838829956298338164239683756658998719503405935725317519663235500777329380396086930136104960, 71671831749689734737838152978190216899892655911508785116799651230841339877766388192227365164966326829058, [2341, 2440, 2733, 2734, 2735, 2737, 465, 2467, 2740, 15, 175, 2333, 2431, 2743, 864, 1002, 1003, 2359, 2432, 2482, 2526, 2739, 123, 342, 2671, 7]⟩,
  ⟨2745, 17498022485662813527090036528048050372451250780774780402755930062542185104686615047042402470575734786, 71671831758033434096904207987545770439617468859175599657255327507286081362350997649973310683544715001856, [2329, 2389, 2440, 2716, 2190, 2193, 2332, 2338, 2358, 2361, 17, 19, 119, 283, 15, 2333, 1070, 2272, 2434, 2448, 2695, 2]⟩,
  ⟨2746, 42535295865117307932921825928971026432, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, [2398, 2431]⟩,
  ⟨2747, 17498005798264095394980017816940970922825355447145699491406164853938079985164839131595719536745119744, 68351585149469122636640694597425667667286544715412888638305331450311031224980497600734786781970432, [175, 176, 15]⟩,
  ⟨2748, 17498556482421793754610635283474592760479901456905369565948416822944140659618060207179908211097468930, 71671831758033434096904207987545770439617468859175599657255327507243546066485880342040384354016116604928, [2490, 2745, 2746]⟩,
  ⟨2749, 1152921504606846976, 16687398718132110018711107079449625895333629080911349765211262561111091607661254297054391304192, [336, 2474]⟩,
  ⟨2750, 2239744742308174513042849390089624802179845699541943512094609021004504859938841348566883963971951394816, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784966305611776, [2440, 2533, 2746, 341, 2386, 20, 2458, 833, 842, 855, 857, 2350, 2466, 2569, 2705, 3, 92, 275, 277, 2332, 13, 19, 61, 2224]⟩,
  ⟨2751, 17566357383413564517616658511538396590492641991861112380044470182729935024819987883388840202966401026, 71671831758033434096904207987545770439617468859175599657255326113446971158321933996057992313493522481152, [2329, 2431, 2467, 2733, 2749, 2750, 2339, 2742, 2748, 2359]⟩,
  ⟨2752, 8343699359066055009355553539724812947666814540455674882605631280555545803830627148527195652096, 71671831749689734737838152978190216899892655911508785116799651405065911741286881523254096032988812804096, [2341, 2440, 2196, 2326, 2448, 2494]⟩,
  ⟨2753, 17532189934538189022353347519793223481471946386317946391400200122636060064753301465215621336771067904, 71671831749689734737838152978190216899892655911508785116799651230841339877766388230006297027923488538624, [2341, 2440, 2752, 2333, 15, 2731, 2187, 2325, 2448, 2494]⟩,
  ⟨2754, 34175792574734561318320347298712833833643272357706444319152665725155515612528618028040709258346498, 2239745009176183700671202579946157549315659822572714829481585344386528144822743975893872575670466379776, [593, 594, 2339, 2671, 9, 2361, 1759, 2077, 2094, 534, 2686, 488, 505, 3, 10, 537]⟩,
  ⟨2755, 37778931862957161709568, 133499189745056880149688856635597007162669032647290798121690100488888732861290034376435130433536, [289, 290, 292, 19]⟩,
  ⟨2756, 34192479973452693428339058405792283459538605986787355668917876987716626704097910072678846291771392, 0, [2366, 2493, 6, 10, 584]⟩,
  ⟨2757, 34192479973452693428339058405792283459538605986787355668917876987716626704136279282337763649650690, 2239744742177804210557442280568444278121645497234649534899989101006327167045278253313799319200578142208, [2359, 2490, 2754, 2755, 7]⟩,
  ⟨2758, 34192479973452693428339058405792283459538605986787355668917876987716626704135688986527404943998978, 2239744742177804210557442280568444278121645497234649534899989101006327167045278253313799319200578142208, [2339, 2432, 2756, 2757, 2277, 2284, 2332, 2358, 2361, 19]⟩,
  ⟨2759, 2, 76151321234045343158953037539327105456135946905978084186599629432768923620125472143540148595991857070080, [2329, 2389, 2440, 2458, 1136, 1162, 2466, 2569, 2587, 2686, 2391, 2434]⟩,
  ⟨2760, 17532181590838829956298338164239683756658998719503405935725317517004779509207497634588472809575415808, 1238015597149106189759447040, [1342, 1366, 2333, 2731, 15]⟩,
  ⟨2761, 17532181590838829956298338164239683756658998719503405935725317519663235500777329380396086930136104960, 71671831749689734737838152978190216899892655911508785116799651230841339877766388192227365164966326829056, [2389, 2440, 2733, 2744, 2746, 2747, 2749, 2751, 2753, 2755, 2756, 2758, 2329, 2533, 341, 20, 2759, 2359, 2381, 2490, 2707, 2760, 7, 594, 2434, 2671, 2686, 2, 9, 373, 534, 2695, 2725, 261, 1194, 1863, 2333, 2726]⟩,
  ⟨2762, 17566357383413564517616658511538396590492641991861112380044470182729935024819987883388840202966401024, 71671831749689734737838152978190216899892655911508785116799651230841339887907593069611064102854275891200, [2341, 2389, 2734, 950, 1323, 1887, 2434, 2686, 2751, 2469]⟩,
  ⟨2763, 2257311099561217775075058939079982674712138139226510647280033571146521806204980933264266333474573516800, 71671831749689734737838152978190216899892655911508785116799651230841339887907592994053200376939952472064, [2341, 2431, 2440, 2730, 2762, 2482, 2533, 2534, 20, 396, 2359, 2366, 2759, 823, 1125, 2510, 470, 1702, 1723, 2058, 2073, 2402, 2466, 2569, 2587, 2743, 3, 329, 515, 2494, 2725, 2, 373, 1168]⟩,
  ⟨2764, 25031098077198165028066660619174438843000443621367024647816893841666637411491881445581586956288, 71671865925482309472399471298537515612726489554781142823335314235840246465669730987472412272881741856770, [2341, 2389, 2440, 2700, 2746, 819, 823, 2494, 2517, 2725, 2024, 2448, 2516, 2669, 2704, 1872, 2157, 2361, 267, 273, 1843, 2148, 2287, 2366, 2442, 2466, 2493, 2668, 2, 3, 6, 396, 497, 518, 621]⟩,
  ⟨2765, 8343699359066055009355553539724812947666814540455674882605631280555545803830627148527195652098, 1220660918662695869488367361230149430289130629636156354226938379177932294948704565663456615391052873859072, [2339, 2389, 2440, 2448, 2700, 2725, 2746, 1872, 2024, 2025, 331, 5, 2669, 267, 2361, 2686, 540, 2133]⟩,
  ⟨2766, 1119872371088902105278721140284222139060822748617324767449994550481895935590080472690438746635803557888, 1393839110204029063654505609676810274996224, [2130, 2133, 2332, 2358, 2361, 19]⟩,
  ⟨2767, 1146749308011723154523542557669754577477732120479474190949705769458672700605353495642670530931282071781376, 538690089869702176541517925408483235934131032626722521008298988481385185622700331791183779987712, [2359, 2516, 2669, 2699, 2709, 1710, 1832, 2344, 2361, 2366, 2677, 6, 549, 863]⟩,
  ⟨2768, 68368272548187254746659405704505117293181878344493799988070542712872142316588158855031841173274624, 73911611201656872663184434177861386433236163702691922947307151971231258860017093073017180531371846664192, [396, 402, 2339, 2341, 2359, 2431, 2440, 2697, 2699, 2700, 2711, 2742, 2467, 2764, 2765, 2494, 2170, 2432, 2766, 540, 2686, 323, 488, 1403, 1670, 2402, 2434, 3, 275, 1542, 2767, 5, 19, 279]⟩,
  ⟨2769, 26074060497081421904236104811640040461458795438923984008142597751736080636970709839147486412802, 73911610934658493173070673878483673162042149377353857652725555727851057882239627351027407588860291448832, [2440, 2686, 2697, 2700, 323, 488, 1670, 1847, 2402, 2671, 3, 279, 526, 2361, 5, 767, 1704, 2366, 6, 549]⟩,
  ⟨2770, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734144, 71671832016688114227951913277567930171086670236846850411472592720351297855273842682104178235732050051074, [395, 955, 2440, 2602, 2746, 948, 2671, 2361, 2666, 2284, 2366]⟩,
  ⟨2771, 68368272548187254746659405704505117293181878344493799988070542712872142316588158855031841173274624, 73911610934658493173070673878483673162042149377353857652725555727851057882239627351027407588860291448832, [402, 2339, 2341, 2431, 2697, 2700, 2742, 2768, 2770, 2467, 2490, 2769, 540, 2094, 2361, 2469, 2671, 1884]⟩,
  ⟨2772, 0, 71671866193523651382396488474084673076386105498969878793935537387285888192467119083586232086403003449344, [540, 2341, 2700, 2746, 1882, 2095, 2361, 2671, 2716, 1884, 2469]⟩,
  ⟨2773, 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456512, 73911576491867538948395595258758661178014301408743434651699640331805131759087753977213009733168721297408, [2389, 2734, 948, 1321, 2434, 2686]⟩,
  ⟨2774, 26074060497081421904236104811640040461458795438923984008142597751736080636970709839147486412802, 2239745009176183700671202579946157549315659822572717822636938598033169989283791500879604499919627354112, [2686, 2697, 488, 2402, 2434, 3, 526, 767, 1052, 1208, 1321, 1789, 2587, 2671, 279, 591, 5, 6, 549]⟩,
  ⟨2775, 560070819477308942502991531354028069112134926028087176494902999707291012082130847344888008146944, 73911576758865918438509355558136374449208315734081499946281236575185333385902404350120055525661042802688, [395, 2339, 2341, 2389, 2440, 2490, 2697, 2773, 2671, 2361, 2774, 819, 823, 2517, 2666, 2516, 2704, 2312, 2321, 2589, 591]⟩,
  ⟨2776, 17498005798264095394980017816940970922825355447145699491406164853938079985164839131595719536745119744, 71671831749689734737838152978190216899892655911508785116799651230841339877766388192227365164966326829056, [2733, 2746, 2747, 2749, 2761, 402, 2700, 2762, 2763, 2768, 342, 2339, 2490, 2697, 2711, 7, 2771, 2772, 2773, 593, 594, 2671, 9, 2344, 2361, 2775, 2207, 2467]⟩,
  ⟨2777, 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456512, 71671865933826008831465526307893069152451302502447957363699646659909271222000254892249903844734235836416, [402, 2440, 2716, 2746, 2167, 2175, 2182, 2332, 2358, 2361, 2705, 19, 483, 1919, 1920, 2448, 25, 265]⟩,
  ⟨2778, 1042962419883256876169444192465601618458354810712312614014880391215980628426452648915747471360, 71671865925482309472399471298537515612726489554781142823243971777303639941444709088419276696344479137792, [402, 2175, 2332, 2358, 2361, 2440, 2705, 2746, 19, 693, 1420, 2422, 2442, 2, 270]⟩,
  ⟨2779, 279969170152405265724033368106906351731677554631758728201517854072613085632372037802340240370528419842, 2239745009176183700671202579946157556055646489360374778148339116098900527508117575424230456585518841856, [2671, 2686, 2711, 488, 2402, 2434, 3, 526, 1015, 1016, 1200, 2749, 331, 419, 420, 5, 24, 415, 554, 557, 2669, 2709, 9, 777, 1025, 2344, 2587, 549, 829, 6, 591]⟩,
  ⟨2780, 1603033239360565818672435723819629687570486746578201890074296086257880774963906865166137312673792, 73911610934658493173070673878483673162042149377353857652725555727851057882238389410397830901826314043392, [2339, 2341, 2361, 2389, 2440, 2671, 2700, 2711, 2734, 2777, 2778, 2779, 726, 727, 2494, 2517, 2540, 2669, 2685, 2725, 554, 557, 2015, 2516, 2636, 2639, 2674, 2693, 2709, 9, 15, 139, 401, 1647, 2019, 2344, 2442, 2678, 2722, 2, 3, 117, 499, 518, 1004]⟩,
  ⟨2781, 69961919125768871253446316430592556566186239921720833890648218287458251565119808640400535542824960, 73911610667660113682956913579105959890848135052015795351299312738160033385607461241881113856134548029442, [402, 2339, 2341, 2431, 2697, 928, 931, 1381, 1413, 2182, 2494, 2517, 2605, 7, 478, 557, 2516, 2668, 2704, 9, 2344, 2312, 2321, 2589, 591]⟩,
  ⟨2782, 69954618388829688455313130321245297354857031458997935175125938360087765462541456841645574246629376, 73911610934658493173070673878483673162042149377353857652725555727851057882238389410397830901826314043392, [395, 402, 2339, 2341, 2431, 2697, 2734, 2777, 2780, 2781, 2066, 2308, 2686, 446, 488, 2402, 2434, 3, 526, 767, 1097, 1208, 1573, 1787, 2587, 2677, 419, 2344, 24, 422, 428, 1789, 5, 549, 591, 6]⟩,
  ⟨2783, 573374654065310435195116920776535607709405352491863149075599568267901473176635011673628483859314886311936, 2239744742177804210557442280568444278121645497234652528055342354695503648191893029875062152252429959168, [2339, 2697, 1824, 2274, 2321, 2402, 2509, 2686, 2704, 6, 24, 430, 1292]⟩,
  ⟨2784, 1077380179739404353083035850816966471867477427536339019216452139101734851919629730553574138576896, 2239778917970378945118760600915742990955479140507010234499661507361229452744535466317466906658227617792, [2339, 1714, 1759, 2066, 2284, 2298, 2308, 2366, 2442, 446, 2783, 2344, 2519, 2677, 3, 9, 24, 417, 503, 1297, 2434, 2]⟩,
  ⟨2785, 69420621629849460934714374894702909326206355328408771982639177958132210531096296704139833724895232, 73911610934658493173070673878483673162042149377353857652725555727851057882238389410397830901826314043392, [402, 2339, 2341, 2389, 2431, 2440, 2700, 2734, 2777, 2782, 2359, 2699, 2784, 2361, 2671, 2778, 2779, 727, 2494, 2517, 2669, 2725, 557, 1991, 2344, 9]⟩,
  ⟨2786, 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456512, 71671831749689734737838152978190216899892655911508785116799651230841339887906355091793999781126821904384, [2389, 2734, 723, 1200, 2434, 2686]⟩,
  ⟨2787, 66749594872528440074844428317798503581334516323645399060845050244444366430649628874235992604672, 16687398718132110018711107079449625895333629080911349765211262561111091607661254297054391304192, [428, 429, 431, 24]⟩,
  ⟨2788, 69420621629849460934714374894702909326206355328408771982639177958132210531096296704139833724895232, 73911610934658493173070673878483673162042149377353857652725555727851057882238389410397826398226686672896, [395, 2339, 2700, 2785, 574, 576, 6, 2749, 2786, 2787, 2671, 2361, 1243, 1787, 2434, 2686]⟩,
  ⟨2789, 1237940039285380274899124224, 533996758980227520598755426542388028650676130589163192486760401965696136246987125674403126312962, [2492, 2699, 627, 2344, 2504, 2618, 2332]⟩,
  ⟨2790, 268041341909997017175547157463659615943796417112138555603705904887848146888098182526711059447808, 71671831766377133455970262996901323979342281806842414197711000996052602449017446661675169293719444652032, [2389, 2509, 2734, 2749, 2786, 2755, 7, 2699, 2789, 2686, 2434, 1109, 2344, 2397]⟩,
  ⟨2791, 268041341909997017175547157463659615943796417112138555603705904887846908948058897146436160323584, 71671831749689734737838152978190216899892655911508785116799651230841339887906355054015067918169660227584, [2389, 2786, 2755, 7, 2397, 2699, 1137, 2344]⟩,
  ⟨2792, 0, 521481209941628438084722096232800809621494767240147227902588793985278137359450024948327809280, [963, 1837, 2693, 419, 420, 24]⟩,
  ⟨2793, 266998379490113760299377713271194014325338065294581596243380200977777465722580068752870260867072, 73911580764363092000157388486886795613351331423381655273783659906051199358560689173415306732643784098048, [378, 401, 2339, 2344, 2711, 2734, 2792, 2699, 7, 342, 1323, 1325, 2492, 2600, 2605, 1862, 1864, 2332, 2358, 2361, 19]⟩,
  ⟨2794, 268041341909997017175547157463659615943796417112138555603705904887848146888098182526711059447810, 73911610667660113682956913579105959890848135052015792358143959484470856904460923687817757645356425805824, [402, 2339, 2341, 2492, 2686, 2700, 2790, 488, 2402, 2434, 3, 2793, 9, 400, 531, 2393, 2332, 2388, 1816, 1873, 1947, 1993, 2062, 2490, 2519, 2672, 24, 422, 555, 577, 5, 6, 549]⟩,
  ⟨2795, 4538972451331933925089421125610298243530747110007887136137463416622218155223900454179069333864448, 71671865925514902048020823075917810743741039605357966317542626757313818188634379189215485579906347171842, [2341, 2440, 2492, 2504, 2746, 9, 207, 400, 2332, 924, 1364, 2605, 7, 596, 2236, 2447, 2467, 2494, 2670]⟩,
  ⟨2796, 17498273839606005391997193364098434582441299243562811629961768557184511841741895483970632127243878400, 73911610667692706258578265356486255021862685102592615852442614464481035151650593788613971032655360163840, [323, 2339, 2402, 2434, 2440, 2700, 2790, 2794, 2795, 2344, 2793, 3, 2678, 2691, 1260, 1308, 1331, 2368, 2699, 7, 107, 108, 13]⟩,
  ⟨2797, 69971305787547820565331841428324746980752365088078846524891149622648876554149118095942628637933568, 73911614939634185524777078369149372229952364257424837071449499378554072548900375249098857691280599678978, [401, 2339, 2341, 2344, 2490, 2777, 2788, 7, 342, 664, 666, 2517, 2605, 1364, 2332, 2516, 2709, 2722]⟩,
  ⟨2798, 69437309028567593044733086001782358952101688957489683332404389220693321622703957958436888116199424, 73911614939634185524777078369149372229952364257424837071449499378554072548900375249098857691280599678978, [2339, 2341, 2344, 2389, 2431, 2697, 2797, 2359, 2699, 2742, 633, 635, 2467, 2494, 2517, 2725, 1991, 2516, 2669, 2704, 2321, 2361]⟩,
  ⟨2799, 17566358426375984400873534680982589056094260450212929937003830508433845095501153401502614043764981760, 73911610667660113682956913579105959890848135052015792358143959484470856904460923687817757645356425805824, [402, 2339, 2341, 2431, 2492, 2700, 2788, 2790, 2794, 2796, 2798, 9, 400, 2393, 2332, 924, 1364, 2605, 7, 596, 1827, 2236, 2277, 2366, 2442, 2467, 2517, 2, 6, 503, 549, 1545]⟩,
  ⟨2800, 4271974071841820164790043412339104229205409044713305539894083215644440689501320385426199072997376, 1393839110204029063653915313866451569344512, [2504, 2332, 1957, 2021, 2093, 2110, 2130, 2359, 2386, 2490, 2716, 2787, 548, 2232, 2517]⟩,
  ⟨2801, 0, 10141204839605920031619766288384, [723, 1494, 2212, 2329, 2434, 2725, 2, 2695]⟩,
  ⟨2802, 1601990276940682561796266279627164085952028391767489577460281205866664794335480412517221565202432, 2239744876719956375497579306426745106184254278362033999747746583022132225181766458764256745680866902016, [342, 2339, 2755, 2801, 2749, 2490, 1880, 2062, 2066, 2332, 2358, 2361, 2716, 19, 2469, 2600, 1890]⟩,
  ⟨2803, 139984597070270461519470760002061389220257389586925266005791570781901508614783111907696646124388483072, 73911610935701455592953930754653117354507750995812209470282515088176761792307910007129110128059769421824, [402, 540, 2339, 2440, 2490, 2697, 2711, 2746, 2772, 2800, 401, 1880, 2046, 2062, 2066, 2332, 2335, 2358, 2361, 2716, 17, 19, 119, 230, 278, 483, 2147, 2448, 2469, 2485, 15, 25, 472, 1997, 2333]⟩,
  ⟨2804, 139985648376389703842401938801807394546688795605557363420826779091442858613554394566717360551040647168, 73911610668703076102840170455275404083313736670474144175700918844796560814530444284549041375189508554752, [402, 540, 2339, 2341, 2466, 2697, 2700, 2734, 2746, 2802, 7, 2803, 522, 2749, 2801, 2671, 2730, 2800, 401, 2361, 1184, 1286, 1397, 2402, 2442, 2, 499]⟩,
  ⟨2805, 17566357383413564517616658511538396590492641991861112380044470182729935026057927922674220477865525248, 73911610667660113682956913579105959890848135052015792358143959484470856904460923687817757645356425805824, [2339, 2431, 2440, 2492, 2799, 540, 2800, 237, 534, 2344, 2804, 2359, 2699, 2742, 2766, 278, 1985, 2130, 2332, 2467, 17, 220, 221, 5]⟩,
  ⟨2806, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115776, 71671831749689734737838152978190216899892655911508785116799651230841339877765227625801718362393565724672, [2341, 2440, 1324, 2140, 2452, 2562, 20, 635, 2329, 2458]⟩,
  ⟨2807, 2239744742177804210557442280568444278121851185304314685655258472111611539993283787364081690754525691904, 71671832284729456137948930453115087634746286180643267523519803077927445743389602294079501020265030090752, [2341, 2359, 2452, 2554, 2562, 2699, 2734, 20, 459, 635, 1892, 2533, 2759, 2366]⟩
]

private def k5L4Steps_6 : List K5RupStep := [
  ⟨2808, 2239744742177804210557442280568444278121645497234649534899989100963791871181398885420162873546506240000, 71671832284729456137948930453115087634746286180643267523519803077927445753530807095905336232238655733760, [396, 2359, 2440, 2466, 2699, 2734, 2807, 1356, 1360, 1992, 2058, 2135, 2286, 2292, 2293, 2350, 2366, 2402, 2412, 2467, 2469, 2509, 2533, 2756, 2789, 6, 103, 226, 493, 2464, 2, 13, 17, 20, 60, 355, 497, 740]⟩,
  ⟨2809, 139984046386112763159840142535527767382602843577165595931249318810236991948760059086304843329475444736, 4479489484355608421114884561136888556243290994469299069799978201970121634373868466108495581319979335680, [2049, 2053, 2057, 2332, 2358, 2361, 2414]⟩,
  ⟨2810, 2379729322560675953944803021859398587892482679557610870749700277682250487496975291610524039824522870784, 71671870198499343734102892964750372144296320378648539354106469637915984587789657529196808591574892019712, [534, 2341, 2344, 2440, 2452, 2482, 2554, 2562, 2700, 2734, 2746, 20, 459, 483, 666, 1975, 1981, 1987, 1989, 2329, 2458, 2492, 2600, 2809, 115, 171, 2490, 2526, 2749, 2801, 572, 1721, 1728, 1730, 2636, 7, 15, 109, 230, 2671, 13, 17, 61, 117, 1966]⟩,
  ⟨2811, 2379729322560675953944803021859398587892276991487945719994430906534430818683852449627319842341604294656, 71671836039394167717673684663114180510912318318779475879328769621609342321376571607271755497004477710336, [379, 2344, 2440, 2466, 2734, 2749, 2801, 1401, 1402, 2402, 2432, 2526, 2692, 2755, 7, 2299, 2302, 2304, 2636, 2671, 15, 109, 110, 230, 13, 17, 61, 117, 1295, 2128, 2475, 2695, 2725]⟩,
  ⟨2812, 2239744742177804210557442280568444278121645497234649534899989100963791871181398885420162873546506240000, 71671870198499343734102892964750372144296320378648539354106469637915984587789657529196808591574892019712, [237, 402, 534, 2341, 2344, 2440, 2466, 2700, 2808, 2810, 2811, 1401, 1402, 1405, 1406, 2402, 2482, 2490, 1167, 1922, 2442, 2467, 2469, 2, 2422, 2443, 2694, 2726, 61, 117, 1933]⟩,
  ⟨2813, 2239749014151876052377607070611856617225874702643694248205530388843582423783558852644369579718375112704, 71671831750732697157721409854359661092358257529967136934379446554250339805109838247415257108239074983936, [2047, 2048, 2061, 2336, 2337, 2341, 2370, 2431, 20, 71, 308, 1881, 2716, 2469, 1879, 1890, 2392]⟩,
  ⟨2814, 696898287454081973172991196020261297061888, 279968092772225526319680285071055534765205687154331191862498637620473983897520118172609686658950889472, [61, 62, 64, 13]⟩,
  ⟨2815, 2239749548148635032605127669367283159613903353319824837368722875603984379338490297804507085458896846848, 71671831750732697157721409854359661092358257529967136934379446554250339805109838171857388878725124194304, [2482, 2619, 2734, 2813, 2490, 2749, 2801, 522, 572, 7, 395, 2078, 2671, 2814]⟩,
  ⟨2816, 279972364746297368139845075114467873869434892563375905168038531703689628338209619492995112858023886848, 71671832283686493718065673576945643442280684562184915705962843717601741843461286499175205423910181928960, [2389, 2397, 2434, 2492, 2734, 2789, 2801, 9, 2329, 2432, 2, 19, 297, 373, 1808, 2695, 2725]⟩,
  ⟨2817, 2239744742177804210557442280568444278121645497234649534899989100963791871181398885420162873546506240000, 71671865926525271892282728174706959805192091173239494640800929743832768943350205967915708545650718146560, [402, 540, 2440, 2466, 2492, 2700, 2746, 2812, 9, 533, 2393, 2800, 2332, 2815, 596, 2129, 2814, 2816, 2533, 577, 587, 1100, 1112, 1131, 2402, 2422, 2442, 2]⟩,
  ⟨2818, 297538722129710932657461733626006270459927534555237017548083001886419563363029607376383953060990287872, 71671866459479068452626991897292942155114518205457273412407162870267466988835694187597017657825340424192, [396, 2341, 2359, 2431, 2440, 2504, 2700, 2805, 2816, 2332, 2533, 2619, 341, 587, 2275, 2277, 2369, 20, 69, 2759, 13, 834, 1138, 2510, 470, 2186, 2189, 2669, 2743, 5, 96]⟩,
  ⟨2819, 4271974071841820164790043412339104229205409044713305540590981503098521424734272296066185470935040, 71671831749689734737838152978190216899892655911508785116822487193924635246008239465240112165861097209858, [2734, 2814, 939, 956, 1019, 2369, 2392, 2485]⟩,
  ⟨2820, 17570629357485406337781448554950735694721847400905825685585061164233033547482662194970286663336460288, 71671865925482309472399471298537515612726489554781142823243970383507065033280762742436880152084818690048, [2389, 2504, 2700, 2805, 2814, 2817, 2818, 2332, 2369, 2482, 2619, 2819, 2686, 2434, 1309, 1325, 1383, 2392, 2485]⟩,
  ⟨2821, 536213054122479441460615495451377432089900128201471731127452522764452498299302647842068058079232, 5074695088391259326597731945156288504277359752444797801049055489638241932214711279699008805237990359040, [248, 275, 324, 1054, 1258, 1265, 1344, 2402, 2509, 2636, 2639, 15, 164, 571, 591, 5, 6, 7, 526, 549, 780]⟩,
  ⟨2822, 2519713369989751136987900040564370547740481453523463133482639585670371720702055734192453079236979195904, 80631084124741549456558468663242383715049907046626244907976996819105603974858812224605758209547107860736, [361, 1860, 2605, 7, 2671, 2786, 341, 2533]⟩,
  ⟨2823, 2659765767961013369270376823794495740790751583645344142302527209812059023682040773776358657353236611074, 71671836021663806579658317768233629238996885116917829830128027088007850890442739190806206964771351166976, [401, 2329, 2341, 2344, 2389, 2440, 2482, 2686, 2734, 488, 2402, 2434, 3, 996, 1383, 1389, 1467, 2485, 19, 275, 307, 419, 420, 11, 24, 422, 2693, 2822, 20, 324, 1258, 1346, 2821, 17, 230, 591, 2533, 2791]⟩,
  ⟨2824, 2659765767961013369270376823794495740790751583645344142302527209812059023682040773776358657353236611072, 71671870197456381314219636088580927951830718760190187536572346240673576035817146879229172120191116509184, [2341, 2344, 2440, 2482, 2700, 2734, 2823, 666, 1019, 1027, 2485, 2489, 2562, 2659, 19, 307, 11, 591, 2115, 2117, 2569, 3, 275]⟩,
  ⟨2825, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115776, 71672143603796979190710182651359317654501387906369049188104063673140653785365607594514045868135835238402, [2341, 2344, 2440, 2734, 666, 1018, 2485, 2489, 2562, 2659, 591, 2115]⟩,
  ⟨2826, 2554708847589520347550339477442825947198103513741623943302259428612529013134314303803891784328826322944, 71742135626990035572290102722627081538192689328157631986069688332545772281339987624057198289800505851904, [2341, 2344, 2389, 2440, 2705, 2734, 2825, 2686, 488, 2434, 3, 996, 1380, 1467, 2485, 19, 268, 275, 419, 420, 1051, 1408, 2452, 20, 24, 324, 422, 571, 1064, 5, 221]⟩,
  ⟨2827, 2677263773759277464665356841611436711713576939092489841793933374663338647675635781162146762769421041664, 71671870197456381314219636088580927951830718760190187536549510277590280677720214303717980198008992563200, [2389, 2482, 2734, 2824, 2332, 17, 119, 15, 2333, 2826, 11, 244, 1023, 1387, 2434, 2686]⟩,
  ⟨2828, 2519712835992992156760379441808944005352452802847332544319447098909969765147124289032315573496591679490, 6739986666787659948666753771754907668409363479248781697977906364416, [2686, 488, 3, 275, 277, 19]⟩,
  ⟨2829, 17566357383413564517616658511538396590492641991861112380045167081017389108031100913870240739162587136, 71671865925482309472399471298537515612726489554781142823243970383507065033280762742436880152084818690048, [2341, 2440, 2734, 2805, 2814, 2817, 2820, 237, 2344, 2827, 2359, 2699, 2806, 2828, 624, 627, 635, 2533, 2562, 288, 587, 2073, 2569, 3, 19, 275]⟩,
  ⟨2830, 2239744743220766630440699156737888470587247115693001352456948461289495781250842110898991267112405696512, 533996758980227520598755426549128015317463790537829946955456132384052590204799994898641085005826, [2359, 2699, 2789, 635, 2533, 2562, 2139, 2366, 2705, 2275, 2332]⟩,
  ⟨2831, 2239744743220766630440699156737888470587247115693001352456948461289495781250842110898991267112405696512, 71671832283686493718065673576945643442280684562184915705962844414500029297543337043417703858934053339136, [2341, 2359, 2389, 2440, 2699, 2734, 2746, 2806, 2830, 2686, 2828, 267, 1851, 2434, 2452, 20, 1137, 2533, 2759, 2366]⟩,
  ⟨2832, 2397227329401902469223039915845783751280703965393443237042796431711414352746890682491936341323688181762, 71951799842461960264157833263261272434657861598663116308662150565360101325885925716430176039852482494464, [2389, 2440, 2482, 2686, 2734, 267, 488, 2434, 3, 996, 1391, 2332, 2408, 17, 119, 419, 420, 1063, 1262, 1339, 1408, 2452, 2509, 15, 20, 24, 156, 164, 315, 415, 2490, 7, 230, 747, 989, 2467, 5, 333]⟩,
  ⟨2833, 17566357383413564517616658511538396590492641991861112380044470182729935026057927922674220477865525248, 71671870197456381314219636088580927951830718760190187536549510277590280677720214303717980198008992563200, [237, 2341, 2344, 2440, 2700, 2734, 2805, 2817, 2829, 2831, 2482, 2827, 2832, 666, 1034, 2332, 2562, 2705, 17, 119, 2139, 2145, 15, 164, 2333, 2825, 7, 11, 602]⟩,
  ⟨2834, 17566357383413564517616658511538396590492641991861112380044470182729935026057927922674220477865525248, 71671865925482309472399471298537515612726489554781142823243970383507065033280762742436880152084818690048, [2389, 2492, 2734, 2805, 2817, 2829, 2833, 9, 2393, 2619, 2332, 1068, 1411, 2434, 2686]⟩,
  ⟨2835, 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456512, 22836659981582812183857508659529498727389593600, [1068, 1675, 2434, 2686]⟩,
  ⟨2836, 34176835537154444575196516742905299435261730709524001278512991429065585055715727628760959294636034, 2239744742177804210557442280568444278121645497234649534922825760945374683359066693883265435715564994560, [2686, 488, 3, 536, 537, 10]⟩,
  ⟨2837, 38448809608996264739986560155244403664467139754237306818407074644710025745217048014187158363439104, 696940822749947090480926423724384390742016, [2492, 2504, 9, 2332, 2835, 2619, 2339, 2800, 2836, 914, 1385, 2605, 2749, 2756, 2275, 2359, 7, 594]⟩,
  ⟨2838, 38447766646576381483110390711051938062848681402419749859046748940799955064051529900413317564858368, 2135987035920910082395021706169552114602704522356675607303964013384355625530381338853794969026562, [1280, 1364, 1409, 2519, 2605, 2672, 24, 428, 2756, 2277, 2359, 7, 594]⟩,
  ⟨2839, 38448809608996264739986560155244403664467139754237306818407074644710025745217048014187158363439104, 1393839110204038967174229596908650758144000, [2492, 2504, 2800, 9, 2332, 2838, 2686, 488, 3, 536, 537, 10]⟩,
  ⟨2840, 280002268564800260880998605418354247599039330426688898306817790286199301672409437634773445630352162816, 0, [2485, 2489, 10, 19, 302]⟩,
  ⟨2841, 38448809608996264739986560155244403664467139754237306818407074644710025745217048014187158363439104, 42535295875020828249510746322286673920, [2504, 2837, 2839, 2332, 2339, 2619, 2814, 2840, 1061, 1407, 2434, 2686]⟩,
  ⟨2842, 262144, 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456512, [521, 2469]⟩,
  ⟨2843, 34175792574734561318320347298712833833643272357706444319152665725155515612490248800367393395179520, 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456512, [538, 539, 10]⟩,
  ⟨2844, 38447766646576381483110390711051938062848681402419749859046748940799956301991569185793592463982592, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, [2341, 2389, 2492, 2504, 2734, 2746, 9, 400, 2332, 2841, 2842, 2843, 2800, 2339, 2619, 1949, 1951, 2814, 2840]⟩,
  ⟨2845, 2239778917970378945118760600915742990955479140507007241344308253629517026695773435629677860664998100992, 71671832284729456137948930453115087634746286180643267523519803077927445743389602294079501020265030090752, [2359, 2440, 2466, 2699, 2807, 2058, 2286, 2509, 2756]⟩,
  ⟨2846, 34175792574734561318320347298712833833643272357706444319152665725155515612490248800367393390985216, 22835963083295358096932651071361491105661321216, [1928, 1933, 2814, 2840]⟩,
  ⟨2847, 157516227976951593116138480699767451139261842296669001866974636327241771457967556720893316139050860544, 75560169568923537375232, [2846, 2332, 17, 119, 15, 2333, 1924, 1925, 2485, 2489, 10, 239]⟩,
  ⟨2848, 2239778917970378945118760600915742990955479140507007241344308253629517026695773511187541586579321520128, 71671831750732697157721409854359661092358257529967136934356610591167043787834670848919363514524508356608, [2482, 2845]⟩,
  ⟨2849, 34709789333714788838919102725255221862293948488295607511639426127273329820764622301264711923007488, 1393839110204029063653915313866451570655232, [2840, 2361, 1960, 2094, 2112, 2386, 2490, 2787]⟩,
  ⟨2850, 26247542694155123319990625480837998772266683846849138400301734037321391545323956238819663864798380032, 266998379490113760299377713271194014325730384153043263791119937978997125223114112401926466568192, [15, 2333, 969, 1997, 2497, 473, 499, 500, 2, 25, 145, 2402, 2540, 2681]⟩,
  ⟨2851, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734144, 8749003942094467580746885077914684667206651039249766724686979493181263317790701957838966751561252864, [2466, 2636, 2842, 1401, 1402, 2146, 2402, 147, 278, 2334, 2, 1077, 2442]⟩,
  ⟨2852, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734144, 266998379490113760299377713271194014325338065294627269563385901898010298047832049505885269262336, [1953, 2076, 2490, 2787, 576]⟩,
  ⟨2853, 4611686018427387904, 16687398718132110018711107079449625895333629080911349765211262561111091607661254297054391304192, [428, 429, 431, 24]⟩,
  ⟨2854, 157517963466418278855580426654903713900354956994093416647350218298548127011494753491340209795746496512, 71671831750732697157721409854359661092358257530359455792818279532703355534958922494969980476258118533120, [7, 379, 395, 527, 2341, 2440, 2734, 2746, 2842, 2843, 2849, 2850, 2852, 166, 2334, 2432, 2600, 2731, 1898, 1900, 2800, 2853, 2344, 2376, 2851, 646, 1154, 2329, 2434, 2448, 2695, 2]⟩,
  ⟨2855, 157585647555619022693816318905217961582986430193645593081997915179495993599055427538769062406876299264, 71671836022706768999541574644403073431462486735376181647662150485250259432274045038948008224181501034496, [401, 534, 2341, 2344, 2431, 2440, 2466, 2842, 2843, 2847, 2848, 342, 2339, 2711, 2854, 2359, 2699, 2742, 2766, 278, 1324, 2044, 2133, 2140, 2361, 2448, 2467, 2494, 2509, 2756, 323, 635, 1131, 2329, 2422, 2]⟩,
  ⟨2856, 0, 1119872371088902105278721140284222145800809415404984716116748322236803603999443951939220444613777031168, [1320, 270, 271, 272, 2]⟩,
  ⟨2857, 34175792574734561318320347298712833833643272357706444319152665725155515612490248800367393390985216, 22837356922405562135899750331084641191588003840, [1952, 2277, 2366, 2756, 2787]⟩,
  ⟨2858, 102528420686623567211837211340330967102548275424936889916818322879376616280696225229495746072412160, 2239745276174563190784962879323870827249660814698440072729935359521636791019476695678124166692590583808, [2339, 2359, 2699, 2742, 2857, 2332, 2467, 2705, 1322, 2139, 2448, 2494, 323, 635, 2686]⟩,
  ⟨2859, 143343663499379469475676305956380433799785311823017570233599302461682679755530300806607614473040149086208, 266998379490113760299377713271194014325338065294581596243380200977777465722580068752870260867072, [436, 438, 24]⟩,
  ⟨2860, 192512774613201184016875991258520127838542822325442807569938813115906885069532242131435426277840912384, 73911576491867538948395595258758661178014301408743434651699640331805131748955292089135695656429409271808, [17, 2339, 2341, 2711, 2722, 2847, 342, 2709, 7, 2859, 2010, 2013, 2361, 2840, 2850, 119]⟩,
  ⟨2861, 157584580605063482122031997563809069272530747299736232312572301984395992558635762697322444491732287488, 73911580763841610790215760048802073517118530614152479365005180225888347393384762758850057323887208955904, [401, 2339, 2341, 2344, 2431, 2440, 2711, 2847, 2858, 2860, 342, 2332, 7, 1004, 1074, 2011, 2442, 2497, 473, 499, 2, 25, 2402, 2540, 2681, 2682, 146]⟩,
  ⟨2862, 2239744743220766630440699156737888470587247115693001352456948461289495781249604170859705886837506572288, 4479489484355608421114884561136888562983277661256959018466731973682491410769685370012842527530401398784, [1322, 2139, 2458, 2510, 635, 2329]⟩,
  ⟨2863, 157584580605063482122031997563809069272530747299736232312572301984395992558635762697322444491732287488, 71671836021663806579658317768233629238996885116917829830105191124924555522204601813469179830615601840128, [2341, 2344, 2431, 2440, 2847, 2861, 2482, 2534, 2699, 2806, 20, 2359, 2862, 2569, 2705, 3, 275, 277, 329, 2045, 2332, 2509, 2756, 19, 2275, 2814]⟩,
  ⟨2864, 134479872, 521481209941628438084722096232800809229175908801315643288682608996771496773823755252750352384, [275, 277, 517, 518, 5, 19, 2467, 2814, 2235]⟩,
  ⟨2865, 134217728, 260740604970814219042361048116400404614587954389239840081425977517360806369707098391474864128, [273, 274, 276, 19]⟩,
  ⟨2866, 1042962419883256876169444192465601618458351817556959360325703910069443225478828393566033936384, 22835963125830653962049884034409558469800624128, [2864, 2865, 3]⟩,
  ⟨2867, 34176835537154444575196516742905299435261730709524001278512991429065585055715727628760959290703872, 71671832283686493718065673576945643442280684562184915705985679680685037191417091644111864548881254580224, [2359, 2440, 2699, 2746, 2866, 2044, 2509, 2756, 2806, 2277, 2339]⟩,
  ⟨2868, 68353671074308889150393033485810598870523461419048002557025982858131170111431455257521918580883456, 71741823772882791119418073049457980783583957333297367914765275890246458373739607655935166594417009098752, [2431, 2440, 2806, 1985, 2339, 2742, 221, 2467, 5]⟩,
  ⟨2869, 157584580605063482122031997563809069272530747299736232312572301984395992558635762697322444491732549632, 71671832283686493718065673576945643442280684562184915705962843717601741833320159068600672626699130634240, [2359, 2440, 2699, 2867, 2332, 2705, 17, 119, 1976, 2042, 2509, 2756, 15, 156, 1889, 2868, 2865, 3, 518, 5, 570, 571, 11]⟩,
  ⟨2870, 34175792574734561318320347298712833833643272357706444319152665725155515612490248800367393395179520, 521481209941628438084722096232800809229175908778479680162851955034721612739414196782949728256, [536, 537, 10]⟩,
  ⟨2871, 2432222807001671679785479352724239150738326025611604046885252237736867003276081827614566968597659254784, 267519860700055388737462435374166801801354901152026829695297960601221550812208306420479311216640, [17, 230, 650, 1460, 2434, 2686]⟩,
  ⟨2872, 2397226795405143488995519317090357208892675314717312647902439908034307755288891812842990757765290393600, 267519860700055388737462435374166801801354901152026829695297960601221550812208306420479311216640, [2332, 2871]⟩,
  ⟨2873, 157516763016672993226915955624638185992892111431151408587126483413347637082342227359859215445606531072, 6739986666787659948666753771797442964274480784820520317656426872832, [2865, 3, 275, 277, 517, 518, 2870, 5, 19, 2361, 2716, 2814, 1878, 2020, 2022, 2339, 2490, 2509, 2749, 2872, 7, 572]⟩,
  ⟨2874, 2239745276174563190784962879323870820509879835980445274818450958872013495548215232524219196495047430144, 77371254761179276394889216, [2452, 2482, 2562, 20, 666, 2329, 2458]⟩,
  ⟨2875, 535039721400110777474924870734853630269134482406720151847086105865624374670638965899306421190656, 6739986666787659948666753771797442964274480784822898218397255860224, [1265, 2122, 2874, 323, 2339, 2686, 1880, 2021, 2022, 2332, 2358, 2361, 2490, 2749, 19, 655, 2432]⟩,
  ⟨2876, 34710832296134672095795272169447687463912406840113164470999751831021139987160887766266699812438016, 521481209941628438084722102972787476016835857445233451960294919309202397562240357448724512768, [517, 518, 2870, 5, 2716, 2875, 2509, 2490, 1881, 1885, 1891, 2332, 2358, 2361, 2414]⟩,
  ⟨2877, 1146749342170828330539971765971390769111116328227412919575238738846127163199758016525258076922456234262528, 260740604970814219042361048116400404614587954389241233920536181546424460285025468580106338304, [1880, 2167, 2496, 10, 535]⟩,
  ⟨2878, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734144, 2239744742177804210557442280568444278121645497234649534899989100963791871180238316635638813285490360322, [660, 2339, 2755, 7, 931, 2361, 2671]⟩,
  ⟨2879, 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456514, 260740604970814219042361048116400404614587954389239840081425977517360806369707098391474864128, [488, 2686]⟩,
  ⟨2880, 34177878499574327832072686187097765036880189061341558237873317132975654498941206457154800067805184, 0, [2467, 5, 562, 563, 10]⟩,
  ⟨2881, 1146749342704825089520199286570146195653504356878089050164401931332887565155312947970418214428196755996672, 2239744742438544815528256499610805326238045901849237489289228941087753144562716430938272100468075266050, [2339, 2877, 2878, 2494, 2716]⟩,
  ⟨2882, 34709789333714788838919102725255221862293948488295607511639426127111070543935408937873133912719360, 260740604970814219042361054856387071402247903055993611878868941791841591192537727747248619522, [2678, 742, 1927, 2448, 2874, 2881]⟩,
  ⟨2883, 17498005798264095394980017816940970922825355447145699491406164853938079985164839131595719536745119744, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, [2341, 2440, 2734, 2746, 2747, 2776, 2834, 2844, 237, 2344, 2492, 2855, 2863, 2869, 2873, 2876, 3, 516, 2691, 2879, 2880, 2882, 2490, 2509, 2749, 2853, 572, 647, 655, 1260, 2120, 2636, 2874, 7, 15, 126, 395, 1246, 2361, 2671]⟩,
  ⟨2884, 71671831749689734737838152978190216899892655911508797089421064245598045802351299863978576806090819764224, 266998379490113760299377713271194014325338065294581597637176775885941412068567072479411282378754, [2687, 2689, 2702, 1237, 2332]⟩,
  ⟨2885, 71671833351680011678520714774456496527056741863537176884289228691122545744429944587668496805512620277760, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271640670210, [2339, 2490, 2509, 2711, 2853, 572, 7, 2884, 2079, 2118, 2344, 9, 594]⟩,
  ⟨2886, 1218421209164304157972826278467439137808618875083546323576809094203155032144148642158015236589621723791360, 2239744742438544815528256499610805326238045901849237489289228941045217848697521751750584591937959886850, [2339, 2678, 2691, 2711, 2885, 577, 2359, 2441, 968, 1575, 1994, 1999, 2237, 2346, 2352, 2357, 2674, 2693, 22, 2347, 2585, 515, 922, 924, 2549, 2, 372, 977]⟩,
  ⟨2887, 35243786092695016359517858151797609890944624618884770704126186529066625552751821530715141615648768, 0, [2344, 9, 607, 608, 10]⟩
]

private def k5L4Steps_7 : List K5RupStep := [
  ⟨2888, 34175792574734561318320347298712833833643272357706444319152665725155515612490248800367393390985280, 65185151242703554760590262029100101153646988597309960020356494379340201592426774597868716032, [506, 507, 10]⟩,
  ⟨2889, 274877906944, 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746304, [561, 562, 564, 5]⟩,
  ⟨2890, 34359738368, 16687398718132110018711107079449625895333629080911349765211262561111091607661254297054391304192, [547, 548, 550, 5]⟩,
  ⟨2891, 2596148429267413814265248164610048, 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746304, [478, 479, 481, 25]⟩,
  ⟨2892, 0, 51422017416287688817342786957513351709977909615314618894516248, [897, 903, 904, 905, 2593, 2688, 2585, 451, 24, 136, 138, 198, 258, 260, 15, 17, 19, 117, 899, 2814]⟩,
  ⟨2893, 2239753352875542766726211935499697274128607489387255285156467949975273404503430498588094773337520078848, 34709789333714788838919102725255221862293948488295630347602509422479308681312745965007289662308354, [2533, 2632, 2699, 631, 725, 818, 828, 917, 2344, 2432, 2492, 2814, 9, 19, 297]⟩,
  ⟨2894, 4805970830822047685388798838881492257856085175302468732380843617599994383007031533362023401259008, 266998379490113760299377713271194014325338065294581596243380200977777465722580068752870260867072, [593, 594, 9]⟩,
  ⟨2895, 0, 51422017416287688817342786954917203280710495873106964834682880, [1186, 1261, 1288, 2359, 2700, 2707, 2887]⟩,
  ⟨2896, 17917966481370577368099867824634378903181622388695285705810992595876766258320190685609224541620832043008, 266998379490113760299377713271194014325338065294604432206463496335874398298095872361070812233730, [576, 2689, 796, 1206, 1235, 1237, 2339, 2659, 2814, 2840]⟩,
  ⟨2897, 71671832283686493718065673576945643442280735984202331993651661060388696750523362407844018339802679083008, 22835963083295358096932575515803608200551333890, [2423, 2498, 2339, 1237, 2363, 2689, 7]⟩,
  ⟨2898, 533996758980227520598755426542388080072693546876852009829547356872758212155655938555111251378176, 16687398718132110018711107079449625895333629080934185728294557919208024183172446219236515282946, [2749, 2853, 2897, 2734, 785, 914, 2432, 2755, 2814, 7, 19, 291]⟩,
  ⟨2899, 8343699359066055009355553539724812947666814540455674882605631280555545803830627148527195914240, 521481209941628438084722096232800809229175908778479680162851955034721612739414196782949728256, [517, 518, 5]⟩,
  ⟨2900, 2239753352875542766726211935499697274128607489387255285156467949975273404503430498588094773337520078848, 34709789333714788838919102725255221862293948488295630347602509422469167476510920129795316036665346, [2548, 2893]⟩,
  ⟨2901, 8343699359066055009355553539724812947666814540455674882605631280555545803830627289264684007424, 33896278646205848475506936255132104022306169216751664101112068833410664691925304296976286745344, [2494, 2517, 2540, 549, 879, 1838, 2344, 2677]⟩,
  ⟨2902, 71671832283686493718065673576945643442280684562184915705962843717601741833320081697348217290431949438976, 2239744742177804210557442280568444278121645497234649534922825064047087229277093520892069415453731324424, [2339, 2711, 772, 774, 2363, 2497, 7, 473, 2685, 25, 2540]⟩,
  ⟨2903, 2239744808927399083085882355412872595920200500586582146257041467679092390924740662032887653042025922560, 2361183241434822639616, [2498, 2533, 2734, 1442, 2344, 2389, 2395]⟩,
  ⟨2904, 262144, 392330831083080562496442763536628763387190047037099868928, [1353, 1362, 1615, 2466, 2467, 2678, 2899, 3]⟩,
  ⟨2905, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734144, 392330831083080562496442763536628762796898740278021849160, [799, 929, 2605, 2704, 2859, 7]⟩,
  ⟨2906, 1099511627776, 2085924839766513752338888384931203236916703635113918720651407820138886450957656787131798913024, [96, 97, 99, 13]⟩,
  ⟨2907, 211106232532992, 273406340597876490546562778389702670720568588644688190690170879316698623258231244885099753133572352, [1617, 1865, 2467, 2517, 2593, 2516]⟩,
  ⟨2908, 4194304, 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456512, [540, 2843]⟩,
  ⟨2909, 143343663507723168834742360965735987339510124770684384774054977344288311036085846308206786788278795239424, 0, [2516, 5, 423, 425, 24]⟩,
  ⟨2910, 75093294231594495084199981857523316529001330864101073943450681524999912234475644336744760868864, 22835963083295358096932576101487732540833824896, [1299, 1300, 2379, 2704, 2909, 2388, 2468, 6, 388, 390, 22]⟩,
  ⟨2911, 260740604970814219042361048116400404614587954389239840081425977517360806369707098941239328768, 0, [2466, 2587, 3, 571, 2899]⟩,
  ⟨2912, 9386661778949311885524997732190414566125166358012634242931335190624989029309455682830583463936, 33374797436264220037422214158899303213076993307973184420949216878375943080366481720910748321536, [2494, 2517, 2540, 2901, 3, 549, 919, 2678]⟩,
  ⟨2913, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115776, 22835963083297954245361842925006187430288818184, [892, 893, 894, 895, 899, 901, 2337, 2370, 2431, 2498, 2704, 2814, 308, 451, 905, 19, 24, 258]⟩,
  ⟨2914, 75093294231594495084199981857523316529001330864101073943450681524999912234475644336744760868864, 2239744742177804210557442280568444278121645497234649534922825064047087229277093521482365225812440940864, [2339, 2711, 1332, 1333, 1827, 2398, 2431, 2687, 2693, 2909, 22, 1572, 2347]⟩,
  ⟨2915, 260740604970814219042361048116400404614587954389239840081425977517360806369707098391475912704, 266998379490113760299377713271194014325338065294581596243380200977777465722580068752870260867072, [526, 527, 3]⟩,
  ⟨2916, 533996758980227520598755426542388028650676130589163192486760401955554931445160142009340149104640, 22835963083295358096932575511191922182123980866, [2490, 2509, 2853, 2890, 2898, 572, 2895, 7, 2569, 2915, 712, 734, 735, 2336, 2339, 2379, 2689, 2896, 20, 353, 1207]⟩,
  ⟨2917, 2239753886872301746953732534255123816516636140063385874319660436735675360058361943748232279078041812992, 34175792574734561318320347298712833833643272357706467155115749020513612545065759992289575514931202, [2533, 2548, 2659, 725, 917, 2432, 2755, 2814, 7, 19, 291]⟩,
  ⟨2918, 0, 2293498615998415210969886950311442494336289853537965354565756167575398757644340567159856177733805363168320, [2716, 1445, 1464, 2814, 263, 265, 19]⟩,
  ⟨2919, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271875551232, 521481209941628438084722096232800809229175908778479680162851955034721612739414196782949728256, [329, 330, 20]⟩,
  ⟨2920, 279969170152405265724033368106906351731677554631758728201517854072613085632372037802340240233089466368, 66749594872528440074844428317798555003351932611357052366715300519744579792209874026422499026946, [1010, 1021, 1029, 2485, 19, 297, 306, 307, 9, 11, 591, 2344, 808, 824, 2669, 2906, 5]⟩,
  ⟨2921, 260740604970814219042361048116400404614587954389239840081425977517360806369707098391474864128, 8343699359066055009355553539724864369684230828167328188475881555855759089837624623679676615744, [2716, 2918, 1424, 1427, 1446, 1461, 2339, 2370, 2540, 25, 487]⟩,
  ⟨2922, 1067993517960455041197510853084776057301352261178326384973520803911109862890320275011481043468288, 67010335477499254293886789365914955407966520565723456243713431139165007947510529839579397097984, [2678, 2691, 680, 737, 754, 776, 2467, 2906, 5, 557, 567, 568, 9, 11, 591, 1251, 2344]⟩,
  ⟨2923, 0, 266998379490113760299377713271194014325730384153066101147999808082988823795080054434453608464962, [1446, 1753, 2398, 2431, 2685, 2716, 2540, 2494, 1039, 1040, 2689, 2859, 2365, 2704, 1096]⟩,
  ⟨2924, 730750818665451459101842416358141509827966271488, 1146749307995035755805410447651043470398282494584140561868794419693461438044242404035009276555062843277312, [139, 2673]⟩,
  ⟨2925, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734144, 392318858484504904619607105211358072499985681583347598146, [1446, 1753, 2398, 2431, 2716, 2923, 7, 2363, 1038, 1039, 2494, 2517, 2909, 2924, 553, 1647, 2693]⟩,
  ⟨2926, 2097152, 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456512, [532, 533, 534, 9]⟩,
  ⟨2927, 34996011596528190789960035633881941845650710894291398982812329702559247987190014771576210832368861184, 51422017416287688817342786954917203280711086114874127944780032, [1105, 1157, 2466, 2705]⟩,
  ⟨2928, 2274740753774332401347402316202326219967296208128940933882801430666351119167350960152471718502485458944, 51422017416287688817342786954917203280712856984290805619361794, [1218, 1318, 2344, 2366, 2493, 2504, 2509, 2533, 2756, 2548, 2560, 818]⟩,
  ⟨2929, 1067993517960455041197510853084776057301352261178326384973520803911109862890320275011481043468288, 66749594872528440074844428317798555003351932611334216403632005161647647141140822741187989342208, [690, 746, 762, 779, 2467, 2906, 5, 557, 567, 568, 9, 11, 591, 1253, 2344]⟩,
  ⟨2930, 34996545593287171017480634389308484233679361570421988146004816462961203542121459931713716572890595328, 66749594872528440074844428317798555003351932611334216403632005161647647141140822741187922233664, [2366, 2927, 2707, 2929, 2705, 2926, 218, 1135, 1161, 1165, 2593, 17, 198, 2585, 24, 451]⟩,
  ⟨2931, 2292239360318950349498343007619122051076653795586733546182799143123082943160243843343396503478247358464, 51422017416287688817342786954917203280710495805552970424125442, [690, 746, 762, 779, 787, 2467, 2533, 2889, 2906, 5, 98, 100, 157, 556, 557, 567, 568, 2880, 9, 11, 13, 15, 612, 1354, 2333, 2344, 2659, 107, 653, 900, 2353, 7, 17, 230]⟩,
  ⟨2932, 34996011596528190789960035633881941845650710894291398982812329702559247987190014771576210832435970048, 51422017416287688817342786954917203280710495805552970357014848, [2705, 2926, 218, 1135, 1161, 1165, 2593, 17, 198, 2585, 24, 451]⟩,
  ⟨2933, 2292239293569355476969902932774693733278150214252217222537400082278032698715877412698379315260682141696, 65185151242703554760590262029151523171063276286127302807311411582620912088232327568225732928, [2930, 2932, 746, 762, 779, 2467, 2895, 2906, 2931, 5, 567, 568, 2383, 2509, 2926, 6, 11, 549, 832, 854, 856, 2593, 2688, 17, 198, 451, 24]⟩,
  ⟨2934, 2292239293569355476969902932774693733278150214252217222537400082278032698715877412698379315260682141696, 65185151242703554760590262029151523171063276286127302807311411582620912088227823968598362440, [2482, 2933, 2490, 2509, 2890, 2895, 572, 2468, 2705, 2842, 7, 218, 499, 527, 751, 2540, 2847, 2892, 17, 204, 483, 25]⟩,
  ⟨2935, 34996011596528190789960035633881941845650710894291398982812329702559247987190014771576210832368861184, 392318858553011400072918271338209453641478728764713079552, [1101, 1715, 2466, 2702, 2705, 1162, 2440]⟩,
  ⟨2936, 89624785765458291485616091333216081384509974181614789118627775429099284339637994260651693129914218708992, 392318858461668941536311747114425496988793759401223684160, [22, 2347, 2406, 1458, 1762, 1768, 2704, 2716, 2909, 2340, 2585]⟩,
  ⟨2937, 0, 533996758980227520598755426542388028651068461420246273049256844719091560207957031742418915951368, [2359, 2699, 2904, 799, 887, 929, 1836, 2344, 2519, 2704, 24, 439]⟩,
  ⟨2938, 71671832301416854856081040471826194714195912075976896604453988806222003662597549105999491903234364145664, 66749594872528440074844428317798503581726835182198410460917968515782575883696182092225063191360, [2332, 2490, 2702, 1156, 1232, 1762, 1768, 2678, 2704, 3, 2585, 2677, 591, 1799, 2344]⟩,
  ⟨2939, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734144, 392330831083080562496442763536628762796912251076903699272, [1287, 1289, 1557, 1822, 2678, 2709, 2911, 799, 2605, 2859, 7]⟩,
  ⟨2940, 533996758980227520598755426542388028650676130589186028449843697313651864020671329427922645680128, 2239744742177804210557442280568444278121645497234661507521402115720497795766310557171379018270626546504, [2711, 2905, 1217, 1232, 1520, 2678, 2911]⟩,
  ⟨2941, 533996758980227520598755426542388028650676130589186028449843697313651864020671329427922645680128, 2239744742177804210557442280568444278121645497234661507521402115720497795766310557171374514670999176008, [2711, 2939, 2940, 2490, 2493, 2509, 1742, 1809, 1819, 2548, 2707, 2887]⟩,
  ⟨2942, 2239744743220766630440699156737888470587247115693001352456948461289495781249604170859705886837506572288, 51422017416287711653305870250275300213286597311299909696139072, [1100, 1152, 1157, 1418, 1450, 1720, 2569, 2593, 2906, 2911, 2921, 3, 5, 155, 2516, 2919, 654, 2388, 2669, 2814, 1073, 2336, 2341, 2361, 20, 333, 665, 1705, 2357, 2385, 22]⟩,
  ⟨2943, 0, 533996758980227520598755426542388028650676130589163192486760401955554931445161290427245665484800, [2397, 2699, 1137, 2344]⟩,
  ⟨2944, 73911576509597900086410962153639212449929528922535415550167949457342098220125846030709039968583325581312, 534029351555848872376135721673402578701252954083484683429853875560841534121467547318821207412544, [2359, 2434, 2498, 2629, 2699, 2942, 2366, 2493, 2533, 2756, 2900, 2943, 488, 2385, 2921, 3, 22, 2379, 1144, 2677, 2344, 1443, 1839, 2593, 2909]⟩,
  ⟨2945, 260740604970814219042361048116400404614587954389239840081425977517360806369707098391474864128, 51422017416287894341010536613140075673890686842173767328760576, [630, 641, 657, 1100, 1705, 2361, 2587, 2669, 2906, 5, 571]⟩,
  ⟨2946, 8343699359066055009355553539724812947666814540455674882605631280555545803830627148527195652096, 567893037626433369074262362797520081250964895491030139964508584661123925640108489910767639855936, [2359, 2699, 1631, 1831, 2344, 2677, 2906, 5, 549, 850]⟩,
  ⟨2947, 1119876668094072024297050958394295097339490797026813102122559092382005421696169445463420238141564387328, 17952953982915240521455346755688372421950918710685338036495557653868521580126800493714500052928312682560, [2379, 2677, 837, 1144, 2380, 549, 2359, 5, 219, 380, 683, 1048, 1543, 1568, 2368, 2392]⟩,
  ⟨2948, 2239744767208902287755607308635104897296084340235093156267013748780685712846798356872758938853194072064, 17952954516911999501682867354443798964338947361361468625841437845295286390315987741138337724151931906880, [190, 2359, 2699, 2919, 2943, 2946, 374, 2404, 2945, 583, 2756, 2548, 2947, 2344, 1443, 1839, 2593, 2909]⟩,
  ⟨2949, 73911576509597900086410962153639212449929528922535415550167949457342098220125846030709039968583325581312, 34996545625879746638832411769603615248229412147245482467495759556434808828724136239119026053948902208, [207, 2359, 2434, 2498, 2629, 2699, 2944, 577, 2533, 2943, 6, 2385, 22, 374, 2365, 2379, 3, 2919, 2948, 551, 837, 2467, 2677, 1607, 1610, 2344, 2361, 2414, 286, 1126]⟩,
  ⟨2950, 2239744758865202928689552299279551357571271392568278615811338866175054432291252553042131790325998419968, 533996758980227520598755426542388080072693546876874845792630652230855144731167130477293383745792, [2359, 2699, 936, 1100, 1355, 2366, 2467, 2493, 2533, 2593, 2756, 2909, 6, 1443, 1532, 1553, 1570, 2344, 2432, 2548, 2814, 19, 65, 286, 1538, 2392]⟩,
  ⟨2951, 512, 32592575621351777380295131014550050576823494298654980010178247189670100796213387298934358016, [146, 2674]⟩,
  ⟨2952, 71671831750732697157721409854359661092358257529967136934356610591167043787834593477666908178257327161344, 550716750273980982394846828752852256018603999452084850537852093039155906439624598161646700988480, [2434, 2509, 2699, 2749, 2890, 2895, 2943, 2951, 1687, 2344, 2385, 2569, 3, 22, 2379, 2677, 837]⟩,
  ⟨2953, 73911576492910501368278852134928105370479903027201786469256599692130835659014754423047785671528934277120, 534029351555848872376135721673402578701252954083484683429853875560841534121467542815221580040512, [2359, 2434, 2498, 2699, 2951, 2952, 2949, 2705, 2895, 2927, 2928, 488, 986, 1007, 1318, 2344, 2366, 2368, 2467, 2504, 2533, 2728, 2906, 3, 5, 6, 98, 376, 549, 2677, 13, 22, 72, 837]⟩,
  ⟨2954, 2048, 32592575621351777380295131014550050576823494298654980010178247189670100796213387298934358016, [267, 268, 270, 19]⟩,
  ⟨2955, 73911576491867538948395595258758661178014301408743434651699640331805131748945311197568957277963034820608, 534029351555848872376135721673402578701252954083484683429853875560841534121467542815221580038464, [2359, 2434, 2498, 2954, 2953, 2466, 2908, 2950, 936, 1337, 2362, 2388, 2467, 2593, 2909]⟩,
  ⟨2956, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115776, 534029351555848872376135721673402578701252954083484683429853875560841534121467542815221580038464, [2359, 2434, 2954, 2955, 2341, 2388, 2389, 2746, 2943, 2533, 341, 577, 1425, 2366, 2716, 2909, 20, 315, 1100, 1158, 2391, 2569, 2587]⟩,
  ⟨2957, 73964070510305293654463792188378928283248379093543223567730818186684674530995539445205168002175997050880, 534029351555848872376135721673402578701252954083461847466770580202744601545956350893039456092224, [2359, 2366, 2434, 2493, 2498, 2533, 2699, 2705, 2943, 2954, 986, 1007, 1186, 1318, 2344, 2385, 2467, 2504, 2509, 2756, 2906, 5, 6, 22, 374, 549, 2357, 2548, 3, 1541, 2516, 2677, 2704, 839]⟩,
  ⟨2958, 73911576491867538948395595258758661178014301408743434651699640331805131748945311197568957277963034820608, 534029351555848872376135721673402578701252954083461847466770580202744601545956350893039456092480, [2359, 2434, 2498, 2699, 2954, 2956, 2332, 2335, 2702, 2927, 2957, 2366, 2466, 2533, 2908, 938, 1335, 1337, 2467, 2593, 2688, 2909, 17, 119, 198, 1443, 2344, 2504, 15, 24, 421, 1283, 2333]⟩,
  ⟨2959, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115776, 534029351555848872376135721673402578701252954083461847466770580202744601545956350893039456092480, [2359, 2434, 2954, 2958, 2389, 2440, 2943, 2533, 341, 2366, 20, 1108, 1159, 2391, 2569, 2587]⟩,
  ⟨2960, 71671831750732697157721409854359661092358257529967136934356610591167043787834593477666908178257327161344, 600778946428377312450980149991201082282587470407130082490698925805285900552112560003439145255232, [577, 2359, 2366, 2434, 2951, 2959, 323, 2339, 2697, 2711, 2935, 187, 1143, 1446, 1447, 1704, 1707, 2352, 2357, 2361, 2678, 2716, 2906, 3, 5, 22, 376, 659, 2669]⟩,
  ⟨2961, 71671831816439329610366593053034645217691159492843301440445050291771460713939751298698940624766934974464, 392318858484504904619607105211358073090295002740935393536, [1418, 1709, 1716, 2352, 2357, 2693, 22, 2347, 2388, 2585, 2909, 571]⟩,
  ⟨2962, 0, 33668130616856386033844870338030253667876085898222249050180954530393373755068110042970833551360, [488, 925, 2678, 2690, 2693, 2951, 1365]⟩,
  ⟨2963, 71671831758033434096904207987545770439617468859175599657255326113446971158320696056018706933218623356928, 554073785562980215465017227247402282215734549227619550699721958378228948651464426433619689728, [1831, 2352, 2357, 2434, 2792, 22, 381, 382, 5]⟩,
  ⟨2964, 71671831759076396516787464863715214632083070477633951474812285473772675068390139281497535326784522813440, 534029351555848872376135721673402630123270370371173500772640830478044814831963343864592309683520, [2359, 2434, 2699, 2951, 2954, 2959, 2960, 2339, 2711, 2952, 6, 1828, 2961, 2756, 600, 2912, 2962, 3, 2963, 2344, 2677, 836, 549, 5, 2906, 1631, 1634, 2593, 2687, 2909, 22, 388, 1572]⟩,
  ⟨2965, 71671831759076396516787464863715214632083070477633951474812285473772675068390139281497535326784522813440, 534029351555848872376135721673402578701252954083484683429853875560841534121467542815221580039488, [2434, 2699, 2959, 2960, 2964, 309, 2339, 2711, 22, 2347, 2385, 2388, 2909, 2943, 422, 1296, 2709, 2749, 5, 6, 417, 549, 836, 1832, 2344, 2677, 3]⟩,
  ⟨2966, 71671831817482292030249849929204089410156761111301653258002009652097164624009194524177769018332834430976, 32592575621351777380295131014550050969142352783159884629785352401028173886490375916238143744, [1610, 1616, 2352, 2357, 2434, 2693, 2951, 22, 968, 2347, 2388, 2678, 2909, 3, 427, 1296, 24, 419]⟩,
  ⟨2967, 1024, 32592575621351777380295131014550050576823494298654980010178247189670100796213387298934358016, [207, 208, 210, 17]⟩
]

private def k5L4Steps_8 : List K5RupStep := [
  ⟨2968, 71671831750732697157721409854359661092358257529967136934356610591167043787834593477666908178257327161344, 534029351555848872376135721673402578701252954083484683429853875560841534121467542815221580038464, [2359, 2959, 2960, 2967, 2339, 2711, 2965, 555, 1639, 2467, 2966]⟩,
  ⟨2969, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 534029351555848872376135721673402578701252954083484683429853875560841534121467542815221580038464, [2359, 2434, 2959, 2968, 2466, 2908, 936, 1100, 2366, 2467, 2914]⟩,
  ⟨2970, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 534029351555848872376135721673402578701252954083461847466770580202744601545956350893039456092480, [2359, 2699, 2951, 2959, 2969, 323, 2332, 2697, 2702, 2711, 2935, 2937, 495, 1353, 1362, 1615, 1631, 1836, 2344, 2366, 2466, 2467, 2678, 2906, 3, 5, 6, 549, 852, 2677]⟩,
  ⟨2971, 0, 534029351555848872376135721673402578701252954083461847466770580202744601545956350893039456092480, [2359, 2959, 2967, 2970, 2339, 2440, 2447, 2670, 2746, 1827, 1835, 2332, 2358, 2361, 19, 265, 266, 25]⟩,
  ⟨2972, 2239744743220766630440699156737888470587247115693001352456948461289495781249604170859705886837506572288, 66782187448149791852224723448813105053928756105655707346725478766934249818038519357428058825024, [2366, 2434, 2951, 2954, 2967, 2971, 2942, 575, 576, 7]⟩,
  ⟨2973, 2239744751564465989506754166093442010312060063359815892912623343895127061805149974690333035364702224384, 32592575621351777380295131014601472594239782010308285880428522489883387393520183609003090240, [1720, 2434, 2593, 2909, 2951, 2954, 2967, 2971, 2387, 2468, 2490, 2942]⟩,
  ⟨2974, 542340458339293575608110980082112841598342945129618867369366033236110477248990764724636461563904, 4305870350488026013265550348594236333227322895071595536447455547649040841902254954908518967150144, [2344, 2909, 422, 2593, 2693, 2704, 5, 549, 741, 923, 1856, 2636, 2639, 2678, 2915, 7, 15, 164]⟩,
  ⟨2975, 542340458339293575608110980082112841598342945129618867369366033236110477248990764654267717386240, 4305870350488026013265550348594236333227322895071618372410538843007137774553325163478120021395008, [2344, 2974, 1465, 1570, 2432, 2755, 2814, 7, 19, 291]⟩,
  ⟨2976, 2239745368998218560394824858404403949948218190704091886632564656711841822915539458156760040775689961472, 32592575621351777380295131014601472594239782010308285880428522489883387393502169210493599808, [6, 583, 2380, 2434, 2482, 2533, 2756, 2917, 2951, 2967, 488, 2548, 3, 2975, 2677, 1111, 1112, 1144, 1165, 2337, 2379, 2431, 2593, 2909, 22, 388, 1496]⟩,
  ⟨2977, 2239744751564465989506754166093442010312060063359815892912623343895127061805149974690333035364702224384, 32592575621351777380295131014601472594239782010308285880428522489883387393502169210493608256, [2434, 2951, 2971, 2972, 2973, 2976, 2468, 2482, 2509, 1533, 1746, 2593, 2909]⟩,
  ⟨2978, 73911576492910501368278852134928105370479903027201786469256599692130835659014754423047785671528934277120, 32592575621351777380295131014550050576823494321490943093473605286602676897701119839763956032, [2434, 2498, 2629, 2951, 2954, 2967, 2971, 2972, 2977, 2467, 2482, 2533, 936, 970, 986, 2350, 2569, 2587, 2705, 2921, 3, 92, 2490, 2787, 2890, 13, 60, 572, 1769, 1783, 2485, 2814, 2840, 7, 19, 291, 526, 615, 735, 1200, 2379, 2385, 22]⟩,
  ⟨2979, 71671831759076396516787464863715214632083070477633951474812285473772675068390139281497535326784522813440, 32592575621351777380295131014550050969142352851666380083096518527879554437692116063647432960, [1704, 1709, 2352, 2357, 2361, 2434, 2951, 22, 1449, 2385, 2906, 5, 659, 2669]⟩,
  ⟨2980, 71671831775763795234919574882426321711532696372967580555723635238983937629501230889158789623838914117632, 32592575621351777380295131014601472594239782010308285880428522489883387393502169210493600064, [2434, 2629, 2951, 2967, 2971, 2977, 2339, 2490, 2697, 2711, 2925, 2979, 488, 1142, 2366, 2493, 2756, 3, 6, 2548, 2677, 2974, 1572, 1655, 2347, 2363, 7, 22, 526, 734, 2687, 549, 1526, 2906, 5]⟩,
  ⟨2981, 71671831759076396516787464863715214632083070477633951474812285473772675068390139281497535326784522813440, 32592575621351777380295131014601472594239782010308285880428522489883387393502169210493600064, [2434, 2951, 2980, 2362, 2388, 2509, 2909, 1746, 2593]⟩,
  ⟨2982, 71671831759076396516787464863715214632083070477633951474812285473772675068390139281497535326784522813440, 32592575621351777380295131014550050576823494321490943093473605286602676897701119839763956032, [2434, 2967, 2978, 2981, 309, 2339, 2697, 2711, 2979, 22, 1827, 1829, 2366, 2398, 405, 2347, 2388, 2909, 11, 363, 487, 2447, 2670, 2704, 25, 263, 265, 1853, 2361, 19]⟩,
  ⟨2983, 71671831750732697157721409854359661092358257529967136934356610591167043787834593477666908178257327161344, 32592575621351777380295131014550050576823494321490943093473605286602676897701119839763956032, [2971, 2978, 2982, 2339, 2467, 2711, 2716, 1446, 1659, 2490, 2966, 572, 576, 7]⟩,
  ⟨2984, 1076337217319521096206866406624500870249019075718782059856126435191665408694150902160008239120384, 34996078867604273260028548563032355876955101457983631429527033793756805563210709225063314298343825408, [1636, 1646, 1649, 1653, 2485, 2814, 19, 275, 297, 306, 307, 9, 11, 591, 2344, 807, 824, 2669, 2906, 5]⟩,
  ⟨2985, 2239745819557983949961795363604295095088117364712077071239008317415930972915012865010608046845745692672, 66782187448149791852224723448813105053928756105655707346725478766934249817448228050668980543808, [2434, 2951, 2954, 2971, 2482, 2922, 2930, 3, 2919, 2984, 2909, 196, 1161, 1221, 2587, 2677, 2709, 591, 1798, 2344]⟩,
  ⟨2986, 2239745819557983949961795363604295095088117364712077071239008317415930972915012865010608046845745692672, 66782187448149791852224723448813105053928756105655707346725478766934249817448223547069353173312, [2971, 2985, 575, 576, 7]⟩,
  ⟨2987, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734144, 22835963083295358096932651070208639969798422528, [1532, 1570, 2432, 2755, 2814, 7, 19, 291]⟩,
  ⟨2988, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740522782720, 521481209941628438084722096232800809229175908778479680162851955034721612739414196782949728256, [525, 526, 7]⟩,
  ⟨2989, 66749594872528440074844428317798503581334516323645399060845050244444366430645017188251924955136, 4171849679533027504677776769862406473833407270227837441302815640277772901915313574263597826048, [548, 549, 6]⟩,
  ⟨2990, 73911576501254200727344907144283658910204715974868601009712274574736466939570300226878412820056129929216, 32592575621351777380295131014550050576823494321490943093473605286602676307405309481058304320, [2434, 2498, 2629, 2951, 2971, 2977, 2482, 2707, 2986, 2533, 2987, 2909, 422, 2693, 2704, 5, 2989, 736, 923, 2678, 2988, 3]⟩,
  ⟨2991, 215015495257412903572580513943926204239402780682193169890854628575129650913850996560985162312960184418304, 2239744808959991658707234132793167726934750551163405640555696447689270638114410762829101040340960280896, [2339, 2359, 2386, 2434, 2711, 2909, 2954, 1572, 1655, 1792, 2362, 2363, 2490, 2585, 2930, 7, 591, 2689, 2894, 190, 1799, 2344]⟩,
  ⟨2992, 71671831759076396516787464863715214632083070477633951474812285473772675068390139281497535326784522813440, 66782187448149791852224723448813105053928756105655707346725478766934249817448223547069353165120, [2386, 2951, 2971, 2983, 2990, 2991, 415, 2693, 2697, 2704, 2709, 2711, 1259, 1267, 1278, 1551, 1810, 1812, 2350, 2352, 2357, 2361, 2678, 2906, 3, 5, 22, 92, 376, 2587, 2669, 2870, 13, 591, 615, 829, 1012, 2344, 2894, 7, 107]⟩,
  ⟨2993, 89589790221108927402525211821493197667253848540062111985162756525312076802761369411510964688433453203456, 0, [22, 393, 394, 7]⟩,
  ⟨2994, 71671831759076396516787464863715214632083070477633951474812285473772675068390139281497535326784522813440, 66782187448149791852224723448813053631911339817966890003938523849730969106952422497698623521088, [2386, 2434, 2971, 2990, 2992, 309, 2339, 2711, 2993, 22, 1394, 1655, 1785, 1791, 2398, 2853, 2909, 405, 417, 2490, 2709, 3, 11, 591, 1142, 1796, 2344, 2677]⟩,
  ⟨2995, 215015495324162498445108954018770632557201284263527686214500027635974701158295362991039883690819043983360, 32592575621351777380295131014550050969142352783159884629785352401028173296194565282654585152, [2434, 2909, 2951, 2971, 1572, 1655, 2362, 2363, 2490, 2925, 2993, 7, 488, 2687, 2915, 734, 1526, 2906, 2989, 5]⟩,
  ⟨2996, 71671832283686493718065673576945643442280684562184915705962843717601741833320081697348217290431949438976, 392318858484510479805906737867143456429549410442840932416, [1572, 1655, 2362, 2490, 2993, 1767, 2352, 2357]⟩,
  ⟨2997, 535039721400110777474924870734853630269134482406720151847086105865624374670638965899306421190656, 51423586715666778313563259314122177496538102383953319882129984, [749, 923, 2678, 2988, 3]⟩,
  ⟨2998, 71671831759076396516787464863715214632083070477633951474812285473772675068390139281497535326784522813440, 32592575621351777380295131014550050576823494321490943093473605286602676307405309481058304320, [2434, 2951, 2971, 2990, 2994, 2339, 2711, 2995, 2693, 2704, 2996, 422, 5, 2989, 734, 916, 2678, 2988, 3]⟩,
  ⟨2999, 533996758980227520598755426542388028650676130589163192486760401955554931445160142009340149104640, 66749594872528440074844428317798503581334516323645399060845050244444366430645017188217565216768, [575, 576, 7]⟩,
  ⟨3000, 71671833351680011678520714774456496527056741863537176884289228691122545744429944587668492301912992907264, 75093294231594495084199981857523316529001330864123909906533976883096844809986836258926884818496, [2716, 2999, 1446, 2339, 2498, 2921, 2922]⟩,
  ⟨3001, 1668739871813211001871110707944962589533362908091134976521126256111109160766125429705439130419200, 286687326998758938951352611912760867599570675068052556754910258229235609786360814370317175836507765768704, [2529, 1749, 1772, 1778, 1783, 2485, 2814, 19, 258, 297, 306, 307, 1514, 2490, 2509, 9, 11, 612, 1814]⟩,
  ⟨3002, 73911578161650373181489854006038813315442492560564694560391576213257091770123915189173215376968064696320, 8343699359066055009355553539724812947666814540478510845688926638652478379341819070709319631424, [2467, 2482, 2498, 2533, 2716, 2987, 3001, 427, 24, 2593, 2693, 2704, 2997, 550, 1448, 2490]⟩,
  ⟨3003, 71671831750732697157721409854359661092358257529967136934356610591167043787834593477666908178257327161344, 32592575621351777380295131014550050576823494321490943093473605286602676307405309481058304320, [2434, 2951, 2954, 2967, 2971, 2983, 2998, 2707, 2716, 3000, 3002, 2339, 1446, 2490, 2890, 2916, 488, 734, 2988, 3]⟩,
  ⟨3004, 71671832283686493718065673576945643442280684562184915705962843717601741833320081697348217290431949438976, 66749594872528440074844428317798503581334516323668235023928345602541299006156209110399699649088, [2999, 1110, 1111, 1113, 1141, 1142, 1145, 2339, 2370, 2498, 2704, 2814, 308, 451, 1165, 19, 24, 258]⟩,
  ⟨3005, 73911577100957592160217610941714069577925646588420896104963906762016215229500154877204739120448317423616, 22835963083295358096932575511191922182130270464, [2482, 2498, 2533, 2987, 2909, 2709, 877, 1182, 2490, 2890]⟩,
  ⟨3006, 71671832283686493718065673576945643442280684562184915705962843717601741833320081697348217290431949438976, 2239744742210396786178794057948739409136195547811473029221480044057265476466763621688282802752667779136, [2339, 836, 1142, 2490, 2890]⟩,
  ⟨3007, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 32592575621351777380295131014550050576823494321490943093473605286602676307405309481058304320, [2434, 2951, 2971, 3003, 2466, 2842, 2908, 2926, 3004, 3006, 2482, 2498, 2533, 2987, 3005, 427, 2467, 2716, 936, 1060, 2593, 2707, 3001, 24]⟩,
  ⟨3008, 71671831750732697157721409854359661092358257529967136934356610591167043787834593477666908178257327161344, 66782187448149791852224723448813053631911339817944054040855228491634036531441230575516499575104, [2366, 2434, 2951, 2954, 2971, 2999, 3007, 2332, 2702, 2930, 2498, 2697, 2711, 2938, 2939, 495]⟩,
  ⟨3009, 73911576492910501368278852134928105370479903027201786469256599692130835659014754423047785671528934277120, 32592575621351777380295131014550050576823494298654980010178247189670100796213387298934358336, [2498, 2954, 2971, 3007, 3008, 2332, 2335, 2702, 2705, 2895, 2509, 6, 2380, 2931, 488, 746, 762, 779, 2467, 2906, 3, 5, 549, 567, 568, 2988, 11, 722, 749, 753, 2593, 2688, 17, 198, 451, 24]⟩,
  ⟨3010, 71671831750732697157721409854359661092358257529967136934356610591167043787834593477666908178257327161344, 32592575621351777380295131014550050576823494298654980010178247189670100796213387298934358336, [2434, 2951, 2954, 2971, 3007, 3008, 3009, 2332, 2339, 2697, 2702, 2705, 2711, 2941, 495, 2490, 2936, 309, 746, 762, 1217, 1232, 1768, 2379, 2467, 2678, 2704, 2909, 2911, 1083, 2374, 2382]⟩,
  ⟨3011, 34996011596528190789960035633881941845650710894291398982812329702559247987190014771576210832368861184, 51422017428260310230357543660841789430322286302574369759560512, [1124, 1161, 1165, 2593, 2688, 17, 198, 2585, 24, 451]⟩,
  ⟨3012, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 32592575621351777380295131014601472594239781987472322797133164392950811292014436669664002368, [2951, 2954, 2971, 3007, 3010, 2332, 2466, 2702, 2926, 3011, 2490, 2509, 2890, 2895, 218, 820, 854, 856, 2593, 17, 198, 2585, 24, 451]⟩,
  ⟨3013, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 32592575621351777380295131014550050576823494298654980010178247189670100796213387298934358336, [2951, 2971, 3007, 3010, 3012, 2332, 2498, 2702, 2711, 2926, 2941, 495, 1156, 2490]⟩,
  ⟨3014, 2239745277217525610668219755493315012975275766369131941620140948049897736804535616019843392578028306432, 71671831749689734737838152978190216899892655911508785116822487193924635235862082827699271706873551683584, [2389, 2482, 1370, 1383, 1389, 1391, 2485, 2489, 2814, 2840, 19, 296, 297, 306, 2548, 9, 1315, 1323, 2834, 171]⟩,
  ⟨3015, 2239745277217525610668219755493315012975275766369131941620140948049897736804535616019843392578028306432, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427739648, [2341, 2389, 2440, 2482, 3014, 2332, 2335, 2705, 2883, 1359, 1375, 1376, 1416, 2452, 2485, 2489, 2504, 20, 237, 2344, 2862, 17, 119, 239, 1339, 10, 15, 164, 2834, 7, 601]⟩,
  ⟨3016, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734144, 22837356922405562125996229426505788633689129024, [1753, 1791, 1823, 2386, 2490, 2787]⟩,
  ⟨3017, 17498005798264095394980017816940970922825355447145699491406164851279623993595007385788105416184430592, 71671831749689734737838152978190216899892655911508785116799652624637914785929096598170476328813716314176, [2440, 2746, 2883, 748, 764, 782, 1753, 1759, 2332, 2358, 2361, 2467, 2906, 5, 19, 282, 567, 1674, 2834, 2880]⟩,
  ⟨3018, 535039721400110777474924870734853630269134482406720151847086105865624374670638965899306421190656, 71671831749722327313459504755570512030907205962085608611098306210851518124954820352984293171990362062912, [2389, 2434, 2440, 2746, 2954, 3015, 323, 2339, 3016, 2332, 2335, 2705, 3017, 2490, 2509, 2749, 1262, 2344, 2395]⟩,
  ⟨3019, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734144, 22835963125830653962049883444113748111097069632, [813, 1112, 2490, 2890]⟩,
  ⟨3020, 2292239293569355476969902932774693733278150214252217222537400082278032698715877412698379315260682141696, 71671831750732697157721409854359661092358257529967136934356610591167043787834593477666908178257327161344, [2341, 2482, 2842, 2883, 1911, 2504, 2817, 2847, 237]⟩,
  ⟨3021, 0, 32592575621351777380295131014550050576823494298654980010178247189670100796213387298934358336, [2971, 3013, 3018, 2746, 2926, 3019, 2332, 2335, 3020, 2339, 810, 1104, 2490, 2890]⟩,
  ⟨3022, 73911576492910501368278852134928105370479903027201786469256599692130835659014754423047785671528942665728, 22835963083295358096932576101510250538966483776, [1418, 2498, 1146, 1450, 2678, 2906, 3, 2587, 2919, 2945, 571, 2352, 2357, 5, 22, 376, 665, 2391, 20, 334]⟩,
  ⟨3023, 145583408249900973045299803246304431617631770267919034308954966445252102907266007253587664211181660274688, 601267835062697589111684576956419333041239822821587071227768304155034019488544605060275544031234, [2359, 2366, 2677, 2699, 2909, 2919, 641, 2344, 2906, 5, 628, 636, 2672, 24, 341, 419, 668, 20, 333]⟩,
  ⟨3024, 145583408241557273686233748236948878077906957320252219768499291562646471626710461449757037062654462525440, 71182185157032281798564566135777310459782511548262476342229291862239577512543712678477893238786, [628, 636, 2672, 24, 341, 418, 835, 20, 333]⟩,
  ⟨3025, 1569275433846670190958947355801916604025588861116008628224, 22835963083295358101884335668333584019208798210, [886, 1062, 1069, 2485, 2593, 2672, 2814, 19, 24, 258]⟩,
  ⟨3026, 73911576509597900086410962153639212449929528922535415550167949457342098220125846030709039968583325581312, 533996758980227520598755426542388028650676130589186028449843697313651864020671352086658270921024, [2359, 2498, 2699, 2950, 3013, 3022, 1720, 2593, 2686, 2692, 3025, 2364, 2619, 20, 2344, 626, 636, 2376, 2672, 24, 258, 19, 2361, 2814, 1090, 1705, 2357, 2370, 2390, 22, 2385]⟩,
  ⟨3027, 73911576509597900086410962153639212449929528922535415550167949457342098220125846030709039968583325581312, 533996758980227520598755426542388028650676130589186028449843697313651864020671351945920782565696, [2359, 2498, 3026, 1418, 1719, 2540, 2494, 2716, 571, 1424, 2370]⟩,
  ⟨3028, 2239744758865202928689552299279551357571271392568278615811338866175054432291252553042149804724507901952, 533996758980227520598755426542388028650676130589186028449843697313651864020671329427922645680130, [2366, 2493, 2756, 2900]⟩,
  ⟨3029, 73911576509597900086410962153639212449929528922535415550167949457342098220125846030709039968583325581312, 533996758980227520598755426542388028650676130589186028449843697313651864020671333931522273050944, [2359, 2498, 3013, 2686, 3028, 1719, 1722, 2540, 3027, 2695, 2, 457, 25, 263, 265, 19, 2814, 1683, 1751, 2370, 515]⟩,
  ⟨3030, 73911576492910501368278852134928105370479903027201786469256599692130835659014754423047785671528934277120, 533996758980227520598755426542388028650676130589186028449843697313651864020672558910620917858368, [2699, 2943, 2385, 22, 374, 2379, 3, 1144, 2677, 2919, 1107, 2344]⟩,
  ⟨3031, 73911576491900131524016947036138956309028851459320258145998295311815309996134981298365170665261969211392, 16687398718132110018711107079449625895333629080934185728294557919208024183762760043993730384128, [2498, 1713, 1719, 1722, 2540, 2695, 2, 457, 25, 143, 263, 265, 19, 2361, 2814, 1705, 2357, 2476, 22]⟩,
  ⟨3032, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115776, 22835963083295358096932577874681076994904424450, [633, 884, 2344, 2619]⟩,
  ⟨3033, 34175792574734561318320347298712833833643272357706444319152665725155515612490248800437762135162880, 143343663499379469475676305956380433799785363245034986521288119804469634672733581215462256429112290705664, [422, 2709, 2880, 1613]⟩,
  ⟨3034, 73911576492910501368278852134928105370479903027201786469256599692130835659014754423047785671528934277120, 533996758980227520598755426542388028650676130589186028449843697313651864020671333931522273050944, [2359, 2498, 2699, 3013, 3029, 2362, 2509, 2686, 2749, 3030, 3031, 3032, 582, 2366, 2900, 3033, 10, 2909, 565, 1510, 2540, 2695, 2716, 2, 457, 1424, 1445, 2480]⟩,
  ⟨3035, 1218421139745768452963131857505403131490640752114107698803151030284628481832076997512676184733870471512064, 22835963083295358096932575515803608200551333890, [2385, 22, 374, 2379, 2587, 571, 926, 2494]⟩,
  ⟨3036, 73911576509597900086410962153639212449929528922535415550167949457342098220125846030709039968583325581312, 533996758980227520598755426542388028650676130589186028449843697313651864020671329427922645680448, [2359, 2498, 3013, 3034, 577, 2533, 2686, 3028, 6, 1100, 1418, 1719, 1720, 1722, 2540, 2593, 2690, 3035, 2943, 2695, 2, 457, 25, 263, 265, 19, 2814, 915, 917, 2128, 2549]⟩,
  ⟨3037, 73911576492910501368278852134928105370479903027201786469256599692130835659014754423047785671528934277120, 533996758980227520598755426542388028650676130589186028449843697313651864020672554407055650226240, [2699, 2943, 2385, 22, 374, 2379, 3, 837, 2677, 2919, 1107, 2344]⟩,
  ⟨3038, 73911576492910501368278852134928105370479903027201786469256599692130835659014754423047785671528934277120, 533996758980227520598755426542388028650676130589186028449843697313651864020671329427922645680448, [2359, 2498, 2699, 3013, 3034, 3036, 577, 2362, 2509, 2533, 2686, 2890, 3032, 3037, 3031, 582, 2900, 3033, 10, 2909, 427, 565, 1618, 2540, 2695, 2, 24, 445, 457, 501, 1491, 1498, 2480]⟩,
  ⟨3039, 2239744742177804210557442280568444278121645497234649534922825064047087229277093520892069415453731061760, 600746353852755960673599854860186583654028063200497408890392407117202578586300955743328816595202, [2332, 2335, 2359, 2366, 2699, 2927, 2954, 1105, 1421, 1718, 1719, 1720, 2466, 2540, 2593, 2688, 2705, 17, 119, 198, 204, 1897, 2906, 15, 24, 25, 414, 439, 470, 474, 1164, 2333, 2449, 2, 457, 498, 1177, 1216, 2370, 2504, 443, 571, 591, 681, 2344, 2384, 2909, 2911, 3024, 5]⟩,
  ⟨3040, 8343699359066055009355553539724812947666814540455674882605631280555545803830627148527195652096, 51422017416287871505047453317781978741315175650251585271922944, [638, 657, 1705, 2361, 2669, 2906, 5]⟩,
  ⟨3041, 73946572587944023149729362264117522709573683214764223272796160847889707712557402476125633367633259659264, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521767170, [6, 2359, 2498, 2533, 2699, 2705, 2943, 2385, 22, 374, 2365, 2399, 2401, 2445, 2467, 3, 590, 2919, 3040, 11, 2756, 615, 2632, 631, 818, 2344, 2504]⟩,
  ⟨3042, 34996011629120766411311813014177072860200761471114893281467309712737495176860115567789598131303251968, 51422017416287688817342786954917203280711086114874127944777984, [1718, 1719, 2540, 2688, 2695, 2, 17, 204, 457, 25]⟩,
  ⟨3043, 73946572587976615725350714041497817840588233265341046767094815827899885959747072576921846754932194017280, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734400, [6, 2359, 2498, 2533, 2686, 2699, 3041, 3042, 583, 2756, 2548, 2632, 631, 818, 2344, 2504]⟩,
  ⟨3044, 215050491261708694824187675846373976833989220063878998566938725382552282791352083996814643958472551432192, 533996758980227520598755426542388028650676130589163192486760401955559883205320737791353938804994, [2359, 2699, 2943, 2385, 22, 2365, 2401, 2467, 2889, 2909, 831, 2548, 2701]⟩,
  ⟨3045, 73911576492910501368278852134928105370479903027201786469256599692130835659014754423047785671528934277120, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734464, [2359, 2498, 2699, 3013, 3038, 2332, 2686, 2705, 3039, 3043, 2362, 2509, 2533, 2706, 2890, 2895, 2041, 2086, 2344, 2593, 2619, 2670, 3044, 2342, 2695, 2, 272, 457, 501, 25, 263, 19, 2814, 881, 882, 2531, 2659, 2887, 10, 24, 445, 475, 1455]⟩,
  ⟨3046, 71671831750732697157721409854359661092358257529967136934356610591167043787834593477666908178257327161344, 600746353852755960673599854860186532232010646912831427510688747558096230451316346616140210929984, [577, 2359, 2366, 3045, 2339, 2697, 2711, 1446, 1704, 1709, 2352, 2357, 2361, 2716, 22, 2385, 643, 659, 2669, 2906, 5]⟩,
  ⟨3047, 215015495324162498445108954018770632557201284263527686214500027635974701158295362991039883690819043983360, 2239744775552601646821662317990658437020897287901907696745524594469612351499276736214578009562513702978, [2339, 2690, 2711, 2909, 922, 925, 2347, 2494, 2517, 2924, 2989, 22, 1560, 2687]⟩
]

private def k5L4Steps_9 : List K5RupStep := [
  ⟨3048, 71671831824783028969432648062390198757415972440510115980900725174292021402765062486663724121436188573696, 2239744775552601646821662317990658437020948709919323984434341937256567268702557447300674869291948998978, [2339, 2711, 3047, 2593, 2704, 1854, 1859, 2352, 2357, 2540, 22, 388, 924, 2494]⟩,
  ⟨3049, 71671831750732697157721409854359661092358257529967136934356610591167043787834593477666908178257327161344, 567371556416491740636177640701287331863360805038697545323053177353077327946489639071402157965632, [2359, 3013, 3045, 3046, 2339, 2686, 2711, 3048, 2467, 1610, 1619, 2352, 2357, 2593, 22, 388, 922, 924, 1296, 2531, 24, 418, 419, 3]⟩,
  ⟨3050, 71671831824783028969432648062390198757415972440510115980900725174292021402765062486663724262173676929024, 2239744775552601646821662317990658437020897287901907696745524594469612351499276736804873819921219354946, [2494, 2517, 2711, 2924, 2989, 3047, 1561, 2693]⟩,
  ⟨3051, 71671831750732697157721409854359661092358257529967136934356610591167043787834593477666908178257327161344, 567371556416491740636177640701287280441343388751008727980266222435874047235993838022031428321600, [2359, 3013, 3045, 3046, 3049, 309, 2339, 2686, 2711, 22, 388, 922, 924, 1296, 3050, 427, 2467, 1616, 2693, 24, 418, 419, 3]⟩,
  ⟨3052, 71671831750732697157721409854359661092358257529967136934356610591167043787834593477666908178257327161344, 533996758980227520598755426542388028650676130589186028449843697313651864020671329427922645713216, [2699, 3045, 3046, 3051, 6, 2339, 2711, 2749, 2890, 2943, 836, 2385, 22, 374, 2365, 3, 1831, 2344, 2677]⟩,
  ⟨3053, 32592575621351777380295131014550050576823494298654980095248838919904716662057039156876443648, 392318858484504904619607105211358073090295002740935360768, [1684, 1717, 2540, 2695, 2, 515, 2559]⟩,
  ⟨3054, 215015495324162498445108954018770632557201284263527686214500027635974701158295362991039883690819043983360, 2239744775552601646821662317990658437020897287901907696745524594469612351499276736214578009562513670210, [2339, 2690, 2711, 2909, 922, 925, 2347, 2494, 2517, 2924, 2989, 22, 1560, 2687]⟩,
  ⟨3055, 71671831824783028969432648062390198757415972440510115980900725174292021402765062486663724121436188573696, 2239744775552601646821662317990658437020897287901907696745524594469612351499276736804873819921219322178, [2339, 2711, 3054, 2693, 2704, 1854, 1858, 2352, 2357, 2924, 22, 388, 924, 2494]⟩,
  ⟨3056, 32592575621351777380295131014550050576823494298654980095248838919904716662057039156876443648, 392318858484504904619607105211358073090276988617303785728, [1575, 1617, 2540, 2695, 2, 515, 2559]⟩,
  ⟨3057, 71671831750732697157721409854359661092358257529967136934356610591167043787834593477666908178257327161344, 533996758980227520598755426542388028650676130589186028449843697313651864020671329427922645680448, [2359, 3013, 3045, 3052, 2339, 2686, 2711, 1828, 3053, 3056, 2366, 2467, 3055, 6, 2362, 2890, 922, 924, 2494, 2909, 2924, 1561, 2693]⟩,
  ⟨3058, 71671831750732697157721409854359661092358257529967136934356610591167043787834593477666908178257327161344, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734464, [2359, 3013, 3045, 3057, 2332, 2686, 2702, 2711, 1615, 1715, 1855, 1857, 2366, 2467, 2704, 2924, 2494, 934, 2690, 2787, 6]⟩,
  ⟨3059, 1146749308003379455164476502660399023938007307533376651843096764767026016680599866442865492564706047557632, 22835963083295358096932651069055648096447397890, [2494, 2593, 2909, 795, 1020, 1036, 2485, 2672, 2814, 19, 24, 258]⟩,
  ⟨3060, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115776, 51422017416287711653305870250275300213362155175025824019546434, [1100, 1418, 1719, 1720, 2540, 2579, 3059, 570, 571, 11]⟩,
  ⟨3061, 1146749309071372973124931543857909877022783364833159637587576479549587873235907812729160178715071082397696, 66749594872528440074844428317798555003351932611357052366715300519744579792209873885684742258946, [2386, 2494, 3059, 1010, 1021, 1029, 1037, 1269, 2485, 2579, 2814, 19, 297, 307, 9, 11, 591, 1802, 2344]⟩,
  ⟨3062, 1076337217319521096206866406624500870249019075718782059856126435191665408694150902160008239120384, 66749594872528440074844428317798555003351932611357052366715300519744579792209873885684742258946, [2386, 3061, 2924, 1268, 1818, 2579, 2593, 2909, 792, 1009, 1020, 1028, 1036, 2341, 2485, 2814, 19, 297, 307, 2355, 9, 11, 591, 1797, 2344]⟩,
  ⟨3063, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115776, 8343699359066055009355553539724864369684230828167328188475881555855759089837633630878931353920, [2716, 1423, 1424, 1426, 1445, 1462, 2370, 2593, 2814, 308, 451, 19, 24, 258]⟩,
  ⟨3064, 2239745276174563190784962879323870820509674147910780124063181587724193826735092390541014999012128849920, 66749594872528440074844428317798555003351932611357052366715300519744579716652010159770418839874, [2366, 2386, 2482, 2999, 3060, 3063, 2707, 3062]⟩,
  ⟨3065, 8343699359066055009355553539724812947666814540455674882605631280555545803830627148527195652096, 51422017416287711653305870250275300213362155170522224392143106, [1719, 1720, 2540, 2593, 2909, 1020, 1036, 2485, 2494, 2814, 19, 258, 795, 2672, 24]⟩,
  ⟨3066, 1146749309071405565700552895635290172153797914883736461081875134529598051483097482829956392102370016788480, 66749594872528440074844428317798555003351932611357052366715300519744579792209873885684742226178, [2494, 2695, 2, 457, 1010, 1021, 1029, 1037, 2485, 2814, 19, 25, 263, 297, 306, 307, 9, 11, 591, 1803, 2344]⟩,
  ⟨3067, 2239745276174563190784962879323870820509674147910780124063181587724193826735092390541014999012128849920, 66749594872528440074844428317798555003351932611357052366715300519744579716652010159770418807106, [2366, 2386, 2482, 2999, 3021, 3063, 3064, 3065, 2707, 3066, 2924, 1215, 1774, 2579, 2593, 2909, 792, 1009, 1020, 1028, 1036, 2341, 2485, 2814, 19, 297, 307, 2355, 9, 11, 591, 1797, 2344]⟩,
  ⟨3068, 2239745342924158063313402954168299138308177729245296447708580648569244071179458821186032187229694066688, 22835963083295358096932575511191992550868123650, [2533, 788, 902, 915, 2432, 2489, 2638, 2700, 2814, 2840]⟩,
  ⟨3069, 610133015631705272559124852592376946798135813270821225790536787390624286905114610306419926237184, 51422017416287711653305870250275300213361566009618971783856448, [2909, 3021, 422, 2593, 2686, 2704, 5, 2989, 736, 1562, 2540, 2988, 3, 524, 2494, 7, 789, 917, 2671, 2814]⟩,
  ⟨3070, 573374654598264231755461184499121590059327779524080927847205801394336171222120499893314404657507935977472, 51422017416287688817342786954917203280710495801049645607551232, [2529, 2787, 6, 24, 2380, 2709, 1506]⟩,
  ⟨3071, 73911576492910501368278852134928105370479903027201786469256599692130835659014754423047785671528934277120, 22835963083295358096932575511191922182123946304, [2498, 3013, 3058, 2482, 2686, 3067, 3068, 2533, 3069, 427, 2467, 3070, 795, 1205, 1233, 2485, 2489, 2659, 2814, 2840]⟩,
  ⟨3072, 71671832292062785652753080363681492113020047560428553740717173580302621952795532217840901478116021501952, 392318858484504904619607105211358073090295002740935360768, [1100, 1709, 1716, 2352, 2357, 2466, 2686, 2693, 2909, 2993, 1038]⟩,
  ⟨3073, 215015495791409662552808034542681630781790809332869300480017821061975123461136162622011143470558648205312, 66749594872528440074844428317798503581726835182129903965464657349655724503144998366201285443842, [2585, 2909, 451, 1038, 2363, 2993, 7, 24, 436, 1040, 2494, 2517, 2687, 2924, 554, 1652]⟩,
  ⟨3074, 71671831750732697157721409854359661092358257529967136934356610591167043787834593477666908178257327161344, 66749594872528440074844428317798503581334516323668235023928345602541299006156209110399689163072, [2366, 3013, 3058, 3071, 2339, 2686, 2711, 2999, 1446, 1754, 2716, 2925, 3072, 3073, 2692, 2693, 2704, 1767, 1773, 2357, 2924, 2993, 1039, 2494]⟩,
  ⟨3075, 71671831759076396516787464863715214632083070477633951474812285473772675068390139281497535326784522813440, 22835963083295358096932576101487732540829598016, [3013, 3058, 3071, 3074, 2339, 2686, 2711, 3055, 6, 1827, 2362, 2398, 2787, 2897, 922, 924, 2494, 2517, 2540, 2907, 2924, 11, 568, 1627]⟩,
  ⟨3076, 71671831750732697157721409854359661092358257529967136934356610591167043787834593477666908178257327161344, 22835963083295358096932576101487732540829598016, [3013, 3058, 3071, 3074, 3075, 2339, 2467, 2686, 2711, 2716, 1446, 1615, 2490, 2787, 2884, 7, 572]⟩,
  ⟨3077, 215015495324162498445108954018770632557201284263527686214500027635974701158295362991039883690819043983360, 2239744742177804210557442280568444278121645497234649534922825064047087229277093520892069415453731061826, [2339, 2909, 3054, 6, 922, 2362]⟩,
  ⟨3078, 71671832283686493718065673576945643442280684562184915705962843717601741833320081697348217290431949438976, 392318858484510479805906737867143456429549410442840899650, [922, 1038, 2362, 2490, 2993, 1767, 2352, 2357]⟩,
  ⟨3079, 71671832358779787949660168661145625299804001091186246570063917661052423358319993931823861627176710307840, 2239744742177804210557442280568444278121645497234649534922825064047087229277093520892069415453731061826, [2339, 2711, 3077, 2693, 2704, 3078, 422, 5, 2989, 1559, 1561, 2352, 2357, 2924, 2993, 1039, 2494]⟩,
  ⟨3080, 71671831750732697157721409854359661092358257529967136934356610591167043787834593477666908178257327161344, 22835963083295358096932575511191922182123946304, [3013, 3058, 3071, 3074, 3076, 2339, 2686, 2707, 3079, 2716, 1446, 2490, 2885, 2890, 734, 2691, 2988, 3]⟩,
  ⟨3081, 143396157525117961120927301019186810252278600837025821872529195838842149908066631330364151034158604353536, 51422017428260310230357543660841789430398434475621441727365378, [1102, 1157, 1715, 1718, 1897, 2466, 2688, 2711, 2906, 2954, 3042, 5, 17, 221, 649, 652, 2865, 2919, 3]⟩,
  ⟨3082, 143343664033376228455903826555135860342173340473693700822762494948443081711085232251767751978780670820352, 0, [2605, 2859, 7]⟩,
  ⟨3083, 34996011596528190789960035633881941845650710894291398982812329702559247987190014771576210832368861184, 11972621414408553280832750096260004344106316768215042, [1041, 1047, 2358, 2361, 2414]⟩,
  ⟨3084, 2239745818515021530078538487434850902622515746253725253682048957090227062845569639531779794017334591488, 66749594872528440074844428317798555003351944583955629418388711086233796752931319762587314290944, [2494, 2517, 2580, 2924, 1472, 1519, 2579, 557, 568, 9, 11, 591, 1794, 2344]⟩,
  ⟨3085, 71671832300373892436197783595656750521730310457518547780052382699585476233674643283468287765018312704000, 70368744210432, [2374, 2382]⟩,
  ⟨3086, 34996011596528190789960035633881941845650711286613250599833131131472568084206568725597681461219033088, 0, [2358, 2361, 2414]⟩,
  ⟨3087, 145635902801292524311712263898510681072788274984936601996592377426566343734801723720905166033170733203456, 66749594872528440074844428317798555003351944583955629418388711086233796752931315258987754029314, [2366, 2482, 2909, 2999, 3081, 3082, 2707, 3084, 1047, 3086, 798, 802, 1011, 1022, 1033, 1044, 2336, 2341, 2346, 2370, 2619, 2672, 15, 20, 24, 353, 591, 2333, 2344, 1017, 1801, 2353, 17, 198]⟩,
  ⟨3088, 2292239301913054836035957942130247273002963161919031762993074964883663979271423216529006463787877793792, 66749594872528440074844428317798555003351944583955629418388711086233796752931315258987754029314, [2366, 2999, 3087, 2593, 2709, 1212, 1471, 1518, 1708, 1781, 1939, 2579, 2707, 2906, 3086, 5, 557, 568, 9, 11, 591, 1790, 2344]⟩,
  ⟨3089, 73911576492910501368278852134928105370479903027201786469256599692130835659014754423047785671528934277120, 66749594872528440074844428317798503581334516323645399060845050244444366430645017188217565217088, [2498, 3013, 3058, 3080, 2332, 2335, 2686, 2702, 2705, 2999, 3088, 2716, 1435, 1458, 1459, 1462, 2593, 2688, 3086, 17, 198, 1430, 2370, 24, 451]⟩,
  ⟨3090, 71671831750732697157721409854359661092358257529967136934356610591167043787834593477666908178257327161344, 66749594872528440074844428317798503581334516323645399060845050244444366430645017188217565217088, [3013, 3058, 3080, 3089, 2332, 2339, 2686, 2702, 2711, 2999, 1508, 1768, 1771, 2467, 2704, 2924, 3082, 3083, 2494]⟩,
  ⟨3091, 143378659577725592538994706066858744059429466115246377956227513852230289247961856949792752968432789487616, 11972621413014756705924586149989579815862077241688066, [1047, 3086, 798, 802, 2341, 2362, 2690, 6]⟩,
  ⟨3092, 2239744811013323922852396107751760980851352315485869493659306882460249935763413826983551609633337507840, 2, [2880, 2889, 2659]⟩,
  ⟨3093, 145583408850647326898055763919904286477818302499929681221786393955940850465362237704904010827321869074432, 11972621413014756705924586149611790497021399392059650, [2332, 2482, 2909, 3082, 3091, 2494, 2517, 2924, 2989, 460, 1569, 3086, 3092, 798, 1499, 2341, 2362, 2490]⟩,
  ⟨3094, 73911576501254200727344907144283658910204715974868601009712274574736466939570300226878412820056129929216, 320, [2498, 3013, 3058, 3080, 3090, 2332, 2335, 2482, 2686, 2702, 2705, 3093, 2593, 2704, 2706, 2709, 2509, 6, 2380, 1502, 1768, 1939, 2906, 3086, 3092, 801, 1095, 2347, 2357, 22]⟩,
  ⟨3095, 34996553936986530083535643744862023958492309237236528601679699068592484097667263762340865100086247424, 392330831083081956293017671700575411010741180858282016834, [1047, 1250, 2494, 2924, 466, 1771, 2490]⟩,
  ⟨3096, 71671831759076396516787464863715214632083070477633951474812285473772675068390139281497535326784522813440, 320, [3013, 3058, 3080, 3090, 3094, 2332, 2339, 2686, 2702, 2711, 3095, 2605, 3082, 7, 2704, 2710, 6, 574, 1768]⟩,
  ⟨3097, 143378659510975997666466265992014315741630962533911861632582114791385239003517490519147735780215224270848, 51422017416287688817342786954917203280710495805553382673875264, [1440, 1459, 2585, 2688, 17, 198, 451, 24]⟩,
  ⟨3098, 34996011596528190789960035633881941845650710894291398982812329702559247987190014771576210832368861184, 11972621413014756705924586149989582121634717711204354, [801, 1047, 2358, 2361, 2414]⟩,
  ⟨3099, 4586997231980143023221641790604173881593129978336562247475177678773845752176969616140037106220251373109248, 16687398718132110018711107079449625895725959911994430327707705324647720672689603437664957104386, [1250, 1680, 2924, 25, 467]⟩,
  ⟨3100, 73911576491867538948395595258758661178014301408743434651699640331805131748945311197568957277963034820608, 286687327007102638310418666922116421139295642281771623151564903127706274395657780532745649036081118576898, [1190, 1223, 1236, 1248, 2335, 2357, 2370, 2619, 22, 364, 571, 1668, 2344]⟩,
  ⟨3101, 217255239992289970843955158091308539170265214850219356702855902153813515414545054927423945240911789686784, 320, [2498, 3013, 3058, 3080, 3082, 3096, 2332, 2467, 2482, 2686, 2702, 2705, 2716, 3097, 2490, 2509, 2706, 2362, 3098, 465, 2554, 3099, 3086, 798, 2531, 24, 258, 2414, 2814, 3100, 466, 467, 25]⟩,
  ⟨3102, 73911576492910501368278852134928105370479903027201786469256599692130835659014754423047785671528934277120, 320, [2498, 3058, 3080, 3096, 3101, 2332, 2593, 2702, 2704, 2705, 2706, 2716, 1453, 2490, 2509]⟩,
  ⟨3103, 71671831750732697157721409854359661092358257529967136934356610591167043787834593477666908178257327161344, 320, [3013, 3058, 3080, 3096, 3102, 2332, 2339, 2467, 2686, 2702, 2711, 2716, 1458, 1673, 2490, 2704, 3082, 3083, 3099, 465]⟩,
  ⟨3104, 2379728788563916973717282423103972045504248342381090564677908610732976218930837608492771197717091188736, 2362336374045661986818, [628, 2344, 2619, 3025, 2332, 2335, 2504, 17, 119, 867, 2333, 15]⟩,
  ⟨3105, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115776, 533996758980227520598755426542388080072693546876874845792630652230855144731167130547662127923456, [2388, 2468, 2950]⟩,
  ⟨3106, 217255239991279600999693252992519390108814163282337828379597597773497989751665281802741330234644824588288, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740534317312, [2359, 2498, 2699, 940, 1105, 1335, 1336, 1337, 2366, 2467, 2493, 2533, 2540, 2688, 2909, 2494, 3104, 2329, 2, 2695, 3105, 1443, 2332, 2344, 2504, 2701, 1541, 2548]⟩,
  ⟨3107, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734464, [2359, 3013, 3058, 2466, 2908, 3106, 2697, 2711, 937, 1101, 1327, 1332, 1334, 2346, 2352, 2357, 2366, 2467, 2540, 2702, 2909, 15, 22, 117, 2347, 2388, 2695, 3077, 2, 493]⟩,
  ⟨3108, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734464, [2359, 3058, 3107, 2709, 2908, 1326, 1328, 1330, 2355, 2361, 2414]⟩,
  ⟨3109, 2239745276174563190784962879323870820509674147910780124063181587724193826735092390541014999012128849920, 51422017416287711653305870250275300213286006993041921597768002, [3067, 3068]⟩,
  ⟨3110, 217255239999590707783137956224494648517524426179427819425754617676093442785031157505775743995873085882368, 322, [2498, 2909, 3108, 3109, 2332, 2335, 2702, 3093, 2999, 3088, 2932]⟩,
  ⟨3111, 217255239991247008424071901215139094977799613231761004885298942793487811504475611701945116847345890230272, 66749594872528440074844428317798503581334516323668235023928345602541299006156209110399689163072, [2498, 3080, 3108, 2926, 2999, 1110, 1111, 1113, 1141, 1165, 2370, 2814, 308, 451, 19, 24, 258]⟩,
  ⟨3112, 217255239999590707783137956224494648517524426179427819425754617676093442785031157505775743995873085882368, 22835963083295358096932575511191922182123946304, [2498, 2909, 3013, 3080, 3108, 3109, 3111, 493, 2466, 2482, 2533, 2842, 2987, 3082, 2, 2495, 2695, 2924, 687, 1398, 2344, 2619]⟩,
  ⟨3113, 215050491260665732404304418970204532641523618445420646749381766022226578881282640771335815564906651975680, 66749594872528440074844428317798555003351932611334216403632005161647647141140818237588294861120, [2702, 3103, 3108, 2926, 2999, 1124, 1161, 2585, 2688, 17, 198, 451, 24]⟩,
  ⟨3114, 217255239999590707783137956224494648517524426179427819425754617676093442785031157505775743995873085882368, 320, [2498, 2909, 3013, 3103, 3108, 3110, 3112, 493, 2332, 2335, 2466, 2482, 2702, 2842, 3082, 3113, 2, 2495, 2934, 269, 799, 2414, 2814, 3086, 685, 791, 2357, 2619, 22, 2344, 2347, 1400, 1467, 2540, 2695]⟩,
  ⟨3115, 217255239991247008424071901215139094977799613231761004885298942793487811504475611701945116847345890230272, 320, [2498, 3103, 3108, 3114, 2716, 2908, 2926, 639, 1058, 1059, 1060, 2490, 2688, 2890, 572, 832, 2585, 7, 451, 527, 24, 136, 138, 198, 258, 260, 15, 17, 19, 117, 733, 2814]⟩,
  ⟨3116, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734144, 22837356879870266260878921493583962704720166976, [836, 1142, 2490, 2890]⟩,
  ⟨3117, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607116096, [2339, 2711, 3103, 3108, 2926, 3116, 2332, 2702, 852, 1156, 2490, 2890]⟩,
  ⟨3118, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 320, [3103, 3108, 3117, 2498, 2926, 3115, 2704, 841, 1150, 2490, 2890]⟩,
  ⟨3119, 2239744742210396786178794057948739409136195547811473029198644080973970118369831046177090880570541473792, 533996758980227520598755426549128015317463790537852782221598604982061150126308778461576506114304, [2359, 2388, 2699, 3032, 2329, 2686, 2908, 2, 456, 1338, 2554]⟩,
  ⟨3120, 145583408241557273686233748236948878077906957320252219768499291562646471626710461449757037062654462525440, 533996758980227520598755426542388028650676130589186028449843697313651864020671329427922645680448, [2359, 2699, 3021, 3108, 2341, 2440, 2746, 3119, 2909, 555, 943, 2467, 2926, 1620, 2452, 2562, 2686, 20, 635, 885, 2343, 2344]⟩,
  ⟨3121, 34996011596528190789960035633881941845650710894291398982812329702559247987190014771576210832368861184, 2658455991569834109296768933341167618, [633, 858, 2344, 2504]⟩,
  ⟨3122, 2239744742210396786178794057948739409136195547811473029198644080973970118369831046177090880570541473794, 533996758980227520598755426549128015317463790537829946258515309623964217550795280626016961167616, [2329, 2359, 2686, 2908, 2, 1338, 2448, 2466, 2695, 2943, 1108, 2366, 2533]⟩,
  ⟨3123, 145583408241557273686233748236948878077906957320252219768499291562646471626710461449757037062654462525440, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734464, [2359, 2699, 3021, 3108, 3120, 2332, 2335, 2341, 2389, 2440, 2883, 3122, 3121, 2909, 2467, 1620, 2452, 2562, 20, 635, 860, 2343, 2344]⟩,
  ⟨3124, 145583408241557273686233748236948878077906957320252219768499291562646471626710461449757037062654462525440, 22835963083295358096932575511191922182123946304, [3021, 3115, 3123, 2341, 2482, 2734, 2746, 3019, 2926, 2686, 792, 794, 1019, 1034, 2485, 2489, 2516, 2517, 2716, 2814, 2840, 2917, 2999, 1425]⟩,
  ⟨3125, 145583408241557273686233748236948878077906957320252219768499291562646471626710461449757037062654462525440, 320, [3021, 3115, 3123, 3124, 2332, 2335, 2341, 2440, 2482, 2734, 2883, 3020, 2686, 2705, 759, 760, 1000, 1013, 1014, 2485, 2489, 2504, 2516, 2517, 2562, 237, 2467, 2570, 2700, 10, 17, 239]⟩,
  ⟨3126, 143536141571536666459708492939102633150675753731179810962759100137662565147205061490246669264787014156288, 71671831749689734737838152978190216899892655911508785116799651405065911741285643585575993894148736286720, [17, 2341, 2752, 2883, 2909, 3121, 2220, 2492, 2504, 2686, 243, 2834, 2855]⟩,
  ⟨3127, 143343663499379469475676305956380433799785311823017570233599302461682679755530300504376159569382855409664, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734464, [2359, 2699, 3021, 3108, 3125, 2339, 2341, 2389, 2746, 1827, 1835, 2332, 2335, 2338, 2358, 2361, 17, 19, 119, 2432, 15, 2333, 3126, 283, 2467, 2742, 243, 2034, 2220, 2221, 2549]⟩
]

private def k5L4Steps_10 : List K5RupStep := [
  ⟨3128, 143343663499379469475676305956380433799785311823017570233599302461682679755530300504376159569382855409664, 22835963083295358096932575511191922182123946304, [3021, 3118, 3125, 3127, 2339, 2746, 3082, 1074, 1386, 2686, 2842]⟩,
  ⟨3129, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734144, 2239744742177804210557442280568444278121645497234649534899989100966450327171730777128991020770125676546, [758, 2339, 2755, 7, 928, 2361, 2671]⟩,
  ⟨3130, 143343663499379469475676305956380433799785311823017570233599302461682679755530300504376159569382855409666, 320, [2329, 3021, 3118, 3125, 3127, 2, 2339, 2383, 2746, 2926, 810, 1104, 2490, 2890]⟩,
  ⟨3131, 143343663499379469475676305956380433799785311823017570233599302461682679755530300504376159569382855409664, 320, [3118, 3125, 3127, 3128, 3130, 2332, 2335, 2339, 2341, 2389, 2746, 2883, 3082, 3129, 1026, 1388, 2338, 2358, 2361, 2516, 2517, 2549, 2716, 17, 19, 283, 1420, 1963, 2490, 225]⟩,
  ⟨3132, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115776, 6739986666787659948666753771754907668409363479251087540987120058626, [635, 1841, 2562]⟩,
  ⟨3133, 0, 533996758980227520598755426542388028650676130589186028449843697313651864020671329427922645680448, [2359, 2699, 3021, 3108, 3131, 365, 396, 2341, 2389, 2746, 1827, 2339, 3122, 3132, 2344, 2619, 885, 1192, 2562, 2853, 3028, 1723]⟩,
  ⟨3134, 2292238759605189072363734111399562321904671614152910127672862575527808990350616068334455196819094765568, 71671832283686493718065673576945643442280684562184915705962843717601741833320081697348217290431949439232, [2341, 2359, 2389, 2440, 2699, 2883, 3122, 3132, 2344, 2504, 2733, 859, 2533, 2562, 1723, 2366]⟩,
  ⟨3135, 0, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734464, [2359, 2699, 3021, 3108, 3131, 3133, 2332, 2335, 2709, 3134, 2697, 2711, 1350, 1611, 1710, 1832, 2344, 2466, 2467, 2504, 2686, 2733, 2749, 2756, 2764]⟩,
  ⟨3136, 2239745277217525610668219755493315012975275766369131941620140948049897736804535616019843392578028306432, 71671831749689734737838152978190216899892655911508785116822487193924635235862082827699271706873551650818, [2482, 2734, 1008, 1019, 1027, 1034, 2485, 2489, 2814, 2840, 19, 296, 297, 306, 2548, 9, 945, 950, 2834, 171]⟩,
  ⟨3137, 0, 22835963083295358096932575511191922182123946304, [3021, 3118, 3135, 2746, 3019, 2926, 2686, 3136, 2339, 1290, 1753, 1791, 2386, 2490, 2787]⟩,
  ⟨3138, 2292239293601948052591254710154988864292700264829040716836055062288210945905547513494592702559616499712, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427705088, [2341, 2440, 2482, 2734, 2883, 3020, 2686, 760, 1000, 1013, 1014, 2485, 2489, 2504, 2562, 237, 2344, 17, 239, 1401, 2579, 2834, 10]⟩,
  ⟨3139, 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456512, 322, [3021, 3118, 3131, 3135, 3137, 365, 2332, 2335, 2341, 2705, 2709, 2746, 2883, 3138, 2339, 2711, 2722, 2724, 3129, 422, 1104, 1504, 1759, 2344, 2358, 2361, 2467, 2504, 2677, 3, 5, 19, 282, 327, 2029]⟩,
  ⟨3140, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734144, 392342803704493577253148688122778374587391258077794664704, [912, 1219, 2490, 2890]⟩,
  ⟨3141, 0, 320, [3021, 3118, 3131, 3135, 3137, 2332, 2335, 2693, 3138, 2711, 3140, 2466, 2686, 3139]⟩,
  ⟨3142, 217255240000633670203021213100664092709990027797886171243311577036419146695100600731254572389438985338880, 533996758980227520598755426542388028650676130589186029843640272221815887737906199463448046207042, [924, 925, 1091, 1755, 2359, 2362, 2585, 2672, 2690, 2699, 2909, 3058, 6, 24, 487, 618, 628, 1684, 2036, 2162, 2402, 2527, 163, 341, 515, 2, 20, 325, 416, 1155, 1164, 1456, 1466, 2569, 2694, 2906, 2911, 3, 5, 153, 333, 419, 663, 668, 2385, 2669, 2695, 15, 22, 81, 129, 1085, 2361]⟩,
  ⟨3143, 145583408250943935465183060122473875810097371886377386126511925805577806817335450479066492604747557634048, 17918505350849983290196592043704188490501034502637885353602114308790421854737797009350592314621950951490, [72, 1092, 1144, 1756, 2359, 2585, 2687, 3131, 84, 487, 591, 1685, 1771, 2067, 2678, 2924, 3, 25, 515, 3023, 2, 454]⟩,
  ⟨3144, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607148544, 273406470968178975953672299570233468856015273815577415926913121421901292866431400713433375983009792, [457, 515, 1702, 2554]⟩,
  ⟨3145, 2239813094838508675184687574812781027269464452814540259644241746673659635335616560086441834852193927168, 327002732891956173721614093561748291148148271246934962684561601227474015147858506842020724874060851314688, [364, 405, 2359, 2385, 2699, 11, 2390, 3144, 2, 325, 372, 456, 1162, 2527, 2569, 3, 329, 1168]⟩,
  ⟨3146, 218375112371722572308299934240948314849050850546503496010761571586901042630690681203945011136074788896768, 17918505284100388417668151968859760172702530920911050171495047700205634771343028798951633247392564772930, [72, 926, 1092, 1756, 2359, 2365, 2585, 2672, 2690, 2699, 2853, 2909, 3058, 6, 24, 84, 487, 628, 1685, 2037, 2163, 2527, 3143, 341, 515, 2, 20, 248, 325, 1164, 1456, 2414, 2569, 2906, 2911, 3, 5, 333, 419, 668, 2361, 2695, 81, 1085]⟩,
  ⟨3147, 3359617122653368094785475306377664149372882811977140660362617894377022997395230447380771782000514170880, 327002732958705768594142533636592719465946826250286895295918653594189315667603086558672735033831270121536, [364, 577, 2359, 2579, 3135, 2402, 3145, 1752, 2814, 19, 258, 2071, 2184, 2569, 2906, 3, 5, 280, 329, 1902]⟩,
  ⟨3148, 217255240017321068921153323119375199789439653693219800324222926801630409256211692338915826686493376643072, 533996758980227520598755426542388028650676130589186028449843697313651941391923789408526942601282, [2359, 2498, 2699, 2909, 3028, 3142, 617, 625, 628, 636, 2368, 2376, 2533, 2672, 24, 341, 20, 69, 13, 3146, 22, 3147, 2035, 2055, 2814, 19, 258]⟩,
  ⟨3149, 217255240017321068921153323119375199789439653693219800324222926801630409256211692338915826686493376643072, 533996758980227520598755426542388028650676130589186028449843697313651864020671334072259761406018, [2359, 2498, 3028, 3148, 2344, 2619, 3025, 1165, 2071, 2569, 2677, 3]⟩,
  ⟨3150, 217255240017321068921153323119375199789439653693219800324222926801630409256211692338915826686493376643072, 533996758980227520598755426542388028650676130589186028449843697313651864020671333931522273050690, [2359, 2498, 3028, 3058, 3149, 2402, 2494, 2517, 2540, 2670, 2725, 2924, 1696, 1726, 2051, 2065, 2070, 2072, 2169, 2350, 2569, 2587, 2692, 2911, 3, 92, 153, 515, 2919, 2, 13, 15, 81, 1168, 1903, 2669, 372, 2361, 22, 129, 1085]⟩,
  ⟨3151, 217255240017321068921153323119375199789439653693219800324222926801630409256211692338915826686493376643072, 533996758980227520598755426542388028650676130589186028449843697313651864020671329427922645680194, [2909, 3150, 577, 2533, 788, 902, 915, 2432, 2489, 2814, 2840, 2900]⟩,
  ⟨3152, 143343663499379469475676305956380433799785311823017570233599302461682679755530300504376159569382855409664, 51422017416287711653305870250275300213286006997475289919914048, [1423, 1424, 1426, 1445, 1446, 1462, 2339, 2370, 2814, 308, 451, 19, 24, 258]⟩,
  ⟨3153, 217255239992289970843955158091308539170265214850219356702855902153813515414545054927426251083921003380736, 533996758980227520598755426542388028650676130589186028449843697313651864020671329427922645680194, [2359, 2362, 2498, 3028, 3151, 2467, 2716, 3152, 577, 2347, 22, 2379, 2615, 2163, 2585, 571]⟩,
  ⟨3154, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115776, 22835963083295358096932577874681147363648602114, [635, 885, 2344, 2619]⟩,
  ⟨3155, 71671831750732697157721409854359661092358257529967136934356610591167043787834593477666908178257864032256, 8343699359066055009355553539724812947666814540478510845688926638652478379932132895466534731776, [2385, 2467, 22, 374, 2379, 1971, 2163, 2587, 571]⟩,
  ⟨3156, 2239744808927399083085882355412872595920149078569165858545388161808842115624527376025894681489172332544, 533996758980227520598756309965920417842840922237936399909101611055600301830150390231023828860930, [2533, 2107, 2127, 2128, 2432, 2489, 2814, 2840, 2900]⟩,
  ⟨3157, 217255239992289970843955158091308539170265214850219356702855902153813515414545054927423945240911789686784, 533996758980227520598755426542388028650676130589186028449843697313651864020671329427922645680194, [2359, 2498, 2699, 3153, 3154, 3032, 2516, 2517, 2549, 2716, 3152, 577, 2467, 3156, 2385, 3155, 22, 374, 2379, 2493, 2615, 2659, 2756, 2890, 3, 10, 599, 837, 2585, 2630, 2887, 530]⟩,
  ⟨3158, 73911576501254200727344907144283658910204715974868601009712274574736466939570300226878412820056129929216, 533996758980227520598755426542388028650676130589186028449843697313651864020671329427922645680194, [2359, 2498, 2699, 3058, 3157, 2402, 2501, 2593, 2693, 2704, 2709, 1830, 1859, 2540, 2494, 3154, 2362, 3028, 1686, 1725, 2038, 2071, 2164, 2181, 2569, 2587, 2692, 2906, 2911, 5, 487, 515, 2554, 2, 25, 454, 1734, 2422, 2814, 1073, 2336, 2361, 20, 333, 665, 1084, 2357, 2385, 22]⟩,
  ⟨3159, 73911576492910501368278852134928105370479903027201786469256599692130835659014754423047785671528934277120, 533996758980227520598755426542388028650676130589186028449843697313651864020671329427922645680194, [2359, 2498, 2699, 3058, 3157, 3158, 555, 2402, 2467, 2593, 2704, 2709, 2716, 967, 1448, 1577, 1641, 1648, 1972, 1998, 2004, 2350, 2540, 2569, 2587, 3, 92, 487, 515, 571, 577, 2164, 2493, 2677, 2900, 2919, 3028, 2, 10, 13, 25, 101, 454, 610, 1107]⟩,
  ⟨3160, 217255239991247008424071901215139094977799613231761004885298942793487811504475611701947422690355103924224, 533996758980227520598755426542388028650676130589186028449843697313651864020671329427922645680194, [2359, 2362, 2498, 3028, 3108, 3159, 2402, 2465, 2466, 2814, 2926, 1128, 2037, 2055, 2379, 2422, 2, 22, 272, 2347, 19, 258, 577, 1111, 1113, 2370, 24, 451]⟩,
  ⟨3161, 217255239991247008424071901215139094977799613231761004885298942793487811504475611701945116847345890230272, 533996758980227520598755426542388028650676130589186028449843697313651864020671329427922645680194, [2699, 3159, 3160, 2926, 3032, 3154, 2516, 2517, 2531, 2562, 24, 555, 966, 997, 2379, 22, 364]⟩,
  ⟨3162, 73911576491867538948395595258758661178014301408743434651699640331805131748945311197568957277963034820608, 533996758980227520598755426542388028650676130589186028449843697313651864020671329427922645680194, [2359, 3159, 3161, 528, 2466, 2704, 736, 2038, 2890, 3028]⟩,
  ⟨3163, 145618404253153801877023708272582760019752608031146511167482103892349030874697651464528613273486831386624, 273940337356856718067161533816245058749218872408528406563050873158116883189448898815056030369579074, [2359, 2699, 622, 628, 636, 1888, 1897, 2533, 2672, 2906, 24, 228, 341, 571, 577, 5, 17, 20, 198, 221, 1763, 2054, 2069, 2466, 2678, 3, 329, 487, 1901, 2527]⟩,
  ⟨3164, 145635902268338727751368000175924698722865847952718823224986144300131645689316235501223856920996110925824, 533996758980227520598755426542388080072693546876852009829547356872758212155655961213846876586050, [2359, 2705, 2909, 1888, 1897, 1899, 2906, 5, 157, 567, 568, 11, 15, 2333, 3163, 2344, 2504, 2619, 874, 1057, 2342, 2353, 2672, 17, 24, 198, 1161, 2069, 2677, 2678, 3]⟩,
  ⟨3165, 145635902285026126469500110194635805802315473848052452305897494065342908250427327108885111218050502230016, 533996758980227520598755426542388080072693546876852009829547356872758212155655943199448367104066, [2699, 2909, 3164, 2366, 2493, 2533, 2756, 628, 2344, 2504, 2505, 2548]⟩,
  ⟨3166, 145635902285026126469500110194635805802315473848052452305897494065342908250427327108885111218050502230016, 533996758980227520598755426542388080072693546876852009829547356872758212155655943058710878748738, [2359, 2699, 2705, 2909, 3165, 2494, 2670, 2072, 2138, 2344, 2366, 2493, 2504, 2532, 2548, 2756]⟩,
  ⟨3167, 52494017394792286184940053450822912768476066341437098474218494553838871980785022157364316248553291776, 2362336233308173631490, [628, 2344, 2504, 816, 846, 867, 2333, 2342, 2548, 2731, 15]⟩,
  ⟨3168, 145635902268338727751368000175924698722865847952718823224986144300131645689316235501223856920996110925824, 533996758980227520598755426542388080072693546876852009829547356872758212155655938555111251378242, [2699, 2909, 3167, 2533, 2749, 3166, 577]⟩,
  ⟨3169, 143378659510975997666466265992014315741630962533911861632582114791385239003517490519147735780215224270848, 51422017416287688817342786954917203280710495805553107795968064, [1440, 1459, 2585, 2688, 17, 198, 451, 24]⟩,
  ⟨3170, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115776, 2993155353253689176481146537405314572245045193211906, [631, 889, 2344, 2619]⟩,
  ⟨3171, 217255239992289970843955158091308539170265214850219356702855902153813515414545054927423945240911789686784, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734210, [2359, 2498, 2699, 3058, 3162, 2332, 2335, 2402, 2705, 3168, 2467, 2716, 3169, 577, 2004, 2533, 3167, 427, 24, 258, 260, 2529, 19, 2361, 3170, 465, 2527, 2554, 992, 2006, 2449, 2, 364, 22, 2357, 2400, 2559, 515]⟩,
  ⟨3172, 73911576492910501368278852134928105370479903027201786469256599692130835659014754423047785671528934277120, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734210, [2359, 2498, 2699, 3162, 3171, 2332, 2593, 2705, 2706, 2004, 2014, 2071, 2137, 2344, 2366, 2493, 2504, 2509, 2533, 2756, 2906, 3092, 818, 2548]⟩,
  ⟨3173, 143378659510975997666466265992014315741630962533911861632582114791385239003517490519147735780215224270848, 600746353852755960673599854860186583654028075173118821905149113041788728198091452764728219140160, [577, 1124, 1161, 2585, 2688, 17, 198, 451, 24]⟩,
  ⟨3174, 145635902258952065972418688290399700990675433386593656866973510057200310498691246471914401378903015817216, 533996758980227520598755426542388080072693558849473422844304062797344361767446435576510653923394, [2699, 3173, 2533, 3167, 2909, 427, 555, 990, 2688, 17, 24, 198]⟩,
  ⟨3175, 128, 130370302485407109521180524058200202307293977194619920040712988758680403184853549195737432064, [515, 2559]⟩,
  ⟨3176, 73911576491867538948395595258758661178014301408743434651699640331805131748945311197568957277963034820608, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734210, [2359, 2498, 3108, 3162, 3172, 2332, 2335, 2402, 2466, 2702, 2908, 2926, 3174, 2593, 2704, 1302, 1345, 2443, 3175, 2]⟩,
  ⟨3177, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115776, 1108147571125960430930034454494753141629415093865922626216310679748996713668561964473836896256, [2465, 2466, 2814, 1128, 2422]⟩,
  ⟨3178, 145583408241557273686233748236948878077906957320252219768499291562646471626710461449757037062654462525440, 51422017416287711653305870250275300213286006997475152483057728, [1110, 1111, 1113, 1141, 1165, 2370, 2814, 308, 451, 19, 24, 258]⟩,
  ⟨3179, 75093294231594495084199981857523316529001330864101073943450681524999912234475644336744760868864, 65185151242703554760590262029151523171063276286127302807311411582698285703019393543955284032, [1443, 2695, 2924, 851, 2244, 2906, 2989, 5]⟩,
  ⟨3180, 71671836021663806579658317768233629245736871783705489778771944896679463190613887919104322950891504140288, 286687326998758938951352611912760867599570623646035140467221440886448654869157533584263511060947835027464, [364, 2519, 22, 872, 2379]⟩,
  ⟨3181, 217255244263221080265892066005182507316903842437170049598604482687571027148915063263226216893270064103424, 534061944131470224153516016804417128751829777577783338409864053808031204222263756202520523046920, [2359, 2619, 687, 688, 843, 862, 2485, 2814, 19, 269, 439, 474, 2554, 24, 1361, 3180]⟩,
  ⟨3182, 143343663574472763707270801040580415657308628352018901097700376405133361280530212738851803906127616278528, 65185151242703554760590262029151523171063276286127302807311411582698285703019323175211106368, [2909, 3179]⟩,
  ⟨3183, 217255239991247008424071901215139094977799613231761004885298942793487811504475611701945116847345890230272, 533996758980227520598755426542388028650676130589186028449843697313651864020671329427922645680192, [2359, 2498, 2699, 3108, 3176, 2329, 2402, 2686, 2842, 2926, 3178, 2, 577, 2466, 2495, 2533, 3181, 2344, 3182, 555, 964, 2467, 2814, 958, 2422]⟩,
  ⟨3184, 217255239991247008424071901215139094977799613231761004885298942793487811504475611701945116847345890230272, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734208, [2359, 2498, 2699, 3108, 3176, 3183, 2329, 2332, 2402, 2686, 2702, 2908, 2926, 2, 2443, 2466, 3173, 951, 1120, 1347, 2467, 2493, 2533, 2670, 2695, 2909, 3179, 2344, 2504, 2701, 1541, 2548]⟩,
  ⟨3185, 73911576491867538948395595258758661178014301408743434651699640331805131748945311197568957277963034820608, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734208, [2359, 2498, 2699, 3108, 3176, 3184, 2329, 2402, 2501, 2593, 2686, 2693, 2704, 2842, 2908, 2926, 2, 88, 528, 741, 975, 1089, 1150, 1307, 1340, 1345, 2328, 2443, 2449, 2466, 2540, 2695, 2726, 2890, 117, 555, 577, 1136, 2533, 2756, 2989, 5, 422, 615, 1443, 1495, 1539, 1544, 1570, 2344, 2392, 2432]⟩,
  ⟨3186, 1399840473247789410547713310880275406016443001896822317325127431033705110112589620172503975387849555968, 286722323010420652293385275503155339803445425880100495142467544555875230170630411936202436998323893174336, [19, 258, 269, 1157, 1454, 1859, 2540, 2569, 2695, 2906, 3, 5, 280, 419, 661]⟩,
  ⟨3187, 71671831759076396516787464863715214632083070477633951474812285473772675068390139281497535326784522813440, 286687874345502078835803929191833663809329090690222644341314910918820078362779017575730590691308154650626, [1093, 2108, 2223, 2313, 2359, 2379, 2678, 2906, 3, 5, 22, 81, 382, 419, 671, 2695]⟩,
  ⟨3188, 71671831775763795234919574882426321711532696372967580555723635238983937629501230889158789623838914117632, 286687327532820883082822836066276884403987803819882334332647924712933072878198230737253193918306284732480, [2359, 2383, 2699, 3058, 3185, 625, 2376, 2694, 2697, 3187, 2338, 2361, 3186, 17, 19, 183]⟩,
  ⟨3189, 215015495258455865992463770820095648431868382300651521708411587935455354823920439785873694896167378223104, 533996758980227520598755426542388080072693546876874845792630652230855144731167130477293375324224, [2359, 2909, 3058, 3185, 2339, 2402, 2686, 2697, 3077, 577, 922, 1142, 1754, 2362, 2366, 2585, 451, 591, 1684, 3175, 2, 24, 2694, 3188, 2344, 2677, 3, 90, 1149, 2060, 2361, 2422]⟩,
  ⟨3190, 71671900101274884206960789618884814325560323198053500529688289536172790188796375232685685023077839142912, 2239744742438544815528256499610805326238097323866653776978046283832172765900802462836681451667395182594, [529, 2678, 2711, 2886, 2924, 1996]⟩,
  ⟨3191, 279968092772225526319680285071055534765205687154331191862498637620473983897520118172609686658950889472, 41718496795330275046777767698624064738334072702278374413028156402777806392766774320339055837184, [1134, 1140, 2341, 2362, 2376, 19, 286]⟩,
  ⟨3192, 71951799909211555136686273338105700752456365179997632632307548929306864106107036801005706659567943811072, 286687327541164582441888891075632437943712616767941467731565267143278440997704255692090164168549283659776, [2359, 2422, 2467, 2699, 958, 974, 983, 986, 1690, 2350, 2466, 2509, 2569, 2587, 2705, 3, 6, 92, 155, 490, 571, 1437, 2332, 2493, 2756, 2900, 3191, 13, 187, 2695, 81, 2257, 2357, 2448, 22, 364, 1626]⟩,
  ⟨3193, 215015495250112166633397715810740094892143569352984707167955913052849723543364893982043067747640182571008, 533996758980227520598755426542388080072693546876874845792630652230855144731167130477293375324224, [2359, 2699, 3058, 3185, 3189, 555, 2339, 2402, 2467, 2686, 2697, 2711, 2716, 3152, 577, 965, 1575, 1638, 1639, 2398, 2585, 3175, 3190, 2, 3, 451, 2677, 2694, 24, 419, 2344, 2529, 3192, 2361, 1294, 1643, 2274, 2379, 2509, 6, 22, 81, 388, 1140, 2695]⟩,
  ⟨3194, 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456512, 324763261564462666746613252853313790112422107843545989341694676193524951159455646826719596039980001001536, [555, 571, 2339, 2359, 2467, 2697, 3135, 1575, 1640, 2162, 2366, 2402, 3175, 2, 372, 487, 2347, 2527, 2694, 993, 995, 2569, 3, 275, 277, 419, 1296, 2695, 19, 81, 1643, 2361]⟩,
  ⟨3195, 215015495250112166633397715810740094892143569352984707167955913052849723543364893982043067747640182571008, 533996758980227520598755426542388028650676130589186028449843697313651864020671329427922645680192, [2359, 3058, 3185, 3193, 309, 2339, 2402, 2686, 2697, 22, 1828, 1829, 2385, 2585, 451, 487, 24, 2527, 3194, 2909, 3077, 591, 1071, 1909, 1912, 2366, 2906, 5, 98, 100, 398, 399, 1684, 2669, 3175, 2, 9, 13, 2344, 2361, 3187]⟩,
  ⟨3196, 215015495250112166633397715810740094892143569352984707167955913052849723543364893982043067747640182571008, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734208, [2359, 2699, 3058, 3185, 3195, 2332, 2339, 2402, 2686, 2697, 2702, 2705, 2711, 1845, 1848, 1855, 1857, 2585, 2924, 451, 487, 2427, 2467, 2494, 2909, 24, 25, 78, 80, 411, 934, 1072, 2519, 2529, 13, 591, 1174, 2344, 2366, 622, 1698, 3175, 2, 228, 2422, 3187, 17, 182]⟩,
  ⟨3197, 143343663499379469475676305956380433799785311823017570233599302461682679755530300504376159569382855409664, 2239745276174563190784962879323870820509674147910780124086017550807489184832024966052206921194267738176, [2339, 2359, 2697, 2699, 3131, 836, 1075, 1076, 1298, 1970, 2036, 2366, 2402, 2467, 2585, 2890, 2989, 3175, 2, 5, 6, 451, 487, 497, 868, 2906, 24, 2519, 2527, 2344, 1586, 2234, 2361, 2422]⟩,
  ⟨3198, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734208, [2359, 2699, 3108, 3185, 3196, 528, 2339, 2402, 2466, 2711, 2842, 2908, 2926, 3197, 2332, 2426, 2467, 2702, 745, 1082, 1317, 2052, 2366, 2585, 2890, 2989, 3175, 2, 5, 6, 451, 497, 887, 2443, 2906, 24, 1582, 2344, 2519]⟩,
  ⟨3199, 71671831750732697157721409854359661092358257529967136934356610591167043787834593477666908178257327161344, 542340458339293575608110980082112841598342945129618867369366033236110477248990764654267717386304, [555, 2359, 2467, 2699, 2716, 3058, 3185, 3198, 2402, 2693, 2697, 2704, 2709, 2711, 971, 1451, 1580, 1642, 1644, 1647, 1995, 2352, 2357, 2361, 2678, 2924, 3175, 2, 3, 22, 376, 577, 2677, 2695, 2943, 2344, 2749, 6, 1132, 2376, 19, 286]⟩,
  ⟨3200, 71671831750732697157721409854359661092358257529967136934356610591167043787834593477666908178257327161344, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734208, [2359, 3058, 3185, 3198, 3199, 2339, 2402, 2686, 2693, 2697, 2704, 2709, 2711, 1834, 1853, 1854, 1855, 1858, 2346, 2352, 2357, 2361, 2702, 2924, 15, 22, 117, 187, 1827, 2385, 2398, 2494, 405, 924, 2347, 2366, 11, 487, 1684, 2177, 2906, 3175, 2, 5, 25, 454, 659, 2669]⟩,
  ⟨3201, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734208, [2359, 3108, 3185, 3198, 3200, 528, 2339, 2402, 2466, 2693, 2697, 2704, 2711, 2842, 2908, 738, 1086, 1087, 1088, 1301, 1973, 2039, 2346, 2352, 2357, 2366, 2467, 2702, 2890, 2924, 2989, 3175, 2, 5, 6, 15, 22, 117, 388, 422, 1572, 2695]⟩,
  ⟨3202, 279968092804818101941032062451350665779755737731154686161153617630652231087190218968823073957885247488, 6740192354857325099422023142902727337222408948208643128392404697088, [1605, 1626, 2422, 3175, 2]⟩,
  ⟨3203, 0, 533996758980227520598755426542388028650676130589186028449843697313651864020671329427922645680194, [2359, 2699, 3135, 3201, 2341, 2389, 2402, 2440, 2746, 1825, 1827, 2339, 2814, 3154, 2562, 3202, 2467, 2494, 2517, 2669, 2725, 3156, 1904, 2366]⟩,
  ⟨3204, 205688069665150755269371147819668813122841983204197482918576128, 286687327541099397290646187520871847681683465244378085596817472292731392747171078257747695479051855593538, [3201, 3203, 396, 2332, 2335, 2883, 761, 1198, 2485, 2562, 2697, 1246, 2358, 2361, 19]⟩,
  ⟨3205, 34996011596528190789960035633881941845650710894291398982812329702559247987190014771576210832368861184, 42535295865117307932926329666037350464, [1431, 1436, 2358, 2361, 2414]⟩,
  ⟨3206, 205688069665150755269371147819668813122841983204197482918576128, 286687327541099397290646187520871847681683465244378085596817472292731392747171078257743083793033428205634, [2716, 3201, 3203, 3204, 2332, 2529, 2746, 3205, 577]⟩,
  ⟨3207, 0, 2239744742177804210557442280568444278121645497234649534899994676192626799701063637833663291924538195968, [2339, 2697, 2742, 1973, 2579]⟩
]

private def k5L4Steps_11 : List K5RupStep := [
  ⟨3208, 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456512, 542340458339293575608110980082112841598342945129618867369366033236110477248990764654267717386304, [2359, 2467, 2699, 2716, 3135, 3201, 2341, 2402, 2440, 2686, 2746, 3203, 2332, 2335, 2705, 2883, 3121, 3205, 427, 577, 991, 2006, 2452, 3206, 24, 2593, 2704, 3207, 20, 2004, 2458, 2554, 2903, 457]⟩,
  ⟨3209, 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456512, 2239745276174563190784962879323870820509674147910780124063181587724193826735092390541014999012128849984, [2339, 2359, 2699, 3135, 3201, 2402, 2440, 2686, 2734, 2746, 3203, 1835, 2332, 2335, 2358, 2361, 2705, 2883, 19, 2432, 2856, 999, 2344, 2504]⟩,
  ⟨3210, 52494017394792286184940053450822912768476066341437098474218494553838871980785022157364316248553291776, 71671831749689734737838152978190216899892655911508785116799651230841339877765150254550415947630857158658, [2733, 2734, 627, 2344, 2504]⟩,
  ⟨3211, 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456512, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734208, [2359, 2699, 3135, 3201, 3208, 3209, 2341, 2389, 2402, 2440, 2686, 3203, 2332, 2335, 2705, 2883, 3121, 3210, 2533, 2909, 341, 422, 2366, 5, 20, 333, 665, 1162, 2073, 2458, 2554, 457]⟩,
  ⟨3212, 0, 42535295865117307932921825997692600384, [943, 949, 957, 2332, 2358, 2361, 2414]⟩,
  ⟨3213, 0, 533996758980227520598755426542388028650676130589186028449843697313651864020671329427922645680192, [2359, 3135, 3201, 3203, 3211, 493, 528, 2402, 2440, 2466, 2746, 2842, 2926, 2, 713, 1074, 1112, 2339, 2449, 2890, 577, 1136, 2533, 2729, 2756, 2817]⟩,
  ⟨3214, 0, 533996758980227520598755426542388028650676130589163193880556976863718877791142529546263115857984, [2359, 2699, 3201, 3211, 3213, 379, 528, 2332, 2335, 2341, 2746, 2842, 2883, 2908, 2926, 3212, 555, 709, 1078, 1104, 2338, 2766, 2890, 17, 577, 2432, 2989, 5, 6, 226, 281, 1883, 1910, 2344, 2504]⟩,
  ⟨3215, 2239744742177804210557442280568444278121645497234649534899989100963791871181398885420162873546506240000, 71671832284729456137948930453115087634746286180643267523519803077927445743389524922827045683997848895488, [2492, 2817, 2845, 2887]⟩,
  ⟨3216, 0, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734208, [3201, 3211, 3213, 3214, 2332, 2335, 2339, 2746, 2926, 3215, 2733, 2533, 577, 1117, 1127, 2358, 2361, 2414]⟩,
  ⟨3217, 71671831816439329610366593053034645217691159492843301440445050291686390122209516682833096972908992921600, 2239744742177804210557442280568444278121645497234649534922825064047087229277093520892069415453731061826, [2339, 3216, 3079, 3116, 2716, 2926, 1446, 2490, 2787, 2890, 734, 1237, 1280, 2988, 2993, 3, 397, 2691, 2885]⟩,
  ⟨3218, 71671831749689734737838152978190216899892655911508785116822487193924635235862082827699271706873551650816, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945971173303630312767554, [2332, 2339, 2702, 2711, 3216, 1845, 1855, 2704, 3082, 3095, 2467, 2585, 2427]⟩,
  ⟨3219, 71671831749689734737838152978190216899892655911508785116822487193924635235862082827699276210473179021312, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115842, [2332, 2702, 2711, 3216, 3218, 2490, 2707, 2885, 2890, 745, 852, 2691, 2926, 2988, 3]⟩,
  ⟨3220, 71671831749689734737838152978190216899892655911508785116822487193924635235862082827699271706873551650816, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115842, [2332, 2339, 2702, 2711, 3216, 3219, 1458, 1768, 2704, 2716, 3082, 3095]⟩,
  ⟨3221, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115842, [2339, 2711, 3216, 3220, 3082, 3217, 1040, 2999, 1446, 2716, 2909, 1038, 2363, 2494, 2517, 2924, 2993, 7, 554, 1645, 2687]⟩,
  ⟨3222, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115842, [2339, 2711, 3216, 3220, 3221, 2693, 2704, 3217, 2999, 1446, 1767, 1773, 2352, 2357, 2716, 2924, 2993, 1039, 2494]⟩,
  ⟨3223, 2239744808927399083085882355412872595920149078569165858545388161808842115624527376025894681489172332544, 22835963083295358096932651073667334114874753026, [795, 1205, 1233, 2485, 2489, 2659, 2814, 2840]⟩,
  ⟨3224, 71671831816439329610366593053034645217691159492843301440445050291686390122209516682833096972908992921600, 8343699359066055009355553539724812947666814540478510845688926638652478379341819070709319598146, [2716, 3216, 3222, 2482, 3068, 3223, 427, 2529, 2787, 6, 24, 2380, 2704, 1448]⟩,
  ⟨3225, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 8343699359066055009355553539724812947666814540478510845688926638652478379341819070709319598146, [2716, 3216, 3222, 3224, 2498, 2999, 3152, 1462, 2593]⟩,
  ⟨3226, 71671831816439329610366593053034645217691159492843301440445050291686390122209516682833096972908992921600, 22835963083295358096932575511191922182123946050, [3216, 3222, 3225, 2482, 2498, 2533, 3068, 3223, 2787, 2909, 6, 422, 2593, 2704, 5, 549, 736, 838, 1562, 2540, 2926, 2988, 3, 524, 2494, 7, 789, 917, 2671, 2814]⟩,
  ⟨3227, 279968101115924885385735294426609074490018634821145732318173520226105264453065922003236975923634896896, 4479489484355608421114884561136888556243290995253936786723313297407057420261280193364899270655452643328, [2494, 2517, 2669, 2725, 2924, 1466, 1694, 2458, 3175]⟩,
  ⟨3228, 215015495250112166633397715810740094892143569352984707167955913052849723543364893982043067747640182571008, 22835963083295358096932576101487732540829597760, [3080, 3216, 2402, 2686, 3082, 3222, 3225, 3226, 2366, 2482, 2498, 2909, 2999, 1009, 1020, 1028, 1036, 2485, 2489, 2814, 2840, 19, 296, 297, 306, 307, 2355, 2548, 2638, 9, 11, 341, 591, 946, 2344, 20, 171, 248, 3227, 669, 1045, 2357, 2672, 22, 24, 258, 364, 1775, 2385, 2391, 2540, 2695, 3144, 2]⟩,
  ⟨3229, 2519712844336691515826434451164497545077265750514147084775121981515601045702670092862942862761141469184, 784637716923335095479473677901035673265285795622204473344, [2494, 2517, 2669, 2725, 2924, 1946, 2111, 2678, 2919, 3]⟩,
  ⟨3230, 215015495250112166633397715810740094892143569352984707167955913052849723543364893982043067747640182571008, 22835963083295358096932575511191922182123946048, [3080, 3216, 3228, 2402, 2686, 2707, 3082, 3222, 3225, 3226, 2482, 2498, 2909, 1009, 1020, 1028, 1036, 2485, 2489, 2814, 2840, 19, 297, 306, 307, 2355, 2548, 2638, 9, 11, 341, 591, 946, 2344, 3229, 20, 171, 248, 669, 1045, 2357, 2672, 22, 24, 258, 364, 2113, 2226, 2569, 2906, 3, 5, 280, 329, 1945]⟩,
  ⟨3231, 71671831750732697157721409854359661092358257529967136934356610591167043787834593477666908178257327161344, 22835963083295358096932575511191922182123946048, [3080, 3216, 3230, 2402, 2501, 2593, 2686, 2704, 2709, 3222, 3225, 3226, 2482, 2498, 2999, 1757, 1775, 2540, 2494, 1010, 1021, 1029, 1037, 2485, 2814, 19, 296, 297, 306, 307, 2355, 9, 11, 487, 591, 2344, 2554, 2225, 2228, 2669, 2906, 5]⟩,
  ⟨3232, 143378659510975997666466265992014315741630962535481137066428784982344186359319407123173324641331232899072, 559936193888150411705415579497664609255224321975476924180672157846579248350586115736016090768634544130, [258, 2358, 24, 427, 798]⟩,
  ⟨3233, 839904278349269154580392632593461735310167112039817069886150892871600198882230455314042447275787028480, 0, [19, 271, 272, 2]⟩,
  ⟨3234, 4658669063729832757959479943582364098493022634248071032591977330004687092054734766392225186004942800814080, 286687327015446337669484721931471974679020506651455853979709394656200573139334633874661953652314542702594, [2005, 2006, 2670, 25, 364, 467, 1248, 2352, 2357, 22]⟩,
  ⟨3235, 215050491260665732404304418970204532641523618445420646749381766022226578881282640771335815564906651975680, 8343699359066055009355553539724812947666814540455674882605631280555545803830627148527262761026, [2467, 2702, 2716, 3118, 3216, 3222, 3225, 2402, 2482, 2498, 3082, 3169, 2490, 2509, 2706, 2895, 2999, 572, 2362, 3098, 3232, 3233, 7, 465, 2361, 2554, 2814, 784, 2531, 24, 260, 3234, 2894, 2344, 2041, 2589, 2484, 2488, 2489, 2659, 10]⟩,
  ⟨3236, 71706827761286262928628113013824098841738306622403076515782463560543899125752340266959655995523796566016, 8343699359066055009355553539724812947666814540455674882605631280555545803830627148527262761026, [2702, 2716, 3216, 3222, 3235, 2498, 2593, 2704, 2706, 1453, 2490, 2509]⟩,
  ⟨3237, 145618404328247096108618203356782741877275924560147842031583177835799712399697563699004257610231592255488, 51422017428260310230357543660841789430322286298070770188812354, [2909, 3216, 2482, 3082, 3091, 2494, 2517, 2670, 2924, 2989, 460, 1560, 3086, 3092, 798, 1930, 2341, 2362, 2490]⟩,
  ⟨3238, 8343699359066055009355553539724812947666814540455674882605631280555545803830627289402122960896, 66749594872528440074844428317798555003351932611334216403632005161647647141140818237588361969664, [2386, 2494, 2517, 2670, 556, 557, 1950, 9, 567, 568, 2344, 11, 591, 2114]⟩,
  ⟨3239, 215015495250112166633397715810740094892143569352984707167955913052849723543364893982043067747640182571008, 64, [3118, 3216, 3231, 2332, 2335, 2402, 2686, 2702, 2705, 3082, 3222, 3236, 2482, 2498, 2909, 3237, 2999, 3169, 3238, 1047, 3086, 802, 1011, 1022, 1033, 1044, 2336, 2346, 2357, 2370, 2619, 2672, 15, 20, 22, 24, 353, 364, 591, 2333, 2344, 2385, 1017, 1255, 1943, 2115, 2353, 2458, 2554, 2906, 5, 17, 221, 457, 822]⟩,
  ⟨3240, 71671831750732697157721409854359661092358257529967136934356610591167043787834593477666908178257327161344, 64, [3118, 3216, 3231, 3239, 2332, 2335, 2402, 2593, 2686, 2702, 2704, 2705, 3222, 3236, 2482, 2498, 2706, 2509, 2490, 1453, 1768, 1775, 1932, 1939, 2540, 2906, 3086, 5, 556, 557, 567, 568, 1765, 2357, 2494, 9, 11, 22, 612, 677, 2344, 2347, 591, 2113]⟩,
  ⟨3241, 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456512, 22835963083295358096932575511191922319562899520, [3137, 3216, 3240, 2402, 2686, 2746, 3136, 1658, 2339]⟩,
  ⟨3242, 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456512, 137438953536, [3141, 3216, 3240, 3241, 2332, 2335, 2402, 2686, 2734, 2746, 2883, 3205, 2490, 2749, 572, 756, 7, 230, 231, 17]⟩,
  ⟨3243, 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456512, 22835963083295358096932575511191922182123946048, [3137, 3216, 3240, 2402, 2686, 2746, 3136, 2339, 1290, 1753, 1791, 2386, 2490, 2787]⟩,
  ⟨3244, 34996546636249590900737510558752676699280980028773805702964176788665113611564685410542110276229005312, 73911576491867538948395595258758661178014301408743434651699640331807790204936881029314764892083595509762, [2341, 2716, 3129, 2909, 422, 2709, 2722, 5, 556, 557, 2344, 9]⟩,
  ⟨3245, 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456512, 64, [3141, 3216, 3240, 3242, 3243, 2332, 2335, 2341, 2402, 2440, 2686, 2705, 2716, 2734, 2883, 3244, 2482, 760, 1000, 1013, 1014, 2485, 2489, 2494, 2504, 2517, 2670, 237, 2344, 17, 239, 2023, 10, 567, 2834]⟩,
  ⟨3246, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115776, 51422017416287711653305870250275300213286006997475152483057728, [1165, 2593, 3178]⟩,
  ⟨3247, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 22835963083295358096932575511191922182123946050, [3216, 3222, 3226, 3245, 2498, 2926, 2999, 3246]⟩,
  ⟨3248, 71811815796075847500997993120725744667275258755085950712730900549651576869713910311274389131620530520064, 66, [3216, 3222, 3245, 3247, 2332, 2335, 2482, 2490, 2498, 2702, 2842, 2890, 2926, 2999, 572, 852, 856, 2362, 2404, 2593, 2847, 3082, 3086, 3098, 7, 527, 718, 798, 2370, 2484, 2489, 2548, 2658]⟩,
  ⟨3249, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 8343699359066055009355553539724812947666814540455674882605631280555545803830627148527195652162, [2716, 3222, 3225, 3245, 2332, 2498, 2926, 3236, 218, 3248, 1165, 2593, 3169]⟩,
  ⟨3250, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564243857673910484992, 66, [3216, 3222, 3245, 3247, 3248, 3249, 218, 2332, 2498, 2702, 2999, 3237]⟩,
  ⟨3251, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 66, [3222, 3245, 3247, 3250, 2332, 2498, 2702, 2926, 1124, 1161, 2585, 2688, 17, 198, 451, 24]⟩,
  ⟨3252, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 66, [3216, 3245, 3247, 3251, 2332, 2702, 2704, 2926, 840, 1148, 2490, 2890]⟩,
  ⟨3253, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115840, [2339, 2711, 3216, 3245, 2926, 3116, 2332, 2702, 852, 1156, 2490, 2890]⟩,
  ⟨3254, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 22835963083295358096932575511191922182123946048, [3118, 3216, 3245, 3252, 3253, 493, 2402, 2482, 2498, 2842, 2926, 3246, 2, 2490, 2890, 496, 743, 766, 812, 814, 856, 2370, 2485, 2593, 2814, 19, 258, 451, 24]⟩,
  ⟨3255, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 34359738432, [3245, 3253, 3254, 2332, 2498, 2702, 2926, 820, 854, 2585, 2688, 17, 198, 451, 24]⟩,
  ⟨3256, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 64, [3216, 3245, 3253, 3254, 3255, 2332, 2498, 2702, 2890, 2926, 2490, 1124, 1161, 2585, 2688, 17, 198, 451, 24]⟩,
  ⟨3257, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 64, [3216, 3245, 3254, 3256, 2332, 2702, 2704, 2926, 840, 1148, 2490, 2890]⟩,
  ⟨3258, 0, 64, [3216, 3245, 3257, 2746, 2926, 3019, 2332, 2335, 3020, 2339, 810, 1104, 2490, 2890]⟩,
  ⟨3259, 0, 130370302485407109521180524058200202307293977194619920040712988758680403184853549195737432064, [2442, 3258]⟩,
  ⟨3260, 71671831816439329610366593053034645217691159492843301440445050291686390122209516682833096972908992921600, 288927072283342386652446333356200882221834262264783798408026424659585791388030870061975836369273768378368, [2359, 2467, 2697, 2699, 2711, 3192, 2361, 1606, 2252, 2254, 2274, 2379, 2509, 2694, 6, 22, 81, 388, 1140, 2695]⟩,
  ⟨3261, 71671831817482292030249849929204089410156761111301653258002009652012094032278959908311925366474892378112, 2239744742210396786178794057948739409136195547811473029221480044057265476466763622278578613386248978432, [2339, 2402, 2711, 2966, 2237]⟩,
  ⟨3262, 1042962419883256876169444192465601618458351817556959360325703910069443225478828393566973198336, 286687326998758938951352611912760867599570623646035140467198604923365359511060601008752319138765710819328, [418, 419, 3]⟩,
  ⟨3263, 0, 1433436634993859879908005763118564928259882269753346765612370495771967290399273356258484887017708987613184, [2924, 1614, 2263, 2694, 81, 258, 260, 2254, 2361, 19]⟩,
  ⟨3264, 215015495316861761505926155885584523209942072934319223491601312113694773787809260412688084935857747787776, 2239745284518262549851017888679424360234538517595010952230509776200075382590851480378635119092178092034, [2339, 2359, 2467, 2697, 3259, 3261, 2, 1575, 2237, 2238, 2328, 451, 487, 571, 24, 3262, 3263, 25, 454, 1296, 2362, 3260, 6, 468, 1284, 2344, 2519]⟩,
  ⟨3265, 215015495316861761505926155885584523209942072934319223491601312113694773787809260412688084935857747787776, 2239745276174563190784962879323870820509725569928196411774834893594444102035305676548007970564982439938, [2339, 2699, 2711, 3264, 2909, 922, 2347, 2362, 6, 22, 2687, 2690, 925, 2494, 2517, 2924, 2989, 1954, 1967, 2322, 2344, 2677, 2678, 3]⟩,
  ⟨3266, 215015495315818799086042899009415079017476471315860871674044352753369069877739817187209256542291848331264, 2239745276174563190784962879323870820509725569928196411774834893594444102035305676548007970564982439938, [2339, 2359, 2711, 3265, 528, 2466, 2908, 1970, 2132, 2467, 2585, 2909, 451, 922, 2347, 2362, 6, 22, 24, 430, 925, 2494, 2517, 2687, 2924, 2989, 1940]⟩,
  ⟨3267, 71671831749689734737838152978190216899892655911508785116822487193924635235862082827699271706873551650816, 1393796574908163946346572687851156177682432, [2426, 2441, 2579]⟩,
  ⟨3268, 34996012900231215644031130845687182427652733967231170929011530109689135573994046620111702789745278976, 51425155967155382157724704849628807113920908162013037569507328, [3, 2408, 2677, 2138, 2344]⟩,
  ⟨3269, 215015495315818799086042899009415079017476471315860871674044352753369069877739817187209256542291848331264, 2239745276174563190784962879323870820509725569928196411751998930511148743938373101036816048382858493954, [2339, 2359, 2699, 2711, 3266, 3267, 2332, 2335, 2467, 2702, 2909, 3167, 2749, 6, 2690, 934, 2494, 2517, 2670, 2924, 2989, 1954, 1961, 1967, 2466, 2678, 3268]⟩,
  ⟨3270, 215015495315818799086042899009415079017476471315860871674044352753369069877739817187209256542291848331264, 38075660617022671579476518769663552728067973452989042093322650679467757168159668647576405118158150565890, [2339, 2347, 2697, 2711, 3259, 922, 924, 2516, 2517, 2531, 24, 364, 2467, 1970, 2237, 2466, 3261, 3262, 2, 1296, 2695, 3056, 2448, 2694, 3202, 81, 2254, 2361]⟩,
  ⟨3271, 215015495315818799086042899009415079017476471315860871674044352753369069877739817187209256542291848331264, 2239745276174563190784962879323870820509674147910780124063181587724193826735092390541014999012128849922, [2339, 2359, 2699, 3269, 309, 22, 2347, 3270, 2332, 3267, 2467, 2909, 633, 928, 2344, 2358, 2361, 2504, 19, 692, 2432]⟩,
  ⟨3272, 71671831816439329610366593053034645217691159492843301440445050291686390122209516682833096972908992921602, 2239744742177804210557442280568444278121645497234649534922825064047087229277093521482365226087314620416, [2339, 1970, 2466, 2686, 3261]⟩,
  ⟨3273, 71671831817482292030249849929204089410156761111301653258002009652012094032278959908311925366474892378114, 2239745276174563190784962879323870820509725569928196411774834893594444102035305676548008040933726617600, [2339, 2359, 2686, 2699, 2711, 2879, 2951, 3261, 3, 2402, 2434, 2467, 2963, 1572, 1676, 2344, 2347, 2362, 2677, 6, 22, 397, 2365, 2687, 9, 578, 876, 1550, 2906, 2989, 5]⟩,
  ⟨3274, 71671831833126728328498703071745752297140785388176930521356400056897652683320608290494351269963384225792, 91343852333181432387807675663018022817671446528, [6, 1439, 1444, 2347, 2376, 22, 286, 2379, 19, 1682, 2361]⟩,
  ⟨3275, 0, 1435676379736037684118563205399133372538003915250581415147179141020597900838065864273073452157694655070216, [2697, 2711, 2924, 933, 1351, 2694, 81, 258, 260, 918, 2361, 19]⟩,
  ⟨3276, 71671831816439329610366593053034645217691159492843301440445050291686390122209516682833096972908992921600, 288927072274998687293380278346845328682109449317116983867570749776980160107475246886892753954297314803712, [2339, 2359, 2495, 2529, 2697, 2699, 774, 868, 2519, 474, 2344, 3275, 25, 454, 1444, 2362, 3274]⟩,
  ⟨3277, 215015495315818799086042899009415079017476471315860871674044352753369069877739817187209256542291848331264, 2239745276174563190784962879323870820509725569928196411774834893594444102035305676548007970564982439936, [2339, 2359, 2711, 3259, 3271, 3272, 2467, 2909, 3273, 2466, 2842, 2908, 2132, 2585, 451, 24, 3276, 2, 2402, 2434, 1327, 1572, 2347, 2352, 2357, 22]⟩,
  ⟨3278, 34996087732784842267711996003307991834568858353974080640845633478944683056545474726048941143029186562, 533996758980227520598755426542388080073085877707935090392043799636294840918452832791789645594624, [2359, 2686, 2699, 2705, 2879, 2954, 3, 1007, 1186, 1318, 2344, 2402, 2509, 2677, 2906, 5, 6, 549, 878]⟩,
  ⟨3279, 215015495315818799086042899009415079017476471315860871674044352753369069877739817187209256542291848331264, 2239745276174563190784962879323870820509725569928196411751998930511148743938373101036816048382858493952, [2339, 2359, 2697, 2699, 2711, 3259, 3271, 3277, 2332, 2702, 3267, 2467, 2909, 3278, 2842, 2908, 1332, 2136, 2143, 2402, 2585, 2924, 2, 451, 2495, 2695, 24, 887, 2340, 2362, 2519, 2529, 3274, 2344]⟩,
  ⟨3280, 215015495315818799086042899009415079017476471315860871674044352753369069877739817187209256542291848331264, 2239745276174563190784962879323870820509674147910780124086017550807489184832024966052206921194252795904, [2339, 2359, 2697, 2711, 3259, 3271, 3272, 3279, 309, 2467, 2909, 22, 2347, 2388, 2434, 2686, 2842, 2908, 2, 1298, 2132, 2328, 2495, 2695, 2924, 451, 1329, 2448, 2694, 24, 81, 364, 918, 1349, 2361, 2422]⟩,
  ⟨3281, 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456514, 2239744742177804210557442280568444278121645497234661507521402115720497795766310557763976238407662698496, [2339, 2686, 2711, 2879, 2951, 1357, 2434, 2587, 2340]⟩,
  ⟨3282, 215015495315818799086042899009415079017476471315860871674044352753369069877739817187209256542291848331264, 2239745276174563190784962879323870820509674147910780124063181587724193826735092390541014999012128849920, [2339, 2359, 2711, 3259, 3271, 3279, 3280, 309, 2332, 2702, 3267, 22, 2347, 2467, 2909, 3281, 2908, 1332, 2136, 2143, 2402, 2585, 2924, 2, 2340, 2695]⟩,
  ⟨3283, 1218421139753069189902314655638589240837899963443316161526049745806908409202563100091027983488281466634240, 288927072274998687293380278346845328682109397895099567579881932434193205190271966176397006948122104954882, [2339, 2359, 2695, 2697, 2036, 2466, 3262, 644, 661, 671, 2906, 5, 98, 100, 382, 2669, 13, 22, 72, 1093, 2361]⟩,
  ⟨3284, 0, 1435676379736037684118563205399133372538003915250581415147179141020597900838065786901230705514943264849920, [2697, 2711, 2924, 1505, 2218, 2694, 81, 258, 260, 2213, 2361, 19]⟩,
  ⟨3285, 71671831758033434096904207987545770439617468859175599657255326113446971158320696056018706933218623356928, 288927072274998687293380278346845328682109449317116983867570749776980160107475246886892807997492834598914, [2359, 2697, 2711, 3283, 2448, 2924, 1711, 2300, 2687, 2694, 22, 81, 364, 1734, 2295, 2361, 2422]⟩,
  ⟨3286, 71671831759076396516787464863715214632083070477633951474812285473772675068390139281497535326784522813440, 2239744742210396786178794057948739409136195547811473029198644080973970118369831046767404705327756607488, [2402, 2697, 2711, 2979]⟩,
  ⟨3287, 71671831758033434096904207987545770439617468859175599657255326113446971158320696056018706933218623356928, 288927072274933502142137574792085621843612686986110712240034993933430762437841063784283640976624882548738, [2339, 2359, 2697, 2711, 3259, 2036, 2466, 3286, 2, 3283, 3285, 309, 2448, 2924, 22, 364, 1711, 1734, 2422, 2694, 81, 2295, 2361]⟩
]

private def k5L4Steps_12 : List K5RupStep := [
  ⟨3288, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 2239745276174563190784962879323870820509674147910780124086017550807489184832024966052206921194252795904, [2339, 2359, 3259, 3282, 2366, 2036, 2162, 2279, 2280, 2466, 2585, 451, 487, 571, 591, 2909, 3286, 2, 24, 2383, 2527, 3287]⟩,
  ⟨3289, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 2239745276174563190784962879323870820509674147910780124063181587724193826735092390541014999012128849920, [2339, 2359, 2697, 2711, 3259, 3282, 3288, 2332, 2366, 2702, 3267, 1715, 2052, 2289, 2291, 2300, 2402, 2466, 2467, 2585, 2686, 2705, 2909, 2924, 2, 451, 487, 591, 2494, 2694, 24, 25, 411, 1072, 1160, 2422, 2519, 2344, 2361, 3187]⟩,
  ⟨3290, 71671831816439329610366593053034645217691159492843301440445050291686390122209516682833096972908992921600, 2239745284518262549851017888679424360234487095577594664541692433413120465387570769882834069721448448000, [2339, 2359, 2467, 2697, 2699, 2711, 3259, 3272, 3289, 1575, 1970, 2238, 2466, 2693, 2704, 2709, 3261, 2, 1995, 2253, 2258, 2262, 2328, 2352, 2357, 2361, 2678, 2924, 3, 22, 376, 487, 2695, 2943, 25, 2749, 6, 468, 1282, 398, 399, 9, 2344, 1132, 2376, 19, 286]⟩,
  ⟨3291, 0, 51423586739612021139592772725971349795762273673806443012161544, [935, 2152, 2154, 2268, 2678, 2911]⟩,
  ⟨3292, 71671831816439329610366593053034645217691159492843301440445050291686390122209516682833096972908992921600, 392318858484510479805906737867143456429549480811585077250, [924, 1096, 2347, 2352, 2357, 22]⟩,
  ⟨3293, 75093294231594495084199981857523316529001330864101073943450681524999912234475644477482249224192, 533996758980227520598755426542388028651068473392867686064013550643677709819747528763818308009984, [2494, 2517, 2699, 2924, 2989, 1955, 1962, 1968, 2323, 2344, 2466, 2677, 2678, 3]⟩,
  ⟨3294, 71671831825825991389315904938559642949881574058968467798457684534617725312834505712142552515002088030210, 2239745276174563190784962879323870820509674147910780124063181587724193826735092390541014999012128849920, [2359, 2686, 2699, 2711, 2879, 2951, 3289, 3, 2402, 2693, 2709, 2899, 1094, 1632, 1743, 1832, 2344, 2509, 2677, 2702, 2906, 5, 6, 187, 549, 869]⟩,
  ⟨3295, 71671831816439329610366593053034645217691159492843301440445050291686390122209516682833096972908992921600, 2239745276174563190784962879323870820509674147910780124086017550807489184832024966052206921194252795904, [2339, 2359, 2697, 2699, 2711, 3259, 3289, 3290, 2693, 2704, 2709, 3293, 3292, 3294, 2842, 2908, 1328, 2141, 2142, 2144, 2352, 2357, 2361, 2402, 2924, 2, 22, 372, 2347, 2495, 2695, 866, 1572, 398, 399, 422, 5, 9, 382, 2344, 2669, 1419, 1438, 2509, 6, 286, 287, 19]⟩,
  ⟨3296, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 392342803795843004772629753166294061152040933653873688576, [1688, 1716, 2039, 2068, 2165, 2183, 2294, 2297, 2301, 2352, 2357, 2361, 2402, 2466, 2678, 2906, 2924, 3175, 2, 3, 22, 376, 2328, 2695, 571, 659, 2669, 5]⟩,
  ⟨3297, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 2239745276174563190784962879323870820509674147910780124063181587724193826735092390541014999012128849920, [2359, 2697, 2711, 3259, 3289, 2693, 2704, 2709, 3296, 2366, 3295, 2332, 2702, 1861, 2151, 2153, 2265, 2306, 2402, 2509, 2678, 2911, 2, 6, 497, 929]⟩,
  ⟨3298, 2239744808927399083085882355412872595920149078569165858545388161808842115624527376025894681489172332544, 534061944131470224153516016804417128751829777577783338409864053808031204222263756202520514396162, [3216, 506, 2888, 2900]⟩,
  ⟨3299, 215015529426165481972929848350129754653093803400871652828789472045596874676397867278661575213425585291264, 542340458339293575608110980082112841598342945129641703332449328594207409824501956576449841340418, [3, 376, 2359, 2467, 2699, 3155, 3297, 22, 2366, 2379, 2756, 2787, 2919, 386, 926, 998, 2549, 3032]⟩,
  ⟨3300, 215015495315818799086042899009415079017476471315860871674044352753369069877739817187209256542291848331264, 542340458339293575608110980082112841598342945129641703332449328594207409824501956576449841332226, [2359, 2467, 3216, 3259, 3297, 3298, 2, 505, 2402, 2434, 2498, 2533, 2629, 2900, 2943, 2954, 936, 986, 2466, 2569, 3299]⟩,
  ⟨3301, 215015495250112166633397715810740094892143569352984707167955913052849723543364893982043067747640182571010, 533996758980227520598755426542388028650676130589186028449843697313651864020672482349702130434048, [2359, 2686, 2879, 2954, 2967, 3297, 3, 2402, 2434, 2498, 2943, 376, 936, 982, 986, 1619, 2408, 2587, 22, 155, 190, 1615, 2357, 2379, 2615, 451, 1607, 2361, 2414, 24, 258]⟩,
  ⟨3302, 215015495315818799086042899009415079017476471315860871674044352753369069877739817187209256542291848331264, 542340458339293575608110980082112841598342945129641703332449328594207409824501956576449841332224, [2359, 2467, 3259, 3297, 3300, 2498, 2533, 3301, 2466, 936, 958, 1969, 2402, 2814, 3233, 2, 269]⟩,
  ⟨3303, 2239744808927399083085882355412872595920149078569165858545388161808842115624527376025894681489172332544, 533996758980227520598755426542388028650676130589186028449843697313651864020671329498291389857794, [2533, 3216, 3259, 3298, 2, 505, 902, 915, 2814, 2840, 2900]⟩,
  ⟨3304, 0, 22835963083295358096932577873528155490297610240, [1443, 1532, 1553, 1570, 2344, 2432, 2814, 19, 296, 297, 9]⟩,
  ⟨3305, 215015495315818799086042899009415079017476471315860871674044352753369069877739817187209256542291848331264, 533996758980227520598755426542388028650676130589186028449843697313651864020671329427922645680128, [2359, 2699, 3259, 3297, 3302, 2498, 2533, 2909, 3303, 3304, 2434, 2686, 2842, 2908, 2, 2449, 2466, 2495, 2695, 2725, 3106, 3181, 2344, 2540, 2694, 81, 1343, 1588, 1604, 1703, 2726, 2906, 5, 372, 2669, 22, 129, 921, 2361]⟩,
  ⟨3306, 68351585149469122636640694597425667667286544715412888638305331450311031224980497600735336537784320, 8343699359066055009355553539724812947666814540455674882605631280555545803830627148527195652096, [570, 571, 11]⟩,
  ⟨3307, 0, 65185151242703554760590262029151523171063276308963265890606769679553488189733571457693253632, [1437, 2161, 2422, 2814]⟩,
  ⟨3308, 549755813888, 8343699359066055009355553539724812947666814540455674882605631280555545803830627148527195652096, [569, 3306]⟩,
  ⟨3309, 0, 51422017416287711653305870250275300213286597306796859824537600, [1418, 2402, 3259, 3307, 2]⟩,
  ⟨3310, 215015495258455865992463770820095648431868382300651521708411587935455354823920439785873694896167378223104, 4479489484420793572357588115897478818272391095622946058420125518827810503000541014438079548603016183808, [1684, 2279, 2328, 2391, 451, 2385, 22, 24, 374, 416, 3262, 3, 329, 640, 668, 2906, 5, 333]⟩,
  ⟨3311, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 273940402542007960770716294406507087797898008639229337891631189855052156104144254159141667642310656, [2359, 2699, 3297, 3305, 2366, 2498, 3177, 3309, 571, 2909, 3304, 341, 20, 2391, 3310, 69, 71, 2385, 13, 22, 72, 374, 2281, 3, 329, 451, 641, 2906, 5, 24, 333, 419, 668]⟩,
  ⟨3312, 2240018148518402087047988843346833980792314643413511186454542322289593115305060867371280432418743386112, 65185151242703554760590262029151523171063276308963265890606769679553488189733570907937439744, [2328, 2587, 2678, 1149, 1683, 2422, 2814]⟩,
  ⟨3313, 215015495249101796789135810711950945830692517785103178844697608672534197880485120857360452741373217472512, 273940337356856718067161533816245058697796854992240740581671169498557776763942661732367069773561856, [2359, 3259, 3297, 3305, 2, 2366, 2449, 2498, 3177, 3309, 3311, 571, 2695, 2725, 2924, 1155, 1164, 1456, 1466, 1713, 2569, 2694, 2906, 3, 5, 81, 155, 2669, 2919, 1168, 2361, 372, 2296, 2357, 22]⟩,
  ⟨3314, 215015495249101796789135810711950945830692517785103178844697608672534197880485120857360452741373217472512, 533996758980227520598755426542388028650676130589186028449843697313651864020671329427922645680128, [2359, 3259, 3297, 3305, 3313, 2, 2328, 2366, 2498, 3312, 1128, 1683, 2422, 2814]⟩,
  ⟨3315, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 533996758980227520598755426542388028650676130589186028449843697313651864020671329427922645680128, [2359, 2699, 3297, 3305, 3314, 2366, 2402, 2434, 2498, 2951, 2954, 2967, 3309, 1100, 1152, 1157, 1450, 2466, 2569, 2906, 3308, 3, 5, 153, 155, 2516, 2919, 2945, 3304, 15, 129, 341, 20, 22, 333, 376, 665]⟩,
  ⟨3316, 145618404319935989325173500124807483468565661663057850985426157933204259366331687995969843849003330961408, 51422017416287688817342786954917203280713447280101439135809536, [2533, 3258, 3259, 2, 506, 2443, 2888, 951, 2466, 2548, 2686, 2659, 631, 818, 2344, 2504]⟩,
  ⟨3317, 34996011596528190789960035633881941845650710894291398982812329702559247987190014771576210832368861184, 32592575621351777380295131014601472594251754608885337553839088979100423672807268702639620096, [2402, 2954, 938, 986, 2466, 2705]⟩,
  ⟨3318, 145618404253153801877023708272582760019752608031146511167482103892349030874697651464528613273486831386624, 8343699359066055009355553539724864369684242800765905240149292122344976129068404271090845614080, [2467, 3258, 3259, 3308, 3317, 2, 2443, 2888, 3316, 587, 1433]⟩,
  ⟨3319, 34996011629120766411311813014177072860200761471114893281467309712737495176860115567789598131303219202, 51422017416287688817342786954917203280713448433093037608927232, [2329, 2686, 2908, 3258, 2, 506, 2443, 2888, 1347, 2548, 2670, 2695, 1443, 1541, 2344, 2504]⟩,
  ⟨3320, 34996011596528190789960035633881941845650710894291398982812329702559247987190014771576210832368861186, 51422017416287688817342786954917203280713448433093037608927232, [3258, 3319, 505, 2434, 2701, 1443, 2344, 2504, 2548, 1541]⟩,
  ⟨3321, 52494017394792286184940053450822912768476066341437098474218494553838871980785022157364316248553291776, 51422017416287688817342786954917203280713448433093037608927232, [3167, 3320]⟩,
  ⟨3322, 2274740762118031760413457325557879759692109155795755474338476313271982399722896763983080852631171629056, 65185151242703554760590262029151523171063276286127302807311411582620912678541648725813493760, [2503, 1120, 1147, 1452, 1731, 2466, 2670, 2678, 2695, 2906, 3, 5, 2919, 652, 221, 222, 17]⟩,
  ⟨3323, 2274740762118031760413457325557879759692109155795755474338476313271982399722896763983080852631171629056, 51422017416287688817342786954917203280711086114874127944777728, [3259, 3322, 2, 2402, 2927, 2954]⟩,
  ⟨3324, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734144, [2359, 2699, 3297, 3315, 2332, 2335, 2498, 2702, 3318, 3323, 2366, 2533, 2909, 3167, 3320]⟩,
  ⟨3325, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115776, 542340458339293575608110980082112893021929636851177190866195230867212607139023346486936579604480, [2359, 2467, 3259, 3308, 3309, 1619, 1988, 2366, 2402, 2466, 2686, 3298, 2]⟩,
  ⟨3326, 71671831816471922185987944830414940348705709543420124934743705271696568369399186783629310360207927279616, 533996758980227520598755426542388028650676130589186028449843697313651864020671329427922645680128, [2359, 2699, 3216, 3259, 3297, 3324, 2, 506, 2495, 2498, 2501, 2533, 2593, 2704, 2888, 2900, 3291, 3325, 2383, 2540, 2695, 2842, 2908, 2910, 2913, 3304, 422, 483, 528, 875, 1345, 2330, 2443, 2554, 5, 25, 475, 476, 1349, 2422, 2814, 2989, 9, 678, 906, 2336, 2344, 2472, 6, 20, 2462]⟩,
  ⟨3327, 71671831816439329610366593053034645217691159492843301440445050291686390122209516682833096972908992921600, 533996758980227520598755426542388028650676130589186028449843697313651864020671329427922645680128, [2359, 2699, 3297, 3324, 3326, 2402, 2434, 2498, 2533, 2593, 2693, 2709, 2951, 3304, 3325, 422, 1352, 1365, 1745, 1833, 2344, 2466, 2509, 2678, 3, 5, 6, 549, 877, 2677]⟩,
  ⟨3328, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 533996758980227520598755426542388028650676130589186028449843697313651864020671329427922645680128, [2359, 3259, 3297, 3324, 3327, 2366, 2498, 2501, 2593, 2693, 2704, 2709, 3325, 1712, 1725, 2038, 2071, 2181, 2282, 2303, 2402, 2466, 2540, 2569, 2587, 2686, 2692, 2906, 2, 5, 487, 2494, 2554, 2695, 1734, 2422, 2814, 1090, 2336, 2361, 20, 333, 665, 1095, 2357, 2385, 22]⟩,
  ⟨3329, 34996011596528190789960035633881941845650710894291398982812329702559247987190014771576210832368861184, 51423586691721535487533745902273005197315111685721120321830912, [1988, 2004, 2466, 2705]⟩,
  ⟨3330, 0, 51423586691721535487533745902273005197316882573151955920618496, [888, 913, 930, 1846, 2344, 2466, 2677, 2678, 3]⟩,
  ⟨3331, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734144, [2359, 2699, 3259, 3297, 3324, 3328, 2332, 2335, 2498, 2593, 3329, 2467, 3323, 2366, 2533, 3321, 422, 5, 2989, 3330, 2503, 2967, 2]⟩,
  ⟨3332, 4730340896096956245268206167252865277332551448286924093702496922548345146693610306127888898152683561549824, 2239744742242989361800145835329034540150797020405712811208952366854398640859714432980297239697207328768, [6, 468, 2339, 2380, 25, 1489, 2203, 2328, 3284, 24, 451]⟩,
  ⟨3333, 4730340896080268846550074057234154170253101822391590464621585572783133884132499214520227643855629170245632, 2239744742242989361800145835329034540150797020405712811208952366854398640859714432980297239697207328768, [3332, 466, 467, 25]⟩,
  ⟨3334, 143343664100158415904053618407360583790986394105605040640706548989298310202719268480977527650639876718592, 2239744750521503569623497289923997817846509866918880363067317289439673427035920035218497613351656357888, [2339, 2467, 3082, 3259, 2, 2495, 773, 2842, 2383, 1040, 1240, 3333, 465]⟩,
  ⟨3335, 215015495332506197804175009028126186096926097211194500754955702518580332438850908794870510839346239635456, 2239744742210396786178794057948739409136195547811473029221480044057265476466763621688282803027543326720, [6, 2339, 2402, 2434, 2690, 2711, 3297, 1785, 2380, 2993, 1503, 2352, 2357]⟩,
  ⟨3336, 215015495315818799086042899009415079017476471315860871674044352753369069877739817187209256542291848331264, 2239744750554096145244849067304292948861008495478287569677154926662896757022309425518909951279861071872, [2339, 2434, 2467, 2951, 3297, 3335, 495, 2362, 2388, 2902, 427, 1296, 2842, 3262, 24]⟩,
  ⟨3337, 215015495315818799086042899009415079017476471315860871674044352753369069877739817187209256542291848331264, 2239744750521503569623497289923997817846458444901464075378499946652718509832639324722696563980926713856, [2339, 3259, 3297, 3336, 2, 2495, 3082, 3334, 773, 2842, 2383, 2897, 2690, 2787, 6]⟩,
  ⟨3338, 1942668892225729070919461906823518906642406839052139521252121894748725630273933279232, 15177100720513508366558296147058741458143803430094840009779784451085189728165691392, [39, 40, 12]⟩,
  ⟨3339, 365375409332725729571656703837100874518543467296, 115792089237316195423570985008687907853269984665640564039457584007913129639936, [26, 31, 32, 3338, 8, 42, 49, 50, 14, 23, 54]⟩,
  ⟨3340, 309485009821345068724781056, 15177100720513508366558296147058741458143803430094840009779784451085189728165691392, [38, 3338]⟩,
  ⟨3341, 115792089237316195423570985008687907853269984665640564039457584007913129639968, 7588550360256754183279148073529370729071901715047420004889892225542594864082845696, [28, 30, 1]⟩,
  ⟨3342, 365375409332725729571656703837100874518543467296, 0, [3339, 3340, 3341, 8, 27, 29, 1]⟩,
  ⟨3343, 215015495249101796789135810711950945830692517785103178844697608672534197880485120857360452741373217472512, 2239744750521503569623497289923997817846509866918880363067317289439673427035920035218497613351656357888, [2339, 2467, 2697, 2711, 2716, 3257, 3259, 3297, 3334, 2, 506, 552, 2888, 2999, 3082, 1905, 2176, 2178, 2466, 2548, 2686, 446, 483, 24, 3262, 3284, 25, 454, 1394, 2363, 2497, 2993, 7, 1367, 2365, 2379, 2687, 1390, 1396, 1474, 1483, 1915, 2361, 2671, 2678, 2915, 679, 1306, 1313, 3342]⟩,
  ⟨3344, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 2239744742210396786178794057948739409136195547811473029221480044057265476466763621688300817702004457472, [2339, 2402, 2434, 2711, 3297, 1394, 1556, 2352, 2357, 2993]⟩,
  ⟨3345, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 2239744750521503569623497289923997817846458444901464075378499946652718509832639324722696563980926713856, [2339, 2697, 2716, 3259, 3297, 3308, 3337, 552, 2366, 2999, 1905, 2191, 2192, 2466, 2585, 451, 487, 24, 2527, 3262, 3344, 2, 3343, 309, 2993, 22, 372, 698, 703, 1394, 2569, 2695, 2705, 2924, 3, 187, 275, 277, 1470, 2694, 2988, 19, 81, 1935, 2361]⟩,
  ⟨3346, 15177100720513508366558296147058741640831508096457704795762878874546299521799815712, 115792089237316195423570985008687907853269984665640564039457584007913129639936, [26, 32, 8, 42, 47, 48, 14, 21, 53]⟩,
  ⟨3347, 15177216512602745682753719718043750146051656700079505650343823908669197641295331360, 0, [3341, 8, 27, 29, 1]⟩,
  ⟨3348, 279968626768984506547200883826482077153234337830461781025691124380875939452451601111679055356634333184, 0, [2671, 2755, 7]⟩,
  ⟨3349, 15177100720513508366558296147058741640831508096457704795762878874546299521799815712, 0, [3346, 3347]⟩,
  ⟨3350, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 2239744817271098442151937364768426135644962026235980399023899007497768754277005755367713752198491930624, [552, 2339, 2386, 2467, 2697, 2711, 2716, 3259, 3297, 3345, 1535, 1941, 2466, 2693, 2704, 2709, 2999, 1475, 1484, 1894, 1916, 2195, 2197, 2200, 2352, 2357, 2361, 2402, 2678, 2924, 3348, 2, 3, 22, 376, 2328, 2695, 2870, 2988, 615, 679, 1305, 1312, 1914, 3340, 3349]⟩,
  ⟨3351, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 2295738360740593015180444392592010938614411447613182587812967339333575594598317447394741249674106613268490, [2339, 2711, 3297, 3345, 3350, 2497, 2704, 1395, 2352, 2357, 2993, 1237, 1239, 2787, 6, 468]⟩,
  ⟨3352, 71671831750732697157721409854359661092358257529967136934356610591167043787834593477666908178257327161344, 2239744750586688720866200844684588079875558546055111063975809906673075004211979526315123338578795429888, [2339, 2383, 2711, 2716, 3222, 3297, 3345, 3350, 506, 2495, 2693, 2704, 2888, 3292, 3351, 465, 2548, 25, 2924, 2200, 2319, 2490, 2509]⟩,
  ⟨3353, 71671831750732697157721409854359661092358257529967136934356610591167043787834593477666908178257327161344, 2239744750521503569623497289923997817846458444901464075378499946652718509832639324722696563980926713856, [2467, 2711, 2716, 3259, 3297, 3308, 3345, 3350, 3352, 2, 2402, 2709, 3261, 1475, 1661, 2344, 2490, 2894, 7, 572]⟩,
  ⟨3354, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 2239744750521503569623497289923997817846458444901464075378499946652718509832639324722696563980926713856, [2339, 2711, 2716, 3259, 3297, 3345, 3353, 2466, 2693, 2704, 2842, 2908, 3140, 1894, 2026, 2352, 2357, 2402, 2490, 2993, 2, 496, 772]⟩,
  ⟨3355, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 2239744808992584234328585910173462857949249179722812847165534084912493968100800153129513378269164994562, [2339, 2711, 3297, 3354, 2909, 2999, 3082, 1038, 1040, 2363, 2494, 2517, 2924, 2993, 7, 499, 554, 2687, 1043, 2017, 2018, 2222, 2678, 2911]⟩,
  ⟨3356, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 2239744742177804210557442280568444278121645497234649534922830639233386861932878904821637718281595912194, [2339, 2711, 3297, 1039, 1096, 2352, 2357, 2993]⟩,
  ⟨3357, 71671831750732697157721409854359661092358257529967136934356610591167043787834593477666908178257327161344, 2239744808992584234328585910173462857949249179722812847165534084912493968100800153129513378269164994560, [2383, 2711, 3297, 3354, 3355, 2693, 2704, 2709, 2999, 3356, 2494, 2924, 1779, 1784, 2091, 2105, 2328, 2678, 2694, 3, 81, 591, 2314, 2344, 2677]⟩,
  ⟨3358, 71671831749689734737838152978190216899892655911508785116799651230841339877765150403894103046878780194816, 66749594872528440074844428317798503581726835182107066608584787083394845581651414403496567376640, [2359, 2363, 2707, 2993, 2999, 7, 2365, 2423, 2894, 2922, 1213, 2344, 2587, 591, 1795]⟩,
  ⟨3359, 71671831750732697157721409854359661092358257529967136934356610591167043787834593477666908178257327161344, 2239744808927399083085882355412872595920149078569165858568224124892137473721459951537086603671296278528, [2339, 2366, 2697, 2711, 3259, 3297, 3354, 3357, 2, 2402, 2434, 2951, 2954, 2979, 2999, 3358, 1394, 1655, 2909, 417, 422, 2693, 2709, 3140, 3, 5, 518, 1094, 1180, 2587, 2677, 2702, 187, 591, 1793, 2344]⟩,
  ⟨3360, 215015495315818799086042899009415079017476471315860871674044352753369069877739817187209256542291848331264, 2239744742242989361800145835329034540150745598388296523520135024067443723656433722484496190051599777794, [2339, 2711, 3297, 3354, 2909, 3082, 1038, 1040, 2363, 2494, 2517, 2924, 2989, 2993, 7, 499, 1531, 2687]⟩,
  ⟨3361, 71671831750732697157721409854359661092358257529967136934356610591167043787834593477666908178257327161344, 2239744742242989361800145835329034540150745598388296523520135024067443723656433722484496190051599777792, [2339, 2383, 2711, 3354, 3359, 3360, 2495, 2693, 2704, 3292, 2494, 2517, 2924, 2989, 932, 1968, 2678, 2899, 3]⟩,
  ⟨3362, 71671831750732697157721409854359661092358257529967136934356610591167043787834593477666908178257327161344, 2239744742177804210557442280568444278121645497234649534922825064047087229277093520892069485822475239424, [2339, 2711, 3259, 3297, 3354, 3359, 3361, 2, 2402, 2434, 2951, 1572, 1655, 2362, 2363, 2490, 2993, 6, 7, 2365, 2687, 1232, 1526, 2678, 2906, 2915, 5, 549, 775]⟩,
  ⟨3363, 71671831750732697157721409854359661092358257529967136934356610591167043787834593477666908178257327161344, 2239744742177804210557442280568444278121645497234649534922825064047087229277093520892069415453731061760, [2711, 3259, 3297, 3354, 3359, 3361, 3362, 2, 2402, 2909, 2951, 422, 2693, 2709, 5, 2989, 777, 916, 2678, 2988, 3]⟩,
  ⟨3364, 15541351137805832567355695254588151253504630121749841899585846496738513811091486670848, 7588550360256754183279148073529370729071901715047420004889892225542594864082845696, [42, 49, 50, 14, 23, 54]⟩,
  ⟨3365, 137438953472, 3794275180128377091639574036764685364535950857523710002444946112771297432041422848, [33, 34, 35, 4]⟩,
  ⟨3366, 1361764803244104960018924906585614121097960462318666917219193373385985457677537854791573515909137126391808, 2239744808992584234328585910173462857949249179722812847165534084912493968100800153129513378269164994560, [2339, 2695, 2697, 2711, 3257, 3297, 3354, 3363, 506, 2842, 2888, 2908, 2909, 2999, 1655, 1894, 2363, 2548, 2993, 3365, 7, 499, 1005, 2379, 2687, 1035, 1042, 2361, 2671, 1585, 1594, 3340, 8, 41, 3364]⟩,
  ⟨3367, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 2239744808992584234328585910173462857949249179722812847165534084912493968100800153129513378269164994560, [2339, 2697, 2711, 3257, 3297, 3363, 3366, 2448, 2888, 2924, 2926, 2999, 1181, 2063, 2090, 2687, 2694, 22, 81, 446, 2081, 2361, 2422, 24, 364, 1197]⟩
]

private def k5L4Steps_13 : List K5RupStep := [
  ⟨3368, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 2239744808927399083085882355412872595920149078569165858568224124892137473721459951537086603671296278528, [2339, 2711, 3259, 3297, 3354, 3363, 3367, 2, 2402, 2434, 2909, 2926, 2999, 1179, 1655, 2352, 2357, 2993]⟩,
  ⟨3369, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 2239744808927399083085882355412872595920149078569165858568224124892137473721459951537086603671296278528, [2339, 2697, 2711, 3257, 3259, 3297, 3354, 3363, 3368, 2466, 2693, 2704, 2842, 2908, 2926, 2999, 3140, 1169, 1894, 2080, 2083, 2091, 2352, 2357, 2361, 2402, 2924, 2993, 3348, 3365, 2, 22, 1937, 2328, 2695, 2888, 470, 615, 1655, 25, 422, 2497, 5, 382, 494, 1584, 1593, 1633, 3340, 8, 41, 42, 47, 48, 14, 21, 53]⟩,
  ⟨3370, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 2239744742177804210557442280568444278121645497234649534922825064047087229277093520892069415453731061760, [2339, 2711, 3259, 3297, 3354, 3363, 3369, 2842, 2909, 2926, 3082, 773, 2495, 2, 495, 2402, 2434, 2490, 1179, 1655, 2352, 2357, 2993]⟩,
  ⟨3371, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 2239744742177804210557442280568444278121645497234649534922825064047087229277093520892069415453731061760, [2339, 2711, 3259, 3297, 3363, 3369, 3370, 2466, 2693, 2704, 2842, 3140, 2402, 2, 2495, 2902, 149, 772, 927, 2357, 2993]⟩,
  ⟨3372, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 2239744817336283593394640919529016397674062127389627387598373004434829890559413381448948604614236700672, [2339, 2366, 2386, 2697, 2711, 2716, 3257, 3297, 3371, 2332, 2503, 2702, 2888, 2999, 3082, 674, 682, 1477, 2188, 2402, 2466, 2678, 2686, 2703, 2705, 3083, 22, 372, 446, 465, 698, 2527, 24]⟩,
  ⟨3373, 542340458339293575608110980082112841598342945129618867369366033236110477248990764795005205741568, 66814780023771143629605018579827603682880494143325789583361849502360335395034338199493828149248, [2494, 2924, 2999, 1777, 1782, 2090, 2100, 2104, 2328, 2466, 2678, 2694, 3, 81, 591, 2315, 2344, 2677]⟩,
  ⟨3374, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 2239744808992584234328585910173462857949249179722812847142698121829198610003867577618321456087041048576, [2339, 2711, 3297, 3371, 3372, 2332, 2702, 2909, 2999, 3082, 3373, 1047, 2383, 2842, 2926, 799, 1172, 2090, 2328, 2924, 496, 2695, 2698, 3085, 1656]⟩,
  ⟨3375, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 2239744808927399083085882355412872595920149078569165858545388161808842115624527376025894681489172332544, [2339, 2366, 2711, 3259, 3297, 3371, 3374, 2, 2332, 2402, 2434, 2702, 2951, 2954, 2999, 3082, 1217, 1232, 1508, 1520, 1715, 2467, 2678, 2909, 2911, 3358, 799, 1656, 3085, 495]⟩,
  ⟨3376, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 2239744808927399083085882355412872595920149078569165858545388161808842115624527376025894681489172332544, [2711, 3259, 3297, 3371, 3375, 2332, 2702, 2704, 2709, 2999, 1781, 2099, 2216, 2402, 2466, 2467, 2686, 2, 1098, 3373]⟩,
  ⟨3377, 66749594872528440074844428317798503581334516323645399060845050244444366430654240560254419992576, 2293498615990071511610820895302086940796564989168281123737588839386922876088484808070018553110125686554624, [467, 468, 6]⟩,
  ⟨3378, 2293498616524068270591048415900842367338953017818957254326752031873683278044039739515187914128640551419904, 8343699359066055009355553539724812948059145371538755445102074044092174566627521385205589868544, [465, 2716, 25, 466, 2490, 2924, 2199]⟩,
  ⟨3379, 34996612342882043545920709233736802032182942904938311791403877308011447986487890576730904790455812096, 65185151242703554760590262029100101545977819680391916313374166079915612603167955456150732800, [2495, 799, 2842, 2383, 3083, 1250, 3377, 3378, 2494, 2517, 2899, 2924, 2989, 3, 1967, 2678]⟩,
  ⟨3380, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 2239744750521503569623497289923997817846458444901464075355663983569423151735706749211504641798802768128, [2339, 2467, 2711, 2716, 3297, 3308, 3371, 2332, 2702, 3267, 1477, 1663, 2344, 2490, 2894, 7, 572]⟩,
  ⟨3381, 610133015631705272559124852592376946798135813270821225790536787390624286905114610236051182059520, 392330831083080562496442763536628762796898740278021587456, [1232, 1526, 2678, 2906, 3, 5, 2988, 2989, 786]⟩,
  ⟨3382, 533996758980227520598755426542388028650676130589163192486760401955554931445160142009340149104640, 392330831083081956293017671700575108779286347569732551168, [2490, 2509, 1742, 1809, 1819, 2700, 2707, 2887]⟩,
  ⟨3383, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115776, [2339, 2711, 3259, 3297, 3371, 3376, 2332, 2702, 3082, 3379, 2, 2402, 2434, 2951, 3380, 2909, 3382, 1217, 2466, 3381]⟩,
  ⟨3384, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493546485022720, [2711, 3297, 3371, 3383, 2332, 2702, 2704, 2032, 2216, 2466, 2490, 2710]⟩,
  ⟨3385, 75093294231594495084199981857523316529001330864101073943450681524999912234475644336744760868864, 65185151242703554760590262029100101545977820045771507035824620122675556497959928280622563328, [2495, 929, 2842, 2899, 3, 489, 1098, 2517, 2678, 2989, 1965]⟩,
  ⟨3386, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115776, [2711, 3259, 3297, 3371, 3376, 3383, 3384, 2332, 2467, 2693, 2702, 2704, 2709, 3385, 2, 2402, 3140, 1781, 2466, 2490, 2710]⟩,
  ⟨3387, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 75158479382837198638960572119552416630547308683781464465967480782915881198864965348021023801344, [552, 2386, 2467, 3257, 3331, 3386, 1540, 1546, 1547, 1944, 1948, 2227, 2230, 2231, 2328, 2466, 2482, 2678, 2888, 2924, 3, 451, 615, 2695, 2988, 24, 419, 689, 1310, 1316, 1917, 3342]⟩,
  ⟨3388, 2239744743220766630440699156737888470587247115693001352456948461289495781249604170859705886837506572288, 8343699359066055009356436963257202139831606189206046341863545022503983613309701462426724085760, [2716, 697, 704, 2569, 2919, 3]⟩,
  ⟨3389, 215015495250112166633397715810740094892143569352984707167955913052849723543364893982043067747640182571008, 35835915950003346751756275128055680569498744585909370411121045481975003316358760137673302925870467383296, [372, 2385, 2386, 2716, 3331, 3386, 2416, 2449, 2482, 2999, 3388, 2725, 2695, 1383, 1391, 2485, 2814, 19, 269, 690, 2569, 3, 275, 699, 701, 364, 369, 24, 25, 414]⟩,
  ⟨3390, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 35835915950003346751756275128055680569498744585909370411121045481975003316358760137673302925870467383296, [2716, 3331, 3386, 3389, 2416, 2908, 2999, 656, 1893, 2422, 2814]⟩,
  ⟨3391, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 75158479382837198638960572119552416630547296711160051451210774858329731587074468326621631741952, [3387, 2687, 2702, 22, 2332, 3390]⟩,
  ⟨3392, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 75093294231594495084199981857523316529393649722562741491190418363950391385482041552023763025920, [2716, 3259, 3331, 3386, 3391, 2, 2402, 2434, 2482, 2498, 2629, 2954, 2999, 672, 690, 1474, 1477, 1479, 1480, 1481, 2346, 2352, 2357, 2466, 2540, 2569, 2702, 3, 15, 22, 117, 376, 1383, 1391, 2485, 2814, 19, 258, 263, 275, 703, 24, 25, 414]⟩,
  ⟨3393, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 75093294231594495084199981857523316529393649722562741491190418363950391385482041552023763025920, [552, 2716, 3259, 3331, 3386, 3392, 2482, 2498, 2501, 2593, 2704, 2709, 2999, 1475, 1907, 1918, 2194, 2197, 2198, 2201, 2346, 2352, 2357, 2402, 2466, 2540, 2569, 2587, 2702, 2, 3, 15, 22, 117, 376, 487, 2554, 2695, 2988, 805, 1391, 2422, 2814]⟩,
  ⟨3394, 215015495315818799086042899009415079017476471315860871674044352753369069877739817187209256542291848331264, 65185151242703554760590262029100101545965847081813470843388691426751928110015912058994819072, [2495, 3257, 3331, 3386, 506, 2482, 2533, 2888, 2917, 3082, 2383, 2548, 2842, 2913, 483, 629, 757, 766, 797, 2352, 2357, 2370, 2619, 2814, 3348, 22, 372, 612, 1741, 2527, 2725, 24, 25, 413]⟩,
  ⟨3395, 215015495315818799086042899009415079017476471315860871674044352753369069877739817187209256542291848331264, 65185151242703554760590262029100101545965847058977507760093333329819352598823989876870873088, [2495, 3257, 3331, 3386, 3394, 506, 2332, 2533, 2702, 2888, 3082, 799, 2548, 2842, 2383, 2638, 2658, 1047]⟩,
  ⟨3396, 97777726864055332140885393043650151730470482895964940030534741569010302388640161896803074048, 0, [2, 2442, 3258]⟩,
  ⟨3397, 4096, 4479489484355608421114884561136888556243290994469299069799978201927583742360321890761754986543214231552, [2458, 3259]⟩,
  ⟨3398, 0, 8544013328834883033134847414940237558511971736415208389748186787783258243324154626866446216462336, [506, 3258]⟩,
  ⟨3399, 34175792574734561318320347298712833833643272357706444319152665725155515612490248800367393390985216, 65185151242703554760590262029100101153646988597309960020356494379340201592426774597868716032, [2888, 3258]⟩,
  ⟨3400, 215015495315818799086042899009415079017476471315860871674044352753369069877739817187209256542291848331264, 8343699359066055009355553539724812947666814540478510845688926638652478379341819070709319631616, [2467, 3331, 3386, 2482, 2498, 2533, 2987, 427, 3070, 24, 1749, 1772, 1783, 2485, 2814, 3001, 19, 296]⟩,
  ⟨3401, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 8343699359066055009355553539724812948059133398917342430345368119506024954837024363806197809152, [2716, 3331, 3386, 3393, 3395, 3396, 2402, 2434, 2498, 2951, 2954, 3400, 2332, 2702, 1066, 1477, 2466, 2490, 2509, 2705, 2895]⟩,
  ⟨3402, 71671831816439329610366593053034645217691159492843301440445050291686390122209516682833096972908992921600, 65185151242703554760590262029100102722922422466816114062599208278189381129207558170879197184, [2495, 3331, 3386, 3398, 3399, 2498, 2917, 2383, 2842, 2913, 483, 804, 935, 2497, 2540, 25]⟩,
  ⟨3403, 71671831816439329610366593053034645217691159492843301440445050291686390122209516682833096972908992921600, 65185151242703554760590262029100103115241281271028683238066051338442548733051768272117039104, [3331, 3386, 3398, 3399, 3402, 2332, 2498, 2503, 2548, 1515, 1821, 2490, 2509]⟩,
  ⟨3404, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 8343699359066055009355553539724812948059133398917342430345368119506024954837024363806197809152, [2467, 2716, 3308, 3331, 3393, 3401, 2593, 2704, 2709, 3403, 3396, 2402, 1475, 1611, 1661, 2344, 2490, 2894, 7, 572]⟩,
  ⟨3405, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 75158479382837198638960572119552416630154977852721219866554333377476185011579263033524753530880, [552, 2716, 3331, 3386, 3390, 3393, 3399, 22, 2365, 2379, 2449, 2482, 2999, 1906, 2179, 2180, 2466, 446, 483, 24, 2527, 3262, 686, 697, 702, 2350, 2569, 3, 92, 275, 2414, 2814, 2988, 13, 1392, 2361, 2695, 81, 1936]⟩,
  ⟨3406, 143343663499379469475676305956381317223317701015182361882349673920940593497478738313855220372483501719552, 273406340597876490546562778389702670669146178864644709909262608127541599330016902815779416669421568, [2208, 2209, 451, 487, 2527, 24]⟩,
  ⟨3407, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 75158479382837198638960572119552416630154977852698383903471038019379252436068071111342629584896, [2467, 2716, 3331, 3386, 3393, 3405, 2332, 2449, 2498, 2503, 2999, 3086, 675, 684, 1487, 2350, 2466, 2670, 2678, 2705, 3, 92, 695, 696, 697, 2587, 3406, 13, 72, 22, 364, 369, 24, 25, 414]⟩,
  ⟨3408, 143343663499379469475676305956381317223317701015182361882349673920940593497478738313855220372483501719552, 273406340597876490546562778389702670669146178861651577391972002246418549725189466383446248945352704, [2205, 2584, 451, 487, 2527, 24]⟩,
  ⟨3409, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 75093294231594495084199981857523316529001330864101073943450681524999912234475644336744760868864, [2467, 2716, 3331, 3386, 3393, 3407, 2404, 2482, 2498, 2999, 3396, 2402, 2434, 2629, 2951, 2954, 639, 673, 680, 690, 2350, 2466, 2569, 2587, 2705, 3, 92, 2332, 2870, 2919, 13, 615, 704, 3408, 72, 22, 376, 1309, 1325, 1391, 2392, 2814, 3348, 19, 248, 612, 1001, 20, 335]⟩,
  ⟨3410, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 75093294231594495084199981857523316529001330864101073943450681524999912234475644336744760868864, [552, 2716, 3331, 3386, 3409, 2482, 2498, 2501, 2593, 2693, 2704, 2709, 2999, 1476, 1485, 1908, 1918, 2185, 2201, 2402, 2466, 2540, 2569, 2686, 2705, 3396, 3399, 3, 483, 2332, 2554, 2695, 2726, 2988, 25, 805, 2422, 2497, 2814, 1391, 2361, 2385, 22, 129, 1393]⟩,
  ⟨3411, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 8408884510308758564116143801753913048820461529075820805709283133031818883165700748964481990656, [3331, 3386, 3398, 3399, 3404, 3410, 2404, 2482, 2495, 2917, 2383, 2842, 757, 766, 2336, 2814, 19, 20, 248]⟩,
  ⟨3412, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 8408884510308758564116143801753913048820461529052984842625987774934886005423053923125064368130, [3331, 3386, 3398, 3399, 3410, 2482, 2533, 2548, 2638, 2658, 730, 731, 2362, 2690, 6]⟩,
  ⟨3413, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 8408884510308758564116143801753913048820461529052984842625987774934886005423053923125064368128, [2716, 3331, 3386, 3398, 3399, 3404, 3410, 3412, 2383, 2404, 2449, 2482, 2495, 2498, 2548, 2842, 2908, 3082, 3411, 619, 2332, 2335, 2503, 2504, 3086, 237, 651, 791, 1065, 2344, 2357, 2490, 2526, 2670, 2695, 17, 22, 387, 572, 1166, 7, 230, 421, 1730, 24, 364]⟩,
  ⟨3414, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 274945017856, [3331, 3386, 2498, 2895, 746, 2490, 2509]⟩,
  ⟨3415, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 8343699359066055009355553539724812947666814540455674882605631280555545803830627148527195652096, [2467, 2716, 3331, 3386, 3404, 3410, 3413, 2482, 2498, 3396, 2402, 2434, 2951, 2954, 3400, 3414, 2332, 2335, 2705, 2908, 3086, 218, 637, 1056, 1059, 2357, 2490, 17, 22, 198, 387, 1249, 24, 421]⟩,
  ⟨3416, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 8408884510308758564116143801753913048820461529052984842625987774934886005423053923125064368128, [2467, 2716, 3331, 3386, 3398, 3399, 3410, 3415, 2498, 2548, 2593, 3402, 2332, 2503, 1486, 1821, 2490, 2509]⟩,
  ⟨3417, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 8343699359066055009355553539724812947666814540455674882605631280555545803830627148527195652096, [2467, 2716, 3308, 3331, 3386, 3415, 3416, 2498, 2709, 3396, 2402, 1476, 1613, 1662, 2344, 2490, 2894, 7, 572]⟩,
  ⟨3418, 215015495250112166633397715810740094892143569352984707167955913052849723543364893982043067747640182571008, 66814780023771143629605018579827603682488163312265544983948702096920639207748635884997557878784, [2383, 3331, 3386, 3398, 3399, 3417, 2449, 2482, 2498, 2548, 2909, 2999, 3082, 941, 946, 952, 959, 1020, 1028, 1036, 2485, 2492, 2638, 2814, 3348, 19, 65, 269, 306, 307, 341, 2355, 2392, 2929, 11, 20, 171, 248, 591, 2344, 2569, 3229, 3, 275, 662, 1045, 1258, 2357, 2672, 22, 24, 364]⟩,
  ⟨3419, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 17917958004237213708230681874152572804800767660757678449927125339398773905312405921802053046449416962048, [2379, 2687, 3331, 3386, 3393, 3398, 3399, 3418, 2482, 2548, 2842, 2908, 2909, 2926, 2999, 3082, 1895, 1938, 2088, 2090, 2924, 3365, 470, 2695, 25, 1587, 1595, 2497, 3340, 8, 41, 2012, 3364]⟩,
  ⟨3420, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 65185151242703554760590262029100101153646988620145923103651852476272777103623270748372631552, [3331, 3386, 3398, 3399, 2482, 2498, 2548, 1587, 1603, 1646, 1653, 2485, 2814, 3340, 19, 269, 676, 3365, 8, 36, 37, 45, 46, 12, 18, 51]⟩,
  ⟨3421, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 66814780023771143629605018579827603682880482170727212531688438935871118358755033100276560035840, [3331, 3386, 3393, 3398, 3399, 3418, 3419, 22, 372, 2449, 2466, 2482, 2548, 2908, 2909, 2999, 3420, 2695, 2725, 368, 667, 1842, 1852, 1869, 3340, 3365, 8, 36, 37, 45, 46, 12, 18, 51]⟩,
  ⟨3422, 216135367620158106318793180074854872838738790484712955551695618433964862924687447833280266961826095300608, 17918231343763031560950084807325943927643833124056057930777313142492030836974690828407755635282495406080, [2365, 2379, 2075, 2082, 2084, 2361, 2414, 258, 451, 24]⟩,
  ⟨3423, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 66814780023771143629605018579827603682488163312265544983948702096920639207748635884997557878784, [3331, 3386, 3398, 3399, 3417, 3418, 3421, 2404, 2449, 2466, 2482, 2498, 2548, 2908, 2909, 2926, 2999, 3420, 2695, 2725, 2924, 670, 1171, 1183, 2092, 2328, 2694, 3365, 81, 3422, 22, 372, 1842, 1852, 1869, 3340, 8, 36, 37, 45, 46, 12, 18, 51]⟩,
  ⟨3424, 215015495250112166633397715810740094892143569352984707167955913052849723543364893982043067747640182571008, 66814780023771143629605018579827603682488163312242709020865406738823706632237443962815433932800, [2383, 3331, 3386, 3398, 3399, 3417, 3423, 2332, 2335, 2449, 2482, 2498, 2503, 2548, 2705, 2909, 952, 2504, 2638, 237, 341, 2344, 17, 20, 119, 15, 2333, 1024, 2375, 591, 806, 1252, 1805, 2670, 2678, 2695, 2906, 3, 5, 221, 329, 817]⟩,
  ⟨3425, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 66814780023771143629605018579827603682488163312242709020865406738823706632237443962815433932800, [3331, 3386, 3398, 3399, 3417, 3423, 3424, 2332, 2482, 2498, 2503, 2548, 2908, 2909, 2926, 2999, 651, 1196, 2670, 2695, 3365, 1587, 1595, 1599, 3340, 8, 41, 42, 43, 44, 14, 16, 52]⟩,
  ⟨3426, 71671831750732697157721409854359661092358257529967136934356610591167043787834593477666908178257327161344, 66814780023771143629605018579827603682880482170727212531688438935871118358755033241014048391168, [2383, 3331, 3386, 3393, 3398, 3399, 3425, 2482, 2498, 2548, 2704, 953, 1021, 1037, 1096, 2352, 2357, 2485, 2492, 2814, 2993, 19, 22, 269, 372, 1031, 2336, 2920, 20, 328, 329, 3]⟩,
  ⟨3427, 0, 1146749308061850535829181591280648488978110149690215416902572616248072747056071307981768114931964642852864, [2924, 1780, 1786, 2092, 2102, 2106, 2328, 2466, 2678, 2694, 3, 81, 591, 2316, 2344, 2677]⟩,
  ⟨3428, 71671831750732697157721409854359661092358257529967136934356610591167043787834593477666908178257327161344, 66814780023771143629605018579827603682488163312265544983948702096920639207748635884997557878784, [2383, 3331, 3386, 3398, 3399, 3417, 3425, 2482, 2498, 2548, 2593, 2999, 3427, 2494, 3426, 1037, 2404, 2814, 3348, 19, 248, 725, 20, 341]⟩,
  ⟨3429, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 66814780023771143629605018579827603682488163312265544983948702096920639207748635884997557878784, [3331, 3386, 3399, 3417, 3425, 3428, 2466, 2482, 2498, 2501, 2593, 2693, 2704, 2709, 2926, 2999, 3427, 1182, 1193, 2064, 2402, 2692, 2695, 3420, 422, 483, 2554, 5, 25, 494, 1197, 2422, 2497, 2814, 1651, 2361, 382, 1654, 2357, 22]⟩,
  ⟨3430, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 66814780023771143629605018579827603682488163312242709020865406738823706632237443962815433932800, [3331, 3386, 3398, 3399, 3417, 3425, 3429, 2332, 2449, 2482, 2498, 2501, 2503, 2548, 2593, 2999, 3427, 1229, 1244, 2466, 2494, 2678, 2705, 3, 490, 953, 2504, 2587, 591, 1255, 2344]⟩,
  ⟨3431, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 65185151242703554760590262029100101153646988620145923103651852476272777103618696779992662016, [3331, 3386, 3398, 3399, 3430, 2482, 2495, 2548, 2917, 2383, 2466, 2842, 2913, 483, 616, 623, 743, 766, 2485, 2554, 2814, 19, 65, 269, 2392, 2344, 1406, 2501, 3082, 3395, 248, 757, 2336, 20]⟩,
  ⟨3432, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 65185151242703554760590262029100101153646988597309960020356494379340201592426774597868716032, [3331, 3386, 3398, 3399, 3417, 3430, 3431, 2332, 2335, 2482, 2495, 2498, 2503, 2533, 2548, 2909, 3082, 3395, 2638, 3086, 2383, 2466, 2842, 619, 791, 2357, 2504, 22, 2344, 2347, 1404, 1467, 2670, 2695]⟩,
  ⟨3433, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 65185151242703554760590262029100101153646988597309960020356494379340201592426774597868716032, [3331, 3386, 3398, 3399, 3417, 3430, 3431, 3432, 2332, 2498, 2503, 2548, 2593, 1412, 1677, 1821, 2509, 2678, 2906, 5, 6, 549, 800, 913, 2466, 2988, 3]⟩,
  ⟨3434, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 66749594872528440074844428317798503581334516323668235023928345602541299006156209110399689162752, [3331, 3386, 3417, 3433, 2482, 2498, 2909, 2999, 3396, 2402, 2434, 2951, 2954, 2987, 341, 1636, 1646, 1649, 1653, 2485, 2814, 19, 20, 248, 296, 297, 306, 307, 2922, 9, 11, 591, 2344, 1536, 1802, 2696, 2906, 5]⟩,
  ⟨3435, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 66749594872528440074844428317798503581334516323645399060845050244444366430645017188217565216768, [2366, 3331, 3386, 3417, 3433, 3434, 2332, 2335, 2482, 2498, 2702, 2999, 3323, 3396, 2402, 2434, 2707, 2954, 2929, 2705, 2926, 218, 1185, 1188, 3086, 17, 198, 1176, 2357, 22, 24, 421, 1046, 381, 382, 5]⟩,
  ⟨3436, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 66749594872528440074844428317798503581334516323645399060845050244444366430645017188217565216768, [3331, 3386, 3433, 3435, 2498, 2693, 2709, 2999, 3396, 2402, 2951, 1182, 1214, 1238, 2466, 2678, 3, 2587, 2677, 591, 1798, 2344]⟩,
  ⟨3437, 215015495250112166633397715810740094892143569352984707167955913052849723543364893982043067747640182571008, 0, [3331, 3386, 3417, 3433, 3436, 2482, 2498, 2533, 2909, 3396, 2402, 2434, 2954, 2987, 2332, 2335, 2702, 2705, 2895, 3093, 488, 2509, 3085, 3, 6, 1534, 2347, 2380, 2988, 22, 779, 2357, 2906, 5, 549, 768]⟩,
  ⟨3438, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 4503599627370496, [3331, 3386, 3417, 3433, 3436, 3437, 2482, 2498, 2533, 2909, 2926, 3396, 2402, 2434, 2987, 1188, 2332, 2335, 2688, 2702, 17, 198, 1185, 3086, 24, 421, 1176, 1249, 2347, 2357, 22]⟩,
  ⟨3439, 215015495249069204213514458934570650699677967734526355350398953692524019633295450756564239354074283114496, 0, [3331, 3386, 3417, 3433, 3438, 2482, 2490, 2909, 3396, 2362, 2434, 1467, 1482, 1488, 1516, 1530, 1534, 2344, 2361, 2369, 2392, 2485]⟩,
  ⟨3440, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 34359738368, [3331, 3386, 3433, 3439, 2498, 2693, 2709, 3396, 2402, 2951, 778, 910, 923, 2466, 2678, 2988, 3]⟩,
  ⟨3441, 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704832, 0, [3331, 3386, 3417, 3433, 3436, 3439, 3440, 2498, 2693, 2890, 2989, 3396, 5, 6, 2380, 2906, 2951, 1529]⟩,
  ⟨3442, 2305843009213693952, 0, [2341, 3441]⟩,
  ⟨3443, 536870912, 0, [2389, 3441]⟩,
  ⟨3444, 6739986666787659948666753771754907668409286105635143120275902562304, 0, [2440, 2501, 3439]⟩,
  ⟨3445, 35184372088832, 0, [2734, 3441]⟩,
  ⟨3446, 42535295865117307932921825928971026432, 0, [2398, 2431, 3441]⟩,
  ⟨3447, 2239745277217525610668219755493315012975275766369131941620140948049897736804535616019843392578028306432, 22835963083295358096932575511191922182123945984, [3441, 3014, 3136, 2434, 2686]⟩
]

private def k5L4Steps_14 : List K5RupStep := [
  ⟨3448, 143343664034419190875787083431305304534638942092152052640319454308768785621154675175015125468689276600320, 22835963083295358096932575511191922182123945984, [3082, 3446, 3447, 2339, 1386, 1868, 2434, 2686]⟩,
  ⟨3449, 2239744743220766630440699156737888470587247115693001352456948461289495781249604170859705886837506572288, 590313825306970947584, [3444, 1422, 1441, 2402, 2449, 3396]⟩,
  ⟨3450, 143343663500422431895559562832549877992250913441475922051156261822008383665599743729854987962948754866176, 22835963083295358096932575511209936580633427968, [3442, 3446, 3448, 2359, 2699, 2277, 2339, 3449, 3308, 2909, 3032, 2388, 2434, 2686]⟩,
  ⟨3451, 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456512, 8343699359066055009355553539724812947666814540455674882605631280555545803830640659326144872448, [2716, 3417, 3444, 693, 695, 1920, 2452, 2954, 3396, 3397, 3399, 20, 2339, 2777]⟩,
  ⟨3452, 535039721400110777474924870734853630269134482406720151847086105865624374670638965899306421190656, 2239744742177804210557442280568444278121645497234649534899989100966450327171731079358140081418205659136, [2339, 3386, 3442, 3129, 2686, 2434, 1524, 1549, 1558, 1573, 2361, 2671, 2794, 2840]⟩,
  ⟨3453, 535039721400110777474924870734853630269134482406720151847086105865624374670638965899306421190656, 2658455991570133977262588146598543360, [3442, 3452, 2482, 759, 1525, 2434, 2686]⟩,
  ⟨3454, 143343664034419190875787083431305304534638942092152052640319454308768785621154675175015125468689276600320, 66749594872528440074844428317798503581334516323645399060845050244444366430645017188217565216768, [2386, 2999, 3082, 3436, 3448, 2332, 2335, 2705, 2883, 3451, 3453, 2909]⟩,
  ⟨3455, 143343663500422431895559562832549877992250913441475922051156261822008383665599743729854987962948754866176, 66749594872528440074844428317798503581334516323645399060845050244444366430645017188217565216768, [2366, 2386, 3436, 3442, 3444, 3450, 3454, 577, 2332, 2335, 2359, 2699, 2705, 2883, 3451, 1159, 2909, 2954, 3121, 3396, 2383]⟩,
  ⟨3456, 143343664033376228455903826555135860342173340473693700822762494948443081711085231949536297075123377143808, 66749594872528440074844428317798503581334516323668235023928345602541299006156209110399689162752, [3082, 3436, 3442, 3446, 3448, 523, 2097, 2098, 2339, 2482, 2814, 2842, 2846, 3348, 1928, 2485, 2489, 2548, 2817, 1884]⟩,
  ⟨3457, 143343664033376228455903826555135860342173340473693700822762494948443081711085231949536297075123377143808, 66749594872528440074844428317798503581334516323645399060845050244444366430645017188217565216768, [3082, 3436, 3442, 3446, 3455, 3456, 2332, 2335, 2842, 2883, 3020, 2339, 2016, 2358, 2361, 3348, 19, 1910, 2485, 2504, 401, 1979]⟩,
  ⟨3458, 143343663499379469475676305956380433799785311823017570233599302461682679755530300504376159569382855409664, 66749594872528440074844428317798503581334516323645399060845050244444366430645017188217565216768, [2366, 3444, 3446, 3455, 3457, 2359, 2466, 2908, 1108, 1131, 1136, 2058, 2402, 2452, 3396, 3397, 20, 271, 2339, 2766]⟩,
  ⟨3459, 1077380179739404353083035850816966471867477427536339019216452139101734851919629730553574138576896, 2239783189944450786938925390959155330059708345916075899915510140309439878404456796002968375169707409410, [2339, 2711, 3386, 3442, 401, 924, 1280, 2494, 2853, 2924, 2101, 2579, 2798]⟩,
  ⟨3460, 1071122405220104811826019185662172862156727316630997263054497915641318192566756760192453619744768, 2239744742177804210557442280568444278121645497234673480165651093560499078449392744473067961852142551040, [2339, 2467, 2711, 2880, 2889, 3386, 5, 402, 2175, 2548, 557, 9, 3459, 2686, 2879, 2951, 3, 1226, 2402, 2434, 2579, 2788, 2793]⟩,
  ⟨3461, 535039721400110777474924870734853630269134482406720151847086105865624374670638965899306421190656, 66749594872528440074844428317798503581334516323668235023928345602541299006156209110399689162752, [2366, 2999, 3442, 3446, 3447, 3448, 2339, 2693, 2202, 2277, 2707, 3460, 422, 922, 1572, 2434, 2686]⟩,
  ⟨3462, 34996554979948949966792519914306216424093927695588346158639059394296394167110489241169258665985703936, 2239744742242989361800145835329034540150745598388296523497299060986806821552308918758401765864563015680, [2383, 2705, 3386, 3442, 373, 859, 2494, 2725, 3244, 698]⟩,
  ⟨3463, 34996554979948949966792519914306216424093927695588346158639059394296394167110489241169258665985703936, 145583408241557273686233748236948878077906957320252219768499291562649130082702031281502849180374650585088, [2705, 2709, 2711, 3386, 3443, 3444, 2722, 2344, 2504, 3462, 3396, 323, 415, 783, 1358, 1410, 2402, 2755, 2865, 2906, 3, 5, 7, 554, 1006, 2677]⟩,
  ⟨3464, 2257242757362730084901734183910382981234885418806961592404029508746406685798744982076121140780886654976, 65185151242703554760590262029100101153646988597309960020356494379340277150299507711513985024, [2383, 2449, 3398, 3399, 3433, 3444, 3445, 861, 880, 2548, 2906, 5, 567, 950, 2834]⟩,
  ⟨3465, 535039721400110777474924870734853630269134482406720151847086105865624374670638965899306421190656, 66749594872528440074844428317798503581334516323645399060845050244444366430645017188217565216768, [2386, 2999, 3436, 3458, 3461, 2332, 2335, 2705, 2883, 3451, 3463, 2482, 3464, 3396, 2434, 2954, 3015]⟩,
  ⟨3466, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734144, 1042962419883256876169444192465601618458351817579795323408999268166375800990029322947278143488, [2842, 2908, 3441, 3442, 3446, 2109, 2110, 2339, 2482, 2814, 2846, 3348, 1928, 2485, 2489, 2548, 2817, 1884]⟩,
  ⟨3467, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734144, 66749594872528440074844428317798503581334516323645399060845050244444366430645017188217565216768, [2386, 2999, 3436, 3442, 3446, 3458, 3465, 3466, 2332, 2335, 2466, 2693, 2704, 2842, 2883, 2926, 3020, 2339, 2697, 2711, 3140, 1170, 2077, 2361, 2402, 3348, 3396, 3399, 511, 1910, 2805]⟩,
  ⟨3468, 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456512, 66814780023771143629605018579827603682488163312265544983948702096920639207748635884997557878784, [2366, 2383, 3442, 3444, 3446, 3450, 3467, 2359, 2699, 2704, 2164, 2275, 2277, 2339, 2449, 2814, 3154, 3308, 1463, 2517, 2669]⟩,
  ⟨3469, 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456512, 66749594872528440074844428317798503581334516323668235023928345602541299006156209110399689162752, [2366, 3443, 3446, 3450, 3467, 3468, 2359, 2709, 3396, 415, 632, 642, 658, 2275, 2402, 2814, 2906, 3308, 5, 280, 1710, 2414]⟩,
  ⟨3470, 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456512, 66749594872528440074844428317798503581334516323645399060845050244444366430645017188217565216768, [2366, 2386, 3436, 3442, 3444, 3458, 3467, 3469, 577, 2332, 2335, 2359, 2593, 2705, 3451, 1159, 1162, 1886, 1896, 2073, 2448, 2452, 2494, 2906, 2954, 3396, 3397, 3398, 3399, 5, 20, 567, 2383, 2548, 2805, 823]⟩,
  ⟨3471, 0, 66749594872528440074844428317798503581334516323645399060845050244444366430645017188217565216768, [2366, 3458, 3467, 3470, 2359, 2466, 2704, 2038, 2040, 2043, 2332, 2358, 2361, 2414]⟩,
  ⟨3472, 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456512, 145583408241557273686233748236948878077906957320252219768522127525729766984807394025268233488436213841920, [2339, 2693, 3442, 3446, 2202, 2305, 440, 3460, 422, 922, 1572, 2434, 2686]⟩,
  ⟨3473, 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456512, 22837356879870266260878921498195648723145457664, [3446, 1290, 1823, 2434, 2686]⟩,
  ⟨3474, 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456512, 2239744742177804210557442280568444278121645497234649534922825064047087229277093520892069415453731061760, [2339, 2711, 3386, 3442, 3446, 3470, 3473, 2529, 2672, 2787, 6, 24, 2693, 2704, 3472, 574, 2380, 2359, 3207, 2277, 2467, 2756, 3293, 924, 2686, 2794, 2951, 1738, 2445, 2768]⟩,
  ⟨3475, 2239744743220766630440699156737888470587247115693001352456948461289495781249604170859705886837506572288, 22835963083295358096932575511191922182123945984, [3443, 3447, 3470, 2533, 2943, 2434, 2686, 3298, 3396]⟩,
  ⟨3476, 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456512, 22835963083295358096932575511191922182123945984, [3474, 3475]⟩,
  ⟨3477, 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456512, 2239744750521503569623497289923997817846458444901464075355663983569423151735706749211509145398430138368, [2339, 2716, 3386, 3444, 3446, 3476, 1880, 2167, 2193, 2332, 2335, 2338, 2358, 2361, 2777, 2870, 2883, 2891, 3, 10, 17, 19, 239, 283, 327, 2033]⟩,
  ⟨3478, 34996554979948949966792519914306216424093927695588346158639059394296394167110489241169258665985703936, 2239744742177804210557442280568444278121645497234649534899989100966450327171730777126689610991795175424, [3463, 2909, 3082, 3453]⟩,
  ⟨3479, 535039721400110777474924870734853630269134482406720151847086105865624374670638965899306421190656, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380881996871234486272, [3386, 3476, 3477, 2332, 2335, 2883, 3478]⟩,
  ⟨3480, 535039721400110777474924870734853630269134482406720151847086105865624374670638965899306421190656, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115776, [3386, 3443, 3445, 3476, 3479, 2332, 2335, 2490, 2749, 572, 2733, 7, 2504, 237, 2344, 17, 230, 650, 1163, 2434, 2686]⟩,
  ⟨3481, 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456512, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877563640351293440, [3386, 3442, 3444, 3470, 3476, 3480, 2332, 2335, 2359, 2699, 2705, 2883, 3121, 2686, 2954, 1159, 1173, 1187, 1320, 2344, 2445, 2504, 2509, 2756, 2768]⟩,
  ⟨3482, 34996011596528190789960035633881941845650710894291398982812329702559247987190014771576210832368861184, 10141204804187018594145936605186, [3442, 635, 823, 2344, 2504]⟩,
  ⟨3483, 0, 1393796574908163946346572687851156244791296, [3444, 3446, 987, 2236, 2245, 2332, 2358, 2361, 2954, 3233]⟩,
  ⟨3484, 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456512, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115776, [2339, 2711, 3470, 3476, 3480, 3481, 2332, 2359, 2699, 2705, 3483, 2467, 2889, 2909, 314, 422, 2693, 2880, 3293, 5, 2548, 2989, 3482, 2686, 2879, 2951, 2954, 3, 883, 1319, 2344, 2677]⟩,
  ⟨3485, 8545023698679144938233636564001688610079853264738466694128502313446138016448837241872713181560832, 75557863725914323419136, [2686, 3396, 3399, 3442, 3470, 3484, 2548, 2659, 730]⟩,
  ⟨3486, 535039721400110777474924870734853630269134482406720151847086105865624374670638965899306421190656, 32592575621351777380295131014550050576823494298654980010178247189670100796213387298934358016, [2434, 2954, 3441, 3484, 3015]⟩,
  ⟨3487, 535039721400110777474924870734853630269134482406720151847086105865624374670638965899306421190656, 0, [3484, 3486, 2482, 3396, 3398, 3485]⟩,
  ⟨3488, 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456512, 0, [3441, 3443, 3470, 3476, 3484, 3487, 2332, 2335, 2533, 2699, 2943, 3210, 2434, 2686]⟩,
  ⟨3489, 8388608, 0, [2466, 3488]⟩,
  ⟨3490, 262144, 0, [2842, 3488]⟩,
  ⟨3491, 4194304, 0, [2908, 3488]⟩,
  ⟨3492, 2097152, 0, [2926, 3488]⟩,
  ⟨3493, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734144, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115784, [2339, 3386, 3446, 3490, 755, 909, 911, 2332, 2335, 2358, 2361, 2605, 2883, 7, 19, 395, 715, 2485]⟩,
  ⟨3494, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734144, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115776, [2339, 2697, 3386, 3444, 3446, 3467, 3484, 3492, 3493, 2495, 3396, 323, 495, 2402, 2490, 6, 1175, 2074, 2332, 2335, 2338, 2358, 2361, 2883, 17, 19, 226, 278, 1293]⟩,
  ⟨3495, 0, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115776, [2339, 3386, 3444, 3446, 3471, 3484, 3490, 3491, 3494, 396, 2359, 2766, 278, 2130, 2133, 2332, 2335, 2338, 2485, 2883, 17, 715, 1921, 2495, 2787, 3396, 6, 226, 323, 1195]⟩,
  ⟨3496, 1152921504606846976, 0, [3471, 3495, 2533]⟩,
  ⟨3497, 0, 65185151242703554760590262029100101153646988597309960020356494379340201592426774597868716032, [3399, 3433, 3488, 3495, 3496, 2729, 2817]⟩,
  ⟨3498, 256, 0, [2402, 3396, 3497]⟩,
  ⟨3499, 32768, 0, [2434, 3396, 3497]⟩,
  ⟨3500, 0, 1237940039285380274899124224, [3443, 3496, 3499, 2728]⟩,
  ⟨3501, 0, 34175792574734561318320347298712833833643272357706444319152665725155515612490248800367393390985216, [3441, 3488, 3495, 3500, 2817]⟩,
  ⟨3502, 4271974071841820164790043412339104229205409044713305539894083215644439451561281100045924173873152, 0, [3441, 3500, 3501, 2844]⟩,
  ⟨3503, 77371252455336267181195264, 0, [2344, 3502]⟩,
  ⟨3504, 0, 139984046386112763159840142535527767382602843577165595931249318810236991948760059086304843329475444736, [3500, 3502, 237]⟩,
  ⟨3505, 0, 205688069665150755269371147819668813122841983204197482918576128, [3444, 3489, 3498, 3503, 1401]⟩,
  ⟨3506, 0, 730750818665451459101842416358141509827966271488, [3444, 3489, 3498, 3503, 1399]⟩,
  ⟨3507, 0, 2361183241434822606848, [3443, 3496, 3499, 3503, 1137]⟩,
  ⟨3508, 0, 75557863725914323419136, [3442, 3490, 3495, 3501, 3504, 3505, 3506, 2554, 2847, 144]⟩,
  ⟨3509, 0, 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734144, [2699, 3507]⟩,
  ⟨3510, 0, 0, [3495, 3508, 3509, 2482]⟩
]

private def k5L4Steps : List K5RupStep :=
  k5L4Steps_0 ++ k5L4Steps_1 ++ k5L4Steps_2 ++ k5L4Steps_3 ++ k5L4Steps_4 ++ k5L4Steps_5 ++ k5L4Steps_6 ++ k5L4Steps_7 ++ k5L4Steps_8 ++ k5L4Steps_9 ++ k5L4Steps_10 ++ k5L4Steps_11 ++ k5L4Steps_12 ++ k5L4Steps_13 ++ k5L4Steps_14

private theorem k5L4_checked :
    k5CheckCoreBitRup 12 k5L4Clauses k5L4Steps = true := by
  decide +kernel

theorem antipodal_five_four_hasRedNM (r₀ r₈ : Fin 16 → Fin 3) :
    HasRedNM (antipodalForcedRed r₀ r₈) 5 :=
  antipodal_five_four_of_bitRup k5L4Clauses k5L4Steps k5L4_checked r₀ r₈

theorem upper_bound_five_four : UpperBound 5 4 := by
  have hb : ramseyBound 5 4 = 16 := by decide
  unfold UpperBound
  rw [hb]
  intro G
  classical
  by_cases hblue : HasBlueMP G 4
  · exact Or.inr hblue
  · left
    obtain ⟨r, hr⟩ := exists_rank_certificate G (by decide) hblue
    have hle : antipodalForcedRed (r ⟨0, by decide⟩) (r ⟨8, by decide⟩) ≤ G :=
      twoCutForcedRed_le_of_rankCertificate hr ⟨0, by decide⟩ ⟨8, by decide⟩
    exact (antipodal_five_four_hasRedNM (r ⟨0, by decide⟩) (r ⟨8, by decide⟩)).mono hle

theorem exact_ramsey_five_four : IsExactRamseyNumber 5 4 16 := by
  have hb : ramseyBound 5 4 = 16 := by decide
  rw [← hb]
  exact isExactRamseyNumber_of_upperBound (by decide) (by decide) upper_bound_five_four

end CyclicRamsey
