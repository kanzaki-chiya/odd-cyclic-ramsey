module

public import Research.M9Replay.BitFacts

set_option maxRecDepth 200000
set_option maxHeartbeats 0

@[expose] public section
namespace M9ReplayDirect

/-- Exactly the bitmask clause semantics, with unchanged DIMACS variable IDs. -/
def Sat (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (∃ v, c.1.testBit v = true ∧ a v = true) ∨
  (∃ v, c.2.testBit v = true ∧ a v = false)

/-- Strict RUP on explicit hint clauses. No database lookup or packed integer. -/
def prop : List (Nat × Nat) → Nat → Nat → Bool
  | [], _, _ => false
  | (cp, cn) :: cs, fp, fn =>
      let rp := cp ^^^ (cp &&& fp)
      let rn := cn ^^^ (cn &&& fn)
      if rp == 0 && rn == 0 then true
      else if rn == 0 && rp != 0 && (rp &&& (rp - 1)) == 0 then
        prop cs fp (fn ||| rp)
      else if rp == 0 && rn != 0 && (rn &&& (rn - 1)) == 0 then
        prop cs (fp ||| rn) fn
      else false

theorem prop_sound {a : Nat → Bool} {cs : List (Nat × Nat)}
    (hall : ∀ c ∈ cs, Sat a c) :
    ∀ {fp fn : Nat},
      (∀ v, fp.testBit v = true → a v = false) →
      (∀ v, fn.testBit v = true → a v = true) →
      prop cs fp fn = true → False := by
  induction cs with
  | nil =>
      intro fp fn _ _ h
      simp [prop] at h
  | cons c cs ih =>
      intro fp fn hfp hfn hrup
      have hsat := hall c (by simp)
      have htail : ∀ d ∈ cs, Sat a d := fun d hd => hall d (by simp [hd])
      let rp := c.1 ^^^ (c.1 &&& fp)
      let rn := c.2 ^^^ (c.2 &&& fn)
      have hrp (v : Nat) : rp.testBit v = (c.1.testBit v && !fp.testBit v) :=
        k9TestBit_mask_diff c.1 fp v
      have hrn (v : Nat) : rn.testBit v = (c.2.testBit v && !fn.testBit v) :=
        k9TestBit_mask_diff c.2 fn v
      have hrem : (∃ v, rp.testBit v = true ∧ a v = true) ∨
          (∃ v, rn.testBit v = true ∧ a v = false) := by
        rcases hsat with ⟨v, hv, hav⟩ | ⟨v, hv, hav⟩
        · left
          refine ⟨v, ?_, hav⟩
          rw [hrp, hv]
          cases hf : fp.testBit v
          · rfl
          · have := hfp v hf
            rw [hav] at this
            exact Bool.noConfusion this
        · right
          refine ⟨v, ?_, hav⟩
          rw [hrn, hv]
          cases hf : fn.testBit v
          · rfl
          · have := hfn v hf
            rw [hav] at this
            exact Bool.noConfusion this
      change (if (rp == 0 && rn == 0) = true then true
        else if (rn == 0 && rp != 0 && (rp &&& (rp - 1)) == 0) = true then
          prop cs fp (fn ||| rp)
        else if (rp == 0 && rn != 0 && (rn &&& (rn - 1)) == 0) = true then
          prop cs (fp ||| rn) fn
        else false) = true at hrup
      by_cases h1 : (rp == 0 && rn == 0) = true
      · simp only [beq_iff_eq, Bool.and_eq_true] at h1
        rcases hrem with ⟨v, hv, _⟩ | ⟨v, hv, _⟩
        · rw [h1.1, Nat.zero_testBit] at hv
          exact Bool.noConfusion hv
        · rw [h1.2, Nat.zero_testBit] at hv
          exact Bool.noConfusion hv
      · rw [ite_eq_right h1] at hrup
        by_cases h2 : (rn == 0 && rp != 0 && (rp &&& (rp - 1)) == 0) = true
        · rw [ite_eq_left h2] at hrup
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h2
          obtain ⟨⟨hrn0, _⟩, hpow⟩ := h2
          have hex : ∃ v, rp.testBit v = true ∧ a v = true := by
            rcases hrem with hpos | ⟨v, hv, _⟩
            · exact hpos
            · rw [hrn0, Nat.zero_testBit] at hv
              exact Bool.noConfusion hv
          obtain ⟨v0, hv0, hav0⟩ := hex
          refine ih htail hfp ?_ hrup
          intro v hv
          rw [Nat.testBit_or, Bool.or_eq_true] at hv
          rcases hv with hv | hv
          · exact hfn v hv
          · have heq := k9TestBit_unique_of_land_pred_eq_zero hpow hv hv0
            rw [heq]
            exact hav0
        · rw [ite_eq_right h2] at hrup
          by_cases h3 : (rp == 0 && rn != 0 && (rn &&& (rn - 1)) == 0) = true
          · rw [ite_eq_left h3] at hrup
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h3
            obtain ⟨⟨hrp0, _⟩, hpow⟩ := h3
            have hex : ∃ v, rn.testBit v = true ∧ a v = false := by
              rcases hrem with ⟨v, hv, _⟩ | hneg
              · rw [hrp0, Nat.zero_testBit] at hv
                exact Bool.noConfusion hv
              · exact hneg
            obtain ⟨v0, hv0, hav0⟩ := hex
            refine ih htail ?_ hfn hrup
            intro v hv
            rw [Nat.testBit_or, Bool.or_eq_true] at hv
            rcases hv with hv | hv
            · exact hfp v hv
            · have heq := k9TestBit_unique_of_land_pred_eq_zero hpow hv hv0
              rw [heq]
              exact hav0
          · rw [ite_eq_right h3] at hrup
            exact Bool.noConfusion hrup

theorem rup_implies_sat {a : Nat → Bool} {cs : List (Nat × Nat)} {p n : Nat}
    (hall : ∀ c ∈ cs, Sat a c) (hcheck : prop cs p n = true) : Sat a (p, n) := by
  by_contra hnsat
  refine prop_sound hall ?_ ?_ hcheck
  · intro v hv
    cases hav : a v
    · rfl
    · exact False.elim (hnsat (Or.inl ⟨v, hv, hav⟩))
  · intro v hv
    cases hav : a v
    · exact False.elim (hnsat (Or.inr ⟨v, hv, hav⟩))
    · rfl

end M9ReplayDirect
end

#print axioms M9ReplayDirect.prop_sound
#print axioms M9ReplayDirect.rup_implies_sat
