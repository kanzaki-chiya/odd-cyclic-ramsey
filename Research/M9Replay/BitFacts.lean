module

public import CyclicRamsey.K9DPSpec

set_option maxRecDepth 200000
set_option maxHeartbeats 0

@[expose] public section
namespace M9ReplayDirect

theorem k9TestBit_mask_diff (x y v : ℕ) :
    (x ^^^ (x &&& y)).testBit v = (x.testBit v && !y.testBit v) := by
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases x.testBit v <;> cases y.testBit v <;> rfl

theorem k9TestBit_eq_false_of_odd_land_pred {n : ℕ}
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

theorem k9TestBit_unique_of_land_pred_eq_zero {n : ℕ}
    (h : n &&& (n - 1) = 0) {v w : ℕ}
    (hv : n.testBit v = true) (hw : n.testBit w = true) : v = w := by
  induction v generalizing n w with
  | zero =>
    cases w with
    | zero => rfl
    | succ k =>
      have hf := k9TestBit_eq_false_of_odd_land_pred h hv k
      rw [hw] at hf
      exact Bool.noConfusion hf
  | succ v' ih =>
    cases w with
    | zero =>
      have hf := k9TestBit_eq_false_of_odd_land_pred h hw v'
      rw [hv] at hf
      exact Bool.noConfusion hf
    | succ w' =>
      have h0 : n.testBit 0 = false := by
        cases hb : n.testBit 0
        · rfl
        · have hf := k9TestBit_eq_false_of_odd_land_pred h hb v'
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


end M9ReplayDirect
end
