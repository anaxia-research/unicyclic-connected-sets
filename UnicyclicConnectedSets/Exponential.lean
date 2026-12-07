import Mathlib

/-! Elementary inequalities between powers of two and binomial-type polynomials. -/

namespace UnicyclicConnectedSets

/-- `2^β ≥ C(β+1,2) + 1` for `β ≥ 1`, written without division. -/
theorem two_pow_ge_choose (β : ℕ) (hβ : 1 ≤ β) : (β + 1) * β + 2 ≤ 2 * 2 ^ β := by
  induction β, hβ using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; nlinarith

/-- `2^(β+1) ≥ 3β + 1` for `β ≥ 1`. -/
theorem two_pow_ge_linear (β : ℕ) (hβ : 1 ≤ β) : 3 * β + 1 ≤ 2 ^ (β + 1) := by
  induction β, hβ using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; omega

/-- `2^β ≥ 2β` for every `β`. -/
theorem two_pow_ge_double (β : ℕ) (hβ : 1 ≤ β) : 2 * β ≤ 2 ^ β := by
  induction β, hβ using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; omega

/-- `4 · 2^β ≥ 5 C(β+1,2)` for `β ≥ 2`. -/
theorem four_two_pow (β : ℕ) (hβ : 2 ≤ β) : 5 * ((β + 1) * β) ≤ 8 * 2 ^ β := by
  induction β, hβ using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; nlinarith

/-- `2^β - C(β+1,2) ≥ β - 1` for `β ≥ 3`. -/
theorem two_pow_gap (β : ℕ) (hβ : 3 ≤ β) : (β + 1) * β + 2 * (β - 1) ≤ 2 * 2 ^ β := by
  induction β, hβ using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]
    have : m - 1 + 1 = m := by omega
    have h2 : m + 1 - 1 = m := by omega
    rw [h2]; nlinarith

/-- `2^(β+1) - C(β+1,2) ≥ β + 2` for `β ≥ 1`. -/
theorem X_ge (β : ℕ) (hβ : 1 ≤ β) : β * β + 3 * β + 4 ≤ 4 * 2 ^ β := by
  induction β, hβ using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; nlinarith

/-- `3X - 4β - C(β,2) - 4 ≥ 1` with `X = 2^(β+1) - C(β+1,2)`, for `β ≥ 1`. -/
theorem final_ineq (β : ℕ) (hβ : 1 ≤ β) : 4 * β * β + 10 * β + 10 ≤ 12 * 2 ^ β := by
  induction β, hβ using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; nlinarith

end UnicyclicConnectedSets
