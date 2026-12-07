import Mathlib

/-! Algebraic identities and the one-tree inequalities. Binomial coefficients `C(x,2)` are
written as `x(x-1)/2` over `ℚ`. -/

namespace UnicyclicConnectedSets

/-- `C(x,2)` as a polynomial. -/
def C2 (x : ℚ) : ℚ := x * (x - 1) / 2

/-- Li–Wang concavity identity along a bridge path `x - y - z`: with `X, Y, Z` the numbers of
connected sets through `x, y, z` of the three components. -/
theorem concavity (X Y Z : ℚ) :
    2 * (Y + X * Y + Z * Y + X * Y * Z) - (X + X * Y + X * Y * Z) - (Z + Z * Y + Z * Y * X)
      = 2 * Y + (X + Z) * (Y - 1) := by ring

/-- Gluing formula: moving a bundle with `F` root-sets from `x` to `x'` changes `N` by
`(F-1)(N_H(x) - N_H(x'))`. -/
theorem transfer (NH NZ F Nx Nx' : ℚ) :
    (NH + NZ + (F - 1) * Nx) - (NH + NZ + (F - 1) * Nx') = (F - 1) * (Nx - Nx') := by ring

/-- `N` of a cycle `C_k` carrying one tree with root count `f` and root-avoiding count `g`. -/
def Nsingle (f g k : ℚ) : ℚ := g + f * (1 + C2 k) + C2 k

/-- Moving one root leaf into the cycle: exact change. -/
theorem shift_identity (f' g k : ℚ) :
    Nsingle (2 * f') g k - Nsingle f' (g - 1) (k + 1) = f' * C2 (k - 1) - (k - 1) := by
  unfold Nsingle C2; ring

/-- Moving one root leaf into the cycle strictly lowers `N` when `f' ≥ 3`, `k ≥ 3`. -/
theorem shift_pos (f' g k : ℚ) (hf : 3 ≤ f') (hk : 3 ≤ k) :
    0 < Nsingle (2 * f') g k - Nsingle f' (g - 1) (k + 1) := by
  rw [shift_identity]; unfold C2; nlinarith [mul_nonneg (by linarith : (0:ℚ) ≤ f' - 3) (by nlinarith : (0:ℚ) ≤ (k-1)*(k-2))]

/-- The value `φ` of the broom-tadpole with path length `q`, `λ` end leaves (`t = 2^λ`) and
cycle length `k`. -/
def phi (q l t k : ℚ) : ℚ := C2 q + l + q * t + C2 k + (q + t) * (C2 k + 1)

/-- The increment `φ(λ+1) - φ(λ)` (the cycle loses one vertex). -/
theorem phi_increment (q l t k : ℚ) :
    phi q (l + 1) (2 * t) (k - 1) - phi q l t k
      = 1 - (q + 1) * (k - 1) + t * (q + 1 + (k - 1) * (k - 4) / 2) := by
  unfold phi C2; ring

/-- The second difference of `φ` in `λ`. -/
theorem phi_second_difference (q l t k : ℚ) :
    phi q (l + 1) (2 * t) (k - 1) - 2 * phi q l t k + phi q (l - 1) (t / 2) (k + 1)
      = t / 2 * ((q + 1) + (k ^ 2 - 7 * k + 8) / 2) + (q + 1) := by
  unfold phi C2; ring

theorem nat_quad (k : ℕ) : (0 : ℚ) ≤ ((k : ℚ) - 3) * ((k : ℚ) - 4) := by
  rcases Nat.lt_or_ge k 4 with h | h
  · interval_cases k <;> norm_num
  · have : (4 : ℚ) ≤ k := by exact_mod_cast h
    nlinarith

/-- Strict convexity of `φ` in `λ` when the path is nonempty (`q ≥ 1`). -/
theorem phi_convex (q l t : ℚ) (k : ℕ) (hq : 1 ≤ q) (ht : 0 < t) :
    0 < phi q (l + 1) (2 * t) ((k : ℚ) - 1) - 2 * phi q l t k + phi q (l - 1) (t / 2) ((k : ℚ) + 1) := by
  rw [phi_second_difference]
  have h := nat_quad k
  nlinarith [mul_nonneg ht.le (by linarith : (0:ℚ) ≤ q - 1)]

/-- One cut vertex (`q = 0`): the increment is positive for `k ≥ 5`, `t ≥ 2`. -/
theorem phi_increment_q0 (l t k : ℚ) (ht : 2 ≤ t) (hk : 5 ≤ k) :
    0 < phi 0 (l + 1) (2 * t) (k - 1) - phi 0 l t k := by
  rw [phi_increment]; nlinarith [mul_nonneg (by linarith : (0:ℚ) ≤ t - 2) (by nlinarith : (0:ℚ) ≤ (k - 1) * (k - 4))]

/-- One cut vertex, `k = 4`: the increment equals `t - 2`. -/
theorem phi_increment_q0_k4 (l t : ℚ) :
    phi 0 (l + 1) (2 * t) (4 - 1) - phi 0 l t 4 = t - 2 := by
  rw [phi_increment]; ring

end UnicyclicConnectedSets
