import Mathlib
import UnicyclicConnectedSets.Exponential
import UnicyclicConnectedSets.Identities

/-! The merging inequality for two caterpillar trees on the cycle. -/

namespace UnicyclicConnectedSets

/-- `c₁(P; Z, Y)`. -/
def c1 (P Q F B Z Y : ℚ) : ℚ :=
  P * F * (1 + C2 Z + C2 Y) + P * Z * Y - (P + Q) * (1 + C2 (Z + Y + B - 1))

/-- The coefficient `Δ(U)` for a nonempty set `U` of other trees. -/
def DU (s P Q F B X Z Y Γ : ℚ) : ℚ :=
  (Γ + C2 X) * (s * P * F - s * (P + Q)) + s * P * F * (C2 Z + C2 Y)
    - s * (P + Q) * C2 (Z + Y + B - 1) + F * X * Z + s * P * Z * Y - X * (Z + B - 1)

/-- The coefficient `Δ(∅)`, including the root-avoiding counts. -/
def D0 (s P Q F B u Z H : ℚ) : ℚ :=
  s * P * F * (1 + C2 Z + C2 H) + (s * P + F) * Z * H + C2 Z + C2 H
    - s * (P + Q) * (1 + C2 (Z + H - 1 + B)) - C2 (Z + H - 1 + B) + B - P * Q + (Q - 1) * (u - 1)

theorem DU_split (s P Q F B X Z Y Γ : ℚ) :
    DU s P Q F B X Z Y Γ = ((Γ - 1 + C2 X) * (s * (P * F - P - Q)) + (X - 1) * ((F - 1) * Z - B + 1))
      + (s * c1 P Q F B Z Y + ((F - 1) * Z - (B - 1))) := by
  unfold DU c1 C2; ring

def d0 (P Q F B u Z H : ℚ) : ℚ :=
  (F - 1) * Z * H - C2 (B - 1) - (B - 1) * (Z + H) + B - P * Q + (Q - 1) * (u - 1)

theorem D0_split (s P Q F B u Z H : ℚ) :
    D0 s P Q F B u Z H = s * c1 P Q F B Z H + d0 P Q F B u Z H := by
  unfold D0 c1 d0 C2; ring

/-- `c₁` is affine in `P`. -/
theorem c1_affine (P P0 Q F B Z Y : ℚ) :
    c1 P Q F B Z Y - c1 P0 Q F B Z Y
      = (P - P0) * ((F - 1) * (1 + C2 Z + C2 Y) - C2 (B - 1) - (B - 1) * (Z + Y)) := by
  unfold c1 C2; ring

theorem d0_affine (P P0 Q F B u Z H : ℚ) :
    d0 P Q F B u Z H - d0 P0 Q F B u Z H = -(P - P0) * Q := by
  unfold d0; ring

/-- The slope of `c₁` in `P` is at least `Q`. -/
theorem slope_ge (Q F B W Z Y : ℚ) (hQ : 1 ≤ Q) (hF : Q - 1 + W ≤ F)
    (hW : B * (B + 1) / 2 + 1 ≤ W) (hB : 1 ≤ B) (hB2 : 0 ≤ (B - 1) * (B - 2))
    (hZ : 1 ≤ Z) (hY : 1 ≤ Y) (hZi : 0 ≤ (Z - 1) * (Z - 2)) (hYi : 0 ≤ (Y - 1) * (Y - 2)) :
    Q ≤ (F - 1) * (1 + C2 Z + C2 Y) - C2 (B - 1) - (B - 1) * (Z + Y) := by
  unfold C2
  set L := 1 + Z * (Z - 1) / 2 + Y * (Y - 1) / 2 with hL
  have hL1 : 1 ≤ L := by nlinarith
  have hL2 : Z + Y ≤ 2 * L := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hF (by linarith : (0:ℚ) ≤ L),
    mul_le_mul_of_nonneg_left hL2 (by linarith : (0:ℚ) ≤ B - 1),
    mul_le_mul_of_nonneg_left hL1 (by nlinarith : (0:ℚ) ≤ W - 2 * B + 1),
    mul_le_mul_of_nonneg_left hL1 (by linarith : (0:ℚ) ≤ Q - 1)]

theorem nat_cons (m : ℤ) : (0 : ℚ) ≤ (m : ℚ) * ((m : ℚ) + 1) := by
  rcases le_or_gt 0 m with h | h
  · have : (0:ℚ) ≤ m := by exact_mod_cast h
    positivity
  · have : (m : ℚ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    nlinarith

theorem nat_pred_mul (z : ℕ) : (0 : ℚ) ≤ (z : ℚ) * ((z : ℚ) - 1) := by
  rcases Nat.eq_zero_or_pos z with h | h
  · subst h; simp
  · have : (1:ℚ) ≤ z := by exact_mod_cast h
    nlinarith

/-- Inequality (v): `c₁ ≥ 0` under three coefficient conditions. -/
theorem c1_nonneg (P Q F B : ℚ) (z y : ℕ) (hQ : 0 ≤ Q)
    (hK : Q ≤ P * F - P - Q)
    (hL : 0 ≤ P * F - P - Q - 3 * Q / 2 - (P + Q) * (B - 1))
    (hC : 0 ≤ P * F - P - Q - Q - (P + Q) * (B * (B + 1) / 2 - 1)) :
    0 ≤ c1 P Q F B ((z : ℚ) + 1) ((y : ℚ) + 1) := by
  have e : c1 P Q F B ((z : ℚ) + 1) ((y : ℚ) + 1)
      = Q / 2 * ((z : ℚ) - y) ^ 2 + (P * F - P - Q - Q) / 2 * ((z : ℚ) * (z - 1) + (y : ℚ) * (y - 1))
        + (P * F - P - Q - 3 * Q / 2 - (P + Q) * (B - 1)) * ((z : ℚ) + y)
        + (P * F - P - Q - Q - (P + Q) * (B * (B + 1) / 2 - 1)) := by
    unfold c1 C2; ring
  rw [e]
  have hz := nat_pred_mul z
  have hy := nat_pred_mul y
  have h0 : (0:ℚ) ≤ z := by positivity
  have h1 : (0:ℚ) ≤ y := by positivity
  have := mul_nonneg (by linarith : (0:ℚ) ≤ (P * F - P - Q - Q) / 2) (add_nonneg hz hy)
  have := mul_nonneg hL (add_nonneg h0 h1)
  have := mul_nonneg (by linarith : (0:ℚ) ≤ Q / 2) (sq_nonneg ((z : ℚ) - y))
  linarith

/-- Inequality (vi): the case `s = 1`, `P = u`. -/
theorem EU_base (u Q F B : ℚ) (z y : ℕ) (hu : 2 ≤ u) (hQ : 1 ≤ Q) (hB : 1 ≤ B)
    (hF : Q + 1 ≤ F) (hα : Q * (B + 1) + u * B ≤ u * F)
    (hγ : 0 ≤ (u + 1) * F - Q - (Q + u) * (B * (B + 1) / 2) - B) :
    0 ≤ c1 u Q F B ((z : ℚ) + 1) ((y : ℚ) + 1) + ((F - 1) * ((z : ℚ) + 1) - (B - 1)) := by
  set K := u * F - u - Q with hK
  have e : c1 u Q F B ((z : ℚ) + 1) ((y : ℚ) + 1) + ((F - 1) * ((z : ℚ) + 1) - (B - 1))
      = Q / 2 * ((((z : ℤ) - y : ℤ) : ℚ) * ((((z : ℤ) - y : ℤ) : ℚ) + 1))
        + (K - Q) / 2 * ((z : ℚ) * (z - 1) + (y : ℚ) * (y - 1))
        + (F + K - Q - (Q + u) * B + u - 1) * (z : ℚ)
        + (K - (Q + u) * B + u) * (y : ℚ)
        + ((u + 1) * F - Q - (Q + u) * (B * (B + 1) / 2) - B) := by
    push_cast; unfold c1 C2; rw [hK]; ring
  rw [e]
  have hz := nat_pred_mul z
  have hy := nat_pred_mul y
  have h0 : (0:ℚ) ≤ z := by positivity
  have h1 : (0:ℚ) ≤ y := by positivity
  have hm := nat_cons ((z : ℤ) - y)
  have hKQ : 0 ≤ K - Q := by rw [hK]; nlinarith
  have hy' : 0 ≤ K - (Q + u) * B + u := by rw [hK]; linarith
  have hz' : 0 ≤ F + K - Q - (Q + u) * B + u - 1 := by linarith
  have := mul_nonneg (by linarith : (0:ℚ) ≤ Q / 2) hm
  have := mul_nonneg (by linarith : (0:ℚ) ≤ (K - Q) / 2) (add_nonneg hz hy)
  have := mul_nonneg hz' h0
  have := mul_nonneg hy' h1
  linarith

/-- Inequality (vii): `Δ(∅) > 0` in the case `s = 1`, `P = u`, when `k = Z + H ≥ 3`. -/
theorem D0_base (u Q F B : ℚ) (z h : ℕ) (hzh : 1 ≤ z + h) (hu : 2 ≤ u) (hQ : 1 ≤ Q)
    (hF : Q + 1 ≤ F) (hK0 : 0 ≤ u * F - u - Q)
    (hl : 0 ≤ (u + 1) * F - (Q + u + 1) * B - Q)
    (ht : 0 < 2 * (u + 1) * F - (Q + u + 1) * B - 3 * Q - (Q + u) * (B * (B + 1) / 2)
            - B * (B - 1) / 2 - u + 1) :
    0 < D0 1 u Q F B u ((z : ℚ) + 1) ((h : ℚ) + 1) := by
  have e : D0 1 u Q F B u ((z : ℚ) + 1) ((h : ℚ) + 1)
      = (u * F - u - Q) / 2 * ((z : ℚ) * (z - 1) + (h : ℚ) * (h - 1))
        + (F - Q - 1) * ((z : ℚ) * h)
        + ((u + 1) * F - (Q + u + 1) * B - Q) * ((z : ℚ) + h - 1)
        + (2 * (u + 1) * F - (Q + u + 1) * B - 3 * Q - (Q + u) * (B * (B + 1) / 2)
            - B * (B - 1) / 2 - u + 1) := by
    unfold D0 C2; ring
  rw [e]
  have hz := nat_pred_mul z
  have hh := nat_pred_mul h
  have h0 : (0:ℚ) ≤ z := by positivity
  have h1 : (0:ℚ) ≤ h := by positivity
  have h2 : (1:ℚ) ≤ (z : ℚ) + h := by exact_mod_cast hzh
  have := mul_nonneg (by linarith : (0:ℚ) ≤ (u * F - u - Q) / 2) (add_nonneg hz hh)
  have := mul_nonneg (by linarith : (0:ℚ) ≤ F - Q - 1) (mul_nonneg h0 h1)
  have := mul_nonneg hl (by linarith : (0:ℚ) ≤ (z : ℚ) + h - 1)
  linarith

end UnicyclicConnectedSets
