import Mathlib
import UnicyclicConnectedSets.Exponential
import UnicyclicConnectedSets.Identities
import UnicyclicConnectedSets.Merge

/-! The merging lemma for two caterpillar trees `D(a₁;q₁;b₁)` and `D(a₂;q₂;b₂)` with
`1 ≤ b₂ ≤ b₁` (stars are `D(0;0;s)`): every coefficient of `N(G) - N(G*)` is nonnegative and
the constant coefficient is positive. -/

namespace UnicyclicConnectedSets

theorem nat_12 (n : ℕ) : (0 : ℚ) ≤ ((n : ℚ) - 1) * ((n : ℚ) - 2) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> norm_num
  · have : (2 : ℚ) ≤ n := by exact_mod_cast h
    nlinarith

section
variable (a1 q1 b1 a2 q2 b2 : ℕ)

/-- Parameters of the two trees as rationals. -/
def sP : ℚ := (2 : ℚ) ^ a1
def PP : ℚ := (q1 : ℚ) + (2 : ℚ) ^ b1
def QQ : ℚ := (q2 : ℚ) + 1
def uu : ℚ := (2 : ℚ) ^ b2
def vv : ℚ := (2 : ℚ) ^ a2
def FF : ℚ := vv a2 * (QQ q2 - 1 + uu b2)
def BB : ℚ := ((a2 + b2 : ℕ) : ℚ)

end

structure Hyp (a1 q1 b1 a2 q2 b2 : ℕ) : Prop where
  hb2 : 1 ≤ b2
  hb : b2 ≤ b1
  ha1 : 1 ≤ a1 → 1 ≤ q1
  ha2 : 1 ≤ a2 → 1 ≤ q2

section facts
variable {a1 q1 b1 a2 q2 b2 : ℕ} (H : Hyp a1 q1 b1 a2 q2 b2)
include H

theorem W_eq : ((2 : ℚ) ^ (a2 + b2)) = vv a2 * uu b2 := by unfold vv uu; rw [pow_add]

theorem u_ge : (2 : ℚ) ≤ uu b2 := by
  unfold uu
  have : (2:ℚ) ^ 1 ≤ 2 ^ b2 := pow_le_pow_right₀ (by norm_num) H.hb2
  simpa using this

theorem v_ge : (1 : ℚ) ≤ vv a2 := by unfold vv; exact one_le_pow₀ (by norm_num)

theorem P_ge : uu b2 ≤ PP q1 b1 := by
  unfold uu PP
  have : (2:ℚ) ^ b2 ≤ 2 ^ b1 := pow_le_pow_right₀ (by norm_num) H.hb
  have : (0:ℚ) ≤ q1 := by positivity
  linarith

theorem B_ge : (1 : ℚ) ≤ BB a2 b2 := by
  unfold BB; have := H.hb2; exact_mod_cast (by omega : 1 ≤ a2 + b2)

theorem E1 : BB a2 b2 * (BB a2 b2 + 1) / 2 + 1 ≤ vv a2 * uu b2 := by
  rw [← W_eq H]; unfold BB
  have h := two_pow_ge_choose (a2 + b2) (by have := H.hb2; omega)
  have : ((((a2 + b2) + 1) * (a2 + b2) + 2 : ℕ) : ℚ) ≤ ((2 * 2 ^ (a2 + b2) : ℕ) : ℚ) := by exact_mod_cast h
  push_cast at this ⊢; linarith

theorem E2 : 3 * BB a2 b2 + 1 ≤ 2 * (vv a2 * uu b2) := by
  rw [← W_eq H]; unfold BB
  have h := two_pow_ge_linear (a2 + b2) (by have := H.hb2; omega)
  have : ((3 * (a2 + b2) + 1 : ℕ) : ℚ) ≤ ((2 ^ (a2 + b2 + 1) : ℕ) : ℚ) := by exact_mod_cast h
  push_cast at this ⊢; rw [pow_succ] at this; linarith

theorem E3 : 2 * BB a2 b2 ≤ vv a2 * uu b2 := by
  rw [← W_eq H]; unfold BB
  have h := two_pow_ge_double (a2 + b2) (by have := H.hb2; omega)
  have : ((2 * (a2 + b2) : ℕ) : ℚ) ≤ ((2 ^ (a2 + b2) : ℕ) : ℚ) := by exact_mod_cast h
  push_cast at this ⊢; linarith

theorem E6 : BB a2 b2 * BB a2 b2 + 3 * BB a2 b2 + 4 ≤ 4 * (vv a2 * uu b2) := by
  rw [← W_eq H]; unfold BB
  have h := X_ge (a2 + b2) (by have := H.hb2; omega)
  have : (((a2 + b2) * (a2 + b2) + 3 * (a2 + b2) + 4 : ℕ) : ℚ) ≤ ((4 * 2 ^ (a2 + b2) : ℕ) : ℚ) := by
    exact_mod_cast h
  push_cast at this ⊢; linarith

theorem E7 : 4 * BB a2 b2 * BB a2 b2 + 10 * BB a2 b2 + 10 ≤ 12 * (vv a2 * uu b2) := by
  rw [← W_eq H]; unfold BB
  have h := final_ineq (a2 + b2) (by have := H.hb2; omega)
  have : ((4 * (a2 + b2) * (a2 + b2) + 10 * (a2 + b2) + 10 : ℕ) : ℚ) ≤ ((12 * 2 ^ (a2 + b2) : ℕ) : ℚ) := by
    exact_mod_cast h
  push_cast at this ⊢; linarith

theorem F_ge1 : QQ q2 - 1 + vv a2 * uu b2 ≤ FF a2 q2 b2 := by
  unfold FF
  have hv := v_ge H
  have : (0:ℚ) ≤ QQ q2 - 1 := by
    unfold QQ
    have : (0:ℚ) ≤ q2 := by positivity
    linarith
  nlinarith

theorem Q_ge : (1 : ℚ) ≤ QQ q2 := by
  unfold QQ
  have : (0:ℚ) ≤ q2 := by positivity
  linarith

theorem F_ge : QQ q2 + 1 ≤ FF a2 q2 b2 := by
  have := F_ge1 H; have := u_ge H; have := v_ge H; nlinarith

theorem h_alpha : QQ q2 * (BB a2 b2 + 1) + uu b2 * BB a2 b2 ≤ uu b2 * FF a2 q2 b2 := by
  have e : uu b2 * FF a2 q2 b2 = (vv a2 * uu b2) * (QQ q2 - 1) + uu b2 * (vv a2 * uu b2) := by
    unfold FF; ring
  rw [e]
  have hQ := Q_ge H; have hu := u_ge H; have h1 := E1 H; have h2 := E2 H; have hB := B_ge H
  set W := vv a2 * uu b2
  set B := BB a2 b2
  have hWB : B + 1 ≤ W := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hWB (by linarith : (0:ℚ) ≤ QQ q2 - 1),
    mul_le_mul_of_nonneg_left (by linarith : (2:ℚ) ≤ uu b2) (by linarith : (0:ℚ) ≤ W - B)]

theorem h_gamma : 0 ≤ (uu b2 + 1) * FF a2 q2 b2 - QQ q2 - (QQ q2 + uu b2) * (BB a2 b2 * (BB a2 b2 + 1) / 2)
    - BB a2 b2 := by
  set W := vv a2 * uu b2 with hW
  set B := BB a2 b2 with hBdef
  set C := B * (B + 1) / 2 with hC
  have e : (uu b2 + 1) * FF a2 q2 b2 - QQ q2 - (QQ q2 + uu b2) * C - B
      = (QQ q2 - 1) * (W + vv a2 - C - 1) + ((uu b2 + 1) * (W - C) - B - 1) := by
    unfold FF; rw [hW]; ring
  rw [e]
  have hQ := Q_ge H; have hu := u_ge H; have hv := v_ge H; have h1 := E1 H; have hB := B_ge H
  have key : B + 1 ≤ (uu b2 + 1) * (W - C) := by
    rcases Nat.lt_or_ge (a2 + b2) 3 with h | h
    · have hB2 : B ≤ 2 := by rw [hBdef]; unfold BB; exact_mod_cast (by omega : a2 + b2 ≤ 2)
      nlinarith
    · have h5 := two_pow_gap (a2 + b2) h
      have : ((((a2 + b2) + 1) * (a2 + b2) + 2 * (a2 + b2 - 1) : ℕ) : ℚ) ≤ ((2 * 2 ^ (a2 + b2) : ℕ) : ℚ) := by
        exact_mod_cast h5
      have hsub : ((a2 + b2 - 1 : ℕ) : ℚ) = B - 1 := by
        rw [hBdef]; unfold BB; rw [Nat.cast_sub (by omega)]; push_cast; ring
      push_cast at this; rw [hsub, W_eq H] at this
      have hB3 : (3:ℚ) ≤ B := by rw [hBdef]; unfold BB; exact_mod_cast h
      have hBc : B = (a2:ℚ) + (b2:ℚ) := by rw [hBdef]; unfold BB; push_cast; ring
      have hWC : B - 1 ≤ W - C := by rw [hC]; rw [← hBc] at this; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hWC (by linarith : (0:ℚ) ≤ uu b2 + 1)]
  have : 0 ≤ (QQ q2 - 1) * (W + vv a2 - C - 1) := mul_nonneg (by linarith) (by linarith)
  linarith

theorem h_l : 0 ≤ (uu b2 + 1) * FF a2 q2 b2 - (QQ q2 + uu b2 + 1) * BB a2 b2 - QQ q2 := by
  set W := vv a2 * uu b2 with hW
  set B := BB a2 b2
  have e : (uu b2 + 1) * FF a2 q2 b2 - (QQ q2 + uu b2 + 1) * B - QQ q2
      = (QQ q2 - 1) * (W + vv a2 - B - 1) + (W * (uu b2 + 1) - (uu b2 + 2) * B - 1) := by
    unfold FF; rw [hW]; ring
  rw [e]
  have hQ := Q_ge H; have hu := u_ge H; have hv := v_ge H; have h3 := E3 H; have hB := B_ge H
  have : 0 ≤ (QQ q2 - 1) * (W + vv a2 - B - 1) := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right h3 (by linarith : (0:ℚ) ≤ uu b2 + 1)]

theorem h_t : 0 < 2 * (uu b2 + 1) * FF a2 q2 b2 - (QQ q2 + uu b2 + 1) * BB a2 b2 - 3 * QQ q2
    - (QQ q2 + uu b2) * (BB a2 b2 * (BB a2 b2 + 1) / 2) - BB a2 b2 * (BB a2 b2 - 1) / 2 - uu b2 + 1 := by
  set W := vv a2 * uu b2 with hW
  set B := BB a2 b2
  set C := B * (B + 1) / 2 with hC
  set u := uu b2
  have e : 2 * (u + 1) * FF a2 q2 b2 - (QQ q2 + u + 1) * B - 3 * QQ q2 - (QQ q2 + u) * C
      - B * (B - 1) / 2 - u + 1
      = (QQ q2 - 1) * (2 * (W + vv a2) - B - 3 - C)
        + (u * ((2 * W - C) - B - 1) + (2 * W - C) - 2 * B - B * (B - 1) / 2 - 2) := by
    unfold FF; rw [hW]; ring
  rw [e]
  have hQ := Q_ge H; have hu := u_ge H; have hv := v_ge H; have h1 := E1 H; have h3 := E3 H
  have h6 := E6 H; have h7 := E7 H; have hB := B_ge H
  have hX : B + 2 ≤ 2 * W - C := by rw [hC]; nlinarith
  have : 0 ≤ (QQ q2 - 1) * (2 * (W + vv a2) - B - 3 - C) := mul_nonneg (by linarith) (by nlinarith)
  have : 2 * ((2 * W - C) - B - 1) ≤ u * ((2 * W - C) - B - 1) :=
    mul_le_mul_of_nonneg_right hu (by linarith)
  nlinarith

/-- The three coefficient conditions of `c1_nonneg` when `P ≥ u + 1`. -/
theorem hC_big (P : ℚ) (hP : uu b2 + 1 ≤ P) :
    0 ≤ P * FF a2 q2 b2 - P - QQ q2 - QQ q2 - (P + QQ q2) * (BB a2 b2 * (BB a2 b2 + 1) / 2 - 1) := by
  set W := vv a2 * uu b2 with hW
  set B := BB a2 b2 with hBdef
  set C := B * (B + 1) / 2 with hC
  set Q := QQ q2
  set u := uu b2
  set v := vv a2
  have e : P * FF a2 q2 b2 - P - Q - Q - (P + Q) * (C - 1) = Q * (P * v - C - 1) + P * (W - v - C) := by
    unfold FF; rw [hW]; ring
  rw [e]
  have hQ := Q_ge H; have hu := u_ge H; have hv := v_ge H; have h1 := E1 H; have hB := B_ge H
  rcases Nat.eq_zero_or_pos a2 with ha | ha
  · have hv1 : v = 1 := by simp [v, vv, ha]
    rw [hv1] at e ⊢
    have hWu : W = u := by rw [hW, hv1]; ring
    have : 0 ≤ Q * (P * 1 - C - 1) := mul_nonneg (by linarith) (by nlinarith)
    have : 0 ≤ P * (W - 1 - C) := mul_nonneg (by linarith) (by linarith)
    linarith
  · have hv2 : (2:ℚ) ≤ v := by
      simp only [v, vv]
      have : (2:ℚ) ^ 1 ≤ 2 ^ a2 := pow_le_pow_right₀ (by norm_num) ha
      simpa using this
    have hq2 : (2:ℚ) ≤ Q := by
      simp only [Q, QQ]; have : (1:ℚ) ≤ q2 := by exact_mod_cast H.ha2 ha
      linarith
    have hB2 : 2 ≤ a2 + b2 := by have := H.hb2; omega
    have h4 := four_two_pow (a2 + b2) hB2
    have : ((5 * ((a2 + b2 + 1) * (a2 + b2)) : ℕ) : ℚ) ≤ ((8 * 2 ^ (a2 + b2) : ℕ) : ℚ) := by exact_mod_cast h4
    push_cast at this; rw [W_eq H] at this
    have h5C : 5 * C ≤ 4 * W := by rw [hC, hW, hBdef]; unfold BB; push_cast; nlinarith
    have hA : 0 ≤ P * v - C - 1 := by nlinarith [mul_le_mul_of_nonneg_right hP (by linarith : (0:ℚ) ≤ v)]
    have hWvC : 0 ≤ W + v - C := by linarith
    have s1 : 2 * (P * v - C - 1) ≤ Q * (P * v - C - 1) := mul_le_mul_of_nonneg_right hq2 hA
    have s2 : (u + 1) * (W + v - C) ≤ P * (W + v - C) := mul_le_mul_of_nonneg_right hP hWvC
    have s3 : 3 * (W - C) ≤ (u + 1) * (W - C) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have s4 : u * v = W := by rw [hW]; ring
    nlinarith

theorem hK_big (P : ℚ) (hP : uu b2 + 1 ≤ P) :
    QQ q2 ≤ P * FF a2 q2 b2 - P - QQ q2 := by
  have h := hC_big H P hP
  have hB := B_ge H; have hQ := Q_ge H; have hu := u_ge H
  have : 0 ≤ (P + QQ q2) * (BB a2 b2 * (BB a2 b2 + 1) / 2 - 1) :=
    mul_nonneg (by linarith) (by nlinarith)
  linarith

theorem hL_big (P : ℚ) (hP : uu b2 + 1 ≤ P) :
    0 ≤ P * FF a2 q2 b2 - P - QQ q2 - 3 * QQ q2 / 2 - (P + QQ q2) * (BB a2 b2 - 1) := by
  have h := hC_big H P hP
  have hQ := Q_ge H; have hu := u_ge H; have hB := B_ge H
  rcases Nat.lt_or_ge (a2 + b2) 2 with hs | hs
  · -- B = 1: a2 = 0, b2 = 1, F = Q + 1
    have ha : a2 = 0 := by have := H.hb2; omega
    have hb : b2 = 1 := by have := H.hb2; omega
    have hF : FF a2 q2 b2 = QQ q2 + 1 := by unfold FF vv uu; rw [ha, hb]; ring
    have hB1 : BB a2 b2 = 1 := by unfold BB; rw [ha, hb]; norm_num
    have hu2 : uu b2 = 2 := by unfold uu; rw [hb]; norm_num
    rw [hF, hB1]; rw [hu2] at hP
    nlinarith
  · have hB2 : (2:ℚ) ≤ BB a2 b2 := by unfold BB; exact_mod_cast hs
    have : (P + QQ q2) * (BB a2 b2 - 1) + QQ q2 / 2 ≤ (P + QQ q2) * (BB a2 b2 * (BB a2 b2 + 1) / 2 - 1) := by
      nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : BB a2 b2 ≤ BB a2 b2 * (BB a2 b2 + 1) / 2 - 1)
        (by linarith : (0:ℚ) ≤ P + QQ q2)]
    linarith

end facts

/-- **Merging lemma, nonempty `U`.** Every coefficient `Δ(U)`, `U ≠ ∅`, is nonnegative. -/
theorem merge_coeff_nonneg (a1 q1 b1 a2 q2 b2 : ℕ) (H : Hyp a1 q1 b1 a2 q2 b2)
    (X Z Y Γ : ℕ) (hX : 1 ≤ X) (hZ : 1 ≤ Z) (hY : 1 ≤ Y) (hΓ : 1 ≤ Γ) :
    0 ≤ DU (sP a1) (PP q1 b1) (QQ q2) (FF a2 q2 b2) (BB a2 b2) X Z Y Γ := by
  rw [DU_split]
  have hu := u_ge H; have hv := v_ge H; have hQ := Q_ge H; have hB := B_ge H
  have hF := F_ge H; have hF1 := F_ge1 H; have h1 := E1 H; have hPu := P_ge H
  have hs : (1:ℚ) ≤ sP a1 := by unfold sP; exact one_le_pow₀ (by norm_num)
  have hXq : (1:ℚ) ≤ X := by exact_mod_cast hX
  have hZq : (1:ℚ) ≤ Z := by exact_mod_cast hZ
  have hYq : (1:ℚ) ≤ Y := by exact_mod_cast hY
  have hΓq : (1:ℚ) ≤ Γ := by exact_mod_cast hΓ
  -- the part Ξ
  have hP2 : (2:ℚ) ≤ PP q1 b1 := le_trans hu hPu
  have hKp : 0 ≤ PP q1 b1 * FF a2 q2 b2 - PP q1 b1 - QQ q2 := by
    nlinarith [mul_le_mul_of_nonneg_right hP2 (by linarith : (0:ℚ) ≤ FF a2 q2 b2 - 1)]
  have hCX : 0 ≤ C2 (X : ℚ) := by unfold C2; nlinarith
  have hFB : 0 ≤ (FF a2 q2 b2 - 1) * Z - BB a2 b2 + 1 := by nlinarith
  have hXi : 0 ≤ ((Γ : ℚ) - 1 + C2 X) * (sP a1 * (PP q1 b1 * FF a2 q2 b2 - PP q1 b1 - QQ q2))
      + ((X : ℚ) - 1) * ((FF a2 q2 b2 - 1) * Z - BB a2 b2 + 1) := by
    have := mul_nonneg (by linarith : (0:ℚ) ≤ (Γ : ℚ) - 1 + C2 X) (mul_nonneg (by linarith : (0:ℚ) ≤ sP a1) hKp)
    have := mul_nonneg (by linarith : (0:ℚ) ≤ (X : ℚ) - 1) hFB
    linarith
  -- slope of c1 in P
  obtain ⟨z, rfl⟩ : ∃ z, Z = z + 1 := ⟨Z - 1, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, Y = y + 1 := ⟨Y - 1, by omega⟩
  push_cast at *
  have hslope := slope_ge (QQ q2) (FF a2 q2 b2) (BB a2 b2) (vv a2 * uu b2) ((z:ℚ) + 1) ((y:ℚ) + 1)
    hQ hF1 h1 hB (by have := nat_12 (a2 + b2); unfold BB; push_cast at this ⊢; linarith)
    (by linarith) (by linarith) (by have := nat_12 (z + 1); push_cast at this; linarith)
    (by have := nat_12 (y + 1); push_cast at this; linarith)
  have hmono : c1 (uu b2) (QQ q2) (FF a2 q2 b2) (BB a2 b2) ((z:ℚ) + 1) ((y:ℚ) + 1)
      ≤ c1 (PP q1 b1) (QQ q2) (FF a2 q2 b2) (BB a2 b2) ((z:ℚ) + 1) ((y:ℚ) + 1) := by
    have := c1_affine (PP q1 b1) (uu b2) (QQ q2) (FF a2 q2 b2) (BB a2 b2) ((z:ℚ) + 1) ((y:ℚ) + 1)
    nlinarith [mul_nonneg (by linarith : (0:ℚ) ≤ PP q1 b1 - uu b2) (by linarith : (0:ℚ) ≤ QQ q2)]
  have hbase := EU_base (uu b2) (QQ q2) (FF a2 q2 b2) (BB a2 b2) z y hu hQ hB hF (h_alpha H) (h_gamma H)
  rcases Nat.eq_zero_or_pos a1 with ha | ha
  · have hs1 : sP a1 = 1 := by simp [sP, ha]
    rw [hs1] at hXi ⊢; linarith
  · have hq1 := H.ha1 ha
    have hPbig : uu b2 + 1 ≤ PP q1 b1 := by
      unfold PP uu
      have : (2:ℚ) ^ b2 ≤ 2 ^ b1 := pow_le_pow_right₀ (by norm_num) H.hb
      have : (1:ℚ) ≤ q1 := by exact_mod_cast hq1
      linarith
    have hc1 := c1_nonneg (PP q1 b1) (QQ q2) (FF a2 q2 b2) (BB a2 b2) z y (by linarith)
      (hK_big H _ hPbig) (hL_big H _ hPbig) (hC_big H _ hPbig)
    have : c1 (PP q1 b1) (QQ q2) (FF a2 q2 b2) (BB a2 b2) ((z:ℚ) + 1) ((y:ℚ) + 1)
        ≤ sP a1 * c1 (PP q1 b1) (QQ q2) (FF a2 q2 b2) (BB a2 b2) ((z:ℚ) + 1) ((y:ℚ) + 1) := by
      nlinarith
    linarith

/-- **Merging lemma, empty `U`.** The constant coefficient `Δ(∅)` is positive (`k = Z + H ≥ 3`). -/
theorem merge_const_pos (a1 q1 b1 a2 q2 b2 : ℕ) (H : Hyp a1 q1 b1 a2 q2 b2)
    (Z Hc : ℕ) (hZ : 1 ≤ Z) (hH : 1 ≤ Hc) (hk : 3 ≤ Z + Hc) :
    0 < D0 (sP a1) (PP q1 b1) (QQ q2) (FF a2 q2 b2) (BB a2 b2) (uu b2) Z Hc := by
  have hu := u_ge H; have hv := v_ge H; have hQ := Q_ge H; have hB := B_ge H
  have hF := F_ge H; have hF1 := F_ge1 H; have h1 := E1 H; have hPu := P_ge H
  have hs : (1:ℚ) ≤ sP a1 := by unfold sP; exact one_le_pow₀ (by norm_num)
  obtain ⟨z, rfl⟩ : ∃ z, Z = z + 1 := ⟨Z - 1, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h, Hc = h + 1 := ⟨Hc - 1, by omega⟩
  have hzh : 1 ≤ z + h := by omega
  push_cast
  have hbase := D0_base (uu b2) (QQ q2) (FF a2 q2 b2) (BB a2 b2) z h hzh hu hQ hF
    (by have := h_alpha H; nlinarith) (h_l H) (h_t H)
  rw [D0_split] at hbase ⊢
  have hslope := slope_ge (QQ q2) (FF a2 q2 b2) (BB a2 b2) (vv a2 * uu b2) ((z:ℚ) + 1) ((h:ℚ) + 1)
    hQ hF1 h1 hB (by have := nat_12 (a2 + b2); unfold BB; push_cast at this ⊢; linarith)
    (le_add_of_nonneg_left (Nat.cast_nonneg z)) (le_add_of_nonneg_left (Nat.cast_nonneg h)) (by have := nat_12 (z + 1); push_cast at this; linarith)
    (by have := nat_12 (h + 1); push_cast at this; linarith)
  have ha := c1_affine (PP q1 b1) (uu b2) (QQ q2) (FF a2 q2 b2) (BB a2 b2) ((z:ℚ) + 1) ((h:ℚ) + 1)
  have hd := d0_affine (PP q1 b1) (uu b2) (QQ q2) (FF a2 q2 b2) (BB a2 b2) (uu b2) ((z:ℚ) + 1) ((h:ℚ) + 1)
  have hmono : c1 (uu b2) (QQ q2) (FF a2 q2 b2) (BB a2 b2) ((z:ℚ) + 1) ((h:ℚ) + 1)
        + d0 (uu b2) (QQ q2) (FF a2 q2 b2) (BB a2 b2) (uu b2) ((z:ℚ) + 1) ((h:ℚ) + 1)
      ≤ c1 (PP q1 b1) (QQ q2) (FF a2 q2 b2) (BB a2 b2) ((z:ℚ) + 1) ((h:ℚ) + 1)
        + d0 (PP q1 b1) (QQ q2) (FF a2 q2 b2) (BB a2 b2) (uu b2) ((z:ℚ) + 1) ((h:ℚ) + 1) := by
    nlinarith [mul_nonneg (by linarith : (0:ℚ) ≤ PP q1 b1 - uu b2)
      (by linarith : (0:ℚ) ≤ (FF a2 q2 b2 - 1) * (1 + C2 ((z:ℚ) + 1) + C2 ((h:ℚ) + 1))
        - C2 (BB a2 b2 - 1) - (BB a2 b2 - 1) * (((z:ℚ) + 1) + ((h:ℚ) + 1)) - QQ q2)]
  rcases Nat.eq_zero_or_pos a1 with ha1 | ha1
  · have hs1 : sP a1 = 1 := by simp [sP, ha1]
    rw [hs1] at ⊢; simp only [one_mul] at hbase ⊢; linarith
  · have hq1 := H.ha1 ha1
    have hPbig : uu b2 + 1 ≤ PP q1 b1 := by
      unfold PP uu
      have : (2:ℚ) ^ b2 ≤ 2 ^ b1 := pow_le_pow_right₀ (by norm_num) H.hb
      have : (1:ℚ) ≤ q1 := by exact_mod_cast hq1
      linarith
    have hc1 := c1_nonneg (PP q1 b1) (QQ q2) (FF a2 q2 b2) (BB a2 b2) z h (by linarith)
      (hK_big H _ hPbig) (hL_big H _ hPbig) (hC_big H _ hPbig)
    have : c1 (PP q1 b1) (QQ q2) (FF a2 q2 b2) (BB a2 b2) ((z:ℚ) + 1) ((h:ℚ) + 1)
        ≤ sP a1 * c1 (PP q1 b1) (QQ q2) (FF a2 q2 b2) (BB a2 b2) ((z:ℚ) + 1) ((h:ℚ) + 1) := by
      nlinarith
    simp only [one_mul] at hbase
    linarith

end UnicyclicConnectedSets
