import Mathlib

theorem Conjectures.Tfc.Q4ReferencePhysicalEnergy : (by
  classical
  exact
    ∀ (I : Type) (v b y : I → ℝ) (A B D E : ℝ),
      (∀ t, 0 ≤ v t ∧ v t ≤ 1 ∧ 855/10000 ≤ b t ∧
        |v t * b t| ≤ 902/1000 ∧ |(1-v t)*b t| ≤ 164/1000 ∧
        |y t-b t| < 3/(10 : ℝ)^15) →
      D = A+B →
      HasDerivAt (fun s : ℝ => s^3*(A/2+B/4)-s^4*D/3) 0 1 →
      E = A/2+B/4-D/3 →
      (∀ t, let W := y t+(v t)^4*(y t)^5
        0 < y t ∧ 0 ≤ W ∧ v t*W < 3 ∧ (1-v t)*W < 12/25) ∧
        B = 2*A/7 ∧ E = A/7) := by
  intro I v b y A B D E hpt hD hder hE
  have hB : B = 2*A/7 := by
    have hd1 : HasDerivAt (fun s : ℝ => s^3) (3 : ℝ) 1 := by
      simpa using hasDerivAt_pow 3 (1 : ℝ)
    have hd2 : HasDerivAt (fun s : ℝ => s^4) (4 : ℝ) 1 := by
      simpa using hasDerivAt_pow 4 (1 : ℝ)
    have hd3 : HasDerivAt (fun s : ℝ => s^3*(A/2+B/4)-s^4*D/3)
        (3*(A/2+B/4)-4*D/3) 1 :=
      (hd1.mul_const (A/2+B/4)).sub ((hd2.mul_const D).div_const 3)
    have hzero : 0 = 3*(A/2+B/4)-4*D/3 := hder.unique hd3
    rw [hD] at hzero
    linarith
  have hE2 : E = A/7 := by linarith
  refine ⟨fun t => ?_, hB, hE2⟩
  obtain ⟨hv0, hv1, hb, hvb, hcb, herr⟩ := hpt t
  have h1v : 0 ≤ 1 - v t := by linarith
  have h1v1 : 1 - v t ≤ 1 := by linarith
  have herr2 : |y t - b t| ≤ 3/(10 : ℝ)^15 := le_of_lt herr
  have hy : 0 < y t := by
    have hk : (855 : ℝ)/10000 - 3/(10 : ℝ)^15 > 0 := by norm_num
    have hneg := (abs_lt.mp herr).1
    linarith
  have hpa : v t * (y t - b t) ≤ 3/(10 : ℝ)^15 := by
    have hz : v t * (y t - b t) ≤ v t * |y t - b t| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hv0
    have hx : v t * |y t - b t| ≤ 1 * |y t - b t| :=
      mul_le_mul_of_nonneg_right hv1 (abs_nonneg _)
    have hw : 1 * |y t - b t| ≤ 1 * (3/(10 : ℝ)^15) :=
      mul_le_mul_of_nonneg_left herr2 zero_le_one
    linarith
  have hpc : (1 - v t) * (y t - b t) ≤ 3/(10 : ℝ)^15 := by
    have hz : (1 - v t) * (y t - b t) ≤ (1 - v t) * |y t - b t| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) h1v
    have hx : (1 - v t) * |y t - b t| ≤ 1 * |y t - b t| :=
      mul_le_mul_of_nonneg_right h1v1 (abs_nonneg _)
    have hw : 1 * |y t - b t| ≤ 1 * (3/(10 : ℝ)^15) :=
      mul_le_mul_of_nonneg_left herr2 zero_le_one
    linarith
  have ha1 : v t * y t ≤ 91/100 := by
    have hdec : v t * y t = v t * b t + v t * (y t - b t) := by ring
    have hq : v t * b t ≤ 902/1000 := le_trans (le_abs_self _) hvb
    have hn : (902 : ℝ)/1000 + 3/(10 : ℝ)^15 ≤ 91/100 := by norm_num
    linarith
  have hc1 : (1 - v t) * y t ≤ 1/5 := by
    have hdec : (1 - v t) * y t = (1 - v t) * b t + (1 - v t) * (y t - b t) := by ring
    have hq : (1 - v t) * b t ≤ 164/1000 := le_trans (le_abs_self _) hcb
    have hn : (164 : ℝ)/1000 + 3/(10 : ℝ)^15 ≤ 1/5 := by norm_num
    linarith
  have ha0 : 0 ≤ v t * y t := mul_nonneg hv0 hy.le
  have hc0 : 0 ≤ (1 - v t) * y t := mul_nonneg h1v hy.le
  show 0 < y t ∧ 0 ≤ y t + (v t)^4*(y t)^5 ∧
      v t * (y t + (v t)^4*(y t)^5) < 3 ∧
      (1 - v t) * (y t + (v t)^4*(y t)^5) < 12/25
  refine ⟨hy, ?_, ?_, ?_⟩
  · positivity
  · have hr : v t * (y t + (v t)^4*(y t)^5) = v t * y t + (v t * y t)^5 := by ring
    have hp : (v t * y t)^5 ≤ (91/100 : ℝ)^5 := pow_le_pow_left₀ ha0 ha1 5
    have hn : (91/100 : ℝ)^5 + 91/100 < 3 := by norm_num
    rw [hr]
    linarith
  · have hr : (1 - v t) * (y t + (v t)^4*(y t)^5) =
        (1 - v t) * y t + ((1 - v t) * y t) * (v t * y t)^4 := by ring
    have hp : (v t * y t)^4 ≤ (91/100 : ℝ)^4 := pow_le_pow_left₀ ha0 ha1 4
    have hm1 : ((1 - v t) * y t) * (v t * y t)^4 ≤ (1/5 : ℝ) * (v t * y t)^4 :=
      mul_le_mul_of_nonneg_right hc1 (pow_nonneg ha0 4)
    have hm2 : (1/5 : ℝ) * (v t * y t)^4 ≤ (1/5 : ℝ) * (91/100 : ℝ)^4 :=
      mul_le_mul_of_nonneg_left hp (by norm_num)
    have hn : (1/5 : ℝ) * (91/100 : ℝ)^4 + 1/5 < 12/25 := by norm_num
    rw [hr]
    linarith
