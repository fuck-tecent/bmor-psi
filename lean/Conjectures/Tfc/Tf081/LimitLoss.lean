import Conjectures.Tfc.Tf081.LimitDen

open MeasureTheory Filter Topology Set TF082Q TF082.Seq
noncomputable section
namespace TF081

lemma lossSmall {k e t : ℝ} {f : X → ℝ}
    (hk : 1/2 ≤ k) (hk' : k ≤ 2) (he : 0 < e) (he' : e < 1/2) (ht : 0 < t) (ht' : t ≤ 1)
    (hf : TF082.valid f) (hc : caps e t f)
    (hd : Real.log (den k e t f) / (k*e^2) < t * loss) :
    0 ≤ Real.log (mass (-e) f) ∧ 0 ≤ Real.log (mass (t*e) f) ∧
    t * Real.log (mass (-e) f) + Real.log (mass (t*e) f) ≤ 12 * loss * t * e^2 := by
  have hl := Real.log_nonneg (bump_int hf hc.1).2.2
  have hr := Real.log_nonneg (bump_int hf hc.2).2.2
  refine ⟨hl,hr,?_⟩
  have hk0 : 0 < k := by linarith
  have hl' : t ≤ 6 * ea k e t := by
    unfold ea
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left ht' ht.le,ht,mul_nonneg hk0.le (show 0 ≤ 2*e+t*e^2 by positivity)]
  have hr' : 1 ≤ 6 * eb k e t := by
    unfold eb
    field_simp
    have hh : -1 ≤ -2*e+e^2 := by nlinarith
    nlinarith only [ht',hk',mul_le_mul_of_nonneg_left hh hk0.le]
  rw [den_log k hf hc] at hd
  have hc := loss_pos
  linarith only [mul_le_mul_of_nonneg_right hl' hl,mul_le_mul_of_nonneg_right hr' hr,
    (div_lt_iff₀ (mul_pos hk0 (sq_pos_of_pos he))).mp hd,
    mul_le_mul_of_nonneg_right hk' (show 0 ≤ t*loss*e^2 by positivity)]

lemma lossEstimate {e t a b L R : ℝ}
    (he : 0 < e) (he' : e < 1) (ht : 0 < t) (ht' : t ≤ 1)
    (hl : 0 ≤ L) (hr : 0 ≤ R) (h : t * L + R ≤ 12 * loss * t * e^2)
    (h1 : L + (2-e)*a = 3*b) (h2 : R + (2+t*e)*a = 3*b) :
    |a| ≤ 12*loss*e ∧ |b| ≤ 12*loss*e ∧ 1 - Real.exp (2*a-3*b) ≤ 12*loss*t*e^2 := by
  have heq : (1+t)*(3*b-2*a) = t*L + R := by
    linear_combination -t*h1 - h2
  have hb0 : 0 ≤ 3*b - 2*a := nonneg_of_mul_nonneg_right
    ((show 0 ≤ t*L + R by positivity).trans heq.ge) (by positivity)
  have hb : 3*b - 2*a ≤ 12*loss*t*e^2 := by
    linarith only [heq,h,mul_nonneg ht.le hb0]
  have hc := loss_pos
  have hd : 12*loss*t*e^2 ≤ 12*loss*e := by
    calc
      _ ≤ 12*loss*1*e^2 := by gcongr
      _ ≤ 12*loss*e := by rw [mul_one]; gcongr; nlinarith
  have ha : |a| ≤ 12*loss*e := by
    rw [abs_le]
    constructor
    · apply le_of_mul_le_mul_left _ (mul_pos ht he)
      linarith only [h2,h,hb0,mul_nonneg ht.le hl]
    · apply le_of_mul_le_mul_left _ he
      have hl' : L ≤ 12*loss*e^2 := by
        apply le_of_mul_le_mul_left _ ht
        linarith only [h,hr]
      linarith only [h1,hl',hb0]
  refine ⟨ha,?_,by linarith only [hb,Real.add_one_le_exp (2*a-3*b)]⟩
  rw [abs_le] at ha ⊢
  constructor <;> linarith only [ha.1,ha.2,hb0,hb,hd]

theorem priceLimit {e q : ℕ → ℝ} {r : ℝ} (he : ∀ n, 0 < e n)
    (hl : Tendsto e atTop (𝓝 0)) (hq : ∀ n, 0 < q n)
    (h : Tendsto (fun n => Real.log (q n) / e n) atTop (𝓝 r)) :
    Tendsto (fun n => (q n - 1)/e n) atTop (𝓝 r) := by
  have h1 := (h.mul hl).rexp
  rw [mul_zero,Real.exp_zero] at h1
  have h2 : Tendsto q atTop (𝓝 1) := by
    refine h1.congr fun n => ?_
    rw [div_mul_cancel₀ _ (he n).ne',Real.exp_log (hq n)]
  have h3 := h2.mul h
  rw [one_mul] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h h3 ?_ ?_
  · exact fun n => div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos (hq n)) (he n).le
  · intro n
    dsimp only
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (log_mul_ge (hq n)) (he n).le

end TF081
