import Conjectures.Goldbach.GmxRoughFifthMass.SieveCert

/-! Analytic closure on the entire half-line L ≥ 800, with the residual
hypothesis in the normalization used by the truncated Selberg vectors. -/
noncomputable section
namespace Conjectures.Goldbach.GmxRoughFifthMass.Tail
open Real

def c : ℝ := 4573/185000
def A (L : ℝ) := (742/1000)*L/(37/10)
def off (L : ℝ) := 2*(31/10)*(11/20*L+6)*log (L/(37/10))*exp (237/100*A L - L/2)
def main (I : ℝ) := 37/10*(1-2*I/(237/100))
def principal (L : ℝ) := 31/10 * exp (-(L/2))
def residual (L I : ℝ) := main I/L - principal L - off L

theorem exponent (L : ℝ) : 237/100*A L - L/2 = -(c*L) := by unfold A c; ring

private lemma exp_aux (n : ℕ) (x : ℝ) (hx : (n:ℝ) ≤ x) :
    (27182/10000 : ℝ)^n * (1+(x-n)/16)^16 ≤ exp x := by
  have h : (27182/10000 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  calc
    _ ≤ exp 1 ^ n * exp ((x-n)/16)^16 := by
      have hh : 0 ≤ 1+(x-n)/16 := by linarith
      gcongr
      linarith [add_one_le_exp ((x-n)/16)]
    _ = exp x := by
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
      congr 1
      push_cast
      ring

lemma exp800 : 380000000 ≤ exp (c*800) := by
  apply le_trans _ (exp_aux 19 _ (by norm_num [c]))
  norm_num [c]

lemma log800 : log (800/(37/10)) ≤ 27/5 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  apply le_trans _ (exp_aux 5 _ (by norm_num))
  norm_num

lemma log_majorant {L : ℝ} (hl : 800 ≤ L) :
    log (L/(37/10)) ≤ (27/5)*(L/800) := by
  have ht : 1 ≤ L/800 := by linarith
  rw [show L/(37/10) = (800/(37/10))*(L/800) by ring,
    Real.log_mul (by norm_num) (by linarith)]
  linarith [Real.log_le_sub_one_of_pos (show 0 < L/800 by linarith),log800]

/-- A cubic polynomial envelope is enough even for the log factor. -/
lemma cubic {L k : ℝ} (hl : 800 ≤ L) (hk : 3/800 ≤ k) :
    (L/800)^3 * exp (-(k*L)) ≤ exp (-(k*800)) := by
  have ht : 1 ≤ L/800 := by linarith
  calc
    _ ≤ exp (L/800-1)^3 * exp (-(k*L)) := by
      gcongr
      linarith [Real.add_one_le_exp (L/800-1)]
    _ = exp ((3:ℕ)*(L/800-1) + -(k*L)) := by rw [exp_add,exp_nat_mul]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hk)]

theorem off_le {L : ℝ} (hl : 800 ≤ L) : L * (off L / (61/50)) ≤ 26/1000 := by
  let t := L/800
  have ht : 1 ≤ t := by dsimp [t]; linarith
  have ht0 : 0 ≤ t := by linarith
  have h0 : 0 ≤ L := by linarith
  have hlog : 0 ≤ log (L/(37/10)) := Real.log_nonneg (by linarith)
  have hlin : 11/20*L+6 ≤ 446*t := by dsimp [t]; linarith
  have hd : exp (-(c*800)) ≤ 1/380000000 := by
    rw [exp_neg, one_div]
    exact (inv_le_inv₀ (exp_pos _) (by norm_num)).mpr exp800
  unfold off
  rw [exponent]
  calc
    _ ≤ (800*t) * (2*(31/10)*(446*t)*(27/5*t)*exp (-(c*L))/(61/50)) := by
      have hL : L ≤ 800*t := by dsimp [t]; linarith
      have hlg : log (L/(37/10)) ≤ 27/5*t := log_majorant hl
      gcongr
    _ = (800 * 2*(31/10)*446*(27/5)/(61/50)) * (t^3 * exp (-(c*L))) := by ring
    _ ≤ (800 * 2*(31/10)*446*(27/5)/(61/50)) * (1/380000000) := by
      exact mul_le_mul_of_nonneg_left ((cubic hl (by norm_num [c] : 3/800 ≤ c)).trans hd)
        (by norm_num)
    _ ≤ _ := by norm_num

theorem secondary_le {L : ℝ} (hl : 800 ≤ L) :
    L * (principal L / (61/50) + loss L) ≤ 1/100000 := by
  have h0 : 0 ≤ L := by linarith
  have hs : exp (-(L/6)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hu : exp (-L) ≤ exp (-(L/2)) := exp_le_exp.mpr (by linarith)
  have hp := (exp_pos (-(L/2))).le
  have hb : principal L/(61/50) + loss L ≤ 4*L*exp (-(L/2)) := by
    unfold principal loss
    have h1 := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*L by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 hp
    have h3 := mul_le_mul_of_nonneg_left hu h0
    have h4 := mul_le_mul_of_nonneg_right hl hp
    linarith
  have he : exp (-((1/2)*800)) ≤ 1/2^40 := by
    rw [exp_neg, one_div ((2:ℝ)^40), inv_le_inv₀ (exp_pos _) (by norm_num)]
    calc
      (2:ℝ)^40 ≤ exp 1 ^ 40 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 40
      _ ≤ _ := by rw [← exp_nat_mul, exp_le_exp]; norm_num
  have hs' : (L/800)^2 ≤ (L/800)^3 :=
    pow_le_pow_right₀ (by linarith) (by decide)
  calc
    _ ≤ L*(4*L*exp (-(L/2))) := mul_le_mul_of_nonneg_left hb h0
    _ = 4*800^2*((L/800)^2*exp (-((1/2)*L))) := by ring
    _ ≤ 4*800^2*((L/800)^3*exp (-((1/2)*L))) := by gcongr
    _ ≤ 4*800^2*(1/2^40) :=
      mul_le_mul_of_nonneg_left ((cubic hl (by norm_num : (3:ℝ)/800 ≤ 1/2)).trans he)
        (by norm_num)
    _ ≤ _ := by norm_num

theorem required_le {L : ℝ} (hl : 800 ≤ L) : required L ≤ 963/1000 := by
  apply le_trans (required_upper hl Real.log_two_lt_d9.le (by norm_num))
  norm_num

theorem tail_bound {L R I : ℝ} (hl : 800 ≤ L) (hi : I ≤ 756/1000)
    (hr : residual L I ≤ R) :
    required L + 108/1000 ≤ coefficient L R := by
  have hp : 0 < L := by linarith
  have h := mul_le_mul_of_nonneg_left hr hp.le
  unfold residual at h
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hp.ne'] at h
  unfold main at h
  unfold coefficient
  linarith only [h,hi,required_le hl,off_le hl,secondary_le hl]

end Conjectures.Goldbach.GmxRoughFifthMass.Tail
