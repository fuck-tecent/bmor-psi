import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.TailMoment

/-! Upper integer weights for the grid with six marked primes. The
logarithm estimate keeps the first term in the odd power series and
dominates all remaining coefficients by the cubic coefficient. -/

namespace Wang2.Tail.Six

def rate (a b : ℕ) : ℕ :=
  let k := b-a
  1000000000 * k * (12*a*b + k*k) / (6*a*b*(a+b)) + 2

def factor (b : ℕ) : ℕ :=
  let r := (b-17200)*500000 + b
  (2006*r + 9000000*b)*r / (b*b*(1158000-7*b)) + 1

private theorem upper_log {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    Real.log ((1+t)/(1-t)) ≤ 2*t + (2/3*t^3) * (1-t^2)⁻¹ := by
  have h := (hasSum_nat_add_iff' 1).mpr
    (Real.hasSum_log_sub_log_of_abs_lt_one (show |t| < 1 by rwa [abs_of_nonneg h0]))
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg t)
    (show t^2 < 1 by nlinarith)).mul_left (2/3*t^3)
  have hh : _ ≤ _ := hasSum_le (fun n => ?_) h hg
  · rw [Real.log_div (by positivity) (sub_pos.mpr h1).ne']
    norm_num at hh
    linarith
  · rw [show 2*(n+1)+1=3+2*n by omega, pow_add, pow_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [mul_one_div]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    push_cast
    linarith

private theorem log_ratio {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.log (b/a) ≤ (b-a)*(12*a*b+(b-a)*(b-a))/(6*a*b*(a+b)) := by
  have hb := ha.trans_le hab
  let t := (b-a)/(b+a)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hab) (by positivity)
  have ht' : t < 1 := (div_lt_one (by positivity : 0 < b+a)).mpr (by linarith)
  have he : b/a = (1+t)/(1-t) := by
    rw [eq_div_iff (sub_pos.mpr ht').ne']
    unfold t
    field_simp
    ring
  rw [he]
  apply (upper_log ht ht').trans
  apply le_of_eq
  rw [show 1-t^2 = 4*a*b/(b+a)^2 by unfold t; field_simp; ring]
  unfold t
  field_simp
  ring

private theorem round_up (n d : ℕ) (hd : 0 < d) : (n:ℝ)/d ≤ ((n/d+1:ℕ):ℝ) := by
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ n hd).le

theorem rate_bound {a b : ℕ} (ha : 10000 ≤ a) (hab : a ≤ b) (_hb : b ≤ 161820) :
    Real.log ((b:ℝ)/a) + 1/10^10 ≤ (rate a b:ℝ)/10^9 := by
  have ha' : 0 < a := by omega
  have hb' : 0 < b := by omega
  have h := round_up (1000000000*(b-a)*(12*a*b+(b-a)*(b-a))) (6*a*b*(a+b)) (by positivity)
  rw [Nat.cast_add, Nat.cast_one] at h
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_sub hab] at h
  have hr := log_ratio (show (0:ℝ) < a by positivity) (show (a:ℝ) ≤ b by exact_mod_cast hab)
  unfold rate
  dsimp only
  rw [Nat.cast_add, Nat.cast_ofNat]
  rw [div_eq_mul_inv] at h
  rw [div_eq_mul_inv (b := 6*(a:ℝ)*b*(a+b))] at hr
  linarith only [h, hr]

theorem factor_bound {b : ℕ} (hb : 17200 ≤ b) (hb' : b ≤ 72510) :
    charge (width 0.0172 ((b:ℝ)/10^6)) / (0.579-3.5 * ((b:ℝ)/10^6)) ≤
      (factor b:ℝ)/10^9 := by
  have hd : 0 < 1158000-7*b := by omega
  have hb0 : 0 < b := by omega
  let r := (b-17200)*500000+b
  let d := b*b*(1158000-7*b)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (round_up ((2006*r+9000000*b)*r) d (by unfold d; positivity))
  apply le_of_eq
  have hsub : 7*b ≤ 1158000 := by omega
  have hne : (1158000:ℝ)-7*b ≠ 0 := sub_ne_zero.mpr
    (by exact_mod_cast (show 1158000 ≠ 7*b by omega))
  have he : (0.579:ℝ)-3.5*((b:ℝ)/10^6) = (1158000-7*b)/2000000 := by ring
  rw [he]
  unfold charge width r d
  push_cast [Nat.cast_sub hb, Nat.cast_sub hsub]
  field_simp
  ring

end Wang2.Tail.Six
