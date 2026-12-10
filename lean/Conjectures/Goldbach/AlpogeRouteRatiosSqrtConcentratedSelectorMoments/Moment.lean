import Mathlib

/- 复用 243e13e4 版 AlpogeRoutePrincipalSelectorVariation 的 sinc 导数与 Gamma 积分。 -/
namespace ConcentratedMoments
open MeasureTheory Set
noncomputable section
private lemma gamma_moment {a : ℝ} (ha : 0 < a) :
    MeasureTheory.IntegrableOn (fun u : ℝ => u ^ (a - 1) * Real.exp (-(84 * u))) (Set.Ioi 0) ∧
    (∫ u : ℝ in Set.Ioi 0, u ^ (a - 1) * Real.exp (-(84 * u))) =
      (1 / 84 : ℝ) ^ a * Real.Gamma a := by
  constructor
  · have hconv : MeasureTheory.IntegrableOn
        (fun x : ℝ => Real.exp (-x) * x ^ (a - 1)) (Set.Ioi (84 * (0 : ℝ))) := by
      simpa only [mul_zero] using Real.GammaIntegral_convergent ha
    have hcomp : MeasureTheory.IntegrableOn
        (fun u : ℝ => Real.exp (-(84 * u)) * (84 * u) ^ (a - 1)) (Set.Ioi 0) :=
      (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
        (fun x : ℝ => Real.exp (-x) * x ^ (a - 1)) 0 (by norm_num : (0 : ℝ) < 84)).mpr hconv
    have hpos : (84 : ℝ) ^ (a - 1) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hmul : MeasureTheory.IntegrableOn
        (fun u : ℝ => ((84 : ℝ) ^ (a - 1))⁻¹ * (Real.exp (-(84 * u)) * (84 * u) ^ (a - 1))) (Set.Ioi 0) :=
      hcomp.const_mul ((84 : ℝ) ^ (a - 1))⁻¹
    refine MeasureTheory.IntegrableOn.congr_fun hmul ?_ measurableSet_Ioi
    intro u hu
    have hu0 : 0 < u := hu
    dsimp
    rw [Real.mul_rpow (by norm_num) hu0.le]
    field_simp [hpos]
  · exact Real.integral_rpow_mul_exp_neg_mul_Ioi ha (by norm_num : (0 : ℝ) < 84)

private lemma int_pow_moment (n : ℕ) :
    MeasureTheory.IntegrableOn (fun u : ℝ => u ^ n * Real.exp (-(84 * u))) (Set.Ioi 0) ∧
    (∫ u : ℝ in Set.Ioi 0, u ^ n * Real.exp (-(84 * u))) =
      (1 / 84 : ℝ) ^ (n + 1) * (n.factorial : ℝ) := by
  have hm := gamma_moment (a := (n : ℝ) + 1) (by positivity)
  have hcongr : ∀ u ∈ Set.Ioi (0 : ℝ),
      u ^ (((n : ℝ) + 1) - 1) * Real.exp (-(84 * u)) = u ^ n * Real.exp (-(84 * u)) := by
    intro u _
    rw [add_sub_cancel_right, Real.rpow_natCast]
  constructor
  · exact MeasureTheory.IntegrableOn.congr_fun hm.1 hcongr measurableSet_Ioi
  · rw [← MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr, hm.2,
      Real.Gamma_nat_eq_factorial,
      show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]


def mon (n : ℕ) (u : ℝ) := u^n*Real.exp (84*(1-u))
def value (n : ℕ) : ℝ := (1/84 : ℝ)^(n+1)*n.factorial

theorem moment (n : ℕ) : IntegrableOn (mon n) (Ioi 0) ∧
    (∫ u in Ioi 0, mon n u) = Real.exp 84 * value n := by
  have he : mon n = fun u : ℝ => Real.exp 84 * (u^n*Real.exp (-(84*u))) := by
    funext u
    dsimp only [mon]
    rw [show 84*(1-u) = 84 + -(84*u) by ring,Real.exp_add];ring
  rw [he,integral_const_mul,(int_pow_moment n).2]
  exact ⟨(int_pow_moment n).1.const_mul _,rfl⟩

def poly : List (ℕ × ℕ) → ℝ → ℝ
  | [], _ => 0
  | (c,n)::l,u => (c:ℝ)*mon n u + poly l u

def total : List (ℕ × ℕ) → ℝ
  | [] => 0
  | (c,n)::l => (c:ℝ)*value n + total l

theorem integrate (l : List (ℕ × ℕ)) : IntegrableOn (poly l) (Ioi 0) ∧
    (∫ u in Ioi 0, poly l u) = Real.exp 84*total l := by
  induction l with
  | nil => simp [poly,total]
  | cons v l ih =>
    rcases v with ⟨c,n⟩
    have h := (moment n).1.const_mul (c:ℝ)
    change IntegrableOn (fun u => (c:ℝ)*mon n u + poly l u) _ ∧ _
    refine ⟨h.add ih.1,?_⟩
    simp only [poly,total,integral_add h ih.1,integral_const_mul,(moment n).2,ih.2]
    ring

private theorem hExp : Real.exp 84 ≤ (68/25:ℝ)^84 := by
  rw [show (84:ℝ) = (84:ℕ)*1 by norm_num, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [Real.exp_one_lt_d9]) _

def L3 : List (ℕ × ℕ) := [(64,65), (280,66), (456,67), (328,68), (88,69)]
theorem eq3 (u : ℝ) : (1+u)^3*u^2*(Real.exp (84*(1-u))*(64*u^63+88*u^64)) = poly L3 u := by
  simp only [L3,poly,mon,Nat.cast_ofNat]; ring
set_option maxRecDepth 4000 in
theorem cap3 : (∫ u in Ioi 0, poly L3 u) ≤ 2100 := by
  rw [(integrate _).2]
  calc
    _ ≤ (68/25:ℝ)^84*total L3 := mul_le_mul_of_nonneg_right hExp (by norm_num [L3,total,value,Nat.factorial])
    _ ≤ _ := by norm_num [L3,total,value,Nat.factorial]
def L4 : List (ℕ × ℕ) := [(64,65), (344,66), (736,67), (784,68), (416,69), (88,70)]
theorem eq4 (u : ℝ) : (1+u)^4*u^2*(Real.exp (84*(1-u))*(64*u^63+88*u^64)) = poly L4 u := by
  simp only [L4,poly,mon,Nat.cast_ofNat]; ring
set_option maxRecDepth 4000 in
theorem cap4 : (∫ u in Ioi 0, poly L4 u) ≤ 3700 := by
  rw [(integrate _).2]
  calc
    _ ≤ (68/25:ℝ)^84*total L4 := mul_le_mul_of_nonneg_right hExp (by norm_num [L4,total,value,Nat.factorial])
    _ ≤ _ := by norm_num [L4,total,value,Nat.factorial]

set_option maxRecDepth 4000 in
theorem cap66 : (Real.pi/8)*(∫ u in Ioi 0, mon 66 u) ≤ 1 := by
  rw [(moment 66).2]
  have hp : Real.pi/8 ≤ 2/5 := by linarith only [Real.pi_lt_d4]
  have hv : 0 ≤ value 66 := by dsimp [value]; positivity
  calc
    _ ≤ (2/5)*((68/25:ℝ)^84*value 66) := mul_le_mul hp (mul_le_mul_of_nonneg_right hExp hv) (by positivity) (by norm_num)
    _ ≤ _ := by norm_num [value,Nat.factorial]

end
end ConcentratedMoments
