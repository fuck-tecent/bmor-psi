import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledSelectorPrincipalUpper.Taylor
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedSelectorMoments.Moment
open MeasureTheory Set Real ConcentratedMoments
namespace DoubledUpper
noncomputable section
def polySum : List (ℝ × ℕ) → ℝ → ℝ
  | [], _ => 0
  | (c,n)::l, u => c*mon n u + polySum l u
def polyValue : List (ℝ × ℕ) → ℝ
  | [] => 0
  | (c,n)::l => c*value n + polyValue l
theorem polyIntegral (l : List (ℝ × ℕ)) : IntegrableOn (polySum l) (Ioi 0) ∧
    (∫ u in Ioi 0, polySum l u) = exp 84 * polyValue l := by
  induction l with
  | nil => simp [polySum, polyValue]
  | cons t l ih =>
    rcases t with ⟨c,n⟩
    have h := (moment n).1.const_mul c
    change IntegrableOn (fun u => c*mon n u + polySum l u) _ ∧ _
    refine ⟨h.add ih.1, ?_⟩
    simp only [polySum,polyValue, integral_add h ih.1,integral_const_mul,(moment n).2,ih.2]
    ring
end
end DoubledUpper
open DoubledUpper
set_option maxRecDepth 6500 in
set_option maxHeartbeats 1400000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledSelectorPrincipalUpper : (by
  classical
  exact
    (Real.pi/8)*(∫ u : ℝ in Set.Ioi (0 : ℝ),
      u^66*Real.exp (84*(1-u))*Real.sinc (2*Real.pi*(u-1))^2) ≤ 43/100) := by
  let a : ℝ := (628318/100000:ℝ)^2/3
  let b : ℝ := 2*(628320/100000:ℝ)^4/45
  let c : ℝ := (628318/100000:ℝ)^6/315
  let d : ℝ := 2*(628320/100000:ℝ)^8/14175
  let f := fun u:ℝ => mon 66 u*sinc (2*π*(u-1))^2
  let terms : List (ℝ × ℕ) := [(1-a+b-c+d,66),(2*a-4*b+6*c-8*d,67),(-a+6*b-15*c+28*d,68),(-4*b+20*c-56*d,69),(b-15*c+70*d,70),(6*c-56*d,71),(-c+28*d,72),(-8*d,73),(d,74)]
  let P := polySum terms
  let v := polyValue terms
  have hle (u:ℝ) : f u ≤ P u := by
    let z := u-1
    have hp : 0 ≤ 2*π := by positivity
    have hu : 2*π ≤ (628320/100000:ℝ) := by linarith [pi_lt_d20]
    have hl : (628318/100000:ℝ) ≤ 2*π := by linarith [pi_gt_d20]
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : 0 ≤ (628318/100000:ℝ)) hl 2) (show 0 ≤ z^2 by positivity)
    have h4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hu 4) (show 0 ≤ z^4 by positivity)
    have h6 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : 0 ≤ (628318/100000:ℝ)) hl 6) (show 0 ≤ z^6 by positivity)
    have h8 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hu 8) (show 0 ≤ z^8 by positivity)
    have hsel : sinc (2*π*z)^2 ≤ 1-a*z^2+b*z^4-c*z^6+d*z^8 := by
      have hs := DoubledUpper.sinc_upper (2*π*z)
      dsimp only [a,b,c,d]
      linarith only [hs,h2,h4,h6,h8]
    have h := mul_le_mul_of_nonneg_left hsel (show 0 ≤ mon 66 u by unfold mon;positivity)
    dsimp only [f,P,terms,polySum,mon,z] at h ⊢
    linarith only [h]
  have hi : IntegrableOn f (Ioi 0) := by
    have hm : Continuous f := by dsimp only [f,mon];fun_prop
    refine (moment 66).1.norm.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
    change ‖mon 66 u*sinc (2*π*(u-1))^2‖ ≤ ‖mon 66 u‖
    rw [norm_mul]; apply mul_le_of_le_one_right (norm_nonneg _)
    simp only [Real.norm_eq_abs,abs_pow]
    simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_sinc_le_one _) 2
  have hI := setIntegral_mono_on hi (polyIntegral terms).1 measurableSet_Ioi (fun u _ => hle u)
  have hP : (∫ u:ℝ in Ioi 0,polySum terms u) = exp 84*v := (polyIntegral terms).2
  rw [hP] at hI
  have hv : 0 ≤ v := by norm_num [v,terms,polyValue,a,b,c,d,value,Nat.factorial]
  have he : exp 84 ≤ (2718282/1000000:ℝ)^84 := by
    rw [show exp 84 = exp 1^(84:ℕ) by norm_num [←exp_nat_mul]]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
  change π/8*(∫ u:ℝ in Ioi 0,f u) ≤ 43/100
  calc
    _ ≤ π/8*((2718282/1000000)^84*v) :=
      mul_le_mul_of_nonneg_left (hI.trans (mul_le_mul_of_nonneg_right he hv)) (by positivity)
    _ ≤ (314160/100000/8:ℝ)*((2718282/1000000)^84*v) := by
      apply mul_le_mul_of_nonneg_right (by linarith [pi_lt_d20]);positivity
    _ ≤ _ := by norm_num [v,terms,polyValue,a,b,c,d,value,Nat.factorial]
