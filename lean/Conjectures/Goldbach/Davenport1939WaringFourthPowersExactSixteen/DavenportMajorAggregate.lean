import Conjectures.Goldbach.Davenport1939WaringFourthPowersExactSixteen.DavenportMajorModel

open MeasureTheory Filter Finset
open scoped BigOperators Topology
namespace DavenportMajorAggregate
open AnalyticNumberTheory.AdditiveNumberTheory
open DavenportWideArcs DavenportWaringDissection DavenportMajorModel
noncomputable section

def W (P n : ℕ) (α : ℝ) : ℂ := waringSum 4 P α ^16 * e (-α*n)

def modelArc (P n q a : ℕ) : ℂ :=
  ∫ β in (-radius P q)..radius P q, quarticModel P q a β ^16 * e (-(a/(q:ℝ)+β)*n)

def A (P n : ℕ) : ℂ := ∑ q ∈ Icc 1 (cut P), ∑ a ∈ coprimeResidues q, modelArc P n q a

def Err (P : ℕ) : ℝ := (3+4*Real.pi)*(P:ℝ)^(3/4:ℝ)

set_option maxHeartbeats 800000 in
theorem Err_nonneg (P : ℕ) : 0 ≤ Err P := by unfold Err; positivity

set_option maxHeartbeats 800000 in
theorem continuousW (P n : ℕ) : Continuous (W P n) :=
  ((continuous_genExpSum _ _ _).pow _).mul (continuous_e.comp (continuous_id.neg.mul continuous_const))

set_option maxHeartbeats 800000 in
private theorem radius_eq_waring {P q : ℕ} (hP : 2 ≤ P) (hq : 0 < q) :
    1/((q:ℝ)*recipSpan P) = radius P q := by
  have hp := (span_pos hP).ne'
  have hq' : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  unfold radius recipSpan
  field_simp

set_option maxHeartbeats 800000 in
private theorem pair_error {P q a : ℕ} (n : ℕ) (hP : 2 ≤ P) (hq : 0 < q) (hqU : q ≤ cut P) :
      ‖(∫ α in majorArc q (a:ℤ) (recipSpan P), W P n α) - modelArc P n q a‖ ≤
      (16*2^14:ℝ)*(Err P*(∫ β in (-radius P q)..radius P q, ‖quarticModel P q a β‖^15) +
         (2*radius P q)*(Err P)^16) := by
  let r := radius P q
  let F (β : ℝ) := waringSum 4 P (a/(q:ℝ)+β)
  let M (β : ℝ) := quarticModel P q a β
  let G (β : ℝ) := e (-(a/(q:ℝ)+β)*n)
  let D := Err P
  let B : ℝ := 16*2^14
  have hD := Err_nonneg P
  have hab : -r ≤ r := by have := radius_nonneg (q:=q) hP; dsimp [r]; linarith
  have hp : 0 < recipSpan P := inv_pos.mpr (span_pos hP)
  rw [setIntegral_majorArc_eq _ (by omega) _ hp, radius_eq_waring hP hq, modelArc]
  change ‖(∫ β in (-r)..r, F β ^16*G β) - (∫ β in (-r)..r, M β ^16*G β)‖ ≤ _
  have HF : Continuous F := (continuous_genExpSum _ _ _).comp (continuous_const.add continuous_id)
  have HM : Continuous M := continuous_model _ _ _
  have HG : Continuous G := continuous_e.comp
    ((continuous_const.add continuous_id).neg.mul continuous_const)
  have HI : Continuous (fun β => F β ^16*G β) := (HF.pow 16).mul HG
  have HJ : Continuous (fun β => M β ^16*G β) := (HM.pow 16).mul HG
  rw [← intervalIntegral.integral_sub (f := fun β => F β^16*G β)
    (g := fun β => M β^16*G β) (HI.intervalIntegrable _ _) (HJ.intervalIntegrable _ _)]
  have hdM : Continuous (fun β => D*‖M β‖^15) :=
    continuous_const.mul (HM.norm.pow 15)
  have hgI : Continuous (fun β => B*(D*‖M β‖^15 + D^16)) :=
    continuous_const.mul (hdM.add continuous_const)
  have hh (β : ℝ) (hβ : β ∈ Set.Icc (-r) r) :
      ‖F β ^16*G β - M β ^16*G β‖ ≤ B*(D*‖M β‖^15 + D^16) := by
    rw [← sub_mul,norm_mul,show ‖G β‖=1 from norm_e _,mul_one]
    exact norm_pow16_error _ _ (point_error hP hq hqU (abs_le.mpr hβ))
  have Hint :
      (∫ β in (-r)..r, ‖F β ^16*G β - M β ^16*G β‖) ≤
       ∫ β in (-r)..r, B*(D*‖M β‖^15 + D^16) :=
    intervalIntegral.integral_mono_on hab ((HI.sub HJ).norm.intervalIntegrable _ _)
      (hgI.intervalIntegrable _ _) hh
  calc
    _ ≤ (∫ β in (-r)..r, ‖F β^16*G β - M β^16*G β‖) :=
      intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ _ := Hint
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
        (f:=fun β => D*‖M β‖^15) (g:=fun _ => D^16)
        (hdM.intervalIntegrable _ _) intervalIntegrable_const,intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const,smul_eq_mul,show r- -r=2*r by ring]

set_option maxHeartbeats 800000 in
private theorem card_residue_le (q : ℕ) : (coprimeResidues q).card ≤ q := by
  unfold coprimeResidues
  exact (card_filter_le _ _).trans_eq (card_range q)

set_option maxHeartbeats 800000 in
private theorem arc_width_sum_bound {P : ℕ} (hP : 2 ≤ P) :
    (∑ q ∈ Icc 1 (cut P), ∑ _a ∈ coprimeResidues q, 2*radius P q) ≤
      2*(P:ℝ)^(-5/2:ℝ) := by
  have hPos : (0:ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  calc
    _ ≤ ∑ _q ∈ Icc 1 (cut P), 2*span P := by
      apply sum_le_sum
      intro q hq
      have hq' : (0:ℝ) < q := Nat.cast_pos.mpr (by have := (mem_Icc.mp hq).1; omega)
      have hc : ((coprimeResidues q).card:ℝ) ≤ q := by exact_mod_cast card_residue_le q
      rw [sum_const,nsmul_eq_mul,radius]
      calc
        _ ≤ (q:ℝ)*(2*(span P/(q:ℝ))) :=
          mul_le_mul_of_nonneg_right hc (by have := span_pos hP; positivity)
        _ = _ := by field_simp
    _ = 2*span P*(cut P:ℝ) := by simp [Nat.card_Icc,nsmul_eq_mul,mul_comm,mul_left_comm]
    _ ≤ 2*span P*(P:ℝ)^(3/4:ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by have := span_pos hP; positivity)
    _ = _ := by rw [mul_assoc,span,← Real.rpow_add hPos]; norm_num

set_option maxHeartbeats 800000 in
private theorem sum_q_weight_le (Q : ℕ) :
    (∑ q ∈ Icc 1 Q, ∑ _a ∈ coprimeResidues q, (q:ℝ)^(-15/4:ℝ)) ≤
      ∑' q : ℕ, (q:ℝ)^(-11/4:ℝ) := by
  have hs := Real.summable_nat_rpow.mpr (show (-11/4:ℝ) < -1 by norm_num)
  refine le_trans ?_ (hs.sum_le_tsum (Icc 1 Q) (fun _ _ => by positivity))
  apply sum_le_sum
  intro q hq
  have hp : (0:ℝ) < q := Nat.cast_pos.mpr (by have := (mem_Icc.mp hq).1; omega)
  have H : ((coprimeResidues q).card:ℝ) ≤ q := by exact_mod_cast card_residue_le q
  rw [sum_const,nsmul_eq_mul]
  calc
    _ ≤ (q:ℝ)*(q:ℝ)^(-15/4:ℝ) := mul_le_mul_of_nonneg_right H (by positivity)
    _ = _ := by
      nth_rw 1 [← Real.rpow_one (q:ℝ)]
      rw [← Real.rpow_add hp]
      norm_num

set_option maxHeartbeats 800000 in
theorem major_approximation :
    ∃ C : ℝ, 0 < C ∧ ∀ (P n : ℕ), 2 ≤ P →
      ‖majorArcIntegral (W P n) (cut P:ℝ) (recipSpan P) - A P n‖ ≤
        C*(P:ℝ)^(47/4:ℝ) := by
  obtain ⟨K,hK,hKC⟩ := normalized_complete_bound
  let L := K^15*DavenportVariableTail.totalWeight 15 4*(∑' q : ℕ, (q:ℝ)^(-11/4:ℝ))
  let h : ℝ := 3+4*Real.pi
  let B : ℝ := 16*2^14
  have hL : 0 ≤ L := mul_nonneg
    (mul_nonneg (pow_nonneg hK.le _) (DavenportVariableTail.totalWeight_nonneg _ _))
    (tsum_nonneg (fun _ => by positivity))
  have hh : 0 < h := by dsimp [h]; positivity
  refine ⟨B*(h*L+2*h^16),by dsimp [B]; positivity,fun P n hP => ?_⟩
  have hp : (0:ℝ)<P := by exact_mod_cast (show 0 < P by omega)
  have hp1 : (1:ℝ)≤P := by exact_mod_cast (show 1 ≤ P by omega)
  let T := Icc 1 (cut P)
  let S := fun q => coprimeResidues q
  let G := fun q a => ∫ β in (-radius P q)..radius P q, ‖quarticModel P q a β‖^15
  have bs : (∑ q ∈ T, ∑ a ∈ S q, G q a) ≤ L*(P:ℝ)^11 := by
    calc
      _ ≤ ∑ q ∈ T, ∑ _a ∈ S q,
          (K^15*DavenportVariableTail.totalWeight 15 4*(P:ℝ)^11)*(q:ℝ)^(-15/4:ℝ) := by
        apply sum_le_sum
        intro q hq
        have hq1 := (mem_Icc.mp hq).1
        apply sum_le_sum
        intro a ha
        exact model_moment15_le hP (by omega) hK.le (hKC q a hq1 (mem_filter.mp ha).2)
      _ ≤ _ := by
        simp only [← mul_sum]
        refine (mul_le_mul_of_nonneg_left (sum_q_weight_le (cut P)) ?_).trans_eq ?_
        · exact mul_nonneg (mul_nonneg (by positivity) (DavenportVariableTail.totalWeight_nonneg _ _)) (by positivity)
        · dsimp [L]; ring
  rw [majorArcIntegral_eq_sum_of_continuous (continuousW _ _) (dissection_parameters hP).2,
    A, majorArcDenoms, Nat.floor_natCast, ← sum_sub_distrib]
  have hh₀ : 0 ≤ Err P := Err_nonneg P
  simp only [← sum_sub_distrib]
  calc
    _ ≤ ∑ q ∈ T, ∑ a ∈ S q, ‖(∫ α in majorArc q (a:ℤ) (recipSpan P), W P n α) - modelArc P n q a‖ :=
      (norm_sum_le _ _).trans (sum_le_sum (fun _ _ => norm_sum_le _ _))
    _ ≤ ∑ q ∈ T, ∑ a ∈ S q, B*(Err P*G q a+(2*radius P q)*Err P^16) := by
      exact sum_le_sum (fun q hq => sum_le_sum (fun _ _ =>
        pair_error n hP (by have := (mem_Icc.mp hq).1; omega) (mem_Icc.mp hq).2))
    _ = B*(Err P*(∑ q ∈ T, ∑ a ∈ S q, G q a) +
       (∑ q ∈ T, ∑ _a ∈ S q, 2*radius P q)*Err P^16) := by
      simp only [mul_add,sum_add_distrib,mul_sum,sum_mul,mul_assoc]
    _ ≤ B*(Err P*(L*(P:ℝ)^11) + (2*(P:ℝ)^(-5/2:ℝ))*Err P^16) := by
      refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left bs hh₀)
        (mul_le_mul_of_nonneg_right (arc_width_sum_bound hP) (by positivity))) (by dsimp [B]; positivity)
    _ = B*((h*L)*(P:ℝ)^(47/4:ℝ)+(2*h^16)*(P:ℝ)^(19/2:ℝ)) := by
      change B*((h*(P:ℝ)^(3/4:ℝ))*(L*(P:ℝ)^11) +
         (2*(P:ℝ)^(-5/2:ℝ))*(h*(P:ℝ)^(3/4:ℝ))^16) = _
      rw [←Real.rpow_natCast (P:ℝ) 11, mul_pow,← Real.rpow_natCast ((P:ℝ)^(3/4:ℝ)) 16,
        ← Real.rpow_mul hp.le]
      have he1 : (P:ℝ)^(3/4:ℝ)*(P:ℝ)^(11:ℝ)=(P:ℝ)^(47/4:ℝ) := by
        rw [← Real.rpow_add hp]; norm_num
      have he2 : (P:ℝ)^(-5/2:ℝ)*(P:ℝ)^((3/4:ℝ)*(16:ℕ))=(P:ℝ)^(19/2:ℝ) := by
        rw [← Real.rpow_add hp]; norm_num
      rw [← he1,← he2]
      ring
    _ ≤ _ := by
      have hRate : (P:ℝ)^(19/2:ℝ) ≤ (P:ℝ)^(47/4:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
      have hB : 0 ≤ B := by dsimp [B]; positivity
      have heq : B*(h*L+2*h^16)*(P:ℝ)^(47/4:ℝ) =
          B*((h*L)*(P:ℝ)^(47/4:ℝ)+(2*h^16)*(P:ℝ)^(47/4:ℝ)) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hRate (by positivity : 0 ≤ 2*h^16))) hB

set_option maxHeartbeats 800000 in
/-- Radius after changing the arc variable from β to P⁴β. -/
theorem gammaRadius_eq {P q : ℕ} (hP : 2 ≤ P) :
    radius P q*(P:ℝ)^4 = (P:ℝ)^(3/4:ℝ)/q := by
  have hp : (0:ℝ) < P := Nat.cast_pos.mpr (by omega)
  rw [radius,div_mul_eq_mul_div,span,← Real.rpow_natCast (P:ℝ) 4,← Real.rpow_add hp]
  norm_num

def termPhase (n q a : ℕ) : ℂ := e (-(a:ℝ)*n/q)

set_option maxHeartbeats 800000 in
private theorem modelArc_eq {P n q a : ℕ} (hP : 2 ≤ P) :
    modelArc P n q a =
      (P:ℂ)^12 * ((AnalyticNumberTheory.ExponentialSums.completeExpSum q a 4/(q:ℂ))^16 *
      termPhase n q a *
      DavenportVariableTail.truncatedIntegral 16 4 ((P:ℝ)^(3/4:ℝ)/q) (n/(P:ℝ)^4)) := by
  let p : ℝ := (P:ℝ)^4
  let c := AnalyticNumberTheory.ExponentialSums.completeExpSum q a 4/(q:ℂ)
  let r := radius P q
  let J := fun γ => waringOscillatoryIntegral 4 γ^16 * e (-γ*(n/p))
  have hP₀ : (0:ℝ) < P := Nat.cast_pos.mpr (by omega)
  have hp : p ≠ 0 := pow_ne_zero _ hP₀.ne'
  have HE (β : ℝ) :
      quarticModel P q a β^16 * e (-(a/(q:ℝ)+β)*n) =
        ((c*(P:ℂ))^16 * termPhase n q a) * J (β*p) := by
    have h1 : -(a/(q:ℝ)+β)*(n:ℝ) = -(a:ℝ)*n/q+(-β*p*(n/p)) := by
      field_simp [hp]
      ring
    rw [h1,e_add]
    simp only [J, quarticModel,p,c,termPhase,mul_pow]
    ring
  unfold modelArc
  simp_rw [HE]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_right J hp]
  change ((c*(P:ℂ))^16 * termPhase n q a) *
      (p⁻¹ • ∫ γ in (-r*p)..(r*p), J γ) = _
  rw [neg_mul,show r*p = (P:ℝ)^(3/4:ℝ)/q from gammaRadius_eq hP]
  change (c*(P:ℂ))^16 * termPhase n q a *
      (p⁻¹ • DavenportVariableTail.truncatedIntegral 16 4 ((P:ℝ)^(3/4:ℝ)/q) (n/p)) = _
  rw [Complex.real_smul,Complex.ofReal_inv,show Complex.ofReal p = (P:ℂ)^4 by simp [p],mul_pow]
  have hpC : (P:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

def truncMain (P n : ℕ) : ℂ := ∑ q ∈ Icc 1 (cut P), waringSingularTerm 4 16 n q *
  DavenportVariableTail.truncatedIntegral 16 4 ((P:ℝ)^(3/4:ℝ)/q) (n/(P:ℝ)^4)

set_option maxHeartbeats 800000 in
theorem A_eq {P n : ℕ} (hP : 2 ≤ P) : A P n = (P:ℂ)^12 * truncMain P n := by
  unfold A truncMain
  simp_rw [modelArc_eq hP, ← mul_sum]
  congr 1
  apply sum_congr rfl
  intro q _
  rw [waringSingularTerm, sum_mul]
  apply sum_congr rfl
  intro a _
  rfl

set_option maxHeartbeats 800000 in
theorem truncMain_limit {ι : Type*} {l : Filter ι} (P n : ι → ℕ) (hP : Tendsto P l atTop) :
    Tendsto (fun i => truncMain (P i) (n i) -
      waringSingularSeries 4 16 (n i)*waringSingularIntegral 16 4 (n i/(P i:ℝ)^4)) l (𝓝 0) := by
  have hC : Tendsto (fun i => (P i:ℝ)^(3/4:ℝ)) l atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (tendsto_natCast_atTop_atTop.comp hP)
  have hCut : Tendsto (fun i => cut (P i)) l atTop := tendsto_nat_floor_atTop.comp hC
  exact DavenportVariableTail.variable_window_tendsto (by omega) (by omega) (fun i => cut (P i))
    (fun i => (P i:ℝ)^(3/4:ℝ)) (fun i => n i/(P i:ℝ)^4) n hCut hC

end
end DavenportMajorAggregate
