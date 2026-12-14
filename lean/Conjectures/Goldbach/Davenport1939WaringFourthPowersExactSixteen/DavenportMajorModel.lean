import Conjectures.Goldbach.Davenport1939WaringFourthPowersExactSixteen.DavenportWaringDissection
import Conjectures.Goldbach.Davenport1939WaringFourthPowersExactSixteen.DavenportVariableTail

/-!
Sharp quartic major-window comparison. The power-difference calculation below
uses the standard telescoping argument also documented in WaringMajorArcs.lean
(at origin 8639aa2a, adapted there from lixiang90, Apache-2.0).
-/
open MeasureTheory Filter Finset
open scoped BigOperators Topology
namespace DavenportMajorModel
open AnalyticNumberTheory.AdditiveNumberTheory
open AnalyticNumberTheory.ExponentialSums (completeExpSum completeExpSum_bound)
open DavenportWideArcs DavenportWaringDissection
noncomputable section

def quarticModel (P q a : ℕ) (β : ℝ) : ℂ :=
  (completeExpSum q a 4/(q:ℂ)) * (P:ℂ) * waringOscillatoryIntegral 4 (β*(P:ℝ)^4)

def radius (P q : ℕ) : ℝ := span P/q

theorem radius_nonneg {P q : ℕ} (hP : 2 ≤ P) : 0 ≤ radius P q :=
  div_nonneg (span_pos hP).le (Nat.cast_nonneg _)

theorem continuous_model (P q a : ℕ) : Continuous (quarticModel P q a) :=
  continuous_const.mul ((lipschitz_waringOscillatoryIntegral 4).continuous.comp
    (continuous_id.mul continuous_const))

theorem point_error {P q a : ℕ} (hP : 2 ≤ P) (hq : 0 < q) (hqU : q ≤ cut P)
    {β : ℝ} (hβ : |β| ≤ radius P q) :
    ‖waringSum 4 P (a/(q:ℝ)+β)-quarticModel P q a β‖ ≤
       (3+4*Real.pi)*(P:ℝ)^(3/4:ℝ) := by
  have h := norm_waringSum_majorArc_sub_integral_le 4 P a hq β
  rw [integral_waringPhase_eq_scaled] at h
  have H := quartic_major_error_scale hP hq hqU hβ
  simpa only [quarticModel, Complex.ofReal_natCast, mul_assoc] using h.trans H

private theorem norm_pow_error (z w : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) (s : ℕ) :
    ‖z ^ s - w ^ s‖ ≤ s * R ^ (s - 1) * ‖z - w‖ := by
  cases s with
  | zero => simp
  | succ s =>
    induction s with
    | zero => simp
    | succ s ih =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [show z ^ (s + 1 + 1) - w ^ (s + 1 + 1) =
          z * (z ^ (s + 1) - w ^ (s + 1)) + w ^ (s + 1) * (z - w) by ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul, norm_mul, norm_pow]
      calc _ ≤ R * ((s + 1 : ℕ) * R ^ s * ‖z - w‖) + R ^ (s + 1) * ‖z - w‖ := by
             exact add_le_add (mul_le_mul hz ih (norm_nonneg _) hR)
               (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw _) (norm_nonneg _))
           _ = _ := by push_cast; ring

theorem norm_pow16_error (z w : ℂ) {E : ℝ} (hE : ‖z-w‖ ≤ E) :
    ‖z^16 - w^16‖ ≤ 16*2^14*(E*‖w‖^15+E^16) := by
  have e₀ : 0 ≤ E := (norm_nonneg _).trans hE
  have hz : ‖z‖ ≤ ‖w‖+E := by
    calc _ = ‖z-w+w‖ := by rw [sub_add_cancel]
         _ ≤ ‖z-w‖+‖w‖ := norm_add_le _ _
         _ ≤ ‖w‖+E := by linarith
  have h := norm_pow_error z w (by positivity : 0 ≤ ‖w‖+E) hz
    (by linarith : ‖w‖ ≤ ‖w‖+E) 16
  have H : (‖w‖+E)^15 ≤ 2^14*(‖w‖^15+E^15) := by
    exact add_pow_le (norm_nonneg _) e₀ 15
  calc
    _ ≤ 16*(‖w‖+E)^15*‖z-w‖ := h
    _ ≤ 16*(2^14*(‖w‖^15+E^15))*E := by gcongr
    _ = _ := by ring

theorem normalized_complete_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ q a : ℕ, 1 ≤ q → a.Coprime q →
       ‖completeExpSum q a 4/(q:ℂ)‖ ≤ C*(q:ℝ)^(-1/4:ℝ) := by
  obtain ⟨C,hC,H⟩ := completeExpSum_bound (show 1 ≤ 4 by omega)
  refine ⟨C,hC,fun q a hq ha => ?_⟩
  have hq' : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [norm_div,Complex.norm_natCast,div_le_iff₀ hq']
  calc
    _ ≤ C*(q:ℝ)^(1-1/4:ℝ) := H q a hq ha
    _ = _ := by rw [show (1-1/4:ℝ)= -1/4+1 by norm_num,Real.rpow_add hq',Real.rpow_one,mul_assoc]

private theorem integral_scale_le {P : ℕ} (hP : 2 ≤ P) {r : ℝ} (hr : 0 ≤ r) :
    (∫ β in (-r)..r, ‖waringOscillatoryIntegral 4 (β*(P:ℝ)^4)‖^15) ≤
       ((P:ℝ)^4)⁻¹ * DavenportVariableTail.totalWeight 15 4 := by
  let G (γ : ℝ) := ‖waringOscillatoryIntegral 4 γ‖^15
  have hp : 0 < (P:ℝ) := by exact_mod_cast (show 0 < P by omega)
  rw [show (∫ β in (-r)..r, ‖waringOscillatoryIntegral 4 (β*(P:ℝ)^4)‖^15) =
      ∫ β in (-r)..r, G (β*(P:ℝ)^4) from rfl,
    intervalIntegral.integral_comp_mul_right G (pow_ne_zero 4 hp.ne')]
  rw [smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [intervalIntegral.integral_of_le (by nlinarith [show 0 ≤ r*(P:ℝ)^4 by positivity])]
  unfold DavenportVariableTail.totalWeight
  simp only [norm_pow]
  exact integral_mono_measure Measure.restrict_le_self (.of_forall fun _ => pow_nonneg (norm_nonneg _) _)
    (by simpa only [G,norm_pow] using
      (integrable_waringOscillatoryIntegral_pow (k:=4) (s:=15) (by omega) (by omega)).norm)

theorem model_moment15_le {P q a : ℕ} (hP : 2 ≤ P) (hq : 0 < q) {C : ℝ}
    (_hC : 0 ≤ C) (ha : ‖completeExpSum q a 4/(q:ℂ)‖ ≤ C*(q:ℝ)^(-1/4:ℝ)) :
    (∫ β in (-radius P q)..radius P q, ‖quarticModel P q a β‖^15) ≤
      C^15 * DavenportVariableTail.totalWeight 15 4 * (P:ℝ)^11 * (q:ℝ)^(-15/4:ℝ) := by
  let A := ‖completeExpSum q a 4/(q:ℂ)‖
  have hp : 0 < (P:ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hW := DavenportVariableTail.totalWeight_nonneg 15 4
  have E : (fun β => ‖quarticModel P q a β‖^15) =
      (fun β => (A*(P:ℝ))^15 * ‖waringOscillatoryIntegral 4 (β*(P:ℝ)^4)‖^15) := by
    ext β
    simp only [quarticModel,norm_mul,Complex.norm_natCast,mul_pow,A]
  rw [E,intervalIntegral.integral_const_mul]
  calc
    _ ≤ (A*(P:ℝ))^15 * (((P:ℝ)^4)⁻¹ * DavenportVariableTail.totalWeight 15 4) :=
      mul_le_mul_of_nonneg_left (integral_scale_le hP (radius_nonneg hP)) (by positivity)
    _ ≤ ((C*(q:ℝ)^(-1/4:ℝ))*(P:ℝ))^15 *
        (((P:ℝ)^4)⁻¹ * DavenportVariableTail.totalWeight 15 4) := by
      gcongr
    _ = _ := by
      rw [mul_pow,mul_pow,← Real.rpow_natCast ((q:ℝ)^(-1/4:ℝ)) 15,
        ← Real.rpow_mul hq'.le,show (-1/4:ℝ)*(15:ℕ)= -15/4 by norm_num]
      field_simp

end
end DavenportMajorModel
