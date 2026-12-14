import Conjectures.Tfc.Tf153.DistDefs

open TF153Prior TF153Prior.TfcTf000 MeasureTheory Filter Topology
open SmallSetInteraction
namespace Gap153
namespace Bubbles

noncomputable abbrev P : Parameters := ⟨3,1,2,4⟩

theorem square_pow (x : ℝ) : |x ^ 2| ^ ((3:ℝ)/2) = |x| ^ (3:ℝ) := by
  rw [abs_pow,←Real.rpow_natCast_mul (abs_nonneg x)]
  norm_num

theorem W_mem (h : Model) :
    MemLp (fun x => (W x)^2) (ENNReal.ofReal ((3:ℝ)/2)) (lebesgue 3) := by
  have hc : Continuous W := by
    have hden : Continuous (fun x : X => 1 + ‖x‖^2/4) := by fun_prop
    exact hden.inv₀ (by intro x; dsimp; positivity)
  apply (integrable_norm_rpow_iff (hc.pow 2).aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr (by norm_num : (0:ℝ)<3/2)) ENNReal.ofReal_ne_top).1
  apply h.2.1.congr
  filter_upwards [] with x
  have hp : 0 < W x := by unfold W; positivity
  rw [Pi.pow_apply,Real.norm_eq_abs, ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤3/2), square_pow,
    abs_of_pos hp, show (3:ℝ)=((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]

theorem model_mass (h : Model) : localLq 3 W = J := by
  rw [←h.2.2]
  apply integral_congr_ae
  filter_upwards [] with x
  have hp : 0 < W x := by unfold W; positivity
  rw [absPow,abs_of_pos hp,show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]

theorem model_energy (h : Model) : interaction P W = J := by
  have hV (x : X) : potential P W x = W x := by
    simpa only [P,potential,densityPotential,absPow,Real.rpow_two,sq_abs] using (h.1 x).symm
  rw [←h.2.2]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [hV]
  simp only [absPow,Real.rpow_two,sq_abs]
  ring

theorem pair_formula (k : ℝ) (u : Profile 3) :
    pairD (fun x => k * (u x)^2) = k^2 * interaction P u := by
  have hpot (x : X) : densityPotential 3 1 (fun y => k * (u y)^2) x =
      k * potential P u x := by
    rw [potential, ←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    simp only [absPow,Real.rpow_two,sq_abs]
    ring
  rw [interaction, ←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [hpot]
  simp only [P,absPow,Real.rpow_two,sq_abs]
  ring

theorem nr_formula (u : Profile 3) {k : ℝ} (hk : 0 < k) :
    nr (fun x => k * (u x)^2) = k * (localLq 3 u)^((2:ℝ)/3) := by
  have h : (∫ x, |k * (u x)^2| ^ ((3:ℝ)/2)) = k^((3:ℝ)/2) * localLq 3 u := by
    rw [localLq, ←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [abs_mul,abs_of_pos hk,Real.mul_rpow hk.le (abs_nonneg _),square_pow]
    rfl
  rw [nr,h,Real.mul_rpow (Real.rpow_nonneg hk.le _) (localLq_nonneg _ _),
    ←Real.rpow_mul hk.le,show (3:ℝ)/2*(2/3)=1 by norm_num,Real.rpow_one]

theorem transform (a : X) (b c : ℝ) (hb : 0 < b) :
    bubble a b c = fun x =>
      (c / (b/2)^2) * (TfcTf000.translate a (dilate (b/2) W) x)^2 := by
  funext x
  simp only [bubble,TfcTf000.translate,dilate,W,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (half_pos hb))]
  have h₁ : 0 < b^2 + ‖x-a‖^2 := by positivity
  have h₂ : 0 < 1 + ( (b/2)⁻¹ * ‖x-a‖ )^2/4 := by positivity
  field_simp
  ring

theorem scalar (k : ℝ) {t : ℝ} (ht : 0 < t) :
    k^2 * (t^((3:ℝ)+1) * J) = C * (k * (t^3*J)^((2:ℝ)/3))^2 := by
  have hJ : 0 < J := by unfold J; positivity
  have hJ' : C * (J^((2:ℝ)/3))^2 = J := by
    rw [C,← Real.rpow_mul_natCast hJ.le,←Real.rpow_add hJ,
      show -(1:ℝ)/3 + 2/3*((2:ℕ):ℝ) = 1 by norm_num,Real.rpow_one]
  rw [Real.mul_rpow (by positivity : 0 ≤ t^3) hJ.le,
    ←Real.rpow_natCast_mul ht.le,show ((3:ℕ):ℝ)*(2/3)=2 by norm_num,
    Real.rpow_two,show (3:ℝ)+1=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  linear_combination - k^2*t^4 * hJ'

end Bubbles

theorem bubble_opt (h : Model) : BubbleOpt := by
  intro a b c hb hc
  have ht : 0 < b/2 := half_pos hb
  have hk : 0 < c / (b/2)^2 := by positivity
  rw [Bubbles.transform a b c hb]
  constructor
  · exact (memLp_translate (memLp_dilate (Bubbles.W_mem h) ht) a).const_mul _
  · rw [Bubbles.nr_formula _ hk,Bubbles.pair_formula,interaction_translate,
      interaction_dilate _ _ ht,localLq_translate,localLq_dilate _ _ ht,
      Bubbles.model_mass h,Bubbles.model_energy h]
    exact Bubbles.scalar _ ht

end Gap153
