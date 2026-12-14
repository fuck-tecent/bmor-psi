import Conjectures.Tfc.Tf077.Joint
import Conjectures.Tfc.Tf077.Inverse
import Conjectures.Tfc.Tf077.PowerBase

namespace Tf77

open TfcRoute251 Route255Cert Route255Linearize NormedSpace

noncomputable section

def scale : Field := ⟨fun t => 5 * vI t, continuous_const.mul continuous_vI⟩

def charge (z : Field) : Field := scale * exp ((3 : ℝ) • z)

def leftSide (q : ℝ) (z : Field) : Field :=
  exp z + pfield q * exp ((2*q-3) • z)

def residualQ (p : ℝ × Field) : Field := leftSide p.1 p.2 - KzonalCLM (charge p.2)

theorem exp_apply (z : Field) (t : I) : exp z t = Real.exp (z t) := by
  rw [NormedSpace.exp_continuousMap_eq, Real.exp_eq_exp_ℝ]
  rfl

theorem exp_scale (c : ℝ) (z : Field) (t : I) :
    exp (c • z) t = Real.exp (c * z t) := by
  rw [exp_apply]; rfl

theorem charge_apply (z : Field) (t : I) :
    charge z t = 5 * vI t * Real.exp (3 * z t) := by
  rw [charge, ContinuousMap.mul_apply, exp_scale]
  rfl

theorem leftSide_apply {q : ℝ} (hq : 3 ≤ q) (z : Field) (t : I) :
    leftSide q z t = Real.exp (z t) + vI t ^ (2*q-4) * Real.exp ((2*q-3)*z t) := by
  rw [leftSide, ContinuousMap.add_apply, ContinuousMap.mul_apply,
    exp_apply, exp_scale, pfield_apply hq]

theorem residual_analytic (hp : AnalyticAt ℝ pfield 4) :
    AnalyticAt ℝ residualQ (4,zStar) := by
  have hq : AnalyticAt ℝ (fun p : ℝ × Field => p.1) (4,zStar) := analyticAt_fst
  have hz : AnalyticAt ℝ (fun p : ℝ × Field => p.2) (4,zStar) := analyticAt_snd
  have he : AnalyticAt ℝ (fun p : ℝ × Field => (2*p.1-3) • p.2) (4,zStar) :=
    ((analyticAt_const.fun_mul hq).fun_sub analyticAt_const).fun_smul hz
  have hl : AnalyticAt ℝ (fun p : ℝ × Field => leftSide p.1 p.2) (4,zStar) :=
    ((exp_analytic _).fun_comp hz).fun_add
      ((hp.comp_of_eq hq rfl).fun_mul ((exp_analytic _).fun_comp he))
  have hs : AnalyticAt ℝ (fun p : ℝ × Field => charge p.2) (4,zStar) :=
    analyticAt_const.fun_mul
      ((exp_analytic _).fun_comp ((analyticAt_const (v := (3:ℝ))).fun_smul hz))
  exact hl.fun_sub ((KzonalCLM.analyticAt _).fun_comp hs)

private lemma base_local (t : I) : leftSide 4 zStar t = WStarField t := by
  rw [leftSide_apply (by norm_num : (3:ℝ) ≤ 4), exp_zStar, WStar_eq,
    show (2:ℝ)*4-3 = ((5:ℕ) : ℝ) by norm_num,
    show (2:ℝ)*4-4 = ((4:ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Real.exp_nat_mul, exp_zStar]
  rfl

private lemma base_source (t : I) :
    charge zStar t = 5 * Route255Helpers.vFun t * (yStarField t) ^ 3 := by
  rw [charge_apply, show (3:ℝ) = ((3:ℕ) : ℝ) by norm_num, Real.exp_nat_mul, exp_zStar]
  rfl

theorem residual_base : residualQ (4,zStar) = 0 := by
  apply sub_eq_zero.mpr
  change leftSide 4 zStar = KzonalCLM (charge zStar)
  rw [show leftSide 4 zStar = WStarField from ContinuousMap.ext base_local]
  apply eq_of_toLp_eq
  apply chebBasis.repr.injective
  ext l
  rw [← cf_cont_eq_repr, ← cf_cont_eq_repr, cf_Kzonal]
  apply (eq_div_iff (show (l:ℝ)+1 ≠ 0 by positivity)).mpr
  rw [mul_comm]
  have hsrc : (charge zStar : I → ℝ) =
      (fun t => 5 * Route255Helpers.vFun t * (yStarField t) ^ 3) := funext base_source
  rw [hsrc]
  exact WStar_eq_cf l

def multiplier : Field := exp zStar + pfield 4 * ((5 : ℝ) • exp ((5 : ℝ) • zStar))

theorem multiplier_apply (t : I) :
    multiplier t = yStarField t * (1 + 5 * vI t ^ 4 * yStarField t ^ 4) := by
  rw [multiplier, ContinuousMap.add_apply, ContinuousMap.mul_apply,
    ContinuousMap.smul_apply, exp_scale, exp_apply, exp_zStar, pfield_apply (by norm_num),
    show (2:ℝ)*4-4 = ((4:ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show (5:ℝ) = ((5:ℕ) : ℝ) by norm_num, Real.exp_nat_mul, exp_zStar, smul_eq_mul]
  norm_num
  ring

private lemma d_exp_scaled (a : ℝ) :
    HasFDerivAt (fun z : Field => exp (a • z))
      (exp (a • zStar) • (a • (1 : Field →L[ℝ] Field))) zStar := by
  have h := (hasFDerivAt_exp (𝕂 := ℝ)).comp zStar
    ((hasFDerivAt_id (𝕜 := ℝ) zStar).fun_const_smul a)
  exact h

set_option maxHeartbeats 800000 in
theorem residual_derivative :
    Function.Bijective (fderiv ℝ (fun z => residualQ (4,z)) zStar) := by
  have hB (t : I) : 0 < multiplier t := by
    rw [multiplier_apply]
    have := yStar_pos t
    positivity
  suffices he : (fderiv ℝ (fun z => residualQ (4,z)) zStar : Field → Field) =
      (fun h : Field => multiplier*h - KzonalCLM (Nearby.mult * (multiplier*h))) by
    rw [he]
    exact operator_bijective _ hB
  have hl := (hasFDerivAt_exp (𝕂 := ℝ) (x := zStar)).fun_add
    ((d_exp_scaled 5).const_mul (pfield 4))
  have hr := KzonalCLM.hasFDerivAt.comp zStar ((d_exp_scaled 3).const_mul scale)
  have hd := (hl.fun_sub hr).fderiv
  dsimp only [residualQ, leftSide, charge]
  simp only [Function.comp_apply] at hd
  rw [show (2:ℝ)*4-3 = 5 by norm_num, hd]
  funext h
  change (exp zStar * h + pfield 4 * (exp ((5:ℝ) • zStar) * ((5:ℝ) • h))) -
      KzonalCLM (scale * (exp ((3:ℝ) • zStar) * ((3:ℝ) • h))) = _
  apply congrArg₂ (· - ·)
  · ext t
    simp only [multiplier, ContinuousMap.add_apply, ContinuousMap.mul_apply,
      ContinuousMap.smul_apply, smul_eq_mul]
    ring
  · apply congrArg KzonalCLM
    ext t
    change 5 * vI t * (exp ((3:ℝ) • zStar) t * (3 * h t)) =
      (15 * vI t * (yStarField t)^2 / (1 + 5 * vI t^4 * yStarField t^4)) *
        (multiplier t * h t)
    rw [multiplier_apply, exp_scale, show (3:ℝ) = ((3:ℕ) : ℝ) by norm_num,
      Real.exp_nat_mul, exp_zStar]
    have hp : 0 < 1 + 5 * vI t^4 * yStarField t^4 := by positivity
    field_simp [hp.ne']
    ring

end

end Tf77
