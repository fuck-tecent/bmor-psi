import Conjectures.Tfc.Tf081.NormBase
import Conjectures.Tfc.Tf081.DataRegular

/- Following the normalizations of Tf082SmoothTests.GroundProfile.density_witness,
   now retaining both rescaling constants. -/
namespace TF081
open TF082Q TfcTf000 TfcTf000.AlphaZero MeasureTheory Real

private lemma gauge_mass {a b s : ℝ} {f g : X → ℝ}
    (hs : 0 < 2+s) (h : g = (fun x => exp a*f (exp b • x)))
    (hm : (∫ x, |g x|^(2+s)) = 1) :
    log (TF082.Seq.mass s f)+(2+s)*a=3*b := by
  rw [h] at hm
  simp only [abs_mul,abs_of_pos (exp_pos a),Real.mul_rpow (exp_pos a).le (abs_nonneg _)] at hm
  rw [integral_const_mul,TF082.swap_scale (exp_pos b) (fun x => |f x|^(2+s)),
    Real.rpow_def_of_pos (exp_pos a),log_exp,←Real.exp_nat_mul,←Real.exp_neg,
    ←mul_assoc,←Real.exp_add] at hm
  have he : TF082.Seq.mass s f = exp (-(a*(2+s)+ -((3:ℕ):ℝ)*b)) := by
    unfold TF082.Seq.mass
    simp_rw [TF082.Seq.tilt_eq hs]
    rw [exp_neg,← one_div,eq_div_iff (exp_pos _).ne',mul_comm]
    simpa only [neg_mul] using hm
  rw [he, log_exp]
  push_cast
  ring

set_option maxHeartbeats 700000 in
theorem gauge {k e t : ℝ} {u : X → ℝ} (hk : 1/2≤k) (hk' : k≤2) (he : 0<e) (he' : e<1/2) (ht : 0<t)
    (hu : tuple k e t u) (hc : TF082.centered (fun x => u (0+x))) :
    let f := density (2/(2-e)) u 0
    ∃ a b : ℝ, normF k e t u = (fun x => Real.exp a * f (Real.exp b • x)) ∧
      Real.log (TF082.Seq.mass (-e) f) + (2-e)*a = 3*b ∧
      Real.log (TF082.Seq.mass (t*e) f) + (2+t*e)*a = 3*b ∧
      TF082Q.area (normF k e t u) = Real.exp (2*a-3*b) := by
  intro f
  have hg := ground hk hk' he he' ht hu
  have hr := normalizingRadius_pos hg.isAdmissible hg.isPohozaevCompetitor.1 hg.isPohozaevCompetitor.2.1
  have hp := normalizingAmplitude_pos hg.isAdmissible hg.isPohozaevCompetitor.1 hg.isPohozaevCompetitor.2.1
  let p := (params k e t).p
  let R := Real.sqrt (area (absPow p u))
  let g := fun x : X => absPow p u x / R
  let L := exp (-2*Ent g/3)
  let r := normalizingRadius (params k e t) u
  let c := normalizingAmplitude (params k e t) u
  let a := log (c^p*R/L^((3:ℝ)/2))
  let b := log (r/L)
  have hR : 0 < R := Real.sqrt_pos_of_pos (abs_area_pos hk hk' he he' ht hg)
  have hL : 0 < L := exp_pos _
  have h : normF k e t u = (fun x => exp a * f (exp b • x)) := by
    have ha : exp a = c^p*R/L^((3:ℝ)/2) :=
      exp_log (div_pos (mul_pos (rpow_pos_of_pos hp _) hR) (rpow_pos_of_pos hL _))
    have hb : exp b = r/L := exp_log (div_pos hr hL)
    have hf (x : X) : f x = L^((3:ℝ)/2)*(absPow p u (L • x) / R) := by
      unfold f density
      simp only [zero_add]
      rfl
    funext x
    rw [ha,hb,hf,smul_smul,mul_div_cancel₀ _ hL.ne']
    unfold normF absPow
    rw [normalizedProfile_apply,abs_mul,abs_of_pos hp,Real.mul_rpow hp.le (abs_nonneg _)]
    change c^p * |u (r • x)|^p = _
    field_simp
  obtain ⟨h₁,h₂,_⟩ := norm_moments hk hk' he he' ht hg
  refine ⟨a,b,h,?_,gauge_mass (by positivity : 0 < 2+t*e) h h₂,?_⟩
  · rw [sub_eq_add_neg] at h₁ ⊢
    exact gauge_mass (by linarith : 0<2+ -e) h h₁
  · have hd : data t t (fun _ => k) (fun _ => e) (fun _ => t) (fun _ => u) (fun _ => 0) :=
      fun _ => ⟨hk,hk',he,he',le_rfl,le_rfl,hu,hc⟩
    have hm : TF082.A f = 1 := (profile_regular ht hd 0).1.2.2.2.2.1
    rw [h]
    change TF082.A (TF082.dilation (exp a) (exp b) f) = _
    rw [TF082.A_dil (exp_pos b),hm,mul_one,←Real.exp_nat_mul,←Real.exp_nat_mul,exp_sub]
    norm_num

end TF081
