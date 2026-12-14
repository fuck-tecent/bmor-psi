import Conjectures.Tfc.Tf044.Shift
import Conjectures.Tfc.Tf044.TranslateBase

open MeasureTheory
namespace TF44
variable {ν C : ℝ} {V v w : ℝ→ℝ}

lemma fNorm (hn : 0 < ν) (v : ℝ → ℝ) (x : ℝ) :
    ‖Real.sqrt (mult ν x) • ft v x‖^2 = kinetic ν v x := by
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Real.sq_sqrt (mult_nonneg hn x)]
  rfl

lemma pNorm (hv : ∀ᵐ x ∂volume, 1 ≤ V x+C) (v : ℝ → ℝ) :
    (fun x => ‖Real.sqrt (V x+C) • v x‖^2) =ᵐ[volume] fun x => (V x+C)*v x^2 := by
  filter_upwards [hv] with x hx
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Real.sq_sqrt (zero_le_one.trans hx)]

lemma domWt (hn : 0 < ν) (hm : Measurable V) (hv : ∀ᵐ x ∂volume, 1 ≤ V x+C)
    (hi : MemLp v 2 volume) :
    Dom ν V C v ↔ MemLp (fun x => Real.sqrt (mult ν x) • ft v x) 2 volume ∧
      MemLp (fun x => Real.sqrt (V x+C) • v x) 2 volume := by
  have fm : AEStronglyMeasurable (fun x => Real.sqrt (mult ν x) • ft v x) volume :=
    (mult_meas hn).sqrt.aestronglyMeasurable.smul (ft_l2 hi).aestronglyMeasurable
  have pm : AEStronglyMeasurable (fun x => Real.sqrt (V x+C) • v x) volume :=
    (hm.add_const C).sqrt.aestronglyMeasurable.smul hi.aestronglyMeasurable
  rw [Dom,and_iff_right hi,memLp_two_iff_integrable_sq_norm fm,memLp_two_iff_integrable_sq_norm pm]
  simp_rw [fNorm hn]
  rw [integrable_congr (pNorm hv v)]

lemma graphDiff (hn : 0 < ν) (hm : Measurable V) (hv : ∀ᵐ x ∂volume, 1 ≤ V x+C)
    (hf : Dom ν V C v) (hg : Dom ν V C w) :
    Dom ν V C (fun x => v x-w x) ∧
    shifted ν V C (fun x => v x-w x) =
      (∫ x, ‖Real.sqrt (mult ν x) • ft v x - Real.sqrt (mult ν x) • ft w x‖^2)+
      (∫ x, ‖Real.sqrt (V x+C) • v x - Real.sqrt (V x+C) • w x‖^2) := by
  obtain ⟨fi,pi⟩ := (domWt hn hm hv hf.1).mp hf
  obtain ⟨fj,pj⟩ := (domWt hn hm hv hg.1).mp hg
  have F : (fun x => Real.sqrt (mult ν x) • ft (fun x => v x-w x) x) =ᵐ[volume]
      fun x => Real.sqrt (mult ν x) • ft v x - Real.sqrt (mult ν x) • ft w x := by
    filter_upwards [ft_sub hf.1 hg.1] with x hx
    rw [hx,smul_sub]
  have H : Dom ν V C (fun x => v x-w x) := by
    apply (domWt hn hm hv (hf.1.sub hg.1)).mpr
    refine ⟨(fi.sub fj).ae_eq F.symm,(pi.sub pj).ae_eq ?_⟩
    filter_upwards with x
    simp only [Pi.sub_apply,smul_sub]
  refine ⟨H,?_⟩
  rw [shifted_eq H]
  congr 1
  · apply integral_congr_ae
    filter_upwards [F] with x hx
    rw [← fNorm hn,hx]
  · apply integral_congr_ae
    filter_upwards [pNorm hv (fun x => v x-w x)] with x hx
    rw [← hx,smul_sub]

end TF44
