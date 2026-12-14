import Mathlib
import Conjectures.Tfc.Tf039.AlphaZeroPolar

noncomputable section
open MeasureTheory Set Metric Filter TfcTf000 TfcTf000.AlphaZero Real
open scoped ENNReal
namespace TF44
variable {N : ℕ}

theorem polarRay (hn : 1 ≤ N) (G : ℝ → ℝ≥0∞) (hg : Measurable G) :
    (∫⁻ r : Ioi (0:ℝ), G r.1 ∂Measure.volumeIoiPow (N-1)) =
    ∫⁻ t : ℝ, ENNReal.ofReal (exp ((N:ℝ)*t))*G (exp t) := by
  rw [Measure.volumeIoiPow,lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
    (g:=fun r : Ioi (0:ℝ) => G r.val) (by fun_prop)]
  change (∫⁻ r : Ioi (0:ℝ), ENNReal.ofReal (r.1^(N-1))*G r.1 ∂volume.comap Subtype.val) = _
  rw [lintegral_subtype_comap measurableSet_Ioi (fun r : ℝ => ENNReal.ofReal (r^(N-1))*G r)]
  have he := lintegral_image_eq_lintegral_abs_deriv_mul (f:=exp) (f':=exp) MeasurableSet.univ
    (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn
    (fun r : ℝ => ENNReal.ofReal (r^(N-1))*G r)
  rw [image_univ,Real.range_exp,Measure.restrict_univ] at he
  rw [he]
  refine lintegral_congr fun t => ?_
  rw [abs_of_pos (exp_pos t),← mul_assoc,← ENNReal.ofReal_mul (exp_pos t).le,
    mul_comm (exp t),← pow_succ,Nat.sub_add_cancel hn,exp_nat_mul]

theorem logPolar (hn : 1 ≤ N) (F : Space N → ℝ≥0∞) (hf : Measurable F) :
    (∫⁻ x, F x) = ∫⁻ t : ℝ, ENNReal.ofReal (exp ((N:ℝ)*t)) *
      ∫⁻ θ : sphere (0:Space N) 1, F (exp t • θ.val) ∂volume.toSphere := by
  let : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  let Y := ({(0 : Space N)}ᶜ : Set (Space N))
  let g := fun z : sphere (0:Space N) 1 × Ioi (0:ℝ) => F (z.2.val • z.1.val)
  have hg : Measurable g := by unfold g; fun_prop
  let G := fun r : ℝ => ∫⁻ θ : sphere (0:Space N) 1, F (r • θ.val) ∂volume.toSphere
  have hG : Measurable G := by
    exact Measurable.lintegral_prod_right' (f:=fun z : ℝ × sphere (0:Space N) 1 => F (z.1 • z.2.val)) (by fun_prop)
  calc
    _ = ∫⁻ z : Y, F z ∂volume.comap Subtype.val := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl F,
        restrict_compl_singleton]
    _ = ∫⁻ z, g z ∂((volume : Measure (Space N)).toSphere.prod (Measure.volumeIoiPow (N-1))) := by
      let g' := fun z => F ((homeomorphUnitSphereProd (Space N)).symm z).val
      have h := (volume : Measure (Space N)).measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
        (homeomorphUnitSphereProd (Space N)).measurableEmbedding g'
      simp only [g',Homeomorph.symm_apply_apply,finrank_euclideanSpace_fin] at h
      simpa only [g,homeomorphUnitSphereProd_symm_apply_coe] using h
    _ = ∫⁻ r : Ioi (0:ℝ), G r.1 ∂Measure.volumeIoiPow (N-1) := lintegral_prod_symm' g hg
    _ = _ := polarRay hn G hG

theorem logRadial (hn : 1 ≤ N) (F : ℝ → ℝ≥0∞) (hf : Measurable F) :
    (∫⁻ x : Space N, F (log ‖x‖)) =
    ENNReal.ofReal (sphereCoefficient N)*(∫⁻ t : ℝ, ENNReal.ofReal (exp ((N:ℝ)*t))*F t) := by
  let : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  have hs : (volume : Measure (Space N)).toSphere univ = ENNReal.ofReal (sphereCoefficient N) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _),← Measure.real,
      Measure.toSphere_real_apply_univ,finrank_euclideanSpace_fin,sphereCoefficient_eq_dimension_ballVolume hn]
    rfl
  rw [logPolar hn _ (by fun_prop),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun t => ?_
  have eq (θ : sphere (0:Space N) 1) : log ‖exp t • θ.val‖ = t := by
    rw [norm_smul,Real.norm_of_nonneg (exp_pos t).le,mem_sphere_zero_iff_norm.mp θ.2,mul_one,log_exp]
  simp only [eq,lintegral_const,hs]
  ac_rfl

theorem logWeighted (hn : 1 ≤ N) (F : ℝ → ℝ≥0∞) (hf : Measurable F) :
    (∫⁻ x : Space N, ENNReal.ofReal (‖x‖^(-(N:ℝ)))*F (log ‖x‖)) =
      ENNReal.ofReal (sphereCoefficient N)*(∫⁻ t : ℝ, F t) := by
  let : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  let G := fun t => ENNReal.ofReal (exp (-((N:ℝ)*t)))*F t
  have he : (∫⁻ x : Space N, ENNReal.ofReal (‖x‖^(-(N:ℝ)))*F (log ‖x‖)) =
      ∫⁻ x : Space N, G (log ‖x‖) := by
    refine lintegral_congr_ae ?_
    filter_upwards [(volume : Measure (Space N)).ae_ne 0] with x hx
    simp only [G,Real.rpow_def_of_pos (norm_pos_iff.mpr hx),neg_mul,mul_comm (log ‖x‖)]
  rw [he,logRadial hn G (by unfold G; fun_prop)]
  congr 1
  refine lintegral_congr fun t => ?_
  unfold G
  rw [← mul_assoc,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,add_neg_cancel,
    exp_zero,ENNReal.ofReal_one,one_mul]
end TF44
