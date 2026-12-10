import Mathlib
open scoped Topology
open Complex Set MeasureTheory Filter
namespace GouMellinPairing
noncomputable section

set_option maxHeartbeats 800000 in
theorem pairing (σ:ℝ) (f g:ℝ→ℂ) (hf:MellinConvergent f (σ:ℂ))
    (hg:MellinConvergent g ((1-σ:ℝ):ℂ)) (hG:VerticalIntegrable (mellin g) (1-σ))
    (hgc:∀x:ℝ,0<x → ContinuousAt g x) :
    ((1/(2*Real.pi):ℝ):ℂ)*(∫y:ℝ,mellin f ((σ:ℂ)+(y:ℂ)*I)*mellin g (1-((σ:ℂ)+(y:ℂ)*I)))=
      ∫x:ℝ in Ioi 0,f x*g x := by
  let H : ℝ×ℝ→ℂ := fun p=>(p.1:ℂ)^((σ:ℂ)+(p.2:ℂ)*I-1)*f p.1*mellin g (1-((σ:ℂ)+(p.2:ℂ)*I))
  have hGneg : Integrable (fun y:ℝ=>mellin g (1-((σ:ℂ)+(y:ℂ)*I))) := by
    convert hG.comp_neg using 1
    funext y
    congr 1
    push_cast
    ring
  have hpos : ∀ᵐ p:ℝ×ℝ ∂((volume.restrict (Ioi (0:ℝ))).prod volume),0<p.1 := by
    apply (Measure.ae_prod_iff_ae_ae (by measurability)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact Eventually.of_forall fun y=>hx
  have hbase := hf.mul_prod hGneg
  have hphase : Measurable (fun p:ℝ×ℝ=>(p.1:ℂ)^((p.2:ℂ)*I)) := by fun_prop
  have hint : Integrable H ((volume.restrict (Ioi (0:ℝ))).prod volume) := by
    have hh : Integrable (fun p:ℝ×ℝ=>((p.1:ℂ)^((σ:ℂ)-1)*f p.1*
        mellin g (1-((σ:ℂ)+(p.2:ℂ)*I)))*(p.1:ℂ)^((p.2:ℂ)*I))
        ((volume.restrict (Ioi (0:ℝ))).prod volume) := by
      apply hbase.norm.mono' (hbase.aestronglyMeasurable.mul hphase.aestronglyMeasurable)
      filter_upwards [hpos] with p hp
      have hn : ‖(p.1:ℂ)^((p.2:ℂ)*I)‖=1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hp]
        simp
      change ‖((p.1:ℂ)^((σ:ℂ)-1)*f p.1*mellin g (1-((σ:ℂ)+(p.2:ℂ)*I)))*(p.1:ℂ)^((p.2:ℂ)*I)‖≤
        ‖(p.1:ℂ)^((σ:ℂ)-1)*f p.1*mellin g (1-((σ:ℂ)+(p.2:ℂ)*I))‖
      rw [norm_mul,hn,mul_one]
    apply hh.congr
    filter_upwards [hpos] with p hp
    dsimp [H]
    rw [show (σ:ℂ)+(p.2:ℂ)*I-1=((σ:ℂ)-1)+(p.2:ℂ)*I by ring,
      Complex.cpow_add _ _ (by exact_mod_cast hp.ne')]
    ring
  have hinner (y:ℝ) : mellin f ((σ:ℂ)+(y:ℂ)*I)*mellin g (1-((σ:ℂ)+(y:ℂ)*I))=
      ∫x:ℝ in Ioi 0,H (x,y) := by
    rw [mellin,← integral_mul_const]
    rfl
  have hinv (x:ℝ) (hx:0<x) : ((1/(2*Real.pi):ℝ):ℂ)*
      (∫y:ℝ,(x:ℂ)^((σ:ℂ)+(y:ℂ)*I-1)*mellin g (1-((σ:ℂ)+(y:ℂ)*I)))=g x := by
    have hh:=mellinInv_mellin_eq (1-σ) g hx hg hG (hgc x hx)
    unfold mellinInv at hh
    rw [← integral_neg_eq_self] at hh
    simp only [Complex.real_smul,smul_eq_mul] at hh
    have heq : (fun y:ℝ=>(x:ℂ)^((σ:ℂ)+(y:ℂ)*I-1)*mellin g (1-((σ:ℂ)+(y:ℂ)*I)))=
        (fun y:ℝ=>(x:ℂ)^(-(((1-σ:ℝ):ℂ)+((-y:ℝ):ℂ)*I))*mellin g (((1-σ:ℝ):ℂ)+((-y:ℝ):ℂ)*I)) := by
      funext y
      have h1 : -(((1-σ:ℝ):ℂ)+((-y:ℝ):ℂ)*I)=(σ:ℂ)+(y:ℂ)*I-1 := by push_cast; ring
      have h2 : ((1-σ:ℝ):ℂ)+((-y:ℝ):ℂ)*I=1-((σ:ℂ)+(y:ℂ)*I) := by push_cast; ring
      rw [h1,h2]
    rw [heq]
    exact hh
  simp_rw [hinner]
  rw [← integral_integral_swap hint,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have he : (∫y:ℝ,H (x,y))=f x*(∫y:ℝ,(x:ℂ)^((σ:ℂ)+(y:ℂ)*I-1)*mellin g (1-((σ:ℂ)+(y:ℂ)*I))) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun y=>by dsimp [H]; ring
  change ((1/(2*Real.pi):ℝ):ℂ)*(∫y:ℝ,H (x,y))=f x*g x
  rw [he,← mul_assoc,mul_comm _ (f x),mul_assoc,hinv x hx]

end
end GouMellinPairing
