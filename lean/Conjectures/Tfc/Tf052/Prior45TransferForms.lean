import Conjectures.Tfc.Tf052.Prior45Eigen
noncomputable section
namespace TF45
open TfcTf000 TfcTf000.AlphaZero MeasureTheory
variable {N : ℕ} {a : ℝ} {w V : ℝ → ℝ} {f g : Profile N} {T : N11.Op N}

theorem formIdentity (hf : MemLp f 2 volume) (vf : Integrable (fun x => V ‖x‖*f x^2) volume)
    (a : ℝ) :
    Integrable (fun x => f x^2/(1/(1+a*V ‖x‖))) volume ∧
    (∫ x,f x^2/(1/(1+a*V ‖x‖)))=massL2 f + a*∫ x,V ‖x‖*f x^2 := by
  have e (x:Space N) : f x^2/(1/(1+a*V ‖x‖))=f x^2+a*(V ‖x‖ * f x^2) := by
    rw [div_div_eq_mul_div,div_one];ring
  simp only [e,massL2,lebesgue,sq_abs]
  refine ⟨hf.integrable_sq.add (vf.const_mul a),?_⟩
  rw [integral_add hf.integrable_sq (vf.const_mul a),integral_const_mul]

theorem normal (hw : N11.Wt N a w) (hf : MemLp f 2 volume)
    (rf : ∃ F:ℝ→ℝ,∀ᵐ x ∂volume,f x=F ‖x‖) :
    ∃ u:N11.H N, ∀ z:N11.H N, inner ℝ u z = ∫ y, f y * ρ w z y := by
  let F : Profile N := fun y => w ‖y‖*f y
  have hm : AEMeasurable F volume :=
    (N11.C11.measurable hw).aemeasurable.mul hf.aestronglyMeasurable.aemeasurable
  have hr : ∃ G : ℝ→ℝ,∀ᵐ y ∂volume,F y=G ‖y‖ := by
    obtain ⟨G,hG⟩ := rf
    refine ⟨fun r => w r*G r,?_⟩
    filter_upwards [hG] with y hy
    unfold F;rw [hy]
  have hi : Integrable (fun y => F y^2/w ‖y‖) volume := by
    refine (hf.integrable_sq.const_mul (w 0)).mono'
      ((hm.pow_const (2:ℕ)).div (N11.C11.measurable hw).aemeasurable).aestronglyMeasurable ?_
    filter_upwards with y
    have hp := hw.pos _ (show ‖y‖ ∈ Set.Ici (0:ℝ) from norm_nonneg _)
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sq_nonneg _) hp.le)]
    have e : F y^2/w ‖y‖ = w ‖y‖ * f y^2 := by unfold F;field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right (hw.anti.antitoneOn (Set.mem_Ici.mpr le_rfl)
      (norm_nonneg _) (norm_nonneg _)) (sq_nonneg _)
  obtain ⟨u,hu⟩ := rho_onto hw hm hr hi
  refine ⟨u,fun z => ?_⟩
  rw [←(rho_inner hw u z).2]
  apply integral_congr_ae
  filter_upwards [hu] with y hy
  rw [hy]
  unfold F
  rw [mul_assoc,mul_div_cancel_left₀ _ (hw.pos _ (norm_nonneg y)).ne']

theorem formPair (hw : N11.Wt N a w) (ht : N11.Acts a w T)
    (z : N11.H N) (hz : ρ w z =ᵐ[volume] f) :
    (∫ x,f x^2/w ‖x‖)=‖z‖^2 ∧ pairEnergy (rieszKernel N a) f f = inner ℝ z (T z) := by
  constructor
  · rw [←rho_norm hw z]
    apply integral_congr_ae
    filter_upwards [hz] with x hx
    rw [hx]
  rw [←(rho_pair hw ht z z).2, pairEnergy,pairEnergy,lebesgue]
  apply integral_congr_ae
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=volume) (ν:=volume)).ae hz,
    (Measure.quasiMeasurePreserving_snd (μ:=volume) (ν:=volume)).ae hz] with v hv hv'
  simp only [pairIntegrand,hv,hv']

theorem normal_eq {u z : N11.H N} (hu : ∀ y:N11.H N, inner ℝ u y = ∫ x,f x*ρ w y x)
    (hz : ρ w z =ᵐ[volume] g) : inner ℝ u z = ∫ x,f x*g x := by
  rw [hu]
  apply integral_congr_ae
  filter_upwards [hz] with x hx
  rw [hx]

theorem normal_self {u z : N11.H N} (hu : ∀ y:N11.H N, inner ℝ u y = ∫ x,f x*ρ w y x)
    (hz : ρ w z =ᵐ[volume] f) (hn : massL2 f=1) : inner ℝ u z=1 := by
  rw [normal_eq hu hz]
  simp only [massL2,lebesgue,sq_abs] at hn
  simpa only [sq] using hn
end TF45
