import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.ProjectDefs
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Sigma
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.IdealFixed

open Filter Set Metric MeasureTheory

noncomputable section
namespace Shift18

private theorem twist_integrable {f : ℝ → ℝ} (hf : IntegrableOn f seg) :
    IntegrableOn (fun t => e (4*t)*(f t:ℂ)) seg := by
  have hₑ : Continuous (fun t : ℝ => e (4*t)) := e_cont.comp (continuous_const.mul continuous_id)
  exact hf.ofReal.bdd_mul hₑ.aestronglyMeasurable (Eventually.of_forall (fun t => (e_norm (4*t)).le))

private theorem coefficient_sub_bound {f g : ℝ → ℝ} (hf : IntegrableOn f seg) (hg : IntegrableOn g seg) :
    ‖coefficient f-coefficient g‖ ≤ ∫ t in seg, |f t-g t| := by
  unfold coefficient
  rw [← integral_sub (twist_integrable hf) (twist_integrable hg)]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  dsimp only
  rw [← mul_sub, norm_mul, e_norm, one_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

private theorem ideal_factor (G : ℂ → ℂ) (K : ℕ) (c y : ℝ) (z : ℂ) :
    ∃ R : ℂ, ∀ σ : ℂ, ideal G K c y σ z =
      R*Complex.cos ((P G c y:ℂ)+((Real.log K-b y:ℝ):ℂ)*z+σ) := by
  refine ⟨2*(Complex.exp (Complex.I*(SM23.th G y+(b y:ℂ)*z))*Z ((y:ℂ)+z)), fun σ => ?_⟩
  unfold ideal
  ring

private theorem coefficient_ideal (G : ℂ → ℂ) (K : ℕ) (c y : ℝ) (z : ℂ)
    (hp : ∀ᵐ t : ℝ ∂volume.restrict seg, 0 < ‖ideal G K c y t z‖)
    (hi : IntegrableOn (fun t : ℝ => Real.log ‖ideal G K c y t z‖) seg) :
    coefficient (fun t : ℝ => Real.log ‖ideal G K c y t z‖) = proj (model G K c y) z := by
  obtain ⟨R,hR⟩ := ideal_factor G K c y z
  have hf (t : ℝ) : ideal G K c y t z = R*model G K c y t z := hR (t:ℂ)
  have hpos : ∀ᵐ t : ℝ ∂volume.restrict seg, 0 < ‖model G K c y t z‖ ∧ 0 < ‖R‖ := by
    filter_upwards [hp] with t ht
    rw [hf, norm_mul] at ht
    exact ⟨(pos_of_mul_pos_right ht (norm_nonneg _)), (pos_of_mul_pos_left ht (norm_nonneg _))⟩
  let f : ℝ → ℝ := fun t => alog (model G K c y) (t,z)
  have he : (fun t : ℝ => Real.log ‖ideal G K c y t z‖ - Real.log ‖R‖) =ᵐ[volume.restrict seg] f := by
    filter_upwards [hpos] with t ht
    dsimp only [f, alog]
    rw [hf, norm_mul, Real.log_mul ht.2.ne' ht.1.ne', add_sub_cancel_left]
  have iR : IntegrableOn (fun _ : ℝ => Real.log ‖R‖) seg := continuous_const.integrableOn_Icc
  have hfi : IntegrableOn f seg := (hi.sub iR).congr he
  have hi' : (fun t : ℝ => Real.log ‖ideal G K c y t z‖) =ᵐ[volume.restrict seg]
      fun t => Real.log ‖R‖ + f t := by
    filter_upwards [he] with t ht
    exact (sub_eq_iff_eq_add.mp ht).trans (add_comm _ _)
  change coefficient (fun t : ℝ => Real.log ‖ideal G K c y t z‖) = coefficient f
  calc
    _ = coefficient (fun t : ℝ => Real.log ‖R‖ + f t) := by
      unfold coefficient
      exact integral_congr_ae (hi'.mono (fun t ht => congrArg (fun r : ℝ => e (4*t)*(r:ℂ)) ht))
    _ = _ := by
      unfold coefficient
      rw [
    show (fun t : ℝ => e (4*t)*((Real.log ‖R‖+f t:ℝ):ℂ)) =
      (fun t => e (4*t)*(Real.log ‖R‖:ℂ) + e (4*t)*(f t:ℂ)) by
      ext t; push_cast; ring,
        integral_add (twist_integrable iR) (twist_integrable hfi),
        integral_mul_const, Ideal.exp_integral, zero_mul, zero_add]

private theorem ideal_holo (G : ℂ → ℂ) (K : ℕ) (c y : ℝ) (z : ℂ) :
    AnalyticOnNhd ℂ (fun σ => ideal G K c y σ z) Sig.disk := by
  obtain ⟨R,hR⟩ := ideal_factor G K c y z
  simp only [hR]
  intro σ _
  let H := (P G c y:ℂ)+((Real.log K-b y:ℝ):ℂ)*z
  have hg : AnalyticAt ℂ (fun u : ℂ => H+u) σ := analyticAt_const.add analyticAt_id
  have hc : AnalyticAt ℂ (fun u : ℂ => Complex.cos (H+u)) σ :=
    (Complex.analyticAt_cos (x := H+σ)).comp hg
  exact analyticAt_const.mul hc

private theorem common_comparison (δ : ℝ) (hd : 0<δ) : ∃ ε : ℝ, 0<ε ∧
    ∀ (A B C : ℂ) (f g : ℂ → ℂ),
    let m := max (max ‖A‖ ‖B‖) ‖C‖
    0 < m → AnalyticOnNhd ℂ f Sig.disk → AnalyticOnNhd ℂ g Sig.disk →
    (∀ σ∈Sig.disk, ‖f σ-tri A B C σ‖≤ε*m) →
    (∀ σ∈Sig.disk, ‖g σ-tri A B C σ‖≤ε*m) →
    (∀ᵐ σ : ℝ ∂Sig.μ, 0 < ‖g σ‖) ∧ IntegrableOn (fun σ : ℝ => Real.log ‖g σ‖) seg ∧
    ‖coefficient (fun σ : ℝ => Real.log ‖f σ‖) -
      coefficient (fun σ : ℝ => Real.log ‖g σ‖)‖ ≤ δ := by
  obtain ⟨η,hη,H⟩ := sigma_stable (δ/2) (half_pos hd)
  obtain ⟨D,_,HD⟩ := Sig.uniform
  let ε := min η (1/10)
  have hε : 0 < ε := lt_min hη (by norm_num)
  refine ⟨ε,hε,?_⟩
  intro A B C f g m hm hf hg h₁ h₂
  have hclose (k : ℂ → ℂ) (h : ∀ σ∈Sig.disk, ‖k σ-tri A B C σ‖≤ε*m) :
      (∀ σ∈Sig.disk, ‖k σ-tri A B C σ‖≤η*m) ∧
      (∀ σ∈Sig.disk, ‖k σ-tri A B C σ‖ ≤ m/10) := by
    constructor
    · intro σ hs
      exact (h σ hs).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hm.le)
    · intro σ hs
      exact (h σ hs).trans ((mul_le_mul_of_nonneg_right (min_le_right _ _) hm.le).trans_eq (by ring))
  obtain ⟨h₁a,h₁b⟩ := hclose f h₁
  obtain ⟨h₂a,h₂b⟩ := hclose g h₂
  obtain ⟨zf,hzf⟩ := Sig.tri_good A B C f hm hf h₁b
  obtain ⟨zg,hzg⟩ := Sig.tri_good A B C g hm hg h₂b
  obtain ⟨zt,hzt⟩ := Sig.tri_good A B C (tri A B C) hm (Sig.tri_diff A B C)
    (fun σ _ => by rw [sub_self,norm_zero]; exact div_nonneg hm.le (by norm_num))
  have cf : Sig.Control f m D := HD hzf
  have cg : Sig.Control g m D := HD hzg
  have ct : Sig.Control (tri A B C) m D := HD hzt
  have iF : IntegrableOn (fun t : ℝ => Real.log ‖f t‖) seg := cf.int hzf
  have iG : IntegrableOn (fun t : ℝ => Real.log ‖g t‖) seg := cg.int hzg
  have iT : IntegrableOn (fun t : ℝ => Real.log ‖tri A B C t‖) seg := ct.int hzt
  have bF := (coefficient_sub_bound iF iT).trans (H A B C f hm hf h₁a)
  have bG := (coefficient_sub_bound iG iT).trans (H A B C g hm hg h₂a)
  refine ⟨cg.1,iG,(norm_sub_le_norm_sub_add_norm_sub _
    (coefficient (fun t : ℝ => Real.log ‖tri A B C t‖)) _).trans ?_⟩
  rw [norm_sub_rev _ (coefficient (fun t : ℝ => Real.log ‖g t‖))]
  linarith only [add_le_add bF bG]

/-- Uniform matching of the fourth coefficients at points where both families are close. -/
theorem stable (δ : ℝ) (hd : 0<δ) : ∃ ε : ℝ, 0<ε ∧
    ∀ (G : ℂ → ℂ) (K : ℕ) (c y : ℝ) (z A B C : ℂ),
    let m := max (max ‖A‖ ‖B‖) ‖C‖
    0 < m → AnalyticOnNhd ℂ (fun σ => actual G K c y σ z) (closedBall 0 40) →
    (∀ σ∈closedBall (0:ℂ) 40, ‖actual G K c y σ z-tri A B C σ‖≤ε*m) →
    (∀ σ∈closedBall (0:ℂ) 40, ‖ideal G K c y σ z-tri A B C σ‖≤ε*m) →
    ‖proj (active G K c y) z-proj (model G K c y) z‖≤δ := by
  obtain ⟨ε,hε,H⟩ := common_comparison δ hd
  refine ⟨ε,hε,?_⟩
  intro G K c y z A B C m hm ha h₁ h₂
  obtain ⟨hi,hint,hb⟩ := H A B C (fun σ => actual G K c y σ z)
    (fun σ => ideal G K c y σ z) hm ha (ideal_holo G K c y z) h₁ h₂
  rw [← coefficient_ideal G K c y z hi hint]
  exact hb

end Shift18
