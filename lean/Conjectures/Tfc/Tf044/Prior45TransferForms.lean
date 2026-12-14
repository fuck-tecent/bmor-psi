import Conjectures.Tfc.Tf044.Prior45Radial
import Conjectures.Tfc.Tf039.AlphaZeroCorrelation

-- Adapted from Goldbach Proofs Tf045.Bridge (Apache-2.0).
section Prior45Bridge
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero N11
namespace TF45
variable {N : ℕ} {w : ℝ → ℝ} {a : ℝ} {T : N11.Op N}

def ρ (w : ℝ → ℝ) (x : N11.H N) (y : Space N) := Real.sqrt (w ‖y‖)*x.val y

theorem rho_mem (hw : Wt N a w) (x : N11.H N) : MemLp (ρ w x) 2 volume := by
  refine (Lp.memLp x.val).of_le_mul (c:=Real.sqrt (w 0))
    ((C11.measurable hw).sqrt.aestronglyMeasurable.mul (Lp.memLp x.val).aestronglyMeasurable) ?_
  filter_upwards with y
  simp only [ρ,norm_mul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hw.anti.antitoneOn
    (Set.mem_Ici.mpr le_rfl) (norm_nonneg y) (norm_nonneg y))) (abs_nonneg _)

theorem rho_inner (hw : Wt N a w) (x y : N11.H N) :
    Integrable (fun z => ρ w x z*ρ w y z/w ‖z‖) volume ∧
    (∫ z, ρ w x z*ρ w y z/w ‖z‖)=inner ℝ x y := by
  have eq (z : Space N) : ρ w x z*ρ w y z/w ‖z‖ = x.val z*y.val z := by
    have hp := hw.pos _ (show ‖z‖ ∈ Set.Ici (0:ℝ) from norm_nonneg _)
    unfold ρ
    rw [mul_mul_mul_comm,←sq,Real.sq_sqrt hp.le,mul_div_cancel_left₀ _ hp.ne']
  simp only [eq]
  refine ⟨(Lp.memLp x.val).integrable_mul (Lp.memLp y.val),?_⟩
  change _ = inner ℝ x.val y.val
  simp only [L2.inner_def,Real.inner_apply]

theorem rho_int (hw : Wt N a w) (x : N11.H N) :
    Integrable (fun z => (ρ w x z)^2/w ‖z‖) volume := by
  simpa only [sq] using (rho_inner hw x x).1

theorem rho_norm (hw : Wt N a w) (x : N11.H N) :
    (∫ z, (ρ w x z)^2/w ‖z‖)=‖x‖^2 := by
  simpa only [real_inner_self_eq_norm_sq,sq] using (rho_inner hw x x).2

theorem rho_lin (w : ℝ → ℝ) (x y : N11.H N) (c d : ℝ) :
    ρ w (c • x+d • y) =ᵐ[volume] fun z => c*ρ w x z+d*ρ w y z := by
  filter_upwards [Lp.coeFn_add (c • x.val) (d • y.val),Lp.coeFn_smul c x.val,
    Lp.coeFn_smul d y.val] with z hz hx hy
  change Real.sqrt (w ‖z‖)*((c • x.val+d • y.val) z) = _
  rw [hz,Pi.add_apply,hx,hy,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  unfold ρ
  ring

theorem rho_onto (hw : Wt N a w) {f : Profile N} (hm : AEMeasurable f volume)
    (hr : ∃ F:ℝ→ℝ,∀ᵐ x ∂volume,f x=F ‖x‖)
    (hi : Integrable (fun x => f x^2/w ‖x‖) volume) : ∃ x:N11.H N, ρ w x =ᵐ[volume] f := by
  let g := fun x => f x/Real.sqrt (w ‖x‖)
  have hg : MemLp g 2 volume := by
    refine (memLp_two_iff_integrable_sq (hm.div (C11.measurable hw).sqrt.aemeasurable).aestronglyMeasurable).mpr ?_
    apply hi.congr
    filter_upwards with z
    rw [Pi.div_apply,div_pow, Real.sq_sqrt (hw.pos _ (norm_nonneg z)).le]
  obtain ⟨F,hF⟩ := hr
  have he : hg.toLp g ∈ N11.H N := by
    refine ⟨fun r => F r/Real.sqrt (w r),?_⟩
    filter_upwards [hg.coeFn_toLp,hF] with x hx hx'
    rw [hx]; unfold g; rw [hx']
  refine ⟨⟨_,he⟩,?_⟩
  filter_upwards [hg.coeFn_toLp] with z hz
  change Real.sqrt (w ‖z‖)*(hg.toLp g z) = _
  rw [hz]
  exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hw.pos _ (norm_nonneg z))).ne'

theorem rho_pair (hw : Wt N a w) (ht : Acts a w T) (x y : N11.H N) :
    Integrable (pairIntegrand (rieszKernel N a) (ρ w x) (ρ w y)) (volume.prod volume) ∧
    pairEnergy (rieszKernel N a) (ρ w x) (ρ w y) = inner ℝ x (T y) := by
  obtain ⟨S,hS,-⟩ := C11.make hw
  have hi : Integrable (pairIntegrand (rieszKernel N a) (ρ w x) (ρ w y)) (volume.prod volume) := by
    apply (S.bilinear y.val x.val).congr
    filter_upwards with z
    change S.A z.1 z.2 * x.val z.1 * y.val z.2 = _
    rw [hS]
    change Real.sqrt (w ‖z.1‖)*rieszKernel N a (z.1-z.2)*Real.sqrt (w ‖z.2‖) *
      x.val z.1 * y.val z.2 = _
    unfold pairIntegrand ρ
    ring
  refine ⟨hi,?_⟩
  change _ = inner ℝ x.val (T y).val
  rw [pairEnergy, lebesgue, integral_prod _ hi,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ht.act y] with z hz
  rw [Real.inner_apply,hz,←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  unfold pairIntegrand ρ
  ring
end TF45
end
end Prior45Bridge

-- Adapted from Goldbach Proofs Tf045.Eigen (Apache-2.0).
section Prior45Eigen
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero
namespace TF45
variable {N : ℕ} {w V : ℝ → ℝ} {a l : ℝ} {T : N11.Op N} {x : N11.H N}

def One (h : Profile N) : Prop :=
  ∃ S : Set (Space N), (∀ᵐ x ∂volume,x∈S) ∧
    ∀ x∈S, ∀ y∈S, ‖x‖<‖y‖ → h x<0 → 0<h y → False

theorem rho_rad (w : ℝ → ℝ) (x : N11.H N) : ∃ F:ℝ→ℝ,∀ᵐ y ∂volume, ρ w x y=F ‖y‖ := by
  obtain ⟨g,hg⟩ := x.property
  refine ⟨fun r => Real.sqrt (w r)*g r,?_⟩
  filter_upwards [hg] with y hy
  rw [ρ,hy]

theorem rho_one (hw : N11.Wt N a w) (ho : N11.One x) : One (ρ w x) := by
  obtain ⟨S,hS,h⟩ := ho
  refine ⟨S,hS,?_⟩
  intro y hy z hz hlt hn hp
  exact h y hy z hz hlt
    (lt_of_not_ge (fun h0 => hn.not_ge (mul_nonneg (Real.sqrt_nonneg _) h0)))
    ((mul_pos_iff_of_pos_left (Real.sqrt_pos.mpr (hw.pos _ (norm_nonneg z)))).mp hp)

theorem rho_pos (hw : N11.Wt N a w) (hx : x≠0) : 0 < massL2 (ρ w x) := by
  rw [massL2,lebesgue]
  simp only [sq_abs]
  refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) ?_
  intro h
  have he := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (rho_mem hw x).integrable_sq).mp h.symm
  have hn : ‖x‖^2 = 0 := by
    rw [←rho_norm hw x]
    apply integral_eq_zero_of_ae
    filter_upwards [he] with y hy
    change ρ w x y ^ 2 = 0 at hy
    rw [hy,zero_div]; rfl
  exact (sq_pos_of_pos (norm_pos_iff.mpr hx)).ne hn.symm

theorem rho_scale (w : ℝ → ℝ) (x : N11.H N) (c : ℝ) :
    massL2 (ρ w (c • x))=c^2*massL2 (ρ w x) := by
  simp only [massL2,lebesgue,sq_abs]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c x.val] with z hz
  change (Real.sqrt (w ‖z‖)*(c • x.val) z)^2 = _
  rw [hz,Pi.smul_apply,smul_eq_mul,ρ]
  ring

theorem rho_test (hw : N11.Wt N a w) (ht : N11.Acts a w T) (he : T x=l • x)
    (g:Profile N) (hr : ∃ F:ℝ→ℝ,∀ᵐ y ∂volume,g y=F ‖y‖)
    (hm : AEMeasurable g volume) (hi : Integrable (fun y => g y^2/w ‖y‖) volume) :
    Integrable (pairIntegrand (rieszKernel N a) (ρ w x) g) (volume.prod volume) ∧
    pairEnergy (rieszKernel N a) (ρ w x) g=l * ∫ y,ρ w x y*g y/w ‖y‖ ∧
    Integrable (fun y => ρ w x y*g y/w ‖y‖) volume := by
  obtain ⟨y,hy⟩ := rho_onto hw hm hr hi
  have ep : pairIntegrand (rieszKernel N a) (ρ w x) (ρ w y) =ᵐ[volume.prod volume]
      pairIntegrand (rieszKernel N a) (ρ w x) g := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=volume) (ν:=volume)).ae hy] with z hz
    simp only [pairIntegrand,hz]
  have ei : (fun r => ρ w x r * ρ w y r / w ‖r‖) =ᵐ[volume] fun r => ρ w x r * g r / w ‖r‖ := by
    filter_upwards [hy] with r hr
    rw [hr]
  obtain ⟨ip,eq⟩ := rho_pair hw ht x y
  obtain ⟨ii,ee⟩ := rho_inner hw x y
  refine ⟨ip.congr ep,?_,ii.congr ei⟩
  rw [←integral_congr_ae ei,ee]
  exact (integral_congr_ae ep.symm).trans (eq.trans ((ht.sym x y).symm.trans (by
    change inner ℝ (T x) y = _
    rw [he]; exact real_inner_smul_left x y l)))

theorem normalized (hw : N11.Wt N a w) (hx : ‖x‖=1) (he : T x=l • x) (ho : N11.One x) :
    ∃ z : N11.H N, T z=l • z ∧ N11.One z ∧ massL2 (ρ w z)=1 := by
  have hn : x≠0 := norm_ne_zero_iff.mp (hx.symm ▸ one_ne_zero)
  have hp := rho_pos hw hn
  let c : ℝ := (Real.sqrt (massL2 (ρ w x)))⁻¹
  have cp : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hp)
  refine ⟨c • x,?_,N11.scaleOne cp ho,?_⟩
  · rw [map_smul,he,smul_comm]
  rw [rho_scale]
  unfold c
  rw [inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']

theorem rho_cost (hw : N11.Wt N a (fun r => 1/(1+a*V r))) (z : N11.H N) :
    Integrable (fun y => V ‖y‖ * (ρ (fun r => 1/(1+a*V r)) z y)^2) volume := by
  let w := fun r => 1/(1+a*V r)
  have e : ∀ y:Space N, ((ρ w z y)^2/w ‖y‖-(ρ w z y)^2)/a = V ‖y‖*(ρ w z y)^2 := by
    intro y
    have hh (u v : ℝ) : (u/(1/(1+a*v))-u)/a=v*u := by
      rw [div_div_eq_mul_div,div_one]
      have ha := hw.ap
      field_simp
      ring
    exact hh _ _
  exact (((rho_int hw z).sub (rho_mem hw z).integrable_sq).div_const a).congr (Filter.Eventually.of_forall e)

theorem eigenAux (hw : N11.Wt N a w)
    (ht : N11.Acts a w T) (hcost : ∀ z : N11.H N, Integrable (fun y => V ‖y‖ * (ρ w z y)^2) volume)
    (hx : ‖x‖=1) (he : T x=l • x) (ho : N11.One x) :
    ∃ h:Profile N, MemLp h 2 volume ∧ massL2 h=1 ∧ One h ∧
      (∃ F:ℝ→ℝ,∀ᵐ y ∂volume,h y=F ‖y‖) ∧
      Integrable (fun y => V ‖y‖ * h y^2) volume ∧
      Integrable (pairIntegrand (rieszKernel N a) h h) (volume.prod volume) ∧
      ∀ g:Profile N, (∃ F:ℝ→ℝ,∀ᵐ y ∂volume,g y=F ‖y‖) → AEMeasurable g volume →
      Integrable (fun y => g y^2/w ‖y‖) volume →
      Integrable (pairIntegrand (rieszKernel N a) h g) (volume.prod volume) ∧
      pairEnergy (rieszKernel N a) h g=l * ∫ y,h y*g y / w ‖y‖ ∧
      Integrable (fun y => h y*g y/w ‖y‖) volume := by
  obtain ⟨z,hz,hzo,hzm⟩ := normalized (x:=x) (T:=T) hw hx he ho
  exact ⟨ρ w z,rho_mem hw z,hzm,rho_one (x:=z) hw hzo,rho_rad w z,hcost z,
    (rho_pair hw ht z z).1,rho_test (x:=z) hw ht hz⟩

theorem eigen (hw : N11.Wt N a (fun r => 1/(1+a*V r)))
    (ht : N11.Acts a (fun r => 1/(1+a*V r)) T) (_hl : 0<l)
    (hx : ‖x‖=1) (he : T x=l • x) (ho : N11.One x) :
    ∃ h:Profile N, MemLp h 2 volume ∧ massL2 h=1 ∧ One h ∧
      (∃ F:ℝ→ℝ,∀ᵐ y ∂volume,h y=F ‖y‖) ∧
      Integrable (fun y => V ‖y‖ * h y^2) volume ∧
      Integrable (pairIntegrand (rieszKernel N a) h h) (volume.prod volume) ∧
      ∀ g:Profile N, (∃ F:ℝ→ℝ,∀ᵐ y ∂volume,g y=F ‖y‖) → AEMeasurable g volume →
      Integrable (fun y => g y^2/(1/(1+a*V ‖y‖))) volume →
      Integrable (pairIntegrand (rieszKernel N a) h g) (volume.prod volume) ∧
      pairEnergy (rieszKernel N a) h g=l * ∫ y,h y*g y / (1/(1+a*V ‖y‖)) ∧
      Integrable (fun y => h y*g y/(1/(1+a*V ‖y‖))) volume := by
  exact eigenAux (N:=N) (w:=fun r => 1/(1+a*V r)) (V:=V) (a:=a) (l:=l) (T:=T) (x:=x) hw ht (rho_cost (N:=N) (V:=V) (a:=a) hw) hx he ho

end TF45
end
end Prior45Eigen

-- Adapted from Goldbach Proofs Tf045.TransferForms (Apache-2.0).
section Prior45TransferForms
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
end
end Prior45TransferForms
