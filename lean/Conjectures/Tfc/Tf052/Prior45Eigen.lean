import Conjectures.Tfc.Tf052.Prior45Bridge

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
