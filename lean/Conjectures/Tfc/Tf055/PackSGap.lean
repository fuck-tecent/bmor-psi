import Conjectures.Tfc.Tf055.PackSEigen
import Conjectures.Tfc.Tf055.PackSSign
import Conjectures.Tfc.Tf055.Prior45Low
import Conjectures.Tfc.Tf055.Prior45Cost

-- Conjectures.Tfc.Tf055.STransferForms
section UnitConjecturesTfcTf055STransferForms
noncomputable section
-- Adapted from the TF045 spectral transfer for bounded radial weights.
namespace TF55.S
open TfcTf000 TfcTf000.AlphaZero MeasureTheory
variable {N : ℕ} {a : ℝ} {w V : ℝ → ℝ} {f g : Profile N} {T : N55.Op N}

theorem formIdentity (hf : MemLp f 2 volume) (vf : Integrable (fun x => V ‖x‖*f x^2) volume)
    (a : ℝ) :
    Integrable (fun x => f x^2/(1/(1+a*V ‖x‖))) volume ∧
    (∫ x,f x^2/(1/(1+a*V ‖x‖)))=massL2 f + a*∫ x,V ‖x‖*f x^2 := by
  have e (x:Space N) : f x^2/(1/(1+a*V ‖x‖))=f x^2+a*(V ‖x‖ * f x^2) := by
    rw [div_div_eq_mul_div,div_one];ring
  simp only [e,massL2,lebesgue,sq_abs]
  refine ⟨hf.integrable_sq.add (vf.const_mul a),?_⟩
  rw [integral_add hf.integrable_sq (vf.const_mul a),integral_const_mul]

theorem normal (hw : N55.Wt N a w) (hf : MemLp f 2 volume)
    (rf : ∃ F:ℝ→ℝ,∀ᵐ x ∂volume,f x=F ‖x‖) :
    ∃ u:N55.H N, ∀ z:N55.H N, inner ℝ u z = ∫ y, f y * ρ w z y := by
  let F : Profile N := fun y => w ‖y‖*f y
  have hm : AEMeasurable F volume :=
    (N55.C11.measurable hw).aemeasurable.mul hf.aestronglyMeasurable.aemeasurable
  have hr : ∃ G : ℝ→ℝ,∀ᵐ y ∂volume,F y=G ‖y‖ := by
    obtain ⟨G,hG⟩ := rf
    refine ⟨fun r => w r*G r,?_⟩
    filter_upwards [hG] with y hy
    unfold F;rw [hy]
  have hi : Integrable (fun y => F y^2/w ‖y‖) volume := by
    obtain ⟨D,hD⟩ := hw.bound
    refine (hf.integrable_sq.const_mul D).mono'
      ((hm.pow_const (2:ℕ)).div (N55.C11.measurable hw).aemeasurable).aestronglyMeasurable ?_
    filter_upwards with y
    have hp := hw.pos _ (show ‖y‖ ∈ Set.Ici (0:ℝ) from norm_nonneg _)
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sq_nonneg _) hp.le)]
    have e : F y^2/w ‖y‖ = w ‖y‖ * f y^2 := by unfold F;field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right (hD _ (norm_nonneg y)) (sq_nonneg _)
  obtain ⟨u,hu⟩ := rho_onto hw hm hr hi
  refine ⟨u,fun z => ?_⟩
  rw [←(rho_inner hw u z).2]
  apply integral_congr_ae
  filter_upwards [hu] with y hy
  rw [hy]
  unfold F
  rw [mul_assoc,mul_div_cancel_left₀ _ (hw.pos _ (norm_nonneg y)).ne']

theorem formPair (hw : N55.Wt N a w) (ht : N55.Acts a w T)
    (z : N55.H N) (hz : ρ w z =ᵐ[volume] f) :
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

theorem normal_eq {u z : N55.H N} (hu : ∀ y:N55.H N, inner ℝ u y = ∫ x,f x*ρ w y x)
    (hz : ρ w z =ᵐ[volume] g) : inner ℝ u z = ∫ x,f x*g x := by
  rw [hu]
  apply integral_congr_ae
  filter_upwards [hz] with x hx
  rw [hx]

theorem normal_self {u z : N55.H N} (hu : ∀ y:N55.H N, inner ℝ u y = ∫ x,f x*ρ w y x)
    (hz : ρ w z =ᵐ[volume] f) (hn : massL2 f=1) : inner ℝ u z=1 := by
  rw [normal_eq hu hz]
  simp only [massL2,lebesgue,sq_abs] at hn
  simpa only [sq] using hn
end TF55.S
end
end UnitConjecturesTfcTf055STransferForms

-- Conjectures.Tfc.Tf055.STransferAlgebra
section UnitConjecturesTfcTf055STransferAlgebra
noncomputable section
-- Adapted from the TF045 spectral transfer for bounded radial weights.
namespace TF55.S
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T : E →L[ℝ] E}

theorem overlap {a ε δ l : ℝ} {u x y : E} (ha : 0<a) (_ep : 0<ε) (de : ε<δ/8)
    (hs : T.toLinearMap.IsSymmetric) (he : T x=l • x) (cl : 1-a*ε ≤ l) (lb : l ≤ 1+a*ε)
    (uy : inner ℝ u y=1) (hy : ‖y‖^2≤2)
    (low : ∀ z, inner ℝ u z=0 → inner ℝ z (T z) ≤ (1+a*ε)*‖z‖^2)
    (top : (1+a*ε)*‖y‖^2+a*δ ≤ inner ℝ y (T y)) :
    δ*(inner ℝ u x)^2 ≤ 8*ε*‖x‖^2 := by
  let t := inner ℝ u x
  let b := 1+a*ε
  have z : inner ℝ u (x-t • y)=0 := by
    rw [inner_sub_right,real_inner_smul_right,uy,mul_one]
    exact sub_self _
  have neg := low _ z
  have eq : inner ℝ x (T y)=l*inner ℝ x y := by rw [←hs.apply_clm,he,real_inner_smul_left]
  have e : inner ℝ y x=inner ℝ x y := real_inner_comm _ _
  rw [map_sub,map_smul,he,inner_sub_left,inner_sub_right,inner_sub_right,norm_sub_sq_real] at neg
  simp only [real_inner_smul_left,real_inner_smul_right,eq,e,real_inner_self_eq_norm_sq,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at neg
  have one : a*δ*t^2 ≤ (b-l)*(‖x‖^2-2*t*inner ℝ x y) := by
    unfold b
    linear_combination neg + t^2*top
  have two : ‖x‖^2-2*t*inner ℝ x y ≤ 2*‖x‖^2+2*t^2 := by
    have h := sq_nonneg ‖x + t • y‖
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h
    nlinarith only [h,mul_le_mul_of_nonneg_left hy (sq_nonneg t)]
  have three := one.trans ((mul_le_mul_of_nonneg_left two (show 0≤b-l from sub_nonneg.mpr lb)).trans
    (mul_le_mul_of_nonneg_right (show b-l≤2*a*ε by unfold b;linarith) (by positivity)))
  apply le_of_mul_le_mul_left _ ha
  change a*(δ*t^2) ≤ _
  have dd : 8*ε≤δ := by linarith
  linear_combination 2*three + (a*t^2)*dd

lemma lift_lower {u:E} {b:ℝ} (low : ∀ x : E, inner ℝ u x=0 → x≠0 →
    ∃ c:ℝ,0<c ∧ inner ℝ (c • x) (T (c • x)) ≤ b*‖c • x‖^2) :
    ∀ x, inner ℝ u x=0 → inner ℝ x (T x) ≤ b*‖x‖^2 := by
  intro x hx
  by_cases e:x=0
  · simp [e]
  obtain ⟨c,hc,hh⟩ := low x hx e
  rw [map_smul,real_inner_smul_left,real_inner_smul_right,norm_smul,
    Real.norm_of_nonneg hc.le,mul_pow] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hc)
  linear_combination hh

lemma test_ind {x y u v : E} (ux : inner ℝ u x=1) (uy : inner ℝ u y=0)
    (vx : inner ℝ v x=0) (vy : inner ℝ v y=1) (a b : ℝ) (h : a≠0 ∨ b≠0) :
    a • x + b • y ≠ 0 := by
  intro he
  have e1 := congrArg (inner ℝ u) he
  have e2 := congrArg (inner ℝ v) he
  simp only [inner_add_right,real_inner_smul_right,ux,uy,vx,vy,mul_zero,mul_one,zero_add,
    inner_zero_right] at e1 e2
  rcases h with h|h
  · exact h (by linarith)
  exact h (by linarith)
end TF55.S
end
end UnitConjecturesTfcTf055STransferAlgebra

-- Conjectures.Tfc.Tf055.STransferLow
section UnitConjecturesTfcTf055STransferLow
noncomputable section
-- Adapted from the TF045 spectral transfer for bounded radial weights.
namespace TF55.S
open TfcTf000 TfcTf000.AlphaZero MeasureTheory
variable {N : ℕ} {a ε : ℝ} {V : ℝ → ℝ} {f : Profile N} {T : N55.Op N} {u:N55.H N}

theorem rho_unit {w : ℝ→ℝ} (hw : N55.Wt N a w) (z : N55.H N) (hz : z≠0) :
    ∃ c : ℝ, 0<c ∧ massL2 (ρ w (c • z))=1 := by
  have hp := rho_pos (x:=z) hw hz
  refine ⟨_,inv_pos.mpr (Real.sqrt_pos.mpr hp),?_⟩
  rw [rho_scale,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']

theorem rho_unit_norm (hw : N55.Wt N a (fun r => 1/(1+a*V r))) (z : N55.H N)
    (hn : massL2 (ρ (fun r => 1/(1+a*V r)) z)=1) :
    1+a*(∫ y,V ‖y‖*(ρ (fun r => 1/(1+a*V r)) z y)^2)=‖z‖^2 := by
  have e := (formIdentity (V:=V) (rho_mem hw z) (rho_cost (V:=V) hw z) a).2
  rw [hn] at e
  exact e.symm.trans (rho_norm hw z)

theorem transferLow (hw : N55.Wt N a (fun r => 1/(1+a*V r)))
    (ht : N55.Acts a (fun r => 1/(1+a*V r)) T)
    (hu : ∀ z:N55.H N, inner ℝ u z = ∫ y,f y*ρ (fun r => 1/(1+a*V r)) z y)
    (low : ∀ h:Profile N, MemLp h 2 volume → massL2 h=1 →
      (∃ F:ℝ→ℝ,∀ᵐ x ∂volume,h x=F ‖x‖) → Integrable (fun x=>V ‖x‖*h x^2) volume →
      (∫ x,f x*h x)=0 → Integrable (pairIntegrand (rieszKernel N a) h h) (volume.prod volume) →
      pairEnergy (rieszKernel N a) h h ≤ (1+a*ε)*(1+a*∫ x,V ‖x‖*h x^2)) :
    ∀ z, inner ℝ u z=0 → inner ℝ z (T z) ≤ (1+a*ε)*‖z‖^2 := by
  apply lift_lower
  intro z hz hn
  obtain ⟨c,hc,he⟩ := rho_unit hw z hn
  let w := fun r => 1/(1+a*V r)
  let y := c • z
  have p : inner ℝ u y=0 := (real_inner_smul_right u z c).trans (by rw [hz,mul_zero])
  obtain ⟨hi,eq⟩ := rho_pair hw ht y y
  have e := low (ρ w y) (rho_mem hw y) he (rho_rad w y) (rho_cost (V:=V) hw y)
    ((hu y).symm.trans p) hi
  exact ⟨c,hc,eq.symm.trans_le (e.trans_eq (congrArg ((1+a*ε)*·) (rho_unit_norm (V:=V) hw y he)))⟩

end TF55.S
end
end UnitConjecturesTfcTf055STransferLow

-- Conjectures.Tfc.Tf055.STransferTest
section UnitConjecturesTfcTf055STransferTest
noncomputable section
-- Adapted from the TF045 spectral transfer for bounded radial weights.
namespace TF55.S
open TfcTf000 TfcTf000.AlphaZero MeasureTheory
variable {N : ℕ} {a c : ℝ} {w : ℝ → ℝ} {f g : Profile N} {T : N55.Op N} {u x y:N55.H N}

theorem transferTest (hw : N55.Wt N a w) (ht : N55.Acts a w T)
    (hu : ∀ z:N55.H N, inner ℝ u z = ∫ s,f s*ρ w z s)
    (hx : ρ w x =ᵐ[volume] f) (hy : ρ w y =ᵐ[volume] g)
    (hg : MemLp g 2 volume) (nf : massL2 f=1) (ng : massL2 g=1)
    (rg : ∃ F:ℝ→ℝ,∀ᵐ s ∂volume,g s=F ‖s‖)
    (fg : (∫ s,f s*g s)=0)
    (test : ∀ b d:ℝ, let h := fun s=>b*f s+d*g s;
      c*(∫ s,h s^2/w ‖s‖) ≤ pairEnergy (rieszKernel N a) h h) :
    ∀ v:N55.H N, ∃ z:N55.H N,z≠0 ∧ inner ℝ v z=0 ∧ c*‖z‖^2 ≤ inner ℝ z (T z) := by
  obtain ⟨v,hv⟩ := normal hw hg rg
  have ux := normal_self hu hx nf
  have uy := (normal_eq hu hy).trans fg
  have vx : inner ℝ v x=0 := by
    rw [normal_eq hv hx]
    simpa only [mul_comm] using fg
  have vy := normal_self hv hy ng
  apply test_two x y
  intro b d hn
  refine ⟨test_ind ux uy vx vy b d hn,?_⟩
  have h : ρ w (b • x + d • y) =ᵐ[volume] fun s=>b*f s+d*g s := by
    filter_upwards [rho_lin w x y b d,hx,hy] with z hz ex ey
    rw [hz,ex,ey]
  obtain ⟨eq,ep⟩ := formPair hw ht (b • x+d • y) h
  rw [←eq,←ep]
  exact test b d
end TF55.S
end
end UnitConjecturesTfcTf055STransferTest

-- Conjectures.Tfc.Tf055.STransfer
section UnitConjecturesTfcTf055STransfer
noncomputable section
-- Adapted from the TF045 spectral transfer for bounded radial weights.
namespace TF55.S
open TfcTf000 TfcTf000.AlphaZero MeasureTheory
variable {N : ℕ} {a ε δ : ℝ} {V : ℝ → ℝ} {T : N55.Op N} {f g : Profile N}

theorem transfer (hw : N55.Wt N a (fun r => 1/(1+a*V r)))
    (ht : N55.Acts a (fun r => 1/(1+a*V r)) T)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (nf : massL2 f=1) (ng : massL2 g=1)
    (rf : ∃ F:ℝ→ℝ,∀ᵐ x ∂volume,f x=F ‖x‖) (rg : ∃ F:ℝ→ℝ,∀ᵐ x ∂volume,g x=F ‖x‖)
    (fg : (∫ x,f x*g x)=0) {n : Profile N} (hn : MemLp n 2 volume)
    (rn : ∃ F:ℝ→ℝ,∀ᵐ x ∂volume,n x=F ‖x‖) (np : (∫ x,n x*f x)=1)
    (vf : Integrable (fun x=>V ‖x‖*f x^2) volume)
    (vg : Integrable (fun x=>V ‖x‖*g x^2) volume)
    (ep : 0<ε) (ae : a*ε<1) (de : ε<δ/8) (fw : (∫ x,f x^2/(1/(1+a*V ‖x‖)))≤2)
    (low : ∀ h:Profile N, MemLp h 2 volume → massL2 h=1 →
      (∃ F:ℝ→ℝ,∀ᵐ x ∂volume,h x=F ‖x‖) → Integrable (fun x=>V ‖x‖*h x^2) volume →
      (∫ x,n x*h x)=0 → Integrable (pairIntegrand (rieszKernel N a) h h) (volume.prod volume) →
      pairEnergy (rieszKernel N a) h h ≤ (1+a*ε)*(1+a*∫ x,V ‖x‖*h x^2))
    (test : ∀ u v:ℝ, let h := fun x=>u*f x+v*g x;
      (1-a*ε)*(∫ x,h x^2/(1/(1+a*V ‖x‖))) ≤ pairEnergy (rieszKernel N a) h h)
    (top : (1+a*ε)*(∫ x,f x^2/(1/(1+a*V ‖x‖)))+a*δ≤pairEnergy (rieszKernel N a) f f) :
    ∃ h:Profile N, MemLp h 2 volume ∧ massL2 h=1 ∧ One h ∧
      (∃ F:ℝ→ℝ,∀ᵐ x ∂volume,h x=F ‖x‖) ∧ Integrable (fun x=>V ‖x‖*h x^2) volume ∧
      Integrable (pairIntegrand (rieszKernel N a) h h) (volume.prod volume) ∧
      (1-a*ε)*(1+a*∫ x,V ‖x‖*h x^2) ≤ pairEnergy (rieszKernel N a) h h ∧
      δ*(∫ x,n x*h x)^2 ≤ 8*ε*(1+a*∫ x,V ‖x‖*h x^2) := by
  let w := fun r => 1/(1+a*V r)
  obtain ⟨x,hx⟩ := rho_onto (w:=w) hw hf.aestronglyMeasurable.aemeasurable rf
    (formIdentity (V:=V) hf vf a).1
  obtain ⟨y,hy⟩ := rho_onto (w:=w) hw hg.aestronglyMeasurable.aemeasurable rg
    (formIdentity (V:=V) hg vg a).1
  obtain ⟨v,hv⟩ := normal (w:=w) hw hf rf
  obtain ⟨u,hu⟩ := normal (w:=w) hw hn rn
  have hlo := transferLow (u:=u) (V:=V) (f:=n) (ε:=ε) hw ht hu low
  have htest := transferTest (u:=v) (w:=w) (x:=x) (y:=y) (c:=1-a*ε)
    hw ht hv hx hy hg nf ng rg fg test
  obtain ⟨e1,e2⟩ := formPair (w:=w) hw ht x hx
  rw [e1] at fw
  rw [e1,e2] at top
  have gp := mul_pos hw.ap (show 0<δ by linarith)
  have st := lt_of_lt_of_le (lt_add_of_pos_right _ gp) top
  obtain ⟨l,cl,lb,_,z,hz,he,ho⟩ := second (w:=w) hw ht (sub_pos.mpr ae) htest ⟨u,hlo⟩ ⟨x,st⟩
  obtain ⟨b,hb,hbo,hbm⟩ := normalized (w:=w) (x:=z) (T:=T) hw hz he ho
  obtain ⟨pi,qe⟩ := rho_pair (w:=w) hw ht b b
  have norm := rho_unit_norm (V:=V) hw b hbm
  refine ⟨ρ w b,rho_mem hw b,hbm,rho_one (x:=b) hw hbo,rho_rad w b,rho_cost (V:=V) hw b,pi,?_,?_⟩
  · rw [norm,qe,hb]
    exact (mul_le_mul_of_nonneg_right cl (sq_nonneg _)).trans_eq
      ((congrArg (l*·) (real_inner_self_eq_norm_sq b).symm).trans (real_inner_smul_right b b l).symm)
  rw [norm,←hu]
  exact overlap (u:=u) (x:=b) (y:=x) hw.ap ep de ht.sym hb cl lb
    ((normal_eq (w:=w) hu hx).trans np) fw hlo top
end TF55.S
end
end UnitConjecturesTfcTf055STransfer

-- Conjectures.Tfc.Tf055.STransferLimit
section UnitConjecturesTfcTf055STransferLimit
noncomputable section
namespace TF55.S
open TF45
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
variable {N : ℕ} {γ c C δ : ℝ} {α ε : ℕ→ℝ} {V : ℕ→ℝ→ℝ}
  {W f : Profile N} {h : ℕ→Profile N}

theorem radialLimit {d : ℕ → Profile N} (hs : Strong d f)
    (hd : ∀ i, ∃ F : ℝ → ℝ, ∀ᵐ x ∂volume, d i x = F ‖x‖) :
    ∃ H : ℝ → ℝ, ∀ᵐ x ∂volume, f x = H ‖x‖ := by
  choose F e using hd
  refine ⟨fun r => limUnder atTop (fun i => F i r),?_⟩
  filter_upwards [hs.point, ae_all_iff.mpr e] with x hx ex
  exact (hx.congr' (Eventually.of_forall ex)).limUnder_eq.symm

theorem oneStrong (ho : ∀ i, One (h i)) (hs : Strong h f) : One f := by
  choose S hS hO using ho
  refine ⟨{x | (∀ i,x∈S i) ∧ Tendsto (fun i => h i x) atTop (𝓝 (f x))},
    (ae_all_iff.mpr hS).and hs.point,?_⟩
  intro x hx y hy z hz xy yz px ny pz
  obtain ⟨i,hx',hy',hz'⟩ := ((hx.2.eventually (lt_mem_nhds px)).and
    ((hy.2.eventually (gt_mem_nhds ny)).and (hz.2.eventually (lt_mem_nhds pz)))).exists
  exact hO i _ (hx.1 i) _ (hy.1 i) _ (hz.1 i) xy yz hx' hy' hz'

private theorem shift_int {g P : Profile N} (hm : MemLp g 2 volume)
    (hn : massL2 g=1) (hi : Integrable (fun x => P x*g x^2) volume) (B C : ℝ) :
    Integrable (fun x => B*(P x+C)*g x^2) volume ∧
    (∫ x, B*(P x+C)*g x^2)=B*((∫ x,P x*g x^2)+C) := by
  have eq (x : Space N) : B*(P x+C)*g x^2=B*(P x*g x^2+C*g x^2) := by ring
  simp only [massL2,lebesgue,sq_abs] at hn
  simp only [eq]
  refine ⟨(hi.add (hm.integrable_sq.const_mul C)).const_mul B,?_⟩
  rw [integral_const_mul,integral_add hi (hm.integrable_sq.const_mul C),integral_const_mul,hn,mul_one]

private theorem step_test {g P : Profile N} {a e : ℝ} (ha : 0<a) (hu : a<N)
    (hm : MemLp g 2 volume) (hn : massL2 g=1) (hi : Integrable (fun x=>P x*g x^2) volume)
    (hz : Integrable (pairIntegrand (rieszKernel N a) g g) (volume.prod volume))
    (hD : (1-a*e)*(1+a*∫ x,P x*g x^2) ≤ pairEnergy (rieszKernel N a) g g) (C : ℝ) :
    Test a (e+(1-a*e)*C) (fun x => (1-a*e)*(P x+C)) g := by
  obtain ⟨i,q⟩ := shift_int hm hn hi (1-a*e) C
  refine ⟨ha.le,hu,hm,hn,i,fun h => (ha.ne' h).elim,fun _ => ⟨hz,?_⟩⟩
  rw [hn,q,← sub_le_iff_le_add',le_div_iff₀ ha]
  linear_combination hD

theorem transferLimit (hn : 1≤N) (hg : 0<γ) (hc : 0<c) (_hd : 0<δ) {e : ℝ}
    (hf : MemLp f 2 volume) (ha : Tendsto α atTop (𝓝 0)) (he : Tendsto ε atTop (𝓝 e))
    (hp : ∀ i,0<α i ∧ α i<N ∧ 0<ε i ∧ α i*ε i<1/2)
    (hv : ∀ i,∀ᵐ x:Space N ∂volume,c*(1+‖x‖)^γ-C ≤ V i ‖x‖)
    (hw : ∀ᵐ x ∂volume,Tendsto (fun i => V i ‖x‖) atTop (𝓝 (W x)))
    (ht : ∀ i, MemLp (h i) 2 volume ∧ massL2 (h i)=1 ∧ One (h i) ∧
      (∃ F:ℝ→ℝ,∀ᵐ x ∂volume,h i x=F ‖x‖) ∧ Integrable (fun x=>V i ‖x‖*h i x^2) volume ∧
      Integrable (pairIntegrand (rieszKernel N (α i)) (h i) (h i)) (volume.prod volume) ∧
      (1-α i*ε i)*(1+α i*∫ x,V i ‖x‖*h i x^2) ≤ pairEnergy (rieszKernel N (α i)) (h i) (h i) ∧
      δ*(∫ x,f x*h i x)^2 ≤ 8*ε i*(1+α i*∫ x,V i ‖x‖*h i x^2)) :
    ∃ g:Profile N, MemLp g 2 volume ∧ massL2 g=1 ∧ One g ∧ (∃ F:ℝ→ℝ,∀ᵐ x ∂volume,g x=F ‖x‖) ∧ δ*(∫ x,f x*g x)^2 ≤ 8*e ∧
      FiniteNearForm g ∧ Integrable (fun x=>W x*g x^2) volume ∧ (∫ x,W x*g x^2) ≤ e+criticalForm g := by
  let A := fun i (x:Space N) => (1-α i*ε i)*(V i ‖x‖+C)
  let l := fun i => ε i+(1-α i*ε i)*C
  have tl : Tendsto l atTop (𝓝 (e+C)) := by
    simpa only [zero_mul,sub_zero,one_mul] using
      he.add (((ha.mul he).const_sub 1).mul_const C)
  have wa : ∀ i,∀ᵐ x ∂volume,c/2*(1+‖x‖)^γ ≤ A i x := by
    intro i
    filter_upwards [hv i] with x hx
    dsimp only [A]
    rw [show c/2*(1+‖x‖)^γ = (1/2)*(c*(1+‖x‖)^γ) by ring]
    apply mul_le_mul (by linarith [(hp i).2.2.2]) (by linarith) (by positivity)
    linarith [(hp i).2.2.2]
  have ta : ∀ᵐ x ∂volume,Tendsto (fun i => A i x) atTop (𝓝 (W x+C)) := by
    filter_upwards [hw] with x hx
    simpa only [zero_mul,sub_zero,one_mul] using ((ha.mul he).const_sub 1).mul (hx.add_const C)
  have step (i) : Test (α i) (l i) (A i) (h i) := by
    obtain ⟨hm,hu,_,_,hi,hz,hD,_⟩ := ht i
    exact step_test (P:=fun x=>V i ‖x‖) (hp i).1 (hp i).2.1 hm hu hi hz hD C
  obtain ⟨φ,hφ,g,hs,fn,hi,hq⟩ := recover (V:=fun x=>W x+C) hn hg (half_pos hc) ha tl wa ta step
  refine ⟨g,hs.mem,hs.unit,oneStrong (fun i => (ht (φ i)).2.2.1) hs,radialLimit hs (fun i => (ht (φ i)).2.2.2.1),?_,fn,?_⟩
  · obtain ⟨B,hB,hb⟩ := testCost hn hg (half_pos hc) ha tl wa step
    have lim := strongPair (d:=h ∘ φ) hf (fun i => (ht (φ i)).1) hs
    have li := (lim.pow 2).const_mul δ
    have ri := ((he.const_mul 8).mul ((ha.mul_const (2*B-C)).const_add 1)).comp hφ.tendsto_atTop
    have ee : δ*(∫ x,f x*g x)^2 ≤ 8*e*(1+0*(2*B-C)) := by
      apply le_of_tendsto_of_tendsto li ri
      filter_upwards [hφ.tendsto_atTop.eventually hb] with i hi'
      let j := φ i
      obtain ⟨hm,hu,_,_,hv',_,_,bound⟩ := ht j
      obtain ⟨pa,_,pe,hh⟩ := hp j
      have e := (shift_int (P:=fun x=>V j ‖x‖) hm hu hv' (1-α j*ε j) C).2
      have u : (∫ x,V j ‖x‖*h j x^2) ≤ 2*B-C := by
        apply le_sub_iff_add_le.mpr
        apply le_of_mul_le_mul_left _ (show 0<1-α j*ε j by linarith)
        exact (e.symm.trans_le hi').trans (by nlinarith [mul_lt_mul_of_pos_right hh hB])
      exact bound.trans (mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left u pa.le) _) (by positivity))
    simpa using ee
  · have hw' : Integrable (fun x=>W x*g x^2) volume := by
      refine (hi.sub (hs.mem.integrable_sq.const_mul C)).congr ?_
      filter_upwards with x
      change (W x+C)*g x^2-C*g x^2=_
      ring
    refine ⟨hw',?_⟩
    have e := (shift_int hs.mem hs.unit hw' 1 C).2
    simp only [one_mul] at e
    rw [e] at hq
    linarith
end TF55.S
end
end UnitConjecturesTfcTf055STransferLimit

-- Conjectures.Tfc.Tf055.SGap
section UnitConjecturesTfcTf055SGap
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
namespace TF55.S
open TF45
variable {N : ℕ} {m : ℝ} {f g : Profile N}

variable {α : ℕ→ℝ} {γ c C δ : ℝ} {V : ℕ→ℝ→ℝ} {W : Profile N}

def TrialAt (a ε δ : ℝ) (V : ℝ→ℝ) (f g : Profile N) : Prop :=
    Integrable (fun x=>V ‖x‖*f x^2) volume ∧ Integrable (fun x=>V ‖x‖*g x^2) volume ∧
    (∫ x,f x^2/(1/(1+a*V ‖x‖)))≤2 ∧
    (∀ u v:ℝ, let h := fun x=>u*f x+v*g x;
      (1-a*ε)*(∫ x,h x^2/(1/(1+a*V ‖x‖))) ≤ pairEnergy (rieszKernel N a) h h) ∧
    (1+a*ε)*(∫ x,f x^2/(1/(1+a*V ‖x‖)))+a*δ≤pairEnergy (rieszKernel N a) f f

def ModeAt (a ε δ : ℝ) (V : ℝ→ℝ) (f h : Profile N) : Prop :=
    MemLp h 2 volume ∧ massL2 h=1 ∧ One h ∧
    (∃ F:ℝ→ℝ,∀ᵐ x ∂volume,h x=F ‖x‖) ∧ Integrable (fun x=>V ‖x‖*h x^2) volume ∧
    Integrable (pairIntegrand (rieszKernel N a) h h) (volume.prod volume) ∧
    (1-a*ε)*(1+a*∫ x,V ‖x‖*h x^2) ≤ pairEnergy (rieszKernel N a) h h ∧
    δ*(∫ x,f x*h x)^2 ≤ 8*ε*(1+a*∫ x,V ‖x‖*h x^2)

lemma toMode {a ε : ℝ} {v : ℝ→ℝ} (hw : N55.Wt N a (fun r =>1/(1+a*v r)))
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (nf : massL2 f=1) (ng : massL2 g=1)
    (rf : ∃ F:ℝ→ℝ,∀ᵐ x ∂volume,f x=F ‖x‖) (rg : ∃ F:ℝ→ℝ,∀ᵐ x ∂volume,g x=F ‖x‖)
    (fg : (∫ x,f x*g x)=0) {n:Profile N} (hn' : MemLp n 2 volume)
    (rn : ∃ F:ℝ→ℝ,∀ᵐ x ∂volume,n x=F ‖x‖) (np : (∫x,n x*f x)=1) (ep : 0<ε) (ae : a*ε<1) (de : ε<δ/8)
    (hl : Below a ε v n) (ht : TrialAt a ε δ v f g) : ∃ h, ModeAt a ε δ v n h := by
  obtain ⟨T,hT⟩ := N55.compact hw
  exact transfer (N:=N) (a:=a) (V:=v) (T:=T) (ε:=ε) (δ:=δ) (f:=f) (g:=g)
    hw hT hf hg nf ng rf rg fg hn' rn np ht.1 ht.2.1 ep ae de ht.2.2.1 hl ht.2.2.2.1 ht.2.2.2.2

lemma gap {e : ℝ} (ep : 0<e) (de : e<δ/8) (hn : 1≤N) (hy : 0<γ) (hc : 0<c) (hd : 0<δ)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (nf : massL2 f=1) (ng : massL2 g=1)
    (rf : ∃ F:ℝ→ℝ,∀ᵐ x ∂volume,f x=F ‖x‖) (rg : ∃ F:ℝ→ℝ,∀ᵐ x ∂volume,g x=F ‖x‖)
    (fg : (∫ x,f x*g x)=0) {n:Profile N} (hn' : MemLp n 2 volume)
    (rn : ∃ F:ℝ→ℝ,∀ᵐ x ∂volume,n x=F ‖x‖) (np : (∫x,n x*f x)=1) (hnn : NonnegOn n W)
    (ha : Tendsto α atTop (𝓝 0)) (hp : ∀ i,0<α i)
    (hv : ∀ i,∀ᵐ x:Space N ∂volume,c*(1+‖x‖)^γ-C ≤ V i ‖x‖)
    (hw : ∀ᵐ x ∂volume,Tendsto (fun i=>V i ‖x‖) atTop (𝓝 (W x)))
    (wt : ∀ᶠ i in atTop,N55.Wt N (α i) (fun r=>1/(1+α i*V i r)))
    (ht : ∀ᶠ i in atTop, TrialAt (α i) e δ (V i) f g) :
    ∃ g:Profile N, MemLp g 2 volume ∧ massL2 g=1 ∧ One g ∧ (∃ F:ℝ→ℝ,∀ᵐ x ∂volume,g x=F ‖x‖) ∧ δ*(∫ x,n x*g x)^2 ≤ 8*e ∧
      FiniteNearForm g ∧ Integrable (fun x=>W x*g x^2) volume ∧ (∫ x,W x*g x^2) ≤ e+criticalForm g := by
  have aux (k : ℕ) : ∃ i, k ≤ i ∧ α i < N ∧ α i*e<1/2 ∧ ∃ h,ModeAt (α i) (e) δ (V i) n h := by
    obtain ⟨i,hi,hi',hl,hw',ht'⟩ := ((eventually_ge_atTop k).and
      (((ha.mul_const (e)).eventually (gt_mem_nhds (by norm_num : (0:ℝ)*e<1/2))).and
      ((below hn hy hc hn' hnn ha hp hv hw ep).and (wt.and ht)))).exists
    exact ⟨i,hi,hw'.alt.trans_le (min_le_right _ _),hi',
      toMode (a:=α i) (v:=V i) hw' hf hg nf ng rf rg fg hn' rn np ep (by linarith) de hl ht'⟩
  choose φ hφ hN hε h hh using aux
  have tφ := tendsto_atTop_mono hφ tendsto_id
  exact transferLimit (V:=V ∘ φ) (h:=h) hn hy hc hd hn' (ha.comp tφ) (ε:=fun _=>e) tendsto_const_nhds
    (fun i=>⟨hp _,hN i,ep,hε i⟩) (fun i => hv (φ i))
    (hw.mono fun _ hx => hx.comp tφ) hh
end TF55.S
end
end UnitConjecturesTfcTf055SGap
