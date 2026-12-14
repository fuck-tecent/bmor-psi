import Conjectures.Tfc.Tf055.PackForceEq
import Conjectures.Tfc.Tf055.PackForceLimit
import Conjectures.Tfc.Tf055.PackNullDecay
import Conjectures.Tfc.Tf055.PackNullEL
import Conjectures.Tfc.Tf055.PackSFinish

-- Conjectures.Tfc.Tf055.ForceModeTest
section UnitConjecturesTfcTf055ForceModeTest
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open Tf051Proof
namespace TF55
variable {N : ℕ} {p t : ℝ} {f h v : Profile N}
open Dot042 (Domain dot mixed perturb testPair)

theorem forceModeTest (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) :
    ∃ A B : ℝ, ∀ {d r : Profile N} {τ j ε : ℝ}, Domain (2/p) d →
      (∀ᵐ x ∂volume, |d x| ≤ 1*f x) → Forced p t τ j f d r →
      (∀ᵐ x ∂volume, |r x| ≤ ε) → AEStronglyMeasurable r volume →
      (∫ x,pot p t f x*d x^2) ≤ (|j*dot f d|+|τ| * A+|ε| * B)+criticalForm d := by
  let W := fun x=>f x^(2/p-1)
  have df : Domain (2/p) f := ⟨hf.lm,hf.l2,hf.near⟩
  obtain ⟨is',iw,_⟩ := forceInt hn hp hu ht hf df
  refine ⟨∫ x, |source p f x*f x|,∫ x, |W x*f x|,?_⟩
  intro d r τ j ε hd hb he hr hm
  have hbd : ∀ᵐ x ∂volume, |d x| ≤ |f x| := by
    filter_upwards [hb] with x hx
    exact hx.trans (by rw [one_mul]; exact le_abs_self _)
  have cs : |∫ x,source p f x*d x| ≤ ∫ x, |source p f x*f x| := by
    rw [←Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le is'.abs
    filter_upwards [hbd] with x hx
    rw [Real.norm_eq_abs,abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have cr : |∫ x,W x*r x*d x| ≤ |ε| * (∫ x, |W x*f x|) := by
    have hM : AEStronglyMeasurable (fun x=> W x*r x*d x) volume :=
      (((hf.l2.aemeasurable.pow_const _).mul hm.aemeasurable).mul hd.l2.aemeasurable).aestronglyMeasurable
    have hb' : ∀ᵐ x ∂volume, ‖W x*r x*d x‖ ≤ |ε| * |W x*f x| := by
      filter_upwards [hbd,hr] with x hx hy
      simp only [Real.norm_eq_abs,abs_mul]
      rw [mul_right_comm, mul_comm _ |r x|]
      exact mul_le_mul (hy.trans (le_abs_self _))
        (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) (by positivity) (by positivity)
    have hi := (iw.abs.const_mul |ε|).mono' hM hb'
    rw [←integral_const_mul,←Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (integral_mono_ae hi.norm
      (iw.abs.const_mul |ε|) hb')
  obtain ⟨h1,h2⟩ := indices hp hu
  have em : mixed d d = criticalForm d := by
    have e : d+d = fun x => 2*d x := by ext; simp [two_mul]
    rw [mixed,e,Dot042.energy_scale (by omega : 1 ≤ N) (zero_lt_one.trans h1) h2 hd]
    ring
  have eq := he d hd
  rw [em] at eq
  simp only [mul_assoc (pot p t f _),←sq] at eq
  have ct := mul_le_mul_of_nonneg_left cs (abs_nonneg τ)
  rw [←abs_mul] at ct
  unfold W at *
  linarith only [eq,(abs_le.mp ct).1,(abs_le.mp cr).1,neg_le_abs (j*dot f d)]

end TF55
end
end UnitConjecturesTfcTf055ForceModeTest

-- Conjectures.Tfc.Tf055.ForceModeAux
section UnitConjecturesTfcTf055ForceModeAux
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open Tf051Proof
namespace TF55
variable {N : ℕ} {p t : ℝ} {f h v : Profile N}
open Dot042 (Domain dot mixed perturb testPair)

private theorem boundZero {a b : ℕ → ℝ} {C : ℝ} (ha : ∀ i, |a i| ≤ C)
    (hb : Tendsto b atTop (𝓝 0)) : Tendsto (fun i=>a i*b i) atTop (𝓝 0) := by
  have he := hb.abs.const_mul C
  rw [abs_zero,mul_zero] at he
  refine squeeze_zero_norm (fun i=>?_) he
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right (ha i) (abs_nonneg _)

theorem forceModeAux {d : ℕ → Profile N} {e : ℕ → ℝ} {δ : ℝ}
    (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t) (hf : Champion p t f)
    (hr : ∀ i, radial (d i)) (hd : ∀ i, Domain (2/p) (d i))
    (hb : ∀ i, ∀ᵐ x ∂volume, |d i x| ≤ 1*f x)
    (he : ∀ i, (∫ x,pot p t f x*d i x^2) ≤ e i + criticalForm (d i))
    (te : Tendsto e atTop (𝓝 0)) (to' : Tendsto (fun i=>dot f (d i)) atTop (𝓝 0))
    (hδ : 0 < δ) (hm : ∀ i, δ ≤ massL2 (d i)) :
    ∃ h : Profile N, Model p t f h ∧ (Tendsto (fun i=>∫ x,f x*Real.log (f x)*d i x)
      atTop (𝓝 0) → (∫ x,f x*Real.log (f x)*h x)=0) := by
  let c := fun i => (Real.sqrt (massL2 (d i)))⁻¹
  let C := (Real.sqrt δ)⁻¹
  let u := fun i x => c i*d i x
  have hm' (i : ℕ) := hδ.trans_le (hm i)
  have hc (i : ℕ) : |c i| ≤ C := by
    unfold c C
    rw [abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt (massL2 (d i)))⁻¹)]
    simpa only [one_div] using one_div_le_one_div_of_le (Real.sqrt_pos.mpr hδ) (Real.sqrt_le_sqrt (hm i))
  have hc2 (i : ℕ) : |c i^2| ≤ C^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hc i) _
  have hunit (i : ℕ) : massL2 (u i)=1 := by
    change massL2 (P2Mass.amplitude (c i) (d i))=1
    rw [P2Mass.massL2_amplitude]
    unfold c
    rw [inv_pow,Real.sq_sqrt (hm' i).le,inv_mul_cancel₀ (hm' i).ne']
  have du (i : ℕ) : Domain (2/p) (u i) := (hd i).scale _
  have seq (i : ℕ) : MemLp (u i) 2 volume ∧ massL2 (u i)=1 ∧ FiniteNearForm (u i) ∧
      Integrable (fun x=>pot p t f x*u i x^2) volume ∧
      (∫ x,pot p t f x*u i x^2) ≤ c i^2*e i+criticalForm (u i) := by
    refine ⟨(du i).l2,hunit i,(du i).near,?_⟩
    have hi := (forcePot hn hp hu ht hf (hd i) (hd i).l2 (hb i)).2
    have eq (x : Space N) : pot p t f x*u i x^2 = c i^2*(pot p t f x*d i x^2) := by
      unfold u
      ring
    simp only [eq,integral_const_mul]
    refine ⟨hi.const_mul _,?_⟩
    unfold u
    rw [Dot042.energy_scale (by omega : 1 ≤ N) (zero_lt_one.trans (indices hp hu).1)
      (indices hp hu).2 (hd i),←mul_add]
    exact mul_le_mul_of_nonneg_left (he i) (sq_nonneg _)
  have pair (w : Profile N) (i : ℕ) :
      c i*(∫ x,w x*d i x) = ∫ x,w x*u i x := by
    rw [←integral_const_mul]
    simp only [u,mul_left_comm (c i)]
  have tor : Tendsto (fun i=>dot f (u i)) atTop (𝓝 0) :=
    (boundZero hc to').congr (pair f)
  obtain ⟨φ,hφ,v,hs,hv⟩ := forceCompact hn hp hu ht hf (boundZero hc2 te) seq tor
  refine ⟨v,⟨hv,S.radialLimit hs ?_,nullDecay hn hp hu ht hf hv (modeKernel hn hp hu ht hf hv)⟩,?_⟩
  · intro i
    obtain ⟨F,hF⟩ := hr (φ i)
    refine ⟨fun r=> c (φ i)*F r,?_⟩
    filter_upwards [hF] with x hx
    simp only [Function.comp_apply,u,hx]
  intro ht'
  let w := fun x=>f x*Real.log (f x)
  have tzero : Tendsto (fun i=>∫ x,w x*u (φ i) x) atTop (𝓝 0) :=
    ((boundZero hc ht').congr (pair w)).comp hφ.tendsto_atTop
  have df : Domain (2/p) f := ⟨hf.lm,hf.l2,hf.near⟩
  have hi := (forceInt hn hp hu ht hf df).2.2
  refine tendsto_nhds_unique ?_ tzero
  refine tendsto_integral_of_dominated_convergence (fun x=>C * |w x*f x|)
    (fun i=>(forceInt hn hp hu ht hf (du (φ i))).2.2.aestronglyMeasurable)
    (hi.abs.const_mul C) ?_ ?_
  · intro i
    filter_upwards [hb (φ i)] with x hx
    simp only [u,Real.norm_eq_abs,abs_mul]
    rw [mul_left_comm]
    rw [one_mul] at hx
    exact mul_le_mul (hc _) (mul_le_mul_of_nonneg_left (hx.trans (le_abs_self _))
      (abs_nonneg _)) (by positivity) ((abs_nonneg _).trans (hc 0))
  filter_upwards [hs.point] with x hx
  exact hx.const_mul (w x)

end TF55
end
end UnitConjecturesTfcTf055ForceModeAux

-- Conjectures.Tfc.Tf055.ForceMode
section UnitConjecturesTfcTf055ForceMode
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open Tf051Proof
namespace TF55
variable {N : ℕ} {p t : ℝ} {f h v : Profile N}
open Dot042 (Domain dot mixed perturb testPair)

theorem forceMode {d r : ℕ → Profile N} {τ j ε : ℕ → ℝ}
    (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t) (hf : Champion p t f)
    (hr : ∀ i, radial (d i)) (hd : ∀ i, Domain (2/p) (d i))
    (hb : ∀ i, ∀ᵐ x ∂volume, |d i x| ≤ 1*f x)
    (he : ∀ i, Forced p t (τ i) (j i) f (d i) (r i))
    (hrb : ∀ i, ∀ᵐ x ∂volume, |r i x| ≤ ε i)
    (hrm : ∀ i, AEStronglyMeasurable (r i) volume)
    (tt : Tendsto τ atTop (𝓝 0)) (tj : Tendsto j atTop (𝓝 0)) (te : Tendsto ε atTop (𝓝 0))
    (to' : Tendsto (fun i=>dot f (d i)) atTop (𝓝 0))
    (tm : ¬ Tendsto (fun i=>massL2 (d i)) atTop (𝓝 0)) :
    ∃ h : Profile N, Model p t f h ∧ (Tendsto (fun i=>∫ x,f x*Real.log (f x)*d i x)
      atTop (𝓝 0) → (∫ x,f x*Real.log (f x)*h x)=0) := by
  obtain ⟨A,B,htest⟩ := forceModeTest hn hp hu ht hf
  let e := fun i=> |j i*dot f (d i)|+|τ i| * A+|ε i| * B
  have he' (i : ℕ) : (∫ x,pot p t f x*d i x^2) ≤ e i + criticalForm (d i) :=
    htest (hd i) (hb i) (he i) (hrb i) (hrm i)
  have te' : Tendsto e atTop (𝓝 0) := by
    simpa only [mul_zero,abs_zero,zero_mul,zero_add] using
      (((tj.mul to').abs.add (tt.abs.mul_const A)).add (te.abs.mul_const B))
  rw [Metric.tendsto_nhds] at tm
  push Not at tm
  obtain ⟨δ,hδ,hbad⟩ := tm
  obtain ⟨φ,hφ,hlo⟩ := extraction_of_frequently_atTop hbad
  have hi (i : ℕ) : δ ≤ massL2 (d (φ i)) := by
    simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (massL2_nonneg _)] using hlo i
  obtain ⟨v,hv,hv'⟩ := forceModeAux (d:=d ∘ φ) hn hp hu ht hf (fun i=>hr (φ i))
    (fun i=>hd (φ i)) (fun i=>hb (φ i)) (fun i=>he' (φ i))
    (te'.comp hφ.tendsto_atTop) (to'.comp hφ.tendsto_atTop) hδ hi
  exact ⟨v,hv,fun ht' => hv' (ht'.comp hφ.tendsto_atTop)⟩

end TF55
end
end UnitConjecturesTfcTf055ForceMode

-- Conjectures.Tfc.Tf055.ForceMoments
section UnitConjecturesTfcTf055ForceMoments
open MeasureTheory TfcTf000 Tf051Proof
open Dot042 (Domain dot mixed testPair)
namespace TF55
variable {N : ℕ} {p t τ j ε C : ℝ} {f d r h : Profile N}

private theorem testResidual (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hh : Domain (2/p) h)
    (hr : ∀ᵐ x ∂volume, |r x| ≤ ε) :
    |∫ x,f x^(2/p-1)*r x*h x| ≤ (∫ x,|f x^(2/p-1)*h x|)*ε := by
  have hi := (forceInt hn hp hu ht hf hh).2.1
  rw [←Real.norm_eq_abs,←integral_mul_const]
  refine norm_integral_le_of_norm_le (hi.abs.mul_const ε) ?_
  filter_upwards [hr] with x hx
  rw [Real.norm_eq_abs,mul_right_comm]
  exact (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left hx (abs_nonneg _))

private theorem sourceMoment (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hh : Domain (2/p) h)
    (he : testPair (2/p) f h = dot f h) :
    (∫ x,source p f x*h x) = ∫ x,f x*Real.log (f x)*h x := by
  let k := (2/p)/(2*(2-2/p))
  obtain ⟨_,h1,h2⟩ := forceInt hn hp hu ht hf hh
  have hi : Integrable (fun x=>f x*h x) volume := hf.l2.integrable_mul hh.l2
  have eq : (fun x=>source p f x*h x) =
      (fun x=>k*(f x^(2/p-1)*h x-f x*h x)+f x*Real.log (f x)*h x) := by
    funext x
    simp only [source,k]
    ring
  have h3 : Integrable (fun x=>f x^(2/p-1)*h x-f x*h x) volume := h1.sub hi
  unfold testPair dot at he
  rw [eq,integral_add (h3.const_mul k) h2,integral_const_mul,integral_sub h1 hi,
    he,sub_self,mul_zero,zero_add]

private theorem mixedComm (f h : Profile N) : mixed f h = mixed h f := by
  rw [mixed,mixed,add_comm f]
  ring

theorem forceF (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hd : Domain (2/p) d) (hb : ∀ᵐ x ∂volume, |d x| ≤ C*f x)
    (he : Forced p t τ j f d r) (hr : ∀ᵐ x ∂volume, |r x| ≤ ε) :
    |t*dot f d+coef N p t*(2/p-2)*testPair (2/p) f d+j+τ*entropy f| ≤ ε := by
  have df : Domain (2/p) f := ⟨hf.lm,hf.l2,hf.near⟩
  have hi := (forcePot hn hp hu ht hf df hd.l2 hb).2
  obtain ⟨_,hv,hpos,_⟩ := stableData hn hp hu ht hf hd.l2 hd.near hi
  have hpair := (potPair hn hp hu ht hf hd hv).2
  have hdot : dot f f = 1 := by simpa only [dot,massL2,lebesgue,←sq,sq_abs] using hf.unit
  have htest : testPair (2/p) f f = 1 := by
    apply Eq.trans _ hf.mass
    apply integral_congr_ae
    filter_upwards [hpos] with x hx
    rw [absPow,abs_of_pos hx,←Real.rpow_add_one hx.ne',sub_add_cancel]
  have hs : (∫ x,source p f x*f x) = entropy f := by
    rw [sourceMoment hn hp hu ht hf df (htest.trans hdot.symm)]
    apply integral_congr_ae
    filter_upwards with x
    unfold ent
    ring
  have hnrm : (∫ x,|f x^(2/p-1)*f x|)=1 := by
    apply Eq.trans _ htest
    apply integral_congr_ae
    filter_upwards [hpos] with x hx
    exact abs_of_pos (by positivity)
  have hh := he f df
  rw [mixedComm,hs,hdot] at hh
  simp only [mul_right_comm (pot p t f _) (d _) (f _)] at hh
  have hres := testResidual hn hp hu ht hf df hr
  rw [hnrm,one_mul] at hres
  rw [show t*dot f d+coef N p t*(2/p-2)*testPair (2/p) f d+j+τ*entropy f =
      -(∫ x,f x^(2/p-1)*r x*f x) by linarith only [hpair,hh],abs_neg]
  exact hres

theorem forceTau (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hh : Model p t f h) :
    ∃ K : ℝ, 0 < K ∧ ∀ {τ j ε C : ℝ} {d r : Profile N},
      Domain (2/p) d → (∀ᵐ x ∂volume, |d x| ≤ C*f x) →
      Forced p t τ j f d r → (∀ᵐ x ∂volume, |r x| ≤ ε) → |τ| ≤ K*ε := by
  have hnz := S.nonzeroMoment hn hp hu ht hf hh
  obtain ⟨hk,hz⟩ := nullEL hn hp hu ht hf hh.1
  have hs := sourceMoment hn hp hu ht hf hh.1.dom (hz.trans hh.1.ortho.symm)
  let M := |∫ x,f x*Real.log (f x)*h x|
  let A := ∫ x,|f x^(2/p-1)*h x|
  have hm : 0 < M := abs_pos.mpr hnz
  have ha : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _
  refine ⟨(A+1)/M,by positivity,?_⟩
  intro τ j ε C d r hd hb he hr
  have hi := (forcePot hn hp hu ht hf hh.1.dom hd.l2 hb).2
  have htest := he h hh.1.dom
  rw [hs,mixedComm,←hk d hd hi,hh.1.ortho] at htest
  simp only [mul_right_comm (pot p t f _) (d _) (h _)] at htest
  have heq : τ*(∫ x,f x*Real.log (f x)*h x) = -(∫ x,f x^(2/p-1)*r x*h x) := by
    linarith only [htest]
  have hres := testResidual hn hp hu ht hf hh.1.dom hr
  rw [←abs_neg,←heq,abs_mul] at hres
  have hε : 0 ≤ ε := by
    obtain ⟨x,hx⟩ := hr.exists
    exact (abs_nonneg _).trans hx
  rw [div_mul_eq_mul_div,le_div_iff₀ hm]
  exact hres.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε)

end TF55
end UnitConjecturesTfcTf055ForceMoments
