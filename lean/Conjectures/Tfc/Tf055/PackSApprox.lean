import Conjectures.Tfc.Tf055.Prior45PlateauMoment
import Conjectures.Tfc.Tf042.Variation
import Conjectures.Tfc.Tf051.Variational
import Conjectures.Tfc.Tf055.PackShellKernel
import Conjectures.Tfc.Tf055.PackTwoSided
import Conjectures.Tfc.Tf055.PackHessian

-- Conjectures.Tfc.Tf055.PositiveCore
section UnitConjecturesTfcTf055PositiveCore
-- Adapted from Tf045.Plateau. Reflection on the patch also preserves
-- the entropy derivative term in the Euler equation.
noncomputable section
namespace TF55
open TF45 Tf051Proof
open MeasureTheory Real TfcTf000 TfcTf000.AlphaZero Filter Set Topology
open TfcTf000.HalfspacePolarization
variable {N : ℕ} {m t : ℝ} {e : TfcTf000.Space N} {f w : Profile N}

open Dot042 hiding Space
open Tf042Selection.Selection033 TfcTf000.CriticalProfile

private lemma pairTest (e:TfcTf000.Space N) (t:ℝ) {F:Profile N}
    (ha : ∀ᵐ y ∂volume, w y≠0 → F y=F (reflection e t y)) :
    (∫x,F x*(w ∘ reflection e t) x) = ∫ x,F x*w x := by
  have hr : MeasurePreserving (reflection e t) volume volume := reflection_measurePreserving e t
  rw [←hr.integral_comp (reflection_measurableEmbedding e t)
    (fun x=>F x * (w ∘ reflection e t) x)]
  apply integral_congr_ae
  filter_upwards [ha] with y hy
  simp only [Function.comp_apply,reflection_involutive e t y]
  by_cases h:w y=0
  · rw [h,mul_zero,mul_zero]
  rw [hy h]

private def Equation (m : ℝ) (f : Profile N) (A B C : ℝ) : Prop :=
  ∀ w : Profile N, Domain m w → (∃ D : ℝ, ∀ᵐ x ∂volume, |w x| ≤ D) →
    mixed f w = A*dot f w + B*testPair m f w + C*(∫ x, f x*Real.log (f x)*w x)

private lemma patchBound (x : Space N) (r : ℝ) : ∃ D : ℝ, ∀ᵐ y ∂volume, |patch x r y| ≤ D := by
  refine ⟨1,Eventually.of_forall fun y => ?_⟩
  simp only [patch, indicator]
  split <;> norm_num

private lemma patchFlat (hn:1≤N) (hm:1 < m) (hu:m<2) {p τ A B C : ℝ} (hf : Champion p τ f)
    (hm0 : 2/p = m) (hel : Equation m f A B C)
    (he:‖e‖=1) (ht:0<t) (c:TfcTf000.Space N) {r:ℝ} (hr:0<r) (hs : Metric.ball c r ⊆ side e t)
    (ha:∀ᵐ x ∂volume, x ∈ Metric.ball c r → f x=f (reflection e t x)) : False := by
  have hm' := zero_lt_one.trans hm
  let R := reflection e t
  let u := patch c r
  have h₁ : Domain m u := patch_dom hn c hr
  have h₂ : Domain m (u ∘ R) := by
    rw [show u ∘ R=patch (R c) r from patchReflect e c t r]
    exact patch_dom hn _ hr
  have hD : Domain m f := by
    rw [←hm0]
    exact ⟨hf.lm,hf.l2,hf.near⟩
  have hh : ∀ᵐ y ∂volume, u y≠0 → f y=f (reflection e t y) := by
    filter_upwards [ha] with y hy h
    apply hy
    by_contra hh
    exact h (indicator_of_notMem hh _)
  have heq : dot f (u ∘ R) = dot f u := pairTest e t hh
  have heq' : testPair m f (u ∘ R) = testPair m f u := by
    apply pairTest (F:=fun y=>f y^(m-1)) (w:=u) e t
    filter_upwards [hh] with y hy h
    rw [hy h]
  have hmix : mixed f (u ∘ R) = mixed f u := by
    have heq'' : (∫ x, f x*Real.log (f x)*(u ∘ R) x) = ∫ x, f x*Real.log (f x)*u x := by
      apply pairTest (F:=fun x=>f x*Real.log (f x)) (w:=u) e t
      filter_upwards [hh] with y hy h
      rw [hy h]
    have hb : ∃ D : ℝ, ∀ᵐ x ∂volume, |(u ∘ R) x| ≤ D := by
      rw [show u ∘ R=patch (R c) r from patchReflect e c t r]
      exact patchBound _ _
    rw [hel _ h₂ hb,hel _ h₁ (patchBound c r),heq,heq',heq'']
  have H : ∀ᶠ a in 𝓝[>] 0, Integrable (patchGap e t f u a) (volume.prod volume) ∧
      (∫ z,patchGap e t f u a z ∂volume.prod volume) =
        2*(mixedSlope a f (u ∘ R)-mixedSlope a f u) := by
    have hp : 1 < 2/m := (one_lt_div hm').mpr hu
    have hw : ∀ᶠ a in 𝓝[>] (0:ℝ), a < alphaZeroWindow N (2/m) :=
      (gt_mem_nhds (alphaZeroWindow_pos hn hp)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,hw] with a ha' ha
    have hpar := zeroParameters_isAdmissible hn hp le_rfl ha' ha.le
    rw [←show 2/(2/m) = m by field_simp] at hD h₁ h₂
    obtain ⟨hi,hi'⟩:=patchIntegrate (e:=e) (t:=t)
      (hD.pair_int h₁ ha' hpar.alpha_lt_N hpar) (hD.pair_int h₂ ha' hpar.alpha_lt_N hpar)
    refine ⟨hi,?_⟩
    rw [hi',mixedSlope,mixedSlope,heq];unfold R;ring
  have hlim := ((mixed_limit hn hm' hu hD h₂).sub (mixed_limit hn hm' hu hD h₁)).const_mul 2
  rw [hmix,sub_self,mul_zero] at hlim
  obtain ⟨F,_,hF⟩ := hf.center
  exact asym ⟨F,hF⟩ hf.unit e he t ht (patchAxis hn he ht hr hs ha hf.center
    (H.mono fun _ h=>h.1) (hlim.congr' (H.mono fun _ h=>h.2.symm)))

theorem noPlateauOf {p τ A B C : ℝ} (hn : 2 ≤ N) (hp : 1 < p) (hu' : p < 2)
    (hf : Champion p τ f)
    (hel : ∀ w : Profile N, Domain (2/p) w → (∃ D : ℝ, ∀ᵐ x ∂volume, |w x| ≤ D) →
      mixed f w = A*dot f w + B*testPair (2/p) f w + C*(∫ x, f x*Real.log (f x)*w x)) :
    ∃ S:Set (Space N), (∀ᵐ x ∂volume,x∈S) ∧ (∀ x∈S,0<f x) ∧
      ∀x∈S,∀ y∈S,‖x‖<‖y‖→f y<f x := by
  have hn : 1 ≤ N := by omega
  have hm : 1 < 2/p := (one_lt_div (zero_lt_one.trans hp)).mpr hu'
  have hu : 2/p < 2 := (div_lt_iff₀ (zero_lt_one.trans hp)).mpr (by linarith)
  obtain ⟨F,hF,hE⟩:=hf.center
  let S:={x | f x=F ‖x‖ ∧ 0≤f x}
  have hS:∀ᵐ x ∂volume,x∈S := hE.and hf.nn
  have hstrict (x) (hx:x∈S) (y) (hy:y∈S) (hl:‖x‖<‖y‖) : f y<f x := by
    by_contra! he
    rw [hx.1,hy.1] at he
    obtain ⟨e,t,c,r,he',ht,hr,hs,hb⟩:=patchGeom hn (norm_nonneg x) hl
    apply patchFlat hn hm hu hf rfl (A:=A) (B:=B) (C:=C) hel he' ht c hr hs
    filter_upwards [hE,(reflection_measurePreserving e t).quasiMeasurePreserving.ae hE] with z hz hz' h
    obtain ⟨a,b,d,k⟩:=hb z h
    rw [hz,hz']
    exact le_antisymm ((hF (norm_nonneg _) (norm_nonneg _) a).trans
      (he.trans (hF (norm_nonneg _) (norm_nonneg _) k)))
      ((hF (norm_nonneg _) (norm_nonneg _) d).trans (he.trans (hF (norm_nonneg _) (norm_nonneg _) b)))
  refine ⟨S,hS,?_,hstrict⟩
  have : NeZero N := ⟨by omega⟩
  intro x hx
  have hO : IsOpen {y:TfcTf000.Space N | ‖x‖<‖y‖} := isOpen_lt continuous_const continuous_norm
  obtain ⟨y,hy⟩:=exists_norm_eq (Space N) (show 0≤‖x‖+1 by positivity)
  have hp := (hO.measure_pos volume ⟨y,show ‖x‖<‖y‖ by linarith⟩).ne'
  by_contra! h
  apply hp
  have ha : ∀ᵐ z:TfcTf000.Space N, ¬‖x‖<‖z‖ := hS.mono fun z hz hh => (h.trans hz.2).not_gt (hstrict x hx z hz hh)
  simpa only [not_not] using ae_iff.mp ha

end TF55
end
end UnitConjecturesTfcTf055PositiveCore

-- Conjectures.Tfc.Tf055.Positive
section UnitConjecturesTfcTf055Positive
open MeasureTheory TfcTf000 Tf051Proof

namespace TF55
variable {N : ℕ} {p t : ℝ} {f : Profile N}

theorem noPlateau (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) :
    ∃ S : Set (Space N), (∀ᵐ x ∂volume, x ∈ S) ∧ (∀ x ∈ S, 0 < f x) ∧
      ∀ x ∈ S, ∀ y ∈ S, ‖x‖ < ‖y‖ → f y < f x :=
  noPlateauOf (A := J t f - (2/p)*liftA N p t / 2) (B := (2/p)*liftA N p t / 2)
    (C := t) hn hp hu hf (fun _ hh hb => euler hn hp hu ht hf hh hb)

theorem positive (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) : ∀ᵐ x ∂volume, 0 < f x := by
  obtain ⟨_,hs,hp',_⟩ := noPlateau hn hp hu ht hf
  exact hs.mono hp'

end TF55
end UnitConjecturesTfcTf055Positive

-- Conjectures.Tfc.Tf055.Potential
section UnitConjecturesTfcTf055Potential
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
open Tf051Proof
namespace TF55
variable {N : ℕ} {p t q B M t₀ : ℝ} {f g h R : Profile N}

def coef (N : ℕ) (p t : ℝ) : ℝ := 2/p*liftA N p t/2
def pot (p t : ℝ) (f : Profile N) (x : Space N) : ℝ :=
  J t f - coef N p t + t + coef N p t*(2/p-1)*f x^(2/p-2) + t*Real.log (f x)

theorem coef_pos (N : ℕ) (hp : 1 < p) (hu : p < 2) (ht : 0 < t) :
    0 < coef N p t := by
  unfold coef liftA
  have h := sub_pos.mpr (indices hp hu).2
  positivity

end TF55
end
end UnitConjecturesTfcTf055Potential

-- Conjectures.Tfc.Tf055.PotGrowth
section UnitConjecturesTfcTf055PotGrowth
open MeasureTheory Real TfcTf000 Tf051Proof

namespace TF55
variable {N : ℕ} {p t : ℝ} {f : Profile N}

private theorem scalarPot {a e : ℝ} (A B : ℝ) (ht : 0 < t) (ha : 0 < a) (he : e < 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ y : ℝ, 0 < y → y ≤ B →
      c*y^e-C ≤ A+a*y^e+t*log y ∧ A+a*y^e+t*log y ≤ C*y^e+C := by
  let d := (a/2)*(-e)/t
  have he' := neg_pos.mpr he
  have hd : 0 < d := by unfold d; positivity
  let Z := t*(1+log d)/(-e)
  let C := a+|A|+|Z|+|t*B|
  refine ⟨a/2,C,half_pos ha,by unfold C; positivity,?_⟩
  intro y hy hb
  have hy' := Real.rpow_pos_of_pos hy e
  have h := log_le_sub_one_of_pos (mul_pos hd hy')
  rw [log_mul hd.ne' hy'.ne',log_rpow hy] at h
  have h1 := mul_le_mul_of_nonneg_left h ht.le
  have eq : t*d = (a/2)*(-e) := by unfold d; field_simp
  rw [mul_sub t _ 1,←mul_assoc t d,eq] at h1
  have h2 : Z ≤ t*log y + (a/2)*y^e :=
    (div_le_iff₀ he').mpr (by linarith only [h1])
  have h3 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hy) ht.le
  have h4 := mul_le_mul_of_nonneg_left hb ht.le
  have h5 : a*y^e ≤ C*y^e := mul_le_mul_of_nonneg_right
    (by unfold C; linarith only [abs_nonneg A,abs_nonneg Z,abs_nonneg (t*B)]) hy'.le
  unfold C at *
  constructor
  · linarith only [h2,neg_abs_le A,neg_abs_le Z,ha,abs_nonneg (t*B)]
  · linarith only [h3,h4,ht,h5,ha,abs_nonneg Z,le_abs_self A,le_abs_self (t*B)]

private theorem selfFamily (ht : 0 < t) (hf : Champion p t f) :
    Family p t |J t f| t f := ⟨by linarith,by linarith,hf,le_rfl⟩

theorem potBounds (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᵐ x ∂volume,
      c*f x^(2/p-2)-C ≤ pot p t f x ∧ pot p t f x ≤ C*f x^(2/p-2)+C := by
  obtain ⟨hm,hm'⟩ := indices hp hu
  obtain ⟨B,_,hB⟩ := sharpUpper hn hp hu ht |J t f|
  obtain ⟨b,hb,hlo⟩ := sharpLower hn hp hu ht |J t f|
  obtain ⟨c,C,hc,hC,h⟩ := scalarPot (J t f-coef N p t+t) B ht
    (mul_pos (coef_pos N hp hu ht) (sub_pos.mpr hm)) (sub_neg.mpr hm')
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [hlo t f (selfFamily ht hf),hB t f (selfFamily ht hf)] with x hx hx'
  exact h _ ((mul_pos hb (wt_pos _ x)).trans_le hx) hx'.1

theorem potGrowth (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᵐ x ∂volume,
      c*(1+‖x‖)^((N:ℝ)/(2/p-1)-(N:ℝ))-C ≤ pot p t f x ∧
      pot p t f x ≤ C*(1+‖x‖)^((N:ℝ)/(2/p-1)-(N:ℝ))+C := by
  obtain ⟨c,C,hc,hC,h⟩ := potBounds hn hp hu ht hf
  obtain ⟨b,B,hb,hB,hw⟩ := twoSided hn hp hu ht |J t f|
  have hne := (sub_pos.mpr (indices hp hu).1).ne'
  let q := (N:ℝ)/(2/p-1)
  let e := 2/p-2
  have he : e ≤ 0 := (sub_neg.mpr (indices hp hu).2).le
  have eq : -q*e = q-(N:ℝ) := by unfold q e; field_simp; ring
  refine ⟨c*B^e,C*b^e+C,by positivity,by positivity,?_⟩
  filter_upwards [h,hw t f (selfFamily ht hf)] with x hx hx'
  have hpos := mul_pos hb (wt_pos q x)
  have h1 := Real.rpow_le_rpow_of_nonpos (hpos.trans_le hx'.1) hx'.2 he
  have h2 := Real.rpow_le_rpow_of_nonpos hpos hx'.1 he
  have heq : wt q x^e = (1+‖x‖)^(q-(N:ℝ)) := by
    unfold wt
    rw [←Real.rpow_mul (by positivity),eq]
  rw [Real.mul_rpow hB.le (wt_pos q x).le,heq] at h1
  rw [Real.mul_rpow hb.le (wt_pos q x).le,heq] at h2
  have h3 := mul_nonneg hC.le (Real.rpow_nonneg
    (show 0 ≤ 1+‖x‖ by positivity) (q-(N:ℝ)))
  have h4 := mul_nonneg hC.le (Real.rpow_nonneg hb.le e)
  change c*B^e*(1+‖x‖)^(q-(N:ℝ))-(C*b^e+C) ≤ _ ∧
    _ ≤ (C*b^e+C)*(1+‖x‖)^(q-(N:ℝ))+(C*b^e+C)
  constructor
  · exact (sub_le_sub (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hc.le)
      (le_add_of_nonneg_left h4)).trans hx.1
  · apply hx.2.trans
    apply add_le_add _ (le_add_of_nonneg_left h4)
    rw [add_mul,mul_assoc]
    exact (mul_le_mul_of_nonneg_left h2 hC.le).trans (le_add_of_nonneg_right h3)

end TF55
end UnitConjecturesTfcTf055PotGrowth

-- Conjectures.Tfc.Tf055.SApprox
section UnitConjecturesTfcTf055SApprox
-- Adapted from Goldbach Proofs Tf045.WeightApprox and Tf045.Weight.
-- The potential need not be monotone. Approximate it by symmetric Lipschitz
-- minorants, preserving the common coercive lower bound separately.
noncomputable section
open MeasureTheory Filter Topology Set TfcTf000 Tf051Proof
namespace TF55

variable {N : ℕ} {p t : ℝ} {f : Profile N}

private def minorant (A : ℝ → ℝ) (j : ℕ) (x : ℝ) := ⨅ y : ℝ, A y + (j:ℝ)*|x-y|

private theorem approxFromBelow {A : ℝ → ℝ} {L : ℝ} (hl : ∀ x, L ≤ A x) :
    (∀ j, Continuous (minorant A j) ∧ ∀ r, minorant A j r ≤ A r) ∧
      ∀ x, ContinuousAt A x → Tendsto (fun j => minorant A j x) atTop (𝓝 (A x)) := by
  have b (j : ℕ) (r : ℝ) : BddBelow (range fun s => A s + (j:ℝ)*|r-s|) := by
    refine ⟨L,?_⟩
    rintro _ ⟨s,rfl⟩
    exact (hl s).trans (le_add_of_nonneg_right (by positivity))
  have le (j : ℕ) (r : ℝ) : minorant A j r ≤ A r := by
    simpa [minorant] using ciInf_le (b j r) r
  constructor
  · intro j
    have d (x y : ℝ) : minorant A j x - (j:ℝ)*|x-y| ≤ minorant A j y := by
      apply le_ciInf
      intro s
      rw [sub_le_iff_le_add]
      exact (ciInf_le (b j x) s).trans (by
        linarith [mul_le_mul_of_nonneg_left (abs_sub_le x y s) (Nat.cast_nonneg j)])
    refine ⟨Metric.continuous_iff.mpr ?_,le j⟩
    intro x ε he
    refine ⟨ε/((j:ℝ)+1),by positivity,?_⟩
    intro y hy
    rw [Real.dist_eq,lt_div_iff₀ (by positivity)] at hy
    rw [Real.dist_eq,abs_lt]
    have dy := d x y
    rw [abs_sub_comm] at dy
    constructor <;> linarith [d y x,abs_nonneg (y-x)]
  intro x hc
  apply tendsto_order.mpr
  refine ⟨?_,fun a ha => .of_forall fun j => (le j x).trans_lt ha⟩
  intro a ha
  obtain ⟨u,hu,hu'⟩ := exists_between ha
  obtain ⟨δ,hd,hb⟩ := Metric.mem_nhds_iff.mp (hc.eventually (lt_mem_nhds hu'))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ((u-L)/δ)] with j hj
  refine hu.trans_le (le_ciInf ?_)
  intro y
  by_cases hy : y ∈ Metric.ball x δ
  · exact (show u ≤ A y from le_of_lt (hb hy)).trans (le_add_of_nonneg_right (by positivity))
  rw [Metric.mem_ball,Real.dist_eq,abs_sub_comm,not_lt] at hy
  linarith [(div_le_iff₀ hd).mp hj,hl y,mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg j)]

theorem approx (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) {P : ℝ → ℝ} (hc : Continuous P) (hb : ∀ r, 0 ≤ P r ∧ P r ≤ 1) :
    ∃ (V : ℕ → ℝ → ℝ) (γ c C : ℝ), 0 < γ ∧ 0 < c ∧ 0 < C ∧
      (∀ i, Continuous (V i) ∧ ∀ r, 0 ≤ r → c*(1+r)^γ-C ≤ V i r) ∧
      (∀ᵐ x ∂volume, (∀ i, V i ‖x‖ ≤ pot p t f x + P ‖x‖ + 1/((i:ℝ)+1)) ∧
        Tendsto (fun i => V i ‖x‖) atTop (𝓝 (pot p t f x + P ‖x‖))) := by
  obtain ⟨c,C,h₁,h₂,hgx⟩ := potGrowth hn hp hu ht hf
  let γ := (N:ℝ)/(2/p-1)-(N:ℝ)
  have hg : 0 < γ := by
    have hN : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hi := indices hp hu
    apply sub_pos.mpr
    rw [lt_div_iff₀ (sub_pos.mpr hi.1)]
    exact mul_lt_of_lt_one_right hN (by linarith [hi.2])
  have hl : ∀ᵐ x ∂volume, c*(1+‖x‖)^γ-C ≤ pot p t f x := hgx.mono (fun _ h => h.1)
  let _ : NeZero N := ⟨by omega⟩
  obtain ⟨F,hF,he⟩ := hf.center
  let G := fun r : ℝ => F (max r 0)
  have hG : Antitone G := fun x y hxy =>
    hF (le_max_right x 0) (le_max_right y 0) (max_le_max hxy le_rfl)
  let D := fun r : ℝ => c*(1+max r 0)^γ-C
  have hd : Continuous D := by
    unfold D
    exact (continuous_const.mul ((continuous_const.add (continuous_id.max continuous_const)).rpow_const
      (fun _ => Or.inr hg.le))).sub continuous_const
  let A := fun r : ℝ => max (D r)
    (J t f - coef N p t + t + coef N p t*(2/p-1)*(G r)^(2/p-2) + t*Real.log (G r))
  have ha : ∀ r, -C ≤ A r := by
    intro r
    apply le_trans _ (le_max_left _ _)
    unfold D
    exact neg_le_sub_iff_le_add.mpr (by simp; positivity)
  obtain ⟨h₃,h₄⟩ := approxFromBelow ha
  let V := fun i r => max (D r) (minorant A i r) + P r
  refine ⟨V,γ,c,C,hg,h₁,h₂,?_,?_⟩
  · intro i
    refine ⟨(hd.max (h₃ i).1).add hc,?_⟩
    intro r hr
    have ed : D r = c*(1+r)^γ-C := by simp [D,hr]
    rw [←ed]
    exact (le_max_left _ _).trans (le_add_of_nonneg_right (hb r).1)
  have hj : ∀ᵐ x : Space N ∂volume, ∀ a ∈ {r | ¬ ContinuousAt G r}, ‖x‖ ≠ a := by
    apply (ae_ball_iff hG.countable_not_continuousAt).mpr
    intro a _
    have e : ∀ᵐ x : Space N ∂volume, x ∉ Metric.sphere 0 a :=
      ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using
        Measure.addHaar_sphere (volume : Measure (Space N)) 0 a)
    simpa only [Metric.mem_sphere,dist_zero_right] using e
  filter_upwards [hj,he,hl,positive hn hp hu ht hf] with x hx ex lx px
  have eg : G ‖x‖ = f x := by simp only [G,max_eq_left (norm_nonneg x),ex]
  have gp : 0 < G ‖x‖ := eg.symm ▸ px
  have cg : ContinuousAt G ‖x‖ := by
    by_contra h
    exact hx _ h rfl
  have ca : ContinuousAt A ‖x‖ :=
    hd.continuousAt.max ((continuousAt_const.add
      (continuousAt_const.mul (cg.rpow_const (Or.inl gp.ne')))).add
      (continuousAt_const.mul (cg.log gp.ne')))
  have low : D ‖x‖ ≤ pot p t f x := by simpa only [D,max_eq_left (norm_nonneg x)] using lx
  have ea : A ‖x‖ = pot p t f x := by
    unfold A
    rw [eg]
    exact max_eq_right low
  constructor
  · intro i
    exact (add_le_add_left (max_le low (((h₃ i).2 _).trans_eq ea)) _).trans
      (le_add_of_nonneg_right (by positivity))
  have hs := (tendsto_const_nhds (x := D ‖x‖)).max (h₄ _ ca)
  rw [ea,max_eq_right low] at hs
  exact hs.add_const _

end TF55
end
end UnitConjecturesTfcTf055SApprox
