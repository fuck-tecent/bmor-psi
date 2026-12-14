import Conjectures.Tfc.Tf055.PackBarrierEnd
import Conjectures.Tfc.Tf055.PackShellKernel
import Conjectures.Tfc.Tf055.PackTwoSided
import Conjectures.Tfc.Tf055.PackKernel

-- Conjectures.Tfc.Tf055.WeakBase
section UnitConjecturesTfcTf055WeakBase
open MeasureTheory TfcTf000 AlphaZero CriticalProfile Filter Topology
open Dot042 (Domain mixed dot)
namespace TF55

variable {N : ℕ} {m q a b : ℝ}

def WeakBound (m q a b ε : ℝ) (h : Profile N) : Prop :=
  ∀ g : Profile N, Domain m g → (∀ᵐ x ∂volume, 0 ≤ g x ∧ g x ≤ wt q x ∧
    (0 < g x → 0 ≤ h x)) →
    a * (∫ x, wt N x / wt q x * h x * g x) ≤ mixed h g +
      b * dot h g + ε * (∫ x, wt N x * g x)

end TF55
end UnitConjecturesTfcTf055WeakBase

-- Conjectures.Tfc.Tf055.CaptureWeak
section UnitConjecturesTfcTf055CaptureWeak
noncomputable section
open MeasureTheory Filter Topology TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Tf051Proof
open Dot042 (Domain mixed dot testPair)
namespace TF55
variable {N : ℕ} {p t r q D a c ε : ℝ} {f h d g : Profile N}

def capL (N : ℕ) (p t : ℝ) := (2/p)*liftA N p t/2
def capResponse (N : ℕ) (p t E x : ℝ) :=
  (E-capL N p t)*x + capL N p t*x^(2/p-1)+t*(x*Real.log x)

theorem capDomain (hf : Champion p t f) : Domain (2/p) f := ⟨hf.lm,hf.l2,hf.near⟩

private theorem capEuler (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0<t)
    (hf : Champion p t f) (hg : Domain (2/p) g)
    (hb : ∀ᵐ x ∂volume, |g x| ≤ 1) :
    Integrable (fun x=>capResponse N p t (J t f) (f x)*g x) volume ∧
    (∫ x, capResponse N p t (J t f) (f x)*g x) = mixed f g := by
  have h1 : Integrable (fun x=>f x*g x) volume := hf.l2.integrable_mul hg.l2
  have h2 := Dot042.test_int (indices hp hu).1 (capDomain hf) hg hf.nn
  have h3 := (entropyDerivative hp hu hf hg hb).2.1
  let A := J t f-capL N p t
  let B := capL N p t
  have eq (x) : capResponse N p t (J t f) (f x)*g x =
      A*(f x*g x)+B*(f x^(2/p-1)*g x)+t*(f x*Real.log (f x)*g x) := by
    unfold capResponse A B; ring
  have h12 : Integrable (fun x=>A*(f x*g x)+B*(f x^(2/p-1)*g x)) volume :=
    (h1.const_mul A).add (h2.const_mul B)
  simp only [eq]
  refine ⟨h12.add (h3.const_mul _),?_⟩
  rw [integral_add h12 (h3.const_mul _),integral_add (h1.const_mul A) (h2.const_mul B),
    integral_const_mul,integral_const_mul,integral_const_mul,euler hn hp hu ht hf hg ⟨1,hb⟩]
  rfl

theorem capWeak (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2)
    (hq : (N:ℝ)<q) (ht : 0<t) (hr : 0<r) (hD : 0<D)
    (hf : Champion p t f) (hh : Champion p r h)
    (hd : Domain (2/p) d) (he : ∀ x, D*d x = f x-h x)
    (hb : ∀ᵐ x ∂volume, |d x| ≤ wt q x)
    (hs : ∀ᵐ x ∂volume, h x ≤ f x →
      a*(wt N x/wt q x)*(f x-h x) ≤ capResponse N p t (J t f) (f x) -
        capResponse N p r (J r h) (h x)+c*(f x-h x)+(D*ε)*wt N x) :
    WeakBound (2/p) q a c ε d := by
  intro g hg gp
  have gb : ∀ᵐ x ∂volume, |g x| ≤ 1 := by
    filter_upwards [gp] with x hx
    rw [abs_of_nonneg hx.1]
    exact hx.2.1.trans (wt_le ((Nat.cast_nonneg _).trans hq.le) _)
  obtain ⟨if',ef⟩ := capEuler hn hp hu ht hf hg gb
  obtain ⟨ih',eh⟩ := capEuler hn hp hu hr hh hg gb
  obtain ⟨_,in',_,iw⟩ := testInt hq hd.l2 hg.l2 hb (gp.mono fun _ e=>⟨e.1,e.2.1⟩)
  have idg : Integrable (fun x=>d x*g x) volume := hd.l2.integrable_mul hg.l2
  have hm := Dot042.mixed_diff (by omega : 1 ≤ N) (zero_lt_one.trans (indices hp hu).1)
    (indices hp hu).2 (capDomain hf) (capDomain hh) hd hg he
  let F := fun x=>capResponse N p t (J t f) (f x)*g x
  let H := fun x=>capResponse N p r (J r h) (h x)*g x
  have hi : Integrable (fun x=>F x-H x) volume := if'.sub ih'
  have hij : Integrable (fun x=>F x-H x+D*c*(d x*g x)) volume := hi.add (idg.const_mul _)
  have goal : (∫ x,D*a*(wt N x/wt q x*d x*g x)) ≤
      ∫ x,F x-H x+D*c*(d x*g x)+D*ε*(wt N x*g x) := by
    apply integral_mono_ae (iw.const_mul _) (hij.add (in'.const_mul _))
    filter_upwards [gp,hs] with x hx hy
    unfold F H
    rcases hx.1.eq_or_lt with hz|hz
    · simp [←hz]
    have le := sub_nonneg.mp ((he x) ▸ mul_nonneg hD.le (hx.2.2 hz) : 0 ≤ f x-h x)
    have step := mul_le_mul_of_nonneg_right (hy le) hz.le
    rw [←he x] at step
    simp only [Pi.add_apply]
    linarith only [step]
  rw [integral_const_mul,integral_add hij (in'.const_mul _),
    integral_add hi (idg.const_mul _),integral_sub if' ih',integral_const_mul,
    integral_const_mul,ef,eh,←hm] at goal
  apply le_of_mul_le_mul_left _ hD
  unfold dot
  linarith only [goal]
end TF55
end
end UnitConjecturesTfcTf055CaptureWeak

-- Conjectures.Tfc.Tf055.FarPoint
section UnitConjecturesTfcTf055FarPoint
open MeasureTheory Filter Topology TfcTf000 AlphaZero
namespace TF55
noncomputable section
variable {N : ℕ}

private lemma relief {q d ε : ℝ} (hd : 0 < d) (hq : d < q) (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ r v : ℝ, 1 ≤ r → |v| ≤ r^(-q) →
      |v| ≤ r^(-d)*(ε+K*v^2) := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_rpow_neg_atTop (sub_pos.mpr hq)).eventually_lt_const he))
  have hr := zero_lt_one.trans_le (hR R le_rfl).1
  let b := R^(-d)
  have hb : 0 < b := by unfold b; positivity
  refine ⟨(b*b*ε)⁻¹,by positivity,?_⟩
  intro r v hr' hv
  have rp := zero_lt_one.trans_le hr'
  have ht : 0 ≤ (b*b*ε)⁻¹*v^2 := by positivity
  rcases le_total R r with h|h
  · have hi := (hR r h).2.le
    apply hv.trans
    rw [show -q = -d + -(q-d) by ring,Real.rpow_add rp]
    exact mul_le_mul_of_nonneg_left (hi.trans (le_add_of_nonneg_right ht)) (by positivity)
  have hbr : b ≤ r^(-d) := Real.rpow_le_rpow_of_nonpos rp h (by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hbr (add_nonneg he.le ht))
  rcases le_total |v| (b*ε) with hv'|hv'
  · exact hv'.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ht) hb.le)
  have hvs := mul_le_mul_of_nonneg_left hv' (abs_nonneg v)
  rw [←sq,sq_abs] at hvs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left he.le) hb.le)
  field_simp
  nlinarith only [hvs]

private lemma major {d : ℝ} (hd : (N:ℝ) < d) (x z : Space N) :
    (1+‖x‖)^(N:ℝ)*criticalFarKernel N 0 z*(1+‖x+z‖)^(-d) ≤
      (3:ℝ)^(N:ℝ)*((1+‖z‖)^(-d)+(1+‖x+z‖)^(-d)) := by
  by_cases h : z ∈ (Metric.ball (0:Space N) 1)ᶜ
  · rw [criticalFarKernel,Set.indicator_of_mem h,zero_sub]
    have hz : 1 ≤ ‖z‖ := by simpa using h
    have zp := zero_lt_one.trans_le hz
    have hx := norm_sub_le (x+z) z
    rw [add_sub_cancel_right] at hx
    rcases le_total ‖x+z‖ ‖z‖ with h|h
    · have h1 := Real.rpow_le_rpow (show 0 ≤ 1+‖x‖ by positivity)
        (show 1+‖x‖ ≤ 3*‖z‖ by linarith) (Nat.cast_nonneg N)
      rw [Real.mul_rpow (by norm_num) zp.le] at h1
      rw [Real.rpow_neg zp.le,←div_eq_mul_inv]
      exact mul_le_mul ((div_le_iff₀ (Real.rpow_pos_of_pos zp _)).mpr h1) (le_add_of_nonneg_left (by positivity))
        (by positivity) (by positivity)
    · have h1 : (1+‖x‖) * (1+‖z‖) ≤ 3 * ‖z‖ * (1+‖x+z‖) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr h)]
      have h2 := Real.rpow_le_rpow (by positivity) h1 (Nat.cast_nonneg N)
      rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)] at h2
      have h3 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1+‖z‖)
        (add_le_add_right h 1) (sub_nonpos.mpr hd.le)
      rw [show -d = (N:ℝ)-d + -(N:ℝ) by ring,Real.rpow_add (by positivity),Real.rpow_add (by positivity)]
      refine le_trans (b:=(3:ℝ)^(N:ℝ)*((1+‖z‖)^((N:ℝ)-d)*(1+‖z‖)^(-(N:ℝ)))) ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
      rw [Real.rpow_neg zp.le,Real.rpow_neg (show 0 ≤ 1+‖x+z‖ by positivity),
        Real.rpow_neg (show 0 ≤ 1+‖z‖ by positivity)]
      field_simp
      convert (mul_le_mul h2 h3 (by positivity) (by positivity)) using 1 <;> ring
  rw [criticalFarKernel,Set.indicator_of_notMem h,mul_zero,zero_mul]
  positivity

theorem farPoint {q d ε : ℝ} (hd : (N:ℝ) < d) (hq : d < q) (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x z : Space N) (v : ℝ), |v| ≤ (1+‖x+z‖)^(-q) →
      (1+‖x‖)^(N:ℝ)*(criticalFarKernel N 0 z*|v|) ≤
        (3:ℝ)^(N:ℝ)*(ε*((1+‖z‖)^(-d)+(1+‖x+z‖)^(-d))+2*K*v^2) := by
  have dp := (Nat.cast_nonneg N).trans_lt hd
  obtain ⟨K,hK,h⟩ := relief dp hq he
  refine ⟨K,hK,fun x z v hv => ?_⟩
  have h0 := Dot042.far_nn N z
  have hm := mul_le_mul_of_nonneg_left (h _ _ (by simp) hv)
    (mul_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1+‖x‖) (N:ℝ)) h0)
  rw [←mul_assoc _ _ (ε+K*v^2)] at hm
  rw [←mul_assoc]
  apply hm.trans
  apply (mul_le_mul_of_nonneg_right (major hd x z) (show 0 ≤ ε+K*v^2 by positivity)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh (y : Space N) : (1+‖y‖)^(-d) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by simp) (neg_nonpos.mpr dp.le)
  linarith only [mul_le_mul_of_nonneg_right (add_le_add (hh z) (hh (x+z)))
    (show 0 ≤ K*v^2 by positivity)]

end
end TF55
end UnitConjecturesTfcTf055FarPoint

-- Conjectures.Tfc.Tf055.FarSmall
section UnitConjecturesTfcTf055FarSmall
open MeasureTheory TfcTf000 AlphaZero Filter Topology
namespace TF55
variable {N : ℕ} {m q ε : ℝ}


private theorem intCalc {f W Y : Profile N} {r : ℝ} (A b K : ℝ)
    (hw : Integrable W volume) (hy : Integrable Y volume) (hi : Integrable f volume)
    (he : (∫ z,Y z) = ∫ z,W z) (he' : (∫ z,f z) = r) :
    Integrable (fun z => A*(b*(W z+Y z)+2*K*f z)) volume ∧
    (∫ z,A*(b*(W z+Y z)+2*K*f z)) = A*(b*((∫ z,W z) + ∫ z,W z)+2*K*r) := by
  have h1 : Integrable (fun z => W z + Y z) volume := hw.add hy
  refine ⟨((h1.const_mul b).add (hi.const_mul (2*K))).const_mul A,?_⟩
  rw [integral_const_mul,integral_add (h1.const_mul b) (hi.const_mul (2*K)),
    integral_const_mul b,integral_const_mul (2*K),integral_add hw hy,he,he']

private theorem farInt {f W : Profile N} (A b K : ℝ)
    (hi : MemLp f 2 volume) (hw : Integrable W volume) (x : Space N) :
    Integrable (fun z => A*(b*(W z+W (x+z))+2*K*(f (x+z)^2))) volume ∧
    (∫ z,A*(b*(W z+W (x+z))+2*K*(f (x+z)^2))) = A*(b*((∫ z,W z) + ∫ z,W z)+2*K*massL2 f) := by
  have hw' := (measurePreserving_add_left volume x).integrable_comp_of_integrable hw
  have he := integral_add_left_eq_self (μ:=volume) W x
  have h2 := (measurePreserving_add_left volume x).integrable_comp_of_integrable hi.integrable_sq
  have he' : (∫ z, f (x+z)^2) = massL2 f := by
    simpa only [massL2,lebesgue,sq_abs] using integral_add_left_eq_self (fun z => f z^2) x
  exact intCalc (f:=fun z => f (x+z)^2) (Y:=fun z=>W (x+z)) A b K hw hw' h2 he he'

private theorem farStep {f W : Profile N} {A b K : ℝ}
    (hi : MemLp f 2 volume) (hw : Integrable W volume)
    (hm : ∀ (x z : Space N) (v : ℝ), |v| ≤ (1+‖x+z‖)^(-q) →
      (1+‖x‖)^(N:ℝ)*(criticalFarKernel N 0 z*|v|) ≤ A*(b*(W z+W (x+z))+2*K*v^2))
    (hb : ∀ᵐ x ∂volume, |f x| ≤ (1+‖x‖)^(-q))
    (hj : A*(b*((∫ z,W z) + ∫ z,W z)+2*K*massL2 f) < ε)
    (x : Space N) : (∫ z,criticalFarKernel N 0 z*|f (x+z)|) ≤ ε*(1+‖x‖)^(-(N:ℝ)) := by
  rw [Real.rpow_neg (by positivity : 0 ≤ 1+‖x‖),← div_eq_mul_inv,le_div_iff₀' (by positivity),
    ← integral_const_mul]
  obtain ⟨h3,hh⟩ := farInt A b K hi hw x
  have hnn : ∀ᵐ z ∂volume, 0 ≤ (1+‖x‖)^(N:ℝ)*(criticalFarKernel N 0 z*|f (x+z)|) :=
    .of_forall fun z => mul_nonneg (by positivity) (mul_nonneg (Dot042.far_nn N z) (abs_nonneg _))
  refine le_trans (integral_mono_of_nonneg (f:=fun z => (1+‖x‖)^(N:ℝ)*(criticalFarKernel N 0 z*|f (x+z)|)) hnn h3 ?_) (hh.le.trans hj.le)
  filter_upwards [(measurePreserving_add_left volume x).quasiMeasurePreserving.ae (hb)] with z hz
  exact hm x z _ hz

theorem farSmall {h : ℕ → Profile N} (_hn : 2 ≤ N) (hq : (N:ℝ) < q)
    (hi : ∀ j, MemLp (h j) 2 volume)
    (hb : ∀ j, ∀ᵐ x ∂volume, |h j x| ≤ (1+‖x‖)^(-q))
    (ht : Tendsto (fun j => massL2 (h j)) atTop (𝓝 0)) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x : Space N, (∫ z,criticalFarKernel N 0 z*|h j (x+z)|) ≤
      ε*(1+‖x‖)^(-(N:ℝ)) := by
  obtain ⟨d,hd,hd'⟩ := exists_between hq
  let W := fun z : Space N => (1+‖z‖)^(-d)
  have hw : Integrable W volume := integrable_one_add_norm
    (by simpa only [Space,finrank_euclideanSpace_fin] using hd)
  let A := (3:ℝ)^(N:ℝ)
  have ha : 0 < A := by unfold A; positivity
  let B := (∫ z,W z) + ∫ z,W z
  let b := ε/(A*(|B|+1))
  have bp : 0 < b := by unfold b; positivity
  have hs : A*(b*B) < ε := by
    have h : B < |B|+1 := (le_abs_self _).trans_lt (lt_add_one _)
    calc
      A*(b*B) < A*(b*(|B|+1)) := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h bp) ha
      _ = ε := by unfold b; field_simp
  obtain ⟨K,hK,hm⟩ := farPoint hd hd' bp
  have te := ((ht.const_mul (2*K)).const_add (b*B)).const_mul A
  rw [mul_zero,add_zero] at te
  filter_upwards [te.eventually_lt_const hs] with j hj
  exact farStep (hi j) hw hm (hb j) hj

theorem farPairSmall {f g : Profile N} (hn : 2 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : Dot042.Domain m f) (hg : Dot042.Domain m g) (ng : NonnegativeAE g)
    (ig : Integrable g volume)
    (ub : ∀ x : Space N, (∫ z,criticalFarKernel N 0 z*|f (x+z)|) ≤ ε*(1+‖x‖)^(-(N:ℝ))) :
    (∫ z,farPair f g z) ≤ ∫ x, ε*(1+‖x‖)^(-(N:ℝ))*g x := by
  let F := fun x z => criticalFarKernel N 0 z*(f (x+z)*g x)
  have hi := farPair_prod_int hn hm hu hf hg
  have ha := farPair_prod_int hn hm hu hf.abs hg
  have iw : Integrable (fun x => (1+‖x‖)^(-(N:ℝ))*g x) volume := by
    refine ig.mono' (Measurable.aestronglyMeasurable (by fun_prop : Measurable
      (fun x : Space N => (1+‖x‖)^(-(N:ℝ)))) |>.mul ig.aestronglyMeasurable) ?_
    filter_upwards [ng] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hx)]
    exact mul_le_of_le_one_left hx (Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by simp))
  have ew : (∫ z,farPair f g z) = ∫ x, ∫ z,F x z := by
    rw [integral_integral_swap (f:=F) hi]
    simp only [F,farPair,integral_const_mul]
  rw [ew]
  simp_rw [mul_assoc ε]
  apply integral_mono_ae hi.integral_prod_left (iw.const_mul _)
  filter_upwards [ng,hi.prod_right_ae,ha.prod_right_ae] with x hx ix ax
  apply (integral_mono ix ax (fun z => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (le_abs_self _) hx) (Dot042.far_nn _ _))).trans
  simpa only [Pi.abs_apply,mul_assoc,← integral_mul_const] using
    (mul_le_mul_of_nonneg_right (ub x) hx)

end TF55
end UnitConjecturesTfcTf055FarSmall

-- Conjectures.Tfc.Tf055.WeakBound
section UnitConjecturesTfcTf055WeakBound
open MeasureTheory TfcTf000 AlphaZero CriticalProfile Filter Topology
open Dot042 (Domain mixed dot)
namespace TF55

variable {N : ℕ} {m q a b : ℝ}

private theorem combineWeak {S K d J F I W ε : ℝ} (hs : 0 < S) (hd : 0 ≤ d)
    (hf : F ≤ ε/4*W)
    (hw : a * I ≤ K * d + S⁻¹*(F-1/2*J) + b*d + ε/(4*S)*W) :
    J + (2*S*a)*I ≤ (2*S*(|K|+b))*d + ε*W := by
  have h := mul_le_mul_of_nonneg_left hw hs.le
  have he : S * (K * d + S⁻¹*(F-1/2*J) + b*d + ε/(4*S)*W) =
      S*K*d + (F-1/2*J) + S*b*d + ε/4*W := by field_simp
  rw [he] at h
  linarith only [h, hf, mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (le_abs_self K) hd) hs.le]

theorem toSub (hn : 2 ≤ N) (hm : 1 < m) (hu : m < 2) (hq : (N:ℝ) < q)
    (ha : 0 < a) (hb : 0 < b) {h : ℕ → Profile N} (hh : ∀ i, Domain m (h i))
    (hd : ∀ i, ∀ᵐ x ∂volume, |h i x| ≤ wt q x)
    (ht : Tendsto (fun i => massL2 (h i)) atTop (𝓝 0))
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, WeakBound m q a b ε (h i)) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in atTop, SubEq m q A B ε (h i) := by
  have hs := sphereCoefficient_pos (show 1 ≤ N by omega)
  refine ⟨2*sphereCoefficient N*a, 2*sphereCoefficient N*(|firstCoefficient N|+b),
    by positivity, by positivity, ?_⟩
  intro ε he
  filter_upwards [hw (ε/(4*sphereCoefficient N)) (by positivity),
    farSmall hn hq (fun j => (hh j).l2) hd ht (show 0 < ε/4 by positivity)] with i hi hu'
  intro g hg htest
  have hp : NonnegativeAE g := htest.mono fun _ hx => hx.1
  have ig := (testInt hq (hh i).l2 hg.l2 (hd i)
    (htest.mono fun _ hx => ⟨hx.1,hx.2.1⟩)).1
  have hf := farPairSmall hn hm hu (hh i) hg hp ig hu'
  simp_rw [mul_assoc (ε/4), integral_const_mul] at hf
  have hx := hi g hg htest
  rw [kernel hn hm hu (hh i) hg] at hx
  apply combineWeak hs _ hf hx
  apply integral_nonneg_of_ae
  filter_upwards [htest] with x hx'
  rcases hx'.1.eq_or_lt with hz | hz
  · rw [← hz, mul_zero]; exact le_rfl
  exact mul_nonneg (hx'.2.2 hz) hz.le

end TF55
end UnitConjecturesTfcTf055WeakBound
