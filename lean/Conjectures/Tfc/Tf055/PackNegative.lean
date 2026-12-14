import Conjectures.Tfc.Tf055.PackSApprox
import Conjectures.Tfc.Tf055.PackSEigen
import Conjectures.Tfc.Tf055.PackSGap
import Conjectures.Tfc.Tf055.PackSWeight
import Conjectures.Tfc.Tf055.PackKernel

-- Conjectures.Tfc.Tf055.Null
section UnitConjecturesTfcTf055Null
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
open Tf051Proof
namespace TF55
variable {N : ℕ} {p t q B M t₀ : ℝ} {f g h R : Profile N}

open Dot042 (mixed dot Domain testPair)
def radial (h : Profile N) : Prop := ∃ F : ℝ → ℝ, ∀ᵐ x ∂volume, h x = F ‖x‖

structure Mode (p t : ℝ) (f h : Profile N) : Prop where
  dom : Domain (2/p) h
  unit : massL2 h=1
  ortho : dot f h=0
  cost : Integrable (fun x=>pot p t f x*h x^2) volume
  eq : (∫ x,pot p t f x*h x^2) = criticalForm h

def KernelEq (p t : ℝ) (f h : Profile N) : Prop :=
  ∀ v : Profile N, Domain (2/p) v →
    Integrable (fun x => pot p t f x*v x^2) volume →
    (∫ x, pot p t f x*h x*v x) = mixed h v

def Model (p t : ℝ) (f h : Profile N) : Prop :=
  Mode p t f h ∧ radial h ∧ ∃ C : ℝ, 0<C ∧ ∀ᵐ x ∂volume,
    |h x| ≤ C*wt ((N:ℝ)/(2/p-1)) x

end TF55
end
end UnitConjecturesTfcTf055Null

-- Conjectures.Tfc.Tf055.StrictSigns
section UnitConjecturesTfcTf055StrictSigns
open MeasureTheory TfcTf000 AlphaZero CriticalProfile Tf051Proof
namespace TF55

theorem strictSigns {N : ℕ} (hn : 2 ≤ N) {p t : ℝ} (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    {f h : Profile N} (hf : Champion p t f) (hh : Model p t f h) :
    ¬ (∀ᵐ z ∂volume, ∀ᵐ x ∂volume, 0 ≤ h x * h (x-z)) := by
  intro ha
  have hl : AEMeasurable h volume := hh.1.dom.l2.aemeasurable
  let g := hl.mk h
  have hm : Measurable g := hl.measurable_mk
  have he : h =ᵐ[volume] g := hl.ae_eq_mk
  have hs : ∀ᵐ x ∂volume, ∀ᵐ z ∂volume, 0 ≤ g x*g (x-z) := by
    apply (Measure.ae_ae_comm (p := fun z x => 0 ≤ g x*g (x-z))
      (measurableSet_le measurable_const ((hm.comp measurable_snd).mul
        (hm.comp (measurable_snd.sub measurable_fst))))).mp
    filter_upwards [ha] with z hz
    filter_upwards [hz,he,(measurePreserving_sub_right volume z).quasiMeasurePreserving.ae he]
      with x hx hx' hy
    change h (x-z) = g (x-z) at hy
    rwa [←hx',←hy]
  have hzero : h =ᵐ[volume] 0 := by
    filter_upwards [hs,he] with x hx ex
    by_contra hne
    change h x ≠ 0 at hne
    have hy : ∀ᵐ y ∂volume, 0 ≤ h x*h y := by
      filter_upwards [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hx,he]
        with y hy ey
      change 0 ≤ g x*g (x-(x-y)) at hy
      rw [sub_sub_cancel] at hy; rwa [ex,ey]
    have hi : Integrable (fun y => h x * (f y*h y)) volume :=
      (hf.l2.integrable_mul hh.1.dom.l2).const_mul _
    have hn' : 0 ≤ᵐ[volume] (fun y => h x * (f y*h y)) := by
      filter_upwards [hy,hf.nn] with y hy' fy
      change 0 ≤ h x * (f y*h y)
      rw [mul_left_comm]
      exact mul_nonneg fy hy'
    have hz : (∫ y, h x * (f y*h y)) = 0 := by
      rw [integral_const_mul,show (∫ y,f y*h y) = 0 from hh.1.ortho,mul_zero]
    have he' := (integral_eq_zero_iff_of_nonneg_ae hn' hi).mp hz
    have hm0 : massL2 h = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [he',positive hn hp hu ht hf] with y hy' fy
      change h x * (f y*h y) = 0 at hy'
      have hv := (mul_eq_zero.mp ((mul_eq_zero.mp hy').resolve_left hne)).resolve_left fy.ne'
      simp [hv]
    exact zero_ne_one (hm0.symm.trans hh.1.unit)
  have hm0 : massL2 h = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hzero] with x hx
    simp [hx]
  exact zero_ne_one (hm0.symm.trans hh.1.unit)

end TF55
end UnitConjecturesTfcTf055StrictSigns

-- Conjectures.Tfc.Tf055.SPick
section UnitConjecturesTfcTf055SPick
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
open Tf051Proof
namespace TF55.S
open Dot042 (Domain mixed dot)
variable {N : ℕ} {p t δ e ℓ : ℝ} {f g h w n : Profile N}


structure Direction (p t : ℝ) (f g w : Profile N) (δ : ℝ) : Prop where
  dom : Domain (2/p) w
  unit : massL2 w = 1
  rad : radial w
  ortho : dot w g = 0
  cost : Integrable (fun x => pot p t f x*w x^2) volume
  cross : (∫ x,pot p t f x*w x*g x)=mixed w g
  neg : (∫ x,pot p t f x*w x^2)=criticalForm w-2*δ

def addPot (p t : ℝ) (f : Profile N) (ℓ : ℝ) (P : ℝ → ℝ) (x : Space N) :=
  pot p t f x + ℓ * P ‖x‖

set_option maxHeartbeats 500000 in
theorem pick (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hg : Model p t f g) (hw : Direction p t f g w δ)
    (hnm : MemLp n 2 volume) (rn : radial n) (np : dot n w = 1)
    (hd : 0<δ) (ep : 0<e) (de : e<δ/8) (lp : 0<ℓ) (ld : ℓ<δ/8) (lo : ℓ≤1)
    {P : ℝ → ℝ} (pm : Continuous P) (pb : ∀ r, 0≤P r ∧ P r≤1)
    (pg : ℓ*(∫ x,P ‖x‖*g x^2) ≤ e/16)
    (hnn : TF45.NonnegOn n (addPot p t f ℓ P)) :
    ∃ v:Profile N, MemLp v 2 volume ∧ massL2 v=1 ∧ One v ∧ radial v ∧ δ*(dot n v)^2 ≤ 8*e ∧
      FiniteNearForm v ∧ Integrable (fun x=>addPot p t f ℓ P x*v x^2) volume ∧
      (∫ x,addPot p t f ℓ P x*v x^2) ≤ e+criticalForm v := by
  have hN : 1 ≤ N := by omega
  have pc : Continuous (fun r => ℓ*P r) := continuous_const.mul pm
  obtain ⟨V,γ,c,C,hy,hc,_,hv,ha⟩ := approx hn hp hu ht hf pc (fun r =>
    ⟨mul_nonneg lp.le (pb r).1,(mul_le_of_le_one_right lp.le (pb r).2).trans lo⟩)
  obtain ⟨α,_,hα,tα⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have ta : Tendsto α atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨tα,Eventually.of_forall hα⟩
  obtain ⟨hm,hm'⟩ := indices hp hu
  have htr := trial (W:=pot p t f) (P:=fun x=>P ‖x‖) (C:=C) hN hm hm' hw.dom hg.1.dom
    hw.unit hg.1.unit hw.ortho hw.cost hg.1.cost hw.cross hw.neg hg.1.eq
    (V:=V) (fun i=>(hv i).1)
    (fun i r hr => (show -C ≤ c*(1+r)^γ-C by linarith [show 0 ≤ c*(1+r)^γ by positivity]).trans
      ((hv i).2 r hr))
    (ha.mono fun _ hx => hx.1) ta ep de (pm.comp continuous_norm).aemeasurable
    (Eventually.of_forall fun x => pb ‖x‖) lp ld pg
  exact gap (V:=V) ep de hN hy hc hd hw.dom.l2 hg.1.dom.l2 hw.unit hg.1.unit hw.rad hg.2.1
    hw.ortho hnm rn np hnn tα hα (fun i => Eventually.of_forall fun x => (hv i).2 _ (norm_nonneg x))
    (ha.mono fun _ hx => hx.2) (wtEventually hN hy hc hv α hα tα) htr

end TF55.S
end
end UnitConjecturesTfcTf055SPick

-- Conjectures.Tfc.Tf055.StrictAbs
section UnitConjecturesTfcTf055StrictAbs
open MeasureTheory TfcTf000 AlphaZero CriticalProfile Tf051Proof
open Dot042 (Domain corr_abs mass_abs)
namespace TF55
variable {N : ℕ} {p t m : ℝ} {f h : Profile N}

private theorem farIntAbs (hn : 2 ≤ N) (hm : 1 < m) (hu : m < 2) (d : Domain m h) :
    Integrable (fun z => criticalFarKernel N 0 z * correlation h z) volume := by
  apply (farPair_int hn hm hu d d).congr
  filter_upwards with z
  unfold farPair correlation lebesgue
  rw [← integral_add_right_eq_self (fun x => h x*h (x-z)) z]
  simp only [add_sub_cancel_right]

private theorem gainAbs (hn : 2 ≤ N) (hm : 1 < m) (hu : m < 2) (d : Domain m h)
    (hs : ¬(∀ᵐ z ∂volume, ∀ᵐ x ∂volume, 0 ≤ h x*h (x-z))) :
    criticalForm h < criticalForm |h| := by
  let G := fun z : Space N => ‖z‖^(0-(N:ℝ)) * (correlation |h| z - correlation h z)
  let F := fun g : Profile N => fun z => criticalFarKernel N 0 z * correlation g z
  let A := fun g : Profile N => fun z => criticalNearKernel N 0 z * translationError g z
  have hg : G = fun z => (F |h| z - F h z) + (A h z - A |h| z)/2 := by
    funext z
    unfold G F A
    rw [translationError_eq d.l2,translationError_eq d.abs.l2,mass_abs]
    by_cases hz : z ∈ Metric.ball (0 : Space N) 1 <;>
      simp [criticalFarKernel,criticalNearKernel,Set.indicator,hz] <;> ring
  have i : Integrable (F |h|) volume := farIntAbs hn hm hu d.abs
  have j : Integrable (F h) volume := farIntAbs hn hm hu d
  have k : Integrable (A h) volume := d.near
  have l : Integrable (A |h|) volume := d.abs.near
  have ig : Integrable G volume := by rw [hg]; exact (i.sub j).add ((k.sub l).div_const _)
  have ng : ∀ z, 0 ≤ G z := fun z => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (sub_nonneg.mpr ((le_abs_self _).trans (corr_abs h z)))
  have pg : 0 < ∫ z, G z := by
    refine (integral_nonneg ng).lt_of_ne ?_
    intro he
    apply hs
    let : NeZero N := ⟨by omega⟩
    filter_upwards [(integral_eq_zero_iff_of_nonneg ng ig).mp he.symm,
      volume.ae_ne (0 : Space N)] with z hz hz'
    have e := (mul_eq_zero.mp hz).resolve_left
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz') _).ne'
    have ia := correlation_integrable d.abs.l2 z
    have ib := correlation_integrable d.l2 z
    have nz : ∀ x, 0 ≤ |h| x*|h| (x-z)-h x*h (x-z) := by
      intro x
      simp only [Pi.abs_apply, ← abs_mul]
      exact sub_nonneg.mpr (le_abs_self _)
    have ez := (integral_eq_zero_iff_of_nonneg nz (ia.sub ib)).mp
      ((integral_sub ia ib).trans e)
    filter_upwards [ez] with x hx
    simp only [Pi.abs_apply, ← abs_mul, Pi.zero_apply, sub_eq_zero] at hx
    exact abs_eq_self.mp hx
  have ij : Integrable (fun z => F |h| z - F h z) volume := i.sub j
  have kl : Integrable (fun z => A h z - A |h| z) volume := k.sub l
  rw [hg,integral_add ij (kl.div_const _),integral_sub i j,
    integral_div,integral_sub k l] at pg
  have hc := sphereCoefficient_pos (show 1 ≤ N by omega)
  unfold criticalForm
  rw [mass_abs]
  change 0 < farCorrelationIntegral 0 |h| - farCorrelationIntegral 0 h +
    (nearTranslationIntegral 0 h - nearTranslationIntegral 0 |h|)/2 at pg
  field_simp
  linarith

theorem strictAbs (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hh : Model p t f h) :
    criticalForm h < criticalForm |h| :=
  gainAbs hn (indices hp hu).1 (indices hp hu).2 hh.1.dom
    (strictSigns hn hp hu ht hf hh)
end TF55
end UnitConjecturesTfcTf055StrictAbs

-- Conjectures.Tfc.Tf055.Negative
section UnitConjecturesTfcTf055Negative
open MeasureTheory TfcTf000 AlphaZero CriticalProfile Tf051Proof
open Dot042 (dot mixed Domain perturb)
namespace TF55

variable {N : ℕ} {p t m : ℝ} {f h : Profile N}

private theorem pairingPos (hf : MemLp f 2 volume) (hp : ∀ᵐ x ∂volume, 0 < f x)
    (hh : MemLp h 2 volume) (hu : massL2 h = 1) : 0 < dot f |h| := by
  have hi : Integrable (fun x => f x * |h x|) volume := hf.integrable_mul hh.abs
  have hp' : 0 ≤ᵐ[volume] (fun x => f x * |h x|) :=
    hp.mono fun x hx => mul_nonneg hx.le (abs_nonneg _)
  refine (integral_nonneg_of_ae hp').lt_of_ne ?_
  intro hz
  have hz' := (integral_eq_zero_iff_of_nonneg_ae hp' hi).mp hz.symm
  have e : massL2 h = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz',hp] with x hx hx'
    change f x * |h x| = 0 at hx
    rw [show |h x| = 0 from (mul_eq_zero.mp hx).resolve_left hx'.ne', zero_pow (by decide : 2 ≠ 0)]
    rfl
  exact zero_ne_one (e.symm.trans hu)

private theorem dotScalar (f h : Profile N) (c : ℝ) :
    dot (fun x => c*f x) h = c * dot f h := by
  simp only [dot,mul_assoc,integral_const_mul]

private theorem projGap (hn : 1 ≤ N) (hm : 0 < 2/p) (hu : 2/p < 2)
    (hh : Mode p t f h) (hk : KernelEq p t f h) (hs : criticalForm h < criticalForm |h|) (a : ℝ) :
    Integrable (fun x => pot p t f x * (perturb |h| h a x)^2) volume ∧
      (∫ x, pot p t f x * (perturb |h| h a x)^2) < criticalForm (perturb |h| h a) := by
  have ia : Integrable (fun x => pot p t f x * |h| x ^ 2) volume := by
    simpa only [Pi.abs_apply,sq_abs] using hh.cost
  have ih : Integrable (fun x => pot p t f x * h x * |h| x) volume := by
    have hm' : AEMeasurable h volume := hh.dom.l2.aemeasurable
    have ir := hh.cost.mul_bdd (hm'.abs.div hm').aestronglyMeasurable (c:=1)
      (by
        filter_upwards with x
        change ‖|h x| / h x‖ ≤ 1
        by_cases hx : h x = 0
        · simp [hx]
        rw [Real.norm_eq_abs,abs_div,abs_abs,div_self (abs_ne_zero.mpr hx)])
    apply ir.congr
    filter_upwards with x
    simp only [Pi.div_apply, Pi.abs_apply]
    by_cases hx : h x = 0
    · simp [hx]
    field_simp
  have e : (fun x => pot p t f x * (perturb |h| h a x)^2) = fun x =>
      pot p t f x * |h| x ^ 2 + (2*a)*(pot p t f x * h x * |h| x) +
        a^2*(pot p t f x * h x^2) := by
    ext x
    simp only [perturb,Pi.add_apply,P2Mass.amplitude]
    ring
  have is : Integrable (fun x => pot p t f x * |h| x ^ 2 + (2*a)*(pot p t f x * h x * |h| x))
      volume := ia.add (ih.const_mul _)
  have sym : mixed h |h| = mixed |h| h := by
    rw [mixed,mixed,add_comm h]
    ring
  rw [e]
  refine ⟨is.add (hh.cost.const_mul _), ?_⟩
  rw [integral_add is (hh.cost.const_mul _), integral_add ia (ih.const_mul _),
    integral_const_mul, integral_const_mul, hk _ hh.dom.abs ia, sym, hh.eq,
    Dot042.energy_expand hn hm hu hh.dom.abs hh.dom]
  simp only [Pi.abs_apply,sq_abs]
  rw [hh.eq]
  linarith

theorem negative (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hh : Model p t f h) (hk : KernelEq p t f h) :
    ∃ (w : Profile N) (δ : ℝ), 0 < δ ∧ Domain (2/p) w ∧ massL2 w = 1 ∧ radial w ∧
      dot w h = 0 ∧ 0 < dot f w ∧ Integrable (fun x => pot p t f x*w x^2) volume ∧
      (∫ x, pot p t f x*w x^2) = criticalForm w - 2*δ := by
  have hs : criticalForm h < criticalForm |h| := strictAbs hn hp hu ht hf hh
  have hn' : 1 ≤ N := by omega
  have hm := zero_lt_one.trans (indices hp hu).1
  have hu' := (indices hp hu).2
  have hh' := hh.1
  let a := dot |h| h
  let v := perturb |h| h (-a)
  have ev : v = |h| - fun x => a*h x := by
    ext x
    simp [v,perturb,P2Mass.amplitude,sub_eq_add_neg]
  have dv : Domain (2/p) v := hh'.dom.abs.add (hh'.dom.scale (-a))
  have ov : dot v h = 0 := by
    have self : dot h h = 1 := by simpa only [dot,massL2,lebesgue,sq_abs,←sq] using hh'.unit
    rw [ev, Dot042.dot_sub hh'.dom.abs.l2 (hh'.dom.l2.const_mul _) hh'.dom.l2,
      dotScalar,self,mul_one]
    exact sub_self _
  have pv : 0 < dot f v := by
    rw [Dot042.dot_symm,ev,Dot042.dot_sub hh'.dom.abs.l2 (hh'.dom.l2.const_mul _) hf.l2,
      dotScalar,Dot042.dot_symm h,hh'.ortho,mul_zero,sub_zero,Dot042.dot_symm]
    exact pairingPos hf.l2 (positive hn hp hu ht hf) hh'.dom.l2 hh'.unit
  have mv : 0 < massL2 v := by
    have hle := Dot042.square_pair_bound hf.l2 dv.l2
    rw [hf.unit,one_mul] at hle
    exact (sq_pos_of_pos pv).trans_le hle
  obtain ⟨iv,gv⟩ := projGap hn' hm hu' hh' hk hs (-a)
  let c := (Real.sqrt (massL2 v))⁻¹
  have cp : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr mv)
  let w : Profile N := fun x => c * v x
  have ew : (fun x => pot p t f x*w x^2) = fun x => c^2*(pot p t f x*v x^2) := by
    ext x
    unfold w
    ring
  refine ⟨w,c^2*(criticalForm v-(∫ x,pot p t f x*v x^2))/2,
    div_pos (mul_pos (sq_pos_of_pos cp) (sub_pos.mpr gv)) two_pos, dv.scale c,?_,?_,?_,?_,?_,?_⟩
  · change massL2 (P2Mass.amplitude c v) = 1
    rw [P2Mass.massL2_amplitude]
    unfold c
    rw [inv_pow,Real.sq_sqrt mv.le, inv_mul_cancel₀ mv.ne']
  · obtain ⟨F,hF⟩ := hh.2.1
    refine ⟨fun r => c * (|F r| - a*F r), ?_⟩
    filter_upwards [hF] with x hx
    rw [show w x = c * v x by rfl,ev, Pi.sub_apply, Pi.abs_apply,hx]
  · rw [show w = (fun x => c * v x) from rfl,dotScalar,ov,mul_zero]
  · rw [Dot042.dot_symm,show w = (fun x => c * v x) from rfl,dotScalar,Dot042.dot_symm]
    exact mul_pos cp pv
  · rw [ew]
    exact iv.const_mul _
  rw [ew,integral_const_mul,show w = (fun x => c * v x) from rfl,
    Dot042.energy_scale hn' hm hu' dv]
  ring

end TF55
end UnitConjecturesTfcTf055Negative
