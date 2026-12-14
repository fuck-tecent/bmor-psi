import Conjectures.Tfc.Tf055.PackForceEq

-- Conjectures.Tfc.Tf055.DataLimits
section UnitConjecturesTfcTf055DataLimits
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
open Tf051Proof
namespace TF55
variable {N : ℕ} {p t q B M t₀ : ℝ} {f g h R : Profile N}
open Dot042 (Domain dot mixed testPair)
open scoped BoundedContinuousFunction
variable {ι : Type} [TopologicalSpace ι]

variable {E : Readout N ι} {w : ℕ → Bundle ι}

theorem readLim (hE : GoodRead E) {z : ℕ → ι →ᵇ ℝ} {v : ι →ᵇ ℝ}
    (hz : Tendsto z atTop (𝓝 v)) (x : Space N) :
    Tendsto (fun i => E (z i) x) atTop (𝓝 (E v x)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [Metric.tendsto_nhds.mp hz ε he] with i hi
  rw [Real.dist_eq,← Pi.sub_apply,← map_sub]
  exact (hE _ _).trans_lt (by rwa [dist_eq_norm] at hi)

theorem remLim (hE : GoodRead E) {z : ℕ → ι →ᵇ ℝ} (hz : Tendsto z atTop (𝓝 0))
    (_hm : ∀ i,AEStronglyMeasurable (E (z i)) volume)
    (hg : Integrable g volume) :
    Tendsto (fun i => ∫ x,g x*E (z i) x) atTop (𝓝 0) := by
  have h (i) : |∫ x,g x*E (z i) x| ≤ (∫ x,|g x|)*‖z i‖ := by
    rw [←Real.norm_eq_abs,←integral_mul_const]
    apply norm_integral_le_of_norm_le (hg.abs.mul_const _)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hE _ _) (abs_nonneg _)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  exact squeeze_zero (fun i=>abs_nonneg _) h (by simpa using hz.norm.const_mul (∫ x,|g x|))

set_option maxHeartbeats 500000 in
theorem dataLimits (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hE : GoodRead E) (hw : ∀ i,Lin p t f E (w i))
    (hr : Tendsto (fun i=>(w i).2.2) atTop (𝓝 0)) :
    Tendsto (fun i=>dot f (delta f E (w i))) atTop (𝓝 0) ∧
    Tendsto (fun i=>testPair (2/p) f (delta f E (w i))) atTop (𝓝 0) ∧
    (Tendsto (fun i=>(w i).2.1) atTop (𝓝 0) →
      Tendsto (fun i=>∫ x,f x*Real.log (f x)*delta f E (w i) x) atTop (𝓝 0)) := by
  have i2 : Integrable (fun x => f x^2) volume := by
    simp only [sq]
    exact hf.l2.integrable_mul hf.l2
  have im : Integrable (fun x => f x^(2/p)) volume := by
    apply (finite_power_integrable (zero_lt_one.trans (indices hp hu).1) hf.lm).congr
    filter_upwards [hf.nn] with x hx
    change |f x|^(2/p)=_
    rw [abs_of_nonneg hx]
  have r1 := remLim hE hr.fst_nhds (fun i=>(hw i).meas.1) i2
  have r2 := remLim hE hr.snd_nhds.fst_nhds (fun i=>(hw i).meas.2.1) im
  have r3 := remLim hE hr.snd_nhds.snd_nhds.fst_nhds (fun i=>(hw i).meas.2.2.1) i2
  have r4 := remLim hE hr.fst_nhds (fun i=>(hw i).meas.1)
    (show Integrable (fun x=>ent (f x)) volume from hf.proper ht.ne')
  have a : Tendsto (fun i=>dot f (delta f E (w i))) atTop (𝓝 0) := by
    have e := r1.neg.div_const 2
    rw [neg_zero,zero_div] at e
    apply e.congr'
    exact Eventually.of_forall fun i => by dsimp; linarith only [(hw i).e1]
  refine ⟨a,?_,?_⟩
  · have e := r2.neg.div_const (2/p)
    rw [neg_zero,zero_div] at e
    apply e.congr'
    exact Eventually.of_forall fun i => (div_eq_iff (zero_lt_one.trans
      (indices hp hu).1).ne').mpr (by rw [mul_comm,(hw i).e2])
  intro hs
  have e := ((hs.sub a).sub (r4.add r3)).div_const 2
  simp only [sub_zero,add_zero,zero_div] at e
  apply e.congr'
  refine Eventually.of_forall fun i => ?_
  have b := (hw i).e3
  let z := (w i).2.2.1
  let y := (w i).2.2.2.2.1
  have j : Integrable (fun x=>ent (f x)*E z x) volume :=
    (hf.proper ht.ne').mul_bdd ((hw i).meas.1) (Eventually.of_forall fun x =>
      (Real.norm_eq_abs _).trans_le (hE z x))
  have k : Integrable (fun x=>f x^2*E y x) volume :=
    i2.mul_bdd ((hw i).meas.2.2.1) (Eventually.of_forall fun x =>
      (Real.norm_eq_abs _).trans_le (hE y x))
  have eq : (∫ x,f x^2*(E z x*Real.log (f x)+E y x)) =
      (∫ x,ent (f x)*E z x)+(∫ x,f x^2*E y x) := by
    rw [← integral_add j k]
    apply integral_congr_ae
    filter_upwards with x
    unfold ent
    ring
  rw [eq] at b
  dsimp [z,y] at b ⊢
  linarith only [b]
end TF55
end
end UnitConjecturesTfcTf055DataLimits

-- Conjectures.Tfc.Tf055.ForcedSpan
section UnitConjecturesTfcTf055ForcedSpan
open MeasureTheory TfcTf000 Tf051Proof
open Dot042 (Domain dot mixed)
namespace TF55
variable {N : ℕ} {p t : ℝ} {f h : Profile N}
variable {ι : Type} [TopologicalSpace ι] {E : Readout N ι}

private theorem zMixed (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (hh : Domain (2/p) h) :
    mixed 0 h = 0 := by
  obtain ⟨hm,hm'⟩ := indices hp hu
  have hd : Domain (2/p) (0 : Profile N) := by simpa using hh.sub hh
  simpa using Dot042.mixed_diff (by omega : 1 ≤ N) (zero_lt_one.trans hm) hm' hh hh hd hh
    (t:=1) (fun x => by simp)

private theorem pairIntegrals (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hE : GoodRead E) {u : Bundle ι} (hu' : Lin p t f E u)
    (hh : Domain (2/p) h) :
    Integrable (fun x=>pot p t f x*delta f E u x*h x) volume ∧
    Integrable (fun x=>f x^(2/p-1)*E u.2.2.2.2.2 x*h x) volume := by
  have hb : ∀ᵐ x ∂volume, |delta f E u x| ≤ ‖u.1.2.2‖*f x := by
    filter_upwards [hf.nn] with x hx
    rw [delta,abs_mul,abs_of_nonneg hx,mul_comm]
    exact mul_le_mul_of_nonneg_right (hE _ _) hx
  refine ⟨(forcePot hn hp hu ht hf hh hu'.dom.l2 hb).1,?_⟩
  have hi := (forceInt hn hp hu ht hf hh).2.1
  apply (hi.mul_bdd hu'.meas.2.2.2 (c:=‖u.2.2.2.2.2‖)
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hE _ _)).congr
  filter_upwards with x
  exact mul_right_comm _ _ _

theorem forcedAdd (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hE : GoodRead E) {u v : Bundle ι}
    (hu' : Lin p t f E u) (hv' : Lin p t f E v) :
    Forced p t (u+v).1.1 (u+v).1.2.1 f (delta f E (u+v)) (E (u+v).2.2.2.2.2) := by
  intro h hh
  have de : delta f E (u+v) = delta f E u+delta f E v := by
    funext x
    simp [delta,mul_add]
  obtain ⟨hm,hm'⟩ := indices hp hu
  have hmixed := Dot042.mixed_diff (by omega : 1 ≤ N) (zero_lt_one.trans hm) hm'
    (hu'.dom.add hv'.dom) hv'.dom hu'.dom hh (t:=1) (fun x => by simp)
  obtain ⟨iu,ju⟩ := pairIntegrals hn hp hu ht hf hE hu' hh
  obtain ⟨iv,jv⟩ := pairIntegrals hn hp hu ht hf hE hv' hh
  have hmadd : mixed (delta f E u+delta f E v) h = mixed (delta f E u) h+mixed (delta f E v) h :=
    by linarith only [hmixed]
  rw [de,hmadd,hu'.eq h hh,hv'.eq h hh]
  simp only [Prod.fst_add,Prod.snd_add,map_add,Pi.add_apply,mul_add,add_mul,
    integral_add iu iv,integral_add ju jv]
  ring

theorem forcedSmul (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (_ht : 0 < t)
    (_hf : Champion p t f) (_hE : GoodRead E) {u : Bundle ι}
    (hu' : Lin p t f E u) (a : ℝ) :
    Forced p t (a • u).1.1 (a • u).1.2.1 f (delta f E (a • u)) (E (a • u).2.2.2.2.2) := by
  intro h hh
  have de : delta f E (a • u) = fun x=>a*delta f E u x := by
    funext x
    simp [delta,mul_left_comm]
  obtain ⟨hm,hm'⟩ := indices hp hu
  have hd : Domain (2/p) (0 : Profile N) := by simpa using hh.sub hh
  have hmixed := Dot042.mixed_diff (by omega : 1 ≤ N) (zero_lt_one.trans hm) hm'
    (hu'.dom.scale a) hd hu'.dom hh (t:=a) (fun x => by simp)
  rw [zMixed hn hp hu hh,sub_zero,hu'.eq h hh] at hmixed
  rw [de,←hmixed]
  simp only [Prod.smul_fst,Prod.smul_snd,map_smul,Pi.smul_apply,smul_eq_mul,
    mul_left_comm (pot p t f _) a,mul_left_comm (f _ ^ (2/p-1)) a,mul_assoc a,
    integral_const_mul]
  ring

theorem forcedZero (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (_ht : 0 < t)
    (_hf : Champion p t f) (E : Readout N ι) :
    Forced p t (0 : Bundle ι).1.1 (0 : Bundle ι).1.2.1 f
      (delta f E 0) (E (0 : Bundle ι).2.2.2.2.2) := by
  intro h hh
  have de : delta f E 0 = 0 := by funext x; simp [delta]
  rw [de,zMixed hn hp hu hh]
  simp

end TF55
end UnitConjecturesTfcTf055ForcedSpan

-- Conjectures.Tfc.Tf055.LinAdd
section UnitConjecturesTfcTf055LinAdd
open MeasureTheory TfcTf000 AlphaZero CriticalProfile Tf051Proof
open Dot042 (Domain dot testPair)
open scoped BoundedContinuousFunction
namespace TF55
variable {N : ℕ} {p t : ℝ} {f : Profile N}
variable {ι : Type} [TopologicalSpace ι] {E : Readout N ι} {u v : Bundle ι}

private theorem readInt (hE : GoodRead E) {g : Profile N} (hg : Integrable g volume)
    {z : ι →ᵇ ℝ} (hz : AEStronglyMeasurable (E z) volume) :
    Integrable (fun x => g x * E z x) volume := by
  apply (hg.abs.mul_const ‖z‖).mono' (hg.aestronglyMeasurable.mul hz)
  filter_upwards with x
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
  exact mul_le_mul_of_nonneg_left (hE z x) (abs_nonneg _)

private theorem rowInt (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hE : GoodRead E) (h : Lin p t f E u) :
    Integrable (fun x => f x^2 * E u.2.2.1 x) volume ∧
    Integrable (fun x => f x^(2/p) * E u.2.2.2.1 x) volume ∧
    Integrable (fun x => f x^2 * (E u.2.2.1 x*Real.log (f x)+E u.2.2.2.2.1 x)) volume := by
  have i : Integrable (fun x => f x^(2/p)) volume := by
    apply (finite_power_integrable (zero_lt_one.trans (indices hp hu).1) hf.lm).congr
    filter_upwards [hf.nn] with x hx
    change 0 ≤ f x at hx
    change |f x|^(2/p) = _
    rw [abs_of_nonneg hx]
  have j : Integrable (fun x => f x^2) volume := hf.l2.integrable_sq
  refine ⟨readInt hE j h.meas.1, readInt hE i h.meas.2.1,?_⟩
  apply ((readInt hE (hf.proper ht.ne') h.meas.1).add (readInt hE j h.meas.2.2.1)).congr
  filter_upwards with x
  simp only [Pi.add_apply,ent]
  ring

theorem deltaPlus (f : Profile N) (E : Readout N ι) (u v : Bundle ι) :
    delta f E (u+v) = delta f E u + delta f E v := by
  ext x
  change f x * E (u.1.2.2+v.1.2.2) x = _
  rw [map_add,Pi.add_apply,mul_add]
  rfl

theorem deltaTimes (f : Profile N) (E : Readout N ι) (a : ℝ) (u : Bundle ι) :
    delta f E (a • u) = a • delta f E u := by
  ext x
  change f x * E (a • u.1.2.2) x = _
  rw [map_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,delta,mul_left_comm]

theorem linAdd (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hE : GoodRead E) (a : Lin p t f E u) (b : Lin p t f E v)
    (eq : Forced p t (u+v).1.1 (u+v).1.2.1 f (delta f E (u+v)) (E (u+v).2.2.2.2.2)) :
    Lin p t f E (u+v) := by
  obtain ⟨i,j,k⟩ := rowInt hp hu ht hf hE a
  obtain ⟨i',j',k'⟩ := rowInt hp hu ht hf hE b
  have d : dot f (delta f E (u+v)) = dot f (delta f E u) + dot f (delta f E v) := by
    have l : Integrable (fun x => f x * delta f E u x) volume := hf.l2.integrable_mul a.dom.l2
    have r : Integrable (fun x => f x * delta f E v x) volume := hf.l2.integrable_mul b.dom.l2
    simp only [dot,deltaPlus,Pi.add_apply,mul_add,integral_add l r]
  obtain ⟨_,l,m⟩ := forceInt hn hp hu ht hf a.dom
  obtain ⟨_,r,n⟩ := forceInt hn hp hu ht hf b.dom
  refine ⟨?_,?_,eq,?_,?_,?_,?_⟩
  · obtain ⟨F,hF⟩ := a.rad
    obtain ⟨G,hG⟩ := b.rad
    refine ⟨fun r => F r + G r,?_⟩
    filter_upwards [hF,hG] with x hx hy
    rw [deltaPlus,Pi.add_apply,hx,hy]
  · rw [deltaPlus]
    exact a.dom.add b.dom
  · simp only [Prod.fst_add,Prod.snd_add,map_add]
    exact ⟨a.meas.1.add b.meas.1,a.meas.2.1.add b.meas.2.1,a.meas.2.2.1.add b.meas.2.2.1,
      a.meas.2.2.2.add b.meas.2.2.2⟩
  · rw [d]
    simp only [Prod.fst_add,Prod.snd_add,map_add,Pi.add_apply,mul_add,integral_add i i',a.e1,b.e1,
      neg_add]
  · have e : testPair (2/p) f (delta f E (u+v)) = testPair (2/p) f (delta f E u) +
        testPair (2/p) f (delta f E v) := by
      simp only [testPair,deltaPlus,Pi.add_apply,mul_add,integral_add l r]
    rw [e]
    simp only [Prod.fst_add,Prod.snd_add,map_add,Pi.add_apply,mul_add,integral_add j j',a.e2,b.e2,
      neg_add]
  · have e : (∫ x,f x^2*(E (u+v).2.2.1 x*Real.log (f x)+E (u+v).2.2.2.2.1 x)) =
        (∫ x,f x^2*(E u.2.2.1 x*Real.log (f x)+E u.2.2.2.2.1 x))+
        (∫ x,f x^2*(E v.2.2.1 x*Real.log (f x)+E v.2.2.2.2.1 x)) := by
      rw [←integral_add k k']
      apply integral_congr_ae
      filter_upwards with x
      simp only [Prod.fst_add,Prod.snd_add,map_add,Pi.add_apply]
      ring
    rw [d,e,deltaPlus]
    have elm : (∫ x, f x*Real.log (f x)*(delta f E u + delta f E v) x) =
        (∫ x, f x*Real.log (f x)*delta f E u x)+(∫ x, f x*Real.log (f x)*delta f E v x) := by
      simp only [Pi.add_apply,mul_add,integral_add m n]
    rw [elm,Prod.snd_add,Prod.fst_add]
    rw [a.e3,b.e3]
    ring
end TF55
end UnitConjecturesTfcTf055LinAdd

-- Conjectures.Tfc.Tf055.LinTimes
section UnitConjecturesTfcTf055LinTimes
open MeasureTheory TfcTf000 AlphaZero CriticalProfile Tf051Proof
open Dot042 (Domain dot testPair)
namespace TF55
variable {N : ℕ} {p t : ℝ} {f : Profile N}
variable {ι : Type} [TopologicalSpace ι] {E : Readout N ι} {u : Bundle ι}

private theorem scaleInt (g h : Profile N) (a : ℝ) :
    (∫ x,g x*(a • h) x) = a*(∫ x,g x*h x) := by
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [Pi.smul_apply,smul_eq_mul,mul_left_comm]

theorem linTimes (h : Lin p t f E u) (a : ℝ)
    (eq : Forced p t (a • u).1.1 (a • u).1.2.1 f (delta f E (a • u)) (E (a • u).2.2.2.2.2)) :
    Lin p t f E (a • u) := by
  have e1 : E (a • u).2.2.1 = a • E u.2.2.1 := E.map_smul a u.2.2.1
  have e2 : E (a • u).2.2.2.1 = a • E u.2.2.2.1 := E.map_smul a u.2.2.2.1
  have e3 : E (a • u).2.2.2.2.1 = a • E u.2.2.2.2.1 := E.map_smul a u.2.2.2.2.1
  have e4 : E (a • u).2.2.2.2.2 = a • E u.2.2.2.2.2 := E.map_smul a u.2.2.2.2.2
  have e5 : (a • u).2.1 = a*u.2.1 := rfl
  refine ⟨?_,?_,eq,?_,?_,?_,?_⟩
  · obtain ⟨F,hF⟩ := h.rad
    refine ⟨fun r => a * F r,?_⟩
    filter_upwards [hF] with x hx
    rw [deltaTimes,Pi.smul_apply,smul_eq_mul,hx]
  · rw [deltaTimes]
    exact h.dom.scale a
  · rw [e1,e2,e3,e4]
    exact ⟨h.meas.1.const_smul a,h.meas.2.1.const_smul a,h.meas.2.2.1.const_smul a,
      h.meas.2.2.2.const_smul a⟩
  · rw [dot,deltaTimes,e1]
    rw [scaleInt,scaleInt (fun x => f x^2)]
    have he := h.e1
    unfold dot at he
    rw [mul_left_comm,he,mul_neg]
  · rw [testPair,deltaTimes,e2]
    rw [scaleInt (fun x => f x^(2/p-1)),scaleInt (fun x => f x^(2/p))]
    have he := h.e2
    unfold testPair at he
    rw [mul_left_comm,he,mul_neg]
  · have e : (∫ x,f x^2*(E (a • u).2.2.1 x*Real.log (f x)+E (a • u).2.2.2.2.1 x)) =
        a*(∫ x,f x^2*(E u.2.2.1 x*Real.log (f x)+E u.2.2.2.2.1 x)) := by
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      simp only [e1,e3,Pi.smul_apply,smul_eq_mul]
      ring
    rw [e,deltaTimes,dot,scaleInt (fun x => f x*Real.log (f x)),scaleInt,
      e5,h.e3]
    unfold dot
    ring

theorem linZero (hf : Champion p t f) (E : Readout N ι)
    (eq : Forced p t 0 0 f (delta f E 0) (E 0)) : Lin p t f E 0 := by
  have dz : delta f E 0 = 0 := by
    ext x
    change f x * E 0 x = 0
    simp
  refine ⟨?_,?_,eq,?_,?_,?_,?_⟩
  · exact ⟨fun _ => 0,by rw [dz]; exact Filter.Eventually.of_forall fun _ => rfl⟩
  · have df : Domain (2/p) f := ⟨hf.lm,hf.l2,hf.near⟩
    rw [dz]
    simpa only [zero_mul,Pi.zero_def] using df.scale 0
  all_goals simp [Prod.fst_zero,Prod.snd_zero,dot,testPair,dz]
  exact aestronglyMeasurable_const
end TF55
end UnitConjecturesTfcTf055LinTimes
