import Mathlib
import Conjectures.Tfc.Tf055.PackSApprox
import Conjectures.Tfc.Tf055.PackTwoSided
import Conjectures.Tfc.Tf055.PackNegative
import Conjectures.Tfc.Tf055.PackNullDecay

-- Conjectures.Tfc.Tf055.ResidualDefs
section UnitConjecturesTfcTf055ResidualDefs
open scoped BoundedContinuousFunction

namespace TF55

abbrev State (ι : Type) [TopologicalSpace ι] := ℝ × ℝ × (ι →ᵇ ℝ)
abbrev Rem (ι : Type) [TopologicalSpace ι] :=
  (ι →ᵇ ℝ) × (ι →ᵇ ℝ) × (ι →ᵇ ℝ) × (ι →ᵇ ℝ)

noncomputable def rem4 (m t L k F G τ j u : ℝ) : ℝ :=
  (j-k*τ)*F*u+(L+k*τ)*((1+u)^(m-1)-1-(m-1)*u)+k*τ*(m-1)*u+τ*G*u+
    F*((t+τ)*((1+u)*Real.log (1+u)-u)+τ*u)

end TF55
end UnitConjecturesTfcTf055ResidualDefs

-- Conjectures.Tfc.Tf055.LinDefs
section UnitConjecturesTfcTf055LinDefs
noncomputable section
open MeasureTheory TfcTf000
open Dot042 (Domain dot mixed)
namespace TF55
variable {N : ℕ}

def source (p : ℝ) (f : Profile N) (x : Space N) :=
  let k := (2/p)/(2*(2-2/p))
  k*(f x^(2/p-1)-f x)+f x*Real.log (f x)

def Forced (p t τ j : ℝ) (f d r : Profile N) : Prop :=
  ∀ v : Profile N, Domain (2/p) v →
    mixed d v = (∫ x,pot p t f x*d x*v x)+j*dot f v +
      τ*(∫ x,source p f x*v x)+(∫ x,f x^(2/p-1)*r x*v x)

end TF55
end
end UnitConjecturesTfcTf055LinDefs

-- Conjectures.Tfc.Tf055.ForceInt
section UnitConjecturesTfcTf055ForceInt
open MeasureTheory TfcTf000 Tf051Proof Real
open Dot042 (Domain test_int)
namespace TF55
variable {N : ℕ} {p t C : ℝ} {f v d : Profile N}

private theorem forceData (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) :
    ∃ B : ℝ, 0 < B ∧ ∀ᵐ x ∂volume, 0 < f x ∧ f x ≤ B := by
  obtain ⟨b,B,hb,hB,he⟩ := twoSided hn hp hu ht |J t f|
  refine ⟨B,hB,?_⟩
  filter_upwards [he t f ⟨by linarith,by linarith,hf,le_rfl⟩] with x hx
  exact ⟨(mul_pos hb (wt_pos _ x)).trans_le hx.1,
    hx.2.trans (mul_le_of_le_one_right hB.le
      (wt_le (div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (indices hp hu).1.le)) x))⟩

theorem forceInt (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hv : Domain (2/p) v) :
    Integrable (fun x => source p f x*v x) volume ∧
    Integrable (fun x => f x^(2/p-1)*v x) volume ∧
    Integrable (fun x => f x*Real.log (f x)*v x) volume := by
  obtain ⟨B,_,he⟩ := forceData hn hp hu ht hf
  obtain ⟨hm,hm'⟩ := indices hp hu
  have df : Domain (2/p) f := ⟨hf.lm,hf.l2,hf.near⟩
  have i : Integrable (fun x => f x*v x) volume := hf.l2.integrable_mul hv.l2
  have j := test_int hm df hv hf.nn
  have k := logProdInt hm hm' df hv (B:=B)
    (he.mono fun x hx => (abs_of_pos hx.1).trans_le hx.2)
  refine ⟨?_,j,k⟩
  apply (((j.sub i).const_mul ((2/p)/(2*(2-2/p)))).add k).congr
  filter_upwards with x
  simp only [Pi.add_apply,Pi.sub_apply,source]
  ring

private theorem potMul (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hv : Domain (2/p) v) :
    Integrable (fun x => pot p t f x*f x*v x) volume := by
  obtain ⟨_,i,j⟩ := forceInt hn hp hu ht hf hv
  obtain ⟨_,_,he⟩ := forceData hn hp hu ht hf
  have k : Integrable (fun x => f x*v x) volume := hf.l2.integrable_mul hv.l2
  apply (((k.const_mul (J t f-coef N p t+t)).add
    (i.const_mul (coef N p t*(2/p-1)))).add (j.const_mul t)).congr
  filter_upwards [he] with x hx
  simp only [Pi.add_apply,pot]
  rw [show f x^(2/p-1) = f x^(2/p-2)*f x by
    rw [← Real.rpow_add_one hx.1.ne',show 2/p-2+1=2/p-1 by ring]]
  ring

theorem forcePot (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hv : Domain (2/p) v) (hd : MemLp d 2 volume)
    (hb : ∀ᵐ x ∂volume, |d x| ≤ C*f x) :
    Integrable (fun x => pot p t f x*d x*v x) volume ∧
    Integrable (fun x => pot p t f x*d x^2) volume := by
  have hM : AEMeasurable (pot p t f) volume := by
    have h : AEMeasurable f volume := hf.l2.aemeasurable
    unfold pot
    exact (aemeasurable_const.add (aemeasurable_const.mul (h.pow_const _))).add
      (aemeasurable_const.mul h.log)
  have df : Domain (2/p) f := ⟨hf.lm,hf.l2,hf.near⟩
  constructor
  · apply ((potMul hn hp hu ht hf hv).abs.const_mul C).mono'
      (((hM.mul hd.aemeasurable).mul hv.l2.aemeasurable).aestronglyMeasurable)
    filter_upwards [hb,hf.nn] with x hx hx'
    simp only [Real.norm_eq_abs,Pi.mul_apply,abs_mul,abs_of_nonneg hx']
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (abs_nonneg (pot p t f x)))
      (abs_nonneg (v x))).trans_eq ?_
    ring
  · apply ((potMul hn hp hu ht hf df).abs.const_mul (C^2)).mono'
      ((hM.mul (hd.aemeasurable.pow_const 2)).aestronglyMeasurable)
    filter_upwards [hb,hf.nn] with x hx hx'
    simp only [Real.norm_eq_abs,Pi.mul_apply,abs_mul,abs_of_nonneg hx',abs_of_nonneg (sq_nonneg (d x))]
    have hs := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at hs
    refine (mul_le_mul_of_nonneg_left hs (abs_nonneg (pot p t f x))).trans_eq ?_
    ring

private theorem sourceBound {s B : ℝ} (k : ℝ) (hs : s < 1) (hb : 0 < B) :
    ∃ A : ℝ, 0 < A ∧ ∀ x : ℝ, 0 < x → x ≤ B →
      |k*(x^s-x)+x*Real.log x| ≤ A*x^s := by
  let D := B^(1-s)
  have hd := sub_pos.mpr hs
  have hD : 0 < D := by unfold D; positivity
  refine ⟨|k| *(1+D)+(1/(1-s)+B*D),by positivity,?_⟩
  intro x hx hx'
  have xp := Real.rpow_pos_of_pos hx s
  have xl : x ≤ D*x^s := by
    have h := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx.le hx' hd.le) xp.le
    rwa [←Real.rpow_add hx,sub_add_cancel,Real.rpow_one] at h
  have e : |x*Real.log x| ≤ (1/(1-s)+B*D)*x^s := by
    have h := Real.log_le_rpow_div (inv_nonneg.mpr hx.le) hd
    rw [Real.log_inv,Real.inv_rpow hx.le,←Real.rpow_neg hx.le,
      show -(1-s) = s-1 by ring,Real.rpow_sub_one hx.ne'] at h
    have hl : -(x*log x) ≤ x^s/(1-s) := by
      apply (le_div_iff₀ hd).mpr
      linarith only [(le_div_iff₀ hx).mp ((le_div_iff₀ hd).mp h)]
    rw [abs_le,add_mul,div_mul_eq_mul_div,one_mul]
    constructor
    · linarith only [hl,mul_pos (mul_pos hb hD) xp]
    · have hu := (Real.log_le_sub_one_of_pos hx).trans (by linarith : x-1 ≤ B)
      linarith only [mul_le_mul_of_nonneg_left hu hx.le,
        mul_le_mul_of_nonneg_left xl hb.le,div_pos xp hd]
  refine (abs_add_le _ _).trans ?_
  rw [add_mul,abs_mul k,mul_assoc |k|]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) e
  rw [add_mul,one_mul]
  apply (abs_sub _ _).trans
  rwa [abs_of_pos hx,abs_of_pos xp,add_le_add_iff_left]

theorem forceBound (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ x ∂volume, |source p f x| ≤ C*f x^(2/p-1) := by
  obtain ⟨B,hB,h⟩ := forceData hn hp hu ht hf
  have hs : 2/p-1 < 1 := by linarith only [(indices hp hu).2]
  obtain ⟨A,ha,he⟩ := sourceBound ((2/p)/(2*(2-2/p))) hs hB
  exact ⟨A,ha,h.mono fun x hx => he _ hx.1 hx.2⟩

end TF55
end UnitConjecturesTfcTf055ForceInt

-- Conjectures.Tfc.Tf055.Data
section UnitConjecturesTfcTf055Data
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
open Tf051Proof
namespace TF55
variable {N : ℕ} {p t q B M t₀ : ℝ} {f g h R : Profile N}
open Dot042 (Domain dot mixed testPair)
open scoped BoundedContinuousFunction
variable {ι : Type} [TopologicalSpace ι]

abbrev Bundle (ι : Type) [TopologicalSpace ι] := State ι × ℝ × Rem ι

abbrev Readout (N : ℕ) (ι : Type) [TopologicalSpace ι] :=
  (ι →ᵇ ℝ) →ₗ[ℝ] Profile N

def delta (f : Profile N) (E : Readout N ι) (w : Bundle ι) : Profile N :=
  fun x => f x * E w.1.2.2 x

structure Lin (p t : ℝ) (f : Profile N) (E : Readout N ι) (w : Bundle ι) : Prop where
  rad : radial (delta f E w)
  dom : Domain (2/p) (delta f E w)
  eq : Forced p t w.1.1 w.1.2.1 f (delta f E w) (E w.2.2.2.2.2)
  meas : AEStronglyMeasurable (E w.2.2.1) volume ∧
    AEStronglyMeasurable (E w.2.2.2.1) volume ∧
    AEStronglyMeasurable (E w.2.2.2.2.1) volume ∧
    AEStronglyMeasurable (E w.2.2.2.2.2) volume
  e1 : 2*dot f (delta f E w) = -(∫ x,f x^2*E w.2.2.1 x)
  e2 : (2/p)*testPair (2/p) f (delta f E w) = -(∫ x,f x^(2/p)*E w.2.2.2.1 x)
  e3 : w.2.1 = 2*(∫ x,f x*Real.log (f x)*delta f E w x)+dot f (delta f E w)+
    (∫ x,f x^2*(E w.2.2.1 x*Real.log (f x)+E w.2.2.2.2.1 x))

def GoodRead (E : Readout N ι) : Prop := ∀ z x, |E z x| ≤ ‖z‖

def Faithful (E : Readout N ι) (U : Submodule ℝ (Bundle ι)) : Prop :=
  ∀ w ∈ U, ∀ C : ℝ, 0 ≤ C → (∀ᵐ x ∂volume, |E w.1.2.2 x| ≤ C) → ‖w.1.2.2‖ ≤ C

end TF55
end
end UnitConjecturesTfcTf055Data

-- Conjectures.Tfc.Tf055.ForceEq
section UnitConjecturesTfcTf055ForceEq
open MeasureTheory TfcTf000 Tf051Proof
open Dot042 (Domain dot mixed testPair)
namespace TF55
variable {N : ℕ} {p t τ j : ℝ} {f g v r : Profile N}

theorem remScalar (m t τ j L k A : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((A+j-(L+k*τ))*b+(L+k*τ)*b^(m-1)+(t+τ)*(b*Real.log b))-
    ((A-L)*a+L*a^(m-1)+t*(a*Real.log a)) =
    (A-L+t+L*(m-1)*a^(m-2)+t*Real.log a)*(b-a)+j*a+
    τ*(k*(a^(m-1)-a)+a*Real.log a)+
    a^(m-1)*rem4 m t L k (a^(2-m)) (a^(2-m)*Real.log a) τ j (b/a-1) := by
  have hz : 1+(b/a-1) = b/a := by ring
  have h1 : a^(m-1)*a^(2-m)=a := by
    rw [←Real.rpow_add ha,show m-1+(2-m)=1 by ring,Real.rpow_one]
  have h2 : a^(m-1)*(b/a)^(m-1)=b^(m-1) := by
    rw [← Real.mul_rpow ha.le (div_pos hb ha).le,mul_div_cancel₀ _ ha.ne']
  have h3 : a^(m-2)*a=a^(m-1) := by
    rw [←Real.rpow_add_one ha.ne',show m-2+1=m-1 by ring]
  have he : a^(m-1)*rem4 m t L k (a^(2-m)) (a^(2-m)*Real.log a) τ j (b/a-1) =
      (j-k*τ)*(b-a)+(L+k*τ)*(b^(m-1)-a^(m-1)-(m-1)*a^(m-2)*(b-a))+
      k*τ*(m-1)*a^(m-2)*(b-a)+τ*Real.log a*(b-a)+
      ((t+τ)*(b*(Real.log b-Real.log a)-(b-a))+τ*(b-a)) := by
    rw [rem4,hz,Real.log_div hb.ne' ha.ne']
    have hu : a*(b/a-1) = b-a := by rw [mul_sub,mul_div_cancel₀ _ ha.ne',mul_one]
    have hv : a^(m-1)*(b/a-1)=a^(m-2)*(b-a) := by
      rw [←h3,mul_assoc,hu]
    have hw : a*(b/a) = b := mul_div_cancel₀ _ ha.ne'
    linear_combination
      ((j-k*τ)*(b/a-1)+τ*Real.log a*(b/a-1)+
        ((t+τ)*(b/a*(Real.log b-Real.log a)-(b/a-1))+τ*(b/a-1)))*h1 +
      (L+k*τ)*h2 + (-(L+k*τ)*(m-1)+k*τ*(m-1))*hv +
      (j-k*τ+τ*Real.log a-(t+τ)+τ)*hu + (t+τ)*(Real.log b-Real.log a)*hw
  rw [he]
  ring

noncomputable def evalue (p t : ℝ) (f : Profile N) (x : Space N) :=
  (J t f - coef N p t)*f x+coef N p t*f x^(2/p-1)+t*(f x*Real.log (f x))

theorem evalueInt (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hv : Domain (2/p) v)
    (i : Integrable (fun x => f x^(2/p-1)*v x) volume)
    (l : Integrable (fun x => f x*Real.log (f x)*v x) volume) :
    Integrable (fun x => evalue p t f x*v x) volume ∧
    (∫ x,evalue p t f x*v x) = mixed f v := by
  have j : Integrable (fun x => f x*v x) volume := hf.l2.integrable_mul hv.l2
  let A := J t f-coef N p t
  have eq : (fun x => evalue p t f x*v x) = fun x =>
      A*(f x*v x)+coef N p t*(f x^(2/p-1)*v x)+t*(f x*Real.log (f x)*v x) := by
    funext x
    unfold evalue A
    ring
  rw [eq]
  have hi := j.const_mul A
  have hj := i.const_mul (coef N p t)
  have hk := l.const_mul t
  refine ⟨(hi.add hj).add hk,?_⟩
  rw [integral_add (f:=fun x=>A*(f x*v x)+coef N p t*(f x^(2/p-1)*v x)) (hi.add hj) hk,integral_add hi hj,integral_const_mul,
    integral_const_mul,integral_const_mul,eulerAll hn hp hu ht hf hv]
  rfl

private theorem remEq (hj : j=J (t+τ) g-J t f) (x : Space N)
    (hf : 0 < f x) (hg : 0 < g x)
    (hr : r x=rem4 (2/p) t (coef N p t) ((2/p)/(2*(2-2/p)))
      (f x^(2-2/p)) (f x^(2-2/p)*Real.log (f x)) τ j (g x/f x-1)) :
    f x^(2/p-1)*r x*v x =
      (evalue p (t+τ) g x*v x-evalue p t f x*v x)-
      (pot p t f x*(g-f) x*v x+j*(f x*v x)+τ*(source p f x*v x)) := by
  have hc : coef N p (t+τ) = coef N p t+((2/p)/(2*(2-2/p)))*τ := by
    unfold coef liftA
    rw [div_mul_eq_div_div]
    ring
  have ha : J (t+τ) g = J t f + j := by linarith
  rw [hr,evalue,evalue,hc,ha,←sub_mul,
    remScalar (2/p) t τ j (coef N p t) ((2/p)/(2*(2-2/p))) (J t f) hf hg]
  simp only [pot,source,Pi.sub_apply]
  ring

theorem forceEq (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t) (hτ : 0 < t+τ)
    (hf : Champion p t f) (hg : Champion p (t+τ) g) (hj : j=J (t+τ) g-J t f)
    (hr : ∀ᵐ x ∂volume, r x=rem4 (2/p) t (coef N p t) ((2/p)/(2*(2-2/p)))
      (f x^(2-2/p)) (f x^(2-2/p)*Real.log (f x)) τ j (g x/f x-1)) :
    Forced p t τ j f (g-f) r := by
  have df : Domain (2/p) f := ⟨hf.lm,hf.l2,hf.near⟩
  have dg : Domain (2/p) g := ⟨hg.lm,hg.l2,hg.near⟩
  obtain ⟨b,_,hb,_,hbl⟩ := twoSided hn hp hu ht |J t f|
  obtain ⟨b₁,B,hb₁,hB,hbu⟩ := twoSided hn hp hu hτ |J (t+τ) g|
  have hf' := hbl t f ⟨by linarith,by linarith,hf,le_rfl⟩
  have hg' := hbu (t+τ) g ⟨by linarith,by linarith,hg,le_rfl⟩
  have hbound : ∀ᵐ x ∂volume, |(g-f) x| ≤ (B/b+1)*f x := by
    filter_upwards [hf',hg',hf.nn,hg.nn] with x hx hy hf0 hg0
    have hi := mul_le_mul_of_nonneg_left hx.1 (div_pos hB hb).le
    rw [←mul_assoc,div_mul_cancel₀ _ hb.ne'] at hi
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hf0,abs_of_nonneg hg0,add_mul,one_mul]
    exact add_le_add_left (hy.2.trans hi) _
  intro v hv
  obtain ⟨isrc,if1,if2⟩ := forceInt hn hp hu ht hf hv
  obtain ⟨_,ig1,ig2⟩ := forceInt hn hp hu hτ hg hv
  obtain ⟨ifv,ef⟩ := evalueInt hn hp hu ht hf hv if1 if2
  obtain ⟨igv,eg⟩ := evalueInt hn hp hu hτ hg hv ig1 ig2
  have ic := (forcePot hn hp hu ht hf hv (dg.sub df).l2 hbound).1
  have ij : Integrable (fun x=>j*(f x*v x)) volume := (hf.l2.integrable_mul hv.l2).const_mul j
  have ics : Integrable (fun x=>pot p t f x*(g-f) x*v x+j*(f x*v x)) volume := ic.add ij
  have iall : Integrable (fun x=>pot p t f x*(g-f) x*v x+j*(f x*v x)+τ*(source p f x*v x)) volume :=
    ics.add (isrc.const_mul τ)
  have iv : Integrable (fun x=>evalue p (t+τ) g x*v x-evalue p t f x*v x) volume := igv.sub ifv
  have ie : (∫ x,f x^(2/p-1)*r x*v x) = (∫ x,
      (evalue p (t+τ) g x*v x-evalue p t f x*v x)-
      (pot p t f x*(g-f) x*v x+j*(f x*v x)+τ*(source p f x*v x))) := by
    apply integral_congr_ae
    filter_upwards [hr,hf',hg'] with x hx h1 h2
    exact remEq hj x ((mul_pos hb (wt_pos _ x)).trans_le h1.1)
      ((mul_pos hb₁ (wt_pos _ x)).trans_le h2.1) hx
  rw [integral_sub iv iall,integral_sub igv ifv,eg,ef,integral_add ics (isrc.const_mul τ),
    integral_add ic ij,integral_const_mul,integral_const_mul] at ie
  obtain ⟨hm,hm'⟩ := indices hp hu
  have e := Dot042.mixed_diff (by omega : 1 ≤ N) (zero_lt_one.trans hm) hm' dg df
    (dg.sub df) hv (t:=1) (fun x=>by rw [one_mul,Pi.sub_apply])
  rw [one_mul] at e
  rw [ie,e,dot]
  ring

end TF55
end UnitConjecturesTfcTf055ForceEq
