import Mathlib
import Conjectures.Tfc.Tf022Part01.BubbleOrigin
import Conjectures.Tfc.Tf022Part01.FixedExplicitSubseq
import Conjectures.Tfc.Tf022Part01.InversionShape
import Conjectures.Tfc.Tf030.Existence
import Conjectures.Tfc.Tf042.SelectionMidpoint

-- Rows
section
open MeasureTheory Metric Set Function Filter Topology Real
open scoped ENNReal ContDiff
noncomputable section
namespace Dot042
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f u : X → ℝ} {a p t z : ℝ} {j k : ℕ}

def band := Icc (-1:ℝ) 1
def small := Icc (-(1/2):ℝ) (1/2)
def box := small ×ˢ band
def cool (g : ℝ → ℝ → ℝ) := ContinuousOn (uncurry g) box

theorem compact_box : IsCompact box := isCompact_Icc.prod isCompact_Icc
theorem band_eval (ht : t ∈ small) (hz : z ∈ band) : 0 < 1+t*z := by
  have ha := mul_le_mul (abs_le.mpr ht) (abs_le.mpr hz) (abs_nonneg _) (by norm_num)
  rw [← abs_mul,mul_one] at ha
  linarith [(abs_le.mp ha).1]

variable {g h : ℝ → ℝ → ℝ}

theorem cool.const_mul (hg : cool g) (a : ℝ) : cool (fun t z => a*g t z) :=
  continuousOn_const.mul hg
theorem cool.sub (hg : cool g) (hh : cool h) : cool (fun t z => g t z-h t z) :=
  ContinuousOn.sub hg hh

theorem cool.integrable (hg : cool g) (hf : Integrable f μ) (hu : Measurable u)
    (hu' : ∀ x, u x ∈ band) (ht : t ∈ small) :
    Integrable (fun x => f x*g t (u x)) μ := by
  obtain ⟨C,hC⟩ := compact_box.exists_bound_of_continuousOn hg
  let j : X → box := fun x => ⟨(t,u x),⟨ht,hu' x⟩⟩
  have hj : Measurable j := (measurable_const (a := t) |>.prodMk hu).subtype_mk
  have hm : Measurable (fun x => g t (u x)) :=
    (continuousOn_iff_continuous_domRestrict.mp hg).measurable.comp hj
  apply (hf.norm.mul_const C).mono' (hf.aestronglyMeasurable.mul hm.aestronglyMeasurable)
  refine Eventually.of_forall fun x => ?_
  change ‖f x*g t (u x)‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC (t,u x) ⟨ht,hu' x⟩) (norm_nonneg _)

theorem cool.deriv (hg : cool g) (hh : cool h)
    (hf : Integrable f μ) (hu : Measurable u) (hu' : ∀ x, u x ∈ band)
    (hd : ∀ t ∈ small, ∀ z ∈ band, HasDerivAt (fun s => g s z) (h t z) t) :
    ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (fun s => ∫ x, f x*g s (u x) ∂μ)
      (∫ x, f x*h t (u x) ∂μ) t := by
  obtain ⟨C,hC⟩ := compact_box.exists_bound_of_continuousOn hh
  have h₀ : small ∈ 𝓝 (0:ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [eventually_eventually_nhds.mpr h₀] with t ht
  have ht' : t ∈ small := mem_of_mem_nhds ht
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun s x => f x*g s (u x)) (F':=fun s x => f x*h s (u x)) ht ?_
    (hg.integrable hf hu hu' ht') (hh.integrable hf hu hu' ht').aestronglyMeasurable ?_
    (hf.norm.mul_const C) ?_).2
  · filter_upwards [ht] with s hs
    exact (hg.integrable hf hu hu' hs).aestronglyMeasurable
  · refine Eventually.of_forall fun x s hs => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC (s,u x) ⟨hs,hu' x⟩) (norm_nonneg _)
  · exact Eventually.of_forall fun x s hs => (hd s hs _ (hu' x)).const_mul (f x)

def row (p : ℝ) (i : ℕ) (t z : ℝ) := z^i * (1+t*z)^(-(p+i))
def logRow (p : ℝ) (i : ℕ) (t z : ℝ) := row p i t z * Real.log (1+t*z)

theorem row_cool (p : ℝ) (i : ℕ) : cool (row p i) := by
  have hc : ContinuousOn (fun x : ℝ × ℝ => 1+x.1*x.2) box := by fun_prop
  exact (continuous_snd.pow i).continuousOn.mul
    (hc.rpow_const (fun _ hx => Or.inl (band_eval hx.1 hx.2).ne'))

theorem logRow_cool (p : ℝ) (i : ℕ) : cool (logRow p i) := by
  have hc : ContinuousOn (fun x : ℝ × ℝ => 1+x.1*x.2) box := by fun_prop
  exact ContinuousOn.mul (row_cool p i) (hc.log (fun _ hx => (band_eval hx.1 hx.2).ne'))

end Dot042
end
end

-- Jet
section
open MeasureTheory Metric Set Function Filter Topology Real
open scoped ENNReal ContDiff
noncomputable section
namespace Dot042
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f u : X → ℝ} {a p t z : ℝ} {j k : ℕ}

variable {F G : ℕ → ℝ → ℝ} {B R S : ℝ → ℝ}

def harm (p : ℝ) : ℕ → ℝ
| 0 => 0
| i+1 => harm p i + (p+i)⁻¹

theorem harm_step (hp : 0 < p) : StrictMono (harm p) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [harm]
  exact lt_add_of_pos_right _ (by positivity)

theorem harm_ne (hp : 0 < p) (hj : j ≠ 1) : -1/p + harm p j ≠ 0 := by
  intro h
  apply hj
  apply (harm_step hp).injective
  rw [show harm p 1 = p⁻¹ by simp [harm]]
  rw [neg_div,one_div] at h
  linarith only [h]

inductive Block (F : ℕ → ℝ → ℝ) (j : ℕ) : (ℝ → ℝ) → Prop where
  | zero : Block F j (fun _ => 0)
  | basic {i : ℕ} (hi : i < j) : Block F j (F i)
  | add {R S : ℝ → ℝ} (h : Block F j R) (g : Block F j S) : Block F j (fun t => R t + S t)
  | mul {B R : ℝ → ℝ} (hb : AnalyticAt ℝ B 0) (h : Block F j R) : Block F j (fun t => B t * R t)
  | near {R S : ℝ → ℝ} (h : Block F j R) (he : R =ᶠ[𝓝 0] S) : Block F j S

theorem Block.eval_zero (h : Block F j R) (hF : ∀ i < j, F i 0 = 0) : R 0 = 0 := by
  induction h with
  | zero => rfl
  | basic hi => exact hF _ hi
  | add _ _ hr hs => exact (congrArg₂ (·+·) hr hs).trans (zero_add _)
  | mul _ _ h' => simp only [h',mul_zero]
  | near _ he h' => exact he.eq_of_nhds.symm.trans h'

theorem Block.lift (h : Block F j R) : Block F (j+1) R := by
  induction h with
  | zero => exact .zero
  | basic hi => exact .basic (Nat.lt_succ_of_lt hi)
  | add _ _ hr hs => exact .add hr hs
  | mul hb _ h' => exact .mul hb h'
  | near _ he h' => exact .near h' he

def Flow (p : ℝ) (F : ℕ → ℝ → ℝ) : Prop :=
  ∀ i : ℕ, ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (F i) (-(p+i)*F (i+1) t) t

def LogFlow (p : ℝ) (F G : ℕ → ℝ → ℝ) : Prop :=
  ∀ i : ℕ, ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (G i) (F (i+1) t - (p+i)*G (i+1) t) t

theorem Block.diff (h : Block F j R) (hF : Flow p F) :
    ∃ S, Block F (j+1) S ∧ ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt R (S t) t := by
  induction h with
  | zero => exact ⟨_,.zero,.of_forall fun t => hasDerivAt_const t (0:ℝ)⟩
  | @basic i hi =>
    exact ⟨fun s => -(p+i) * F (i+1) s, .mul analyticAt_const (.basic (Nat.succ_lt_succ hi)),hF i⟩
  | add _ _ hr hs =>
    obtain ⟨R,hR,hR'⟩ := hr
    obtain ⟨S,hS,hS'⟩ := hs
    exact ⟨_,.add hR hS,(hR'.and hS').mono fun _ h => h.1.add h.2⟩
  | @mul b r hb hr h' =>
    obtain ⟨S,hS,hS'⟩ := h'
    refine ⟨_,.add (.mul hb.deriv hr.lift) (.mul hb hS),?_⟩
    filter_upwards [hb.eventually_analyticAt,hS'] with t ht hu
    exact ht.differentiableAt.hasDerivAt.mul hu
  | near _ he h' =>
    obtain ⟨S,hS,hS'⟩ := h'
    refine ⟨_,hS,?_⟩
    filter_upwards [hS',he.symm.eventually_nhds] with t ht hu
    exact ht.congr_of_eventuallyEq hu

def remainder (p : ℝ) (F G : ℕ → ℝ → ℝ) (B : ℝ → ℝ) (i : ℕ) (t : ℝ) :=
  G i t - (B t + harm p i)*F i t

theorem remainder_block (hp : 0 < p) (hF : Flow p F) (hG : LogFlow p F G)
    (hb : AnalyticAt ℝ B 0) (he : G 0 =ᶠ[𝓝 0] (fun t => B t*F 0 t)) (j : ℕ) :
    Block F j (remainder p F G B j) := by
  induction j with
  | zero =>
    refine Block.zero.near ?_
    filter_upwards [he] with t ht
    simp only [remainder,ht,harm,add_zero,sub_self]
  | succ i ih =>
    obtain ⟨S,hS,hS'⟩ := ih.diff hF
    refine (Block.mul (analyticAt_const (v:=-(p+(i:ℝ))⁻¹))
      (hS.add (Block.mul hb.deriv (Block.basic (Nat.lt_succ_self i))))).near ?_
    filter_upwards [hS',hF i,hG i,hb.eventually_analyticAt] with t ht hf hg ht'
    have hd := hg.sub ((ht'.differentiableAt.hasDerivAt.add_const (harm p i)).mul hf)
    have hval := ht.unique hd
    have hi : 0 < p + (i:ℝ) := by positivity
    rw [hval]
    unfold remainder
    rw [harm]
    field_simp
    ring

theorem moments_vanish (hp : 0 < p) (hF : Flow p F) (hG : LogFlow p F G)
    (hb : AnalyticAt ℝ B 0) (hb' : B 0 = -1/p)
    (he : G 0 =ᶠ[𝓝 0] (fun t => B t*F 0 t)) (hg : ∀ j, G j 0 = 0)
    (hf : F 1 0 = 0) (j : ℕ) : F j 0 = 0 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : j = 1
    · exact hj.symm ▸ hf
    have h := (remainder_block hp hF hG hb he j).eval_zero ih
    rw [remainder,hg,hb',zero_sub,neg_eq_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (harm_ne hp hj)

end Dot042
end
end

-- Flow
section
open MeasureTheory Set Filter Topology Real
noncomputable section
namespace Dot042

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {f u : X → ℝ} {p t z : ℝ}

private theorem affine_deriv (t z : ℝ) :
    HasDerivAt (fun s => 1 + s * z) z t := by
  simpa only [id, one_mul] using ((hasDerivAt_id t).mul_const z).const_add 1

theorem row_deriv (ht : t ∈ small) (hz : z ∈ band) (i : ℕ) :
    HasDerivAt (fun s => row p i s z) (-(p + i) * row p (i+1) t z) t := by
  have hp := band_eval ht hz
  have h := ((affine_deriv t z).rpow_const (p := -(p+i)) (Or.inl hp.ne')).const_mul (z^i)
  convert h using 1
  · rfl
  unfold row
  rw [Nat.cast_succ, pow_succ, show -(p+(↑i+1)) = -(p+↑i)-1 by ring]
  ring

theorem logRow_deriv (ht : t ∈ small) (hz : z ∈ band) (i : ℕ) :
    HasDerivAt (fun s => logRow p i s z)
      (row p (i+1) t z - (p+i) * logRow p (i+1) t z) t := by
  have hp := band_eval ht hz
  have h := (row_deriv (p := p) ht hz i).mul ((affine_deriv t z).log hp.ne')
  convert h using 1
  · rfl
  have hshift : (1+t*z)^(-(p+(i:ℝ))) / (1+t*z) = (1+t*z)^(-(p+(i:ℝ))-1) := by
    rw [Real.rpow_sub hp, Real.rpow_one]
  have hrow : row p i t z * (z / (1+t*z)) = row p (i+1) t z := by
    unfold row
    rw [pow_succ, Nat.cast_succ, show -(p+(↑i+1)) = -(p+↑i)-1 by ring, ← hshift]
    ring
  rw [hrow]
  unfold logRow
  ring

def rowIntegral (μ : Measure X) (p : ℝ) (f u : X → ℝ) (i : ℕ) (t : ℝ) :=
  ∫ x, f x * row p i t (u x) ∂μ

def logRowIntegral (μ : Measure X) (p : ℝ) (f u : X → ℝ) (i : ℕ) (t : ℝ) :=
  ∫ x, f x * logRow p i t (u x) ∂μ

theorem integral_flow (hf : Integrable f μ) (hu : Measurable u) (hb : ∀ x, u x ∈ band) :
    Flow p (rowIntegral μ p f u) := by
  intro i
  have hd := (row_cool p i).deriv ((row_cool p (i+1)).const_mul (-(p+i)))
    hf hu hb (fun _ ht _ hz => row_deriv ht hz i)
  filter_upwards [hd] with t ht
  convert ht using 1
  · rfl
  unfold rowIntegral
  simp_rw [mul_left_comm (f _)]
  rw [integral_const_mul]

theorem integral_logFlow (hf : Integrable f μ) (hu : Measurable u) (hb : ∀ x, u x ∈ band) :
    LogFlow p (rowIntegral μ p f u) (logRowIntegral μ p f u) := by
  intro i
  have hd := (logRow_cool p i).deriv
    ((row_cool p (i+1)).sub ((logRow_cool p (i+1)).const_mul (p+i)))
    hf hu hb (fun _ ht _ hz => logRow_deriv ht hz i)
  have small_nhds : small ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num [small]) (by norm_num [small])
  filter_upwards [hd, small_nhds] with t ht hs
  have hr := (row_cool p (i+1)).integrable hf hu hb hs
  have hl := ((logRow_cool p (i+1)).integrable hf hu hb hs).const_mul (p+i)
  convert ht using 1
  · rfl
  simp only [rowIntegral, logRowIntegral, mul_sub, mul_left_comm (f _), integral_sub hr hl,
    integral_const_mul]

theorem integral_moments_vanish (hp : 0 < p) (hf : Integrable f μ)
    (hu : Measurable u) (hb : ∀ x, u x ∈ band) {B : ℝ → ℝ}
    (hB : AnalyticAt ℝ B 0) (hB0 : B 0 = -1/p)
    (hrelation : logRowIntegral μ p f u 0 =ᶠ[𝓝 0]
      (fun t => B t * rowIntegral μ p f u 0 t))
    (hmoment : (∫ x, f x * u x ∂μ) = 0) (j : ℕ) :
    (∫ x, f x * (u x)^j ∂μ) = 0 := by
  have hg (i : ℕ) : logRowIntegral μ p f u i 0 = 0 := by
    simp [logRowIntegral, logRow]
  have he : rowIntegral μ p f u 1 0 = 0 := by simpa [rowIntegral, row] using hmoment
  have h := moments_vanish hp (integral_flow hf hu hb) (integral_logFlow hf hu hb)
    hB hB0 hrelation hg he j
  simpa [rowIntegral, row] using h

end Dot042
end
end

-- Moments
section
open MeasureTheory Set Filter Topology Real
noncomputable section

namespace Dot042

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f u : X → ℝ}

def coordinate (u : X → ℝ) (hb : ∀ x, u x ∈ band) (x : X) : band := ⟨u x, hb x⟩

local instance : CompactSpace band := isCompact_iff_compactSpace.mp isCompact_Icc

private theorem weighted_integrable (hf : Integrable f μ) (hu : Measurable u)
    (hb : ∀ x, u x ∈ band) (φ : C(band, ℝ)) :
    Integrable (fun x => f x * φ (coordinate u hb x)) μ := by
  have hc : Measurable (coordinate u hb) := hu.subtype_mk
  have hφ := (φ.continuous.measurable.comp hc).aestronglyMeasurable (μ := μ)
  refine (hf.norm.mul_const ‖φ‖).mono' (hf.aestronglyMeasurable.mul hφ) ?_
  exact Eventually.of_forall fun x => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm _) (norm_nonneg _)

private theorem integral_polynomial_eq_zero (hf : Integrable f μ) (hu : Measurable u)
    (hb : ∀ x, u x ∈ band) (hm : ∀ j : ℕ, (∫ x, f x * (u x)^j ∂μ) = 0)
    (P : Polynomial ℝ) : (∫ x, f x * P.eval (u x) ∂μ) = 0 := by
  have hint (Q : Polynomial ℝ) : Integrable (fun x => f x * Q.eval (u x)) μ :=
    weighted_integrable hf hu hb (Q.toContinuousMapOn band)
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [Polynomial.eval_add, mul_add, integral_add (hint P) (hint Q), hP, hQ, add_zero]
  | monomial j a =>
    simp only [Polynomial.eval_monomial, mul_left_comm (f _), integral_const_mul, hm, mul_zero]

theorem integral_continuous_eq_zero (hf : Integrable f μ) (hu : Measurable u)
    (hb : ∀ x, u x ∈ band) (hm : ∀ j : ℕ, (∫ x, f x * (u x)^j ∂μ) = 0)
    (φ : C(band, ℝ)) : (∫ x, f x * φ (coordinate u hb x) ∂μ) = 0 := by
  let I := ∫ x, f x * φ (coordinate u hb x) ∂μ
  have hnn : 0 ≤ ∫ x, ‖f x‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
  suffices h : ‖I‖ = 0 from norm_eq_zero.mp h
  by_contra! h
  let A := ∫ x, ‖f x‖ ∂μ
  let ε := ‖I‖ / (1+A)
  have hA : 0 < 1+A := add_pos_of_pos_of_nonneg one_pos hnn
  have he : 0 < ε := div_pos (lt_of_le_of_ne (norm_nonneg I) (Ne.symm h)) hA
  obtain ⟨P,hP⟩ := exists_polynomial_near_continuousMap (-1) 1 φ ε he
  let ψ : C(band, ℝ) := P.toContinuousMapOn band
  have hnorm : ‖φ-ψ‖ < ε := by rwa [norm_sub_rev]
  have hzero : (∫ x, f x * ψ (coordinate u hb x) ∂μ) = 0 :=
    integral_polynomial_eq_zero hf hu hb hm P
  have hdiff : (∫ x, f x * (φ-ψ) (coordinate u hb x) ∂μ) = I := by
    change (∫ x, f x * (φ (coordinate u hb x) - ψ (coordinate u hb x)) ∂μ) = I
    simp only [mul_sub, integral_sub (weighted_integrable hf hu hb φ)
      (weighted_integrable hf hu hb ψ), hzero, sub_zero, I]
  have hbound := norm_integral_le_of_norm_le (hf.norm.mul_const ε)
    (f := fun x => f x * (φ-ψ) (coordinate u hb x))
    (Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (((φ-ψ).norm_coe_le_norm _).trans hnorm.le) (norm_nonneg _))
  rw [hdiff, integral_mul_const] at hbound
  have : ‖I‖ ≤ A * ε := hbound
  have hel : ε * (1+A) = ‖I‖ := div_mul_cancel₀ _ hA.ne'
  nlinarith only [this,hel,he]

theorem factor_eq_zero_ae (hf : Integrable f μ) (hu : Measurable u)
    (hb : ∀ x, u x ∈ band) (hm : ∀ j : ℕ, (∫ x, f x * (u x)^j ∂μ) = 0)
    (φ : C(band, ℝ)) (hfactor : f =ᵐ[μ] fun x => φ (coordinate u hb x)) :
    f =ᵐ[μ] 0 := by
  have hint := weighted_integrable hf hu hb φ
  have hnn : 0 ≤ᵐ[μ] (fun x => f x * φ (coordinate u hb x)) := by
    filter_upwards [hfactor] with x hx
    rw [← hx]
    exact mul_self_nonneg _
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp
    (integral_continuous_eq_zero hf hu hb hm φ)
  filter_upwards [hfactor,hzero] with x hx hz
  exact (mul_eq_zero.mp hz).elim id (fun h => hx.trans h)

end Dot042
end
end

-- Pushforward
section
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section

namespace Dot042

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f u : X → ℝ}

theorem pushforward_parts_eq (hf : Integrable f μ) (hu : Measurable u)
    (hb : ∀ x, u x ∈ band) (hm : ∀ j : ℕ, (∫ x, f x * (u x)^j ∂μ) = 0) :
    (μ.withDensity (fun x => ENNReal.ofReal (f x))).map (coordinate u hb) =
      (μ.withDensity (fun x => ENNReal.ofReal (-f x))).map (coordinate u hb) := by
  let z := coordinate u hb
  let μp := μ.withDensity (fun x => ENNReal.ofReal (f x))
  let μn := μ.withDensity (fun x => ENNReal.ofReal (-f x))
  have hz : Measurable z := hu.subtype_mk
  let : IsFiniteMeasure μp := ⟨by
    rw [show μp = μ.withDensity (fun x => ENNReal.ofReal (f x)) from rfl, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    exact hf.lintegral_lt_top⟩
  let : IsFiniteMeasure μn := ⟨by
    rw [show μn = μ.withDensity (fun x => ENNReal.ofReal (-f x)) from rfl, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    exact hf.neg.lintegral_lt_top⟩
  let := μp.isFiniteMeasure_map z
  let := μn.isFiniteMeasure_map z
  change μp.map z = μn.map z
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro φ
  rw [integral_map hz.aemeasurable φ.continuous.measurable.aestronglyMeasurable,
    integral_map hz.aemeasurable φ.continuous.measurable.aestronglyMeasurable]
  have h (g : X → ℝ) (hg : Integrable g μ) :
      (∫ x, φ (z x) ∂μ.withDensity (fun x => ENNReal.ofReal (g x))) =
        ∫ x, max (g x) 0 * φ (z x) ∂μ := by
    simpa only [ENNReal.toReal_ofReal', smul_eq_mul] using
      (integral_withDensity_eq_integral_toReal_smul₀
        (f := fun x => ENNReal.ofReal (g x))
        (ENNReal.continuous_ofReal.measurable.comp_aemeasurable hg.aemeasurable)
        (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) (fun x => φ (z x)))
  rw [h f hf, h (fun x => -f x) hf.neg]
  have hi (g : X → ℝ) (hg : Integrable g μ) :
      Integrable (fun x => max (g x) 0 * φ (z x)) μ := by
    have hmax : Integrable (fun x => max (g x) 0) μ := hg.sup (integrable_zero X ℝ μ)
    apply (hmax.norm.mul_const ‖φ‖).mono'
      (hmax.aestronglyMeasurable.mul (φ.continuous.measurable.comp hz).aestronglyMeasurable)
    exact Eventually.of_forall fun x => by
      change ‖max (g x) 0 * φ (z x)‖ ≤ ‖max (g x) 0‖ * ‖φ‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm _) (norm_nonneg _)
  apply sub_eq_zero.mp
  rw [← integral_sub (hi f hf) (hi (fun x => -f x) hf.neg)]
  have he (x : X) : max (f x) 0 * φ (z x) - max (-f x) 0 * φ (z x) = f x * φ (z x) := by
    rcases le_total 0 (f x) with hp|hn
    · rw [max_eq_left hp, max_eq_right (neg_nonpos.mpr hp), zero_mul, sub_zero]
    · rw [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn), zero_mul, zero_sub, neg_mul, neg_neg]
  simp_rw [he]
  exact integral_continuous_eq_zero hf hu hb hm φ.toContinuousMap

theorem weighted_factor_eq_zero_ae (hf : Integrable f μ) (hu : Measurable u)
    (hb : ∀ x, u x ∈ band) (hm : ∀ j : ℕ, (∫ x, f x * (u x)^j ∂μ) = 0)
    {w : X → ℝ} (hw : 0 ≤ᵐ[μ] w) {φ : band → ℝ} (hφ : Measurable φ)
    (hfactor : f =ᵐ[μ] fun x => w x * φ (coordinate u hb x)) :
    f =ᵐ[μ] 0 := by
  let z := coordinate u hb
  have hz : Measurable z := hu.subtype_mk
  have hmap := pushforward_parts_eq hf hu hb hm
  let positive := {v : band | 0 < φ v}
  let negative := {v : band | φ v < 0}
  have hp : MeasurableSet positive := measurableSet_lt measurable_const hφ
  have hn : MeasurableSet negative := measurableSet_lt hφ measurable_const
  have hmass (s : Set band) (hs : MeasurableSet s) :
      (∫⁻ x in z ⁻¹' s, ENNReal.ofReal (f x) ∂μ) =
        ∫⁻ x in z ⁻¹' s, ENNReal.ofReal (-f x) ∂μ := by
    have he := congrArg (fun ν : Measure band => ν s) hmap
    rwa [Measure.map_apply hz hs, Measure.map_apply hz hs, withDensity_apply _ (hz hs),
      withDensity_apply _ (hz hs)] at he
  have hpos_zero : ∀ᵐ x ∂μ, z x ∈ positive → f x = 0 := by
    have hne : ∀ᵐ x ∂μ.restrict (z ⁻¹' positive), 0 ≤ f x := by
      filter_upwards [hfactor.restrict, ae_restrict_of_ae hw, ae_restrict_mem (hz hp)]
        with x hfac hweight hx
      exact (mul_nonneg hweight (show 0 < φ (z x) from hx).le).trans hfac.ge
    have hzint : (∫⁻ x in z ⁻¹' positive, ENNReal.ofReal (f x) ∂μ) = 0 := by
      rw [hmass positive hp]
      simpa only [lintegral_zero] using lintegral_congr_ae
        (hne.mono fun x hx => ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hx))
    have hm' : AEMeasurable (fun x => ENNReal.ofReal (f x)) (μ.restrict (z ⁻¹' positive)) :=
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable hf.restrict.aemeasurable
    apply (ae_restrict_iff' (hz hp)).mp
    filter_upwards [hne, (lintegral_eq_zero_iff' hm').mp hzint] with x hx hx'
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hx') hx
  have hneg_zero : ∀ᵐ x ∂μ, z x ∈ negative → f x = 0 := by
    have hne : ∀ᵐ x ∂μ.restrict (z ⁻¹' negative), f x ≤ 0 := by
      filter_upwards [hfactor.restrict, ae_restrict_of_ae hw, ae_restrict_mem (hz hn)]
        with x hfac hweight hx
      exact hfac.le.trans (mul_nonpos_of_nonneg_of_nonpos hweight (show φ (z x) < 0 from hx).le)
    have hzint : (∫⁻ x in z ⁻¹' negative, ENNReal.ofReal (-f x) ∂μ) = 0 := by
      rw [← hmass negative hn]
      simpa only [lintegral_zero] using lintegral_congr_ae
        (hne.mono fun x hx => ENNReal.ofReal_eq_zero.mpr hx)
    have hm' : AEMeasurable (fun x => ENNReal.ofReal (-f x)) (μ.restrict (z ⁻¹' negative)) :=
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable hf.neg.restrict.aemeasurable
    apply (ae_restrict_iff' (hz hn)).mp
    filter_upwards [hne, (lintegral_eq_zero_iff' hm').mp hzint] with x hx hx'
    exact le_antisymm hx (neg_nonpos.mp (ENNReal.ofReal_eq_zero.mp hx'))
  filter_upwards [hfactor, hpos_zero, hneg_zero] with x hx hpx hnx
  rcases lt_trichotomy (φ (z x)) 0 with hlt | heq | hgt
  · exact hnx hlt
  · exact hx.trans (by change w x * φ (z x) = 0; rw [heq, mul_zero])
  · exact hpx hgt

theorem weighted_kernel_rigidity {p : ℝ} (hp : 0 < p)
    (hf : Integrable f μ) (hu : Measurable u) (hb : ∀ x, u x ∈ band)
    {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0) (hB0 : B 0 = -1/p)
    (hrelation : logRowIntegral μ p f u 0 =ᶠ[𝓝 0]
      (fun t => B t * rowIntegral μ p f u 0 t))
    (hmoment : (∫ x, f x * u x ∂μ) = 0)
    {w : X → ℝ} (hw : 0 ≤ᵐ[μ] w) {φ : band → ℝ} (hφ : Measurable φ)
    (hfactor : f =ᵐ[μ] fun x => w x * φ (coordinate u hb x)) :
    f =ᵐ[μ] 0 :=
  weighted_factor_eq_zero_ae hf hu hb (integral_moments_vanish hp hf hu hb hB hB0 hrelation hmoment)
    hw hφ hfactor

end Dot042
end
end
