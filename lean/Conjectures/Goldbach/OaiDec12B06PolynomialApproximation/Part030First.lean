import Mathlib.Analysis.Polynomial.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.EReal.Inv
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part004Root

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Arith.Exponent.Defs
section

/-!
# Diophantine approximation exponents

Conventions used especially for P6. A candidate system is specified by

* a predicate `P` cutting out the candidates (including required nonvanishings,
  e.g. of the approximation error);
* `height` and `error`, typically at least 1 and strictly positive respectively
  on candidates.

The ordinary exponent uses infinitely many candidates; the uniform one uses every
sufficiently large real bound on height.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith
open Filter

section

variable {α : Type*} (P : α → Prop) (height error : α → ℝ)

/-- The upper and lower bounds in a minimum asymptotic `H^(-r + o(1))`.
Existence of the minimum, as opposed to infimum, is separate; typically the
candidate set at bounded height is finite. -/
def HasMinAsymptotic (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℝ in atTop,
    (∀ x, P x → height x ≤ H → H ^ (-r - ε) ≤ error x) ∧
    ∃ x, P x ∧ height x ≤ H ∧ error x ≤ H ^ (-r + ε)

/-- Ordinary exponent (strict approximation). -/
def ordinaryExponent : EReal :=
  ⨆ w : ℝ, ⨆ (_ : {x | P x ∧ error x < height x ^ (-w)}.Infinite), (w : EReal)

/-- Ordinary exponent with weak inequality for approximation. -/
def ordinaryExponentWeak : EReal :=
  ⨆ w : ℝ, ⨆ (_ : {x | P x ∧ error x ≤ height x ^ (-w)}.Infinite), (w : EReal)

/-- Uniform exponent (strict approximation). -/
def uniformExponent : EReal :=
  ⨆ w : ℝ,
    ⨆ (_ : ∀ᶠ H : ℝ in atTop, ∃ x, P x ∧ height x ≤ H ∧ error x < H ^ (-w)),
      (w : EReal)

/-- Uniform exponent with weak inequality for approximation. -/
def uniformExponentWeak : EReal :=
  ⨆ w : ℝ,
    ⨆ (_ : ∀ᶠ H : ℝ in atTop, ∃ x, P x ∧ height x ≤ H ∧ error x ≤ H ^ (-w)),
      (w : EReal)

end

open Polynomial

/-- Mahler's classical polynomial approximation exponent `w_d(x)`. -/
def mahlerExponent (x : ℂ) (d : ℕ) : EReal :=
  ordinaryExponent (fun f : ℤ[X] ↦ f.natDegree ≤ d ∧ aeval x f ≠ 0)
    supNorm (fun f ↦ ‖aeval x f‖)

/-- Uniform version of Mahler's polynomial approximation exponent. -/
def mahlerUniformExponent (x : ℂ) (d : ℕ) : EReal :=
  uniformExponent (fun f : ℤ[X] ↦ f.natDegree ≤ d ∧ aeval x f ≠ 0)
    supNorm (fun f ↦ ‖aeval x f‖)

/-- Asymptotic growth rate used in Mahler's classification. -/
def mahlerType (x : ℂ) : EReal :=
  limsup (fun d : ℕ ↦ mahlerExponent x d / d) atTop

def IsSNumber (x : ℂ) : Prop :=
  0 < mahlerType x ∧ mahlerType x < ⊤

def IsUNumber (x : ℂ) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ mahlerExponent x d = ⊤

/-- Irrationality exponent: supremum of exponents for which there are infinitely
many denominators giving strict positive-error approximation. -/
def irrationalityExponent (x : ℝ) : EReal :=
  ⨆ w : ℝ,
    ⨆ (_ : ∃ᶠ n : ℕ in atTop, ∃ m : ℤ, x ≠ m / n ∧ |x - m / n| < n ^ (-w)),
      (w : EReal)

end OAI.NumberTheory.Transcendence.Arith

end
end
end

-- OAI.NumberTheory.Transcendence.Arith.Exponent.Basic
section

/-!
# Exponent API

Basic tools for proving and translating between exponent bounds.

`MinLower` and `MinUpper` are the two halves of `HasMinAsymptotic`;
lower bounds correspond to *upper* bounds on approximation exponents.
-/

section

namespace OAI.NumberTheory.Transcendence.Arith

open Filter

variable {α : Type*} {P : α → Prop} {height error : α → ℝ} {r : ℝ}

def FiniteLevels (P : α → Prop) (height : α → ℝ) : Prop :=
  ∀ H, {x | P x ∧ height x ≤ H}.Finite

/-- Lower bound on minimum. -/
def MinLower (P : α → Prop) (height error : α → ℝ) (r : ℝ) : Prop :=
  ∀ w : ℝ, r < w → ∀ᶠ H : ℝ in atTop,
    ∀ x, P x → height x ≤ H → H ^ (-w) ≤ error x

/-- Upper bound on minimum. -/
def MinUpper (P : α → Prop) (height error : α → ℝ) (r : ℝ) : Prop :=
  ∀ w : ℝ, w < r → ∀ᶠ H : ℝ in atTop,
    ∃ x, P x ∧ height x ≤ H ∧ error x ≤ H ^ (-w)

lemma HasMinAsymptotic.lower (h : HasMinAsymptotic P height error r) :
    MinLower P height error r := by
  intro w hw
  filter_upwards [h _ (sub_pos.mpr hw)] with H hH
  rw [show -w = -r - (w-r) by ring]
  exact hH.1

lemma HasMinAsymptotic.upper (h : HasMinAsymptotic P height error r) :
    MinUpper P height error r := by
  intro w hw
  filter_upwards [h _ (sub_pos.mpr hw)] with H hH
  rw [show -w = -r + (r-w) by ring]
  exact hH.2

lemma MinLower.asymptotic (lo : MinLower P height error r) (hi : MinUpper P height error r) :
    HasMinAsymptotic P height error r := by
  intro ε hε
  simpa only [neg_add', neg_sub', sub_eq_add_neg, neg_neg] using
    (lo (r+ε) (by linarith)).and (hi (r-ε) (by linarith))

lemma MinLower.error_pos (h : MinLower P height error r) {x : α} (hx : P x) : 0 < error x := by
  obtain ⟨w,hw⟩ := exists_gt r
  obtain ⟨H,hH,h0,hxH⟩ := ((h w hw).and ((eventually_gt_atTop 0).and
    (eventually_ge_atTop (height x)))).exists
  exact (Real.rpow_pos_of_pos h0 _).trans_le (hH x hx hxH)

/-! ## Constants -/

lemma eventually_mul_rpow_lt_mul_rpow {a b : ℝ} (h : a < b) (C : ℝ) {D : ℝ} (hD : 0 < D) :
    ∀ᶠ H : ℝ in atTop, C * H ^ a < D * H ^ b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr h)).eventually
      (eventually_gt_atTop (C / D)), eventually_gt_atTop 0] with H hH h0
  rw [Real.rpow_sub h0, div_lt_div_iff₀ hD (Real.rpow_pos_of_pos h0 _)] at hH
  rwa [mul_comm D]

lemma eventually_mul_rpow_lt {a b : ℝ} (h : a < b) (C : ℝ) :
    ∀ᶠ H : ℝ in atTop, C * H ^ a < H ^ b := by
  simpa using eventually_mul_rpow_lt_mul_rpow h C one_pos

lemma eventually_lt_mul_rpow {a b D : ℝ} (h : a < b) (hD : 0 < D) :
    ∀ᶠ H : ℝ in atTop, H ^ a < D * H ^ b := by
  simpa using eventually_mul_rpow_lt_mul_rpow h 1 hD

lemma MinUpper.of_const (h : ∀ w : ℝ, w < r → ∃ C : ℝ, ∀ᶠ H : ℝ in atTop,
    ∃ x, P x ∧ height x ≤ H ∧ error x ≤ C * H ^ (-w)) : MinUpper P height error r := by
  intro w hw
  obtain ⟨v,hv,hvr⟩ := exists_between hw
  obtain ⟨C,hC⟩ := h v hvr
  filter_upwards [hC, eventually_mul_rpow_lt (neg_lt_neg hv) C] with H hH hC
  obtain ⟨x,hx,hH,hxC⟩ := hH
  exact ⟨x,hx,hH,hxC.trans hC.le⟩

lemma MinUpper.of_scaled (h : ∀ w : ℝ, w < r → ∃ A C : ℝ, 0 < A ∧ ∀ᶠ H : ℝ in atTop,
    ∃ x, P x ∧ height x ≤ A * H ∧ error x ≤ C * H ^ (-w)) : MinUpper P height error r := by
  apply of_const
  intro w hw
  obtain ⟨A,C,hA,hC⟩ := h w hw
  refine ⟨C * (A⁻¹)^(-w), ?_⟩
  have ht : Tendsto (fun H ↦ A⁻¹ * H) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (inv_pos.mpr hA)).mpr tendsto_id
  filter_upwards [ht.eventually hC, eventually_ge_atTop 0] with H hH h0
  rwa [mul_inv_cancel_left₀ hA.ne', Real.mul_rpow (inv_pos.mpr hA).le h0, ← mul_assoc] at hH

lemma MinLower.of_const (h : ∀ w : ℝ, r < w → ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℝ in atTop,
    ∀ x, P x → height x ≤ H → C * H ^ (-w) ≤ error x) : MinLower P height error r := by
  intro w hw
  obtain ⟨v,hrv,hv⟩ := exists_between hw
  obtain ⟨C,hC,h⟩ := h v hrv
  filter_upwards [h, eventually_lt_mul_rpow (neg_lt_neg hv) hC] with H hH hC x hx hxH
  exact hC.le.trans (hH x hx hxH)

lemma MinLower.lower_bound (h : MinLower P height error r)
    (hmin : ∀ x, P x → 1 ≤ height x) (w : ℝ) (hw : r < w) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, P x → C * height x ^ (-w) ≤ error x := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp ((h w hw).and (eventually_ge_atTop 1))
  have hp := (hA A le_rfl).2
  have hp' := zero_lt_one.trans_le hp
  refine ⟨A ^ (-w), Real.rpow_pos_of_pos hp' _, fun x hx ↦ ?_⟩
  have hx1 := hmin x hx
  have hx0 := zero_le_one.trans hx1
  rw [← Real.mul_rpow hp'.le hx0]
  exact (hA _ (le_mul_of_one_le_right hp'.le hx1)).1 x hx (le_mul_of_one_le_left hx0 hp)

lemma MinLower.of_lower_bound (hr : 0 ≤ r) (hp : ∀ x, P x → 0 < height x)
    (h : ∀ w : ℝ, r < w → ∃ C : ℝ, 0 < C ∧ ∀ x, P x → C * height x ^ (-w) ≤ error x) :
    MinLower P height error r := by
  apply of_const
  intro w hw
  obtain ⟨C,hC,h⟩ := h w hw
  refine ⟨C,hC,.of_forall fun H x hx hxH ↦ le_trans ?_ (h x hx)⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (hp x hx) hxH (neg_nonpos.mpr (hr.trans hw.le))) hC.le

/-! ## Finite levels -/

lemma infinite_verify {p : α → Prop} (h : ∀ B : ℝ, ∃ x, p x ∧ B < height x) :
    {x | p x}.Infinite := by
  intro hf
  obtain ⟨B,hB⟩ := (hf.image height).bddAbove
  obtain ⟨x,hx,hxB⟩ := h B
  exact hxB.not_ge (hB ⟨x,hx,rfl⟩)

namespace FiniteLevels

lemma mono {Q : α → Prop} (h : FiniteLevels P height) (hq : ∀ x, Q x → P x) :
    FiniteLevels Q height :=
  fun H ↦ (h H).subset fun _ ⟨hx,hH⟩ ↦ ⟨hq _ hx,hH⟩

lemma of_image {β : Type*} {Q : β → Prop} {height' : β → ℝ} (h : FiniteLevels Q height')
    (f : β → α) (hf : ∀ x, P x → ∃ y, Q y ∧ height' y ≤ height x ∧ f y = x) :
    FiniteLevels P height := by
  intro H
  refine ((h H).image f).subset ?_
  rintro x ⟨hx,hxH⟩
  obtain ⟨y,hy,hyx,rfl⟩ := hf x hx
  exact ⟨y,⟨hy,hyx.trans hxH⟩,rfl⟩

lemma exists_tall (h : FiniteLevels P height) {p : α → Prop}
    (hi : {x | P x ∧ p x}.Infinite) (B : ℝ) :
    ∃ x, P x ∧ p x ∧ B < height x := by
  obtain ⟨x,⟨hx,hp⟩,h'⟩ := hi.exists_notMem_finite (h B)
  exact ⟨x,hx,hp,lt_of_not_ge fun hxB ↦ h' ⟨hx,hxB⟩⟩

lemma positive_min (h : FiniteLevels P height) (hp : ∀ x, P x → 0 < error x) (B : ℝ) :
    ∃ c > (0 : ℝ), ∀ x, P x → height x ≤ B → c ≤ error x := by
  by_cases hn : {x | P x ∧ height x ≤ B}.Nonempty
  · obtain ⟨x,hx,hmin⟩ := Set.exists_min_image _ error (h B) hn
    exact ⟨_,hp _ hx.1,fun _ hy hyB ↦ hmin _ ⟨hy,hyB⟩⟩
  · exact ⟨1,one_pos,fun _ hx hxB ↦ (hn ⟨_,hx,hxB⟩).elim⟩

end FiniteLevels

/-! ## Uniform exponents -/

lemma le_uniformExponent (h : ∀ᶠ H : ℝ in atTop, ∃ x, P x ∧ height x ≤ H ∧ error x < H ^ (-r)) :
    (r : EReal) ≤ uniformExponent P height error :=
  le_iSup₂_of_le r h le_rfl

lemma uniformExponent_eq_weak :
    uniformExponent P height error = uniformExponentWeak P height error := by
  apply le_antisymm
  · refine iSup₂_le fun w h ↦ le_iSup₂_of_le w ?_ le_rfl
    filter_upwards [h] with H hH
    obtain ⟨x,hx,hxH,herr⟩ := hH
    exact ⟨x,hx,hxH,herr.le⟩
  · refine iSup₂_le fun w h ↦ le_of_not_gt fun hlt ↦ ?_
    obtain ⟨v,hv,hvw⟩ := EReal.exists_between_coe_real hlt
    apply hv.not_ge
    apply le_uniformExponent
    filter_upwards [h, eventually_gt_atTop 1] with H hH hp
    obtain ⟨x,hx,hxH,herr⟩ := hH
    exact ⟨x,hx,hxH,herr.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hp
      (neg_lt_neg (EReal.coe_lt_coe_iff.mp hvw)))⟩

lemma MinUpper.le_uniform (h : MinUpper P height error r) :
    (r : EReal) ≤ uniformExponent P height error := by
  rw [uniformExponent_eq_weak]
  by_contra! hlt
  obtain ⟨w,hw,hwr⟩ := EReal.exists_between_coe_real hlt
  exact hw.not_ge (le_iSup₂_of_le w (h w (EReal.coe_lt_coe_iff.mp hwr)) le_rfl)

lemma MinLower.uniform_le (h : MinLower P height error r) :
    uniformExponent P height error ≤ r := by
  refine iSup₂_le fun w hw ↦ EReal.coe_le_coe_iff.mpr (le_of_not_gt fun hwr ↦ ?_)
  obtain ⟨H,hH,x,hx,hxH,herr⟩ := ((h w hwr).and hw).exists
  exact herr.not_ge (hH x hx hxH)

lemma HasMinAsymptotic.uniform (h : HasMinAsymptotic P height error r) :
    uniformExponent P height error = r :=
  h.lower.uniform_le.antisymm h.upper.le_uniform

/-! ## Ordinary exponents -/

lemma le_ordinaryExponent (h : {x | P x ∧ error x < height x ^ (-r)}.Infinite) :
    (r : EReal) ≤ ordinaryExponent P height error :=
  le_iSup₂_of_le r h le_rfl

/-- For proving a lower bound it's enough to produce solutions at arbitrarily
large heights, even with constant losses. -/
lemma le_ordinaryExponent_of_arbitrarily
    (h : ∃ C : ℝ, ∀ B : ℝ, ∃ x, P x ∧ B < height x ∧ error x ≤ C * height x ^ (-r)) :
    (r : EReal) ≤ ordinaryExponent P height error := by
  by_contra! hlt
  obtain ⟨C,h⟩ := h
  obtain ⟨w,hw,hwr⟩ := EReal.exists_between_coe_real hlt
  obtain ⟨A,hA⟩ := eventually_atTop.mp
    (eventually_mul_rpow_lt (neg_lt_neg (EReal.coe_lt_coe_iff.mp hwr)) C)
  apply hw.not_ge
  apply le_ordinaryExponent
  apply infinite_verify (height := height)
  intro B
  obtain ⟨x,hx,hxB,herr⟩ := h (max A B)
  exact ⟨x, ⟨hx,herr.trans_lt (hA _ ((le_max_left ..).trans hxB.le))⟩,
    (le_max_right ..).trans_lt hxB⟩

lemma ordinaryExponent_eq_weak (hf : FiniteLevels P height) :
    ordinaryExponent P height error = ordinaryExponentWeak P height error := by
  apply le_antisymm
  · refine iSup₂_le fun w h ↦ le_iSup₂_of_le w ?_ le_rfl
    apply Set.Infinite.mono _ h
    rintro x ⟨hx,hx'⟩
    exact ⟨hx,hx'.le⟩
  · refine iSup₂_le fun w h ↦ le_ordinaryExponent_of_arbitrarily ⟨1, fun B ↦ ?_⟩
    obtain ⟨x,hx,herr,hxB⟩ := hf.exists_tall h B
    exact ⟨x,hx,hxB,by rwa [one_mul]⟩

lemma MinLower.ordinary_le (h : MinLower P height error r) (hf : FiniteLevels P height) :
    ordinaryExponent P height error ≤ r := by
  refine iSup₂_le fun w hw ↦ EReal.coe_le_coe_iff.mpr (le_of_not_gt fun hwr ↦ ?_)
  obtain ⟨A,hA⟩ := eventually_atTop.mp (h w hwr)
  obtain ⟨x,hx,herr,hxA⟩ := hf.exists_tall hw A
  exact herr.not_ge (hA _ hxA.le x hx le_rfl)

lemma exists_of_lt_ordinaryExponent (h : (r : EReal) < ordinaryExponent P height error)
    (hf : FiniteLevels P height) (B : ℝ) :
    ∃ x, P x ∧ B < height x ∧ error x < height x ^ (-r) := by
  obtain ⟨w,hw⟩ := lt_iSup_iff.mp h
  obtain ⟨hi,hr⟩ := lt_iSup_iff.mp hw
  obtain ⟨x,hx,herr,hxB⟩ := hf.exists_tall hi (max B 1)
  rw [max_lt_iff] at hxB
  exact ⟨x,hx,hxB.1,herr.trans (Real.rpow_lt_rpow_of_exponent_lt hxB.2
    (neg_lt_neg (EReal.coe_lt_coe_iff.mp hr)))⟩

lemma uniform_le_ordinary (hf : FiniteLevels P height) (hp : ∀ x, P x → 0 < error x)
    (hw : 0 < uniformExponent P height error) :
    uniformExponent P height error ≤ ordinaryExponent P height error := by
  by_contra! hlt
  obtain ⟨v,hv⟩ := lt_iSup_iff.mp (max_lt hw hlt)
  obtain ⟨hi,hv'⟩ := lt_iSup_iff.mp hv
  rw [max_lt_iff, EReal.coe_pos] at hv'
  apply hv'.2.not_ge
  apply le_ordinaryExponent
  apply infinite_verify (height := height)
  intro B
  obtain ⟨c,hc,hmin⟩ := hf.positive_min hp (max 0 B)
  obtain ⟨H,hc',x,hx,hxH,herr⟩ :=
    (((tendsto_rpow_neg_atTop hv'.1).eventually (gt_mem_nhds hc)).and hi).exists
  have hxB : max 0 B < height x :=
    lt_of_not_ge fun h ↦ (herr.trans hc').not_ge (hmin x hx h)
  rw [max_lt_iff] at hxB
  exact ⟨x,⟨hx,herr.trans_le (Real.rpow_le_rpow_of_nonpos hxB.1 hxH
    (neg_nonpos.mpr hv'.1.le))⟩,hxB.2⟩

lemma MinUpper.le_ordinary (h : MinUpper P height error r)
    (hf : FiniteLevels P height) (hp : ∀ x, P x → 0 < error x) (hr : 0 < r) :
    (r : EReal) ≤ ordinaryExponent P height error :=
  h.le_uniform.trans (uniform_le_ordinary hf hp ((EReal.coe_pos.mpr hr).trans_le h.le_uniform))

lemma HasMinAsymptotic.ordinary (h : HasMinAsymptotic P height error r)
    (hf : FiniteLevels P height) (hr : 0 < r) :
    ordinaryExponent P height error = r :=
  (h.lower.ordinary_le hf).antisymm (h.upper.le_ordinary hf (fun _ ↦ h.lower.error_pos) hr)

/-! ## Transfer -/

section

variable {β : Type*} {Q : β → Prop} {height' error' : β → ℝ}

lemma MinLower.transfer (h : MinLower P height error r)
    (hf : ∀ y, Q y → ∃ x, P x ∧ height x ≤ height' y ∧ error x ≤ error' y) :
    MinLower Q height' error' r := by
  intro w hw
  filter_upwards [h w hw] with H hH y hy hyH
  obtain ⟨x,hx,hxy,herr⟩ := hf y hy
  exact (hH x hx (hxy.trans hyH)).trans herr

lemma MinUpper.transfer (h : MinUpper P height error r)
    (hf : ∀ x, P x → ∃ y, Q y ∧ height' y ≤ height x ∧ error' y ≤ error x) :
    MinUpper Q height' error' r := by
  intro w hw
  filter_upwards [h w hw] with H hH
  obtain ⟨x,hx,hxH,hxw⟩ := hH
  obtain ⟨y,hy,hyx,herr⟩ := hf x hx
  exact ⟨y,hy,hyx.trans hxH,herr.trans hxw⟩

lemma HasMinAsymptotic.transfer (h : HasMinAsymptotic P height error r)
    (lo : ∀ y, Q y → ∃ x, P x ∧ height x ≤ height' y ∧ error x ≤ error' y)
    (hi : ∀ x, P x → ∃ y, Q y ∧ height' y ≤ height x ∧ error' y ≤ error x) :
    HasMinAsymptotic Q height' error' r :=
  (h.lower.transfer lo).asymptotic (h.upper.transfer hi)

lemma MinLower.transfer_scaled (h : MinLower P height error r) {A C : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hf : ∀ y, Q y → ∃ x, P x ∧ height x ≤ A * height' y ∧ error x ≤ C * error' y) :
    MinLower Q height' error' r := by
  apply of_const
  intro w hw
  refine ⟨C⁻¹ * A ^ (-w), by positivity, ?_⟩
  have ht : Tendsto (fun H ↦ A * H) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hA).mpr tendsto_id
  filter_upwards [ht.eventually (h w hw), eventually_ge_atTop 0] with H hH hpos y hy hyH
  obtain ⟨x,hx,hxy,herr⟩ := hf y hy
  rw [mul_assoc, ← Real.mul_rpow hA.le hpos, inv_mul_le_iff₀ hC]
  exact (hH x hx (hxy.trans (mul_le_mul_of_nonneg_left hyH hA.le))).trans herr

lemma MinUpper.transfer_scaled (h : MinUpper P height error r) {A C : ℝ} (hA : 0 < A) (hC : 0 ≤ C)
    (hf : ∀ x, P x → ∃ y, Q y ∧ height' y ≤ A * height x ∧ error' y ≤ C * error x) :
    MinUpper Q height' error' r := by
  apply of_scaled
  intro w hw
  refine ⟨A,C,hA,?_⟩
  filter_upwards [h w hw] with H hH
  obtain ⟨x,hx,hxH,hxw⟩ := hH
  obtain ⟨y,hy,hyx,herr⟩ := hf x hx
  exact ⟨y,hy,hyx.trans (mul_le_mul_of_nonneg_left hxH hA.le),
    herr.trans (mul_le_mul_of_nonneg_left hxw hC)⟩

end

/-- Multiplying error by height lowers the exponent by 1 if the
resulting exponent is nonnegative. -/
lemma HasMinAsymptotic.mul_height (h : HasMinAsymptotic P height error (1+r))
    (hp : ∀ x, P x → 1 ≤ height x) (hr : 0 ≤ r) :
    HasMinAsymptotic P height (fun x ↦ height x * error x) r := by
  have hp' : ∀ x, P x → 0 < height x := fun _ hx ↦ zero_lt_one.trans_le (hp _ hx)
  apply MinLower.asymptotic
  · apply MinLower.of_lower_bound hr hp'
    intro w hw
    obtain ⟨C,hC,lo⟩ := h.lower.lower_bound hp (1+w) (by linarith)
    refine ⟨C,hC,fun x hx ↦ ?_⟩
    specialize lo x hx
    rwa [show -(1+w) = -w - 1 by ring, Real.rpow_sub (hp' x hx), Real.rpow_one,
      ← mul_div_assoc, div_le_iff₀' (hp' x hx)] at lo
  · intro w hw
    filter_upwards [h.upper (1+w) (by linarith), eventually_gt_atTop 0] with H hH hpos
    obtain ⟨x,hx,hxH,hxw⟩ := hH
    rw [show -(1+w) = -w - 1 by ring, Real.rpow_sub hpos, Real.rpow_one, le_div_iff₀' hpos] at hxw
    exact ⟨x,hx,hxH,(mul_le_mul_of_nonneg_right hxH (h.lower.error_pos hx).le).trans hxw⟩

/-! ## Mahler exponents -/

variable {z : ℂ}

lemma mahlerType_le (h : ∀ᶠ d in atTop, mahlerExponent z d ≤ ((r * d : ℝ) : EReal)) :
    mahlerType z ≤ r := by
  refine limsup_le_of_le (h := ?_)
  filter_upwards [h, eventually_gt_atTop 0] with d hd hdpos
  rw [EReal.div_le_iff_le_mul (by exact_mod_cast hdpos) (by exact_mod_cast EReal.coe_ne_top (d : ℝ)), mul_comm]
  exact_mod_cast hd

lemma le_mahlerType (h : ∀ᶠ d : ℕ in atTop, ((r * d : ℝ) : EReal) ≤ mahlerExponent z d) :
    (r : EReal) ≤ mahlerType z := by
  rw [← limsup_const (f := (atTop : Filter ℕ)) (r : EReal)]
  refine limsup_le_limsup ?_
  filter_upwards [h, eventually_gt_atTop 0] with d hd hdpos
  rw [EReal.le_div_iff_mul_le (by exact_mod_cast hdpos) (by exact_mod_cast EReal.coe_ne_top (d : ℝ))]
  exact_mod_cast hd

lemma mahlerType_eq_one_of_forall (h : ∀ d : ℕ, 1 ≤ d → mahlerExponent z d = d) :
    mahlerType z = 1 := by
  have he : ∀ᶠ d in atTop, mahlerExponent z d = (((1:ℝ) * d : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop 1] with d hd
    simpa using h d hd
  rw [← EReal.coe_one]
  exact (mahlerType_le (he.mono fun _ ↦ le_of_eq)).antisymm
    (le_mahlerType (he.mono fun _ ↦ ge_of_eq))

end OAI.NumberTheory.Transcendence.Arith

end
end

-- OAI.NumberTheory.Transcendence.Arith.Exponent.FirstSpec
section

/-!
# The irrationality exponent: statements

Identification with both the degree-one Mahler exponent plus one,
and the supremal `LiouvilleWith` parameter.
-/

section

namespace OAI.NumberTheory.Transcendence.Arith

structure FirstFormula : Prop where
  one_add (x : ℝ) : irrationalityExponent x = 1 + mahlerExponent x 1
  liouville (x : ℝ) :
    irrationalityExponent x = ⨆ p : ℝ, ⨆ (_ : LiouvilleWith p x), (p : EReal)

end OAI.NumberTheory.Transcendence.Arith

end
end

-- OAI.NumberTheory.Transcendence.Arith.Exponent.First
section

/-!
# First bounds on polynomial exponents

* The degree one Mahler exponent and irrationality.
* Elementary Dirichlet bound via pigeonholing boxes, for real
  and complex targets.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Polynomial CurvePeriods.Approx Filter

def mahlerCandidate (z : ℂ) (d : ℕ) (f : ℤ[X]) : Prop :=
  f.natDegree ≤ d ∧ aeval z f ≠ 0

def mahlerError (z : ℂ) (f : ℤ[X]) : ℝ := ‖aeval z f‖

lemma mahler_levels (z : ℂ) (d : ℕ) : FiniteLevels (mahlerCandidate z d) supNorm :=
  fun H ↦ (finite_supNorm_le d H).subset fun _ hf ↦ ⟨hf.1.1,hf.2⟩

lemma mahler_natDegree_mono (z : ℂ) : Monotone (mahlerExponent z) := by
  intro d e h
  refine iSup₂_le fun w hw ↦ le_ordinaryExponent ?_
  refine Set.Infinite.mono ?_ hw
  rintro f ⟨⟨hf,hz⟩,hval⟩
  exact ⟨⟨hf.trans h,hz⟩,hval⟩

lemma ofReal_aeval (x : ℝ) (f : ℤ[X]) :
    (aeval x f : ℝ) = aeval (x : ℂ) f := by
  exact (aeval_algebraMap_apply ℂ x f).symm

lemma mahlerCandidate_real (x : ℝ) (d : ℕ) :
    mahlerCandidate x d = (fun f ↦ aeval x f ≠ 0 ∧ f.natDegree ≤ d) := by
  ext f
  rw [mahlerCandidate, ← ofReal_aeval]
  simp [and_comm]

lemma mahlerError_real (x : ℝ) :
    mahlerError x = (fun f ↦ |aeval x f|) := by
  ext f
  rw [mahlerError, ← ofReal_aeval, Complex.norm_real, Real.norm_eq_abs]

lemma mahlerCandidate_transcendental {z : ℂ} (h : Transcendental ℚ z) (d : ℕ) :
    mahlerCandidate z d = (fun f ↦ f ≠ 0 ∧ f.natDegree ≤ d) := by
  ext f
  exact ⟨fun ⟨hd,hf⟩ ↦ ⟨by rintro rfl; simp at hf,hd⟩,
    fun ⟨hf,hd⟩ ↦ ⟨hd,fun e ↦ h (isAlgebraic_of_aeval_eq_zero hf e)⟩⟩

lemma mahler_of_asymptotic {z : ℂ} {d : ℕ} {w : ℝ} (hw : 0 < w)
    (h : HasMinAsymptotic (mahlerCandidate z d) supNorm (mahlerError z) w) :
    mahlerExponent z d = w ∧ mahlerUniformExponent z d = w :=
  ⟨h.ordinary (mahler_levels _ _) hw, h.uniform⟩

/-! ## Irrationality exponent -/

variable {x p : ℝ}

lemma le_irrationalityExponent (h : LiouvilleWith p x) :
    (p : EReal) ≤ irrationalityExponent x := by
  by_contra! hlt
  obtain ⟨q,hq,hqp⟩ := EReal.exists_between_coe_real hlt
  exact hq.not_ge (le_iSup₂_of_le q
    (h.frequently_lt_rpow_neg (EReal.coe_lt_coe_iff.mp hqp)) le_rfl)

lemma one_le_irrationalityExponent (x : ℝ) : 1 ≤ irrationalityExponent x :=
  le_irrationalityExponent (liouvilleWith_one x)

lemma irrationalityExponent_eq (x : ℝ) :
    irrationalityExponent x = ⨆ p : ℝ, ⨆ (_ : LiouvilleWith p x), (p : EReal) := by
  refine le_antisymm ?_ (iSup₂_le fun _ ↦ le_irrationalityExponent)
  refine iSup₂_le fun p h ↦ le_iSup₂_of_le p ?_ le_rfl
  refine ⟨1,h.mono ?_⟩
  intro n hn
  rwa [one_div, ← Real.rpow_neg (Nat.cast_nonneg n)]

private def lin (a b : ℤ) : ℤ[X] := C a * X - C b

private lemma lin_degree (a b : ℤ) : (lin a b).natDegree ≤ 1 :=
  (natDegree_sub_le ..).trans (max_le
    ((natDegree_mul_le).trans (by simp)) (by simp))

private lemma lin_eval (a b : ℤ) (x : ℝ) :
    aeval x (lin a b) = a * x - b := by
  rw [lin, map_sub, map_mul, aeval_C, aeval_X, aeval_C]
  rfl

private lemma lin_height (a b : ℤ) : (lin a b).supNorm = max |(a : ℝ)| |(b : ℝ)| := by
  have h0 : ‖(lin a b).coeff 0‖ = |(b : ℝ)| := by
    rw [lin, coeff_sub, coeff_mul_X_zero, coeff_C_zero, zero_sub, norm_neg, Int.norm_eq_abs]
  have h1 : ‖(lin a b).coeff 1‖ = |(a : ℝ)| := by
    rw [lin, coeff_sub, coeff_C_mul, coeff_X_one, mul_one, coeff_C, ite_eq_right one_ne_zero,
      sub_zero, Int.norm_eq_abs]
  refine le_antisymm (supNorm_le_iff.mpr ?_) (max_le (h1.ge.trans (le_supNorm ..))
    (h0.ge.trans (le_supNorm ..)))
  rintro (_|_|i)
  · exact h0.le.trans (le_max_right ..)
  · exact h1.le.trans (le_max_left ..)
  · rw [coeff_eq_zero_of_natDegree_lt ((lin_degree ..).trans_lt (by omega)), norm_zero]
    exact (abs_nonneg _).trans (le_max_left ..)

private lemma height_control (n b : ℝ) {D : ℝ} (hD : 0 ≤ D) (hn : 0 ≤ n)
    (h : |n * x - b| ≤ D) :
    max n |b| ≤ (|x|+1)*n + D := by
  have hb : |b| ≤ |x| * n + D := by
    calc
      _ ≤ |n*x| + |n*x-b| := by simpa using abs_sub (n*x) (n*x-b)
      _ ≤ _ := by rw [abs_mul, abs_of_nonneg hn, mul_comm n]; gcongr
  rw [add_mul, one_mul]
  exact max_le (by linarith [mul_nonneg (abs_nonneg x) hn]) (hb.trans (by linarith))

private lemma trace_lin (x : ℝ) (f : ℤ[X]) (hf : f.natDegree ≤ 1) :
    ∃ (n : ℕ) (m : ℤ), f.supNorm = max (n : ℝ) |(m : ℝ)| ∧
      |aeval x f| = |n*x - m| := by
  obtain ⟨a,b,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hf
  rw [show C a * X + C b = lin a (-b) by rw [lin,map_neg,sub_neg_eq_add]]
  generalize -b = b
  rw [lin_height, lin_eval]
  have hcast : (a.natAbs : ℝ) = |(a : ℝ)| := by rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rcases le_total 0 (a : ℝ) with ha | ha
  · exact ⟨a.natAbs,b, by rw [hcast, abs_of_nonneg ha]; exact ⟨rfl,rfl⟩⟩
  · refine ⟨a.natAbs,-b,?_⟩
    rw [hcast, Int.cast_neg, abs_neg, abs_of_nonpos ha, neg_mul, neg_sub_neg]
    exact ⟨rfl, abs_sub_comm ..⟩

private lemma error_iff {n : ℕ} {m : ℤ} {w C : ℝ} (hn : 0 < (n : ℝ)) :
    (x ≠ m / n ∧ |x - m / n| < C / (n:ℝ) ^ (1+w)) ↔
      0 < |n*x - m| ∧ |n*x - m| < C * (n:ℝ) ^ (-w) := by
  rw [← mul_lt_mul_iff_right₀ hn, ← sub_ne_zero, ← abs_pos, ← mul_pos_iff_of_pos_left hn]
  have h : n * |x - m / n| = |n*x - m| := by
    nth_rw 1 [← abs_of_pos hn]
    rw [← abs_mul, mul_sub, mul_div_cancel₀ _ hn.ne']
  rw [h, Real.rpow_add hn, Real.rpow_one, Real.rpow_neg hn.le]
  rw [div_mul_eq_div_div, ← mul_div_assoc, mul_div_cancel₀ _ hn.ne', div_eq_mul_inv]

private lemma le_mahler_one {w : ℝ} (hw : 0 ≤ w) (hl : LiouvilleWith (1+w) x) :
    (w : EReal) ≤ mahlerExponent x 1 := by
  change (w : EReal) ≤ ordinaryExponent (mahlerCandidate x 1) supNorm (mahlerError x)
  rw [mahlerCandidate_real, mahlerError_real]
  obtain ⟨C,hC,hfreq⟩ := hl.exists_pos
  let A := |x| + 1 + C
  have hA : 0 < A := by unfold A; positivity
  apply le_ordinaryExponent_of_arbitrarily
  refine ⟨C * A ^ w, fun B ↦ ?_⟩
  obtain ⟨n,⟨hn,m,hm⟩,hB⟩ := (hfreq.and_eventually (tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop B))).exists
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn1
  obtain ⟨hp,herr⟩ := (error_iff hn0).mp hm
  have hC' := herr.le.trans (mul_le_of_le_one_right hC.le
    (Real.rpow_le_one_of_one_le_of_nonpos hn1 (neg_nonpos.mpr hw)))
  refine ⟨lin n m, ?_⟩
  rw [lin_height, lin_eval, Int.cast_natCast, abs_of_pos hn0]
  refine ⟨⟨abs_pos.mp hp, lin_degree ..⟩, hB.trans_le (le_max_left ..), herr.le.trans ?_⟩
  have hhi : max (n : ℝ) |(m : ℝ)| ≤ A * n :=
    (height_control _ _ hC.le hn0.le hC').trans (by
      rw [show A = |x| + 1 + C from rfl, add_mul _ C]
      gcongr; exact le_mul_of_one_le_right hC.le hn1)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  calc
    _ = A ^ w * (A * n) ^ (-w) := by
          rw [Real.mul_rpow hA.le hn0.le, ← mul_assoc, ← Real.rpow_add hA, add_neg_cancel, Real.rpow_zero, one_mul]

    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (hn0.trans_le (le_max_left ..)) hhi (neg_nonpos.mpr hw))
      (Real.rpow_nonneg hA.le _)

private lemma one_add_le_irr {w : ℝ} (hw : 0 ≤ w)
    (h : (w : EReal) < mahlerExponent x 1) :
    1 + (w : EReal) ≤ irrationalityExponent x := by
  rw [← EReal.coe_one, ← EReal.coe_add]
  apply le_irrationalityExponent
  refine ⟨1, frequently_atTop.mpr fun B ↦ ?_⟩
  let A := (|x| + 1) * B + 1
  obtain ⟨f,⟨hd,hf⟩,hH,herr⟩ := exists_of_lt_ordinaryExponent h (mahler_levels x 1) A
  obtain ⟨n,m,hheight,he⟩ := trace_lin x f hd
  have hp : 0 < |n*x - m| := by
    rw [← he, abs_pos, ← Complex.ofReal_ne_zero, ofReal_aeval]
    exact hf
  rw [← ofReal_aeval, Complex.norm_real, Real.norm_eq_abs, he] at herr
  have h1 : 1 ≤ f.supNorm := one_le_supNorm (by rintro rfl; simp at hf)
  have hnB : (B : ℝ) < n := by
    rw [hheight] at hH
    simpa [A, mul_lt_mul_iff_right₀ (by positivity : 0 < |x| + 1)] using
      hH.trans_le (height_control n m zero_le_one (Nat.cast_nonneg n)
        (herr.le.trans (Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.mpr hw))))
  have hn := (Nat.cast_nonneg B).trans_lt hnB
  refine ⟨n, by exact_mod_cast hnB.le, m, (error_iff hn).mpr ⟨hp,?_⟩⟩
  rw [one_mul]
  exact herr.trans_le (Real.rpow_le_rpow_of_nonpos hn
    (by rw [hheight]; exact le_max_left ..) (neg_nonpos.mpr hw))

lemma irrationalityExponent_eq_one_add (x : ℝ) :
    irrationalityExponent x = 1 + mahlerExponent x 1 := by
  apply le_antisymm
  · rw [irrationalityExponent_eq]
    refine iSup₂_le fun p hp ↦ ?_
    rcases le_total 1 p with hp' | hp'
    · obtain ⟨w,rfl,hw⟩ : ∃ w, p = 1 + w ∧ 0 ≤ w := ⟨p-1,by ring,by linarith⟩
      rw [EReal.coe_add, EReal.coe_one]
      gcongr; exact le_mahler_one hw hp
    · have h0 : (0 : EReal) ≤ mahlerExponent x 1 :=
        le_mahler_one (w := 0) le_rfl (by simpa using liouvilleWith_one x)
      exact le_trans (by exact_mod_cast hp' : (p : EReal) ≤ 1)
        (by simpa using add_le_add (le_refl (1 : EReal)) h0)
  · have eq {a b : EReal} : a ≤ b - 1 ↔ a + 1 ≤ b :=
      EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot 1)) (Or.inl (EReal.coe_ne_top 1))
    rw [add_comm, ← eq]
    by_contra! hlt
    obtain ⟨w,hw,h⟩ := EReal.exists_between_coe_real hlt
    have hw0 : 0 ≤ w := EReal.coe_nonneg.mp (le_trans (by
      rw [eq, zero_add]
      exact one_le_irrationalityExponent x) hw.le)
    apply hw.not_ge
    rw [eq, add_comm]
    exact one_add_le_irr hw0 h

theorem FirstFormula.assemblyStep : FirstFormula :=
  ⟨irrationalityExponent_eq_one_add, irrationalityExponent_eq⟩

/-! ## Dirichlet pigeonhole argument -/

/-- If more than M^n values in [-R,R]^n there is a close pair. -/
lemma close_pair {α ι : Type*} [Fintype α] [Fintype ι] (f : α → ι → ℝ) {R M : ℝ}
    (hR : 0 < R) (hf : ∀ x i, |f x i| ≤ R)
    (hM : 1 ≤ M) (hc : M ^ Fintype.card ι < Fintype.card α) :
    ∃ x y, x ≠ y ∧ ∀ i, |f x i - f y i| ≤ 4 * R / M := by
  classical
  let d := 4 * R / M
  have hd : 0 < d := by unfold d; positivity
  let g (x : α) (i : ι) := (f x i + R) / d
  have hg (x i) : 0 ≤ g x i := div_nonneg
    (by linarith [(abs_le.mp (hf x i)).1]) hd.le
  have hbin (x i) : ⌊g x i⌋₊ < ⌊M⌋₊ := by
    have hlt : g x i ≤ M / 2 := by
      apply (div_le_iff₀ hd).mpr
      have hp : M ≠ 0 := by positivity
      rw [show M / 2 * d = 2 * R by unfold d; field_simp; ring]
      linarith [(abs_le.mp (hf x i)).2]
    have h1 : (1 : ℝ) ≤ ⌊M⌋₊ := by exact_mod_cast Nat.le_floor (a := M) (n := 1) (by simpa)
    apply (Nat.cast_lt (α := ℝ)).mp
    linarith [Nat.floor_le (hg x i), Nat.lt_floor_add_one M]
  have hc' : Fintype.card (ι → Fin ⌊M⌋₊) < Fintype.card α := by
    rw [Fintype.card_fun, Fintype.card_fin]
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (zero_le_one.trans hM)) _).trans_lt hc
  obtain ⟨x,y,hxy,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun x i ↦ (⟨_,hbin x i⟩ : Fin ⌊M⌋₊)) hc'
  refine ⟨x,y,hxy,fun i ↦ ?_⟩
  have hfloor : ⌊g x i⌋₊ = ⌊g y i⌋₊ := congr_arg Fin.val (congrFun he i)
  change _ ≤ d
  rw [← div_le_one hd, ← abs_of_pos hd, ← abs_div,
    show (f x i - f y i) / d = g x i - g y i by simp [g, ← sub_div]]
  have hx := Nat.floor_le (hg x i)
  have hx' := Nat.lt_floor_add_one (g x i)
  rw [hfloor] at hx hx'
  rw [abs_le]
  constructor <;> linarith [Nat.floor_le (hg y i), Nat.lt_floor_add_one (g y i)]

open scoped Classical in
def targetDim (z : ℂ) : ℕ := if z.im = 0 then 1 else 2

lemma close_pair_complex {α : Type*} [Fintype α] (f : α → ℂ) (z : ℂ)
    (hr : z.im = 0 → ∀ x, (f x).im = 0) {R M : ℝ}
    (hR : 0 < R) (hf : ∀ x, ‖f x‖ ≤ R)
    (hM : 1 ≤ M) (hc : M ^ targetDim z < Fintype.card α) :
    ∃ x y, x ≠ y ∧ ‖f x - f y‖ ≤ 8 * R / M := by
  let g (x : α) (i : Fin (targetDim z)) := if i.val = 0 then (f x).re else (f x).im
  obtain ⟨x,y,hxy,he⟩ := close_pair g hR (fun x i ↦ by
    unfold g; split
    · exact (Complex.abs_re_le_norm _).trans (hf x)
    · exact (Complex.abs_im_le_norm _).trans (hf x)) hM (by simpa)
  have h0 : 0 < targetDim z := by unfold targetDim; split <;> decide
  have hre : |(f x - f y).re| ≤ 4 * R / M := he ⟨0,h0⟩
  have him : |(f x - f y).im| ≤ 4 * R / M := by
    by_cases hz : z.im = 0
    · rw [Complex.sub_im, hr hz, hr hz, sub_self, abs_zero]; positivity
    · exact he ⟨1,by simp [targetDim, hz]⟩
  refine ⟨x,y,hxy,(Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  exact (add_le_add hre him).trans (le_of_eq (by ring))

def dirichlet (z : ℂ) (d : ℕ) : ℝ :=
  if z.im = 0 then d else ((d+1 : ℝ)/2 - 1)

lemma dirichlet_eq (z : ℂ) (d : ℕ) :
    dirichlet z d = (d+1 : ℝ) / targetDim z - 1 := by
  unfold dirichlet targetDim
  split <;> push_cast <;> ring

theorem dirichlet_bound (z : ℂ) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 1 ≤ H →
      ∃ f : ℤ[X], f ≠ 0 ∧ f.natDegree ≤ d ∧ f.supNorm ≤ H ∧
        ‖aeval z f‖ ≤ C * H ^ (-dirichlet z d) := by
  let D := 1 + ∑ i : Fin (d+1), ‖z‖ ^ (i : ℕ)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨8 * D, by positivity, fun H hH ↦ ?_⟩
  have hp := zero_lt_one.trans_le hH
  let α := Fin (d+1) → Fin (⌊H⌋₊+1)
  let v (x : α) (i) : ℤ := (x i).val
  have hv (x i) : 0 ≤ (v x i : ℝ) ∧ (v x i : ℝ) ≤ H := by
    simp only [v, Int.cast_natCast]
    exact ⟨Nat.cast_nonneg _, (Nat.cast_le.mpr (Nat.le_of_lt_succ (x i).isLt)).trans
      (Nat.floor_le hp.le)⟩
  let f (x : α) := aeval z (ofVec (v x))
  have hr (h : z.im = 0) (x) : (f x).im = 0 := by
    have e : (z.re : ℂ) = z := by apply Complex.ext <;> simp [h]
    unfold f; rw [← e, ← ofReal_aeval, Complex.ofReal_im]
  have hf (x) : ‖f x‖ ≤ H * D := by
    rw [show f x = _ from aeval_ofVec z _]
    unfold D; rw [mul_add, mul_one, Finset.mul_sum]
    refine (norm_sum_le ..).trans ((Finset.sum_le_sum (fun i _ ↦ ?_)).trans
      (le_add_of_nonneg_left hp.le))
    rw [norm_mul, norm_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    change ‖(v x i : ℂ)‖ ≤ H
    rw [Complex.norm_intCast]
    exact (abs_of_nonneg (hv x i).1).trans_le (hv x i).2
  let a := (d+1 : ℝ) / targetDim z
  have hc : (H ^ a) ^ targetDim z < (Fintype.card α : ℝ) := by
    have h0 : 0 < targetDim z := by unfold targetDim; split <;> decide
    unfold a α
    rw [← Real.rpow_mul_natCast hp.le,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr h0.ne'),
      show (d+1 : ℝ) = (Nat.succ d : ℝ) by simp, Real.rpow_natCast, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    exact pow_lt_pow_left₀ (Nat.lt_floor_add_one H) hp.le (Nat.succ_ne_zero d)
  obtain ⟨x,y,hxy,he⟩ := close_pair_complex f z hr (by positivity) hf
    (Real.one_le_rpow hH (by unfold a; positivity)) hc
  refine ⟨ofVec (v x - v y), ?_, natDegree_ofVec_le _, ?_, ?_⟩
  · intro hz; rw [ofVec_eq_zero, sub_eq_zero] at hz
    exact hxy (funext fun i ↦ Fin.ext (Int.ofNat_inj.mp (congrFun hz i)))
  · rw [supNorm_ofVec, pi_norm_le_iff_of_nonneg hp.le]
    intro i
    rw [Pi.sub_apply, Int.norm_eq_abs, Int.cast_sub, abs_le]
    constructor <;> linarith [hv x i, hv y i]
  · rw [map_sub, map_sub, dirichlet_eq, neg_sub, Real.rpow_sub hp, Real.rpow_one]
    exact he.trans (le_of_eq (by unfold a; ring))

theorem dirichlet_minUpper {z : ℂ} (ht : Transcendental ℚ z) (d : ℕ) :
    MinUpper (mahlerCandidate z d) supNorm (mahlerError z) (dirichlet z d) := by
  obtain ⟨C,hC,h⟩ := dirichlet_bound z d
  rw [mahlerCandidate_transcendental ht]
  refine MinUpper.of_const fun w hw ↦ ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with H hH
  obtain ⟨f,hne,hd,hheight,hval⟩ := h H hH
  exact ⟨f,⟨hne,hd⟩,hheight,hval.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hH (neg_le_neg hw.le)) hC.le)⟩

theorem dirichlet_le_mahler {z : ℂ} (ht : Transcendental ℚ z) {d : ℕ} (h : 0 < dirichlet z d) :
    (dirichlet z d : EReal) ≤ mahlerExponent z d :=
  (dirichlet_minUpper ht d).le_ordinary (mahler_levels _ _)
    (fun _ hf ↦ norm_pos_iff.mpr hf.2) h

theorem mahlerType_pos {z : ℂ} (ht : Transcendental ℚ z) : 0 < mahlerType z := by
  refine lt_of_lt_of_le (EReal.coe_pos.mpr (by norm_num : (0:ℝ)<1/4)) (le_mahlerType ?_)
  filter_upwards [eventually_ge_atTop 2] with d hd
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hw : (1:ℝ)/4*d ≤ dirichlet z d := by unfold dirichlet; split <;> linarith
  exact (EReal.coe_le_coe_iff.mpr hw).trans (dirichlet_le_mahler ht (by linarith))

end OAI.NumberTheory.Transcendence.Arith

end
end
end
