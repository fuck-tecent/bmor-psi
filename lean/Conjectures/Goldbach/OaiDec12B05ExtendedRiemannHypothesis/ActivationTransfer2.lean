import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PressureMask
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ComparisonFrameExistence

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Sample.lean -/
section

/- # Evaluating pressures with the arithmetic prices

At global and local integral coefficients. The evaluation field is a common
extension of the number field (eventually, an algebraic closure), holding
all the roots needed in tag comparisons. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
open NumberField OAI.NumberTheory.Transcendence.Arith

variable {A K : Type} [Field A] [Field K] [NumberField K]

/- Cold evaluation on global integers. -/
def global (H : ColdPrice A) (i : K →+* A) : Pricing (𝓞 K) A :=
  H.pricing.comp (i.comp (algebraMap (𝓞 K) K))

variable {H : ColdPrice A} {i : K →+* A} {t : ℝ} {v : FinPlace K}

/- Sample evaluation on local integers. -/
def Sample.atWhole (p : H.Sample i t v) (ht : 0 ≤ t) : Pricing v.whole A where
  v := p.av
  price := p.price
  map := i.comp v.whole.subtype
  integral x := by
    rw [RingHom.comp_apply, p.av_map]
    exact Real.rpow_le_one (v.abv.nonneg _) (v.abv_whole_le_one x) ht

/- Sample evaluation on global integers. -/
def Sample.pricing (p : H.Sample i t v) (ht : 0 ≤ t) : Pricing (𝓞 K) A :=
  (p.atWhole ht).comp v.toWhole

end OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Sensor/Law.lean -/
section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors
open Filter Topology OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith NumberField Real

/- `U` accounts for archimedean overhead on `S`. The first-order
shift cost bound holds even with additional sensors `T` present. -/
def Charged {K A L : Type} [Field K] [NumberField K] [Field A] [Finite L]
    (S : Sensors (𝓞 K) L) (V : View Plane L) (P : Pricing (𝓞 K) A)
    (U : ℝ) : Prop :=
  ∃ h R d : S.I → ℝ, (∀ j, 0 ≤ h j) ∧ (∀ j, 0 ≤ R j) ∧
    (∀ j l, WidthLE (S.z j l) (h j)) ∧
    (∀ j, (S.tent j).ValidCut (d j)) ∧
    ∀ (T : Sensors (𝓞 K) L) (a : ℝ), 0 ≤ a →
      (S ++ T).bar V P - (S.lower (fun j => a * (h j + R j)) ++ T).bar V P ≤
      a * (U - 4 * ∑ j, exp (-R j) / d j)

/- Sensor laws used for Activation. -/
class Law : Prop where
  tendsto {R A L : Type} [CommRing R] [Field A] [Finite L] [Nonempty L]
      (S : Sensors R L) (V : View Plane L) (P : Pricing R A) :
    Tendsto (S.price V P) barFilter (𝓝 (S.bar V P))
  /- Domination of positive parts, sensor by sensor. -/
  mono {R A L : Type} [CommRing R] [Field A] [Finite L] [Nonempty L]
      (V : View Plane L) (P : Pricing R A) {S T : Sensors R L}
      (h : ∀ j, (∀ x, (S.tent j).W x ≤ 0) ∨ ∃ t, T.Has (S.z j) t ∧
        ∀ x, (S.tent j).W x ≤ max (t.W x) 0) :
    S.bar V P ≤ T.bar V P
  convex {R A L : Type} [CommRing R] [Field A] [Finite L] [Nonempty L]
      (S T : Sensors R L) (V : View Plane L) (P : Pricing R A) :
    ConvexOn ℝ (Set.Ici 0) (fun r => (S ++ T.lower (fun _ => r)).bar V P)
  exists_charged {K A L : Type} [Field K] [NumberField K] [Field A] [Finite L] [Nonempty L]
      (S : Sensors (𝓞 K) L) (V : View Plane L) (P : Pricing (𝓞 K) A) :
    ∃ U, 0 ≤ U ∧ S.Charged V P U
  /- Product formula comparison at pressure level. `B` supplies limiting
  upper bounds on the finite-place side; see above for shift and penalties. -/
  pf {K A L : Type} [Field K] [NumberField K] [Field A] [Finite L] [Nonempty L]
      {H : ColdPrice A} {i : K →+* A} (hPF : H.ProductFormulaAt i)
      {V : View Plane L} {S T : Sensors (𝓞 K) L} {U h R M c : ℝ}
      {d : T.I → ℝ} {D : Finset (FinPlace K)} {B : D → ℝ}
      (old : S.Charged V (H.global i) U)
      (hh : 0 ≤ h) (hR : 0 ≤ R)
      (hw : ∀ j l, WidthLE (T.z j l) h)
      (cut : ∀ j, (T.tent j).ValidCut (d j))
      (hm : M = ∑ v : D, v.val.place.weight)
      (hM : 0 < M) (hc : 0 < c)
      (hb : ∀ ε > 0, ∀ᶠ t in barFilter,
        ∀ (v : D) (p : H.Sample i (c / t) v) (ht : 0 ≤ c / t),
          (S ++ T).price V (p.pricing ht) t ≤ B v + ε) :
    M * (S ++ T.lower (fun _ => c / M * (h + R))).bar V (H.global i) ≤
      (∑ v : D, v.val.place.weight * B v) + c * (U + 4 * ∑ j, exp (-R) / d j)

variable [Law] {R A L : Type} [CommRing R] [Field A] [Finite L] [Nonempty L]
  (S : Sensors R L)

lemma bar_append_mono (V : View Plane L) (P : Pricing R A) {T T' : Sensors R L}
    (h : ∀ j, (∀ x, (T.tent j).W x ≤ 0) ∨ ∃ t, T'.Has (T.z j) t ∧
      ∀ x, (T.tent j).W x ≤ max (t.W x) 0) :
    (S ++ T).bar V P ≤ (S ++ T').bar V P := by
  apply Law.mono
  rintro (j | j)
  · exact .inr ⟨_, (S.has j).inl _, fun _ => le_max_left ..⟩
  rcases h j with h | ⟨_, h, h'⟩
  · exact .inl h
  · exact .inr ⟨_, h.inr _, h'⟩

lemma bar_append_le (V : View Plane L) (P : Pricing R A) {T : Sensors R L}
    (h : ∀ j x, (T.tent j).W x ≤ 0) :
    (S ++ T).bar V P ≤ S.bar V P := by
  apply Law.mono
  rintro (j | j)
  · exact .inr ⟨_, S.has j, fun _ => le_max_left ..⟩
  · exact .inl (h j)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/MaskPrice/Basic.lean -/
section

/- # Real-valuedness and basic properties of mask price

Negative profile at zero ensures real-values: upper bound by the mask law
with the read from the full label at zero, lower bound general. -/

section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing

variable {R K L α : Type} [CommRing R] [Field K] [Finite L] [Nonempty L]

lemma maskPrice_empty [Bose.Law] [Finite α] [IsEmpty α]
    (P : Pricing R K) {t : ℝ} (ht : 0 < t) (V : View Plane L)
    (M : α → Mask) (x : α → L → R) :
    P.maskPrice t V M x = P.price.center V := by
  rw [maskPrice, Bose.normPress_empty _ _ ht, (Bose.Law.at_scale P ht).press_empty,
    EReal.toReal_coe]

variable [Mask.Law] (P : Pricing R K) {t : ℝ} (ht : 0 < t)
  (V : View Plane L) {M : α → Mask} (hM : ∀ i, (M i).profile 0 < 0) (x : α → L → R)
include ht

private lemma lower [Finite α] (M : α → Mask) (x : α → L → R) :
    ↑(P.price.center V) ≤ (Bose.empty R V).normPress P t M (fun i => Signal.C (x i)) := by
  rw [← (Bose.Law.at_scale P ht).press_empty]
  exact Bose.press_le_normPress _ _ ht _ _ _

include hM

private lemma finite_aux [Finite α] :
    ((Bose.empty R V).masks M (fun i => Signal.C (x i))).press P t
      (BoseWeight.rename Sum.inl 1) ≠ ⊤ := by
  induction h : Nat.card α using Nat.strong_induction_on generalizing α with
  | ind n ih =>
    cases isEmpty_or_nonempty α with
    | inl _ =>
      rw [Bose.press_masks_empty _ _ ht, (Bose.Law.at_scale P ht).press_empty]
      simp
    | inr hα =>
      obtain ⟨i⟩ := hα
      rw [Bose.press_masks_split _ _ ht _ _ _ i, Signal.rename_C]
      apply ne_top_of_le_ne_top _ (Mask.Law.upper _ P ht _ _ (.tap (Bose.Taps.center _))
        (by simpa using hM i))
      refine EReal.add_ne_top (EReal.add_ne_top ?_ (by simp)) (by simp)
      have hlt : Nat.card {j // j ≠ i} < n := by
        rw [← h]
        exact Finite.card_subtype_lt fun hi => hi rfl
      exact ih _ hlt (M := fun j : {j // j ≠ i} => M j) (fun j => hM j) (fun j => x j) rfl

lemma coe_maskPrice [Finite α] :
    (↑(P.maskPrice t V M x) : EReal) =
      (Bose.empty R V).normPress P t M (fun i => Signal.C (x i)) := by
  refine EReal.coe_toReal ?_ ((EReal.bot_lt_coe _).trans_le (lower P ht V M x)).ne'
  rw [Bose.normPress, sub_eq_add_neg]
  exact EReal.add_ne_top (finite_aux P ht V hM x) (by simp)

lemma center_le_maskPrice [Finite α] :
    P.price.center V ≤ P.maskPrice t V M x := by
  rw [← EReal.coe_le_coe_iff, coe_maskPrice P ht V hM]
  exact lower P ht V M x

lemma press_maskBose [Fintype α] :
    (V.maskBose M x).press P t = (↑(P.maskPrice t V M x + ∑ i, (M i).dummy t) : EReal) := by
  rw [EReal.coe_add, coe_maskPrice P ht V hM, Bose.normPress_eq, EReal.sub_add_cancel, map_one]

variable {V}

lemma maskPrice_mono [Finite α] {W : View Plane L} (h : V.center ≤ W.center) :
    P.maskPrice t V M x ≤ P.maskPrice t W M x := by
  let := Fintype.ofFinite α
  have he : (V.maskBose M x).Embeds (W.maskBose M x) id :=
    Bose.embeds_setLabel (T := V.maskBose M x) (V := W) h
  have hh := (Bose.Law.at_scale P ht).press_mono he 1
  rwa [map_one, press_maskBose P ht V hM, press_maskBose P ht W hM,
    EReal.coe_le_coe_iff, add_le_add_iff_right] at hh

end OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/MaskPrice/Read.lean -/
section

/- # Reading genuine signals from a family of masks -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {R L α : Type} [CommRing R] [Finite α]
variable (V : View Plane L) (M : α → Mask) (x : α → L → R)

lemma applied_maskBose (i : α) :
    (M i).Applied (V.maskBose M x) (fun y => Sum.inr ⟨i, y⟩) (Signal.C (x i)) := by
  simpa only [Signal.rename_C] using
    (Bose.empty R V).applied_masks M (fun j => Signal.C (x j)) i

lemma read_maskBose (i : α) :
    (V.maskBose M x).Read (Signal.C (x i)) (M i).profile :=
  (V.applied_maskBose M x i).read

end OAI.NumberTheory.ExtendedRiemannHypothesis.View

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/MaskPrice/Convex.lean -/
section

/- # Mask price convexity

For positive scale `t` and a family of masks over finite labels, consider

* shifting each mask (varying its intercepts by a common additive term);
* scaling each mask by an arbitrary positive factor.

In each case price is jointly convex in these parameters while each
profile stays negative at zero. This is because the raw pressure is
convex, while the dummy pressures are affine along these variations
(constant in the first case and proportional to scale in the second).

Here we give forms convenient for sensors (shift) and probes (scaling). -/

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R K L α : Type} [CommRing R] [Field K] [Finite L]
variable [Mask.Law]

private theorem place_le [Fintype α] {X : Type} [Finite X]
    (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
    (W : Bose R L X)
    (r₁ r₂ : X → Pair) (a₁ a₂ : W.I → Pair)
    {p p₁ p₂ : ℝ} {d d₁ d₂ : α → ℝ}
    (h : W.press P t = ↑(p + ∑ i, d i))
    (h₁ : (W.place r₁ a₁).press P t = ↑(p₁ + ∑ i, d₁ i))
    (h₂ : (W.place r₂ a₂).press P t = ↑(p₂ + ∑ i, d₂ i))
    (hr : ∀ i, u • r₁ i + v • r₂ i = W.row i)
    (ha : ∀ i, u • a₁ i + v • a₂ i = W.loc i)
    (hd : ∀ i, d i = u * d₁ i + v * d₂ i) :
    p ≤ u * p₁ + v * p₂ := by
  have b := (Bose.Law.at_scale P ht).press_convex W r₁ r₂ a₁ a₂ hu hv hs 1
  rw [show u • r₁ + v • r₂ = W.row from funext hr,
      show u • a₁ + v • a₂ = W.loc from funext ha,
      show W.place W.row W.loc = W from rfl, h, h₁, h₂,
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at b
  simp_rw [hd] at b
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at b
  linarith

variable [Nonempty L] [Finite α]

/- Scaling: comparison to two other scales whose convex combination
gives the original masks. -/
theorem Pricing.maskPrice_le_scale
    (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    (V : View Plane L) {m : α → Mask} (hm : ∀ i, (m i).profile 0 < 0)
    (x : α → L → R)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
    {b c : α → ℝ} (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i)
    (h : ∀ i, u * b i + v * c i = 1) :
    P.maskPrice t V m x ≤
      u * P.maskPrice t V (fun i ↦ (m i).scale (b i) (hb i)) x +
      v * P.maskPrice t V (fun i ↦ (m i).scale (c i) (hc i)) x := by
  cases nonempty_fintype α
  let m₁ i := (m i).scale (b i) (hb i)
  let m₂ i := (m i).scale (c i) (hc i)
  have h₁ (i) : (m₁ i).profile 0 < 0 := by
    rw [Mask.scale_profile_apply]; exact mul_neg_of_pos_of_neg (hb i) (hm i)
  have h₂ (i) : (m₂ i).profile 0 < 0 := by
    rw [Mask.scale_profile_apply]; exact mul_neg_of_pos_of_neg (hc i) (hm i)
  let W₁ := V.maskBose m₁ x
  let W₂ := V.maskBose m₂ x
  refine place_le P ht hu hv hs (V.maskBose m x) W₁.row W₂.row W₁.loc W₂.loc
    (P.press_maskBose ht V hm x)
    (P.press_maskBose ht V h₁ x)
    (P.press_maskBose ht V h₂ x) ?_ ?_ ?_
  · rintro (_ | ⟨i, y⟩)
    · contradiction
    change u • (m₁ i).row y + v • (m₂ i).row y = (m i).row y
    rw [Mask.scale_row, Mask.scale_row, smul_smul, smul_smul, ← add_smul, h, one_smul]
  · rintro (_ | ⟨i, a⟩)
    · contradiction
    change u • (m₁ i).tapLoc a + v • (m₂ i).tapLoc a = (m i).tapLoc a
    rw [Mask.scale_tapLoc, Mask.scale_tapLoc, smul_smul, smul_smul, ← add_smul, h, one_smul]
  · intro i
    simp only [m₁, m₂, Mask.dummy, Mask.scale_dummyProfile, PL.smul_apply,
      MeasureTheory.integral_const_mul]
    rw [← mul_assoc, ← mul_assoc v, ← add_mul, h, one_mul]

/- Mask price is convex in per-mask intercept shifts. -/
theorem Pricing.maskPrice_shift
    (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    (V : View Plane L) (m : α → Mask) (x : α → L → R) :
    ConvexOn ℝ {c : α → ℝ | ∀ i, (m i).profile 0 + c i < 0}
      (fun c ↦ P.maskPrice t V (fun i ↦ (m i).shift (c i)) x) := by
  cases nonempty_fintype α
  let ms (c : α → ℝ) i := (m i).shift (c i)
  let S := {c : α → ℝ | ∀ i, (m i).profile 0 + c i < 0}
  have hneg {c} (hc : c ∈ S) (i) : (ms c i).profile 0 < 0 := by
    rw [Mask.shift_profile_apply]
    exact hc i
  have hS : Convex ℝ S := by
    intro b hb c hc u v hu hv hs i
    exact lt_sub_iff_add_lt'.mp <| (convex_Iio _)
      (lt_sub_iff_add_lt'.mpr (hb i)) (lt_sub_iff_add_lt'.mpr (hc i)) hu hv hs
  refine ⟨hS, ?_⟩
  intro b hb c hc u v hu hv hs
  let d := u • b + v • c
  let W₁ := V.maskBose (ms b) x
  let W₂ := V.maskBose (ms c) x
  have eqn (i : α) (a : Pair) :
      u • (a + ⟨0, b i⟩) + v • (a + ⟨0, c i⟩) = a + ⟨0, d i⟩ := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hs, one_smul]
    refine congrArg (a + ·) ?_
    apply Pair.ext <;> simp [d]
  refine place_le P ht hu hv hs (V.maskBose (ms d) x) W₁.row W₂.row W₁.loc W₂.loc
    (P.press_maskBose ht V (hneg (hS hb hc hu hv hs)) x)
    (P.press_maskBose ht V (hneg hb) x)
    (P.press_maskBose ht V (hneg hc) x) ?_ ?_ ?_
  · rintro (_ | ⟨i, y⟩)
    · contradiction
    exact eqn i ((m i).row y)
  · rintro (_ | ⟨i, a⟩)
    · contradiction
    change u • (ms b i).tapLoc a + v • (ms c i).tapLoc a = (ms d i).tapLoc a
    rw [Mask.shift_tapLoc, Mask.shift_tapLoc, Mask.shift_tapLoc]
    exact eqn ..
  · intro i
    simp only [ms, Mask.dummy, Mask.shift_dummyProfile]
    rw [← add_mul, hs, one_mul]

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Sensor/Read.lean -/
section

/- # The read of a sensor -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors

open OAI.NumberTheory.Transcendence.Tensor (Plane)

lemma Has.read {R L : Type} [CommRing R]
    {S : Sensors R L} {z : L → R} {t : Tent}
    (V : View Plane L) (h : S.Has z t) :
    (S.bose V).Read (Signal.C z) t.mask.profile := by
  obtain ⟨i, rfl, rfl⟩ := h
  exact V.read_maskBose S.masks S.z i

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Arch/Summable.lean -/
section

/- # Absolute summability for a polynomial coefficient array

Archimedean input to the activation cost estimate. Give each row (variable)
and tap (power) a budget. The hypothesis is that the polynomial defining each
tap has weighted ℓ¹ norm, at row radii given by exponentiating their budgets,
strictly less than the exponential of that tap's budget. Then all the
coefficients of all products of tap powers are summable after adjustment
for the budgets. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
open MvPolynomial Real

theorem sum_pi_le {I A B : Type*} [Fintype I] (f : I → B → ℝ)
    (hnn : ∀ i x, 0 ≤ f i x) (hf : ∀ i, Summable (f i))
    {e : A → I → B} (he : Function.Injective e) (s : Finset A) :
    ∑ x ∈ s, ∏ i, f i (e x i) ≤ ∏ i, ∑' y, f i y := by
  classical
  let t i := s.image fun x => e x i
  calc
    _ = ∑ g ∈ s.image e, ∏ i, f i (g i) := (Finset.sum_image he.injOn).symm
    _ ≤ ∑ g ∈ Fintype.piFinset t, ∏ i, f i (g i) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
        Finset.prod_nonneg fun _ _ => hnn _ _)
      intro g hg
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hg
      exact Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem _ hx
    _ = ∏ i, ∑ y ∈ t i, f i y := (Finset.prod_univ_sum t f).symm
    _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun y _ => hnn i y)
      fun i _ => (hf i).sum_le_tsum _ fun y _ => hnn i y

private theorem summable_pi_geom {I : Type*} [Fintype I] (r : I → ℝ)
    (hnn : ∀ i, 0 ≤ r i) (h : ∀ i, r i < 1) :
    Summable fun k : I →₀ ℕ => ∏ i, r i ^ (k i) :=
  summable_of_sum_le (fun _ => Finset.prod_nonneg fun i _ => pow_nonneg (hnn i) _) <|
    sum_pi_le (fun i k => r i ^ k)
      (fun i _ => pow_nonneg (hnn i) _)
      (fun i => summable_geometric_of_lt_one (hnn i) (h i)) DFunLike.coe_injective

private theorem map_prod_pow_le {I R : Type*} [CommRing R] (v : RingSeminorm R)
    (hv : v 1 ≤ 1) (s : Finset I) (t : I → R) (k : I → ℕ) :
    v (∏ i ∈ s, t i ^ k i) ≤ ∏ i ∈ s, v (t i) ^ k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty]
  | @insert i s h ih =>
    rw [Finset.prod_insert h, Finset.prod_insert h]
    exact (map_mul_le_mul v _ _).trans (mul_le_mul (map_pow_le_pow' hv _ _) ih
      (apply_nonneg v _) (pow_nonneg (apply_nonneg v _) _))

variable {X I R : Type*} [Fintype X] [Fintype I] [CommRing R]

open scoped NNReal

/- The exponential radius of a budget. -/
noncomputable def radius (x : ℝ) : ℝ≥0 := ⟨exp x, exp_nonneg _⟩

private theorem hasSum_weighted (v : MulRingNorm R) (a : X → ℝ)
    (p : MvPolynomial X R) :
    HasSum (fun d => v (p.coeff d) * exp (∑ x, d x * a x)) (l1 v (radius ∘ a) p) := by
  have rwgt (d : X →₀ ℕ) :
      radiusWeight (radius ∘ a) d = exp (∑ x, d x * a x) := by
    rw [radiusWeight, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), exp_sum]
    simp_rw [exp_nat_mul]
    rfl
  simp_rw [l1_apply, rwgt]
  refine hasSum_sum_of_ne_finset_zero fun d hd => ?_
  have : p.coeff d = 0 := not_not.mp (mt mem_support_iff.mpr hd)
  rw [this, map_zero, zero_mul]

/- Summability after damping by a linear function of degrees. -/
theorem summable_weighted (v : MulRingNorm R) (a : X → ℝ) (b : I → ℝ)
    (t : I → MvPolynomial X R) (ht : ∀ i, l1 v (radius ∘ a) (t i) < exp (b i)) :
    Summable fun d : (X →₀ ℕ) × (I →₀ ℕ) =>
      v ((∏ i, t i ^ d.2 i).coeff d.1) *
        exp (-((∑ i, d.2 i * b i) - ∑ x, d.1 x * a x)) := by
  let p (k : I →₀ ℕ) := ∏ i, t i ^ k i
  let damp (k : I →₀ ℕ) := ∏ i, exp (-b i) ^ k i
  apply (Equiv.summable_iff (Equiv.prodComm ..)).mp
  have expr (k : I →₀ ℕ) (d : X →₀ ℕ) :
      exp (-((∑ i, k i * b i) - ∑ x, d x * a x)) =
        exp (∑ x, d x * a x) * damp k := by
    unfold damp
    rw [neg_sub, sub_eq_add_neg, exp_add, ← Finset.sum_neg_distrib]
    simp_rw [exp_sum, ← mul_neg, exp_nat_mul]
  simp only [Function.comp_def, Equiv.prodComm_apply, Prod.snd_swap, Prod.fst_swap,
    expr, ← mul_assoc]
  let n := l1 v (radius ∘ a)
  have hn : n 1 ≤ 1 := by simp [n]
  have hdamp (k) : 0 ≤ damp k := Finset.prod_nonneg fun _ _ => pow_nonneg (exp_nonneg _) _
  have hs (k) := (hasSum_weighted v a (p k)).mul_right (damp k)
  rw [summable_prod_of_nonneg (fun _ => mul_nonneg
    (mul_nonneg (apply_nonneg v _) (exp_nonneg _)) (hdamp _))]
  refine ⟨fun k => (hs k).summable, ?_⟩
  change Summable fun k : I →₀ ℕ => ∑' d, v ((p k).coeff d) * _ * damp k
  simp_rw [fun k => (hs k).tsum_eq]
  have geo := summable_pi_geom (fun i => n (t i) * exp (-b i))
    (fun _ => mul_nonneg (apply_nonneg n _) (exp_nonneg _))
    (fun i => by
      rw [exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]
      exact ht i)
  refine geo.of_nonneg_of_le (fun _ => mul_nonneg (apply_nonneg n _) (hdamp _)) fun k => ?_
  simp_rw [mul_pow, Finset.prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right (map_prod_pow_le n hn _ t k) (hdamp k)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Arch/Word.lean -/
section

/- # Archimedean growth of sectors

If coefficients become absolutely summable after a linear degree penalty,
there is an archimedean estimate for every sector with that same penalty and
an additive constant per copy. -/

section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField Real OAI.NumberTheory.Transcendence Arith

variable {K : Type} [Field K] [NumberField K]

namespace Price

/- Control the archimedean norm using the ℓ¹ norm at each infinite place. -/
theorem arch_le_of_sum_le_exp {X : Type} [Fintype X] {T : X → K}
    (hT : T ≠ 0) {A : ℝ} (h : ∀ v : InfinitePlace K, ∑ x, v (T x) ≤ exp A) :
    arch T ≤ A := by
  calc
    _ ≤ ∑ v : InfinitePlace K, (Place.inf v).weight * A := Finset.sum_le_sum fun v _ => by
      gcongr
      · exact (Place.inf v).weight_pos.le
      rw [Real.log_le_iff_le_exp (archEu_pos v hT), archEu, finsum_eq_sum_of_fintype]
      apply le_trans _ (h v)
      exact sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => v.val.nonneg _,
        Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => v.val.nonneg _⟩
    _ = A := by rw [← Finset.sum_mul, Place.sum_weight_inf, one_mul]

end Price

namespace Activation.Arch

/- Uniform arch estimate for tuples (injectively indexed by words) whose
entries are products and whose costs add. -/
theorem arch_words {B : Type} (f : B → K) (cost : B → ℝ)
    (hs : ∀ v : InfinitePlace K, Summable fun b => v (f b) * exp (-cost b)) :
    ∃ C : ℝ, ∀ (n : ℕ) {X : Type} [Finite X] (e : X → Fin n → B),
      Function.Injective e → ∀ d : ℝ, (∀ x, ∑ i, cost (e x i) = d) →
      ∀ T : X → K, (∀ x, T x = ∏ i, f (e x i)) → T ≠ 0 →
        Price.arch T ≤ n * C + d := by
  let F (v : InfinitePlace K) (b : B) := v (f b) * exp (-cost b)
  obtain ⟨C, hC⟩ := Set.finite_range (fun v => ∑' b, F v b) |>.bddAbove
  refine ⟨C, ?_⟩
  intro n X _ e he d hd T hT hn
  let := Fintype.ofFinite X
  apply Price.arch_le_of_sum_le_exp hn
  intro v
  have nn (b) : 0 ≤ F v b := mul_nonneg (v.val.nonneg _) (exp_nonneg _)
  rw [exp_add, ← div_le_iff₀ (exp_pos d), div_eq_mul_inv, ← exp_neg]
  calc
    _ = ∑ x, ∏ i, F v (e x i) := by
      simp_rw [F, Finset.prod_mul_distrib, ← map_prod, ← exp_sum, Finset.sum_neg_distrib,
        hd, Finset.sum_mul, hT]
    _ ≤ ∏ _i : Fin n, ∑' b, F v b := sum_pi_le _ (fun _ => nn) (fun _ => hs v) he _
    _ ≤ exp (n * C) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, exp_nat_mul]
      exact pow_le_pow_left₀ (tsum_nonneg nn)
        ((hC (Set.mem_range_self v)).trans ((le_add_of_nonneg_right zero_le_one).trans
          (add_one_le_exp C))) _

end Activation.Arch
end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Arch/ProductFormula.lean -/
section

/- # Product formula comparison of pressures

Shift the score of a graded array down (or up, depending on sign)
proportionally to a weight making the coefficients absolutely summable.
Then compare the new cold pressure and the old pressure at a finite family
of thermal places. As in ERH §11.3, apply the arithmetic price comparison
to a single common sector. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch

open NumberField OAI.NumberTheory.Transcendence Arith Tensor

variable {K A : Type} [Field K] [NumberField K] [Field A]

section View
variable {X : Type} {V : View Plane X}

/- Product formula applies also to sparse layouts described by separating views. -/
theorem pf_view {H : ColdPrice A} {i : K →+* A} (pf : H.ProductFormulaAt i)
    [Finite X] (sep : V.Separates)
    {T : X → K} (hne : T ≠ 0) (hint : ∀ x, IsIntegral ℤ (T x))
    (s : Finset (FinPlace K)) {τ : ℝ} (hτ : 0 < τ) :
    ∃ P : ∀ v : s, H.Sample i τ v,
      0 ≤ (∑ v : s, v.val.place.weight *
        (((P v).price.cost V (i ∘ T)).unbotD 0 - (H.cost V (i ∘ T)).unbotD 0)) +
        τ * Price.arch T := by
  have ne : V.expand T ≠ 0 := (sep.expand_eq_zero T).not.mpr hne
  have int : ∀ y, IsIntegral ℤ (V.expand T y) := by
    intro y
    by_cases hy : y ∈ Set.range V.encode
    · obtain ⟨x, rfl⟩ := hy
      rw [sep.expand_encode T]
      exact hint x
    · rw [V.expand_of_notMem T hy]
      exact isIntegral_zero
  have arch : Price.arch T = Price.arch (V.expand T) := by
    unfold Price.arch Price.archEu
    let := Fintype.ofFinite X
    let := Fintype.ofFinite V.Space
    refine Finset.sum_congr rfl fun v _ =>
      congrArg (fun x => (Place.inf v).weight * Real.log (Real.sqrt x)) ?_
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    exact Fintype.sum_of_injective V.encode sep.injective _ _
      (fun y hy => by simp [V.expand_of_notMem T hy]) (fun x => by rw [sep.expand_encode T])
  unfold Price.cost
  rw [V.expand_hom i T, arch]
  exact pf V.layout ne int s hτ

end View

open Graded
variable {L X I : Type} [Finite L] [Finite X] [Finite I]

private theorem pf_arithmetic {V : Type} [Fintype V]
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (M : ℝ) (hM : M = ∑ v, w v)
    (n : ℝ) (hn : 0 < n) (C c arch τ : ℝ)
    (hτ : 0 ≤ τ) (harch : arch ≤ n * C + c)
    (cost neg pos negPrice : ℝ) (thermal posPrice : V → ℝ)
    (hpf : 0 ≤ (∑ v, w v * (thermal v - cost)) + τ * arch)
    (hneg : M * (n * negPrice) ≤ M * (cost + neg) + τ * n)
    (hsco : M * (pos - neg) = τ * c)
    (hprice : ∀ v, (thermal v + pos) / n ≤ posPrice v) :
    M * negPrice ≤ (∑ v, w v * posPrice v) + τ * (C + 1) := by
  apply le_of_mul_le_mul_left _ hn
  have hp : ∑ v, w v * thermal v + M * pos ≤ n * ∑ v, w v * posPrice v := by
    rw [hM, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← mul_add, mul_comm n, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hn).mp (hprice v)) (hw v)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hM] at hpf
  linarith [mul_le_mul_of_nonneg_left harch hτ]

/- Product formula estimate on a graded array. Here `neg` and `pos` are the
systems with and without the score adjustment respectively; `budget` is the
absolute-summability penalty. `r` is the (assumed real) cold pressure;
`q` is the (assumed real) family of pressures for thermal samples. -/
theorem pf_pressure {H : ColdPrice A} {i : K →+* A}
    (pf : H.ProductFormulaAt i)
    (a : L → Deg X I → 𝓞 K) (budget : Deg X I →+ ℝ)
    (hs : ∀ v : InfinitePlace K, Summable fun p : L × Deg X I =>
      v (a p.1 p.2) * Real.exp (-budget p.2)) :
    ∃ C : ℝ, ∀ (s : Finset (FinPlace K)) (M τ : ℝ) (_ : M = ∑ v : s, v.val.place.weight)
      (_ : 0 < M) (_ : 0 < τ)
      (neg pos : Graded A L X I)
      (_ : ∀ n d, neg.sectorView n d = pos.sectorView n d)
      (_ : neg.coeff = fun l d => i (a l d))
      (_ : pos.coeff = fun l d => i (a l d))
      (_ : ∀ d, M * (pos.score d - neg.score d) = τ * budget d)
      (r : ℝ) (q : ∀ v : s, H.Sample i τ v → ℝ)
      (_ : neg.pressure H.toPrice = r)
      (_ : ∀ v P, pos.pressure (P : H.Sample i τ v.val).price = q v P),
      ∃ P : ∀ v : s, H.Sample i τ v,
        M * r ≤ (∑ v, v.val.place.weight * q v (P v)) + τ * C := by
  obtain ⟨C, hC⟩ := arch_words (fun p : L × Deg X I => (a p.1 p.2 : K)) (fun p => budget p.2) hs
  refine ⟨C + 1, ?_⟩
  intro s M τ hm hM hτ neg pos view cn cp score r q hr hq
  -- One sector close to the optimum at the adjusted score
  obtain ⟨n, hn, d, ne, near⟩ :=
    (neg.lt_pressure_iff (p := H.toPrice) (e := ((r - τ / M : ℝ) : EReal))).mp <| by
      rw [hr]
      exact EReal.coe_lt_coe_iff.mpr (sub_lt_self _ (div_pos hτ hM))
  rw [EReal.coe_lt_coe_iff] at near
  have same : pos.sector n d = neg.sector n d := by funext; simp only [sector, cn, cp]
  -- Lift this sector to an integral tensor over the number field
  let T (x : (Fin n → L) × Word n d) : K := ∏ j, (a (x.1 j) (x.2 j) : K)
  have map : i ∘ T = neg.sector n d := by
    funext
    simp only [Function.comp_apply, T, map_prod, sector, cn]
  have ne' : T ≠ 0 := fun h => ne (by rw [← map, h]; ext; simp)
  have int (x) : IsIntegral ℤ (T x) :=
    show T x ∈ (integralClosure ℤ K) from
      prod_mem fun j _ => (a (x.1 j) (x.2 j)).property
  have harch : Price.arch T ≤ n * C + budget d := by
    refine hC n (fun (x : (Fin n → L) × Word n d) j => (x.1 j, x.2 j)) ?_ _ ?_ T (fun _ => rfl) ne'
    · intro x y h
      exact Prod.ext (funext fun j => congrArg Prod.fst (congrFun h j))
        (Word.ext fun j => congrArg Prod.snd (congrFun h j))
    · intro x
      simp only [← map_sum, Word.sum_eq]
  -- Samples may depend on the near-optimal sector
  obtain ⟨P, hP⟩ := pf_view pf (neg.sectorView_separates n d) ne' int s hτ
  rw [map] at hP
  have n_pos : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨P, pf_arithmetic (fun v : s => v.val.place.weight) (fun v => v.val.place.weight_pos.le)
    M hm n n_pos C _ _ _ hτ.le harch ((neg.cost H.toPrice n d).unbotD 0) _ _ _
    (fun v => (neg.cost (P v).price n d).unbotD 0) _ hP ?_ (score d) ?_⟩
  · rw [rate, sub_lt_iff_lt_add, div_add_div _ _ n_pos.ne' hM.ne',
      lt_div_iff₀ (mul_pos n_pos hM)] at near
    linarith
  · intro v
    have h := pos.rate_le_pressure (P v).price hn (same.symm ▸ ne)
    simpa only [hq, rate, Graded.cost, same, ← view, EReal.coe_le_coe_iff] using h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Arch/Bose.lean -/
section

/- # Product formula on a Bose system with budgets for the rows and taps

As an archimedean growth hypothesis we use weighted ℓ¹ bounds just on the
finitely many tap polynomials. The absolute summability lemma then lets us
use the product formula at pressure level. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch

open Graded NumberField OAI.NumberTheory.Transcendence Arith

variable {K A L X : Type} [Field K] [Field A]

/- Absolute value on integral coefficients. -/
def normIntegral (v : InfinitePlace K) : MulRingNorm (𝓞 K) :=
  MulRingNorm.mulRingNormEquivAbsoluteValue.symm
    (v.val.comp RingOfIntegers.coe_injective)

variable (T : Bose (𝓞 K) L X) (a : X → ℝ) (b : T.I → ℝ)

/- Dampen intercepts proportionally to budgets. -/
def damp (c : ℝ) : Bose (𝓞 K) L X :=
  T.place (fun x => ⟨(T.row x).site, (T.row x).b - c * a x⟩)
    (fun i => ⟨(T.loc i).site, (T.loc i).b - c * b i⟩)

private def budget : Deg X T.I →+ ℝ :=
  (T.place (fun x => ⟨0, a x⟩) (fun i => ⟨0, b i⟩)).score 1

private theorem score_apply (d : Deg X T.I) (t : ℝ) :
    T.score t d =
      (d.2.sum (fun i n => n * (T.loc i).b) - d.1.sum (fun x n => n * (T.row x).b)) / t := rfl

private theorem score_damp (d : Deg X T.I) (c t : ℝ) :
    T.score t d - (damp T a b c).score t d = (c * budget T a b d) / t := by
  unfold budget
  erw [score_apply, score_apply, score_apply, div_one, ← sub_div]
  simp only [damp, Bose.place]
  congr 1
  simp_rw [mul_sub, mul_left_comm _ c, Finsupp.sum_sub, ← Finsupp.mul_sum]
  abel

variable [Finite L] [Finite X]

private theorem summable
    (h : ∀ v i l, MvPolynomial.l1 (normIntegral v) (radius ∘ a) (T.tap i l) < Real.exp (b i))
    (v : InfinitePlace K) :
    Summable (fun p : L × Deg X T.I =>
      v ((T.graded 1 1).coeff p.1 p.2) * Real.exp (-budget T a b p.2)) := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite T.I
  let := Fintype.ofFinite L
  refine (summable_prod_of_nonneg ?_).mpr ⟨fun l => ?_, (hasSum_fintype _).summable⟩
  · exact fun _ => mul_nonneg (v.val.nonneg _) (Real.exp_nonneg _)
  have H := summable_weighted (normIntegral v) a b (fun i => T.tap i l) (fun i => h v i l)
  have formula (d : Deg X T.I) :
      budget T a b d = (∑ i, d.2 i * b i) - ∑ x, d.1 x * a x := by
    unfold budget
    erw [score_apply, div_one]
    simp only [Bose.place]
    rw [Finsupp.sum_fintype, Finsupp.sum_fintype] <;> simp
  simp_rw [formula, Bose.graded_coeff, Pi.one_apply, one_mul, MvPolynomial.coeff_coe,
    Bose.powers, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finset.prod_apply, Pi.pow_apply]
  exact H

variable [NumberField K]

/- Product formula estimate for a Bose system over algebraic integers satisfying weighted ℓ¹ budgets.

Here `M` is total weight of `s`, `c` the damping factor, `t` the scale converting
displayed intercepts to score units (by division), and `τ = M * c / t` the
thermal parameter. `r` and `q` should be (real) pressure in each case.

The conclusion is at the level of raw pressure: in the sensors application
this still includes the dummy terms. We will subtract these using that they
are insensitive to the common shift within a sensor. -/
theorem pf_bose
    (h : ∀ v j l, MvPolynomial.l1 (normIntegral v) (radius ∘ a) (T.tap j l) < Real.exp (b j))
    {H : ColdPrice A} {i : K →+* A} (pf : H.ProductFormulaAt i) :
    let f := i.comp (algebraMap (𝓞 K) K)
    ∃ C : ℝ, ∀ (s : Finset (FinPlace K)) (M c t τ : ℝ),
      M = ∑ v : s, v.val.place.weight → 0 < M →
      τ = M * c / t → 0 < τ →
      ∀ (r : ℝ) (q : ∀ v : s, H.Sample i τ v → ℝ),
      (((damp T a b c).map f).graded t 1).pressure H.toPrice = r →
      (∀ v P, ((T.map f).graded t 1).pressure (P : H.Sample i τ v.val).price = q v P) →
      ∃ P : ∀ v : s, H.Sample i τ v,
        M * r ≤ (∑ v, v.val.place.weight * q v (P v)) + τ * C := by
  intro f
  obtain ⟨C, hC⟩ := pf_pressure pf _ _ (summable T a b h)
  refine ⟨C, ?_⟩
  intro s M c t τ hm hM hτ hτ' r q hr hq
  have coeff : ((T.map f).graded t 1).coeff =
      fun l d => f ((T.graded 1 1).coeff l d) := by
    funext l d
    have := T.graded_map_coeff t f 1 l d
    rw [map_one] at this
    exact this
  exact hC s M τ hm hM hτ'
    (((damp T a b c).map f).graded t 1)
    ((T.map f).graded t 1)
    (fun _ _ => rfl)
    coeff coeff
    (fun d => by
      change M * (T.score t d - (damp T a b c).score t d) = _
      rw [score_damp, hτ]
      ring)
    r q hr hq

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Gain/VTag.lean -/
section

/- # Virtual tags

A `VTag` is a certificate obtainable after some sequence of cheap mask steps.
It should remain obtainable even when starting at an arbitrary extended system;
this way we'll be able to concatenate the paths required for several certificates. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

variable {R L X Y : Type} [CommRing R]

/- A tag for the signal on labels `z`, obtainable virtually with a profile satisfying
`req` (typically a lower bound on a specified region). -/
def VTag (T : Bose R L X) (p n : ℕ) (z : L → R) (req : PL → Prop) : Prop :=
  ∀ {Y : Type} [Finite Y] {U : Bose R L Y} {e : X → Y}, T.Embeds U e →
    ∀ {ε : ℝ}, 0 < ε →
      ∃ (Z : Type) (V : Bose R L Z) (d : Y → Z),
        U.Path V d ε ∧ ∃ g, V.Tag p n (Signal.C z) g ∧ req g

variable {T : Bose R L X} {U : Bose R L Y} {p n : ℕ} {z : L → R} {req : PL → Prop}

lemma Embeds.vtag {e : X → Y} (he : T.Embeds U e) (hz : T.VTag p n z req) :
    U.VTag p n z req :=
  fun he' _ hε => hz (he.trans he') hε

lemma VTag.mono (hz : T.VTag p n z req) {req' : PL → Prop} (h : ∀ g, req g → req' g) :
    T.VTag p n z req' := by
  intro _ _ _ _ he _ hε
  obtain ⟨Z, V, d, hp, g, ht, hr⟩ := hz he hε
  exact ⟨Z, V, d, hp, g, ht, h g hr⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Gain/Statement.lean -/
section

/- # The activation bound

This interface plays the role of r:activation, r:consequence and r:budgetB in
the proof of ERH's main theorem.

We bound the cost of adding a family `T` of new sensors. The hypothesis is a
local availability of gains at finite places (weighted by place weights and
the local lowering unit without the thermal factor). The willing places needn't
be the same across a sensor's positive window. Instead of stating an intermediary
derivative bound at every differentiability point as in r:activation, we assume
a robust gain condition and perform both the bend and differentiation internally.
Unlike the general form of r:budgetB we only need to compare to the zero profile. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

open NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes

/- Available gain at each horizontal coordinate in the window of a sensor.

The virtual tag required for any willing place must work on a small horizontal
neighborhood and with some slack. Both the radius and slack are positive and
uniform for the sensor. -/
def Gains {K L : Type} [Field K] [NumberField K]
    (S : Sensors (𝓞 K) L) (V : View Plane L) (z : L → 𝓞 K) (t : Tent)
    (d u goal : ℝ) : Prop :=
  ∃ ρ, 0 < ρ ∧ ∃ δ, 0 < δ ∧
    ∀ s ∈ Set.Icc d u,
    ∃ (D : Finset (FinPlace K)) (n : FinPlace K → ℕ),
      goal ≤ (∑ v ∈ D, v.place.weight * (n v * dLog v.resPrime)) ∧
      ∀ v ∈ D, n v ≤ v.resPrime.val ∧
        ((S.map v.toWhole).bose V).VTag v.resPrime.val (n v) (v.toWhole ∘ z)
          (fun g => ∀ P : Plane, P 0 ∈ Set.Icc d u → |Real.log (P 0) - Real.log s| ≤ ρ →
            t.W (P 0) + δ ≤ g P)

/- Activation bound from uniform surplus over an archimedean height bound `h`. -/
class Law : Prop where
  activation {K A L : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
      [Finite L] [Nonempty L] {H : ColdPrice A} {i : K →+* A} (hPF : H.ProductFormulaAt i)
      {V : View Plane L} {S T : Sensors (𝓞 K) L} {U h r peak : ℝ} {d u : T.I → ℝ}
      (old : S.Charged V (H.global i) U)
      (hU : 0 ≤ U) (hh : 0 ≤ h) (hr : 0 < r) (hp : 0 < peak)
      (hw : ∀ j l, WidthLE (T.z j l) h)
      (window : ∀ j, (T.tent j).Window (d j) (u j) peak)
      (gain : ∀ j, Gains S V (T.z j) (T.tent j) (d j) (u j) (h + r)) :
    (r / 2) * ((S ++ T).bar V (H.global i) - S.bar V (H.global i)) ≤
      peak * (U + 4 * Real.exp (-(r / 2)) * ∑ j, 1 / d j)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Gain/Thermal.lean -/
section

/- # Thermal-vs-cold step: interface in the proof of activation

We isolate this statement to keep the differentiation argument independent
of the virtual-path and local comparison machinery. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

open NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes Filter

/- A cover of the strict loss by virtual tags.

The choices are a finite family, each promising a tag profile satisfying a
requirement. At each point of strict loss there must be a choice whose profile
will cover the plus profile with a positive margin, and whose tag pays for the
loss at the `c` in question. -/
def Covered {K L : Type} [Field K] [NumberField K] (S : Sensors (𝓞 K) L)
    (V : View Plane L) (v : FinPlace K) (c : ℝ)
    (z : L → 𝓞 K) (plus minus : Tent) : Prop :=
  ∃ α : Type, Finite α ∧
    ∃ (n : α → ℕ) (req : α → PL → Prop) (δ : ℝ), 0 < δ ∧
      (∀ a, n a ≤ v.resPrime.val ∧
        ((S.map v.toWhole).bose V).VTag v.resPrime.val (n a) (v.toWhole ∘ z) (req a)) ∧
      ∀ P : Plane, max 0 (minus.W (P 0)) < plus.W (P 0) → ∃ a,
        plus.W (P 0) ≤ max 0 (minus.W (P 0)) + c * (n a * dLog v.resPrime) ∧
        ∀ g, req a g → plus.W (P 0) + δ ≤ g P

/- If changes in all new sensors can be funded, compare thermal cost of the
originals to cold cost of the modified family, including previous sensors `S`. -/
def Thermal : Prop :=
  ∀ {K A L : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
    [Finite L] [Nonempty L] (H : ColdPrice A) (i : K →+* A) (V : View Plane L)
    (S T : Sensors (𝓞 K) L) (minus : T.I → Tent) (v : FinPlace K) {c : ℝ} (_ : 0 < c),
    (∀ j, Covered S V v c (T.z j) (T.tent j) (minus j)) →
    ∀ ε > 0, ∀ᶠ t in barFilter, ∀ (p : H.Sample i (c / t) v) (ht : 0 ≤ c / t),
      (S ++ T).price V (p.pricing ht) t ≤
        (S ++ { T with tent := minus }).bar V (H.global i) + ε

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Gain/PathPressure.lean -/
section

/- # Pressure cost of paths

Path steps (auxiliary masks), even in the presence of some parallel masks,
increase pressure by at least their dummy, at most their dummy plus their fee.
The dummy is shared across prices. This lets us compare pressures in the extended
system instead of the original, up to the path cost. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Path

/- ### Gap arithmetic -/

private def Gap (d ε : ℝ) (a b : EReal) : Prop :=
  a + ↑d ≤ b ∧ b ≤ a + ↑d + ↑ε

private lemma Gap.refl {ε : ℝ} (h : 0 ≤ ε) (a : EReal) : Gap 0 ε a a := by
  rw [Gap, EReal.coe_zero, add_zero]
  exact ⟨le_rfl, le_add_of_nonneg_right (by exact_mod_cast h)⟩

private lemma Gap.trans {d ε d' ε' : ℝ} {a b c : EReal}
    (h : Gap d ε a b) (h' : Gap d' ε' b c) :
    Gap (d + d') (ε + ε') a c := by
  rw [Gap, EReal.coe_add, EReal.coe_add, ← add_assoc]
  refine ⟨(add_le_add_left h.1 _).trans h'.1, h'.2.trans ?_⟩
  exact (add_le_add_left (add_le_add_left h.2 _) _).trans_eq (by ac_rfl)

private lemma Gap.sub {d ε : ℝ} {a b : EReal}
    (h : Gap d ε a b) (c : EReal) :
    Gap d ε (a - c) (b - c) := by
  rw [Gap, sub_eq_add_neg, sub_eq_add_neg, add_right_comm a, add_right_comm (a + _)]
  exact ⟨add_le_add_left h.1 _, add_le_add_left h.2 _⟩

private lemma Gap.compare {d ε : ℝ} {a b a' b' C : EReal}
    (h : Gap d ε a b) (h' : Gap d ε a' b') (hb : b ≤ b' + C) :
    a ≤ a' + (↑ε + C) := by
  have : a + (d : EReal) ≤ a' + (↑ε + C) + (d : EReal) :=
    h.1.trans (hb.trans ((add_le_add_left h'.2 _).trans_eq (by ac_rfl)))
  simpa only [EReal.add_sub_cancel_right] using EReal.sub_le_of_le_add this

/- ### Uniform cost -/

variable {R L X Y : Type} [CommRing R] [Finite L]
variable {K : Type} [Field K]

/- Step cost sandwich. -/
private lemma mask_bound [Mask.Law] [Finite X] (T : Bose R L X) (P : Pricing R K)
    {t : ℝ} (ht : 0 < t) (M : Mask) {z : Signal R L X} {g : PL} {ε : ℝ}
    (hr : T.Read z g) (h : M.profile 0 < g 0)
    (bound : ∫ x, (M.profile x - g x)⁺ ∂bose t ≤ ε) :
    Gap (M.dummy t) ε (T.press P t) ((T.mask M z).press P t) := by
  have lo := Mask.Law.lower T P ht 1 M z
  have hi := Mask.Law.upper T P ht 1 M hr h
  rw [map_one] at lo hi
  exact ⟨lo, hi.trans (add_le_add_right (EReal.coe_le_coe_iff.mpr bound) _)⟩

private lemma uniform [Mask.Law] [hx : Finite X] [hy : Finite Y]
    {t : ℝ} (ht : 0 < t) {T : Bose R L X} {U : Bose R L Y}
    {e : X → Y} {ε : ℝ} (path : T.Path U e ε) :
    ∃ d, ∀ {K : Type} [Field K] (P : Pricing R K),
      Gap d ε (T.press P t) (U.press P t) ∧
      ∀ {α : Type} [Finite α] (M : α → Mask) (x : α → Signal R L X),
        Gap d ε (T.normPress P t M x)
          (U.normPress P t M (fun i => Signal.rename e (x i))) := by
  revert hx hy
  induction path with
  | refl _ h =>
    intro _ _
    refine ⟨0, fun P => ⟨.refl h _, fun M x => ?_⟩⟩
    simp only [Signal.rename_id]
    exact .refl h _
  | @mask X T M z g ε hr h hb =>
    intro _ _
    refine ⟨M.dummy t, fun P => ⟨mask_bound T P ht M hr h (hb t ht), fun N x => ?_⟩⟩
    have hc := T.press_masks_mask_comm P ht 1 N x M z
    simp only [map_one] at hc
    simp only [normPress, map_one, ← hc]
    exact (mask_bound _ P ht M ((T.embeds_masks N x).read hr) h (hb t ht)).sub _
  | trans path _ ih ih' =>
    intro _ _
    have := path.finite
    obtain ⟨d, hd⟩ := ih
    obtain ⟨d', hd'⟩ := ih'
    refine ⟨d + d', fun P => ⟨(hd P).1.trans (hd' P).1, fun M x => ?_⟩⟩
    simp_rw [← Signal.rename_rename]
    exact ((hd P).2 M x).trans ((hd' P).2 M _)

variable [Mask.Law] [Finite X] [Finite Y] {α : Type} [Finite α]
  {T : Bose R L X} {U : Bose R L Y} {e : X → Y} {ε t : ℝ}

/- To bound the cost of a mask family, it suffices to bound the cost after a path of
auxiliary steps and add the path cost. -/
lemma normPress_le (path : T.Path U e ε) (ht : 0 < t)
    {P : Pricing R K} {M : α → Mask} {x : α → Signal R L X} {C : EReal}
    (h : U.normPress P t M (fun i => Signal.rename e (x i)) ≤ U.press P t + C) :
    T.normPress P t M x ≤ T.press P t + (↑ε + C) := by
  obtain ⟨d, hd⟩ := uniform ht path
  exact ((hd P).2 M x).compare (hd P).1 h

/- Likewise comparing two prices and two mask families. -/
lemma compare (path : T.Path U e ε) (ht : 0 < t)
    {P Q : Pricing R K} {M N : α → Mask} {x : α → Signal R L X} {C : EReal}
    (h : U.normPress P t M (fun i => Signal.rename e (x i)) ≤
      U.normPress Q t N (fun i => Signal.rename e (x i)) + C) :
    T.normPress P t M x ≤ T.normPress Q t N x + (↑ε + C) := by
  obtain ⟨d, hd⟩ := uniform ht path
  exact ((hd P).2 M x).compare ((hd Q).2 N x) h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Path

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Gain/VTagLift.lean -/
section

/- # Concatenating virtual programs -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

variable {R L X : Type} [CommRing R]
variable {T : Bose R L X} {p : ℕ}

lemma VTag.of_tag {n : ℕ} {z : L → R} {req : PL → Prop} {g : PL}
    (ht : T.Tag p n (Signal.C z) g) (hr : req g) :
    T.VTag p n z req := by
  intro Y _ U e he _ hε
  exact ⟨Y, U, id, .refl U hε.le, g, by simpa using he.tag ht, hr⟩

/- Realize a finite family of virtual tags simultaneously. -/
lemma VTag.realize [Finite X] {ι : Type} [Finite ι]
    {n : ι → ℕ} {z : ι → L → R} {req : ι → PL → Prop}
    (hv : ∀ i, T.VTag p (n i) (z i) (req i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Y : Type) (U : Bose R L Y) (e : X → Y),
      T.Path U e ε ∧ ∀ i, ∃ g, U.Tag p (n i) (Signal.C (z i)) g ∧ req i g := by
  classical
  suffices ∀ s : Finset ι, ∃ (Y : Type) (U : Bose R L Y) (e : X → Y),
      T.Path U e ε ∧ ∀ i ∈ s, ∃ g, U.Tag p (n i) (Signal.C (z i)) g ∧ req i g by
    let fin := Fintype.ofFinite ι
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on generalizing ε with
  | empty => exact ⟨X, T, id, .refl T hε.le, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨Y, U, e, hpath, htags⟩ := ih (half_pos hε)
    have := hpath.finite
    obtain ⟨Z, V, d, hpath', htag⟩ := hv i hpath.embeds (half_pos hε)
    refine ⟨Z, V, d ∘ e, (hpath.trans hpath').mono (add_halves ε).le, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact htag
    · obtain ⟨g, ht, hr⟩ := htags j hj
      exact ⟨g, by simpa using hpath'.embeds.tag ht, hr⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Gain/Variation.lean -/
section

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

open Filter MeasureTheory Set
open scoped NNReal Topology

variable {ι : Type}

/- `C x t` denotes `B` with all facets lowered by `t`, agreeing in the perturbation region Ω.
This is convex for lowering arbitrarily far, including outside that region. -/
structure Lowering (Ω : Set (ι → ℝ)) (B : (ι → ℝ) → ℝ) (C : (ι → ℝ) → ℝ → ℝ) : Prop where
  mono : MonotoneOn B Ω
  convex (x) (hx : x ∈ Ω) : ConvexOn ℝ (Ici 0) (C x)
  agrees {x y} {t : ℝ} (hx : x ∈ Ω) (hy : y ∈ Ω) (ht : 0 ≤ t)
    (hxy : ∀ i, y i = x i - t) : C x t = B y

variable {Ω : Set (ι → ℝ)} {B : (ι → ℝ) → ℝ} {C : (ι → ℝ) → ℝ → ℝ}

section

variable [Fintype ι]

private lemma entry_le_norm (x : ι → ℝ) (i : ι) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i

/- Monotonicity and diagonal convexity imply local Lipschitzness. -/
private lemma lipschitz (h : Lowering Ω B C) {r : ℝ} (hr : 0 < r)
    (hΩ : {x | ‖x‖ ≤ 4 * r} ⊆ Ω) :
    ∃ K, LipschitzOnWith K B (Metric.ball 0 r) := by
  let hi : ι → ℝ := fun _ => 4 * r
  let lo : ι → ℝ := fun _ => -(4 * r)
  have hn : 0 ≤ 4 * r := by positivity
  have hhi : hi ∈ Ω := hΩ ((pi_norm_le_iff_of_nonneg hn).mpr fun _ =>
    (by simp only [hi, Real.norm_eq_abs, abs_of_nonneg hn, le_refl]))
  have hlo : lo ∈ Ω := hΩ ((pi_norm_le_iff_of_nonneg hn).mpr fun _ =>
    (by simp only [lo, Real.norm_eq_abs, abs_neg, abs_of_nonneg hn, le_refl]))
  have hdiff : 0 ≤ B hi - B lo :=
    sub_nonneg.mpr (h.mono hlo hhi fun _ => neg_le_self hn)
  let K : ℝ≥0 := ⟨(B hi - B lo) / r, div_nonneg hdiff hr.le⟩
  have key (x y : ι → ℝ) (hx : ‖x‖ < r) (hy : ‖y‖ < r) :
      B x - B y ≤ K * dist x y := by
    by_cases e : x = y
    · simp [e]
    let t := dist x y
    have ht : 0 < t := dist_pos.mpr e
    have ht' : t ≤ ‖x‖ + ‖y‖ := dist_le_norm_add_norm x y
    have hx' : x ∈ Ω := hΩ (show ‖x‖ ≤ _ by linarith)
    have hy' : y ∈ Ω := hΩ (show ‖y‖ ≤ _ by linarith)
    -- From x, take the secant r up, t down
    let z := fun i => x i + r
    let w := fun i => x i - t
    have hz : z ∈ Ω := hΩ ((pi_norm_le_iff_of_nonneg hn).mpr fun i => by
      rw [Real.norm_eq_abs]; dsimp only [z]
      obtain ⟨_, _⟩ := abs_le.mp (entry_le_norm x i)
      rw [abs_le]; constructor <;> linarith)
    have hw : w ∈ Ω := hΩ ((pi_norm_le_iff_of_nonneg hn).mpr fun i => by
      rw [Real.norm_eq_abs]; dsimp only [w]
      obtain ⟨_, _⟩ := abs_le.mp (entry_le_norm x i)
      rw [abs_le]; constructor <;> linarith)
    have hrt : 0 ≤ r + t := (add_pos hr ht).le
    have hs := (h.convex _ hz).slope_mono_adjacent
      self_mem_Ici (mem_Ici.mpr hrt) hr (lt_add_of_pos_right _ ht)
    rw [h.agrees hz hz le_rfl (by simp), h.agrees hz hx' hr.le (by simp [z]),
      h.agrees hz hw hrt (by intro; dsimp [w, z]; ring),
      sub_zero, add_sub_cancel_left] at hs
    have hwy := h.mono hw hy' fun i => by
      apply sub_le_iff_le_add'.mpr
      rw [← sub_le_iff_le_add]
      simpa only [Pi.sub_apply, t, dist_eq_norm] using le_of_abs_le (entry_le_norm (x - y) i)
    apply (sub_le_sub_left hwy _).trans
    apply (div_le_iff₀ ht).mp
    rw [← neg_sub, neg_div]
    apply (neg_le_neg hs).trans
    rw [← neg_div, neg_sub]
    refine div_le_div_of_nonneg_right (sub_le_sub (h.mono hz hhi ?_) (h.mono hlo hx' ?_)) hr.le
    · intro i; unfold z hi
      linarith [le_of_abs_le (entry_le_norm x i)]
    · intro i; unfold lo
      linarith [(abs_le.mp (entry_le_norm x i)).1]
  refine ⟨K, .of_dist_le_mul fun x hx y hy => ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hx hy
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨key x y hx hy, by rw [dist_comm]; exact key y x hy hx⟩

end

variable [Finite ι]

private lemma differentiable (h : Lowering Ω B C) (hΩ : Ω ∈ 𝓝 0) :
    ∃ x : ι → ℝ, Ω ∈ 𝓝 x ∧ DifferentiableAt ℝ B x := by
  let := Fintype.ofFinite ι
  obtain ⟨s, hs, hsΩ⟩ := Metric.mem_nhds_iff.mp hΩ
  let r := s / 5
  have hr : 0 < r := by unfold r; positivity
  have sub : {x | ‖x‖ ≤ 4 * r} ⊆ Ω := by
    apply subset_trans _ hsΩ
    intro x (hx : ‖x‖ ≤ _)
    rw [Metric.mem_ball, dist_zero_right]
    unfold r at hx
    linarith
  have sub' : Metric.ball 0 r ⊆ Ω := by
    apply subset_trans _ sub
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact hx.le.trans (by linarith)
  obtain ⟨_, hLip⟩ := lipschitz h hr sub
  let μ : Measure (ι → ℝ) := volume
  have pos := Metric.isOpen_ball.measure_pos μ
    ⟨(0 : ι → ℝ), Metric.mem_ball_self hr⟩
  by_contra hno
  apply pos.ne'
  refine measure_mono_null ?_ (ae_iff.mp <|
    hLip.ae_differentiableWithinAt_of_mem (μ := μ))
  intro x hx he
  have hn := Metric.isOpen_ball.mem_nhds hx
  exact hno ⟨x, mem_of_superset hn sub', (he hx).differentiableAt hn⟩

private lemma deriv_le {f g : ℝ → ℝ} {f' g' : ℝ}
    (hf : HasDerivAt f f' 0) (hg : HasDerivAt g g' 0)
    (h0 : f 0 = g 0) (hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ g t) :
    f' ≤ g' := by
  apply le_of_tendsto_of_tendsto (hf.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _))
    (hg.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _))
  filter_upwards [hle, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  rw [slope_def_field, slope_def_field, h0, sub_zero]
  gcongr

private lemma deriv_cost {x : ι → ℝ} {D : (ι → ℝ) →L[ℝ] ℝ}
    (hD : HasFDerivAt B D x) (a : ι → ℝ) :
    HasDerivAt (fun t : ℝ => B (x - t • a)) (-D a) 0 := by
  let := Fintype.ofFinite ι
  have ha := ((hasDerivAt_id' (0 : ℝ)).smul_const a).const_sub x
  have hh : HasFDerivAt B D (x - (0 : ℝ) • a) := by simpa using hD
  simpa only [one_smul, map_neg] using! HasFDerivAt.comp_hasDerivAt 0 hh ha

omit [Finite ι] in
private lemma nearby {x : ι → ℝ} (hx : Ω ∈ 𝓝 x) (a : ι → ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), x - t • a ∈ Ω := by
  have hc : ContinuousAt (fun t : ℝ => x - t • a) 0 := by fun_prop
  exact hc.eventually (by simpa using hx)

section

variable {x : ι → ℝ} {D : (ι → ℝ) →L[ℝ] ℝ}

private lemma derivative_mono (h : Lowering Ω B C) (hx : Ω ∈ 𝓝 x)
    (hD : HasFDerivAt B D x) : Monotone D := by
  intro a b hab
  apply neg_le_neg_iff.mp
  apply deriv_le (deriv_cost hD b) (deriv_cost hD a) (by simp)
  filter_upwards [(nearby hx b).filter_mono nhdsWithin_le_nhds,
    (nearby hx a).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t hb ha (ht : 0 < t)
  exact h.mono hb ha (fun i => sub_le_sub_left
    (mul_le_mul_of_nonneg_left (hab i) ht.le) _)

private lemma cost_le_peak_mul (h : Lowering Ω B C) (hx : Ω ∈ 𝓝 x)
    (hD : HasFDerivAt B D x)
    {peak : ℝ} (hp : 0 < peak) :
    B x - C x peak ≤ peak * D 1 := by
  have hx' := mem_of_mem_nhds hx
  have h0 := h.agrees hx' hx' le_rfl (by simp)
  have hd : HasDerivWithinAt (C x) (-D 1) (Ici 0) 0 := by
    apply (deriv_cost hD 1).hasDerivWithinAt.congr_of_eventuallyEq _ (by simpa)
    filter_upwards [(nearby hx 1).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with t hy ht using h.agrees hx' hy ht (by simp)
  have hs := (h.convex _ hx').le_slope_of_hasDerivWithinAt self_mem_Ici hp.le hp hd
  rw [slope_def_field, h0, sub_zero, le_div_iff₀ hp] at hs
  linarith

variable {V : Type}

/- Derivative form of the activation inequality. -/
private lemma derivative_bound
    (h : Lowering Ω B C) (hx : Ω ∈ 𝓝 x) (hD : HasFDerivAt B D x)
    {fee U M : ℝ} (hf : 0 ≤ fee)
    {s : Finset V} {w : V → ℝ} (hw : ∑ v ∈ s, w v = M) (hm : 0 < M)
    {a : V → ι → ℝ}
    (hPF : ∀ᶠ c in 𝓝[>] (0 : ℝ),
      M * C x (c / M * fee) ≤ ∑ v ∈ s, w v * B (x - c • a v) + c * U) :
    D (∑ v ∈ s, w v • a v) ≤ fee * D 1 + U := by
  let b : ι → ℝ := (fee / M) • 1
  have hf₁ := (deriv_cost hD b).const_mul M
  have hf₂ : HasDerivAt (fun t : ℝ => ∑ v ∈ s, w v * B (x - t • a v) + t * U)
      (∑ v ∈ s, w v * (-D (a v)) + 1 * U) 0 := by
    refine HasDerivAt.add ?_ ((hasDerivAt_id' _).mul_const U)
    exact HasDerivAt.fun_sum fun v _ => (deriv_cost hD (a v)).const_mul _
  have hd := deriv_le hf₁ hf₂ (by simp [← Finset.sum_mul, hw]) (by
    filter_upwards [hPF, (nearby hx b).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with c hc hy (hc0 : 0 < c)
    rw [h.agrees (mem_of_mem_nhds hx) hy (by positivity) (by intro; simp [b]; ring)] at hc
    exact hc)
  have he : M * -D b = -(fee * D 1) := by
    dsimp only [b]
    rw [map_smul, smul_eq_mul]
    field_simp
  rw [he] at hd
  simp_rw [mul_neg, Finset.sum_neg_distrib, one_mul] at hd
  rw [map_sum]
  simp_rw [map_smul, smul_eq_mul]
  linarith

end

/- Activation penalty bound via perturbations. `fee` is an archimedean fee compared to the
gain at each facet, `surplus` the gap above it, `peak` a shift big enough to get to base cost.
`U` includes losses due to earlier sensors and a small loss paid on all new sensors. The
place directional comparison `hPF` comes from a product formula for the pressure. -/
theorem penalty_bound {V : Type} {peak fee surplus U b base M : ℝ}
    (h : Lowering Ω B C) (hΩ : Ω ∈ 𝓝 0)
    (hp : 0 < peak) (hz : ∀ x ∈ Ω, C x peak ≤ base)
    (hb : ∀ x ∈ Ω, b ≤ B x)
    (hf : 0 ≤ fee) (hs : 0 ≤ surplus)
    {s : Finset V} {w : V → ℝ} (hw : ∑ v ∈ s, w v = M) (hm : 0 < M)
    {a : V → ι → ℝ}
    (hgain : ∀ i, fee + surplus ≤ ∑ v ∈ s, w v * a v i)
    (hPF : ∀ x, Ω ∈ 𝓝 x → ∀ᶠ c in 𝓝[>] (0 : ℝ),
      M * C x (c / M * fee) ≤ ∑ v ∈ s, w v * B (x - c • a v) + c * U) :
    surplus * (b - base) ≤ peak * U := by
  obtain ⟨x, hx, D, hD⟩ := differentiable h hΩ
  have hx' := mem_of_mem_nhds hx
  have c₁ := (sub_le_sub (hb x hx') (hz x hx')).trans (cost_le_peak_mul h hx hD hp)
  have c₂ := derivative_bound h hx hD hf hw hm (hPF x hx)
  have c₃ : D ((fee + surplus) • 1) ≤ _ :=
    (derivative_mono h hx hD (by intro i; simpa [Finset.sum_apply] using hgain i)).trans c₂
  rw [map_smul, smul_eq_mul, add_mul, add_le_add_iff_left] at c₃
  calc
    _ ≤ surplus * (peak * D 1) := by gcongr
    _ = peak * (surplus * D 1) := mul_left_comm ..
    _ ≤ _ := by gcongr

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Gain/Perturb.lean -/
section

/- # Perturbing a sensor to allow localized shifts of its profile

We add the same small bend to **both** branches of a sensor. The resulting profile has
independent parameters, each affecting it in a short horizontal interval. -/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

open Filter Set
open scoped Topology

/- Family of sensors dominating `t` where positive; includes knobs (intercept perturbations)
each affecting a small horizontal region.

The `loss` condition controls the loss of profile in passing from one perturbation to
another by a loss in one knob whose center is close on the log scale. -/
structure Perturb (t : Tent) (d u peak ρ ε : ℝ) where
  I : Type
  [fin : Fintype I]
  [ne : Nonempty I]
  center : I → ℝ
  center_mem (i) : center i ∈ Icc d u
  tent : (I → ℝ) → Tent
  region : Set (I → ℝ)
  region_mem : region ∈ 𝓝 0
  anchor {θ} (h : θ ∈ region) (s) (hs : 0 < t.W s) : t.W s ≤ (tent θ).W s
  cut {θ} (h : θ ∈ region) : (tent θ).ValidCut d
  bound {θ} (h : θ ∈ region) (s) : (tent θ).W s ≤ peak
  loss {θ φ} (h : θ ∈ region) (h' : φ ∈ region) (s) :
    ∃ i, (tent θ).W s - (tent φ).W s ≤ θ i - φ i ∧
      (0 < (tent θ).W s → s ∈ Icc d u ∧ |Real.log s - Real.log (center i)| ≤ ρ ∧
        (tent θ).W s ≤ t.W s + ε)

instance instPerturbFin :
    {t : Tent} → {d u peak ρ ε : ℝ} → (self : Perturb t d u peak ρ ε) → Fintype self.I :=
  @Perturb.fin

instance instPerturbNe :
    ∀ {t : Tent} {d u peak ρ ε : ℝ} (self : Perturb t d u peak ρ ε), Nonempty self.I :=
  @Perturb.ne

variable {t : Tent} {d u peak ρ ε : ℝ}

lemma Perturb.shift (P : Perturb t d u peak ρ ε)
    {θ φ} (h : θ ∈ P.region) (h' : φ ∈ P.region)
    {r : ℝ} (hr : 0 ≤ r) (hshift : ∀ i, φ i = θ i - r) (s) :
    ((P.tent θ).lower r).W s = (P.tent φ).W s := by
  obtain ⟨i, hi, _⟩ := P.loss h h' s
  obtain ⟨j, hj, _⟩ := P.loss h' h s
  rw [Tent.W_lower, max_eq_left hr]
  linarith [hshift i, hshift j]

lemma Perturb.mono (P : Perturb t d u peak ρ ε)
    {θ φ} (h : θ ∈ P.region) (h' : φ ∈ P.region) (hle : θ ≤ φ) (s) :
    (P.tent θ).W s ≤ (P.tent φ).W s := by
  obtain ⟨i, hi, _⟩ := P.loss h h' s
  exact sub_nonpos.mp (hi.trans (sub_nonpos.mpr (hle i)))

/- Build a sensor realizing both branches plus the bend. -/
private lemma realize {η : ℝ} {b : Bend} {θ}
    (h : b.Valid d u ρ η θ)
    (hhead : ∀ i, (t.head i).b + η ≤ 0)
    (htail : ∀ j, (t.branch j).a + η ≤ 0) :
    ∃ t' : Tent, ∀ s,
      t'.f s = t.f s + b.value θ s ∧
      t'.g s = t.g s + b.value θ s ∧
      t'.W s = t.W s + b.value θ s := by
  classical
  let lift (l : Line) (i : b.I) : Line :=
    ⟨l.a + b.slope i, l.b + (b.intercept i + θ i)⟩
  have heval (l : Line) (i) (s) : lift l i s = l s + b.piece θ i s := by
    simp only [lift, Line.apply, Bend.piece]
    ring
  have neg (j) (i) : (lift (t.branch j) i).a < 0 :=
    (add_lt_add_right (h.slope_mem i).2 _).trans_le (htail j)
  have lt (l : Line) (i) (hl : l.b < t.row.b) : (lift l i).b < (lift t.row b.main).b := by
    apply add_lt_add_of_lt_of_le hl
    rcases eq_or_ne i b.main with rfl | hi
    · exact le_rfl
    · exact (h.top i hi).le
  let t' : Tent := {
    I := t.I × b.I
    J := {j : Option t.J × b.I // j ≠ (none, b.main)}
    head := fun ⟨i, k⟩ => lift (t.head i) k
    row := lift t.row b.main
    side := fun ⟨⟨j, k⟩, _⟩ => lift (t.branch j) k
    head_pos := fun ⟨i, k⟩ => add_pos (t.head_pos i) (h.slope_mem k).1
    row_neg := neg none _
    side_neg := fun ⟨⟨_, _⟩, _⟩ => neg _ _
    head_neg := fun ⟨i, k⟩ =>
      (add_lt_add_right (h.intercept_mem k).2 _).trans_le (hhead i)
    head_lt := fun ⟨i, k⟩ => lt _ k (t.head_lt i)
    side_lt := by
      rintro ⟨⟨j, k⟩, hne⟩
      cases j with
      | none =>
        exact add_lt_add_right (h.top _ (fun he => hne (Prod.ext rfl he))) _
      | some j => exact lt _ k (t.side_lt j)
  }
  refine ⟨t', fun s => ?_⟩
  obtain ⟨k, hk⟩ := b.exists_active θ s
  have upper (l : Line) (j) (v) (hl : l s ≤ v) : lift l j s ≤ v + b.value θ s :=
    (heval _ _ _).trans_le (add_le_add hl (b.piece_le_value _ _ _))
  have hf : t'.f s = _ := le_antisymm
    (t'.f_le.mpr fun ⟨i, _⟩ => upper _ _ _ (t.head_le s i)) (by
      rw [hk, ← le_sub_iff_add_le]
      refine t.f_le.mpr fun i => ?_
      rw [le_sub_iff_add_le, ← heval]
      exact t'.head_le s (i, k))
  have hg : t'.g s = _ := le_antisymm
    (t'.g_le.mpr ⟨upper _ _ _ (t.row_le s), fun ⟨⟨j, k⟩, _⟩ =>
      upper (t.branch j) k _ (Finset.le_sup' (fun j => t.branch j s) (Finset.mem_univ j))⟩)
    (by
      rw [hk, ← le_sub_iff_add_le]
      apply Finset.sup'_le
      intro j _
      rw [le_sub_iff_add_le, ← heval]
      by_cases e : (j, k) = (none, b.main)
      · cases e; exact t'.row_le _
      exact t'.side_le s ⟨(j, k), e⟩)
  exact ⟨hf, hg, by simp [Tent.W, hf, hg, min_add_add_right]⟩

/- Supply all knob perturbations simultaneously. -/
theorem perturb (hp : 0 < peak) (hρ : 0 < ρ) (hε : 0 < ε)
    (h : t.Window d u peak) :
    Nonempty (Perturb t d u peak ρ ε) := by
  obtain ⟨s₀, -, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.lt.le)
    t.continuous_W.continuousOn
  -- Choose a small η preserving bounds through the window
  have eh : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ i, (t.head i).b + η ≤ 0 := by
    rw [eventually_all]
    intro i
    simp only [← le_neg_add_iff_add_le]
    exact ge_mem_nhds (by simpa using t.head_neg i)
  have et : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ j, (t.branch j).a + η ≤ 0 := by
    rw [eventually_all]
    intro j
    have : (t.branch j).a < 0 := by
      cases j with
      | none => exact t.row_neg
      | some j => exact t.side_neg j
    simp only [← le_neg_add_iff_add_le]
    exact ge_mem_nhds (by simpa)
  have small (r : ℝ) (hr : 0 < r) :
      ∀ᶠ η in 𝓝 (0 : ℝ), η * (u + 1) ≤ r := by
    have hc : ContinuousAt (fun η => η * (u + 1)) 0 := by fun_prop
    exact hc.eventually (ge_mem_nhds (by simpa))
  have all := eh.and (et.and <| (small _ hε).and <|
    (small _ (neg_pos.mpr h.f_neg)).and <| (small _ (neg_pos.mpr h.g_neg)).and <|
    small _ (sub_pos.mpr (h.bound s₀)))
  have pos : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η := self_mem_nhdsWithin
  obtain ⟨η, (hη : 0 < η), hh, ht, hsmall, hf, hg, hb⟩ :=
    (pos.and
      (all.filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  -- Construct the perturbations, valid uniformly in the chosen region.
  obtain ⟨b, he⟩ := Bend.exists_valid h.pos h.lt.le hρ hη
  let region := {θ | b.Valid d u ρ η θ}
  have : Nonempty Tent := ⟨t⟩
  choose! tent eq using fun (θ) (hv : b.Valid d u ρ η θ) => realize hv hh ht
  have small' {θ} (hv : θ ∈ region) {s} (hs : s ∈ Icc d u) :
      b.value θ s < η * (u + 1) :=
    (Bend.Valid.value_mem hv (h.pos.le.trans hs.1)).2.trans_le
      (mul_le_mul_of_nonneg_left (by gcongr; exact hs.2) hη.le)
  have cut {θ} (hv : θ ∈ region) : (tent θ).ValidCut d := by
    refine ⟨h.pos, ?_⟩
    rw [(eq θ hv d).1, (eq θ hv d).2.1]
    refine ⟨?_, by gcongr; exact h.f_lt.le⟩
    linarith only [small' hv (left_mem_Icc.mpr h.lt.le), hf]
  have loc {θ} (hv : θ ∈ region) {s} (hs : 0 < (tent θ).W s) : s ∈ Icc d u := by
    constructor
    · by_contra! hlt
      exact hs.not_ge ((cut hv).nonpos hlt.le)
    · have hgu : (tent θ).g u ≤ 0 := by
        rw [(eq θ hv u).2.1]
        linarith only [hg, small' hv (right_mem_Icc.mpr h.lt.le)]
      by_contra! hlt
      exact hs.not_ge ((min_le_right _ _).trans (((tent θ).g_anti hlt.le).trans hgu))
  refine ⟨{
    I := b.I
    center := b.center
    center_mem := (mem_of_mem_nhds he).center_mem
    tent := tent
    region := region
    region_mem := he
    anchor := ?_
    cut := cut
    bound := ?_
    loss := ?_
  }⟩
  · intro θ hv s hs
    have hs' : 0 ≤ s := by
      by_contra! hlt
      exact hs.not_ge ((min_le_left _ _).trans ((t.f_mono hlt.le).trans t.f_neg.le))
    rw [(eq θ hv s).2.2]
    exact le_add_of_nonneg_right (Bend.Valid.value_mem hv hs').1.le
  · intro θ hv s
    rcases le_or_gt ((tent θ).W s) 0 with hs | hs
    · exact hs.trans hp.le
    rw [(eq θ hv s).2.2]
    have : t.W s ≤ t.W s₀ := hmax (loc hv hs)
    linarith only [this, hb, small' hv (loc hv hs)]
  · intro θ φ hv hv' s
    obtain ⟨i, hi⟩ := b.exists_active θ s
    refine ⟨i, ?_, fun hs => ⟨loc hv hs, Bend.Valid.close hv i (loc hv hs) ?_, ?_⟩⟩
    · rw [(eq θ hv s).2.2, (eq φ hv' s).2.2, add_sub_add_left_eq_sub]
      exact Bend.value_loss hi
    · rw [← hi]; exact fun j => b.piece_le_value θ j s
    · rw [(eq θ hv s).2.2]
      exact add_le_add_right ((small' hv (loc hv hs)).le.trans hsmall) _

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Transfer/Gap.lean -/
section

/- # Spectra at a fixed gap

We use all signals for the ring of a stage. The properties needing a tap at the
origin (notably the ideal property) are only asserted on that subring; it will
contain the finitely many signals used at the stage. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

open Bose Set
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {R k L X : Type} [CommRing R] [Field k] {π : R →+* k}
  {T : Bose R L X} {m : ℕ} {x y : Signal R L X} {i j : ℕ} {P : Momentum}

/- Pointwise success on a compact set gives success by a single certificate.
For the edge case of an empty set, assume an initial certificate exists. -/
lemma compact_tag {p : ℕ} {D : Set Momentum} (hD : IsCompact D) {g : Momentum → ℝ}
    (hg : ContinuousOn g D) (init : ∃ f, T.Tag p i x f)
    (h : ∀ P ∈ D, ∃ f, T.Tag p i x f ∧ (g P : EReal) < f.eval P) :
    ∃ f, T.Tag p i x f ∧ ∀ P ∈ D, (g P : EReal) < f.eval P := by
  let U : {f : PL // T.Tag p i x f} → Set D :=
    fun f => {P | (g P : EReal) < f.val.eval P}
  have := isCompact_iff_compactSpace.mp hD
  have : Nonempty {f : PL // T.Tag p i x f} := ⟨⟨_, init.choose_spec⟩⟩
  refine (isCompact_univ.elim_directed_cover U ?_ ?_ ?_).elim fun f hf =>
    ⟨_, f.property, fun P hp => hf (mem_univ (⟨P, hp⟩ : D))⟩
  · exact fun f => isOpen_lt (continuous_coe_real_ereal.comp hg.domRestrict)
      (f.val.continuous_eval.comp continuous_subtype_val)
  · intro P _
    obtain ⟨f, hf, hlt⟩ := h P.val P.property
    exact mem_iUnion.mpr ⟨⟨f, hf⟩, hlt⟩
  · intro f f'
    refine ⟨⟨_, f.property.sup f'.property⟩, ?_, ?_⟩
    · exact fun P hp => lt_of_lt_of_le hp (PL.eval_mono le_sup_left P)
    · exact fun P hp => lt_of_lt_of_le hp (PL.eval_mono le_sup_right P)

lemma eq_zero_of_bounded_coord {G : ℝ} (hg : 0 < G)
    (h : ∀ u, P.coord u ≤ G) : P = 0 := by
  have hnu (u : Plane) : P.coord u ≤ 0 := by
    by_contra! hp
    obtain ⟨a, ha, hlt⟩ := EReal.exists_between_coe_real hp
    have ha : 0 < a := EReal.coe_lt_coe_iff.mp ha
    let c := (G + 1) / a
    have hc : (0 : EReal) ≤ c := EReal.coe_le_coe_iff.mpr (by unfold c; positivity)
    have ge : (G + 1 : ℝ) ≤ G := by
      rw [← EReal.coe_le_coe_iff]
      refine le_trans ?_ (h (c • u))
      rw [Momentum.coord_smul, ← show c * a = G + 1 from div_mul_cancel₀ _ ha.ne', EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left hlt.le hc
    linarith
  refine Momentum.ext fun u => ?_
  rw [Momentum.zero_coord]
  exact le_antisymm (hnu u) (by simpa [Momentum.coord_neg] using hnu (-u))

/- Parameters for taking spectra at gap `G`. -/
structure Gap (π : R →+* k) (_m : ℕ) (_T : Bose R L X) where
  p : ℕ
  kernel : ∀ r : R, π r = 0 → (p : R) ∣ r
  G : ℝ
  pos : 0 < G

namespace Gap

variable (g : Gap π m T)

/- Points at which no profile at the specified tag clears the gap. -/
def spec (i : ℕ) (x : Signal R L X) : Set Momentum :=
  {P | ∀ f, T.Tag g.p (min i m) x f → f.eval P ≤ g.G}

lemma spec_mono_tag (hij : min i m ≤ min j m) :
    g.spec i x ⊆ g.spec j x :=
  fun _ h f hf => h f (hf.lower hij)

lemma bound {f : PL} (hp : P ∈ g.spec i x) (hf : T.Tag g.p i x f) :
    f.eval P ≤ g.G :=
  hp f (hf.lower (min_le_left ..))

lemma empty_of_const (c : ℝ) (hc : g.G < c) (h : T.Tag g.p (min i m) x (.const c)) :
    g.spec i x = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro P hp
  exact hc.not_ge (by simpa using hp _ h)

lemma kernel_signal {f : L → R} (hf : π ∘ f = 0) :
    (g.p : Signal R L X) ∣ Signal.C f := by
  choose w hw using fun l => g.kernel (f l) (congrFun hf l)
  have e : f = g.p * w := funext hw
  rw [e, map_mul, map_natCast]
  exact dvd_mul_right _ _

def spectra : Spectra π L m (Signal R L X) where
  label := Signal.C.toRingHom
  spec := g.spec
  spec_bot _ := g.empty_of_const (g.G + 1) (lt_add_one _) (by rw [Nat.zero_min]; exact .bottom)
  spec_mono hij _ := g.spec_mono_tag (by omega)
  spec_subset_last _ _ := g.spec_mono_tag (by omega)
  spec_one_subset := by
    intro P hp
    apply eq_zero_of_bounded_coord g.pos
    intro u
    have hu : T.Taps 1 ⟨u, 0⟩ := by
      rw [← map_one Signal.C]
      exact .has (fun _ _ _ => rfl)
    simpa using hp _ (.read (.tap hu))
  spec_add _ x y := by
    intro P hp
    by_contra h
    simp only [mem_union, not_or, spec, mem_ofPred_eq] at h
    push Not at h
    obtain ⟨⟨f, hf, hfx⟩, ⟨f', hf', hfy⟩⟩ := h
    exact (lt_min hfx hfy).not_ge (by simpa using hp _ (hf.add hf'))
  spec_scalar i c x := by
    change g.spec i (algebraMap _ _ c * x) ⊆ _
    rw [← Algebra.smul_def]
    exact fun _ hp f hf => hp f (hf.smul c)
  spec_kernel hk := g.empty_of_const (g.G + 1) (lt_add_one _) (.dvd (g.kernel_signal hk))

lemma const_of_empty (hx : g.spec i x = ∅) :
    ∃ c, g.G < c ∧ T.Tag g.p (min i m) x (.const c) := by
  have loc (P : Momentum) : ∃ f, T.Tag g.p (min i m) x f ∧ (g.G : EReal) < f.eval P := by
    simpa [spec] using eq_empty_iff_forall_notMem.mp hx P
  obtain ⟨_, h₀, _⟩ := loc 0
  obtain ⟨f, hf, h⟩ := compact_tag isCompact_univ continuousOn_const ⟨_, h₀⟩ (fun P _ => loc P)
  obtain ⟨P, _, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty f.continuous_eval.continuousOn
  obtain ⟨c, hc, hcp⟩ := EReal.exists_between_coe_real (h P (mem_univ P))
  refine ⟨c, EReal.coe_lt_coe_iff.mp hc, hf.mono fun q => ?_⟩
  simpa using hcp.le.trans (hmin (mem_univ (Momentum.of q)))

/- Ideal property. -/
lemma empty_mul (hx : g.spec i x = ∅) (hy : T.Taps y 0) :
    g.spec i (x * y) = ∅ := by
  obtain ⟨c, hc, h⟩ := g.const_of_empty hx
  exact g.empty_of_const c hc (h.mul hy)

/- For a failure of a product, each factor has a first nonempty tag at or before that
of the failure. -/
lemma first_tag (hy : T.Taps y 0) (hp : P ∈ g.spec i (x * y)) :
    ∃ a < i, g.spec a x = ∅ ∧ (g.spec (a + 1) x).Nonempty := by
  have hex : ∃ j ≤ i, (g.spec j x).Nonempty :=
    ⟨i, le_rfl, nonempty_iff_ne_empty.mpr (fun h => (g.empty_mul h hy).subset hp)⟩
  classical
  obtain ⟨j, ⟨hji, hj⟩, hmin⟩ := Nat.findX hex
  cases j with
  | zero => exact (hj.ne_empty (g.spectra.spec_bot x)).elim
  | succ a =>
    exact ⟨a, hji, not_nonempty_iff_eq_empty.mp
      (fun h => hmin a (Nat.lt_succ_self _) ⟨le_of_lt hji, h⟩), hj⟩

/- The two first empty→nonempty transitions entail a stronger bound when the
two-sided product rule applies. -/
lemma count {a b : ℕ} (xt : T.Taps x 0) (yt : T.Taps y 0)
    (x0 : ∀ l, MvPolynomial.constantCoeff (x l) = 0)
    (tap : ∃ u : Pair, T.Taps x u ∧ g.G < u.b)
    (hp : P ∈ g.spec i (x * y))
    (ha : g.spec a x = ∅) (hb : g.spec b y = ∅) :
    a + b < i := by
  by_contra! hi
  obtain ⟨u, hu, hub⟩ := tap
  obtain ⟨c, hc, hx⟩ := g.const_of_empty ha
  obtain ⟨d, hd, hy⟩ := g.const_of_empty hb
  have h := lt_min (lt_min hc hd) hub
  refine (g.empty_of_const _ h (Tag.lower (.mul_add (hx.mono ?_) (hy.mono ?_)
    xt yt (g.pos.trans h) x0 hu (min_le_right ..)) (by omega))).subset hp
  · exact fun _ => min_le_of_left_le (min_le_left ..)
  · exact fun _ => min_le_of_left_le (min_le_right ..)

end Gap

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Transfer/Cell.lean -/
section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

open Set Bose

variable {C : Finset Cut} {s t : Set C} {P Q : Momentum}

open scoped Classical in
/- Strict membership in the sign cell, encoded by which cuts we're to the right of. -/
def Fits (s : Set C) (P : Momentum) : Prop :=
  ∀ c : C, if c ∈ s then c.val.b < P.coord c.val.u else P.coord c.val.u < c.val.b

lemma Fits.unique (hs : Fits s P) (ht : Fits t P) : s = t := by
  ext c
  specialize hs c
  specialize ht c
  split_ifs at hs ht <;> grind

lemma fits_zero : Fits (∅ : Set C) 0 := by
  intro c
  simpa using c.val.pos

lemma Fits.close (hs : Fits s P) (ht : Fits s Q) : Close C P Q := by
  intro c hc
  specialize hs ⟨c, hc⟩
  specialize ht ⟨c, hc⟩
  split_ifs at hs ht
  · exact Or.inr ⟨hs.le, ht.le⟩
  · exact Or.inl ⟨hs.le, ht.le⟩

lemma conv_bound {f g : PL} (hf : 0 ≤ f) (hg : 0 ≤ g) (P : Momentum) :
    ∃ X Y : Momentum, X.SumsTo Y P ∧
      f.eval X ≤ (f.convolution g).eval P ∧ g.eval Y ≤ (f.convolution g).eval P := by
  let S := {p : Momentum × Momentum × Momentum |
    p.1.SumsTo p.2.1 p.2.2 ∧
    f.eval p.1 ≤ (f.convolution g).eval p.2.2 ∧ g.eval p.2.1 ≤ (f.convolution g).eval p.2.2}
  have hc : IsClosed S := by
    unfold S
    rw [ofPred_and, ofPred_and]
    have hc := (f.convolution g).continuous_eval
    exact Momentum.isClosed_sumsTo.inter
      ((isClosed_le (f.continuous_eval.comp continuous_fst)
        (hc.comp (continuous_snd.comp continuous_snd))).inter
        (isClosed_le (g.continuous_eval.comp (continuous_fst.comp continuous_snd))
          (hc.comp (continuous_snd.comp continuous_snd))))
  have mem : P ∈ (fun p => p.2.2) '' S := by
    refine Momentum.denseRange_of.induction_on P
      (hc.isCompact.image (continuous_snd.comp continuous_snd)).isClosed ?_
    intro p
    obtain ⟨x, y, rfl, hxy⟩ := (PL.finiteConv_of_nonneg hf hg).attain p
    refine ⟨(Momentum.of x, Momentum.of y, Momentum.of (x + y)),
      ⟨Momentum.sumsTo_of x y, ?_⟩, rfl⟩
    simp only [PL.eval_of, hxy, EReal.coe_le_coe_iff]
    exact ⟨le_add_of_nonneg_right (hg y), le_add_of_nonneg_left (hf x)⟩
  obtain ⟨⟨X, Y, Z⟩, h, rfl⟩ := mem
  exact ⟨X, Y, h⟩

variable {R k L X Y : Type} [CommRing R] [Field k] {π : R →+* k}
  {T : Bose R L X} {U : Bose R L Y} {e : X → Y} {m i : ℕ}
  {g : Gap π m T} {H : ℝ}
  {x y : Signal R L X}

/- Localized via a nonnegative, high-sided convex profile. Off center we also have
vanishing of the polynomial constant term, for using the two-tag product rule. -/
structure Localized (T : Bose R L X) (H : ℝ) (s : Set C) (x : Signal R L X) : Prop where
  witness : ∃ f, T.Tapped x f ∧ 0 ≤ f ∧ ∀ P, f.eval P ≤ H → Fits s P
  vanishes : s ≠ ∅ → ∀ l, MvPolynomial.constantCoeff (x l) = 0

namespace Localized

lemma embeds (hx : Localized T H s x) (he : T.Embeds U e) :
    Localized U H s (Signal.rename e x) where
  witness := by
    obtain ⟨f, hf, h⟩ := hx.witness
    exact ⟨f, he.tapped hf, h⟩
  vanishes hs l := by rw [Signal.rename_apply, MvPolynomial.constantCoeff_rename, hx.vanishes hs]

lemma taps (hx : Localized T H s x) : T.Taps x 0 := by
  obtain ⟨f, hf, h0, -⟩ := hx.witness
  exact hf.2 0 (by rwa [Pair.pl_zero])

lemma fits (hx : Localized T H s x) (hg : g.G ≤ H) (hp : P ∈ g.spec i x) :
    Fits s P := by
  obtain ⟨f, hf, -, hf'⟩ := hx.witness
  exact hf' P ((hp f (.read hf.read)).trans (EReal.coe_le_coe_iff.mpr hg))

lemma high_tap (hx : Localized T H s x) (hs : s ≠ ∅) (hg : g.G ≤ H) :
    ∃ u : Pair, T.Taps x u ∧ g.G < u.b := by
  obtain ⟨f, hf, -, hf'⟩ := hx.witness
  obtain ⟨a, ha, e⟩ := hf.1.exists_pair_le 0
  refine ⟨a, hf.2 a ha, hg.trans_lt ?_⟩
  by_contra! hle
  apply hs
  exact (hf' 0 (by simpa [PL.eval_origin, ← e] using hle)).unique fits_zero

lemma locate (hx : Localized T H s x) (hy : Localized T H t y)
    (hg : g.G ≤ H) (hp : P ∈ g.spec i (x * y)) :
    ∃ X Y : Momentum, X.SumsTo Y P ∧ Fits s X ∧ Fits t Y := by
  obtain ⟨f, hf, hf0, hf'⟩ := hx.witness
  obtain ⟨w, hw, hw0, hw'⟩ := hy.witness
  have hconv := hf.mul hw (PL.finiteConv_of_nonneg hf0 hw0)
  have h := (hp _ (.read hconv.read)).trans (EReal.coe_le_coe_iff.mpr hg)
  obtain ⟨X, Y, hp, hx, hy⟩ := conv_bound hf0 hw0 P
  exact ⟨X, Y, hp, hf' X (hx.trans h), hw' Y (hy.trans h)⟩

end Localized

/- A decomposition into localized pieces. -/
structure Resolution (T : Bose R L X) (H : ℝ) (x : Signal R L X)
    (u : Set C → Signal R L X) : Prop where
  sum : ∑ s, u s = x
  loc (s : Set C) : Localized T H s (u s)

namespace Resolution

variable {u v : Set C → Signal R L X}

lemma embeds (hx : Resolution T H x u) (he : T.Embeds U e) :
    Resolution U H (Signal.rename e x) (fun s => Signal.rename e (u s)) where
  sum := by rw [← map_sum, hx.sum]
  loc s := (hx.loc s).embeds he

lemma split (hx : Resolution T H x u) {pool : Set (Signal R L X)}
    (parts : ∀ S : Finset (Set C), ∑ s ∈ S, u s ∈ pool)
    (hg : g.G ≤ H) (c : Cut) (hc : c ∈ C) :
    ∃ y ∈ pool, ∃ z ∈ pool,
      y + z = x ∧ g.spec m y ⊆ {X | X.coord c.u < c.b} ∧
      g.spec m z ⊆ {X | c.b < X.coord c.u} := by
  classical
  let d : C := ⟨c, hc⟩
  refine ⟨_, parts _, _, parts _,
    (add_comm ..).trans ((Finset.sum_filter_add_sum_filter_not _
      (fun s : Set C => d ∈ s) u).trans hx.sum), ?_, ?_⟩
  · intro X hX
    obtain ⟨s, hs, hX⟩ := g.spectra.spec_sum _ _ u hX
    simpa only [ite_eq_right (Finset.mem_filter.mp hs).2] using! (hx.loc s).fits hg hX d
  · intro X hX
    obtain ⟨s, hs, hX⟩ := g.spectra.spec_sum _ _ u hX
    simpa only [ite_eq_left (Finset.mem_filter.mp hs).2] using! (hx.loc s).fits hg hX d

lemma spectrum (hx : Resolution T H x u) (hg : g.G ≤ H) :
    g.spec i (u s) ⊆ g.spec i x := by
  classical
  rw [← hx.sum, ← Finset.add_sum_erase _ u (Finset.mem_univ s)]
  apply g.spectra.subset_sum_of_disjoint
  refine Set.disjoint_left.mpr fun P hs hp => ?_
  obtain ⟨t, ht, hpt⟩ := g.spectra.spec_sum _ _ _ hp
  exact (Finset.mem_erase.mp ht).1 (((hx.loc t).fits hg hpt).unique ((hx.loc s).fits hg hs))

lemma product (hx : Resolution T H x u) (hy : Resolution T H y v)
    (hg : g.G ≤ H) (hp : P ∈ g.spec i (x * y)) :
    ∃ (X Y X' Y' : Momentum) (a b : ℕ),
      Close C X X' ∧ Close C Y Y' ∧ X'.SumsTo Y' P ∧
      X ∈ g.spec (a + 1) x ∧ Y ∈ g.spec (b + 1) y ∧
      a < i ∧ b < i ∧ (a + b < i ∨ (Close C X 0 ∧ Close C Y 0)) := by
  rw [← hx.sum, Finset.sum_mul] at hp
  obtain ⟨s, -, hp⟩ := g.spectra.spec_sum _ _ _ hp
  rw [← hy.sum, Finset.mul_sum] at hp
  obtain ⟨t, -, hp⟩ := g.spectra.spec_sum _ _ _ hp
  have hu := hx.loc s
  have hv := hy.loc t
  have hp' : P ∈ g.spec i (v t * u s) := by rw [mul_comm]; exact hp
  obtain ⟨X', Y', hsum, hx', hy'⟩ := hu.locate hv hg hp
  obtain ⟨a, ha, he, X, hX⟩ := g.first_tag hv.taps hp
  obtain ⟨b, hb, he', Y, hY⟩ := g.first_tag hu.taps hp'
  have hx0 := hu.fits hg hX
  have hy0 := hv.fits hg hY
  refine ⟨X, Y, X', Y', a, b, hx0.close hx', hy0.close hy', hsum,
    hx.spectrum hg hX, hy.spectrum hg hY, ha, hb, ?_⟩
  rcases ne_or_eq s ∅ with hs | rfl
  · exact Or.inl (g.count hu.taps hv.taps (hu.vanishes hs) (hu.high_tap hs hg) hp he he')
  rcases ne_or_eq t ∅ with ht | rfl
  · left
    rw [add_comm]
    exact g.count hv.taps hu.taps (hv.vanishes ht) (hv.high_tap ht hg) hp' he' he
  exact Or.inr ⟨hx0.close fits_zero, hy0.close fits_zero⟩

end Resolution

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Transfer/Wall.lean -/
section

/- # Thin walls

For the split in r:cutmask, use masks whose clauses achieve walls around the sign
cells of the arrangement. At each point outside the cuts, as we steepen the walls
the minimum wall is eventually low. This gives low cost; instead of estimating
the rate as in the paper we simply apply dominated convergence for a measure
majorizing the Bose measures of all scales. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

open Filter Set Topology MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

/- A wall for each sign cell; a mask achieving those walls. Multiple clauses are
allowed on the same cell; we'll combine them after applying the mask. -/
structure WallMask (C : Finset Cut) (H : ℝ) where
  M : Mask
  assign : Option M.Y → Set C
  wall : Set C → PL
  convex (s) : (wall s).Cvx
  high (s) (P) : (wall s).eval P ≤ H → Fits s P
  nonneg {s} (hs : s ≠ ∅) : 0 ≤ wall s
  le_clause (c) : wall (assign c) ≤ M.clause c
  neg : M.profile 0 < 0

namespace WallMask

variable {C : Finset Cut}

open scoped Classical in
/- Positive on the wrong side. -/
private def residual (s : Set C) (c : C) : PL :=
  let q := (Pair.mk c.val.u (-c.val.b)).pl
  if c ∈ s then -q else q

variable [Nonempty C] {s : Set C}

/- Max violation; negative in the desired strict cell. -/
private def violation (s : Set C) : PL := finSup (residual s)

private lemma violation_convex (s : Set C) : (violation s).Cvx := by
  refine finSup_induction (fun _ _ => PL.Cvx.sup) (fun c => ?_)
  dsimp only [residual]
  split
  · rw [← Pair.pl_neg]
    exact Pair.cvx _
  · exact Pair.cvx _

private lemma violation_zero : violation (∅ : Set C) 0 < 0 := by
  rw [violation, PL.finSup_apply, finSup_lt_iff]
  intro c
  simpa [residual] using c.val.pos

private lemma fits_of_neg {P : Momentum} (h : (violation s).eval P < 0) :
    Fits s P := by
  intro c
  have hr := lt_of_le_of_lt (PL.eval_mono (le_finSup (residual s) c) P) h
  dsimp only [residual] at hr
  have ha : (c.val.b : EReal) + (-c.val.b : ℝ) = 0 := by rw [← EReal.coe_add]; simp
  split_ifs at hr ⊢
  · rw [PL.eval_neg, PL.eval_pair] at hr
    by_contra! hle
    apply hr.not_ge
    simpa using EReal.neg_le_neg_iff.mpr ((add_le_add_left hle _).trans_eq ha)
  · rw [PL.eval_pair] at hr
    by_contra! hle
    exact hr.not_ge (ha.ge.trans (add_le_add_left hle _))

omit [Nonempty C] in
private def sign (C : Finset Cut) (x : Plane) : Set C :=
  {c | c.val.b < ⟪c.val.u, x⟫}

private lemma violation_sign (x : Plane) :
    violation (sign C x) x ≤ 0 := by
  rw [violation, PL.finSup_apply]
  apply finSup_le
  intro c
  simp only [residual, sign, mem_ofPred_eq]
  by_cases h : c.val.b < ⟪c.val.u, x⟫ <;> simp [h, Pair.apply_def] <;> linarith

private lemma violation_sign_ae :
    ∀ᵐ x ∂radial, violation (sign C x) x < 0 := by
  have h : ∀ᵐ x ∂radial, ∀ c : C, ⟪c.val.u, x⟫ ≠ c.val.b :=
    eventually_all.mpr fun c => ae_inner_ne_radial _ c.val.pos.ne'
  filter_upwards [h] with x hx
  rw [violation, PL.finSup_apply, finSup_lt_iff]
  intro c
  simp only [residual, sign, mem_ofPred_eq]
  by_cases h : c.val.b < ⟪c.val.u, x⟫ <;>
    simp only [h, ite_true, ite_false, PL.neg_apply, Pair.pl_apply, Pair.mk_apply] <;>
    rcases (hx c).lt_or_gt with h | h <;> linarith

private def steep (H : ℝ) (n : ℕ) (s : Set C) : PL :=
  (n : ℝ) • violation s + PL.const (H + 1)

open scoped Classical in
private def target (H : ℝ) (n : ℕ) (s : Set C) : PL :=
  if s = ∅ then steep H n s else steep H n s ⊔ 0

variable {H : ℝ} {n : ℕ}

private lemma target_convex : (target H n s).Cvx := by
  have h : (steep H n s).Cvx :=
    ((violation_convex s).smul (by positivity)).add (PL.cvx_const _)
  unfold target
  split
  · exact h
  · exact h.sup PL.cvx_zero

private lemma target_high {P : Momentum} (h : (target H n s).eval P ≤ H) :
    Fits s P := by
  have le : steep H n s ≤ target H n s := by
    unfold target
    split
    · exact le_rfl
    · exact le_sup_left
  have hb := (PL.eval_mono le P).trans h
  rw [steep, PL.eval_add_const, PL.eval_smul] at hb
  apply fits_of_neg
  by_contra! hn
  exact hb.not_gt ((EReal.coe_lt_coe_iff.mpr (lt_add_one H)).trans_le
    (le_add_of_nonneg_left (mul_nonneg (by positivity) hn)))

private lemma target_le {x : Plane} {a : ℝ} (ha : 0 ≤ a)
    (h : n * violation s x + (H + 1) ≤ a) :
    target H n s x ≤ a := by
  unfold target
  split
  · exact h
  · exact max_le h ha

private lemma steep_eventually (H : ℝ) {a : ℝ} (ha : a < 0) :
    ∀ᶠ n : ℕ in atTop, n * a + (H + 1) ≤ -1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((-1 - (H + 1)) / a))] with n hn
  exact le_sub_iff_add_le.mp ((div_le_iff_of_neg ha).mp hn)

private lemma err_mem (n : ℕ) :
    0 < 1 / (n + 1 : ℝ) ∧ 1 / (n + 1 : ℝ) ≤ 1 :=
  ⟨by positivity, (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (by positivity))⟩

private lemma cheap_index {ε : ℝ} (hH : 0 < H) (hε : 0 < ε) (f : ℕ → PL)
    (hi : ∀ n (s : Set C) x, f n x < target H n s x + 1 / (n + 1 : ℝ)) :
    ∃ n, f n 0 < 0 ∧ ∀ t, (∫ x, max (f n x) 0 ∂(bose t)) ≤ ε := by
  let F n x := max (f n x) 0
  have nn (n x) : 0 ≤ F n x := le_max_right ..
  have mf n : AEStronglyMeasurable (F n) radial :=
    ((f n).continuous.max continuous_const).aestronglyMeasurable
  -- Away from the cuts, use the sign cell; its maximum violation is negative.
  have lim : ∀ᵐ x ∂radial, Tendsto (fun n => F n x) atTop (𝓝 0) := by
    filter_upwards [violation_sign_ae (C := C)] with x hx
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall fun n => nn n x) ?_
    filter_upwards [steep_eventually H hx] with n hn
    exact max_le ((hi n _ x).le.trans
      (add_le_of_nonpos_left (target_le le_rfl (hn.trans (by norm_num))))) (err_mem n).1.le
  -- Domination: the sign cell always gives a constant upper bound, and near zero
  -- the central wall gives strict negativity uniformly.
  let v := violation (∅ : Set C)
  obtain ⟨a, ha, ha'⟩ := exists_between (show v 0 < 0 from violation_zero)
  let A := {x | a ≤ v x}
  have cl : IsClosed A := isClosed_le continuous_const v.continuous
  have fin := radial_lt_top (cl.isOpen_compl.mem_nhds ha.not_ge)
  let b := A.indicator (fun _ => H + 1 + 1)
  have ib : Integrable b radial :=
    (integrable_indicator_iff cl.measurableSet).mpr (integrableOn_const fin.ne)
  have neg : ∀ᶠ n in atTop, ∀ x ∉ A, f n x < 0 := by
    filter_upwards [steep_eventually H ha'] with n hn x hx
    apply (hi n ∅ x).trans_le
    have hb : target H n (∅ : Set C) x ≤ -1 := by
      rw [target, ite_eq_left rfl]
      refine le_trans ?_ hn
      exact add_le_add (mul_le_mul_of_nonneg_left (le_of_not_ge hx) (Nat.cast_nonneg n)) le_rfl
    simpa using add_le_add hb (err_mem n).2
  have bd : ∀ᶠ n in atTop, ∀ᵐ x ∂radial, ‖F n x‖ ≤ b x := by
    filter_upwards [neg] with n hn
    refine .of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (nn n x)]
    by_cases hx : x ∈ A
    · unfold b
      rw [indicator_of_mem hx]
      refine max_le ((hi n (sign C x) x).le.trans (add_le_add ?_ (err_mem n).2))
        (by positivity)
      exact target_le (by positivity) (add_le_of_nonpos_left
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (violation_sign x)))
    · unfold b
      rw [indicator_of_notMem hx]
      exact max_le (hn x hx).le le_rfl
  -- Pass to integrals.
  have conv := tendsto_integral_filter_of_dominated_convergence b (f := fun _ => 0)
    (.of_forall mf) bd ib lim
  rw [integral_zero] at conv
  obtain ⟨n, hn, hb, he⟩ := (neg.and (bd.and (conv.eventually (ge_mem_nhds hε)))).exists
  refine ⟨n, hn 0 ha.not_ge, fun t => ?_⟩
  exact (integral_mono_measure (bose_le_radial t) (.of_forall (nn n))
    (ib.mono' (mf n) hb)).trans he

/- Make a wall mask of arbitrarily low cost against zero. -/
lemma exists_cheap {ε : ℝ} (hH : 0 < H) (hε : 0 < ε) :
    ∃ W : WallMask C H, ∀ t, (∫ x, max (W.M.profile x) 0 ∂(bose t)) ≤ ε := by
  choose M assign lo hi using fun n => Mask.exists_approx (fun s : Set C =>
    target H n s + PL.const (1 / (n + 1 : ℝ))) (err_mem n).1
  obtain ⟨n, hn, hc⟩ := cheap_index hH hε (fun i => (M i).profile) hi
  refine ⟨{ M := M n
            assign := assign n
            wall := target H n
            convex := fun _ => target_convex
            high := fun _ _ => target_high
            nonneg := fun {s} hs => by rw [target, ite_eq_right hs]; exact le_sup_right
            le_clause := fun c x => by simpa using lo n c x
            neg := hn }, hc⟩

/- ### Applying the mask -/

variable {R L X : Type} [CommRing R] {T : Bose R L X}
  (W : WallMask C H) {x : Signal R L X} {j : W.M.Y → X}

omit [Nonempty C]

lemma assign_head : W.assign none = ∅ := by
  by_contra h
  have hz := ((W.nonneg h).trans (W.le_clause none)) 0
  apply W.neg.not_ge
  simpa using hz

open Bose in
lemma resolve (ha : W.M.Applied T j x) (hx : T.Taps x 0) :
    ∃ u : Set C → Signal R L X, Resolution T H x u := by
  classical
  let u (s : Set C) := ∑ c with W.assign c = s, W.M.share j x c
  have wall (s) : T.Tapped (u s) (W.wall s) := by
    refine .sum (W.convex s) ?_
    intro c hc
    rw [← (Finset.mem_filter.mp hc).2]
    exact (ha.tappedShare c).mono (W.convex _) (W.le_clause c)
  have sum : ∑ s, u s = x := (Finset.sum_fiberwise ..).trans (W.M.sum_share j x)
  have side (s) (hs : s ≠ ∅) : T.Taps (u s) 0 :=
    (wall s).2 _ (by rw [Pair.pl_zero]; exact W.nonneg hs)
  have taps (s) : T.Taps (u s) 0 := by
    rcases ne_or_eq s ∅ with hs | rfl
    · exact side s hs
    · rw [← sum, ← Finset.add_sum_erase _ u (Finset.mem_univ ∅)] at hx
      simpa only [add_sub_cancel_right] using
        hx.sub (.sum (s := Finset.univ.erase ∅) (z := u)
          (fun s hs => side s (Finset.mem_erase.mp hs).1))
  refine ⟨u, sum, fun s => ⟨?_, ?_⟩⟩
  · have ht := (taps s).tapped
    rw [Pair.pl_zero] at ht
    exact ⟨_, (wall s).sup ht, le_sup_right,
      fun P hp => W.high s P ((PL.eval_mono le_sup_left P).trans hp)⟩
  · intro hs l
    unfold u
    rw [Finset.sum_apply, map_sum]
    apply Finset.sum_eq_zero
    rintro (_ | y) hc
    · exact (hs (((Finset.mem_filter.mp hc).2).symm.trans W.assign_head)).elim
    · simp [Signal.var]

end WallMask

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/High/Eligible.lean -/
section

/- # Tag eligibility from the low sensors -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real NumberField Primes OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith

variable {K L : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}

/- The low sensors provide tag-`m` certificates for a signal at the core band,
at primes with specified Frobenius `g`.

Quantify also over systems with additional sensors, to have this predicate
ready to use after each stage of the high sensor construction.
Radius need only be uniform in the place and horizontal coordinate. -/
def Eligible (s : Scale q P) (g : Gal(K/ℚ)) (V : View Plane L)
    (S : Sensors (𝓞 K) L) (z : L → 𝓞 K) : Prop :=
  ∀ T : Sensors (𝓞 K) L, (∀ ⦃w t⦄, S.Has w t → T.Has w t) →
    ∃ ρ > 0, ∀ v : FinPlace K, IsFrob v g → s.m < v.resPrime.val →
      ∀ x > (0 : ℝ), x * v.resPrime.val ∈ s.core.carrier →
        ((T.map v.toWhole).bose V).VTag v.resPrime.val s.m (v.toWhole ∘ z)
          (fun f => ∀ y : Plane, 0 < y 0 → |log (y 0) - log x| ≤ ρ → 3 / 4 * y 0 ≤ f y)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Low/Reach.lean -/
section

/- # Reach of installed low sensors

`Reaches` expresses coverage of a neighborhood of the low signal's band.
This will be used both to extract low residue copies and to apply the tag
test at eligible places. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Filter Real NumberField

/- At sufficiently large scales, a covering band is reached by dividing
by a natural (rather than integer) power. -/
lemma Primes.Band.Covers.eventually {B : Primes.Band} {q : ℝ} (h : B.Covers q) (hq : 1 ≤ q) :
    ∀ᶠ x in atTop, ∃ n : ℕ, x / q ^ n ∈ B.carrier := by
  obtain ⟨c, hc⟩ := B.isCompact.bddAbove
  filter_upwards [eventually_gt_atTop c, eventually_gt_atTop 0] with x hx hx'
  obtain ⟨n, hn⟩ := h x hx'
  cases n with
  | ofNat n =>
    have hm : x ≤ x * q ^ n := le_mul_of_one_le_right hx'.le (one_le_pow₀ hq)
    exact False.elim (hx.not_ge (hm.trans (hc hn)))
  | negSucc n =>
    exact ⟨n + 1, by rw [div_eq_mul_inv]; exact hn⟩

namespace Activation.LowSensors

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {E ι : Type}

/- Sensors reach a low signal's required depth near its band. -/
def Reaches (S : Sensors (𝓞 K) E) (a : Low Q E) (ρ : ℝ) : Prop :=
  ∀ x ∈ a.S.carrier, ∀ y : ℝ, 0 < y → |log y - log x| ≤ ρ →
    ∃ t, S.Has a.x t ∧ a.v * y ≤ t.W y

variable {S T : Sensors (𝓞 K) E} {a : Low Q E} {ρ : ℝ}

lemma Reaches.mono (h : Reaches S a ρ)
    (hST : ∀ ⦃z t⦄, S.Has z t → T.Has z t) : Reaches T a ρ := by
  intro x hx y hy hd
  obtain ⟨t, ht, hw⟩ := h x hx y hy hd
  exact ⟨t, hST ht, hw⟩

lemma Reaches.covers (h : Reaches S a ρ) (hρ : 0 ≤ ρ) : S.Covers a.x Q.q a.v := by
  have hq : (1 : ℝ) ≤ Q.q := by exact_mod_cast Q.prime_q.one_lt.le
  filter_upwards [a.fundamental.covers.eventually hq] with x hx
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, h _ hn _ (a.S.pos_of_mem hn) (by simpa using hρ)⟩

namespace Resolution

variable (r : Resolution) [Fintype ι] (lows : ι → Low Q E)

/- The low sensors. -/
def sensors : Sensors (𝓞 K) E where
  I := Σ i, r.Index (lows i).S
  tent ij := r.tent (lows ij.1).v_pos ij.2
  z ij := (lows ij.1).x

lemma reaches (i : ι) : Reaches (r.sensors lows) (lows i) (r.η ^ 2) := by
  intro x hx y hy hd
  obtain ⟨j, hj⟩ := r.reach (lows i).v_pos hx hy hd
  exact ⟨_, ⟨⟨i, j⟩, rfl, rfl⟩, hj⟩

end Resolution
end Activation.LowSensors
end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Holds.lean -/
section

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open OAI.NumberTheory.Transcendence.Tensor Function

variable {R L X : Type} [CommRing R] [Finite L] {T : Bose R L X} {s : Plane}

/- A held label signal (at a site) tapped at intercept zero. -/
theorem Taps.holds {z : L → R} (h : T.label.center.Holds s z) :
    T.Taps (Signal.C z) ⟨s, 0⟩ := by
  suffices ∀ {u : Plane} {A : Type} {x : L → A}, T.label.center.Holds u x →
      ∀ f : A → R, T.Taps (Signal.C (f ∘ x)) ⟨u, 0⟩ from this h id
  intro u A x hx
  induction hx with
  | actual h =>
      intro f
      exact .has (fun _ _ e => congrArg f (h e))
  | @segment u v _ _ _ _ a b ha hb hab ih₁ ih₂ =>
      intro f
      have : a • (⟨u, 0⟩ : Pair) + b • (⟨v, 0⟩ : Pair) = ⟨a • u + b • v, 0⟩ :=
        Pair.ext rfl (by simp)
      rw [← this]
      exact .convex (ih₁ f) (ih₂ f) ha hb hab
  | @combine _ A B _ x y z' _ _ h ihx ihy =>
      intro f
      classical
      have hfac : FactorsThrough (f ∘ z') (fun l => (x l, y l)) :=
        fun _ _ e => congrArg f (h _ _ (Prod.mk.inj e).1 (Prod.mk.inj e).2)
      obtain ⟨g, eq⟩ := (factorsThrough_iff _).mp hfac
      -- Expand a function of both signals as a sum over the first signal's range.
      let δ (a b : A) : R := if a = b then 1 else 0
      let I := (Set.finite_range x).toFinset
      have : f ∘ z' = ∑ a ∈ I, (δ a ∘ x) * ((g ∘ Prod.mk a) ∘ y) := by
        rw [eq]
        funext l
        have : x l ∈ I := by simp [I]
        simp [Finset.sum_apply, δ, this]
      rw [this, map_sum]
      apply Taps.sum
      intro a _
      rw [map_mul]
      simpa only [zero_add] using (ihx (δ a)).mul (ihy (g ∘ Prod.mk a))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Low/Frob.lean -/
section

/- # Frobenius tag certificate of a sensor

A sensor on a Frobenius translate of a signal supplies a tag-one
certificate for the signal, with profile given by the same tent
rescaled by the prime. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField Primes
open OAI.NumberTheory.Transcendence.Arith (FinPlace)

variable {K : Type} [Field K] [NumberField K]
variable {L X : Type} {v : FinPlace K} {g : Gal(K/ℚ)}

/- Convert a read of a Frobenius translate to a tag-one certificate. -/
private lemma frobTag_aux {T : Bose v.whole L X} {x : L → 𝓞 K} {f : PL}
    (hf : IsFrob v g) (hr : T.Read (Signal.C (v.toWhole ∘ (g • x))) f) :
    T.Tag v.resPrime.val 1 (Signal.C (v.toWhole ∘ x)) (f.rescale v.resPrime.val) := by
  apply Bose.Tag.frob hr
  · have h : (v.resPrime.val : L → v.whole) ∣
        (v.toWhole ∘ x) ^ v.resPrime.val - v.toWhole ∘ (g • x) := by
      have each (l : L) : (v.resPrime.val : v.whole) ∣
          v.toWhole (x l) ^ v.resPrime.val - v.toWhole (g • x l) := by
        rw [← map_pow, ← map_sub]
        apply v.resPrime_dvd_whole hf.1
        rw [v.residue_toWhole_eq_zero]
        simpa using neg_mem (hf.2 (x l))
      choose y hy using each
      exact ⟨y, funext hy⟩
    simpa only [map_natCast, map_sub, map_pow] using map_dvd (Signal.C (X := X)) h
  · intro P
    have hp : (v.resPrime.val : ℝ) ≠ 0 := by exact_mod_cast v.resPrime.property.ne_zero
    rw [PL.rescale_apply, mul_div_cancel₀ _ hp, Nat.cast_smul_eq_nsmul]

namespace Activation.Sensors

open OAI.NumberTheory.Transcendence.Tensor (Plane)

lemma Has.frobTag {S : Sensors (𝓞 K) L} {z : L → 𝓞 K} {t : Tent}
    (V : View Plane L) (hf : IsFrob v g) (h : S.Has (g • z) t) :
    ((S.map v.toWhole).bose V).Tag v.resPrime.val 1 (Signal.C (v.toWhole ∘ z))
      (t.mask.profile.rescale v.resPrime.val) :=
  frobTag_aux hf ((h.map _).read V)

end Activation.Sensors
end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/High/Repeat.lean -/
section

/- # Scheduling a stage by adding batches one at a time

Near zero (i.e. as the log center tends to minus infinity), we will be able to add
a single batch cheaply, conditional on the batches installed thus far. Here we just
record the combinatorics of repeating such a step:
* hit specified log centers modulo any period one at a time;
* retain separation, so this stage itself can serve as a source of gain;
* by hitting the classes of a regular grid we cover the dilation classes. -/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real Filter

variable {r : Radius}

/- A family of centers with controlled mutual separation and upper bound.
We always have room for one more on the left, in the logarithmic coordinate. -/
structure Pool (r : Radius) (cap : ℝ) (stage : Stage) (hist : Hist) (centers : Finset ℝ) :
    Prop where
  apart : (centers : Set ℝ).Pairwise (fun z y => 2 * r.inner ≤ |z - y|)
  bound : ∀ z ∈ centers, z + r.inner ≤ cap
  used : ∀ z ∈ centers, Batch.mk stage z ∈ hist.flatten

variable {cap : ℝ} {stage : Stage} {hist : Hist} {centers : Finset ℝ}

private lemma Pool.enlarge (hp : Pool r cap stage hist centers) :
    ∀ᶠ z : ℝ in atBot, z ∉ centers ∧
      Pool r cap stage ([⟨stage, z⟩] :: hist) (insert z centers) := by
  have ev : ∀ᶠ z : ℝ in atBot, ∀ y ∈ centers, z ≤ y - 2 * r.inner :=
    (eventually_all_finset centers).mpr fun _ _ => eventually_le_atBot _
  filter_upwards [eventually_le_atBot (cap - r.inner), ev] with z hzcap hz
  constructor
  · intro h
    linarith [hz z h, r.inner_pos]
  constructor
  · rw [Finset.coe_insert]
    intro x hx y hy hne
    rcases hx with rfl | hx
    · rcases hy with rfl | hy
      · contradiction
      · exact le_abs.mpr (Or.inr (by linarith [hz y hy]))
    · rcases hy with rfl | hy
      · exact le_abs.mpr (Or.inl (by linarith [hz x hx]))
      · exact hp.apart hx hy hne
  · simpa only [Finset.forall_mem_insert] using And.intro (show z + r.inner ≤ cap by linarith)
      hp.bound
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp
    · simp only [List.flatten_cons, List.mem_append]
      exact Or.inr (hp.used x hx)

private lemma hit (target : ℝ) {period : ℝ} (hperiod : 0 < period)
    {P : ℝ → Prop} (hp : ∀ᶠ z in atBot, P z) : ∃ a : ℕ, P (target - a * period) := by
  obtain ⟨B, hB⟩ := eventually_atBot.1 hp
  obtain ⟨a, ha⟩ := exists_nat_gt ((target - B) / period)
  exact ⟨a, hB _ (by linarith [(div_lt_iff₀ hperiod).mp ha])⟩

/- Rate function (cost on histories) admits this stage expansion, with a certain
upper bound on the per-batch incremental cost, at any sufficiently small scale
depending on the history. -/
def Grow (cost : Hist → ℝ) (base : Hist) (stage : Stage) (step : ℝ) : Prop :=
  ∀ hist : Hist, base.flatten ⊆ hist.flatten →
    ∀ᶠ z : ℝ in atBot, cost ([⟨stage, z⟩] :: hist) ≤ cost hist + step

variable {cost : Hist → ℝ} {base : Hist} {step : ℝ}

private lemma assemble (grow : Grow cost base stage step) (r : Radius) (cap : ℝ)
    {period : ℝ} (hperiod : 0 < period) (target : ℕ → ℝ) (n : ℕ) :
    ∃ (hist : Hist) (centers : Finset ℝ), Pool r cap stage hist centers ∧
      centers.card = n ∧
      cost hist ≤ cost base + n * step ∧
      base.flatten ⊆ hist.flatten ∧
      ∀ i < n, ∃ a : ℕ, target i - a * period ∈ centers := by
  induction n with
  | zero =>
    refine ⟨base, ∅, ⟨?_, ?_, ?_⟩, ?_, ?_, List.Subset.refl _, ?_⟩ <;> simp
  | succ n ih =>
    obtain ⟨hist, centers, hp, hn, hc, hbase, ht⟩ := ih
    obtain ⟨a, hcost, hnew, hp'⟩ := hit (target n) hperiod
      ((grow hist hbase).and hp.enlarge)
    refine ⟨_, _, hp', by rw [Finset.card_insert_of_notMem hnew, hn], hcost.trans ?_, ?_, ?_⟩
    · rw [Nat.cast_succ]
      linarith
    · rw [List.flatten_cons]
      exact fun _ h => List.mem_append_right _ (hbase h)
    · intro i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | h
      · exact ⟨a, Finset.mem_insert_self ..⟩
      · obtain ⟨j, hj⟩ := ht i h
        exact ⟨j, Finset.mem_insert_of_mem hj⟩

/- Assemble separated centers, to act as a pool for the next stage. -/
lemma Grow.pool (grow : Grow cost base stage step) (r : Radius) (cap : ℝ) (n : ℕ) :
    ∃ (hist : Hist) (centers : Finset ℝ), Pool r cap stage hist centers ∧
      centers.card = n ∧ cost hist ≤ cost base + n * step := by
  obtain ⟨_, _, hp, hn, hc, _⟩ := assemble grow r cap one_pos (fun _ => 0) n
  exact ⟨_, _, hp, hn, hc⟩

/- Assemble a schedule covering every class modulo a given period. -/
lemma Grow.covers (grow : Grow cost base stage step) (r : Radius)
    {ell : ℝ} (hell : 1 < ell) {n : ℕ} (hn : 0 < n) (hmesh : log ell / n ≤ r.inner) :
    ∃ hist, Covers r hist ell ∧ cost hist ≤ cost base + n * step := by
  let mesh := log ell / n
  have hell' : 0 < log ell := log_pos hell
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm : 0 < mesh := div_pos hell' hn'
  obtain ⟨hist, _, hp, _, hc, _, ht⟩ :=
    assemble grow r 0 hell' (fun i => i * mesh) n
  refine ⟨hist, ?_, hc⟩
  filter_upwards [eventually_ge_atTop 1] with s hs
  have hs' : 0 < s := one_pos.trans_le hs
  let k : ℕ := ⌊log s / mesh⌋₊
  have hk₁ : (k : ℝ) * mesh ≤ log s :=
    (le_div_iff₀ hm).mp (Nat.floor_le (div_nonneg (log_nonneg hs) hm.le))
  have hk₂ : log s < (k + 1 : ℝ) * mesh :=
    (div_lt_iff₀ hm).mp (Nat.lt_floor_add_one _)
  -- Reduce the grid index modulo n.
  let i := k % n
  let j := k / n
  have hdiv : (i : ℝ) + n * (j : ℝ) = k := by exact_mod_cast Nat.mod_add_div k n
  obtain ⟨a, ha⟩ := ht i (Nat.mod_lt k hn)
  have hpow : 0 < ell ^ (j + a) := pow_pos (one_pos.trans hell) _
  refine ⟨j + a, _, hp.used _ ha, Batch.mem_core.mpr ⟨div_pos hs' hpow, ?_⟩⟩
  simp only [log_div hs'.ne' hpow.ne', log_pow, Nat.cast_add]
  have hsub :
      log s - (j + a : ℝ) * log ell - (i * mesh - a * log ell) = log s - k * mesh := by
    rw [← hdiv, show log ell = mesh * n from (div_mul_cancel₀ _ hn'.ne').symm]
    ring
  rw [hsub, abs_of_nonneg (sub_nonneg.mpr hk₁)]
  exact le_trans (by linarith : log s - k * mesh ≤ mesh) hmesh

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Extraction/Reduction.lean -/
section

/- # Residue cost comparison assumption

Used in extraction for both digit copies and the auxiliary prime. -/

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction

/- Integral tensors do not get more expensive under reduction.
In particular the pressure of the catalyst system in characteristic zero
can be bounded below after reduction. -/
def IsReduction {A R k : Type} [Field A] [CommRing R] [Field k]
    (P : Pricing R A) (ρ : R →+* k) (J : ColdPrice k) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → R),
    J.val L (ρ ∘ T) ≤ P.price.val L (P.map ∘ T)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction

end
