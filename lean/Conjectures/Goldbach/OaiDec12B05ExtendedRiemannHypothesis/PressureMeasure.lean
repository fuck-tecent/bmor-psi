import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Localization.Defs
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.SeriesBlocks
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.SharedMvPolynomial
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PriceJoint

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Bose/Mono.lean -/
section

/- # Pressure monotonicity

If a system embeds into another (preserving taps, possibly renaming
rows), the pressure of the former is bounded above by that of the
latter.

1. We first treat literal inclusion of the taps, allowing the taps
   of the first system to use the same tap of the second many times.
2. We prove that if a tap is derivable according to the rules
   (`Bose.Taps`), then it can be explicitly included for free — and
   this remains true in extensions.
3. The theorem follows by iterating. -/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open Graded

variable {R K L X Y : Type} [CommRing R] [Field K]

/- ## Literal presence of taps -/

/- The system literally includes the specified tap. -/
private def Includes (T : Bose R L X) (z : Signal R L X) (a : Pair) : Prop :=
  ∃ i : T.I, T.tap i = z ∧ T.loc i = a

/- Literal extension on the same rows. -/
private structure Sub (T U : Bose R L X) : Prop where
  label : U.label = T.label
  row : U.row = T.row
  taps (i : T.I) : U.Includes (T.tap i) (T.loc i)

private lemma Includes.addTap {T : Bose R L X} {b : Pair} {y : Signal R L X}
    (h : T.Includes y b) (a : Pair) (z : Signal R L X) :
    (T.addTap a z).Includes y b := by
  obtain ⟨i, hi⟩ := h
  exact ⟨Sum.inl i, hi⟩

private lemma Sub.addTap {T U : Bose R L X}
    (h : T.Sub U) (a : Pair) (z : Signal R L X) : T.Sub (U.addTap a z) :=
  ⟨h.label, h.row, fun i => (h.taps i).addTap a z⟩

-- Variation of `mapDomain_apply` for noninjective f.
private lemma fiber {A B : Type} [Finite A] (f : A → B) (x y : A →₀ ℕ) (b : B)
    (h : ∀ a, f a = b → x a = y a) :
    x.mapDomain f b = y.mapDomain f b := by
  classical
  let := Fintype.ofFinite A
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.mapDomain, Finsupp.sum_apply,
    Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp)]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : f a = b
  · rw [h _ ha]
  · simp [ha]

variable [Graded.Law] [Finite L] [Finite X] [Finite Y]
  (P : Pricing R K) (t : ℝ)

private lemma press_mono_literal (T : Bose R L X) (U : Bose R L Y)
    {f : X → Y} (hf : Function.Injective f) (hl : T.label.center ≤ U.label.center)
    (hr : ∀ x, U.row (f x) = T.row x)
    (hi : ∀ i, U.Includes (Signal.rename f (T.tap i)) (T.loc i))
    (w : BoseWeight K L X) :
    T.press P t w ≤ U.press P t (BoseWeight.rename f w) := by
  choose g ht hg using hi
  -- Send row indices via f; gather tap powers along g.
  refine press_le_copy P t U T _ _ (fun d => (d.1.mapDomain f, d.2.mapDomain g)) hl ?_ ?_ ?_
  · intro s d e h
    simp only [View.rel_comap, seat_rel] at h ⊢
    constructor
    · intro y hy
      refine fiber _ _ _ _ ?_
      rintro x rfl
      exact h.1 x (by rwa [← hr])
    · intro j hj
      refine fiber _ _ _ _ ?_
      rintro i rfl
      exact h.2 i (by rwa [← hg])
  · intro l d
    have h : U.powers (d.2.mapDomain g) = Signal.rename f (T.powers d.2) := by
      unfold powers
      rw [Finsupp.prod_mapDomain_index (by simp) (by simp [pow_add]), map_finsuppProd]
      simp only [ht, map_pow]
    simp only [entry, h, series_rename, BoseWeight.rename_apply, ← map_mul]
    simpa only [Finsupp.embDomain_eq_mapDomain] using!
      (MvPowerSeries.coeff_embDomain_rename ⟨f, hf⟩ _ d.1).symm
  · intro _ d _
    simp only [score, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.sum_mapDomain_index_inj hf]
    rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
    simp only [hr, hg, le_refl]

private lemma press_addTap_includes {T : Bose R L X} {z : Signal R L X} {a : Pair}
    (h : T.Includes z a) (w : BoseWeight K L X) :
    (T.addTap a z).press P t w ≤ T.press P t w := by
  nth_rw 2 [← BoseWeight.rename_id w]
  refine press_mono_literal P t (T.addTap a z) T Function.injective_id le_rfl (fun _ => rfl) ?_ w
  rintro (i | _) <;> rw [Signal.rename_id]
  · exact ⟨i, rfl, rfl⟩
  · exact h

/- ## Convexity -/

/- Joint convexity in all leg pair placements. -/
lemma press_convex (T : Bose R L X) (r₁ r₂ : X → Pair) (a₁ a₂ : T.I → Pair)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
    (w : BoseWeight K L X) :
    (T.place (u • r₁ + v • r₂) (u • a₁ + v • a₂)).press P t w ≤
      (u : EReal) * (T.place r₁ a₁).press P t w + (v : EReal) * (T.place r₂ a₂).press P t w := by
  rw [← table_pressure, ← table_pressure, ← table_pressure]
  refine (Graded.Law.press P.price).convex
    ((T.place r₁ a₁).table P t w)
    ((T.place r₂ a₂).table P t w)
    ((T.place (u • r₁ + v • r₂) (u • a₁ + v • a₂)).table P t w)
    rfl rfl rfl rfl hu hv hs
    (fun _ => rfl) (fun _ => rfl) (fun d => le_of_eq ?_)
  have comb {A : Type} (e : A →₀ ℕ) (b c : A → Pair) :
      e.sum (fun i n => (n : ℝ) * ((u • b + v • c) i).b) =
        u * e.sum (fun i n => (n : ℝ) * (b i).b) +
        v * e.sum (fun i n => (n : ℝ) * (c i).b) := by
    rw [Finsupp.mul_sum, Finsupp.mul_sum, ← Finsupp.sum_add]
    congr 1
    funext i n
    simp only [Pi.add_apply, Pi.smul_apply, Pair.add_b, Pair.smul_b, smul_eq_mul]
    ring
  simp only [table, score, AddMonoidHom.coe_mk, ZeroHom.coe_mk, place, comb]
  ring

private lemma press_addTap_combo (T : Bose R L X) (z : Signal R L X) (a b : Pair)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
    (w : BoseWeight K L X) {c : EReal}
    (ha : (T.addTap a z).press P t w ≤ c) (hb : (T.addTap b z).press P t w ≤ c) :
    (T.addTap (u • a + v • b) z).press P t w ≤ c := by
  have h := press_convex P t (T.addTap a z) T.row T.row
    (T.addTap a z).loc (T.addTap b z).loc hu hv hs w
  have e : u • (T.addTap a z).loc + v • (show (T.addTap a z).I → Pair from (T.addTap b z).loc) =
      (T.addTap (u • a + v • b) z).loc := by
    funext i
    rcases i with i | i
    · change u • T.loc i + v • T.loc i = T.loc i
      rw [← add_smul, hs, one_smul]
    · rfl
  rw [e, ← add_smul, hs, one_smul] at h
  have hu' : (0 : EReal) ≤ u := by exact_mod_cast hu
  have hv' : (0 : EReal) ≤ v := by exact_mod_cast hv
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left ha hu')
    (mul_le_mul_of_nonneg_left hb hv')).trans ?_)
  rw [← EReal.right_distrib_of_nonneg hu' hv', ← EReal.coe_add, hs, EReal.coe_one, one_mul]

/- ## Free taps -/

variable {t : ℝ} (ht : 0 < t)
include ht

open OAI.NumberTheory.Transcendence.Tensor

private lemma press_addTap_lower (T : Bose R L X) (z : Signal R L X)
    (s : Plane) {a b : ℝ} (h : b ≤ a) (w : BoseWeight K L X) :
    (T.addTap ⟨s, b⟩ z).press P t w ≤ (T.addTap ⟨s, a⟩ z).press P t w := by
  refine press_le_copy P t (T.addTap ⟨s, a⟩ z) (T.addTap ⟨s, b⟩ z) w w id
    le_rfl ?_ (fun _ _ => rfl) ?_
  · intro _ _ _
    simp only [View.rel_comap, id_eq, seat_addTap]
    exact id
  · intro l e _
    rw [score_split, score_split]
    simp only [id_eq]
    gcongr

/- A tap derivable in a starting system is free in any literal tap extension. -/
private lemma Taps.free {T U : Bose R L X} {z : Signal R L X} {a : Pair}
    (hz : T.Taps z a) (h : T.Sub U) (w : BoseWeight K L X) :
    (U.addTap a z).press P t w ≤ U.press P t w := by
  induction hz generalizing U with
  | tap i => exact press_addTap_includes P t (h.taps i) w
  | row x =>
    rw [← h.row]
    exact press_addTap_row ..
  | has hx =>
    exact press_addTap_C U P t w _ (h.label.symm ▸ hx) (.inl rfl)
  | zero a =>
    simpa only [map_zero] using press_addTap_C U P t w a (z := 0)
      (fun _ _ _ => rfl) (.inr rfl)
  | add _ _ ix iy =>
    exact (press_addTap_add ..).trans ((iy (h.addTap ..)).trans (ix h))
  | mul _ _ ix iy =>
    exact (press_addTap_mul ..).trans ((iy (h.addTap ..)).trans (ix h))
  | convex _ _ hu hv hs ia ib =>
    exact press_addTap_combo P t U _ _ _ hu hv hs w (ia h) (ib h)
  | lower _ he ia =>
    exact (press_addTap_lower P ht U _ _ he w).trans (ia h)

/- Simultaneously make a finite list of taps explicit. -/
private lemma realize {J : Type} {T : Bose R L X}
    {a : J → Pair} {z : J → Signal R L X} (hz : ∀ j, T.Taps (z j) (a j))
    (w : BoseWeight K L X) (s : Finset J) :
    ∃ U : Bose R L X, T.Sub U ∧ (∀ j ∈ s, U.Includes (z j) (a j)) ∧
      U.press P t w ≤ T.press P t w := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨T, ⟨rfl, rfl, fun i => ⟨i, rfl, rfl⟩⟩, by simp, le_rfl⟩
  | cons j _ _ ih =>
    obtain ⟨U, h, hi, hp⟩ := ih
    refine ⟨U.addTap (a j) (z j), h.addTap .., ?_, ((hz j).free P ht h w).trans hp⟩
    intro i him
    rcases Finset.mem_cons.mp him with rfl | him
    · exact ⟨Sum.inr (), rfl, rfl⟩
    · exact (hi _ him).addTap ..

/- Pressure monotonicity under embedding. -/
lemma press_mono {T : Bose R L X} {U : Bose R L Y}
    {f : X → Y} (h : T.Embeds U f) (w : BoseWeight K L X) :
    T.press P t w ≤ U.press P t (BoseWeight.rename f w) := by
  let := Fintype.ofFinite T.I
  obtain ⟨V, hV, hi, hp⟩ := realize P ht h.tap (BoseWeight.rename f w) Finset.univ
  refine (press_mono_literal P t T V h.inj ?_ ?_ (fun i => hi i (Finset.mem_univ i)) w).trans hp
  · rw [hV.label]
    exact h.label
  · rw [hV.row]
    exact h.row

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Split.lean -/
section

/- # Extracting a block of power-series variables (right block outermost)

A version of `sumEquiv` useful for extracting coefficients
in fresh variables added to an existing system. Includes a pure-tensor
coefficient rule over a commutative semiring. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks

open MvPowerSeries

variable {σ τ R : Type*} [CommSemiring R]

/- Collect the fresh variables on the outside. -/
def sumEquivRight :
    MvPowerSeries (σ ⊕ τ) R ≃ₐ[R] MvPowerSeries τ (MvPowerSeries σ R) :=
  (renameEquiv R (Equiv.sumComm σ τ)).trans sumEquiv

lemma coeff_sumEquivRight (a : MvPowerSeries (σ ⊕ τ) R) (s t) :
    coeff s (coeff t (sumEquivRight a)) = coeff (sumIndex (s, t)) a := by
  rw [sumEquivRight, AlgEquiv.trans_apply, coeff_sumEquiv, renameEquiv_apply]
  let e := Equiv.sumComm σ τ
  have h : (sumIndex (s, t)).embDomain e.toEmbedding = sumIndex (t, s) := by
    rw [Finsupp.embDomain_eq_mapDomain]
    ext i
    obtain ⟨i, rfl⟩ := e.surjective i
    refine (Finsupp.mapDomain_apply_of_injective e.injective _ i).trans ?_
    cases i <;> rfl
  rw [← h]
  exact coeff_embDomain_rename e.toEmbedding _ _

@[simp] lemma sumEquivRight_X_inl (i : σ) :
    sumEquivRight (X (Sum.inl i) : MvPowerSeries (σ ⊕ τ) R) = C (X i) := by
  simp [sumEquivRight]

@[simp] lemma sumEquivRight_X_inr (j : τ) :
    sumEquivRight (X (Sum.inr j) : MvPowerSeries (σ ⊕ τ) R) = X j := by
  simp [sumEquivRight]

@[simp] lemma sumEquivRight_C (r : R) :
    sumEquivRight (C r : MvPowerSeries (σ ⊕ τ) R) = C (C r) := by
  simp [sumEquivRight]

private lemma map_inl (s : σ →₀ ℕ) :
    s.mapDomain Sum.inl = sumIndex (s, (0 : τ →₀ ℕ)) := by
  ext (i|i)
  · exact Finsupp.mapDomain_apply_of_injective Sum.inl_injective _ i
  · exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)

@[simp] lemma sumEquivRight_rename_inl [Finite σ] (a : MvPowerSeries σ R) :
    sumEquivRight (τ := τ) (rename Sum.inl a) = C a := by
  classical
  apply ext_blocks
  intro t s
  rw [coeff_sumEquivRight, coeff_rename, coeff_C]
  split
  · subst t
    rw [Finset.sum_eq_single s]
    · simp [map_inl]
    · simp [map_inl]
  · rw [map_zero]
    rw [Finset.sum_eq_zero]
    simp [map_inl]
    grind

private lemma map_inr (t : τ →₀ ℕ) :
    t.mapDomain Sum.inr = sumIndex ((0 : σ →₀ ℕ), t) := by
  ext (i|i)
  · exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  · exact Finsupp.mapDomain_apply_of_injective Sum.inr_injective _ i

@[simp] lemma sumEquivRight_rename_inr [Finite τ] (a : MvPowerSeries τ R) :
    sumEquivRight (σ := σ) (rename Sum.inr a) = map C a := by
  classical
  apply ext_blocks
  intro t s
  rw [coeff_sumEquivRight, coeff_rename, coeff_map, coeff_C]
  split
  · subst s
    rw [Finset.sum_eq_single t]
    · simp [map_inr]
    · simp [map_inr]
  · rw [Finset.sum_eq_zero]
    simp [map_inr]
    grind

lemma coeff_block_mul [Finite σ] [Finite τ] (s t)
    (a : MvPowerSeries σ R) (b : MvPowerSeries τ R) :
    coeff (sumIndex (s, t)) (rename Sum.inl a * rename Sum.inr b) =
      coeff s a * coeff t b := by
  rw [← coeff_sumEquivRight, map_mul, sumEquivRight_rename_inl,
    sumEquivRight_rename_inr, coeff_C_mul, coeff_map, coeff_mul_C]

end OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Bose/Slices.lean -/
section

/- # Translating a block of variables

We derive the coefficient identity for Bose row translation.
Slice a series in variables `X ⊕ Y` by `Y`-degree. Each slice is a
monomial over `K⟦X⟧`. We translate the `Y` variables of each slice and add
back up (requiring coefficientwise convergence). Coefficients use
the polynomial Hasse calculus.

* `HasShift` says that the translated slices of a series sum to another
  series.
* `HasShift.coeff_formula` is the identity with binomial multipliers.
* `HasShift.of_poly` is the case of a `Y`-polynomial with arbitrary shifts.
* `HasShift.of_continuous` works on any series, given a continuous ring
  hom realizing the shift (e.g., formal-series substitution).

In applications `K` will have the discrete topology here, regardless
of any analytic prices; the resulting coefficient sums are finite. -/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Slices

open MvPowerSeries WithPiTopology
open OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks

variable {K X Y : Type} [CommSemiring K]

/- Include `Y`-polynomials into series. -/
def embed :
    MvPolynomial Y (MvPowerSeries X K) →+* MvPowerSeries (X ⊕ Y) K :=
  sumEquivRight.symm.toAlgHom.toRingHom.comp MvPolynomial.coeToMvPowerSeries.ringHom

/- Coefficient series at given `Y` degree. -/
def slice (F : MvPowerSeries (X ⊕ Y) K) (e : Y →₀ ℕ) : MvPowerSeries X K :=
  coeff e (sumEquivRight F)

lemma coeff_flat (F : MvPowerSeries (X ⊕ Y) K) (d : X →₀ ℕ) (e : Y →₀ ℕ) :
    coeff (d.sumElim e) F = coeff d (slice F e) :=
  (coeff_sumEquivRight F d e).symm

lemma sumEquivRight_embed (p : MvPolynomial Y (MvPowerSeries X K)) :
    sumEquivRight (embed p) = ↑p :=
  sumEquivRight.apply_symm_apply _

lemma slice_embed (p : MvPolynomial Y (MvPowerSeries X K)) (e : Y →₀ ℕ) :
    slice (embed p) e = MvPolynomial.coeff e p := by
  rw [slice, sumEquivRight_embed]
  rfl

lemma embed_X (y : Y) :
    embed (X := X) (K := K) (MvPolynomial.X y) = MvPowerSeries.X (.inr y) := by
  apply sumEquivRight.injective
  rw [sumEquivRight_embed, MvPolynomial.coe_X, sumEquivRight_X_inr]

lemma embed_C [Finite X] (p : MvPowerSeries X K) :
    embed (Y := Y) (MvPolynomial.C p) = rename Sum.inl p := by
  apply sumEquivRight.injective
  rw [sumEquivRight_embed, MvPolynomial.coe_C, sumEquivRight_rename_inl]

lemma slice_mul_rename [Finite X]
    (F : MvPowerSeries (X ⊕ Y) K) (p : MvPowerSeries X K) (e : Y →₀ ℕ) :
    slice (F * rename Sum.inl p) e = slice F e * p := by
  rw [slice, map_mul, sumEquivRight_rename_inl, coeff_mul_C, slice]

variable [TopologicalSpace K]

lemma hasSum_slice (F : MvPowerSeries (X ⊕ Y) K) :
    HasSum (fun e => embed (MvPolynomial.monomial e (slice F e))) F := by
  classical
  rw [hasSum_iff_hasSum_coeff]
  intro i
  obtain ⟨⟨d, e⟩, rfl⟩ := sumIndex.surjective i
  rw [show sumIndex (d, e) = d.sumElim e from rfl]
  simp only [coeff_flat, slice_embed, MvPolynomial.coeff_monomial]
  let f n := coeff d (if n = e then slice F n else 0)
  rw [show coeff d (slice F e) = f e by simp [f]]
  exact hasSum_single (f := f) e fun n hn => by simp [f, hn]

/- Translate slice-by-slice. -/
def HasShift (a : Y → MvPowerSeries X K) (F G : MvPowerSeries (X ⊕ Y) K) : Prop :=
  HasSum (fun e =>
    embed (MvPolynomial.translate a (MvPolynomial.monomial e (slice F e)))) G

namespace HasShift

lemma of_poly (a : Y → MvPowerSeries X K) (p : MvPolynomial Y (MvPowerSeries X K)) :
    HasShift a (embed p) (embed (MvPolynomial.translate a p)) := by
  simp only [HasShift, slice_embed]
  have h := congrArg (fun q => embed (MvPolynomial.translate a q)) (MvPolynomial.as_sum p)
  simp only [map_sum] at h
  rw [h]
  refine hasSum_sum_of_ne_finset_zero fun e he => ?_
  simp only [MvPolynomial.mem_support_iff, not_not] at he
  simp [he]

variable [Finite X] {a : Y → MvPowerSeries X K}

lemma of_continuous (f : MvPowerSeries (X ⊕ Y) K →+* MvPowerSeries (X ⊕ Y) K)
    (hf : Continuous f)
    (hc : ∀ p, f (rename Sum.inl p) = rename Sum.inl p)
    (hx : ∀ y, f (MvPowerSeries.X (.inr y)) = MvPowerSeries.X (.inr y) + rename Sum.inl (a y))
    (F : MvPowerSeries (X ⊕ Y) K) : HasShift a F (f F) := by
  have h (p) : embed (MvPolynomial.translate a p) = f (embed p) := by
    induction p using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.translate_C, embed_C, hc]
    | add _ _ i j => simp only [map_add, i, j]
    | mul_X _ _ i =>
      simp only [map_mul, i, MvPolynomial.translate_X, map_add, embed_X, embed_C, hx, add_comm]
  exact ((hasSum_slice F).map f hf).congr_fun fun _ => h _

/- A branch with index `j` requests an extra multiplier and extra row
degrees directly on the *untranslated* series. -/
lemma coeff_formula {F G : MvPowerSeries (X ⊕ Y) K} (h : HasShift a F G)
    (d : X →₀ ℕ) (e : Y →₀ ℕ) :
    HasSum (fun j =>
      coeff (d.sumElim (e + j)) (F * rename Sum.inl (j.prod fun y n => a y ^ n)) *
        ((e + j).choose e : K)) (coeff (d.sumElim e) G) := by
  have hs := hasSum_iff_hasSum_coeff.mp h (d.sumElim e)
  simp only [coeff_flat, slice_embed, MvPolynomial.coeff_translate_monomial] at hs
  simp only [coeff_flat, slice_mul_rename]
  -- discard terms indexed by degrees not dominating e
  refine (((add_right_injective e).hasSum_iff ?_).mpr hs).congr_fun (fun j => ?_)
  · intro i hi
    have hle : ¬ e ≤ i := fun h => hi ⟨i - e, add_tsub_cancel_of_le h⟩
    rw [Finsupp.choose_eq_zero_iff.mpr hle]
    simp
  · rw [Function.comp_apply, add_tsub_cancel_left, mul_assoc, ← nsmul_eq_mul, map_nsmul,
      nsmul_eq_mul, mul_comm]

end HasShift

end OAI.NumberTheory.ExtendedRiemannHypothesis.Slices

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Sector/Rate.lean -/
section

/- # Relating pressure comparisons to sector cost bounds -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

variable {K L X I : Type} [Field K] [Finite L] [Finite X] [Finite I]
    {v : AbsoluteValue K ℝ} {n : ℕ} {d : Deg X I}

section
variable (a : Graded K L X I) (p : PlanePrice v)

theorem cost_eq_bot :
    a.cost p n d = ⊥ ↔ a.sector n d = 0 :=
  p.cost_eq_bot_of_separates (a.sectorView_separates ..)

theorem cost_eq (hn : 0 < n) (h : a.sector n d ≠ 0) :
    a.cost p n d = ↑(n * a.rate p n d - a.score d) := by
  unfold rate
  rw [mul_div_cancel₀ _ (by positivity), add_sub_cancel_right]
  cases hc : a.cost p n d with
  | bot => exact (h ((a.cost_eq_bot p).mp hc)).elim
  | coe => rfl

theorem cost_lower_iff (hn : 0 < n) (x : ℝ) :
    ↑(n * x - a.score d) ≤ a.cost p n d ↔ a.sector n d ≠ 0 ∧ x ≤ a.rate p n d := by
  by_cases h : a.sector n d = 0
  · simp [(a.cost_eq_bot p).mpr h, h]
  · rw [a.cost_eq p hn h, WithBot.coe_le_coe, sub_le_sub_iff_right,
      mul_le_mul_iff_right₀ (by positivity), and_iff_right h]

theorem le_pressure (hn : 0 < n) {x : ℝ}
    (h : ↑(n * x - a.score d) ≤ a.cost p n d) : (x : EReal) ≤ a.pressure p := by
  obtain ⟨hs, hr⟩ := (a.cost_lower_iff p hn x).mp h
  exact (EReal.coe_le_coe hr).trans (a.rate_le_pressure p hn hs)

end

variable {K' L' : Type} [Field K'] [Finite L']
    {a : Graded K L X I} {b : Graded K' L' X I}
    {p : PlanePrice v} {v' : AbsoluteValue K' ℝ} {q : PlanePrice v'} {β : ℝ}

theorem pressure_add_le (hs : a.score = b.score)
    (h : ∀ n, 0 < n → ∀ d, a.cost p n d + ↑(n * β) ≤ b.cost q n d) :
    a.pressure p + β ≤ b.pressure q := by
  apply EReal.add_le_of_forall_lt
  intro x hx y hy
  obtain ⟨n, hn, d, hne, hr⟩ := (a.lt_pressure_iff).mp hx
  refine (add_le_add hr.le hy.le).trans ?_
  rw [← EReal.coe_add]
  apply b.le_pressure q hn (d := d)
  refine le_trans ?_ (h n hn d)
  rw [a.cost_eq p hn hne, hs, ← WithBot.coe_add, WithBot.coe_le_coe]
  exact le_of_eq (by ring)

theorem pressure_le_add (hs : a.score = b.score)
    (h : ∀ n, 0 < n → ∀ d, a.cost p n d ≤ b.cost q n d + ↑(n * β)) :
    a.pressure p ≤ b.pressure q + β := by
  rw [← EReal.sub_le_iff_le_add (by simp) (by simp), sub_eq_add_neg, ← EReal.coe_neg]
  refine pressure_add_le hs fun n hn d => le_trans (add_le_add_left (h n hn d) _) ?_
  rw [add_assoc, ← WithBot.coe_add, ← mul_add, add_neg_cancel, mul_zero,
    WithBot.coe_zero, add_zero]

theorem pressure_le_of_cost_le (hs : a.score = b.score)
    (h : ∀ n, 0 < n → ∀ d, a.cost p n d ≤ b.cost q n d) :
    a.pressure p ≤ b.pressure q := by
  rw [← add_zero (a.pressure p), ← EReal.coe_zero]
  exact pressure_add_le hs (by simpa using h)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Sector/Comparison.lean -/
section

/- # Blocking a local transformation: price comparison

We apply the identity `Transform.output_eq_sum`.
* `Transform.cost_piece`: the cost of each summand is bounded by
  the cost of a single source sector.
* `Transform.pick`: by a price bound on sums, pick a near-optimal
  source sector, now also accounting for scores.
* `Transform.pressure`: pass to the limit to complete the comparison. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor Filter
open scoped Topology

variable {K L X I L' Y J : Type} [Field K] [Finite X] [Finite I] [Finite Y] [Finite J]
    [Finite L']

namespace Transform

variable {v : AbsoluteValue K ℝ}
    {a : Graded K L X I} {b : Graded K L' Y J}
    {η : ℝ} {R Q : Type} [CommSemiring R] (T : Transform v a b η R Q)
    {m n : ℕ} {d : Deg X I} {e : Deg Y J}
    (p : PlanePrice v)

theorem cost_output (m n : ℕ) (e : Deg Y J) :
    m • b.cost p n e ≤ p.cost (T.dstView m n e) (T.output m n e) := by
  rw [cost, ← p.cost_tpow]
  refine le_trans (p.cost_mono T.sectorView_le _) ?_
  rw [p.cost_comap]
  refine le_of_eq (congrArg _ ?_)
  funext y
  by_cases h : y ∈ Set.range T.attach
  · obtain ⟨x, rfl⟩ := h
    rw [View.push_injective _ T.attach_injective, T.output_attach]
  · rw [View.push_of_notMem _ _ h]
    exact (not_ne_iff.mp (mt (T.mem_range_attach y) h)).symm

private theorem extraView_eq (m n : ℕ) (e : Deg Y J) :
    (T.extraLayout m n e).view =
      (((b.degreeView.pow n).comap Word.val).pow m).prod (View.atom T.s _) := by
  rw [← b.view_wordLayout]
  rfl

private theorem pure (m n : ℕ) (d : Deg X I) (e : Deg Y J) :
    ((a.sectorView (m * n) d).prod (T.extraLayout m n e).view).Pure
      (fun w => ∏ i, T.U (w.1.1 i) (w.1.2 i) (T.deg w.2 i) (w.2.2 i)) := by
  rw [T.extraView_eq]
  refine View.pure_prod (fun i _ =>
    T.hp.pull (f := fun w : Indices L (m * n) d × T.Extra m n e =>
      (w.1.1 i, w.1.2 i, T.deg w.2 i, w.2.2 i)) ?_)
  intro s x y h
  let j := finProdFinEquiv.symm i
  exact ⟨h.1.1 i, h.1.2 i, h.2.1 j.1 j.2, fun hs => congrArg Subtype.val (congrFun (h.2.2 hs) i)⟩

theorem cost_piece [Finite L] (m n : ℕ) (d : Deg X I) (e : Deg Y J) :
    p.cost (T.dstView m n e) (T.piece m n e d) ≤ a.cost p (m * n) d := by
  classical
  let C : Subring K :=
    { carrier := {x | v x ≤ 1}
      zero_mem' := (map_zero v).trans_le zero_le_one
      one_mem' := (map_one v).le
      neg_mem' := fun h => (v.map_neg _).trans_le h, add_mem' := fun h k => (p.ultra ..).trans (max_le h k)
      mul_mem' := fun h k =>
        (map_mul v _ _).trans_le ((mul_le_of_le_one_left (v.nonneg _) h).trans k) }
  let := Fintype.ofFinite (Indices L (m * n) d)
  refine p.cost_kernel_image (R := C) (fun _ => id) (f := fun x => T.f ∘ x.1) ?_
    ((T.pure m n d e).hom (T.φ.codRestrict C T.hv)) ?_
  · exact fun _ _ _ h i => T.hf (h.1 i)
  · intro y z
    rw [piece, finsum_eq_sum_of_fintype, ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [term, Finset.prod_mul_distrib, ← map_prod]
    rfl

private theorem sites :
    ∃ S : Finset Plane, S.Nonempty ∧ ∀ m n e, (T.dstView m n e).supp ⊆ S := by
  have hfin := T.B.finite_supp.union (b.degreeView.finite_supp.union (Set.finite_singleton T.s))
  refine ⟨hfin.toFinset, ⟨T.s, hfin.mem_toFinset.mpr (Or.inr (Or.inr rfl))⟩, fun m n e => ?_⟩
  rw [Set.Finite.coe_toFinset, dstView, T.extraView_eq]
  exact (View.supp_prod ..).trans (Set.union_subset_union (View.supp_pow ..)
    ((View.supp_prod ..).trans (Set.union_subset_union
      ((View.supp_pow ..).trans ((View.supp_comap ..).trans (View.supp_pow ..)))
      (View.supp_atom ..))))

variable [Finite L]

/- Choose a contributing source total degree almost matching the target rate. -/
theorem pick :
    ∃ w : ℝ, ∀ {m n : ℕ} (_ : 0 < m) (_ : 0 < n) {e} (_ : b.sector n e ≠ 0)
      (t : Finset (Deg X I)) (_ : t.Nonempty) (_ : ∀ d, T.Live m n e d → d ∈ t),
    ∃ d ∈ t, a.sector (m * n) d ≠ 0 ∧
      b.rate p n e - η - w * (Real.log t.card / (m * n : ℕ)) ≤ a.rate p (m * n) d := by
  obtain ⟨S, hS, hs⟩ := T.sites
  refine ⟨Flat.width S, ?_⟩
  intro m n hm hn e hb t hne ht
  have : Nonempty (t : Type) := ⟨⟨_, hne.choose_spec⟩⟩
  obtain ⟨⟨d, hd⟩, h⟩ := p.cost_exists_term hS (hs m n e) (fun d : t => T.piece m n e d)
  rw [Finset.sum_coe_sort, ← T.output_eq_sum t ht, Fintype.card_coe] at h
  have hcost := (T.cost_output p m n e).trans h
  rw [b.cost_eq p hn hb, ← WithBot.coe_nsmul, nsmul_eq_mul] at hcost
  have hp : T.piece m n e d ≠ 0 := by
    intro hz
    rw [hz, p.cost_zero, WithBot.bot_add, le_bot_iff] at hcost
    exact WithBot.coe_ne_bot hcost
  refine ⟨d, hd, (a.cost_lower_iff p (mul_pos hm hn) _).mp ?_⟩
  apply (WithBot.add_le_add_iff_right
    (WithBot.coe_ne_bot (a := Flat.width S * Real.log t.card))).mp
  refine le_trans ?_ (hcost.trans (add_le_add_left (T.cost_piece p m n d e) _))
  rw [← WithBot.coe_add, WithBot.coe_le_coe, mul_sub, ← mul_div_assoc,
    mul_div_cancel₀ _ (by positivity)]
  have hscore := T.score (T.live hp)
  rw [Nat.cast_mul] at hscore ⊢
  linarith only [hscore]

include T in
theorem pressure : b.pressure p ≤ a.pressure p + η := by
  classical
  refine pressure_le _ (fun n hn e hb => ?_)
  rw [← EReal.sub_le_iff_le_add (by simp) (by simp), ← EReal.coe_sub]
  obtain ⟨w, hpick⟩ := T.pick p
  obtain ⟨D, hD⟩ := T.bound e
  let t (m : ℕ) := Finset.Iic ((m * n) • D)
  have lim : Tendsto (fun m => (b.rate p n e - η) - w * (Real.log (t m).card / (m * n : ℕ)))
      atTop (𝓝 (b.rate p n e - η)) := by
    have hm : Tendsto (fun m => m * n) atTop atTop :=
      tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_right _ hn) tendsto_id
    simpa only [Function.comp_apply, t, mul_zero, sub_zero] using
      (((count D).comp hm).const_mul w).const_sub (b.rate p n e - η)
  refine le_of_tendsto (EReal.tendsto_coe.mpr lim) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  obtain ⟨d, _, ha, hle⟩ := hpick hm hn hb (t m) ⟨_, Finset.mem_Iic.mpr le_rfl⟩
    (fun d h => Finset.mem_Iic.mpr (hD m n d h))
  exact (EReal.coe_le_coe hle).trans (a.rate_le_pressure p (mul_pos hm hn) ha)

end Transform
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Mask/ProofBox.lean -/
section

/- # Iterating extrusion

A list of extrusion shifts produces copies translated by all
subset sums. Their evaluations are bounded above by the sum of
hinges. The greedily optimal subset sum (take precisely the positive
shifts at the given momentum) also lets us switch any one shift in
or out. -/

noncomputable section

open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion

variable {R K L X Y I J : Type} [CommRing R] [Field K]

/- All subset sums. -/
def box : List Pair → Set Pair
  | [] => {0}
  | d :: l => box l ∪ (· + d) '' box l

instance box_finite (l : List Pair) : Finite (box l) := by
  change Set.Finite (box l)
  induction l with
  | nil => exact Set.finite_singleton _
  | cons _ _ ih => exact ih.union (ih.image _)

lemma box_cons_left {l : List Pair} {x : Pair} (hx : x ∈ box l) (d : Pair) :
    x ∈ box (d :: l) := by rw [box]; exact .inl hx

lemma box_cons_right {l : List Pair} {x : Pair} (hx : x ∈ box l) (d : Pair) :
    x + d ∈ box (d :: l) := by rw [box]; exact .inr ⟨_, hx, rfl⟩

lemma zero_box (l : List Pair) : 0 ∈ box l := by
  induction l with
  | nil => simp [box]
  | cons _ _ ih => exact box_cons_left ih _

instance box_nonempty (l : List Pair) : Nonempty (box l) :=
  ⟨⟨0, zero_box l⟩⟩

lemma Below.add {a b c d : Pair} (h : Below a b) (h' : Below c d) :
    Below (a + c) (b + d) := by
  rcases h with rfl | h
  · rcases h' with rfl | h'
    · exact .refl _
    · exact .inr (add_lt_add_right h' _)
  · exact .inr (add_lt_add_of_lt_of_le h h'.le)

lemma box_below {l : List Pair} (hl : ∀ d ∈ l, d.b < 0)
    {x : Pair} (hx : x ∈ box l) : Below x 0 := by
  induction l generalizing x with
  | nil => exact .inl (by simpa [box] using hx)
  | cons d l ih =>
    rw [List.forall_mem_cons] at hl
    rw [box] at hx
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact ih hl.2 hx
    · simpa using (ih hl.2 hy).add (show Below d 0 from .inr hl.1)

lemma box_le {l : List Pair} {x : Pair} (hx : x ∈ box l) (p : Plane) :
    x p ≤ hinges l p := by
  induction l generalizing x with
  | nil =>
    obtain rfl : x = 0 := by simpa [box] using hx
    simp
  | cons d l ih =>
    rw [hinges_cons, PL.add_apply, add_comm]
    change _ ≤ _ + (d p)⁺
    rw [box] at hx
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact (ih hx).trans (le_add_of_nonneg_right (posPart_nonneg _))
    · rw [Pair.add_apply]
      exact add_le_add (ih hy) (le_max_left ..)

lemma box_greedy (l : List Pair) (p : Plane) :
    ∃ x ∈ box l, x p = hinges l p ∧
      ∀ d ∈ l, x + (if d p ≤ 0 then d else -d) ∈ box l := by
  induction l with
  | nil => exact ⟨0, zero_box _, by simp, by simp⟩
  | cons d l ih =>
    obtain ⟨x, hx, he, ht⟩ := ih
    have eq : hinges (d :: l) p = x p + max (d p) 0 := by
      rw [hinges_cons, PL.add_apply, he, add_comm]
      rfl
    by_cases hd : d p ≤ 0
    · refine ⟨x, box_cons_left hx _, by rw [eq, max_eq_right hd, add_zero], ?_⟩
      rw [List.forall_mem_cons, ite_eq_left hd]
      exact ⟨box_cons_right hx _, fun e h => box_cons_left (ht e h) _⟩
    · refine ⟨x + d, box_cons_right hx _, ?_, ?_⟩
      · rw [Pair.add_apply, eq, max_eq_left (le_of_not_ge hd)]
      · rw [List.forall_mem_cons, ite_eq_right hd, add_neg_cancel_right]
        refine ⟨box_cons_left hx _, fun e h => ?_⟩
        rw [add_right_comm]
        exact box_cons_right (ht e h) _

/- Multiple extrusions indexed by subset sums. -/
def boxed (a : I → Pair) (l : List Pair) : I × box l → Pair :=
  fun ix => a ix.1 + ix.2

lemma Below.boxed {a b : Pair} (h : Below a b) {l : List Pair}
    (hl : ∀ d ∈ l, d.b < 0) (x : box l) : Below (a + x) b := by
  simpa using h.add (box_below hl x.prop)

lemma Regular.boxed {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
    (h : Regular r a A) {l : List Pair} (hl : ∀ d ∈ l, d.b < 0) :
    Regular r (boxed a l) (fun ix => A ix.1) :=
  fun ix y hy => (h ix.1 y hy).boxed hl ix.2

lemma Full.boxed {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
    (h : Full r a A) (l : List Pair) :
    Full r (boxed a l) (fun ix => A ix.1) := by
  intro y
  obtain ⟨i, hi, hi'⟩ := h y
  exact ⟨(i, ⟨0, zero_box l⟩), (add_zero _).trans hi, hi'⟩

namespace Setup

variable [Fintype Y] [Finite I] (S : Setup R K)
  (r : Y → Pair) (a : I → Pair) (A : I → Y → R)

private lemma box_step (l : List Pair) (d : Pair) :
    S.cost r (boxed a (d :: l)) (fun ix => A ix.1) =
      S.cost r (extrude (boxed a l) d)
        (Sum.elim (fun ix => A ix.1) (fun ix => A ix.1)) := by
  apply le_antisymm <;> apply S.cost_mono_reindex
  · rintro ⟨i, x, hx⟩
    have hx' := hx
    rw [box] at hx'
    rcases hx' with hn | ⟨y, hy, rfl⟩
    · exact ⟨.inl (i, ⟨x, hn⟩), rfl, rfl⟩
    · exact ⟨.inr (i, ⟨y, hy⟩), add_assoc _ _ _, rfl⟩
  · rintro (⟨i, x, hx⟩ | ⟨i, x, hx⟩)
    · exact ⟨(i, ⟨_, box_cons_left hx _⟩), rfl, rfl⟩
    · exact ⟨(i, ⟨_, box_cons_right hx _⟩), (add_assoc _ _ _).symm, rfl⟩

lemma cost_boxed (hreg : Regular r a A) (h : Full r a A)
    {l : List Pair} (hl : ∀ d ∈ l, d.b < 0) :
    S.cost r (boxed a l) (fun ix => A ix.1) =
      S.cost r a A + (↑(Fintype.card Y * ∫ p, hinges l p ∂bose S.t) : EReal) := by
  induction l with
  | nil =>
    simp only [hinges_nil, PL.zero_apply, integral_zero, mul_zero, EReal.coe_zero, add_zero]
    apply le_antisymm <;> apply S.cost_mono_reindex
    · rintro ⟨i, x, hx⟩
      obtain rfl : x = 0 := by simpa [box] using hx
      exact ⟨i, (add_zero _).symm, rfl⟩
    · exact fun i => ⟨(i, ⟨0, zero_box _⟩), add_zero _, rfl⟩
  | cons d l ih =>
    rw [List.forall_mem_cons] at hl
    have eq : (fun p => hinges (d :: l) p) = fun p => hinges l p + (d p)⁺ :=
      funext fun p => by rw [hinges_cons, PL.add_apply, add_comm]; rfl
    rw [box_step, cost_extrude _ _ _ _ (hreg.boxed hl.2) (h.boxed l) hl.1,
      ih hl.2, eq, integral_add (integrable_hinges hl.2 S.t) (integrable_pair_bose S.t hl.1),
      mul_add, EReal.coe_add, add_assoc]

end Setup
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Mask/Integrable.lean -/
section

/- # Integrability for masks

The strict conditions at the origin ensure that the pressure
increments estimated by profiles have integrable Bose kernels,
despite the singularity of the measure. -/

section

open Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

lemma PL.eventually_lt {f g : PL} {x : OAI.NumberTheory.Transcendence.Tensor.Plane} (h : f x < g x) :
    ∀ᶠ p in 𝓝 x, f p < g p :=
  f.continuous.continuousAt.eventually_lt g.continuous.continuousAt h

lemma PL.integrable_excess {f g : PL} (h : f 0 < g 0) (t : ℝ) :
    Integrable (fun p => (f p - g p)⁺) (bose t) := by
  apply ((f - g) ⊔ 0).integrable_bose _ t
  filter_upwards [eventually_lt h] with p hp
  exact posPart_eq_zero.mpr (sub_nonpos.mpr hp.le)

namespace Mask

variable (M : Mask)

lemma eventually_sideProfile (y : M.Y) :
    ∀ᶠ p in 𝓝 0, M.sideProfile y p = M.row y p := by
  have h : ∀ᶠ p in 𝓝 0, ∀ j, (M.side y j).pl p < (M.row y).pl p :=
    eventually_all.mpr fun j => PL.eventually_lt (by simpa using M.side_lt y j)
  filter_upwards [h] with p hp
  refine le_antisymm ?_ (M.row_le y p)
  rw [sideProfile, PL.finSup_apply]
  apply finSup_le
  rintro (_|j)
  · exact le_rfl
  · exact (hp j).le

lemma eventually_profile : ∀ᶠ p in 𝓝 0, M.profile p = M.headProfile p := by
  have h : ∀ᶠ p in 𝓝 0, ∀ y, M.headProfile p < M.sideProfile y p :=
    eventually_all.mpr fun y => PL.eventually_lt (by simpa using M.headProfile_lt y)
  filter_upwards [h] with p hp
  refine le_antisymm (M.profile_le_head p) ?_
  rw [profile, PL.finInf_apply]
  apply le_finInf
  rintro (_|y)
  · exact le_rfl
  · exact (hp y).le

lemma integrable_dummyProfile (t : ℝ) : Integrable M.dummyProfile (bose t) := by
  apply M.dummyProfile.integrable_bose _ t
  filter_upwards [M.eventually_profile, eventually_all.mpr M.eventually_sideProfile]
    with p hp hs
  simp [dummyProfile_apply, hp, hs]

end Mask
end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Bose/TapPL.lean -/
section

/- # Tap/read calculus

Elementary sums and powers of reads and tapped reads. In particular in
characteristic `p`, we can raise an arbitrary read to a `p`-power.
Also, closure of tapped reads under maxima and products. -/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open OAI.NumberTheory.Transcendence.Tensor

variable {R L X : Type} [CommRing R] {T : Bose R L X}
  {x y : Signal R L X} {f g : PL} {ι : Type*}

/- ## Sums and comparisons -/

lemma Read.sup' {s : Finset ι} (hs : s.Nonempty) {f : ι → PL}
    (h : ∀ i ∈ s, T.Read x (f i)) : T.Read x (s.sup' hs f) :=
  Finset.sup'_induction hs _ (fun _ h₁ _ h₂ => h₁.sup h₂) h

lemma Read.zero (f : PL) : T.Read 0 f := by
  induction f using PL.induction with
  | pair a => exact .tap (.zero a)
  | sup _ _ h h' => exact h.sup h'
  | inf _ _ h _ => exact h.mono inf_le_left

lemma Read.add_same (hx : T.Read x f) (hy : T.Read y f) :
    T.Read (x + y) f :=
  (hx.add hy).mono (le_inf le_rfl le_rfl)

lemma Read.sum {s : Finset ι} {z : ι → Signal R L X}
    (h : ∀ i ∈ s, T.Read (z i) f) : T.Read (∑ i ∈ s, z i) f :=
  Finset.sum_induction _ (fun x => T.Read x f) (fun _ _ => Read.add_same) (.zero f) h

namespace Tapped

lemma zero (hf : f.Cvx) : T.Tapped 0 f :=
  ⟨hf, fun _ _ => .zero _⟩

lemma add (hx : T.Tapped x f) (hy : T.Tapped y f) :
    T.Tapped (x + y) f :=
  ⟨hx.1, fun _ h => (hx.2 _ h).add (hy.2 _ h)⟩

lemma smul (hx : T.Tapped x f) (r : R) : T.Tapped (r • x) f :=
  ⟨hx.1, fun _ h => (hx.2 _ h).smul r⟩

lemma neg (hx : T.Tapped x f) : T.Tapped (-x) f :=
  ⟨hx.1, fun _ h => (hx.2 _ h).neg⟩

lemma sum {s : Finset ι} {z : ι → Signal R L X} (hf : f.Cvx)
    (h : ∀ i ∈ s, T.Tapped (z i) f) : T.Tapped (∑ i ∈ s, z i) f :=
  ⟨hf, fun _ ha => .sum fun _ hi => (h _ hi).2 _ ha⟩

lemma mono (hx : T.Tapped x f) (hg : g.Cvx) (h : g ≤ f) : T.Tapped x g :=
  ⟨hg, fun _ ha => hx.2 _ (ha.trans h)⟩

/- A tapped read implies a read. -/
lemma read (hx : T.Tapped x f) : T.Read x f := by
  obtain ⟨⟨s, hs, rfl⟩, h⟩ := hx
  exact .sup' hs fun _ ha => .tap (h _ (Finset.le_sup' _ ha))

end Tapped

/- ## Powers -/

lemma Taps.one (s : Plane) : T.Taps 1 ⟨s, 0⟩ := by
  rw [← map_one (Signal.C (R := R) (L := L) (X := X))]
  exact .has fun _ _ _ => rfl

lemma Taps.pow {a : Pair} (hx : T.Taps x a) (n : ℕ) :
    T.Taps (x ^ n) ⟨a.site, n * a.b⟩ := by
  induction n with
  | zero => simpa using Taps.one (T := T) a.site
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx

lemma Taps.pow_rescale {a : Pair} (hx : T.Taps x a) (n : ℕ) :
    T.Taps (x ^ n) (a.rescale (n : ℝ)⁻¹) := by
  simpa only [Pair.rescale, div_inv_eq_mul, mul_comm] using hx.pow n

lemma Tapped.pow (hx : T.Tapped x f) {n : ℕ} (hn : 0 < n) :
    T.Tapped (x ^ n) (f.rescale (n : ℝ)⁻¹) := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨hx.1.rescale (by positivity), fun a ha => ?_⟩
  have ha' := PL.rescale_mono _ h.le ha
  simp only [← Pair.pl_rescale _ h.ne', PL.rescale_rescale, inv_mul_cancel₀ h.ne',
    PL.rescale_one] at ha'
  simpa only [Pair.rescale_rescale, mul_inv_cancel₀ h.ne', Pair.rescale_one] using
    (hx.2 _ ha').pow_rescale n

/- Raise a read to a Frobenius power, rescaling the profile.
The restriction on powers, not needed for tapped reads, is to ensure
compatibility with the sum rule. -/
lemma Read.frob (hx : T.Read x f) (p j : ℕ) [Fact p.Prime] [CharP R p] :
    T.Read (x ^ p ^ j) (f.rescale ((p : ℝ) ^ j)⁻¹) := by
  have hp := (Fact.out : p.Prime).pos
  rw [← Nat.cast_pow]
  have hn : 0 < ((p ^ j : ℕ) : ℝ)⁻¹ := by positivity
  induction hx with
  | tap h =>
    rw [← Pair.pl_rescale _ hn.ne']
    exact .tap (h.pow_rescale _)
  | @add x y f g _ _ hx hy =>
    have hadd : (x + y) ^ p ^ j = x ^ p ^ j + y ^ p ^ j :=
      funext fun l => add_pow_char_pow (x l) (y l) p j
    rw [hadd]
    refine (hx.add hy).mono ?_
    intro P
    simp only [PL.inf_apply, PL.rescale_apply, min_div_div_right hn.le, le_refl]
  | sup _ _ hx hy =>
    refine (hx.sup hy).mono ?_
    intro P
    simp only [PL.sup_apply, PL.rescale_apply, max_div_div_right hn.le, le_refl]
  | mono _ h hx => exact hx.mono (PL.rescale_mono _ hn.le h)

/- ## Maxima and products of tapped reads -/

lemma Taps.tapped {a : Pair} (hx : T.Taps x a) : T.Tapped x a.pl := by
  refine ⟨a.cvx, fun b hb => ?_⟩
  obtain ⟨e, h⟩ := (b.pl_le_iff a).mp hb
  change T.Taps x ⟨b.site, b.b⟩
  rw [e]
  exact hx.lower h

/- A finite set of taps gives all taps under the corresponding profile.
Uses the downward convex hull characterization. -/
lemma tapped_sup'_pl {s : Finset Pair} (hs : s.Nonempty) (h : ∀ a ∈ s, T.Taps x a) :
    T.Tapped x (s.sup' hs Pair.pl) :=
  ⟨PL.cvx_sup'_pl hs, fun _ ha =>
    Pair.mem_of_le (A := {a | T.Taps x a})
      (fun _ ha _ hb _ _ => Taps.convex ha hb)
      (fun _ _ _ hab ha => Taps.lower ha hab) hs (fun {_} => h _) ha⟩

lemma Tapped.sup (hf : T.Tapped x f) (hg : T.Tapped x g) :
    T.Tapped x (f ⊔ g) := by
  classical
  obtain ⟨s, hs, rfl⟩ := hf.1
  obtain ⟨u, hu, rfl⟩ := hg.1
  rw [← Finset.sup'_union hs hu]
  refine tapped_sup'_pl _ fun a ha => ?_
  rcases Finset.mem_union.mp ha with ha | ha
  · exact hf.2 a (Finset.le_sup' _ ha)
  · exact hg.2 a (Finset.le_sup' _ ha)

lemma Tapped.sup' {s : Finset ι} (hs : s.Nonempty) {f : ι → PL}
    (h : ∀ i ∈ s, T.Tapped x (f i)) : T.Tapped x (s.sup' hs f) :=
  Finset.sup'_induction hs _ (fun _ h₁ _ h₂ => h₁.sup h₂) h

lemma Tapped.finSup [Finite ι] [Nonempty ι] {f : ι → PL}
    (h : ∀ i, T.Tapped x (f i)) : T.Tapped x (finSup f) :=
  finSup_induction (fun _ _ => Tapped.sup) h

lemma Read.finSup [Finite ι] [Nonempty ι] {f : ι → PL}
    (h : ∀ i, T.Read x (f i)) : T.Read x (finSup f) :=
  finSup_induction (fun _ _ => Read.sup) h

/- Products of tapped reads, via splitting an affine minorant. -/
lemma Tapped.mul (hx : T.Tapped x f) (hy : T.Tapped y g)
    (hc : f.FiniteConv g) : T.Tapped (x * y) (f.convolution g) := by
  refine ⟨hx.1.convolution hy.1 hc, fun a ha => ?_⟩
  obtain ⟨b, c, e, hb, hc⟩ := hc.split ha
  simpa only [e] using (hx.2 _ hb).mul (hy.2 _ hc)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Measure/Sandwich.lean -/
section

/- # Squeezing a profile's price between those of hinge portfolios

Abstracts the determination step of the one-row argument in the manuscript.
We are given integral values (Bose hinge costs) on all hinges, restricted as
usual to those with strictly negative intercept. Suppose we additionally
assign a value to a PL profile vanishing near zero. If this passes upper
and lower consistency checks against signed portfolios of hinges, we show
the value must be exactly the profile's Bose integral.

* Take the resulting positive ledger (`Market.Trade`) as constraints on
  a positive linear functional on compactly supported test functions on
  the punctured plane. Indeed we can find one by M. Riesz extension.
* Represent the functional by a measure. Approximation by test functions,
  controlling infinity via four-hinge buffers of arbitrarily low cost,
  proves the measure correctly prices every trade by integration.
* In particular this matches hinge integrals, thus by uniqueness the measure
  has to be the Bose measure, so all prices are Bose integrals. -/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Real Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace BoseMeasure

private structure Market where
  t : ℝ
  pos : 0 < t
  f : PL
  hz : ∀ᶠ P in 𝓝 0, f P = 0
  r : ℝ
  test (p q : PL) : IsSum p → IsSum q →
    (f + p ≤ q → r + (∫ P, p P ∂(bose t)) ≤ ∫ P, q P ∂(bose t)) ∧
    (q ≤ f + p → (∫ P, q P ∂(bose t)) ≤ r + ∫ P, p P ∂(bose t))

namespace Market
variable (M : Market)

/- Trade profile `h` with booked value `y`, using `a` units of the target profile. -/
private def Trade (a : ℝ) (h : PL) (y : ℝ) : Prop :=
  ∃ p q, IsSum p ∧ IsSum q ∧ h = a • M.f + p - q ∧
    y = a * M.r + (∫ P, p P ∂(bose M.t)) - ∫ P, q P ∂(bose M.t)

private theorem of_sum {p} (hp : IsSum p) : M.Trade 0 p (∫ P, p P ∂(bose M.t)) :=
  ⟨_, _, hp, .zero, by simp⟩

private theorem zero : M.Trade 0 0 0 := by simpa using M.of_sum IsSum.zero

private theorem target : M.Trade 1 M.f M.r := ⟨_, _, .zero, .zero, by simp⟩

namespace Trade
variable {M} {a b y z : ℝ} {h k : PL}

private theorem vanishes (t : M.Trade a h y) : ∀ᶠ P in 𝓝 0, h P = 0 := by
  obtain ⟨p, q, hp, hq, rfl, -⟩ := t
  filter_upwards [M.hz, hp.eventually_eq_zero, hq.eventually_eq_zero] with P hf hp hq
  simp [hf, hp, hq]

private theorem neg (t : M.Trade a h y) : M.Trade (-a) (-h) (-y) := by
  obtain ⟨p, q, hp, hq, rfl, rfl⟩ := t
  exact ⟨_, _, hq, hp, by rw [neg_smul]; abel, by ring⟩

private theorem add (t : M.Trade a h y) (u : M.Trade b k z) : M.Trade (a + b) (h + k) (y + z) := by
  obtain ⟨p, q, hp, hq, rfl, rfl⟩ := t
  obtain ⟨p', q', hp', hq', rfl, rfl⟩ := u
  refine ⟨_, _, hp.add hp', hq.add hq', by rw [add_smul]; abel, ?_⟩
  simp only [PL.add_apply, integral_add (hp.integrable _) (hp'.integrable _),
    integral_add (hq.integrable _) (hq'.integrable _)]
  ring

private theorem smul (t : M.Trade a h y) (hb : 0 ≤ b) : M.Trade (b * a) (b • h) (b * y) := by
  obtain ⟨p, q, hp, hq, rfl, rfl⟩ := t
  refine ⟨_, _, hp.smul hb, hq.smul hb, by rw [smul_sub, smul_add, smul_smul], ?_⟩
  simp only [PL.smul_apply, integral_const_mul]
  ring

private theorem nonneg_unit (t : M.Trade 1 h y) (nh : 0 ≤ h) : 0 ≤ y := by
  obtain ⟨p, q, hp, hq, rfl, rfl⟩ := t
  rw [one_smul] at nh
  rw [one_mul]
  exact sub_nonneg.mpr ((M.test p q hp hq).2 (sub_nonneg.mp nh))

private theorem nonpos_unit (t : M.Trade 1 h y) (nh : h ≤ 0) : y ≤ 0 := by
  obtain ⟨p, q, hp, hq, rfl, rfl⟩ := t
  rw [one_smul] at nh
  rw [one_mul]
  exact sub_nonpos.mpr ((M.test p q hp hq).1 (sub_nonpos.mp nh))

/- No arbitrage: for the two signs of `a ≠ 0`, scale to testing with one unit. -/
private theorem nonneg (t : M.Trade a h y) (nh : 0 ≤ h) : 0 ≤ y := by
  rcases lt_trichotomy 0 a with ha | rfl | ha
  · have s := inv_pos.mpr ha
    have u := t.smul s.le
    rw [inv_mul_cancel₀ ha.ne'] at u
    exact nonneg_of_mul_nonneg_right (u.nonneg_unit (smul_nonneg s.le nh)) s
  · obtain ⟨p, q, hp, hq, rfl, rfl⟩ := t
    rw [zero_smul, zero_add] at nh
    rw [zero_mul, zero_add]
    exact sub_nonneg.mpr (integral_mono (hq.integrable _) (hp.integrable _) (sub_nonneg.mp nh))
  · have s := inv_pos.mpr (neg_pos.mpr ha)
    have u := (t.smul s.le).neg
    rw [← mul_neg, inv_mul_cancel₀ (neg_pos.mpr ha).ne'] at u
    exact nonneg_of_mul_nonneg_right
      (neg_nonpos.mp (u.nonpos_unit (neg_nonpos.mpr (smul_nonneg s.le nh)))) s

end Trade

/- ### Extension to test functions -/

/- A pointed cone of upper bounds for functional values, projecting onto all
points of the domain and nonnegative over 0, admits a linear minorant. Here
we include positivity. Cf. the graph-cone trick also used for Hahn-Banach in
Mathlib (`exists_extension_of_le_sublinear`). -/
private theorem minorant {E : Type*} [AddCommGroup E] [PartialOrder E]
    [IsOrderedAddMonoid E] [Module ℝ E] (C : PointedCone ℝ (E × ℝ))
    (all : ∀ x, ∃ y, (x, y) ∈ C)
    (pos : ∀ y, (0, y) ∈ C → 0 ≤ y)
    (neg : ∀ x, x ≤ 0 → (x, 0) ∈ C) :
    ∃ L : E →ₚ[ℝ] ℝ, ∀ x y, (x, y) ∈ C → L x ≤ y := by
  let p := (LinearMap.snd ℝ E ℝ).toPMap (LinearMap.ker (LinearMap.fst ℝ E ℝ))
  obtain ⟨g, hg, hgC⟩ := riesz_extension C p
    (by rintro ⟨⟨x, y⟩, (hx : x = 0)⟩; subst x; exact pos y)
    (by
      rintro ⟨x, y⟩
      obtain ⟨z, hz⟩ := all x
      refine ⟨⟨(0, z - y), rfl⟩, ?_⟩
      change (0 + x, z - y + y) ∈ C
      simpa)
  let f := -(g.comp (LinearMap.inl ℝ E ℝ))
  have h x y (hc : (x, y) ∈ C) : f x ≤ y := by
    have hv : g (0, y) = y := hg ⟨_, rfl⟩
    change -g (x, 0) ≤ y
    rw [← hv, neg_le_iff_add_nonneg, ← map_add]
    apply hgC
    simpa using hc
  refine ⟨PositiveLinearMap.mk₀ f ?_, h⟩
  intro x hx
  simpa using h _ _ (neg _ (neg_nonpos.mpr hx))

open CompactlySupported

private abbrev X := ↥(({0} : Set Plane)ᶜ)

local instance : LocallyCompactSpace X := isClosed_singleton.isOpen_compl.locallyCompactSpace

private theorem majorize (g : (C_c(X, ℝ))) : ∃ p : PL, IsSum p ∧ ∀ x : X, g x ≤ p x := by
  let f := Function.extend Subtype.val g 0
  have hz : f =ᶠ[𝓝 0] 0 := by
    apply notMem_tsupport_iff_eventuallyEq.mp
    intro h
    obtain ⟨x, _, hx⟩ := g.hasCompactSupport.tsupport_extend_zero_subset continuous_subtype_val h
    exact x.prop hx
  have hc : Continuous f :=
    g.hasCompactSupport.continuous_extend_zero isClosed_singleton.isOpen_compl g.continuous
  have hs : HasCompactSupport f := g.hasCompactSupport.extend_zero continuous_subtype_val
  obtain ⟨c, hu⟩ := (hs.isCompact_range hc).bddAbove
  obtain ⟨p, hp, h⟩ := exists_sum hz ⟨|c|, fun x =>
    (hu (mem_range_self x)).trans ((le_abs_self c).trans
      (le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))))⟩
  exact ⟨p, hp, fun x => (Subtype.val_injective.extend_apply g 0 x).symm.trans_le (h x)⟩

/- Upper bounds: charge a test at most the price of any majorizing trade. -/
private def limits : PointedCone ℝ ((C_c(X, ℝ)) × ℝ) := {
  carrier := {b | ∃ a h, M.Trade a h b.2 ∧ ∀ x : X, b.1 x ≤ h x}
  zero_mem' := ⟨_, _, M.zero, fun _ => le_rfl⟩, add_mem' := by
    rintro _ _ ⟨_, _, t, ht⟩ ⟨_, _, u, hu⟩
    exact ⟨_, _, t.add u, fun x => add_le_add (ht x) (hu x)⟩
  smul_mem' := by
    rintro ⟨c, hc⟩ _ ⟨_, _, t, ht⟩
    exact ⟨_, _, t.smul hc, fun x => mul_le_mul_of_nonneg_left (ht x) hc⟩ }

private def Fits (μ : Measure X) : Prop :=
  ∀ ⦃a h y⦄, M.Trade a h y → ∀ g : (C_c(X, ℝ)), (∀ x : X, g x ≤ h x) → ∫ x, g x ∂μ ≤ y

private theorem represent : ∃ μ : Measure X, IsFiniteMeasureOnCompacts μ ∧ M.Fits μ := by
  obtain ⟨L, hL⟩ := minorant M.limits
    (by
      intro g
      obtain ⟨p, hp, h⟩ := majorize g
      exact ⟨_, _, _, M.of_sum hp, h⟩)
    (by
      rintro _ ⟨_, h, t, ht⟩
      apply t.nonneg
      intro P
      by_cases hp : P = 0
      · subst P
        exact t.vanishes.self_of_nhds.ge
      · exact ht ⟨P, hp⟩)
    (fun _ hg => ⟨_, _, M.zero, hg⟩)
  exact ⟨RealRMK.rieszMeasure L, inferInstance, fun _ _ _ t g hg =>
    (RealRMK.integral_rieszMeasure L g).trans_le (hL _ _ ⟨_, _, t, hg⟩)⟩

/- ### Recovery via compact lower approximants -/

variable {M} {a y : ℝ} {h : PL} {μ : Measure X}

/- Positive part after subtracting a large enough multiple of the buffer
is compactly supported on the punctured plane. -/
private theorem cutoff_compact {C b : ℝ}
    (hz : ∀ᶠ P in 𝓝 0, h P = 0)
    (hc : 0 ≤ C) (hb : 0 < b) (hg : ∀ P, ‖h P‖ ≤ C * ‖P‖) :
    HasCompactSupport (fun x : X => (h x - C * 2 * buffer b x)⁺) := by
  let f P := (h P - C * 2 * buffer b P)⁺
  have hf : HasCompactSupport f := by
    apply HasCompactSupport.intro (isCompact_closedBall 0 (4 * b))
    intro P hP
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hP
    apply posPart_eq_zero.mpr
    rw [sub_nonpos, mul_assoc]
    exact (le_trans (le_abs_self _) (hg P)).trans
      (mul_le_mul_of_nonneg_left (buffer_bound hP.le) hc)
  have hz' : (0 : Plane) ∉ tsupport f := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [hz, (buffer_sum hb).eventually_eq_zero] with P h0 hb
    simp [f, h0, hb]
  have : IsCompact ((Subtype.val : X → Plane) ⁻¹' tsupport f) := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset]
    · exact hf
    rw [Subtype.range_val]
    rintro P h (rfl : P = 0)
    exact hz' h
  exact .of_support_subset_isCompact this (fun _ h => subset_tsupport f h)

/- The truncated claim costs nearly `y`: upper bound as `t` is a majorant;
lower bound as we can also majorize the negation by buying the omitted tail
(from a buffer trade) and selling `t`. -/
private theorem cutoff_bounds (hμ : M.Fits μ) (t : M.Trade a h y) (nh : 0 ≤ h)
    {c b : ℝ} (hc : 0 ≤ c) (hb : 0 < b) {g : (C_c(X, ℝ))} (hg : ∀ x, g x = (h x - c * buffer b x)⁺) :
    ∫ x, g x ∂μ ∈ Icc (y - c * (4 * potential M.t b)) y := by
  constructor
  · have tb := (M.of_sum (buffer_sum hb)).smul hc
    rw [integral_buffer M.pos hb] at tb
    have bound := hμ (tb.add t.neg) (-g) (by
      intro x
      rw [CompactlySupportedContinuousMap.neg_apply, hg, PL.add_apply, PL.neg_apply,
        PL.smul_apply, ← sub_eq_add_neg, ← neg_sub (h x)]
      exact neg_le_neg (le_posPart _))
    simp only [CompactlySupportedContinuousMap.neg_apply, integral_neg] at bound
    linarith
  · apply hμ t
    intro x
    rw [hg]
    exact sup_le (sub_le_self _ (mul_nonneg hc ((buffer_sum hb).nonneg _))) (nh _)

variable [IsFiniteMeasureOnCompacts μ]

/- Truncate at increasing thresholds: by monotone convergence and squeezing,
the integral exists and equals the price. -/
private theorem recover (hμ : M.Fits μ) (t : M.Trade a h y) (nh : 0 ≤ h) :
    Integrable (fun x : X => h x) μ ∧ ∫ x : X, h x ∂μ = y := by
  obtain ⟨C, hc, hg⟩ := norm_le h t.vanishes.self_of_nhds
  let b (n : ℕ) := (n : ℝ) + 1
  have hb n : 0 < b n := by unfold b; positivity
  have hb' : Tendsto b atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  let g (n : ℕ) : (C_c(X, ℝ)) :=
    ⟨⟨_, by fun_prop⟩, cutoff_compact t.vanishes hc (hb n) hg⟩
  have e n x : g n x = (h x - C * 2 * buffer (b n) x)⁺ := rfl
  have hl : Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 y) := by
    have low : Tendsto (fun n => y - C * 2 * (4 * potential M.t (b n))) atTop (𝓝 y) := by
      simpa using (((tendsto_potential M.pos).comp hb').const_mul 4 |>.const_mul (C * 2)).const_sub y
    have h n := cutoff_bounds hμ t nh (by positivity) (hb n) (e n)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds
      (fun n => (h n).1) (fun n => (h n).2)
  have enh : 0 ≤ᵐ[μ] fun x : X => h x := .of_forall fun x => nh x
  have eq : ∫⁻ x : X, ENNReal.ofReal (h x) ∂μ = ENNReal.ofReal y := by
    apply tendsto_nhds_unique (f := fun n => ∫⁻ x, ENNReal.ofReal (g n x) ∂μ) (l := atTop)
    · apply lintegral_tendsto_of_tendsto_of_monotone (by fun_prop)
      · refine Eventually.of_forall fun x i j hij => ENNReal.ofReal_le_ofReal ?_
        simp only [e, posPart_def]
        gcongr
        apply buffer_antitone
        dsimp [b]
        gcongr
      · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
        filter_upwards [hb'.eventually (eventually_ge_atTop ‖(x : Plane)‖)] with n hn
        simp [e, buffer_zero hn, posPart_eq_self.mpr (nh x)]
    · apply (ENNReal.tendsto_ofReal hl).congr
      intro n
      exact ofReal_integral_eq_lintegral_ofReal (g n).integrable
        (Eventually.of_forall fun _ => posPart_nonneg _)
  refine ⟨⟨by fun_prop, (hasFiniteIntegral_iff_ofReal enh).mpr (eq ▸ ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae enh (by fun_prop), eq,
    ENNReal.toReal_ofReal (t.nonneg nh)]

private theorem recover_map (hμ : M.Fits μ) (t : M.Trade a h y) (nh : 0 ≤ h) :
    Integrable h (μ.map Subtype.val) ∧ ∫ P, h P ∂(μ.map Subtype.val) = y := by
  rw [integrable_map_measure (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  exact recover hμ t nh

private theorem identify (hμ : M.Fits μ) : μ.map Subtype.val = bose M.t := by
  apply unique M.pos
  · rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
    rw [show Subtype.val ⁻¹' {0} = (∅ : Set X) from Set.eq_empty_iff_forall_notMem.mpr
          (fun x => (show (x : Plane) ≠ 0 from x.prop)), measure_empty]
  · intro v a ha
    have hh := IsSum.hinge (p := ⟨v, -a⟩) (neg_neg_of_pos ha)
    simp only [sub_eq_add_neg]
    exact recover_map hμ (M.of_sum hh) hh.nonneg

private theorem result (M : Market) : M.r = ∫ P, M.f P ∂(bose M.t) := by
  obtain ⟨μ, _, hμ⟩ := M.represent
  obtain ⟨p, hp, h⟩ := exists_sum (f := fun P => ‖M.f P‖)
    (M.hz.mono fun _ h => norm_eq_zero.mpr h) (linear_growth M.f M.hz.self_of_nhds)
  have nh : 0 ≤ M.f + p :=
    neg_le_iff_add_nonneg'.mp fun P => (neg_le_abs _).trans (h P)
  have eq := (recover_map hμ (M.target.add (M.of_sum hp)) nh).2
  simp only [identify hμ, PL.add_apply, integral_add (M.f.integrable_bose M.hz _) (hp.integrable _)]
    at eq
  exact add_right_cancel eq.symm

end Market

end BoseMeasure

/- Identifies a proposed price `r` of one profile `f` as its Bose integral.
It suffices that it obey all upper/lower inequalities obtained by comparing
to differences of hinge sums (with strictly negative intercepts). -/
theorem eq_integral_bose {t : ℝ} (ht : 0 < t)
    (f : PL) (hz : ∀ᶠ P in 𝓝 0, f P = 0) (r : ℝ)
    (h : ∀ s s' : List Pair, (∀ p ∈ s, p.b < 0) → (∀ p ∈ s', p.b < 0) →
      (f + hinges s ≤ hinges s' →
        r + (∫ P, hinges s P ∂(bose t)) ≤ ∫ P, hinges s' P ∂(bose t)) ∧
      (hinges s' ≤ f + hinges s →
        (∫ P, hinges s' P ∂(bose t)) ≤ r + ∫ P, hinges s P ∂(bose t))) :
    r = ∫ P, f P ∂(bose t) := by
  refine BoseMeasure.Market.result ⟨t, ht, f, hz, r, ?_⟩
  intro p q hp hq
  obtain ⟨s, hs, rfl⟩ := hp.exists_list
  obtain ⟨s', hs', rfl⟩ := hq.exists_list
  exact h s s' hs hs'

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Mask/ProofScalar.lean -/
section

/- # Scalar formula

For a regular model with one row, tapped only along the
coordinate form itself (always include the distinguished tap
at the row's own placement), cost equals the Bose integral
of the excess of the tap envelope over the row.

We use extrusion and `eq_integral_bose`: the proposed price is
sandwiched by hinge sums because these can be added with known
price using extrusion. -/

noncomputable section

open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion

variable {R K L X Y I J : Type} [CommRing R] [Field K]

open Filter
open scoped Topology

variable [Finite I] [Nonempty I] [Finite J] [Nonempty J]

/- Convex profile generated by placements `a`. -/
def env (a : I → Pair) : PL := finSup (fun i => (a i).pl)

lemma le_env (a : I → Pair) (i : I) : (a i).pl ≤ env a :=
  le_finSup (fun i => (a i).pl) i

lemma env_le {a : I → Pair} {p : Plane} {b : ℝ} (h : ∀ i, a i p ≤ b) :
    env a p ≤ b := by
  rw [env, PL.finSup_apply]
  exact finSup_le h

lemma env_const (c : Pair) : env (fun _ : I => c) = c.pl := by
  simp [env]

lemma env_join (a : I → Pair) (b : J → Pair) :
    env (Sum.elim a b) = env a ⊔ env b := by
  apply le_antisymm
  · refine finSup_le ?_
    rintro (i | j)
    · exact (le_env a i).trans le_sup_left
    · exact (le_env b j).trans le_sup_right
  · refine sup_le (finSup_le ?_) (finSup_le ?_)
    · exact fun i => le_env (Sum.elim a b) (.inl i)
    · exact fun j => le_env (Sum.elim a b) (.inr j)

lemma env_boxed (a : I → Pair) (l : List Pair) :
    env (boxed a l) = env a + hinges l := by
  refine PL.ext fun p => ?_
  rw [PL.add_apply]
  apply le_antisymm
  · refine env_le ?_
    rintro ⟨i, x, hx⟩
    rw [boxed, Pair.add_apply]
    exact add_le_add (le_env a i p) (box_le hx p)
  · obtain ⟨x, hx, he, _⟩ := box_greedy l p
    refine le_sub_iff_add_le.mp (env_le fun i => le_sub_iff_add_le.mpr ?_)
    have h := le_env (boxed a l) (i, ⟨x, hx⟩) p
    simpa only [boxed, Pair.pl_apply, Pair.add_apply, he] using h

/- A distinguished tap with maximal intercept. All ties must
have identical placement. -/
structure TopTap (a : I → Pair) (c : Pair) : Prop where
  mem : ∃ i, a i = c
  below : ∀ i, Below (a i) c

namespace TopTap

variable {a : I → Pair} {c : Pair}

omit [Finite I] [Nonempty I] [Finite J] [Nonempty J] in
lemma join (h : TopTap a c) {b : J → Pair} (hb : ∀ j, Below (b j) c) :
    TopTap (Sum.elim a b) c where
  mem := by
    obtain ⟨i, hi⟩ := h.mem
    exact ⟨.inl i, hi⟩
  below := Sum.rec h.below hb

lemma near (h : TopTap a c) : ∀ᶠ p in 𝓝 0, (env a - c.pl) p = 0 := by
  have hall : ∀ᶠ p in 𝓝 0, ∀ i, (a i).pl p ≤ c.pl p := by
    refine eventually_all.mpr fun i => ?_
    rcases h.below i with e | hlt
    · simp [e]
    · exact (PL.eventually_lt (f := (a i).pl) (g := c.pl)
        (by simpa using hlt)).mono fun _ hp => hp.le
  obtain ⟨i, rfl⟩ := h.mem
  exact hall.mono fun p hp => sub_eq_zero.mpr (le_antisymm (env_le hp) (le_env a i p))

lemma integrable (h : TopTap a c) (t : ℝ) :
    Integrable (fun p => env a p - c p) (bose t) :=
  PL.integrable_bose _ h.near t

end TopTap

namespace Setup

variable (S : Setup R K)

omit [Nonempty I] in
lemma scalar_boxed {a : I → Pair} {c : Pair} (h : TopTap a c)
    {l : List Pair} (hl : ∀ d ∈ l, d.b < 0) :
    S.scalar c (boxed a l) =
      S.scalar c a + (↑(∫ p, hinges l p ∂bose S.t) : EReal) := by
  obtain ⟨i, hi⟩ := h.mem
  have hf : Full (fun _ : Unit => c) a (fun _ _ => (1 : R)) :=
    fun _ => ⟨i, hi, coord_unit.symm⟩
  simpa [scalar] using S.cost_boxed _ _ _ (fun i _ _ => h.below i) hf hl

lemma scalar_mono (c : Pair) {a : I → Pair} {b : J → Pair} (h : env a ≤ env b) :
    S.scalar c a ≤ S.scalar c b := by
  refine S.cost_mono fun i => ?_
  let M := model (fun _ : Unit => c) b (fun _ _ => (1 : R))
  have hm : M.Tapped (Signal.lin (fun _ => 1) Signal.var) (env b) :=
    Tapped.finSup fun j => (model_taps _ _ _ j).tapped
  exact hm.2 _ ((le_env a i).trans h)

/- Scalar pressure formula. -/
lemma scalar_eq {a : I → Pair} {c : Pair} (h : TopTap a c) :
    S.scalar c a = (↑(∫ p, env a p - c p ∂bose S.t) : EReal) := by
  obtain ⟨v, hv⟩ : ∃ v : ℝ, S.scalar c a = v :=
    S.exists_cost fun i _ _ => h.below i
  rw [hv, EReal.coe_eq_coe_iff]
  refine eq_integral_bose S.ht _ h.near v fun l l' hl hl' => ?_
  -- Squeeze by comparing two extruded models:
  -- the given one, and the bare scalar.
  let b := fun _ : Unit => c
  have hb : TopTap b c := ⟨⟨(), rfl⟩, fun _ => .refl _⟩
  have e₁ : S.scalar c (boxed a l) = (↑(v + ∫ p, hinges l p ∂bose S.t) : EReal) := by
    rw [S.scalar_boxed h hl, hv, EReal.coe_add]
  have e₂ : S.scalar c (boxed b l') = (↑(∫ p, hinges l' p ∂bose S.t) : EReal) := by
    rw [S.scalar_boxed hb hl', S.scalar_base c b (fun _ => rfl), zero_add]
  constructor <;> intro hh
  · rw [← EReal.coe_le_coe_iff, ← e₁, ← e₂]
    apply S.scalar_mono
    rw [env_boxed, env_boxed, env_const]
    rwa [sub_add_eq_add_sub, sub_le_iff_le_add'] at hh
  · rw [← EReal.coe_le_coe_iff, ← e₁, ← e₂]
    apply S.scalar_mono
    rw [env_boxed, env_boxed, env_const]
    rwa [sub_add_eq_add_sub, le_sub_iff_add_le'] at hh

/- Upper bound for adding taps if some taps for this signal
are already available. This is where the scalar formula
is used to control increments in more complicated systems. -/
lemma le_add_excess [Finite L] [Finite X]
    (T : Bose R L X) (z : Signal R L X) (w : BoseWeight K L X)
    {a : I → Pair} {c : Pair} (b : J → Pair)
    (h : TopTap a c) (hb : ∀ j, Below (b j) c)
    (ha : ∀ i, T.Taps z (a i)) :
    (T.addTaps b (fun _ => z)).press S.P S.t w ≤ T.press S.P S.t w +
      (↑(∫ p, (env b p - env a p)⁺ ∂bose S.t) : EReal) := by
  have hc : T.Taps z c := by
    obtain ⟨i, rfl⟩ := h.mem
    exact ha i
  have hi := S.scalar_increment c a b T z w hc ha
  rw [S.scalar_eq h, S.scalar_eq (h.join hb)] at hi
  have he : (fun p => (env b p - env a p)⁺) =
      (fun p => (env (Sum.elim a b) p - c p) - (env a p - c p)) := by
    funext p
    rw [env_join, PL.sup_apply, sub_sub_sub_cancel_right, ← max_sub_sub_right,
      sub_self, max_comm]
    rfl
  rw [he, integral_sub ((h.join hb).integrable _) (h.integrable _), EReal.coe_sub,
    ← add_sub_assoc, EReal.le_sub_iff_add_le (by simp) (by simp)]
  exact hi

end Setup
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Mask/Read.lean -/
section

/- # Reading from applied masks

For each clause we can read its share at the corresponding profile,
indeed by taps because the clause is convex. Thus we can read
the input signal at the whole mask profile. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R L X : Type} [CommRing R]

namespace Mask.Applied

variable {M : Mask} {T : Bose R L X} {j : M.Y → X} {z : Signal R L X}
  (h : M.Applied T j z)

include h

lemma tappedShare (c : Option M.Y) :
    T.Tapped (M.share j z c) (M.clause c) := by
  cases c with
  | none => exact Bose.Tapped.finSup fun i => (h.head i).tapped
  | some y => exact Bose.Tapped.finSup fun i => (h.sideFacet y i).tapped

lemma read : T.Read z M.profile := by
  rw [← M.sum_share j z]
  exact .sum fun c _ => (h.tappedShare c).read.mono (finInf_le M.clause c)

end Mask.Applied

namespace Bose

variable {α : Type} [Finite α] (T : Bose R L X)

lemma read_mask (M : Mask) (z : Signal R L X) :
    (T.mask M z).Read (Signal.rename Sum.inl z) M.profile :=
  (T.applied_mask M z).read

lemma read_masks (M : α → Mask) (z : α → Signal R L X) (i : α) :
    (T.masks M z).Read (Signal.rename Sum.inl (z i)) (M i).profile :=
  (T.applied_masks M z i).read

end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Tag/Local.lean -/
section

/- # Local comparison

Pricings and phase weights in the local argument. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

open OAI.NumberTheory.Transcendence.Tensor

variable {R K L X : Type} [CommRing R] [Field K] {p : ℕ}

/- Pair of pricings to be compared at scale `t`.

We do not need homogeneity of the cold price. -/
structure Admissible (D : LocalData R K p) (t : ℝ) (P H : Pricing R K) : Prop where
  pos : 0 < t
  hot_map : P.map = D.φ
  cold_map : H.map = D.φ
  trivial : H.v = trivAV K
  hot : Real.log (P.v p) = -(D.c * Real.log p) / t
  bound {X : Type} [Finite X] (l : Layout Plane X) {x : X → K} (h : ∀ i, P.v (x i) ≤ 1) :
    P.price.val l x ≤ H.price.val l x

/- Phase of a signal x with zero constant term. Weight e(S^n x),
with e(Z) = exp(π Z). -/
def phase [CharZero K] (D : LocalData R K p) (n : ℕ) (x : Signal R L X) :
    BoseWeight K L X :=
  fun l => PowerSeries.subst (↑(Signal.map D.φ x l) : MvPowerSeries X K) (D.exp n)

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Exchange/Defs.lean -/
section

/- # Local comparison and paired rows

We need pressure comparison only up to o(1), uniformly over admissible
pairs of prices. This file also states the paired-rows cancellation law
(`PairedLaw`). Paired rows are used in the two-sided product rule of the
certificate argument. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R L X : Type} [CommRing R]

/- Add rows `u,v` (indexed by false and true respectively) at pairs
`A,B`, and a tap of `u` at `J`. We'll also multiply the weight by
a pairing phase: see `LocalData.pairedWeight`. -/
def Bose.paired (T : Bose R L X) (A J B : Pair) : Bose R L (X ⊕ Bool) :=
  (T.addRows (fun i => cond i B A)).addTap J (Signal.var (.inr false))

namespace LocalData

open Filter

variable {K : Type} [Field K] {p : ℕ}

/- Comparison of the left side (thermal pricing) with the right
side (cold pricing), up to an error o(1) as t → ∞ uniformly in
admissible prices. -/
def Rel (D : LocalData R K p) (f g : Pricing R K → ℝ → EReal) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop,
    ∀ P H, D.Admissible t P H → f P t ≤ g H t + ε

/- Pressure comparison on an individual system and weight. -/
def Balanced [Finite X] [Finite L] (D : LocalData R K p)
    (T : Bose R L X) (w : BoseWeight K L X) : Prop :=
  D.Rel (fun P t => T.press P t w) (fun H t => T.press H t w)

/- Pair with weight e(-uv). -/
def pairedWeight [Finite X] [CharZero K] (D : LocalData R K p)
    (w : BoseWeight K L X) : BoseWeight K L (X ⊕ Bool) :=
  BoseWeight.rename Sum.inl w *
    D.phase 0 (-Signal.var (.inr false) * Signal.var (.inr true))

end LocalData

end OAI.NumberTheory.ExtendedRiemannHypothesis

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

class PairedLaw : Prop where
  cancel {R K L X : Type} [CommRing R] [Field K] [CharZero K]
    [Finite X] [Finite L] {p : ℕ} [Fact p.Prime]
    {D : LocalData R K p} {T : Bose R L X} {w : BoseWeight K L X}
    {A J B : Pair} (hJ : J.b < A.b) (hB : -B.b < A.b) :
    D.Balanced (T.paired A J B) (D.pairedWeight w) → D.Balanced T w

namespace Rel

variable {R K : Type} [CommRing R] [Field K] {p : ℕ} {D : LocalData R K p}
  {f g f' g' : Pricing R K → ℝ → EReal}

lemma of_le (h : ∀ t P H, D.Admissible t P H → f P t ≤ g H t) : D.Rel f g :=
  fun _ he => Filter.Eventually.of_forall fun t P H ha =>
    (h t P H ha).trans (le_add_of_nonneg_right (EReal.coe_nonneg.mpr he.le))

lemma mono (h : D.Rel f g)
    (hl : ∀ t P H, D.Admissible t P H → f' P t ≤ f P t)
    (hr : ∀ t P H, D.Admissible t P H → g H t ≤ g' H t) :
    D.Rel f' g' := by
  intro ε he
  filter_upwards [h ε he] with t ht P H ha
  exact (hl t P H ha).trans ((ht P H ha).trans (add_le_add_left (hr t P H ha) _))

lemma sub (h : D.Rel f g) (d : ℝ → ℝ) :
    D.Rel (fun P t => f P t - d t) (fun H t => g H t - d t) := by
  intro ε he
  filter_upwards [h ε he] with t ht P H ha
  simp only [sub_eq_add_neg]
  rw [add_right_comm]
  exact add_le_add_left (ht P H ha) _

end Rel
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Tag/Defs.lean -/
section

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

variable {R L X : Type} [CommRing R]

/- Tag certificate. -/
inductive Tag (T : Bose R L X) (p : ℕ) : ℕ → Signal R L X → PL → Prop
  /- No gain. -/
  | bottom {x f} : Tag T p 0 x f
  /- Actual read. -/
  | read {n x f} (hx : T.Read x f) : Tag T p n x f
  /- Divisible by p. -/
  | dvd {n x f} (hx : (p : Signal R L X) ∣ x) : Tag T p n x f
  /- Frobenius congruence and actual read. -/
  | frob {x z} {f g : PL} (hz : T.Read z g) (h : (p : Signal R L X) ∣ x ^ p - z)
      (hfg : ∀ P, p * f P ≤ g (p • P)) :
      Tag T p 1 x f
  | add {n x y f g} (hx : Tag T p n x f) (hy : Tag T p n y g) :
      Tag T p n (x + y) (f ⊓ g)
  | sup {n x f g} (hf : Tag T p n x f) (hg : Tag T p n x g) :
      Tag T p n x (f ⊔ g)
  | mono {n x f g} (hx : Tag T p n x f) (h : g ≤ f) : Tag T p n x g
  | smul {n x f} (hx : Tag T p n x f) (r : R) : Tag T p n (r • x) f
  /- One-sided product. -/
  | mul {n x y c} (hx : Tag T p n x (.const c)) (hy : T.Taps y 0) :
      Tag T p n (x * y) (.const c)
  /- Add tags by the paired-phase argument. -/
  | mul_add {a b x y c} {u : Pair}
      (hx : Tag T p a x (.const c)) (hy : Tag T p b y (.const c))
      (xt : T.Taps x 0) (yt : T.Taps y 0) (hc : 0 < c)
      (hx0 : ∀ l, MvPolynomial.constantCoeff (x l) = 0)
      (hu : T.Taps x u) (huc : c ≤ u.b) :
      Tag T p (a + b) (x * y) (.const c)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Tag/Integral.lean -/
section

/- # Integral series for an absolute value -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open MvPowerSeries

variable {K σ : Type*} [Field K]

/- Coefficients integral for `v`. -/
def IntegralSeries (v : AbsoluteValue K ℝ) (x : MvPowerSeries σ K) : Prop :=
  ∀ d, v (coeff d x) ≤ 1

namespace IntegralSeries

variable {v : AbsoluteValue K ℝ} {x y : MvPowerSeries σ K}

lemma one : IntegralSeries v (1 : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_one]
  split <;> simp

private lemma sum_le_one (hv : IsNonarchimedean v) {ι : Type*} {f : ι → K} (s : Finset ι)
    (h : ∀ i, v (f i) ≤ 1) : v (∑ i ∈ s, f i) ≤ 1 :=
  Finset.sum_induction f (fun x => v x ≤ 1)
    (fun a b ha hb => (hv a b).trans (max_le ha hb)) (by simp) (fun i _ => h i)

lemma mul (hv : IsNonarchimedean v) (hx : IntegralSeries v x) (hy : IntegralSeries v y) :
    IntegralSeries v (x * y) := by
  classical
  intro d
  rw [coeff_mul]
  refine sum_le_one hv _ fun _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left (v.nonneg _) (hx _)).trans (hy _)

lemma pow (hv : IsNonarchimedean v) (hx : IntegralSeries v x) (n : ℕ) :
    IntegralSeries v (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hv hx

lemma smul (hx : IntegralSeries v x) {a : K} (ha : v a ≤ 1) :
    IntegralSeries v (a • x) := by
  intro d
  rw [map_smul, smul_eq_mul, map_mul]
  exact (mul_le_of_le_one_left (v.nonneg _) ha).trans (hx _)

lemma rename [Finite σ] {τ : Type*} (hv : IsNonarchimedean v) (hx : IntegralSeries v x)
    (e : σ → τ) : IntegralSeries v (rename e x) := by
  intro d
  rw [coeff_rename]
  exact sum_le_one hv _ fun _ => hx _

lemma univariate {f : PowerSeries K} :
    IntegralSeries v f ↔ ∀ n, v (PowerSeries.coeff n f) ≤ 1 := by
  refine ⟨fun h n => h _, fun h d => ?_⟩
  rw [show d = Finsupp.single () (d ()) by ext; simp]
  exact h _

lemma subst (hv : IsNonarchimedean v) (hx : IntegralSeries v x)
    (hx' : PowerSeries.HasSubst x) {f : PowerSeries K} (hf : IntegralSeries v f) :
    IntegralSeries v (PowerSeries.subst x f) := by
  intro d
  rw [PowerSeries.coeff_subst hx', finsum_eq_sum _ (PowerSeries.coeff_subst_finite hx' f d)]
  refine sum_le_one hv _ fun i => ?_
  rw [smul_eq_mul, map_mul]
  exact (mul_le_of_le_one_left (v.nonneg _) (univariate.mp hf i)).trans (hx.pow hv i d)

end IntegralSeries

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Tag/Exp.lean -/
section

/- # Exponential under addition for formal power series -/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open PowerSeries

open scoped MvPowerSeries.WithPiTopology

private lemma nonarch_of_linear (A : Type*) [Ring A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsLinearTopology A A] : NonarchimedeanRing A where
  is_nonarchimedean U hU := by
    obtain ⟨N, hN, h⟩ := (IsLinearTopology.hasBasis_open_submodule A).mem_iff.mp hU
    exact ⟨⟨N.toAddSubgroup, hN⟩, h⟩

private lemma sum_mul {A : Type*} [CommRing A] [UniformSpace A]
    [IsTopologicalRing A] [IsUniformAddGroup A] [IsLinearTopology A A] [T2Space A]
    {f g : PowerSeries A} {s t u : A}
    (sf : HasSum (fun n => coeff n f) s) (sg : HasSum (fun n => coeff n g) t)
    (su : HasSum (fun n => coeff n (f * g)) u) : u = s * t := by
  have := nonarch_of_linear A
  have h := sf.summable.mul_of_nonarchimedean sg.summable
  rw [← su.tsum_eq, ← sf.tsum_eq, ← sg.tsum_eq,
    sf.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal sg.summable h]
  simp only [coeff_mul]

variable {R : Type*} [CommRing R] [Algebra ℚ R] {σ : Type*}

private lemma exp_sum [UniformSpace R] [DiscreteUniformity R]
    {f : MvPowerSeries σ R} (hf : HasSubst f) :
    HasSum (fun n => coeff n (rescale f (exp (MvPowerSeries σ R))))
      (subst f (exp R)) := by
  rw [← coe_substAlgHom hf, substAlgHom_eq_aeval]
  convert! hasSum_aeval hf.hasEval (exp R) using 1
  ext n : 1
  rw [coeff_rescale, ← map_exp (algebraMap R (MvPowerSeries σ R)), coeff_map,
    Algebra.smul_def, mul_comm]

/- Exponential of a sum, obtained by the Cauchy product in the coefficientwise topology
with discrete coefficient ring. -/
theorem subst_exp_add {f g : MvPowerSeries σ R} (hf : HasSubst f) (hg : HasSubst g) :
    subst (f + g) (exp R) = subst f (exp R) * subst g (exp R) := by
  let : UniformSpace R := ⊥
  have : DiscreteUniformity R := ⟨rfl⟩
  apply sum_mul (f := rescale f (exp (MvPowerSeries σ R)))
    (g := rescale g (exp (MvPowerSeries σ R))) (exp_sum hf) (exp_sum hg)
  rw [exp_mul_exp_eq_exp_add]
  exact exp_sum (hf.add hg)

omit [Algebra ℚ R] in
theorem subst_rescale (r : R) {f : MvPowerSeries σ R} (hf : HasSubst f)
    (g : PowerSeries R) :
    subst f (rescale r g) = subst (r • f) g := by
  rw [rescale_eq_subst, subst_comp_subst_apply (.smul_X' r) hf, subst_smul hf, subst_X hf]

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Tag/Valuation.lean -/
section

/- # Legendre estimates for local comparison

We state the bounds on **logarithmic charges** used in mask exchange. Uniformity
about which place lies over the prime is important here: the hot price (including
the absolute value) may vary with `t`, with our control coming entirely from its value
on the rational integer `p`. -/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

variable {p : ℕ}

section
variable {K : Type*} [Field K]

/- ## Restriction of a hot absolute value -/

lemma av_natCast_of_not_dvd (hp : p.Prime) {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (hv' : v p < 1) {n : ℕ} (hn : ¬p ∣ n) : v n = 1 := by
  refine le_antisymm (hv.apply_natCast_le_one (by simp) (map_one v)) ?_
  by_contra! hvn
  obtain ⟨a, b, hab⟩ := (hp.coprime_iff_not_dvd.mpr hn).isCoprime
  have h : (a : K) * p + (b : K) * n = 1 := by
    simpa using congrArg (fun z : ℤ => (z : K)) hab
  apply lt_irrefl (1 : ℝ)
  calc
    1 = v ((a : K) * p + (b : K) * n) := by rw [h, map_one]
    _ ≤ max (v ((a : K) * p)) (v ((b : K) * n)) := hv _ _
    _ < 1 := by
      simp only [map_mul, max_lt_iff]
      have hbnd (z : ℤ) : v z ≤ 1 :=
        hv.apply_intCast_le_one (by simp) (map_one v) v.map_neg
      exact ⟨(mul_le_of_le_one_left (v.nonneg _) (hbnd a)).trans_lt hv',
        (mul_le_of_le_one_left (v.nonneg _) (hbnd b)).trans_lt hvn⟩

variable [hp : Fact p.Prime]

lemma av_natCast {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (hv' : v p < 1)
    {n : ℕ} (hn : n ≠ 0) : v n = v p ^ multiplicity p n := by
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
  rw [Nat.cast_mul, map_mul, av_natCast_of_not_dvd hp.out hv hv'
    (Nat.not_dvd_ordCompl hp.out hn), mul_one, Nat.cast_pow, map_pow,
    Nat.factorization_def _ hp.out]

end

variable [hp : Fact p.Prime]

/- ## Legendre defect -/

/- The digit sum divided by `p-1`, in charge units. -/
def defect (p j : ℕ) : ℝ := (j : ℝ) / ((p : ℝ) - 1) - multiplicity p j.factorial

lemma defect_nonneg (j : ℕ) : 0 ≤ defect p j := by
  by_cases hj : j = 0
  · simp [hj, defect]
  unfold defect
  rw [sub_nonneg, le_div_iff₀' (sub_pos.mpr (by exact_mod_cast hp.out.one_lt) :
    0 < (p : ℝ) - 1)]
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp.out.one_lt.le]
  exact_mod_cast (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hj).le

lemma defect_div (j : ℕ) :
    defect p j = defect p (j / p) + ((j % p : ℕ) : ℝ) / ((p : ℝ) - 1) := by
  unfold defect
  rw [← padicValNat_mul_div_factorial (p := p) j, padicValNat_factorial_mul,
    Nat.cast_add]
  have h : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hj : (j : ℝ) = p * ((j / p : ℕ) : ℝ) + ((j % p : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod j p).symm
  field_simp [(sub_pos.mpr h).ne']
  linarith

/- Sub-linearity; no explicit logarithmic estimate needed. -/
lemma defect_le (ε : ℝ) (hε : 0 < ε) (j : ℕ) :
    defect p j ≤ ε * j + 2 / ε := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases le_or_gt (j : ℝ) (2 / ε) with hj | hj
    · refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hε.le (Nat.cast_nonneg _)))
      exact ((sub_le_self _ (Nat.cast_nonneg _)).trans
        (div_le_self (Nat.cast_nonneg _) (by linarith))).trans hj
    have hj0 : 0 < j := by exact_mod_cast lt_trans (by positivity : 0 < 2 / ε) hj
    have hm : ((j % p : ℕ) : ℝ) + 1 ≤ p := by exact_mod_cast Nat.mod_lt j hp.out.pos
    have hdiv : 2 * ((j / p : ℕ) : ℝ) ≤ j := by
      refine (mul_le_mul_of_nonneg_right hp2 (Nat.cast_nonneg _)).trans ?_
      exact_mod_cast Nat.mul_div_le j p
    rw [defect_div]
    calc
      _ ≤ (ε * ((j / p : ℕ) : ℝ) + 2 / ε) + 1 := add_le_add (ih _ (Nat.div_lt_self hj0 hp.out.one_lt))
          ((div_le_one (by linarith)).mpr (by linarith))
      _ ≤ _ := by
        have hk := mul_le_mul_of_nonneg_left hdiv hε.le
        linarith only [hk, (div_lt_iff₀ hε).mp hj]

/- ## Charges of the roots and exponential -/

variable {R K : Type} [CommRing R] [Field K] (D : LocalData R K p)

lemma log_pi (v : AbsoluteValue K ℝ) :
    Real.log (v D.pi) = Real.log (v p) / ((p : ℝ) - 1) := by
  have h : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  apply (eq_div_iff (sub_pos.mpr h).ne').mpr
  rw [mul_comm]
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp.out.one_lt.le,
    ← Real.log_pow, ← map_pow, D.pi_spec, v.map_neg]

lemma log_s (v : AbsoluteValue K ℝ) :
    Real.log (v D.s) = -Real.log (v p) * (((p : ℝ) - 1) / (p : ℝ) ^ 2) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have h := congrArg (fun x => Real.log (v x)) D.s_spec
  simp only [map_pow, Real.log_pow, map_inv₀, Real.log_inv, Nat.cast_sub hp.out.one_lt.le,
    Nat.cast_one, Nat.cast_pow] at h
  field_simp
  linarith only [h]

lemma log_coeff [CharZero K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (hv' : v p < 1)
    (j : ℕ) :
    Real.log (v (D.coeff j)) = defect p j * Real.log (v p) := by
  rw [coeff, map_div₀, Real.log_div (v.pos (pow_ne_zero _ D.pi_ne_zero)).ne'
    (v.pos (Nat.cast_ne_zero.mpr j.factorial_ne_zero)).ne', map_pow,
    av_natCast hv hv' j.factorial_ne_zero, Real.log_pow, Real.log_pow, log_pi, defect]
  ring

lemma av_coeff [CharZero K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (hv' : v p < 1)
    (j : ℕ) :
    v (D.coeff j) ≤ 1 := by
  rw [← Real.log_nonpos_iff (v.nonneg _), D.log_coeff hv hv']
  exact mul_nonpos_of_nonneg_of_nonpos (defect_nonneg _) (Real.log_nonpos (v.nonneg _) hv'.le)

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Tag/ArtinHasse.lean -/
section

/- # Artin–Hasse integrality

We prove the integrality using the Dwork criterion rather than the Euler product. -/

noncomputable section
open PowerSeries

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ArtinHasse

variable {p : ℕ} [hp : Fact p.Prime]

/- ## The Dwork criterion -/

section Criterion

private lemma coeff_mul_leading {K : Type*} [CommRing K] (n : ℕ) (f g : PowerSeries K)
    (hz : ∀ i < n, coeff i f = 0) :
    coeff n (f * g) = coeff n f * constantCoeff g := by
  rw [coeff_mul, Finset.sum_eq_single_of_mem (n, 0) (by simp)]
  · simp
  · rintro ⟨i, j⟩ hij hn
    simp only [Finset.mem_antidiagonal] at hij
    rw [hz, zero_mul]
    simp only [Ne, Prod.mk.injEq] at hn
    change i < n
    omega

private lemma expand_zmod (f : PowerSeries (ZMod p)) :
    expand p hp.out.ne_zero f = f ^ p := by
  have h : map (frobenius (ZMod p) p) (expand p hp.out.ne_zero f) = f ^ p :=
    MvPowerSeries.map_frobenius_expand p hp.out.ne_zero
  rw [Subsingleton.elim (frobenius (ZMod p) p) (RingHom.id _), map_id] at h
  exact h

private lemma coeff_error {K : Type*} [CommRing K] {f g t : PowerSeries K}
    (h0 : constantCoeff f = 1)
    (heq : expand p hp.out.ne_zero f * g = f ^ p)
    {n : ℕ} (hn : 0 < n)
    (hl : ∀ i < n, coeff i (f - t) = 0) :
    coeff n (expand p hp.out.ne_zero t * g - t ^ p) = coeff n (f - t) * p := by
  have hz (i : ℕ) (hi : i ≤ n) : coeff i (expand p hp.out.ne_zero (f - t)) = 0 := by
    rw [coeff_expand]
    exact ite_eq_right_iff.mpr fun _ =>
      hl _ ((Nat.div_le_div_right hi).trans_lt (Nat.div_lt_self hn hp.out.one_lt))
  have h : coeff n (expand p hp.out.ne_zero (f - t) * g) = 0 := by
    rw [coeff_mul_leading _ _ _ (fun i hi => hz i hi.le), hz n le_rfl, zero_mul]
  rw [map_sub, sub_mul, heq, map_sub, sub_eq_zero] at h
  have ht : constantCoeff t = 1 := by
    symm
    simpa [sub_eq_zero, h0] using hl 0 hn
  rw [map_sub, ← h, ← map_sub, ← (Commute.all f t).mul_geom_sum₂,
    coeff_mul_leading _ _ _ hl]
  simp [h0, ht]

/- Dwork criterion: suppose `f` has constant term 1 over `K`, `A` has
residue field `𝔽_p` modulo `p`, and
`f(T)^p / f(T^p)` comes from `1 + p A[[T]]`.
Then every coefficient of `f` comes from `A`. -/
private theorem dwork {K A : Type*} [Field K] [CharZero K] [CommRing A]
    (φ : A →+* K) (r : A →+* ZMod p)
    (hr : ∀ a, r a = 0 → (p : A) ∣ a)
    {f : PowerSeries K} {g : PowerSeries A}
    (hg : map r g = 1)
    (h0 : constantCoeff f = 1)
    (heq : expand p hp.out.ne_zero f * map φ g = f ^ p)
    (n : ℕ) :
    ∃ a, φ a = coeff n f := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n.eq_zero_or_pos with rfl | hn
    · exact ⟨1, by simp [h0]⟩
    -- Lift the preceding coefficients.
    let t : PowerSeries A := mk fun i => if hi : i < n then (ih i hi).choose else 0
    have ht (i) (hi : i < n) : coeff i (f - map φ t) = 0 := by
      simp only [map_sub, coeff_map, t, coeff_mk, dite_eq_left hi, (ih i hi).choose_spec, sub_self]
    -- The error over A vanishes mod p by Frobenius.
    let E := expand p hp.out.ne_zero t * g - t ^ p
    have hE : map r E = 0 := by
      rw [show E = _ - _ from rfl, map_sub, map_mul, hg, map_pow, map_expand, expand_zmod,
        mul_one, sub_self]
    obtain ⟨a, ha⟩ := hr (coeff n E) (by rw [← coeff_map, hE, map_zero])
    refine ⟨a, mul_left_cancel₀ (Nat.cast_ne_zero (R := K) |>.mpr hp.out.ne_zero) ?_⟩
    calc
      _ = coeff n (map φ E) := by rw [coeff_map, ha, map_mul, map_natCast]
      _ = _ := by
        unfold E
        rw [map_sub, map_mul, map_pow, map_expand, coeff_error h0 heq hn ht, mul_comm]
        simp [t]

end Criterion

/- ## Functional equation of the Artin–Hasse exponential -/

variable {K : Type*} [Field K]

variable (K) in
open scoped Classical in
/- Logarithm of the Artin–Hasse exponential. -/
def logSeries (q : ℕ) : PowerSeries K :=
  mk fun n => if ∃ j : ℕ, n = q ^ j then (n : K)⁻¹ else 0

open scoped Classical in
lemma coeff_logSeries (q n : ℕ) :
    coeff n (logSeries K q) = if ∃ j : ℕ, n = q ^ j then (n : K)⁻¹ else 0 :=
  coeff_mk _ _

lemma constantCoeff_logSeries (q : ℕ) : constantCoeff (logSeries K q) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_logSeries]
  simp

lemma hasSubst_logSeries (q : ℕ) : HasSubst (logSeries K q) :=
  .of_constantCoeff_zero' (constantCoeff_logSeries q)

variable [CharZero K]

variable (K) in
/- Artin–Hasse exponential. -/
def series (q : ℕ) : PowerSeries K :=
  subst (logSeries K q) (exp K)

private lemma logSeries_eq :
    expand p hp.out.ne_zero (logSeries K p) + (p : K) • X = (p : K) • logSeries K p := by
  classical
  ext n
  rw [map_add, map_smul, map_smul, coeff_X]
  by_cases h : p ∣ n
  · have hn : n ≠ 1 := fun e => hp.out.not_dvd_one (e ▸ h)
    obtain ⟨m, rfl⟩ := h
    have he : (∃ j : ℕ, p * m = p ^ j) ↔ (∃ j : ℕ, m = p ^ j) := by
      constructor
      · rintro ⟨_ | j, hj⟩
        · rw [pow_zero] at hj; contradiction
        · rw [pow_succ'] at hj
          exact ⟨j, mul_left_cancel₀ hp.out.ne_zero hj⟩
      · rintro ⟨j, rfl⟩
        exact ⟨j + 1, (pow_succ' ..).symm⟩
    rw [coeff_expand_mul, ite_eq_right hn, smul_zero, add_zero, coeff_logSeries, coeff_logSeries]
    simp only [he]
    split
    · rw [Nat.cast_mul, mul_inv, smul_eq_mul,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero)]
    · rw [smul_zero]
  · rw [coeff_expand_of_not_dvd _ _ _ h, zero_add, coeff_logSeries]
    by_cases hn : n = 1
    · subst n
      rw [ite_eq_left rfl, ite_eq_left ⟨0, (pow_zero _).symm⟩, Nat.cast_one, inv_one]
    · rw [ite_eq_right hn, ite_eq_right]
      rintro ⟨_ | j, rfl⟩
      · exact hn (pow_zero _)
      · exact h (dvd_pow_self _ (Nat.succ_ne_zero _))

private lemma series_eq :
    expand p hp.out.ne_zero (series K p) * rescale (p : K) (exp K) = (series K p) ^ p := by
  rw [series, ← subst_pow (hasSubst_logSeries _), exp_pow_eq_rescale_exp,
    subst_rescale _ (hasSubst_logSeries _), ← logSeries_eq,
    subst_exp_add (.of_constantCoeff_zero' (by rw [constantCoeff_expand,
      constantCoeff_logSeries])) (.smul_X' _), rescale_eq_subst, expand_apply,
      subst_comp_subst_apply (hasSubst_logSeries _) (.X_pow hp.out.ne_zero), expand_apply]

private lemma constantCoeff_series (q : ℕ) : constantCoeff (series K q) = 1 := by
  rw [series, constantCoeff_eq, constantCoeff_subst (hasSubst_logSeries _),
    finsum_eq_single _ 0]
  · simp
  · intro i hi
    rw [map_pow, ← constantCoeff_eq, constantCoeff_logSeries, zero_pow hi, smul_zero]

/- ## Integrality -/

private lemma coeff_rescale_aux {A : Type*} [CommRing A] (φ : A →+* K) (r : A →+* ZMod p)
    (hu : ∀ n : ℕ, ¬p ∣ n → IsUnit (n : A))
    (n : ℕ) :
    ∃ a, φ a = coeff n (rescale (p : K) (exp K)) ∧ r a = coeff n 1 := by
  rw [coeff_rescale, coeff_exp, map_div₀, map_one, map_natCast, mul_one_div]
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨1, by simp⟩
  let k := n.factorial.factorization p
  let m := ordCompl[p] n.factorial
  have hk : k < n := (Nat.factorization_def _ hp.out).trans_lt
    (padicValNat_factorial_lt_of_ne_zero p hn.ne')
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp
    (hu m (Nat.not_dvd_ordCompl hp.out n.factorial_ne_zero))
  refine ⟨b * p ^ (n - k), ?_, ?_⟩
  · have h : n.factorial = p ^ k * m := (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
    rw [eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero), mul_comm,
      ← map_natCast φ, ← map_mul]
    rw [h, Nat.cast_mul, Nat.cast_pow, mul_assoc, ← mul_assoc (m : A), hb, one_mul,
      ← pow_add, Nat.add_sub_of_le hk.le, map_pow, map_natCast]
  · rw [map_mul, map_pow, map_natCast, ZMod.natCast_self,
      zero_pow (Nat.sub_pos_of_lt hk).ne', mul_zero, coeff_one, ite_eq_right hn.ne']

private lemma coeff_lift {A : Type*} [CommRing A] (φ : A →+* K) (r : A →+* ZMod p)
    (hu : ∀ n : ℕ, ¬p ∣ n → IsUnit (n : A)) (hr : ∀ a, r a = 0 → (p : A) ∣ a)
    (n : ℕ) :
    ∃ a, φ a = coeff n (series K p) := by
  choose g h₁ h₂ using coeff_rescale_aux φ r hu
  have hg : map φ (mk g) = rescale (p : K) (exp K) := by
    ext i; rw [coeff_map, coeff_mk, h₁]
  refine dwork (g := mk g) φ r hr ?_ (constantCoeff_series _) ?_ n
  · ext i; rw [coeff_map, coeff_mk, h₂]
  · rw [hg, series_eq]

/- Integrality of the Artin–Hasse exponential for an absolute value above `p`. -/
theorem integral {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (hv' : v p < 1) (n : ℕ) :
    v (coeff n (series K p)) ≤ 1 := by
  -- Use the lifting result with the localization of ℤ.
  let M : Submonoid ℤ :=
    { carrier := {z | v z = 1 ∧ IsUnit (z : ZMod p)}
      one_mem' := by simp
      mul_mem' := by
        rintro _ _ ⟨hx, hx'⟩ ⟨hy, hy'⟩
        exact ⟨by rw [Int.cast_mul, map_mul, hx, hy, mul_one],
          by rw [Int.cast_mul]; exact hx'.mul hy'⟩ }
  let A := Localization M
  let φ : A →+* K :=
    IsLocalization.lift (M := M) (g := Int.castRingHom K) fun z => isUnit_iff_ne_zero.mpr <| by
      have h : v z.val = 1 := z.property.1
      exact fun he => zero_ne_one <| by rwa [show (z.val : K) = 0 from he, map_zero] at h
  let r : A →+* ZMod p :=
    IsLocalization.lift (M := M) (g := Int.castRingHom (ZMod p)) fun z => z.property.2
  have hu (m : ℕ) (hm : ¬p ∣ m) : IsUnit (m : A) := by
    have hm' : (m : ℤ) ∈ M := by
      constructor
      · rw [Int.cast_natCast]
        exact LocalData.av_natCast_of_not_dvd hp.out hv hv' hm
      · rw [Int.cast_natCast, isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
        exact hm
    simpa using IsLocalization.map_units A (⟨_, hm'⟩ : M)
  have hr (a) (ha : r a = 0) : (p : A) ∣ a := by
    obtain ⟨⟨b, d⟩, h⟩ := IsLocalization.surj M a
    have hb : (p : ℤ) ∣ b := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← map_intCast r]
      simp only [eq_intCast] at h
      rw [← h, map_mul, ha, zero_mul]
    rw [← (IsLocalization.map_units A d).dvd_mul_right, h]
    simpa using map_dvd (algebraMap ℤ A) hb
  obtain ⟨a, ha⟩ := coeff_lift φ r hu hr n
  obtain ⟨⟨b, d⟩, h⟩ := IsLocalization.surj M a
  have hvd : v (d.val : K) = 1 := d.property.1
  have he := congrArg (fun z => v (φ z)) h
  simp only [eq_intCast, map_mul, ha, map_intCast, hvd, mul_one] at he
  rw [he]
  exact hv.apply_intCast_le_one (by simp) (map_one v) v.map_neg

end OAI.NumberTheory.ExtendedRiemannHypothesis.ArtinHasse

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Mask/Approx.lean -/
section

/- # Perturbation into masks

A mask approximates any finite nonempty minimum of PL profiles from
strictly below, with each clause itself dominating its assigned target (minus
the same error). This controls which profile belongs to each share,
needed for splitting using a mask. -/

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Mask

variable {ι : Type} [Finite ι] [Nonempty ι] {ε : ℝ}

private theorem exists_approx_cvx (f : ι → PL) (hf : ∀ i, (f i).Cvx) (hε : 0 < ε) :
    ∃ (M : Mask) (π : Option M.Y → ι),
      (∀ c x, f (π c) x - ε ≤ M.clause c x) ∧
      ∀ i x, M.profile x < f i x := by
  -- Obtain a support pair exact at zero for each profile.
  choose p hp hzero using fun i => (hf i).exists_pair_le 0
  simp only [Pair.apply_zero] at hzero
  -- Realize each profile minus ε by taps. Include a side clause for
  -- every profile, giving the row an intercept bonus ε/2.
  choose s hs heq using fun i => (hf i).sub_const ε
  have bound i (j : s i) : j.val.pl ≤ f i - PL.const ε := by
    rw [heq]
    exact Finset.le_sup' _ j.prop
  obtain ⟨a, ha⟩ := exists_eq_finInf (fun i => f i 0)
  let := Fintype.ofFinite ι
  let M : Mask :=
    { Y := ι
      I := s a
      J := fun y => s y
      nonemptyI := (hs a).to_subtype
      row := fun y => p y - ⟨0, ε / 2⟩
      head := fun j => j
      side := fun _ j => j
      head_lt := by
        intro j y
        have hj := bound a j 0
        simp only [Pair.pl_apply, Pair.apply_zero, PL.sub_apply, PL.const_apply] at hj
        simp only [Pair.sub_b, hzero]
        linarith [finInf_le (fun i => f i 0) y]
      side_lt := by
        intro y j
        have hj := bound y j 0
        simp only [Pair.pl_apply, Pair.apply_zero, PL.sub_apply, PL.const_apply] at hj
        simp only [Pair.sub_b, hzero]
        linarith }
  -- The set of taps guarantees the clause has the required lower bound.
  refine ⟨M, fun c => c.elim a id, ?_, ?_⟩
  · intro c
    suffices f (c.elim a id) - PL.const ε ≤ M.clause c by exact this
    cases c with
    | none =>
      change f a - PL.const ε ≤ M.headProfile
      rw [heq]
      exact Finset.sup'_le _ _ fun j hj => M.head_le ⟨j, hj⟩
    | some y =>
      change f y - PL.const ε ≤ M.sideProfile y
      rw [heq]
      exact Finset.sup'_le _ _ fun j hj => M.side_le y ⟨j, hj⟩
  -- Test just side clause i for the upper bound on profile i.
  · intro i x
    refine (M.profile_le_side i x).trans_lt ?_
    rw [sideProfile, PL.finSup_apply, finSup_lt_iff]
    rintro (_ | j)
    · change (p i - ⟨0, ε / 2⟩) x < f i x
      simpa using (sub_lt_self (p i x) (half_pos hε)).trans_le (hp i x)
    · exact (bound i j x).trans_lt (sub_lt_self _ hε)

/- Mask approximation with simultaneous targets and control of every clause.

For each clause `c`, select an input profile index `π c`; the clause
achieves at least this target minus `ε`. On the other hand the overall
mask profile is strictly below *every* input profile. -/
theorem exists_approx (f : ι → PL) (hε : 0 < ε) :
    ∃ (M : Mask) (π : Option M.Y → ι),
      (∀ c x, f (π c) x - ε ≤ M.clause c x) ∧
      ∀ i x, M.profile x < f i x := by
  -- Apply convex approximation to all clauses of all the inputs.
  choose s hs hc heq using fun i => (f i).exists_inf'_cvx
  have : Nonempty (Σ i, s i) := by
    let i := Classical.arbitrary ι
    exact ⟨⟨i, (hs i).to_subtype.some⟩⟩
  let g : (Σ i, s i) → PL := fun j => j.2
  obtain ⟨M, π, hlo, hhi⟩ := exists_approx_cvx g (fun j => hc j.1 _ j.2.prop) hε
  refine ⟨M, fun c => (π c).1, ?_, ?_⟩
  · have h (j : Σ i, s i) : f j.1 ≤ g j := by
      rw [heq]
      exact Finset.inf'_le id j.2.prop
    exact fun c x => le_trans (sub_le_sub_right (h (π c) x) ε) (hlo c x)
  · intro i x
    rw [heq, PL.inf'_apply, Finset.lt_inf'_iff]
    exact fun k hk => hhi ⟨i, k, hk⟩ x

/- Every PL profile admits arbitrarily good uniform approximation
from strictly below by a mask. -/
theorem exists_profile (f : PL) (hε : 0 < ε) :
    ∃ M : Mask, (∀ x, f x - ε ≤ M.profile x) ∧ (∀ x, M.profile x < f x) := by
  obtain ⟨M, _, hlo, hhi⟩ := exists_approx (fun _ : Unit => f) hε
  refine ⟨M, ?_, hhi ()⟩
  intro x
  rw [profile, PL.finInf_apply]
  exact le_finInf fun c => hlo c x

end OAI.NumberTheory.ExtendedRiemannHypothesis.Mask

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Mask/Reindex.lean -/
section

/- # Reordering mask applications

Equalities on pressure including in the presence of a weight,
using the Yoneda trick and the universal property of mask application. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

private def sigmaOption {α : Type} (γ : Option α → Type) :
    (Σ i, γ i) ≃ γ none ⊕ (Σ i, γ (some i)) where
  toFun
    | ⟨none, x⟩ => Sum.inl x
    | ⟨some i, x⟩ => Sum.inr ⟨i, x⟩
  invFun := Sum.elim (Sigma.mk none) (fun p => ⟨some p.1, p.2⟩)
  left_inv := by rintro ⟨(_|_), _⟩ <;> rfl
  right_inv := by rintro (_|_) <;> rfl

/- Swap the last two summands of a three-fold sum. -/
def swapRight (X Y Z : Type) : (X ⊕ Y) ⊕ Z ≃ (X ⊕ Z) ⊕ Y :=
  (Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (.refl X) (.sumComm Y Z)).trans
    (.symm (.sumAssoc _ _ _)))

private lemma sub_sum (a : EReal) (b c : ℝ) : a - (↑(b + c) : EReal) = a - c - b := by
  rw [sub_eq_add_neg, ← EReal.coe_neg, neg_add_rev, EReal.coe_add, ← add_assoc]
  rfl

section

variable {R K L X α β : Type} [CommRing R] [Field K]
  [Finite L] [Finite X] [Finite α] [Finite β]
  [Law] (T : Bose R L X) (P : Pricing R K) {t : ℝ} (ht : 0 < t) (w : BoseWeight K L X)

include ht

lemma press_masks_empty [IsEmpty α] (M : α → Mask) (x : α → Signal R L X) :
    (T.masks M x).press P t (BoseWeight.rename Sum.inl w) = T.press P t w := by
  let e := Equiv.sumEmpty X (Σ i, (M i).Y)
  apply (Law.at_scale P ht).press_yoneda e
  · rw [BoseWeight.rename_rename]
    exact BoseWeight.rename_id w
  · intro Z _ V f hf
    rw [masks_embeds_iff (hf.comp e.injective)]
    exact ⟨And.left, fun h => ⟨h, isEmptyElim⟩⟩

lemma normPress_empty [IsEmpty α] (M : α → Mask) (x : α → Signal R L X) :
    T.normPress P t M x w = T.press P t w := by
  rw [normPress, finsum_of_isEmpty, EReal.coe_zero, sub_zero, press_masks_empty _ _ ht]

/- Normalized pressure is invariant under reindexing masks. -/
lemma normPress_equiv (e : α ≃ β)
    {M : α → Mask} {x : α → Signal R L X} {N : β → Mask} {y : β → Signal R L X}
    (hM : ∀ i, M i = N (e i)) (hx : ∀ i, x i = y (e i)) :
    T.normPress P t M x w = T.normPress P t N y w := by
  obtain rfl : M = (fun i => N (e i)) := funext hM
  obtain rfl : x = y ∘ e := funext hx
  unfold normPress
  congr 1
  · let d := Equiv.sumCongr (.refl X) (Equiv.sigmaCongrLeft (β := fun i => (N i).Y) e)
    apply (Law.at_scale P ht).press_yoneda d
    · rw [BoseWeight.rename_rename]; rfl
    · intro Z _ V f hf
      rw [masks_embeds_iff (hf.comp d.injective), masks_embeds_iff hf]
      rw [e.surjective.forall]
      rfl
  · exact congrArg _ (finsum_comp_equiv e (f := fun i => (N i).dummy t))

/- Compute family pressure recursively, peeling off one mask. -/
lemma normPress_option (M : Option α → Mask) (x : Option α → Signal R L X) :
    T.normPress P t M x w =
      (T.mask (M none) (x none)).normPress P t
        (fun i => M (some i)) (fun i => Signal.rename Sum.inl (x (some i)))
        (BoseWeight.rename Sum.inl w) -
      (↑((M none).dummy t) : EReal) := by
  let := Fintype.ofFinite α
  rw [normPress_eq, Fintype.sum_option, sub_sum, normPress_eq]
  congr 2
  let e := (Equiv.sumCongr (.refl X) (sigmaOption (fun i => (M i).Y))).trans
    (.symm (.sumAssoc _ _ _))
  apply (Law.at_scale P ht).press_yoneda e
  · rw [BoseWeight.rename_rename, BoseWeight.rename_rename]; rfl
  · intro Z _ V f hf
    rw [masks_embeds_iff (hf.comp e.injective), masks_embeds_iff hf,
      mask_embeds_iff (hf.comp Sum.inl_injective)]
    simp only [Option.forall, Signal.rename_rename, and_assoc]
    rfl

lemma normPress_split (M : α → Mask) (x : α → Signal R L X) (i : α) :
    T.normPress P t M x w =
      (T.mask (M i) (x i)).normPress P t
        (fun j : {j // j ≠ i} => M j) (fun j => Signal.rename Sum.inl (x j))
        (BoseWeight.rename Sum.inl w) -
      (↑((M i).dummy t) : EReal) := by
  classical
  let e := Equiv.optionSubtypeNe i
  rw [← T.normPress_equiv P ht w e (M := M ∘ e) (x := x ∘ e) (fun _ => rfl) (fun _ => rfl)]
  exact T.normPress_option P ht w (M ∘ e) (x ∘ e)

/- Two families can be applied in either order (all inputs
signals in the original system). -/
lemma press_masks_masks_comm
    (M : α → Mask) (x : α → Signal R L X) (N : β → Mask) (y : β → Signal R L X) :
    ((T.masks M x).masks N (fun j => Signal.rename Sum.inl (y j))).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) =
      ((T.masks N y).masks M (fun i => Signal.rename Sum.inl (x i))).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) := by
  let e := swapRight X (Σ i, (M i).Y) (Σ j, (N j).Y)
  apply (Law.at_scale P ht).press_yoneda e
  · simp only [BoseWeight.rename_rename]
    rfl
  · intro Z _ V f hf
    have h := hf.comp e.injective
    rw [masks_embeds_iff h, masks_embeds_iff (h.comp Sum.inl_injective),
      masks_embeds_iff hf, masks_embeds_iff (hf.comp Sum.inl_injective)]
    simp only [Signal.rename_rename, and_assoc]
    exact and_congr_right' and_comm

lemma press_masks_mask_comm
    (M : α → Mask) (x : α → Signal R L X) (N : Mask) (y : Signal R L X) :
    ((T.masks M x).mask N (Signal.rename Sum.inl y)).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) =
      ((T.mask N y).masks M (fun i => Signal.rename Sum.inl (x i))).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) := by
  let e := swapRight X (Σ i, (M i).Y) N.Y
  apply (Law.at_scale P ht).press_yoneda e
  · simp only [BoseWeight.rename_rename]
    rfl
  · intro Z _ V f hf
    have h := hf.comp e.injective
    rw [mask_embeds_iff h, masks_embeds_iff (h.comp Sum.inl_injective),
      masks_embeds_iff hf, mask_embeds_iff (hf.comp Sum.inl_injective)]
    simp only [Signal.rename_rename, and_assoc]
    exact and_congr_right' and_comm

/- Split off an arbitrary mask to be applied last. -/
lemma press_masks_split (M : α → Mask) (x : α → Signal R L X) (i : α) :
    (T.masks M x).press P t (BoseWeight.rename Sum.inl w) =
      ((T.masks (fun j : {j // j ≠ i} => M j) (fun j => x j)).mask (M i)
        (Signal.rename Sum.inl (x i))).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) := by
  classical
  let := Fintype.ofFinite α
  rw [press_masks_mask_comm _ _ ht]
  have h := T.normPress_split P ht w M x i
  rw [normPress_eq, normPress_eq, ← sub_sum,
    ← Fintype.sum_eq_add_sum_subtype_ne (fun j => (M j).dummy t) i] at h
  simpa only [EReal.sub_add_cancel] using
    congrArg (· + (↑(∑ j, (M j).dummy t) : EReal)) h

/- Concatenation has the effect of applying first one family and then the other. -/
lemma normPress_sum
    (M : α → Mask) (x : α → Signal R L X) (N : β → Mask) (y : β → Signal R L X) :
    T.normPress P t (Sum.elim M N) (Sum.elim x y) w =
      (T.masks M x).normPress P t N (fun j => Signal.rename Sum.inl (y j))
        (BoseWeight.rename Sum.inl w) -
      (↑(∑ᶠ i, (M i).dummy t) : EReal) := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [normPress_eq, Fintype.sum_sum_type, sub_sum, normPress_eq, finsum_eq_sum_of_fintype]
  simp only [Sum.elim_inl, Sum.elim_inr]
  congr 2
  let e : X ⊕ (Σ k, (Sum.elim M N k).Y) ≃ (X ⊕ (Σ i, (M i).Y)) ⊕ (Σ j, (N j).Y) :=
    (Equiv.sumCongr (.refl X) (Equiv.sumSigmaDistrib (fun k => (Sum.elim M N k).Y))).trans
      (.symm (.sumAssoc _ _ _))
  apply (Law.at_scale P ht).press_yoneda e
  · rw [BoseWeight.rename_rename, BoseWeight.rename_rename]; rfl
  · intro Z _ V f hf
    rw [masks_embeds_iff (hf.comp e.injective), masks_embeds_iff hf,
      masks_embeds_iff (hf.comp Sum.inl_injective)]
    simp only [Sum.forall, Signal.rename_rename, and_assoc]
    rfl

end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Mask/Compare.lean -/
section

/- # Normalization and comparison for mask families

The lower mask law means that, after subtracting each dummy cost,
adding masks can only increase pressure. This gives a comparison
principle: to bound normalized pressure for a family `M` in terms of
that of `N`, it suffices to bound `M` relative to a system with `N`
already present. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

variable {R K L X α β : Type} [CommRing R] [Field K]
  [Finite L] [Finite X] [Finite α] [Finite β]
  [Mask.Law] (T : Bose R L X) (P : Pricing R K) {t : ℝ} (ht : 0 < t) (w : BoseWeight K L X)
  (M : α → Mask) (x : α → Signal R L X) (N : β → Mask) (y : β → Signal R L X)

include ht

lemma press_le_normPress : T.press P t w ≤ T.normPress P t M x w := by
  induction h : Nat.card α using Nat.strong_induction_on generalizing X α with
  | ind n ih =>
    cases isEmpty_or_nonempty α with
    | inl _ => exact le_of_eq (T.normPress_empty P ht w M x).symm
    | inr hα =>
      obtain ⟨i⟩ := hα
      rw [T.normPress_split P ht w M x i, EReal.le_sub_iff_add_le (by simp) (by simp)]
      have hlt : Nat.card {j // j ≠ i} < n := by
        rw [← h]
        exact Finite.card_subtype_lt fun hi => hi rfl
      exact (Mask.Law.lower T P ht w _ _).trans (ih _ hlt _ _ _ _ rfl)

lemma normPress_add_le :
    T.normPress P t M x w + (↑(∑ᶠ j, (N j).dummy t) : EReal) ≤
      (T.masks N y).normPress P t M (fun i => Signal.rename Sum.inl (x i))
        (BoseWeight.rename Sum.inl w) := by
  rw [normPress, normPress, ← press_masks_masks_comm _ _ ht,
    sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg]
  refine EReal.sub_le_sub ?_ le_rfl
  exact EReal.add_le_of_le_sub ((T.masks M x).press_le_normPress P ht _ N _)

/- Compare two families by adding one family to a system with the other. -/
lemma normPress_compare {C : EReal}
    (h : (T.masks N y).normPress P t M (fun i => Signal.rename Sum.inl (x i))
        (BoseWeight.rename Sum.inl w) ≤
      (T.masks N y).press P t (BoseWeight.rename Sum.inl w) + C) :
    T.normPress P t M x w ≤ T.normPress P t N y w + C := by
  conv_rhs => lhs; rw [normPress]
  rw [sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg,
    EReal.le_sub_iff_add_le (by simp) (by simp)]
  exact (T.normPress_add_le P ht w M x N y).trans h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

end

end
