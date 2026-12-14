import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai02
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai03
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai04
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai05
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai07
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai10
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai11
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai14
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai16
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.LinearAlgebra.Pi

/-!
Ported from OpenAI math Family 007 (openai/math commit 231fff3d, Apache License 2.0).
Bundle Oai17: 18 source units.
-/

namespace DyadicChowlaOai007

section MBoundsReciprocalPaddingLaw
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def reciprocalPaddingPrimeLaw (p : ℕ) : FiniteLaw Bool :=
  booleanLaw (4 / ((p : ℝ) + 4)) (by positivity) (by
    apply (div_le_one (by positivity)).mpr
    exact le_add_of_nonneg_left (Nat.cast_nonneg p))

noncomputable def reciprocalPaddingLaw (Q : Finset ℕ) : FiniteLaw (Q → Bool) :=
  FiniteLaw.independent (fun p : Q => reciprocalPaddingPrimeLaw p)

lemma reciprocal_padding_atom (p : ℕ) (hp : 0 < p) (b : Bool) :
    (reciprocalPaddingPrimeLaw p).weight b * (1 + 4 / (p : ℝ)) =
      if b then 4 / (p : ℝ) else 1 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hp4 : (p : ℝ) + 4 ≠ 0 := by positivity
  cases b <;> simp only [reciprocalPaddingPrimeLaw, booleanLaw, Bool.false_eq_true, ↓reduceIte]
  all_goals field_simp <;> ring

lemma paddingSelectedDivisor_cast (Q : Finset ℕ) (b : Q → Bool) :
    (paddingSelectedDivisor Q b : ℝ) = ∏ p : Q, if b p then (p.val : ℝ) else 1 := by
  rw [paddingSelectedDivisor, Nat.cast_prod]
  simp only [selectedCoordinates, prod_filter]

lemma reciprocal_padding_weight (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (b : Q → Bool) :
    (reciprocalPaddingLaw Q).weight b * paddingTiltNormalizer Q =
      paddingDivisorCoefficient Q b / (paddingSelectedDivisor Q b : ℝ) := by
  simp only [reciprocalPaddingLaw, FiniteLaw.independent, paddingTiltNormalizer,
    ← prod_mul_distrib]
  rw [paddingDivisorCoefficient, paddingSelectedDivisor_cast, ← prod_div_distrib]
  apply prod_congr rfl
  intro p _
  rw [reciprocal_padding_atom p (hQ p p.property).pos]
  cases b p <;> simp

lemma reciprocal_padding_average (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (F : ℕ → ℝ) :
    (reciprocalPaddingLaw Q).average (fun b => F (paddingSelectedDivisor Q b)) =
      (paddingTiltNormalizer Q)⁻¹ *
        ∑ q ∈ retainedPrimeDivisors Q, ((4 : ℝ) ^ q.primeFactors.card / (q : ℝ)) * F q := by
  have hS := paddingTiltNormalizer_pos Q
  let G (q : retainedPrimeDivisors Q) : ℝ :=
    ((4 : ℝ) ^ q.val.primeFactors.card / (q.val : ℝ)) * F q.val
  have hatom (b : Q → Bool) :
      (reciprocalPaddingLaw Q).weight b * F (paddingSelectedDivisor Q b) =
        (paddingTiltNormalizer Q)⁻¹ * G (paddingDivisorEquiv Q hQ b) := by
    have hw := reciprocal_padding_weight Q hQ b
    change _ = (paddingTiltNormalizer Q)⁻¹ *
      ((4 : ℝ) ^ (paddingSelectedDivisor Q b).primeFactors.card /
        (paddingSelectedDivisor Q b : ℝ) * F (paddingSelectedDivisor Q b))
    rw [paddingSelectedDivisor_primeFactors Q hQ b, paddingAvailablePrimes_card,
      ← paddingDivisorCoefficient_eq_four_pow]
    calc
      _ = (paddingTiltNormalizer Q)⁻¹ *
          (((reciprocalPaddingLaw Q).weight b * paddingTiltNormalizer Q) *
            F (paddingSelectedDivisor Q b)) := by field_simp [hS.ne']
      _ = _ := by rw [hw]
  unfold FiniteLaw.average
  simp_rw [hatom]
  rw [← mul_sum, (paddingDivisorEquiv Q hQ).sum_comp G]
  congr 1
  exact sum_coe_sort (retainedPrimeDivisors Q)
    (fun q : ℕ => ((4 : ℝ) ^ q.primeFactors.card / (q : ℝ)) * F q)

lemma FiniteLaw.independent_average_coordinate {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] (μ : ι → FiniteLaw A) (i : ι) (f : A → ℝ) :
    (FiniteLaw.independent μ).average (fun x => f (x i)) = (μ i).average f := by
  have hh := FiniteLaw.independent_average_product μ (fun j x => if j = i then f x else 1)
  have he (j : ι) : (μ j).average (fun x => if j = i then f x else 1) =
      if j = i then (μ i).average f else 1 := by
    by_cases hj : j = i
    · subst j
      simp
    · simp [hj]
  simpa only [he, prod_ite_eq', mem_univ, ite_true] using hh

lemma reciprocal_padding_count_average (Q : Finset ℕ) :
    (reciprocalPaddingLaw Q).average booleanCount = ∑ p : Q, 4 / ((p.val : ℝ) + 4) := by
  change (FiniteLaw.independent (fun p : Q => reciprocalPaddingPrimeLaw p)).average
    (fun b : Q → Bool => ∑ p : Q, if b p then 1 else 0) = _
  rw [FiniteLaw.average_sum]
  apply sum_congr rfl
  intro p _
  rw [FiniteLaw.independent_average_coordinate (fun p : Q => reciprocalPaddingPrimeLaw p) p
    (fun b : Bool => if b then 1 else 0)]
  simp [reciprocalPaddingPrimeLaw, booleanLaw, FiniteLaw.average]

lemma reciprocal_padding_log_average (Q : Finset ℕ) :
    (reciprocalPaddingLaw Q).average (paddingLog Q) =
      ∑ p : Q, (4 / ((p.val : ℝ) + 4)) * Real.log p.val := by
  change (FiniteLaw.independent (fun p : Q => reciprocalPaddingPrimeLaw p)).average
    (fun b : Q → Bool => ∑ p : Q, if b p then Real.log p.val else 0) = _
  rw [FiniteLaw.average_sum]
  apply sum_congr rfl
  intro p _
  rw [FiniteLaw.independent_average_coordinate (fun p : Q => reciprocalPaddingPrimeLaw p) p
    (fun b : Bool => if b then Real.log p.val else 0)]
  simp [reciprocalPaddingPrimeLaw, booleanLaw, FiniteLaw.average]

end TwoPointCorrelations
end MBoundsReciprocalPaddingLaw

section MWalksRetainedLiouvilleEdges
namespace TwoPointCorrelations

open scoped Classical

noncomputable def retainedLiouvilleScalar (g : ℤ → ℝ) (keep : ℤ → Prop) (n : ℤ) : ℂ :=
  if keep n then (g n : ℂ) * integerLiouville n else 0

noncomputable def retainedLiouvilleEdge (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
    (extra keep : ℤ → Prop) (h d q : ℕ) (n m : ℤ) : ℂ :=
  if keep n ∧ keep m ∧ q ∈ Q ∧ m = n + (h * q * d : ℕ) ∧
    eligible q ∧ (q : ℤ) ∣ n ∧ integerEdgeKeep Q u eligible g L K extra n ∧
    integerEdgeKeep Q u eligible g L K extra m then
      (u q * center n : ℝ) * integerLiouville n * integerLiouville m else 0

lemma retainedLiouvilleScalar_star (g : ℤ → ℝ) (keep : ℤ → Prop) (n : ℤ) :
    star (retainedLiouvilleScalar g keep n) = retainedLiouvilleScalar g keep n := by
  unfold retainedLiouvilleScalar
  split_ifs <;> simp [star_mul, star_integerLiouville, mul_comm]

theorem retainedLiouvilleEdge_test (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → Prop)
    (g center : ℤ → ℝ) (L K : ℝ) (extra keep : ℤ → Prop)
    (h d q : ℕ) (n m : ℤ) (hg : ∀ z, g z ≠ 0) :
    star (retainedLiouvilleScalar g keep n) *
        (directedIntegerEdge Q u eligible g center L K extra h d q n m : ℂ) *
        retainedLiouvilleScalar g keep m =
      (L : ℂ) * retainedLiouvilleEdge Q u eligible g center L K extra keep h d q n m := by
  by_cases hn : keep n
  · by_cases hm : keep m
    · simp only [retainedLiouvilleScalar, ite_eq_left hn, ite_eq_left hm]
      rw [directedEdge_liouville_test Q u eligible g center L K extra h d q n m hg]
      simp only [retainedLiouvilleEdge, hn, hm, true_and]
      split_ifs <;> simp only [Complex.ofReal_mul, mul_zero]
      ring
    · simp [retainedLiouvilleScalar, retainedLiouvilleEdge, hm]
  · simp [retainedLiouvilleScalar, retainedLiouvilleEdge, hn]

end TwoPointCorrelations
end MWalksRetainedLiouvilleEdges

section MWalksBlockEndpointSum
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma block_endpoint_sum (M r : ℕ) (i : Fin M) (c : ℤ) (F : ℤ → ℂ) :
    (∑ j : Fin M, if (j.val : ℤ) + c = (i.val : ℤ) + c + r then F ((j.val : ℤ) + c) else 0) =
      if i.val + r < M then F ((i.val : ℤ) + c + r) else 0 := by
  by_cases hi : i.val + r < M
  · let j₀ : Fin M := ⟨i.val + r, hi⟩
    have he (j : Fin M) : (j.val : ℤ) + c = (i.val : ℤ) + c + r ↔ j = j₀ := by
      constructor
      · intro hj
        apply Fin.ext
        dsimp only [j₀]
        omega
      · rintro rfl
        dsimp only [j₀]
        push_cast
        ring
    simp only [he, sum_ite_eq', mem_univ, ite_true, hi]
    congr 1
    dsimp [j₀]
    ring
  · have he (j : Fin M) : (j.val : ℤ) + c ≠ (i.val : ℤ) + c + r := by
      intro hj
      have hjM := j.isLt
      omega
    simp [he, hi]

lemma block_supported_edge_sum (M r : ℕ) (c : ℤ) (F : ℤ → ℤ → ℂ)
    (hsupport : ∀ n m : ℤ, m ≠ n + r → F n m = 0) (i : Fin M) :
    (∑ j : Fin M, F ((i.val : ℤ) + c) ((j.val : ℤ) + c)) =
      if i.val + r < M then F ((i.val : ℤ) + c) ((i.val : ℤ) + c + r) else 0 := by
  have he (j : Fin M) : F ((i.val : ℤ) + c) ((j.val : ℤ) + c) =
      if (j.val : ℤ) + c = (i.val : ℤ) + c + r then
        F ((i.val : ℤ) + c) ((j.val : ℤ) + c) else 0 := by
    split_ifs with h
    · rfl
    · exact hsupport _ _ h
  calc
    _ = ∑ j : Fin M, if (j.val : ℤ) + c = (i.val : ℤ) + c + r then
        F ((i.val : ℤ) + c) ((j.val : ℤ) + c) else 0 := sum_congr rfl (fun j _ => he j)
    _ = _ := block_endpoint_sum M r i c (F ((i.val : ℤ) + c))

lemma retainedLiouvilleEdge_support (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → Prop)
    (g center : ℤ → ℝ) (L K : ℝ) (extra keep : ℤ → Prop)
    (h d q : ℕ) (n m : ℤ) (hm : m ≠ n + (h * q * d : ℕ)) :
    retainedLiouvilleEdge Q u eligible g center L K extra keep h d q n m = 0 := by
  unfold retainedLiouvilleEdge
  split_ifs with he
  · exact (hm he.2.2.2.1).elim
  · rfl

lemma retainedLiouvilleEdge_block_sum (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → Prop)
    (g center : ℤ → ℝ) (L K : ℝ) (extra keep : ℤ → Prop)
    (h d q M : ℕ) (c : ℤ) (i : Fin M) :
    (∑ j : Fin M, retainedLiouvilleEdge Q u eligible g center L K extra keep h d q
      ((i.val : ℤ) + c) ((j.val : ℤ) + c)) =
      if i.val + h * q * d < M then
        retainedLiouvilleEdge Q u eligible g center L K extra keep h d q
          ((i.val : ℤ) + c) ((i.val : ℤ) + c + (h * q * d : ℕ)) else 0 :=
  block_supported_edge_sum M (h * q * d) c _
    (retainedLiouvilleEdge_support Q u eligible g center L K extra keep h d q) i

end TwoPointCorrelations
end MWalksBlockEndpointSum

section MWalksBlockEdgeForm
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem directed_block_form_eq {E : Type*} [Fintype E] (r : E → ℕ)
    (F : E → ℤ → ℤ → ℂ)
    (hsupport : ∀ (e : E) (n m : ℤ), m ≠ n + r e → F e n m = 0) (M t : ℕ) :
    (∑ e : E, ∑ i : Fin M, ∑ j : Fin M,
      F e ((i.val : ℤ) + (t + 2 : ℕ)) ((j.val : ℤ) + (t + 2 : ℕ))) =
      edgeBlockSum univ r (fun e n => F e n ((n : ℤ) + r e)) M t := by
  let g (i : ℕ) := ∑ e : E, if i + r e < M then
    F e ((i : ℤ) + (t + 2 : ℕ)) ((i : ℤ) + (t + 2 : ℕ) + r e) else 0
  calc
    _ = ∑ i : Fin M, ∑ e : E, ∑ j : Fin M,
        F e ((i.val : ℤ) + (t + 2 : ℕ)) ((j.val : ℤ) + (t + 2 : ℕ)) := sum_comm
    _ = ∑ i : Fin M, g i.val := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro e _
      exact block_supported_edge_sum M (r e) (t + 2 : ℕ) (F e) (hsupport e) i
    _ = ∑ i ∈ range M, g i := Fin.sum_univ_eq_sum_range g M
    _ = _ := by
      unfold edgeBlockSum g
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro e _
      have he : i + r e < M ↔ i + 1 + r e ≤ M := by omega
      simp only [he, Nat.cast_add, Nat.cast_ofNat]
      simp only [add_assoc, add_left_comm, add_comm]

theorem directed_block_form_prefix_error {E : Type*} [Fintype E]
    (r : E → ℕ) (F : E → ℤ → ℤ → ℂ)
    (hsupport : ∀ (e : E) (n m : ℤ), m ≠ n + r e → F e n m = 0)
    (M R N : ℕ) (hM : 0 < M) (hN : 0 < N) (D : ℝ) (hD : 0 ≤ D)
    (hr : ∀ e, r e ≤ R)
    (hrow : ∀ n : ℕ, 0 < n → (∑ e : E, ‖F e n ((n : ℤ) + r e)‖) ≤ D) :
    ‖((∑ t ∈ range N, ∑ e : E, ∑ i : Fin M, ∑ j : Fin M,
        F e ((i.val : ℤ) + (t + 2 : ℕ)) ((j.val : ℤ) + (t + 2 : ℕ))) / (M : ℂ)) / (N : ℂ) -
      positivePrefix (fun n => ∑ e : E, F e n ((n : ℤ) + r e)) N / (N : ℂ)‖ ≤
        (R : ℝ) / M * D + 2 * (M : ℝ) / N * D := by
  have hb := edgeBlockSum_prefix_error univ r (fun e n => F e n ((n : ℤ) + r e))
    M R N hM hN D hD (fun e _ => hr e) hrow
  simpa only [directed_block_form_eq r F hsupport] using hb

end TwoPointCorrelations
end MWalksBlockEdgeForm

section MWalksBlockFormPrefixBound
namespace TwoPointCorrelations

open Finset

lemma edgeBlockSum_norm_average_le {E : Type*} [Fintype E]
    (r : E → ℕ) (c : E → ℕ → ℂ) (M N : ℕ) :
    ‖((∑ t ∈ range N, edgeBlockSum univ r c M t) / (M : ℂ)) / (N : ℂ)‖ ≤
      uniformAverage (fun t : Fin N => ‖edgeBlockSum univ r c M t.val‖) / M := by
  simp only [norm_div, Complex.norm_natCast]
  calc
    _ ≤ ((∑ t ∈ range N, ‖edgeBlockSum univ r c M t‖) / (M : ℝ)) / N := by
      gcongr
      exact norm_sum_le _ _
    _ = _ := by
      rw [uniformAverage, Fintype.card_fin, Fin.sum_univ_eq_sum_range
        (fun t => ‖edgeBlockSum univ r c M t‖) N]
      ring

theorem block_form_prefix_bound {E : Type*} [Fintype E]
    (r : E → ℕ) (c : E → ℕ → ℂ) (A : ℕ → ℂ)
    (M R N : ℕ) (hM : 0 < M) (hN : 0 < N) (L B D : ℝ)
    (hL : 0 < L) (hD : 0 ≤ D) (hr : ∀ e, r e ≤ R)
    (hrow : ∀ n : ℕ, 0 < n → (∑ e : E, ‖c e n‖) ≤ D)
    (hA : ∀ t, A t = (2 * (L : ℂ)) * edgeBlockSum univ r c M t)
    (havg : uniformAverage (fun t : Fin N => ‖A t.val‖) ≤ B) :
    ‖positivePrefix (fun n => ∑ e : E, c e n) N / (N : ℂ)‖ ≤
      B / (2 * L * M) + (R : ℝ) / M * D + 2 * (M : ℝ) / N * D := by
  have he : uniformAverage (fun t : Fin N => ‖A t.val‖) =
      (2 * L) * uniformAverage (fun t : Fin N => ‖edgeBlockSum univ r c M t.val‖) := by
    simp only [hA, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
    unfold uniformAverage
    rw [← mul_sum]
    ring
  have hb : uniformAverage (fun t : Fin N => ‖edgeBlockSum univ r c M t.val‖) ≤ B / (2 * L) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * L)).mpr
    rw [mul_comm, ← he]
    exact havg
  have hprefix := edgeBlockSum_prefix_error univ r c M R N hM hN D hD
    (fun e _ => hr e) hrow
  let Z := ((∑ t ∈ range N, edgeBlockSum univ r c M t) / (M : ℂ)) / (N : ℂ)
  have hZ : ‖Z‖ ≤ B / (2 * L * M) := by
    apply (edgeBlockSum_norm_average_le r c M N).trans
    calc
      _ ≤ (B / (2 * L)) / M := div_le_div_of_nonneg_right hb (Nat.cast_nonneg _)
      _ = _ := by ring
  have ht := norm_sub_le Z
    (Z - positivePrefix (fun n => ∑ e : E, c e n) N / (N : ℂ))
  have hid : Z - (Z - positivePrefix (fun n => ∑ e : E, c e n) N / (N : ℂ)) =
      positivePrefix (fun n => ∑ e : E, c e n) N / (N : ℂ) := by ring
  rw [hid] at ht
  dsimp only [Z] at ht hZ
  linarith

end TwoPointCorrelations
end MWalksBlockFormPrefixBound

section MWalksSelectedPairRank
namespace TwoPointCorrelations

open Finset

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem selected_label_pairs_independent (label : ι → α) (offset : ι → α → ℝ)
    (S : Finset (EqualLabelPairs label))
    (hind : LinearIndependent ℝ (pairFamily (labelPairVectors label offset) S)) :
    LinearIndependent ℝ (Sum.elim
      (fun p : S => offset p.val.val.2.1 - offset p.val.val.2.2)
      (fun p : S => Pi.basisFun ℝ α p.val.val.1)) := by
  apply pairFamily_sum_independent
  convert hind using 1
  funext z
  rcases z with ⟨p, j⟩
  fin_cases j <;> simp [pairFamily, labelPairVectors]

omit [Fintype ι] in

theorem selected_label_pairs_disjoint_minor (label : ι → α) (offset : ι → α → ℝ)
    (S : Finset (EqualLabelPairs label))
    (hind : LinearIndependent ℝ (pairFamily (labelPairVectors label offset) S)) :
    Function.Injective (fun p : S => p.val.val.1) ∧
      ∃ pivot : S → α, Function.Injective pivot ∧
        (∀ (i j : S), pivot i ≠ j.val.val.1) ∧
        (Matrix.of fun (i j : S) =>
          (offset i.val.val.2.1 - offset i.val.val.2.2) (pivot j)).det ≠ 0 := by
  exact independent_pairs_disjoint_minor _ _
    (selected_label_pairs_independent label offset S hind)

end TwoPointCorrelations
end MWalksSelectedPairRank

section MBoundsCoordinateEmbedding
namespace TwoPointCorrelations

open Finset
open scoped Classical

variable {α β ρ : Type*} [Fintype α] [Fintype β]

lemma extendByZero_basis (e : α → β) (he : Function.Injective e) (a : α) :
    Function.ExtendByZero.linearMap ℝ ℝ e (Pi.basisFun ℝ α a) = Pi.basisFun ℝ β (e a) := by
  classical
  ext b
  by_cases hb : ∃ c, e c = b
  · obtain ⟨c, rfl⟩ := hb
    change Function.extend e (Pi.basisFun ℝ α a) 0 (e c) = _
    rw [he.extend_apply]
    simp [Pi.basisFun_apply, Pi.single_apply, he.eq_iff]
  · change Function.extend e (Pi.basisFun ℝ α a) 0 b = _
    rw [Function.extend_apply' _ _ _ hb]
    have hne : b ≠ e a := fun h => hb ⟨a, h.symm⟩
    simp [Pi.basisFun_apply, hne]

omit [Fintype α] [Fintype β] in
lemma extendByZero_injective (e : α → β) (he : Function.Injective e) :
    Function.Injective (Function.ExtendByZero.linearMap ℝ ℝ e) := by
  intro x y hxy
  funext a
  have h := congrFun hxy (e a)
  simpa only [Function.ExtendByZero.linearMap_apply, he.extend_apply] using h

lemma formalDeparture_extend (e : α → β) (he : Function.Injective e)
    (label : ℕ → α) (coefficient : ℕ → ℝ) (n : ℕ) :
    Function.ExtendByZero.linearMap ℝ ℝ e (formalDeparture label coefficient n) =
      formalDeparture (e ∘ label) coefficient n := by
  unfold formalDeparture
  simp only [map_sum, map_smul, extendByZero_basis e he, Function.comp_apply]

theorem selected_rank_rename_iff (e : α → β) (he : Function.Injective e)
    (label : ℕ → α) (coefficient : ℕ → ℝ) (left right : ρ → ℕ) (control : ρ → α) :
    LinearIndependent ℝ (Sum.elim
      (fun i => formalDeparture label coefficient (left i) - formalDeparture label coefficient (right i))
      (fun i => Pi.basisFun ℝ α (control i))) ↔
    LinearIndependent ℝ (Sum.elim
      (fun i => formalDeparture (e ∘ label) coefficient (left i) -
        formalDeparture (e ∘ label) coefficient (right i))
      (fun i => Pi.basisFun ℝ β (e (control i)))) := by
  let E := Function.ExtendByZero.linearMap ℝ ℝ e
  have hfamily : (E ∘ Sum.elim
      (fun i => formalDeparture label coefficient (left i) - formalDeparture label coefficient (right i))
      (fun i => Pi.basisFun ℝ α (control i))) = Sum.elim
      (fun i => formalDeparture (e ∘ label) coefficient (left i) -
        formalDeparture (e ∘ label) coefficient (right i))
      (fun i => Pi.basisFun ℝ β (e (control i))) := by
    funext i
    rcases i with i | i
    · exact (map_sub E _ _).trans (congrArg₂ (· - ·)
        (formalDeparture_extend e he label coefficient (left i))
        (formalDeparture_extend e he label coefficient (right i)))
    · exact extendByZero_basis e he (control i)
  constructor
  · intro h
    rw [← hfamily]
    exact h.map' E (LinearMap.ker_eq_bot.mpr (extendByZero_injective e he))
  · intro h
    rw [← hfamily] at h
    exact LinearIndependent.of_comp E h

end TwoPointCorrelations
end MBoundsCoordinateEmbedding

section MWalksWeightedWordCircuit
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def weightedStateCircuit {R n t m : ℕ}
    (qindex : Fin R → Fin n → Fin m) (pindex : Fin t → Fin m)
    (S : Fin R → Finset (Fin n)) (bits : BooleanCube t) (c : AC0Circuit m) :
    AC0Circuit m :=
  AC0Circuit.conjunction (fun i : Fin 3 =>
    ![activeStateVectorCircuit qindex S, AC0Circuit.assignmentTerm pindex bits, c] i)

lemma weightedStateCircuit_eval {R n t m : ℕ}
    (qindex : Fin R → Fin n → Fin m) (pindex : Fin t → Fin m)
    (S : Fin R → Finset (Fin n)) (bits : BooleanCube t) (c : AC0Circuit m)
    (x : BooleanCube m) :
    (weightedStateCircuit qindex pindex S bits c).eval x = true ↔
      (∀ r, activeState (fun i => x (qindex r i)) = S r) ∧
      (fun i => x (pindex i)) = bits ∧ c.eval x = true := by
  simp only [weightedStateCircuit, AC0Circuit.conjunction_eval, Fin.forall_fin_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ,
    activeStateVectorCircuit_eval, AC0Circuit.assignmentTerm_eval_true]
  simp

lemma weightedStateCircuit_depth {R n t m : ℕ}
    (qindex : Fin R → Fin n → Fin m) (pindex : Fin t → Fin m)
    (S : Fin R → Finset (Fin n)) (bits : BooleanCube t) (c : AC0Circuit m)
    (hc : c.depth ≤ 19) :
    (weightedStateCircuit qindex pindex S bits c).depth ≤ 20 := by
  apply AC0Circuit.conjunction_depth (d := 19)
  intro i
  fin_cases i
  · exact (activeStateVectorCircuit_depth qindex S).trans (by norm_num)
  · simp [AC0Circuit.assignmentTerm_depth]
  · exact hc

lemma weightedStateCircuit_size {R n t m : ℕ}
    (qindex : Fin R → Fin n → Fin m) (pindex : Fin t → Fin m)
    (S : Fin R → Finset (Fin n)) (bits : BooleanCube t) (c : AC0Circuit m) :
    (weightedStateCircuit qindex pindex S bits c).size =
      3 + R * (1 + n) + t + c.size := by
  simp [weightedStateCircuit, AC0Circuit.conjunction_size, Fin.sum_univ_succ,
    activeStateVectorCircuit_size, AC0Circuit.assignmentTerm_size]
  omega

theorem weightedWord_scalar_expansion {R n t m : ℕ} (M : ℕ)
    (qindex : Fin R → Fin n → Fin m) (pindex : Fin t → Fin m)
    (f : (Fin R → Finset (Fin n)) → BooleanCube t → ℝ)
    (c : AC0Circuit m) (x : BooleanCube m) :
    (if (∀ r, (activeState (fun i => x (qindex r i))).card ≤ M) ∧ c.eval x = true
      then f (fun r => activeState (fun i => x (qindex r i))) (fun i => x (pindex i))
      else 0) =
    ∑ b : (Fin R → boundedActiveStates n M) × BooleanCube t,
      f (fun r => (b.1 r).val) b.2 *
        (weightedStateCircuit qindex pindex (fun r => (b.1 r).val) b.2 c).indicator x := by
  by_cases hx : (∀ r, (activeState (fun i => x (qindex r i))).card ≤ M) ∧ c.eval x = true
  · let b₀ : (Fin R → boundedActiveStates n M) × BooleanCube t :=
      (fun r => ⟨activeState (fun i => x (qindex r i)), mem_boundedActiveStates.mpr (hx.1 r)⟩,
        fun i => x (pindex i))
    rw [ite_eq_left hx, sum_eq_single b₀]
    · have he := (weightedStateCircuit_eval qindex pindex
        (fun r => (b₀.1 r).val) b₀.2 c x).mpr ⟨fun _ => rfl, rfl, hx.2⟩
      simp only [AC0Circuit.indicator, he, ite_true, mul_one]
      rfl
    · intro b _ hb
      have he : (weightedStateCircuit qindex pindex
          (fun r => (b.1 r).val) b.2 c).eval x ≠ true := by
        intro he
        obtain ⟨hS, hp, _⟩ := (weightedStateCircuit_eval qindex pindex _ _ c x).mp he
        apply hb
        apply Prod.ext
        · funext r
          exact Subtype.ext (hS r).symm
        · exact hp.symm
      simp [AC0Circuit.indicator, he]
    · simp
  · rw [ite_eq_right hx]
    symm
    apply sum_eq_zero
    intro b _
    have he : (weightedStateCircuit qindex pindex
        (fun r => (b.1 r).val) b.2 c).eval x ≠ true := by
      intro he
      obtain ⟨hS, _, hc⟩ := (weightedStateCircuit_eval qindex pindex _ _ c x).mp he
      apply hx
      refine ⟨?_, hc⟩
      intro r
      rw [hS r]
      exact mem_boundedActiveStates.mp (b.1 r).property
    simp [AC0Circuit.indicator, he]

lemma weightedWord_coefficient_mass {R n t M : ℕ}
    (f : (Fin R → Finset (Fin n)) → BooleanCube t → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ b : (Fin R → boundedActiveStates n M) × BooleanCube t,
      |f (fun r => (b.1 r).val) b.2| ≤ C) :
    (∑ b : (Fin R → boundedActiveStates n M) × BooleanCube t,
      |f (fun r => (b.1 r).val) b.2|) ≤
        (((M + 1) * (n + 1) ^ M : ℕ) : ℝ) ^ R * (2 : ℝ) ^ t * C := by
  calc
    _ ≤ ∑ _b : (Fin R → boundedActiveStates n M) × BooleanCube t, C :=
      sum_le_sum (fun b _ => hf b)
    _ = ((boundedActiveStates n M).card : ℝ) ^ R * (2 : ℝ) ^ t * C := by
      simp [BooleanCube, Fintype.card_prod, Nat.cast_mul, Nat.cast_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast boundedActiveStates_card n M) R)
        (by positivity)) hC

end TwoPointCorrelations
end MWalksWeightedWordCircuit

section MWalksWeightedWordBudget
namespace TwoPointCorrelations

lemma weightedWord_coefficient_budget {R n t M : ℕ} (L : ℝ)
    (f : (Fin R → Finset (Fin n)) → BooleanCube t → ℝ)
    (hL : 4800 ≤ L) (hn : (n : ℝ) ≤ Real.exp L)
    (hM : (M : ℝ) ≤ 400 * Real.log L) (hR : (R : ℝ) ≤ 4 * L)
    (ht : (t : ℝ) ≤ L ^ 2)
    (hf : ∀ b : (Fin R → boundedActiveStates n M) × BooleanCube t,
      |f (fun r => (b.1 r).val) b.2| ≤ Real.exp (L ^ 4)) :
    (∑ b : (Fin R → boundedActiveStates n M) × BooleanCube t,
      |f (fun r => (b.1 r).val) b.2|) ≤ Real.exp (L ^ 5) := by
  have hLp : 0 ≤ L := by linarith
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have ht' : (2 : ℝ) ^ t ≤ Real.exp (L ^ 2) := by
    calc
      _ ≤ (Real.exp 1) ^ t := pow_le_pow_left₀ (by norm_num) htwo t
      _ = Real.exp (t : ℝ) := by rw [← Real.exp_nat_mul]; simp
      _ ≤ _ := Real.exp_le_exp.mpr ht
  apply (weightedWord_coefficient_mass f (Real.exp (L ^ 4)) (Real.exp_pos _).le hf).trans
  calc
    _ ≤ Real.exp (L ^ 4) * Real.exp (L ^ 2) * Real.exp (L ^ 4) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (active_state_family_cost L n M R hL hn hM hR) ht'
          (by positivity) (by positivity)) (by positivity)
    _ = Real.exp (2 * L ^ 4 + L ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h24 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ (by linarith : 1 ≤ L) (by norm_num)
      have h45 : 3 * L ^ 4 ≤ L ^ 5 := by
        calc
          _ ≤ L * L ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hLp _)
          _ = _ := by ring
      linarith

lemma weightedStateCircuit_size_budget {R n t m : ℕ} (L : ℝ)
    (qindex : Fin R → Fin n → Fin m) (pindex : Fin t → Fin m)
    (S : Fin R → Finset (Fin n)) (bits : BooleanCube t) (c : AC0Circuit m)
    (hL : 8 ≤ L) (hn : (n : ℝ) ≤ Real.exp L) (hR : (R : ℝ) ≤ 4 * L)
    (ht : (t : ℝ) ≤ L ^ 2) (hc : (c.size : ℝ) ≤ Real.exp (L ^ 3)) :
    ((weightedStateCircuit qindex pindex S bits c).size : ℝ) ≤ Real.exp (L ^ 6) := by
  rw [weightedStateCircuit_size]
  push_cast
  have hLp : 0 ≤ L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hEL : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hE1 : (1 : ℝ) ≤ Real.exp L := Real.one_le_exp_iff.mpr hLp
  have hE8 : (8 : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hR' : (R : ℝ) * (1 + n) ≤ Real.exp (3 * L) := by
    calc
      _ ≤ (4 * L) * (2 * Real.exp L) :=
        mul_le_mul hR (by linarith) (by positivity) (by positivity)
      _ ≤ 8 * (Real.exp L * Real.exp L) := by nlinarith [Real.exp_pos L]
      _ ≤ Real.exp L * (Real.exp L * Real.exp L) :=
        mul_le_mul_of_nonneg_right hE8 (by positivity)
      _ = Real.exp (3 * L) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hL3 : 3 * L ≤ L ^ 3 := by nlinarith
  have hE3 : Real.exp (3 * L) ≤ Real.exp (L ^ 3) := Real.exp_le_exp.mpr hL3
  have ht' : (t : ℝ) ≤ Real.exp (L ^ 3) := by
    calc
      _ ≤ L ^ 2 := ht
      _ ≤ L ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
      _ ≤ Real.exp (L ^ 3) := by linarith [Real.add_one_le_exp (L ^ 3)]
  have hE4 : (4 : ℝ) ≤ Real.exp (L ^ 3) := by
    linarith [Real.add_one_le_exp (L ^ 3)]
  have h36 : 2 * L ^ 3 ≤ L ^ 6 := by
    have h3 : 2 ≤ L ^ 3 := by nlinarith
    nlinarith [sq_nonneg (L ^ 3 - 1)]
  calc
    _ ≤ 4 * Real.exp (L ^ 3) := by linarith [hR'.trans hE3]
    _ ≤ Real.exp (L ^ 3) * Real.exp (L ^ 3) :=
      mul_le_mul_of_nonneg_right hE4 (by positivity)
    _ = Real.exp (2 * L ^ 3) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr h36

end TwoPointCorrelations
end MWalksWeightedWordBudget

section MWalksWeightedWordComparison
namespace TwoPointCorrelations

open Finset Filter

theorem BravermanDepth22Input.eventually_weighted_word_comparison
    (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (m : ℕ) (s : Fin m → ℕ) [∀ i, NeZero (s i)],
      0 < m → (m : ℝ) ≤ Real.exp L + 1 →
      Pairwise (fun i j => (s i).Coprime (s j)) →
      (∀ i, (s i : ℝ) ≤ Real.exp L) →
      ∀ (R n t Ninput M : ℕ), (n : ℝ) ≤ Real.exp L →
      (M : ℝ) ≤ 400 * Real.log L → (R : ℝ) ≤ 4 * L → (t : ℝ) ≤ L ^ 2 →
      ∀ (coord : Fin Ninput → Fin m)
        (test : ∀ i, ZMod (s (coord i)) → Bool)
        (qindex : Fin R → Fin n → Fin Ninput) (pindex : Fin t → Fin Ninput)
        (f : (Fin R → Finset (Fin n)) → BooleanCube t → ℝ) (c : AC0Circuit Ninput),
      (∀ b : (Fin R → boundedActiveStates n M) × BooleanCube t,
        |f (fun r => (b.1 r).val) b.2| ≤ Real.exp (L ^ 4)) →
      c.depth ≤ 19 → (c.size : ℝ) ≤ Real.exp (L ^ 3) →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let F := fun z : ∀ j, ZMod (s j) =>
        let bits := residueCircuitInputs s coord test z
        if (∀ r, (activeState (fun i => bits (qindex r i))).card ≤ M) ∧ c.eval bits = true
        then f (fun r => activeState (fun i => bits (qindex r i))) (fun i => bits (pindex i))
        else 0
      |uniformAverage (fun x : Fin N => F (fun j => (a + x.val : ZMod (s j)))) -
        uniformAverage F| ≤ Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hscalar⟩ := hBr.eventually_scalar_residue_comparison 1 (by norm_num)
  refine ⟨A, hA, ?_⟩
  filter_upwards [hscalar, eventually_ge_atTop (4800 : ℝ)] with L hscalar hL
  intro m s _ hm hmexp hcop hs R n t Ninput M hn hM hR ht coord test qindex pindex f c hf hc hsize a N hN
  let circuits := fun b : (Fin R → boundedActiveStates n M) × BooleanCube t =>
    weightedStateCircuit qindex pindex (fun r => (b.1 r).val) b.2 c
  let coeff := fun b : (Fin R → boundedActiveStates n M) × BooleanCube t =>
    f (fun r => (b.1 r).val) b.2
  have hb := hscalar m s hm hmexp hcop hs _ Ninput coord test circuits coeff
    (fun b => weightedStateCircuit_depth qindex pindex _ _ c hc)
    (fun b => weightedStateCircuit_size_budget L qindex pindex _ _ c (by linarith) hn hR ht hsize)
    (by simpa only [one_mul] using weightedWord_coefficient_budget L f hL hn hM hR ht hf)
    a N hN
  have hexpand (z : ∀ j, ZMod (s j)) :
      (if (∀ r, (activeState (fun i => residueCircuitInputs s coord test z (qindex r i))).card ≤ M) ∧
          c.eval (residueCircuitInputs s coord test z) = true
        then f (fun r => activeState (fun i => residueCircuitInputs s coord test z (qindex r i)))
          (fun i => residueCircuitInputs s coord test z (pindex i)) else 0) =
      ∑ b : (Fin R → boundedActiveStates n M) × BooleanCube t, coeff b *
        eventIndicator (residueCircuitEvent s coord test (circuits b)) z :=
    weightedWord_scalar_expansion M qindex pindex f c (residueCircuitInputs s coord test z)
  dsimp only
  simpa only [← hexpand] using hb

end TwoPointCorrelations
end MWalksWeightedWordComparison

section MBoundsAffineWeightedWordComparison
namespace TwoPointCorrelations

open Finset Filter

theorem BravermanDepth22Input.eventually_affine_weighted_word_comparison
    (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (m : ℕ) (s : Fin m → ℕ) [∀ i, NeZero (s i)],
      0 < m → (m : ℝ) ≤ Real.exp L + 1 →
      Pairwise (fun i j => (s i).Coprime (s j)) →
      (∀ i, (s i : ℝ) ≤ Real.exp L) →
      ∀ (R n t Ninput M : ℕ), (n : ℝ) ≤ Real.exp L →
      (M : ℝ) ≤ 400 * Real.log L → (R : ℝ) ≤ 4 * L → (t : ℝ) ≤ L ^ 2 →
      ∀ (coord : Fin Ninput → Fin m)
        (test : ∀ i, ZMod (s (coord i)) → Bool)
        (qindex : Fin R → Fin n → Fin Ninput) (pindex : Fin t → Fin Ninput)
        (f : (Fin R → Finset (Fin n)) → BooleanCube t → ℝ) (c : AC0Circuit Ninput),
      (∀ b : (Fin R → boundedActiveStates n M) × BooleanCube t,
        |f (fun r => (b.1 r).val) b.2| ≤ Real.exp (L ^ 4)) →
      c.depth ≤ 19 → (c.size : ℝ) ≤ Real.exp (L ^ 3) →
      ∀ a l N : ℕ, (∀ i, l.Coprime (s i)) → Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let F := fun z : ∀ j, ZMod (s j) =>
        let bits := residueCircuitInputs s coord test z
        if (∀ r, (activeState (fun i => bits (qindex r i))).card ≤ M) ∧ c.eval bits = true
        then f (fun r => activeState (fun i => bits (qindex r i))) (fun i => bits (pindex i))
        else 0
      |uniformAverage (fun x : Fin N => F (fun j => (a + l * x.val : ZMod (s j)))) -
        uniformAverage F| ≤ Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hbase⟩ := hBr.eventually_weighted_word_comparison
  refine ⟨A, hA, ?_⟩
  filter_upwards [hbase] with L hbase
  intro m s _ hm hmexp hcop hs R n t Ninput M hn hM hR ht coord test qindex pindex f c hf hc hsize a l N hl hN
  let affineTest := fun i (z : ZMod (s (coord i))) =>
    test i ((a : ZMod (s (coord i))) + (l : ZMod (s (coord i))) * z)
  let F := fun z : ∀ j, ZMod (s j) =>
    let bits := residueCircuitInputs s coord test z
    if (∀ r, (activeState (fun i => bits (qindex r i))).card ≤ M) ∧ c.eval bits = true
    then f (fun r => activeState (fun i => bits (qindex r i))) (fun i => bits (pindex i))
    else 0
  let G := fun z : ∀ j, ZMod (s j) =>
    let bits := residueCircuitInputs s coord affineTest z
    if (∀ r, (activeState (fun i => bits (qindex r i))).card ≤ M) ∧ c.eval bits = true
    then f (fun r => activeState (fun i => bits (qindex r i))) (fun i => bits (pindex i))
    else 0
  have hbits (z : ∀ j, ZMod (s j)) : residueCircuitInputs s coord affineTest z =
      residueCircuitInputs s coord test (fun j => (a : ZMod (s j)) + (l : ZMod (s j)) * z j) := rfl
  have hG (z : ∀ j, ZMod (s j)) : G z =
      F (fun j => (a : ZMod (s j)) + (l : ZMod (s j)) * z j) := by
    dsimp only [G, F]
    rw [hbits]
  have hb := hbase m s hm hmexp hcop hs R n t Ninput M hn hM hR ht
    coord affineTest qindex pindex f c hf hc hsize 0 N hN
  change |uniformAverage (fun x : Fin N => G (fun j => ((0 : ℕ) : ZMod (s j)) + x.val)) -
    uniformAverage G| ≤ Real.exp (-(L ^ 9)) at hb
  have hGfun : G = fun z => F (fun j => (a : ZMod (s j)) + (l : ZMod (s j)) * z j) := funext hG
  rw [hGfun] at hb
  rw [uniformAverage_residue_affine s a l hl F] at hb
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_zero, zero_add] using hb

end TwoPointCorrelations
end MBoundsAffineWeightedWordComparison

section MWalksWitnessCover
namespace TwoPointCorrelations

open Finset

variable {ι W A : Type*} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]

def DependsOn (support : Finset ι) (F : (ι → A) → Bool) : Prop :=
  ∀ x y, (∀ i ∈ support, x i = y i) → F x = F y

noncomputable def witnessIntersection (I : W → (ι → A) → Bool) (S : Finset W)
    (x : ι → A) : ℝ := ∏ w ∈ S, if I w x then 1 else 0

noncomputable def witnessAvoidance (I : W → (ι → A) → Bool) (x : ι → A) : ℝ :=
  ∏ w : W, (1 - if I w x then 1 else 0)

def witnessSupport (support : W → Finset ι) (S : Finset W) : Finset ι :=
  S.biUnion support

omit [DecidableEq W] in
lemma mixedDifference_sum (a : ι → A) (F : W → (ι → A) → ℝ) (x : ι → A) :
    mixedDifference a (fun y => ∑ w : W, F w y) x = ∑ w : W, mixedDifference a (F w) x := by
  unfold mixedDifference
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

lemma mixedDifference_const_mul (a : ι → A) (c : ℝ) (F : (ι → A) → ℝ) (x : ι → A) :
    mixedDifference a (fun y => c * F y) x = c * mixedDifference a F x := by
  unfold mixedDifference
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  ring

lemma mixedDifference_eq_zero_of_ignores (a : ι → A) (F : (ι → A) → ℝ) (x : ι → A)
    (i : ι) (hF : ∀ u v, (∀ j, j ≠ i → u j = v j) → F u = F v) :
    mixedDifference a F x = 0 := by
  have hterm (S : Finset ι) (hiS : i ∉ S) :
      (-1 : ℝ) ^ Sᶜ.card * F (forceCoordinates S a x) +
        (-1 : ℝ) ^ (insert i S)ᶜ.card * F (forceCoordinates (insert i S) a x) = 0 := by
    have hvalues : F (forceCoordinates S a x) = F (forceCoordinates (insert i S) a x) := by
      apply hF
      intro j hji
      simp [forceCoordinates_apply, hji]
    have hcard : Sᶜ.card = (insert i S)ᶜ.card + 1 := by
      rw [← insert_compl_insert hiS, card_insert_of_notMem (by simp)]
    rw [hcard, pow_succ, hvalues]
    ring
  unfold mixedDifference
  have hpowerset : (Finset.univ : Finset ι).powerset = (Finset.univ : Finset (Finset ι)) := by ext; simp
  rw [← hpowerset, ← insert_erase (Finset.mem_univ i),
    Finset.sum_powerset_insert (Finset.notMem_erase i Finset.univ), ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro S hS
  exact hterm S (fun hi => (Finset.mem_erase.mp ((Finset.mem_powerset.mp hS) hi)).1 rfl)

omit [Fintype ι] [DecidableEq ι] in
lemma witnessAvoidance_expansion (I : W → (ι → A) → Bool) (x : ι → A) :
    witnessAvoidance I x =
      ∑ S : Finset W, (-1 : ℝ) ^ S.card * witnessIntersection I S x := by
  unfold witnessAvoidance witnessIntersection
  have h := Finset.prod_sub (fun _ : W => (1 : ℝ)) (fun w => if I w x then 1 else 0) Finset.univ
  simpa using h

omit [Fintype ι] [Fintype W] [DecidableEq W] in
lemma witnessIntersection_ignores (support : W → Finset ι) (I : W → (ι → A) → Bool)
    (hdepends : ∀ w, DependsOn (support w) (I w)) (S : Finset W) (i : ι)
    (hi : i ∉ witnessSupport support S) (x y : ι → A)
    (hxy : ∀ j, j ≠ i → x j = y j) :
    witnessIntersection I S x = witnessIntersection I S y := by
  unfold witnessIntersection
  apply Finset.prod_congr rfl
  intro w hw
  have hIw : I w x = I w y := hdepends w x y (by
    intro j hj
    apply hxy j
    intro hji
    exact hi (Finset.mem_biUnion.mpr ⟨w, hw, hji ▸ hj⟩))
  rw [hIw]

theorem mixedDifference_common_cover (support : W → Finset ι) (I : W → (ι → A) → Bool)
    (hdepends : ∀ w, DependsOn (support w) (I w)) (a x : ι → A)
    (hnonzero : mixedDifference a (witnessAvoidance I) x ≠ 0) :
    ∃ S : Finset W, witnessSupport support S = Finset.univ ∧
      ∃ H : Finset ι, ∀ w ∈ S, I w (forceCoordinates H a x) = true := by
  have hexp : mixedDifference a (witnessAvoidance I) x =
      ∑ S : Finset W, (-1 : ℝ) ^ S.card * mixedDifference a (witnessIntersection I S) x := by
    have hf : witnessAvoidance I =
        (fun y => ∑ S : Finset W, (-1 : ℝ) ^ S.card * witnessIntersection I S y) :=
      funext (witnessAvoidance_expansion I)
    rw [hf, mixedDifference_sum]
    simp_rw [mixedDifference_const_mul]
  have hterm : ∃ S : Finset W, mixedDifference a (witnessIntersection I S) x ≠ 0 := by
    by_contra! hall
    apply hnonzero
    rw [hexp]
    simp only [hall, mul_zero, Finset.sum_const_zero]
  obtain ⟨S, hS⟩ := hterm
  have hcover : witnessSupport support S = Finset.univ := by
    by_contra hc
    have hex : ∃ i, i ∉ witnessSupport support S := by
      by_contra! hn
      exact hc (Finset.eq_univ_of_forall hn)
    obtain ⟨i, hi⟩ := hex
    exact hS (mixedDifference_eq_zero_of_ignores a (witnessIntersection I S) x i
      (witnessIntersection_ignores support I hdepends S i hi))
  obtain ⟨H, hH⟩ := exists_forced_value_ne_zero a (witnessIntersection I S) x hS
  refine ⟨S, hcover, H, ?_⟩
  intro w hw
  by_contra hIw
  have hz : witnessIntersection I S (forceCoordinates H a x) = 0 := by
    unfold witnessIntersection
    apply Finset.prod_eq_zero hw
    simp [Bool.eq_false_iff.mpr hIw]
  exact hH hz

theorem exists_private_subcover (support : W → Finset ι) (S : Finset W)
    (hS : witnessSupport support S = Finset.univ) (B : ℕ)
    (hB : ∀ w ∈ S, (support w).card ≤ B) :
    ∃ R ⊆ S, witnessSupport support R = Finset.univ ∧
      Fintype.card ι ≤ R.card * B ∧
      ∀ w ∈ R, ∃ i ∈ support w, ∀ v ∈ R, v ≠ w → i ∉ support v := by
  classical
  have hex : ∃ n : ℕ, ∃ R ⊆ S, witnessSupport support R = Finset.univ ∧ R.card = n :=
    ⟨S.card, S, Finset.Subset.refl S, hS, rfl⟩
  obtain ⟨R, hRS, hcover, hcard⟩ := Nat.find_spec hex
  have hminimal (R' : Finset W) (hR' : R' ⊆ S) (hc : witnessSupport support R' = Finset.univ) :
      R.card ≤ R'.card := by
    have h := Nat.find_min' hex ⟨R', hR', hc, rfl⟩
    omega
  refine ⟨R, hRS, hcover, ?_, ?_⟩
  · calc
      Fintype.card ι = (witnessSupport support R).card := by rw [hcover, Finset.card_univ]
      _ ≤ ∑ w ∈ R, (support w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ R, B := Finset.sum_le_sum (fun w hw => hB w (hRS hw))
      _ = R.card * B := by simp
  · intro w hw
    by_contra hn
    push Not at hn
    have hdeleted : witnessSupport support (R.erase w) = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i
      have hi : i ∈ witnessSupport support R := by rw [hcover]; exact Finset.mem_univ _
      obtain ⟨v, hv, hiv⟩ := Finset.mem_biUnion.mp hi
      by_cases hvw : v = w
      · subst v
        obtain ⟨v, hvR, hvw, hiv⟩ := hn i hiv
        exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_erase.mpr ⟨hvw, hvR⟩, hiv⟩
      · exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_erase.mpr ⟨hvw, hv⟩, hiv⟩
    have hmin := hminimal (R.erase w) (Finset.erase_subset _ _ |>.trans hRS) hdeleted
    have hlt := Finset.card_erase_lt_of_mem hw
    omega

theorem mixedDifference_private_witnesses (support : W → Finset ι) (I : W → (ι → A) → Bool)
    (hdepends : ∀ w, DependsOn (support w) (I w)) (a x : ι → A)
    (hnonzero : mixedDifference a (witnessAvoidance I) x ≠ 0)
    (B T : ℕ) (hB : ∀ w, (support w).card ≤ B) (hT : T * B < Fintype.card ι) :
    ∃ R : Finset W, R.card = T ∧ ∃ H : Finset ι,
      (∀ w ∈ R, I w (forceCoordinates H a x) = true) ∧
      ∃ mark : R → ι, Function.Injective mark ∧
        ∀ w : R, mark w ∈ support w ∧ ∀ v ∈ R, v ≠ w → mark w ∉ support v := by
  classical
  obtain ⟨S, hS, H, hH⟩ := mixedDifference_common_cover support I hdepends a x hnonzero
  obtain ⟨Q, hQS, hcover, hcount, hprivate⟩ := exists_private_subcover support S hS B
    (fun w _ => hB w)
  have hTQ : T ≤ Q.card := by nlinarith
  obtain ⟨R, hRQ, hRcard⟩ := Finset.exists_subset_card_eq hTQ
  have hp (w : R) : ∃ i ∈ support w, ∀ v ∈ R, v ≠ w → i ∉ support v := by
    obtain ⟨i, hi, hnot⟩ := hprivate w (hRQ w.property)
    exact ⟨i, hi, fun v hv hne => hnot v (hRQ hv) hne⟩
  choose mark hmark using hp
  refine ⟨R, hRcard, H, (fun w hw => hH w (hQS (hRQ hw))), mark, ?_, hmark⟩
  intro u v huv
  by_contra hne
  have hmem : mark u ∈ support v := by rw [huv]; exact (hmark v).1
  exact (hmark u).2 v v.property (fun heq => hne (Subtype.ext heq.symm)) hmem

end TwoPointCorrelations
end MWalksWitnessCover

section MWalksWitnessSystemCodes
namespace TwoPointCorrelations

open Finset

abbrev WitnessRelationSlot (n N : ℕ) (ι : Type*) :=
  ι × ι × Fin n × Fin (N + 1) × Fin (N + 1) × Fin (N + 1) × Fin (N + 1)

structure WitnessSystemData (n N : ℕ) (ι : Type*) where
  mode : Fin 4
  chosen : Finset (Fin n)
  slot : chosen → WitnessRelationSlot n N ι

noncomputable def witnessSystemCode {n N : ℕ} {ι : Type*} (d : WitnessSystemData n N ι) :
    Fin 4 × (Fin n → Option (WitnessRelationSlot n N ι)) := by
  classical
  exact (d.mode, fun i => if hi : i ∈ d.chosen then some (d.slot ⟨i, hi⟩) else none)

lemma witnessSystemCode_injective (n N : ℕ) (ι : Type*) :
    Function.Injective (@witnessSystemCode n N ι) := by
  classical
  rintro ⟨mode, chosen, slot⟩ ⟨mode', chosen', slot'⟩ heq
  have hmode : mode = mode' := congrArg Prod.fst heq
  have hfun := congrArg Prod.snd heq
  have hchosen : chosen = chosen' := by
    ext i
    have hi := congrFun hfun i
    by_cases h : i ∈ chosen
    · by_cases h' : i ∈ chosen'
      · exact iff_of_true h h'
      · exfalso
        simp [witnessSystemCode, h, h'] at hi
    · by_cases h' : i ∈ chosen'
      · exfalso
        simp [witnessSystemCode, h, h'] at hi
      · exact iff_of_false h h'
  subst mode'
  subst chosen'
  congr 1
  funext i
  have hi := congrFun hfun i.val
  simpa [witnessSystemCode, i.property] using hi

instance (n N : ℕ) (ι : Type*) [Finite ι] : Finite (WitnessSystemData n N ι) :=
  Finite.of_injective _ (witnessSystemCode_injective n N ι)

noncomputable instance (n N : ℕ) (ι : Type*) [Fintype ι] :
    Fintype (WitnessSystemData n N ι) := Fintype.ofFinite _

lemma card_witnessRelationSlot (n N : ℕ) (ι : Type*) [Fintype ι] :
    Fintype.card (WitnessRelationSlot n N ι) = Fintype.card ι ^ 2 * n * (N + 1) ^ 4 := by
  simp only [WitnessRelationSlot, Fintype.card_prod, Fintype.card_fin]
  ring

theorem card_witnessSystemData_le (n N : ℕ) (ι : Type*) [Fintype ι] :
    Fintype.card (WitnessSystemData n N ι) ≤
      4 * (1 + Fintype.card ι ^ 2 * n * (N + 1) ^ 4) ^ n := by
  have hc := Fintype.card_le_of_injective (@witnessSystemCode n N ι)
    (witnessSystemCode_injective n N ι)
  have heq : Fintype.card (Fin 4 × (Fin n → Option (WitnessRelationSlot n N ι))) =
      4 * (1 + Fintype.card ι ^ 2 * n * (N + 1) ^ 4) ^ n := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_option, card_witnessRelationSlot, Nat.add_comm]
  rw [heq] at hc
  exact hc

end TwoPointCorrelations
end MWalksWitnessSystemCodes

section MWalksWitnessCodeBounds
namespace TwoPointCorrelations

lemma card_witnessSystemData_exp (n N : ℕ) (ι : Type*) [Fintype ι]
    (hlabels : Fintype.card ι ≤ N + 1) (hn : n ≤ N + 1) :
    (Fintype.card (WitnessSystemData n N ι) : ℝ) ≤
      Real.exp (Real.log 4 + (n : ℝ) * (Real.log 2 + 7 * Real.log (N + 1))) := by
  have hpoly : Fintype.card ι ^ 2 * n * (N + 1) ^ 4 ≤ (N + 1) ^ 7 := by
    calc
      _ ≤ (N + 1) ^ 2 * (N + 1) * (N + 1) ^ 4 := by gcongr
      _ = _ := by ring
  have h1 : 1 ≤ (N + 1) ^ 7 := one_le_pow₀ (by omega)
  have hcount := card_witnessSystemData_le n N ι
  have hmajor : Fintype.card (WitnessSystemData n N ι) ≤
      4 * (2 * (N + 1) ^ 7) ^ n := by
    apply hcount.trans
    gcongr
    omega
  have hpos : (0 : ℝ) < N + 1 := by positivity
  have h7 : Real.exp (7 * Real.log ((N : ℝ) + 1)) = ((N : ℝ) + 1) ^ (7 : ℕ) := by
    simpa only [Nat.cast_ofNat, Real.exp_log hpos] using
      (Real.exp_nat_mul (Real.log ((N : ℝ) + 1)) 7)
  calc
    _ ≤ (4 : ℝ) * (2 * ((N : ℝ) + 1) ^ (7 : ℕ)) ^ n := by exact_mod_cast hmajor
    _ = _ := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4), Real.exp_nat_mul,
        Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), h7]

theorem card_witnessSystemData_scale (n N : ℕ) (ι : Type*) [Fintype ι]
    (L : ℝ) (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L)
    (hlabels : Fintype.card ι ≤ N + 1) (hnN : n ≤ N + 1)
    (hn : (n : ℝ) ≤ 4 * L) (hN : (N : ℝ) + 1 ≤ L ^ (2 : ℕ)) :
    (Fintype.card (WitnessSystemData n N ι) : ℝ) ≤
      Real.exp (63 * L * (Real.log L) ^ 2) := by
  have hlog4 : Real.log 4 ≤ 3 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlogN : Real.log ((N : ℝ) + 1) ≤ 2 * Real.log L := by
    have ht := Real.log_le_log (by positivity : (0 : ℝ) < N + 1) hN
    simpa only [Real.log_pow, Nat.cast_ofNat] using ht
  have hm := mul_le_mul_of_nonneg_left
    (show Real.log 2 + 7 * Real.log ((N : ℝ) + 1) ≤ 15 * Real.log L by linarith)
    (show (0 : ℝ) ≤ n by positivity)
  have hn' := mul_le_mul_of_nonneg_right hn (show 0 ≤ 15 * Real.log L by linarith)
  have hl : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
  have hl' := mul_le_mul_of_nonneg_left hl (show 0 ≤ 60 * L by positivity)
  have hsq : 1 ≤ L * (Real.log L) ^ 2 := by nlinarith [sq_nonneg (Real.log L)]
  apply (card_witnessSystemData_exp n N ι hlabels hnN).trans
  apply Real.exp_le_exp.mpr
  nlinarith

end TwoPointCorrelations
end MWalksWitnessCodeBounds

section MWalksWordSegments
namespace TwoPointCorrelations

open Finset

def wordStepDisplacement (h : ℕ) (w : List SignedStep) (i : ℕ) : ℤ :=
  ((w[i]?).map (SignedStep.displacement h)).getD 0

@[simp] lemma wordStepDisplacement_nil (h i : ℕ) : wordStepDisplacement h [] i = 0 := by
  simp [wordStepDisplacement]

@[simp] lemma wordStepDisplacement_cons_zero (h : ℕ) (a : SignedStep) (w : List SignedStep) :
    wordStepDisplacement h (a :: w) 0 = a.displacement h := rfl

@[simp] lemma wordStepDisplacement_cons_succ (h i : ℕ) (a : SignedStep) (w : List SignedStep) :
    wordStepDisplacement h (a :: w) (i + 1) = wordStepDisplacement h w i := rfl

lemma wordDisplacement_take (h : ℕ) (w : List SignedStep) (n : ℕ) :
    wordDisplacement h (w.take n) = ∑ i ∈ range n, wordStepDisplacement h w i := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
      cases w with
      | nil => simp
      | cons a w =>
          rw [List.take_succ_cons, wordDisplacement_cons, Finset.sum_range_succ']
          simp only [wordStepDisplacement_cons_zero, wordStepDisplacement_cons_succ, ih]
          ring

def wordSlice (w : List SignedStep) (a b : ℕ) : List SignedStep := (w.drop a).take (b - a)

lemma wordSlice_length (w : List SignedStep) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ w.length) :
    (wordSlice w a b).length = b - a := by
  simp only [wordSlice, List.length_take, List.length_drop]
  exact Nat.min_eq_left (by omega)

lemma wordSlice_split (w : List SignedStep) {a b : ℕ} (hab : a ≤ b) :
    w.take a ++ wordSlice w a b = w.take b := by
  have h := List.take_append_drop a (w.take b)
  simpa only [List.take_take, Nat.min_eq_left hab, List.drop_take, wordSlice] using h

lemma wordSlice_infix (w : List SignedStep) (a b : ℕ) : wordSlice w a b <:+: w := by
  refine ⟨w.take a, (w.drop a).drop (b - a), ?_⟩
  change (w.take a ++ (w.drop a).take (b - a)) ++ (w.drop a).drop (b - a) = w
  rw [List.append_assoc, List.take_append_drop, List.take_append_drop]

lemma wordSlice_displacement (h : ℕ) (w : List SignedStep) {a b : ℕ} (hab : a ≤ b) :
    wordDisplacement h (wordSlice w a b) = intervalDisplacement (wordStepDisplacement h w) a b := by
  have hs := congrArg (wordDisplacement h) (wordSlice_split w hab)
  rw [wordDisplacement_append, wordDisplacement_take, wordDisplacement_take] at hs
  rw [intervalDisplacement_eq_sub _ hab]
  omega

lemma wordSlice_drop (w : List SignedStep) {a b c : ℕ} (hac : a ≤ c) (hcb : c ≤ b) :
    (wordSlice w a b).drop (c - a) = wordSlice w c b := by
  simp only [wordSlice, List.drop_take, List.drop_drop]
  rw [show b - a - (c - a) = b - c by omega,
    show a + (c - a) = c by omega]

lemma tuplePrimeAt_slice (w : List SignedStep) (a b p i : ℕ) (hi : i < b - a) :
    TuplePrimeAt (wordSlice w a b) p i ↔ TuplePrimeAt w p (a + i) := by
  unfold TuplePrimeAt wordSlice
  rw [List.getElem?_take_of_lt hi, List.getElem?_drop]

lemma TuplePrimeAt.index_lt {w : List SignedStep} {p i : ℕ} (hp : TuplePrimeAt w p i) :
    i < w.length := by
  obtain ⟨_, a, ha, _⟩ := hp
  exact (List.getElem?_eq_some_iff.mp ha).1

lemma prohibitedInterval_forward_wordSlice (h s : ℕ) (supply : ℕ → ℕ → Prop)
    (w : List SignedStep) (hlen : w.length ≤ s)
    (hsupply : ∀ t ∈ w, supply t.tuple t.padding)
    (hchain : w.IsChain (fun a b => a.tuple ≠ b.tuple)) {a b : ℕ}
    (hb : b ≤ w.length)
    (hpro : ProhibitedInterval (TuplePrimeAt w) (wordStepDisplacement h w) id a b) :
    ForwardProhibited h s supply (wordSlice w a b) := by
  rcases hpro with ⟨hlenab, hinterval, p, hfirst, hlast, c, hac, hcb, hdiv⟩
  have hab : a ≤ b := by omega
  have hlength := wordSlice_length w hab hb
  refine ⟨by omega, by omega, ?_, (hchain.drop a).take (b - a), ?_, p, ?_, ?_,
    c - a, by omega, by omega, ?_⟩
  · intro t ht
    exact hsupply t ((wordSlice_infix w a b).subset ht)
  · intro q i j k hij hjk hk hqi hqk
    have hi : i < b - a := by omega
    have hj : j < b - a := by omega
    have hk' : k < b - a := by omega
    apply (tuplePrimeAt_slice w a b q j hj).mpr
    apply hinterval q (a + i) (a + j) (a + k) (by omega) (by omega) (by omega) (by omega)
    · exact (tuplePrimeAt_slice w a b q i hi).mp hqi
    · exact (tuplePrimeAt_slice w a b q k hk').mp hqk
  · simpa only [Nat.add_zero] using (tuplePrimeAt_slice w a b p 0 (by omega)).mpr hfirst
  · intro hp
    have hp' := (tuplePrimeAt_slice w a b p ((wordSlice w a b).length - 1) (by omega)).mp hp
    have heq : a + ((wordSlice w a b).length - 1) = b - 1 := by omega
    exact hlast (heq ▸ hp')
  · rw [wordSlice_drop w hac.le (by omega), wordSlice_displacement h w (by omega)]
    exact hdiv

theorem PositiveWord.avoids_prohibitedIntervals {h s : ℕ} {supply : ℕ → ℕ → Prop}
    {x : ℤ} {w : List SignedStep} (hw : PositiveWord h x w)
    (hsurvive : ∀ y, WordVertex h x w y → ¬ProhibitedSite h s supply y)
    (hlen : w.length ≤ s) (hsupply : ∀ t ∈ w, supply t.tuple t.padding)
    (hchain : w.IsChain (fun a b => a.tuple ≠ b.tuple)) :
    ∀ a b, b ≤ w.length → ¬ProhibitedInterval (TuplePrimeAt w) (wordStepDisplacement h w) id a b := by
  intro a b hb hpro
  have hword := prohibitedInterval_forward_wordSlice h s supply w hlen hsupply hchain hb hpro
  exact hw.not_prohibited_orientedInfix hsurvive (Or.inl (wordSlice_infix w a b)) hword

end TwoPointCorrelations
end MWalksWordSegments

section MWalksWordBlockGeometry
namespace TwoPointCorrelations

open Finset

lemma tuplePrimeAt_iff_getElem (w : List SignedStep) (p i : ℕ) (hi : i < w.length) :
    TuplePrimeAt w p i ↔ p.Prime ∧ p ∣ w[i].tuple := by
  simp [TuplePrimeAt, List.getElem?_eq_getElem hi]

lemma wordStepDisplacement_getElem (h : ℕ) (w : List SignedStep) (i : ℕ) (hi : i < w.length) :
    wordStepDisplacement h w i = w[i].displacement h := by
  simp [wordStepDisplacement, List.getElem?_eq_getElem hi]

lemma tuplePrime_dvd_step {h p i : ℕ} {w : List SignedStep} (hp : TuplePrimeAt w p i) :
    (p : ℤ) ∣ wordStepDisplacement h w i := by
  have hi := hp.index_lt
  have hpd := ((tuplePrimeAt_iff_getElem w p i hi).mp hp).2
  have hcast : (p : ℤ) ∣ (w[i].tuple : ℤ) := by exact_mod_cast hpd
  rw [wordStepDisplacement_getElem h w i hi]
  exact (hcast.mul_left (w[i].padding : ℤ)).trans (w[i].divisor_dvd_displacement h)

lemma PositiveWord.tuplePrime_departure {h p i : ℕ} {x : ℤ} {w : List SignedStep}
    (hw : PositiveWord h x w) (hp : TuplePrimeAt w p i) :
    (p : ℤ) ∣ x + wordDisplacement h (w.take i) := by
  induction w generalizing x i with
  | nil => simp [TuplePrimeAt] at hp
  | cons a w ih =>
      rcases hw with ⟨ha, hw⟩
      cases i with
      | zero =>
          have hp' := (tuplePrimeAt_iff_getElem (a :: w) p 0 (by simp)).mp hp
          have hcast : (p : ℤ) ∣ (a.tuple : ℤ) := by exact_mod_cast hp'.2
          simpa only [List.take_zero, wordDisplacement_nil, add_zero] using
            (hcast.mul_left (a.padding : ℤ)).trans ha
      | succ i =>
          have hp' : TuplePrimeAt w p i := by simpa [TuplePrimeAt] using hp
          simpa only [List.take_succ_cons, wordDisplacement_cons, add_assoc] using ih hw hp'

lemma PositiveWord.tuplePrime_departure_sum {h : ℕ} {x : ℤ} {w : List SignedStep}
    (hw : PositiveWord h x w) : ∀ p i, i < w.length → TuplePrimeAt w p i →
      (p : ℤ) ∣ x + ∑ a ∈ range i, wordStepDisplacement h w a := by
  intro p i _ hp
  rw [← wordDisplacement_take]
  exact hw.tuplePrime_departure hp

lemma adjacent_tuple_prime_change (w : List SignedStep) (J : ℕ)
    (hsq : ∀ a ∈ w, Squarefree a.tuple)
    (hcard : ∀ a ∈ w, a.tuple.primeFactors.card = J)
    (hchain : w.IsChain (fun a b => a.tuple ≠ b.tuple)) :
    ∀ i, i + 1 < w.length → ∃ p, TuplePrimeAt w p i ∧ ¬TuplePrimeAt w p (i + 1) := by
  intro i hi
  have hi0 : i < w.length := by omega
  have ha := List.getElem_mem hi0
  have hb := List.getElem_mem hi
  have hneq : w[i].tuple ≠ w[i + 1].tuple := (List.isChain_iff_getElem.mp hchain) i hi
  have hsets : w[i].tuple.primeFactors ≠ w[i + 1].tuple.primeFactors := by
    intro heq
    apply hneq
    calc
      _ = ∏ p ∈ w[i].tuple.primeFactors, p := (Nat.prod_primeFactors_of_squarefree (hsq _ ha)).symm
      _ = ∏ p ∈ w[i + 1].tuple.primeFactors, p := by rw [heq]
      _ = _ := Nat.prod_primeFactors_of_squarefree (hsq _ hb)
  have hnot : ¬w[i].tuple.primeFactors ⊆ w[i + 1].tuple.primeFactors := by
    intro hsub
    apply hsets
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard _ ha, hcard _ hb])
  obtain ⟨p, hpa, hpb⟩ := Finset.not_subset.mp hnot
  have hp := Nat.mem_primeFactors.mp hpa
  refine ⟨p, (tuplePrimeAt_iff_getElem w p i hi0).mpr ⟨hp.1, hp.2.1⟩, ?_⟩
  intro hpi
  have hpbi := (tuplePrimeAt_iff_getElem w p (i + 1) hi).mp hpi
  exact hpb (Nat.mem_primeFactors.mpr ⟨hpbi.1, hpbi.2, (hsq _ hb).ne_zero⟩)

lemma word_prime_support {h : ℕ} {w : List SignedStep}
    (hsupport : ∀ p j, TuplePrimeAt w p j → ¬p ∣ h ∧ ∀ a ∈ w, ¬p ∣ a.padding) :
    ∀ p i, (∃ j, j < w.length ∧ TuplePrimeAt w p j) → i < w.length →
      ¬TuplePrimeAt w p i → ¬(p : ℤ) ∣ wordStepDisplacement h w i := by
  intro p i hseen hi hnot
  obtain ⟨j, _, hpj⟩ := hseen
  have hp := hpj.1
  have hdata := hsupport p j hpj
  have ha := List.getElem_mem hi
  have htuple : ¬p ∣ w[i].tuple := by
    intro hdiv
    exact hnot ((tuplePrimeAt_iff_getElem w p i hi).mpr ⟨hp, hdiv⟩)
  rw [wordStepDisplacement_getElem h w i hi]
  exact w[i].prime_not_dvd_displacement h p hp hdata.1 (hdata.2 _ ha) htuple

lemma word_step_nonzero {h : ℕ} {w : List SignedStep} (hh : 0 < h)
    (hq : ∀ a ∈ w, 0 < a.padding) (hd : ∀ a ∈ w, Squarefree a.tuple) :
    ∀ i, i < w.length → wordStepDisplacement h w i ≠ 0 := by
  intro i hi
  rw [wordStepDisplacement_getElem h w i hi]
  have ha := List.getElem_mem hi
  have hq' : (w[i].padding : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hq _ ha))
  have hd' : (w[i].tuple : ℤ) ≠ 0 := by exact_mod_cast (hd _ ha).ne_zero
  have hh' : (h : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hh)
  unfold SignedStep.displacement
  split <;> simp_all

theorem PositiveWord.block_geometry {h s J : ℕ} {supply : ℕ → ℕ → Prop}
    {x : ℤ} {w : List SignedStep} (hw : PositiveWord h x w) (hh : 0 < h)
    (hlen : w.length ≤ s) (heligible : ∀ a ∈ w, supply a.tuple a.padding)
    (hq : ∀ a ∈ w, 0 < a.padding) (hsq : ∀ a ∈ w, Squarefree a.tuple)
    (hcard : ∀ a ∈ w, a.tuple.primeFactors.card = J)
    (hchain : w.IsChain (fun a b => a.tuple ≠ b.tuple))
    (hsupport : ∀ p j, TuplePrimeAt w p j → ¬p ∣ h ∧ ∀ a ∈ w, ¬p ∣ a.padding)
    (hsurvive : ∀ y, WordVertex h x w y → ¬ProhibitedSite h s supply y) :
    TuplePrimeIntervals w ∧
      ∀ a b, a < b → b ≤ w.length → wordDisplacement h (wordSlice w a b) ≠ 0 := by
  have havoid := hw.avoids_prohibitedIntervals hsurvive hlen heligible hchain
  have hinterval := block_occurrence_intervals (TuplePrimeAt w) (wordStepDisplacement h w)
    id x w.length hw.tuplePrime_departure_sum (fun _ _ _ hp => tuplePrime_dvd_step hp)
    (word_prime_support hsupport) havoid
  refine ⟨?_, ?_⟩
  · intro p i j k hij hjk hk hpi hpk
    exact hinterval p i j k (Nat.zero_le _) hij hjk hk hpi hpk
  · intro a b hab hbw
    rw [wordSlice_displacement h w hab.le]
    exact block_nonzero_subintervals (TuplePrimeAt w) (wordStepDisplacement h w) id w.length
      hinterval (fun _ _ _ hp => tuplePrime_dvd_step hp) (word_prime_support hsupport)
      (word_step_nonzero hh hq hsq) (adjacent_tuple_prime_change w J hsq hcard hchain)
      havoid a b hab hbw

end TwoPointCorrelations
end MWalksWordBlockGeometry

section MWalksReversedSegments
namespace TwoPointCorrelations

lemma tuplePrimeAt_reverseWord (w : List SignedStep) (p i : ℕ) (hi : i < w.length) :
    TuplePrimeAt (reverseWord w) p i ↔ TuplePrimeAt w p (w.length - 1 - i) := by
  rw [tuplePrimeAt_iff_getElem _ _ _ (by simpa using hi),
    tuplePrimeAt_iff_getElem _ _ _ (by omega)]
  simp [reverseWord, SignedStep.flip]

lemma TuplePrimeIntervals.slice {w : List SignedStep} (hw : TuplePrimeIntervals w)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ w.length) : TuplePrimeIntervals (wordSlice w a b) := by
  have hlen := wordSlice_length w hab hb
  intro p i j k hij hjk hk hpi hpk
  have hi : i < b - a := by omega
  have hj : j < b - a := by omega
  have hk' : k < b - a := by omega
  apply (tuplePrimeAt_slice w a b p j hj).mpr
  exact hw p (a + i) (a + j) (a + k) (by omega) (by omega) (by omega)
    ((tuplePrimeAt_slice w a b p i hi).mp hpi)
    ((tuplePrimeAt_slice w a b p k hk').mp hpk)

lemma TuplePrimeIntervals.reverse {w : List SignedStep} (hw : TuplePrimeIntervals w) :
    TuplePrimeIntervals (reverseWord w) := by
  intro p i j k hij hjk hk hpi hpk
  have hk' : k < w.length := by simpa using hk
  rw [tuplePrimeAt_reverseWord w p j (by omega)]
  exact hw p (w.length - 1 - k) (w.length - 1 - j) (w.length - 1 - i)
    (by omega) (by omega) (by omega)
    ((tuplePrimeAt_reverseWord w p k hk').mp hpk)
    ((tuplePrimeAt_reverseWord w p i (by omega)).mp hpi)

lemma reverseWord_drop (w : List SignedStep) (i : ℕ) :
    (reverseWord w).drop i = reverseWord (w.take (w.length - i)) := by
  simp [reverseWord, List.drop_reverse]

lemma reverseWord_slice_drop (w : List SignedStep) {a b c : ℕ}
    (hac : a ≤ c) (hcb : c ≤ b) (hb : b ≤ w.length) :
    (reverseWord (wordSlice w a b)).drop (b - c) = reverseWord (wordSlice w a c) := by
  rw [reverseWord_drop, wordSlice_length w (by omega) hb]
  rw [show b - a - (b - c) = c - a by omega]
  congr 1
  simp only [wordSlice, List.take_take, Nat.min_eq_left (by omega : c - a ≤ b - a)]

lemma reverseWord_chain {w : List SignedStep}
    (hw : w.IsChain (fun a b => a.tuple ≠ b.tuple)) :
    (reverseWord w).IsChain (fun a b => a.tuple ≠ b.tuple) := by
  rw [List.isChain_iff_getElem] at hw ⊢
  intro i hi
  have hi' : i + 1 < w.length := by simpa using hi
  have h := hw (w.length - 2 - i) (by omega)
  have heq : w.length - 2 - i + 1 = w.length - 1 - i := by omega
  simp only [reverseWord, List.getElem_map, List.getElem_reverse,
    SignedStep.flip] at *
  simpa only [heq, show w.length - 1 - (i + 1) = w.length - 2 - i by omega] using h.symm

lemma reversed_interval_forwardProhibited (h s : ℕ) (supply : ℕ → ℕ → Prop)
    (w : List SignedStep) (hlen : w.length ≤ s)
    (hsupply : ∀ t ∈ w, supply t.tuple t.padding)
    (hchain : w.IsChain (fun a b => a.tuple ≠ b.tuple))
    (hinterval : TuplePrimeIntervals w) {a b c p : ℕ}
    (hac : a + 1 < c) (hcb : c < b) (hb : b ≤ w.length)
    (hp : TuplePrimeAt w p (b - 1)) (hnot : ¬TuplePrimeAt w p a)
    (hdiv : (p : ℤ) ∣ intervalDisplacement (wordStepDisplacement h w) a c) :
    ForwardProhibited h s supply (reverseWord (wordSlice w a b)) := by
  have hab : a ≤ b := by omega
  have hlength := wordSlice_length w hab hb
  refine ⟨by simp only [reverseWord_length, hlength]; omega,
    by simp only [reverseWord_length, hlength]; omega, ?_,
    reverseWord_chain ((hchain.drop a).take (b - a)),
    (hinterval.slice hab hb).reverse, p, ?_, ?_, b - c, by omega, ?_, ?_⟩
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    have hum : u ∈ wordSlice w a b := by simpa using hu
    exact hsupply u ((wordSlice_infix w a b).subset hum)
  · rw [tuplePrimeAt_reverseWord _ _ _ (by omega)]
    apply (tuplePrimeAt_slice w a b p _ (by omega)).mpr
    simpa only [show a + ((wordSlice w a b).length - 1 - 0) = b - 1 by omega] using hp
  · intro hp'
    rw [tuplePrimeAt_reverseWord _ _ _ (by simp only [reverseWord_length] at *; omega)] at hp'
    have hp'' := (tuplePrimeAt_slice w a b p _ (by omega)).mp hp'
    exact hnot (by simpa only [reverseWord_length,
      show a + ((wordSlice w a b).length - 1 - ((wordSlice w a b).length - 1)) = a by omega] using hp'')
  · simp only [reverseWord_length, hlength]
    omega
  · rw [reverseWord_slice_drop w (by omega) (by omega) hb,
      wordDisplacement_reverseWord, wordSlice_displacement h w (by omega)]
    exact hdiv.neg_right

end TwoPointCorrelations
end MWalksReversedSegments

section MBoundsActiveLabels
namespace TwoPointCorrelations

open Finset

noncomputable def wordPrimeContribution (h : ℕ) (w : List SignedStep) (p a b : ℕ) : ℤ := by
  classical
  exact ∑ i ∈ Ico a b, if TuplePrimeAt w p i then wordStepDisplacement h w i else 0

def ActivePrime (h : ℕ) (w : List SignedStep) (p : ℕ) : Prop :=
  ∃ c a b, a ≤ b ∧ b ≤ w.length ∧ (∃ i, TuplePrimeAt w c i) ∧
    (c : ℤ) ∣ intervalDisplacement (wordStepDisplacement h w) a b ∧
    ¬(c : ℤ) ∣ wordPrimeContribution h w p a b

lemma wordPrimeContribution_eq_interval (h : ℕ) (w : List SignedStep) (p a b : ℕ)
    (hp : ∀ i ∈ Ico a b, TuplePrimeAt w p i) :
    wordPrimeContribution h w p a b = intervalDisplacement (wordStepDisplacement h w) a b := by
  classical
  unfold wordPrimeContribution intervalDisplacement
  apply sum_congr rfl
  intro i hi
  simp only [hp i hi, ite_true]

lemma wordPrimeContribution_eq_singleton (h : ℕ) (w : List SignedStep) (p a b j : ℕ)
    (hj : j ∈ Ico a b) (hp : TuplePrimeAt w p j)
    (hunique : ∀ i ∈ Ico a b, TuplePrimeAt w p i → i = j) :
    wordPrimeContribution h w p a b = wordStepDisplacement h w j := by
  classical
  unfold wordPrimeContribution
  rw [sum_eq_single j]
  · simp only [hp, ite_true]
  · intro i hi hne
    have hnot : ¬TuplePrimeAt w p i := fun hpi => hne (hunique i hi hpi)
    simp only [hnot, ite_false]
  · exact fun h => False.elim (h hj)

lemma ForwardProhibited.last_new_active {h s : ℕ} {supply : ℕ → ℕ → Prop}
    {w : List SignedStep} (hw : ForwardProhibited h s supply w) {z : ℕ}
    (hz : TuplePrimeAt w z (w.length - 1))
    (hearlier : ∀ i, i < w.length - 1 → ¬TuplePrimeAt w z i)
    (hoff : ∀ p i, (∃ j, TuplePrimeAt w p j) → i < w.length →
      ¬TuplePrimeAt w p i → ¬(p : ℤ) ∣ wordStepDisplacement h w i) :
    ActivePrime h w z := by
  rcases hw with ⟨hlen, _, _, _, _, c, hc, hclast, a, ha, halast, hdiv⟩
  refine ⟨c, a, w.length, by omega, le_rfl, ⟨0, hc⟩, ?_, ?_⟩
  · simpa only [wordSlice, Nat.sub_self, List.take_length, List.length_drop] using
      (show (c : ℤ) ∣ intervalDisplacement (wordStepDisplacement h w) a w.length from by
        rw [← wordSlice_displacement h w (by omega)]
        simpa only [wordSlice, ← List.length_drop, List.take_length] using hdiv)
  · rw [wordPrimeContribution_eq_singleton h w z a w.length (w.length - 1)
      (by simp only [mem_Ico]; omega) hz]
    · exact hoff c (w.length - 1) ⟨0, hc⟩ (by omega) hclast
    · intro i hi hzi
      have hi' := (mem_Ico.mp hi).2
      by_contra hne
      exact hearlier i (by omega) hzi

lemma prime_dvd_wordPrimeContribution (h : ℕ) (w : List SignedStep) (p a b : ℕ) :
    (p : ℤ) ∣ wordPrimeContribution h w p a b := by
  classical
  unfold wordPrimeContribution
  apply Finset.dvd_sum
  intro i _
  by_cases hpi : TuplePrimeAt w p i
  · simpa only [hpi, ite_true] using (tuplePrime_dvd_step (h := h) hpi)
  · simp only [hpi, ite_false, dvd_zero]

lemma ActivePrime.distinct_controller {h p : ℕ} {w : List SignedStep}
    (hp : ActivePrime h w p) :
    ∃ c a b, c ≠ p ∧ a ≤ b ∧ b ≤ w.length ∧ (∃ i, TuplePrimeAt w c i) ∧
      (c : ℤ) ∣ intervalDisplacement (wordStepDisplacement h w) a b ∧
      ¬(c : ℤ) ∣ wordPrimeContribution h w p a b := by
  obtain ⟨c, a, b, hab, hb, hc, hd, hn⟩ := hp
  refine ⟨c, a, b, ?_, hab, hb, hc, hd, hn⟩
  intro heq
  subst c
  exact hn (prime_dvd_wordPrimeContribution h w p a b)

lemma TuplePrimeIntervals.prefix_occurrences {w : List SignedStep}
    (hw : TuplePrimeIntervals w) (p n : ℕ) (hn : n ≤ w.length)
    (hp : ∃ j, j < n ∧ TuplePrimeAt w p j) :
    ∃ a b, a < b ∧ b ≤ n ∧ ∀ i, i < n →
      (TuplePrimeAt w p i ↔ a ≤ i ∧ i < b) := by
  classical
  let S := (range n).filter (TuplePrimeAt w p)
  have hS : S.Nonempty := by
    obtain ⟨j, hj, hpj⟩ := hp
    exact ⟨j, mem_filter.mpr ⟨mem_range.mpr hj, hpj⟩⟩
  let a := S.min' hS
  let b := S.max' hS + 1
  have haS : a ∈ S := min'_mem S hS
  have hbS : b - 1 ∈ S := by
    simpa only [b, Nat.add_sub_cancel] using max'_mem S hS
  have han := (mem_range.mp (mem_filter.mp haS).1)
  have hbn := (mem_range.mp (mem_filter.mp hbS).1)
  have hab : a < b := by
    have h := min'_le S (S.max' hS) (max'_mem S hS)
    dsimp [a, b]
    omega
  refine ⟨a, b, hab, by dsimp [b] at *; omega, ?_⟩
  intro i hi
  constructor
  · intro hpi
    have hiS : i ∈ S := mem_filter.mpr ⟨mem_range.mpr hi, hpi⟩
    exact ⟨min'_le S i hiS, Nat.lt_succ_of_le (le_max' S i hiS)⟩
  · rintro ⟨hai, hib⟩
    exact hw p a i (b - 1) hai (by omega) (by omega)
      (mem_filter.mp haS).2 (mem_filter.mp hbS).2

lemma wordPrimeContribution_restrict (h : ℕ) (w : List SignedStep) (p n a b : ℕ)
    (hbn : b ≤ n)
    (hp : ∀ i, i < n → (TuplePrimeAt w p i ↔ a ≤ i ∧ i < b)) :
    wordPrimeContribution h w p 0 n = intervalDisplacement (wordStepDisplacement h w) a b := by
  classical
  unfold wordPrimeContribution intervalDisplacement
  calc
    _ = ∑ i ∈ Ico a b, if TuplePrimeAt w p i then wordStepDisplacement h w i else 0 := by
      symm
      apply Finset.sum_subset (Ico_subset_Ico (Nat.zero_le a) hbn)
      intro i hi hin
      have hnot : ¬TuplePrimeAt w p i := by
        intro hpi
        exact hin (mem_Ico.mpr ((hp i (mem_Ico.mp hi).2).mp hpi))
      simp only [hnot, ite_false]
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      simp only [(hp i (lt_of_lt_of_le (mem_Ico.mp hi).2 hbn)).mpr
        ⟨(mem_Ico.mp hi).1, (mem_Ico.mp hi).2⟩, ite_true]

lemma MinimalWord.no_reversed_divisible_interval {h s : ℕ} {supply : ℕ → ℕ → Prop}
    {w : List SignedStep} (hw : MinimalWord (ForwardProhibited h s supply) w)
    {a c p : ℕ} (ha : 0 < a) (hac : a + 1 < c) (hc : c < w.length)
    (hp : TuplePrimeAt w p (w.length - 1)) (hnot : ¬TuplePrimeAt w p a) :
    ¬(p : ℤ) ∣ intervalDisplacement (wordStepDisplacement h w) a c := by
  intro hdiv
  have hpro := reversed_interval_forwardProhibited h s supply w hw.1.2.1 hw.1.2.2.1
    hw.1.2.2.2.1 hw.1.2.2.2.2.1 hac hc le_rfl hp hnot hdiv
  apply hw.2 (reverseWord (wordSlice w a w.length))
    (Or.inr (reverseWord_infix (wordSlice_infix w a w.length))) ?_ hpro
  rw [reverseWord_length, wordSlice_length w (by omega) le_rfl]
  omega

theorem MinimalWord.active_dichotomy {h s : ℕ} {supply : ℕ → ℕ → Prop}
    {w : List SignedStep} (hw : MinimalWord (ForwardProhibited h s supply) w)
    (hnew : ∀ i, i + 1 < w.length →
      ∃ p, TuplePrimeAt w p (i + 1) ∧ ¬TuplePrimeAt w p i)
    (hoff : ∀ p i, (∃ j, TuplePrimeAt w p j) → i < w.length →
      ¬TuplePrimeAt w p i → ¬(p : ℤ) ∣ wordStepDisplacement h w i)
    (y : ℕ) (hy : ∃ j, TuplePrimeAt w y j) :
    ActivePrime h w y ∨ ∃ z i, ActivePrime h w z ∧ TuplePrimeAt w z i ∧
      ¬(z : ℤ) ∣ wordPrimeContribution h w y 0 i := by
  classical
  have hlen : 3 ≤ w.length := hw.1.1
  have hinter : TuplePrimeIntervals w := hw.1.2.2.2.2.1
  obtain ⟨z, hzlast', hzprev⟩ := hnew (w.length - 2) (by omega)
  have heqlast : w.length - 2 + 1 = w.length - 1 := by omega
  have hzlast : TuplePrimeAt w z (w.length - 1) := heqlast ▸ hzlast'
  have hzearly : ∀ i, i < w.length - 1 → ¬TuplePrimeAt w z i := by
    intro i hi hzi
    exact hzprev (hinter z i (w.length - 2) (w.length - 1)
      (by omega) (by omega) (by omega) hzi hzlast)
  have hzactive := hw.1.last_new_active hzlast hzearly hoff
  by_cases hypre : ∃ j, j < w.length - 1 ∧ TuplePrimeAt w y j
  · obtain ⟨a, b, hab, hbn, hyinterval⟩ :=
      hinter.prefix_occurrences y (w.length - 1) (by omega) hypre
    have hyeq := wordPrimeContribution_restrict h w y (w.length - 1) a b hbn hyinterval
    by_cases hzd : (z : ℤ) ∣ wordPrimeContribution h w y 0 (w.length - 1)
    · have hdiv : (z : ℤ) ∣ intervalDisplacement (wordStepDisplacement h w) a b := by
        rwa [hyeq] at hzd
      have hab2 : a + 1 < b := by
        by_contra hn
        have hb : b = a + 1 := by omega
        have hd := hoff z a ⟨w.length - 1, hzlast⟩ (by omega) (hzearly a (by omega))
        exact hd (by simpa only [hb, intervalDisplacement_singleton] using hdiv)
      have ha : a = 0 := by
        by_contra hn
        exact hw.no_reversed_divisible_interval (by omega) hab2 (by omega)
          hzlast (hzearly a (by omega)) hdiv
      obtain ⟨z', hz'one, hz'zero⟩ := hnew 0 (by omega)
      obtain ⟨a', b', hab', hb'b, hz'interval⟩ :=
        hinter.prefix_occurrences z' b (by omega) ⟨1, by omega, hz'one⟩
      have ha' : a' = 1 := by
        have hle := ((hz'interval 1 (by omega)).mp hz'one).1
        have hne : a' ≠ 0 := by
          intro heq
          have hp := (hz'interval a' (by omega)).mpr ⟨le_rfl, hab'⟩
          exact hz'zero (by simpa only [heq] using hp)
        omega
      have hzeq := wordPrimeContribution_restrict h w z' b a' b' hb'b hz'interval
      have hnonzero : ¬(z : ℤ) ∣ wordPrimeContribution h w z' 0 b := by
        intro hzero
        have hdiv' : (z : ℤ) ∣ intervalDisplacement (wordStepDisplacement h w) 1 b' := by
          simpa only [hzeq, ha'] using hzero
        have hb' : 2 < b' := by
          by_contra hn
          have hb'eq : b' = 1 + 1 := by omega
          exact (hoff z 1 ⟨w.length - 1, hzlast⟩ (by omega) (hzearly 1 (by omega)))
            (by simpa only [hb'eq, intervalDisplacement_singleton] using hdiv')
        exact hw.no_reversed_divisible_interval (by omega) hb' (by omega)
          hzlast (hzearly 1 (by omega)) hdiv'
      have hz'active : ActivePrime h w z' := by
        refine ⟨z, 0, b, by omega, by omega, ⟨w.length - 1, hzlast⟩, ?_, hnonzero⟩
        simpa only [ha] using hdiv
      right
      refine ⟨z', 1, hz'active, hz'one, ?_⟩
      have hyzero : TuplePrimeAt w y 0 := (hyinterval 0 (by omega)).mpr ⟨by omega, by omega⟩
      rw [wordPrimeContribution_eq_singleton h w y 0 1 0 (by simp) hyzero]
      · exact hoff z' 0 ⟨1, hz'one⟩ (by omega) hz'zero
      · intro i hi _
        have := mem_Ico.mp hi
        omega
    · exact Or.inr ⟨z, w.length - 1, hzactive, hzlast, hzd⟩
  · left
    have hyearly : ∀ i, i < w.length - 1 → ¬TuplePrimeAt w y i := by
      intro i hi hpi
      exact hypre ⟨i, hi, hpi⟩
    obtain ⟨j, hyj⟩ := hy
    have hj := hyj.index_lt
    have hjeq : j = w.length - 1 := by
      by_contra hn
      exact hyearly j (by omega) hyj
    exact hw.1.last_new_active (hjeq ▸ hyj) hyearly hoff

lemma adjacent_tuple_new_prime (w : List SignedStep) (J : ℕ)
    (hsq : ∀ a ∈ w, Squarefree a.tuple)
    (hcard : ∀ a ∈ w, a.tuple.primeFactors.card = J)
    (hchain : w.IsChain (fun a b => a.tuple ≠ b.tuple)) :
    ∀ i, i + 1 < w.length → ∃ p, TuplePrimeAt w p (i + 1) ∧ ¬TuplePrimeAt w p i := by
  intro i hi
  have hi0 : i < w.length := by omega
  have ha := List.getElem_mem hi0
  have hb := List.getElem_mem hi
  have hneq : w[i].tuple ≠ w[i + 1].tuple := (List.isChain_iff_getElem.mp hchain) i hi
  have hsets : w[i + 1].tuple.primeFactors ≠ w[i].tuple.primeFactors := by
    intro heq
    apply hneq
    calc
      _ = ∏ p ∈ w[i].tuple.primeFactors, p := (Nat.prod_primeFactors_of_squarefree (hsq _ ha)).symm
      _ = ∏ p ∈ w[i + 1].tuple.primeFactors, p := by rw [heq]
      _ = _ := Nat.prod_primeFactors_of_squarefree (hsq _ hb)
  have hnot : ¬w[i + 1].tuple.primeFactors ⊆ w[i].tuple.primeFactors := by
    intro hsub
    apply hsets
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard _ ha, hcard _ hb])
  obtain ⟨p, hpb, hpa⟩ := Finset.not_subset.mp hnot
  have hp := Nat.mem_primeFactors.mp hpb
  refine ⟨p, (tuplePrimeAt_iff_getElem w p (i + 1) hi).mpr ⟨hp.1, hp.2.1⟩, ?_⟩
  intro hpi
  have hpai := (tuplePrimeAt_iff_getElem w p i hi0).mp hpi
  exact hpa (Nat.mem_primeFactors.mpr ⟨hpai.1, hpai.2, (hsq _ ha).ne_zero⟩)

theorem MinimalWord.active_dichotomy_of_squarefree {h s J : ℕ}
    {supply : ℕ → ℕ → Prop} {w : List SignedStep}
    (hw : MinimalWord (ForwardProhibited h s supply) w)
    (hsq : ∀ a ∈ w, Squarefree a.tuple)
    (hcard : ∀ a ∈ w, a.tuple.primeFactors.card = J)
    (hsupport : ∀ p j, TuplePrimeAt w p j → ¬p ∣ h ∧ ∀ a ∈ w, ¬p ∣ a.padding)
    (y : ℕ) (hy : ∃ j, TuplePrimeAt w y j) :
    ActivePrime h w y ∨ ∃ z i, ActivePrime h w z ∧ TuplePrimeAt w z i ∧
      ¬(z : ℤ) ∣ wordPrimeContribution h w y 0 i := by
  apply hw.active_dichotomy (adjacent_tuple_new_prime w J hsq hcard hw.1.2.2.2.1) ?_ y hy
  intro p i hseen hi hnot
  apply word_prime_support hsupport p i ?_ hi hnot
  obtain ⟨j, hj⟩ := hseen
  exact ⟨j, hj.index_lt, hj⟩

end TwoPointCorrelations
end MBoundsActiveLabels

end DyadicChowlaOai007
