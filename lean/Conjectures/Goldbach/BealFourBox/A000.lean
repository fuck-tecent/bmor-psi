import Mathlib
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.MatrixApproxDefs

/-
Adapted from OpenAI/math, revision d8a83e95f2784780115951f4e26343f0de305676.
Copyright OpenAI. Licensed under the Apache License, Version 2.0.
Changes for 4.36 include bundled imports and explicit proofs or instances.
-/

/- OAI/SetTheory/CountableIncompleteness.lean -/
noncomputable section

/-!
# Countable incompleteness of ultrafilters
-/


namespace OAI.SetTheory

open Filter Set

/-- An ultrafilter fails to be closed under countable intersections precisely when
some natural-valued function tends to infinity along it. -/
theorem not_countableInterFilter_iff_exists_tendsto_atTop {ι : Type*} (u : Ultrafilter ι) :
    ¬ CountableInterFilter u.toFilter ↔ ∃ f : ι → ℕ, Tendsto f u atTop := by
  classical
  constructor
  · intro hu
    by_contra hn
    apply hu
    constructor
    intro S hS hmem
    by_contra h
    let := hS.toEncodable
    -- Off the intersection, record the index of any set missing the point.
    have hmiss (x : ι) (hx : x ∉ ⋂₀ S) : ∃ s : S, x ∉ s.val := by
      by_contra! hall
      exact hx (mem_sInter.mpr fun s hs => hall ⟨s, hs⟩)
    let f (x : ι) := if hx : x ∉ ⋂₀ S then Encodable.encode (hmiss x hx).choose else 0
    apply hn
    refine ⟨f, tendsto_atTop.mpr fun n => ?_⟩
    have hfin : {s : S | Encodable.encode s < n}.Finite :=
      (finite_lt_nat n).preimage Encodable.encode_injective.injOn
    have he : ∀ᶠ x in u, ∀ s : S, Encodable.encode s < n → x ∈ s.val :=
      (eventually_all_finite hfin).mpr fun s _ => hmem s.val s.property
    have hout : ∀ᶠ x in u, x ∉ ⋂₀ S := Ultrafilter.eventually_not.mpr h
    filter_upwards [he, hout] with x he hx
    simp only [f, dite_eq_left hx]
    exact le_of_not_gt fun hlt => (hmiss x hx).choose_spec (he _ hlt)
  · rintro ⟨f, hf⟩ h
    let := h
    have he : ∀ᶠ x in u, ∀ n : ℕ, n ≤ f x :=
      eventually_countable_forall.mpr (tendsto_atTop.mp hf)
    obtain ⟨x, hx⟩ := he.exists
    exact Nat.not_succ_le_self _ (hx (f x + 1))

end OAI.SetTheory

end

/- OAI/Combinatorics/WeakComposition.lean -/
noncomputable section

open Finset Real
open scoped BigOperators

namespace OAI.Combinatorics

/-- Weak compositions of `d` into `n` parts. -/
abbrev WeakComposition (n d : ℕ) := {f : Fin n → ℕ // ∑ i, f i = d}

namespace WeakComposition

variable {n d : ℕ}

lemma le (k : WeakComposition n d) (i : Fin n) : k.val i ≤ d :=
  (single_le_sum (f := k.val) (by intros; omega) (mem_univ i)).trans_eq k.property

/-- Enumerate tuples with Mathlib's antidiagonal, keeping the sum equation available
as the subtype property. -/
instance : Fintype (WeakComposition n d) :=
  Fintype.subtype (Finset.Nat.antidiagonalTuple n d) fun _ => Finset.Nat.mem_antidiagonalTuple

private lemma sum_single (j : Fin n) (v : ℕ) :
    ∑ i, (Pi.single j v : Fin n → ℕ) i = v := by
  simp [Pi.single_apply]

instance [NeZero n] : Nonempty (WeakComposition n d) :=
  ⟨⟨Pi.single 0 d, sum_single ..⟩⟩

def more (j : Fin n) (k : WeakComposition n d) : WeakComposition n (d+1) :=
  ⟨k.1 + Pi.single j 1, by simp only [Pi.add_apply, sum_add_distrib, k.2, sum_single]⟩

lemma more_injective (j : Fin n) : Function.Injective (more (d := d) j) := by
  intro k l h
  apply Subtype.ext
  exact add_right_cancel (congrArg Subtype.val h :
    k.1 + Pi.single j 1 = l.1 + Pi.single j 1)

lemma more_range (j : Fin n) (k : WeakComposition n (d+1)) (h : k.val j ≠ 0) :
    k ∈ Set.range (more j) := by
  have hle : Pi.single j 1 ≤ k.1 := by
    intro i
    by_cases hi : i = j
    · subst i
      rw [Pi.single_eq_same]
      exact Nat.pos_of_ne_zero h
    simp [hi]
  obtain ⟨f, hf⟩ := exists_add_of_le hle
  rw [add_comm _ f] at hf
  have hd := k.property
  simp only [hf, Pi.add_apply, sum_add_distrib, sum_single] at hd
  exact ⟨⟨f, add_right_cancel hd⟩, Subtype.ext hf.symm⟩

lemma sum_val (k : WeakComposition n d) : ∑ j, (k.val j : ℝ) = d := by
  exact_mod_cast k.property

lemma sum_val_add_one (k : WeakComposition n d) : ∑ j, ((k.val j : ℝ) + 1) = d + n := by
  simp [sum_add_distrib, sum_val]

lemma sum_more (F : WeakComposition n (d+1) → ℝ) :
    ∑ k : WeakComposition n d, ∑ j, ((k.val j : ℝ) + 1) * F (more j k)
    = ((d : ℝ) + 1) * ∑ k, F k := by
  have h (j : Fin n) :
      ∑ k : WeakComposition n d, ((k.val j : ℝ) + 1) * F (more j k)
      = ∑ k : WeakComposition n (d+1), (k.val j : ℝ) * F k := by
    apply Fintype.sum_of_injective (more j) (more_injective j)
    · intro k hk
      have hk' : k.val j = 0 := not_ne_iff.mp fun h => hk (more_range _ _ h)
      simp [hk']
    · intro k
      simp [more]
  rw [sum_comm]
  simp_rw [h]
  rw [sum_comm]
  simp_rw [← sum_mul, sum_val]
  rw [mul_sum, Nat.cast_add, Nat.cast_one]

/-- Pólya urn step: if we increment part `j` with probability proportional to
`kⱼ + 1` then uniformity is preserved as degree increases by one. -/
lemma expect_more [NeZero n] (F : WeakComposition n (d+1) → ℝ) :
    𝔼 k : WeakComposition n d, ∑ j, ((k.val j : ℝ) + 1) * F (more j k)
    = ((d : ℝ) + n) * 𝔼 k, F k := by
  have hc := sum_more (n := n) (d := d) (fun _ => 1)
  simp [sum_val_add_one] at hc
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, sum_more, ← mul_div_assoc]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination - (∑ k, F k) * hc

lemma expect_step (d : ℕ) (i : Fin n) (F G : ℕ → ℝ)
    (h : ∀ k : ℕ, (k+1 : ℝ) * (F (k+1) - F k) = G k) :
    𝔼 k : WeakComposition n (d+1), F (k.val i) =
      (𝔼 k : WeakComposition n d, F (k.val i)) + (𝔼 k : WeakComposition n d, G (k.val i)) / (d + n) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
  have : NeZero n := ⟨i.pos.ne'⟩
  apply mul_left_cancel₀ (show (d : ℝ) + n ≠ 0 by positivity)
  rw [← expect_more, mul_add, mul_div_cancel₀ _ (by positivity),
    mul_expect, ← expect_add_distrib]
  apply expect_congr rfl
  intro k _
  rw [← sum_val_add_one k, sum_mul, ← sub_eq_iff_eq_add', ← sum_sub_distrib,
    sum_eq_single_of_mem i (mem_univ i)]
  · simp [more, ← mul_sub, h]
  · intro j _ hji
    simp [more, hji]

lemma expect_zero (i : Fin n) (F : ℕ → ℝ) :
    𝔼 k : WeakComposition n 0, F (k.val i) = F 0 := by
  have : NeZero n := ⟨i.pos.ne'⟩
  have z (k : WeakComposition n 0) : k.val i = 0 := by
    exact Nat.eq_zero_of_le_zero (k.le i)
  simp_rw [z]
  exact Fintype.expect_const _

/-- Each part of a uniform weak composition has mean `d / n`. -/
lemma expect_val (d : ℕ) (i : Fin n) :
    𝔼 k : WeakComposition n d, (k.val i : ℝ) = d / n := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
  have : NeZero n := ⟨i.pos.ne'⟩
  induction d with
  | zero => rw [expect_zero]; simp
  | succ d ih =>
    rw [expect_step d i _ (fun x => (x : ℝ) + 1)]
    · rw [expect_add_distrib, ih, Fintype.expect_const]
      push_cast
      field_simp
    · intro k; push_cast; ring

/-- The second moment of one part of a uniform weak composition. -/
lemma expect_sq (d : ℕ) (i : Fin n) :
    𝔼 k : WeakComposition n d, (k.val i : ℝ)^2 = d / n + 2*d*((d : ℝ)-1)/(n*(n+1)) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
  have : NeZero n := ⟨i.pos.ne'⟩
  induction d with
  | zero =>
    rw [expect_zero i (fun x => (x : ℝ)^2)]
    simp
  | succ d ih =>
    rw [expect_step d i (fun x => (x : ℝ)^2) (fun x => 2*(x : ℝ)^2 + 3*x + 1)]
    · rw [expect_add_distrib, expect_add_distrib, ← mul_expect, ← mul_expect,
        expect_val, Fintype.expect_const, ih]
      push_cast
      field_simp
      ring
    · intro k; push_cast; ring

/-- The second moment is at most `μ + 2 μ²`, where `μ = d / n`. -/
lemma expect_sq_le (d : ℕ) (i : Fin n) :
    𝔼 k : WeakComposition n d, (k.val i : ℝ)^2 ≤ d / n + 2 * ((d : ℝ) / n)^2 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
  rw [expect_sq]
  field_simp
  nlinarith [show (0 : ℝ) ≤ d * n by positivity]

lemma harmonic_sub_le (d : ℕ) (i : Fin n) :
    (harmonic (d+n) : ℝ) - harmonic n ≤ 𝔼 k : WeakComposition n d, (harmonic (k.val i) : ℝ) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
  have : NeZero n := ⟨i.pos.ne'⟩
  induction d with
  | zero =>
    rw [expect_zero i (fun x => harmonic x)]
    simp
  | succ d ih =>
    rw [expect_step d i (fun x => harmonic x) (fun _ => 1)]
    · rw [Fintype.expect_const, Nat.succ_add, harmonic_succ]
      push_cast
      rw [add_sub_right_comm, ← one_div]
      exact add_le_add ih (one_div_le_one_div_of_le (by positivity) (by linarith))
    · intro k
      rw [harmonic_succ]
      push_cast
      rw [add_sub_cancel_left, mul_inv_cancel₀ (by positivity)]

private def fee (x : ℕ) : ℝ := (x + 1) * harmonic x - x

private lemma expect_fee (d : ℕ) (i : Fin n) :
    𝔼 k : WeakComposition n d, fee (k.val i) =
      (d / n + 1) * ((harmonic (d+n) : ℝ) - harmonic n) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
  have : NeZero n := ⟨i.pos.ne'⟩
  induction d with
  | zero =>
    rw [expect_zero]
    simp [fee]
  | succ d ih =>
    rw [expect_step d i fee (fun x => fee x + (x+1 : ℝ))]
    · rw [expect_add_distrib, expect_add_distrib, expect_val, Fintype.expect_const,
        ih, Nat.succ_add, harmonic_succ]
      push_cast
      field_simp
      ring
    · intro k
      unfold fee
      rw [harmonic_succ]
      push_cast
      field_simp
      ring

lemma expect_mul_harmonic_le (d : ℕ) (i : Fin n) :
    𝔼 k : WeakComposition n d, (k.val i : ℝ) * harmonic (k.val i) ≤
      (d / n) * (log (d / n + 1) + 1) := by
  have h (x : ℕ) : (x : ℝ) * harmonic x = fee x - harmonic x + x := by
    unfold fee; ring
  simp_rw [h]
  rw [expect_add_distrib, expect_sub_distrib, expect_fee, expect_val]
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
  have hn' : d + n ≠ 0 := Nat.ne_of_gt (Nat.add_pos_right d i.pos)
  have hH : (harmonic (d+n) : ℝ) - harmonic n ≤ log ((d : ℝ) / n + 1) := by
    have A := strictAnti_eulerMascheroniSeq'.antitone (show n ≤ d+n by omega)
    rw [eulerMascheroniSeq', eulerMascheroniSeq', ite_eq_right hn', ite_eq_right i.pos.ne'] at A
    push_cast at A
    rw [div_add_one hn.ne', log_div (by positivity) hn.ne']
    linear_combination A
  linear_combination harmonic_sub_le d i + ((d : ℝ) / n) * hH

/-- Bound the expectation of `k log k` for one part of a uniform weak composition. -/
lemma expect_mul_log_le (d : ℕ) (i : Fin n) :
    𝔼 k : WeakComposition n d, (k.val i : ℝ) * log (k.val i) ≤
      (d / n) * (log (d / n + 1) + 1 - eulerMascheroniConstant) := by
  calc
    _ ≤ 𝔼 k : WeakComposition n d, ((k.val i : ℝ) * harmonic (k.val i) -
        (k.val i : ℝ) * eulerMascheroniConstant) := by
      apply expect_le_expect
      intro k _
      by_cases h : k.val i = 0
      · simp [h]
      · rw [← mul_sub]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have A := eulerMascheroniConstant_lt_eulerMascheroniSeq' (k.val i)
        rw [eulerMascheroniSeq', ite_eq_right h] at A
        linear_combination A.le
    _ ≤ _ := by
      rw [expect_sub_distrib, ← expect_mul _ _ eulerMascheroniConstant, expect_val,
        mul_sub]
      exact sub_le_sub_right (expect_mul_harmonic_le d i) _

end WeakComposition
end OAI.Combinatorics

end

/- OAI/NumberTheory/Transcendence/Shared/Smooth.lean -/
noncomputable section

/-!
# Further lemmas on smoothness

* Generic smoothness in characteristic zero.
* Smoothness of morphisms with transitive symmetry.
* Preservation of reducedness.
-/


namespace OAI.NumberTheory.Transcendence

open Function

variable {R S : Type*} [CommRing R] [CommRing S]

section Generic

-- Also used privately in Shared.FieldDerivation.
theorem formallySmooth_charZero (K L : Type*) [Field K] [Field L] [Algebra K L] [CharZero L] :
    Algebra.FormallySmooth K L := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K L
  have := hs.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

theorem formallySmooth_of_isField [Algebra R S] (hR : IsField R) (hS : IsField S) [CharZero S] :
    Algebra.FormallySmooth R S := by
  let := hR.toField
  let := hS.toField
  exact formallySmooth_charZero _ _

theorem isField_localization_of_mem_minimalPrimes [IsReduced R]
    {p : Ideal R} [p.IsPrime] (hp : p ∈ minimalPrimes R) :
    IsField (Localization.AtPrime p) := by
  have := Ring.KrullDimLE.of_isLocalization p hp (Localization.AtPrime p)
  exact Ring.KrullDimLE.isField_of_isReduced

theorem isSmoothAt_of_mem_minimalPrimes [Algebra R S] [IsReduced R] [IsReduced S]
    [Algebra ℚ S] {q : Ideal S} [q.IsPrime] (hq : q ∈ minimalPrimes S)
    (hp : q.under R ∈ minimalPrimes R) : Algebra.IsSmoothAt R q := by
  let p := q.under R
  let := Localization.AtPrime.algebraOfLiesOver p q
  have : CharZero (Localization.AtPrime q) := algebraRat.charZero _
  have := formallySmooth_of_isField (isField_localization_of_mem_minimalPrimes hp)
    (isField_localization_of_mem_minimalPrimes hq)
  have : Algebra.FormallySmooth R (Localization.AtPrime p) :=
    .of_isLocalization p.primeCompl
  exact Algebra.FormallySmooth.comp R (Localization.AtPrime p) _


theorem nonempty_smoothLocus [Algebra R S] [IsReduced R] [IsReduced S]
    [Algebra ℚ S] [Nontrivial R] (h : Injective (algebraMap R S)) :
    (Algebra.smoothLocus R S).Nonempty := by
  obtain ⟨p, hp⟩ := Ideal.nonempty_minimalPrimes (R := R) bot_ne_top
  obtain ⟨q, hq, rfl⟩ := Ideal.exists_minimalPrimes_comap_eq (I := ⊥) (algebraMap R S) p
    (by rwa [Ideal.comap_bot_of_injective _ h])
  have := hq.1.1
  exact ⟨⟨q, this⟩, isSmoothAt_of_mem_minimalPrimes hq hp⟩

end Generic

theorem isSmoothAt_of_equiv {R' S' : Type*} [CommRing R'] [CommRing S']
    [Algebra R S] [Algebra R' S']
    {p : Ideal S} [p.IsPrime] {p' : Ideal S'} [p'.IsPrime]
    (e : R ≃+* R') (f : S ≃+* S')
    (hf : ∀ x, f (algebraMap R S x) = algebraMap R' S' (e x))
    (h : p = p'.comap f) (hp : Algebra.IsSmoothAt R p) :
    Algebra.IsSmoothAt R' p' := by
  let g := Localization.localRingEquiv p p' f h
  have he : algebraMap R' (Localization.AtPrime p') =
      (g : _ →+* _).comp ((algebraMap R (Localization.AtPrime p)).comp e.symm) := by
    ext x
    change _ = g (algebraMap R (Localization.AtPrime p) (e.symm x))
    rw [IsScalarTower.algebraMap_apply R' S', IsScalarTower.algebraMap_apply R S]
    change _ = Localization.localRingHom p p' f h _
    erw [Localization.localRingHom_to_map]
    change _ = algebraMap S' (Localization.AtPrime p') (f _)
    rw [hf, e.apply_symm_apply]
  apply RingHom.formallySmooth_algebraMap.mp
  rw [he]
  exact .comp (.comp (.of_bijective e.symm.bijective) (RingHom.formallySmooth_algebraMap.mpr hp))
    (.of_bijective g.bijective)


/-- For morphisms in characteristic zero admitting symmetries transitive
on the closed points of the source, dominance implies smoothness. -/
theorem smooth_of_homogeneous [Algebra R S] [IsReduced R] [IsReduced S]
    [Algebra ℚ S] [IsJacobsonRing S] [Algebra.FinitePresentation R S]
    (hi : Injective (algebraMap R S))
    (h : ∀ p q : Ideal S, p.IsMaximal → q.IsMaximal →
      ∃ (e : R ≃+* R) (f : S ≃+* S), (∀ x, f (algebraMap R S x) = algebraMap R S (e x)) ∧
        p = q.comap f) :
    Algebra.Smooth R S := by
  refine ⟨Algebra.smoothLocus_eq_univ_iff.mp ?_, inferInstance⟩
  by_contra hn
  have ho : IsOpen (Algebra.smoothLocus R S) := Algebra.isOpen_smoothLocus
  obtain ⟨q, hq, hqm⟩ := nonempty_inter_closedPoints (Set.nonempty_compl.mpr hn)
    ho.isClosed_compl.isLocallyClosed
  have : Nontrivial S := (Ideal.Quotient.mk q.asIdeal).domain_nontrivial
  have : Nontrivial R := (algebraMap R S).domain_nontrivial
  obtain ⟨p, hp, hpm⟩ := nonempty_inter_closedPoints (nonempty_smoothLocus hi) ho.isLocallyClosed
  obtain ⟨e, f, hf, hpq⟩ := h _ _ (p.isClosed_singleton_iff_isMaximal.mp hpm)
    (q.isClosed_singleton_iff_isMaximal.mp hqm)
  exact hq (isSmoothAt_of_equiv e f hf hpq hp)

section Reduced

open Polynomial TensorProduct

theorem natDegree_eq_zero_of_isIntegral [IsReduced R] {p : R[X]} (h : IsIntegral R p) :
    p.natDegree = 0 := by
  obtain ⟨q, hq, he⟩ := h
  have he' : q.comp p = 0 := he
  by_contra hp
  have h := coeff_comp_degree_mul_degree (p := q) hp
  rw [he', coeff_zero, hq.leadingCoeff, one_mul] at h
  have := IsNilpotent.eq_zero (x := p.leadingCoeff) ⟨_, h.symm⟩
  simp at this
  exact hp (by simp [this])

variable (R S) [Algebra R S]

/-- A smooth algebra over a reduced base is reduced.

If x is nilpotent, x⊗X is integral, hence belongs to the base-changed
integral closure. For a reduced ring every integral polynomial is constant.
So x=0 by taking the coefficient of X. -/
theorem isReduced_of_smooth [Algebra.Smooth R S] [IsReduced R] : IsReduced S where
  eq_zero x := by
    rintro ⟨n, hx⟩
    have h : IsIntegral S (x ⊗ₜ[R] (X : R[X])) :=
      ⟨X ^ n, monic_X_pow _, by simp [Algebra.TensorProduct.tmul_pow, hx]⟩
    obtain ⟨y, hy⟩ := (toIntegralClosure_bijective_of_smooth (R := R)).2 ⟨_, h⟩
    let f := (TensorProduct.rid R S).toLinearMap.comp ((lcoeff R 1).lTensor S)
    have hall (z : S ⊗[R] integralClosure R R[X]) :
        f (toIntegralClosure R S R[X] z) = 0 := by
      induction z using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp [h₁, h₂]
      | tmul a p =>
        have hp : (p : R[X]).coeff 1 = 0 := coeff_eq_zero_of_natDegree_lt (by
          rw [natDegree_eq_zero_of_isIntegral p.prop]
          exact Nat.zero_lt_one)
        simp [toIntegralClosure, f, hp]
    specialize hall y
    rw [hy] at hall
    simpa [f] using hall

end Reduced

end OAI.NumberTheory.Transcendence

end

/- OAI/NumberTheory/Transcendence/Arith/Place/FixedEmbedding.lean -/
noncomputable section

/-!
Fixed embedding at a finite place, abbreviating `PPlace.embedding`.
-/


namespace OAI.NumberTheory.Transcendence.Arith

scoped instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

namespace FinPlace

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)

def embedding : K →+* PadicAlgCl v.resPrime.val :=
  PPlace.embedding ⟨v, rfl⟩

@[simp] lemma norm_embedding (x : K) : ‖v.embedding x‖ = v.abv x :=
  PPlace.norm_embedding (p := v.resPrime.val) ⟨v, rfl⟩ x

end FinPlace
end OAI.NumberTheory.Transcendence.Arith

end

/- OAI/NumberTheory/Transcendence/MatrixApprox/PiKronecker.lean -/
noncomputable section

/-! # Finite Kronecker products

Basic API for Kronecker products indexed by a finite type.
-/


namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix Function

variable {ι : Type*} [Fintype ι] {μ ν κ : ι → Type*} {R S : Type*}

/-- Kronecker product of vectors. -/
def piKVec [CommMonoid R] (v : ∀ i, μ i → R) (x : ∀ i, μ i) : R :=
  ∏ i, v i (x i)

section
variable [CommMonoid R]

theorem piKVec_apply (v : ∀ i, μ i → R) (x : ∀ i, μ i) :
    piKVec v x = ∏ i, v i (x i) := rfl

theorem piKVec_mul (v w : ∀ i, μ i → R) :
    piKVec (fun i => v i * w i) = piKVec v * piKVec w := by
  funext
  exact Finset.prod_mul_distrib

theorem piKronecker_row (A : ∀ i, Matrix (μ i) (ν i) R) (x) :
    (piKronecker A).row x = piKVec (fun i => (A i).row (x i)) := rfl

theorem piKronecker_col (A : ∀ i, Matrix (μ i) (ν i) R) (x) :
    (piKronecker A).col x = piKVec (fun i => (A i).col (x i)) := rfl

theorem piKronecker_transpose (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => (A i)ᵀ) = (piKronecker A)ᵀ := rfl

theorem piKronecker_vecMulVec (v : ∀ i, μ i → R) (w : ∀ i, ν i → R) :
    piKronecker (fun i => vecMulVec (v i) (w i)) = vecMulVec (piKVec v) (piKVec w) := by
  ext
  exact Finset.prod_mul_distrib

theorem piKVec_smul (c : ι → R) (v : ∀ i, μ i → R) :
    piKVec (fun i => c i • v i) = (∏ i, c i) • piKVec v := by
  funext
  exact Finset.prod_mul_distrib

theorem piKronecker_smul (c : ι → R) (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => c i • A i) = (∏ i, c i) • piKronecker A := by
  ext
  exact Finset.prod_mul_distrib

theorem piKVec_smul_const (c : R) (v : ∀ i, μ i → R) :
    piKVec (fun i => c • v i) = (c ^ Fintype.card ι) • piKVec v := by
  rw [piKVec_smul, Finset.prod_const, Finset.card_univ]

theorem piKronecker_smul_const (c : R) (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => c • A i) = (c ^ Fintype.card ι) • piKronecker A := by
  rw [piKronecker_smul, Finset.prod_const, Finset.card_univ]

theorem piKVec_star [StarMul R] (v : ∀ i, μ i → R) :
    piKVec (fun i => star (v i)) = star (piKVec v) := by
  funext
  exact (star_prod _ _).symm

theorem piKronecker_conjTranspose [StarMul R] (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => (A i)ᴴ) = (piKronecker A)ᴴ := by
  ext
  exact (star_prod _ _).symm

theorem piKVec_map [CommMonoid S] {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (v : ∀ i, μ i → R) (f : F) :
    piKVec (fun i => f ∘ v i) = f ∘ piKVec v := by
  funext
  exact (map_prod f _ _).symm

theorem piKronecker_map [CommMonoid S] {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (A : ∀ i, Matrix (μ i) (ν i) R) (f : F) :
    piKronecker (fun i => (A i).map f) = (piKronecker A).map f := by
  ext
  exact (map_prod f _ _).symm

theorem piKVec_comp (v : ∀ i, μ i → R) (f : ∀ i, ν i → μ i) :
    piKVec (fun i => v i ∘ f i) = (piKVec v) ∘ (fun x i => f i (x i)) := rfl

theorem piKronecker_submatrix {μ' ν' : ι → Type*} (A : ∀ i, Matrix (μ i) (ν i) R)
    (f : ∀ i, μ' i → μ i) (g : ∀ i, ν' i → ν i) :
    piKronecker (fun i => (A i).submatrix (f i) (g i)) =
      (piKronecker A).submatrix (fun x i => f i (x i)) (fun x i => g i (x i)) := rfl

theorem piKronecker_reindex {μ' ν' : ι → Type*} (A : ∀ i, Matrix (μ i) (ν i) R)
    (e : ∀ i, μ i ≃ μ' i) (e' : ∀ i, ν i ≃ ν' i) :
    piKronecker (fun i => reindex (e i) (e' i) (A i)) =
      reindex (Equiv.piCongrRight e) (Equiv.piCongrRight e') (piKronecker A) := rfl

theorem piKVec_equiv {ι' : Type*} [Fintype ι'] (v : ∀ i, μ i → R) (e : ι' ≃ ι) :
    piKVec (fun i => v (e i)) = (piKVec v) ∘ e.piCongrLeft μ := by
  funext x
  obtain ⟨x, rfl⟩ := (e.piCongrLeft μ).symm.surjective x
  rw [Function.comp_apply, Equiv.apply_symm_apply]
  exact e.prod_comp (fun i => v i (x i))

theorem piKronecker_equiv {ι' : Type*} [Fintype ι'] (A : ∀ i, Matrix (μ i) (ν i) R)
    (e : ι' ≃ ι) :
    piKronecker (fun i => A (e i)) =
      (piKronecker A).submatrix (e.piCongrLeft μ) (e.piCongrLeft ν) := by
  ext x y
  obtain ⟨x, rfl⟩ := (e.piCongrLeft μ).symm.surjective x
  obtain ⟨y, rfl⟩ := (e.piCongrLeft ν).symm.surjective y
  rw [submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact e.prod_comp (fun i => A i (x i) (y i))

theorem piKVec_unique [Unique ι] (v : ∀ i, μ i → R) :
    piKVec v = v default ∘ Equiv.piUnique μ := by
  funext
  exact Fintype.prod_unique _

theorem piKronecker_unique [Unique ι] (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker A = (A default).submatrix (Equiv.piUnique μ) (Equiv.piUnique ν) := by
  ext
  exact Fintype.prod_unique _

theorem piKVec_sum_type {ι' : Type*} [Fintype ι'] {μ : ι ⊕ ι' → Type*}
    (v : ∀ i, μ i → R) (x) :
    piKVec v x =
      piKVec (fun i => v (.inl i)) (fun i => x (.inl i)) *
      piKVec (fun i => v (.inr i)) (fun i => x (.inr i)) :=
  Fintype.prod_sum_type _

theorem piKronecker_sum_type {ι' : Type*} [Fintype ι'] {μ ν : ι ⊕ ι' → Type*}
    (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker A =
      (kronecker (piKronecker (fun i => A (.inl i)))
        (piKronecker (fun i => A (.inr i)))).submatrix
          (Equiv.sumPiEquivProdPi μ) (Equiv.sumPiEquivProdPi ν) := by
  ext
  exact Fintype.prod_sum_type _

theorem piKVec_subtype (p : ι → Prop) [DecidablePred p] (v : ∀ i, μ i → R) (x) :
    piKVec v x =
      piKVec (fun i : {i // p i} => v i) (fun i => x i) *
      piKVec (fun i : {i // ¬ p i} => v i) (fun i => x i) :=
  (Fintype.prod_subtype_mul_prod_subtype p _).symm

theorem piKronecker_subtype (p : ι → Prop) [DecidablePred p]
    (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker A =
      (kronecker (piKronecker (fun i : {i // p i} => A i))
        (piKronecker (fun i : {i // ¬ p i} => A i))).submatrix
          (Equiv.piEquivPiSubtypeProd p μ) (Equiv.piEquivPiSubtypeProd p ν) := by
  ext
  exact (Fintype.prod_subtype_mul_prod_subtype p _).symm

variable [DecidableEq ι]

theorem piKVec_split (v : ∀ i, μ i → R) (i) (x) :
    piKVec v x = v i (x i) * piKVec (fun j : {j // j ≠ i} => v j) (fun j => x j) :=
  Fintype.prod_eq_mul_prod_subtype_ne _ i

theorem piKronecker_split (A : ∀ i, Matrix (μ i) (ν i) R) (i) :
    piKronecker A =
      (kronecker (A i) (piKronecker (fun j : {j // j ≠ i} => A j))).submatrix
        (Equiv.piSplitAt i μ) (Equiv.piSplitAt i ν) := by
  ext
  exact Fintype.prod_eq_mul_prod_subtype_ne _ i

theorem piKVec_update (v : ∀ i, μ i → R) (i w) (x) :
    piKVec (update v i w) x = w (x i) * piKVec (fun j : {j // j ≠ i} => v j) (fun j => x j) := by
  rw [piKVec_split _ i, update_self,
    show (fun j : {j // j ≠ i} => update v i w j) = (fun j : {j // j ≠ i} => v j) from
      funext fun j => update_of_ne j.prop ..]

theorem piKronecker_update (A : ∀ i, Matrix (μ i) (ν i) R) (i B) :
    piKronecker (update A i B) =
      (kronecker B (piKronecker (fun j : {j // j ≠ i} => A j))).submatrix
        (Equiv.piSplitAt i μ) (Equiv.piSplitAt i ν) := by
  rw [piKronecker_split _ i, update_self,
    show (fun j : {j // j ≠ i} => update A i B j) = (fun j : {j // j ≠ i} => A j) from
      funext fun j => update_of_ne j.prop ..]

end

section
variable [CommMonoidWithZero R]

theorem piKVec_eq_zero (v : ∀ i, μ i → R) {i} (h : v i = 0) : piKVec v = 0 := by
  funext x
  exact Finset.prod_eq_zero (Finset.mem_univ i) (congrFun h (x i))

theorem piKronecker_eq_zero (A : ∀ i, Matrix (μ i) (ν i) R) {i} (h : A i = 0) :
    piKronecker A = 0 := by
  ext x y
  exact Finset.prod_eq_zero (Finset.mem_univ i) (congrArg (fun M => M (x i) (y i)) h)

theorem piKVec_single [∀ i, DecidableEq (μ i)] (x : ∀ i, μ i) (c : ι → R) :
    piKVec (μ := μ) (fun i => Pi.single (x i) (c i)) = Pi.single x (∏ i, c i) := by
  funext
  simp only [piKVec_apply, Pi.single_apply, Fintype.prod_ite_zero, ← funext_iff]

@[simp] theorem piKVec_one : piKVec (fun _ => 1 : ∀ i, μ i → R) = 1 := by
  funext
  exact Finset.prod_const_one

theorem piKronecker_diagonal [∀ i, DecidableEq (μ i)] (v : ∀ i, μ i → R) :
    piKronecker (fun i => diagonal (v i)) = diagonal (piKVec v) := by
  ext
  simp only [piKronecker_apply, diagonal_apply, Fintype.prod_ite_zero, ← funext_iff,
    piKVec_apply]

@[simp] theorem piKronecker_one [∀ i, DecidableEq (μ i)] :
    piKronecker (fun i => (1 : Matrix (μ i) (μ i) R)) = 1 := by
  ext
  simp only [piKronecker_apply, Matrix.one_apply, Fintype.prod_ite_zero, ← funext_iff,
    Finset.prod_const_one]

end

section
variable [CommSemiring R]

/-- Multilinear tensoring. -/
def piKVecMulti : MultilinearMap (RingHom.id R) (fun i => μ i → R) ((∀ i, μ i) → R) where
  toFun := piKVec
  map_update_add' _ _ _ _ := by
    funext
    simp only [Pi.add_apply, piKVec_update, add_mul]
  map_update_smul' _ _ _ _ := by
    funext
    simp only [Pi.smul_apply, piKVec_update, smul_mul_assoc, RingHom.id_apply]

theorem piKVecMulti_apply (v : ∀ i, μ i → R) : piKVecMulti v = piKVec v := rfl

/-- Kronecker product as a multilinear map of its factors. -/
def piKroneckerMulti : MultilinearMap (RingHom.id R) (fun i => Matrix (μ i) (ν i) R)
    (Matrix (∀ i, μ i) (∀ i, ν i) R) where
  toFun := piKronecker
  map_update_add' _ _ _ _ := by
    simp only [piKronecker_update]
    ext
    exact add_mul _ _ _
  map_update_smul' _ _ _ _ := by
    simp only [piKronecker_update]
    ext
    exact mul_assoc _ _ _

theorem piKroneckerMulti_apply (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKroneckerMulti A = piKronecker A := rfl

variable [DecidableEq ι]

theorem piKVec_dotProduct [∀ i, Fintype (μ i)] (v w : ∀ i, μ i → R) :
    piKVec v ⬝ᵥ piKVec w = ∏ i, v i ⬝ᵥ w i := by
  simp only [dotProduct, Fintype.prod_sum, Finset.prod_mul_distrib, piKVec_apply]

theorem piKronecker_mulVec [∀ i, Fintype (ν i)]
    (A : ∀ i, Matrix (μ i) (ν i) R) (v : ∀ i, ν i → R) :
    piKronecker A *ᵥ piKVec v = piKVec (fun i => A i *ᵥ v i) := by
  funext x
  exact piKVec_dotProduct (fun i => A i (x i)) v

theorem piKronecker_vecMul [∀ i, Fintype (μ i)]
    (v : ∀ i, μ i → R) (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKVec v ᵥ* piKronecker A = piKVec (fun i => v i ᵥ* A i) := by
  funext x
  exact piKVec_dotProduct v (fun i j => A i j (x i))

theorem piKronecker_mul [∀ i, Fintype (ν i)] (A : ∀ i, Matrix (μ i) (ν i) R)
    (B : ∀ i, Matrix (ν i) (κ i) R) :
    piKronecker (fun i => A i * B i) = piKronecker A * piKronecker B := by
  ext x y
  exact (piKVec_dotProduct (fun i => A i (x i)) (fun i j => B i j (y i))).symm

variable [∀ i, Fintype (μ i)] [∀ i, DecidableEq (μ i)]

/-- Pi Kronecker as monoid hom. -/
def piKroneckerHom : (∀ i, Matrix (μ i) (μ i) R) →*
    Matrix (∀ i, μ i) (∀ i, μ i) R where
  toFun := piKronecker
  map_one' := piKronecker_one
  map_mul' := piKronecker_mul

theorem piKroneckerHom_apply (A : ∀ i, Matrix (μ i) (μ i) R) :
    piKroneckerHom A = piKronecker A := rfl

theorem piKronecker_pow (A : ∀ i, Matrix (μ i) (μ i) R) (n : ℕ) :
    piKronecker (fun i => A i ^ n) = piKronecker A ^ n :=
  map_pow piKroneckerHom A n

theorem isUnit_piKronecker {A : ∀ i, Matrix (μ i) (μ i) R} (hA : ∀ i, IsUnit (A i)) :
    IsUnit (piKronecker A) :=
  (show IsUnit A from Pi.isUnit_iff.mpr hA).map piKroneckerHom

end

theorem piKronecker_inv [CommRing R] [DecidableEq ι] [∀ i, Fintype (μ i)]
    [∀ i, DecidableEq (μ i)] {A : ∀ i, Matrix (μ i) (μ i) R} (hA : ∀ i, IsUnit (A i)) :
    piKronecker (fun i => (A i)⁻¹) = (piKronecker A)⁻¹ := by
  symm
  apply inv_eq_right_inv
  rw [← piKronecker_mul, ← piKronecker_one]
  congr 1
  funext i
  exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hA i))

/-! ## Tensor coordinates -/
section Tensor

open Module PiTensorProduct

variable [CommSemiring R]

variable {M N : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, AddCommMonoid (N i)]
  [∀ i, Module R (M i)] [∀ i, Module R (N i)]

theorem piKVec_repr (b : ∀ i, Basis (μ i) R (M i)) (x : ∀ i, M i) :
    piKVec (fun i => ⇑((b i).repr (x i))) =
      (Basis.piTensorProduct b).repr (PiTensorProduct.tprod R x) := by
  funext
  exact (Basis.piTensorProduct_repr_tprod_apply b x _).symm

theorem piKronecker_toMatrix [DecidableEq ι] [∀ i, Fintype (μ i)] [∀ i, DecidableEq (μ i)]
    [∀ i, Finite (ν i)] (b : ∀ i, Basis (μ i) R (M i)) (c : ∀ i, Basis (ν i) R (N i))
    (f : ∀ i, M i →ₗ[R] N i) :
    piKronecker (fun i => LinearMap.toMatrix (b i) (c i) (f i)) =
      LinearMap.toMatrix (Basis.piTensorProduct b) (Basis.piTensorProduct c)
        (PiTensorProduct.map f) := by
  ext
  simp only [piKronecker_apply, LinearMap.toMatrix_apply, Basis.piTensorProduct_apply,
    PiTensorProduct.map_tprod, Basis.piTensorProduct_repr_tprod_apply]

variable [∀ i, Finite (μ i)]

/-- Finite tensor product in standard coordinates. -/
def piKVecEquiv :
    (PiTensorProduct R (fun i => μ i → R)) ≃ₗ[R] ((∀ i, μ i) → R) :=
  (Basis.piTensorProduct (fun i => Pi.basisFun R (μ i))).equivFun

theorem piKVecEquiv_tprod (v : ∀ i, μ i → R) :
    piKVecEquiv (PiTensorProduct.tprod R v) = piKVec v := by
  rw [piKVecEquiv, Basis.equivFun_apply]
  funext
  simp only [Basis.piTensorProduct_repr_tprod_apply, Pi.basisFun_repr, piKVec_apply]

theorem piKVecEquiv_symm_piKVec (v : ∀ i, μ i → R) :
    piKVecEquiv.symm (piKVec v) = PiTensorProduct.tprod R v := by
  rw [← piKVecEquiv_tprod, LinearEquiv.symm_apply_apply]

variable {E : Type*} [AddCommMonoid E] [Module R E]

/-- Linearization. -/
def piKVecLift : MultilinearMap (RingHom.id R) (fun i => μ i → R) E ≃ₗ[R] (((∀ i, μ i) → R) →ₗ[R] E) :=
  PiTensorProduct.lift.trans (piKVecEquiv.arrowCongr (LinearEquiv.refl _ _))

theorem piKVecLift_piKVec (f : MultilinearMap (RingHom.id R) (fun i => μ i → R) E) (v : ∀ i, μ i → R) :
    piKVecLift f (piKVec v) = f v := by
  change PiTensorProduct.lift f (piKVecEquiv.symm _) = _
  rw [piKVecEquiv_symm_piKVec, PiTensorProduct.lift.tprod]

theorem piKVecLift_symm_apply (f : ((∀ i, μ i) → R) →ₗ[R] E) (v : ∀ i, μ i → R) :
    piKVecLift.symm f v = f (piKVec v) := by
  rw [← piKVecLift_piKVec, LinearEquiv.apply_symm_apply]

theorem piKVec_ext {f g : ((∀ i, μ i) → R) →ₗ[R] E}
    (h : ∀ v, f (piKVec v) = g (piKVec v)) : f = g := by
  apply piKVecLift.symm.injective
  exact MultilinearMap.ext fun v => by rw [piKVecLift_symm_apply, piKVecLift_symm_apply, h]

theorem piKVec_basisFun (x : ∀ i, μ i) :
    piKVec (fun i => Pi.basisFun R _ (x i)) = Pi.basisFun R _ x := by
  classical
  simp [Pi.basisFun_apply, piKVec_single]

theorem span_piKVec :
    Submodule.span R (Set.range (piKVec (μ := μ) (R := R))) = ⊤ := by
  apply top_unique
  rw [← (Pi.basisFun R _).span_eq]
  exact Submodule.span_mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, piKVec_basisFun x⟩)

theorem piKVec_induction {motive : ((∀ i, μ i) → R) → Prop} (x : (∀ i, μ i) → R)
    (pure : ∀ v, motive (piKVec v))
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (c : R) x, motive x → motive (c • x)) :
    motive x :=
  Submodule.span_induction (p := fun x _ => motive x)
    (by rintro _ ⟨v, rfl⟩; exact pure v)
    zero (fun x y _ _ => add x y) (fun c x _ => smul c x)
    (show x ∈ Submodule.span R (Set.range piKVec) by rw [span_piKVec]; trivial)

end Tensor

end OAI.NumberTheory.Transcendence.MatrixApprox

end
