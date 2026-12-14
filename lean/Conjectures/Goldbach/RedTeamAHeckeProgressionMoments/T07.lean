import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T06

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.FieldTheory.FunctionField.Place.OfValuationSubring
section
section
noncomputable section
open IntermediateField Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin
namespace TauCeti
universe u v
variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F] {A : ValuationSubring F}
theorem linearIndependent_of_strictMono_valuation (hk : ∀ c : k, algebraMap k F c ∈ A) {x : F}
    (hx0 : x ≠ 0) (hx : A.valuation x < 1) {ι : Type*} [LinearOrder ι] {y : ι → F}
    (hy : ∀ i, A.valuation (y i) < 1)
    (hmono : StrictMono fun i ↦ A.valuation (y i)) (hxy : ∀ i, A.valuation x ≤ A.valuation (y i)) :
    LinearIndependent k⟮x⟯ y := by
  classical
  have hxpos : 0 < A.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0)
  have hy0 : ∀ i, y i ≠ 0 := fun i ↦ (Valuation.ne_zero_iff _).1 (hxpos.trans_le (hxy i)).ne'
  have hkle : ∀ c : k, A.valuation (algebraMap k F c) ≤ 1 :=
    fun c ↦ (A.valuation_le_one_iff _).2 (hk c)
  have : A.valuation.IsTrivialOn k := .of_le_one _ hkle
  have hxtr : Transcendental k x := Valuation.transcendental_of_ne_one k x hx0 hx.ne
  have hinj : Function.Injective (aeval x : k[X] →ₐ[k] F) := transcendental_iff_injective.mp hxtr
  rw [← LinearIndependent.iff_fractionRing (Algebra.adjoin k {x}) k⟮x⟯, linearIndependent_iff']
  intro s g hsum i₀ hi₀
  by_contra hg0
  have hrange : ∀ z : F, z ∈ Algebra.adjoin k ({x} : Set F) → ∃ p : k[X], aeval x p = z := by
    intro z hz
    rwa [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at hz
  choose p hp using fun i ↦ hrange (g i : F) (g i).2
  have hpa : ∀ i, algebraMap (Algebra.adjoin k ({x} : Set F)) F (g i) = aeval x (p i) :=
    fun i ↦ by rw [Subalgebra.algebraMap_apply]; exact (hp i).symm
  have hpzero : ∀ i, p i = 0 ↔ g i = 0 := fun i ↦ by
    rw [← hinj.eq_iff, map_zero, hp i, ZeroMemClass.coe_eq_zero]
  obtain ⟨m, q, hfactor, j₁, hj₁s, hqj₁⟩ :=
    Polynomial.exists_common_X_pow_factor (s : Set ι) p
      ⟨i₀, hi₀, fun h ↦ hg0 ((hpzero i₀).mp h)⟩
  have hsumF : ∑ i ∈ s, aeval x (q i) * y i = 0 := by
    refine mul_left_cancel₀ (pow_ne_zero m hx0) ?_
    rw [Finset.mul_sum, mul_zero, ← hsum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Algebra.smul_def, hpa i, hfactor i hi]
    simp [mul_assoc]
  have hs'ne : (s.filter fun i ↦ (q i).coeff 0 ≠ 0).Nonempty :=
    ⟨j₁, Finset.mem_filter.2 ⟨hj₁s, hqj₁⟩⟩
  set j := (s.filter fun i ↦ (q i).coeff 0 ≠ 0).max' hs'ne
  obtain ⟨hjs, hqj⟩ := Finset.mem_filter.1 ((s.filter fun i ↦ (q i).coeff 0 ≠ 0).max'_mem hs'ne)
  have hvj : A.valuation (aeval x (q j)) = 1 := valuation_aeval_eq_one hk hx hqj
  have hkey : ∀ i ∈ s \ {j},
      A.valuation (aeval x (q i) * y i) < A.valuation (aeval x (q j) * y j) := by
    intro i hi
    obtain ⟨his, hij⟩ := Finset.mem_sdiff.1 hi
    rw [Finset.notMem_singleton] at hij
    rw [map_mul, map_mul, hvj, one_mul]
    rcases hij.lt_or_gt with hlt | hgt
    · calc A.valuation (aeval x (q i)) * A.valuation (y i)
          ≤ 1 * A.valuation (y i) := by gcongr; exact A.valuation.aeval_le_one hkle hx.le _
        _ = A.valuation (y i) := one_mul _
        _ < A.valuation (y j) := hmono hlt
    · have hqi0 : (q i).coeff 0 = 0 := by
        by_contra hc
        exact absurd ((s.filter fun i ↦ (q i).coeff 0 ≠ 0).le_max' i
          (Finset.mem_filter.2 ⟨his, hc⟩)) (not_le.2 hgt)
      obtain ⟨r, hr⟩ := X_dvd_iff.2 hqi0
      have hqix : aeval x (q i) = x * aeval x r := by rw [hr]; simp
      calc A.valuation (aeval x (q i)) * A.valuation (y i)
          = A.valuation x * A.valuation (aeval x r) * A.valuation (y i) := by
            rw [hqix, map_mul]
        _ ≤ A.valuation x * 1 * A.valuation (y i) := by
            gcongr; exact A.valuation.aeval_le_one hkle hx.le _
        _ = A.valuation x * A.valuation (y i) := by rw [mul_one]
        _ < A.valuation x * 1 := mul_lt_mul_of_pos_left (hy i) hxpos
        _ = A.valuation x := mul_one _
        _ ≤ A.valuation (y j) := hxy j
  have hzero := Valuation.map_sum_eq_of_lt A.valuation hjs hkey
  rw [hsumF, map_zero] at hzero
  have hqj0 : aeval x (q j) ≠ 0 := by
    intro h
    rw [h, map_zero] at hvj
    exact zero_ne_one hvj
  exact mul_ne_zero hqj0 (hy0 j) ((Valuation.zero_iff _).1 hzero.symm)
private theorem not_exists_seq_valuation_strictMono (hF : IsFunctionField k F)
    (hk : ∀ c : k, algebraMap k F c ∈ A) {x : F} (hx0 : x ≠ 0)
    {y : ℕ → F} (hy : ∀ n, A.valuation (y n) < 1)
    (hstep : ∀ n, A.valuation (y n) < A.valuation (y (n + 1)))
    (hxy : A.valuation x ≤ A.valuation (y 0)) : False := by
  have hx : A.valuation x < 1 := hxy.trans_lt (hy 0)
  have hmono : StrictMono fun n : ℕ ↦ A.valuation (y n) := strictMono_nat_of_lt_succ hstep
  have : A.valuation.IsTrivialOn k :=
    .of_le_one _ fun c ↦ (A.valuation_le_one_iff _).2 (hk c)
  have : FiniteDimensional k⟮x⟯ F :=
    hF.finiteDimensional_adjoin (Valuation.transcendental_of_ne_one k x hx0 hx.ne)
  have hli : LinearIndependent k⟮x⟯ fun i : Fin (Module.finrank k⟮x⟯ F + 1) ↦ y i :=
    linearIndependent_of_strictMono_valuation hk hx0 hx (fun i ↦ hy i)
      (fun _ _ hij ↦ hmono hij) fun i ↦ hxy.trans (hmono.monotone (Nat.zero_le _))
  simpa using hli.fintype_card_le_finrank
private theorem exists_max_valuation_lt_one (hF : IsFunctionField k F)
    (hk : ∀ c : k, algebraMap k F c ∈ A) (hA : A ≠ ⊤) :
    ∃ t : F, t ≠ 0 ∧ A.valuation t < 1 ∧
      ∀ z : F, z ≠ 0 → A.valuation z < 1 → A.valuation z ≤ A.valuation t := by
  obtain ⟨u, hu⟩ : ∃ u : F, u ∉ A := by
    by_contra hcon
    exact hA (ValuationSubring.ext A ⊤ fun z ↦ ⟨fun _ ↦ trivial, fun _ ↦ not_not.1 (hcon ⟨z, ·⟩)⟩)
  have hu0 : u ≠ 0 := fun h ↦ hu (h ▸ A.zero_mem)
  have hui0 : u⁻¹ ≠ 0 := inv_ne_zero hu0
  have hui : A.valuation u⁻¹ < 1 := by
    rw [map_inv₀, inv_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu0))]
    exact lt_of_not_ge fun h ↦ hu ((A.valuation_le_one_iff u).1 h)
  by_contra hcon
  push Not at hcon
  let g : {z : F // z ≠ 0 ∧ A.valuation z < 1} → {z : F // z ≠ 0 ∧ A.valuation z < 1} :=
    fun t ↦ ⟨(hcon t.1 t.2.1 t.2.2).choose, (hcon t.1 t.2.1 t.2.2).choose_spec.1,
      (hcon t.1 t.2.1 t.2.2).choose_spec.2.1⟩
  have hg : ∀ t, A.valuation t.1 < A.valuation (g t).1 :=
    fun t ↦ (hcon t.1 t.2.1 t.2.2).choose_spec.2.2
  refine not_exists_seq_valuation_strictMono hF hk hui0
    (y := fun n ↦ (g^[n] ⟨u⁻¹, hui0, hui⟩).1) (fun n ↦ (g^[n] _).2.2)
    (fun n ↦ ?_) le_rfl
  rw [Function.iterate_succ_apply']
  exact hg _
theorem isDiscreteValuationRing_of_isFunctionField (hF : IsFunctionField k F)
    (hk : ∀ c : k, algebraMap k F c ∈ A) (hA : A ≠ ⊤) : IsDiscreteValuationRing A := by
  obtain ⟨t, ht0, ht1, htmax⟩ := exists_max_valuation_lt_one hF hk hA
  have htA : t ∈ A := (A.valuation_le_one_iff t).1 ht1.le
  have htpos : 0 < A.valuation t := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht0)
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨⟨t, htA⟩, ⟨fun hu ↦ ht1.ne ((A.valuation_eq_one_iff _).1 hu), fun a b hab ↦ ?_⟩, ?_⟩
  ·
    have hcoe : t = (a : F) * (b : F) := congrArg Subtype.val hab
    have ha0 : (a : F) ≠ 0 := fun h ↦ ht0 (by rw [hcoe, h, zero_mul])
    rcases eq_or_lt_of_le ((A.valuation_le_one_iff (a : F)).2 a.2) with hva | hva
    · exact Or.inl ((A.valuation_eq_one_iff a).2 hva)
    refine Or.inr ((A.valuation_eq_one_iff b).2 (le_antisymm ((A.valuation_le_one_iff _).2 b.2)
      (not_lt.1 fun hlt ↦ absurd (htmax _ ha0 hva) (not_le.2 ?_))))
    calc A.valuation t = A.valuation (a : F) * A.valuation (b : F) := by rw [hcoe, map_mul]
      _ < A.valuation (a : F) * 1 :=
          mul_lt_mul_of_pos_left hlt (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ha0))
      _ = A.valuation (a : F) := mul_one _
  ·
    intro z hz
    have hz0 : (z : F) ≠ 0 := fun h ↦ hz (Subtype.ext h)
    have hval : ∀ n : ℕ, A.valuation ((z : F) / t ^ n) =
        A.valuation (z : F) / A.valuation t ^ n := fun n ↦ by
      rw [map_div₀, Valuation.map_pow]
    have hne : ∀ n : ℕ, (z : F) / t ^ n ≠ 0 := fun n ↦ div_ne_zero hz0 (pow_ne_zero n ht0)
    obtain ⟨N, hN⟩ : ∃ N : ℕ, A.valuation ((z : F) / t ^ N) = 1 := by
      by_contra hcon
      push Not at hcon
      have hall : ∀ n : ℕ, A.valuation ((z : F) / t ^ n) < 1 := by
        intro n
        induction n with
        | zero =>
          refine lt_of_le_of_ne ?_ (hcon 0)
          rw [pow_zero, div_one]
          exact (A.valuation_le_one_iff _).2 z.2
        | succ n ih =>
          refine lt_of_le_of_ne ?_ (hcon (n + 1))
          rw [hval, pow_succ, ← div_div, ← hval, div_le_one₀ htpos]
          exact htmax _ (hne n) ih
      refine not_exists_seq_valuation_strictMono hF hk hz0
        (y := fun n ↦ (z : F) / t ^ n) hall (fun n ↦ ?_) (by simp)
      rw [hval, hval]
      exact (div_lt_div_iff_of_pos_left (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hz0))
        (pow_pos htpos _) (pow_pos htpos _)).2
        (pow_lt_pow_right_of_lt_one₀ htpos ht1 n.lt_succ_self)
    have hwA : (z : F) / t ^ N ∈ A := (A.valuation_le_one_iff _).1 hN.le
    have hw : IsUnit (⟨(z : F) / t ^ N, hwA⟩ : A) := (A.valuation_eq_one_iff _).2 hN
    refine ⟨N, hw.unit, Subtype.ext ?_⟩
    rw [IsUnit.unit_spec]
    push_cast
    field_simp
namespace Place
theorem valuationSubring_valuation_maximalIdeal (A : ValuationSubring F)
    [IsDiscreteValuationRing A] :
    ((IsDiscreteValuationRing.maximalIdeal A).valuation F).valuationSubring = A := by
  refine ValuationSubring.toSubring_injective ?_
  rw [← IsDiscreteValuationRing.map_algebraMap_eq_valuationSubring (A := A) (K := F)]
  ext z
  simp [Subring.mem_map, ValuationSubring.algebraMap_apply]
def ofValuationSubring (hF : IsFunctionField k F) (hk : ∀ c : k, algebraMap k F c ∈ A)
    (hA : A ≠ ⊤) : Place k F :=
  haveI := isDiscreteValuationRing_of_isFunctionField hF hk hA
  { valuation := (IsDiscreteValuationRing.maximalIdeal A).valuation F
    valuation_surjective := IsDedekindDomain.HeightOneSpectrum.valuation_surjective F _
    isTrivialOn := by
      have hmem : ∀ z : F,
          (IsDiscreteValuationRing.maximalIdeal A).valuation F z ≤ 1 ↔ z ∈ A := fun z ↦ by
        rw [← Valuation.mem_valuationSubring_iff, valuationSubring_valuation_maximalIdeal A]
      exact ⟨fun c hc ↦ by
        have hprod : (IsDiscreteValuationRing.maximalIdeal A).valuation F (algebraMap k F c) *
            (IsDiscreteValuationRing.maximalIdeal A).valuation F (algebraMap k F c⁻¹) = 1 := by
          rw [← map_mul, ← map_mul]
          simp [hc]
        refine le_antisymm ((hmem _).2 (hk c)) (not_lt.1 fun hlt ↦ hprod.not_lt ?_)
        calc (IsDiscreteValuationRing.maximalIdeal A).valuation F (algebraMap k F c) *
              (IsDiscreteValuationRing.maximalIdeal A).valuation F (algebraMap k F c⁻¹)
            ≤ (IsDiscreteValuationRing.maximalIdeal A).valuation F (algebraMap k F c) * 1 := by
              gcongr
              exact (hmem _).2 (hk c⁻¹)
          _ = (IsDiscreteValuationRing.maximalIdeal A).valuation F (algebraMap k F c) := mul_one _
          _ < 1 := hlt⟩ }
theorem valuation_ofValuationSubring (hF : IsFunctionField k F)
    (hk : ∀ c : k, algebraMap k F c ∈ A) (hA : A ≠ ⊤) :
    (ofValuationSubring hF hk hA).valuation =
      let _ := isDiscreteValuationRing_of_isFunctionField hF hk hA
      (IsDiscreteValuationRing.maximalIdeal A).valuation F := by
  let _ := isDiscreteValuationRing_of_isFunctionField hF hk hA
  rfl
@[simp]
theorem integers_ofValuationSubring (hF : IsFunctionField k F)
    (hk : ∀ c : k, algebraMap k F c ∈ A) (hA : A ≠ ⊤) :
    (ofValuationSubring hF hk hA).integers = A := by
  have := isDiscreteValuationRing_of_isFunctionField hF hk hA
  refine ValuationSubring.ext _ _ fun z ↦ ?_
  rw [mem_integers_iff, valuation_ofValuationSubring, ← Valuation.mem_valuationSubring_iff,
    valuationSubring_valuation_maximalIdeal A]
theorem existsUnique_integers_eq (hF : IsFunctionField k F) (hk : ∀ c : k, algebraMap k F c ∈ A)
    (hA : A ≠ ⊤) : ∃! P : Place k F, P.integers = A :=
  ⟨ofValuationSubring hF hk hA, integers_ofValuationSubring hF hk hA, fun _ h ↦
    integers_injective (h.trans (integers_ofValuationSubring hF hk hA).symm)⟩
end Place
end TauCeti
end
end
end

-- TauCeti.FieldTheory.FunctionField.Place.Existence
section
section
open Polynomial
namespace TauCeti
universe u v w
variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
namespace Place
theorem exists_forall_mem_integers_and_valuation_lt_one (hF : IsFunctionField k F) {R : Subring F}
    (hkR : ∀ c : k, algebraMap k F c ∈ R) {I : Ideal R} (hI : I ≠ ⊤) (hI0 : I ≠ ⊥) :
    ∃ P : Place k F, (∀ r : R, (r : F) ∈ P.integers) ∧ ∀ a ∈ I, P.valuation (a : F) < 1 := by
  obtain ⟨B, hRB, hIB⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  obtain ⟨a, haI, ha0⟩ := Submodule.ne_bot_iff I |>.1 hI0
  have hnonunit : ∀ b ∈ I, ((b : R) : F) ≠ 0 → ((b : R) : F)⁻¹ ∉ B := fun b hb hb0 ↦
    ((B.mem_nonunits_iff_or).1 (hIB ⟨b, hb, rfl⟩)).resolve_left hb0
  have hBtop : B ≠ ⊤ :=
    fun h ↦ hnonunit a haI (by simpa using ha0) (h ▸ ValuationSubring.mem_top _)
  refine ⟨ofValuationSubring hF (fun c ↦ hRB (hkR c)) hBtop, fun r ↦ ?_, fun b hb ↦ ?_⟩
  · rw [integers_ofValuationSubring]
    exact hRB r.2
  · rcases eq_or_ne ((b : R) : F) 0 with h | h
    · simp [h]
    have hb1 : ((b : R) : F)⁻¹ ∉ (ofValuationSubring hF (fun c ↦ hRB (hkR c)) hBtop).integers := by
      rw [integers_ofValuationSubring]
      exact hnonunit b hb h
    rw [mem_integers_iff, not_le, map_inv₀,
      one_lt_inv₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h))] at hb1
    exact hb1
theorem exists_ord_pos (hF : IsFunctionField k F) {x : F} (hx : Transcendental k x) :
    ∃ P : Place k F, 0 < P.ord x := by
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ isAlgebraic_zero)
  have hxR : x ∈ (Algebra.adjoin k ({x} : Set F)).toSubring := Algebra.subset_adjoin rfl
  have hnotunit : ¬ IsUnit (⟨x, hxR⟩ : (Algebra.adjoin k ({x} : Set F)).toSubring) := by
    rw [isUnit_iff_exists_inv]
    rintro ⟨w, hw⟩
    obtain ⟨p, hp⟩ : ∃ p : k[X], aeval x p = (w : F) := by
      exact (AlgHom.mem_range _).1
        ((SetLike.ext_iff.1 (Algebra.adjoin_singleton_eq_range_aeval k x) (w : F)).1 w.2)
    have hrel : aeval x (X * p - 1) = 0 := by
      have hxw : x * (w : F) = 1 := congrArg Subtype.val hw
      simp [hp, hxw]
    have hne : (X * p - 1 : k[X]) ≠ 0 := fun h ↦ by
      simpa using congrArg (fun q : k[X] ↦ q.coeff 0) h
    exact hne (transcendental_iff.1 hx _ hrel)
  obtain ⟨P, -, hP⟩ := exists_forall_mem_integers_and_valuation_lt_one hF
    (R := (Algebra.adjoin k ({x} : Set F)).toSubring)
    (fun c ↦ (Algebra.adjoin k ({x} : Set F)).algebraMap_mem c)
    (I := Ideal.span {(⟨x, hxR⟩ : (Algebra.adjoin k ({x} : Set F)).toSubring)})
    (fun h ↦ hnotunit (Ideal.span_singleton_eq_top.1 h))
    (fun h ↦ hx0 (congrArg Subtype.val (Ideal.span_singleton_eq_bot.1 h)))
  exact ⟨P, (P.valuation_lt_one_iff_ord_pos hx0).1 (hP _ (Ideal.mem_span_singleton_self _))⟩
theorem exists_ord_neg (hF : IsFunctionField k F) {x : F} (hx : Transcendental k x) :
    ∃ P : Place k F, P.ord x < 0 := by
  have hxinv : Transcendental k x⁻¹ := fun h ↦ hx (IsAlgebraic.inv_iff.1 h)
  obtain ⟨P, hP⟩ := exists_ord_pos hF hxinv
  exact ⟨P, by rwa [P.ord_inv, neg_pos] at hP⟩
theorem nonempty (hF : IsFunctionField k F) : Nonempty (Place k F) := by
  obtain ⟨x, hx⟩ := hF.exists_transcendental
  obtain ⟨P, -⟩ := exists_ord_pos hF hx
  exact ⟨P⟩
theorem infinite (hF : IsFunctionField k F) : Infinite (Place k F) := by
  refine not_finite_iff_infinite.1 fun _ ↦ ?_
  obtain ⟨g, hg⟩ : ∃ g : F, ∀ P : Place k F, P.ord g = 1 :=
    exists_forall_ord_eq Function.injective_id fun _ ↦ 1
  obtain ⟨P⟩ := nonempty hF
  obtain ⟨Q, hQ⟩ := exists_ord_neg hF (P.transcendental_of_ord_ne_zero (f := g) (by simp [hg]))
  simp [hg] at hQ
theorem infinite_setOf_degree_eq_one [IsAlgClosed k] (hF : IsFunctionField k F) :
    {P : Place k F | P.degree = 1}.Infinite := by
  have := infinite hF
  simpa [degree_eq_one_of_isAlgClosed_of_isFunctionField _ hF] using
    Set.infinite_univ (α := Place k F)
theorem mem_algebraicClosure_iff_forall_mem_integers (hF : IsFunctionField k F) {f : F} :
    f ∈ algebraicClosure k F ↔ ∀ P : Place k F, f ∈ P.integers := by
  refine ⟨fun h P ↦ P.mem_integers_of_mem_algebraicClosure h, fun h ↦ ?_⟩
  by_contra hf
  obtain ⟨P, hP⟩ := exists_ord_neg hF (mem_algebraicClosure_iff.not.1 hf)
  exact absurd (P.mem_integers_iff_ord_nonneg.1 (h P)) (not_le.2 hP)
theorem coe_algebraicClosure_eq_iInter_integers (hF : IsFunctionField k F) :
    (algebraicClosure k F : Set F) = ⋂ P : Place k F, (P.integers : Set F) := by
  ext f
  simpa using mem_algebraicClosure_iff_forall_mem_integers hF
section PlacesAtInfinity
variable (k F)
variable {R : Type w} [CommRing R] [Algebra R F] [IsFractionRing R F]
variable (R) in
theorem exists_algebraMap_notMem_integers (hF : IsFunctionField k F) :
    ∃ (P : Place k F) (r : R), algebraMap R F r ∉ P.integers := by
  by_contra hcon
  have hmem : ∀ (P : Place k F) (r : R), algebraMap R F r ∈ P.integers :=
    fun P r ↦ not_not.mp fun hr ↦ hcon ⟨P, r, hr⟩
  have hR : ∀ r : R, algebraMap R F r ∈ algebraicClosure k F := fun r ↦
    (mem_algebraicClosure_iff_forall_mem_integers hF).mpr fun P ↦ hmem P r
  obtain ⟨x, hx⟩ := IsFunctionField.exists_transcendental hF
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  exact hx (mem_algebraicClosure_iff.mp (div_mem (hR a) (hR b)))
end PlacesAtInfinity
end Place
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.Place.Zeros
section
section
noncomputable section
open IntermediateField Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin WithZero
namespace TauCeti
universe u v
variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
namespace Place
variable {P : Place k F}
private theorem valuation_sum_le {x t : F} (hx : x ∈ P.integers) (ht : P.valuation t ≤ 1)
    {E N : ℕ} {u : Fin N → F} {γ : ℤᵐ⁰} (hu : ∀ j, P.valuation (u j) ≤ γ)
    (q : Fin E → Fin N → k[X]) :
    P.valuation (∑ a : Fin E, ∑ j : Fin N, aeval x (q a j) * (u j * t ^ (a : ℕ))) ≤ γ := by
  refine P.valuation.map_sum_le fun a _ ↦ P.valuation.map_sum_le fun j _ ↦ ?_
  have h1 : P.valuation (aeval x (q a j)) ≤ 1 :=
    P.valuation.aeval_le_one (fun c ↦ P.mem_integers_iff.mp (P.algebraMap_mem_integers c))
      (P.mem_integers_iff.mp hx) (q a j)
  calc P.valuation (aeval x (q a j) * (u j * t ^ (a : ℕ)))
      = P.valuation (aeval x (q a j)) * (P.valuation (u j) * P.valuation t ^ (a : ℕ)) := by
        rw [map_mul, map_mul, map_pow]
    _ ≤ 1 * (γ * 1) := mul_le_mul' h1 (mul_le_mul' (hu j) (pow_le_one' ht _))
    _ = γ := by rw [mul_one, one_mul]
private theorem valuation_sum_eq_exp_neg {x t : F} (hx : 0 < P.ord x) (ht : P.ord t = 1)
    {E N : ℕ} {u : Fin N → F} (humem : ∀ j, u j ∈ P.integers)
    (hu : LinearIndependent k fun j ↦ IsLocalRing.residue P.integers ⟨u j, humem j⟩)
    (q : Fin E → Fin N → k[X]) {A : Fin E} (hA : ∃ j, (q A j).coeff 0 ≠ 0)
    (hmin : ∀ a : Fin E, (a : ℕ) < (A : ℕ) → ∀ j, (q a j).coeff 0 = 0)
    (hAlt : ((A : ℕ) : ℤ) < P.ord x) :
    P.valuation (∑ a : Fin E, ∑ j : Fin N, aeval x (q a j) * (u j * t ^ (a : ℕ)))
      = WithZero.exp (-((A : ℕ) : ℤ)) := by
  classical
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hxmem : x ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr hx.le
  have hvx : P.valuation x = WithZero.exp (-P.ord x) := P.valuation_eq_exp_neg_ord hx0
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  have hvt : ∀ a : ℕ, P.valuation (t ^ a) = WithZero.exp (-(a : ℤ)) := fun a ↦ by
    rw [P.valuation_eq_exp_neg_ord (pow_ne_zero a ht0), P.ord_pow, ht, mul_one]
  have hone : ∀ c : k, P.valuation (algebraMap k F c) ≤ 1 := fun c ↦
    P.mem_integers_iff.mp (P.algebraMap_mem_integers c)
  set Y : Fin E → P.integers :=
    fun a ↦ ∑ j, aeval (⟨x, hxmem⟩ : P.integers) (q a j) * ⟨u j, humem j⟩ with hY
  have hYcoe : ∀ a : Fin E, (Y a : F) = ∑ j : Fin N, aeval x (q a j) * u j := by
    intro a
    rw [hY]
    push_cast
    simp only [coe_aeval_integers]
  have hslice : ∀ a : Fin E, ∑ j : Fin N, aeval x (q a j) * (u j * t ^ (a : ℕ))
      = (Y a : F) * t ^ (a : ℕ) := by
    intro a
    rw [hYcoe a, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hres0 : IsLocalRing.residue P.integers (⟨x, hxmem⟩ : P.integers) = 0 :=
    (P.residue_eq_zero_iff_ord_pos hx0).mpr hx
  have hresY : IsLocalRing.residue P.integers (Y A)
      = ∑ j, (q A j).coeff 0 • IsLocalRing.residue P.integers ⟨u j, humem j⟩ := by
    rw [hY, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_mul, residue_aeval_of_residue_eq_zero hres0, Algebra.smul_def]
  have hresYne : IsLocalRing.residue P.integers (Y A) ≠ 0 := by
    rw [hresY]
    intro h
    obtain ⟨j, hj⟩ := hA
    exact hj (Fintype.linearIndependent_iff.mp hu _ h j)
  have hYne : (Y A : F) ≠ 0 := fun h ↦ hresYne (by
    have hYzero : Y A = 0 := Subtype.ext h
    rw [hYzero]
    exact map_zero _)
  have hvY : P.valuation (Y A : F) = 1 := by
    have h1 : 0 ≤ P.ord (Y A : F) := P.mem_integers_iff_ord_nonneg.mp (Y A).2
    have h2 : ¬ 0 < P.ord (Y A : F) := fun h ↦ hresYne ((P.residue_eq_zero_iff_ord_pos hYne).mpr h)
    have hordY : P.ord (Y A : F) = 0 := by omega
    rw [P.valuation_eq_exp_neg_ord hYne, hordY]
    simp
  have hsmall : ∀ a ∈ Finset.univ \ {A},
      P.valuation ((Y a : F) * t ^ (a : ℕ)) < P.valuation ((Y A : F) * t ^ (A : ℕ)) := by
    intro a ha
    have hane : (a : ℕ) ≠ (A : ℕ) := fun h ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_singleton] at ha
      exact ha.2 (Fin.ext h)
    rw [map_mul, map_mul, hvY, hvt, hvt, one_mul]
    rcases lt_or_gt_of_ne hane with hlt | hgt
    ·
      have hblock : P.valuation (Y a : F) ≤ WithZero.exp (-P.ord x) := by
        rw [hYcoe a]
        refine P.valuation.map_sum_le fun j _ ↦ ?_
        obtain ⟨q', hq'⟩ := Polynomial.X_dvd_iff.mpr (hmin a hlt j)
        rw [map_mul, hq', map_mul, aeval_X, map_mul, hvx]
        calc WithZero.exp (-P.ord x) * P.valuation (aeval x q') * P.valuation (u j)
            ≤ WithZero.exp (-P.ord x) * 1 * 1 :=
              mul_le_mul' (mul_le_mul' le_rfl (P.valuation.aeval_le_one hone
                (P.mem_integers_iff.mp hxmem) q')) (P.mem_integers_iff.mp (humem j))
          _ = WithZero.exp (-P.ord x) := by rw [mul_one, mul_one]
      calc P.valuation (Y a : F) * WithZero.exp (-((a : ℕ) : ℤ))
          ≤ WithZero.exp (-P.ord x) * WithZero.exp (-((a : ℕ) : ℤ)) :=
            mul_le_mul' hblock le_rfl
        _ = WithZero.exp (-P.ord x + -((a : ℕ) : ℤ)) := (WithZero.exp_add _ _).symm
        _ ≤ WithZero.exp (-P.ord x) := WithZero.exp_le_exp.mpr (by omega)
        _ < WithZero.exp (-((A : ℕ) : ℤ)) := WithZero.exp_lt_exp.mpr (by omega)
    ·
      calc P.valuation (Y a : F) * WithZero.exp (-((a : ℕ) : ℤ))
          ≤ 1 * WithZero.exp (-((a : ℕ) : ℤ)) :=
            mul_le_mul' (P.mem_integers_iff.mp (Y a).2) le_rfl
        _ = WithZero.exp (-((a : ℕ) : ℤ)) := one_mul _
        _ < WithZero.exp (-((A : ℕ) : ℤ)) := WithZero.exp_lt_exp.mpr (by omega)
  rw [Finset.sum_congr rfl fun a _ ↦ hslice a,
    P.valuation.map_sum_eq_of_lt (Finset.mem_univ A) hsmall, map_mul, hvY, hvt, one_mul]
private theorem linearIndependent_mul_pow_of_linearIndependent_residue {x : F}
    {S : Finset (Place k F)} (hS : ∀ P ∈ S, 0 < P.ord x)
    {t : {P : Place k F // P ∈ S} → F}
    (ht1 : ∀ P : {P : Place k F // P ∈ S}, (P : Place k F).ord (t P) = 1)
    (ht0 : ∀ (P : {P : Place k F // P ∈ S}) (Q : Place k F), Q ∈ S → Q ≠ (P : Place k F) →
      Q.ord (t P) = 0)
    {u : ∀ P : {P : Place k F // P ∈ S},
      Fin (Module.finrank k (P : Place k F).ResidueField) → F}
    (humem : ∀ (P : {P : Place k F // P ∈ S}) j, u P j ∈ (P : Place k F).integers)
    (huord : ∀ (P : {P : Place k F // P ∈ S}) j (Q : Place k F), Q ∈ S → Q ≠ (P : Place k F) →
      Q.ord (u P j) = Q.ord x)
    (hlib : ∀ P : {P : Place k F // P ∈ S}, LinearIndependent k
      fun j ↦ IsLocalRing.residue (P : Place k F).integers ⟨u P j, humem P j⟩) :
    LinearIndependent k⟮x⟯
      (fun i : Σ P : {P : Place k F // P ∈ S}, Fin ((P : Place k F).ord x).toNat ×
          Fin (Module.finrank k (P : Place k F).ResidueField) ↦
        u i.1 i.2.2 * t i.1 ^ (i.2.1 : ℕ)) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨P₁, hP₁⟩
  · have : IsEmpty (Σ P : {P : Place k F // P ∈ (∅ : Finset (Place k F))},
        Fin ((P : Place k F).ord x).toNat ×
          Fin (Module.finrank k (P : Place k F).ResidueField)) :=
      ⟨fun i ↦ Finset.notMem_empty _ i.1.2⟩
    exact linearIndependent_empty_type
  have hx0 : x ≠ 0 := by rintro rfl; simpa using hS P₁ hP₁
  have hune : ∀ (P : {P : Place k F // P ∈ S}) j, u P j ≠ 0 := by
    intro P j h
    have hu0 : (⟨u P j, humem P j⟩ : (P : Place k F).integers) = 0 := Subtype.ext h
    exact (hlib P).ne_zero j (by rw [hu0, map_zero])
  rw [← LinearIndependent.iff_fractionRing (Algebra.adjoin k {x}) k⟮x⟯,
    Fintype.linearIndependent_iff]
  intro g hsum i₁
  by_contra hg0
  have hrange : ∀ y : F, y ∈ Algebra.adjoin k ({x} : Set F) → ∃ p : k[X], aeval x p = y := by
    intro y hy
    rwa [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at hy
  choose p hp using fun i ↦ hrange ((g i : Algebra.adjoin k ({x} : Set F)) : F) (g i).2
  have hpne : p i₁ ≠ 0 := by
    intro h
    exact hg0 (Subtype.ext (by simpa [h] using (hp i₁).symm))
  obtain ⟨m, q, hfactor, i₂, -, hq₂⟩ :=
    TauCeti.Polynomial.exists_common_X_pow_factor Set.univ p ⟨i₁, Set.mem_univ _, hpne⟩
  have hsumF : ∑ i, aeval x (q i) * (u i.1 i.2.2 * t i.1 ^ (i.2.1 : ℕ)) = 0 := by
    refine mul_left_cancel₀ (pow_ne_zero m hx0) ?_
    rw [Finset.mul_sum, mul_zero, ← hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def, Subalgebra.algebraMap_apply, ← hp i,
      hfactor i (Set.mem_univ i), map_mul, map_pow, aeval_X]
    ring
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma] at hsumF
  simp only [Fintype.sum_prod_type] at hsumF
  set P₀ := i₂.1
  have hmem₂ : i₂.2.1 ∈ Finset.univ.filter
      (fun a : Fin ((P₀ : Place k F).ord x).toNat ↦ ∃ j, (q ⟨P₀, a, j⟩).coeff 0 ≠ 0) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i₂.2.2, hq₂⟩
  set A := (Finset.univ.filter
    (fun a : Fin ((P₀ : Place k F).ord x).toNat ↦ ∃ j, (q ⟨P₀, a, j⟩).coeff 0 ≠ 0)).min'
      ⟨i₂.2.1, hmem₂⟩ with hAdef
  have hAex : ∃ j, (q ⟨P₀, A, j⟩).coeff 0 ≠ 0 := by
    have := Finset.min'_mem _ (⟨i₂.2.1, hmem₂⟩ :
      (Finset.univ.filter (fun a : Fin ((P₀ : Place k F).ord x).toNat ↦
        ∃ j, (q ⟨P₀, a, j⟩).coeff 0 ≠ 0)).Nonempty)
    simpa [← hAdef] using this
  have hAmin : ∀ a : Fin ((P₀ : Place k F).ord x).toNat, (a : ℕ) < (A : ℕ) →
      ∀ j, (q ⟨P₀, a, j⟩).coeff 0 = 0 := by
    intro a ha j
    by_contra h
    have hle : A ≤ a := Finset.min'_le _ a (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨j, h⟩)
    exact absurd (Fin.le_def.mp hle) (by omega)
  have hAlt : ((A : ℕ) : ℤ) < (P₀ : Place k F).ord x := by
    have _ := A.isLt
    have h2 := hS (P₀ : Place k F) P₀.2
    omega
  have hkey : (P₀ : Place k F).valuation
      (∑ a : Fin ((P₀ : Place k F).ord x).toNat,
        ∑ j : Fin (Module.finrank k (P₀ : Place k F).ResidueField),
          aeval x (q ⟨P₀, a, j⟩) * (u P₀ j * t P₀ ^ (a : ℕ)))
      = WithZero.exp (-((A : ℕ) : ℤ)) :=
    valuation_sum_eq_exp_neg (hS (P₀ : Place k F) P₀.2) (ht1 P₀) (humem P₀) (hlib P₀) _
      hAex hAmin hAlt
  have hother : ∀ P : {P : Place k F // P ∈ S}, P ≠ P₀ →
      (P₀ : Place k F).valuation
        (∑ a : Fin ((P : Place k F).ord x).toNat,
          ∑ j : Fin (Module.finrank k (P : Place k F).ResidueField),
            aeval x (q ⟨P, a, j⟩) * (u P j * t P ^ (a : ℕ)))
        ≤ WithZero.exp (-(P₀ : Place k F).ord x) := by
    intro P hP
    have hne : (P₀ : Place k F) ≠ (P : Place k F) := fun h ↦ hP (Subtype.ext h.symm)
    refine valuation_sum_le ?_ ?_ ?_ _
    · exact (P₀ : Place k F).mem_integers_iff_ord_nonneg.mpr (hS _ P₀.2).le
    · exact (P₀ : Place k F).mem_integers_iff.mp
        ((P₀ : Place k F).mem_integers_iff_ord_nonneg.mpr
          (by rw [ht0 P (P₀ : Place k F) P₀.2 hne]))
    · intro j
      rw [(P₀ : Place k F).valuation_eq_exp_neg_ord (hune P j),
        huord P j (P₀ : Place k F) P₀.2 hne]
  have hsplit : (∑ a : Fin ((P₀ : Place k F).ord x).toNat,
      ∑ j : Fin (Module.finrank k (P₀ : Place k F).ResidueField),
        aeval x (q ⟨P₀, a, j⟩) * (u P₀ j * t P₀ ^ (a : ℕ)))
      = -∑ P ∈ Finset.univ.erase P₀, ∑ a : Fin ((P : Place k F).ord x).toNat,
          ∑ j : Fin (Module.finrank k (P : Place k F).ResidueField),
            aeval x (q ⟨P, a, j⟩) * (u P j * t P ^ (a : ℕ)) := by
    rw [eq_neg_iff_add_eq_zero, add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ P₀)]
    exact hsumF
  rw [hsplit, Valuation.map_neg] at hkey
  have hle : WithZero.exp (-((A : ℕ) : ℤ)) ≤ WithZero.exp (-(P₀ : Place k F).ord x) := by
    rw [← hkey]
    exact Valuation.map_sum_le _ fun P hP ↦ hother P (Finset.ne_of_mem_erase hP)
  have := WithZero.exp_le_exp.mp hle
  omega
private theorem sum_toNat_mul_finrank_le {x : F} [FiniteDimensional k⟮x⟯ F]
    {S : Finset (Place k F)} (hS : ∀ P ∈ S, 0 < P.ord x) :
    ∑ P ∈ S, (P.ord x).toNat * Module.finrank k P.ResidueField ≤ Module.finrank k⟮x⟯ F := by
  obtain ⟨b⟩ : Nonempty (∀ P : {P : Place k F // P ∈ S},
      Module.Basis (Fin (Module.finrank k (P : Place k F).ResidueField)) k
        (P : Place k F).ResidueField) :=
    ⟨fun P ↦
      let _ := (P : Place k F).finiteDimensional_residueField_of_ord_ne_zero
        (hS (P : Place k F) P.2).ne'
      Module.finBasis k _⟩
  choose t ht1 ht0 using fun P : {P : Place k F // P ∈ S} ↦
    (P : Place k F).exists_ord_eq_one_and_forall_mem_ord_eq_zero S
  choose u humem hures huord using fun (P : {P : Place k F // P ∈ S})
      (j : Fin (Module.finrank k (P : Place k F).ResidueField)) ↦
    (P : Place k F).exists_residue_eq_and_forall_mem_ord_eq S (b P j) (fun Q ↦ Q.ord x)
  have hlib : ∀ P : {P : Place k F // P ∈ S}, LinearIndependent k
      fun j ↦ IsLocalRing.residue (P : Place k F).integers ⟨u P j, humem P j⟩ := fun P ↦ by
    simpa only [hures P] using (b P).linearIndependent
  have key := linearIndependent_mul_pow_of_linearIndependent_residue hS ht1 ht0 humem huord hlib
  have hcard := key.fintype_card_le_finrank
  rw [Fintype.card_sigma] at hcard
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  rwa [Finset.sum_coe_sort S
    (fun P ↦ (P.ord x).toNat * Module.finrank k P.ResidueField)] at hcard
theorem sum_ord_mul_degree_le_finrank {x : F} [FiniteDimensional k⟮x⟯ F]
    {S : Finset (Place k F)} (hS : ∀ P ∈ S, 0 < P.ord x) :
    ∑ P ∈ S, P.ord x * (P.degree : ℤ) ≤ (Module.finrank k⟮x⟯ F : ℤ) := by
  have key := sum_toNat_mul_finrank_le hS
  calc ∑ P ∈ S, P.ord x * (P.degree : ℤ)
      = ((∑ P ∈ S, (P.ord x).toNat * Module.finrank k P.ResidueField : ℕ) : ℤ) := by
        push_cast
        exact Finset.sum_congr rfl fun P hP ↦ by
          rw [Int.toNat_of_nonneg (hS P hP).le, P.degree_eq_finrank]
    _ ≤ (Module.finrank k⟮x⟯ F : ℤ) := by exact_mod_cast key
theorem card_le_finrank_of_forall_ord_pos {x : F} [FiniteDimensional k⟮x⟯ F]
    {S : Finset (Place k F)} (hS : ∀ P ∈ S, 0 < P.ord x) :
    S.card ≤ Module.finrank k⟮x⟯ F := by
  have key := sum_ord_mul_degree_le_finrank hS
  have hlow : (S.card : ℤ) ≤ ∑ P ∈ S, P.ord x * (P.degree : ℤ) := by
    have hcard : (S.card : ℤ) = ∑ _P ∈ S, (1 : ℤ) := by simp
    rw [hcard]
    refine Finset.sum_le_sum fun P hP ↦ ?_
    let _ := P.finiteDimensional_residueField_of_ord_ne_zero (x := x) (hS P hP).ne'
    have h1 : 1 ≤ P.degree := P.one_le_degree
    have h2 : 1 ≤ P.ord x := hS P hP
    exact one_le_mul_of_one_le_of_one_le h2 (by exact_mod_cast h1)
  omega
theorem finite_setOf_ord_pos_of_finiteDimensional {x : F} [FiniteDimensional k⟮x⟯ F] :
    {P : Place k F | 0 < P.ord x}.Finite := by
  rw [← Set.not_infinite]
  intro hinf
  obtain ⟨T, hTsub, hTcard⟩ := hinf.exists_subset_card_eq (Module.finrank k⟮x⟯ F + 1)
  have := card_le_finrank_of_forall_ord_pos (S := T) fun P hP ↦ hTsub hP
  omega
theorem finite_setOf_ord_pos (hF : IsFunctionField k F) (x : F) :
    {P : Place k F | 0 < P.ord x}.Finite := by
  by_cases hx : IsAlgebraic k x
  ·
    have hzeros : {P : Place k F | 0 < P.ord x} = ∅ := by
      ext P
      simp [P.ord_eq_zero_of_isAlgebraic hx]
    rw [hzeros]
    exact Set.finite_empty
  · let _ := hF.finiteDimensional_adjoin (y := x) hx
    exact finite_setOf_ord_pos_of_finiteDimensional (x := x)
theorem finite_setOf_ord_neg (hF : IsFunctionField k F) (x : F) :
    {P : Place k F | P.ord x < 0}.Finite := by
  refine (finite_setOf_ord_pos hF x⁻¹).subset fun P hP ↦ ?_
  simp only [Set.mem_ofPred_eq, P.ord_inv] at hP ⊢
  omega
theorem finite_setOf_ord_ne_zero (hF : IsFunctionField k F) (x : F) :
    {P : Place k F | P.ord x ≠ 0}.Finite := by
  refine ((finite_setOf_ord_pos hF x).union (finite_setOf_ord_neg hF x)).subset fun P hP ↦ ?_
  simp only [Set.mem_ofPred_eq] at hP
  rcases lt_or_gt_of_ne hP with h | h
  · exact Or.inr h
  · exact Or.inl h
end Place
end TauCeti
end
end
end

-- TauCeti.FieldTheory.FunctionField.Divisor.Principal
section
section
namespace TauCeti
open AlgebraicGeometry
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
namespace Place
noncomputable def orderSystem (hF : IsFunctionField k F) :
    WeilDivisor.OrderSystem (Place k F) (Additive Fˣ) where
  ord P := P.ordAddMonoidHom
  finite_support z := by
    refine (finite_setOf_ord_ne_zero hF ((Additive.toMul z : Fˣ) : F)).subset fun P hP => ?_
    have hz : P.ordAddMonoidHom z = P.ord ((Additive.toMul z : Fˣ) : F) := by
      simpa using ordAddMonoidHom_apply P (Additive.toMul z)
    simpa only [Function.mem_support, Set.mem_ofPred_eq, hz] using hP
@[simp]
theorem orderSystem_ord (hF : IsFunctionField k F) (P : Place k F) (z : Fˣ) :
    (orderSystem hF).ord P (Additive.ofMul z) = P.ord (z : F) := by
  rw [orderSystem, ordAddMonoidHom_apply]
end Place
namespace Divisor
noncomputable def principalHom (hF : IsFunctionField k F) :
    Additive Fˣ →+ Divisor k F :=
  (Place.orderSystem hF).principalHom
noncomputable def principal (hF : IsFunctionField k F) (z : Fˣ) : Divisor k F :=
  principalHom hF (Additive.ofMul z)
@[simp]
theorem principalHom_ofMul (hF : IsFunctionField k F) (z : Fˣ) :
    principalHom hF (Additive.ofMul z) = principal hF z := by
  rw [principal]
theorem principalHom_apply (hF : IsFunctionField k F) (z : Additive Fˣ) :
    principalHom hF z = principal hF (Additive.toMul z) := by
  rw [← principalHom_ofMul, ofMul_toMul]
@[simp]
theorem coeff_principal (hF : IsFunctionField k F) (z : Fˣ) (P : Place k F) :
    (principal hF z).coeff P = P.ord (z : F) := by
  rw [principal, principalHom, WeilDivisor.OrderSystem.principalHom_apply,
    WeilDivisor.OrderSystem.coeff_principalDivisor, Place.orderSystem_ord]
theorem mem_support_principal_iff (hF : IsFunctionField k F) {z : Fˣ} {P : Place k F} :
    P ∈ (principal hF z).support ↔ P.ord (z : F) ≠ 0 := by
  rw [WeilDivisor.mem_support_iff, coeff_principal]
@[simp]
theorem principal_one (hF : IsFunctionField k F) : principal hF (1 : Fˣ) = 0 :=
  map_zero (principalHom hF)
theorem principal_mul (hF : IsFunctionField k F) (y z : Fˣ) :
    principal hF (y * z) = principal hF y + principal hF z :=
  map_add (principalHom hF) (Additive.ofMul y) (Additive.ofMul z)
@[simp]
theorem principal_inv (hF : IsFunctionField k F) (z : Fˣ) :
    principal hF z⁻¹ = -principal hF z :=
  map_neg (principalHom hF) (Additive.ofMul z)
theorem principal_div (hF : IsFunctionField k F) (y z : Fˣ) :
    principal hF (y / z) = principal hF y - principal hF z :=
  map_sub (principalHom hF) (Additive.ofMul y) (Additive.ofMul z)
theorem principal_zpow (hF : IsFunctionField k F) (z : Fˣ) (n : ℤ) :
    principal hF (z ^ n) = n • principal hF z := by
  rw [principal, ofMul_zpow, map_zsmul, principalHom_ofMul]
theorem principalDivisor_eq (hF : IsFunctionField k F) (z : Additive Fˣ) :
    (Place.orderSystem hF).principalDivisor z = principal hF (Additive.toMul z) := by
  rw [principal, principalHom, WeilDivisor.OrderSystem.principalHom_apply, ofMul_toMul]
theorem mem_principalSubgroup_iff (hF : IsFunctionField k F) {D : Divisor k F} :
    D ∈ (Place.orderSystem hF).principalSubgroup ↔ ∃ z : Fˣ, principal hF z = D := by
  rw [WeilDivisor.OrderSystem.mem_principalSubgroup]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨Additive.toMul z, by rwa [← principalDivisor_eq]⟩
  · rintro ⟨z, hz⟩
    exact ⟨Additive.ofMul z, by rwa [principalDivisor_eq, toMul_ofMul]⟩
theorem divisorClass_eq_zero_iff (hF : IsFunctionField k F) {D : Divisor k F} :
    (Place.orderSystem hF).divisorClass D = 0 ↔ ∃ z : Fˣ, principal hF z = D := by
  rw [WeilDivisor.OrderSystem.divisorClass_eq_zero_iff, mem_principalSubgroup_iff hF]
theorem linearlyEquivalent_iff (hF : IsFunctionField k F) {A B : Divisor k F} :
    (Place.orderSystem hF).LinearlyEquivalent A B ↔ ∃ z : Fˣ, principal hF z = A - B := by
  rw [WeilDivisor.OrderSystem.linearlyEquivalent_iff, mem_principalSubgroup_iff hF]
theorem principal_eq_zero_of_isAlgebraic (hF : IsFunctionField k F) {z : Fˣ}
    (hz : IsAlgebraic k (z : F)) : principal hF z = 0 :=
  WeilDivisor.ext fun P => by
    rw [coeff_principal, P.ord_eq_zero_of_isAlgebraic hz, WeilDivisor.coeff_zero]
theorem principal_eq_zero_iff_mem_algebraicClosure (hF : IsFunctionField k F) (z : Fˣ) :
    principal hF z = 0 ↔ (z : F) ∈ algebraicClosure k F := by
  refine ⟨fun h => ?_, fun h => principal_eq_zero_of_isAlgebraic hF (mem_algebraicClosure_iff.mp h)⟩
  rw [Place.mem_algebraicClosure_iff_forall_mem_integers hF]
  intro P
  have hP : (principal hF z).coeff P = 0 := by rw [h, WeilDivisor.coeff_zero]
  rw [coeff_principal] at hP
  exact P.mem_integers_iff_ord_nonneg.mpr hP.ge
theorem principal_eq_zero_iff (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (z : Fˣ) : principal hF z = 0 ↔ ∃ c : k, algebraMap k F c = (z : F) := by
  rw [principal_eq_zero_iff_mem_algebraicClosure hF,
    algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mpr hex]
  simp [IntermediateField.mem_bot]
noncomputable def zeros (hF : IsFunctionField k F) (z : Fˣ) : Divisor k F :=
  (principal hF z)⁺
noncomputable def poles (hF : IsFunctionField k F) (z : Fˣ) : Divisor k F :=
  (principal hF z)⁻
@[simp]
theorem coeff_zeros (hF : IsFunctionField k F) (z : Fˣ) (P : Place k F) :
    (zeros hF z).coeff P = P.ord (z : F) ⊔ 0 := by
  rw [zeros, WeilDivisor.coeff_posPart, coeff_principal]
@[simp]
theorem coeff_poles (hF : IsFunctionField k F) (z : Fˣ) (P : Place k F) :
    (poles hF z).coeff P = -P.ord (z : F) ⊔ 0 := by
  rw [poles, WeilDivisor.coeff_negPart, coeff_principal]
theorem mem_support_zeros_iff (hF : IsFunctionField k F) {z : Fˣ} {P : Place k F} :
    P ∈ (zeros hF z).support ↔ 0 < P.ord (z : F) := by
  rw [WeilDivisor.mem_support_iff, coeff_zeros]
  omega
theorem mem_support_poles_iff (hF : IsFunctionField k F) {z : Fˣ} {P : Place k F} :
    P ∈ (poles hF z).support ↔ P.ord (z : F) < 0 := by
  rw [WeilDivisor.mem_support_iff, coeff_poles]
  omega
theorem coeff_poles_eq_zero_iff (hF : IsFunctionField k F) (z : Fˣ) (P : Place k F) :
    (poles hF z).coeff P = 0 ↔ (z : F) ∈ P.integers := by
  rw [coeff_poles, P.mem_integers_iff_ord_nonneg]
  omega
theorem valuation_eq_exp_coeff_poles_iff (hF : IsFunctionField k F) (z : Fˣ) (P : Place k F) :
    P.valuation (z : F) = WithZero.exp ((poles hF z).coeff P) ↔ (z : F)⁻¹ ∈ P.integers := by
  rw [← neg_neg ((poles hF z).coeff P), ← P.ord_eq_iff_valuation_eq_exp_neg z.ne_zero,
    coeff_poles, P.mem_integers_iff_ord_nonneg, P.ord_inv]
  omega
@[simp]
theorem isEffective_zeros (hF : IsFunctionField k F) (z : Fˣ) :
    WeilDivisor.IsEffective (zeros hF z) :=
  WeilDivisor.isEffective_posPart _
@[simp]
theorem isEffective_poles (hF : IsFunctionField k F) (z : Fˣ) :
    WeilDivisor.IsEffective (poles hF z) :=
  WeilDivisor.isEffective_negPart _
theorem zeros_sub_poles (hF : IsFunctionField k F) (z : Fˣ) :
    zeros hF z - poles hF z = principal hF z :=
  posPart_sub_negPart (principal hF z)
@[simp]
theorem poles_pow (hF : IsFunctionField k F) (z : Fˣ) (n : ℕ) :
    poles hF (z ^ n) = n • poles hF z :=
  WeilDivisor.ext fun P => by
    rw [coeff_poles, WeilDivisor.coeff_nsmul, coeff_poles, Units.val_pow_eq_pow_val, P.ord_pow]
    rcases le_total 0 (P.ord (z : F)) with h | h
    · rw [max_eq_right (by nlinarith), max_eq_right (by omega), mul_zero]
    · rw [max_eq_left (by nlinarith), max_eq_left (by omega), mul_neg]
theorem poles_eq_zeros_inv (hF : IsFunctionField k F) (z : Fˣ) :
    poles hF z = zeros hF z⁻¹ :=
  WeilDivisor.ext fun P => by rw [coeff_poles, coeff_zeros, Units.val_inv_eq_inv_val, P.ord_inv]
theorem poles_eq_natCast_zsmul_ofPoint_of_ord_eq_neg (hF : IsFunctionField k F) {z : Fˣ}
    {P : Place k F} {n : ℕ} (hP : P.ord (z : F) = -(n : ℤ))
    (hQ : ∀ Q : Place k F, Q ≠ P → 0 ≤ Q.ord (z : F)) :
    poles hF z = (n : ℤ) • WeilDivisor.ofPoint P := by
  apply WeilDivisor.ext
  intro Q
  rcases eq_or_ne Q P with rfl | hQP
  · rw [coeff_poles, hP, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one]
    omega
  · rw [coeff_poles, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hQP, mul_zero]
    have := hQ Q hQP
    omega
theorem exists_units_algebraMap_mul_of_principal_eq (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {y z : Fˣ}
    (h : principal hF y = principal hF z) :
    ∃ c : kˣ, (y : F) = algebraMap k F c * z := by
  have hdiv : principal hF (y / z) = 0 := by rw [principal_div, h, sub_self]
  obtain ⟨c₀, hc₀⟩ := (principal_eq_zero_iff hF hex (y / z)).1 hdiv
  have hc₀0 : c₀ ≠ 0 := by
    rintro rfl
    exact (Units.ne_zero (y / z)) (by rw [← hc₀, map_zero])
  refine ⟨Units.mk0 c₀ hc₀0, ?_⟩
  rw [Units.val_mk0, hc₀, Units.val_div_eq_div_val, div_mul_cancel₀]
  exact Units.ne_zero z
theorem exists_units_algebraMap_mul_of_principal_eq_of_isAlgClosed [IsAlgClosed k]
    (hF : IsFunctionField k F) {y z : Fˣ} (h : principal hF y = principal hF z) :
    ∃ c : kˣ, (y : F) = algebraMap k F c * z :=
  exists_units_algebraMap_mul_of_principal_eq hF
    (algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.1
      (IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k F))) h
theorem support_zeros_disjoint_poles (hF : IsFunctionField k F) (z : Fˣ) :
    Disjoint (zeros hF z).support (poles hF z).support :=
  WeilDivisor.support_posPart_disjoint_negPart _
end Divisor
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.Place.Map
section
section
namespace TauCeti.Place
universe u v v'
variable {k : Type u} {F : Type v} {F' : Type v'}
variable [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
def map (e : F ≃ₐ[k] F') (P : Place k F) : Place k F' where
  valuation := P.valuation.comap (e.symm : F' →+* F)
  valuation_surjective := fun y ↦ by
    obtain ⟨x, hx⟩ := P.valuation_surjective y
    exact ⟨e x, by simpa using hx⟩
  isTrivialOn :=
    { eq_one := fun c hc ↦ by
        rw [Valuation.comap_apply, RingHom.coe_coe, AlgEquiv.commutes]
        exact P.isTrivialOn.eq_one c hc }
variable (e : F ≃ₐ[k] F') (P : Place k F)
@[simp]
theorem valuation_map (x : F') : (P.map e).valuation x = P.valuation (e.symm x) := by rfl
theorem valuation_map_apply (x : F) : (P.map e).valuation (e x) = P.valuation x := by
  simp
@[simp]
theorem ord_map (x : F') : (P.map e).ord x = P.ord (e.symm x) := by
  rw [ord_def, ord_def, valuation_map]
theorem ord_map_apply (x : F) : (P.map e).ord (e x) = P.ord x := by
  simp
theorem mem_integers_map_iff {x : F'} : x ∈ (P.map e).integers ↔ e.symm x ∈ P.integers := by
  simp
@[simp]
theorem map_refl : P.map AlgEquiv.refl = P :=
  Place.ext (Valuation.ext fun _ ↦ rfl)
@[simp]
theorem map_map {F'' : Type*} [Field F''] [Algebra k F''] (e' : F' ≃ₐ[k] F'') :
    (P.map e).map e' = P.map (e.trans e') :=
  Place.ext (Valuation.ext fun _ ↦ rfl)
theorem map_symm_map : (P.map e).map e.symm = P := by
  rw [map_map, AlgEquiv.self_trans_symm, map_refl]
theorem map_map_symm (Q : Place k F') : (Q.map e.symm).map e = Q := by
  rw [map_map, AlgEquiv.symm_trans_self, map_refl]
def mapEquiv : Place k F ≃ Place k F' where
  toFun := map e
  invFun := map e.symm
  left_inv := map_symm_map e
  right_inv := map_map_symm e
@[simp]
theorem mapEquiv_apply : mapEquiv e P = P.map e := by rfl
@[simp]
theorem mapEquiv_symm_apply (Q : Place k F') : (mapEquiv e).symm Q = Q.map e.symm := by rfl
def integersEquivMap : P.integers ≃+* (P.map e).integers where
  toFun x := ⟨e x, (mem_integers_map_iff e P).mpr (by simp)⟩
  invFun y := ⟨e.symm y, (mem_integers_map_iff e P).mp y.2⟩
  left_inv _ := Subtype.ext (by simp)
  right_inv _ := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)
@[simp]
theorem coe_integersEquivMap (x : P.integers) :
    ((integersEquivMap e P x : (P.map e).integers) : F') = e (x : F) := by rfl
@[simp]
theorem coe_integersEquivMap_symm (y : (P.map e).integers) :
    (((integersEquivMap e P).symm y : P.integers) : F) = e.symm (y : F') := by rfl
@[simp]
theorem integersEquivMap_algebraMap (c : k) :
    integersEquivMap e P (algebraMap k P.integers c) = algebraMap k (P.map e).integers c :=
  Subtype.ext (by simp)
noncomputable def residueFieldEquivMap : P.ResidueField ≃ₐ[k] (P.map e).ResidueField :=
  AlgEquiv.ofRingEquiv (f := IsLocalRing.ResidueField.mapEquiv (integersEquivMap e P)) fun c ↦ by
    simp only [IsScalarTower.algebraMap_apply k P.integers P.ResidueField,
      IsScalarTower.algebraMap_apply k (P.map e).integers (P.map e).ResidueField,
      IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.ResidueField.mapEquiv_apply,
      IsLocalRing.ResidueField.map_residue, RingHom.coe_coe, integersEquivMap_algebraMap]
@[simp]
theorem residueFieldEquivMap_residue (x : P.integers) :
    residueFieldEquivMap e P (IsLocalRing.residue P.integers x) =
      IsLocalRing.residue (P.map e).integers (integersEquivMap e P x) := by
  simp only [residueFieldEquivMap, AlgEquiv.ofRingEquiv_apply,
    IsLocalRing.ResidueField.mapEquiv_apply, IsLocalRing.ResidueField.map_residue, RingHom.coe_coe]
@[simp]
theorem degree_map : (P.map e).degree = P.degree := by
  rw [degree_eq_finrank, degree_eq_finrank]
  exact (residueFieldEquivMap e P).toLinearEquiv.finrank_eq.symm
end TauCeti.Place
end
end

-- TauCeti.FieldTheory.FunctionField.Place.Equiv
section
section
namespace TauCeti.Place
variable {k k' L L' : Type*} [Field k] [Field k'] [Field L] [Field L']
  [Algebra k L] [Algebra k' L']
noncomputable def equivOfRingEquiv (σ : k ≃+* k') (τ : L ≃+* L')
    (h : ∀ c, τ (algebraMap k L c) = algebraMap k' L' (σ c)) :
    Place k L ≃ Place k' L' where
  toFun P :=
    { valuation := P.valuation.comap τ.symm.toRingHom
      valuation_surjective := P.valuation_surjective.comp τ.symm.surjective
      isTrivialOn := ⟨fun c hc ↦ by
        have h' : τ.symm (algebraMap k' L' c) = algebraMap k L (σ.symm c) := by
          apply τ.injective
          simp [h]
        rw [Valuation.comap_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, h']
        exact P.isTrivialOn.eq_one (σ.symm c) (by simpa using hc)⟩ }
  invFun Q :=
    { valuation := Q.valuation.comap τ.toRingHom
      valuation_surjective := Q.valuation_surjective.comp τ.surjective
      isTrivialOn := ⟨fun c hc ↦ by
        rw [Valuation.comap_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, h]
        exact Q.isTrivialOn.eq_one (σ c) (by simpa using hc)⟩ }
  left_inv P := Place.ext (Valuation.ext fun z ↦ by simp)
  right_inv Q := Place.ext (Valuation.ext fun z ↦ by simp)
variable (σ : k ≃+* k') (τ : L ≃+* L')
  (h : ∀ c, τ (algebraMap k L c) = algebraMap k' L' (σ c))
@[simp]
theorem valuation_equivOfRingEquiv (P : Place k L) (z : L') :
    (equivOfRingEquiv σ τ h P).valuation z = P.valuation (τ.symm z) := (rfl)
@[simp]
theorem ord_equivOfRingEquiv (P : Place k L) (z : L') :
    (equivOfRingEquiv σ τ h P).ord z = P.ord (τ.symm z) := by
  rw [ord_def, ord_def, valuation_equivOfRingEquiv]
@[simp]
theorem valuation_equivOfRingEquiv_symm (Q : Place k' L') (z : L) :
    ((equivOfRingEquiv σ τ h).symm Q).valuation z = Q.valuation (τ z) := (rfl)
theorem map_eq_equivOfRingEquiv {F F' : Type*} [Field F] [Field F'] [Algebra k F] [Algebra k F']
    (e : F ≃ₐ[k] F') (P : Place k F) :
    P.map e = equivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv (fun c ↦ by simp) P :=
  Place.ext (Valuation.ext fun _ ↦ rfl)
theorem mapEquiv_eq_equivOfRingEquiv {F F' : Type*} [Field F] [Field F'] [Algebra k F]
    [Algebra k F'] (e : F ≃ₐ[k] F') :
    mapEquiv e = equivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv (fun c ↦ by simp) :=
  Equiv.ext fun P ↦ (mapEquiv_apply e P).trans (map_eq_equivOfRingEquiv e P)
noncomputable def integersEquivOfRingEquiv (P : Place k L) :
    P.integers ≃+* (equivOfRingEquiv σ τ h P).integers where
  toFun x := ⟨τ x, by
    rw [mem_integers_iff, valuation_equivOfRingEquiv, τ.symm_apply_apply]
    exact P.mem_integers_iff.mp x.2⟩
  invFun y := ⟨τ.symm y, by
    exact P.mem_integers_iff.mpr
      ((equivOfRingEquiv σ τ h P).mem_integers_iff.mp y.2)⟩
  left_inv x := Subtype.ext (by simp)
  right_inv y := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (map_mul τ _ _)
  map_add' x y := Subtype.ext (map_add τ _ _)
@[simp]
theorem coe_integersEquivOfRingEquiv (P : Place k L) (x : P.integers) :
    ((integersEquivOfRingEquiv σ τ h P x : (equivOfRingEquiv σ τ h P).integers) : L') =
      τ (x : L) := (rfl)
@[simp]
theorem degree_equivOfRingEquiv (P : Place k L) :
    (equivOfRingEquiv σ τ h P).degree = P.degree := by
  rw [degree_eq_finrank, degree_eq_finrank]
  symm
  refine Algebra.finrank_eq_of_equiv_equiv σ
    (IsLocalRing.ResidueField.mapEquiv (integersEquivOfRingEquiv σ τ h P))
    (RingHom.ext fun c ↦ ?_)
  have hc : integersEquivOfRingEquiv σ τ h P (algebraMap k P.integers c) =
      algebraMap k' (equivOfRingEquiv σ τ h P).integers (σ c) :=
    Subtype.ext (by simp [h])
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    IsLocalRing.ResidueField.mapEquiv_apply,
    IsScalarTower.algebraMap_apply k P.integers P.ResidueField,
    IsScalarTower.algebraMap_apply k' (equivOfRingEquiv σ τ h P).integers
      (equivOfRingEquiv σ τ h P).ResidueField,
    IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.ResidueField.map_residue, hc]
end TauCeti.Place
end
end

-- TauCeti.LinearAlgebra.Dimension.Tower
section
section
universe u v
namespace TauCeti
theorem rank_quotient_submoduleOf_tower {R : Type v} {M : Type u} [Ring R] [AddCommGroup M]
    [Module R M] [HasRankNullity.{u} R] {p q r : Submodule R M} (hpq : p ≤ q) (hqr : q ≤ r) :
    Module.rank R (↥r ⧸ p.submoduleOf r) =
      Module.rank R (↥q ⧸ p.submoduleOf q) + Module.rank R (↥r ⧸ q.submoduleOf r) := by
  have hp : (p.submoduleOf q).map (Submodule.inclusion hqr) = p.submoduleOf r := by
    ext ⟨x, hx⟩
    simpa [Submodule.submoduleOf, Subtype.ext_iff] using fun h => hpq h
  rw [← hp, LinearMap.rank_quot_submodule_map_eq, add_comm]
  congr 1
  · refine (Submodule.Quotient.equiv _ _
      (LinearEquiv.ofInjective _ (Submodule.inclusion_injective hqr)) ?_).rank_eq.symm
    exact congrArg (Submodule.map · _) (by ext; simp)
  · rw [Submodule.range_inclusion, Submodule.submoduleOf]
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.Place.Filtration
section
section
open scoped WithZero
namespace TauCeti
namespace Place
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
noncomputable def filtration (P : Place k F) (a : ℤ) : Submodule k F :=
  letI : Algebra k P.valuation.integer :=
    ((algebraMap k F).codRestrict P.valuation.integer
      (Valuation.IsTrivialOn.valuation_algebraMap_le_one P.valuation)).toAlgebra
  letI : IsScalarTower k P.valuation.integer F := .of_algebraMap_eq fun _ ↦ rfl
  (P.valuation.leSubmodule (WithZero.exp (-a))).restrictScalars k
variable (P : Place k F)
@[simp]
theorem mem_filtration_iff {a : ℤ} {z : F} :
    z ∈ P.filtration a ↔ P.valuation z ≤ WithZero.exp (-a) :=
  (Iff.rfl)
theorem mem_filtration_iff_le_ord {a : ℤ} {z : F} (hz : z ≠ 0) :
    z ∈ P.filtration a ↔ a ≤ P.ord z := by
  rw [mem_filtration_iff, P.valuation_eq_exp_neg_ord hz, WithZero.exp_le_exp]
  omega
theorem mem_filtration_zero_iff {z : F} : z ∈ P.filtration 0 ↔ z ∈ P.integers := by
  simp [mem_integers_iff]
theorem mem_filtration_one_iff {z : F} : z ∈ P.filtration 1 ↔ P.valuation z < 1 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [P.mem_filtration_iff_le_ord hz, P.valuation_lt_one_iff_ord_pos hz]
    omega
@[simp]
theorem mem_maximalIdeal_pow_iff_coe_mem_filtration (n : ℕ) (x : P.integers) :
    x ∈ IsLocalRing.maximalIdeal P.integers ^ n ↔ (x : F) ∈ P.filtration n := by
  have hint : P.valuation.Integers P.integers :=
    P.integers_def ▸ Valuation.valuationSubring.integers P.valuation
  obtain ⟨π, hπirr⟩ := IsDiscreteValuationRing.exists_irreducible P.integers
  let e : P.integers ≃+* P.valuation.valuationSubring :=
    RingEquiv.subringCongr (congrArg ValuationSubring.toSubring P.integers_def)
  have heπirr : Irreducible (e π) := hπirr.map e
  have hπuni : P.valuation.IsUniformizer (e π : F) :=
    Valuation.isUniformizer_of_maximalIdeal_eq_span P.valuation heπirr.maximalIdeal_eq
  have heπ : ((e π : P.valuation.valuationSubring) : F) = (π : F) :=
    RingEquiv.coe_subringCongr_apply _ π
  have hπ : P.valuation (algebraMap P.integers F π) = WithZero.exp (-1 : ℤ) := by
    rw [ValuationSubring.algebraMap_apply, ← heπ]
    simpa [Valuation.IsUniformizer.iff, P.generator_eq_exp_neg_one] using hπuni
  have hpow : x ∈ IsLocalRing.maximalIdeal P.integers ^ n ↔
      P.valuation (algebraMap P.integers F x) ≤
        P.valuation (algebraMap P.integers F π) ^ n :=
    Set.ext_iff.mp (hint.maximalIdeal_pow_eq_setOfPred_le_v_algebraMap_pow hπirr n) x
  rw [hpow, P.mem_filtration_iff, ValuationSubring.algebraMap_apply]
  simp only [hπ, ← WithZero.exp_nsmul]
  norm_num
theorem residue_eq_iff_sub_mem_filtration_one {y z : P.integers} :
    IsLocalRing.residue P.integers y = IsLocalRing.residue P.integers z ↔
      (y : F) - (z : F) ∈ P.filtration 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    mem_maximalIdeal_iff_valuation_lt_one, ← mem_filtration_one_iff,
    show ((y - z : P.integers) : F) = (y : F) - (z : F) from rfl]
theorem filtration_antitone : Antitone P.filtration := fun a b hab z hz ↦
  P.mem_filtration_iff.mpr
    ((P.mem_filtration_iff.mp hz).trans (WithZero.exp_le_exp.mpr (by omega)))
theorem mul_mem_filtration {a b : ℤ} {z w : F} (hz : z ∈ P.filtration a)
    (hw : w ∈ P.filtration b) : z * w ∈ P.filtration (a + b) := by
  rw [mem_filtration_iff, map_mul, neg_add, WithZero.exp_add]
  exact mul_le_mul' (P.mem_filtration_iff.mp hz) (P.mem_filtration_iff.mp hw)
theorem prod_mem_filtration {ι : Type*} (s : Finset ι) {a : ι → ℤ} {z : ι → F}
    (hz : ∀ i ∈ s, z i ∈ P.filtration (a i)) : ∏ i ∈ s, z i ∈ P.filtration (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact P.mul_mem_filtration (hz j (Finset.mem_insert_self j s))
      (ih fun i hi ↦ hz i (Finset.mem_insert_of_mem hi))
theorem pow_sub_one_mem_filtration {a : ℤ} {u : F} (hu : u ∈ P.integers)
    (h : u - 1 ∈ P.filtration a) (n : ℕ) : u ^ n - 1 ∈ P.filtration a := by
  induction n with
  | zero =>
    rw [pow_zero, sub_self]
    exact Submodule.zero_mem (P.filtration a)
  | succ n ih =>
    rw [show u ^ (n + 1) - 1 = u * (u ^ n - 1) + (u - 1) by ring]
    refine Submodule.add_mem _ ?_ h
    simpa using P.mul_mem_filtration (P.mem_filtration_zero_iff.mpr hu) ih
theorem mem_filtration_ord (z : F) : z ∈ P.filtration (P.ord z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · exact (P.mem_filtration_iff_le_ord hz).mpr le_rfl
section Residue
variable {P} {a : ℤ} {s : F}
theorem mul_mem_integers_of_mem_filtration (hs : P.ord s = -a) {z : F}
    (hz : z ∈ P.filtration a) : s * z ∈ P.integers := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  rw [P.mem_integers_iff_ord_nonneg, P.ord_mul hs0 hz0, hs]
  have := (P.mem_filtration_iff_le_ord hz0).mp hz
  omega
noncomputable def filtrationResidue (hs : P.ord s = -a) :
    P.filtration a →ₗ[k] P.ResidueField where
  toFun z := IsScalarTower.toAlgHom k P.integers P.ResidueField
    ⟨s * (z : F), mul_mem_integers_of_mem_filtration hs z.2⟩
  map_add' z w := by
    rw [← map_add]
    exact congrArg _ (Subtype.ext (by push_cast; ring))
  map_smul' c z := by
    rw [RingHom.id_apply, ← map_smul]
    exact congrArg _ (Subtype.ext (by push_cast [Algebra.smul_def]; rw [coe_algebraMap_constants]; ring))
@[simp]
theorem filtrationResidue_apply (hs : P.ord s = -a) (z : P.filtration a) :
    filtrationResidue hs z =
      IsLocalRing.residue P.integers ⟨s * (z : F), mul_mem_integers_of_mem_filtration hs z.2⟩ :=
  (rfl)
theorem filtrationResidue_eq_zero_iff (hs : P.ord s = -a) (hs0 : s ≠ 0) (z : P.filtration a) :
    filtrationResidue hs z = 0 ↔ (z : F) ∈ P.filtration (a + 1) := by
  rw [filtrationResidue_apply]
  rcases eq_or_ne (z : F) 0 with hz0 | hz0
  · have h0 : (⟨s * (z : F), mul_mem_integers_of_mem_filtration hs z.2⟩ : P.integers) = 0 :=
      Subtype.ext (by simp [hz0])
    rw [h0, map_zero, hz0]
    simp
  · rw [P.residue_eq_zero_iff_ord_pos (mul_ne_zero hs0 hz0), P.ord_mul hs0 hz0, hs,
      P.mem_filtration_iff_le_ord hz0]
    omega
theorem ker_filtrationResidue (hs : P.ord s = -a) (hs0 : s ≠ 0) :
    LinearMap.ker (filtrationResidue hs) =
      (P.filtration (a + 1)).submoduleOf (P.filtration a) := by
  have hmem : ∀ w : P.filtration a,
      w ∈ (P.filtration (a + 1)).submoduleOf (P.filtration a) ↔ (w : F) ∈ P.filtration (a + 1) :=
    fun _ ↦ Submodule.mem_comap
  ext z
  rw [LinearMap.mem_ker, hmem, filtrationResidue_eq_zero_iff hs hs0]
theorem filtrationResidue_surjective (hs : P.ord s = -a) (hs0 : s ≠ 0) :
    Function.Surjective (filtrationResidue hs) := by
  intro ξ
  obtain ⟨u, rfl⟩ := IsLocalRing.residue_surjective (R := P.integers) ξ
  have hu : s⁻¹ * (u : F) ∈ P.filtration a := by
    rcases eq_or_ne (u : F) 0 with hu0 | hu0
    · simp [hu0]
    · rw [P.mem_filtration_iff_le_ord (mul_ne_zero (inv_ne_zero hs0) hu0),
        P.ord_mul (inv_ne_zero hs0) hu0, P.ord_inv, hs]
      have := P.mem_integers_iff_ord_nonneg.mp u.2
      omega
  refine ⟨⟨s⁻¹ * (u : F), hu⟩, ?_⟩
  rw [filtrationResidue_apply]
  exact congrArg _ (Subtype.ext (by field_simp))
noncomputable def filtrationQuotientEquivResidueField (hs : P.ord s = -a) (hs0 : s ≠ 0) :
    (↥(P.filtration a) ⧸ (P.filtration (a + 1)).submoduleOf (P.filtration a)) ≃ₗ[k]
      P.ResidueField :=
  (Submodule.quotEquivOfEq _ _ (ker_filtrationResidue hs hs0).symm).trans
    ((filtrationResidue hs).quotKerEquivOfSurjective (filtrationResidue_surjective hs hs0))
@[simp]
theorem filtrationQuotientEquivResidueField_apply_mk (hs : P.ord s = -a) (hs0 : s ≠ 0)
    (z : P.filtration a) :
    filtrationQuotientEquivResidueField hs hs0 (Submodule.Quotient.mk z) =
      IsLocalRing.residue P.integers ⟨s * (z : F), mul_mem_integers_of_mem_filtration hs z.2⟩ := by
  simp [filtrationQuotientEquivResidueField]
end Residue
theorem rank_quotient_filtration_add_one (a : ℤ) :
    Module.rank k (↥(P.filtration a) ⧸ (P.filtration (a + 1)).submoduleOf (P.filtration a)) =
      Module.rank k P.ResidueField := by
  obtain ⟨s, hs0, hs⟩ := P.exists_ne_zero_ord_eq (-a)
  exact (filtrationQuotientEquivResidueField hs hs0).rank_eq
private lemma rank_quotient_filtration_congr (P : Place k F) {a b b' : ℤ} (h : b = b') :
    Module.rank k (↥(P.filtration a) ⧸ (P.filtration b).submoduleOf (P.filtration a)) =
      Module.rank k (↥(P.filtration a) ⧸ (P.filtration b').submoduleOf (P.filtration a)) := by
  subst h
  rfl
theorem rank_quotient_filtration_add (a : ℤ) (n : ℕ) :
    Module.rank k (↥(P.filtration a) ⧸ (P.filtration (a + n)).submoduleOf (P.filtration a)) =
      n * Module.rank k P.ResidueField := by
  induction n with
  | zero =>
    have : (P.filtration a).submoduleOf (P.filtration a) = ⊤ := Submodule.submoduleOf_self _
    simp [this]
  | succ n ih =>
    have hcast : a + ((n + 1 : ℕ) : ℤ) = a + n + 1 := by push_cast; ring
    have hpq : P.filtration (a + n + 1) ≤ P.filtration (a + n) := P.filtration_antitone (by omega)
    have hqr : P.filtration (a + n) ≤ P.filtration a := P.filtration_antitone (by omega)
    rw [rank_quotient_filtration_congr P hcast, rank_quotient_submoduleOf_tower hpq hqr,
      rank_quotient_filtration_add_one, ih]
    push_cast
    ring
theorem finrank_quotient_filtration_add (a : ℤ) (n : ℕ) :
    Module.finrank k (↥(P.filtration a) ⧸ (P.filtration (a + n)).submoduleOf (P.filtration a)) =
      n * P.degree := by
  rw [Module.finrank, rank_quotient_filtration_add, Cardinal.toNat_mul, Cardinal.toNat_natCast,
    degree_eq_finrank, Module.finrank]
theorem finrank_quotient_filtration {a b : ℤ} (hab : a ≤ b) :
    (Module.finrank k (↥(P.filtration a) ⧸ (P.filtration b).submoduleOf (P.filtration a)) : ℤ) =
      (b - a) * P.degree := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
  rw [finrank_quotient_filtration_add]
  push_cast
  ring
theorem finiteDimensional_quotient_filtration [Module.Finite k P.ResidueField] (a b : ℤ) :
    FiniteDimensional k
      (↥(P.filtration a) ⧸ (P.filtration b).submoduleOf (P.filtration a)) := by
  rcases le_or_gt a b with hab | hab
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
    refine Module.rank_lt_aleph0_iff.mp ?_
    rw [rank_quotient_filtration_add]
    exact Cardinal.mul_lt_aleph0 Cardinal.natCast_lt_aleph0
      (Module.rank_lt_aleph0_iff.mpr ‹Module.Finite k P.ResidueField›)
  · have : (P.filtration b).submoduleOf (P.filtration a) = ⊤ :=
      Submodule.submoduleOf_eq_top.mpr (P.filtration_antitone hab.le)
    rw [this]
    infer_instance
section Equiv
variable {k' F' : Type*} [Field k'] [Field F'] [Algebra k' F'] (σ : k ≃+* k') (τ : F ≃+* F')
  (h : ∀ c, τ (algebraMap k F c) = algebraMap k' F' (σ c))
theorem apply_mem_filtration_equivOfRingEquiv_iff {m : ℤ} {z : F} :
    τ z ∈ (equivOfRingEquiv σ τ h P).filtration m ↔ z ∈ P.filtration m := by
  simp only [mem_filtration_iff, valuation_equivOfRingEquiv, RingEquiv.symm_apply_apply]
end Equiv
end Place
end TauCeti
end
end
