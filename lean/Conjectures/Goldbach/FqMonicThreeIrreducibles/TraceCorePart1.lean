import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.RingTheory.Polynomial.Basic

section

/-! Trace, minimal-polynomial powers, and the exact size of a prescribed first-coefficient fiber. -/
namespace FqMonicThree.TracePolynomial

open Polynomial Module IntermediateField
open scoped BigOperators

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- The exponent of the minimal polynomial occurring at extension degree `[L : K]`. -/
theorem relativeDegree_eq_div (x : L) :
    finrank K⟮x⟯ L = finrank K L / (minpoly K x).natDegree := by
  have hx : IsIntegral K x := IsIntegral.of_finite K x
  have h := Module.finrank_mul_finrank K K⟮x⟯ L
  rw [IntermediateField.adjoin.finrank hx] at h
  rw [← h, Nat.mul_div_cancel_left _ (minpoly.natDegree_pos hx)]

/-- The *whole* prime power has the prescribed first coefficient, not just its base prime. -/
theorem nextCoeff_minpolyPow (x : L) :
    ((minpoly K x) ^ (finrank K L / (minpoly K x).natDegree)).nextCoeff =
      -Algebra.trace K L x := by
  rw [(minpoly.monic (IsIntegral.of_finite K x)).nextCoeff_pow,
    trace_eq_finrank_mul_minpoly_nextCoeff K x, relativeDegree_eq_div K L x,
    nsmul_eq_mul, mul_neg, neg_neg]

/-- For a full-degree element no multiplicity appears. -/
theorem nextCoeff_minpoly_of_fullDegree (x : L) (hx : (minpoly K x).natDegree = finrank K L) :
    (minpoly K x).coeff (finrank K L - 1) = -Algebra.trace K L x := by
  have hpos := minpoly.natDegree_pos (IsIntegral.of_finite K x)
  have h := nextCoeff_minpolyPow K L x
  rw [← hx, Nat.div_self hpos, pow_one, Polynomial.nextCoeff_of_natDegree_pos hpos, hx] at h
  exact h

/-- A minimum-polynomial level in a normal, separable extension is the full root set. -/
theorem natCard_minpoly_fiber [Normal K L] [Algebra.IsSeparable K L] (x : L) :
    Nat.card {y : L // minpoly K y = minpoly K x} = (minpoly K x).natDegree := by
  classical
  have hx : IsIntegral K x := IsIntegral.of_finite K x
  have hs : {y : L | minpoly K y = minpoly K x} = (minpoly K x).rootSet L := by
    ext y
    change minpoly K y = minpoly K x ↔ y ∈ (minpoly K x).rootSet L
    rw [eq_comm, minpoly.eq_iff_aeval_minpoly_eq_zero hx, Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hx)]
  change Nat.card (↑{y : L | minpoly K y = minpoly K x}) = _
  rw [hs, Nat.card_eq_fintype_card]
  exact Polynomial.card_rootSet_eq_natDegree (Algebra.IsSeparable.isSeparable K x)
    ((inferInstance : Normal K L).splits x)

/-- Exact trace-fiber cardinality, valid even when the characteristic divides `[L : K]`. -/
theorem natCard_trace_fiber [Algebra.IsSeparable K L] (t : K) :
    Nat.card {x : L // Algebra.trace K L x = t} = Nat.card K ^ (finrank K L - 1) := by
  classical
  let f := Algebra.trace K L
  obtain ⟨v, hv⟩ := Algebra.trace_surjective K L t
  change f v = t at hv
  let e : {x : L // f x = t} ≃ f.ker := {
    toFun := fun x => ⟨x.val - v, by rw [LinearMap.mem_ker, map_sub, x.property, hv, sub_self]⟩
    invFun := fun u => ⟨u.val + v, by rw [map_add, LinearMap.mem_ker.mp u.property, hv, zero_add]⟩
    left_inv := fun x => Subtype.ext (sub_add_cancel x.val v)
    right_inv := fun u => Subtype.ext (add_sub_cancel_right u.val v) }
  have hr : f.range = ⊤ := LinearMap.range_eq_top.mpr (Algebra.trace_surjective K L)
  have hd := f.finrank_range_add_finrank_ker
  rw [hr, finrank_top, Module.finrank_self] at hd
  have hk : finrank K f.ker = finrank K L - 1 := by omega
  change Nat.card {x : L // f x = t} = _
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := K), hk]

end FqMonicThree.TracePolynomial

end

section

/-! Weighted first-coefficient counting for the irreducible bases of degree-n prime powers. -/
namespace FqMonicThree.TracePolynomial

open Polynomial Module
open scoped BigOperators Classical

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

theorem trace_eq_of_minpoly_eq {x y : L} (h : minpoly K x = minpoly K y) :
    Algebra.trace K L x = Algebra.trace K L y := by
  have hx := nextCoeff_minpolyPow K L x
  have hy := nextCoeff_minpolyPow K L y
  rw [h] at hx
  exact neg_injective (hx.symm.trans hy)

noncomputable def traceElements [Fintype L] (t : K) : Finset L := by
  classical exact Finset.univ.filter fun x => Algebra.trace K L x = t

noncomputable def flaggedMinpolys [Fintype L] (t : K) : Finset K[X] := by
  classical exact (traceElements K L t).image (minpoly K)

noncomputable def attainedMinpolys [Fintype L] : Finset K[X] := by
  classical exact (Finset.univ : Finset L).image (minpoly K)

theorem trace_flagged_total [Fintype L] [Normal K L] [Algebra.IsSeparable K L] (t : K) :
    ∑ p ∈ flaggedMinpolys K L t, p.natDegree = Nat.card K ^ (finrank K L - 1) := by
  classical
  let S := traceElements K L t
  have hf : ∀ p ∈ S.image (minpoly K),
      (S.filter (fun y => minpoly K y = p)).card = p.natDegree := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    have hxt : Algebra.trace K L x = t := (Finset.mem_filter.mp hx).2
    have hs : S.filter (fun y => minpoly K y = minpoly K x) =
        Finset.univ.filter (fun y => minpoly K y = minpoly K x) := by
      ext y
      simp only [S, traceElements, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨And.right, fun hh => ⟨(trace_eq_of_minpoly_eq K L hh).trans hxt, hh⟩⟩
    rw [hs]
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using natCard_minpoly_fiber K L x
  calc
    ∑ p ∈ flaggedMinpolys K L t, p.natDegree =
        ∑ p ∈ S.image (minpoly K), (S.filter (fun y => minpoly K y = p)).card :=
      Finset.sum_congr rfl (fun p hp => (hf p hp).symm)
    _ = S.card := (Finset.card_eq_sum_card_image (minpoly K) S).symm
    _ = _ := by
      change (Finset.univ.filter (fun x => Algebra.trace K L x = t)).card = _
      simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using natCard_trace_fiber K L t

theorem flagged_eq_filter [Fintype L] (c : K) :
    flaggedMinpolys K L (-c) = (attainedMinpolys K L).filter
      (fun p => (p ^ (finrank K L / p.natDegree)).nextCoeff = c) := by
  classical
  ext p
  simp only [flaggedMinpolys, attainedMinpolys, traceElements, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, by rw [nextCoeff_minpolyPow K L x, hx, neg_neg]⟩
  · rintro ⟨⟨x, rfl⟩, hx⟩
    rw [nextCoeff_minpolyPow K L x] at hx
    exact ⟨x, neg_eq_iff_eq_neg.mp hx, rfl⟩

/-- The prime-power first-coefficient mass is exactly q^(n-1), including when char K divides n. -/
theorem fixed_nextCoeff_mass [Fintype L] [Normal K L] [Algebra.IsSeparable K L] (c : K) :
    ∑ p ∈ (attainedMinpolys K L).filter
        (fun p => (p ^ (finrank K L / p.natDegree)).nextCoeff = c), p.natDegree =
      Nat.card K ^ (finrank K L - 1) := by
  classical
  rw [← flagged_eq_filter K L c, trace_flagged_total]

end FqMonicThree.TracePolynomial

end

section

/-! Intrinsic support of the trace calculation, and the exact flagged von Mangoldt mass. -/
namespace FqMonicThree.TracePolynomial

open Polynomial Module
open scoped BigOperators Classical

theorem mem_attainedMinpolys_iff (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Finite K] [Fintype L] (f : K[X]) :
    f ∈ attainedMinpolys K L ↔
      f.Monic ∧ Irreducible f ∧ f.natDegree ∣ finrank K L := by
  classical
  simp only [attainedMinpolys, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩
    have hx := IsIntegral.of_finite K x
    exact ⟨minpoly.monic hx, minpoly.irreducible hx, minpoly.degree_dvd hx⟩
  · rintro ⟨hm, hi, hd⟩
    have hdv := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd
    rw [← Module.natCard_eq_pow_finrank (K := K) (V := L), Nat.card_eq_fintype_card] at hdv
    have hs := (FiniteField.isSplittingField_sub L K).splits.of_dvd
      (Polynomial.map_ne_zero (X_pow_sub_X_ne_zero Fintype.one_lt_card))
      (Polynomial.map_dvd (algebraMap K L) hdv)
    have hdeg : (f.map (algebraMap K L)).degree ≠ 0 := by
      rw [Polynomial.degree_map]
      exact hi.degree_pos.ne'
    obtain ⟨x, hx⟩ := hs.exists_eval_eq_zero hdeg
    rw [Polynomial.eval_map_algebraMap] at hx
    exact ⟨x, (minpoly.eq_of_irreducible_of_monic hi hx hm).symm⟩

/-- Uniform in the characteristic. Any intrinsic enumeration of the irreducible bases works. -/
theorem fixed_degree_nextCoeff_mass (K : Type*) [Field K] [Finite K] (n : ℕ) (hn : 0 < n)
    (S : Finset K[X]) (hS : ∀ f, f ∈ S ↔ f.Monic ∧ Irreducible f ∧ f.natDegree ∣ n)
    (c : K) :
    ∑ f ∈ S.filter (fun f => (f ^ (n / f.natDegree)).nextCoeff = c), f.natDegree =
      Nat.card K ^ (n - 1) := by
  classical
  obtain ⟨p, hp⟩ := CharP.exists K
  let : CharP K p := hp
  let : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  let : NeZero n := ⟨hn.ne'⟩
  let L := FiniteField.Extension K p n
  let : Fintype L := Fintype.ofFinite L
  have hr : finrank K L = n := FiniteField.finrank_extension K p n
  have he : S = attainedMinpolys K L := by
    ext f
    rw [hS, mem_attainedMinpolys_iff, hr]
  rw [he]
  simpa only [hr] using fixed_nextCoeff_mass K L c


/-- The intrinsic set is finite; it does not depend on the choice of an ambient extension. -/
theorem exists_irreducibleBases (K : Type*) [Field K] [Finite K] (n : ℕ) (hn : 0 < n) :
    ∃ S : Finset K[X], ∀ f, f ∈ S ↔ f.Monic ∧ Irreducible f ∧ f.natDegree ∣ n := by
  classical
  obtain ⟨p, hp⟩ := CharP.exists K
  let : CharP K p := hp
  let : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  let : NeZero n := ⟨hn.ne'⟩
  let L := FiniteField.Extension K p n
  let : Fintype L := Fintype.ofFinite L
  have hr : finrank K L = n := FiniteField.finrank_extension K p n
  refine ⟨attainedMinpolys K L, fun f => ?_⟩
  rw [mem_attainedMinpolys_iff, hr]

/-- All monic irreducibles whose degree divides n, independent of any extension. -/
noncomputable def irreducibleBases (K : Type*) [Field K] [Finite K] (n : ℕ) (hn : 0 < n) :
    Finset K[X] := (exists_irreducibleBases K n hn).choose

theorem mem_irreducibleBases_iff (K : Type*) [Field K] [Finite K] (n : ℕ) (hn : 0 < n)
    (f : K[X]) : f ∈ irreducibleBases K n hn ↔ f.Monic ∧ Irreducible f ∧ f.natDegree ∣ n :=
  (exists_irreducibleBases K n hn).choose_spec f

/-- Exactly q^(n-1) von Mangoldt mass at every first coefficient, in the prime-base indexing. -/
theorem primePower_firstCoeff_mass (K : Type*) [Field K] [Finite K] (n : ℕ) (hn : 0 < n)
    (c : K) :
    ∑ f ∈ (irreducibleBases K n hn).filter (fun f => (f ^ (n / f.natDegree)).nextCoeff = c),
      f.natDegree = Nat.card K ^ (n - 1) :=
  fixed_degree_nextCoeff_mass K n hn _ (mem_irreducibleBases_iff K n hn) c

end FqMonicThree.TracePolynomial

end

section

/-! The polynomial von Mangoldt weight, its exact support, and test-function reindexing. -/
namespace FqMonicThree.TracePolynomial

open Polynomial
open scoped BigOperators Classical

/-- A genuine prime power: the base is monic irreducible and the exponent is positive. -/
def IsMonicPrimePower (K : Type*) [Field K] (f : K[X]) : Prop :=
  ∃ p : K[X], p.Monic ∧ Irreducible p ∧ ∃ e : ℕ, 0 < e ∧ f = p ^ e

/-- Λ(p^e)=deg p for monic irreducible p and e>0; zero on all other polynomials. -/
noncomputable def polyMangoldt (K : Type*) [Field K] (f : K[X]) : ℕ :=
  if h : IsMonicPrimePower K f then h.choose.natDegree else 0

theorem monicIrred_eq_of_pow_eq {K : Type*} [Field K] {p r : K[X]} {e k : ℕ}
    (hp : p.Monic) (hip : Irreducible p) (hr : r.Monic) (hir : Irreducible r)
    (he : 0 < e) (h : p ^ e = r ^ k) : p = r := by
  have hd : p ∣ r ^ k := h ▸ dvd_pow_self p he.ne'
  exact Polynomial.eq_of_monic_of_associated hp hr
    (hip.associated_of_dvd hir (hip.prime.dvd_of_dvd_pow hd))

theorem polyMangoldt_eq_of_pow {K : Type*} [Field K] {p : K[X]} (hm : p.Monic)
    (hi : Irreducible p) {e : ℕ} (he : 0 < e) : polyMangoldt K (p ^ e) = p.natDegree := by
  classical
  have h : IsMonicPrimePower K (p ^ e) := ⟨p, hm, hi, e, he, rfl⟩
  simp only [polyMangoldt, h, ↓reduceDIte]
  obtain ⟨hm', hi', k, hk, heq⟩ := h.choose_spec
  rw [monicIrred_eq_of_pow_eq hm' hi' hm hi hk heq.symm]

theorem polyMangoldt_ne_zero_iff {K : Type*} [Field K] (f : K[X]) :
    polyMangoldt K f ≠ 0 ↔ IsMonicPrimePower K f := by
  classical
  by_cases h : IsMonicPrimePower K f
  · obtain ⟨p, hm, hi, e, he, rfl⟩ := h
    exact ⟨fun _ => ⟨p, hm, hi, e, he, rfl⟩,
      fun _ => (polyMangoldt_eq_of_pow hm hi he) ▸ hi.natDegree_pos.ne'⟩
  · simp [polyMangoldt, h]

/-- Finite enumeration via the n free coefficients below the leading monomial. -/
noncomputable abbrev monicDegreeFintype (K : Type*) [Field K] [Finite K] (n : ℕ) :
    Fintype {f : K[X] // f.Monic ∧ f.natDegree = n} := by
  let := Fintype.ofFinite K
  exact Fintype.ofEquiv (Fin n → K) ((Polynomial.monicEquivDegreeLT n).trans
    (Polynomial.degreeLTEquiv K n).toEquiv).symm

noncomputable def monicDegreePolys (K : Type*) [Field K] [Finite K] (n : ℕ) : Finset K[X] := by
  let := monicDegreeFintype K n
  exact Finset.univ.map (Function.Embedding.subtype fun f : K[X] => f.Monic ∧ f.natDegree = n)

theorem mem_monicDegreePolys_iff (K : Type*) [Field K] [Finite K] (n : ℕ) (f : K[X]) :
    f ∈ monicDegreePolys K n ↔ f.Monic ∧ f.natDegree = n := by
  simp only [monicDegreePolys, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.subtype_apply]
  exact ⟨fun ⟨g, hg⟩ => hg ▸ g.property, fun h => ⟨⟨f, h⟩, rfl⟩⟩

theorem mangoldt_support_degree (K : Type*) [Field K] [Finite K] (n : ℕ) (hn : 0 < n) :
    (monicDegreePolys K n).filter (fun f => polyMangoldt K f ≠ 0) =
      (irreducibleBases K n hn).image (fun p => p ^ (n / p.natDegree)) := by
  classical
  ext f
  simp only [Finset.mem_filter, mem_monicDegreePolys_iff, polyMangoldt_ne_zero_iff,
    Finset.mem_image, mem_irreducibleBases_iff]
  constructor
  · rintro ⟨⟨_, hd⟩, p, hm, hi, e, he, rfl⟩
    rw [Polynomial.natDegree_pow] at hd
    have hdv : p.natDegree ∣ n := ⟨e, hd.symm.trans (Nat.mul_comm _ _)⟩
    have heq : n / p.natDegree = e := by rw [← hd, Nat.mul_div_cancel _ hi.natDegree_pos]
    exact ⟨p, ⟨hm, hi, hdv⟩, by rw [heq]⟩
  · rintro ⟨p, ⟨hm, hi, hdv⟩, rfl⟩
    have he := Nat.div_pos (Nat.le_of_dvd hn hdv) hi.natDegree_pos
    exact ⟨⟨hm.pow _, (Polynomial.natDegree_pow _ _).trans (Nat.div_mul_cancel hdv)⟩,
      p, hm, hi, _, he, rfl⟩

theorem primePowerMap_injOn (K : Type*) [Field K] [Finite K] (n : ℕ) (hn : 0 < n) :
    Set.InjOn (fun p : K[X] => p ^ (n / p.natDegree)) ↑(irreducibleBases K n hn) := by
  intro p hp r hr heq
  obtain ⟨hm, hi, hd⟩ := (mem_irreducibleBases_iff K n hn p).1 hp
  obtain ⟨hm', hi', _⟩ := (mem_irreducibleBases_iff K n hn r).1 hr
  exact monicIrred_eq_of_pow_eq hm hi hm' hi'
    (Nat.div_pos (Nat.le_of_dvd hn hd) hi.natDegree_pos) heq

/-- Exact von Mangoldt reindexing for every test function, with no unsupported support premise. -/
theorem sum_mangoldt_smul_reindex (K : Type*) [Field K] [Finite K] (n : ℕ) (hn : 0 < n)
    {M : Type*} [AddCommMonoid M] (W : K[X] → M) :
    ∑ f ∈ monicDegreePolys K n, polyMangoldt K f • W f =
      ∑ p ∈ irreducibleBases K n hn, p.natDegree • W (p ^ (n / p.natDegree)) := by
  classical
  calc
    ∑ f ∈ monicDegreePolys K n, polyMangoldt K f • W f =
        ∑ f ∈ (monicDegreePolys K n).filter (fun f => polyMangoldt K f ≠ 0),
          polyMangoldt K f • W f := by
      apply (Finset.sum_subset (Finset.filter_subset _ _) _).symm
      intro f hf hnot
      have hz : polyMangoldt K f = 0 := by
        by_contra! hp
        exact hnot (Finset.mem_filter.mpr ⟨hf, hp⟩)
      rw [hz, zero_nsmul]
    _ = _ := by
      rw [mangoldt_support_degree K n hn, Finset.sum_image (primePowerMap_injOn K n hn)]
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨hm, hi, hd⟩ := (mem_irreducibleBases_iff K n hn p).1 hp
      rw [polyMangoldt_eq_of_pow hm hi (Nat.div_pos (Nat.le_of_dvd hn hd) hi.natDegree_pos)]

/-- Actual Λ sum over all monic degree-n polynomials with prescribed next coefficient. -/
theorem monic_firstCoeff_mangoldt_mass (K : Type*) [Field K] [Finite K] (n : ℕ) (hn : 0 < n)
    (c : K) :
    ∑ f ∈ (monicDegreePolys K n).filter (fun f => f.nextCoeff = c), polyMangoldt K f =
      Nat.card K ^ (n - 1) := by
  classical
  have h := sum_mangoldt_smul_reindex K n hn
    (fun f => if f.nextCoeff = c then (1 : ℕ) else 0)
  have h' := primePower_firstCoeff_mass K n hn c
  simp only [Finset.sum_filter] at h' ⊢
  simp only [nsmul_eq_mul, Nat.cast_id, mul_ite, mul_one, mul_zero] at h
  exact h.trans h'


/-- Pushforward against *any* test function of the first coefficient is exactly uniform. -/
theorem monic_firstCoeff_mangoldt_test (K : Type*) [Field K] [Fintype K] (n : ℕ) (hn : 0 < n)
    {M : Type*} [AddCommMonoid M] (W : K → M) :
    ∑ f ∈ monicDegreePolys K n, polyMangoldt K f • W f.nextCoeff =
      ∑ c : K, (Nat.card K ^ (n - 1)) • W c := by
  classical
  let S := monicDegreePolys K n
  let F := fun f : K[X] => polyMangoldt K f • W f.nextCoeff
  have hf := Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.univ) (g := Polynomial.nextCoeff)
    (fun x _ => Finset.mem_univ x.nextCoeff) F
  change ∑ f ∈ S, F f = _
  rw [← hf]
  apply Finset.sum_congr rfl
  intro c hc
  calc
    ∑ f ∈ S.filter (fun f => f.nextCoeff = c), F f =
        ∑ f ∈ S.filter (fun f => f.nextCoeff = c), polyMangoldt K f • W c := by
      apply Finset.sum_congr rfl
      intro f h
      simp only [F, (Finset.mem_filter.mp h).2]
    _ = _ := by rw [Finset.sum_nsmul_assoc, monic_firstCoeff_mangoldt_mass K n hn c]

/-- Total weight over all monic polynomials of degree n. -/
theorem monic_mangoldt_mass (K : Type*) [Field K] [Finite K] (n : ℕ) (hn : 0 < n) :
    ∑ f ∈ monicDegreePolys K n, polyMangoldt K f = Nat.card K ^ n := by
  let := Fintype.ofFinite K
  have h := monic_firstCoeff_mangoldt_test K n hn (fun _ => (1 : ℕ))
  simp only [nsmul_eq_mul, Nat.cast_id, mul_one, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card] at h
  rw [h, ← Nat.pow_succ']
  exact congrArg (Nat.card K ^ ·) (by omega)

end FqMonicThree.TracePolynomial

end

section

/-! Genuine polynomial Euler local factors: degree-counting and uniform finite-product lower bounds. -/
namespace FqMonicThree.TracePolynomial

open Polynomial
open scoped BigOperators Classical

variable {K : Type*} [Field K] [Finite K]

def PrimeList (S : Finset K[X]) : Prop := ∀ p ∈ S, p.Monic ∧ Irreducible p

noncomputable def primeLoss (q : ℕ) (d : ℕ) : ℝ := 1 / ((q : ℝ)^d-1)^2

noncomputable def localSaving (q : ℕ) (F p : K[X]) : ℝ :=
  if p ∣ F then -primeLoss q p.natDegree else 1 / ((q : ℝ)^p.natDegree-1)^3

noncomputable def eulerPartial (F : K[X]) (S : Finset K[X]) : ℝ :=
  ∏ p ∈ S, (1 + localSaving (Nat.card K) F p)

theorem primeList_degree_mass (S : Finset K[X]) (hs : PrimeList S) (d : ℕ) :
    d * (S.filter (fun p => p.natDegree = d)).card ≤ (Nat.card K)^d := by
  classical
  by_cases hd : d=0
  · simp [hd]
  let T := S.filter (fun p => p.natDegree=d)
  have ht : T ⊆ monicDegreePolys K d := by
    intro p hp
    obtain ⟨hps,hpd⟩ := Finset.mem_filter.mp hp
    exact (mem_monicDegreePolys_iff K d p).mpr ⟨(hs p hps).1,hpd⟩
  calc
    _ = ∑ p ∈ T, polyMangoldt K p := by
      calc
        _ = ∑ _p ∈ T, d := by simp [T,Nat.mul_comm]
        _ = _ := by
          apply Finset.sum_congr rfl; intro p hp
          obtain ⟨hps,hpd⟩ := Finset.mem_filter.mp hp
          obtain ⟨hm,hi⟩ := hs p hps
          have h := polyMangoldt_eq_of_pow hm hi (e:=1) (by decide)
          simpa only [pow_one,hpd] using h.symm
    _ ≤ ∑ p ∈ monicDegreePolys K d, polyMangoldt K p :=
      Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => Nat.zero_le _)
    _ = _ := monic_mangoldt_mass K d (Nat.pos_of_ne_zero hd)

/-- Multiplicity of the hot degree is accounted for by the sharp bound k·#P_d≤q^d, d≥k. -/
theorem sum_prime_inverse_square (S : Finset K[X]) (hs : PrimeList S) (k : ℕ) (hk : 0<k)
    (hdeg : ∀p ∈ S, k ≤ p.natDegree) :
    ∑ p ∈ S, (((Nat.card K : ℝ)^p.natDegree)⁻¹)^2 ≤
      ((Nat.card K : ℝ)⁻¹)^k / (1-(Nat.card K : ℝ)⁻¹) / k := by
  classical
  let Q : ℝ := Nat.card K
  have hQ : 1 < Q := by dsimp [Q]; exact_mod_cast (Finite.one_lt_card (α:=K))
  have hkr : (0:ℝ)<k := by exact_mod_cast hk
  let D := S.sup Polynomial.natDegree + 1
  have hr : ∀p∈S, p.natDegree ∈ Finset.Ico k D := by
    intro p hp
    exact Finset.mem_Ico.mpr ⟨hdeg p hp,Nat.lt_succ_of_le (Finset.le_sup hp)⟩
  have hgroup := Finset.sum_fiberwise_of_maps_to (s:=S) (t:=Finset.Ico k D)
    (g:=Polynomial.natDegree) hr (fun p => ((Q^p.natDegree)⁻¹)^2)
  change ∑ p ∈ S, ((Q^p.natDegree)⁻¹)^2 ≤ _
  rw [← hgroup]
  calc
    _ ≤ ∑ d ∈ Finset.Ico k D, (Q⁻¹)^d / k := by
      apply Finset.sum_le_sum; intro d hd
      let T := S.filter (fun p => p.natDegree=d)
      have hkd := (Finset.mem_Ico.mp hd).1
      have hc : k*T.card ≤ Nat.card K ^ d :=
        (Nat.mul_le_mul_right T.card hkd).trans (primeList_degree_mass S hs d)
      have hc' : (T.card:ℝ) ≤ Q^d / k := by
        apply (le_div_iff₀ hkr).mpr
        dsimp [Q]
        rw [mul_comm]
        exact_mod_cast hc
      calc
        _ = ∑ _p ∈ T, ((Q^d)⁻¹)^2 := by
          apply Finset.sum_congr rfl; intro p hp
          rw [(Finset.mem_filter.mp hp).2]
        _ = (T.card:ℝ)*((Q^d)⁻¹)^2 := by simp [nsmul_eq_mul]
        _ ≤ (Q^d/k)*((Q^d)⁻¹)^2 := mul_le_mul_of_nonneg_right hc' (sq_nonneg _)
        _ = (Q⁻¹)^d / k := by
          rw [inv_pow]
          field_simp [ne_of_gt (lt_trans zero_lt_one hQ)]
          rw [← mul_pow, mul_one_div_cancel (ne_of_gt (lt_trans zero_lt_one hQ)),one_pow]
    _ = (∑ d ∈ Finset.Ico k D, (Q⁻¹)^d) / k := by simp only [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ _ := div_le_div_of_nonneg_right
      (geom_sum_Ico_le_of_lt_one (inv_nonneg.mpr (le_of_lt (lt_trans zero_lt_one hQ)))
        (inv_lt_one_of_one_lt₀ hQ)) hkr.le

private theorem inverse_loss_factor {x y : ℝ} (hy : 1<y) (hyx : y≤x) :
    1/(x-1)^2 ≤ (y/(y-1))^2 * (x⁻¹)^2 := by
  have hx : 1<x := lt_of_lt_of_le hy hyx
  have hd : x/(x-1) ≤ y/(y-1) :=
    (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith)
  have hpow := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (show 0≤x/(x-1) by positivity) hd 2) (sq_nonneg x⁻¹)
  calc
    _ = (x/(x-1))^2*(x⁻¹)^2 := by field_simp [show x ≠ 0 by linarith]
    _ ≤ _ := hpow

theorem sum_primeLoss_from (S : Finset K[X]) (hs : PrimeList S) (k : ℕ) (hk : 0<k)
    (hdeg : ∀ p ∈ S, k≤p.natDegree) :
    ∑ p ∈ S, primeLoss (Nat.card K) p.natDegree ≤
      ((Nat.card K:ℝ)^k / ((Nat.card K:ℝ)^k-1))^2 *
        (((Nat.card K:ℝ)⁻¹)^k / (1-(Nat.card K:ℝ)⁻¹) / k) := by
  classical
  let Q : ℝ := Nat.card K
  have hQ : 1<Q := by dsimp [Q]; exact_mod_cast (Finite.one_lt_card (α:=K))
  have hqk : 1<Q^k := one_lt_pow₀ hQ hk.ne'
  calc
    _ ≤ ∑ p ∈ S, (Q^k/(Q^k-1))^2 * ((Q^p.natDegree)⁻¹)^2 := by
      apply Finset.sum_le_sum; intro p hp
      exact inverse_loss_factor hqk (pow_le_pow_right₀ hQ.le (hdeg p hp))
    _ = (Q^k/(Q^k-1))^2 * (∑ p ∈ S, ((Q^p.natDegree)⁻¹)^2) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_prime_inverse_square S hs k hk hdeg) (sq_nonneg _)

theorem primeLoss_all_le (S : Finset K[X]) (hs : PrimeList S) :
    ∑ p ∈ S, primeLoss (Nat.card K) p.natDegree ≤
      (Nat.card K:ℝ)^2/((Nat.card K:ℝ)-1)^3 := by
  have h := sum_primeLoss_from S hs 1 (by decide) (fun p hp => (hs p hp).2.natDegree_pos)
  refine h.trans_eq ?_
  let Q : ℝ := Nat.card K
  have hQ : 1<Q := by dsimp [Q]; exact_mod_cast (Finite.one_lt_card (α:=K))
  change (Q^1/(Q^1-1))^2 * (Q⁻¹^1/(1-Q⁻¹)/(1:ℕ)) = Q^2/(Q-1)^3
  push_cast
  field_simp [show Q ≠ 0 by linarith,show Q-1 ≠ 0 by linarith]

theorem primeLoss_ge_two_le (S : Finset K[X]) (hs : PrimeList S)
    (hdeg : ∀p∈S, 2≤p.natDegree) :
    ∑ p ∈ S, primeLoss (Nat.card K) p.natDegree ≤
      (Nat.card K:ℝ)^4/((2:ℝ)*((Nat.card K:ℝ)^2-1)^2*(Nat.card K)*(Nat.card K-1:ℝ)) := by
  have h := sum_primeLoss_from S hs 2 (by decide) hdeg
  refine h.trans_eq ?_
  let Q : ℝ := Nat.card K
  have hQ : 1<Q := by dsimp [Q]; exact_mod_cast (Finite.one_lt_card (α:=K))
  change (Q^2/(Q^2-1))^2 * (Q⁻¹^2/(1-Q⁻¹)/(2:ℕ)) = Q^4/(2*(Q^2-1)^2*Q*(Q-1))
  push_cast
  field_simp [show Q ≠ 0 by linarith,show Q-1 ≠ 0 by linarith,show Q^2-1 ≠ 0 by nlinarith]

private theorem one_sub_sum_le_prod {ι : Type*} (S : Finset ι) (t : ι → ℝ)
    (ht : ∀i∈S, 0≤t i ∧ t i≤1) : 1-∑i∈S, t i ≤ ∏i∈S, (1-t i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have ha' := ht a (Finset.mem_insert_self ..)
    have ht' : ∀i∈S, 0≤t i ∧ t i≤1 := fun i hi => ht i (Finset.mem_insert_of_mem hi)
    have h' := mul_le_mul_of_nonneg_left (ih ht') (sub_nonneg.mpr ha'.2)
    have hp := mul_nonneg ha'.1 (Finset.sum_nonneg (fun i hi => (ht' i hi).1))
    rw [Finset.sum_insert ha,Finset.prod_insert ha]
    linarith

private theorem primeLoss_range (q d : ℕ) (hq : 3≤q) (hd : 0<d) :
    0≤primeLoss q d ∧ primeLoss q d≤1/4 := by
  have hqr : (3:ℝ)≤q := by exact_mod_cast hq
  have hpow : (q:ℝ)≤(q:ℝ)^d := by
    simpa using (pow_le_pow_right₀ (a:=(q:ℝ)) (by linarith) hd : (q:ℝ)^1≤(q:ℝ)^d)
  refine ⟨by unfold primeLoss; positivity, ?_⟩
  unfold primeLoss
  apply (div_le_iff₀ (pow_pos (by linarith) 2 : 0<((q:ℝ)^d-1)^2)).mpr
  nlinarith [mul_nonneg (show 0≤(q:ℝ)^d-3 by linarith) (show 0≤(q:ℝ)^d+1 by linarith)]

omit [Finite K] in
private theorem local_lower (q : ℕ) (F p : K[X]) :
    1-primeLoss q p.natDegree ≤ 1+localSaving q F p := by
  by_cases h : p∣F
  · simp [localSaving,h,sub_eq_add_neg]
  · have hq : 0 ≤ (q:ℝ)^p.natDegree := by positivity
    by_cases hk : 1≤q
    · have hr : 1≤(q:ℝ)^p.natDegree := one_le_pow₀ (by exact_mod_cast hk)
      simp only [localSaving, h, ↓reduceIte, primeLoss]
      have h2 : 0≤1/((q:ℝ)^p.natDegree-1)^2 := by positivity
      have h3 : 0≤1/((q:ℝ)^p.natDegree-1)^3 := by positivity
      linarith
    · have hz : q=0 := by omega
      by_cases hd : p.natDegree=0 <;> norm_num [localSaving,h,primeLoss,hz,hd]

omit [Finite K] in
private theorem euler_lossprod_le (F : K[X]) (S : Finset K[X]) (hs : PrimeList S)
    (hq : 3≤Nat.card K) : ∏p∈S, (1-primeLoss (Nat.card K) p.natDegree) ≤ eulerPartial F S := by
  classical
  exact Finset.prod_le_prod₀ (fun p hp => by
    have h := (primeLoss_range _ _ hq (hs p hp).2.natDegree_pos).2; linarith)
    (fun p _ => local_lower _ F p)

omit [Finite K] in
theorem eulerPartial_one_sub_sum (F : K[X]) (S : Finset K[X]) (hs : PrimeList S)
    (hq : 3≤Nat.card K) : 1-∑p∈S, primeLoss (Nat.card K) p.natDegree ≤ eulerPartial F S := by
  exact (one_sub_sum_le_prod S _ (fun p hp => by
    obtain ⟨h,h'⟩ := primeLoss_range _ _ hq (hs p hp).2.natDegree_pos
    exact ⟨h, by linarith⟩)).trans (euler_lossprod_le F S hs hq)

private theorem exp_loss_le {x : ℝ} (hx : 0≤x) (hcap : x≤1/4) : Real.exp (-(4/3)*x)≤1-x := by
  have hpos : 0<1-x := by linarith
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hl
  have hrec : (1-x)⁻¹≤1+(4/3)*x := by
    rw [← one_div]
    apply (div_le_iff₀ hpos).mpr
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hcap)]
  calc
    _ ≤ Real.exp (Real.log (1-x)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := Real.exp_log hpos

theorem eulerPartial_exp_lower (F : K[X]) (S : Finset K[X]) (hs : PrimeList S)
    (hq : 3≤Nat.card K) : Real.exp (-(3/2)) ≤ eulerPartial F S := by
  classical
  let Q : ℝ := Nat.card K
  have hQ : 3≤Q := by dsimp [Q]; exact_mod_cast hq
  have hden : 0<(Q-1)^3 := pow_pos (by linarith) 3
  have hl := primeLoss_all_le S hs
  have hQ' : Q^2/(Q-1)^3≤9/8 := (div_le_iff₀ hden).mpr (by
    nlinarith [mul_nonneg (show 0≤Q-3 by linarith) (show 0≤9*Q^2-8*Q+3 by nlinarith [sq_nonneg (Q-1)])])
  have hsum := hl.trans hQ'
  calc
    _ ≤ Real.exp (-(4/3)*∑p∈S, primeLoss (Nat.card K) p.natDegree) := Real.exp_le_exp.mpr (by linarith)
    _ = ∏p∈S, Real.exp (-(4/3)*primeLoss (Nat.card K) p.natDegree) := by
      rw [Finset.mul_sum,Real.exp_sum]
    _ ≤ ∏p∈S, (1-primeLoss (Nat.card K) p.natDegree) := Finset.prod_le_prod₀
      (fun _ _ => (Real.exp_pos _).le) (fun p hp => by
        obtain ⟨h,h'⟩ := primeLoss_range _ _ hq (hs p hp).2.natDegree_pos
        exact exp_loss_le h h')
    _ ≤ _ := euler_lossprod_le F S hs hq

theorem eulerPartial_lower_five (F : K[X]) (S : Finset K[X]) (hs : PrimeList S)
    (hq : 5≤Nat.card K) : 1-2/(Nat.card K:ℝ) ≤ eulerPartial F S := by
  let Q : ℝ := Nat.card K
  have hQ : 5≤Q := by dsimp [Q]; exact_mod_cast hq
  have hden : 0<(Q-1)^3 := pow_pos (by linarith) 3
  have hl := primeLoss_all_le S hs
  have hQ' : Q^2/(Q-1)^3≤2/Q := (div_le_div_iff₀ hden (by linarith)).mpr (by
    nlinarith [mul_nonneg (show 0≤Q-5 by linarith) (sq_nonneg (Q-5)),sq_nonneg (Q-5)])
  have hh := eulerPartial_one_sub_sum F S hs (show 3≤Nat.card K by omega)
  exact (sub_le_sub_left (hl.trans hQ') _).trans hh

/-- The sharper finite-list floor used in the q=5,7,11 exact-degree certificate. -/
theorem eulerPartial_sharp_lower (F : K[X]) (S : Finset K[X]) (hs : PrimeList S)
    (hq : 3≤Nat.card K) :
    (1-1/((Nat.card K:ℝ)-1)^2)^(Nat.card K) *
      (1-(Nat.card K:ℝ)^4/(2*((Nat.card K:ℝ)^2-1)^2*(Nat.card K)*(Nat.card K-1:ℝ))) ≤
      eulerPartial F S := by
  classical
  let Q : ℝ := Nat.card K
  let A := S.filter (fun p => p.natDegree=1)
  let B := S.filter (fun p => ¬p.natDegree=1)
  let t : ℝ := 1-primeLoss (Nat.card K) 1
  have ht : 0≤t ∧ t≤1 := by
    obtain ⟨h₁,h₂⟩ := primeLoss_range _ 1 hq (by decide)
    dsimp [t]; constructor <;> linarith
  have hcard : A.card≤Nat.card K := by simpa [A] using primeList_degree_mass S hs 1
  have hlin : t^(Nat.card K) ≤ eulerPartial F A := by
    calc
      _ ≤ t^A.card := pow_le_pow_of_le_one ht.1 ht.2 hcard
      _ = ∏_p∈A, t := by simp
      _ ≤ _ := by
        apply Finset.prod_le_prod₀ (fun _ _ => ht.1)
        intro p hp
        have hd := (Finset.mem_filter.mp hp).2
        simpa [t,hd] using local_lower (Nat.card K) F p
  have hB : PrimeList B := fun p hp => hs p (Finset.mem_filter.mp hp).1
  have hdeg : ∀ p ∈ B, 2≤p.natDegree := by
    intro p hp
    have h1 := (Finset.mem_filter.mp hp).2
    have h2 := (hB p hp).2.natDegree_pos
    omega
  have hb := (sub_le_sub_left (primeLoss_ge_two_le B hB hdeg) 1).trans
    (eulerPartial_one_sub_sum F B hB hq)
  have hpos : 0≤eulerPartial F B := by
    apply Finset.prod_nonneg; intro p hp
    have hl := local_lower (Nat.card K) F p
    have ht' := (primeLoss_range _ _ hq (hB p hp).2.natDegree_pos).2
    linarith
  have he := (mul_le_mul_of_nonneg_left hb (pow_nonneg ht.1 (Nat.card K))).trans
    (mul_le_mul_of_nonneg_right hlin hpos)
  have hsplit : eulerPartial F A*eulerPartial F B=eulerPartial F S :=
    Finset.prod_filter_mul_prod_filter_not S (fun p => p.natDegree=1) _
  simpa [t,primeLoss] using he.trans_eq hsplit

end FqMonicThree.TracePolynomial

end

section

/-! Uniform, unweighted prime-power removal, including the prescribed first-coefficient fiber. -/
namespace FqMonicThree.TracePolynomial

open Polynomial
open scoped BigOperators Classical

theorem polyMangoldt_eq_natDegree_of_irreducible {K : Type*} [Field K] {f : K[X]}
    (hm : f.Monic) (hi : Irreducible f) : polyMangoldt K f = f.natDegree := by
  simpa only [pow_one] using (polyMangoldt_eq_of_pow hm hi (e := 1) (by decide))

/-- Removing all weights of reducible polynomials costs at most the degree-by-degree bound. -/
theorem properPower_mass_le_sum (K : Type*) [Field K] [Finite K] (n : ℕ) (hn : 0 < n) :
    ∑ f ∈ (monicDegreePolys K n).filter (fun f => ¬Irreducible f), polyMangoldt K f ≤
      ∑ d ∈ Finset.Icc 1 (n / 2), Nat.card K ^ d := by
  classical
  let B := irreducibleBases K n hn
  let S := B.filter (fun p => p.natDegree ≤ n / 2)
  have hsum := sum_mangoldt_smul_reindex K n hn
    (fun f => if ¬Irreducible f then (1 : ℕ) else 0)
  simp only [nsmul_eq_mul, Nat.cast_id, mul_ite, mul_one, mul_zero] at hsum
  rw [Finset.sum_filter, hsum]
  change ∑ p ∈ B, (if ¬Irreducible (p ^ (n / p.natDegree)) then p.natDegree else 0) ≤ _
  have hbound : ∀ p ∈ S, p.natDegree ∈ Finset.Icc 1 (n / 2) := by
    intro p hp
    obtain ⟨hp', hsmall⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Icc.mpr ⟨((mem_irreducibleBases_iff K n hn p).mp hp').2.1.natDegree_pos,
      hsmall⟩
  have hf := Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.Icc 1 (n / 2))
    (g := Polynomial.natDegree) hbound Polynomial.natDegree
  calc
    _ ≤ ∑ p ∈ S, p.natDegree := by
      change _ ≤ ∑ p ∈ B.filter (fun p => p.natDegree ≤ n / 2), p.natDegree
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨_, hi, hd⟩ := (mem_irreducibleBases_iff K n hn p).mp hp
      by_cases h : Irreducible (p ^ (n / p.natDegree))
      · simp [h]
      · have he : 0 < n / p.natDegree := Nat.div_pos (Nat.le_of_dvd hn hd) hi.natDegree_pos
        have he' : n / p.natDegree ≠ 1 := by
          intro hx
          rw [hx, pow_one] at h
          exact h hi
        have he2 : 2 ≤ n / p.natDegree := by omega
        have htwo := Nat.mul_le_mul_right p.natDegree he2
        rw [Nat.div_mul_cancel hd] at htwo
        have hs : p.natDegree ≤ n / 2 := by omega
        simp [h, hs]
    _ = ∑ d ∈ Finset.Icc 1 (n / 2), ∑ f ∈ S.filter (fun p => p.natDegree = d),
        f.natDegree := hf.symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro d hd
      let U := S.filter (fun p => p.natDegree = d)
      have hU : ∀ p ∈ U, p.Monic ∧ Irreducible p ∧ p.natDegree = d := by
        intro p hp
        obtain ⟨hs, he⟩ := Finset.mem_filter.mp hp
        have hb : p ∈ B := (Finset.mem_filter.mp hs).1
        obtain ⟨hm, hi, _⟩ := (mem_irreducibleBases_iff K n hn p).mp hb
        exact ⟨hm, hi, he⟩
      have hsub : U ⊆ monicDegreePolys K d := fun p hp =>
        (mem_monicDegreePolys_iff K d p).mpr ⟨(hU p hp).1, (hU p hp).2.2⟩
      calc
        _ = ∑ p ∈ U, polyMangoldt K p := Finset.sum_congr rfl (fun p hp =>
          (polyMangoldt_eq_natDegree_of_irreducible (hU p hp).1 (hU p hp).2.1).symm)
        _ ≤ ∑ p ∈ monicDegreePolys K d, polyMangoldt K p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
        _ = _ := monic_mangoldt_mass K d (Finset.mem_Icc.mp hd).1

/-- A strict geometric bound; keeping strictness includes n=3, q=2 in the existence corollary. -/
theorem powerSum_Icc_lt_two (q : ℕ) (hq : 2 ≤ q) (m : ℕ) :
    ∑ d ∈ Finset.Icc 1 m, q ^ d < 2 * q ^ m := by
  have h : ∀ k : ℕ, ∑ d ∈ Finset.range (k+1), q ^ d < 2 * q ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hp : 2 * q ^ k ≤ q ^ (k+1) := by
        rw [Nat.pow_succ']
        exact Nat.mul_le_mul_right _ hq
      omega
  refine lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)) (h m)
  intro d hd
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2)

theorem properPower_mass_lt_two (K : Type*) [Field K] [Finite K] (n : ℕ) (hn : 0 < n) :
    ∑ f ∈ (monicDegreePolys K n).filter (fun f => ¬Irreducible f), polyMangoldt K f <
      2 * Nat.card K ^ (n / 2) :=
  (properPower_mass_le_sum K n hn).trans_lt (powerSum_Icc_lt_two _ Finite.one_lt_card _)

/-- The finite set of genuine, not merely prime-power, candidates at a prescribed first coefficient. -/
noncomputable def monicFirstCoeffIrreds (K : Type*) [Field K] [Finite K] (n : ℕ) (c : K) :
    Finset K[X] :=
  ((monicDegreePolys K n).filter (fun f => f.nextCoeff = c)).filter Irreducible

theorem firstCoeff_irred_bounds (K : Type*) [Field K] [Finite K] (n : ℕ) (hn : 0 < n) (c : K) :
    n * (monicFirstCoeffIrreds K n c).card ≤ Nat.card K ^ (n-1) ∧
    Nat.card K ^ (n-1) <
      n * (monicFirstCoeffIrreds K n c).card + 2 * Nat.card K ^ (n / 2) := by
  classical
  let S := (monicDegreePolys K n).filter (fun f => f.nextCoeff = c)
  let I := monicFirstCoeffIrreds K n c
  let T := S.filter (fun p => ¬Irreducible p)
  have hsub : T ⊆ (monicDegreePolys K n).filter (fun p => ¬Irreducible p) := by
    intro p hp
    obtain ⟨hps, hp'⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hps).1, hp'⟩
  have hI : ∑ f ∈ I, polyMangoldt K f = n * I.card := by
    calc
      _ = ∑ _f ∈ I, n := by
        apply Finset.sum_congr rfl
        intro f hf
        obtain ⟨hfs, hi⟩ := Finset.mem_filter.mp hf
        have hm := (mem_monicDegreePolys_iff K n f).mp (Finset.mem_filter.mp hfs).1
        exact (polyMangoldt_eq_natDegree_of_irreducible hm.1 hi).trans hm.2
      _ = _ := by simp [Nat.mul_comm]
  have hz : n * I.card + ∑ t ∈ T, polyMangoldt K t = Nat.card K ^ (n-1) := by
    rw [← hI]
    change (∑ f ∈ S.filter Irreducible, _) + (∑ f ∈ S.filter (fun f => ¬Irreducible f), _) = _
    rw [Finset.sum_filter_add_sum_filter_not, monic_firstCoeff_mangoldt_mass K n hn c]
  have hT := (Finset.sum_le_sum_of_subset_of_nonneg (f := polyMangoldt K) hsub
    (fun _ _ _ => Nat.zero_le _)).trans_lt (properPower_mass_lt_two K n hn)
  change n * I.card ≤ _ ∧ _ < n * I.card + _
  omega

/-- In every finite field, all prescribed next coefficients occur among degree-n monic
irreducibles as soon as n≥3, including field size two and characteristics dividing n. -/
theorem exists_irred_firstCoeff_of_three_le (K : Type*) [Field K] [Finite K] (n : ℕ)
    (hn : 3 ≤ n) (c : K) :
    ∃ f : K[X], f.Monic ∧ Irreducible f ∧ f.natDegree = n ∧ f.nextCoeff = c := by
  classical
  have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  have he : n / 2 + 1 ≤ n - 1 := by omega
  have hscale : 2 * Nat.card K ^ (n / 2) ≤ Nat.card K ^ (n - 1) := by
    calc
      _ ≤ Nat.card K * Nat.card K ^ (n / 2) := Nat.mul_le_mul_right _ hq
      _ = Nat.card K ^ (n / 2 + 1) := by rw [Nat.pow_succ']
      _ ≤ _ := Nat.pow_le_pow_right (by omega) he
  have hb := (firstCoeff_irred_bounds K n (by omega) c).2
  have hpos : 0 < (monicFirstCoeffIrreds K n c).card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero, zero_add] at hb
    omega
  obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos
  obtain ⟨hs, hi⟩ := Finset.mem_filter.mp hf
  obtain ⟨hm, hc⟩ := Finset.mem_filter.mp hs
  have hd := (mem_monicDegreePolys_iff K n f).mp hm
  exact ⟨f, hd.1, hi, hd.2, hc⟩

end FqMonicThree.TracePolynomial

end

section

/-! Absolute degree tail for the actual finite irreducible Euler product, not an assumed sieve model. -/
namespace FqMonicThree.TracePolynomial
open Polynomial
open scoped BigOperators Classical
variable {K : Type*} [Field K] [Finite K]

private theorem monicDegree_card (k : ℕ) : (monicDegreePolys K k).card=(Nat.card K)^k := by
  classical
  let := Fintype.ofFinite K
  let := monicDegreeFintype K k
  have h := Fintype.card_congr ((Polynomial.monicEquivDegreeLT (R:=K) k).trans
    (Polynomial.degreeLTEquiv K k).toEquiv)
  simpa [monicDegreePolys,Nat.card_eq_fintype_card] using h

noncomputable def primeSetDegree (B : Finset K[X]) : ℕ := ∑p∈B,p.natDegree
noncomputable def primeSetPoly (B : Finset K[X]) : K[X] := ∏p∈B,p
noncomputable def primeLayer (S : Finset K[X]) (k : ℕ) := S.powerset.filter (fun B => primeSetDegree B=k)

omit [Finite K] in
theorem primeSet_dvd_iff (S : Finset K[X]) (hs : PrimeList S) (p : K[X]) (hp : p∈S)
    (B : Finset K[X]) (hB : B⊆S) : p∣primeSetPoly B ↔ p∈B := by
  apply Iff.intro
  · intro h
    obtain ⟨r,hr,hd⟩ := ((hs p hp).2.prime.dvd_finsetProd_iff id).mp h
    have hp' := hs p hp
    have hr' := hs r (hB hr)
    have he := Polynomial.eq_of_monic_of_associated hp'.1 hr'.1 (hp'.2.associated_of_dvd hr'.2 hd)
    exact he ▸ hr
  · intro h; exact Finset.dvd_prod_of_mem id h

omit [Finite K] in
theorem primeSetPoly_injOn (S : Finset K[X]) (hs : PrimeList S) :
    ((S.powerset : Finset (Finset K[X])) : Set (Finset K[X])).InjOn primeSetPoly := by
  intro B hB C hC he
  have h1 := Finset.mem_powerset.mp hB
  have h2 := Finset.mem_powerset.mp hC
  ext p
  by_cases hp : p∈S
  · rw [←primeSet_dvd_iff S hs p hp B h1,←primeSet_dvd_iff S hs p hp C h2,he]
  · exact ⟨fun h => (hp (h1 h)).elim,fun h => (hp (h2 h)).elim⟩

theorem primeLayer_card_le (S : Finset K[X]) (hs : PrimeList S) (k : ℕ) :
    (primeLayer S k).card≤Nat.card K^k := by
  classical
  rw [←monicDegree_card (K:=K)]
  apply Finset.card_le_card_of_injOn primeSetPoly
  · intro B hB
    obtain ⟨hsub,hd⟩ := Finset.mem_filter.mp hB
    have hm : ∀p∈B, p.Monic := fun p hp => (hs p (Finset.mem_powerset.mp hsub hp)).1
    apply (mem_monicDegreePolys_iff K k _).mpr
    exact ⟨Polynomial.monic_prod_of_monic _ _ hm,(Polynomial.natDegree_prod_of_monic _ _ hm).trans hd⟩
  · apply Set.InjOn.mono _ (primeSetPoly_injOn S hs)
    exact fun _ h => (Finset.mem_filter.mp h).1

omit [Finite K] in
private theorem degree_sdiff (E B : Finset K[X]) (he : E⊆B) :
    primeSetDegree (B\E)+primeSetDegree E=primeSetDegree B := Finset.sum_sdiff he

private theorem primeLayer_multiple (S : Finset K[X]) (hs : PrimeList S) (k : ℕ) (E : Finset K[X]) :
    (((primeLayer S k).filter (fun B => E⊆B)).card:ℝ) ≤
      ((Nat.card K:ℝ)^k)/((Nat.card K:ℝ)^(primeSetDegree E)) := by
  classical
  let U := (primeLayer S k).filter (fun B => E⊆B)
  have hQ : 0<(Nat.card K:ℝ) := by exact_mod_cast (Nat.card_pos (α:=K))
  by_cases hk : primeSetDegree E≤k
  · have hc : U.card ≤ (primeLayer S (k-primeSetDegree E)).card := by
      apply Finset.card_le_card_of_injOn (fun B => B\E)
      · intro B hB
        obtain ⟨h1,he⟩ := Finset.mem_filter.mp hB
        obtain ⟨h2,h3⟩ := Finset.mem_filter.mp h1
        have hg := degree_sdiff E B he
        change primeSetDegree B=k at h3
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans (Finset.mem_powerset.mp h2)),by change primeSetDegree (B\E)=k-primeSetDegree E; omega⟩
      · intro B hB C hC hh
        have h1 := (Finset.mem_filter.mp hB).2
        have h2 := (Finset.mem_filter.mp hC).2
        exact (Finset.sdiff_union_of_subset h1).symm.trans ((congrArg (· ∪ E) hh).trans (Finset.sdiff_union_of_subset h2))
    have hw := hc.trans (primeLayer_card_le S hs _)
    have hr : (U.card:ℝ)≤(Nat.card K:ℝ)^(k-primeSetDegree E) := by exact_mod_cast hw
    calc
      _ ≤ _ := hr
      _ = _ := by
        apply (eq_div_iff (pow_ne_zero _ hQ.ne')).mpr
        rw [←pow_add,Nat.sub_add_cancel hk]
  · have h0 : U=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr; intro B hB
      obtain ⟨h1,he⟩ := Finset.mem_filter.mp hB
      have h2 := (Finset.mem_filter.mp h1).2
      have hg := degree_sdiff E B he
      omega
    change (U.card:ℝ)≤_
    rw [h0]; simp; positivity

/-- Positive Euler correction, averaged over a single layer, by divisibility of distinct monic products. -/
private theorem layer_correction (S : Finset K[X]) (hs : PrimeList S) (k : ℕ) (t : K[X] → ℝ)
    (ht : ∀p∈S, 0≤t p) :
    ∑B∈primeLayer S k, ∏p∈B, (1+t p) ≤
      (Nat.card K:ℝ)^k * ∏p∈S, (1+t p/((Nat.card K:ℝ)^p.natDegree)) := by
  classical
  let T := primeLayer S k
  let Q : ℝ := Nat.card K
  let W := fun E : Finset K[X] => ∏p∈E,t p
  have he (B : Finset K[X]) (hb : B∈T) : B.powerset=S.powerset.filter (fun E => E⊆B) := by
    have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hb).1
    ext E; simp only [Finset.mem_powerset,Finset.mem_filter]
    exact ⟨fun h => ⟨h.trans hsub,h⟩,And.right⟩
  change ∑B∈T, _ ≤ Q^k * _
  calc
    _ = ∑B∈T,∑E∈S.powerset, if E⊆B then W E else 0 := by
      apply Finset.sum_congr rfl;intro B hb
      rw [Finset.prod_one_add,he B hb,Finset.sum_filter]
    _ = ∑E∈S.powerset, ((T.filter (fun B => E⊆B)).card:ℝ)*W E := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl;intro E hE
      rw [←Finset.sum_filter];simp [nsmul_eq_mul]
    _ ≤ ∑E∈S.powerset, (Q^k/Q^(primeSetDegree E))*W E := by
      apply Finset.sum_le_sum; intro E hE
      exact mul_le_mul_of_nonneg_right (primeLayer_multiple S hs k E)
        (Finset.prod_nonneg (fun p hp => ht p (Finset.mem_powerset.mp hE hp)))
    _ = Q^k * ∏p∈S, (1+t p/(Q^p.natDegree)) := by
      rw [Finset.prod_one_add,Finset.mul_sum]
      apply Finset.sum_congr rfl; intro E hE
      rw [Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum]
      dsimp only [W,primeSetDegree];ring

private noncomputable def eulerBoost (q d : ℕ) : ℝ := (((q:ℝ)^d)/((q:ℝ)^d-1))^2-1

private theorem boost_props (q d : ℕ) (hq : 1<q) (hd : 0<d) :
    0≤eulerBoost q d ∧ eulerBoost q d/((q:ℝ)^d)≤2*primeLoss q d ∧
      primeLoss q d = (1+eulerBoost q d)/(((q:ℝ)^d)^2) := by
  let x := (q:ℝ)^d
  have hp : (1:ℝ)<q := by exact_mod_cast hq
  have hx : 1<x := one_lt_pow₀ hp hd.ne'
  have hnum : 1≤x/(x-1) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  change 0≤(x/(x-1))^2-1 ∧ ((x/(x-1))^2-1)/x ≤ 2*(1/(x-1)^2) ∧
    1/(x-1)^2=(1+((x/(x-1))^2-1))/(x^2)
  refine ⟨by nlinarith [sq_nonneg (x/(x-1)-1)],?_,?_⟩
  · apply (div_le_iff₀ (by linarith)).mpr
    field_simp [show 0<x-1 by linarith]
    nlinarith
  · field_simp [show x≠0 by linarith,show x-1≠0 by linarith]
    ring

/-- The unnormalized absolute squarefree mass in exact degree k is at most exp(2∑loss)/q^k. -/
theorem lossLayer_bound (S : Finset K[X]) (hs : PrimeList S) (k : ℕ) :
    ∑B∈primeLayer S k, ∏p∈B, primeLoss (Nat.card K) p.natDegree ≤
      Real.exp (2*∑p∈S,primeLoss (Nat.card K) p.natDegree) / (Nat.card K:ℝ)^k := by
  classical
  let Q : ℝ := Nat.card K
  let t := fun (p:K[X]) => eulerBoost (Nat.card K) p.natDegree
  have hQ : 0<Q := by dsimp [Q];exact_mod_cast (Nat.card_pos (α:=K))
  have ha (p : K[X]) (hp : p∈S) := boost_props (Nat.card K) p.natDegree (Finite.one_lt_card (α:=K))
    (hs p hp).2.natDegree_pos
  have ht : ∀ p ∈ S, 0≤ t p := fun p hp => (ha p hp).1
  have he : ∏p∈S,(1+t p/(Q^p.natDegree)) ≤ Real.exp (2*∑p∈S, primeLoss (Nat.card K) p.natDegree) := by
    rw [Finset.mul_sum,Real.exp_sum]
    apply Finset.prod_le_prod₀
    · intro p hp; have := ht p hp; positivity
    · intro p hp
      exact (by linarith [Real.add_one_le_exp (t p/(Q^p.natDegree))] :
        1+t p/(Q^p.natDegree)≤Real.exp (t p/(Q^p.natDegree))).trans (Real.exp_le_exp.mpr (ha p hp).2.1)
  have hh := (layer_correction S hs k t ht).trans (mul_le_mul_of_nonneg_left he (pow_nonneg hQ.le k))
  have hrewrite (B : Finset K[X]) (hb : B∈primeLayer S k) :
      ∏p∈B,primeLoss (Nat.card K) p.natDegree = (∏p∈B,(1+t p))/(Q^k)^2 := by
    obtain ⟨hf,hd⟩ := Finset.mem_filter.mp hb
    calc
      _ = ∏p∈B,((1+t p)/((Q^p.natDegree)^2)) := Finset.prod_congr rfl
        (fun p hp => (ha p (Finset.mem_powerset.mp hf hp)).2.2)
      _ = _ := by rw [Finset.prod_div_distrib,Finset.prod_pow,Finset.prod_pow_eq_pow_sum];rw [←hd];rfl
  calc
    _ = (∑B∈primeLayer S k,∏p∈B,(1+t p))/(Q^k)^2 := by
      simp only [div_eq_mul_inv,Finset.sum_mul]; apply Finset.sum_congr rfl;intro B hb
      simpa only [div_eq_mul_inv] using hrewrite B hb
    _ ≤ (Q^k*Real.exp (2*∑p∈S, primeLoss (Nat.card K) p.natDegree))/(Q^k)^2 :=
      div_le_div_of_nonneg_right hh (sq_nonneg _)
    _ = _ := by
      change Q^k*_/((Q^k)^2)=_/Q^k
      field_simp [(pow_pos hQ k).ne']

omit [Finite K] in
private theorem abs_saving_le (q : ℕ) (F p : K[X]) (hq : 3≤q) (hd : 0<p.natDegree) :
    |localSaving q F p| ≤ primeLoss q p.natDegree := by
  classical
  by_cases h:p∣F
  · simp only [localSaving,h,↓reduceIte,abs_neg,primeLoss]
    rw [abs_of_nonneg (by positivity)]
  · have hqr : (3:ℝ)≤q := by exact_mod_cast hq
    have hh : (q:ℝ)≤(q:ℝ)^p.natDegree := by
      simpa using (pow_le_pow_right₀ (a:=(q:ℝ)) (by linarith) hd : (q:ℝ)^1≤(q:ℝ)^p.natDegree)
    let x := (q:ℝ)^p.natDegree-1
    have hx : 1≤x := by dsimp [x];linarith
    simp only [localSaving,h,↓reduceIte,primeLoss]
    change |1/x^3|≤1/x^2
    rw [abs_of_nonneg (by positivity)]
    apply one_div_le_one_div_of_le (pow_pos (by linarith) 2)
    exact pow_le_pow_right₀ hx (by decide : 2≤3)

noncomputable def finiteSingularTrunc (F : K[X]) (S : Finset K[X]) (D : ℕ) : ℝ :=
  ∑B∈S.powerset.filter (fun B => primeSetDegree B≤D),∏p∈B,localSaving (Nat.card K) F p

/-- Complete error from replacing a finite Euler product by its degree≤D subsum. -/
theorem euler_tail (F : K[X]) (S : Finset K[X]) (hs : PrimeList S) (D : ℕ) (hq : 3≤Nat.card K) :
    |eulerPartial F S - finiteSingularTrunc F S D| ≤
      Real.exp (2*∑p∈S,primeLoss (Nat.card K) p.natDegree)/((Nat.card K:ℝ)^D*((Nat.card K:ℝ)-1)) := by
  classical
  let Q : ℝ := Nat.card K
  have hQ : 1<Q := by dsimp [Q];exact_mod_cast (Finite.one_lt_card (α:=K))
  let C := Real.exp (2*∑p∈S,primeLoss (Nat.card K) p.natDegree)
  let J := primeSetDegree S + 1
  let T := S.powerset.filter (fun B => ¬primeSetDegree B≤D)
  let W := fun B : Finset K[X] => ∏p∈B, localSaving (Nat.card K) F p
  let U := fun B : Finset K[X] => ∏p∈B, primeLoss (Nat.card K) p.natDegree
  have hsplit : eulerPartial F S-finiteSingularTrunc F S D = ∑B∈T,W B := by
    have hh := Finset.sum_filter_add_sum_filter_not S.powerset (fun B => primeSetDegree B≤D) W
    unfold eulerPartial;rw [Finset.prod_one_add]
    change (∑B∈S.powerset,W B) - (∑B∈S.powerset.filter (fun B => primeSetDegree B≤D),W B)=_
    linarith
  have hdeg (B : Finset K[X]) (hb : B∈T) : primeSetDegree B ∈ Finset.Ico (D+1) J := by
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hb
    have h3 : primeSetDegree B≤primeSetDegree S :=
      Finset.sum_le_sum_of_subset (Finset.mem_powerset.mp h1)
    apply Finset.mem_Ico.mpr;dsimp only [J];omega
  rw [hsplit]
  calc
    _ ≤ ∑ B∈T, |W B| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ B∈T, U B := by
      apply Finset.sum_le_sum;intro B hb
      change |∏p∈B,localSaving (Nat.card K) F p|≤_
      rw [Finset.abs_prod]
      apply Finset.prod_le_prod₀ (fun p _ => abs_nonneg _)
      intro p hp
      exact abs_saving_le _ F p hq (hs p (Finset.mem_powerset.mp (Finset.mem_filter.mp hb).1 hp)).2.natDegree_pos
    _ = ∑k∈Finset.Ico (D+1) J,∑B∈T.filter (fun B => primeSetDegree B=k),U B :=
      (Finset.sum_fiberwise_of_maps_to hdeg U).symm
    _ ≤ ∑k∈Finset.Ico (D+1) J,C*(Q⁻¹)^k := by
      apply Finset.sum_le_sum;intro k hk
      have hf : T.filter (fun B => primeSetDegree B=k) ⊆ primeLayer S k := by
        intro B hb
        obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hb
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1,h2⟩
      have h' := Finset.sum_le_sum_of_subset_of_nonneg hf (fun B _ _ =>
        show 0≤U B from Finset.prod_nonneg (fun p _ => show 0≤1/((Nat.card K:ℝ)^p.natDegree-1)^2 by positivity))
      have hh := h'.trans (lossLayer_bound S hs k)
      simpa only [C,Q,div_eq_mul_inv,inv_pow] using hh
    _ ≤ C*((Q⁻¹)^(D+1)/(1-Q⁻¹)) := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hQ)) (Real.exp_pos _).le
    _ = _ := by
      change C*((Q⁻¹)^(D+1)/(1-Q⁻¹))=C/(Q^D*(Q-1))
      rw [pow_succ,inv_pow]
      field_simp [show Q≠0 by linarith,show Q-1≠0 by linarith]

private theorem exp_small : Real.exp (25/32) ≤ 9/4 := by
  have h : Real.exp 1 ≤ 68/25 := Real.exp_one_lt_d9.le.trans (by norm_num)
  apply le_of_pow_le_pow_left₀ (n:=32) (by decide) (by norm_num)
  calc
    _ = (Real.exp 1)^25 := by rw [←Real.exp_nat_mul,←Real.exp_nat_mul];norm_num
    _ ≤ (68/25:ℝ)^25 := pow_le_pow_left₀ (Real.exp_pos _).le h _
    _ ≤ (9/4:ℝ)^32 := by norm_num

/-- Sharp q≥5 constant of the small-degree calculation; no asymptotics or hidden geometric factor. -/
theorem euler_tail_five (F : K[X]) (S : Finset K[X]) (hs : PrimeList S) (D : ℕ) (hq : 5≤Nat.card K) :
    |eulerPartial F S-finiteSingularTrunc F S D|≤ (9/4)/((Nat.card K:ℝ)^D*((Nat.card K:ℝ)-1)) := by
  let Q : ℝ := Nat.card K
  have hQ : 5≤Q := by dsimp [Q];exact_mod_cast hq
  have h' : Q^2/(Q-1)^3 ≤25/64 := by
    apply (div_le_iff₀ (pow_pos (by linarith) 3)).mpr
    nlinarith [mul_nonneg (show 0≤Q-5 by linarith) (sq_nonneg (Q-5)),sq_nonneg (Q-5)]
  have h2 := (primeLoss_all_le S hs).trans h'
  have h3 : Real.exp (2*∑p∈S,primeLoss (Nat.card K) p.natDegree) ≤ 9/4 :=
    (Real.exp_le_exp.mpr (by linarith) : _ ≤ Real.exp (25/32)).trans exp_small
  exact (euler_tail F S hs D (by omega)).trans (div_le_div_of_nonneg_right h3
    (mul_nonneg (pow_nonneg (by dsimp [Q] at *; positivity) _) (by change 0≤Q-1;linarith)))

/-- Actual full finite set of irreducibles appearing in any denominator of degree ≤D. -/
noncomputable def centrePrimes (K : Type*) [Field K] [Finite K] (D : ℕ) : Finset K[X] :=
  (Finset.range (D+1)).biUnion (fun k => (monicDegreePolys K k).filter Irreducible)

theorem mem_centrePrimes_iff (D : ℕ) (p : K[X]) :
    p∈centrePrimes K D ↔ p.Monic ∧ Irreducible p ∧ p.natDegree≤D := by
  classical
  simp only [centrePrimes,Finset.mem_biUnion,Finset.mem_range,Finset.mem_filter,mem_monicDegreePolys_iff]
  constructor
  · rintro ⟨k,hk,⟨hm,hk'⟩,hi⟩
    exact ⟨hm,hi,by omega⟩
  · rintro ⟨hm,hi,hd⟩;exact ⟨p.natDegree,by omega,⟨hm,rfl⟩,hi⟩

theorem centrePrimes_primeList (D : ℕ) : PrimeList (centrePrimes K D) := fun p hp =>
  ⟨((mem_centrePrimes_iff D p).mp hp).1,((mem_centrePrimes_iff D p).mp hp).2.1⟩

theorem euler_tail_three (F : K[X]) (S : Finset K[X]) (hs : PrimeList S) (D : ℕ) (hq : 3≤Nat.card K) :
    |eulerPartial F S-finiteSingularTrunc F S D| ≤ Real.exp (9/4)/((Nat.card K:ℝ)^D*((Nat.card K:ℝ)-1)) := by
  let Q : ℝ := Nat.card K
  have hQ : 3≤Q := by dsimp [Q];exact_mod_cast hq
  have hl := primeLoss_all_le S hs
  have hQ' : Q^2/(Q-1)^3≤9/8 := (div_le_iff₀ (pow_pos (by linarith) 3)).mpr (by
    nlinarith [mul_nonneg (show 0≤Q-3 by linarith) (show 0≤9*Q^2-8*Q+3 by nlinarith [sq_nonneg (Q-1)])])
  have h' := hl.trans hQ'
  exact (euler_tail F S hs D hq).trans (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
    (mul_nonneg (pow_nonneg (by positivity) _) (by change 0≤Q-1;linarith)))

/-- The full finite truncated singular series (all prime subsets, not an arbitrary surrogate)
has the required explicit lower endpoint at every q≥3, including F=0. -/
theorem fullTrunc_three (F : K[X]) (D : ℕ) (hq : 3≤Nat.card K) :
    Real.exp (-(3/2))-Real.exp (9/4)/((Nat.card K:ℝ)^D*((Nat.card K:ℝ)-1)) ≤
      finiteSingularTrunc F (centrePrimes K D) D := by
  have hs := centrePrimes_primeList (K:=K) D
  have hl := eulerPartial_exp_lower F _ hs hq
  have he := (abs_le.mp (euler_tail_three F _ hs D hq)).2
  linarith

/-- Sharper version required by the degree 12 computation at q=5. -/
theorem fullTrunc_five (F : K[X]) (D : ℕ) (hq : 5≤Nat.card K) :
    (1-1/((Nat.card K:ℝ)-1)^2)^(Nat.card K) *
      (1-(Nat.card K:ℝ)^4/(2*((Nat.card K:ℝ)^2-1)^2*(Nat.card K)*(Nat.card K-1:ℝ)))
       -(9/4)/((Nat.card K:ℝ)^D*((Nat.card K:ℝ)-1)) ≤ finiteSingularTrunc F (centrePrimes K D) D := by
  have hs := centrePrimes_primeList (K:=K) D
  have hl := eulerPartial_sharp_lower F _ hs (show 3≤Nat.card K by omega)
  have he := (abs_le.mp (euler_tail_five F _ hs D hq)).2
  linarith

end FqMonicThree.TracePolynomial

end

section

/-! Exact removal of proper prime-power triples. Fields may have arbitrary characteristic. -/
namespace FqMonicThree.TracePolynomial

open Polynomial
open scoped BigOperators Classical

/-- The 3/2 bound needed at the small end of the q>=5 numerical table. -/
theorem two_mul_properPower_mass_le_three (K : Type*) [Field K] [Finite K] (n : ℕ)
    (hn : 0 < n) (hq : 3 ≤ Nat.card K) :
    2 * (∑ f ∈ (monicDegreePolys K n).filter (fun f => ¬Irreducible f), polyMangoldt K f) ≤
      3 * (Nat.card K) ^ (n / 2) := by
  let q := Nat.card K
  have hgeom : ∀ k : ℕ, 2 * (∑ d ∈ Finset.range (k+1), q ^ d) ≤ 3 * q ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hp : 3 * q ^ k ≤ q ^ (k+1) := by
        rw [Nat.pow_succ']
        exact Nat.mul_le_mul_right _ hq
      omega
  have hsub : Finset.Icc 1 (n/2) ⊆ Finset.range (n/2+1) := fun d hd =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2)
  exact (Nat.mul_le_mul_left 2 ((properPower_mass_le_sum K n hn).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)))).trans (hgeom _)

theorem polyMangoldt_le_natDegree {K : Type*} [Field K] (f : K[X]) :
    polyMangoldt K f ≤ f.natDegree := by
  by_cases h : IsMonicPrimePower K f
  · obtain ⟨p, hm, hi, e, he, rfl⟩ := h
    rw [polyMangoldt_eq_of_pow hm hi he, Polynomial.natDegree_pow]
    simpa using Nat.mul_le_mul_right p.natDegree he
  · simp [polyMangoldt, h]

/-- Genuine convolution on polynomial triples, not an unconstrained product of marginal masses. -/
noncomputable def weightedTriple {K : Type*} [Field K] (F : K[X]) (A B C : Finset K[X])
    (u v w : K[X] → ℕ) : ℕ :=
  ∑ p ∈ A, ∑ q ∈ B, ∑ r ∈ C, if p + q + r = F then u p * v q * w r else 0

theorem weightedTriple_rot {K : Type*} [Field K] (F : K[X]) (A B C : Finset K[X])
    (u v w : K[X] → ℕ) :
    weightedTriple F A B C u v w = weightedTriple F B C A v w u := by
  classical
  unfold weightedTriple
  rw [Finset.sum_comm (s := A) (t := B)]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.sum_comm (s := A) (t := C)]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro p hp
  rw [show p + q + r = q + r + p by ac_rfl,
    show u p * v q * w r = v q * w r * u p by ac_rfl]

/-- Fixing any two coordinates determines the third; only a pointwise bound is paid for it. -/
theorem weightedTriple_le_pair {K : Type*} [Field K] (F : K[X]) (A B C : Finset K[X])
    (u v w : K[X] → ℕ) (D : ℕ) (hw : ∀ r ∈ C, w r ≤ D) :
    weightedTriple F A B C u v w ≤ (∑ p ∈ A, u p) * (∑ q ∈ B, v q) * D := by
  classical
  unfold weightedTriple
  calc
    _ ≤ ∑ p ∈ A, ∑ q ∈ B, u p * v q * D := by
      apply Finset.sum_le_sum
      intro p hp
      apply Finset.sum_le_sum
      intro q hq
      calc
        _ ≤ ∑ r ∈ C, if r = F - (p+q) then u p * v q * D else 0 := by
          apply Finset.sum_le_sum
          intro r hr
          have he : p + q + r = F ↔ r = F - (p+q) := by
            rw [eq_sub_iff_add_eq, add_comm r]
          simp only [he]
          split_ifs
          · exact Nat.mul_le_mul_left _ (hw r hr)
          · exact le_rfl
        _ ≤ _ := by
          rw [Finset.sum_ite_eq']
          split <;> omega
    _ = _ := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

/-- Proper-prime-power weight (on irreducibles this is zero). -/
noncomputable def badWeight (K : Type*) [Field K] (p : K[X]) : ℕ :=
  if Irreducible p then 0 else polyMangoldt K p

theorem badWeight_sum_le {K : Type*} [Field K] [Finite K] {d : ℕ} {S : Finset K[X]}
    (h : S ⊆ monicDegreePolys K d) :
    ∑ f ∈ S, badWeight K f ≤
      ∑ f ∈ (monicDegreePolys K d).filter (fun f => ¬Irreducible f), polyMangoldt K f := by
  classical
  have h' := Finset.sum_le_sum_of_subset_of_nonneg (f := badWeight K) h
    (fun _ _ _ => Nat.zero_le _)
  simpa only [badWeight, Finset.sum_filter, ite_not] using h'

/-- If a genuine triple has not been found, count its three possible bad coordinates as a union. -/
theorem weightedTriple_le_badUnion {K : Type*} [Field K] (F : K[X]) (A B C : Finset K[X])
    (hno : ¬∃ p ∈ A, ∃ q ∈ B, ∃ r ∈ C,
      Irreducible p ∧ Irreducible q ∧ Irreducible r ∧ p+q+r=F) :
    weightedTriple F A B C (polyMangoldt K) (polyMangoldt K) (polyMangoldt K) ≤
      weightedTriple F A B C (badWeight K) (polyMangoldt K) (polyMangoldt K) +
      weightedTriple F A B C (polyMangoldt K) (badWeight K) (polyMangoldt K) +
      weightedTriple F A B C (polyMangoldt K) (polyMangoldt K) (badWeight K) := by
  classical
  unfold weightedTriple
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  apply Finset.sum_le_sum
  intro q hq
  apply Finset.sum_le_sum
  intro r hr
  by_cases h : p+q+r = F
  · by_cases ip : Irreducible p <;> by_cases iq : Irreducible q <;> by_cases ir : Irreducible r
    all_goals first | exact False.elim (hno ⟨p,hp,q,hq,r,hr,ip,iq,ir,h⟩) |
      simp [h, badWeight, ip, iq, ir]
  · simp [h]


theorem weightedTriple_swap {K : Type*} [Field K] (F : K[X]) (A B C : Finset K[X])
    (u v w : K[X] → ℕ) :
    weightedTriple F A B C u v w = weightedTriple F B A C v u w := by
  classical
  unfold weightedTriple
  rw [Finset.sum_comm (s := A) (t := B)]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro p hp
  simp only [add_comm p q, Nat.mul_comm (u p) (v q)]

theorem weightedTriple_le_twice {K : Type*} [Field K] (F : K[X]) {A B C : Finset K[X]}
    {u v w : K[X] → ℕ} {U V D : ℕ} (hu : 2 * (∑ p ∈ A, u p) ≤ U)
    (hv : (∑ q ∈ B, v q) ≤ V) (hw : ∀ r ∈ C, w r ≤ D) :
    2 * weightedTriple F A B C u v w ≤ U * V * D := by
  calc
    _ ≤ 2 * ((∑ p ∈ A, u p) * (∑ q ∈ B, v q) * D) :=
      Nat.mul_le_mul_left 2 (weightedTriple_le_pair F A B C u v w D hw)
    _ = 2 * (∑ p ∈ A, u p) * (∑ q ∈ B, v q) * D := by ring
    _ ≤ U * V * D := Nat.mul_le_mul_right D (Nat.mul_le_mul hu hv)

theorem monic_mass_le_of_subset {K : Type*} [Field K] [Finite K] {d : ℕ} (hd : 0 < d)
    {S : Finset K[X]} (hS : S ⊆ monicDegreePolys K d) :
    ∑ f ∈ S, polyMangoldt K f ≤ Nat.card K ^ d := by
  rw [← monic_mangoldt_mass K d hd]
  exact Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => Nat.zero_le _)

theorem bad_mass_le_of_subset {K : Type*} [Field K] [Finite K] {d : ℕ} (hd : 0 < d)
    (hq : 3 ≤ Nat.card K) {S : Finset K[X]} (hS : S ⊆ monicDegreePolys K d) :
    2 * (∑ f ∈ S, badWeight K f) ≤ 3 * Nat.card K ^ (d / 2) :=
  (Nat.mul_le_mul_left 2 (badWeight_sum_le hS)).trans (two_mul_properPower_mass_le_three K d hd hq)

theorem weight_le_on_monic_subset {K : Type*} [Field K] [Finite K] {d : ℕ}
    {S : Finset K[X]} (hS : S ⊆ monicDegreePolys K d) :
    ∀ f ∈ S, polyMangoldt K f ≤ d := by
  intro f hf
  exact (polyMangoldt_le_natDegree f).trans_eq ((mem_monicDegreePolys_iff K d f).mp (hS hf)).2

/-- Polynomial-target upper bound if every representation has at least one nongenuine coordinate.
The first coordinate may be restricted, e.g. by a prescribed coefficient. -/
theorem two_mul_triple_le_bad_cost {K : Type*} [Field K] [Finite K]
    (F : K[X]) {n m k : ℕ} (hn : 0 < n) (hm : 0 < m) (hk : 0 < k) (hq : 3 ≤ Nat.card K)
    {A B C : Finset K[X]} (hA : A ⊆ monicDegreePolys K n)
    (hB : B ⊆ monicDegreePolys K m) (hC : C ⊆ monicDegreePolys K k)
    (hno : ¬∃ p ∈ A, ∃ q ∈ B, ∃ r ∈ C,
      Irreducible p ∧ Irreducible q ∧ Irreducible r ∧ p+q+r=F) :
    2 * weightedTriple F A B C (polyMangoldt K) (polyMangoldt K) (polyMangoldt K) ≤
      3 * Nat.card K ^ (n/2) * Nat.card K ^ m * k +
      3 * Nat.card K ^ (m/2) * Nat.card K ^ k * n +
      3 * Nat.card K ^ (k/2) * Nat.card K ^ m * n := by
  let w := polyMangoldt K
  let b := badWeight K
  have h₁ : 2 * weightedTriple F A B C b w w ≤
      3 * Nat.card K ^ (n/2) * Nat.card K ^ m * k :=
    weightedTriple_le_twice F (bad_mass_le_of_subset hn hq hA) (monic_mass_le_of_subset hm hB)
      (weight_le_on_monic_subset hC)
  have h₂ : 2 * weightedTriple F A B C w b w ≤
      3 * Nat.card K ^ (m/2) * Nat.card K ^ k * n := by
    rw [weightedTriple_rot]
    exact weightedTriple_le_twice F (bad_mass_le_of_subset hm hq hB) (monic_mass_le_of_subset hk hC)
      (weight_le_on_monic_subset hA)
  have h₃ : 2 * weightedTriple F A B C w w b ≤
      3 * Nat.card K ^ (k/2) * Nat.card K ^ m * n := by
    rw [weightedTriple_rot, weightedTriple_swap]
    exact weightedTriple_le_twice F (bad_mass_le_of_subset hk hq hC) (monic_mass_le_of_subset hm hB)
      (weight_le_on_monic_subset hA)
  have hs : weightedTriple F A B C w w w ≤ weightedTriple F A B C b w w +
      weightedTriple F A B C w b w + weightedTriple F A B C w w b := weightedTriple_le_badUnion F A B C hno
  change 2 * weightedTriple F A B C w w w ≤ _
  omega

/-- The conclusion matches the frozen witness order, and allows equal summands. -/
theorem three_irreducibles_of_triple_cost {K : Type*} [Field K] [Finite K]
    (F : K[X]) {n m k : ℕ} (hn : 0 < n) (hm : 0 < m) (hk : 0 < k) (hq : 3 ≤ Nat.card K)
    {A B C : Finset K[X]} (hA : A ⊆ monicDegreePolys K n)
    (hB : B ⊆ monicDegreePolys K m) (hC : C ⊆ monicDegreePolys K k)
    (h : 3 * Nat.card K ^ (n/2) * Nat.card K ^ m * k +
      3 * Nat.card K ^ (m/2) * Nat.card K ^ k * n +
      3 * Nat.card K ^ (k/2) * Nat.card K ^ m * n <
      2 * weightedTriple F A B C (polyMangoldt K) (polyMangoldt K) (polyMangoldt K)) :
    ∃ g h k : K[X], g.Monic ∧ h.Monic ∧ k.Monic ∧
      Irreducible g ∧ Irreducible h ∧ Irreducible k ∧ F = g+h+k := by
  have hx : ∃ p ∈ A, ∃ q ∈ B, ∃ r ∈ C,
      Irreducible p ∧ Irreducible q ∧ Irreducible r ∧ p+q+r=F := by
    by_contra hx
    exact (Nat.not_le_of_lt h) (two_mul_triple_le_bad_cost F hn hm hk hq hA hB hC hx)
  obtain ⟨p,hp,q,hq',r,hr,ip,iq,ir,hF⟩ := hx
  exact ⟨p,q,r,((mem_monicDegreePolys_iff K n p).mp (hA hp)).1,
    ((mem_monicDegreePolys_iff K m q).mp (hB hq')).1,
    ((mem_monicDegreePolys_iff K k r).mp (hC hr)).1,ip,iq,ir,hF.symm⟩

end FqMonicThree.TracePolynomial

end
