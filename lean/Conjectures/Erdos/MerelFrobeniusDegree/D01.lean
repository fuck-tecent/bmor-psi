import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.Regular.Flat

-- Intersection.LocalProjection
section

/-!
# Local multiplicities under finite flat pullback

For a closed subscheme cut out by an ideal I, compute its local length after
flat pullback and sum over the primes above a fixed prime. The calculation
keeps nilpotent structure and residue degrees. It needs neither rational
points nor a global basis of the finite algebra.

The quotient comparison in `localLength_map` adapts the argument of
`Ideal.ramificationIdx_tower'` by Thomas Browning (Mathlib, Apache-2.0,
RingTheory/RamificationInertia/Ramification.lean, revision fc4f59e).
-/

namespace MerelFD.Intersection

open Ideal

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Length of the localization of R/I at p, including the infinite case. -/
noncomputable def localLength (I p : Ideal R) [p.IsPrime] : ℕ∞ :=
  Module.length (Localization.AtPrime p)
    (Localization.AtPrime p ⧸ I.map (algebraMap R (Localization.AtPrime p)))

/-- Flat pullback multiplies local length by the length of the scheme fibre. -/
theorem localLength_map [Module.Flat R S] (I p : Ideal R) [p.IsPrime]
    (q : Ideal S) [q.IsPrime] [q.LiesOver p] :
    localLength (I.map (algebraMap R S)) q =
      localLength I p * localLength (p.map (algebraMap R S)) q := by
  let Rp := Localization.AtPrime p
  let Sq := Localization.AtPrime q
  let _ := Localization.AtPrime.algebraOfLiesOver p q
  let e := (Ideal.quotientEquivAlgOfEq Sq
    (by rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq])).trans
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot Sq (I.map (algebraMap R Rp)))
  unfold localLength
  rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq, e.toLinearEquiv.length_eq,
    IsLocalRing.length_baseChange, ← Localization.AtPrime.map_eq_maximalIdeal,
    Ideal.map_map, ← IsScalarTower.algebraMap_eq, Ideal.map_map, ← IsScalarTower.algebraMap_eq]

/-- The fibre length is the ramification index. Positivity rules out
the infinite-length case before converting the index back to ℕ∞. -/
theorem localLength_fibre [Module.Finite R S] [IsNoetherianRing S]
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p] :
    localLength (p.map (algebraMap R S)) q = (q.ramificationIdx R : ℕ∞) := by
  have h : (localLength (p.map (algebraMap R S)) q).toNat = q.ramificationIdx R := by
    unfold localLength
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq, Ideal.ramificationIdx_eq p q]
  have hpos : 0 < (localLength (p.map (algebraMap R S)) q).toNat := by
    rw [h]
    exact Ideal.ramificationIdx_pos R q
  have hfin : localLength (p.map (algebraMap R S)) q ≠ ⊤ := by
    intro ht
    rw [ht, ENat.toNat_top] at hpos
    exact Nat.lt_irrefl 0 hpos
  rw [← h, ENat.natCast_toNat hfin]

/-- In the unramified case every multiplicity is preserved before weighting. -/
theorem localLength_map_unramified [Module.Finite R S] [Module.Flat R S] [IsNoetherianRing S]
    (I p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p]
    [Algebra.IsUnramifiedAt R q] :
    localLength (I.map (algebraMap R S)) q = localLength I p := by
  rw [localLength_map I p q, localLength_fibre p q, q.ramificationIdx_eq_one R,
    Nat.cast_one, mul_one]

/-- Projection formula at a point for the scheme cut out by any ideal.
This is an equality in ℕ∞, so no finiteness of the intersection is presumed.
The stalk rank need not be globally constant on Spec R. -/
theorem sum_localLength_mul_inertiaDeg [Module.Finite R S] [Module.Flat R S]
    [IsNoetherianRing S] (I p : Ideal R) [hp : p.IsPrime] [Fintype (p.primesOver S)] :
    ∑ q : p.primesOver S,
      localLength (I.map (algebraMap R S)) q.1 * (q.1.inertiaDeg R : ℕ∞) =
    localLength I p * (Module.rankAtStalk (R := R) S ⟨p, hp⟩ : ℕ∞) := by
  have hsum : ∑ q : p.primesOver S, q.1.ramificationIdx R * q.1.inertiaDeg R =
      Module.rankAtStalk (R := R) S ⟨p, hp⟩ := by
    rw [Ideal.sum_ramification_inertia_eq_finrank_fiber, Ideal.finrank_fiber_eq_rankAtStalk]
  rw [← hsum, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [localLength_map I p q.1, localLength_fibre p q.1, Nat.cast_mul, mul_assoc]

/-- Absolute residue degrees give the weights of a zero-cycle over K.
The intended application is to a closed point of a finite type K-scheme.
The fibre is finite by finiteness of S/R, so no enumeration is input. -/
theorem sum_localLength_mul_residueDegree (K : Type*) [Field K]
    [Algebra K R] [Algebra K S] [IsScalarTower K R S]
    [Module.Finite R S] [Module.Flat R S] [IsNoetherianRing S]
    (I p : Ideal R) [hp : p.IsPrime] [Module.Finite K p.ResidueField] :
    ∑ᶠ q : p.primesOver S,
      localLength (I.map (algebraMap R S)) q.1 * (Module.finrank K q.1.ResidueField : ℕ∞) =
    localLength I p * (Module.finrank K p.ResidueField : ℕ∞) *
      (Module.rankAtStalk (R := R) S ⟨p, hp⟩ : ℕ∞) := by
  classical
  let _ : Fintype (p.primesOver S) := (Algebra.QuasiFinite.finite_primesOver (S := S) p).fintype
  rw [finsum_eq_sum_of_fintype, mul_right_comm, ← sum_localLength_mul_inertiaDeg,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  let _ := Localization.AtPrime.algebraOfLiesOver p q.1
  rw [Ideal.inertiaDeg_eq p q.1, ← Module.finrank_mul_finrank K p.ResidueField q.1.ResidueField,
    Nat.cast_mul, mul_comm (Module.finrank K p.ResidueField : ℕ∞), mul_assoc]

section Field

open scoped TensorProduct

variable (K : Type*) [Field K] (A : Type*) [CommRing A] [Algebra K A]

/-- Degree of the zero-cycle of a finite K-scheme, written with its local
multiplicities. Every prime of a finite K-algebra lies over the zero ideal. -/
noncomputable def cycleDegree [Module.Finite K A] : ℕ∞ :=
  ∑ᶠ q : (⊥ : Ideal K).primesOver A,
    localLength (⊥ : Ideal A) q.1 * (Module.finrank K q.1.ResidueField : ℕ∞)

/-- The weighted length is the dimension of the finite coordinate algebra. -/
theorem cycleDegree_eq_finrank [Module.Finite K A] :
    cycleDegree K A = (Module.finrank K A : ℕ∞) := by
  have := IsNoetherianRing.of_finite K A
  let e := (IsFractionRing.algEquiv K K (⊥ : Ideal K).ResidueField).toLinearEquiv
  have := Module.Finite.equiv e
  have h₁ : Module.finrank K (⊥ : Ideal K).ResidueField = 1 := by
    rw [← e.finrank_eq, Module.finrank_self]
  have h₂ : localLength (⊥ : Ideal K) ⊥ = 1 := by
    unfold localLength
    rw [Ideal.map_bot, Module.length_eq_one_iff, isSimpleModule_iff_isCoatom,
      ← Ideal.isMaximal_def, IsLocalRing.isMaximal_iff,
      ← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_bot]
  have h := sum_localLength_mul_residueDegree (S := A) K (⊥ : Ideal K) (⊥ : Ideal K)
  rw [Ideal.map_bot, h₁, h₂, Nat.cast_one, one_mul, one_mul,
    Module.rankAtStalk_eq_finrank_of_free] at h
  exact h

/-- Field extension preserves the total multiplicity of a finite intersection,
even if its closed points split or its scheme structure is non-reduced. -/
theorem cycleDegree_baseChange [Module.Finite K A] (L : Type*) [Field L] [Algebra K L] :
    cycleDegree L (L ⊗[K] A) = cycleDegree K A := by
  rw [cycleDegree_eq_finrank, cycleDegree_eq_finrank, Module.finrank_baseChange]

end Field

end MerelFD.Intersection

end

-- Intersection.RegularCut
section

/-!
# Successive local Cartier cuts

Use the ideal of the preceding equations and the order in its quotient.
Weak regularity is sufficient for additivity and allows the cut to be empty.
All lengths remain in ℕ∞, including before the intersection is known finite.
-/

namespace MerelFD.Intersection

open RingTheory.Sequence
open scoped Pointwise

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Equations are unordered for computing the length, even without regularity. -/
theorem ofList_eq_of_perm {xs ys : List R} (h : xs.Perm ys) :
    Ideal.ofList xs = Ideal.ofList ys :=
  congrArg Ideal.span (Set.ext fun _ => h.mem_iff)

/-- Changing any local equation by a unit leaves the cut ideal unchanged. -/
theorem ofList_eq_of_associated {xs ys : List R} (h : List.Forall₂ Associated xs ys) :
    Ideal.ofList xs = Ideal.ofList ys := by
  induction h with
  | nil => rfl
  | cons hx _ ih =>
    obtain ⟨u, rfl⟩ := hx
    rw [Ideal.ofList_cons, Ideal.ofList_cons, ih, Ideal.span_singleton_mul_right_unit u.isUnit]

/-- Weak regularity after an initial segment, in terms of the ordinary quotient ring. -/
theorem weaklyRegular_append_iff_quot (xs ys : List R) :
    IsWeaklyRegular R (xs ++ ys) ↔
      IsWeaklyRegular R xs ∧ IsWeaklyRegular (R ⧸ Ideal.ofList xs) ys := by
  rw [isWeaklyRegular_append_iff, smul_eq_mul, Ideal.mul_top]

/-- Cutting in two stages computes the same length over the quotient by the initial segment. -/
theorem length_quot_sup (I J : Ideal R) :
    Module.length R (R ⧸ I ⊔ J) =
      Module.length (R ⧸ I) ((R ⧸ I) ⧸ J.map (Ideal.Quotient.mk I)) := by
  let e := DoubleQuot.quotQuotEquivQuotSupₐ R I J
  rw [← e.toLinearEquiv.length_eq, Module.length_eq_of_surjective
    (R := R ⧸ I) Ideal.Quotient.mk_surjective]
  rfl

/-- Length after a final equation is the order of its image in the previous cut. -/
theorem length_quot_sup_span (I : Ideal R) (x : R) :
    Module.length R (R ⧸ I ⊔ Ideal.span {x}) =
      Ring.ord (R ⧸ I) (Ideal.Quotient.mk I x) := by
  rw [length_quot_sup, Ideal.map_span, Set.image_singleton, Ring.ord]

/-- A regular last equation remains a non-zero-divisor modulo the previous ones. -/
theorem regular_last {xs : List R} {b : R} (h : IsWeaklyRegular R (xs ++ [b])) :
    Ideal.Quotient.mk (Ideal.ofList xs) b ∈ nonZeroDivisors (R ⧸ Ideal.ofList xs) := by
  have h' := ((weaklyRegular_append_iff_quot xs [b]).mp h).2
  rw [isWeaklyRegular_singleton_iff] at h'
  have hr : ∀ z : R ⧸ Ideal.ofList xs,
      Ideal.Quotient.mk (Ideal.ofList xs) b * z = 0 → z = 0 := by
    intro z hz
    apply h'
    change Ideal.Quotient.mk (Ideal.ofList xs) b * z =
      Ideal.Quotient.mk (Ideal.ofList xs) b * 0
    rw [hz, mul_zero]
  exact mem_nonZeroDivisors_iff.mpr ⟨hr, fun z hz => hr z ((mul_comm _ _).trans hz)⟩

/-- Additivity for a product in the last slot, after all previous cuts. -/
theorem length_cut_mul (xs : List R) (a b : R) (hb : IsWeaklyRegular R (xs ++ [b])) :
    Module.length R (R ⧸ Ideal.ofList (xs ++ [a * b])) =
      Module.length R (R ⧸ Ideal.ofList (xs ++ [a])) +
      Module.length R (R ⧸ Ideal.ofList (xs ++ [b])) := by
  rw [Ideal.ofList_append, Ideal.ofList_singleton, Ideal.ofList_append,
    Ideal.ofList_singleton, Ideal.ofList_append, Ideal.ofList_singleton,
    length_quot_sup_span, length_quot_sup_span, length_quot_sup_span, map_mul]
  exact Ring.ord_mul _ (regular_last hb)

/-- At a point, it suffices that the final equation be regular on the previous
cut in that local ring. No global regularity of these equations is needed. -/
theorem localLength_cut_mul_at (p : Ideal R) [p.IsPrime] (xs : List R) (a b : R)
    (hb : IsWeaklyRegular (Localization.AtPrime p)
      ((xs ++ [b]).map (algebraMap R (Localization.AtPrime p)))) :
    localLength (Ideal.ofList (xs ++ [a * b])) p =
      localLength (Ideal.ofList (xs ++ [a])) p +
      localLength (Ideal.ofList (xs ++ [b])) p := by
  let f := algebraMap R (Localization.AtPrime p)
  unfold localLength
  rw [Ideal.map_ofList, Ideal.map_ofList, Ideal.map_ofList]
  have hm (x : R) : (xs ++ [x]).map f = xs.map f ++ [f x] := by
    rw [List.map_append]
    rfl
  rw [hm (a * b), hm a, hm b, map_mul]
  rw [hm b] at hb
  exact length_cut_mul (xs.map f) (f a) (f b) hb

/-- Local intersection multiplicities are additive in a Cartier factor. -/
theorem localLength_cut_mul (p : Ideal R) [p.IsPrime] (xs : List R) (a b : R)
    (hb : IsWeaklyRegular R (xs ++ [b])) :
    localLength (Ideal.ofList (xs ++ [a * b])) p =
      localLength (Ideal.ofList (xs ++ [a])) p +
      localLength (Ideal.ofList (xs ++ [b])) p :=
  localLength_cut_mul_at p xs a b <|
    hb.of_isLocalization (Localization.AtPrime p) p.primeCompl

/-- Flat pullback preserves regularity of successive cuts and gives the
fibre-length factor in the multiplicity at every point over p. -/
theorem flat_pullback_cut [Module.Flat R S] (xs : List R) (h : IsWeaklyRegular R xs)
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p] :
    IsWeaklyRegular S (xs.map (algebraMap R S)) ∧
      localLength (Ideal.ofList (xs.map (algebraMap R S))) q =
        localLength (Ideal.ofList xs) p * localLength (p.map (algebraMap R S)) q := by
  refine ⟨h.of_flat, ?_⟩
  rw [← Ideal.map_ofList, localLength_map (Ideal.ofList xs) p q]

/-- When both last sections are regular, their product is also an admissible cut. -/
theorem weaklyRegular_cut_mul {xs : List R} {a b : R}
    (ha : IsWeaklyRegular R (xs ++ [a])) (hb : IsWeaklyRegular R (xs ++ [b])) :
    IsWeaklyRegular R (xs ++ [a * b]) := by
  rw [weaklyRegular_append_iff_quot, isWeaklyRegular_singleton_iff] at ha hb ⊢
  refine ⟨ha.1, fun x y h => hb.2 (ha.2 ?_)⟩
  simpa only [mul_smul] using h

/-- Local regularity in the usual (proper-ideal) sense can be permuted
together with the intersection multiplicity. -/
theorem permute_regular_cut [IsNoetherianRing R] [IsLocalRing R]
    {xs ys : List R} (h : RingTheory.Sequence.IsRegular R xs) (e : xs.Perm ys) :
    RingTheory.Sequence.IsRegular R ys ∧
      Module.length R (R ⧸ Ideal.ofList xs) = Module.length R (R ⧸ Ideal.ofList ys) := by
  refine ⟨IsLocalRing.isRegular_of_perm h e, ?_⟩
  rw [ofList_eq_of_perm e]

end MerelFD.Intersection

end
