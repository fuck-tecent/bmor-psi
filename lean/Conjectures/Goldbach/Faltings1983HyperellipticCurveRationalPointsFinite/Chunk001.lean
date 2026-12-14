import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Finsupp.Fin
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Norm
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.MvPolynomial
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.MahlerMeasure
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.SiegelsLemma
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.BigOperators
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Radical.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Contracting

-- FaltMumfordHermiteContentDraft
section
namespace DotFaltMumford
variable {R : Type*} [CommRing R] [IsDomain R]
def HermiteFrame (M : Set (R × R)) (u v w : R) : Prop :=
  ∀ a b, (a,b) ∈ M ↔ ∃ r s : R, a=r*u+s*v ∧ b=s*w
theorem hermite_content_remove (M : Set (R × R)) (f u v w : R)
    (hu : u ≠ 0) (hw : w ≠ 0) (hframe : HermiteFrame M u v w)
    (hy : ∀ a b, (a,b) ∈ M → (f*b,a) ∈ M) :
    ∃ u₀ v₀ : R, u₀ ≠ 0 ∧ u=w*u₀ ∧ v=w*v₀ ∧ u₀ ∣ (f-v₀^2) ∧
      ∀ a b, (a,b) ∈ M ↔ ∃ r s : R, a=w*(r*u₀+s*v₀) ∧ b=w*s := by
  have huM : (u,0) ∈ M :=
    (hframe u 0).2 ⟨1,0,by ring,by ring⟩
  have hyu : (0,u) ∈ M := by simpa only [mul_zero] using hy u 0 huM
  obtain ⟨r,s,hzero,hus⟩ := (hframe 0 u).1 hyu
  have hs : s ≠ 0 := by
    intro e
    exact hu (by simpa only [e,zero_mul] using hus)
  have hv : v=w*(-r) := by
    apply mul_left_cancel₀ hs
    calc
      s*v = -(r*u) := by linear_combination -hzero
      _ = s*(w*(-r)) := by rw [hus]; ring
  have hvw : (v,w) ∈ M :=
    (hframe v w).2 ⟨0,1,by ring,by ring⟩
  obtain ⟨k,l,hA,hB⟩ := (hframe (f*w) v).1 (hy v w hvw)
  have hl : l = -r := by
    apply mul_right_cancel₀ hw
    exact hB.symm.trans (hv.trans (mul_comm _ _))
  have hF : f*w = w*(k*s+(-r)^2) := by
    calc
      _ = k*u+l*v := hA
      _ = _ := by rw [hus,hv,hl]; ring
  have hFd : f = k*s+(-r)^2 := by
    apply mul_right_cancel₀ hw
    exact hF.trans (mul_comm _ _)
  refine ⟨s,-r,hs,hus.trans (mul_comm _ _),hv,⟨k,?_⟩,?_⟩
  · rw [hFd]
    ring
  · intro a b
    constructor
    · intro hb
      obtain ⟨r',s',hr',hs'⟩ := (hframe a b).1 hb
      refine ⟨r',s',?_,hs'.trans (mul_comm _ _)⟩
      rw [hr',hus,hv]
      ring
    · rintro ⟨r',s',hr',hs'⟩
      refine (hframe a b).2 ⟨r',s',?_,hs'.trans (mul_comm _ _)⟩
      rw [hr',hus,hv]
      ring
open Polynomial
theorem squarefree_complement_common_unit (f u v u' a : R)
    (hf : Squarefree f) (h : f-v^2=u*u')
    (hu : a ∣ u) (hu' : a ∣ u') (hv : a ∣ v) : IsUnit a := by
  obtain ⟨r,hr⟩ := hu
  obtain ⟨s,hs⟩ := hu'
  obtain ⟨t,ht⟩ := hv
  apply hf a
  refine ⟨r*s+t^2,?_⟩
  rw [show f=u*u'+v^2 by linear_combination h, hr,hs,ht]
  ring
theorem complementary_support_degree_lt {K : Type*} [Field K]
    (g : ℕ) (f u v u' : K[X]) (hf : f.natDegree = 2*g+1)
    (h : f-v^2=u*u') (hu : u ≠ 0) (hu' : u' ≠ 0)
    (hg : g < u.natDegree) (hv : v.natDegree < u.natDegree) :
    u'.natDegree < u.natDegree := by
  have hB : (v^2).natDegree ≤ 2*v.natDegree := Polynomial.natDegree_pow_le
  have hC : u.natDegree+u'.natDegree ≤ max (2*g+1) (2*v.natDegree) := by
    calc
      _ = (u*u').natDegree := (Polynomial.natDegree_mul hu hu').symm
      _ = (f-v^2).natDegree := congrArg Polynomial.natDegree h.symm
      _ ≤ max f.natDegree (v^2).natDegree := Polynomial.natDegree_sub_le _ _
      _ ≤ _ := by rw [hf]; exact max_le_max_left _ hB
  rcases le_total (2*g+1) (2*v.natDegree) with he|he
  · rw [max_eq_right he] at hC
    omega
  · rw [max_eq_left he] at hC
    omega
end DotFaltMumford
end

-- FaltQuadraticIdealHermiteDraft
section
namespace DotFaltMumford
variable {R : Type*} [CommRing R]
abbrev Quad (f : R) := QuadraticAlgebra R f 0
def quadIdealPairs {f : R} (I : Ideal (Quad f)) : Set (R × R) :=
  {p | (⟨p.1,p.2⟩ : Quad f) ∈ I}
def realContraction {f : R} (I : Ideal (Quad f)) : Ideal R :=
  I.comap (algebraMap R (Quad f))
def imagImage {f : R} (I : Ideal (Quad f)) : Ideal R :=
  (I.restrictScalars R).map (QuadraticAlgebra.imₗ f 0)
theorem quadIdealPairs_y_stable {f : R} (I : Ideal (Quad f))
    (a b : R) (h : (a,b) ∈ quadIdealPairs I) :
    (f*b,a) ∈ quadIdealPairs I := by
  change (⟨a,b⟩ : Quad f) ∈ I at h
  change (⟨f*b,a⟩ : Quad f) ∈ I
  have hm := I.mul_mem_left (QuadraticAlgebra.omega : Quad f) h
  simpa only [QuadraticAlgebra.omega_mul_mk,zero_mul,add_zero] using hm
theorem quadratic_ideal_hermite_frame [IsDomain R] [IsPrincipalIdealRing R]
    (f : R) [IsDomain (Quad f)] (I : Ideal (Quad f))
    (hI : ∃ z ∈ I, z ≠ 0) :
    ∃ u v w : R, u ≠ 0 ∧ w ≠ 0 ∧ HermiteFrame (quadIdealPairs I) u v w := by
  let C := realContraction I
  let W := imagImage I
  let u := Submodule.IsPrincipal.generator C
  let w := Submodule.IsPrincipal.generator W
  have hC : Ideal.span ({u} : Set R) = C := Ideal.span_singleton_generator C
  have hW : Ideal.span ({w} : Set R) = W := Ideal.span_singleton_generator W
  have huC : u ∈ C := Submodule.IsPrincipal.generator_mem C
  have huI : (algebraMap R (Quad f)) u ∈ I := huC
  obtain ⟨z,hz,hz0⟩ := hI
  have hnC : QuadraticAlgebra.norm z ∈ C := by
    change (algebraMap R (Quad f)) (QuadraticAlgebra.norm z) ∈ I
    rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    exact I.mul_mem_right _ hz
  have hzn : star z ≠ 0 := by
    intro h
    apply hz0
    simpa only [star_star,star_zero] using congrArg star h
  have hn0 : QuadraticAlgebra.norm z ≠ 0 := by
    intro h
    apply mul_ne_zero hz0 hzn
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star,h,map_zero]
  have hu0 : u ≠ 0 := by
    intro hu
    rw [← hC,hu] at hnC
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hnC
    exact hn0 (by simpa only [zero_mul] using ha)
  have huw : u ∈ W := by
    change u ∈ (I.restrictScalars R).map (QuadraticAlgebra.imₗ f 0)
    have h := I.mul_mem_left (QuadraticAlgebra.omega : Quad f) huI
    refine Submodule.mem_map.mpr ⟨_,h,?_⟩
    change (QuadraticAlgebra.omega * (algebraMap R (Quad f)) u).im = u
    simp [QuadraticAlgebra.im_mul]
  have hw0 : w ≠ 0 := by
    intro hw
    rw [← hW,hw] at huw
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp huw
    exact hu0 (by simpa only [zero_mul] using ha)
  have hwW : w ∈ W := Submodule.IsPrincipal.generator_mem W
  obtain ⟨z',hz',hzim⟩ := Submodule.mem_map.mp hwW
  change z' ∈ I at hz'
  change z'.im = w at hzim
  let v := z'.re
  have hvw : (⟨v,w⟩ : Quad f) ∈ I := by
    convert hz' using 1
    ext
    · rfl
    · exact hzim.symm
  refine ⟨u,v,w,hu0,hw0,?_⟩
  intro a b
  change (⟨a,b⟩ : Quad f) ∈ I ↔ ∃ r s : R, a=r*u+s*v ∧ b=s*w
  constructor
  · intro hab
    have hb : b ∈ W := Submodule.mem_map.mpr ⟨(⟨a,b⟩ : Quad f),hab,rfl⟩
    rw [← hW] at hb
    obtain ⟨s,hs⟩ := Ideal.mem_span_singleton.mp hb
    have hs' : b=s*w := hs.trans (mul_comm _ _)
    have haC : a-s*v ∈ C := by
      change (algebraMap R (Quad f)) (a-s*v) ∈ I
      have he : (⟨a,b⟩ : Quad f) - (algebraMap R (Quad f)) s * ⟨v,w⟩ =
          (algebraMap R (Quad f)) (a-s*v) := by
        ext <;> simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,hs']
      rw [← he]
      exact I.sub_mem hab (I.mul_mem_left _ hvw)
    rw [← hC] at haC
    obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp haC
    refine ⟨r,s,?_,hs'⟩
    exact (sub_eq_iff_eq_add.mp hr).trans (by rw [mul_comm u r])
  · rintro ⟨r,s,ha,hb⟩
    have he : (algebraMap R (Quad f)) r*(algebraMap R (Quad f)) u +
        (algebraMap R (Quad f)) s*(⟨v,w⟩ : Quad f) = ⟨a,b⟩ := by
      ext <;> simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,ha,hb]
    rw [← he]
    exact I.add_mem (I.mul_mem_left _ huI) (I.mul_mem_left _ hvw)
theorem quadratic_ideal_primitive_frame [IsDomain R] [IsPrincipalIdealRing R]
    (f : R) [IsDomain (Quad f)] (I : Ideal (Quad f))
    (hI : ∃ z ∈ I, z ≠ 0) :
    ∃ w u v : R, w ≠ 0 ∧ u ≠ 0 ∧ u ∣ (f-v^2) ∧
      ∀ a b, (⟨a,b⟩ : Quad f) ∈ I ↔ ∃ r s : R, a=w*(r*u+s*v) ∧ b=w*s := by
  obtain ⟨u,v,w,hu,hw,hframe⟩ := quadratic_ideal_hermite_frame f I hI
  obtain ⟨u₀,v₀,hu₀,_,_,hcon,hmem⟩ := hermite_content_remove (quadIdealPairs I)
    f u v w hu hw hframe (quadIdealPairs_y_stable I)
  exact ⟨w,u₀,v₀,hw,hu₀,hcon,hmem⟩
end DotFaltMumford
end

-- FaltInfinityImplicitJet
section
namespace DotFaltInfinityJet
open Polynomial
variable {R : Type*} [CommRing R]
theorem implicit_series {P B : PowerSeries R}
    (hp : P.constantCoeff = 0) (hJ : IsUnit (P.coeff 1))
    (hb : B.constantCoeff = 0) :
    ∃ Q : PowerSeries R, Q.constantCoeff = 0 ∧ P.subst Q = B := by
  let I := P.substInvOfIsUnit hJ
  have hI : PowerSeries.HasSubst I := PowerSeries.HasSubst.substInvOfIsUnit P hJ
  have hB : PowerSeries.HasSubst B := PowerSeries.HasSubst.of_constantCoeff_zero hb
  refine ⟨I.subst B, PowerSeries.constantCoeff_subst_eq_zero hb I ?_, ?_⟩
  · exact PowerSeries.constantCoeff_substInvOfIsUnit P hJ
  · rw [← PowerSeries.subst_comp_subst_apply hI hB,
      PowerSeries.subst_substInvOfIsUnit_right P hp hJ, PowerSeries.subst_X hB]
theorem implicit_chart_series (F : R[X]) (u v : R)
    (hcurve : F.eval u = v^2) (hJ : IsUnit (F.derivative.eval u)) :
    ∃ U : PowerSeries R, U.constantCoeff = u ∧
      Polynomial.aeval U F = (PowerSeries.C v + PowerSeries.X)^2 := by
  let P : PowerSeries R := ((F.taylor u - C (F.eval u) : R[X]) : PowerSeries R)
  let B : PowerSeries R := (PowerSeries.C v + PowerSeries.X)^2 - PowerSeries.C (v^2)
  have hp : P.constantCoeff = 0 := by
    simp [P, ← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.taylor_coeff_zero]
  have hj : IsUnit (P.coeff 1) := by simpa [P, Polynomial.taylor_coeff_one] using hJ
  have hb : B.constantCoeff = 0 := by simp [B]
  obtain ⟨Q, hQ, hPQ⟩ := implicit_series hp hj hb
  let U := Q + PowerSeries.C u
  refine ⟨U, by simp [U, hQ], ?_⟩
  change PowerSeries.subst Q ((F.taylor u - C (F.eval u) : R[X]) : PowerSeries R) =
    (PowerSeries.C v + PowerSeries.X)^2 - PowerSeries.C (v^2) at hPQ
  rw [PowerSeries.subst_coe (PowerSeries.HasSubst.of_constantCoeff_zero hQ),
      map_sub, Polynomial.taylor_apply, Polynomial.aeval_comp] at hPQ
  have he : Polynomial.aeval Q (X + C u) = U := by
    rw [map_add, Polynomial.aeval_X, Polynomial.aeval_C]
    rfl
  rw [he] at hPQ
  have hC : Polynomial.aeval Q (C (F.eval u)) = PowerSeries.C (v^2) := by
    rw [hcurve, Polynomial.aeval_C]
    rfl
  rw [hC] at hPQ
  calc
    _ = Polynomial.aeval U F - PowerSeries.C (v^2) + PowerSeries.C (v^2) :=
      (sub_add_cancel _ _).symm
    _ = (PowerSeries.C v + PowerSeries.X)^2 - PowerSeries.C (v^2) +
        PowerSeries.C (v^2) :=
      congrArg (fun s : PowerSeries R => s + PowerSeries.C (v^2)) hPQ
    _ = _ := sub_add_cancel _ _
theorem implicit_chart_series_away (F : R[X]) (u v : R)
    (hcurve : F.eval u = v^2)
    (S : Type*) [CommRing S] [Algebra R S]
    [IsLocalization.Away (F.derivative.eval u) S] :
    ∃ U : PowerSeries S, U.constantCoeff = algebraMap R S u ∧
      Polynomial.aeval U (F.map (algebraMap R S)) =
        (PowerSeries.C (algebraMap R S v) + PowerSeries.X)^2 ∧
      ∀ n : ℕ, ∃ (e : ℕ) (a : R),
        U.coeff n * (algebraMap R S (F.derivative.eval u))^e = algebraMap R S a := by
  obtain ⟨U, hU, hF⟩ := implicit_chart_series (F.map (algebraMap R S))
      (algebraMap R S u) (algebraMap R S v)
      (by rw [Polynomial.eval_map, Polynomial.eval₂_hom, hcurve, map_pow])
      (by
        rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_hom]
        exact IsLocalization.Away.algebraMap_isUnit _)
  exact ⟨U, hU, hF, fun n => IsLocalization.Away.surj _ (U.coeff n)⟩
theorem hyperelliptic_chart_derivative_at_zero (d : ℕ) (c : R) (hd : 0 < d) :
    (X * (1 + C c * X^d)).derivative.coeff 0 = 1 := by
  have h : (X * (1 + C c * X^d) : R[X]) = X + C c * X^(d+1) := by
    rw [mul_add, mul_one, pow_succ]
    ac_rfl
  have hne : 1 ≠ d+1 := by omega
  rw [h, coeff_derivative, coeff_add]
  simp [Nat.ne_of_gt hd]
end DotFaltInfinityJet
end

-- FaltHigherJetDegree
section
namespace DotFaltAuxiliarySection
variable {K F : Type*} [Field K] [Field F] [Algebra K F]
def weightedJetSpace (x y : F) (d b : ℕ) : Submodule K F :=
  Submodule.span K {z | (∃ i : ℕ, 2*i ≤ b ∧ z = x^i) ∨
    (∃ i : ℕ, 2*i+d ≤ b ∧ z = x^i*y)}
theorem jet_mem_even (x y : F) (d b i : ℕ) (h : 2*i ≤ b) :
    x^i ∈ weightedJetSpace (K := K) x y d b :=
  Submodule.subset_span (Or.inl ⟨i,h,rfl⟩)
theorem jet_mem_odd (x y : F) (d b i : ℕ) (h : 2*i+d ≤ b) :
    x^i*y ∈ weightedJetSpace (K := K) x y d b :=
  Submodule.subset_span (Or.inr ⟨i,h,rfl⟩)
theorem hyperelliptic_derivative_mem (D : Derivation K F F)
    (x y : F) (c : K) (d b : ℕ) (hd : 2 ≤ d)
    (hcurve : y^2 = x^d + algebraMap K F c)
    (hx : D x = 2*y) (hy : D y = (d : F)*x^(d-1))
    {z : F} (hz : z ∈ weightedJetSpace (K := K) x y d b) :
    D z ∈ weightedJetSpace (K := K) x y d (b+(d-2)) := by
  let S := weightedJetSpace (K := K) x y d (b+(d-2))
  apply Submodule.span_induction (p := fun a _ => D a ∈ S) ?_ ?_ ?_ ?_ hz
  · rintro z (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩)
    · rcases i with _ | i
      · simp
      · have hw : x^i*y ∈ S := jet_mem_odd x y d _ i (by omega)
        rw [D.leibniz_pow, hx, Nat.succ_sub_one, smul_eq_mul,
          ← Nat.cast_smul_eq_nsmul F, smul_eq_mul]
        rw [show ((i+1 : ℕ) : F)* (x^i * (2*y)) =
          ((i+1 : ℕ) : F)*2*(x^i*y) by ring]
        simpa [Algebra.smul_def, map_ofNat] using S.smul_mem (((i+1 : ℕ) : K)*2) hw
    · rcases i with _ | i
      · have hwd : x^(d-1) ∈ S := jet_mem_even x y d _ _ (by omega)
        rw [pow_zero, one_mul, hy]
        simpa [Algebra.smul_def] using S.smul_mem (d : K) hwd
      · have hw₁ : x^((i+1)+(d-1)) ∈ S :=
          jet_mem_even x y d _ _ (by omega)
        have hw₂ : x^(i+d) ∈ S := jet_mem_even x y d _ _ (by omega)
        have hw₃ : x^i ∈ S := jet_mem_even x y d _ _ (by omega)
        have hterm : D (x^(i+1)*y) =
            (d : K) • x^((i+1)+(d-1)) +
              ((i+1 : ℕ) : K) • (2 • x^(i+d) + (2*c) • x^i) := by
          rw [D.leibniz, hy, D.leibniz_pow, hx, Nat.add_sub_cancel,
            ← Nat.cast_smul_eq_nsmul F, smul_eq_mul, smul_eq_mul, smul_eq_mul]
          simp only [Algebra.smul_def, map_natCast, map_mul, map_ofNat,
            pow_add, Algebra.algebraMap_self, RingHom.id_apply]
          linear_combination 2*((i+1 : ℕ) : F)* x^i * hcurve
        rw [hterm]
        exact S.add_mem (S.smul_mem _ hw₁) (S.smul_mem _
          (S.add_mem (S.nsmul_mem hw₂ _) (S.smul_mem _ hw₃)))
  · simp
  · intro a b' _ _ ha hb
    rw [map_add]
    exact S.add_mem ha hb
  · intro a q _ hq
    rw [D.map_smul]
    exact S.smul_mem a hq
theorem hyperelliptic_iterate_mem (D : Derivation K F F) (x y : F)
    (c : K) (d b : ℕ) (hd : 2 ≤ d)
    (hcurve : y^2 = x^d + algebraMap K F c)
    (hx : D x = 2*y) (hy : D y = (d : F)*x^(d-1))
    {z : F} (hz : z ∈ weightedJetSpace (K := K) x y d b) (n : ℕ) :
    (D^[n]) z ∈ weightedJetSpace (K := K) x y d (b+n*(d-2)) := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul, ← Nat.add_assoc]
    exact hyperelliptic_derivative_mem D x y c d _ hd hcurve hx hy ih
end DotFaltAuxiliarySection
end

-- FaltReducedNormDegree
section
open Polynomial
open scoped Classical
namespace DotFaltAuxiliarySection
variable {K : Type*} [Field K]
theorem reduced_norm_degree (g : ℕ) (c : K) (p q : K[X]) :
    (p^2-(X^(2*g+1)+C c)*q^2).natDegree =
      max (2*p.natDegree) (if q = 0 then 0 else 2*g+1+2*q.natDegree) := by
  classical
  by_cases hq : q = 0
  · subst q
    simp [natDegree_pow]
  · have hd : (X^(2*g+1)+C c : K[X]).natDegree = 2*g+1 := by
      rw [natDegree_X_pow_add_C]
    have hne : (X^(2*g+1)+C c : K[X]) ≠ 0 := by
      intro h
      rw [h, natDegree_zero] at hd
      omega
    have hdeg : ((X^(2*g+1)+C c)*q^2).natDegree = 2*g+1+2*q.natDegree := by
      rw [natDegree_mul hne (pow_ne_zero _ hq), hd, natDegree_pow]
    have hp : (p^2).natDegree = 2*p.natDegree := natDegree_pow p 2
    rw [ite_eq_right hq]
    by_cases h : 2*p.natDegree < 2*g+1+2*q.natDegree
    · rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [hp,hdeg]; exact h), hdeg,
        max_eq_right h.le]
    · have hh : 2*g+1+2*q.natDegree < 2*p.natDegree := by omega
      rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [hp,hdeg]; exact hh), hp,
        max_eq_left hh.le]
theorem reduced_norm_degree_bound_iff (g b : ℕ) (c : K) (p q : K[X]) :
    (p^2-(X^(2*g+1)+C c)*q^2).natDegree ≤ b ↔
      2*p.natDegree ≤ b ∧ (q = 0 ∨ 2*g+1+2*q.natDegree ≤ b) := by
  classical
  rw [reduced_norm_degree,max_le_iff]
  by_cases hq : q = 0 <;> simp [hq]
theorem degree_le_of_reciprocal_certificate {P U V : K[X]} (hP : P ≠ 0)
    (hV : V.coeff 0 ≠ 0) (b : ℕ)
    (h : U*X^P.natDegree = (P.reverse*V)*X^b) : P.natDegree ≤ b := by
  by_contra hn
  have hb : b < P.natDegree := by omega
  have he := congrArg (fun P : K[X] => P.coeff b) h
  rw [coeff_mul_X_pow', ite_eq_right (by omega),
    coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self] at he
  have hh : (P.reverse*V).coeff 0 = P.leadingCoeff * V.coeff 0 := by
    calc
      _ = P.reverse.coeff 0 * V.coeff 0 := by simp [coeff_zero_eq_eval_zero, eval_mul]
      _ = _ := by rw [coeff_zero_reverse]
  exact (mul_ne_zero (leadingCoeff_ne_zero.mpr hP) hV) (hh.symm.trans he.symm)
theorem reduced_pole_bound_from_norm_certificate (g b : ℕ) (c : K)
    (p q U V : K[X]) (hV : V.coeff 0 ≠ 0)
    (h : let P := p^2-(X^(2*g+1)+C c)*q^2
         U*X^P.natDegree = (P.reverse*V)*X^b) :
    2*p.natDegree ≤ b ∧ (q = 0 ∨ 2*g+1+2*q.natDegree ≤ b) := by
  apply (reduced_norm_degree_bound_iff g b c p q).mp
  by_cases hn : p^2-(X^(2*g+1)+C c)*q^2 = 0
  · simp [hn]
  · exact degree_le_of_reciprocal_certificate hn hV b h
end DotFaltAuxiliarySection
end

-- FaltInfinityCertificate
section
namespace DotFaltInfinityCertificate
open Polynomial
variable {K : Type*} [Field K]
theorem certificate_of_norm_identity
    (b : ℕ) (P W R S T : K[X]) (hW : W.coeff 0 ≠ 0) (hT : T.coeff 0 ≠ 0)
    (h : ((algebraMap K[X] (RatFunc K))) (R^2 - X*W*S^2) = (-((algebraMap K[X] (RatFunc K))) (X*W))^b * ((Polynomial.eval₂ (algebraMap K (RatFunc K)) ((RatFunc.X : RatFunc K))⁻¹)) P * ((algebraMap K[X] (RatFunc K))) (T^2)) :
    ∃ U V : K[X], V.coeff 0 ≠ 0 ∧
      U*X^P.natDegree = (P.reverse*V)*X^b := by
  let V : K[X] := (-W)^b*T^2
  have hinv : (((RatFunc.X : RatFunc K))⁻¹ : RatFunc K) ≠ 0 := inv_ne_zero RatFunc.X_ne_zero
  let _ := invertibleOfNonzero hinv
  have hp := Polynomial.eval₂_reverse_mul_pow
    (algebraMap K (RatFunc K)) (((RatFunc.X : RatFunc K))⁻¹ : RatFunc K) P
  have hp' : ((Polynomial.eval₂ (algebraMap K (RatFunc K)) ((RatFunc.X : RatFunc K))⁻¹)) P * ((RatFunc.X : RatFunc K))^P.natDegree = ((algebraMap K[X] (RatFunc K))) P.reverse := by
    have hp'' : ((algebraMap K[X] (RatFunc K))) P.reverse * (((RatFunc.X : RatFunc K))⁻¹)^P.natDegree = ((Polynomial.eval₂ (algebraMap K (RatFunc K)) ((RatFunc.X : RatFunc K))⁻¹)) P := by
      have heval : Polynomial.eval₂ (algebraMap K (RatFunc K)) ((RatFunc.X : RatFunc K)) P.reverse =
          ((algebraMap K[X] (RatFunc K))) P.reverse := by
        simpa only [IsScalarTower.coe_toAlgHom', RatFunc.algebraMap_X] using
          (Polynomial.eval₂_algebraMap_X P.reverse
            (IsScalarTower.toAlgHom K K[X] (RatFunc K)))
      rw [invOf_eq_inv, inv_inv, heval] at hp
      exact hp
    rw [← hp'', mul_assoc, ← mul_pow, inv_mul_cancel₀ RatFunc.X_ne_zero, one_pow, mul_one]
  refine ⟨R^2-X*W*S^2, V, ?_, ?_⟩
  · simpa [V, coeff_zero_eq_eval_zero] using
      (mul_ne_zero (pow_ne_zero b (neg_ne_zero.mpr
        (show W.eval 0 ≠ 0 by simpa [coeff_zero_eq_eval_zero] using hW)))
        (pow_ne_zero 2 (show T.eval 0 ≠ 0 by simpa [coeff_zero_eq_eval_zero] using hT)))
  · apply RatFunc.algebraMap_injective
    simp only [map_mul, map_pow, RatFunc.algebraMap_X]
    rw [h]
    calc
      _ = (((Polynomial.eval₂ (algebraMap K (RatFunc K)) ((RatFunc.X : RatFunc K))⁻¹)) P * ((RatFunc.X : RatFunc K))^P.natDegree) * ((algebraMap K[X] (RatFunc K))) V * ((RatFunc.X : RatFunc K))^b := by
        simp only [V, map_mul, map_pow, map_neg, RatFunc.algebraMap_X]
        rw [show -(((RatFunc.X : RatFunc K)) * ((algebraMap K[X] (RatFunc K))) W) = ((RatFunc.X : RatFunc K)) * -(((algebraMap K[X] (RatFunc K))) W) by ring, mul_pow]
        ring
      _ = _ := by rw [hp']
theorem certificate_of_cleared_chart
    (b : ℕ) (P W R S T : K[X]) (hW : W.coeff 0 ≠ 0) (hT : T.coeff 0 ≠ 0)
    (z : QuadraticAlgebra (RatFunc K) (((algebraMap K[X] (RatFunc K))) (X*W)) 0)
    (hz : QuadraticAlgebra.norm z = ((Polynomial.eval₂ (algebraMap K (RatFunc K)) ((RatFunc.X : RatFunc K))⁻¹)) P)
    (h : algebraMap (RatFunc K) _ (((algebraMap K[X] (RatFunc K))) T) *
            (⟨0,1⟩ : QuadraticAlgebra (RatFunc K) (((algebraMap K[X] (RatFunc K))) (X*W)) 0)^b * z =
          ⟨((algebraMap K[X] (RatFunc K))) R, ((algebraMap K[X] (RatFunc K))) S⟩) :
    ∃ U V : K[X], V.coeff 0 ≠ 0 ∧
      U*X^P.natDegree = (P.reverse*V)*X^b := by
  apply certificate_of_norm_identity b P W R S T hW hT
  have hn := congrArg QuadraticAlgebra.norm h
  have hv : QuadraticAlgebra.norm
      (⟨0,1⟩ : QuadraticAlgebra (RatFunc K) (((algebraMap K[X] (RatFunc K))) (X*W)) 0) =
        -((algebraMap K[X] (RatFunc K))) (X*W) := by simp [QuadraticAlgebra.norm_def]
  rw [map_mul, map_mul, map_pow, QuadraticAlgebra.norm_algebraMap, hv, hz] at hn
  calc
    ((algebraMap K[X] (RatFunc K))) (R ^ 2 - X * W * S ^ 2) =
        (((algebraMap K[X] (RatFunc K))) T)^2 * (-((algebraMap K[X] (RatFunc K))) (X*W))^b * ((Polynomial.eval₂ (algebraMap K (RatFunc K)) ((RatFunc.X : RatFunc K))⁻¹)) P := by
      simpa only [QuadraticAlgebra.norm_def, zero_mul, add_zero, map_sub, map_mul, map_pow,
        pow_two, mul_assoc] using hn.symm
    _ = _ := by rw [map_pow]; ring
theorem reduced_pair_bound_of_cleared_chart
    (g b : ℕ) (c : K) (p q W R S T : K[X]) (hW : W.coeff 0 ≠ 0)
    (hT : T.coeff 0 ≠ 0) (lam : RatFunc K)
    (hy : ((algebraMap K[X] (RatFunc K))) (X*W) * lam^2 = (((RatFunc.X : RatFunc K))⁻¹)^(2*g+1) + algebraMap K (RatFunc K) c)
    (h : algebraMap (RatFunc K) _ (((algebraMap K[X] (RatFunc K))) T) *
            (⟨0,1⟩ : QuadraticAlgebra (RatFunc K) (((algebraMap K[X] (RatFunc K))) (X*W)) 0)^b *
            ⟨((Polynomial.eval₂ (algebraMap K (RatFunc K)) ((RatFunc.X : RatFunc K))⁻¹)) p, lam * ((Polynomial.eval₂ (algebraMap K (RatFunc K)) ((RatFunc.X : RatFunc K))⁻¹)) q⟩ =
          ⟨((algebraMap K[X] (RatFunc K))) R, ((algebraMap K[X] (RatFunc K))) S⟩) :
    2*p.natDegree ≤ b ∧ (q = 0 ∨ 2*g+1+2*q.natDegree ≤ b) := by
  let z : QuadraticAlgebra (RatFunc K) (((algebraMap K[X] (RatFunc K))) (X*W)) 0 :=
    ⟨((Polynomial.eval₂ (algebraMap K (RatFunc K)) ((RatFunc.X : RatFunc K))⁻¹)) p, lam * ((Polynomial.eval₂ (algebraMap K (RatFunc K)) ((RatFunc.X : RatFunc K))⁻¹)) q⟩
  let P : K[X] := p^2-(X^(2*g+1)+C c)*q^2
  have hz : QuadraticAlgebra.norm z = ((Polynomial.eval₂ (algebraMap K (RatFunc K)) ((RatFunc.X : RatFunc K))⁻¹)) P := by
    simp only [P, z, QuadraticAlgebra.norm_def, zero_mul, add_zero, eval₂_sub, eval₂_pow,
      eval₂_mul, eval₂_add, eval₂_X, eval₂_C]
    rw [← hy]
    ring
  obtain ⟨U, V, hV, hUV⟩ := certificate_of_cleared_chart b P W R S T hW hT z hz h
  exact DotFaltAuxiliarySection.reduced_pole_bound_from_norm_certificate
    g b c p q U V hV hUV
theorem infinity_chart_hyperelliptic_relation (g : ℕ) (c : K) :
    ((algebraMap K[X] (RatFunc K))) (X*(1+C c*X^(2*g+1))) * ((((RatFunc.X : RatFunc K))⁻¹)^(g+1))^2 =
      (((RatFunc.X : RatFunc K))⁻¹)^(2*g+1) + algebraMap K (RatFunc K) c := by
  have hU : ((RatFunc.X : RatFunc K)) * ((RatFunc.X : RatFunc K))⁻¹ = 1 := mul_inv_cancel₀ RatFunc.X_ne_zero
  have hA : ((RatFunc.X : RatFunc K))^g * (((RatFunc.X : RatFunc K))⁻¹)^g = 1 := by rw [← mul_pow, hU, one_pow]
  rw [show 2*g = g*2 by omega]
  simp only [map_mul, map_add, map_one, map_pow, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, pow_add, pow_one, pow_mul]
  calc
    _ = (((RatFunc.X : RatFunc K))*((RatFunc.X : RatFunc K))⁻¹) * ((((RatFunc.X : RatFunc K))⁻¹)^g)^2 * ((RatFunc.X : RatFunc K))⁻¹ +
        algebraMap K (RatFunc K) c * (((RatFunc.X : RatFunc K))*((RatFunc.X : RatFunc K))⁻¹)^2 * (((RatFunc.X : RatFunc K))^g*(((RatFunc.X : RatFunc K))⁻¹)^g)^2 := by ring
    _ = _ := by rw [hU, hA]; ring
end DotFaltInfinityCertificate
end

-- FaltInfinityMonomial
section
namespace DotFaltAuxiliarySection
theorem infinity_weighted_monomial {F : Type*} [Field F]
    (g i j b : ℕ) (u v W : F) (hu : u ≠ 0) (hv : v^2 = u*W)
    (hb : 2*i+(2*g+1)*j ≤ b) :
    v^b * (u⁻¹)^i * (v/u^(g+1))^j =
      v^(b-(2*i+(2*g+1)*j))*W^(i+(g+1)*j) := by
  have he : b = (b-(2*i+(2*g+1)*j))+(2*i+(2*g+1)*j) := by omega
  have he' : 2*i+(2*g+1)*j+j = 2*(i+(g+1)*j) := by ring
  have hnum : v^(2*i+(2*g+1)*j)*v^j = (u*W)^(i+(g+1)*j) := by
    rw [← pow_add, he', pow_mul, hv]
  have hden : u^i*(u^(g+1))^j = u^(i+(g+1)*j) := by rw [← pow_mul, ← pow_add]
  have hp : (u⁻¹)^i = 1/u^i := by rw [inv_pow, one_div]
  have hvb : v^b = v^(b-(2*i+(2*g+1)*j))*v^(2*i+(2*g+1)*j) :=
    (congrArg (fun n : ℕ => v^n) he).trans (pow_add _ _ _)
  rw [hvb, hp, div_pow]
  calc
    _ = v^(b-(2*i+(2*g+1)*j)) *
        (v^(2*i+(2*g+1)*j)*v^j)/(u^i*(u^(g+1))^j) := by
      field_simp [hu] <;> ring
    _ = _ := by
      rw [hnum, hden, mul_pow]
      field_simp [hu] <;> ring
end DotFaltAuxiliarySection
end

-- FaltActualInfinityJet
section
namespace DotFaltActualInfinityJet
open Polynomial
variable {R : Type*} [CommRing R]
theorem first_surviving_coeff (m : ℕ) {P Q : PowerSeries R}
    (B : PowerSeries R) (hP : PowerSeries.X^m ∣ P)
    (hQ : (PowerSeries.X*Q).constantCoeff = 0) :
    (B * P.subst (PowerSeries.X*Q)).coeff m =
      B.constantCoeff * Q.constantCoeff^m * P.coeff m := by
  have hSub := PowerSeries.HasSubst.of_constantCoeff_zero hQ
  obtain ⟨H, rfl⟩ := hP
  rw [PowerSeries.subst_mul hSub, PowerSeries.subst_pow hSub,
    PowerSeries.subst_X hSub, mul_pow]
  rw [show B * (PowerSeries.X^m * Q^m * H.subst (PowerSeries.X*Q)) =
    (B * Q^m * H.subst (PowerSeries.X*Q))*PowerSeries.X^m by ac_rfl,
    mul_comm (PowerSeries.X^m) H]
  simp only [PowerSeries.coeff_mul_X_pow', le_rfl, ite_true, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow]
  have h := PowerSeries.constantCoeff_subst_of_constantCoeff_zero hQ H
  have h' : (H.subst (PowerSeries.X*Q)).constantCoeff = H.constantCoeff := by
    simpa only [Algebra.algebraMap_self, RingHom.id_apply] using h
  exact congrArg (fun t : R => B.constantCoeff * Q.constantCoeff^m * t) h'
noncomputable def normalizedNumerator {I : Type*} (T : Finset I)
    (b : ℕ) (α : I → R) (i j : I → ℕ) (g : ℕ)
    (V W : PowerSeries R) : PowerSeries R :=
  ∑ k ∈ T, PowerSeries.C (α k) * V^(b-(2*i k+(2*g+1)*j k)) *
    W^(i k+(g+1)*j k)
theorem chart_normalized_jet_localized (F : R[X]) (u v : R)
    (hcurve : F.eval u = v^2)
    (S : Type*) [CommRing S] [Algebra R S]
    [IsLocalization.Away (F.derivative.eval u) S]
    {I : Type*} (T : Finset I) (b : ℕ) (α : I → R) (i j : I → ℕ) (g : ℕ)
    (W : R[X]) :
    ∃ U : PowerSeries S, U.constantCoeff = algebraMap R S u ∧
      Polynomial.aeval U (F.map (algebraMap R S)) =
        (PowerSeries.C (algebraMap R S v) + PowerSeries.X)^2 ∧
      ∀ n : ℕ, ∃ (e : ℕ) (a : R),
        (normalizedNumerator T b ((algebraMap R S) ∘ α) i j g
          (PowerSeries.C (algebraMap R S v) + PowerSeries.X)
          (Polynomial.aeval U (W.map (algebraMap R S)))).coeff n *
            (algebraMap R S (F.derivative.eval u))^e = algebraMap R S a := by
  obtain ⟨U, hU, hF, _⟩ :=
    DotFaltInfinityJet.implicit_chart_series_away F u v hcurve S
  refine ⟨U, hU, hF, fun n => ?_⟩
  exact IsLocalization.Away.surj _ _
theorem quadratic_localized_coeff {K : Type*} [Field K] (f J : K[X])
    (hJ : J.coeff 0 ≠ 0)
    (S : Type*) [CommRing S] [Algebra (QuadraticAlgebra K[X] f 0) S]
    [IsLocalization.Away (⟨J,0⟩ : QuadraticAlgebra K[X] f 0) S]
    (q : PowerSeries S) (n : ℕ) :
    ∃ R₀ R₁ T : K[X], T.coeff 0 ≠ 0 ∧
      q.coeff n * algebraMap (QuadraticAlgebra K[X] f 0) S ⟨T,0⟩ =
        algebraMap (QuadraticAlgebra K[X] f 0) S ⟨R₀,R₁⟩ := by
  obtain ⟨e,a,ha⟩ := IsLocalization.Away.surj
    (⟨J,0⟩ : QuadraticAlgebra K[X] f 0) (q.coeff n)
  refine ⟨a.re, a.im, J^e, ?_, ?_⟩
  · rw [coeff_zero_eq_eval_zero, eval_pow]
    exact pow_ne_zero _ (by simpa only [coeff_zero_eq_eval_zero] using hJ)
  · have hp : (⟨J,0⟩ : QuadraticAlgebra K[X] f 0)^e = ⟨J^e,0⟩ := by
      exact (map_pow (algebraMap K[X] (QuadraticAlgebra K[X] f 0)) J e).symm
    rw [← hp, map_pow]
    exact ha
end DotFaltActualInfinityJet
end

-- FaltAuxiliarySection
section
open scoped BigOperators
namespace DotFaltAuxiliarySection
def secantSum {R : Type*} [CommRing R] (d : ℕ) (x₁ x₂ : R) : R :=
  ∑ i ∈ Finset.range d, x₂^i * x₁^(d-1-i)
theorem secant_identity {R : Type*} [CommRing R] (d : ℕ) (c x₁ y₁ x₂ y₂ : R)
    (h₁ : y₁^2 = x₁^d+c) (h₂ : y₂^2 = x₂^d+c) :
    (y₂-y₁) * (y₂+y₁) = secantSum d x₁ x₂ * (x₂-x₁) := by
  unfold secantSum
  rw [(Commute.all x₂ x₁).geom_sum₂_mul d]
  calc
    _ = y₂^2-y₁^2 := by ring
    _ = _ := by rw [h₂,h₁]; ring
theorem diagonal_ideal_on_unit_sum {R : Type*} [CommRing R] (d : ℕ)
    (c x₁ y₁ x₂ y₂ : R) (h₁ : y₁^2 = x₁^d+c) (h₂ : y₂^2 = x₂^d+c)
    (hU : IsUnit (y₂+y₁)) :
    Ideal.span ({x₂-x₁, y₂-y₁} : Set R) = Ideal.span ({x₂-x₁} : Set R) := by
  obtain ⟨u, hu⟩ := hU
  have h := secant_identity d c x₁ y₁ x₂ y₂ h₁ h₂
  rw [← hu] at h
  have hy : y₂-y₁ ∈ Ideal.span ({x₂-x₁} : Set R) := by
    apply Ideal.mem_span_singleton'.2
    refine ⟨(↑u⁻¹ : R) * secantSum d x₁ x₂, ?_⟩
    rw [mul_assoc, ← h]
    calc
      _ = (y₂-y₁) * ((↑u : R) * ↑u⁻¹) := by ac_rfl
      _ = _ := by simp
  apply le_antisymm
  · apply Ideal.span_le.2
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact Ideal.mem_span_singleton_self _
    · exact hy
  · apply Ideal.span_mono
    exact Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
theorem pole_candidate_glues {F : Type*} [Field F] (d : ℕ)
    (c x₁ y₁ x₂ y₂ : F) (h₁ : y₁^2 = x₁^d+c) (h₂ : y₂^2 = x₂^d+c)
    (hx : x₂-x₁ ≠ 0) (hy : y₂-y₁ ≠ 0) :
    (y₂+y₁)/(x₂-x₁) = secantSum d x₁ x₂/(y₂-y₁) := by
  apply (div_eq_div_iff hx hy).2
  rw [mul_comm (y₂+y₁)]
  exact secant_identity d c x₁ y₁ x₂ y₂ h₁ h₂
theorem pole_candidate_infinity_formula {F : Type*} [Field F]
    (g : ℕ) (u v x y : F) (hu : u ≠ 0) (hd : x*u-1 ≠ 0) :
    u^g * ((y + v/u^(g+1))/(x-u⁻¹)) = (v + y*u^(g+1))/(x*u-1) := by
  have h : x-u⁻¹ = (x*u-1)/u := by field_simp [hu]
  rw [h, pow_succ]
  field_simp [hu, hd] <;> ring
end DotFaltAuxiliarySection
end

-- FaltSectionBoundary
section
namespace DotFaltAuxiliarySection
theorem power_difference {R : Type*} [CommRing R] (n : ℕ) (a b : R) :
    secantSum n a b * (a-b) = a^n-b^n := by
  unfold secantSum
  have h := (Commute.all b a).geom_sum₂_mul n
  linear_combination -h
theorem branch_local_relation {R : Type*} [CommRing R]
    (d : ℕ) (c x₁ y₁ x₂ y₂ : R)
    (h₁ : y₁^2 = x₁^d+c) (h₂ : y₂^2 = x₂^d+c)
    (hU : IsUnit (secantSum d x₁ x₂)) :
    Ideal.span ({x₂-x₁, y₂-y₁} : Set R) = Ideal.span ({y₂-y₁} : Set R) ∧
    Ideal.span ({x₂-x₁, y₂+y₁} : Set R) = Ideal.span ({y₂+y₁} : Set R) := by
  obtain ⟨u, hu⟩ := hU
  have h := secant_identity d c x₁ y₁ x₂ y₂ h₁ h₂
  rw [← hu] at h
  have hx : x₂-x₁ = (↑u⁻¹ : R) * ((y₂-y₁)*(y₂+y₁)) := by
    rw [h, ← mul_assoc]
    simp
  constructor
  · apply le_antisymm
    · apply Ideal.span_le.2
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · apply Ideal.mem_span_singleton'.2
        exact ⟨(↑u⁻¹ : R)*(y₂+y₁), by rw [hx]; ring⟩
      · exact Ideal.mem_span_singleton_self _
    · apply Ideal.span_mono
      simp
  · apply le_antisymm
    · apply Ideal.span_le.2
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · apply Ideal.mem_span_singleton'.2
        exact ⟨(↑u⁻¹ : R)*(y₂-y₁), by rw [hx]; ring⟩
      · exact Ideal.mem_span_singleton_self _
    · apply Ideal.span_mono
      simp
theorem sharp_one_infinity {F : Type*} [Field F]
    (k : ℕ) (u v w x y : F) (hu : u ≠ 0) (hd : x*u-1 ≠ 0)
    (hw : v^2 = u*w) :
    v^(2*k+1) * ((y+v/u^(k+2))/(x-u⁻¹)) =
      w^k*(w+y*v*u^(k+1))/(x*u-1) := by
  have he : v^(2*k+1) = u^k*w^k*v := by
    rw [pow_succ, pow_mul, hw, mul_pow]
  have h := pole_candidate_infinity_formula (k+1) u v x y hu hd
  have hmul : v^(2*k+1) = (w^k*v/u)*u^(k+1) := by
    rw [he, pow_succ u k]
    field_simp [hu]
  rw [hmul, mul_assoc, h]
  have hv : v^2/u = w := (div_eq_iff hu).2 (by rw [hw]; ring)
  rw [show k+1+1 = k+2 by omega, pow_add u k 2]
  calc
    _ = w^k*(v^2/u+y*v*u^(k+1))/(x*u-1) := by
      rw [pow_succ u k]
      field_simp [hu, hd]
    _ = _ := by rw [hv]
theorem double_infinity_normalized {F : Type*} [Field F]
    (k : ℕ) (u₁ v₁ w₁ u₂ v₂ w₂ J B : F)
    (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hΔ : u₁-u₂ ≠ 0)
    (hw₁ : v₁^2 = u₁*w₁) (hw₂ : v₂^2 = u₂*w₂)
    (hJ : v₁^2-v₂^2 = (u₁-u₂)*J)
    (hB : u₁^(k+1)*w₂-u₂^(k+1)*w₁ = (u₁-u₂)*B) :
    (v₁-v₂) * (v₁^(2*k+1)*v₂^(2*k+1)) *
      ((v₂/u₂^(k+2)+v₁/u₁^(k+2))/(u₂⁻¹-u₁⁻¹)) =
      (w₁^k*w₂^k) * (J*u₁^(k+1)*w₂-(v₁-v₂)*v₂*B) := by
  have he₁ : v₁^(2*k+1) = u₁^k*w₁^k*v₁ := by
    rw [pow_succ, pow_mul, hw₁, mul_pow]
  have he₂ : v₂^(2*k+1) = u₂^k*w₂^k*v₂ := by
    rw [pow_succ, pow_mul, hw₂, mul_pow]
  have hx : u₂⁻¹-u₁⁻¹ = (u₁-u₂)/(u₁*u₂) := by field_simp [hu₁, hu₂]
  rw [he₁, he₂, hx, pow_add _ k 2, pow_add _ k 2]
  have ha : (v₁-v₂)*(v₁*(u₁^(k+1)*w₂)+v₂*(u₂^(k+1)*w₁)) =
      (u₁-u₂)*(J*(u₁^(k+1)*w₂)-(v₁-v₂)*v₂*B) := by
    linear_combination (u₁^(k+1)*w₂)*hJ - (v₁-v₂)*v₂*hB
  have hh : (u₁^k*w₁^k*v₁)*(u₂^k*w₂^k*v₂) *
      (v₂/(u₂^k*u₂^2)+v₁/(u₁^k*u₁^2)) * (u₁*u₂) =
        (w₁^k*w₂^k)*(v₁*(u₁^(k+1)*w₂)+v₂*(u₂^(k+1)*w₁)) := by
    have hv₁ : v₁^2/u₁ = w₁ := (div_eq_iff hu₁).2 (by rw [hw₁]; ring)
    have hv₂ : v₂^2/u₂ = w₂ := (div_eq_iff hu₂).2 (by rw [hw₂]; ring)
    calc
      _ = (w₁^k*w₂^k)*(v₁*(u₁^(k+1)*(v₂^2/u₂))+v₂*(u₂^(k+1)*(v₁^2/u₁))) := by
        simp only [pow_succ u₁ k, pow_succ u₂ k]
        field_simp [hu₁, hu₂]
      _ = _ := by rw [hv₁, hv₂]
  rw [div_div_eq_mul_div]
  calc
    _ = ((v₁-v₂) * ((u₁^k*w₁^k*v₁)*(u₂^k*w₂^k*v₂) *
      (v₂/(u₂^k*u₂^2)+v₁/(u₁^k*u₁^2)) * (u₁*u₂)))/(u₁-u₂) := by ring
    _ = _ := by
      rw [hh]
      apply (div_eq_iff hΔ).2
      linear_combination (w₁^k*w₂^k)*ha
theorem explicit_infinity_divided_differences {R : Type*} [CommRing R]
    (g : ℕ) (c a b : R) :
    let W := fun u : R => 1+c*u^(2*g+1)
    a*W a-b*W b = (a-b)*(1+c*secantSum (2*g+2) a b) ∧
    a^g*W b-b^g*W a =
      (a-b)*(secantSum g a b-c*a^g*b^g*secantSum (g+1) a b) := by
  dsimp
  constructor
  · have hp := power_difference (2*g+2) a b
    rw [show 2*g+2 = (2*g+1)+1 by omega, pow_succ a, pow_succ b] at hp
    linear_combination -c*hp
  · have h₁ := power_difference g a b
    have h₂ := power_difference (g+1) a b
    rw [show 2*g+1 = g+(g+1) by omega, pow_add a, pow_add b]
    linear_combination -h₁+c*a^g*b^g*h₂
open scoped BigOperators
theorem jet_constraint_budget (A B g : ℤ) (m : ℕ) :
    (∑ k ∈ Finset.range m, (A+B+1-g+(2*g-2)*(k : ℤ))) =
      (m : ℤ)*(A+B+1-g)+(g-1)*(m : ℤ)*((m : ℤ)-1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring
theorem numerator_minus_jet_budget (d₁ d₂ g : ℤ) (m : ℕ) :
    (d₁+m+1-g)*(d₂+m+1-g) -
      (∑ k ∈ Finset.range m, (d₁+d₂+2*(m : ℤ)+1-g+(2*g-2)*(k : ℤ))) =
    (d₁+1-g)*(d₂+1-g)-g*(m : ℤ)^2 := by
  have h := jet_constraint_budget (d₁+m) (d₂+m) g m
  rw [show d₁+d₂+2*(m : ℤ) = (d₁+m)+(d₂+m) by ring, h]
  ring
end DotFaltAuxiliarySection
end

-- FaltDiagonalJets
section
open Polynomial
namespace DotFaltAuxiliarySection
noncomputable def squareJet {F : Type*} [Field F] (A : F[X]) (y : F) : ℕ → F[X]
  | 0 => C y
  | n+1 =>
      let P := squareJet A y n
      P + C ((A.coeff (n+1) - (P^2).coeff (n+1)) / (2*y)) * X^(n+1)
private theorem square_upgrade {F : Type*} [Field F] (P : F[X]) (a : F) (n : ℕ) :
    (P + C a * X^n)^2 = P^2 + C (2*a)*P*X^n + C (a^2)*X^(2*n) := by
  rw [show C (2*a) = (2:F[X])*C a by rw [map_mul, map_ofNat],
    show C (a^2) = (C a : F[X])^2 by simp,
    show (X : F[X])^(2*n) = ((X : F[X])^n)^2 by rw [← pow_mul, Nat.mul_comm]]
  ring
theorem squareJet_constant {F : Type*} [Field F] (A : F[X]) (y : F) (n : ℕ) :
    (squareJet A y n).coeff 0 = y := by
  induction n with
  | zero => simp [squareJet]
  | succ n ih =>
    simp only [squareJet, coeff_add, ih, coeff_C_mul_X_pow, Nat.zero_ne_add_one,
      if_false, add_zero]
theorem squareJet_agrees {F : Type*} [Field F] [CharZero F] (A : F[X]) (y : F)
    (hy : y ≠ 0) (hA : A.coeff 0 = y^2) (n : ℕ) :
    ∀ i ≤ n, ((squareJet A y n)^2).coeff i = A.coeff i := by
  induction n with
  | zero =>
    intro i hi
    have he : i = 0 := Nat.eq_zero_of_le_zero hi
    subst i
    simp [squareJet, hA, ← map_pow]
  | succ n ih =>
    intro j hj
    let P := squareJet A y n
    let a := (A.coeff (n+1) - (P^2).coeff (n+1)) / (2*y)
    change ((P + C a * X^(n+1))^2).coeff j = A.coeff j
    rw [square_upgrade, coeff_add, coeff_add, coeff_mul_X_pow', coeff_C_mul_X_pow]
    have h₂ : j ≠ 2*(n+1) := by omega
    rw [if_neg h₂, add_zero]
    by_cases h : j = n+1
    · subst j
      rw [if_pos (le_rfl), Nat.sub_self, coeff_C_mul, squareJet_constant]
      dsimp [a]
      field_simp [hy]
      <;> ring
    · rw [if_neg (by omega), add_zero]
      exact ih j (by omega)
theorem diagonal_hyperelliptic_jet {F : Type*} [Field F] [CharZero F]
    (d m : ℕ) (x y c : F) (hy : y ≠ 0) (h : y^2 = x^d+c) :
    let A : F[X] := (C x+X)^d + C c
    ∃ Q : F[X], Q.coeff 0 = y ∧ ∀ i ≤ m, (Q^2).coeff i = A.coeff i := by
  intro A
  have hA : A.coeff 0 = y^2 := by
    rw [coeff_zero_eq_eval_zero, h]
    simp [A]
  exact ⟨squareJet A y m, squareJet_constant A y m, squareJet_agrees A y hy hA m⟩
theorem diagonal_hyperelliptic_jet_mod {F : Type*} [Field F] [CharZero F]
    (d m : ℕ) (x y c : F) (hy : y ≠ 0) (h : y^2 = x^d+c) :
    let A : F[X] := (C x+X)^d + C c
    ∃ Q : F[X], Q.coeff 0 = y ∧ X^(m+1) ∣ (Q^2 - A) := by
  intro A
  obtain ⟨Q, h0, hQ⟩ := diagonal_hyperelliptic_jet d m x y c hy h
  refine ⟨Q,h0,X_pow_dvd_iff.mpr ?_⟩
  intro j hj
  rw [coeff_sub, hQ j (by omega), sub_self]
end DotFaltAuxiliarySection
end

-- FaltSectionJetRank
section
open scoped BigOperators
namespace DotFaltAuxiliarySection
def evenCount (b : ℕ) := b / 2 + 1
def oddCount (g b : ℕ) := (b + 1 - 2*g) / 2
theorem even_slot (b i : ℕ) : i < evenCount b ↔ 2*i ≤ b := by
  unfold evenCount
  omega
theorem odd_slot (g b i : ℕ) : i < oddCount g b ↔ 2*i+(2*g+1) ≤ b := by
  unfold oddCount
  omega
theorem total_slots (g b : ℕ) (hb : 2*g ≤ b+1) :
    evenCount b + oddCount g b = b+1-g := by
  unfold evenCount oddCount
  omega
theorem anti_diagonal_monomial_weights
    (d A B i j e f : ℕ)
    (hA : 2*i+d*e ≤ A) (hB : 2*j+d*f ≤ B) :
    2*(i+j)+(if e+f=2 then 0 else d*(e+f)) ≤ A+B ∧
      (e+f=2 → 2*(i+j+d) ≤ A+B) := by
  have hh : 2*(i+j)+d*(e+f) ≤ A+B := calc
    _ = (2*i+d*e)+(2*j+d*f) := by ring
    _ ≤ _ := Nat.add_le_add hA hB
  by_cases h : e+f=2
  · simp only [h, ite_true, true_implies]
    rw [h] at hh
    omega
  · simp [h, hh]
theorem anti_diagonal_monomial_eval {R : Type*} [CommRing R]
    (d i j e f : ℕ) (c x y : R) (h : y^2 = x^d+c) :
    (x^i*y^e)*(x^j*(-y)^f) =
      (-1)^f * (if e+f=2 then x^(i+j+d)+c*x^(i+j)
        else x^(i+j)*y^(e+f)) := by
  rw [show -y = (-1 : R)*y by ring, mul_pow]
  have hmul : (x^i*y^e)*(x^j*((-1)^f*y^f)) =
      (-1)^f*(x^(i+j)*y^(e+f)) := by
    rw [pow_add, pow_add]
    ring
  rw [hmul]
  by_cases ht : e+f=2
  · rw [ite_eq_left ht, ht, h, pow_add]
    ring
  · rw [ite_eq_right ht]
section Filtration
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
theorem jet_filtration_rank
    (F : ℕ → Submodule K V) (cost : ℕ → ℕ)
    (hF : F 0 = ⊤)
    (jets : (k : ℕ) → F k →ₗ[K] (Fin (cost k) → K))
    (hker : ∀ k, (LinearMap.ker (jets k)).map (F k).subtype = F (k+1))
    (m : ℕ) :
    Module.finrank K V ≤
      Module.finrank K (F m) + ∑ k ∈ Finset.range m, cost k := by
  induction m with
  | zero =>
    rw [Finset.sum_range_zero, add_zero, hF, finrank_top]
  | succ m ih =>
    have hrange : Module.finrank K (LinearMap.range (jets m)) ≤ cost m := by
      simpa [Module.finrank_fin_fun] using
        (LinearMap.range (jets m)).finrank_le
    have hk := (jets m).finrank_range_add_finrank_ker
    have he := (Submodule.equivMapOfInjective
      (F m).subtype Subtype.val_injective (LinearMap.ker (jets m))).finrank_eq
    rw [hker m] at he
    rw [Finset.sum_range_succ]
    omega
theorem exists_nonzero_jet_numerator
    (F : ℕ → Submodule K V) (cost : ℕ → ℕ)
    (hF : F 0 = ⊤)
    (jets : (k : ℕ) → F k →ₗ[K] (Fin (cost k) → K))
    (hker : ∀ k, (LinearMap.ker (jets k)).map (F k).subtype = F (k+1))
    (m : ℕ) (hwide : (∑ k ∈ Finset.range m, cost k) < Module.finrank K V) :
    ∃ z : V, z ∈ F m ∧ z ≠ 0 := by
  have h := jet_filtration_rank F cost hF jets hker m
  have hpos : 0 < Module.finrank K (F m) := by omega
  obtain ⟨z, hz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  refine ⟨z, z.property, ?_⟩
  intro h0
  apply hz
  exact Subtype.ext h0
end Filtration
theorem infinity_vector_field_scaled {F : Type*} [Field F] [CharZero F]
    (k : ℕ) (u v W J Du Dv : F) (hu : u ≠ 0) (hv : v ≠ 0)
    (hw : v^2 = u*W)
    (hDu : Du = -(2*v)/u^k)
    (hDv : (2*v)*Dv = J*Du) :
    v^(2*k)*Dv = -W^k*J := by
  rw [hDu] at hDv
  have hu' : u^k ≠ 0 := pow_ne_zero _ hu
  have hv' : 2*v ≠ 0 := mul_ne_zero (by norm_num) hv
  have hd : Dv = -J/u^k := by
    apply (mul_right_inj' hv').mp
    calc
      2*v*Dv = J*(-(2*v)/u^k) := hDv
      _ = 2*v*(-J/u^k) := by ring
  rw [hd, pow_mul, hw, mul_pow]
  field_simp [hu']
section IntegralJets
open Polynomial
variable {R : Type*} [CommRing R]
noncomputable def integralHalfJet (U : R[X]) : ℕ → R[X]
  | 0 => 0
  | n+1 =>
    let P := integralHalfJet U n
    P + C (U.coeff (n+1)-(P+P^2).coeff (n+1))*X^(n+1)
theorem integralHalfJet_zero (U : R[X]) (n : ℕ) :
    (integralHalfJet U n).coeff 0 = 0 := by
  induction n with
  | zero => simp [integralHalfJet]
  | succ n ih =>
    simp only [integralHalfJet, coeff_add, coeff_C_mul_X_pow, Nat.zero_ne_add_one,
      ite_false, add_zero, ih]
theorem integralHalfJet_agrees (U : R[X]) (hU : U.coeff 0 = 0) (n : ℕ) :
    ∀ i ≤ n, (integralHalfJet U n+(integralHalfJet U n)^2).coeff i = U.coeff i := by
  induction n with
  | zero =>
    intro i hi
    have hi0 : i = 0 := by omega
    subst i
    simp [integralHalfJet, hU]
  | succ n ih =>
    intro j hj
    let P := integralHalfJet U n
    let a := U.coeff (n+1)-(P+P^2).coeff (n+1)
    change (P+C a*X^(n+1)+(P+C a*X^(n+1))^2).coeff j = U.coeff j
    have hp : P+C a*X^(n+1)+(P+C a*X^(n+1))^2 =
        (P+P^2)+((C a+ C (2*a)*P)*X^(n+1))+C (a^2)*X^(2*(n+1)) := by
      rw [map_mul, map_ofNat, map_pow, show 2*(n+1) = (n+1)*2 by omega, pow_mul]
      ring
    rw [hp, coeff_add, coeff_add, coeff_mul_X_pow', coeff_C_mul_X_pow]
    have h₂ : j ≠ 2*(n+1) := by omega
    rw [ite_eq_right h₂, add_zero]
    by_cases h : j = n+1
    · subst j
      rw [ite_eq_left (le_rfl), Nat.sub_self]
      have h₀ : P.coeff 0 = 0 := integralHalfJet_zero U n
      simp only [coeff_add, coeff_C_zero, coeff_C_mul, h₀, mul_zero, add_zero]
      dsimp [a]
      ring
    · rw [ite_eq_right (by omega), add_zero]
      exact ih j (by omega)
theorem integral_square_root_one_add_four (U : R[X]) (hU : U.coeff 0 = 0) (m : ℕ) :
    ∃ Q : R[X], Q.coeff 0 = 1 ∧
      X^(m+1) ∣ Q^2-(1+4*U) := by
  let P := integralHalfJet U m
  refine ⟨1+2*P, ?_, ?_⟩
  · have h₀ : P.coeff 0 = 0 := integralHalfJet_zero U m
    have h2 : (2:R[X]) = C (2:R) := by rw [map_ofNat]
    rw [h2]
    simp [h₀]
  · apply X_pow_dvd_iff.mpr
    intro i hi
    have hp : (1+2*P)^2-(1+4*U) = (4:R[X])*((P+P^2)-U) := by ring
    rw [hp, show (4:R[X]) = C (4:R) by rw [map_ofNat], coeff_C_mul, coeff_sub,
      integralHalfJet_agrees U hU m i (by omega), sub_self, mul_zero]
theorem scaled_anti_diagonal_jet (d m : ℕ) (c x y : R) (h : y^2 = x^d+c) :
    let A : R[X] := (C x+C (4*y^2)*X)^d+C c
    ∃ Y : R[X], Y.coeff 0 = -y ∧ X^(m+1) ∣ Y^2-A := by
  intro A
  let B : R[X] := C x+C (4*y^2)*X
  let U : R[X] := X*secantSum d B (C x)
  have hU : U.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero]
    simp [U]
  obtain ⟨Q,hQ,hdiv⟩ := integral_square_root_one_add_four U hU m
  refine ⟨C (-y)*Q, ?_, ?_⟩
  · rw [coeff_C_mul, hQ, mul_one]
  · have hh := power_difference d B (C x)
    have hB : B-C x = C (4*y^2)*X := by dsimp [B]; ring
    rw [hB] at hh
    have hA : A = (C y)^2*(1+4*U) := by
      change B^d+C c = _
      have hc : (C y)^2 = (C x)^d+C c := by
        rw [← map_pow, h, map_add, map_pow]
      rw [map_mul, map_ofNat, map_pow] at hh
      calc
        B^d+C c = ((C x)^d+C c)+((C y)^2*(4*U)) := by
          dsimp [U]
          linear_combination -hh
        _ = _ := by rw [← hc]; ring
    rw [hA]
    have he : (C (-y)*Q)^2-(C y)^2*(1+4*U) =
        (C y)^2*(Q^2-(1+4*U)) := by rw [map_neg]; ring
    rw [he]
    obtain ⟨T,hT⟩ := hdiv
    refine ⟨(C y)^2*T, ?_⟩
    rw [hT]
    ring
end IntegralJets
end DotFaltAuxiliarySection
end

-- FaltJetTransition
section
namespace DotFaltAuxiliarySection
open Polynomial
section Leading
variable {R : Type*} [CommRing R]
theorem leading_jet_change (p b q : R[X]) (k : ℕ) (hp : X^k ∣ p) :
    X^k ∣ b * p.comp (X*q) ∧
      (b * p.comp (X*q)).coeff k = b.coeff 0 * (q.coeff 0)^k * p.coeff k := by
  obtain ⟨r,hr⟩ := hp
  rw [hr, mul_comp, pow_comp, X_comp, mul_pow]
  have h : b * ((X ^ k * q ^ k) * r.comp (X*q)) =
      (b*q^k*r.comp (X*q))*X^k := by ring
  rw [h]
  constructor
  · refine ⟨b*q^k*r.comp (X*q), ?_⟩
    ac_rfl
  · rw [mul_comm (X^k) r]
    simp [coeff_mul_X_pow', coeff_zero_eq_eval_zero]
theorem leading_jet_equal_of_trunc {p q : R[X]} (k : ℕ) (h : X^(k+1) ∣ p-q) :
    p.coeff k = q.coeff k := by
  have hb := X_pow_dvd_iff.mp h k (Nat.lt_succ_self _)
  rw [coeff_sub] at hb
  exact sub_eq_zero.mp hb
end Leading
theorem anti_infinity_parameter_transition {F : Type*} [Field F] [CharZero F]
    (k : ℕ) (u v y J : F) (hu : u ≠ 0) (hy : y ≠ 0) (hJ : J ≠ 0)
    (hv : v = y*u^(k+2)) :
    ((2*v)/(u^2*J))/(-(2*y)) = -(u^k/J) := by
  rw [hv, pow_add u k 2]
  field_simp [hu, hy, hJ]
theorem anti_infinity_jet_scale {F : Type*} [Field F]
    (k m A B : ℕ) (u v J W a b : F)
    (hJ : J ≠ 0)
    (hw : v^2 = u*W)
    (hab : b = v^(A+B)* (-(u^k/J))^m * a) :
    v^(A+B+2*k*m)*a = (-J)^m*W^(k*m)*b := by
  rw [hab]
  have h1 : (-(u^k/J)) = u^k/(-J) := by rw [div_neg]
  rw [h1, div_pow, pow_add v (A+B)]
  have h2 : v^(2*k*m) = u^(k*m)*W^(k*m) := by
    rw [show 2*k*m = 2*(k*m) by ring, pow_mul, hw, mul_pow]
  rw [h2, ← pow_mul u k m]
  field_simp [hJ] <;> ring
end DotFaltAuxiliarySection
end

-- FaltInfinityHorizontal
section
namespace DotFaltActualInfinityJet
open Polynomial
theorem coeff_one_aeval {R : Type*} [CommRing R] (P : R[X]) (U : PowerSeries R) :
    (Polynomial.aeval U P).coeff 1 = P.derivative.eval U.constantCoeff * U.coeff 1 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp [map_add, hP, hQ, derivative_add, eval_add, add_mul]
  | monomial k a =>
    have he : Polynomial.aeval U (monomial k a) = PowerSeries.C a * U^k := by
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_X,
        Polynomial.aeval_C]
      rfl
    rw [he, derivative_monomial, eval_monomial, PowerSeries.coeff_one_mul,
      PowerSeries.coeff_one_pow]
    simp <;> ring
variable {F : Type*} [Field F] [CharZero F]
noncomputable def reciprocalHorizontal (U : PowerSeries F) (u y : F) : PowerSeries F :=
  PowerSeries.C ((-(2*y))⁻¹) * (U⁻¹ - PowerSeries.C u⁻¹)
theorem reciprocalHorizontal_leading (G : F[X]) (U : PowerSeries F)
    (u v y : F) (k : ℕ) (hU : U.constantCoeff = u)
    (hG : Polynomial.aeval U G = (PowerSeries.C (-v) + PowerSeries.X)^2)
    (hu : u ≠ 0) (hy : y ≠ 0) (hJ : G.derivative.eval u ≠ 0)
    (hv : v = y*u^(k+2)) :
    (reciprocalHorizontal U u y).constantCoeff = 0 ∧
      (reciprocalHorizontal U u y).coeff 1 = -(u^k/(G.derivative.eval u)) := by
  have h1 := congrArg (fun p : PowerSeries F => p.coeff 1) hG
  rw [coeff_one_aeval, hU, PowerSeries.coeff_one_pow] at h1
  have hd : G.derivative.eval u * U.coeff 1 = -(2*v) := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using h1
  have huInv := PowerSeries.mul_inv_cancel U (by simpa only [hU] using hu)
  have hi := congrArg (fun p : PowerSeries F => p.coeff 1) huInv
  rw [PowerSeries.coeff_one_mul, PowerSeries.constantCoeff_inv, hU] at hi
  have hh : (U⁻¹).coeff 1 = (2*v)/(u^2*G.derivative.eval u) := by
    have hEq : U.coeff 1 * u⁻¹ + (U⁻¹).coeff 1 * u = 0 := by simpa using hi
    have hu1 : U.coeff 1 = -(2*v) / G.derivative.eval u := by
      exact (eq_div_iff hJ).2 (by simpa only [mul_comm] using hd)
    rw [hu1] at hEq
    apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ hu) hJ)).2
    field_simp [hJ, hu] at hEq
    linear_combination hEq
  constructor
  · simp [reciprocalHorizontal, PowerSeries.constantCoeff_inv, hU]
  · have ht : (reciprocalHorizontal U u y).coeff 1 =
        ((2*v)/(u^2*G.derivative.eval u))/(-(2*y)) := by
      rw [reciprocalHorizontal, PowerSeries.coeff_one_mul]
      simp [hh, div_eq_mul_inv, mul_comm]
    exact ht.trans (DotFaltAuxiliarySection.anti_infinity_parameter_transition
      k u v y (G.derivative.eval u) hu hy hJ hv)
theorem finite_branch_horizontal_leading (G : F[X]) (U : PowerSeries F)
    (x y : F) (hU : U.constantCoeff = x)
    (hG : Polynomial.aeval U G = (PowerSeries.C (-y) + PowerSeries.X)^2)
    (hy : y ≠ 0) (hJ : G.derivative.eval x ≠ 0) :
    let t := PowerSeries.C ((-(2*y))⁻¹) * (U-PowerSeries.C x)
    t.constantCoeff = 0 ∧ t.coeff 1 = (G.derivative.eval x)⁻¹ := by
  have h1 := congrArg (fun p : PowerSeries F => p.coeff 1) hG
  rw [coeff_one_aeval, hU, PowerSeries.coeff_one_pow] at h1
  have hd : G.derivative.eval x * U.coeff 1 = -(2*y) := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using h1
  have hu1 : U.coeff 1 = -(2*y) / G.derivative.eval x := by
    exact (eq_div_iff hJ).2 (by simpa only [mul_comm] using hd)
  have h2y : -(2*y) ≠ (0:F) := neg_ne_zero.mpr (mul_ne_zero (by norm_num) hy)
  intro t
  constructor
  · simp [t, hU]
  · simp only [t, PowerSeries.coeff_one_mul, PowerSeries.coeff_C, Nat.one_ne_zero,
      if_false, zero_mul, zero_add, map_sub, sub_zero, PowerSeries.constantCoeff_C, hu1]
    field_simp [h2y, hJ]
theorem scaled_horizontal_eq (U : PowerSeries F) (x y : F) (hy : y ≠ 0) :
    PowerSeries.C ((-(2*y))⁻¹) * (U-PowerSeries.C x) =
      PowerSeries.C (-(2*y)) *
        (PowerSeries.C ((4*y^2)⁻¹) * (U-PowerSeries.C x)) := by
  rw [← mul_assoc, ← map_mul]
  congr 1
  field_simp [hy]
  <;> ring
theorem series_reciprocal_to_affine (g : ℕ) (c : F)
    (U V : PowerSeries F) (h0 : U.constantCoeff ≠ 0)
    (hV : V^2 = U*(1+PowerSeries.C c*U^(2*g+1))) :
    (V*(U⁻¹)^(g+1))^2 = (U⁻¹)^(2*g+1)+PowerSeries.C c := by
  have hUI := PowerSeries.mul_inv_cancel U h0
  have he : (g+1)*2 = (2*g+1)+1 := by omega
  have hu1 : U*(U⁻¹)^((2*g+1)+1) = (U⁻¹)^(2*g+1) := by
    rw [pow_succ (U⁻¹) (2*g+1)]
    calc
      _ = (U*U⁻¹)*(U⁻¹)^(2*g+1) := by ac_rfl
      _ = _ := by rw [hUI, one_mul]
  rw [mul_pow, ← pow_mul, he, hV, mul_add, mul_one, add_mul, hu1]
  rw [show U*(PowerSeries.C c*U^(2*g+1)) = PowerSeries.C c*U^((2*g+1)+1) by
    rw [pow_succ U (2*g+1)]; ac_rfl,
    mul_assoc, ← mul_pow, hUI, one_pow, mul_one]
theorem square_root_branch_unique (A B : PowerSeries F) (y : F) (hy : y ≠ 0)
    (hA : A.constantCoeff = y) (hB : B.constantCoeff = y) (h : A^2 = B^2) :
    A = B := by
  have hn : A+B ≠ 0 := by
    intro hzero
    have hp := congrArg (fun s : PowerSeries F => s.constantCoeff) hzero
    have hh : y+y = 0 := by simpa only [map_add, hA, hB, map_zero] using hp
    exact (mul_ne_zero (by norm_num : (2:F) ≠ 0) hy) ((two_mul y).trans hh)
  have he : (A-B)*(A+B) = 0 := by
    rw [show (A-B)*(A+B) = A^2-B^2 by ring, h, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hn)
end DotFaltActualInfinityJet
end

-- FaltCatalanRootIdentity
section
namespace DotFaltAuxiliarySection
open PowerSeries
variable {R : Type*} [CommRing R]
noncomputable def signedCatalan : PowerSeries R :=
  rescale (-1) (map (Nat.castRingHom R) catalanSeries)
noncomputable def signedCatalanRoot : PowerSeries R :=
  1+C 2*(signedCatalan*X)
theorem signedCatalan_rec :
    (signedCatalan : PowerSeries R)^2*X+signedCatalan = 1 := by
  have h := congrArg (map (Nat.castRingHom R)) catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_X, map_one] at h
  have hh := congrArg (rescale (-1 : R)) h
  simp only [map_add, map_mul, map_pow, map_one,
    rescale_X, map_neg, map_one, neg_mul, one_mul, mul_neg] at hh
  change -((signedCatalan : PowerSeries R)^2*X)+1 = signedCatalan at hh
  linear_combination -hh
theorem signedCatalanRoot_sq : (signedCatalanRoot : PowerSeries R)^2 = 1+4*X := by
  have h := signedCatalan_rec (R := R)
  unfold signedCatalanRoot
  rw [map_ofNat]
  linear_combination 4*X*h
theorem coeff_signedCatalanRoot_zero :
    coeff 0 (signedCatalanRoot : PowerSeries R) = 1 := by
  simp [signedCatalanRoot]
theorem coeff_signedCatalanRoot_succ (n : ℕ) :
    coeff (n+1) (signedCatalanRoot : PowerSeries R) = 2*(-1)^n*(catalan n : R) := by
  unfold signedCatalanRoot signedCatalan
  rw [map_add, coeff_C_mul, coeff_succ_mul_X, coeff_rescale, coeff_map,
    catalanSeries_coeff, coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_add]
  change (2:R)*((-1)^n*(catalan n : R)) = _
  ring
theorem signedCatalanRoot_trunc_sq (m : ℕ) :
    (Polynomial.X : Polynomial R)^m ∣
      (trunc m (signedCatalanRoot : PowerSeries R))^2-(1+4*Polynomial.X) := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro n hn
  rw [Polynomial.coeff_sub, pow_two, ← Polynomial.coeff_coe, Polynomial.coe_mul,
    ← coeff_mul_eq_coeff_trunc_mul_trunc _ _ hn, ← pow_two, signedCatalanRoot_sq]
  have hh : (1+4*X : PowerSeries R) = ((1+4*Polynomial.X : Polynomial R) : PowerSeries R) := by
    rw [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_mul,
      show (4 : Polynomial R) = Polynomial.C (4:R) by rw [map_ofNat],
      Polynomial.coe_C, map_ofNat, Polynomial.coe_X]
  rw [hh, Polynomial.coeff_coe, sub_self]
theorem polynomial_subst_preserves_vanishing (P U : Polynomial R) (m : ℕ)
    (hP : Polynomial.X^m ∣ P) (hU : Polynomial.X ∣ U) :
    Polynomial.X^m ∣ P.comp U := by
  obtain ⟨W, rfl⟩ := hP
  rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
  exact (pow_dvd_pow_of_dvd hU m).trans (dvd_mul_right _ _)
theorem signedCatalanRoot_actual_substitution (U : Polynomial R) (m : ℕ)
    (hU : Polynomial.X ∣ U) :
    Polynomial.X^m ∣ ((trunc m (signedCatalanRoot : PowerSeries R)).comp U)^2-(1+4*U) := by
  have h := polynomial_subst_preserves_vanishing _ U m
    (signedCatalanRoot_trunc_sq (R := R) m) hU
  simpa only [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.add_comp,
    Polynomial.one_comp, Polynomial.mul_comp, Polynomial.ofNat_comp, Polynomial.X_comp, Nat.cast_ofNat] using h
end DotFaltAuxiliarySection
end
