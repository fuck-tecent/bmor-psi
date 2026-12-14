import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Tower
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

-- Polarization.BoundedBy
section

namespace MerelFD.Polarization

def BoundedBy (K : Type*) [Field K] {F : Type*} [Field F] [Algebra K F]
    (s : Finset F) (f : F) : Prop :=
  ∀ V : ValuationSubring F, (∀ k : K, algebraMap K F k ∈ V) →
    ∃ u ∈ s, ∃ v : F, v ∈ V ∧ f = u * v

end MerelFD.Polarization

end

-- Polarization.IntegralBound
section

namespace MerelFD.Polarization

variable {K E F : Type*} [Field K] [Field E] [Field F]
    [Algebra K E] [Algebra K F] [Algebra E F] [IsScalarTower K E F]

theorem integral_of_boundedBy (R : Subalgebra K E) {s : Finset F} {f : F} (hf : BoundedBy K s f)
    (c : F) (hc : ∀ u ∈ s, IsIntegral R (c * u)) : IsIntegral R (c * f) := by
  change c * f ∈ (integralClosure R F).toSubring
  by_contra hn
  obtain ⟨V, hV, hbad⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hn
  have hk (k : K) : algebraMap K F k ∈ V := by
    rw [IsScalarTower.algebraMap_apply K R F]
    exact hV ((integralClosure R F).algebraMap_mem _)
  obtain ⟨u, hu, v, hv, rfl⟩ := hf V hk
  rw [← mul_assoc] at hbad
  exact hbad (V.toSubring.mul_mem (hV (hc u hu)) hv)

theorem exists_trace_bound [FiniteDimensional E F] (R : Subalgebra K E)
    [IsIntegrallyClosed R] [IsFractionRing R E] (s : Finset F) (b : F) :
    ∃ d : R, d ≠ 0 ∧ ∀ f : F, BoundedBy K s f → (d : E) * Algebra.trace E F (b * f) ∈ R := by
  classical
  have := IsLocalization.isAlgebraic E (nonZeroDivisors R)
  have := Algebra.IsAlgebraic.trans R E F
  obtain ⟨d, hd, hint⟩ := Algebra.IsAlgebraic.exists_integral_multiples R
    (s.image (fun u => b * u))
  refine ⟨d, hd, fun f hf => ?_⟩
  have hi : IsIntegral R (algebraMap R F d * b * f) := by
    apply integral_of_boundedBy R hf
    intro u hu
    rw [mul_assoc, ← Algebra.smul_def]
    exact hint _ (Finset.mem_image_of_mem _ hu)
  have ht : IsIntegral R (Algebra.trace E F (algebraMap R F d * b * f)) :=
    Algebra.isIntegral_trace hi
  rw [mul_assoc, IsScalarTower.algebraMap_apply R E F, ← Algebra.smul_def, map_smul,
    smul_eq_mul] at ht
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp ht
  exact (show (r : E) = (d : E) * Algebra.trace E F (b * f) from hr) ▸ r.property

end MerelFD.Polarization

end

-- Polarization.PolynomialDenominator
section

open MvPolynomial

namespace MerelFD.Polarization

/-- A polynomial in inverse coordinates has a fraction presentation whose
numerator has total degree at most that of its denominator. -/
theorem exists_degree_fraction {K E ι : Type*} [Field K] [Field E] [Algebra K E]
    {t : ι → E} (ht : AlgebraicIndependent K t) {y : E}
    (hy : y ∈ Algebra.adjoin K (Set.range fun i => (t i)⁻¹)) :
    ∃ D G : MvPolynomial ι K, D ≠ 0 ∧ aeval t G = y * aeval t D ∧
      G.totalDegree ≤ D.totalDegree := by
  induction hy using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    exact ⟨X i, 1, X_ne_zero i, by simp [ht.ne_zero i], by simp⟩
  | algebraMap c =>
    exact ⟨1, C c, one_ne_zero, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨D, F, hD, hF, hf⟩ := hx
    obtain ⟨B, G, hB, hG, hg⟩ := hy
    refine ⟨D * B, F * B + D * G, mul_ne_zero hD hB, ?_, ?_⟩
    · rw [map_add, map_mul, map_mul, map_mul, hF, hG, add_mul, mul_assoc, mul_left_comm _ y]
    · rw [totalDegree_mul_of_isDomain hD hB]
      exact (totalDegree_add _ _).trans (max_le
        ((totalDegree_mul F B).trans (Nat.add_le_add_right hf _))
        ((totalDegree_mul D G).trans (Nat.add_le_add_left hg _)))
  | mul x y _ _ hx hy =>
    obtain ⟨D, F, hD, hF, hf⟩ := hx
    obtain ⟨B, G, hB, hG, hg⟩ := hy
    refine ⟨D * B, F * G, mul_ne_zero hD hB, ?_, ?_⟩
    · rw [map_mul, map_mul, hF, hG, mul_mul_mul_comm]
    · rw [totalDegree_mul_of_isDomain hD hB]
      exact (totalDegree_mul F G).trans (Nat.add_le_add hf hg)

end MerelFD.Polarization

end

-- Polarization.PolynomialBound
section

/-!
# A uniform bound for two opposite polynomial charts

Write b = B / D and b x = G / d with numerator degree bounded by
denominator degree. If A represents a and F represents a x, the identity
F B d = A D G bounds the degree of F by the fixed degree sum for A and D.
-/

open MvPolynomial

namespace MerelFD.Polarization

private theorem degree_bound {K ι : Type*} [Field K]
    {A B D F G d : MvPolynomial ι K} (hB : B ≠ 0) (hd : d ≠ 0)
    (hg : G.totalDegree ≤ d.totalDegree) (he : F * B * d = A * D * G) :
    F.totalDegree ≤ A.totalDegree + D.totalDegree := by
  by_cases hf : F = 0
  · simp [hf]
  have h : F.totalDegree + d.totalDegree ≤ A.totalDegree + D.totalDegree + d.totalDegree := calc
    _ ≤ (F * B * d).totalDegree := by
      rw [totalDegree_mul_of_isDomain (mul_ne_zero hf hB) hd, totalDegree_mul_of_isDomain hf hB]
      exact Nat.add_le_add_right (Nat.le_add_right _ _) _
    _ = (A * D * G).totalDegree := congrArg totalDegree he
    _ ≤ _ := (totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_mul _ _) hg)
  exact Nat.le_of_add_le_add_right h

/-- Two fixed denominator conditions, one in the coordinates and one in
their inverses, bound all solutions inside a finite dimensional subspace. -/
theorem polynomial_bound (K : Type*) [Field K] {E : Type*} [Field E] [Algebra K E]
    {ι : Type*} [Finite ι] (t : ι → E) (ht : AlgebraicIndependent K t)
    (a b : E) (ha : a ≠ 0) (hb : b ≠ 0)
    (haP : a ∈ Algebra.adjoin K (Set.range t))
    (hbQ : b ∈ Algebra.adjoin K (Set.range fun i => (t i)⁻¹)) :
    ∃ M : Submodule K E, M.FG ∧ ∀ x : E, a * x ∈ Algebra.adjoin K (Set.range t) →
      b * x ∈ Algebra.adjoin K (Set.range fun i => (t i)⁻¹) → x ∈ M := by
  let A := ht.repr ⟨a, haP⟩
  have hA : aeval t A = a := ht.aeval_repr _
  obtain ⟨D, B, hD, hB, _⟩ := exists_degree_fraction ht hbQ
  have hne : B ≠ 0 := by
    have hD' : aeval t D ≠ 0 := fun h => hD (ht.eq_zero_of_aeval_eq_zero D h)
    exact fun h => mul_ne_zero hb hD' (hB.symm.trans (h ▸ map_zero (aeval t)))
  let V := restrictTotalDegree ι K (A.totalDegree + D.totalDegree)
  let φ : MvPolynomial ι K →ₗ[K] E := (LinearMap.mulLeft K a⁻¹).comp (aeval t).toLinearMap
  have hv : V.FG := Module.Finite.iff_fg.mp inferInstance
  refine ⟨V.map φ, hv.map φ, fun x hx hy => ?_⟩
  let F := ht.repr ⟨a * x, hx⟩
  have hF : aeval t F = a * x := ht.aeval_repr _
  obtain ⟨d, G, hd, hG, hg⟩ := exists_degree_fraction ht hy
  have he : F * B * d = A * D * G := by
    apply (algebraicIndependent_iff_injective_aeval.mp ht)
    simp only [map_mul, hF, hB, hA, hG]
    rw [mul_comm b (aeval t D), mul_mul_mul_comm a x (aeval t D) b, mul_comm x b,
      mul_assoc (a * aeval t D)]
  refine ⟨F, (mem_restrictTotalDegree _ _ _).mpr (degree_bound hne hd hg he), ?_⟩
  change a⁻¹ * aeval t F = x
  rw [hF, inv_mul_cancel_left₀ ha]

end MerelFD.Polarization

end

-- Polarization.RationalCharts
section

namespace MerelFD.Polarization

universe u
variable {K E ι : Type u} [Field K] [Field E] [Algebra K E] {t : ι → E}

theorem chart_fraction (he : IntermediateField.adjoin K (Set.range t) = ⊤) :
    IsFractionRing (Algebra.adjoin K (Set.range t)) E := by
  apply IsFractionRing.of_field
  intro x
  obtain ⟨a, ha, b, hb, e⟩ := IntermediateField.mem_adjoin_iff_div.mp
    (show x ∈ IntermediateField.adjoin K (Set.range t) by rw [he]; trivial)
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, e⟩

theorem chart_integrallyClosed (ht : AlgebraicIndependent K t) :
    IsIntegrallyClosed (Algebra.adjoin K (Set.range t)) :=
  IsIntegrallyClosed.of_equiv ht.aevalEquiv.toRingEquiv

theorem opposite_chart [Finite ι] (ht : AlgebraicIndependent K t)
    (he : IntermediateField.adjoin K (Set.range t) = ⊤) :
    AlgebraicIndependent K (fun i => (t i)⁻¹) ∧
      IntermediateField.adjoin K (Set.range fun i => (t i)⁻¹) = ⊤ := by
  let z (i : ι) := (t i)⁻¹
  have hz : IntermediateField.adjoin K (Set.range z) = ⊤ := by
    apply top_unique
    rw [← he, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have h : z i ∈ IntermediateField.adjoin K (Set.range z) :=
      IntermediateField.subset_adjoin K _ (Set.mem_range_self i)
    exact inv_inv (t i) ▸ (IntermediateField.adjoin K (Set.range z)).inv_mem h
  have := chart_fraction hz
  have := IsLocalization.isAlgebraic E (nonZeroDivisors (Algebra.adjoin K (Set.range z)))
  exact ⟨(Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K z
    ht.cardinalMk_le_trdeg).1, hz⟩

end MerelFD.Polarization

end

-- Polarization.SeparatingField
section

universe u

namespace MerelFD.Polarization

/-- A separating transcendence basis, with coordinates valued in the
rational function field they generate inside the given extension. -/
theorem exists_separating_field (K F : Type u) [Field K] [Field F] [PerfectField K]
    [Algebra K F] [Algebra.EssFiniteType K F] :
    ∃ (E : IntermediateField K F) (s : Finset F) (t : s → E),
      AlgebraicIndependent K t ∧ IntermediateField.adjoin K (Set.range t) = ⊤ ∧
      FiniteDimensional E F ∧ Algebra.IsSeparable E F := by
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField K F
  let E := IntermediateField.adjoin K (s : Set F)
  let t : s → E := fun i => ⟨i, IntermediateField.subset_adjoin K _ i.property⟩
  have : Algebra.EssFiniteType E F := Algebra.EssFiniteType.of_comp K E F
  have : Algebra.IsSeparable E F := hsep
  refine ⟨E, s, t, AlgebraicIndependent.of_comp E.val hs.1, ?_,
    Algebra.finite_of_essFiniteType_of_isAlgebraic, hsep⟩
  apply IntermediateField.map_injective E.val
  rw [IntermediateField.adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map,
    IntermediateField.fieldRange_val]
  change IntermediateField.adjoin K (Set.range ((↑) : s → F)) =
    IntermediateField.adjoin K (s : Set F)
  simp

end MerelFD.Polarization

end

-- Polarization.TraceCoordinates
section

namespace MerelFD.Polarization

theorem finite_of_trace_bound {K E F V : Type*} [Field K] [Field E] [Field F]
    [Algebra K E] [Algebra K F] [Algebra E F] [IsScalarTower K E F]
    [FiniteDimensional E F] [Algebra.IsSeparable E F] [AddCommGroup V] [Module K V]
    (f : V →ₗ[K] F) (hf : Function.Injective f)
    (ht : ∀ b : F, ∃ M : Submodule K E, M.FG ∧ ∀ x : V, Algebra.trace E F (b * f x) ∈ M) :
    FiniteDimensional K V := by
  let b := Module.finBasis E F
  choose M hM hb using fun i => ht (b i)
  have (i : Fin (Module.finrank E F)) : Module.Finite K (M i) := .of_fg (hM i)
  let g : V →ₗ[K] (∀ i, M i) := LinearMap.pi fun i =>
    (((Algebra.traceForm E F (b i)).restrictScalars K).comp f).codRestrict (M i) (hb i)
  apply FiniteDimensional.of_injective g
  intro x y h
  apply hf
  apply b.traceDual.ext_elem_iff.mpr
  intro i
  rw [b.traceDual_repr_apply, b.traceDual_repr_apply, Algebra.traceForm_apply,
    Algebra.traceForm_apply, mul_comm (f x), mul_comm (f y)]
  exact congrArg (fun z : M i => (z : E)) (congrFun h i)

end MerelFD.Polarization

end

-- Polarization.ValuationFinite
section

namespace MerelFD.Polarization

universe u v

/-- A family of rational functions bounded in every valuation by finitely
many fixed functions spans a finite dimensional space. -/
theorem finite_of_bounded {K F : Type u} [Field K] [Field F] [PerfectField K]
    [Algebra K F] [Algebra.EssFiniteType K F] {V : Type v} [AddCommGroup V] [Module K V]
    (f : V →ₗ[K] F) (hf : Function.Injective f)
    (s : Finset F) (hs : ∀ x, BoundedBy K s (f x)) : FiniteDimensional K V := by
  obtain ⟨E, ι, t, ht, he, hfin, hsep⟩ := exists_separating_field K F
  obtain ⟨hz, he'⟩ := opposite_chart ht he
  have := chart_fraction he
  have := chart_fraction he'
  have := chart_integrallyClosed ht
  have := chart_integrallyClosed hz
  apply finite_of_trace_bound (E := E) f hf
  intro b
  obtain ⟨a, ha, ha'⟩ := exists_trace_bound (Algebra.adjoin K (Set.range t)) s b
  obtain ⟨c, hc, hc'⟩ := exists_trace_bound
    (Algebra.adjoin K (Set.range fun i => (t i)⁻¹)) s b
  obtain ⟨M, hM, hm⟩ := polynomial_bound K t ht (a : E) (c : E)
    (fun h => ha (Subtype.ext h)) (fun h => hc (Subtype.ext h)) a.property c.property
  exact ⟨M, hM, fun x => hm _ (ha' _ (hs x)) (hc' _ (hs x))⟩

end MerelFD.Polarization

end
