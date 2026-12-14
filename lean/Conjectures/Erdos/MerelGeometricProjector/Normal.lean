import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.Den

namespace MGPAuxMerelAffine

open IsLocalRing

variable (A : Type) [CommRing A] [IsNoetherianRing A]

lemma noetherian_at (p : Ideal A) [p.IsPrime] (B : Type) [CommRing B] [Algebra A B]
    [IsLocalization.AtPrime B p] : IsNoetherianRing B := by
  classical
  apply (isNoetherianRing_iff_ideal_fg B).mpr
  intro I
  obtain ⟨s,hs⟩ := (I.under A).fg_of_isNoetherianRing
  refine ⟨s.image (algebraMap A B),?_⟩
  rw [Finset.coe_image,← Ideal.map_span,show Ideal.span (↑s : Set A) = I.under A from hs,
    IsLocalization.map_under p.primeCompl]

variable {K : Type} [Field K] [Algebra A K] [IsDomain A] [IsFractionRing A K]
    [IsIntegrallyClosed A]

lemma valuation_at {y : K} (hy : ¬ ∃ a : A, algebraMap A K a = y)
    [hI : (den A y).IsPrime]
    (B : Type) [CommRing B] [Algebra A B] [IsDomain B]
    [IsLocalization.AtPrime B (den A y)] : ValuationRing B := by
  have _ : IsLocalRing B := IsLocalization.AtPrime.isLocalRing B (den A y)
  have _ : IsNoetherianRing B := noetherian_at A (den A y) B
  obtain ⟨a,ha,b,hb,he⟩ := nonstable A hy
  have hunit : IsUnit (algebraMap A B b) :=
    IsLocalization.map_units B (⟨b,hb⟩ : (den A y).primeCompl)
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp hunit
  apply ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain B).out 5 2).mp
  have hp : maximalIdeal B = Ideal.span {algebraMap A B a} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (den A y) B]
    apply le_antisymm _ ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ ha))
    apply Ideal.map_le_iff_le_comap.mpr
    intro c hc
    obtain ⟨d,hd⟩ := (den_mem A).mp hc
    have hs : c * b = a * d := by
      apply IsFractionRing.injective A K
      rw [map_mul,map_mul,he,hd]
      ring
    rw [Ideal.mem_comap,Ideal.mem_span_singleton]
    refine ⟨algebraMap A B d * u,?_⟩
    rw [← mul_assoc,← map_mul,← hs,map_mul,mul_assoc,hu,mul_one]
  rw [hp]
  infer_instance

/-- The intersection test at only principal-maximal localizations.
It does not assume that the whole affine coordinate ring is factorial. -/
lemma normal_test (x : K)
    (h : ∀ (p : Ideal A) [p.IsPrime],
      let B := Localization.subalgebra.ofField K p.primeCompl p.primeCompl_le_nonZeroDivisors
      ValuationRing B → x ∈ B) : ∃ a : A, algebraMap A K a = x := by
  by_contra hx
  obtain ⟨y,hy,hxy,hi⟩ := pole A hx
  let p := den A y
  let B := Localization.subalgebra.ofField K p.primeCompl p.primeCompl_le_nonZeroDivisors
  have hm : x ∈ B := h p (valuation_at A hy B)
  have hu : ∃ (a s : A), s ∈ p.primeCompl ∧
      x = algebraMap A K a * (algebraMap A K s)⁻¹ := by
    obtain ⟨a,s,hs,e⟩ := hm
    exact ⟨a,s,hs,e⟩
  obtain ⟨a,s,hs,he⟩ := hu
  apply hs
  apply hxy
  apply (den_mem A).mpr
  have hn := (IsLocalization.map_units K
    (⟨s,p.primeCompl_le_nonZeroDivisors hs⟩ : nonZeroDivisors A)).ne_zero
  refine ⟨a,?_⟩
  rw [he,mul_left_comm,mul_inv_cancel₀ hn,mul_one]

end MGPAuxMerelAffine
