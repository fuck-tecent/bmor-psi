import Conjectures.Goldbach.FctCube10.CleanLocalSelmer
import Mathlib.RingTheory.Ideal.Norm.RelNorm

namespace IsDedekindDomain
open scoped nonZeroDivisors
open HeightOneSpectrum FractionalIdeal
noncomputable section
variable {R S K L : Type*} [CommRing R] [CommRing S]
  [IsDedekindDomain R] [IsDedekindDomain S] [Algebra R S]
  [Module.IsTorsionFree R S] [Module.Finite R S]

private theorem cube_fibre_finite (S : Type*) [CommRing S] [IsDedekindDomain S] [Algebra R S]
    [Module.IsTorsionFree R S] [Module.Finite R S] (v : HeightOneSpectrum R) :
    (primesAbove R S {v}).Finite := by
  apply ((primesOver_finite v.asIdeal S).preimage (asIdeal_injective.injOn)).subset
  intro w hw
  rw [mem_primesAbove_singleton_iff] at hw
  exact ⟨w.isPrime, (Ideal.liesOver_iff _ _).mpr (congrArg asIdeal hw.symm)⟩


variable [Field K] [Field L] [Algebra R K] [Algebra S L]
  [IsFractionRing R K] [IsFractionRing S L]
  [CharZero R]

/-- Count the norm of a single prime first, then multiply out arbitrary ideals. -/
private theorem cube_rel_count (K L : Type*) [Field K] [Field L] [Algebra R K] [Algebra S L]
    [IsFractionRing R K] [IsFractionRing S L] (v : HeightOneSpectrum R) (J : Ideal S) :
    count K v (Ideal.relNorm R J) =
      ∑ᶠ w ∈ primesAbove R S {v}, (w.asIdeal.inertiaDeg R : ℤ) * count L w J := by
  classical
  have hf := cube_fibre_finite S v
  rw [finsum_mem_eq_finite_toFinset_sum _ hf]
  have prime (w : HeightOneSpectrum S) :
      count K v (Ideal.relNorm R w.asIdeal) =
        ∑ u ∈ hf.toFinset, (u.asIdeal.inertiaDeg R : ℤ) * count L u w.asIdeal := by
    rw [Ideal.relNorm_eq_pow_of_isMaximal w.asIdeal (w.under R).asIdeal,
        coeIdeal_pow, count_pow, count_maximal]
    simp only [count_maximal, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      hf.mem_toFinset, mem_primesAbove_singleton_iff]
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp [count_zero]
  | h₂ I hI => simp [Ideal.isUnit_iff.mp hI, count_one]
  | h₃ I P hI hP ih =>
    let w : HeightOneSpectrum S := ⟨P, Ideal.isPrime_of_prime hP, hP.ne_zero⟩
    have hn (A : Ideal S) (hA : A ≠ 0) :
        (Ideal.relNorm R A : FractionalIdeal R⁰ K) ≠ 0 :=
      coeIdeal_ne_zero.mpr (mt Ideal.relNorm_eq_bot_iff.mp hA)
    rw [map_mul, coeIdeal_mul, count_mul K v (hn _ hP.ne_zero) (hn _ hI), ih, prime w]
    simp only [coeIdeal_mul, count_mul L _ (coeIdeal_ne_zero.mpr hP.ne_zero)
      (coeIdeal_ne_zero.mpr hI), mul_add, Finset.sum_add_distrib]
    rfl

omit [CharZero R] in
private theorem cube_count_fraction (v : HeightOneSpectrum R) (x : Kˣ) (a b : R)
    (hb : b ≠ 0) (hx : (x : K) * algebraMap R K b = algebraMap R K a) :
    (v.valuationOfNeZero x).toAdd =
      count K v (Ideal.span {b}) - count K v (Ideal.span {a}) := by
  have hne := (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hb
  rw [toAdd_valuationOfNeZero, coeIdeal_span_singleton, coeIdeal_span_singleton,
      ← hx, map_mul, count_mul K v (spanSingleton_ne_zero_iff.mpr x.ne_zero)
        (spanSingleton_ne_zero_iff.mpr hne)]
  exact (sub_add_cancel_right _ _).symm

variable [Algebra K L] [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L]
variable (S) in
/-- The valuation of the field norm, with the residue degrees as weights. -/
theorem toAdd_valuationOfNeZero_norm [IsScalarTower R S L] (v : HeightOneSpectrum R) (u : Lˣ) :
    (v.valuationOfNeZero (Units.map (Algebra.norm K : L →* K) u)).toAdd =
      ∑ᶠ w ∈ primesAbove R S {v}, (w.asIdeal.inertiaDeg R : ℤ) * (w.valuationOfNeZero u).toAdd := by
  have : IsIntegralClosure S R L := IsIntegralClosure.of_isIntegrallyClosed S R L
  obtain ⟨⟨a, ⟨b,hb⟩⟩, hx⟩ := IsLocalization.surj S⁰ (u : L)
  have hu : (u : L) * algebraMap S L b = algebraMap S L a := hx
  have hb0 := nonZeroDivisors.ne_zero hb
  have hn : Algebra.norm K (u : L) * algebraMap R K (Algebra.intNorm R S b) =
      algebraMap R K (Algebra.intNorm R S a) := by
    rw [Algebra.algebraMap_intNorm (L := L), Algebra.algebraMap_intNorm (L := L), ← map_mul, hu]
  rw [cube_count_fraction v _ _ _ (mt Algebra.intNorm_eq_zero.mp hb0) hn,
      ← Ideal.relNorm_singleton, ← Ideal.relNorm_singleton, cube_rel_count K L, cube_rel_count K L]
  simp_rw [fun w => cube_count_fraction w u a b hb0 hu, mul_sub]
  rw [finsum_mem_sub_distrib _ _ (cube_fibre_finite S v)]

end
end IsDedekindDomain
