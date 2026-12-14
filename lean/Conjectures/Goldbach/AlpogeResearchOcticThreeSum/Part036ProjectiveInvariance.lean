import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part047RamificationMean
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part063HomogeneousEvaluation
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part032DegreeEstimate

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Vojta.Unbounded.RadicalExtension
section

/-!
## Radical in field extensions

The radical can only decrease in a larger ambient field, as in the proof
of C (e.g. lines 5315–5321). But after adding relative ramification
`charge` (over a fixed base), it can only increase. We use the latter in
the proof of B to reduce to a bounded relative field degree, exactly as
for reduced boundary counts in the proof of A.
-/

section
namespace OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian OAI.NumberTheory.Transcendence.Arith Gauge

variable {ι M E : Type} [Field M] [NumberField M] [Field E] [NumberField E]

lemma hasMean_localRad [Finite ι] {a : ι → M} (ha : ∀ i, a i ≠ 0) :
    HasMean (localRad a) (radical a) :=
  ⟨localRad_fin ha, (radical_eq_mean a).symm⟩

lemma localRad_map_le (j : M →+* E) (a : ι → M) (w : Place E) :
    localRad (fun i => j (a i)) w ≤ localRad a (w.comap j) := by
  classical
  simp only [localRad, Place.abv_comap]
  split
  · exact le_rfl
  · exact step_comap_ge M j w

lemma radical_map_le [Finite ι] (j : M →+* E) {a : ι → M} (ha : ∀ i, a i ≠ 0) :
    radical (fun i => j (a i)) ≤ radical a :=
  (hasMean_localRad (fun i => (map_ne_zero j).mpr (ha i))).le
    (OAI.NumberTheory.ABC.hasMean_comap j (hasMean_localRad ha)) (localRad_map_le j a)

variable [Algebra M E]

lemma localRad_comap_le (a : ι → M) (w : Place E) :
    localRad a (w.comap (algebraMap M E)) ≤
      localRad (fun i => algebraMap M E (a i)) w + localCharge M w := by
  classical
  simp only [localRad, Place.abv_comap]
  split
  · exact le_add_of_nonneg_right (localCharge_nonneg M w)
  · rw [localCharge, add_sub_cancel]

lemma radical_add_charge_le [Finite ι] (F E : Type) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F M] [Algebra M E] [Algebra F E] [IsScalarTower F M E]
    {a : ι → M} (ha : ∀ i, a i ≠ 0) :
    radical a + charge F M ≤ radical (fun i => algebraMap M E (a i)) + charge F E := add_charge_le F M E (hasMean_localRad ha)
    (hasMean_localRad (fun i => (map_ne_zero _).mpr (ha i))) (localRad_comap_le a)

end OAI.NumberTheory.Vojta.Unbounded

end
end

-- OAI.NumberTheory.Transcendence.Geo.Proj.Chart
section

namespace AlgebraicGeometry.PSpace
open MvPolynomial
theorem hom_eval_scale {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    {d : ℕ} {p : MvPolynomial σ R} (hp : p.IsHomogeneous d)
    (f g : MvPolynomial σ R →+* S)
    (t : S) (hC : ∀ r, f (C r) = g (C r))
    (hX : ∀ i, f (X i) = t * g (X i)) :
    f p = t ^ d * g p := by
  classical
  rw [p.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [monomial_eq, map_mul, map_mul, hC]
  simp only [Finsupp.prod, map_prod, map_pow, hX, mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, ← hp (mem_support_iff.mp he)]
  rw [Finsupp.weight_apply]
  simp only [Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one]
  rw [mul_left_comm]

end AlgebraicGeometry.PSpace

end

-- OAI.NumberTheory.Vojta.Unbounded.HigherAbc.ProjectiveInvariance
section

section
namespace OAI.NumberTheory.Vojta.Unbounded
open MvPolynomial

lemma ratioField_smul (F : Type) [Field F] {ι E : Type} [Field E] [Algebra F E]
    (a : ι → E) {t : E} (ht : t ≠ 0) :
    ratioField F (t • a) = ratioField F a := by
  simp only [ratioField, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ht]

namespace HigherAbc

variable {n : ℕ}

/-- Any proposed exceptional equation as in B can be avoided
(even by a rational point with all coordinates nonzero). -/
lemma avoiding (hn : 2 ≤ n) {P : MvPolynomial (Fin n) ℚ} (hP : P ≠ 0) :
    ∃ a : Fin (n + 1) → ℚ, ∑ i, a i = 0 ∧ (∀ i, a i ≠ 0) ∧ aeval (a ∘ Fin.castSucc) P ≠ 0 := by
  rw [Ne, funext_set_iff (fun _ => Set.Ioi 0) (fun _ => Set.Ioi_infinite _)] at hP
  push Not at hP
  obtain ⟨x, hx, hP⟩ := hP
  rw [map_zero] at hP
  have xpos (i) : 0 < x i := hx _ trivial
  have : NeZero n := ⟨by omega⟩
  refine ⟨Fin.snoc x (-(∑ i, x i)), ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_castSucc]
  · refine Fin.lastCases ?_ fun i => ?_
    · rw [Fin.snoc_last, neg_ne_zero]
      exact (Finset.sum_pos (fun i _ => xpos i) Finset.univ_nonempty).ne'
    · rw [Fin.snoc_castSucc]
      exact (xpos i).ne'
  · rw [aeval_eq_eval]
    simpa [Function.comp_def] using hP

lemma aeval_scale {ι R : Type} [CommRing R] [Algebra ℚ R] {P : MvPolynomial ι ℚ} {d : ℕ}
    (hp : P.IsHomogeneous d) (x : ι → R) (t : R) :
    aeval (t • x) P = t ^ d * aeval x P :=
  AlgebraicGeometry.PSpace.hom_eval_scale hp (aeval _).toRingHom (aeval _).toRingHom t
    (by simp) (by simp)

lemma avoid_smul_iff {E : Type} [Field E] [CharZero E] {P : MvPolynomial (Fin n) ℚ} {d : ℕ}
    (hp : P.IsHomogeneous d) (a : Fin (n + 1) → E) {t : E} (ht : t ≠ 0) :
    aeval ((t • a) ∘ Fin.castSucc) P ≠ 0 ↔ aeval (a ∘ Fin.castSucc) P ≠ 0 := by
  change aeval (t • (a ∘ Fin.castSucc)) P ≠ 0 ↔ _
  rw [aeval_scale hp, mul_ne_zero_iff, and_iff_right (pow_ne_zero _ ht)]

end HigherAbc
end OAI.NumberTheory.Vojta.Unbounded

end
end
