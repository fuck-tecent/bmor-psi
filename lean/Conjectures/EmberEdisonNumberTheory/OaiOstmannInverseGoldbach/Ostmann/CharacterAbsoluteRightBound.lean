import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothTruncatedContour
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterGammaContour
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteLaplaceDensity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseCoverageContradiction
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CosecantRowSum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOuterResidueComparison
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LogDerivativeDiskBound

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterLogDerivativeRight.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem character_logDeriv_right_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter) (s : ℂ), s.re = 3 / 2 → ‖logDeriv χ.L s‖ ≤ C := by
  let f : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
  let C : ℝ := ∑' n, ‖LSeries.term f (3 / 2 : ℂ) n‖
  have hsum : LSeriesSummable f (3 / 2 : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)
  have hC : 0 ≤ C := tsum_nonneg (fun _ => norm_nonneg _)
  refine ⟨C + 1, by positivity, ?_⟩
  intro χ s hs
  have hcs : LSeriesSummable (characterMangoldtCoefficient χ) s :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ.character (by rw [hs]; norm_num)
  have hterm (n : ℕ) : ‖LSeries.term (characterMangoldtCoefficient χ) s n‖ ≤
      ‖LSeries.term f (3 / 2 : ℂ) n‖ := by
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq, hs]
    rw [show (3 / 2 : ℂ).re = (3 / 2 : ℝ) by norm_num]
    split_ifs with hn
    · exact le_rfl
    · apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      dsimp only [characterMangoldtCoefficient, f]
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.character.norm_le_one _)
  calc
    ‖logDeriv χ.L s‖ = ‖LSeries (characterMangoldtCoefficient χ) s‖ := by
      rw [χ.mangoldt_LSeries_eq s (by rw [hs]; norm_num), logDeriv_apply, neg_div, norm_neg]
    _ ≤ ∑' n, ‖LSeries.term (characterMangoldtCoefficient χ) s n‖ :=
      norm_tsum_le_tsum_norm hcs.norm
    _ ≤ C := hcs.norm.tsum_le_tsum hterm hsum.norm
    _ ≤ C + 1 := by linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterCompletedLogDerivative.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex
open scoped Classical

theorem PrimitiveComplexCharacter.L_eq_completed_mul_all (χ : PrimitiveComplexCharacter) :
    χ.L = χ.completed * χ.gammaInverse := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  have hq : χ.modulus ≠ 1 := fun h => χ.nontrivial (DirichletCharacter.level_one' χ.character h)
  funext s
  exact (DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ.character s (.inr hq)).trans
    (div_eq_mul_inv _ _)

theorem PrimitiveComplexCharacter.logDeriv_L_eq_completed_add
    (χ : PrimitiveComplexCharacter) (s : ℂ) (hs : χ.L s ≠ 0) :
    logDeriv χ.L s = logDeriv χ.completed s + logDeriv χ.gammaInverse s := by
  have he := congrFun χ.L_eq_completed_mul_all s
  change χ.L s = χ.completed s * χ.gammaInverse s at he
  have hne : χ.completed s ≠ 0 ∧ χ.gammaInverse s ≠ 0 :=
    mul_ne_zero_iff.mp (he ▸ hs)
  rw [χ.L_eq_completed_mul_all,
    logDeriv_mul s hne.1 hne.2 (χ.completed_analytic s).differentiableAt
      (χ.gammaInverse_analytic s).differentiableAt]

theorem PrimitiveComplexCharacter.completed_ne_zero_right
    (χ : PrimitiveComplexCharacter) (s : ℂ) (hs : 1 ≤ s.re) : χ.completed s ≠ 0 := by
  have h := χ.L_ne_zero_one_le_re s hs
  rw [χ.L_eq_completed_mul_all] at h
  exact (mul_ne_zero_iff.mp h).1

theorem PrimitiveComplexCharacter.completed_logDeriv_reflection
    (χ : PrimitiveComplexCharacter) (s : ℂ) (hs : 1 ≤ s.re) :
    logDeriv χ.completed (1 - s) =
      -Complex.log (χ.modulus : ℂ) - logDeriv χ.inverse.completed s := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  let G : ℂ → ℂ := fun z => (χ.modulus : ℂ) ^ (z - 1 / 2) *
    DirichletCharacter.rootNumber χ.character
  have hq : (χ.modulus : ℂ) ≠ 0 := by exact_mod_cast χ.positive.ne'
  have hp := ((hasDerivAt_id s).sub_const (1 / 2 : ℂ)).const_cpow (.inl hq)
  simp only [id_eq, mul_one] at hp
  have hpne : (χ.modulus : ℂ) ^ (s - 1 / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hq)
  have hG : DifferentiableAt ℂ G s := hp.differentiableAt.mul_const _
  have hGne : G s ≠ 0 := mul_ne_zero hpne χ.rootNumber_ne_zero
  have hGlog : logDeriv G s = Complex.log (χ.modulus : ℂ) := by
    rw [show G = (fun z => (χ.modulus : ℂ) ^ (z - 1 / 2) *
      DirichletCharacter.rootNumber χ.character) from rfl,
      logDeriv_mul_const s _ χ.rootNumber_ne_zero, logDeriv_apply, hp.deriv]
    rw [mul_div_right_comm, div_self hpne, one_mul]
  have he : χ.completed ∘ (fun z => 1 - z) = G * χ.inverse.completed := by
    funext z
    exact χ.primitive.completedLFunction_one_sub z
  have hl := congrArg (fun f : ℂ → ℂ => logDeriv f s) he
  rw [logDeriv_comp (χ.completed_analytic (1 - s)).differentiableAt
      ((hasDerivAt_id s).const_sub 1).differentiableAt,
    logDeriv_mul s hGne (χ.inverse.completed_ne_zero_right s hs) hG
      (χ.inverse.completed_analytic s).differentiableAt, hGlog] at hl
  have hd : deriv (fun z : ℂ => 1 - z) s = -1 := by
    simp
  rw [hd] at hl
  linear_combination -hl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterLogDerivativeLeft.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex


theorem character_logDeriv_left_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter) (s : ℂ), s.re = -(1 / 2 : ℝ) →
      ‖logDeriv χ.L s‖ ≤ C * (1 + Real.log (χ.modulus : ℝ) + |s.im|) := by
  obtain ⟨A, hA, hright⟩ := character_logDeriv_right_bound
  obtain ⟨B, hB, hgamma⟩ := characterGammaInverse_contour_bound
  refine ⟨1 + A + 2 * B, by positivity, ?_⟩
  intro χ s hs
  have hr : (1 - s).re = (3 / 2 : ℝ) := by simp; linarith
  have hne : s ≠ 0 := by intro he; subst s; norm_num at hs
  have hL := χ.logDeriv_L_eq_completed_add s
    (χ.L_ne_zero_left_ne_origin s hs.ge (by linarith) hne)
  have hLi := χ.inverse.logDeriv_L_eq_completed_add (1 - s)
    (χ.inverse.L_ne_zero_one_le_re _ (by rw [hr]; norm_num))
  have hCi : logDeriv χ.inverse.completed (1 - s) =
      logDeriv χ.inverse.L (1 - s) - logDeriv χ.inverse.gammaInverse (1 - s) := by
    linear_combination -hLi
  have hR := χ.completed_logDeriv_reflection (1 - s) (by rw [hr]; norm_num)
  have hcomp : 1 - (1 - s) = s := by ring
  rw [hcomp] at hR
  rw [hL, hR, hCi]
  have hq : 1 ≤ (χ.modulus : ℝ) := by exact_mod_cast χ.positive
  have hlogq : 0 ≤ Real.log (χ.modulus : ℝ) := Real.log_nonneg hq
  have hnlog : ‖Complex.log (χ.modulus : ℂ)‖ = Real.log (χ.modulus : ℝ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity), norm_real,
      Real.norm_eq_abs, abs_of_nonneg hlogq]
  have hri := hright χ.inverse (1 - s) hr
  have hgi := hgamma χ.inverse (1 - s) (.inr hr)
  have hgc := hgamma χ s (.inl hs)
  simp only [sub_im, one_im, zero_sub, abs_neg] at hgi
  calc
    _ ≤ ‖-Complex.log (χ.modulus : ℂ)‖ +
        ‖logDeriv χ.inverse.L (1 - s) - logDeriv χ.inverse.gammaInverse (1 - s)‖ +
          ‖logDeriv χ.gammaInverse s‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (le_refl _))
    _ ≤ Real.log (χ.modulus : ℝ) + (A + B * (1 + |s.im|)) + B * (1 + |s.im|) := by
      rw [norm_neg, hnlog]
      exact add_le_add (add_le_add (le_refl _) ((norm_sub_le _ _).trans (add_le_add hri hgi))) hgc
    _ ≤ _ := by
      nlinarith [abs_nonneg s.im, mul_nonneg hA.le hlogq,
        mul_nonneg hA.le (abs_nonneg s.im), mul_nonneg hB.le hlogq]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterEnumerationCount.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

def ComplexZeroEnumeration.RespectsMultiplicity {χ : PrimitiveComplexCharacter}
    (Z : ComplexZeroEnumeration χ) : Prop :=
  ∀ (S : Finset ℕ) (z : ℂ),
    (S.filter (fun i => Z.zeros i = z)).card ≤ analyticOrderNatAt χ.L z

theorem ComplexZeroEnumeration.count_zero_eq_card {χ : PrimitiveComplexCharacter}
    (Z : ComplexZeroEnumeration χ) (T : ℝ) : Z.count 0 T = (Z.heightIndices T).card := by
  unfold ComplexZeroEnumeration.count
  congr 1
  apply Finset.filter_true_of_mem
  intro i _
  exact (Z.in_strip i).1.le

theorem ComplexZeroEnumeration.count_bound_of_multiplicity {χ : PrimitiveComplexCharacter}
    (Z : ComplexZeroEnumeration χ) (hZ : Z.RespectsMultiplicity) (T : ℝ) (hT : 0 ≤ T) :
    (Z.count 0 T : ℝ) ≤ (32 / Real.log (14 / 13)) * (T + 1) *
      Real.log ((χ.modulus : ℝ) * (T + 2)) := by
  let S := Z.heightIndices T
  let F := S.image Z.zeros
  have hcard : S.card = ∑ z ∈ F, (S.filter fun i => Z.zeros i = z).card :=
    Finset.card_eq_sum_card_image Z.zeros S
  have hbound : (S.card : ℝ) ≤ ∑ z ∈ F, (characterZeroOrder χ z : ℝ) := by
    rw [hcard, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro z hz
    have hh := hZ S z
    rw [characterZeroOrder_eq_nat]
    exact_mod_cast hh
  rw [Z.count_zero_eq_card]
  apply hbound.trans
  apply χ.full_zero_sum_rate T hT F
  intro z hz
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
  exact ⟨(Z.in_strip i).1, (Z.in_strip i).2, (Z.mem_heightIndices T i).mp hi⟩


noncomputable def smoothExplicitFormula_of_multiplicity {Z : ∀ χ, ComplexZeroEnumeration χ}
    (hZ : ∀ χ, (Z χ).RespectsMultiplicity) (E : ℝ) (hE : 0 < E)
    (hformula : ∀ χ : PrimitiveComplexCharacter, ∀ X : ℝ, 2 ≤ X →
      ‖smoothMangoldtMean χ.modulus χ.character X +
        (∑' i, smoothZeroTerm Z χ X i) + smoothTrivialZeroTerm χ‖ ≤
          E / Real.sqrt X * Real.log (2 * (χ.modulus : ℝ))) :
    PublishedSmoothExplicitFormula Z :=
  smoothExplicitFormula_of_individual E (32 / Real.log (14 / 13)) hE
    (div_pos (by norm_num) (Real.log_pos (by norm_num)))
    (fun χ T hT => (Z χ).count_bound_of_multiplicity (hZ χ) T hT) hformula

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/PrimitiveCharacterSieve.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Matrix
open scoped BigOperators Classical

 theorem sum_units_eq_sum_ite {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    (∑ u : (ZMod q)ˣ, f u) = ∑ x : ZMod q, if IsUnit x then f x else 0 := by
  classical
  calc
    _ = ∑ x ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit, f x := by
      apply Finset.sum_bij (fun (u : (ZMod q)ˣ) _ => (u : ZMod q))
      · intro u _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact u.isUnit
      · intro u _ v _ huv
        exact Units.val_injective huv
      · intro x hx
        obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hx).2
        exact ⟨u, Finset.mem_univ _, hu⟩
      · intro _ _
        rfl
    _ = _ := by rw [Finset.sum_filter]

 theorem primitive_unit_gauss {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (a : ZMod q) :
    (∑ u : (ZMod q)ˣ, χ u * ZMod.stdAddChar ((u : ZMod q) * a)) =
      χ⁻¹ a * gaussSum χ ZMod.stdAddChar := by
  rw [sum_units_eq_sum_ite (fun x : ZMod q => χ x * ZMod.stdAddChar (x * a))]
  have he : (∑ x : ZMod q, if IsUnit x then χ x * ZMod.stdAddChar (x * a) else 0) =
      ∑ x : ZMod q, χ x * ZMod.stdAddChar (x * a) := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : IsUnit x
    · rw [ite_eq_left hx]
    · rw [ite_eq_right hx, χ.map_nonunit hx, zero_mul]
  rw [he]
  have hg := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ a
  simpa only [gaussSum, AddChar.mulShift_apply, mul_comm a] using hg

 theorem primitive_character_sieve {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (c : ι → ℂ) (a : ι → ZMod q) :
    ‖∑ j, c j * χ⁻¹ (a j)‖ ^ 2 ≤
      ∑ u : (ZMod q)ˣ, ‖∑ j, c j * ZMod.stdAddChar ((u : ZMod q) * a j)‖ ^ 2 := by
  let U : (ZMod q)ˣ → ℂ := fun u => star (χ u)
  let V : (ZMod q)ˣ → ℂ := fun u => ∑ j, c j * ZMod.stdAddChar ((u : ZMod q) * a j)
  have hid : star U ⬝ᵥ V = (∑ j, c j * χ⁻¹ (a j)) * gaussSum χ ZMod.stdAddChar := by
    change (∑ u : (ZMod q)ˣ, star (star (χ u)) * ∑ j, c j * ZMod.stdAddChar ((u : ZMod q) * a j)) = _
    simp only [star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ j, c j * ∑ u : (ZMod q)ˣ, χ u * ZMod.stdAddChar ((u : ZMod q) * a j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        ring
      _ = _ := by simp_rw [primitive_unit_gauss χ hχ]; rw [Finset.sum_mul]; congr 1; funext j; ring
  have hU : (∑ u, ‖U u‖ ^ 2) ≤ (q : ℝ) := by
    have hcard : Fintype.card (ZMod q)ˣ ≤ Fintype.card (ZMod q) :=
      Fintype.card_le_of_injective (fun u : (ZMod q)ˣ => (u : ZMod q)) Units.val_injective
    simp only [U, norm_star, χ.unit_norm_eq_one, one_pow, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast (hcard.trans_eq (ZMod.card q))
  have hh := finite_complex_cauchy_schwarz U V
  rw [hid, norm_mul, mul_pow, primitive_gauss_norm_sq χ hχ] at hh
  have hE : 0 ≤ ∑ u, ‖V u‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hm := hh.trans (mul_le_mul_of_nonneg_right hU hE)
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  exact (mul_le_mul_iff_right₀ hq).mp (by simpa only [mul_comm] using hm)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterUnitParseval.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

 theorem character_unit_gram {q : ℕ} [NeZero q] (u v : (ZMod q)ˣ) :
    (∑ χ : DirichletCharacter ℂ q, χ u * star (χ v)) =
      if u = v then (q.totient : ℂ) else 0 := by
  have hs (χ : DirichletCharacter ℂ q) : star (χ (v : ZMod q)) = χ ((v : ZMod q)⁻¹) := by
    rw [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit]
    rw [ZMod.inv_coe_unit]
  calc
    _ = ∑ χ : DirichletCharacter ℂ q, χ ((v : ZMod q)⁻¹) * χ u := by
      apply Finset.sum_congr rfl
      intro χ _
      rw [hs χ, mul_comm]
    _ = _ := by
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ v.isUnit]
      congr 1
      exact propext ⟨fun h => (Units.val_injective h).symm,
        fun h => congrArg Units.val h.symm⟩

 theorem character_unit_parseval {q : ℕ} [NeZero q] (f : (ZMod q)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ u : (ZMod q)ˣ, χ u * f u‖ ^ 2) =
      (q.totient : ℝ) * ∑ u : (ZMod q)ˣ, ‖f u‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Eq.trans (b := ∑ u : (ZMod q)ˣ, ∑ v : (ZMod q)ˣ,
    f u * star (f v) * (∑ χ : DirichletCharacter ℂ q, χ u * star (χ v)))
  · apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ _
    simp only [starRingEnd_apply]
    ring
  · simp_rw [character_unit_gram]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    apply Finset.sum_congr rfl
    intro u _
    simp only [starRingEnd_apply]
    ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/PrimitiveCharacterEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

 theorem primitive_inverse_energy {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι]
    (S : Finset (DirichletCharacter ℂ q)) (hS : ∀ χ ∈ S, χ.IsPrimitive)
    (c : ι → ℂ) (a : ι → ZMod q) :
    (q : ℝ) * ∑ χ ∈ S, ‖∑ j, c j * χ⁻¹ (a j)‖ ^ 2 ≤
      (q.totient : ℝ) * ∑ u : (ZMod q)ˣ,
        ‖∑ j, c j * ZMod.stdAddChar ((u : ZMod q) * a j)‖ ^ 2 := by
  let f : (ZMod q)ˣ → ℂ := fun u => ∑ j, c j * ZMod.stdAddChar ((u : ZMod q) * a j)
  have hid (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
      (q : ℝ) * ‖∑ j, c j * χ⁻¹ (a j)‖ ^ 2 = ‖∑ u : (ZMod q)ˣ, χ u * f u‖ ^ 2 := by
    have hg : (∑ u : (ZMod q)ˣ, χ u * f u) =
        (∑ j, c j * χ⁻¹ (a j)) * gaussSum χ ZMod.stdAddChar := by
      simp only [f, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc
        _ = ∑ j, c j * ∑ u : (ZMod q)ˣ,
            χ u * ZMod.stdAddChar ((u : ZMod q) * a j) := by
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro u _
          ring
        _ = _ := by
          simp_rw [primitive_unit_gauss χ hχ]
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          ring
    rw [hg, norm_mul, mul_pow, primitive_gauss_norm_sq χ hχ, mul_comm]
  calc
    _ = ∑ χ ∈ S, ‖∑ u : (ZMod q)ˣ, χ u * f u‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun χ hχ => hid χ (hS χ hχ))
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖∑ u : (ZMod q)ˣ, χ u * f u‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
    _ = _ := character_unit_parseval f

 theorem primitive_inverse_energy_le {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι]
    (S : Finset (DirichletCharacter ℂ q)) (hS : ∀ χ ∈ S, χ.IsPrimitive)
    (c : ι → ℂ) (a : ι → ZMod q) :
    (∑ χ ∈ S, ‖∑ j, c j * χ⁻¹ (a j)‖ ^ 2) ≤
      ∑ u : (ZMod q)ˣ, ‖∑ j, c j * ZMod.stdAddChar ((u : ZMod q) * a j)‖ ^ 2 := by
  have ht : q.totient ≤ q := Nat.totient_le q
  have h := primitive_inverse_energy S hS c a
  have he : 0 ≤ ∑ u : (ZMod q)ˣ,
      ‖∑ j, c j * ZMod.stdAddChar ((u : ZMod q) * a j)‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  exact (mul_le_mul_iff_right₀ hq).mp
    (h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) he))

 theorem primitive_character_energy_le {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι]
    (S : Finset (DirichletCharacter ℂ q)) (hS : ∀ χ ∈ S, χ.IsPrimitive)
    (c : ι → ℂ) (a : ι → ZMod q) :
    (∑ χ ∈ S, ‖∑ j, c j * χ (a j)‖ ^ 2) ≤
      ∑ u : (ZMod q)ˣ, ‖∑ j, star (c j) *
        ZMod.stdAddChar ((u : ZMod q) * a j)‖ ^ 2 := by
  have h := primitive_inverse_energy_le S hS (fun j => star (c j)) a
  have hn (χ : DirichletCharacter ℂ q) :
      ‖∑ j, star (c j) * χ⁻¹ (a j)‖ = ‖∑ j, c j * χ (a j)‖ := by
    calc
      _ = ‖star (∑ j, c j * χ (a j))‖ := by
        congr 1
        simp only [star_sum, star_mul, MulChar.star_apply', mul_comm]
      _ = _ := norm_star _
  simpa only [hn] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterAbsoluteRightBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex LSeries
open scoped ComplexOrder

 theorem character_logDeriv_right_pole_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter) (s : ℂ), 1 < s.re → s.re ≤ 2 →
      ‖logDeriv χ.L s‖ ≤ 1 / (s.re - 1) + C := by
  obtain ⟨C, hC, hb⟩ := exists_vonMangoldt_series_bound
  refine ⟨C, hC, ?_⟩
  intro χ s hs hs2
  let a : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
  have ha : LSeriesSummable a (s.re : ℂ) := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have ht : LSeriesSummable (characterMangoldtCoefficient χ) s :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ.character hs
  have hsame (n : ℕ) : ‖LSeries.term a s n‖ = ‖LSeries.term a (s.re : ℂ) n‖ := by
    simp only [LSeries.norm_term_eq, Complex.ofReal_re]
  have hn (n : ℕ) : ‖LSeries.term (characterMangoldtCoefficient χ) s n‖ ≤
      ‖LSeries.term a (s.re : ℂ) n‖ := by
    rw [← hsame n]
    apply LSeries.norm_term_le
    change ‖χ.character (n : ZMod χ.modulus) * a n‖ ≤ ‖a n‖
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.character.norm_le_one _)
  have hr (n : ℕ) : ‖LSeries.term a (s.re : ℂ) n‖ =
      (LSeries.term a (s.re : ℂ) n).re := by
    have hp : (0 : ℂ) ≤ a n := by
      change (0 : ℂ) ≤ (ArithmeticFunction.vonMangoldt n : ℂ)
      exact_mod_cast ArithmeticFunction.vonMangoldt_nonneg (n := n)
    have hh := congrArg Complex.re (Complex.eq_coe_norm_of_nonneg (LSeries.term_nonneg hp s.re))
    simpa only [Complex.ofReal_re] using hh.symm
  calc
    _ = ‖LSeries (characterMangoldtCoefficient χ) s‖ := by
      rw [χ.mangoldt_LSeries_eq s hs, logDeriv_apply, neg_div, norm_neg]
    _ ≤ ∑' n, ‖LSeries.term (characterMangoldtCoefficient χ) s n‖ := norm_tsum_le_tsum_norm ht.norm
    _ ≤ ∑' n, ‖LSeries.term a (s.re : ℂ) n‖ := ht.norm.tsum_le_tsum hn ha.norm
    _ = (LSeries a (s.re : ℂ)).re := by simp_rw [hr]; exact (Complex.re_tsum ha).symm
    _ ≤ ‖LSeries a (s.re : ℂ)‖ := Complex.re_le_norm _
    _ ≤ _ := hb s.re hs hs2

end Ostmann

end OAI

end
