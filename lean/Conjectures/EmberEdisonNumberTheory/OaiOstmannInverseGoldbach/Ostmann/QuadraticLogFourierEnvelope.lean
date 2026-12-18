import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CRTFourier
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.NormalizedCharacterPoisson
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticDivisorDyadicPartition
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RealQuadraticPhase
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticGaussCRT.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

 theorem jacobiComplex_crt {m n : ℕ} [NeZero m] [NeZero n]
    (h : m.Coprime n) (x : ZMod (m * n)) :
    jacobiComplex (m * n) x =
      jacobiComplex m ((ZMod.chineseRemainder h) x).1 *
      jacobiComplex n ((ZMod.chineseRemainder h) x).2 := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  have he : (ZMod.chineseRemainder h) (z : ZMod (m * n)) =
      ((z : ZMod m), (z : ZMod n)) := map_intCast (ZMod.chineseRemainder h) z
  rw [he]
  change jacobiComplex (m * n) (z : ZMod (m * n)) =
    jacobiComplex m (z : ZMod m) * jacobiComplex n (z : ZMod n)
  rw [jacobiComplex_intCast, jacobiComplex_intCast, jacobiComplex_intCast,
    jacobiSym.mul_right' z (NeZero.ne m) (NeZero.ne n)]
  push_cast
  rfl

 theorem jacobiComplex_inv_unit (m : ℕ) [NeZero m] (x : ZMod m) (hx : IsUnit x) :
    jacobiComplex m x⁻¹ = jacobiComplex m x := by
  have hmul : jacobiComplex m x * jacobiComplex m x⁻¹ = 1 := by
    rw [← map_mul, ZMod.mul_inv_of_unit x hx, map_one]
  have hsq : jacobiComplex m x * jacobiComplex m x = 1 := by
    have hh := congrArg (fun χ : DirichletCharacter ℂ m => χ x)
      (jacobiComplex_isQuadratic m).sq_eq_one
    simpa only [pow_two, MulChar.coeToFun_mul, Pi.mul_apply, MulChar.one_apply hx] using hh
  exact mul_left_cancel₀ (IsUnit.ne_zero (hx.map (jacobiComplex m))) (hmul.trans hsq.symm)

 theorem quadratic_gauss_crt {m n : ℕ} [NeZero m] [NeZero n]
    (h : m.Coprime n) (hm : Squarefree m) (hn : Squarefree n)
    (hom : Odd m) (hon : Odd n) :
    gaussSum (jacobiComplex (m * n)) ZMod.stdAddChar =
      jacobiComplex m (n : ZMod m) * jacobiComplex n (m : ZMod n) *
        gaussSum (jacobiComplex m) ZMod.stdAddChar *
        gaussSum (jacobiComplex n) ZMod.stdAddChar := by
  have hp := additiveFourier_crt h (jacobiComplex m) (jacobiComplex n) (-1)
  have heq : (fun x : ZMod (m * n) =>
      jacobiComplex m ((ZMod.chineseRemainder h) x).1 *
      jacobiComplex n ((ZMod.chineseRemainder h) x).2) = jacobiComplex (m * n) :=
    funext (fun x => (jacobiComplex_crt h x).symm)
  rw [heq, primitive_character_fourier _
      (jacobiComplex_squarefree_primitive (m * n) ((Nat.squarefree_mul h).mpr ⟨hm, hn⟩)
        (hom.mul hon)),
    primitive_character_fourier _ (jacobiComplex_squarefree_primitive m hm hom),
    primitive_character_fourier _ (jacobiComplex_squarefree_primitive n hn hon),
    (jacobiComplex_isQuadratic (m * n)).inv,
    (jacobiComplex_isQuadratic m).inv, (jacobiComplex_isQuadratic n).inv] at hp
  simp only [map_neg, map_one, Prod.fst_neg, Prod.snd_neg, Prod.fst_one, Prod.snd_one,
    mul_neg, mul_one, neg_neg] at hp
  rw [jacobiComplex_inv_unit m _ ((ZMod.isUnit_iff_coprime n m).mpr h.symm),
    jacobiComplex_inv_unit n _ ((ZMod.isUnit_iff_coprime m n).mpr h)] at hp
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  push_cast at hp
  field_simp [hm0, hn0] at hp
  linear_combination hp

 theorem quadratic_gauss_phase_crt {m n : ℕ} [NeZero m] [NeZero n]
    (h : m.Coprime n) (hm : Squarefree m) (hn : Squarefree n)
    (hom : Odd m) (hon : Odd n) :
    jacobiGaussPhase (m * n) =
      jacobiComplex m (n : ZMod m) * jacobiComplex n (m : ZMod n) *
        jacobiGaussPhase m * jacobiGaussPhase n := by
  unfold jacobiGaussPhase
  rw [quadratic_gauss_crt h hm hn hom hon, Nat.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg m), Complex.ofReal_mul]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticGaussMultiplier.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

noncomputable def quadraticGaussMultiplier (n : ℕ) : ℂ :=
  if h : n = 0 then 0 else @jacobiGaussPhase n ⟨h⟩

 theorem quadraticGaussMultiplier_norm {n : ℕ} (hn : Squarefree n) (ho : Odd n) :
    ‖quadraticGaussMultiplier n‖ = 1 := by
  rw [quadraticGaussMultiplier, dite_eq_right hn.ne_zero]
  exact @jacobiGaussPhase_norm n ⟨hn.ne_zero⟩ hn ho

 theorem quadratic_jacobi_reciprocity_sign {m n : ℕ} [NeZero m] [NeZero n]
    (h : m.Coprime n) (hm : Odd m) (hn : Odd n) :
    jacobiComplex m (n : ZMod m) * jacobiComplex n (m : ZMod n) =
      if m % 4 = 3 ∧ n % 4 = 3 then (-1 : ℂ) else 1 := by
  have hc₁ : jacobiComplex m (n : ZMod m) = (jacobiSym (n : ℤ) m : ℂ) := by
    simpa only [Int.cast_natCast] using jacobiComplex_intCast m (n : ℤ)
  have hc₂ : jacobiComplex n (m : ZMod n) = (jacobiSym (m : ℤ) n : ℂ) := by
    simpa only [Int.cast_natCast] using jacobiComplex_intCast n (m : ℤ)
  rw [hc₁, hc₂, ← Int.cast_mul]
  have hs : jacobiSym (n : ℤ) m ^ 2 = 1 := jacobiSym.sq_one (by exact h.symm)
  by_cases hm3 : m % 4 = 3
  · by_cases hn3 : n % 4 = 3
    · rw [ite_eq_left ⟨hm3, hn3⟩,
        jacobiSym.quadratic_reciprocity_three_mod_four hm3 hn3]
      have hh : jacobiSym (n : ℤ) m * -jacobiSym (n : ℤ) m = -1 := by nlinarith
      rw [hh, Int.cast_neg, Int.cast_one]
    · have hn1 : n % 4 = 1 := by
        obtain hn1 | hn3' := Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hn)
        · exact hn1
        · exact (hn3 hn3').elim
      rw [ite_eq_right (fun hh => hn3 hh.2),
        jacobiSym.quadratic_reciprocity_one_mod_four' hm hn1, ← pow_two, hs, Int.cast_one]
  · have hm1 : m % 4 = 1 := by
      obtain hm1 | hm3' := Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hm)
      · exact hm1
      · exact (hm3 hm3').elim
    rw [ite_eq_right (fun hh => hm3 hh.1),
      jacobiSym.quadratic_reciprocity_one_mod_four hm1 hn, ← pow_two, hs, Int.cast_one]

 theorem quadraticGaussMultiplier_mul {m n : ℕ} (h : m.Coprime n)
    (hm : Squarefree m) (hn : Squarefree n) (hom : Odd m) (hon : Odd n) :
    quadraticGaussMultiplier (m * n) =
      (if m % 4 = 3 ∧ n % 4 = 3 then (-1 : ℂ) else 1) *
        quadraticGaussMultiplier m * quadraticGaussMultiplier n := by
  let : NeZero m := ⟨hm.ne_zero⟩
  let : NeZero n := ⟨hn.ne_zero⟩
  rw [quadraticGaussMultiplier, dite_eq_right (mul_ne_zero hm.ne_zero hn.ne_zero),
    quadraticGaussMultiplier, dite_eq_right hm.ne_zero,
    quadraticGaussMultiplier, dite_eq_right hn.ne_zero,
    quadratic_gauss_phase_crt h hm hn hom hon, quadratic_jacobi_reciprocity_sign h hom hon]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticGaussBilinear.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators ComplexConjugate

noncomputable def quadraticGaussLeft (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  a n * quadraticGaussMultiplier n

noncomputable def quadraticGaussRight (b : ℕ → ℂ) (n : ℕ) : ℂ :=
  b n * conj (quadraticGaussMultiplier n)

noncomputable def quadraticThreeClass (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n % 4 = 3 then a n else 0

noncomputable def quadraticGaussDivisorBilinear (N₁ N₂ d : ℕ)
    (a b : ℕ → ℂ) (m : ℤ) : ℂ :=
  ∑ s ∈ oddSquarefreeRange N₁, ∑ t ∈ oddSquarefreeRange N₂,
    (if s.Coprime t ∧ d ∣ s * t then (1 : ℂ) else 0) *
      a s * conj (b t) * quadraticGaussMultiplier (s * t) *
      (jacobiSym m s : ℂ) * (jacobiSym m t : ℂ)

 theorem quadratic_gauss_divisor_bilinear_split (N₁ N₂ d : ℕ)
    (a b : ℕ → ℂ) (m : ℤ) :
    quadraticGaussDivisorBilinear N₁ N₂ d a b m =
      quadraticDivisorBilinear N₁ N₂ d (quadraticGaussLeft a) (quadraticGaussRight b) m -
      2 * quadraticDivisorBilinear N₁ N₂ d
        (quadraticThreeClass (quadraticGaussLeft a))
        (quadraticThreeClass (quadraticGaussRight b)) m := by
  unfold quadraticGaussDivisorBilinear quadraticDivisorBilinear
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  obtain ⟨_, hos, hss⟩ := Finset.mem_filter.mp hs
  obtain ⟨_, hot, hst⟩ := Finset.mem_filter.mp ht
  by_cases hc : s.Coprime t ∧ d ∣ s * t
  · rw [ite_eq_left hc, quadraticGaussMultiplier_mul hc.1 hss hst hos hot]
    simp only [quadraticGaussLeft, quadraticGaussRight, quadraticThreeClass,
      map_mul, starRingEnd_self_apply]
    by_cases hs3 : s % 4 = 3 <;> by_cases ht3 : t % 4 = 3 <;>
      simp only [hs3, ht3, and_self, and_false, false_and, ite_true, ite_false,
        map_zero, map_mul, starRingEnd_self_apply, mul_zero, zero_mul, sub_zero, one_mul] <;> ring
  · simp [hc]

 theorem quadraticGaussLeft_norm {N n : ℕ} (hn : n ∈ oddSquarefreeRange N)
    (a : ℕ → ℂ) : ‖quadraticGaussLeft a n‖ = ‖a n‖ := by
  obtain ⟨_, ho, hs⟩ := Finset.mem_filter.mp hn
  rw [quadraticGaussLeft, norm_mul, quadraticGaussMultiplier_norm hs ho, mul_one]

 theorem quadraticGaussRight_norm {N n : ℕ} (hn : n ∈ oddSquarefreeRange N)
    (b : ℕ → ℂ) : ‖quadraticGaussRight b n‖ = ‖b n‖ := by
  obtain ⟨_, ho, hs⟩ := Finset.mem_filter.mp hn
  rw [quadraticGaussRight, norm_mul, Complex.norm_conj,
    quadraticGaussMultiplier_norm hs ho, mul_one]

 theorem quadraticSieveEnergy_gaussLeft (N : ℕ) (a : ℕ → ℂ) :
    quadraticSieveEnergy N (quadraticGaussLeft a) = quadraticSieveEnergy N a := by
  apply Finset.sum_congr rfl
  intro n hn
  rw [quadraticGaussLeft_norm hn]

 theorem quadraticSieveEnergy_gaussRight (N : ℕ) (b : ℕ → ℂ) :
    quadraticSieveEnergy N (quadraticGaussRight b) = quadraticSieveEnergy N b := by
  apply Finset.sum_congr rfl
  intro n hn
  rw [quadraticGaussRight_norm hn]

 theorem quadraticSieveEnergy_threeClass (N : ℕ) (a : ℕ → ℂ) :
    quadraticSieveEnergy N (quadraticThreeClass a) ≤ quadraticSieveEnergy N a := by
  apply Finset.sum_le_sum
  intro n _
  unfold quadraticThreeClass
  split_ifs
  · rfl
  · simp

 theorem quadraticDivisorMoment_gaussLeft (N : ℕ) (a : ℕ → ℂ) :
    quadraticDivisorMoment N (quadraticGaussLeft a) = quadraticDivisorMoment N a := by
  apply Finset.sum_congr rfl
  intro n hn
  rw [quadraticGaussLeft_norm hn]

 theorem quadraticDivisorMoment_gaussRight (N : ℕ) (b : ℕ → ℂ) :
    quadraticDivisorMoment N (quadraticGaussRight b) = quadraticDivisorMoment N b := by
  apply Finset.sum_congr rfl
  intro n hn
  rw [quadraticGaussRight_norm hn]

 theorem quadraticDivisorMoment_threeClass (N : ℕ) (a : ℕ → ℂ) :
    quadraticDivisorMoment N (quadraticThreeClass a) ≤ quadraticDivisorMoment N a := by
  apply Finset.sum_le_sum
  intro n _
  unfold quadraticThreeClass
  split_ifs
  · rfl
  · simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    positivity

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticFourierSeparation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory
open scoped Classical BigOperators SchwartzMap FourierTransform ComplexConjugate

 theorem quadratic_schwartz_inversion (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    f x = ∫ u : ℝ, realAdditivePhase (u * x) * 𝓕 f u := by
  have hi := congrArg (fun g : 𝓢(ℝ, ℂ) => g x)
    (show (𝓕⁻ (𝓕 f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) = f from
      FourierTransform.fourierInv_fourier_eq f)
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
    Real.fourier_real_eq_integral_exp_smul] at hi
  rw [← hi]
  apply integral_congr_ae
  filter_upwards with u
  congr 1
  unfold realAdditivePhase
  congr 1
  push_cast
  ring

 theorem quadratic_log_pair_integrable (f : 𝓢(ℝ, ℂ)) (c : ℂ) (s t : ℕ) :
    Integrable (fun u : ℝ => c * realAdditivePhase (u * Real.log s) *
      realAdditivePhase (u * Real.log t) * 𝓕 f u) := by
  apply (((𝓕 f : 𝓢(ℝ, ℂ)).integrable.norm).const_mul ‖c‖).mono'
    (by unfold realAdditivePhase; fun_prop)
  filter_upwards with u
  simp only [norm_mul, norm_realAdditivePhase, mul_one, le_refl]

 theorem quadratic_finite_log_separation (f : 𝓢(ℝ, ℂ)) (S T : Finset ℕ)
    (c : ℕ → ℕ → ℂ) :
    (∑ s ∈ S, ∑ t ∈ T, c s t * f (Real.log s + Real.log t)) =
      ∫ u : ℝ, 𝓕 f u * ∑ s ∈ S, ∑ t ∈ T,
        c s t * realAdditivePhase (u * Real.log s) *
          realAdditivePhase (u * Real.log t) := by
  have ht (s t : ℕ) : c s t * f (Real.log s + Real.log t) =
      ∫ u : ℝ, c s t * realAdditivePhase (u * Real.log s) *
        realAdditivePhase (u * Real.log t) * 𝓕 f u := by
    rw [quadratic_schwartz_inversion, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    rw [mul_add, realAdditivePhase_add]
    ring
  simp_rw [ht]
  calc
    _ = ∑ s ∈ S, ∫ u : ℝ, ∑ t ∈ T,
        c s t * realAdditivePhase (u * Real.log s) *
          realAdditivePhase (u * Real.log t) * 𝓕 f u := by
      apply Finset.sum_congr rfl
      intro s _
      exact (integral_finsetSum T
        (fun t _ => quadratic_log_pair_integrable f (c s t) s t)).symm
    _ = ∫ u : ℝ, ∑ s ∈ S, ∑ t ∈ T,
        c s t * realAdditivePhase (u * Real.log s) *
          realAdditivePhase (u * Real.log t) * 𝓕 f u :=
      (integral_finsetSum S (fun s _ =>
        integrable_finsetSum T (fun t _ => quadratic_log_pair_integrable f (c s t) s t))).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with u
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring

noncomputable def quadraticLogModulate (u : ℝ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  a n * realAdditivePhase (u * Real.log n)

 theorem quadraticLogModulate_norm (u : ℝ) (a : ℕ → ℂ) (n : ℕ) :
    ‖quadraticLogModulate u a n‖ = ‖a n‖ := by
  rw [quadraticLogModulate, norm_mul, norm_realAdditivePhase, mul_one]

 theorem quadraticSieveEnergy_logModulate (N : ℕ) (u : ℝ) (a : ℕ → ℂ) :
    quadraticSieveEnergy N (quadraticLogModulate u a) = quadraticSieveEnergy N a := by
  apply Finset.sum_congr rfl
  intro n _
  rw [quadraticLogModulate_norm]

 theorem quadraticDivisorMoment_logModulate (N : ℕ) (u : ℝ) (a : ℕ → ℂ) :
    quadraticDivisorMoment N (quadraticLogModulate u a) = quadraticDivisorMoment N a := by
  apply Finset.sum_congr rfl
  intro n _
  rw [quadraticLogModulate_norm]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticWeightedBilinear.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory
open scoped Classical BigOperators SchwartzMap FourierTransform ComplexConjugate

noncomputable def quadraticLogWeightedDivisor (f : 𝓢(ℝ, ℂ)) (N₁ N₂ d : ℕ)
    (a b : ℕ → ℂ) (m : ℤ) : ℂ :=
  ∑ s ∈ oddSquarefreeRange N₁, ∑ t ∈ oddSquarefreeRange N₂,
    ((if s.Coprime t ∧ d ∣ s * t then (1 : ℂ) else 0) *
      a s * conj (b t) * (jacobiSym m s : ℂ) * (jacobiSym m t : ℂ)) *
      f (Real.log s + Real.log t)

 theorem quadratic_log_modulated_bilinear (N₁ N₂ d : ℕ) (a b : ℕ → ℂ) (m : ℤ) (u : ℝ) :
    quadraticDivisorBilinear N₁ N₂ d (quadraticLogModulate u a) (quadraticLogModulate (-u) b) m =
    ∑ s ∈ oddSquarefreeRange N₁, ∑ t ∈ oddSquarefreeRange N₂,
      ((if s.Coprime t ∧ d ∣ s * t then (1 : ℂ) else 0) *
        a s * conj (b t) * (jacobiSym m s : ℂ) * (jacobiSym m t : ℂ)) *
        realAdditivePhase (u * Real.log s) * realAdditivePhase (u * Real.log t) := by
  unfold quadraticDivisorBilinear quadraticLogModulate
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  simp only [map_mul, conj_realAdditivePhase, neg_mul, neg_neg]
  ring

 theorem quadratic_log_weighted_separation (f : 𝓢(ℝ, ℂ)) (N₁ N₂ d : ℕ)
    (a b : ℕ → ℂ) (m : ℤ) :
    quadraticLogWeightedDivisor f N₁ N₂ d a b m =
      ∫ u : ℝ, 𝓕 f u * quadraticDivisorBilinear N₁ N₂ d
        (quadraticLogModulate u a) (quadraticLogModulate (-u) b) m := by
  unfold quadraticLogWeightedDivisor
  rw [quadratic_finite_log_separation]
  apply integral_congr_ae
  filter_upwards with u
  rw [quadratic_log_modulated_bilinear]

 theorem quadratic_log_integrand_integrable (f : 𝓢(ℝ, ℂ)) (N₁ N₂ d : ℕ)
    (a b : ℕ → ℂ) (m : ℤ) :
    Integrable (fun u : ℝ => 𝓕 f u * quadraticDivisorBilinear N₁ N₂ d
      (quadraticLogModulate u a) (quadraticLogModulate (-u) b) m) := by
  have hi := integrable_finsetSum (oddSquarefreeRange N₁) (fun s _ =>
    integrable_finsetSum (oddSquarefreeRange N₂) (fun t _ =>
      quadratic_log_pair_integrable f
        ((if s.Coprime t ∧ d ∣ s * t then (1 : ℂ) else 0) *
          a s * conj (b t) * (jacobiSym m s : ℂ) * (jacobiSym m t : ℂ)) s t))
  apply hi.congr
  filter_upwards with u
  rw [quadratic_log_modulated_bilinear, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  ring

 theorem quadratic_log_weighted_norm (f : 𝓢(ℝ, ℂ)) (N₁ N₂ d : ℕ)
    (a b : ℕ → ℂ) (m : ℤ) :
    ‖quadraticLogWeightedDivisor f N₁ N₂ d a b m‖ ≤
      ∫ u : ℝ, ‖𝓕 f u‖ * ‖quadraticDivisorBilinear N₁ N₂ d
        (quadraticLogModulate u a) (quadraticLogModulate (-u) b) m‖ := by
  rw [quadratic_log_weighted_separation]
  simpa only [norm_mul] using norm_integral_le_integral_norm
    (fun u : ℝ => 𝓕 f u * quadraticDivisorBilinear N₁ N₂ d
      (quadraticLogModulate u a) (quadraticLogModulate (-u) b) m)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticUniformBilinear.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

 theorem quadratic_bilinear_uniform_bound (M N₁ N₂ D : ℕ) (a b : ℕ → ℂ)
    (K₁ K₂ : ℕ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hK₁ : ∀ i ≤ Nat.log 2 N₁, 0 ≤ K₁ i)
    (hK₂ : ∀ j ≤ Nat.log 2 N₂, 0 ≤ K₂ j)
    (h₁ : ∀ i ≤ Nat.log 2 N₁, QuadraticSieveBound M (N₁ / 2 ^ i) (K₁ i))
    (h₂ : ∀ j ≤ Nat.log 2 N₂, QuadraticSieveBound M (N₂ / 2 ^ j) (K₂ j))
    (hcost : ∀ i ≤ Nat.log 2 N₁, ∀ j ≤ Nat.log 2 N₂,
      D < 4 * (2 ^ i * 2 ^ j) → 2 ^ i * 2 ^ j ≤ 2 * D →
      Real.sqrt (2 * K₁ i * (2 ^ i : ℕ) * quadraticDivisorMoment N₁ a) *
        Real.sqrt (2 * K₂ j * (2 ^ j : ℕ) * quadraticDivisorMoment N₂ b) ≤ T) :
    (∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
      ‖quadraticDivisorBilinear N₁ N₂ d a b m‖) ≤
      ((Nat.log 2 N₁ + 1 : ℕ) : ℝ) * (Nat.log 2 N₂ + 1) * T := by
  by_cases hp : 0 < ∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
      ‖quadraticDivisorBilinear N₁ N₂ d a b m‖
  · obtain ⟨i, hi, j, hj, hD₁, hD₂, hb⟩ := quadratic_bilinear_comparison M N₁ N₂ D a b hp
    exact (hb (K₁ i) (K₂ j) (hK₁ i hi) (hK₂ j hj) (h₁ i hi) (h₂ j hj)).trans
      (mul_le_mul_of_nonneg_left (hcost i hi j hj hD₁ hD₂) (by positivity))
  · exact (le_of_not_gt hp).trans (by positivity)

 theorem quadratic_log_modulated_uniform_bound (M N₁ N₂ D : ℕ) (a b : ℕ → ℂ)
    (K₁ K₂ : ℕ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hK₁ : ∀ i ≤ Nat.log 2 N₁, 0 ≤ K₁ i)
    (hK₂ : ∀ j ≤ Nat.log 2 N₂, 0 ≤ K₂ j)
    (h₁ : ∀ i ≤ Nat.log 2 N₁, QuadraticSieveBound M (N₁ / 2 ^ i) (K₁ i))
    (h₂ : ∀ j ≤ Nat.log 2 N₂, QuadraticSieveBound M (N₂ / 2 ^ j) (K₂ j))
    (hcost : ∀ i ≤ Nat.log 2 N₁, ∀ j ≤ Nat.log 2 N₂,
      D < 4 * (2 ^ i * 2 ^ j) → 2 ^ i * 2 ^ j ≤ 2 * D →
      Real.sqrt (2 * K₁ i * (2 ^ i : ℕ) * quadraticDivisorMoment N₁ a) *
        Real.sqrt (2 * K₂ j * (2 ^ j : ℕ) * quadraticDivisorMoment N₂ b) ≤ T)
    (u : ℝ) :
    (∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
      ‖quadraticDivisorBilinear N₁ N₂ d
        (quadraticLogModulate u a) (quadraticLogModulate (-u) b) m‖) ≤
      ((Nat.log 2 N₁ + 1 : ℕ) : ℝ) * (Nat.log 2 N₂ + 1) * T := by
  apply quadratic_bilinear_uniform_bound M N₁ N₂ D _ _ K₁ K₂ T hT hK₁ hK₂ h₁ h₂
  intro i hi j hj hD₁ hD₂
  rw [quadraticDivisorMoment_logModulate, quadraticDivisorMoment_logModulate]
  exact hcost i hi j hj hD₁ hD₂

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticWeightedBilinearBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory
open scoped Classical BigOperators SchwartzMap FourierTransform

 theorem quadratic_weighted_bilinear_bound (f : 𝓢(ℝ, ℂ)) (M N₁ N₂ D : ℕ)
    (a b : ℕ → ℂ) (K₁ K₂ : ℕ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hK₁ : ∀ i ≤ Nat.log 2 N₁, 0 ≤ K₁ i)
    (hK₂ : ∀ j ≤ Nat.log 2 N₂, 0 ≤ K₂ j)
    (h₁ : ∀ i ≤ Nat.log 2 N₁, QuadraticSieveBound M (N₁ / 2 ^ i) (K₁ i))
    (h₂ : ∀ j ≤ Nat.log 2 N₂, QuadraticSieveBound M (N₂ / 2 ^ j) (K₂ j))
    (hcost : ∀ i ≤ Nat.log 2 N₁, ∀ j ≤ Nat.log 2 N₂,
      D < 4 * (2 ^ i * 2 ^ j) → 2 ^ i * 2 ^ j ≤ 2 * D →
      Real.sqrt (2 * K₁ i * (2 ^ i : ℕ) * quadraticDivisorMoment N₁ a) *
        Real.sqrt (2 * K₂ j * (2 ^ j : ℕ) * quadraticDivisorMoment N₂ b) ≤ T) :
    (∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
      ‖quadraticLogWeightedDivisor f N₁ N₂ d a b m‖) ≤
      (∫ u : ℝ, ‖𝓕 f u‖) *
        (((Nat.log 2 N₁ + 1 : ℕ) : ℝ) * (Nat.log 2 N₂ + 1) * T) := by
  let G : ℕ → ℕ → ℝ → ℝ := fun d m u => ‖𝓕 f u‖ *
    ‖quadraticDivisorBilinear N₁ N₂ d
      (quadraticLogModulate u a) (quadraticLogModulate (-u) b) m‖
  let C : ℝ := ((Nat.log 2 N₁ + 1 : ℕ) : ℝ) * (Nat.log 2 N₂ + 1) * T
  have hI (d m : ℕ) : Integrable (G d m) := by
    simpa only [G, norm_mul] using (quadratic_log_integrand_integrable f N₁ N₂ d a b m).norm
  have hsum : Integrable (fun u : ℝ =>
      ∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M, G d m u) :=
    integrable_finsetSum _ (fun d _ => integrable_finsetSum _ (fun m _ => hI d m))
  have hbound (u : ℝ) : (∑ d ∈ Finset.Ioc D (2 * D),
      ∑ m ∈ oddSquarefreeRange M, G d m u) ≤ ‖𝓕 f u‖ * C := by
    simp only [G, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (quadratic_log_modulated_uniform_bound M N₁ N₂ D a b K₁ K₂ T hT
        hK₁ hK₂ h₁ h₂ hcost u) (norm_nonneg _)
  calc
    _ ≤ ∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M, ∫ u : ℝ, G d m u := by
      apply Finset.sum_le_sum
      intro d _
      apply Finset.sum_le_sum
      intro m _
      exact quadratic_log_weighted_norm f N₁ N₂ d a b m
    _ = ∑ d ∈ Finset.Ioc D (2 * D), ∫ u : ℝ,
        ∑ m ∈ oddSquarefreeRange M, G d m u := by
      apply Finset.sum_congr rfl
      intro d _
      exact (integral_finsetSum _ (fun m _ => hI d m)).symm
    _ = ∫ u : ℝ, ∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M, G d m u :=
      (integral_finsetSum _ (fun d _ =>
        integrable_finsetSum _ (fun m _ => hI d m))).symm
    _ ≤ ∫ u : ℝ, ‖𝓕 f u‖ * C :=
      integral_mono hsum ((𝓕 f : 𝓢(ℝ, ℂ)).integrable.norm.mul_const C) hbound
    _ = _ := integral_mul_const C _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticLogKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped SchwartzMap

noncomputable def quadraticLogBump : ContDiffBump (0 : ℝ) :=
  ⟨2, 3, by norm_num, by norm_num⟩

noncomputable def quadraticLogWindow (ρ : 𝓢(ℝ, ℂ)) (X : ℝ) : 𝓢(ℝ, ℂ) :=
  (show HasCompactSupport (fun u : ℝ =>
      (quadraticLogBump u : ℂ) * ρ (X * Real.exp (-u))) from
    (quadraticLogBump.hasCompactSupport.comp_left
      (show Complex.ofReal 0 = 0 by simp)).mul_right).toSchwartzMap (by
        apply ContDiff.mul
        · exact Complex.ofRealCLM.contDiff.comp quadraticLogBump.contDiff
        · exact (ρ.smooth ⊤).comp (by fun_prop))

 theorem quadraticLogWindow_apply (ρ : 𝓢(ℝ, ℂ)) (X u : ℝ) :
    quadraticLogWindow ρ X u = (quadraticLogBump u : ℂ) * ρ (X * Real.exp (-u)) := rfl

 theorem quadraticLogWindow_eq (ρ : 𝓢(ℝ, ℂ)) (X u : ℝ) (hu : |u| ≤ 2) :
    quadraticLogWindow ρ X u = ρ (X * Real.exp (-u)) := by
  have hb : quadraticLogBump u = 1 := quadraticLogBump.one_of_mem_closedBall (by
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero, quadraticLogBump] using hu)
  rw [quadraticLogWindow_apply, hb, Complex.ofReal_one, one_mul]

noncomputable def quadraticLogKernel (ρ : 𝓢(ℝ, ℂ)) (X : ℝ) (N : ℕ) : 𝓢(ℝ, ℂ) :=
  (quadraticLogWindow ρ (X / (N : ℝ) ^ 2)).compSubConstCLM ℂ (2 * Real.log N)

 theorem quadratic_log_kernel_identity (ρ : 𝓢(ℝ, ℂ)) (X : ℝ)
    {N s t : ℕ} (hN : 0 < N) (hs : N ≤ s) (hs₂ : s ≤ 2 * N)
    (ht : N ≤ t) (ht₂ : t ≤ 2 * N) :
    quadraticLogKernel ρ X N (Real.log s + Real.log t) = ρ (X / ((s : ℝ) * t)) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hsR : (0 : ℝ) < s := hNR.trans_le (by exact_mod_cast hs)
  have htR : (0 : ℝ) < t := hNR.trans_le (by exact_mod_cast ht)
  have hslo : Real.log N ≤ Real.log s := Real.log_le_log hNR (by exact_mod_cast hs)
  have htlo : Real.log N ≤ Real.log t := Real.log_le_log hNR (by exact_mod_cast ht)
  have hsu : Real.log s ≤ Real.log 2 + Real.log N := by
    have hh := Real.log_le_log hsR (show (s : ℝ) ≤ 2 * N by exact_mod_cast hs₂)
    rwa [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hNR.ne'] at hh
  have htu : Real.log t ≤ Real.log 2 + Real.log N := by
    have hh := Real.log_le_log htR (show (t : ℝ) ≤ 2 * N by exact_mod_cast ht₂)
    rwa [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hNR.ne'] at hh
  have hl2 : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh ⊢
    exact hh
  have hu : |Real.log s + Real.log t - 2 * Real.log N| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith
  rw [quadraticLogKernel, SchwartzMap.compSubConstCLM_apply, quadraticLogWindow_eq ρ _ _ hu]
  congr 1
  have he : Real.log s + Real.log t - 2 * Real.log N =
      Real.log (((s : ℝ) * t) / (N : ℝ) ^ 2) := by
    rw [Real.log_div (mul_ne_zero hsR.ne' htR.ne') (pow_ne_zero _ hNR.ne'),
      Real.log_mul hsR.ne' htR.ne', Real.log_pow]
    norm_num
  rw [he, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticLogTranslation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory
open scoped SchwartzMap FourierTransform

 theorem quadratic_fourier_phase_integral (f : 𝓢(ℝ, ℂ)) (u : ℝ) :
    𝓕 f u = ∫ x : ℝ, realAdditivePhase (-(x * u)) * f x := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with x
  change Complex.exp _ * f x = Complex.exp _ * f x
  congr 2
  push_cast
  ring

 theorem quadratic_fourier_translate (f : 𝓢(ℝ, ℂ)) (a u : ℝ) :
    𝓕 (f.compSubConstCLM ℂ a) u = realAdditivePhase (-(a * u)) * 𝓕 f u := by
  rw [quadratic_fourier_phase_integral, quadratic_fourier_phase_integral]
  have ht := integral_add_right_eq_self (μ := volume)
    (fun x : ℝ => realAdditivePhase (-(x * u)) * f (x - a)) a
  change (∫ x : ℝ, realAdditivePhase (-(x * u)) * f (x - a)) = _
  rw [← ht, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [add_sub_cancel_right]
  have he : -((x + a) * u) = -(a * u) + -(x * u) := by ring
  rw [he, realAdditivePhase_add]
  ring

 theorem quadratic_fourier_translate_norm (f : 𝓢(ℝ, ℂ)) (a u : ℝ) :
    ‖𝓕 (f.compSubConstCLM ℂ a) u‖ = ‖𝓕 f u‖ := by
  rw [quadratic_fourier_translate, norm_mul, norm_realAdditivePhase, one_mul]

 theorem quadraticLogKernel_fourier_cost (ρ : 𝓢(ℝ, ℂ)) (X : ℝ) (N : ℕ) :
    (∫ u : ℝ, ‖𝓕 (quadraticLogKernel ρ X N) u‖) =
      ∫ u : ℝ, ‖𝓕 (quadraticLogWindow ρ (X / (N : ℝ) ^ 2)) u‖ := by
  apply integral_congr_ae
  filter_upwards with u
  exact quadratic_fourier_translate_norm _ _ _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticFourierDerivative.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory LineDeriv
open scoped SchwartzMap FourierTransform

 theorem quadratic_fourier_line_derivative (f : 𝓢(ℝ, ℂ)) (u : ℝ) :
    𝓕 (∂_{(1 : ℝ)} f) u = (2 * Real.pi * Complex.I) * (u : ℂ) * 𝓕 f u := by
  have hh := congrArg (fun g : 𝓢(ℝ, ℂ) => g u)
    (SchwartzMap.fourier_lineDerivOp_eq f (1 : ℝ))
  have hg : (fun x : ℝ => inner ℝ x (1 : ℝ)).HasTemperateGrowth := by
    exact ((innerSL ℝ).flip (1 : ℝ)).hasTemperateGrowth
  change 𝓕 (∂_{(1 : ℝ)} f) u =
    (2 * Real.pi * Complex.I) *
      (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => inner ℝ x (1 : ℝ)) (𝓕 f)) u at hh
  rw [SchwartzMap.smulLeftCLM_apply_apply hg] at hh
  simpa [RCLike.inner_apply, Complex.real_smul, mul_assoc] using hh

 theorem quadratic_fourier_second_derivative (f : 𝓢(ℝ, ℂ)) (u : ℝ) :
    𝓕 (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} f)) u =
      ((2 * Real.pi * Complex.I) * (u : ℂ)) ^ 2 * 𝓕 f u := by
  rw [quadratic_fourier_line_derivative, quadratic_fourier_line_derivative]
  ring

 theorem quadratic_fourier_second_derivative_norm (f : 𝓢(ℝ, ℂ)) (u : ℝ) :
    ‖𝓕 (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} f)) u‖ =
      (2 * Real.pi) ^ 2 * u ^ 2 * ‖𝓕 f u‖ := by
  have hc : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_I, mul_one]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    norm_num
  rw [quadratic_fourier_second_derivative, norm_mul, norm_pow, norm_mul, hc,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticFourierL1.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory LineDeriv
open scoped SchwartzMap FourierTransform

 theorem quadratic_fourier_norm_le_integral (f : 𝓢(ℝ, ℂ)) (u : ℝ) :
    ‖𝓕 f u‖ ≤ ∫ x : ℝ, ‖f x‖ := by
  rw [quadratic_fourier_phase_integral]
  simpa only [norm_mul, norm_realAdditivePhase, one_mul] using
    norm_integral_le_integral_norm (fun x : ℝ => realAdditivePhase (-(x * u)) * f x)

 theorem quadratic_fourier_frequency_bound (f : 𝓢(ℝ, ℂ)) (u : ℝ) :
    u ^ 2 * ‖𝓕 f u‖ ≤
      (∫ x : ℝ, ‖(∂_{(1 : ℝ)} (∂_{(1 : ℝ)} f)) x‖) / (2 * Real.pi) ^ 2 := by
  have hp : 0 < (2 * Real.pi) ^ 2 := by positivity
  apply (le_div_iff₀ hp).mpr
  have hh := quadratic_fourier_norm_le_integral (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} f)) u
  rw [quadratic_fourier_second_derivative_norm] at hh
  convert hh using 1
  ring

 theorem quadratic_fourier_l1_bound (f : 𝓢(ℝ, ℂ)) :
    (∫ u : ℝ, ‖𝓕 f u‖) ≤
      2 * ((∫ x : ℝ, ‖f x‖) +
        (∫ x : ℝ, ‖(∂_{(1 : ℝ)} (∂_{(1 : ℝ)} f)) x‖) / (2 * Real.pi) ^ 2) *
      ∫ u : ℝ, (1 + ‖u‖) ^ (-(2 : ℝ)) := by
  let A := ∫ x : ℝ, ‖f x‖
  let B := (∫ x : ℝ, ‖(∂_{(1 : ℝ)} (∂_{(1 : ℝ)} f)) x‖) / (2 * Real.pi) ^ 2
  have hb (u : ℝ) : ‖𝓕 f u‖ ≤ 2 * (A + B) * (1 + ‖u‖) ^ (-(2 : ℝ)) := by
    have h₀ := quadratic_fourier_norm_le_integral f u
    have h₂ := quadratic_fourier_frequency_bound f u
    have he : (1 + ‖u‖) ^ 2 ≤ 2 * (1 + u ^ 2) := by
      rw [Real.norm_eq_abs]
      nlinarith [sq_nonneg (|u| - 1), sq_abs u]
    have hm := mul_le_mul_of_nonneg_right he (norm_nonneg (𝓕 f u))
    have hw : (1 + ‖u‖) ^ 2 * ‖𝓕 f u‖ ≤ 2 * (A + B) := by
      calc
        _ ≤ 2 * (1 + u ^ 2) * ‖𝓕 f u‖ := hm
        _ = 2 * (‖𝓕 f u‖ + u ^ 2 * ‖𝓕 f u‖) := by ring
        _ ≤ 2 * (A + B) := mul_le_mul_of_nonneg_left (add_le_add h₀ h₂) (by norm_num)
    rw [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖u‖), Real.rpow_two,
      ← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity : 0 < (1 + ‖u‖) ^ 2)).mpr (by nlinarith [hw])
  have hi : Integrable (fun u : ℝ => (1 + ‖u‖) ^ (-(2 : ℝ))) :=
    integrable_one_add_norm (E := ℝ) (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 2)
  calc
    _ ≤ ∫ u : ℝ, 2 * (A + B) * (1 + ‖u‖) ^ (-(2 : ℝ)) :=
      integral_mono (𝓕 f : 𝓢(ℝ, ℂ)).integrable.norm (hi.const_mul _) hb
    _ = _ := integral_const_mul _ _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticLogDerivative.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open LineDeriv
open scoped SchwartzMap

noncomputable def quadraticSmoothLogCutoff : 𝓢(ℝ, ℂ) :=
  (quadraticLogBump.hasCompactSupport.comp_left
    (show Complex.ofReal 0 = 0 by simp)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp quadraticLogBump.contDiff)

 theorem quadraticSmoothLogCutoff_apply (u : ℝ) :
    quadraticSmoothLogCutoff u = (quadraticLogBump u : ℂ) := rfl

noncomputable def quadraticEulerDerivative (ρ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => x)
    (SchwartzMap.derivCLM ℂ ℂ ρ)

 theorem quadraticEulerDerivative_apply (ρ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    quadraticEulerDerivative ρ x = (x : ℂ) * deriv ρ x := by
  rw [quadraticEulerDerivative, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop),
    SchwartzMap.derivCLM_apply, Complex.real_smul]

 theorem quadratic_log_composition_derivative (ρ : 𝓢(ℝ, ℂ)) (X u : ℝ) :
    HasDerivAt (fun v : ℝ => ρ (X * Real.exp (-v)))
      (-quadraticEulerDerivative ρ (X * Real.exp (-u))) u := by
  have he : HasDerivAt (fun v : ℝ => X * Real.exp (-v))
      (-(X * Real.exp (-u))) u := by
    simpa only [Pi.neg_apply, id_eq, neg_mul, mul_neg, mul_one] using
      (((hasDerivAt_id u).neg.exp).const_mul X)
  have hh := (ρ.hasDerivAt (X * Real.exp (-u))).scomp u he
  simpa only [Function.comp_def, quadraticEulerDerivative_apply, Complex.real_smul,
    Complex.ofReal_neg, neg_mul] using hh

 theorem quadratic_line_derivative_one (f : 𝓢(ℝ, ℂ)) :
    ∂_{(1 : ℝ)} f = SchwartzMap.derivCLM ℂ ℂ f := by
  ext x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.derivCLM_apply,
    fderiv_apply_one_eq_deriv]

noncomputable def quadraticLogFirst (ρ : 𝓢(ℝ, ℂ)) (X u : ℝ) : ℂ :=
  (SchwartzMap.derivCLM ℂ ℂ quadraticSmoothLogCutoff) u * ρ (X * Real.exp (-u)) -
    quadraticSmoothLogCutoff u * quadraticEulerDerivative ρ (X * Real.exp (-u))

 theorem quadraticLogWindow_hasDerivAt (ρ : 𝓢(ℝ, ℂ)) (X u : ℝ) :
    HasDerivAt (quadraticLogWindow ρ X) (quadraticLogFirst ρ X u) u := by
  have hh := (quadraticSmoothLogCutoff.hasDerivAt u).mul
    (quadratic_log_composition_derivative ρ X u)
  change HasDerivAt (fun v => quadraticSmoothLogCutoff v * ρ (X * Real.exp (-v)))
    (quadraticLogFirst ρ X u) u
  simpa only [Pi.mul_def, quadraticLogFirst,
    SchwartzMap.derivCLM_apply, quadraticSmoothLogCutoff_apply, mul_neg,
    sub_eq_add_neg] using hh

 theorem quadraticLogWindow_deriv (ρ : 𝓢(ℝ, ℂ)) (X : ℝ) :
    (fun u => deriv (quadraticLogWindow ρ X) u) = quadraticLogFirst ρ X := by
  funext u
  exact (quadraticLogWindow_hasDerivAt ρ X u).deriv

 theorem quadraticLogWindow_second (ρ : 𝓢(ℝ, ℂ)) (X u : ℝ) :
    (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (quadraticLogWindow ρ X))) u =
      (SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ
        quadraticSmoothLogCutoff)) u * ρ (X * Real.exp (-u)) -
      2 * (SchwartzMap.derivCLM ℂ ℂ quadraticSmoothLogCutoff) u *
        quadraticEulerDerivative ρ (X * Real.exp (-u)) +
      quadraticSmoothLogCutoff u *
        quadraticEulerDerivative (quadraticEulerDerivative ρ) (X * Real.exp (-u)) := by
  have h₁ := ((SchwartzMap.derivCLM ℂ ℂ quadraticSmoothLogCutoff).hasDerivAt u).mul
    (quadratic_log_composition_derivative ρ X u)
  have h₂ := (quadraticSmoothLogCutoff.hasDerivAt u).mul
    (quadratic_log_composition_derivative (quadraticEulerDerivative ρ) X u)
  have hh := h₁.sub h₂
  have he : HasDerivAt (quadraticLogFirst ρ X)
      ((SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ
        quadraticSmoothLogCutoff)) u * ρ (X * Real.exp (-u)) -
      2 * (SchwartzMap.derivCLM ℂ ℂ quadraticSmoothLogCutoff) u *
        quadraticEulerDerivative ρ (X * Real.exp (-u)) +
      quadraticSmoothLogCutoff u *
        quadraticEulerDerivative (quadraticEulerDerivative ρ) (X * Real.exp (-u))) u := by
    convert hh using 1
    · rfl
    · simp only [SchwartzMap.derivCLM_apply]
      ring
  rw [quadratic_line_derivative_one, quadratic_line_derivative_one,
    SchwartzMap.derivCLM_apply]
  change deriv (fun v => deriv (quadraticLogWindow ρ X) v) u = _
  rw [quadraticLogWindow_deriv]
  exact he.deriv

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticLogDecay.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory
open scoped SchwartzMap

noncomputable def quadraticLogDecayConstant (ρ : 𝓢(ℝ, ℂ)) (A : ℕ) : ℝ :=
  Real.exp 3 ^ A * SchwartzMap.seminorm ℝ A 0 ρ

 theorem quadraticLogDecayConstant_nonneg (ρ : 𝓢(ℝ, ℂ)) (A : ℕ) :
    0 ≤ quadraticLogDecayConstant ρ A := by
  unfold quadraticLogDecayConstant
  positivity

 theorem quadratic_log_value_decay (ρ : 𝓢(ℝ, ℂ)) (A : ℕ)
    {X u : ℝ} (hX : 0 < X) (hu : u ≤ 3) :
    ‖ρ (X * Real.exp (-u))‖ ≤ quadraticLogDecayConstant ρ A / X ^ A := by
  have hy : 0 < X * Real.exp (-u) := mul_pos hX (Real.exp_pos _)
  have hs := SchwartzMap.norm_pow_mul_le_seminorm ℝ ρ A (X * Real.exp (-u))
  rw [Real.norm_eq_abs, abs_of_pos hy] at hs
  have he : X = (X * Real.exp (-u)) * Real.exp u := by
    rw [mul_assoc, ← Real.exp_add]
    simp
  apply (le_div_iff₀ (pow_pos hX A)).mpr
  calc
    _ = Real.exp u ^ A * ((X * Real.exp (-u)) ^ A * ‖ρ (X * Real.exp (-u))‖) := by
      calc
        _ = ‖ρ (X * Real.exp (-u))‖ * ((X * Real.exp (-u)) * Real.exp u) ^ A :=
          congrArg (fun z : ℝ => ‖ρ (X * Real.exp (-u))‖ * z ^ A) he
        _ = _ := by rw [mul_pow]; ring
    _ ≤ Real.exp 3 ^ A * SchwartzMap.seminorm ℝ A 0 ρ := by
      apply mul_le_mul
      · exact pow_le_pow_left₀ (Real.exp_nonneg _) (Real.exp_le_exp.mpr hu) A
      · exact hs
      · positivity
      · positivity
    _ = _ := rfl

 theorem quadratic_log_product_decay (B ρ : 𝓢(ℝ, ℂ)) (A : ℕ)
    (hB : tsupport B ⊆ Set.Icc (-3 : ℝ) 3) {X : ℝ} (hX : 0 < X) (u : ℝ) :
    ‖B u * ρ (X * Real.exp (-u))‖ ≤
      (quadraticLogDecayConstant ρ A / X ^ A) * ‖B u‖ := by
  by_cases hb : B u = 0
  · simp [hb]
  · have hu : u ∈ tsupport B := subset_tsupport B hb
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (quadratic_log_value_decay ρ A hX (hB hu).2) (norm_nonneg _)

 theorem quadratic_log_product_integral (B ρ : 𝓢(ℝ, ℂ)) (A : ℕ)
    (hB : tsupport B ⊆ Set.Icc (-3 : ℝ) 3) {X : ℝ} (hX : 0 < X) :
    (∫ u : ℝ, ‖B u * ρ (X * Real.exp (-u))‖) ≤
      (quadraticLogDecayConstant ρ A / X ^ A) * ∫ u : ℝ, ‖B u‖ := by
  calc
    _ ≤ ∫ u : ℝ, (quadraticLogDecayConstant ρ A / X ^ A) * ‖B u‖ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
        (B.integrable.norm.const_mul _) (Filter.Eventually.of_forall
          (quadratic_log_product_decay B ρ A hB hX))
    _ = _ := integral_const_mul _ _

 theorem quadraticSmoothLogCutoff_support :
    tsupport quadraticSmoothLogCutoff ⊆ Set.Icc (-3 : ℝ) 3 := by
  intro u hu
  have hs : tsupport quadraticSmoothLogCutoff ⊆ tsupport quadraticLogBump :=
    tsupport_comp_subset (g := Complex.ofReal) (by simp) quadraticLogBump
  have hh := hs hu
  rw [quadraticLogBump.tsupport_eq] at hh
  have ha : |u| ≤ 3 := by
    simpa only [quadraticLogBump, Metric.mem_closedBall, Real.dist_eq, sub_zero] using hh
  exact abs_le.mp ha

 theorem quadraticSmoothLogCutoff_deriv_support :
    tsupport (SchwartzMap.derivCLM ℂ ℂ quadraticSmoothLogCutoff) ⊆
      Set.Icc (-3 : ℝ) 3 :=
  (SchwartzMap.tsupport_derivCLM_subset ℂ quadraticSmoothLogCutoff).trans
    quadraticSmoothLogCutoff_support

 theorem quadraticSmoothLogCutoff_second_support :
    tsupport (SchwartzMap.derivCLM ℂ ℂ
      (SchwartzMap.derivCLM ℂ ℂ quadraticSmoothLogCutoff)) ⊆ Set.Icc (-3 : ℝ) 3 :=
  (SchwartzMap.tsupport_derivCLM_subset ℂ _).trans
    quadraticSmoothLogCutoff_deriv_support

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticLogNormBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory LineDeriv
open scoped SchwartzMap

 theorem quadratic_log_window_norm_bound (ρ : 𝓢(ℝ, ℂ)) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 0 < X →
      (∫ u : ℝ, ‖quadraticLogWindow ρ X u‖) ≤ C / X ^ A := by
  refine ⟨quadraticLogDecayConstant ρ A * (∫ u : ℝ, ‖quadraticSmoothLogCutoff u‖),
    mul_nonneg (quadraticLogDecayConstant_nonneg ρ A) (integral_nonneg (fun _ => norm_nonneg _)), ?_⟩
  intro X hX
  have hh := quadratic_log_product_integral quadraticSmoothLogCutoff ρ A
    quadraticSmoothLogCutoff_support hX
  calc
    _ = ∫ u : ℝ, ‖quadraticSmoothLogCutoff u * ρ (X * Real.exp (-u))‖ := rfl
    _ ≤ _ := hh
    _ = _ := by ring

 theorem quadratic_log_window_second_norm_bound (ρ : 𝓢(ℝ, ℂ)) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 0 < X →
      (∫ u : ℝ, ‖(∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (quadraticLogWindow ρ X))) u‖) ≤
        C / X ^ A := by
  let B := quadraticSmoothLogCutoff
  let B₁ := SchwartzMap.derivCLM ℂ ℂ B
  let B₂ := SchwartzMap.derivCLM ℂ ℂ B₁
  let ρ₁ := quadraticEulerDerivative ρ
  let ρ₂ := quadraticEulerDerivative ρ₁
  let C₀ := quadraticLogDecayConstant ρ A
  let C₁ := quadraticLogDecayConstant ρ₁ A
  let C₂ := quadraticLogDecayConstant ρ₂ A
  let I₀ := ∫ u : ℝ, ‖B u‖
  let I₁ := ∫ u : ℝ, ‖B₁ u‖
  let I₂ := ∫ u : ℝ, ‖B₂ u‖
  have hC₀ : 0 ≤ C₀ := quadraticLogDecayConstant_nonneg _ _
  have hC₁ : 0 ≤ C₁ := quadraticLogDecayConstant_nonneg _ _
  have hC₂ : 0 ≤ C₂ := quadraticLogDecayConstant_nonneg _ _
  have hI₀ : 0 ≤ I₀ := integral_nonneg (fun _ => norm_nonneg _)
  have hI₁ : 0 ≤ I₁ := integral_nonneg (fun _ => norm_nonneg _)
  have hI₂ : 0 ≤ I₂ := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨C₀ * I₂ + 2 * C₁ * I₁ + C₂ * I₀, by positivity, ?_⟩
  intro X hX
  let G₀ := fun u : ℝ => (C₀ / X ^ A) * ‖B₂ u‖
  let G₁ := fun u : ℝ => (C₁ / X ^ A) * ‖B₁ u‖
  let G₂ := fun u : ℝ => (C₂ / X ^ A) * ‖B u‖
  have hG₀ : Integrable G₀ := B₂.integrable.norm.const_mul _
  have hG₁ : Integrable G₁ := B₁.integrable.norm.const_mul _
  have hG₂ : Integrable G₂ := B.integrable.norm.const_mul _
  have hb (u : ℝ) :
      ‖(∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (quadraticLogWindow ρ X))) u‖ ≤
        G₀ u + 2 * G₁ u + G₂ u := by
    have h₀ := quadratic_log_product_decay B₂ ρ A quadraticSmoothLogCutoff_second_support hX u
    have h₁ := quadratic_log_product_decay B₁ ρ₁ A quadraticSmoothLogCutoff_deriv_support hX u
    have h₂ := quadratic_log_product_decay B ρ₂ A quadraticSmoothLogCutoff_support hX u
    rw [quadraticLogWindow_second]
    change ‖B₂ u * ρ (X * Real.exp (-u)) - 2 * B₁ u * ρ₁ (X * Real.exp (-u)) +
      B u * ρ₂ (X * Real.exp (-u))‖ ≤ _
    calc
      _ ≤ ‖B₂ u * ρ (X * Real.exp (-u)) - 2 * B₁ u * ρ₁ (X * Real.exp (-u))‖ +
          ‖B u * ρ₂ (X * Real.exp (-u))‖ := norm_add_le _ _
      _ ≤ (‖B₂ u * ρ (X * Real.exp (-u))‖ +
          ‖2 * B₁ u * ρ₁ (X * Real.exp (-u))‖) +
          ‖B u * ρ₂ (X * Real.exp (-u))‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ = ‖B₂ u * ρ (X * Real.exp (-u))‖ +
          2 * ‖B₁ u * ρ₁ (X * Real.exp (-u))‖ +
          ‖B u * ρ₂ (X * Real.exp (-u))‖ := by
        norm_num [mul_assoc, norm_mul]
      _ ≤ _ := add_le_add (add_le_add h₀ (mul_le_mul_of_nonneg_left h₁ (by norm_num))) h₂
  calc
    _ ≤ ∫ u : ℝ, G₀ u + 2 * G₁ u + G₂ u :=
      integral_mono (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (quadraticLogWindow ρ X))).integrable.norm
        ((hG₀.add (hG₁.const_mul 2)).add hG₂) hb
    _ = (C₀ / X ^ A) * I₂ + 2 * ((C₁ / X ^ A) * I₁) + (C₂ / X ^ A) * I₀ := by
      rw [integral_add (f := fun u => G₀ u + 2 * G₁ u) (g := G₂)
        (hG₀.add (hG₁.const_mul 2)) hG₂,
        integral_add (f := G₀) (g := fun u => 2 * G₁ u) hG₀ (hG₁.const_mul 2)]
      simp only [G₀, G₁, G₂, integral_const_mul, I₀, I₁, I₂]
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticLogFourierBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory
open scoped SchwartzMap FourierTransform

 theorem quadratic_log_window_fourier_decay (ρ : 𝓢(ℝ, ℂ)) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 0 < X →
      (∫ u : ℝ, ‖𝓕 (quadraticLogWindow ρ X) u‖) ≤ C / X ^ A := by
  obtain ⟨C₀, hC₀, h₀⟩ := quadratic_log_window_norm_bound ρ A
  obtain ⟨C₂, hC₂, h₂⟩ := quadratic_log_window_second_norm_bound ρ A
  let J := ∫ u : ℝ, (1 + ‖u‖) ^ (-(2 : ℝ))
  have hJ : 0 ≤ J := integral_nonneg (fun _ => Real.rpow_nonneg (by positivity) _)
  have hp : 0 < (2 * Real.pi) ^ 2 := by positivity
  refine ⟨2 * (C₀ + C₂ / (2 * Real.pi) ^ 2) * J, by positivity, ?_⟩
  intro X hX
  calc
    _ ≤ 2 * ((∫ u : ℝ, ‖quadraticLogWindow ρ X u‖) +
        (∫ u : ℝ, ‖(LineDeriv.lineDerivOp (1 : ℝ)
          (LineDeriv.lineDerivOp (1 : ℝ) (quadraticLogWindow ρ X))) u‖) /
          (2 * Real.pi) ^ 2) * J := quadratic_fourier_l1_bound _
    _ ≤ 2 * (C₀ / X ^ A + (C₂ / X ^ A) / (2 * Real.pi) ^ 2) * J := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add (h₀ X hX)
          (div_le_div_of_nonneg_right (h₂ X hX) hp.le)) (by norm_num)) hJ
    _ = _ := by ring

 theorem quadratic_log_window_fourier_min (ρ : 𝓢(ℝ, ℂ)) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 0 < X →
      (∫ u : ℝ, ‖𝓕 (quadraticLogWindow ρ X) u‖) ≤ C * min 1 (1 / X ^ A) := by
  obtain ⟨C₀, hC₀, h₀⟩ := quadratic_log_window_fourier_decay ρ 0
  obtain ⟨C₁, hC₁, h₁⟩ := quadratic_log_window_fourier_decay ρ A
  refine ⟨max C₀ C₁, le_max_of_le_left hC₀, ?_⟩
  intro X hX
  rw [mul_min_of_nonneg _ _ (le_max_of_le_left hC₀), mul_one,
    mul_one_div]
  apply le_min
  · have hh : (∫ u : ℝ, ‖𝓕 (quadraticLogWindow ρ X) u‖) ≤ C₀ := by
      simpa using h₀ X hX
    exact hh.trans (le_max_left _ _)
  · exact (h₁ X hX).trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))

 theorem quadratic_log_kernel_fourier_bound (ρ : 𝓢(ℝ, ℂ)) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 0 < X → ∀ N : ℕ, 0 < N →
      (∫ u : ℝ, ‖𝓕 (quadraticLogKernel ρ X N) u‖) ≤
        C * min 1 (((N : ℝ) ^ 2 / X) ^ A) := by
  obtain ⟨C, hC, hc⟩ := quadratic_log_window_fourier_min ρ A
  refine ⟨C, hC, ?_⟩
  intro X hX N hN
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  rw [quadraticLogKernel_fourier_cost]
  have hh := hc (X / (N : ℝ) ^ 2) (by positivity)
  have he : 1 / (X / (N : ℝ) ^ 2) ^ A = ((N : ℝ) ^ 2 / X) ^ A := by
    rw [one_div, div_pow, inv_div, div_pow]
  simpa only [he] using hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticLogFourierEnvelope.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory LineDeriv
open scoped SchwartzMap FourierTransform

noncomputable def quadraticFourierEnvelope (u : ℝ) : ℝ := (1 + ‖u‖) ^ (-(2 : ℝ))

 theorem quadraticFourierEnvelope_nonneg (u : ℝ) : 0 ≤ quadraticFourierEnvelope u :=
  Real.rpow_nonneg (by positivity) _

 theorem quadraticFourierEnvelope_integrable : Integrable quadraticFourierEnvelope :=
  integrable_one_add_norm (E := ℝ) (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 2)

 theorem quadratic_fourier_pointwise_bound (f : 𝓢(ℝ, ℂ)) (u : ℝ) :
    ‖𝓕 f u‖ ≤ 2 * ((∫ x : ℝ, ‖f x‖) +
      (∫ x : ℝ, ‖(∂_{(1 : ℝ)} (∂_{(1 : ℝ)} f)) x‖) / (2 * Real.pi) ^ 2) *
        quadraticFourierEnvelope u := by
  let A := ∫ x : ℝ, ‖f x‖
  let B := (∫ x : ℝ, ‖(∂_{(1 : ℝ)} (∂_{(1 : ℝ)} f)) x‖) / (2 * Real.pi) ^ 2
  have h₀ := quadratic_fourier_norm_le_integral f u
  have h₂ := quadratic_fourier_frequency_bound f u
  have he : (1 + ‖u‖) ^ 2 ≤ 2 * (1 + u ^ 2) := by
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|u| - 1), sq_abs u]
  have hm := mul_le_mul_of_nonneg_right he (norm_nonneg (𝓕 f u))
  have hw : (1 + ‖u‖) ^ 2 * ‖𝓕 f u‖ ≤ 2 * (A + B) := by
    calc
      _ ≤ 2 * (1 + u ^ 2) * ‖𝓕 f u‖ := hm
      _ = 2 * (‖𝓕 f u‖ + u ^ 2 * ‖𝓕 f u‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h₀ h₂) (by norm_num)
  rw [quadraticFourierEnvelope, Real.rpow_neg (by positivity : 0 ≤ 1 + ‖u‖),
    Real.rpow_two, ← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity : 0 < (1 + ‖u‖) ^ 2)).mpr (by nlinarith [hw])

set_option maxHeartbeats 1600000 in
theorem quadratic_log_window_envelope_decay (ρ : 𝓢(ℝ, ℂ)) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 0 < X → ∀ u : ℝ,
      ‖𝓕 (quadraticLogWindow ρ X) u‖ ≤ (C / X ^ A) * quadraticFourierEnvelope u := by
  obtain ⟨C₀, hC₀, h₀⟩ := quadratic_log_window_norm_bound ρ A
  obtain ⟨C₂, hC₂, h₂⟩ := quadratic_log_window_second_norm_bound ρ A
  have hp : 0 < (2 * Real.pi) ^ 2 := by positivity
  refine ⟨2 * (C₀ + C₂ / (2 * Real.pi) ^ 2), by positivity, ?_⟩
  intro X hX u
  obtain ⟨W, hW⟩ : ∃ W : 𝓢(ℝ, ℂ), quadraticLogWindow ρ X = W := ⟨_, rfl⟩
  rw [hW]
  obtain ⟨I₀, hI₀⟩ : ∃ I₀ : ℝ, (∫ x : ℝ, ‖W x‖) = I₀ := ⟨_, rfl⟩
  obtain ⟨I₂, hI₂⟩ : ∃ I₂ : ℝ,
      (∫ x : ℝ, ‖(∂_{(1 : ℝ)} (∂_{(1 : ℝ)} W)) x‖) = I₂ := ⟨_, rfl⟩
  have hpt := quadratic_fourier_pointwise_bound W u
  rw [hI₀, hI₂] at hpt
  have hb₀ := h₀ X hX
  rw [hW, hI₀] at hb₀
  have hb₂ := h₂ X hX
  rw [hW, hI₂] at hb₂
  have halg : ∀ (J₀ J₂ D₀ D₂ xpow pisq env : ℝ), J₀ ≤ D₀ / xpow → J₂ ≤ D₂ / xpow →
      0 ≤ pisq → 0 ≤ env →
      2 * (J₀ + J₂ / pisq) * env ≤ 2 * (D₀ + D₂ / pisq) / xpow * env := by
    intro J₀ J₂ D₀ D₂ xpow pisq env hJ₀ hJ₂ hpisq henv
    have hdiv : J₂ / pisq ≤ (D₂ / xpow) / pisq := div_le_div_of_nonneg_right hJ₂ hpisq
    have hadd : J₀ + J₂ / pisq ≤ D₀ / xpow + (D₂ / xpow) / pisq := add_le_add hJ₀ hdiv
    have hmul : 2 * (J₀ + J₂ / pisq) ≤ 2 * (D₀ / xpow + (D₂ / xpow) / pisq) :=
      mul_le_mul_of_nonneg_left hadd (by norm_num : (0 : ℝ) ≤ 2)
    have hscale : 2 * (J₀ + J₂ / pisq) * env ≤ 2 * (D₀ / xpow + (D₂ / xpow) / pisq) * env :=
      mul_le_mul_of_nonneg_right hmul henv
    have heq : 2 * (D₀ / xpow + (D₂ / xpow) / pisq) * env =
        2 * (D₀ + D₂ / pisq) / xpow * env := by ring
    exact hscale.trans (le_of_eq heq)
  exact hpt.trans (halg I₀ I₂ C₀ C₂ (X ^ A) ((2 * Real.pi) ^ 2) (quadraticFourierEnvelope u)
    hb₀ hb₂ hp.le (quadraticFourierEnvelope_nonneg u))

set_option maxHeartbeats 1600000 in
theorem quadratic_log_window_envelope (ρ : 𝓢(ℝ, ℂ)) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 0 < X → ∀ u : ℝ,
      ‖𝓕 (quadraticLogWindow ρ X) u‖ ≤
        C * min 1 (1 / X ^ A) * quadraticFourierEnvelope u := by
  obtain ⟨C₀, hC₀, h₀⟩ := quadratic_log_window_envelope_decay ρ 0
  obtain ⟨C₁, hC₁, h₁⟩ := quadratic_log_window_envelope_decay ρ A
  let C := max C₀ C₁
  have hC : 0 ≤ C := le_max_of_le_left hC₀
  refine ⟨C, hC, ?_⟩
  intro X hX u
  rw [mul_min_of_nonneg _ _ hC, min_mul_of_nonneg _ _ (quadraticFourierEnvelope_nonneg u),
    mul_one, mul_one_div]
  apply le_min
  · have hh : ‖𝓕 (quadraticLogWindow ρ X) u‖ ≤ C₀ * quadraticFourierEnvelope u := by
      simpa using h₀ X hX u
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (quadraticFourierEnvelope_nonneg u))
  · exact (h₁ X hX u).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
      (quadraticFourierEnvelope_nonneg u))

set_option maxHeartbeats 1600000 in
theorem quadratic_log_kernel_envelope (ρ : 𝓢(ℝ, ℂ)) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 0 < N → ∀ X Y : ℝ, 0 < Y → Y ≤ X → ∀ u : ℝ,
      ‖𝓕 (quadraticLogKernel ρ X N) u‖ ≤
        C * min 1 (((N : ℝ) ^ 2 / Y) ^ A) * quadraticFourierEnvelope u := by
  obtain ⟨C, hC, hc⟩ := quadratic_log_window_envelope ρ A
  refine ⟨C, hC, ?_⟩
  intro N hN X Y hY hYX u
  have hX : 0 < X := hY.trans_le hYX
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  rw [quadraticLogKernel, quadratic_fourier_translate_norm]
  have hh := hc (X / (N : ℝ) ^ 2) (by positivity) u
  have he : 1 / (X / (N : ℝ) ^ 2) ^ A = ((N : ℝ) ^ 2 / X) ^ A := by
    rw [one_div, div_pow, inv_div, div_pow]
  rw [he] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (quadraticFourierEnvelope_nonneg u)
  apply mul_le_mul_of_nonneg_left _ hC
  apply min_le_min_left
  gcongr

end Ostmann

end OAI

end
