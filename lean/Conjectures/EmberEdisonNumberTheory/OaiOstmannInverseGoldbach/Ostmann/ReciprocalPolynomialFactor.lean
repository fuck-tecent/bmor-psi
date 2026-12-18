import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkIntegrands
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.StableBiasOrientation
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RepeatRemovalAsymptotics
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.NormalizedFourierProfile

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/PolynomialIntegerCharacterSum.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate Classical

noncomputable def supportedPolynomialWeight {n t : ℕ} (F : Fin n → ClippedPolynomialFactor)
    (H : Fin t → Polynomial ℝ) (keep : (Fin t → Bool) → Bool) (x : ℝ) : ℂ :=
  (if keep (polynomialSupportCode H x) = true then 1 else 0) *
    (Complex.ofReal (x⁻¹) * smoothPolynomialWeight F x)


theorem supported_polynomial_integer_character_sum {q r : ℕ} [NeZero q] [NeZero r]
    (hqr : q.Coprime r) (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r)
    (hχ : χ ≠ 1) (a Q K : ℕ) (ha : 0 < a) (hQ : Q.Coprime (q * r))
    {n t : ℕ} (F : Fin n → ClippedPolynomialFactor) (H : Fin t → Polynomial ℝ)
    (keep : (Fin t → Bool) → Bool) :
    ‖∑ j : Fin (K * Q), supportedPolynomialWeight F H keep ((a + j.val : ℕ) : ℝ) *
      (χ ((a + j.val : ℕ) : ZMod q) * conj (ψ ((a + j.val : ℕ) : ZMod r)))‖ ≤
      (Q : ℝ) * ((3 ^ ((∑ i, (F i).polynomial.derivative.natDegree) +
        ∑ i, (H i).natDegree) : ℕ) *
        (2 * (a : ℝ)⁻¹ * smoothPolynomialBudget F) * (q * r)) := by
  let g : ℕ → ℂ := fun v => supportedPolynomialWeight F H keep (v : ℝ) *
    (χ (v : ZMod q) * conj (ψ (v : ZMod r)))
  change ‖∑ j : Fin (K * Q), g (a + j.val)‖ ≤ _
  rw [integerProgressionPartition_sum Q K (fun j => g (a + j.val))]
  simp_rw [integerProgressionPartition_value Q K a]
  apply (norm_sum_le _ _).trans
  have hV := smoothPolynomialBudget_nonneg F
  calc
    _ ≤ ∑ _s : Fin Q, ((3 ^ ((∑ i, (F i).polynomial.derivative.natDegree) +
        ∑ i, (H i).natDegree) : ℕ) *
        (2 * (a : ℝ)⁻¹ * smoothPolynomialBudget F) * (q * r)) := by
      apply Finset.sum_le_sum
      intro s _
      have hb := supported_polynomial_character_progression hqr χ ψ hχ (a + s.val) Q K
        (by omega) hQ F H keep
      have he : (∑ j : Fin K, g (a + s.val + Q * j.val)) =
          ∑ j ∈ Finset.range K, g (a + s.val + Q * j) :=
        Fin.sum_univ_eq_sum_range (fun j => g (a + s.val + Q * j)) K
      rw [he]
      change ‖∑ j ∈ Finset.range K,
        (if keep (polynomialSupportCode H ((a + s.val + Q * j : ℕ) : ℝ)) = true then (1 : ℂ) else 0) *
          (Complex.ofReal (((a + s.val + Q * j : ℕ) : ℝ)⁻¹) *
            smoothPolynomialWeight F ((a + s.val + Q * j : ℕ) : ℝ)) *
          (χ ((a + s.val + Q * j : ℕ) : ZMod q) *
            conj (ψ ((a + s.val + Q * j : ℕ) : ZMod r)))‖ ≤ _
      apply hb.trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hV
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply inv_anti₀ (by exact_mod_cast ha)
      exact_mod_cast Nat.le_add_right a s.val
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/PolynomialWeightPair.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate Classical

noncomputable def ClippedPolynomialFactor.conjugate (f : ClippedPolynomialFactor) :
    ClippedPolynomialFactor where
  polynomial := f.polynomial
  profile := fun x => conj (f.profile x)
  lo := f.lo
  hi := f.hi
  bound := f.bound
  lip := f.lip
  lo_le_hi := f.lo_le_hi
  bound_nonneg := f.bound_nonneg
  lip_nonneg := f.lip_nonneg
  norm_le := fun x hx => by simpa only [Complex.norm_conj] using f.norm_le x hx
  lipschitz := fun x hx y hy => by
    rw [← map_sub, Complex.norm_conj]
    exact f.lipschitz x hx y hy

@[simp] theorem ClippedPolynomialFactor.conjugate_value (f : ClippedPolynomialFactor) (x : ℝ) :
    f.conjugate.value x = conj (f.value x) := rfl

noncomputable def pairedPolynomialFactors {n m : ℕ}
    (F : Fin n → ClippedPolynomialFactor) (G : Fin m → ClippedPolynomialFactor) :
    Fin (n + m) → ClippedPolynomialFactor := Fin.append F (fun i => (G i).conjugate)

theorem pairedPolynomialFactors_weight {n m : ℕ}
    (F : Fin n → ClippedPolynomialFactor) (G : Fin m → ClippedPolynomialFactor) (x : ℝ) :
    smoothPolynomialWeight (pairedPolynomialFactors F G) x =
      smoothPolynomialWeight F x * conj (smoothPolynomialWeight G x) := by
  simp only [smoothPolynomialWeight, pairedPolynomialFactors, Fin.prod_univ_add,
    Fin.append_left, Fin.append_right, ClippedPolynomialFactor.conjugate_value, map_prod]

theorem pairedPolynomialFactors_budget {n m : ℕ}
    (F : Fin n → ClippedPolynomialFactor) (G : Fin m → ClippedPolynomialFactor) :
    smoothPolynomialBudget (pairedPolynomialFactors F G) =
      smoothPolynomialBudget F * smoothPolynomialBudget G := by
  simp only [smoothPolynomialBudget, pairedPolynomialFactors, Fin.prod_univ_add,
    Fin.append_left, Fin.append_right, ClippedPolynomialFactor.conjugate]

noncomputable def polynomialAmplitude {n t : ℕ} (F : Fin n → ClippedPolynomialFactor)
    (H : Fin t → Polynomial ℝ) (keep : (Fin t → Bool) → Bool) (x : ℝ) : ℂ :=
  (if keep (polynomialSupportCode H x) = true then 1 else 0) * smoothPolynomialWeight F x

def pairedPolynomialKeep {t u : ℕ} (keep : (Fin t → Bool) → Bool)
    (keep' : (Fin u → Bool) → Bool) (c : Fin (t + u) → Bool) : Bool :=
  keep (fun i => c (Fin.castAdd u i)) && keep' (fun i => c (Fin.natAdd t i))

theorem pairedPolynomialAmplitude {n m t u : ℕ}
    (F : Fin n → ClippedPolynomialFactor) (G : Fin m → ClippedPolynomialFactor)
    (H : Fin t → Polynomial ℝ) (J : Fin u → Polynomial ℝ)
    (keep : (Fin t → Bool) → Bool) (keep' : (Fin u → Bool) → Bool) (x : ℝ) :
    polynomialAmplitude (pairedPolynomialFactors F G) (Fin.append H J)
      (pairedPolynomialKeep keep keep') x =
      polynomialAmplitude F H keep x * conj (polynomialAmplitude G J keep' x) := by
  have hleft : (fun i : Fin t => polynomialSupportCode (Fin.append H J) x (Fin.castAdd u i)) =
      polynomialSupportCode H x := by
    funext i
    simp only [polynomialSupportCode, Fin.append_left]
  have hright : (fun i : Fin u => polynomialSupportCode (Fin.append H J) x (Fin.natAdd t i)) =
      polynomialSupportCode J x := by
    funext i
    simp only [polynomialSupportCode, Fin.append_right]
  simp only [polynomialAmplitude, pairedPolynomialKeep, hleft, hright, Bool.and_eq_true,
    pairedPolynomialFactors_weight, map_mul]
  split_ifs <;> simp_all

theorem polynomialAmplitude_norm {n t : ℕ} (F : Fin n → ClippedPolynomialFactor)
    (H : Fin t → Polynomial ℝ) (keep : (Fin t → Bool) → Bool) (x : ℝ) :
    ‖polynomialAmplitude F H keep x‖ ≤ smoothPolynomialBudget F := by
  unfold polynomialAmplitude
  split_ifs
  · simpa only [one_mul] using smoothPolynomialWeight_norm F x
  · simpa only [zero_mul, norm_zero] using smoothPolynomialBudget_nonneg F

noncomputable def polynomialWeightComplexity {n t : ℕ} (F : Fin n → ClippedPolynomialFactor)
    (H : Fin t → Polynomial ℝ) : ℕ :=
  (∑ i, (F i).polynomial.derivative.natDegree) + ∑ i, (H i).natDegree

theorem polynomialWeightComplexity_pair {n m t u : ℕ}
    (F : Fin n → ClippedPolynomialFactor) (G : Fin m → ClippedPolynomialFactor)
    (H : Fin t → Polynomial ℝ) (J : Fin u → Polynomial ℝ) :
    polynomialWeightComplexity (pairedPolynomialFactors F G) (Fin.append H J) =
      polynomialWeightComplexity F H + polynomialWeightComplexity G J := by
  simp only [polynomialWeightComplexity, pairedPolynomialFactors, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right, ClippedPolynomialFactor.conjugate]
  omega

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/PolynomialRangeGuards.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def polynomialRangeBounds {n : ℕ} (F : Fin n → ClippedPolynomialFactor) :
    Fin (n + n) → Polynomial ℝ :=
  Fin.append (fun i => (F i).polynomial - Polynomial.C (F i).lo)
    (fun i => Polynomial.C (F i).hi - (F i).polynomial)

noncomputable def polynomialRangeKeep (n : ℕ) (code : Fin (n + n) → Bool) : Bool :=
  decide (∀ i : Fin n, code (Fin.castAdd n i) = true ∧ code (Fin.natAdd n i) = true)

theorem polynomialRangeKeep_iff {n : ℕ} (F : Fin n → ClippedPolynomialFactor) (x : ℝ) :
    polynomialRangeKeep n (polynomialSupportCode (polynomialRangeBounds F) x) = true ↔
      ∀ i, (F i).polynomial.eval x ∈ Set.Icc (F i).lo (F i).hi := by
  simp only [polynomialRangeKeep, decide_eq_true_eq, polynomialSupportCode,
    polynomialRangeBounds, Fin.append_left, Fin.append_right,
    Polynomial.eval_sub, Polynomial.eval_C, sub_nonneg, Set.mem_Icc]


theorem polynomialAmplitude_range {n : ℕ} (F : Fin n → ClippedPolynomialFactor) (x : ℝ) :
    polynomialAmplitude F (polynomialRangeBounds F) (polynomialRangeKeep n) x =
      (if ∀ i, (F i).polynomial.eval x ∈ Set.Icc (F i).lo (F i).hi then (1 : ℂ) else 0) *
        ∏ i, (F i).profile ((F i).polynomial.eval x) := by
  unfold polynomialAmplitude
  by_cases h : ∀ i, (F i).polynomial.eval x ∈ Set.Icc (F i).lo (F i).hi
  · rw [ite_eq_left ((polynomialRangeKeep_iff F x).mpr h), ite_eq_left h]
    simp only [one_mul, smoothPolynomialWeight]
    exact Finset.prod_congr rfl (fun i _ => (F i).value_of_mem x (h i))
  · rw [ite_eq_right (fun hh => h ((polynomialRangeKeep_iff F x).mp hh)), ite_eq_right h]
    simp only [zero_mul]

theorem polynomialRangeBounds_degree_sum {n : ℕ} (F : Fin n → ClippedPolynomialFactor) :
    (∑ i, (polynomialRangeBounds F i).natDegree) ≤
      2 * ∑ i, (F i).polynomial.natDegree := by
  simp only [polynomialRangeBounds, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  have hl : (∑ i, ((F i).polynomial - Polynomial.C (F i).lo).natDegree) ≤
      ∑ i, (F i).polynomial.natDegree := by
    apply Finset.sum_le_sum
    intro i _
    simpa only [Polynomial.natDegree_C, max_eq_left (Nat.zero_le _)] using
      Polynomial.natDegree_sub_le (F i).polynomial (Polynomial.C (F i).lo)
  have hu : (∑ i, (Polynomial.C (F i).hi - (F i).polynomial).natDegree) ≤
      ∑ i, (F i).polynomial.natDegree := by
    apply Finset.sum_le_sum
    intro i _
    simpa only [Polynomial.natDegree_C, max_eq_right (Nat.zero_le _)] using
      Polynomial.natDegree_sub_le (Polynomial.C (F i).hi) (F i).polynomial
  omega

theorem polynomialRange_complexity {n : ℕ} (F : Fin n → ClippedPolynomialFactor) :
    polynomialWeightComplexity F (polynomialRangeBounds F) ≤
      3 * ∑ i, (F i).polynomial.natDegree := by
  have hd : (∑ i, (F i).polynomial.derivative.natDegree) ≤
      ∑ i, (F i).polynomial.natDegree := by
    apply Finset.sum_le_sum
    intro i _
    exact (Polynomial.natDegree_derivative_le _).trans (Nat.sub_le _ _)
  have hr := polynomialRangeBounds_degree_sum F
  unfold polynomialWeightComplexity
  omega

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/RescaledWeightVariation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def rescaledPhaseWeight (Φ : ℝ → ℂ) (ξ Y : ℝ) (j : ℕ) : ℂ :=
  Φ (((j : ℝ) + ξ) / Y)

theorem rescaledPhaseWeight_variation (Φ : ℝ → ℂ) (ξ Y B D : ℝ) (N : ℕ)
    (hY : 0 < Y) (hD : 0 ≤ D)
    (hbound : ∀ x, ‖Φ x‖ ≤ B)
    (hlip : ∀ x y, ‖Φ x - Φ y‖ ≤ D * |x - y|) :
    discreteVariation (rescaledPhaseWeight Φ ξ Y) N ≤ B + D * N / Y := by
  have hstep : ∀ j : ℕ, ‖rescaledPhaseWeight Φ ξ Y (j + 1) -
      rescaledPhaseWeight Φ ξ Y j‖ ≤ D / Y := by
    intro j
    have h := hlip ((((j + 1 : ℕ) : ℝ) + ξ) / Y) (((j : ℝ) + ξ) / Y)
    have heq : ((((j + 1 : ℕ) : ℝ) + ξ) / Y - ((j : ℝ) + ξ) / Y) = 1 / Y := by
      push_cast
      ring
    rw [heq, abs_of_pos (one_div_pos.mpr hY)] at h
    simpa only [rescaledPhaseWeight, mul_one_div] using h
  have hsum : (∑ j ∈ Finset.range (N - 1), ‖rescaledPhaseWeight Φ ξ Y (j + 1) -
      rescaledPhaseWeight Φ ξ Y j‖) ≤ (N - 1 : ℕ) * (D / Y) := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.range (N - 1)) (fun j _ => hstep j)
  have hcard : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
  have hsum' := hsum.trans (mul_le_mul_of_nonneg_right hcard (div_nonneg hD hY.le))
  have hend := hbound (((N - 1 : ℕ) + ξ) / Y)
  unfold discreteVariation
  change ‖Φ (((N - 1 : ℕ) + ξ) / Y)‖ + _ ≤ _
  calc
    _ ≤ B + (N : ℝ) * (D / Y) := add_le_add hend hsum'
    _ = _ := by ring

theorem rescaledPhaseWeight_variation_uniform (Φ : ℝ → ℂ) (ξ Y B D C : ℝ) (N : ℕ)
    (hY : 0 < Y) (hD : 0 ≤ D) (hN : (N : ℝ) ≤ C * Y)
    (hbound : ∀ x, ‖Φ x‖ ≤ B)
    (hlip : ∀ x y, ‖Φ x - Φ y‖ ≤ D * |x - y|) :
    discreteVariation (rescaledPhaseWeight Φ ξ Y) N ≤ B + D * C := by
  apply (rescaledPhaseWeight_variation Φ ξ Y B D N hY hD hbound hlip).trans
  have hn' := (div_le_iff₀ hY).mpr hN
  have hh := mul_le_mul_of_nonneg_left hn' hD
  rw [mul_div_assoc]
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SchwartzWeightVariation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped SchwartzMap

theorem schwartz_norm_sub_le (Φ : 𝓢(ℝ, ℂ)) (x y : ℝ) :
    ‖Φ x - Φ y‖ ≤ SchwartzMap.seminorm ℝ 0 1 Φ * |x - y| := by
  have hd (z : ℝ) : ‖fderiv ℝ Φ z‖ ≤ SchwartzMap.seminorm ℝ 0 1 Φ := by
    simpa only [norm_iteratedFDeriv_one] using Φ.norm_iteratedFDeriv_le_seminorm ℝ 1 z
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (s := Set.univ) (fun _ _ => Φ.differentiableAt)
    (fun z _ => hd z) convex_univ (Set.mem_univ y) (Set.mem_univ x)


noncomputable def quadraticSchwartzWeight (Φ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLM ℂ (g := fun x : ℝ => x ^ 2) (by fun_prop)
    ⟨1, 1, fun x => by
      simp only [pow_one, one_mul, norm_pow]
      nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]⟩ Φ

theorem quadraticSchwartzWeight_apply (Φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    quadraticSchwartzWeight Φ x = Φ (x ^ 2) := rfl

theorem schwartz_rescaled_variation (Φ : 𝓢(ℝ, ℂ)) (ξ Y C : ℝ) (N : ℕ)
    (hY : 0 < Y) (hN : (N : ℝ) ≤ C * Y) :
    discreteVariation (rescaledPhaseWeight Φ ξ Y) N ≤
      SchwartzMap.seminorm ℝ 0 0 Φ + SchwartzMap.seminorm ℝ 0 1 Φ * C := by
  have hD : 0 ≤ SchwartzMap.seminorm ℝ 0 1 Φ :=
    (norm_nonneg _).trans (Φ.norm_iteratedFDeriv_le_seminorm ℝ 1 0)
  exact rescaledPhaseWeight_variation_uniform Φ ξ Y _ _ C N hY hD hN
    (Φ.norm_le_seminorm ℝ) (schwartz_norm_sub_le Φ)

theorem quadratic_schwartz_rescaled_variation (Φ : 𝓢(ℝ, ℂ)) (ξ Y C : ℝ) (N : ℕ)
    (hY : 0 < Y) (hN : (N : ℝ) ≤ C * Y) :
    discreteVariation (fun j : ℕ => Φ ((((j : ℝ) + ξ) / Y) ^ 2)) N ≤
      SchwartzMap.seminorm ℝ 0 0 (quadraticSchwartzWeight Φ) +
        SchwartzMap.seminorm ℝ 0 1 (quadraticSchwartzWeight Φ) * C :=
  schwartz_rescaled_variation (quadraticSchwartzWeight Φ) ξ Y C N hY hN

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CorrelationWeightVariation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap ComplexConjugate

theorem discreteVariation_conj (w : ℕ → ℂ) (N : ℕ) :
    discreteVariation (fun n => conj (w n)) N = discreteVariation w N := by
  simp only [discreteVariation, ← map_sub, Complex.norm_conj]

theorem discreteVariation_mul_le (w z : ℕ → ℂ) (N : ℕ) (B C : ℝ)
    (hC : 0 ≤ C) (hw : ∀ n, ‖w n‖ ≤ B) (hz : ∀ n, ‖z n‖ ≤ C) :
    discreteVariation (fun n => w n * z n) N ≤
      B * discreteVariation z N + C * discreteVariation w N := by
  have hstep (j : ℕ) : ‖w (j + 1) * z (j + 1) - w j * z j‖ ≤
      B * ‖z (j + 1) - z j‖ + C * ‖w (j + 1) - w j‖ := by
    calc
      _ = ‖w (j + 1) * (z (j + 1) - z j) + (w (j + 1) - w j) * z j‖ := by
        congr 1
        ring
      _ ≤ ‖w (j + 1) * (z (j + 1) - z j)‖ + ‖(w (j + 1) - w j) * z j‖ := norm_add_le _ _
      _ ≤ B * ‖z (j + 1) - z j‖ + C * ‖w (j + 1) - w j‖ := by
        simp only [norm_mul]
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right (hw _) (norm_nonneg _)
        · rw [mul_comm C]
          exact mul_le_mul_of_nonneg_left (hz _) (norm_nonneg _)
  have hend : ‖w (N - 1) * z (N - 1)‖ ≤
      B * ‖z (N - 1)‖ + C * ‖w (N - 1)‖ := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hw _) (norm_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity))
  unfold discreteVariation
  calc
    _ ≤ (B * ‖z (N - 1)‖ + C * ‖w (N - 1)‖) +
        ∑ j ∈ Finset.range (N - 1), (B * ‖z (j + 1) - z j‖ + C * ‖w (j + 1) - w j‖) :=
      (add_le_add) hend (Finset.sum_le_sum (fun j _ => hstep j))
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring


theorem schwartz_correlation_variation (Φ Ψ : 𝓢(ℝ, ℂ))
    (ξ η Y Z C D : ℝ) (N : ℕ) (hY : 0 < Y) (hZ : 0 < Z)
    (hNY : (N : ℝ) ≤ C * Y) (hNZ : (N : ℝ) ≤ D * Z) :
    discreteVariation (fun n => Φ (((n : ℝ) + ξ) / Y) *
      conj (Ψ (((n : ℝ) + η) / Z))) N ≤
      SchwartzMap.seminorm ℝ 0 0 Φ *
        (SchwartzMap.seminorm ℝ 0 0 Ψ + SchwartzMap.seminorm ℝ 0 1 Ψ * D) +
      SchwartzMap.seminorm ℝ 0 0 Ψ *
        (SchwartzMap.seminorm ℝ 0 0 Φ + SchwartzMap.seminorm ℝ 0 1 Φ * C) := by
  have hB : 0 ≤ SchwartzMap.seminorm ℝ 0 0 Φ :=
    (norm_nonneg _).trans (Φ.norm_le_seminorm ℝ 0)
  have hB' : 0 ≤ SchwartzMap.seminorm ℝ 0 0 Ψ :=
    (norm_nonneg _).trans (Ψ.norm_le_seminorm ℝ 0)
  apply (discreteVariation_mul_le _ _ N _ _ hB'
    (fun n => Φ.norm_le_seminorm ℝ _) (fun n => by
      rw [Complex.norm_conj]
      exact Ψ.norm_le_seminorm ℝ _)).trans
  rw [discreteVariation_conj]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (schwartz_rescaled_variation Ψ η Z D N hZ hNZ) hB)
    (mul_le_mul_of_nonneg_left (schwartz_rescaled_variation Φ ξ Y C N hY hNY) hB')

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/PeriodicPolynomialCharacterSum.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate Classical


theorem periodic_polynomial_integer_character_sum {q r : ℕ} [NeZero q] [NeZero r]
    (hqr : q.Coprime r) (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r)
    (hχ : χ ≠ 1) (a Q K : ℕ) (ha : 0 < a) (hQ : Q.Coprime (q * r))
    {n t : ℕ} (F : Fin n → ClippedPolynomialFactor) (H : Fin t → Polynomial ℝ)
    (keep : (Fin t → Bool) → Bool) (gate : ZMod Q → ℂ) (hgate : ∀ z, ‖gate z‖ ≤ 1) :
    ‖∑ j : Fin (K * Q), gate ((a + j.val : ℕ) : ZMod Q) *
      supportedPolynomialWeight F H keep ((a + j.val : ℕ) : ℝ) *
      (χ ((a + j.val : ℕ) : ZMod q) * conj (ψ ((a + j.val : ℕ) : ZMod r)))‖ ≤
      (Q : ℝ) * ((3 ^ ((∑ i, (F i).polynomial.derivative.natDegree) +
        ∑ i, (H i).natDegree) : ℕ) *
        (2 * (a : ℝ)⁻¹ * smoothPolynomialBudget F) * (q * r)) := by
  let g : ℕ → ℂ := fun v => supportedPolynomialWeight F H keep (v : ℝ) *
    (χ (v : ZMod q) * conj (ψ (v : ZMod r)))
  simp only [mul_assoc]
  change ‖∑ j : Fin (K * Q), gate ((a + j.val : ℕ) : ZMod Q) * g (a + j.val)‖ ≤ _
  rw [integerProgressionPartition_sum Q K (fun j => gate ((a + j.val : ℕ) : ZMod Q) * g (a + j.val))]
  simp_rw [integerProgressionPartition_value Q K a]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _s : Fin Q, ((3 ^ ((∑ i, (F i).polynomial.derivative.natDegree) +
        ∑ i, (H i).natDegree) : ℕ) *
        (2 * (a : ℝ)⁻¹ * smoothPolynomialBudget F) * (q * r)) := by
      apply Finset.sum_le_sum
      intro s _
      have hmod (j : Fin K) : ((a + s.val + Q * j.val : ℕ) : ZMod Q) = (a + s.val : ℕ) := by
        simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
      simp_rw [hmod]
      rw [← Finset.mul_sum, norm_mul]
      apply (mul_le_mul_of_nonneg_right (hgate _) (norm_nonneg _)).trans
      rw [one_mul]
      have hb := supported_polynomial_character_progression hqr χ ψ hχ (a + s.val) Q K
        (by omega) hQ F H keep
      rw [Fin.sum_univ_eq_sum_range (fun j => g (a + s.val + Q * j)) K]
      apply hb.trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (smoothPolynomialBudget_nonneg F)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply inv_anti₀ (by exact_mod_cast ha)
      exact_mod_cast Nat.le_add_right a s.val
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/PeriodicPolynomialOneSidedBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate Classical

theorem periodic_polynomial_one_sided_bound (Q : Finset ℕ) (hprime : ∀ q ∈ Q, q.Prime)
    (χ : ∀ q : Q, DirichletCharacter ℂ (q : ℕ)) (hnonprincipal : ∀ q, χ q ≠ 1)
    (a M K : ℕ) (ha : 0 < a) (hM : ∀ q : Q, M.Coprime (q : ℕ))
    (gate : Q → ZMod M → ℂ) (hgate : ∀ q z, ‖gate q z‖ ≤ 1)
    {n t : ℕ} (F : Q → Fin n → ClippedPolynomialFactor)
    (H : Q → Fin t → Polynomial ℝ) (keep : Q → (Fin t → Bool) → Bool)
    (B : ℝ) (R Bq : ℕ) (hB : 0 ≤ B)
    (hbudget : ∀ q, smoothPolynomialBudget (F q) ≤ B)
    (hcomplexity : ∀ q, polynomialWeightComplexity (F q) (H q) ≤ R)
    (hBq : ∀ q : Q, (q : ℕ) ≤ Bq)
    (μ : Fin (K * M) → ℝ) (ν : Q → ℝ) (U : Fin (K * M) → ℂ) (V : Q → ℂ)
    (C α : ℝ) (hC : 0 ≤ C) (hα : 0 ≤ α)
    (hμ : ∀ j, 0 ≤ μ j) (hmassμ : ∑ j, μ j ≤ 1)
    (hdom : ∀ j, μ j ≤ C * ((a + j.val : ℕ) : ℝ)⁻¹)
    (hν : ∀ q, 0 ≤ ν q) (hmassν : ∑ q, ν q ≤ 1) (hatom : ∀ q, ν q ≤ α)
    (hU : ∀ j, ‖U j‖ ≤ 1) (hV : ∀ q, ‖V q‖ ≤ 1) :
    ‖∑ j, (μ j : ℂ) * (U j * ∑ q : Q, (ν q : ℂ) * V q *
      (χ q ((a + j.val : ℕ) : ZMod (q : ℕ)) *
        (gate q ((a + j.val : ℕ) : ZMod M) *
        polynomialAmplitude (F q) (H q) (keep q) ((a + j.val : ℕ) : ℝ))))‖ ^ 2 ≤
      C * (α * (((K * M : ℕ) : ℝ) / a * B ^ 2) +
        (M : ℝ) * ((3 ^ (2 * R) : ℕ) * (2 * (a : ℝ)⁻¹ * B ^ 2)) * (Bq : ℝ) ^ 2) := by
  let η : Fin (K * M) → ℝ := fun j => ((a + j.val : ℕ) : ℝ)⁻¹
  let G : Q → Fin (K * M) → ℂ := fun q j =>
    χ q ((a + j.val : ℕ) : ZMod (q : ℕ)) *
      (gate q ((a + j.val : ℕ) : ZMod M) *
        polynomialAmplitude (F q) (H q) (keep q) ((a + j.val : ℕ) : ℝ))
  have hη (j : Fin (K * M)) : 0 ≤ η j := by dsimp [η]; positivity
  have hηatom (j : Fin (K * M)) : η j ≤ (a : ℝ)⁻¹ := by
    apply inv_anti₀ (by exact_mod_cast ha)
    exact_mod_cast Nat.le_add_right a j.val
  have hηmass : ∑ j, η j ≤ ((K * M : ℕ) : ℝ) / a := by
    calc
      _ ≤ ∑ _j : Fin (K * M), (a : ℝ)⁻¹ := Finset.sum_le_sum (fun j _ => hηatom j)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]
  have hG (q : Q) (j : Fin (K * M)) : ‖G q j‖ ≤ B := by
    change ‖χ q _ * (gate q _ * polynomialAmplitude (F q) (H q) (keep q) _)‖ ≤ B
    rw [norm_mul, norm_mul]
    have hb := mul_le_mul (hgate q ((a + j.val : ℕ) : ZMod M))
      ((polynomialAmplitude_norm (F q) (H q) (keep q) ((a + j.val : ℕ) : ℝ)).trans (hbudget q))
      (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    exact (mul_le_mul ((χ q).norm_le_one _) hb
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)).trans
      (by simp only [one_mul, le_refl])
  apply one_sided_cauchy_of_offdiagonal μ η ν U V G C α (((K * M : ℕ) : ℝ) / a) B
    ((M : ℝ) * ((3 ^ (2 * R) : ℕ) * (2 * (a : ℝ)⁻¹ * B ^ 2)) * (Bq : ℝ) ^ 2)
    hC hα (by positivity) (by positivity) hμ hmassμ hdom hη hηmass hν hmassν hatom hU hV hG
  intro q r hqr
  have : NeZero (q : ℕ) := ⟨(hprime q q.property).ne_zero⟩
  have : NeZero (r : ℕ) := ⟨(hprime r r.property).ne_zero⟩
  have hcop : (q : ℕ).Coprime (r : ℕ) :=
    (Nat.coprime_primes (hprime q q.property) (hprime r r.property)).mpr
      (fun he => hqr (Subtype.ext he))
  let FP := pairedPolynomialFactors (F q) (F r)
  let HP := Fin.append (H q) (H r)
  let kP := pairedPolynomialKeep (keep q) (keep r)
  have he (j : Fin (K * M)) : (η j : ℂ) * (G q j * conj (G r j)) =
      (gate q ((a + j.val : ℕ) : ZMod M) * conj (gate r ((a + j.val : ℕ) : ZMod M))) *
        supportedPolynomialWeight FP HP kP ((a + j.val : ℕ) : ℝ) *
        (χ q ((a + j.val : ℕ) : ZMod (q : ℕ)) *
          conj (χ r ((a + j.val : ℕ) : ZMod (r : ℕ)))) := by
    have hp := pairedPolynomialAmplitude (F q) (F r) (H q) (H r) (keep q) (keep r)
      ((a + j.val : ℕ) : ℝ)
    change polynomialAmplitude FP HP kP _ = _ at hp
    have hs : supportedPolynomialWeight FP HP kP ((a + j.val : ℕ) : ℝ) =
        (η j : ℂ) * polynomialAmplitude FP HP kP ((a + j.val : ℕ) : ℝ) := by
      unfold supportedPolynomialWeight polynomialAmplitude η
      ring
    rw [hs, hp]
    simp only [G, map_mul]
    ring
  have hg (z : ZMod M) : ‖gate q z * conj (gate r z)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_mul (hgate q z) (hgate r z) (norm_nonneg _) (by norm_num)).trans
      (by norm_num)
  have hb := periodic_polynomial_integer_character_sum hcop (χ q) (χ r) (hnonprincipal q)
    a M K ha ((hM q).mul_right (hM r)) FP HP kP (fun z => gate q z * conj (gate r z)) hg
  simp_rw [he]
  apply hb.trans
  have hc : polynomialWeightComplexity FP HP ≤ 2 * R := by
    change polynomialWeightComplexity (pairedPolynomialFactors (F q) (F r))
      (Fin.append (H q) (H r)) ≤ _
    rw [polynomialWeightComplexity_pair]
    have hq := hcomplexity q
    have hr := hcomplexity r
    omega
  have hpow : ((3 ^ polynomialWeightComplexity FP HP : ℕ) : ℝ) ≤ (3 ^ (2 * R) : ℕ) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < (3 : ℕ)) hc
  have hbud : smoothPolynomialBudget FP ≤ B ^ 2 := by
    change smoothPolynomialBudget (pairedPolynomialFactors (F q) (F r)) ≤ _
    rw [pairedPolynomialFactors_budget, pow_two]
    exact mul_le_mul (hbudget q) (hbudget r) (smoothPolynomialBudget_nonneg _) hB
  have hqrB : (q : ℝ) * (r : ℝ) ≤ (Bq : ℝ) ^ 2 := by
    have hq : (q : ℝ) ≤ Bq := by exact_mod_cast hBq q
    have hr : (r : ℝ) ≤ Bq := by exact_mod_cast hBq r
    simpa only [pow_two] using mul_le_mul hq hr (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hFP0 := smoothPolynomialBudget_nonneg FP
  change (M : ℝ) * (((3 ^ polynomialWeightComplexity FP HP : ℕ) : ℝ) *
      (2 * (a : ℝ)⁻¹ * smoothPolynomialBudget FP) * ((q : ℝ) * (r : ℝ))) ≤ _
  calc
    _ ≤ (M : ℝ) * (((3 ^ (2 * R) : ℕ) : ℝ) * (2 * (a : ℝ)⁻¹ * B ^ 2) * (Bq : ℝ) ^ 2) := by
      gcongr
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/ReciprocalPolynomialFactor.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def reciprocalPolynomialFactor (P : Polynomial ℝ) (hi : ℝ)
    (hhi : 1 ≤ hi) : ClippedPolynomialFactor where
  polynomial := P
  profile := fun z => Complex.ofReal (z⁻¹)
  lo := 1
  hi := hi
  bound := 1
  lip := 1
  lo_le_hi := hhi
  bound_nonneg := by norm_num
  lip_nonneg := by norm_num
  norm_le := by
    intro z hz
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_trans (by norm_num) hz.1))]
    exact inv_le_one_of_one_le₀ hz.1
  lipschitz := by
    intro x hx y hy
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, one_mul]
    exact abs_inv_sub_inv_le_of_one_le x y hx.1 hy.1

theorem reciprocalPolynomialFactor_original (P : Polynomial ℝ) (hi : ℝ)
    (hhi : 1 ≤ hi) (x X M : ℝ) (hX : X ≠ 0) (hM : M ≠ 0)
    (hP : P.eval x = M / X) (hrange : M / X ∈ Set.Icc (1 : ℝ) hi) :
    (reciprocalPolynomialFactor P hi hhi).value x = Complex.ofReal (X / M) := by
  rw [ClippedPolynomialFactor.value_of_mem _ x (by
    change P.eval x ∈ Set.Icc (1 : ℝ) hi
    rw [hP]
    exact hrange)]
  change Complex.ofReal ((P.eval x)⁻¹) = _
  rw [hP]
  congr 1
  field_simp

theorem reciprocalPolynomialFactor_budget (P : Polynomial ℝ) (hi : ℝ) (hhi : 1 ≤ hi) :
    2 * (reciprocalPolynomialFactor P hi hhi).bound +
      (reciprocalPolynomialFactor P hi hhi).lip *
        ((reciprocalPolynomialFactor P hi hhi).hi - (reciprocalPolynomialFactor P hi hhi).lo) =
      hi + 1 := by
  dsimp only [reciprocalPolynomialFactor]
  ring

noncomputable def appendReciprocalFactor {n : ℕ} (F : Fin n → ClippedPolynomialFactor)
    (P : Polynomial ℝ) (hi : ℝ) (hhi : 1 ≤ hi) : Fin (n + 1) → ClippedPolynomialFactor :=
  Fin.append F (fun _ : Fin 1 => reciprocalPolynomialFactor P hi hhi)

theorem appendReciprocalFactor_weight {n : ℕ} (F : Fin n → ClippedPolynomialFactor)
    (P : Polynomial ℝ) (hi : ℝ) (hhi : 1 ≤ hi) (x X M : ℝ)
    (hX : X ≠ 0) (hM : M ≠ 0) (hP : P.eval x = M / X)
    (hrange : M / X ∈ Set.Icc (1 : ℝ) hi) :
    smoothPolynomialWeight (appendReciprocalFactor F P hi hhi) x =
      smoothPolynomialWeight F x * Complex.ofReal (X / M) := by
  simp only [smoothPolynomialWeight, appendReciprocalFactor, Fin.prod_univ_add,
    Fin.append_left, Fin.append_right, Fin.prod_univ_one]
  rw [reciprocalPolynomialFactor_original P hi hhi x X M hX hM hP hrange]

theorem appendReciprocalFactor_budget {n : ℕ} (F : Fin n → ClippedPolynomialFactor)
    (P : Polynomial ℝ) (hi : ℝ) (hhi : 1 ≤ hi) :
    smoothPolynomialBudget (appendReciprocalFactor F P hi hhi) =
      smoothPolynomialBudget F * (hi + 1) := by
  simp only [smoothPolynomialBudget, appendReciprocalFactor, Fin.prod_univ_add,
    Fin.append_left, Fin.append_right, Fin.prod_univ_one, reciprocalPolynomialFactor_budget]

end Ostmann

end OAI

end
