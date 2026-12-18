import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingDiagonalErrorBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ReciprocalPolynomialFactor
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ArithmeticSplitData

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SchwartzDensityCorrelation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate SchwartzMap

noncomputable def correlationWeightBudget (Φ Ψ : 𝓢(ℝ, ℂ)) (C D : ℝ) : ℝ :=
  SchwartzMap.seminorm ℝ 0 0 Φ *
    (SchwartzMap.seminorm ℝ 0 0 Ψ + SchwartzMap.seminorm ℝ 0 1 Ψ * D) +
  SchwartzMap.seminorm ℝ 0 0 Ψ *
    (SchwartzMap.seminorm ℝ 0 0 Φ + SchwartzMap.seminorm ℝ 0 1 Φ * C)


theorem schwartz_density_correlation_bound (ps qs rs : List ℕ)
    (hp : ∀ p ∈ ps, p.Prime) (hq : ∀ p ∈ qs, p.Prime) (hr : ∀ p ∈ rs, p.Prime)
    (hcp : ps.Pairwise Nat.Coprime) (hcq : qs.Pairwise Nat.Coprime) (hcr : rs.Pairwise Nat.Coprime)
    (hrs : rs.toFinset = ps.toFinset ∪ qs.toFinset)
    (vp : (ZMod ps.prod)ˣ) (vq : (ZMod qs.prod)ˣ)
    (f : ∀ p : ℕ, ZMod p → ℂ) (hf : ∀ p ∈ rs, ∀ x, ‖f p x‖ ≤ 1)
    (Φ Ψ : 𝓢(ℝ, ℂ)) (α β Y Z C D : ℝ) (M N : ℕ)
    (hY : 0 < Y) (hZ : 0 < Z) (hNY : (N : ℝ) ≤ C * Y) (hNZ : (N : ℝ) ≤ D * Z)
    (hN : rs.prod ^ 2 ≤ N) :
    let : NeZero ps.prod := ⟨(prime_list_prod_pos ps hp).ne'⟩
    let : NeZero qs.prod := ⟨(prime_list_prod_pos qs hq).ne'⟩
    ‖∑ n ∈ Finset.range N,
      (Φ (((n + M : ℕ) : ℝ) / Y) *
        densityFourier (primeCRTFunction ps hp hcp f) ((vp : ZMod ps.prod) * (n + M : ℕ)) *
          realAdditivePhase α ^ (n + M)) *
      conj (Ψ (((n + M : ℕ) : ℝ) / Z) *
        densityFourier (primeCRTFunction qs hq hcq f) ((vq : ZMod qs.prod) * (n + M : ℕ)) *
          realAdditivePhase β ^ (n + M))‖ ≤
      correlationWeightBudget Φ Ψ C D *
        (4 * (rs.map (correlationPrimeBound (supportCorrelationSide ps.toFinset qs.toFinset))).prod * N) := by
  intro _ _
  let : NeZero ps.prod := ⟨(prime_list_prod_pos ps hp).ne'⟩
  let : NeZero qs.prod := ⟨(prime_list_prod_pos qs hq).ne'⟩
  let : NeZero rs.prod := ⟨(prime_list_prod_pos rs hr).ne'⟩
  obtain ⟨F, hF, hbound⟩ := original_density_correlation_model ps qs rs hp hq hr hcp hcq hcr hrs vp vq f hf
  let w : ℕ → ℂ := fun n => Φ (((n + M : ℕ) : ℝ) / Y) * conj (Ψ (((n + M : ℕ) : ℝ) / Z))
  have he (n : ℕ) : densityFourier (primeCRTFunction ps hp hcp f)
      ((vp : ZMod ps.prod) * (n + M : ℕ)) *
      conj (densityFourier (primeCRTFunction qs hq hcq f)
        ((vq : ZMod qs.prod) * (n + M : ℕ))) = F (n + M : ℕ) := by
    simpa only [Int.cast_natCast] using hF ((n + M : ℕ) : ℤ)
  have hphase (n : ℕ) : realAdditivePhase α ^ n * conj (realAdditivePhase β ^ n) =
      realAdditivePhase (α - β) ^ n := by
    rw [realAdditivePhase_sub, mul_pow, map_pow]
  have hsum : (∑ n ∈ Finset.range N,
      (Φ (((n + M : ℕ) : ℝ) / Y) *
        densityFourier (primeCRTFunction ps hp hcp f) ((vp : ZMod ps.prod) * (n + M : ℕ)) *
          realAdditivePhase α ^ (n + M)) *
      conj (Ψ (((n + M : ℕ) : ℝ) / Z) *
        densityFourier (primeCRTFunction qs hq hcq f) ((vq : ZMod qs.prod) * (n + M : ℕ)) *
          realAdditivePhase β ^ (n + M))) =
      ∑ n ∈ Finset.range N, w n * (F (n + M : ℕ) * realAdditivePhase (α - β) ^ (n + M)) := by
    apply Finset.sum_congr rfl
    intro n hn
    calc
      _ = w n * (densityFourier (primeCRTFunction ps hp hcp f) ((vp : ZMod ps.prod) * (n + M : ℕ)) *
        conj (densityFourier (primeCRTFunction qs hq hcq f) ((vq : ZMod qs.prod) * (n + M : ℕ)))) *
        (realAdditivePhase α ^ (n + M) * conj (realAdditivePhase β ^ (n + M))) := by
          simp only [w, map_mul]
          ring
      _ = _ := by rw [he, hphase]; ring
  have hA : 0 ≤ (rs.map (correlationPrimeBound (supportCorrelationSide ps.toFinset qs.toFinset))).prod := by
    apply List.prod_nonneg
    intro x hx
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    exact correlationPrimeBound_nonneg _ p
  have hvar : discreteVariation w N ≤ correlationWeightBudget Φ Ψ C D := by
    simpa only [w, correlationWeightBudget, Nat.cast_add] using
      schwartz_correlation_variation Φ Ψ M M Y Z C D N hY hZ hNY hNZ
  rw [hsum]
  exact (weighted_periodic_linear_shift_long_bound rs.prod F _ (α - β) hA hbound w M N hN).trans
    (mul_le_mul_of_nonneg_right hvar (by positivity))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ComplexPrimeWeights.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped BigOperators

noncomputable def complexPrimeInterval (q a : ℕ) (s t : ℝ) (w : ℝ → ℂ) : ℂ :=
  ∑ p ∈ Finset.Ioc ⌊Real.exp s⌋₊ ⌊Real.exp t⌋₊,
    if p.Prime ∧ Nat.ModEq q p a then w (Real.log p) * ((p : ℝ)⁻¹ : ℂ) else 0

theorem complexPrimeInterval_add (q a : ℕ) (u v t : ℝ) (w : ℝ → ℂ)
    (huv : u ≤ v) (hvt : v ≤ t) :
    complexPrimeInterval q a u v w + complexPrimeInterval q a v t w =
      complexPrimeInterval q a u t w :=
  Finset.sum_Ioc_consecutive _ (Nat.floor_le_floor (Real.exp_le_exp.mpr huv))
    (Nat.floor_le_floor (Real.exp_le_exp.mpr hvt))

theorem complexPrimeInterval_freeze (q a : ℕ) (s t : ℝ) (w : ℝ → ℂ) (c : ℂ) (η : ℝ)
    (hw : ∀ y ∈ Set.Ioc s t, ‖w y - c‖ ≤ η) :
    ‖complexPrimeInterval q a s t w -
      c * (reciprocalPrimeInterval q a (Real.exp s) (Real.exp t) : ℂ)‖ ≤
        η * reciprocalPrimeInterval q a (Real.exp s) (Real.exp t) := by
  have heq : complexPrimeInterval q a s t w -
      c * (reciprocalPrimeInterval q a (Real.exp s) (Real.exp t) : ℂ) =
      ∑ p ∈ Finset.Ioc ⌊Real.exp s⌋₊ ⌊Real.exp t⌋₊,
        if p.Prime ∧ Nat.ModEq q p a then (w (Real.log p) - c) * ((p : ℝ)⁻¹ : ℂ) else 0 := by
    unfold complexPrimeInterval reciprocalPrimeInterval
    rw [Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    split <;> simp_all [sub_mul]
  rw [heq]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p ∈ Finset.Ioc ⌊Real.exp s⌋₊ ⌊Real.exp t⌋₊,
        η * (if p.Prime ∧ Nat.ModEq q p a then (p : ℝ)⁻¹ else 0) := by
      apply Finset.sum_le_sum
      intro p hp
      by_cases h : p.Prime ∧ Nat.ModEq q p a
      · rw [ite_eq_left h, ite_eq_left h, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Nat.cast_nonneg p)]
        exact mul_le_mul_of_nonneg_right (hw _ (log_mem_of_mem_exp_interval hp)) (by positivity)
      · simp [h]
    _ = _ := by rw [← Finset.mul_sum]; rfl


theorem complex_density_integral_freeze (φ χ β s t : ℝ) (hφ : 1 ≤ φ)
    (hχ : |χ| ≤ 1) (hβ : β ≤ 1) (hs : 1 ≤ s) (hst : s ≤ t)
    (w : ℝ → ℂ) (hwc : ContinuousOn w (Set.Icc s t)) (c : ℂ) (η : ℝ) (hη : 0 ≤ η)
    (hw : ∀ y ∈ Set.Ioc s t, ‖w y - c‖ ≤ η) :
    ‖(∫ y in Set.Ioc s t, w y * (primeLogDensity φ χ β y : ℂ)) -
      c * (∫ y in Set.Ioc s t, primeLogDensity φ χ β y : ℝ)‖ ≤ 2 * η * (t - s) := by
  have hc := continuousOn_primeLogDensity φ χ β (t := t) (by linarith : 0 < s)
  have hiw : IntegrableOn (fun y => w y * (primeLogDensity φ χ β y : ℂ)) (Set.Ioc s t) :=
    (hwc.mul (Complex.continuous_ofReal.comp_continuousOn hc)).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hic : IntegrableOn (fun y => c * (primeLogDensity φ χ β y : ℂ)) (Set.Ioc s t) :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hc)).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have heq : (∫ y in Set.Ioc s t, w y * (primeLogDensity φ χ β y : ℂ)) -
      c * (∫ y in Set.Ioc s t, primeLogDensity φ χ β y : ℝ) =
      ∫ y in Set.Ioc s t, (w y - c) * (primeLogDensity φ χ β y : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_const_mul, ← integral_sub hiw hic]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro y _
    ring
  rw [heq]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := s) (b := t) (C := 2 * η)
    (f := fun y => (w y - c) * (primeLogDensity φ χ β y : ℂ))
    (fun y hy => by
      have hy' := (Set.uIoc_of_le hst) ▸ hy
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (hw y hy')
        (primeLogDensity_abs_le_two φ χ β hφ hχ hβ (hs.trans hy'.1.le))
        (abs_nonneg _) hη).trans_eq (mul_comm η 2))
  rwa [intervalIntegral.integral_of_le hst, abs_of_nonneg (sub_nonneg.mpr hst)] at hi

end Ostmann

end OAI

end
