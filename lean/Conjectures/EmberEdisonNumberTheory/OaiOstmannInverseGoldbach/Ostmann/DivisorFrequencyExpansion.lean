import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteSeparatedHeight
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticFrequencyAggregation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeSetDivisorSum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingHarmonicKeyMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkWeightedErrorRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SquarefreeFrequencyRectangle
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SignedQuadraticSieve

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/SignedQuadraticFrequency.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate SchwartzMap FourierTransform
open MeasureTheory

theorem densityFourier_conj {q : ℕ} [NeZero q] (f : ZMod q → ℂ)
    (hf : ∀ x, conj (f x) = f x) (a : ZMod q) :
    densityFourier f (-a) = conj (densityFourier f a) := by
  simp only [densityFourier, additiveFourier_apply, map_mul, map_sum, map_inv₀,
    map_natCast, Complex.conj_ofReal, stdAddChar_conj, hf, mul_neg, neg_neg]

theorem primeDivisorDensity_conj (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (U : Finset ℕ) (hU : U ⊆ Q)
    (x : ZMod U.toList.prod) :
    conj (primeDivisorDensity Q hQ D U x) = primeDivisorDensity Q hQ D U x := by
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
  rw [primeDivisorDensity_intCast Q hQ D U hU]
  simp only [map_prod, Complex.conj_ofReal]


theorem fourier_real_conj (f : ℝ → ℂ) (hf : ∀ x, conj (f x) = f x) (ξ : ℝ) :
    𝓕 f (-ξ) = conj (𝓕 f ξ) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
    Complex.conj_I, hf]
  congr 2
  push_cast
  ring

noncomputable def integerQuadraticFrequency {q : ℕ} [NeZero q]
    (g : ZMod q → ℂ) (a : ZMod q) (θ : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (R : ℝ) (M : ℕ) (u : ℤ) : ℂ :=
  (jacobiSym u M : ℂ) * g (a * (u : ZMod q)) *
    realAdditivePhase (θ * (u : ℝ) / q) * Φ ((u : ℝ) / (R * q))

theorem integerQuadraticFrequency_natCast {q : ℕ} [NeZero q]
    (g : ZMod q → ℂ) (a : ZMod q) (θ : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (R : ℝ) (M u : ℕ) :
    integerQuadraticFrequency g a θ Φ R M u =
      (realJacobi u M : ℂ) * quadraticFrequencyTerm g a θ Φ R u := by
  simp only [integerQuadraticFrequency, quadraticFrequencyTerm, realJacobi,
    Int.cast_natCast]
  push_cast
  ring

theorem integerQuadraticFrequency_neg {q : ℕ} [NeZero q]
    (g : ZMod q → ℂ) (a : ZMod q) (θ : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (R : ℝ) (M : ℕ) (hg : ∀ x, g (-x) = conj (g x))
    (hΦ : ∀ x, Φ (-x) = conj (Φ x)) (u : ℤ) :
    integerQuadraticFrequency g a θ Φ R M (-u) =
      (jacobiSym (-1) M : ℂ) * conj (integerQuadraticFrequency g a θ Φ R M u) := by
  have hj : jacobiSym (-u) M = jacobiSym (-1) M * jacobiSym u M := by
    rw [neg_eq_neg_one_mul, jacobiSym.mul_left]
  simp only [integerQuadraticFrequency, hj, Int.cast_mul, Int.cast_neg, mul_neg,
    neg_div, hg, hΦ, map_mul, ← conj_realAdditivePhase]
  simp only [← Complex.ofReal_intCast, Complex.conj_ofReal]
  ring

theorem integerQuadraticFrequency_split {q : ℕ} [NeZero q]
    (g : ZMod q → ℂ) (a : ZMod q) (θ : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (R H : ℝ) (M N : ℕ) (hM : 1 < M) (hR : 0 < R)
    (hg : ∀ x, g (-x) = conj (g x)) (hΦ : ∀ x, Φ (-x) = conj (Φ x))
    (hcut : H * R * q ≤ N) (hsupp : ∀ x : ℝ, H < x → Φ x = 0) :
    (∑' u : ℤ, integerQuadraticFrequency g a θ Φ R M u) =
      (∑ u ∈ Finset.Icc 1 N,
        (realJacobi u M : ℂ) * quadraticFrequencyTerm g a θ Φ R u) +
      (jacobiSym (-1) M : ℂ) * conj (∑ u ∈ Finset.Icc 1 N,
        (realJacobi u M : ℂ) * quadraticFrequencyTerm g a θ Φ R u) := by
  have hh := integer_frequency_conjugate_split
    (integerQuadraticFrequency g a θ Φ R M) N (jacobiSym (-1) M : ℂ)
  simp_rw [integerQuadraticFrequency_natCast] at hh
  apply hh
  · simp only [integerQuadraticFrequency, jacobiSym.zero_left hM,
      Int.cast_zero, zero_mul]
  · intro n
    simpa only [integerQuadraticFrequency_natCast] using
      integerQuadraticFrequency_neg g a θ Φ R M hg hΦ n
  · intro n hn
    rw [quadraticFrequencyTerm_zero_above g a θ Φ R H N n hR hcut hn hsupp, mul_zero]

theorem integerQuadraticFrequency_half_bound {q : ℕ} [NeZero q]
    (g : ZMod q → ℂ) (a : ZMod q) (θ : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (R H : ℝ) (M N : ℕ) (hM : 1 < M) (hR : 0 < R)
    (hg : ∀ x, g (-x) = conj (g x)) (hΦ : ∀ x, Φ (-x) = conj (Φ x))
    (hcut : H * R * q ≤ N) (hsupp : ∀ x : ℝ, H < x → Φ x = 0) :
    ‖∑' u : ℤ, integerQuadraticFrequency g a θ Φ R M u‖ ≤
      2 * ‖∑ u ∈ Finset.Icc 1 N,
        (realJacobi u M : ℂ) * quadraticFrequencyTerm g a θ Φ R u‖ := by
  have hh := integer_frequency_norm_le_twice
    (integerQuadraticFrequency g a θ Φ R M) N (jacobiSym (-1) M : ℂ)
  simp_rw [integerQuadraticFrequency_natCast] at hh
  apply hh
  · simp only [integerQuadraticFrequency, jacobiSym.zero_left hM,
      Int.cast_zero, zero_mul]
  · intro n
    simpa only [integerQuadraticFrequency_natCast] using
      integerQuadraticFrequency_neg g a θ Φ R M hg hΦ n
  · intro n hn
    rw [quadraticFrequencyTerm_zero_above g a θ Φ R H N n hR hcut hn hsupp, mul_zero]
  · rcases jacobiSym.trichotomy (-1) M with h | h | h <;> rw [h] <;> norm_num

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/FullCoefficientGrid.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators SchwartzMap

theorem eventual_arithmetic_coefficient_grid (H : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hH : 0 ≤ H) (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ θ R : ℝ,
      0 ≤ θ → θ ≤ 1 → 1 ≤ R → R ≤ Real.exp (14 * T) →
      ∃ j ∈ quadraticParameterGrid (Real.exp (14 * T)) (Real.exp (-200 * T)),
        0 ≤ quadraticGridPhase (Real.exp (-200 * T)) j ∧
        quadraticGridPhase (Real.exp (-200 * T)) j ≤ 1 ∧
        1 ≤ quadraticGridScale (Real.exp (-200 * T)) j ∧
        quadraticGridScale (Real.exp (-200 * T)) j ≤ Real.exp (14 * T) ∧
        |R - quadraticGridScale (Real.exp (-200 * T)) j| ≤ Real.exp (-200 * T) ∧
        ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (D : ∀ p : ℕ, Finset (ZMod p))
          (M h₀ P s : ℕ),
          (Q.card : ℝ) ≤ T → (∀ p ∈ Q, 1000000 ≤ p) →
          (Q.toList.prod : ℝ) ≤ Real.exp T →
          0 < P → (P : ℝ) ≤ Real.exp (7 * T) →
          1 ≤ s → (s : ℝ) ≤ Real.exp (14 * T) →
          ‖arithmeticQuadraticCoefficient Q hQ D Φ R P M h₀ θ s -
            arithmeticQuadraticCoefficient Q hQ D Φ
              (quadraticGridScale (Real.exp (-200 * T)) j) P M h₀
              (quadraticGridPhase (Real.exp (-200 * T)) j) s‖ ≤ Real.exp (-127 * T) ∧
          ∀ V ∈ Q.powerset, ∀ U ∈ Q.powerset,
            ‖primeDivisorMultiples Q hQ D (divisorQuadraticScalar (quadraticInverseResidue M) V)
                (fun _ => (h₀ : ℝ) + θ) Φ R V.toList.prod P U s -
              primeDivisorMultiples Q hQ D (divisorQuadraticScalar (quadraticInverseResidue M) V)
                (fun _ => (h₀ : ℝ) + quadraticGridPhase (Real.exp (-200 * T)) j)
                Φ (quadraticGridScale (Real.exp (-200 * T)) j) V.toList.prod P U s‖ ≤
              Real.exp (-128 * T) := by
  filter_upwards [eventual_uniform_outer_divisor_grid H Φ hH hΦ,
    eventually_ge_atTop (0 : ℝ)] with T hg hT
  intro θ R hθ0 hθ1 hR hRR
  obtain ⟨j, hj, hjθ0, hjθ1, hjR1, hjRmax, hjRδ, hpoint⟩ := hg θ R hθ0 hθ1 hR hRR
  refine ⟨j, hj, hjθ0, hjθ1, hjR1, hjRmax, hjRδ, ?_⟩
  intro Q hQ D M h₀ P s hcard hlarge hL hP hPU hs hsU
  have hterm : ∀ V ∈ Q.powerset, ∀ U ∈ Q.powerset,
      ‖primeDivisorMultiples Q hQ D (divisorQuadraticScalar (quadraticInverseResidue M) V)
          (fun _ => (h₀ : ℝ) + θ) Φ R V.toList.prod P U s -
        primeDivisorMultiples Q hQ D (divisorQuadraticScalar (quadraticInverseResidue M) V)
          (fun _ => (h₀ : ℝ) + quadraticGridPhase (Real.exp (-200 * T)) j)
          Φ (quadraticGridScale (Real.exp (-200 * T)) j) V.toList.prod P U s‖ ≤
        Real.exp (-128 * T) := by
    intro V hV U hU
    have hUQ := Finset.mem_powerset.mp hU
    have hVQ := Finset.mem_powerset.mp hV
    have hpU : ∀ p ∈ U, p.Prime := fun p hp => hQ p (hUQ hp)
    have hqpos : 0 < U.toList.prod := prime_list_prod_pos _ (primeSet_list_prime U hpU)
    have hvpos : 0 < V.toList.prod := prime_list_prod_pos _
      (primeSet_list_prime V (fun p hp => hQ p (hVQ hp)))
    let : NeZero U.toList.prod := ⟨hqpos.ne'⟩
    let g := densityFourier (densityCRTList U.toList (primeSet_list_prime U hpU)
      (primeSet_list_coprime U hpU) D).value
    have hqU : (U.toList.prod : ℝ) ≤ Real.exp T := by
      apply le_trans _ hL
      exact_mod_cast primeSet_prod_le_of_subset Q U hQ hUQ
    have hvU : (V.toList.prod : ℝ) ≤ Real.exp T := by
      apply le_trans _ hL
      exact_mod_cast primeSet_prod_le_of_subset Q V hQ hVQ
    have hgq : ∀ x, ‖g x‖ ≤ (U.toList.prod : ℝ) := by
      intro x
      have henergy := densityCRTList_energy U.toList (primeSet_list_prime U hpU)
        (primeSet_list_coprime U hpU) D
      have hh : ‖g x‖ ^ 2 ≤ (U.toList.prod : ℝ) :=
        (Finset.single_le_sum (fun y _ => sq_nonneg ‖g y‖) (Finset.mem_univ x)).trans henergy
      apply (Real.le_sqrt_of_sq_le hh).trans
      exact Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hqpos))
    have hh := hpoint U.toList.prod s P g U.toList.prod (divisorQuadraticScalar (quadraticInverseResidue M) V U)
      V.toList.prod h₀ hgq hqpos hqU hs hsU hP hPU
      (by exact_mod_cast hvpos) hvU (Nat.cast_nonneg _) hqU
    rw [positiveQuadraticMultiples_eq g _ _ Φ R V.toList.prod s P hP (by linarith)
        (by positivity),
      positiveQuadraticMultiples_eq g _ _ Φ _ V.toList.prod s P hP (by linarith)
        (by positivity)] at hh
    simpa only [primeDivisorMultiples, primeDivisorPositive, dite_eq_left hUQ] using hh
  refine ⟨?_, hterm⟩
  apply (fullQuadraticCoefficient_difference_bound Q hQ D (quadraticInverseResidue M)
    (fun _ => (h₀ : ℝ) + θ)
    (fun _ => (h₀ : ℝ) + quadraticGridPhase (Real.exp (-200 * T)) j)
    Φ R (quadraticGridScale (Real.exp (-200 * T)) j) P
    (quadraticSymbolCoefficient M) (quadraticDivisorSymbol M) s
    (Real.exp (-128 * T)) (Real.exp_nonneg _)
    (fun U _ => quadraticSymbolCoefficient_norm_le M U)
    (fun V _ => quadraticDivisorSymbol_norm_le M V) hterm).trans
      (full_coefficient_grid_error_budget Q T hT hcard hlarge)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/FixedQuadraticFamily.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators SchwartzMap

abbrev QuadraticFamilyIndex := ℕ × (ℕ × (ℕ × (ℕ × ℕ)))

noncomputable def quadraticFamilyParameters (T : ℝ) (L : ℕ) : Finset QuadraticFamilyIndex :=
  (Finset.range (4 * L)).product ((Finset.range L).product
    ((Finset.Icc 1 ⌊Real.exp (7 * T)⌋₊).product
      (quadraticParameterGrid (Real.exp (14 * T)) (Real.exp (-200 * T)))))

noncomputable def fixedQuadraticCoefficient (T : ℝ) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (D : ∀ p : ℕ, Finset (ZMod p))
    (Φ : 𝓢(ℝ, ℂ)) (i : QuadraticFamilyIndex) (s : ℕ) : ℂ :=
  arithmeticQuadraticCoefficient Q hQ D Φ
    (quadraticGridScale (Real.exp (-200 * T)) i.2.2.2) i.2.2.1 i.1 i.2.1
    (quadraticGridPhase (Real.exp (-200 * T)) i.2.2.2) s

theorem mem_quadraticFamilyParameters (T : ℝ) (L : ℕ) (i : QuadraticFamilyIndex) :
    i ∈ quadraticFamilyParameters T L ↔
      i.1 < 4 * L ∧ i.2.1 < L ∧
      (1 ≤ i.2.2.1 ∧ i.2.2.1 ≤ ⌊Real.exp (7 * T)⌋₊) ∧
      i.2.2.2 ∈ quadraticParameterGrid (Real.exp (14 * T)) (Real.exp (-200 * T)) := by
  simp only [quadraticFamilyParameters, Finset.product_eq_sprod, Finset.mem_product,
    Finset.mem_range, Finset.mem_Icc]

theorem quadraticFamilyParameters_card (T : ℝ) (L : ℕ) :
    (quadraticFamilyParameters T L).card =
      (4 * L) * (L * (⌊Real.exp (7 * T)⌋₊ *
        (quadraticParameterGrid (Real.exp (14 * T)) (Real.exp (-200 * T))).card)) := by
  simp only [quadraticFamilyParameters, Finset.product_eq_sprod, Finset.card_product, Finset.card_range,
    Nat.card_Icc, Nat.add_sub_cancel]

theorem eventual_quadraticFamilyParameters_card :
    ∀ᶠ T : ℝ in atTop, ∀ L : ℕ, (L : ℝ) ≤ Real.exp (T / 25) →
      ((quadraticFamilyParameters T L).card : ℝ) ≤ Real.exp (425 * T) := by
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with T hT
  have hg := quadraticParameterGrid_exponential_card T (by linarith)
  intro L hL
  have hfour : (4 : ℝ) ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
  rw [quadraticFamilyParameters_card]
  push_cast
  calc
    _ ≤ (Real.exp T * Real.exp (T / 25)) * (Real.exp (T / 25) *
        (Real.exp (7 * T) * Real.exp (416 * T))) := by
      gcongr
      · exact Nat.floor_le (Real.exp_nonneg _)
    _ = Real.exp (T + T / 25 + T / 25 + 7 * T + 416 * T) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)


theorem eventual_fixed_quadratic_family_covers (H : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hH : 0 ≤ H) (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (D : ∀ p : ℕ, Finset (ZMod p)) (M h₀ P : ℕ) (θ R : ℝ),
      (Q.card : ℝ) ≤ T → (∀ p ∈ Q, 1000000 ≤ p) →
      (Q.toList.prod : ℝ) ≤ Real.exp T → Odd M → h₀ < Q.toList.prod →
      0 < P → (P : ℝ) ≤ Real.exp (7 * T) →
      0 ≤ θ → θ ≤ 1 → 1 ≤ R → R ≤ Real.exp (14 * T) →
      ∃ i ∈ quadraticFamilyParameters T Q.toList.prod,
        i.2.2.1 = P ∧
        |R - quadraticGridScale (Real.exp (-200 * T)) i.2.2.2| ≤ Real.exp (-200 * T) ∧
        ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ Real.exp (14 * T) →
          ‖arithmeticQuadraticCoefficient Q hQ D Φ R P M h₀ θ s -
            fixedQuadraticCoefficient T Q hQ D Φ i s‖ ≤ Real.exp (-127 * T) := by
  filter_upwards [eventual_arithmetic_coefficient_grid H Φ hH hΦ] with T hg
  intro Q hQ D M h₀ P θ R hcard hlarge hL hM hh₀ hP hPU hθ0 hθ1 hR hRU
  obtain ⟨j, hj, _, _, _, _, hjδ, he⟩ := hg θ R hθ0 hθ1 hR hRU
  let r := M % (4 * Q.toList.prod)
  let i : QuadraticFamilyIndex := (r, h₀, P, j)
  refine ⟨i, ?_, rfl, hjδ, ?_⟩
  · have hLpos : 0 < Q.toList.prod := prime_list_prod_pos _ (primeSet_list_prime Q hQ)
    have hr : r < 4 * Q.toList.prod := Nat.mod_lt _ (Nat.mul_pos (by decide) hLpos)
    have hpU : P ≤ ⌊Real.exp (7 * T)⌋₊ := (Nat.le_floor_iff (Real.exp_nonneg _)).mpr hPU
    simpa only [i, quadraticFamilyParameters, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range,
      Finset.mem_Icc] using And.intro hr (And.intro hh₀ (And.intro (And.intro (show 1 ≤ P from hP) hpU) hj))
  · intro s hs hsU
    change ‖arithmeticQuadraticCoefficient Q hQ D Φ R P M h₀ θ s -
      arithmeticQuadraticCoefficient Q hQ D Φ
        (quadraticGridScale (Real.exp (-200 * T)) j) P r h₀
        (quadraticGridPhase (Real.exp (-200 * T)) j) s‖ ≤ _
    rw [← arithmeticQuadraticCoefficient_mod Q hQ D Φ _ P M h₀ _ s hM]
    exact (he Q hQ D M h₀ P s hcard hlarge hL hP hPU hs hsU).1

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/FullCoefficientMass.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators SchwartzMap

theorem fullQuadraticCoefficient_norm_le (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (D : ∀ p : ℕ, Finset (ZMod p))
    (a : ∀ U : Finset ℕ, ZMod U.toList.prod) (θ : Finset ℕ → ℝ)
    (Φ : 𝓢(ℝ, ℂ)) (R H : ℝ) (P : ℕ) (c ξ : Finset ℕ → ℂ) (s : ℕ)
    (hR : 0 < R) (hH : 0 ≤ H) (hP : 0 < P) (hs : 0 < s)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0)
    (hc : ∀ U ∈ Q.powerset, ‖c U‖ ≤ (1 / 16 : ℝ) ^ U.card)
    (hξ : ∀ V ∈ Q.powerset, ‖ξ V‖ ≤ 1) :
    ‖fullQuadraticCoefficient Q hQ D a θ Φ R P c ξ s‖ ≤
      ((Real.sqrt Q.toList.prod * SchwartzMap.seminorm ℝ 0 0 Φ * Real.sqrt H) *
        (1 + 1 / 16 : ℝ) ^ Q.card / P) *
          ∑ V ∈ Q.powerset, (Real.sqrt (V.toList.prod : ℝ))⁻¹ := by
  apply divisorWeightedCoefficient_norm_le Q ξ _ s _ (by positivity) hξ
  intro V hV
  have hv : 0 < V.toList.prod := prime_list_prod_pos _
    (primeSet_list_prime V (fun p hp => hQ p (Finset.mem_powerset.mp hV hp)))
  exact primeDivisorMultiples_combination_bound Q hQ D (divisorQuadraticScalar a V) θ Φ R V.toList.prod H s P
    hP hs hR (by exact_mod_cast hv) hH hΦ c hc

theorem eventual_full_coefficient_point_bound (H : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hH : 0 ≤ H) (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (D : ∀ p : ℕ, Finset (ZMod p)) (R : ℝ) (P M h₀ s : ℕ) (θ : ℝ),
      (Q.card : ℝ) ≤ T → (∀ p ∈ Q, 1000000 ≤ p) →
      (Q.toList.prod : ℝ) ≤ Real.exp (T / 25) →
      0 < R → 0 < P → 0 < s →
      ‖arithmeticQuadraticCoefficient Q hQ D Φ R P M h₀ θ s‖ ≤ Real.exp (2 * T) := by
  let C := SchwartzMap.seminorm ℝ 0 0 Φ * Real.sqrt H
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop (0 : ℝ)] with T hTC hT
  intro Q hQ D R P M h₀ s θ hcard hlarge hL hR hP hs
  have hC : C ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
  have hLs : Real.sqrt Q.toList.prod ≤ Real.exp (T / 50) := by
    apply (Real.sqrt_le_sqrt hL).trans_eq
    rw [← Real.exp_half]
    congr 1
    ring
  have he : (1 + 1 / 16 : ℝ) ^ Q.card ≤ Real.exp (T / 16) :=
    (sixteenth_divisor_weight_bound Q.card).trans (Real.exp_le_exp.mpr (by linarith))
  have hm : (∑ V ∈ Q.powerset, (Real.sqrt (V.toList.prod : ℝ))⁻¹) ≤ Real.exp (T / 1000) :=
    (reciprocal_sqrt_divisor_mass_le Q hlarge).trans (Real.exp_le_exp.mpr (by linarith))
  have hb := fullQuadraticCoefficient_norm_le Q hQ D (quadraticInverseResidue M)
    (fun _ => (h₀ : ℝ) + θ) Φ R H P (quadraticSymbolCoefficient M)
    (quadraticDivisorSymbol M) s hR hH hP hs hΦ
    (fun U _ => quadraticSymbolCoefficient_norm_le M U)
    (fun V _ => quadraticDivisorSymbol_norm_le M V)
  apply hb.trans
  change ((Real.sqrt Q.toList.prod * SchwartzMap.seminorm ℝ 0 0 Φ * Real.sqrt H) *
    (1 + 1 / 16 : ℝ) ^ Q.card / P) * _ ≤ _
  rw [mul_assoc (Real.sqrt (Q.toList.prod : ℝ))]
  calc
    _ ≤ (Real.exp (T / 50) * Real.exp T * Real.exp (T / 16) / 1) * Real.exp (T / 1000) := by
      gcongr
      exact_mod_cast hP
    _ = Real.exp (T / 50 + T + T / 16 + T / 1000) := by
      rw [div_one, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem eventual_arithmetic_coefficient_mass (H : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hH : 0 ≤ H) (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (D : ∀ p : ℕ, Finset (ZMod p)) (R : ℝ) (P M h₀ : ℕ) (θ : ℝ) (S : Finset ℕ),
      (Q.card : ℝ) ≤ T → (∀ p ∈ Q, 1000000 ≤ p) →
      (Q.toList.prod : ℝ) ≤ Real.exp (T / 25) →
      0 < R → 0 < P → (∀ s ∈ S, 0 < s) → (S.card : ℝ) ≤ Real.exp (14 * T) →
      (∑ s : S, ‖rootNormalizedCoefficient
        (arithmeticQuadraticCoefficient Q hQ D Φ R P M h₀ θ) s‖) ≤ Real.exp (16 * T) := by
  filter_upwards [eventual_full_coefficient_point_bound H Φ hH hΦ] with T hp
  intro Q hQ D R P M h₀ θ S hcard hlarge hL hR hP hS hScard
  apply (rootNormalizedCoefficient_mass_le S _ (Real.exp (2 * T)) hS
    (fun s hs => hp Q hQ D R P M h₀ s θ hcard hlarge hL hR hP (hS s hs))).trans
  calc
    _ ≤ Real.exp (14 * T) * Real.exp (2 * T) :=
      mul_le_mul_of_nonneg_right hScard (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem eventual_fixed_quadratic_family_mass (H : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hH : 0 ≤ H) (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (D : ∀ p : ℕ, Finset (ZMod p)) (S : Finset ℕ),
      (Q.card : ℝ) ≤ T → (∀ p ∈ Q, 1000000 ≤ p) →
      (Q.toList.prod : ℝ) ≤ Real.exp (T / 25) →
      (∀ s ∈ S, 0 < s) → (S.card : ℝ) ≤ Real.exp (14 * T) →
      ∀ i ∈ quadraticFamilyParameters T Q.toList.prod,
      (∑ s : S, ‖rootNormalizedCoefficient (fixedQuadraticCoefficient T Q hQ D Φ i) s‖) ≤
        Real.exp (16 * T) := by
  filter_upwards [eventual_arithmetic_coefficient_mass H Φ hH hΦ] with T hm
  intro Q hQ D S hcard hlarge hL hS hScard i hi
  have hmem := (mem_quadraticFamilyParameters T Q.toList.prod i).mp hi
  have hR : 0 < quadraticGridScale (Real.exp (-200 * T)) i.2.2.2 := by
    unfold quadraticGridScale
    positivity
  exact hm Q hQ D _ _ _ _ _ S hcard hlarge hL hR hmem.2.2.1.1 hS hScard

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/SmallKernelFamily.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators SchwartzMap

noncomputable def smallKernelParameters (T : ℝ) (L : ℕ) : Finset QuadraticFamilyIndex :=
  (quadraticFamilyParameters T L).filter (fun i =>
    i.2.2.1 = 1 ∧ (L : ℝ) ^ 6 ≤ quadraticGridScale (Real.exp (-200 * T)) i.2.2.2)

theorem smallKernelParameters_subset (T : ℝ) (L : ℕ) :
    smallKernelParameters T L ⊆ quadraticFamilyParameters T L := Finset.filter_subset _ _

theorem eventual_small_kernel_family_covers (H : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hH : 0 ≤ H) (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (D : ∀ p : ℕ, Finset (ZMod p)) (M h₀ : ℕ) (θ R : ℝ),
      (Q.card : ℝ) ≤ T → (∀ p ∈ Q, 1000000 ≤ p) →
      (Q.toList.prod : ℝ) ≤ Real.exp T → Odd M → h₀ < Q.toList.prod →
      0 ≤ θ → θ ≤ 1 → 1 ≤ R → R ≤ Real.exp (14 * T) →
      (Q.toList.prod : ℝ) ^ 6 + Real.exp (-200 * T) ≤ R →
      ∃ i ∈ smallKernelParameters T Q.toList.prod, ∀ s : ℕ,
        1 ≤ s → (s : ℝ) ≤ Real.exp (14 * T) →
        ‖arithmeticQuadraticCoefficient Q hQ D Φ R 1 M h₀ θ s -
          fixedQuadraticCoefficient T Q hQ D Φ i s‖ ≤ Real.exp (-127 * T) := by
  filter_upwards [eventual_fixed_quadratic_family_covers H Φ hH hΦ,
    eventually_ge_atTop (0 : ℝ)] with T hc hT
  intro Q hQ D M h₀ θ R hcard hlarge hL hM hh₀ hθ0 hθ1 hR hRU hmargin
  obtain ⟨i, hi, hiP, hiR, he⟩ := hc Q hQ D M h₀ 1 θ R hcard hlarge hL hM hh₀
    (by decide) (by simpa using Real.one_le_exp_iff.mpr (show 0 ≤ 7 * T by positivity))
    hθ0 hθ1 hR hRU
  refine ⟨i, Finset.mem_filter.mpr ⟨hi, hiP, ?_⟩, he⟩
  have hr := (le_abs_self (R - quadraticGridScale (Real.exp (-200 * T)) i.2.2.2)).trans hiR
  linarith

theorem eventual_small_kernel_family_norm (C₀ H ε : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hC₀ : 0 ≤ C₀) (hH : 0 ≤ H) (hε : 0 < ε)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (M : ℕ) (S : Finset ℕ) (u : ℝ),
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      (∀ p ∈ Q, 1000000 ≤ p) → (M : ℝ) ≤ Real.exp (C₀ * T) →
      (∀ s ∈ S, Squarefree s ∧ s ≤ M ∧ s ≤ Q.toList.prod ^ 4) →
      0 ≤ u → u ≤ 2 * T ^ (1 / 1000000 : ℝ) →
      ∀ (D : ∀ p : ℕ, Finset (ZMod p)) (i : QuadraticFamilyIndex),
      i ∈ smallKernelParameters T Q.toList.prod →
      Real.sqrt (∑ s ∈ S, (u ^ s.primeFactors.card / (s : ℝ)) *
        ‖fixedQuadraticCoefficient T Q hQ D Φ i s‖ ^ 2) ≤
        Real.exp ((101 / 1000 + ε) * Q.card) := by
  filter_upwards [eventual_full_small_kernel_norm C₀ H ε Φ hC₀ hH hε hΦ] with T hn
  intro Q hQ M S u hK hlarge hM hS hu huU D i hi
  have hh := (Finset.mem_filter.mp hi).2
  simp only [fixedQuadraticCoefficient, arithmeticQuadraticCoefficient, hh.1]
  exact hn Q hQ M S u hK hlarge hM hS hu huU D _ _ _ _ _ hh.2
    (fun U _ => quadraticSymbolCoefficient_norm_le _ U)
    (fun V _ => quadraticDivisorSymbol_norm_le _ V)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/OffWitnessFamily.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators SchwartzMap

noncomputable def fixedPrimeDivisorTerm (T : ℝ) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (D : ∀ p : ℕ, Finset (ZMod p))
    (Φ : 𝓢(ℝ, ℂ)) (i : QuadraticFamilyIndex) (V U : Finset ℕ) (s : ℕ) : ℂ :=
  primeDivisorPositive Q hQ D (divisorQuadraticScalar (quadraticInverseResidue i.1) V)
    (fun _ => (i.2.1 : ℝ) + quadraticGridPhase (Real.exp (-200 * T)) i.2.2.2)
    Φ (quadraticGridScale (Real.exp (-200 * T)) i.2.2.2) V.toList.prod U s

noncomputable def offWitnessParameters (T : ℝ) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (D : ∀ p : ℕ, Finset (ZMod p))
    (Φ : 𝓢(ℝ, ℂ)) (S : Finset ℕ) : Finset QuadraticFamilyIndex := by
  classical
  exact (smallKernelParameters T Q.toList.prod).filter (fun i =>
    ∀ s ∈ S, ∀ V ∈ Q.powerset, ∀ U ∈ Q.powerset,
      ‖fixedPrimeDivisorTerm T Q hQ D Φ i V U s‖ ≤
        Real.exp (-9 * Q.card / 10) * (Real.sqrt 2) ^ U.card)

theorem fixedQuadraticCoefficient_principal (T : ℝ) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (D : ∀ p : ℕ, Finset (ZMod p))
    (Φ : 𝓢(ℝ, ℂ)) (i : QuadraticFamilyIndex) (s : ℕ) (hi : i.2.2.1 = 1) :
    fixedQuadraticCoefficient T Q hQ D Φ i s =
      divisorWeightedCoefficient Q (quadraticDivisorSymbol i.1)
        (fun V s => ∑ U ∈ Q.powerset,
          quadraticSymbolCoefficient i.1 U * fixedPrimeDivisorTerm T Q hQ D Φ i V U s) s := by
  simp only [fixedQuadraticCoefficient, arithmeticQuadraticCoefficient, hi,
    fullQuadraticCoefficient_one, fixedPrimeDivisorTerm]

theorem eventual_full_off_witness_norm (C₀ ε : ℝ) (hC₀ : 0 ≤ C₀) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (M : ℕ) (S : Finset ℕ) (u : ℝ),
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      (∀ p ∈ Q, 1000000 ≤ p) → (M : ℝ) ≤ Real.exp (C₀ * T) →
      (∀ s ∈ S, Squarefree s ∧ s ≤ M) →
      0 ≤ u → u ≤ 2 * T ^ (1 / 1000000 : ℝ) →
      ∀ (c ξ : Finset ℕ → ℂ) (G : Finset ℕ → Finset ℕ → ℕ → ℂ),
      (∀ U ∈ Q.powerset, ‖c U‖ ≤ (1 / 16 : ℝ) ^ U.card) →
      (∀ V ∈ Q.powerset, ‖ξ V‖ ≤ 1) →
      (∀ s ∈ S, ∀ V ∈ Q.powerset, ∀ U ∈ Q.powerset,
        ‖G V U s‖ ≤ Real.exp (-9 * Q.card / 10) * (Real.sqrt 2) ^ U.card) →
      Real.sqrt (∑ s ∈ S, (u ^ s.primeFactors.card / (s : ℝ)) *
        ‖divisorWeightedCoefficient Q ξ (fun V s => ∑ U ∈ Q.powerset, c U * G V U s) s‖ ^ 2) ≤
        Real.exp ((-799 / 1000 + ε) * Q.card) := by
  filter_upwards [eventual_off_witness_norm_card C₀ ε hC₀ hε] with T hn
  intro Q M S u hK hlarge hM hS hu huU c ξ G hc hξ hG
  refine (divisorWeightedCoefficient_energy_exp_le Q ξ _ S _
    (Real.exp ((-4 / 5 + ε) * Q.card)) hlarge (fun _ _ => by positivity)
    (Real.exp_nonneg _) hξ ?_).trans_eq ?_
  · intro V hV
    exact hn Q M S u hK hM hS hu huU c (G V) hc
      (fun s hs U hU => hG s hs V hV U hU)
  · rw [← Real.exp_add]
    congr 1
    ring

theorem eventual_off_witness_family_norm (C₀ ε : ℝ) (hC₀ : 0 ≤ C₀) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (M : ℕ) (S : Finset ℕ) (u : ℝ),
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      (∀ p ∈ Q, 1000000 ≤ p) → (M : ℝ) ≤ Real.exp (C₀ * T) →
      (∀ s ∈ S, Squarefree s ∧ s ≤ M) →
      0 ≤ u → u ≤ 2 * T ^ (1 / 1000000 : ℝ) →
      ∀ (D : ∀ p : ℕ, Finset (ZMod p)) (Φ : 𝓢(ℝ, ℂ)) (i : QuadraticFamilyIndex),
      i ∈ offWitnessParameters T Q hQ D Φ S →
      Real.sqrt (∑ s ∈ S, (u ^ s.primeFactors.card / (s : ℝ)) *
        ‖fixedQuadraticCoefficient T Q hQ D Φ i s‖ ^ 2) ≤
        Real.exp ((-799 / 1000 + ε) * Q.card) := by
  filter_upwards [eventual_full_off_witness_norm C₀ ε hC₀ hε] with T hn
  intro Q hQ M S u hK hlarge hM hS hu huU D Φ i hi
  have hi' := Finset.mem_filter.mp hi
  have hiP := (Finset.mem_filter.mp hi'.1).2.1
  simp_rw [fixedQuadraticCoefficient_principal T Q hQ D Φ i _ hiP]
  exact hn Q M S u hK hlarge hM hS hu huU (quadraticSymbolCoefficient i.1)
    (quadraticDivisorSymbol i.1) (fixedPrimeDivisorTerm T Q hQ D Φ i)
    (fun U _ => quadraticSymbolCoefficient_norm_le _ U)
    (fun V _ => quadraticDivisorSymbol_norm_le _ V) hi'.2

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/WitnessGridGap.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem witness_grid_gap (T : ℝ) (K : ℕ) (hT : 1 ≤ T) (hK : 1 ≤ K)
    (hKT : (K : ℝ) ≤ T) :
    Real.exp (-(K : ℝ)) + Real.exp (-128 * T) ≤ Real.exp (-9 * K / 10) := by
  have hten : (10 : ℝ) ≤ Real.exp (127 * T) := by
    linarith [Real.add_one_le_exp (127 * T)]
  have hinv : Real.exp (-127 * T) ≤ (1 / 10 : ℝ) := by
    rw [show -127 * T = -(127 * T) by ring, Real.exp_neg]
    simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 10) hten
  have hsmall : Real.exp (-128 * T) ≤ (1 / 10 : ℝ) * Real.exp (-(K : ℝ)) := by
    calc
      _ ≤ Real.exp (-127 * T) * Real.exp (-(K : ℝ)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right hinv (Real.exp_nonneg _)
  have hkR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have he : (1 + 1 / 10 : ℝ) ≤ Real.exp ((K : ℝ) / 10) := by
    linarith [Real.add_one_le_exp ((K : ℝ) / 10)]
  calc
    _ ≤ (1 + 1 / 10 : ℝ) * Real.exp (-(K : ℝ)) := by linarith
    _ ≤ Real.exp ((K : ℝ) / 10) * Real.exp (-(K : ℝ)) :=
      mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem small_witness_failure_survives_grid (T : ℝ) (K d : ℕ) (x y : ℂ)
    (hT : 1 ≤ T) (hK : 1 ≤ K) (hKT : (K : ℝ) ≤ T)
    (hx : ‖x‖ ≤ Real.exp (-(K : ℝ)) * (Real.sqrt 2) ^ d)
    (hxy : ‖x - y‖ ≤ Real.exp (-128 * T)) :
    ‖y‖ ≤ Real.exp (-9 * K / 10) * (Real.sqrt 2) ^ d := by
  have hroot : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hp : (1 : ℝ) ≤ (Real.sqrt 2) ^ d := one_le_pow₀ hroot
  have hh : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
    have he : y = x - (x - y) := by ring
    calc
      ‖y‖ = ‖x - (x - y)‖ := congrArg norm he
      _ ≤ _ := norm_sub_le _ _
  calc
    _ ≤ Real.exp (-(K : ℝ)) * (Real.sqrt 2) ^ d + Real.exp (-128 * T) :=
      hh.trans (add_le_add hx hxy)
    _ ≤ (Real.exp (-(K : ℝ)) + Real.exp (-128 * T)) * (Real.sqrt 2) ^ d := by
      rw [add_mul]
      exact add_le_add_right
        (le_mul_of_one_le_right (Real.exp_nonneg _) hp) _
    _ ≤ _ := mul_le_mul_of_nonneg_right (witness_grid_gap T K hT hK hKT) (by positivity)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/OffWitnessCover.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators SchwartzMap

theorem eventual_off_witness_family_covers (H : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hH : 0 ≤ H) (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (D : ∀ p : ℕ, Finset (ZMod p)) (M h₀ : ℕ) (θ R : ℝ) (S : Finset ℕ),
      1 ≤ Q.card → (Q.card : ℝ) ≤ T → (∀ p ∈ Q, 1000000 ≤ p) →
      (Q.toList.prod : ℝ) ≤ Real.exp T → Odd M → h₀ < Q.toList.prod →
      (∀ s ∈ S, 1 ≤ s ∧ (s : ℝ) ≤ Real.exp (14 * T)) →
      0 ≤ θ → θ ≤ 1 → 1 ≤ R → R ≤ Real.exp (14 * T) →
      (Q.toList.prod : ℝ) ^ 6 + Real.exp (-200 * T) ≤ R →
      (∀ s ∈ S, ∀ V ∈ Q.powerset, ∀ U ∈ Q.powerset,
        ‖primeDivisorPositive Q hQ D (divisorQuadraticScalar (quadraticInverseResidue M) V)
          (fun _ => (h₀ : ℝ) + θ) Φ R V.toList.prod U s‖ ≤
            Real.exp (-(Q.card : ℝ)) * (Real.sqrt 2) ^ U.card) →
      ∃ i ∈ offWitnessParameters T Q hQ D Φ S, ∀ s ∈ S,
        ‖arithmeticQuadraticCoefficient Q hQ D Φ R 1 M h₀ θ s -
          fixedQuadraticCoefficient T Q hQ D Φ i s‖ ≤ Real.exp (-127 * T) := by
  filter_upwards [eventual_arithmetic_coefficient_grid H Φ hH hΦ,
    eventually_ge_atTop (1 : ℝ)] with T hg hT
  intro Q hQ D M h₀ θ R S hK hcard hlarge hL hM hh₀ hS hθ0 hθ1 hR hRU hmargin hfail
  obtain ⟨j, hj, _, _, _, _, hjδ, he⟩ := hg θ R hθ0 hθ1 hR hRU
  let r := M % (4 * Q.toList.prod)
  let i : QuadraticFamilyIndex := (r, h₀, 1, j)
  have hLpos : 0 < Q.toList.prod := prime_list_prod_pos _ (primeSet_list_prime Q hQ)
  have hr : r < 4 * Q.toList.prod := Nat.mod_lt _ (Nat.mul_pos (by decide) hLpos)
  have hP : (1 : ℝ) ≤ Real.exp (7 * T) := Real.one_le_exp_iff.mpr (by positivity)
  have hP' : ((1 : ℕ) : ℝ) ≤ Real.exp (7 * T) := by simpa only [Nat.cast_one] using hP
  have hPf : (1 : ℕ) ≤ ⌊Real.exp (7 * T)⌋₊ := (Nat.le_floor_iff (Real.exp_nonneg _)).mpr hP'
  have hi : i ∈ quadraticFamilyParameters T Q.toList.prod := by
    apply (mem_quadraticFamilyParameters T Q.toList.prod i).mpr
    exact ⟨hr, hh₀, ⟨le_rfl, hPf⟩, hj⟩
  have hiSmall : i ∈ smallKernelParameters T Q.toList.prod := by
    apply Finset.mem_filter.mpr
    refine ⟨hi, rfl, ?_⟩
    have hh := (le_abs_self (R - quadraticGridScale (Real.exp (-200 * T)) j)).trans hjδ
    change (Q.toList.prod : ℝ) ^ 6 ≤ quadraticGridScale (Real.exp (-200 * T)) j
    linarith
  have he' (s : ℕ) (hs : s ∈ S) := he Q hQ D M h₀ 1 s hcard hlarge hL (by decide) hP'
    (hS s hs).1 (hS s hs).2
  refine ⟨i, Finset.mem_filter.mpr ⟨hiSmall, ?_⟩, ?_⟩
  · intro s hs V hV U hU
    have hclose := (he' s hs).2 V hV U hU
    simp only [primeDivisorMultiples, one_pow, mul_one, Nat.cast_one, inv_one, one_mul] at hclose
    have hgrid := small_witness_failure_survives_grid T Q.card U.card _ _ hT hK hcard
      (hfail s hs V hV U hU) hclose
    change ‖primeDivisorPositive Q hQ D (divisorQuadraticScalar (quadraticInverseResidue r) V)
      (fun _ => (h₀ : ℝ) + quadraticGridPhase (Real.exp (-200 * T)) j)
      Φ (quadraticGridScale (Real.exp (-200 * T)) j) V.toList.prod U s‖ ≤ _
    have ha := quadraticInverseResidue_mod_multiple Q.toList.prod M U
      (primeSet_prod_dvd_of_subset Q U (Finset.mem_powerset.mp hU))
    rw [← primeDivisorPositive_congr_point Q hQ D (divisorQuadraticScalar (quadraticInverseResidue M) V)
      (divisorQuadraticScalar (quadraticInverseResidue r) V) _ Φ _ V.toList.prod U s
      (divisorQuadraticScalar_congr_point (quadraticInverseResidue M) (quadraticInverseResidue r) V U ha)]
    exact hgrid
  · intro s hs
    change ‖arithmeticQuadraticCoefficient Q hQ D Φ R 1 M h₀ θ s -
      arithmeticQuadraticCoefficient Q hQ D Φ (quadraticGridScale (Real.exp (-200 * T)) j)
        1 r h₀ (quadraticGridPhase (Real.exp (-200 * T)) j) s‖ ≤ _
    rw [← arithmeticQuadraticCoefficient_mod Q hQ D Φ _ 1 M h₀ _ s hM]
    exact (he' s hs).1

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/DivisorFrequencyExpansion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap

noncomputable def primeDivisorFrequency (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (U : Finset ℕ) (M N h₀ : ℕ)
    (θ R : ℝ) (Φ : 𝓢(ℝ, ℂ)) : ℂ := by
  classical
  exact if hU : U ⊆ Q then
    let : NeZero U.toList.prod := ⟨(prime_list_prod_pos _
      (primeSet_list_prime U (fun p hp => hQ p (hU hp)))).ne'⟩
    (Real.sqrt (R * U.toList.prod) : ℂ)⁻¹ *
      ∑ u ∈ Finset.Icc 1 N, (realJacobi u M : ℂ) *
        quadraticFrequencyTerm (densityFourier (densityCRTList U.toList
          (primeSet_list_prime U (fun p hp => hQ p (hU hp)))
          (primeSet_list_coprime U (fun p hp => hQ p (hU hp))) D).value)
          (quadraticInverseResidue M U) ((h₀ : ℝ) + θ) Φ R u
  else 0

theorem primeDivisorMultiples_eq_original (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (U V : Finset ℕ) (hU : U ⊆ Q)
    (M h₀ s P : ℕ) (θ R : ℝ) (Φ : 𝓢(ℝ, ℂ)) (hR : 0 < R)
    (hV : 0 < V.toList.prod) (hP : 0 < P) :
    let : NeZero U.toList.prod := ⟨(prime_list_prod_pos _
      (primeSet_list_prime U (fun p hp => hQ p (hU hp)))).ne'⟩
    primeDivisorMultiples Q hQ D (divisorQuadraticScalar (quadraticInverseResidue M) V)
      (fun _ => (h₀ : ℝ) + θ) Φ R V.toList.prod P U s =
      positiveQuadraticMultiples (densityFourier (densityCRTList U.toList
        (primeSet_list_prime U (fun p hp => hQ p (hU hp)))
        (primeSet_list_coprime U (fun p hp => hQ p (hU hp))) D).value)
        (quadraticInverseResidue M U * (V.toList.prod : ZMod U.toList.prod))
        ((h₀ : ℝ) + θ) Φ R V.toList.prod s P := by
  intro _
  rw [positiveQuadraticMultiples_eq _ _ _ _ _ _ _ _ hP hR.le (by exact_mod_cast hV.le)]
  simp only [primeDivisorMultiples, primeDivisorPositive, dite_eq_left hU, divisorQuadraticScalar]

theorem primeDivisorFrequency_expansion (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (U : Finset ℕ) (hU : U ⊆ Q)
    (M N h₀ : ℕ) [NeZero M] (θ R H : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hR : 0 < R) (hH : 0 ≤ H) (hN : 1 ≤ N)
    (hcut : H * R * Q.toList.prod ≤ N) (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    primeDivisorFrequency Q hQ D U M N h₀ θ R Φ =
      ∑ P ∈ M.divisors, (ArithmeticFunction.moebius P : ℂ) *
        ∑ s ∈ squarefreeKernelSupport Q.toList.prod N,
          ((realJacobi s M : ℂ) * (Real.sqrt (s : ℝ) : ℂ)⁻¹) *
          ∑ V ∈ Q.powerset,
            ((realJacobi V.toList.prod M : ℂ) * (Real.sqrt (V.toList.prod : ℝ) : ℂ)⁻¹) *
            primeDivisorMultiples Q hQ D (divisorQuadraticScalar (quadraticInverseResidue M) V)
              (fun _ => (h₀ : ℝ) + θ) Φ R V.toList.prod P U s := by
  let : NeZero U.toList.prod := ⟨(prime_list_prod_pos _
    (primeSet_list_prime U (fun p hp => hQ p (hU hp)))).ne'⟩
  have hcutU : H * R * U.toList.prod ≤ N := by
    exact (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (primeSet_prod_le_of_subset Q U hQ hU)) (mul_nonneg hH hR.le)).trans hcut
  have he := quadratic_frequency_expansion Q.toList.prod N (primeSet_modulus_squarefree Q hQ)
    (NeZero.pos M) (jacobiComplex M) (jacobiComplex_isQuadratic M)
    (densityFourier (densityCRTList U.toList (primeSet_list_prime U (fun p hp => hQ p (hU hp)))
      (primeSet_list_coprime U (fun p hp => hQ p (hU hp))) D).value)
    (quadraticInverseResidue M U) ((h₀ : ℝ) + θ) R H Φ hR hH hN hcutU hΦ
  simp only [jacobiComplex_natCast] at he
  simp only [primeDivisorFrequency, dite_eq_left hU]
  rw [he]
  apply Finset.sum_congr rfl
  intro P hP
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  congr 1
  rw [sum_primeSet_divisors Q hQ]
  apply Finset.sum_congr rfl
  intro V hV
  congr 1
  exact (primeDivisorMultiples_eq_original Q hQ D U V hU M h₀ s P θ R Φ hR
    (prime_list_prod_pos _ (primeSet_list_prime V (fun p hp => hQ p ((Finset.mem_powerset.mp hV) hp))))
    (Nat.pos_of_mem_divisors hP)).symm

end Ostmann

end OAI

end
