import Mathlib.Tactic.Linarith
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CommonCenterLiftBounds
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.StableBiasOrientation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterFullPrimeCells
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DivisorFrequencyExpansion

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/RationalApproximationLift.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

def approximationLift (a M : ℕ) (t b : ℤ) : ℤ := (a : ℤ) * t - b * M

theorem approximationLift_congruence (a M p : ℕ) (t b tp : ℤ)
    (hpM : p ∣ M) (ht : (p : ℤ) ∣ t - tp) :
    (p : ℤ) ∣ approximationLift a M t b - (a : ℤ) * tp := by
  have hpM' : (p : ℤ) ∣ (M : ℤ) := by exact_mod_cast hpM
  have h := dvd_sub (dvd_mul_of_dvd_right ht (a : ℤ)) (dvd_mul_of_dvd_right hpM' b)
  have heq : approximationLift a M t b - (a : ℤ) * tp =
      (a : ℤ) * (t - tp) - b * M := by
    unfold approximationLift
    ring
  rw [heq]
  exact h

theorem approximationLift_abs_bound (a M : ℕ) (hM : 0 < M) (t b : ℤ)
    (δ : ℝ) (happrox : |(a : ℝ) * ((t : ℝ) / M) - b| ≤ δ) :
    |(approximationLift a M t b : ℝ)| ≤ (M : ℝ) * δ := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have heq : (approximationLift a M t b : ℝ) =
      (M : ℝ) * ((a : ℝ) * ((t : ℝ) / M) - b) := by
    dsimp [approximationLift]
    push_cast
    field_simp
  rw [heq, abs_mul, abs_of_pos hM0]
  exact mul_le_mul_of_nonneg_left happrox hM0.le


theorem approximationLift_tuple (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    {k : ℕ} (e : Fin k ↪ P) (a H : ℕ) (tM b : ℤ) (t : ℕ → ℤ)
    (δ : ℝ)
    (happrox : |(a : ℝ) * ((tM : ℝ) / primeTupleProduct P e) - b| ≤ δ)
    (hsize : (primeTupleProduct P e : ℝ) * δ ≤ H)
    (ht : ∀ i, ((e i).1 : ℤ) ∣ tM - t (e i).1) :
    ∃ n ∈ Finset.Ico (-(H : ℤ)) (H + 1),
      ∀ i, ((e i).1 : ℤ) ∣ n - (a : ℤ) * t (e i).1 := by
  classical
  let n := approximationLift a (primeTupleProduct P e) tM b
  have hn : |n| ≤ (H : ℤ) := by
    have h := (approximationLift_abs_bound a (primeTupleProduct P e)
      (primeTupleProduct_pos P hprime e) tM b δ happrox).trans hsize
    exact_mod_cast h
  refine ⟨n, Finset.mem_Ico.mpr ?_, ?_⟩
  · obtain ⟨hlo, hhi⟩ := abs_le.mp hn
    constructor <;> omega
  · intro i
    apply approximationLift_congruence a (primeTupleProduct P e) (e i).1 tM b (t (e i).1)
    · exact Finset.dvd_prod_of_mem (fun j : Fin k => (e j).1) (Finset.mem_univ i)
    · exact ht i

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/WeightedQuadraticLift.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators


theorem weighted_quadratic_phase_witness (w : ℕ → ℂ) (β δ : ℝ)
    (N c Amax : ℕ) (θ : ℝ) (hN : 0 < N) (hc : 0 < c)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hscale : 512 * (1 + 2 * Real.log (N : ℝ)) ≤ δ ^ 3 * N)
    (hlarge : discreteVariation w N * (δ * N) <
      ‖∑ j ∈ Finset.range N, w j * realQuadraticPhase ((c : ℝ) * θ) β j‖)
    (hA : 1024 * (c : ℝ) / δ ^ 2 ≤ Amax) :
    ∃ a ∈ Finset.Icc 1 Amax, ∃ b : ℤ,
      |(a : ℝ) * θ - b| ≤
        1024 * (1 + 2 * Real.log (N : ℝ)) / (δ ^ 4 * (N : ℝ) ^ 2) := by
  obtain ⟨q, hq, hqbound, happrox⟩ := weighted_quadratic_inverse w ((c : ℝ) * θ) β δ N
    hN hδ hδ1 hscale hlarge
  let a := q * c
  have ha : 0 < a := Nat.mul_pos hq hc
  have habound : (a : ℝ) ≤ Amax := by
    have hh := mul_le_mul_of_nonneg_right hqbound (Nat.cast_nonneg c : (0 : ℝ) ≤ c)
    have heq : (1024 / δ ^ 2) * (c : ℝ) = 1024 * c / δ ^ 2 := by ring
    rw [heq] at hh
    exact (show (a : ℝ) ≤ 1024 * c / δ ^ 2 by exact_mod_cast hh).trans hA
  refine ⟨a, Finset.mem_Icc.mpr ⟨ha, by exact_mod_cast habound⟩,
    round ((q : ℝ) * ((c : ℝ) * θ)), ?_⟩
  convert happrox using 1
  congr 2
  dsimp [a]
  push_cast
  ring


theorem weighted_quadratic_tuple_lift (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    {k : ℕ} (e : Fin k ↪ P) (w : ℕ → ℂ) (β δ : ℝ)
    (N c Amax H : ℕ) (tM : ℤ) (t : ℕ → ℤ)
    (hN : 0 < N) (hc : 0 < c) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hscale : 512 * (1 + 2 * Real.log (N : ℝ)) ≤ δ ^ 3 * N)
    (hlarge : discreteVariation w N * (δ * N) <
      ‖∑ j ∈ Finset.range N, w j *
        realQuadraticPhase ((c : ℝ) * ((tM : ℝ) / primeTupleProduct P e)) β j‖)
    (hA : 1024 * (c : ℝ) / δ ^ 2 ≤ Amax)
    (hH : (primeTupleProduct P e : ℝ) *
      (1024 * (1 + 2 * Real.log (N : ℝ)) / (δ ^ 4 * (N : ℝ) ^ 2)) ≤ H)
    (ht : ∀ i, ((e i).1 : ℤ) ∣ tM - t (e i).1) :
    ∃ a ∈ Finset.Icc 1 Amax, ∃ n ∈ Finset.Ico (-(H : ℤ)) (H + 1),
      ∀ i, ((e i).1 : ℤ) ∣ n - (a : ℤ) * t (e i).1 := by
  obtain ⟨a, ha, b, hab⟩ := weighted_quadratic_phase_witness w β δ N c Amax
    ((tM : ℝ) / primeTupleProduct P e) hN hc hδ hδ1 hscale hlarge hA
  obtain ⟨n, hn, hnt⟩ := approximationLift_tuple P hprime e a H tM b t _ hab hH ht
  exact ⟨a, ha, n, hn, hnt⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/UniformPrimeProductMoment.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators


theorem eventual_uniform_prime_product_moment (hB : PublishedBonamiBound)
    (C ε : ℝ) (hC : 1 ≤ C) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ {I : Type*} [Fintype I]
      (P S R : Finset ℕ) (U Z k l : ℕ),
      (∀ s ∈ S, Squarefree s) → (∀ s ∈ S, s.primeFactors ⊆ R) →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, Odd p) →
      (∀ s ∈ S, s ≤ U) → (∀ p ∈ P, p ≤ Z) →
      1 ≤ Z → Real.exp T ≤ C * T * P.card → (Z : ℝ) ≤ Real.exp (T + 1) →
      1 ≤ k → 2 * k ^ 2 ≤ P.card →
      T ^ (3 / 5 : ℝ) / 2 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      1 ≤ l → T ^ (1 / 1000000 : ℝ) / 2 ≤ l → (l : ℝ) ≤ T ^ (1 / 1000000 : ℝ) →
      (Fintype.card I : ℝ) ≤ Real.exp (C * T) → (U : ℝ) ≤ Real.exp (C * T) →
      ∀ (b : I → S → ℂ) (pick : ℕ → I) (E A : ℝ),
      0 ≤ E → 0 ≤ A → A ≤ Real.exp (C * T) →
      (∀ i, (∑ s : S, ((2 * l : ℕ) : ℝ) ^ s.val.primeFactors.card * ‖b i s‖ ^ 2) ≤ E) →
      (∀ i, (∑ s : S, ‖b i s‖) ≤ A) →
      (P.card.choose k : ℝ)⁻¹ *
        (∑ m ∈ primeSubsetProducts P k,
          ‖∑ s : S, b (pick m) s * (realJacobi s.val m : ℂ)‖ ^ (2 * l)) ≤
        (Real.exp (ε * T ^ (9999999 / 10000000 : ℝ)) * Real.sqrt E +
          Real.exp (-10 * T)) ^ (2 * l) := by
  filter_upwards [eventual_prime_moment_factors C ε hC hε] with T hfactor
  intro I _ P S R U Z k l hS hR hP hodd hU hZ hZ1 hpop hZU hk hsize hkL hkU
    hl hlL hlU hI hUU b pick E A hE hA hAA henergy hmass
  have hJ : 0 < P.card := by nlinarith
  obtain ⟨hsquare, hnonsquare⟩ := hfactor P.card Z k l (Fintype.card I) U A
    hJ hZ1 hpop hZU hkL hkU hl hlL hlU hI hUU hA hAA
  have henergy' (i : I) :
      (∑ s : S, ((2 * l - 1 : ℕ) : ℝ) ^ s.val.primeFactors.card * ‖b i s‖ ^ 2) ≤ E := by
    apply le_trans (Finset.sum_le_sum (fun s _ => ?_)) (henergy i)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le (2 * l) 1)) _)
      (sq_nonneg _)
  exact prime_product_family_norm_transfer hB P S R hS hR hP hodd U Z k l hU hZ
    (by omega) hk hsize b pick E A _ _ hE (Real.exp_nonneg _) (Real.exp_nonneg _)
    henergy' hmass hsquare hnonsquare

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/FixedCoefficientMoment.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators SchwartzMap

theorem eventual_fixed_coefficient_moment (hB : PublishedBonamiBound)
    (Cpop : ℝ) (hCpop : 500 ≤ Cpop)
    (H η : ℝ) (Φ : 𝓢(ℝ, ℂ)) (hH : 0 ≤ H) (hη : 0 < η)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (D : ∀ p : ℕ, Finset (ZMod p)) (J : Finset QuadraticFamilyIndex)
      (P S R : Finset ℕ) (U Z k l : ℕ) (α : ℝ),
      J ⊆ quadraticFamilyParameters T Q.toList.prod →
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      (Q.card : ℝ) ≤ T → (∀ p ∈ Q, 1000000 ≤ p) →
      (Q.toList.prod : ℝ) ≤ Real.exp (T / 25) →
      (∀ s ∈ S, Squarefree s) → (∀ s ∈ S, s.primeFactors ⊆ R) →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, Odd p) →
      (∀ s ∈ S, s ≤ U) → (∀ p ∈ P, p ≤ Z) → (S.card : ℝ) ≤ Real.exp (14 * T) →
      1 ≤ Z → Real.exp T ≤ Cpop * T * P.card → (Z : ℝ) ≤ Real.exp (T + 1) →
      1 ≤ k → 2 * k ^ 2 ≤ P.card →
      T ^ (3 / 5 : ℝ) / 2 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      1 ≤ l → T ^ (1 / 1000000 : ℝ) / 2 ≤ l → (l : ℝ) ≤ T ^ (1 / 1000000 : ℝ) →
      (U : ℝ) ≤ Real.exp (500 * T) →
      (∀ i ∈ J, Real.sqrt (∑ s ∈ S, (((2 * l : ℕ) : ℝ) ^ s.primeFactors.card / (s : ℝ)) *
        ‖fixedQuadraticCoefficient T Q hQ D Φ i s‖ ^ 2) ≤ Real.exp (α * Q.card)) →
      ∀ pick : ℕ → J,
      (P.card.choose k : ℝ)⁻¹ *
        (∑ m ∈ primeSubsetProducts P k,
          ‖∑ s : S, rootNormalizedCoefficient (fixedQuadraticCoefficient T Q hQ D Φ (pick m)) s *
            (realJacobi s.val m : ℂ)‖ ^ (2 * l)) ≤
        (Real.exp ((α + η) * Q.card) + Real.exp (-10 * T)) ^ (2 * l) := by
  filter_upwards [eventual_uniform_prime_product_moment hB Cpop (η / 1000)
      (by linarith) (by positivity),
    eventual_quadraticFamilyParameters_card,
    eventual_fixed_quadratic_family_mass H Φ hH hΦ,
    eventually_ge_atTop (0 : ℝ)] with T hm hcard hmass hT
  intro Q hQ D J P S R U Z k l α hJ hK hQT hlarge hL hS hSR hP hodd hSU hPZ hScard
    hZ hpop hZU hk hsize hkL hkU hl hlL hlU hU hnorm pick
  have hJcard : (Fintype.card J : ℝ) ≤ Real.exp (Cpop * T) := by
    have hc : (J.card : ℝ) ≤ ((quadraticFamilyParameters T Q.toList.prod).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hJ)
    rw [Fintype.card_coe]
    exact (hc.trans (hcard Q.toList.prod hL)).trans (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hCpop) hT]))
  have hSpos : ∀ s ∈ S, 0 < s := fun s hs => Nat.pos_of_ne_zero (hS s hs).ne_zero
  have hmass' (i : J) : (∑ s : S,
      ‖rootNormalizedCoefficient (fixedQuadraticCoefficient T Q hQ D Φ i) s‖) ≤ Real.exp (16 * T) :=
    hmass Q hQ D S hQT hlarge hL hSpos hScard i (hJ i.property)
  have he (i : J) :
      (∑ s : S, ((2 * l : ℕ) : ℝ) ^ s.val.primeFactors.card *
        ‖rootNormalizedCoefficient (fixedQuadraticCoefficient T Q hQ D Φ i) s‖ ^ 2) ≤
        Real.exp (2 * (α * Q.card)) := by
    rw [rootNormalizedCoefficient_energy]
    have hh := (Real.sqrt_le_iff.mp (hnorm i i.property)).2
    simpa only [← Real.exp_nat_mul, Nat.cast_ofNat] using hh
  have hh := hm P S R U Z k l hS hSR hP hodd hSU hPZ hZ hpop hZU hk hsize hkL hkU hl
    hlL hlU hJcard (hU.trans (Real.exp_le_exp.mpr (by nlinarith))) (fun i s => rootNormalizedCoefficient (fixedQuadraticCoefficient T Q hQ D Φ i) s)
    pick (Real.exp (2 * (α * Q.card))) (Real.exp (16 * T)) (Real.exp_nonneg _) (Real.exp_nonneg _)
    (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hCpop) hT])) he hmass'
  apply hh.trans
  apply pow_le_pow_left₀ (by positivity)
  apply add_le_add_left
  rw [← Real.exp_half, show 2 * (α * Q.card) / 2 = α * Q.card by ring, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hkη := mul_le_mul_of_nonneg_left hK hη.le
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/LargeKernelFamily.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators SchwartzMap

noncomputable def principalQuadraticParameters (T : ℝ) (L : ℕ) : Finset QuadraticFamilyIndex :=
  (quadraticFamilyParameters T L).filter (fun i => i.2.2.1 = 1)

theorem principalQuadraticParameters_subset (T : ℝ) (L : ℕ) :
    principalQuadraticParameters T L ⊆ quadraticFamilyParameters T L := Finset.filter_subset _ _

theorem eventual_large_kernel_family_norm (C₀ H ε : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hC₀ : 0 ≤ C₀) (hH : 0 ≤ H) (hε : 0 < ε)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (M : ℕ) (S : Finset ℕ) (u : ℝ),
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      (∀ p ∈ Q, 1000000 ≤ p) → (M : ℝ) ≤ Real.exp (C₀ * T) →
      (∀ s ∈ S, Squarefree s) →
      (∀ s ∈ S, 4 * Q.toList.prod ^ 2 ≤ s ∧ s ≤ M) →
      (∀ s ∈ S, Q.toList.prod.Coprime s) →
      2 ≤ u → u ≤ 2 * T ^ (1 / 1000000 : ℝ) →
      ∀ (D : ∀ p : ℕ, Finset (ZMod p)) (i : QuadraticFamilyIndex),
      i ∈ principalQuadraticParameters T Q.toList.prod →
      Real.sqrt (∑ s ∈ S, (u ^ s.primeFactors.card / (s : ℝ)) *
        ‖fixedQuadraticCoefficient T Q hQ D Φ i s‖ ^ 2) ≤
        Real.exp ((7 / 1000 + ε) * Q.card) := by
  filter_upwards [eventual_full_large_kernel_norm C₀ H ε Φ hC₀ hH hε hΦ] with T hn
  intro Q hQ M S u hK hlarge hM hS hrange hcop hu huU D i hi
  have hp := (Finset.mem_filter.mp hi).2
  have hgrid : 0 < quadraticGridScale (Real.exp (-200 * T)) i.2.2.2 := by
    unfold quadraticGridScale
    positivity
  simp only [fixedQuadraticCoefficient, arithmeticQuadraticCoefficient, hp]
  exact hn Q hQ M S u hK hlarge hM hS hrange hcop hu huU D _ _ _ _ _
    hgrid
    (fun U _ => quadraticSymbolCoefficient_norm_le _ U)
    (fun V _ => quadraticDivisorSymbol_norm_le _ V)

theorem eventual_large_kernel_prime_moment (hB : PublishedBonamiBound)
    (Cpop : ℝ) (hCpop : 500 ≤ Cpop)
    (H : ℝ) (Φ : 𝓢(ℝ, ℂ)) (hH : 0 ≤ H)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (D : ∀ p : ℕ, Finset (ZMod p)) (P S R : Finset ℕ) (U Z k l : ℕ),
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      (Q.card : ℝ) ≤ T → (∀ p ∈ Q, 1000000 ≤ p) →
      (Q.toList.prod : ℝ) ≤ Real.exp (T / 25) →
      (∀ s ∈ S, Squarefree s) → (∀ s ∈ S, s.primeFactors ⊆ R) →
      (∀ s ∈ S, 4 * Q.toList.prod ^ 2 ≤ s ∧ Q.toList.prod.Coprime s) →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, Odd p) →
      (∀ s ∈ S, s ≤ U) → (∀ p ∈ P, p ≤ Z) → (S.card : ℝ) ≤ Real.exp (14 * T) →
      1 ≤ Z → Real.exp T ≤ Cpop * T * P.card → (Z : ℝ) ≤ Real.exp (T + 1) →
      1 ≤ k → 2 * k ^ 2 ≤ P.card →
      T ^ (3 / 5 : ℝ) / 2 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      1 ≤ l → T ^ (1 / 1000000 : ℝ) / 2 ≤ l → (l : ℝ) ≤ T ^ (1 / 1000000 : ℝ) →
      (U : ℝ) ≤ Real.exp (14 * T) →
      ∀ pick : ℕ → principalQuadraticParameters T Q.toList.prod,
      (P.card.choose k : ℝ)⁻¹ *
        (∑ m ∈ primeSubsetProducts P k,
          ‖∑ s : S, rootNormalizedCoefficient (fixedQuadraticCoefficient T Q hQ D Φ (pick m)) s *
            (realJacobi s.val m : ℂ)‖ ^ (2 * l)) ≤
        (Real.exp ((9 / 1000 : ℝ) * Q.card) + Real.exp (-10 * T)) ^ (2 * l) := by
  filter_upwards [eventual_fixed_coefficient_moment hB Cpop hCpop H (1 / 1000) Φ hH (by norm_num) hΦ,
    eventual_large_kernel_family_norm 14 H (1 / 1000) Φ (by norm_num) hH (by norm_num) hΦ,
    eventually_ge_atTop (0 : ℝ)] with T hm hn hT
  intro Q hQ D P S R U Z k l hK hQT hlarge hL hS hSR hrange hP hodd hSU hPZ hScard
    hZ hpop hZU hk hsize hkL hkU hl hlL hlU hU pick
  have hU500 : (U : ℝ) ≤ Real.exp (500 * T) :=
    hU.trans (Real.exp_le_exp.mpr (by linarith))
  have huU : ((2 * l : ℕ) : ℝ) ≤ 2 * T ^ (1 / 1000000 : ℝ) := by push_cast; linarith
  have he (i : QuadraticFamilyIndex) (hi : i ∈ principalQuadraticParameters T Q.toList.prod) :
      Real.sqrt (∑ s ∈ S, (((2 * l : ℕ) : ℝ) ^ s.primeFactors.card / (s : ℝ)) *
        ‖fixedQuadraticCoefficient T Q hQ D Φ i s‖ ^ 2) ≤ Real.exp ((8 / 1000 : ℝ) * Q.card) := by
    have hh := hn Q hQ U S ((2 * l : ℕ) : ℝ) hK hlarge hU hS
      (fun s hs => ⟨(hrange s hs).1, hSU s hs⟩) (fun s hs => (hrange s hs).2)
      (by exact_mod_cast (show 2 ≤ 2 * l by omega)) huU D i hi
    norm_num only at hh ⊢
    exact hh
  have hh := hm Q hQ D (principalQuadraticParameters T Q.toList.prod) P S R U Z k l (8 / 1000)
    (principalQuadraticParameters_subset _ _) hK hQT hlarge hL hS hSR hP hodd hSU hPZ
    hScard hZ hpop hZU hk hsize hkL hkU hl hlL hlU hU500 he pick
  norm_num only at hh ⊢
  exact hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/OffWitnessMoment.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators SchwartzMap

theorem eventual_off_witness_prime_moment (hB : PublishedBonamiBound)
    (Cpop : ℝ) (hCpop : 500 ≤ Cpop)
    (H : ℝ) (Φ : 𝓢(ℝ, ℂ)) (hH : 0 ≤ H)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (D : ∀ p : ℕ, Finset (ZMod p)) (P S R : Finset ℕ) (U Z k l : ℕ),
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      (Q.card : ℝ) ≤ T → (∀ p ∈ Q, 1000000 ≤ p) →
      (Q.toList.prod : ℝ) ≤ Real.exp (T / 25) →
      (∀ s ∈ S, Squarefree s) → (∀ s ∈ S, s.primeFactors ⊆ R) →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, Odd p) →
      (∀ s ∈ S, s ≤ U) → (∀ p ∈ P, p ≤ Z) → (S.card : ℝ) ≤ Real.exp (14 * T) →
      1 ≤ Z → Real.exp T ≤ Cpop * T * P.card → (Z : ℝ) ≤ Real.exp (T + 1) →
      1 ≤ k → 2 * k ^ 2 ≤ P.card →
      T ^ (3 / 5 : ℝ) / 2 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      1 ≤ l → T ^ (1 / 1000000 : ℝ) / 2 ≤ l → (l : ℝ) ≤ T ^ (1 / 1000000 : ℝ) →
      (U : ℝ) ≤ Real.exp (14 * T) →
      ∀ pick : ℕ → offWitnessParameters T Q hQ D Φ S,
      (P.card.choose k : ℝ)⁻¹ *
        (∑ m ∈ primeSubsetProducts P k,
          ‖∑ s : S, rootNormalizedCoefficient (fixedQuadraticCoefficient T Q hQ D Φ (pick m)) s *
            (realJacobi s.val m : ℂ)‖ ^ (2 * l)) ≤
        (Real.exp ((-797 / 1000 : ℝ) * Q.card) + Real.exp (-10 * T)) ^ (2 * l) := by
  filter_upwards [eventual_fixed_coefficient_moment hB Cpop hCpop H (1 / 1000) Φ hH (by norm_num) hΦ,
    eventual_off_witness_family_norm 14 (1 / 1000) (by norm_num) (by norm_num),
    eventually_ge_atTop (0 : ℝ)] with T hm hn hT
  intro Q hQ D P S R U Z k l hK hQT hlarge hL hS hSR hP hodd hSU hPZ hScard
    hZ hpop hZU hk hsize hkL hkU hl hlL hlU hU pick
  have hsub : offWitnessParameters T Q hQ D Φ S ⊆ quadraticFamilyParameters T Q.toList.prod :=
    fun i hi => smallKernelParameters_subset T Q.toList.prod ((Finset.mem_filter.mp hi).1)
  have hU500 : (U : ℝ) ≤ Real.exp (500 * T) :=
    hU.trans (Real.exp_le_exp.mpr (by linarith))
  have huU : ((2 * l : ℕ) : ℝ) ≤ 2 * T ^ (1 / 1000000 : ℝ) := by
    push_cast
    linarith
  have he (i : QuadraticFamilyIndex) (hi : i ∈ offWitnessParameters T Q hQ D Φ S) :
      Real.sqrt (∑ s ∈ S, (((2 * l : ℕ) : ℝ) ^ s.primeFactors.card / (s : ℝ)) *
        ‖fixedQuadraticCoefficient T Q hQ D Φ i s‖ ^ 2) ≤ Real.exp ((-399 / 500 : ℝ) * Q.card) := by
    have hh := hn Q hQ U S ((2 * l : ℕ) : ℝ) hK hlarge hU
      (fun s hs => ⟨hS s hs, hSU s hs⟩) (Nat.cast_nonneg _) huU D Φ i hi
    norm_num only [show (-799 / 1000 + 1 / 1000 : ℝ) = -399 / 500 by norm_num] at hh
    simpa only [neg_div] using hh
  have hh := hm Q hQ D (offWitnessParameters T Q hQ D Φ S) P S R U Z k l (-399 / 500)
    hsub hK hQT hlarge hL hS hSR hP hodd hSU hPZ hScard hZ hpop hZU hk hsize hkL hkU
    hl hlL hlU hU500 he pick
  norm_num only [show (-399 / 500 + 1 / 1000 : ℝ) = -797 / 1000 by norm_num] at hh
  simpa only [neg_div] using hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/OuterKernelFamily.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators SchwartzMap

noncomputable def outerQuadraticParameters (T : ℝ) (L : ℕ) : Finset QuadraticFamilyIndex :=
  (quadraticFamilyParameters T L).filter (fun i => Real.exp T ≤ (i.2.2.1 : ℝ))

theorem outerQuadraticParameters_subset (T : ℝ) (L : ℕ) :
    outerQuadraticParameters T L ⊆ quadraticFamilyParameters T L := Finset.filter_subset _ _

theorem eventual_outer_kernel_family_norm (C₀ H : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hH : 0 ≤ H) (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (M : ℕ) (S : Finset ℕ) (u : ℝ),
      (Q.card : ℝ) ≤ T ^ (9999999 / 10000000 : ℝ) →
      (∀ p ∈ Q, 1000000 ≤ p) → (M : ℝ) ≤ Real.exp (C₀ * T) →
      (Q.toList.prod : ℝ) ≤ Real.exp (T / 25) →
      (∀ s ∈ S, Squarefree s ∧ s ≤ M) →
      0 ≤ u → u ≤ 2 * T ^ (1 / 1000000 : ℝ) →
      ∀ (D : ∀ p : ℕ, Finset (ZMod p)) (i : QuadraticFamilyIndex),
      i ∈ outerQuadraticParameters T Q.toList.prod →
      Real.sqrt (∑ s ∈ S, (u ^ s.primeFactors.card / (s : ℝ)) *
        ‖fixedQuadraticCoefficient T Q hQ D Φ i s‖ ^ 2) ≤ Real.exp (-4 * T / 5) := by
  filter_upwards [eventual_full_outer_divisor_decay C₀ H Φ hH hΦ] with T hn
  intro Q hQ M S u hK hlarge hM hL hS hu huU D i hi
  have hp := (Finset.mem_filter.mp hi).2
  have hgrid : 0 < quadraticGridScale (Real.exp (-200 * T)) i.2.2.2 := by
    unfold quadraticGridScale
    positivity
  exact hn Q hQ M i.2.2.1 S u hM hK hlarge hL hp hS hu huU D _ _ _ _ _ hgrid
    (fun U _ => quadraticSymbolCoefficient_norm_le _ U)
    (fun V _ => quadraticDivisorSymbol_norm_le _ V)

theorem eventual_outer_kernel_prime_moment (hB : PublishedBonamiBound)
    (Cpop : ℝ) (hCpop : 500 ≤ Cpop)
    (H : ℝ) (Φ : 𝓢(ℝ, ℂ)) (hH : 0 ≤ H)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (D : ∀ p : ℕ, Finset (ZMod p)) (P S R : Finset ℕ) (U Z k l : ℕ),
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      (Q.card : ℝ) ≤ T ^ (9999999 / 10000000 : ℝ) →
      (∀ p ∈ Q, 1000000 ≤ p) → (Q.toList.prod : ℝ) ≤ Real.exp (T / 25) →
      (∀ s ∈ S, Squarefree s) → (∀ s ∈ S, s.primeFactors ⊆ R) →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, Odd p) →
      (∀ s ∈ S, s ≤ U) → (∀ p ∈ P, p ≤ Z) → (S.card : ℝ) ≤ Real.exp (14 * T) →
      1 ≤ Z → Real.exp T ≤ Cpop * T * P.card → (Z : ℝ) ≤ Real.exp (T + 1) →
      1 ≤ k → 2 * k ^ 2 ≤ P.card →
      T ^ (3 / 5 : ℝ) / 2 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      1 ≤ l → T ^ (1 / 1000000 : ℝ) / 2 ≤ l → (l : ℝ) ≤ T ^ (1 / 1000000 : ℝ) →
      (U : ℝ) ≤ Real.exp (14 * T) →
      ∀ pick : ℕ → outerQuadraticParameters T Q.toList.prod,
      (P.card.choose k : ℝ)⁻¹ *
        (∑ m ∈ primeSubsetProducts P k,
          ‖∑ s : S, rootNormalizedCoefficient (fixedQuadraticCoefficient T Q hQ D Φ (pick m)) s *
            (realJacobi s.val m : ℂ)‖ ^ (2 * l)) ≤
        (Real.exp ((-799 / 1000 : ℝ) * Q.card) + Real.exp (-10 * T)) ^ (2 * l) := by
  filter_upwards [eventual_fixed_coefficient_moment hB Cpop hCpop H (1 / 1000) Φ hH (by norm_num) hΦ,
    eventual_outer_kernel_family_norm 14 H Φ hH hΦ,
    eventually_ge_atTop (1 : ℝ)] with T hm hn hT
  intro Q hQ D P S R U Z k l hK hKU hlarge hL hS hSR hP hodd hSU hPZ hScard
    hZ hpop hZU hk hsize hkL hkU hl hlL hlU hU pick
  have hQT : (Q.card : ℝ) ≤ T := hKU.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT
      (show (9999999 / 10000000 : ℝ) ≤ 1 by norm_num))
  have hU500 : (U : ℝ) ≤ Real.exp (500 * T) :=
    hU.trans (Real.exp_le_exp.mpr (by linarith))
  have huU : ((2 * l : ℕ) : ℝ) ≤ 2 * T ^ (1 / 1000000 : ℝ) := by push_cast; linarith
  have he (i : QuadraticFamilyIndex) (hi : i ∈ outerQuadraticParameters T Q.toList.prod) :
      Real.sqrt (∑ s ∈ S, (((2 * l : ℕ) : ℝ) ^ s.primeFactors.card / (s : ℝ)) *
        ‖fixedQuadraticCoefficient T Q hQ D Φ i s‖ ^ 2) ≤ Real.exp ((-4 / 5 : ℝ) * Q.card) := by
    apply (hn Q hQ U S ((2 * l : ℕ) : ℝ) hKU hlarge hU hL
      (fun s hs => ⟨hS s hs, hSU s hs⟩) (Nat.cast_nonneg _) huU D i hi).trans
    apply Real.exp_le_exp.mpr
    linarith
  have hh := hm Q hQ D (outerQuadraticParameters T Q.toList.prod) P S R U Z k l (-4 / 5)
    (outerQuadraticParameters_subset _ _) hK hQT hlarge hL hS hSR hP hodd hSU hPZ
    hScard hZ hpop hZU hk hsize hkL hkU hl hlL hlU hU500 he pick
  norm_num only at hh ⊢
  simpa only [neg_div] using hh

end Ostmann

end OAI

end
