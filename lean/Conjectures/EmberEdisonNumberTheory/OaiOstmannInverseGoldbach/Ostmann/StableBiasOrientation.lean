import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticInverse
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseCoverageContradiction
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteLogBlockMass

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/EffectiveQuadraticInverse.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators


theorem effective_quadratic_inverse (α β ρ : ℝ) (N : ℕ)
    (hN : 0 < N) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hscale : 512 * (1 + 2 * Real.log (N : ℝ)) ≤ ρ * N)
    (hlarge : ρ * (N : ℝ) ^ 2 ≤
      ‖∑ j ∈ Finset.range N, realQuadraticPhase α β j‖ ^ 2) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ 1024 / ρ ∧
      |(q : ℝ) * α - (round ((q : ℝ) * α) : ℤ)| ≤
        1024 * (1 + 2 * Real.log (N : ℝ)) / (ρ * (N : ℝ) ^ 2) := by
  let B := 1 + 2 * Real.log (N : ℝ)
  let R := ρ * (N : ℝ) ^ 2 / (1024 * B)
  let Q : ℕ := ⌊R⌋₊
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hBp : 0 < B := by linarith
  have hN512 : (512 : ℝ) ≤ N := by
    have hm := mul_le_mul_of_nonneg_right hρ1 hNp.le
    dsimp [B] at hB
    linarith
  have hR1 : 1 ≤ R := by
    apply (le_div_iff₀ (show 0 < 1024 * B by positivity)).mpr
    have hm := mul_le_mul_of_nonneg_right hscale hNp.le
    have hb : 0 ≤ B * ((N : ℝ) - 2) :=
      mul_nonneg hBp.le (by linarith)
    dsimp [B] at hb ⊢
    nlinarith
  have hQ : 0 < Q := by
    have hh : 1 ≤ Q := Nat.le_floor (by simpa only [Nat.cast_one] using hR1)
    omega
  have hQle : (Q : ℝ) ≤ R := Nat.floor_le (by positivity)
  have hRle : R ≤ (N : ℝ) ^ 2 := by
    apply (div_le_iff₀ (show 0 < 1024 * B by positivity)).mpr
    have hm := mul_le_mul_of_nonneg_right hρ1 (sq_nonneg (N : ℝ))
    have hb := mul_le_mul_of_nonneg_right hB (sq_nonneg (N : ℝ))
    nlinarith
  have hQp : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hlogQ : 1 + Real.log (Q : ℝ) ≤ B := by
    have hh := Real.log_le_log hQp (hQle.trans hRle)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    dsimp [B]
    linarith
  have hQR : 512 * (Q : ℝ) * B ≤ ρ * (N : ℝ) ^ 2 := by
    have hh := (le_div_iff₀ (show 0 < 1024 * B by positivity)).mp hQle
    nlinarith
  obtain ⟨q, hq, hqsize, hqapprox⟩ := quadratic_inverse_approximation α β ρ B N Q
    hN hQ hρ hB hlogQ hscale hQR hlarge
  refine ⟨q, hq, hqsize, hqapprox.trans ?_⟩
  have hRupper : R ≤ (Q : ℝ) + 1 := (Nat.lt_floor_add_one R).le
  have hRp : 0 < R := by positivity
  calc
    1 / ((Q : ℝ) + 1) ≤ 1 / R := one_div_le_one_div_of_le hRp hRupper
    _ = _ := by dsimp [R, B]; field_simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/WeightedQuadraticInverse.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators


theorem weighted_quadratic_inverse (w : ℕ → ℂ) (α β δ : ℝ) (N : ℕ)
    (hN : 0 < N) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hscale : 512 * (1 + 2 * Real.log (N : ℝ)) ≤ δ ^ 3 * N)
    (hlarge : discreteVariation w N * (δ * N) <
      ‖∑ j ∈ Finset.range N, w j * realQuadraticPhase α β j‖) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ 1024 / δ ^ 2 ∧
      |(q : ℝ) * α - (round ((q : ℝ) * α) : ℤ)| ≤
        1024 * (1 + 2 * Real.log (N : ℝ)) / (δ ^ 4 * (N : ℝ) ^ 2) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨n, hn, hnN, hsum⟩ := exists_large_prefix_of_weighted_sum w
    (realQuadraticPhase α β) N (δ * N) (by positivity) hlarge
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have hnNR : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hnorm : ‖∑ j ∈ Finset.range n, realQuadraticPhase α β j‖ ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ j ∈ Finset.range n, ‖realQuadraticPhase α β j‖ := norm_sum_le _ _
      _ = n := by simp [realQuadraticPhase]
  have hδN : δ * N ≤ (n : ℝ) := (hsum.trans_le hnorm).le
  have hlog : Real.log (n : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log hnp hnNR
  have hnscale : 512 * (1 + 2 * Real.log (n : ℝ)) ≤ δ ^ 2 * n := by
    have hh := mul_le_mul_of_nonneg_left hδN (sq_nonneg δ)
    nlinarith
  have hlarge' : δ ^ 2 * (n : ℝ) ^ 2 ≤ ‖∑ j ∈ Finset.range n, realQuadraticPhase α β j‖ ^ 2 := by
    have hh : δ * (n : ℝ) ≤ ‖∑ j ∈ Finset.range n, realQuadraticPhase α β j‖ := by
      have ht := mul_le_mul_of_nonneg_left hnNR hδ.le
      linarith
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ δ * (n : ℝ)) hh 2
    nlinarith
  obtain ⟨q, hq, hqsize, hqapprox⟩ := effective_quadratic_inverse α β (δ ^ 2) n hn
    (sq_pos_of_pos hδ) (by nlinarith) hnscale hlarge'
  refine ⟨q, hq, hqsize, hqapprox.trans ?_⟩
  have hden : δ ^ 4 * (N : ℝ) ^ 2 ≤ δ ^ 2 * (n : ℝ) ^ 2 := by
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ δ * (N : ℝ)) hδN 2
    have hh := mul_le_mul_of_nonneg_left hs (sq_nonneg δ)
    nlinarith
  have hB : 0 ≤ 1024 * (1 + 2 * Real.log (N : ℝ)) := by
    have hl : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    positivity
  calc
    _ ≤ 1024 * (1 + 2 * Real.log (N : ℝ)) / (δ ^ 2 * (n : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left hB (by positivity) hden

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/StableBiasOrientation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem stable_prime_bias_orientations (P : Finset ℕ) (S T : ℕ → Finset ℕ)
    (μ ν f : ℕ → ℕ → ℝ) (δ : ℝ) (hδ : 0 < δ) (hδU : δ ≤ 1)
    (hS : ∀ p ∈ P, (S p).Nonempty) (hT : ∀ p ∈ P, (T p).Nonempty)
    (hcard : ∀ p ∈ P, (S p).card + (T p).card = p)
    (hfS : ∀ p ∈ P, ∀ r ∈ S p, |f p r| ≤ 1)
    (hfT : ∀ p ∈ P, ∀ r ∈ T p, |f p r| ≤ 1)
    (hsum : ∀ p ∈ P, (∑ r ∈ S p, f p r) + (∑ r ∈ T p, f p r) = 0)
    (hbias : ∀ p ∈ P, δ ≤ |residueTestMean (S p) (f p)|) :
    ∃ ε : ℕ → ℝ, ∀ p ∈ stableBiasPrimes P S T μ ν δ,
      (ε p = 1 ∨ ε p = -1) ∧
      δ / 4 ≤ ε p * (∑ r ∈ S p, μ p r * f p r) ∧
      δ / 4 ≤ -(ε p) * (∑ r ∈ T p, ν p r * f p r) := by
  let R := stableBiasPrimes P S T μ ν δ
  have hpoint (p : ℕ) (hp : p ∈ R) : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      δ / 4 ≤ e * (∑ r ∈ S p, μ p r * f p r) ∧
      δ / 4 ≤ -e * (∑ r ∈ T p, ν p r * f p r) := by
    have hpP := (Finset.mem_filter.mp hp).1
    have hstable := stableBiasPrimes_pointwise P S T μ ν f f δ hδ.le hδU hS hT hcard hfS hfT p hp
    have hc : (0 : ℝ) < (T p).card := by exact_mod_cast (hT p hpP).card_pos
    have hsplit : ((S p).card : ℝ) + (T p).card = p := by exact_mod_cast hcard p hpP
    have hratio : (1 / 2 : ℝ) ≤ ((S p).card : ℝ) / (T p).card := by
      apply (le_div_iff₀ hc).mpr
      linarith [hstable.1]
    apply exists_opposite_bias_orientation (residueTestMean (S p) (f p))
      (residueTestMean (T p) (f p)) _ _ (((S p).card : ℝ) / (T p).card) δ
      hδ hratio (hbias p hpP) (paired_test_means (S p) (T p) (f p) (hS p hpP) (hT p hpP) (hsum p hpP))
      hstable.2.2.1 hstable.2.2.2
  let ε : ℕ → ℝ := fun p => if hp : p ∈ R then Classical.choose (hpoint p hp) else 1
  refine ⟨ε, ?_⟩
  intro p hp
  have hpR : p ∈ R := hp
  simpa [ε, hpR] using Classical.choose_spec (hpoint p hpR)

end Ostmann

end OAI

end
