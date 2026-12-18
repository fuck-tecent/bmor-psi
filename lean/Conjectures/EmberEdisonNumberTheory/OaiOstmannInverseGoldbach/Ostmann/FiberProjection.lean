import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterInstances
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuartetCutConjugations
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuartetSpectrumBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteActionAverage

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/PairFourierMass.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

open scoped OAI.Ostmann.CharacterInstances

theorem norm_characterTwist_le {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (χ : MulChar (ZMod p) ℂ) (x : ZMod p) :
    ‖characterTwist g χ x‖ ≤ ‖g x‖ := by
  by_cases hx : x = 0
  · simp [hx, characterTwist, MulChar.map_zero]
  · have hn := norm_mulChar_unit χ (Units.mk0 x hx)
    simp only [characterTwist, norm_mul, Complex.norm_conj, Units.val_mk0] at hn ⊢
    rw [hn, mul_one]

theorem characterTwist_energy_le {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (χ : MulChar (ZMod p) ℂ) :
    (∑ x : ZMod p, ‖characterTwist g χ x‖ ^ 2) ≤ ∑ x : ZMod p, ‖g x‖ ^ 2 := by
  exact Finset.sum_le_sum fun x _ =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_characterTwist_le g χ x) 2

theorem pairAutocorrelation_fourier_formula {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (χ : MulChar (ZMod p) ℂ) (a : ZMod p) :
    additiveFourier (pairAutocorrelation g χ) a =
      (((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ) *
        ‖additiveFourier (characterTwist g χ) a‖ ^ 2 : ℝ) : ℂ) := by
  change additiveFourier (fun d => (p : ℂ) / (Fintype.card (ZMod p)ˣ : ℂ) *
    additiveAutocorrelation (characterTwist g χ) d) a = _
  rw [additiveFourier_const_mul, additiveFourier_autocorrelation]
  push_cast
  rfl

theorem pairAutocorrelation_weight_mass_le {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (χ : MulChar (ZMod p) ℂ)
    (henergy : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ)) :
    (∑ a : ZMod p, (p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ) *
      ‖additiveFourier (characterTwist g χ) a‖ ^ 2) ≤
        (p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ) := by
  rw [← Finset.mul_sum, additiveFourier_parseval]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := (characterTwist_energy_le g χ).trans henergy
  calc
    _ ≤ (p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ) * ((p : ℝ)⁻¹ * p) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)
    _ = _ := by rw [inv_mul_cancel₀ hp, mul_one]

theorem pairAutocorrelation_zero_norm_le {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (χ : MulChar (ZMod p) ℂ)
    (henergy : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ)) :
    ‖pairAutocorrelation g χ 0‖ ≤ (p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ) := by
  exact (norm_at_zero_le_spectrum_mass _ _ (pairAutocorrelation_fourier_formula g χ)
    (fun _ => by positivity)).trans (pairAutocorrelation_weight_mass_le g χ henergy)

theorem fieldPairCoefficientMoment_eq_pairAutocorrelation {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (χ : MulChar (ZMod p) ℂ) (d : ZMod p) (hd : d ≠ 0) :
    fieldPairCoefficientMoment g χ d = ‖pairAutocorrelation g χ d‖ ^ 2 := by
  let du : (ZMod p)ˣ := Units.mk0 d hd
  have he : (fun t : (ZMod p)ˣ => fieldBottomPairValue g d t) = bottomPairValue g du := by
    funext t
    simp only [fieldBottomPairValue, hd, Units.ne_zero, dite_false, Units.mk0_val, du]
  unfold fieldPairCoefficientMoment
  rw [he, bottomPair_mellin_autocorrelation]
  rfl

theorem pairAutocorrelation_point_energy_le {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (χ : MulChar (ZMod p) ℂ)
    (henergy : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ)) (d : ZMod p) :
    ‖pairAutocorrelation g χ d‖ ^ 2 ≤ fieldPairCoefficientMoment g χ d +
      if d = 0 then ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 2 else 0 := by
  by_cases hd : d = 0
  · simp only [hd, fieldPairCoefficientMoment_zero, ite_true, zero_add]
    exact pow_le_pow_left₀ (norm_nonneg _) (pairAutocorrelation_zero_norm_le g χ henergy) 2
  · rw [fieldPairCoefficientMoment_eq_pairAutocorrelation g χ d hd, ite_eq_right hd, add_zero]

theorem pairAutocorrelation_fourier_energy_le {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (χ : MulChar (ZMod p) ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (hflat : MixedFourierBound g ε)
    (henergy : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ)) :
    (∑ a : ZMod p, ‖additiveFourier (pairAutocorrelation g χ) a‖ ^ 2) ≤
      ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 2 * ε ^ 2 := by
  have hauto := autocorrelation_energy_le_fourier_sup (characterTwist g χ) ε hε
    (hflat.characterTwist χ)
  have he := (characterTwist_energy_le g χ).trans henergy
  rw [additiveFourier_parseval]
  have hP (d : ZMod p) : ‖pairAutocorrelation g χ d‖ ^ 2 =
      ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 2 *
        ‖additiveAutocorrelation (characterTwist g χ) d‖ ^ 2 := by
    simp only [pairAutocorrelation, norm_mul, norm_div, Complex.norm_natCast, mul_pow]
  simp_rw [hP]
  rw [← Finset.mul_sum]
  calc
    _ ≤ (p : ℝ)⁻¹ * (((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 2 * (ε ^ 2 * p)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left
        (hauto.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _))) (sq_nonneg _)
    _ = _ := by
      have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      field_simp

theorem pairAutocorrelation_total_point_energy_le {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (hg : g 0 = 0)
    (henergy : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ)) :
    (∑ χ : MulChar (ZMod p) ℂ, ∑ d : ZMod p, ‖pairAutocorrelation g χ d‖ ^ 2) ≤
      2 * (Fintype.card (ZMod p)ˣ : ℝ) *
        ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 2 := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (MulChar (ZMod p) ℂ)))
    (fun χ _ => Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod p)))
      (fun d _ => pairAutocorrelation_point_energy_le g χ henergy d))
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_mulChar_eq_card_units] at h
  have hF : (∑ χ : MulChar (ZMod p) ℂ, ∑ d : ZMod p, fieldPairCoefficientMoment g χ d) =
      ∑ d : ZMod p, fieldPairMoment g d := by
    rw [Finset.sum_comm]
    simp_rw [sum_fieldPairCoefficientMoment]
  rw [hF] at h
  have hU : 0 < (Fintype.card (ZMod p)ˣ : ℝ) := by exact_mod_cast Fintype.card_pos
  have hR := (div_le_iff₀ hU).mp (fieldPairMoment_mean_le g hg henergy)
  nlinarith

theorem pairAutocorrelation_total_fourier_energy_le {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (hg : g 0 = 0)
    (henergy : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ)) :
    (∑ χ : MulChar (ZMod p) ℂ, ∑ a : ZMod p,
      ‖additiveFourier (pairAutocorrelation g χ) a‖ ^ 2) ≤
      2 * ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) := by
  simp_rw [additiveFourier_parseval]
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (pairAutocorrelation_total_point_energy_le g hg henergy)
    (show 0 ≤ (p : ℝ)⁻¹ by positivity)).trans_eq
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hU : (Fintype.card (ZMod p)ˣ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/FiberProjection.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

noncomputable def fiberSum {Ω T : Type*} [Fintype Ω] [DecidableEq T]
    (τ : Ω → T) (f : Ω → ℂ) (t : T) : ℂ :=
  ∑ x ∈ Finset.univ.filter (fun x => τ x = t), f x

theorem complex_correlation_sq_le {Ω : Type*} [Fintype Ω] (f g : Ω → ℂ) :
    ‖∑ x : Ω, f x * conj (g x)‖ ^ 2 ≤
      (∑ x : Ω, ‖f x‖ ^ 2) * ∑ x : Ω, ‖g x‖ ^ 2 := by
  have hn : ‖∑ x : Ω, f x * conj (g x)‖ ≤ ∑ x : Ω, ‖f x‖ * ‖g x‖ := by
    simpa only [norm_mul, Complex.norm_conj] using
      norm_sum_le (Finset.univ : Finset Ω) (fun x => f x * conj (g x))
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x : Ω => ‖f x‖) (fun x => ‖g x‖)
  have hnn : 0 ≤ ∑ x : Ω, ‖f x‖ * ‖g x‖ :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hs

theorem fiberSum_energy_le {Ω T : Type*} [Fintype Ω] [Fintype T] [DecidableEq T]
    (τ : Ω → T) (f : Ω → ℂ) (N : ℕ)
    (hN : ∀ t, (Finset.univ.filter (fun x => τ x = t)).card ≤ N) :
    (∑ t : T, ‖fiberSum τ f t‖ ^ 2) ≤ (N : ℝ) * ∑ x : Ω, ‖f x‖ ^ 2 := by
  have ht (t : T) : ‖fiberSum τ f t‖ ^ 2 ≤
      (N : ℝ) * ∑ x ∈ Finset.univ.filter (fun x => τ x = t), ‖f x‖ ^ 2 := by
    have h := complex_weighted_sum_sq (Finset.univ.filter (fun x => τ x = t))
      (fun _ => 1) f
    simp only [Complex.ofReal_one, one_mul, one_pow, Finset.sum_const, nsmul_eq_mul,
      mul_one] at h
    apply h.trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN t)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc
    _ ≤ ∑ t : T, (N : ℝ) *
        ∑ x ∈ Finset.univ.filter (fun x => τ x = t), ‖f x‖ ^ 2 := Finset.sum_le_sum fun t _ => ht t
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) (fun x => ‖f x‖ ^ 2)

theorem fiberSum_actionAverage {G Ω T : Type*} [Group G] [Fintype G]
    [Fintype Ω] [DecidableEq T] [MulAction G Ω]
    (τ : Ω → T) (hτ : ∀ (g : G) x, τ (g • x) = τ x) (f : Ω → ℂ) (t : T) :
    fiberSum τ (finiteActionAverage (G := G) f) t = fiberSum τ f t := by
  have h := finiteActionAverage_correlation (G := G) f
    (fun x => if τ x = t then 1 else 0) (by intro g x; rw [hτ])
  simpa only [apply_ite, map_one, map_zero, mul_ite, mul_one, mul_zero,
    fiberSum, Finset.sum_filter] using h

theorem pairedFiber_correlation_sq_le {G Ω T : Type*} [Group G] [Fintype G]
    [Fintype Ω] [Fintype T] [DecidableEq T] [MulAction G Ω]
    (τ : Ω → T) (hτ : ∀ (g : G) x, τ (g • x) = τ x)
    (f g : Ω → ℂ) (N : ℕ)
    (hN : ∀ t, (Finset.univ.filter (fun x => τ x = t)).card ≤ N) :
    ‖∑ t : T, fiberSum τ f t * conj (fiberSum τ g t)‖ ^ 2 ≤
      (N : ℝ) ^ 2 * (∑ x : Ω, ‖finiteActionAverage (G := G) f x‖ ^ 2) *
        ∑ x : Ω, ‖g x‖ ^ 2 := by
  have hF := fiberSum_energy_le τ (finiteActionAverage (G := G) f) N hN
  have hG := fiberSum_energy_le τ g N hN
  have h := complex_correlation_sq_le
    (fiberSum τ (finiteActionAverage (G := G) f)) (fiberSum τ g)
  simp_rw [fiberSum_actionAverage τ hτ f] at h hF
  apply h.trans
  have hb := mul_le_mul hF hG (by positivity) (by positivity)
  convert hb using 1
  ring

theorem pairedFiber_correlation_eq {Ω T : Type*} [Fintype Ω] [Fintype T] [DecidableEq T]
    (τ : Ω → T) (f g : Ω → ℂ) :
    (∑ t : T, fiberSum τ f t * conj (fiberSum τ g t)) =
      ∑ x : Ω, ∑ y : Ω, if τ x = τ y then f x * conj (g y) else 0 := by
  unfold fiberSum
  simp only [Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [map_sum, apply_ite, map_zero, Finset.mul_sum, mul_zero]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases hxy : τ x = τ y
  · simp [hxy]
  · simp [hxy, Ne.symm hxy]

theorem pairedFiber_normalized_projection {G Ω T : Type*} [Group G] [Fintype G]
    [Fintype Ω] [Nonempty Ω] [Fintype T] [DecidableEq T] [MulAction G Ω]
    (τ : Ω → T) (hτ : ∀ (g : G) x, τ (g • x) = τ x)
    (f g : Ω → ℂ) (N : ℕ) (hNpos : 0 < N)
    (hN : ∀ t, (Finset.univ.filter (fun x => τ x = t)).card ≤ N) :
    ‖((Fintype.card Ω : ℂ) * (N : ℂ))⁻¹ *
      (∑ x : Ω, ∑ y : Ω, if τ x = τ y then f x * conj (g y) else 0)‖ ^ 2 ≤
      ((∑ x : Ω, ‖finiteActionAverage (G := G) f x‖ ^ 2) / (Fintype.card Ω : ℝ)) *
        ((∑ x : Ω, ‖g x‖ ^ 2) / (Fintype.card Ω : ℝ)) := by
  have hΩ : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hNpos
  rw [← pairedFiber_correlation_eq, norm_mul, norm_inv, norm_mul,
    Complex.norm_natCast, Complex.norm_natCast, mul_pow]
  have h := mul_le_mul_of_nonneg_left (pairedFiber_correlation_sq_le τ hτ f g N hN)
    (sq_nonneg (((Fintype.card Ω : ℝ) * (N : ℝ))⁻¹))
  convert h using 1
  field_simp

end Ostmann

end OAI

end
