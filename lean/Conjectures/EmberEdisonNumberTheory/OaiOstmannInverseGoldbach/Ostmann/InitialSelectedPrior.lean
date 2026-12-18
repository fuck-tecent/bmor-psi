import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialSampledProductWindow
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MixedExternalSupportedEnergy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedShiftResidues
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteLaplaceDensity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RootContradiction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FallingFactorialError
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimitiveCharacterLifts
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedAnchorBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.AmplificationCountBounds
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RegularMultiplierNorm
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternBadEventRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedFinalComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicRepeatedMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothGiantLiveSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialGapRate

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SmoothGiantMixedInterval.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem smoothInteger_interval (φ : ℝ → ℝ) (G center : ℝ) (F : ℕ → ℂ) :
    (∑ p ∈ Finset.Ioc ⌊Real.exp (G - 1)⌋₊ ⌊Real.exp (G + 1)⌋₊,
      (φ (Real.log p - G) : ℂ) * F p) =
    (Real.exp center : ℂ) * complexIntegerInterval 1 0 (G - 1) (G + 1) center
      (fun x => (φ (x - G) : ℂ) * F ⌊Real.exp x⌋₊) := by
  unfold complexIntegerInterval
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hp0 : (0 : ℝ) < p := by
    exact_mod_cast (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hp).1
  simp only [integerResidueAtom, Nat.modEq_one, ite_true, Real.exp_log hp0, Nat.floor_natCast]
  have he : (Real.exp center : ℂ) * (Real.exp (-center) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    simp only [add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  calc
    _ = ((φ (Real.log p - G) : ℂ) * F p) * 1 := (mul_one _).symm
    _ = ((φ (Real.log p - G) : ℂ) * F p) *
        ((Real.exp center : ℂ) * (Real.exp (-center) : ℂ)) := by rw [he]
    _ = _ := by ring


theorem smoothGiant_integer_interval (φ : ℝ → ℝ) (G H center : ℝ)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (F : ℕ → ℕ → ℂ) :
    (∑ q : smoothGiantPrimeRange H,
      (smoothGiantPrior (smoothGiantPrimeRange H) φ H q : ℂ) *
        ∑ p ∈ Finset.Ioc ⌊Real.exp (G - 1)⌋₊ ⌊Real.exp (G + 1)⌋₊,
          (φ (Real.log p - G) : ℂ) * F p q) =
    (Real.exp (smoothGiantLogNormalizer (smoothGiantPrimeRange H) φ H + center) : ℂ) *
      complexPrimeInterval 1 0 (H - 1) (H + 1) (fun y =>
        complexIntegerInterval 1 0 (G - 1) (G + 1) center (fun x =>
          (φ (x - G) : ℂ) * (φ (y - H) : ℂ) * F ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊)) := by
  rw [smoothGiantPrior_interval φ H hout (fun q =>
    ∑ p ∈ Finset.Ioc ⌊Real.exp (G - 1)⌋₊ ⌊Real.exp (G + 1)⌋₊,
      (φ (Real.log p - G) : ℂ) * F p q)]
  have hp (q : ℕ) := smoothInteger_interval φ G center (fun p => F p q)
  simp_rw [hp]
  have hf : (fun y => (φ (y - H) : ℂ) *
      ((Real.exp center : ℂ) * complexIntegerInterval 1 0 (G - 1) (G + 1) center
        (fun x => (φ (x - G) : ℂ) * F ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊))) =
    (fun y => (Real.exp center : ℂ) * complexIntegerInterval 1 0 (G - 1) (G + 1) center
        (fun x => (φ (x - G) : ℂ) * (φ (y - H) : ℂ) * F ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊)) := by
    funext y
    rw [show (fun x => (φ (x - G) : ℂ) * (φ (y - H) : ℂ) * F ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊) =
        (fun x => (φ (y - H) : ℂ) * ((φ (x - G) : ℂ) * F ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊)) from
      funext (fun _ => by ring), complexIntegerInterval_const_mul]
    ring
  rw [hf, complexPrimeInterval_const_mul, Real.exp_add, Complex.ofReal_mul]
  ring


theorem smoothGiant_mixed_external_interval {A B : Type*} [Fintype A] [Fintype B]
    (ν : B → A → ℝ) (N : ℕ) (φ : ℝ → ℝ) (G H center : ℝ)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    (F : ℤ → (B → A) → ℕ → ℕ → ℂ) :
    (∑ s : transferFrequencyRange N, ∑ x : B → A, ((∏ i, ν i (x i) : ℝ) : ℂ) *
      ∑ q : smoothGiantPrimeRange H,
        (smoothGiantPrior (smoothGiantPrimeRange H) φ H q : ℂ) *
          ∑ p ∈ Finset.Ioc ⌊Real.exp (G - 1)⌋₊ ⌊Real.exp (G + 1)⌋₊,
            (φ (Real.log p - G) : ℂ) * F s.val x p q) =
    (Real.exp (smoothGiantLogNormalizer (smoothGiantPrimeRange H) φ H + center) : ℂ) *
      mixedExternalAverage ν N (G - 1) (G + 1) (H - 1) (H + 1) center
        (fun s x z y => (φ (z - G) : ℂ) * (φ (y - H) : ℂ) *
          F s x ⌊Real.exp z⌋₊ ⌊Real.exp y⌋₊) := by
  unfold mixedExternalAverage
  have hpair (s : ℤ) (x : B → A) := smoothGiant_integer_interval φ G H center hout (F s x)
  simp_rw [hpair]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro x _
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TailEndpointTests.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem uniform_subset_tail_collision_bound {A B : Set ℕ}
    (hA : A.Infinite) (hB : B.Infinite) (N X Q K : ℕ)
    (hX : 1 ≤ X) (hQ : 1 ≤ Q) (hK : 0 < K)
    (hdis : ∀ p ∈ Nat.primesLE Q, Disjoint (tailResidues A N p) (negTailResidues B N p))
    (E D : Finset ℕ) (hE : K ≤ E.card) (hD : K ≤ D.card)
    (hEtail : ∀ a ∈ E, a ∈ A ∧ N + Q < a ∧ a ≤ X)
    (hDtail : ∀ b ∈ D, b ∈ B ∧ N + Q < b ∧ b ≤ X)
    (C : ℝ) (hM : MertensLowerBound C) :
    (∑ p ∈ Nat.primesLE Q, Real.log (p : ℝ) * tailCollisionDefect A N p E D
      (fun _ => 1 / (E.card : ℝ)) (fun _ => 1 / (D.card : ℝ))) ≤
      2 * Real.log X - 4 * Real.log Q + 4 * C + 2 * (1 / (K : ℝ)) * Real.log 4 * Q := by
  have hEne : E.Nonempty := Finset.card_pos.mp (hK.trans_le hE)
  have hDne : D.Nonempty := Finset.card_pos.mp (hK.trans_le hD)
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  apply finite_measure_collision_stability (Nat.primesLE Q) E D
    (fun _ => 1 / (E.card : ℝ)) (fun _ => 1 / (D.card : ℝ))
    (tailSupport A N) (fun p => Finset.range p \ tailSupport A N p)
    (fun p a => a % p) negativeResidue X Q (1 / (K : ℝ)) (Real.log 4) C hX
    (fun p hp => Nat.prime_of_mem_primesLE hp)
    (fun a ha => (hEtail a ha).2.2) (fun b hb => (hDtail b hb).2.2)
    (by intros; positivity) (by intros; positivity)
    (sum_uniform_mass E hEne) (sum_uniform_mass D hDne)
    (fun _ _ => one_div_le_one_div_of_le hKr (by exact_mod_cast hE))
    (fun _ _ => one_div_le_one_div_of_le hKr (by exact_mod_cast hD))
    (fun p hp => tailSupport_nonempty hA N p (Nat.prime_of_mem_primesLE hp).pos)
    (fun p hp => tailSupport_complement_nonempty hB (Nat.prime_of_mem_primesLE hp).pos (hdis p hp))
  · intro p hp a ha
    apply mod_mem_tailSupport (Nat.prime_of_mem_primesLE hp).pos (hEtail a ha).1
    have := Nat.le_of_mem_primesLE hp
    have := (hEtail a ha).2.1
    omega
  · intro p hp b hb
    apply negativeResidue_mem_complement (Nat.prime_of_mem_primesLE hp).pos (hdis p hp) (hDtail b hb).1
    have := Nat.le_of_mem_primesLE hp
    have := (hDtail b hb).2.1
    omega
  · intros; rfl
  · intro p hp a ha b hb
    exact negativeResidue_eq_iff (Nat.prime_of_mem_primesLE hp).pos
  · positivity
  · exact prime_log_weight_le Q
  · exact hM Q hQ

theorem few_bad_tail_endpoints {A B : Set ℕ} (hA : A.Infinite) (hB : B.Infinite)
    (N X Q K : ℕ) (hX : 1 ≤ X) (hQ : 1 ≤ Q) (hK : 0 < K)
    (hdis : ∀ p ∈ Nat.primesLE Q, Disjoint (tailResidues A N p) (negTailResidues B N p))
    (E D P : Finset ℕ) (hD : K ≤ D.card)
    (hEtail : ∀ a ∈ E, a ∈ A ∧ N + Q < a ∧ a ≤ X)
    (hDtail : ∀ b ∈ D, b ∈ B ∧ N + Q < b ∧ b ≤ X)
    (hP : P ⊆ Nat.primesLE Q) (b δ C : ℝ) (hb : 0 < b) (hδ : 0 < δ)
    (hM : MertensLowerBound C) (hlog : ∀ p ∈ P, b ≤ Real.log (p : ℝ))
    (F : ℕ → ℕ → ℝ) (hF : ∀ p ∈ P, ∀ r ∈ tailSupport A N p, |F p r| ≤ 1)
    (hmass : 0 < ∑ p ∈ P, (p : ℝ)⁻¹)
    (href : δ * (∑ p ∈ P, (p : ℝ)⁻¹) ≤
      ∑ p ∈ P, (p : ℝ)⁻¹ * residueTestMean (tailSupport A N p) (F p))
    (hsmall : 4 * ((2 * Real.log X - 4 * Real.log Q + 4 * C +
      2 * (1 / (K : ℝ)) * Real.log 4 * Q) / b) < δ ^ 2 * ∑ p ∈ P, (p : ℝ)⁻¹) :
    (badEndpoints E P (fun p => (p : ℝ)⁻¹) (fun a p => F p (a % p)) δ).card < K := by
  apply badEndpoints_card_lt E P (fun p => (p : ℝ)⁻¹)
    (fun p => residueTestMean (tailSupport A N p) (F p)) (fun a p => F p (a % p)) δ _ K hK hδ
    (by intros; positivity) hmass href hsmall
  intro E' hE'E hE'
  have hEtail' : ∀ a ∈ E', a ∈ A ∧ N + Q < a ∧ a ≤ X := fun a ha => hEtail a (hE'E ha)
  have hbudget := uniform_subset_tail_collision_bound hA hB N X Q K hX hQ hK hdis
    E' D hE' hD hEtail' hDtail C hM
  have herr := harmonic_collision_test_errors P (Nat.primesLE Q) hP
    (tailSupport A N) (fun p => Finset.range p \ tailSupport A N p)
    (fun p => residueMass E' (fun _ => 1 / (E'.card : ℝ)) p)
    (fun p => fiberMass D (fun _ => 1 / (D.card : ℝ)) (negativeResidue p)) F b _ hb
    (fun p hp => Nat.prime_of_mem_primesLE hp)
    (fun p hp => tailSupport_nonempty hA N p (Nat.prime_of_mem_primesLE hp).pos)
    (fun p hp => tailSupport_complement_nonempty hB (Nat.prime_of_mem_primesLE hp).pos (hdis p hp))
    (fun p _ => (tailSupport_card_add_complement A N p).le) hF hlog hbudget
  apply le_trans (le_of_eq ?_) herr
  apply Finset.sum_congr rfl
  intro p hp
  congr 2
  symm
  apply uniform_fiber_test_error
  intro a ha
  apply mod_mem_tailSupport (Nat.prime_of_mem_primesLE (hP hp)).pos (hEtail' a ha).1
  have := Nat.le_of_mem_primesLE (hP hp)
  have := (hEtail' a ha).2.1
  omega

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/EndpointTestScale.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter

noncomputable def endpointTestCutoff (t : ℝ) : ℕ := ⌊Real.exp (t / 2) / t ^ 12⌋₊

noncomputable def endpointTestThreshold (t : ℝ) : ℕ := ⌈Real.exp (t / 2) / t ^ 10⌉₊

theorem endpointTestCutoff_bounds (t : ℝ) (ht : 1 ≤ t)
    (hr : 2 ≤ Real.exp (t / 2) / t ^ 12) :
    1 ≤ endpointTestCutoff t ∧
      (endpointTestCutoff t : ℝ) ≤ Real.exp (t / 2) / t ^ 12 ∧
      t / 2 - 12 * Real.log t - Real.log 2 ≤ Real.log (endpointTestCutoff t : ℝ) := by
  have htp : 0 < t := by linarith
  have hrp : 0 < Real.exp (t / 2) / t ^ 12 := by positivity
  have hQ : 1 ≤ endpointTestCutoff t := (Nat.one_le_floor_iff _).mpr (by linarith)
  have hhalf : (Real.exp (t / 2) / t ^ 12) / 2 ≤ (endpointTestCutoff t : ℝ) := by
    have h := Nat.sub_one_lt_floor (Real.exp (t / 2) / t ^ 12)
    change Real.exp (t / 2) / t ^ 12 - 1 < (endpointTestCutoff t : ℝ) at h
    linarith
  refine ⟨hQ, Nat.floor_le hrp.le, ?_⟩
  have h := Real.log_le_log (by positivity : 0 < (Real.exp (t / 2) / t ^ 12) / 2) hhalf
  rw [Real.log_div hrp.ne' (by norm_num),
    Real.log_div (Real.exp_ne_zero _) (pow_ne_zero 12 htp.ne'), Real.log_exp, Real.log_pow] at h
  exact h

theorem endpointTestThreshold_bounds (t : ℝ) (ht : 0 < t) :
    1 ≤ endpointTestThreshold t ∧
      Real.exp (t / 2) / t ^ 10 ≤ (endpointTestThreshold t : ℝ) ∧
      (endpointTestThreshold t : ℝ) < Real.exp (t / 2) / t ^ 10 + 1 := by
  have hr : 0 < Real.exp (t / 2) / t ^ 10 := by positivity
  exact ⟨Nat.one_le_ceil_iff.mpr hr, Nat.le_ceil _, Nat.ceil_lt_add_one hr.le⟩

theorem endpoint_test_collision_budget_le (t C : ℝ) (X : ℕ) (ht : 1 ≤ t)
    (hr : 2 ≤ Real.exp (t / 2) / t ^ 12) (hX : Real.log (X : ℝ) ≤ t) :
    2 * Real.log X - 4 * Real.log (endpointTestCutoff t : ℝ) + 4 * C +
      2 * (1 / (endpointTestThreshold t : ℝ)) * Real.log 4 * endpointTestCutoff t ≤
        48 * Real.log t + 4 * C + 4 * Real.log 2 + 2 * Real.log 4 := by
  have htp : 0 < t := by linarith
  have hQ := endpointTestCutoff_bounds t ht hr
  have hK := endpointTestThreshold_bounds t htp
  have hKp : (0 : ℝ) < endpointTestThreshold t := by exact_mod_cast (show 0 < endpointTestThreshold t by omega)
  have hQK : (endpointTestCutoff t : ℝ) / endpointTestThreshold t ≤ 1 := by
    calc
      _ ≤ (Real.exp (t / 2) / t ^ 12) / endpointTestThreshold t :=
        div_le_div_of_nonneg_right hQ.2.1 hKp.le
      _ ≤ (Real.exp (t / 2) / t ^ 12) / (Real.exp (t / 2) / t ^ 10) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hK.2.1
      _ = 1 / t ^ 2 := by field_simp
      _ ≤ 1 := (div_le_one (by positivity : 0 < t ^ 2)).mpr (one_le_pow₀ ht)
  have herr := mul_le_mul_of_nonneg_left hQK (show 0 ≤ 2 * Real.log 4 by positivity)
  have he : 2 * Real.log 4 * ((endpointTestCutoff t : ℝ) / endpointTestThreshold t) =
      2 * (1 / (endpointTestThreshold t : ℝ)) * Real.log 4 * endpointTestCutoff t := by ring
  rw [he] at herr
  linarith [hQ.2.2]

theorem eventual_endpointTestCutoff :
    ∀ᶠ t : ℝ in atTop, 1 ≤ t ∧ 2 ≤ Real.exp (t / 2) / t ^ 12 := by
  have hb := ((isLittleO_pow_exp_pos_mul_atTop 12 (by norm_num : (0 : ℝ) < 1 / 2)).const_mul_left 2).bound
    (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hb, eventually_ge_atTop (1 : ℝ)] with t hb ht
  have htp : 0 < t := by linarith
  have hpow : 2 * t ^ 12 ≤ Real.exp (t / 2) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) * t ^ 12),
      abs_of_pos (Real.exp_pos _), one_mul, one_div_mul_eq_div] using hb
  exact ⟨ht, (le_div_iff₀ (pow_pos htp 12)).mpr hpow⟩

theorem endpointTestCutoff_le_tailCollisionCutoff (t : ℝ) (ht : 1 ≤ t) :
    endpointTestCutoff t ≤ tailCollisionCutoff t := by
  apply Nat.floor_mono
  have htp : 0 < t := by linarith
  apply div_le_div_of_nonneg_left (Real.exp_nonneg _) (pow_pos htp 5)
  exact pow_le_pow_right₀ ht (by decide : 5 ≤ 12)

theorem eventual_endpointTestCutoff_quarter :
    ∀ᶠ t : ℝ in atTop, Real.exp (t / 4) ≤ (endpointTestCutoff t : ℝ) := by
  have hb := ((isLittleO_pow_exp_pos_mul_atTop 12 (by norm_num : (0 : ℝ) < 1 / 4)).const_mul_left 2).bound
    (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hb, eventual_endpointTestCutoff] with t hb ht
  have htp : 0 < t := by linarith [ht.1]
  have hpow : 2 * t ^ 12 ≤ Real.exp (t / 4) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) * t ^ 12),
      abs_of_pos (Real.exp_pos _), one_mul, one_div_mul_eq_div] using hb
  have hexp : Real.exp (t / 4) * Real.exp (t / 4) = Real.exp (t / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hmul := mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg (t / 4))
  rw [hexp] at hmul
  have hratio : 2 * Real.exp (t / 4) ≤ Real.exp (t / 2) / t ^ 12 := by
    apply (le_div_iff₀ (pow_pos htp 12)).mpr
    nlinarith only [hmul]
  have hf := Nat.sub_one_lt_floor (Real.exp (t / 2) / t ^ 12)
  change Real.exp (t / 2) / t ^ 12 - 1 < (endpointTestCutoff t : ℝ) at hf
  have hone : 1 ≤ Real.exp (t / 4) := Real.one_le_exp (by positivity)
  linarith

theorem eventual_endpoint_test_error_small (α β D C δ c : ℝ)
    (hα : 0 < α) (hδ : 0 < δ) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ t : ℝ, Real.log t ≤ β * L + D →
      4 * ((48 * Real.log t + 4 * C + 4 * Real.log 2 + 2 * Real.log 4) /
        Real.exp (α * L)) < δ ^ 2 * c := by
  have hlin : Tendsto (fun L : ℝ => L * Real.exp (-α * L)) atTop (nhds 0) := by
    simpa only [Real.rpow_one] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 α hα
  have hconst : Tendsto (fun L : ℝ => Real.exp (-α * L)) atTop (nhds 0) := by
    simpa only [Real.rpow_zero, one_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 α hα
  have hbound : Tendsto (fun L : ℝ =>
      4 * ((48 * (β * L + D) + 4 * C + 4 * Real.log 2 + 2 * Real.log 4) /
        Real.exp (α * L))) atTop (nhds 0) := by
    have h := (hlin.const_mul (192 * β)).add
      (hconst.const_mul (192 * D + 16 * C + 16 * Real.log 2 + 8 * Real.log 4))
    simp only [mul_zero, add_zero] at h
    apply h.congr
    intro L
    rw [div_eq_mul_inv, ← Real.exp_neg]
    simp only [neg_mul]
    ring
  filter_upwards [hbound.eventually_lt_const (by positivity : (0 : ℝ) < δ ^ 2 * c)] with L hL t ht
  apply lt_of_le_of_lt _ hL
  gcongr

theorem eventual_endpoint_test_threshold_negligible (a : ℝ) (ha : 0 < a) (J : ℕ) :
    ∀ᶠ t : ℝ in atTop,
      (J : ℝ) * endpointTestThreshold t ≤ (a / 2) * Real.exp (t / 2) / t ^ 3 := by
  have hpow : Tendsto (fun t : ℝ => t ^ 7) atTop atTop := tendsto_pow_atTop (by decide)
  have hpoly := ((isLittleO_pow_exp_pos_mul_atTop 3 (by norm_num : (0 : ℝ) < 1 / 2)).const_mul_left
    (4 * J / a)).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hpow.eventually_ge_atTop (4 * J / a), hpoly,
    eventually_ge_atTop (1 : ℝ)] with t ht hpoly ht1
  have htp : 0 < t := by linarith
  have hK := (endpointTestThreshold_bounds t htp).2.2.le
  have h1 : (J : ℝ) * (Real.exp (t / 2) / t ^ 10) ≤
      (a / 4) * Real.exp (t / 2) / t ^ 3 := by
    have hJa : (J : ℝ) ≤ (a / 4) * t ^ 7 := by
      have h := (div_le_iff₀ ha).mp ht
      nlinarith only [h]
    have h := mul_le_mul_of_nonneg_right hJa (by positivity : 0 ≤ Real.exp (t / 2) / t ^ 10)
    convert h using 1
    field_simp
  have h2 : (J : ℝ) ≤ (a / 4) * Real.exp (t / 2) / t ^ 3 := by
    have h : (4 * J / a) * t ^ 3 ≤ Real.exp (t / 2) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (4 * (J : ℝ) / a) * t ^ 3),
        abs_of_pos (Real.exp_pos _), one_mul, one_div_mul_eq_div] using hpoly
    apply (le_div_iff₀ (pow_pos htp 3)).mpr
    have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ a / 4 by positivity)
    have he : ((4 * J / a) * t ^ 3) * (a / 4) = (J : ℝ) * t ^ 3 := by field_simp
    rw [he] at h'
    nlinarith only [h']
  have h := mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg (α := ℝ) J)
  rw [mul_add, mul_one] at h
  have he : (a / 2) * Real.exp (t / 2) / t ^ 3 =
      2 * ((a / 4) * Real.exp (t / 2) / t ^ 3) := by ring
  rw [he]
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SimultaneousTailTests.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem simultaneous_tail_tests {ι : Type*} [DecidableEq ι]
    {A B : Set ℕ} (hA : A.Infinite) (hB : B.Infinite)
    (N X Q K : ℕ) (hX : 1 ≤ X) (hQ : 1 ≤ Q) (hK : 0 < K)
    (hdis : ∀ p ∈ Nat.primesLE Q, Disjoint (tailResidues A N p) (negTailResidues B N p))
    (E D : Finset ℕ) (hD : K ≤ D.card)
    (hEtail : ∀ a ∈ E, a ∈ A ∧ N + Q < a ∧ a ≤ X)
    (hDtail : ∀ b ∈ D, b ∈ B ∧ N + Q < b ∧ b ≤ X)
    (J : Finset ι) (P : ι → Finset ℕ) (b δ c C : ℝ)
    (hb : 0 < b) (hδ : 0 < δ) (hc : 0 < c) (hM : MertensLowerBound C)
    (F : ℕ → ℕ → ℝ)
    (hP : ∀ j ∈ J, P j ⊆ Nat.primesLE Q)
    (hlog : ∀ j ∈ J, ∀ p ∈ P j, b ≤ Real.log (p : ℝ))
    (hF : ∀ j ∈ J, ∀ p ∈ P j, ∀ r ∈ tailSupport A N p, |F p r| ≤ 1)
    (hmass : ∀ j ∈ J, c ≤ ∑ p ∈ P j, (p : ℝ)⁻¹)
    (href : ∀ j ∈ J, δ * (∑ p ∈ P j, (p : ℝ)⁻¹) ≤
      ∑ p ∈ P j, (p : ℝ)⁻¹ * residueTestMean (tailSupport A N p) (F p))
    (hsmall : 4 * ((2 * Real.log X - 4 * Real.log Q + 4 * C +
      2 * (1 / (K : ℝ)) * Real.log 4 * Q) / b) < δ ^ 2 * c) :
    ∃ G ⊆ E, E.card ≤ G.card + J.card * K ∧
      ∀ a ∈ G, ∀ j ∈ J,
        (δ / 2) * (∑ p ∈ P j, (p : ℝ)⁻¹) ≤
          ∑ p ∈ P j, (p : ℝ)⁻¹ * F p (a % p) := by
  let bad := fun j => badEndpoints E (P j) (fun p => (p : ℝ)⁻¹)
    (fun a p => F p (a % p)) δ
  have hbad : ∀ j ∈ J, (bad j).card ≤ K := by
    intro j hj
    apply Nat.le_of_lt
    apply few_bad_tail_endpoints hA hB N X Q K hX hQ hK hdis E D (P j) hD hEtail hDtail
      (hP j hj) b δ C hb hδ hM (hlog j hj) F (hF j hj)
      (hc.trans_le (hmass j hj)) (href j hj)
    exact hsmall.trans_le (mul_le_mul_of_nonneg_left (hmass j hj) (sq_nonneg δ))
  obtain ⟨G, hGE, hGcard, hG⟩ := simultaneous_good_endpoints E J bad K hbad
  refine ⟨G, hGE, hGcard, ?_⟩
  intro a ha j hj
  have h := hG a ha j hj
  have haE := hGE ha
  simpa only [bad, badEndpoints, Finset.mem_filter, haE, true_and, not_lt] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TypicalTailAssembly.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators Classical

theorem eventual_typical_tail_tests {ι : Type*} [DecidableEq ι]
    (hsize : PublishedSummandSizeBound) {C : ℝ} (hM : MertensLowerBound C)
    {A B : Set ℕ} (hA : A.Infinite) (hB : B.Infinite) (h : EventuallyPrimeSumset A B)
    (N : ℕ) (hN : ∀ p, p.Prime → Disjoint (tailResidues A N p) (negTailResidues B N p))
    (J : Finset ι) (α β D δ c : ℝ) (hα : 0 < α) (hδ : 0 < δ) (hc : 0 < c) :
    ∃ a : ℝ, 0 < a ∧ ∃ L₀ t₀ : ℝ, ∀ L t : ℝ, L₀ ≤ L → t₀ ≤ t →
      Real.log t ≤ β * L + D → ∀ X : ℕ, (X : ℝ) = Real.exp t →
      ∀ (P : ι → Finset ℕ) (F : ℕ → ℕ → ℝ),
      (∀ j ∈ J, ∀ p ∈ P j, p.Prime ∧ (p : ℝ) ≤ Real.exp (t / 4) ∧
        Real.exp (α * L) ≤ Real.log (p : ℝ)) →
      (∀ j ∈ J, ∀ p ∈ P j, ∀ r ∈ tailSupport A N p, |F p r| ≤ 1) →
      (∀ j ∈ J, c ≤ ∑ p ∈ P j, (p : ℝ)⁻¹) →
      (∀ j ∈ J, δ * (∑ p ∈ P j, (p : ℝ)⁻¹) ≤
        ∑ p ∈ P j, (p : ℝ)⁻¹ * residueTestMean (tailSupport A N p) (F p)) →
      ∃ G ⊆ summandTail A (summandTailCutoff t) X,
        a * Real.exp (t / 2) / t ^ 3 ≤ (G.card : ℝ) ∧
        ∀ x ∈ G, ∀ j ∈ J, (δ / 2) * (∑ p ∈ P j, (p : ℝ)⁻¹) ≤
          ∑ p ∈ P j, (p : ℝ)⁻¹ * F p (x % p) := by
  obtain ⟨a, ha, hcounts⟩ := exists_large_summand_tails hsize hA hB h
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (eventual_endpoint_test_error_small α β D C δ c hα hδ hc)
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (hcounts.and
    (eventual_endpointTestCutoff.and (eventual_endpointTestCutoff_quarter.and
      ((eventual_tailCollisionCutoff N).and
        ((eventual_endpoint_test_threshold_negligible a ha 1).and
          (eventual_endpoint_test_threshold_negligible a ha J.card))))))
  refine ⟨a / 2, by positivity, L₀, t₀, ?_⟩
  intro L t hL ht hlog X hX P F hP hF hmass href
  obtain ⟨hcounts, hcut, hquarter, htail, hKsmall, hJsmall⟩ := ht₀ t ht
  have htp : 0 < t := by linarith [hcut.1]
  obtain ⟨hEA, hDB, _⟩ := hcounts X hX
  simp only [positiveSummandTail_card] at hEA
  simp only [negativeSummandTail_card] at hDB
  let E := summandTail A (summandTailCutoff t) X
  let T := summandTail B (summandTailCutoff t) X
  let Q := endpointTestCutoff t
  let K := endpointTestThreshold t
  have hKpos : 0 < K := lt_of_lt_of_le (by decide : 0 < 1)
    (endpointTestThreshold_bounds t htp).1
  have hQpos : 1 ≤ Q := (endpointTestCutoff_bounds t hcut.1 hcut.2).1
  have hXpos : 1 ≤ X := by
    have hx := Real.one_le_exp htp.le
    rw [← hX] at hx
    exact_mod_cast hx
  have hTK : K ≤ T.card := by
    simp only [Nat.cast_one, one_mul] at hKsmall
    have hscale : (a / 2) * Real.exp (t / 2) / t ^ 3 ≤ a * Real.exp (t / 2) / t ^ 3 := by
      gcongr
      linarith
    have hk : (K : ℝ) ≤ T.card := hKsmall.trans (hscale.trans hDB)
    exact_mod_cast hk
  have hNQ : N + Q ≤ summandTailCutoff t :=
    (Nat.add_le_add_left (endpointTestCutoff_le_tailCollisionCutoff t hcut.1) N).trans htail.2.2
  have hEtail : ∀ x ∈ E, x ∈ A ∧ N + Q < x ∧ x ≤ X := by
    intro x hx
    obtain ⟨hxA, hxlo, hxX⟩ := (mem_summandTail A _ _ x).mp hx
    exact ⟨hxA, hNQ.trans_lt hxlo, hxX⟩
  have hTtail : ∀ x ∈ T, x ∈ B ∧ N + Q < x ∧ x ≤ X := by
    intro x hx
    obtain ⟨hxB, hxlo, hxX⟩ := (mem_summandTail B _ _ x).mp hx
    exact ⟨hxB, hNQ.trans_lt hxlo, hxX⟩
  have hPQ : ∀ j ∈ J, P j ⊆ Nat.primesLE Q := by
    intro j hj p hp
    exact Nat.mem_primesLE.mpr ⟨by exact_mod_cast ((hP j hj p hp).2.1.trans hquarter),
      (hP j hj p hp).1⟩
  have hsmall : 4 * ((2 * Real.log X - 4 * Real.log Q + 4 * C +
      2 * (1 / (K : ℝ)) * Real.log 4 * Q) / Real.exp (α * L)) < δ ^ 2 * c := by
    have hbudget := endpoint_test_collision_budget_le t C X hcut.1 hcut.2
      (by rw [hX, Real.log_exp])
    have hb := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hbudget (Real.exp_nonneg (α * L))) (by norm_num : (0 : ℝ) ≤ 4)
    exact hb.trans_lt (hL₀ L hL t hlog)
  obtain ⟨G, hGE, hGcard, hGgood⟩ := simultaneous_tail_tests hA hB N X Q K hXpos hQpos hKpos
    (fun p hp => hN p (Nat.prime_of_mem_primesLE hp)) E T hTK hEtail hTtail J P
    (Real.exp (α * L)) δ c C (Real.exp_pos _) hδ hc hM F hPQ
    (fun j hj p hp => (hP j hj p hp).2.2) hF hmass href hsmall
  refine ⟨G, hGE, ?_, hGgood⟩
  have hcardR : (E.card : ℝ) ≤ (G.card : ℝ) + (J.card : ℝ) * K := by exact_mod_cast hGcard
  have hscale : a * Real.exp (t / 2) / t ^ 3 =
      2 * ((a / 2) * Real.exp (t / 2) / t ^ 3) := by ring
  rw [hscale] at hEA
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TypicalCharacterEndpoints.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

noncomputable def realTranslatedCharacterTest
    (χ : ∀ p : ℕ, DirichletCharacter ℂ p) (t : ∀ p : ℕ, ZMod p) (ζ : ℂ)
    (p r : ℕ) : ℝ := (ζ * χ p ((r : ZMod p) - t p)).re

theorem realTranslatedCharacterTest_bound
    (χ : ∀ p : ℕ, DirichletCharacter ℂ p) (t : ∀ p : ℕ, ZMod p)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) (p r : ℕ) :
    |realTranslatedCharacterTest χ t ζ p r| ≤ 1 := by
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul, hζ, one_mul]
  exact (χ p).norm_le_one _

theorem realTranslatedCharacterTest_mod
    (χ : ∀ p : ℕ, DirichletCharacter ℂ p) (t : ∀ p : ℕ, ZMod p)
    (ζ : ℂ) (p r : ℕ) :
    realTranslatedCharacterTest χ t ζ p (r % p) = realTranslatedCharacterTest χ t ζ p r := by
  simp only [realTranslatedCharacterTest, ZMod.natCast_mod]


theorem eventual_typical_character_tests {ι : Type*} [DecidableEq ι]
    (hsize : PublishedSummandSizeBound) {C : ℝ} (hM : MertensLowerBound C)
    {A B : Set ℕ} (hA : A.Infinite) (hB : B.Infinite) (h : EventuallyPrimeSumset A B)
    (N : ℕ) (hN : ∀ p, p.Prime → Disjoint (tailResidues A N p) (negTailResidues B N p))
    (J : Finset ι) (α β D δ c : ℝ) (hα : 0 < α) (hδ : 0 < δ) (hc : 0 < c) :
    ∃ a : ℝ, 0 < a ∧ ∃ L₀ t₀ : ℝ, ∀ L T : ℝ, L₀ ≤ L → t₀ ≤ T →
      Real.log T ≤ β * L + D → ∀ X : ℕ, (X : ℝ) = Real.exp T →
      ∀ (P : Finset ℕ) (R : ι → Finset ℕ)
        (χ : ∀ p : ℕ, DirichletCharacter ℂ p) (t : ∀ p : ℕ, ZMod p) (ζ : ℂ),
      ‖ζ‖ = 1 → (∀ j ∈ J, R j ⊆ P) →
      (∀ j ∈ J, ∀ p ∈ R j, p.Prime ∧ (p : ℝ) ≤ Real.exp (T / 4) ∧
        Real.exp (α * L) ≤ Real.log (p : ℝ)) →
      (∀ j ∈ J, c ≤ ∑ p ∈ R j, (p : ℝ)⁻¹) →
      (∀ j ∈ J, ∀ p ∈ R j, δ ≤ residueTestMean (tailSupport A N p)
        (realTranslatedCharacterTest χ t ζ p)) →
      ∃ G ⊆ summandTail A (summandTailCutoff T) X,
        a * Real.exp (T / 2) / T ^ 3 ≤ (G.card : ℝ) ∧
        ∀ x ∈ G, ∀ j ∈ J,
          (δ / 2) * (∑ p ∈ R j, (p : ℝ)⁻¹) ≤
            ∑ p ∈ R j, (p : ℝ)⁻¹ * (ζ * χ p ((x : ZMod p) - t p)).re ∧
          δ / 2 ≤ ‖∑ p : P, (primeSubsetPrior P (R j) p : ℂ) * χ p ((x : ZMod p) - t p)‖ := by
  obtain ⟨a, ha, L₀, t₀, ht⟩ := eventual_typical_tail_tests hsize hM hA hB h N hN
    J α β D δ c hα hδ hc
  refine ⟨a, ha, L₀, t₀, ?_⟩
  intro L T hL hT hlog X hX P R χ t ζ hζ hRP hR hmass href
  obtain ⟨G, hG, hcard, hgood⟩ := ht L T hL hT hlog X hX R
    (realTranslatedCharacterTest χ t ζ) hR
    (fun _ _ p _ r _ => realTranslatedCharacterTest_bound χ t ζ hζ p r) hmass (by
      intro j hj
      calc
        δ * (∑ p ∈ R j, (p : ℝ)⁻¹) = ∑ p ∈ R j, (p : ℝ)⁻¹ * δ := by
          rw [← Finset.sum_mul]; exact mul_comm _ _
        _ ≤ _ := Finset.sum_le_sum (fun p hp =>
          mul_le_mul_of_nonneg_left (href j hj p hp) (by positivity)))
  refine ⟨G, hG, hcard, ?_⟩
  intro x hx j hj
  have hg := hgood x hx j hj
  simp_rw [realTranslatedCharacterTest_mod] at hg
  have hp := primeSubsetPrior_mean_positive P (R j) (hRP j hj)
    (hc.trans_le (hmass j hj)) (fun p => ζ * χ p ((x : ZMod p) - t p)) (δ / 2) hg
  exact ⟨hg, (hp.trans (Complex.re_le_norm _)).trans_eq
    (norm_weighted_common_rotation _ _ ζ hζ)⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TypicalCharacterShells.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

abbrev CharacterShellTestIndex (k : ℕ) := Fin (5 * k + 1) ⊕ ((Fin k × Bool) ⊕ Bool)

noncomputable def characterShellTests (k : ℕ) (P Ubulk T₀ : Finset ℕ)
    (Ulate T c : ℝ) (u : Fin k × Bool → ℝ) : CharacterShellTestIndex k → Finset ℕ
  | .inl j => if c ≤ ∑ p ∈ loglogShell P (Ulate + j), (p : ℝ)⁻¹ ∧
      (∀ p ∈ loglogShell P (Ulate + j), Real.log (p : ℝ) ≤ T / 4)
      then loglogShell P (Ulate + j) else Ubulk
  | .inr (.inl j) => loglogShell P (u j)
  | .inr (.inr false) => Ubulk
  | .inr (.inr true) => T₀


theorem eventual_typical_character_shells
    (hsize : PublishedSummandSizeBound) {C : ℝ} (hM : MertensLowerBound C)
    {A B : Set ℕ} (hA : A.Infinite) (hB : B.Infinite) (h : EventuallyPrimeSumset A B)
    (N : ℕ) (hN : ∀ p, p.Prime → Disjoint (tailResidues A N p) (negTailResidues B N p))
    (k : ℕ) (α β D δ c : ℝ) (hα : 0 < α) (hδ : 0 < δ) (hc : 0 < c) :
    ∃ a : ℝ, 0 < a ∧ ∃ L₀ t₀ : ℝ, ∀ L T : ℝ, L₀ ≤ L → t₀ ≤ T →
      Real.log T ≤ β * L + D → ∀ X : ℕ, (X : ℝ) = Real.exp T →
      ∀ (P Ubulk T₀ : Finset ℕ) (Ulate : ℝ) (u : Fin k × Bool → ℝ)
        (χ : ∀ p : ℕ, DirichletCharacter ℂ p) (center : ∀ p : ℕ, ZMod p) (ζ : ℂ),
      ‖ζ‖ = 1 → (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, Real.exp (α * L) ≤ Real.log (p : ℝ)) →
      Ubulk ⊆ P → T₀ ⊆ P →
      c ≤ ∑ p ∈ Ubulk, (p : ℝ)⁻¹ → c ≤ ∑ p ∈ T₀, (p : ℝ)⁻¹ →
      (∀ j, c ≤ ∑ p ∈ loglogShell P (u j), (p : ℝ)⁻¹) →
      (∀ p ∈ Ubulk, Real.log (p : ℝ) ≤ T / 4) →
      (∀ p ∈ T₀, Real.log (p : ℝ) ≤ T / 4) →
      (∀ j p, p ∈ loglogShell P (u j) → Real.log (p : ℝ) ≤ T / 4) →
      (∀ p ∈ P, δ ≤ residueTestMean (tailSupport A N p)
        (realTranslatedCharacterTest χ center ζ p)) →
      ∃ G ⊆ summandTail A (summandTailCutoff T) X,
        a * Real.exp (T / 2) / T ^ 3 ≤ (G.card : ℝ) ∧
        ∀ x ∈ G,
          (δ / 2 ≤ ‖∑ p : P, (primeSubsetPrior P Ubulk p : ℂ) *
            χ p ((x : ZMod p) - center p)‖) ∧
          (δ / 2 ≤ ‖∑ p : P, (primeSubsetPrior P T₀ p : ℂ) *
            χ p ((x : ZMod p) - center p)‖) ∧
          (∀ j, (δ / 2) * (∑ p ∈ loglogShell P (u j), (p : ℝ)⁻¹) ≤
            ∑ p ∈ loglogShell P (u j), (p : ℝ)⁻¹ * (ζ * χ p ((x : ZMod p) - center p)).re) ∧
          (∀ j : ℕ, j ≤ 5 * k →
            c ≤ ∑ p ∈ loglogShell P (Ulate + j), (p : ℝ)⁻¹ →
            (∀ p ∈ loglogShell P (Ulate + j), Real.log (p : ℝ) ≤ T / 4) →
            (δ / 2) * (∑ p ∈ loglogShell P (Ulate + j), (p : ℝ)⁻¹) ≤
              ∑ p ∈ loglogShell P (Ulate + j), (p : ℝ)⁻¹ *
                (ζ * χ p ((x : ZMod p) - center p)).re) := by
  obtain ⟨a, ha, L₀, t₀, ht⟩ := eventual_typical_character_tests hsize hM hA hB h N hN
    (Finset.univ : Finset (CharacterShellTestIndex k)) α β D δ c hα hδ hc
  refine ⟨a, ha, L₀, t₀, ?_⟩
  intro L T hL hT hlog X hX P Ubulk T₀ Ulate u χ center ζ hζ hP hmin hUP hTP
    hUmass hTmass humass hUcut hTcut hucut href
  let R := characterShellTests k P Ubulk T₀ Ulate T c u
  have hdata : ∀ j, R j ⊆ P ∧ c ≤ ∑ p ∈ R j, (p : ℝ)⁻¹ ∧
      ∀ p ∈ R j, Real.log (p : ℝ) ≤ T / 4 := by
    rintro (j | (j | b))
    · dsimp only [R, characterShellTests]
      split_ifs with hj
      · exact ⟨Finset.filter_subset _ _, hj.1, hj.2⟩
      · exact ⟨hUP, hUmass, hUcut⟩
    · exact ⟨Finset.filter_subset _ _, humass j, hucut j⟩
    · cases b
      · exact ⟨hUP, hUmass, hUcut⟩
      · exact ⟨hTP, hTmass, hTcut⟩
  obtain ⟨G, hG, hcard, hgood⟩ := ht L T hL hT hlog X hX P R χ center ζ hζ
    (fun j _ => (hdata j).1) (by
      intro j _ p hp
      have hpp := hP p ((hdata j).1 hp)
      refine ⟨hpp, ?_, hmin p ((hdata j).1 hp)⟩
      calc
        (p : ℝ) = Real.exp (Real.log (p : ℝ)) :=
          (Real.exp_log (by exact_mod_cast hpp.pos)).symm
        _ ≤ Real.exp (T / 4) := Real.exp_le_exp.mpr ((hdata j).2.2 p hp))
    (fun j _ => (hdata j).2.1) (fun j _ p hp => href p ((hdata j).1 hp))
  refine ⟨G, hG, hcard, ?_⟩
  intro x hx
  refine ⟨(hgood x hx (.inr (.inr false)) (Finset.mem_univ _)).2,
    (hgood x hx (.inr (.inr true)) (Finset.mem_univ _)).2,
    fun j => (hgood x hx (.inr (.inl j)) (Finset.mem_univ _)).1, ?_⟩
  intro j hj hmass hcut
  have hh := (hgood x hx (.inl ⟨j, Nat.lt_succ_of_le hj⟩) (Finset.mem_univ _)).1
  simpa only [R, characterShellTests, ite_eq_left (And.intro hmass hcut)] using hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SmallPrimeSupply.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped Classical

theorem eventual_small_prime_population (D : ℝ) (hD : 0 < D) :
    ∀ᶠ T : ℝ in atTop, ∀ (z : ℕ) (P : Finset ℕ),
      T ^ (1 / 10000000 : ℝ) / 4 ≤ Real.log (z : ℝ) →
      Real.log (z : ℝ) ≤ 8 * T ^ (1 / 10000000 : ℝ) →
      (z : ℝ) ≤ D * Real.log z * P.card → T ≤ (P.card : ℝ) := by
  have hγ : (0 : ℝ) < 1 / 10000000 := by norm_num
  have hnum := eventual_affine_log_le_rpow (1 + 1 / 10000000) (Real.log (8 * D)) (1 / 4)
    (1 / 10000000) (by norm_num) (by norm_num) hγ
  filter_upwards [hnum, eventually_ge_atTop (1 : ℝ)] with T hnum hT z P hlo hhi hpop
  have hTp : 0 < T := by linarith
  have hu : 0 < T ^ (1 / 10000000 : ℝ) := Real.rpow_pos_of_pos hTp _
  have hzpos : 0 < (z : ℝ) := by
    by_contra hn
    have hz0 : z = 0 := by exact_mod_cast (le_antisymm (le_of_not_gt hn) (Nat.cast_nonneg z))
    subst z
    simp only [Nat.cast_zero, Real.log_zero] at hlo
    linarith
  have hnum' : 8 * D * T ^ (1 / 10000000 : ℝ) * T ≤ Real.exp (T ^ (1 / 10000000 : ℝ) / 4) := by
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_mul (by positivity) hTp.ne', Real.log_mul (by positivity) hu.ne',
      Real.log_rpow hTp]
    linarith only [hnum]
  have hnumz : 8 * D * T ^ (1 / 10000000 : ℝ) * T ≤ (z : ℝ) :=
    hnum'.trans ((Real.le_log_iff_exp_le hzpos).mp hlo)
  have hpbound : (z : ℝ) ≤ 8 * D * T ^ (1 / 10000000 : ℝ) * P.card := by
    apply hpop.trans
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhi hD.le) (Nat.cast_nonneg P.card)
    nlinarith only [hh]
  exact (mul_le_mul_iff_right₀ (show 0 < 8 * D * T ^ (1 / 10000000 : ℝ) by positivity)).mp
    (by nlinarith only [hnumz, hpbound])

theorem eventual_amplification_prime_count_available (D : ℝ) (hD : 0 < D) :
    ∀ᶠ T : ℝ in atTop, ∀ (z : ℕ) (P : Finset ℕ), 0 < z →
      T ^ (1 / 10000000 : ℝ) / 2 ≤ Real.log (2 * (z : ℝ)) →
      Real.log (2 * (z : ℝ)) ≤ 8 * T ^ (1 / 10000000 : ℝ) →
      (z : ℝ) ≤ D * Real.log z * P.card → amplificationPrimeCount T z ≤ P.card := by
  have hγ : (0 : ℝ) < 1 / 10000000 := by norm_num
  have hκ : (0 : ℝ) < 9999999 / 10000000 := by norm_num
  filter_upwards [eventual_small_prime_population D hD,
    (tendsto_rpow_atTop hγ).eventually_ge_atTop (4 * Real.log 2),
    (tendsto_rpow_atTop hκ).eventually_ge_atTop 3000000,
    eventually_ge_atTop (1 : ℝ)] with T hpop hU hK hT z P hz hlo hhi hsize
  have hTp : 0 < T := by linarith
  have hzpos : (0 : ℝ) < z := by exact_mod_cast hz
  have hlo' : T ^ (1 / 10000000 : ℝ) / 4 ≤ Real.log (z : ℝ) := by
    rw [Real.log_mul (by norm_num) hzpos.ne'] at hlo
    linarith
  have hhi' : Real.log (z : ℝ) ≤ 8 * T ^ (1 / 10000000 : ℝ) := by
    rw [Real.log_mul (by norm_num) hzpos.ne'] at hhi
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hcard := hpop z P hlo' hhi' hsize
  have hcount := (amplificationPrimeCount_bounds T z hTp hlo hhi hK).2.2
  have hpower : T ^ (9999999 / 10000000 : ℝ) ≤ T := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT
      (show (9999999 / 10000000 : ℝ) ≤ 1 by norm_num)
  exact_mod_cast hcount.trans (hpower.trans hcard)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedSmallPrimes.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators Classical

theorem exists_selected_small_primes (hsize : PublishedSummandSizeBound)
    {A B : Set ℕ} (hA : A.Infinite) (hB : B.Infinite) (h : EventuallyPrimeSumset A B)
    (C : ℝ) (hM : MertensEstimate C) :
    ∃ N : ℕ, ∃ L₀ : ℝ, ∀ᶠ T : ℝ in atTop, ∀ L : ℝ,
      L₀ ≤ L → T ^ (3 / 2 : ℝ) ≤ L → L ≤ 2 * T ^ 2 →
      ∀ hi : ℕ, (hi : ℝ) = Real.exp L → ∀ V : ℝ, T / 2 ≤ V → V ≤ 2 * T →
      ∃ Q : Finset ℕ,
        (∀ p ∈ Q, p.Prime ∧ 1000000 ≤ p ∧ Real.log (p : ℝ) ≤ 2 * T ^ (1 / 10000000 : ℝ)) ∧
        3000 ≤ Q.card ∧ V ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) ∧
        (Q.card : ℝ) ≤ V ^ (9999999 / 10000000 : ℝ) ∧
        2 ≤ Q.toList.prod ∧ (Q.toList.prod : ℝ) ≤ Real.exp (V / 50) ∧
        (∀ p ∈ Q, (tailDensityMask A N p).card / (p : ℝ) ≤ 2 / 3) ∧
        (∀ n ∈ positiveSummandTail A (summandTailCutoff L) hi,
          ∀ p ∈ Q, (n : ZMod p) ∈ tailDensityMask A N p) := by
  obtain ⟨N, L₀, hblocks⟩ := exists_eventual_density_prime_block hsize hA hB h C hM
  let D := 8 + 8 / Real.log 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hnum : ∀ᶠ V : ℝ in atTop,
      (∀ (z : ℕ) (P : Finset ℕ), 0 < z →
        V ^ (1 / 10000000 : ℝ) / 2 ≤ Real.log (2 * (z : ℝ)) →
        Real.log (2 * (z : ℝ)) ≤ 8 * V ^ (1 / 10000000 : ℝ) →
        (z : ℝ) ≤ D * Real.log z * P.card → amplificationPrimeCount V z ≤ P.card) ∧
      3000000 ≤ V ^ (9999999 / 10000000 : ℝ) ∧ 0 < V := by
    filter_upwards [eventual_amplification_prime_count_available D hD,
      (tendsto_rpow_atTop (show (0 : ℝ) < 9999999 / 10000000 by norm_num)).eventually_ge_atTop 3000000,
      eventually_gt_atTop (0 : ℝ)] with V hs hp hV
    exact ⟨hs, hp, hV⟩
  obtain ⟨V₀, hV₀⟩ := eventually_atTop.mp hnum
  refine ⟨N, L₀, ?_⟩
  filter_upwards [hblocks,
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10000000 by norm_num)).eventually_ge_atTop
      (max 1000000 (Real.log 2)), eventually_ge_atTop (max 4096 (2 * V₀))]
    with T hblock hU hT
  intro L hL hTL hLU hi hhi V hVlo hVhi
  have hTbig : 4096 ≤ T := (le_max_left _ _).trans hT
  have hTp : 0 < T := by linarith
  have hVlarge : V₀ ≤ V := by have := (le_max_right _ _).trans hT; linarith
  obtain ⟨hsupply, hpower, hVp⟩ := hV₀ V hVlarge
  obtain ⟨hNlo, z, P, hz, hPne, hPband, hrange, hpop, hbal⟩ := hblock L hL hTL hLU hi hhi
  have hlogs := primeBlock_log_bounds P z (T ^ (1 / 10000000 : ℝ)) hz hPne hPband hrange
  have hlogbounds := small_primeBlock_log_bounds T V z hTp hVlo hVhi
    ((le_max_right _ _).trans hU) (by omega) hlogs.1 hlogs.2
  have hcounts := amplificationPrimeCount_bounds V z hVp hlogbounds.1 hlogbounds.2 hpower
  have hcount := hsupply z P (by omega) hlogbounds.1 hlogbounds.2 hpop
  obtain ⟨Q, hQP, hcard, hQprime, hprod2, hprod⟩ := exists_amplification_prime_subset P z V hz hVp.le
    (fun p hp => (logPrimeBand_mem (hPband hp)).1) (fun p hp => (hrange p hp).2) hcount (by omega)
  have hQband : Q ⊆ logPrimeBand (T ^ (1 / 10000000 : ℝ)) := hQP.trans hPband
  have hUT : T ^ (1 / 10000000 : ℝ) ≤ T := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ T)
      (show (1 / 10000000 : ℝ) ≤ 1 by norm_num)
  have hQcut : Q ⊆ Nat.primesLE (tailCollisionCutoff L) := hQband.trans
    (logPrimeBand_subset_tailCollisionCutoff T L _ hTbig hTL hLU hUT)
  refine ⟨Q, ?_, by omega, ?_, ?_, hprod2, hprod, ?_, ?_⟩
  · intro p hp
    have hb := logPrimeBand_mem (hQband hp)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hb.1.pos
    have he := (Real.lt_log_iff_exp_lt hp0).mp hb.2.1
    have hm : (1000000 : ℝ) ≤ p := by
      have hu := (le_max_left _ _).trans hU
      linarith [Real.add_one_le_exp (T ^ (1 / 10000000 : ℝ))]
    exact ⟨hQprime p hp, by exact_mod_cast hm, hb.2.2⟩
  · simpa only [hcard] using hcounts.2.1
  · simpa only [hcard] using hcounts.2.2
  · intro p hp
    exact tailDensityMask_density A N p (hQprime p hp).pos (hbal p (hQP hp)).2
  · intro n hn p hp
    apply positiveSummandTail_mem_mask A N (summandTailCutoff L) hi p (hQprime p hp).pos _ hn
    exact (Nat.add_le_add_left (Nat.le_of_mem_primesLE (hQcut hp)) N).trans hNlo

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/OriginalParameterChoice.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

noncomputable def originalMomentOrder (L V : ℝ) : ℕ := 2 * ⌈L / (2 * V)⌉₊ + 10
noncomputable def originalHolderOrder (V : ℝ) : ℕ := ⌊V ^ (1 / 1000000 : ℝ)⌋₊
noncomputable def originalFrequencyCutoff (V : ℝ) : ℕ := ⌈Real.exp (27 * V / 2)⌉₊

theorem originalMomentOrder_even (L V : ℝ) : Even (originalMomentOrder L V) := by
  refine ⟨⌈L / (2 * V)⌉₊ + 5, ?_⟩
  dsimp [originalMomentOrder]
  omega

theorem originalMomentOrder_scale (L V : ℝ) (hL : 0 ≤ L) (hV : 0 < V) :
    10 ≤ originalMomentOrder L V ∧
      L ≤ ((originalMomentOrder L V - 10 : ℕ) : ℝ) * V ∧
      (originalMomentOrder L V : ℝ) * V ≤ L + 12 * V := by
  let k := ⌈L / (2 * V)⌉₊
  have hceil := Nat.le_ceil (L / (2 * V))
  have hceilU := (Nat.ceil_lt_add_one (div_nonneg hL (by positivity : 0 ≤ 2 * V))).le
  have hlo := (div_le_iff₀ (show 0 < 2 * V by positivity)).mp hceil
  have hhi := (le_div_iff₀ (show 0 < 2 * V by positivity)).mp
    (show (k : ℝ) - 1 ≤ L / (2 * V) by dsimp [k]; linarith)
  have hsub : originalMomentOrder L V - 10 = 2 * k := by dsimp [originalMomentOrder, k]; omega
  refine ⟨by dsimp [originalMomentOrder]; omega, ?_, ?_⟩
  · rw [hsub]
    push_cast
    nlinarith only [hlo]
  · dsimp [originalMomentOrder]
    push_cast
    dsimp [k] at hhi
    nlinarith only [hhi]

theorem originalMomentOrder_size (L V : ℝ) (hV : 0 < V)
    (hlo : V ^ (8 / 5 : ℝ) / 2 ≤ L) (hhi : L ≤ (9 / 5 : ℝ) * V ^ (8 / 5 : ℝ))
    (hlarge : 60 ≤ V ^ (3 / 5 : ℝ)) :
    V ^ (3 / 5 : ℝ) / 2 ≤ (originalMomentOrder L V : ℝ) ∧
      (originalMomentOrder L V : ℝ) ≤ 2 * V ^ (3 / 5 : ℝ) := by
  have hpow : V ^ (8 / 5 : ℝ) = V * V ^ (3 / 5 : ℝ) := by
    rw [show (8 / 5 : ℝ) = 1 + 3 / 5 by norm_num, Real.rpow_add hV, Real.rpow_one]
  have hL : 0 ≤ L := (by positivity : 0 ≤ V ^ (8 / 5 : ℝ) / 2).trans hlo
  obtain ⟨hk, hlow, hupp⟩ := originalMomentOrder_scale L V hL hV
  have hsub : ((originalMomentOrder L V - 10 : ℕ) : ℝ) = (originalMomentOrder L V : ℝ) - 10 := by
    rw [Nat.cast_sub hk]
    norm_num
  rw [hpow] at hlo hhi
  rw [hsub] at hlow
  constructor
  · apply (mul_le_mul_iff_right₀ hV).mp
    nlinarith only [hlow, hlo, hV.le]
  · apply (mul_le_mul_iff_right₀ hV).mp
    nlinarith only [hupp, hhi, mul_nonneg hV.le (sub_nonneg.mpr hlarge)]

theorem originalHolderOrder_bounds (V : ℝ) (hV : 0 ≤ V)
    (hlarge : 2 ≤ V ^ (1 / 1000000 : ℝ)) :
    1 ≤ originalHolderOrder V ∧
      V ^ (1 / 1000000 : ℝ) / 2 ≤ (originalHolderOrder V : ℝ) ∧
      (originalHolderOrder V : ℝ) ≤ V ^ (1 / 1000000 : ℝ) := by
  refine ⟨(Nat.one_le_floor_iff _).mpr (by linarith), ?_, Nat.floor_le (Real.rpow_nonneg hV _)⟩
  have hh := Nat.sub_one_lt_floor (V ^ (1 / 1000000 : ℝ))
  change V ^ (1 / 1000000 : ℝ) - 1 < (originalHolderOrder V : ℝ) at hh
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/OriginalProductScale.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem primeSubsetProducts_log_bounds (P : Finset ℕ) (k z M : ℕ)
    (hz : 0 < z) (hP : ∀ p ∈ P, p.Prime)
    (hrange : ∀ p ∈ P, z ≤ p ∧ p ≤ 2 * z) (hM : M ∈ primeSubsetProducts P k) :
    (k : ℝ) * Real.log z ≤ Real.log (M : ℝ) ∧
      Real.log (M : ℝ) ≤ (k : ℝ) * (Real.log z + Real.log 2) := by
  obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hM
  obtain ⟨hQP, hcard⟩ := Finset.mem_powersetCard.mp hQ
  have hlog : Real.log ((∏ p ∈ Q, p : ℕ) : ℝ) = ∑ p ∈ Q, Real.log (p : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (hP p (hQP hp)).ne_zero
  rw [hlog]
  constructor
  · have hh := Finset.sum_le_sum (s := Q) (fun (p : ℕ) hp =>
      Real.log_le_log (show (0 : ℝ) < z by exact_mod_cast hz)
        (show (z : ℝ) ≤ p by exact_mod_cast (hrange p (hQP hp)).1))
    simpa only [Finset.sum_const, nsmul_eq_mul, hcard] using hh
  · have hh := Finset.sum_le_sum (s := Q) (fun (p : ℕ) hp =>
      Real.log_le_log (show (0 : ℝ) < p by exact_mod_cast (hP p (hQP hp)).pos)
        (show (p : ℝ) ≤ 2 * z by exact_mod_cast (hrange p (hQP hp)).2))
    have hz0 : (z : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hz)
    rw [Real.log_mul (by norm_num) hz0] at hh
    simpa only [Finset.sum_const, nsmul_eq_mul, hcard, add_comm] using hh

theorem original_prime_product_scale (P : Finset ℕ) (z : ℕ) (L V : ℝ)
    (hz : 0 < z) (hV : 0 < V) (hLV : Real.log (z : ℝ) = V) (hL : 0 ≤ L)
    (hP : ∀ p ∈ P, p.Prime) (hrange : ∀ p ∈ P, z ≤ p ∧ p ≤ 2 * z)
    (hklog : (originalMomentOrder L V : ℝ) * Real.log 2 ≤ V) :
    ∀ M ∈ primeSubsetProducts P (originalMomentOrder L V),
      Real.exp (10 * V) ≤ (M : ℝ) / Real.exp L ∧
      (M : ℝ) / Real.exp L ≤ Real.exp (13 * V) := by
  intro M hM
  have hb := primeSubsetProducts_log_bounds P (originalMomentOrder L V) z M hz hP hrange hM
  rw [hLV] at hb
  have hMpos : 0 < M := by
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hM
    exact Finset.prod_pos (fun p hp => (hP p ((Finset.mem_powersetCard.mp hQ).1 hp)).pos)
  have hratio : 0 < (M : ℝ) / Real.exp L := div_pos (by exact_mod_cast hMpos) (Real.exp_pos _)
  obtain ⟨hk, hlo, hhi⟩ := originalMomentOrder_scale L V hL hV
  have hsub : ((originalMomentOrder L V - 10 : ℕ) : ℝ) = (originalMomentOrder L V : ℝ) - 10 := by
    rw [Nat.cast_sub hk]; norm_num
  rw [hsub] at hlo
  constructor
  · apply (Real.le_log_iff_exp_le hratio).mp
    rw [Real.log_div (by exact_mod_cast (Nat.ne_of_gt hMpos)) (Real.exp_ne_zero _), Real.log_exp]
    nlinarith only [hb.1, hlo]
  · apply (Real.log_le_iff_le_exp hratio).mp
    rw [Real.log_div (by exact_mod_cast (Nat.ne_of_gt hMpos)) (Real.exp_ne_zero _), Real.log_exp]
    nlinarith only [hb.2, hhi, hklog]

theorem originalFrequencyCutoff_bounds (V : ℝ) (hV : 2 ≤ V) :
    1 ≤ originalFrequencyCutoff V ∧ (originalFrequencyCutoff V : ℝ) ≤ Real.exp (14 * V) := by
  have hpos : 0 < Real.exp (27 * V / 2) := Real.exp_pos _
  refine ⟨(Nat.one_le_ceil_iff).mpr hpos, ?_⟩
  have hceil := (Nat.ceil_lt_add_one hpos.le).le
  have he : 1 ≤ Real.exp (27 * V / 2) := Real.one_le_exp (by linarith)
  have h2 : 2 ≤ Real.exp (V / 2) := by linarith [Real.add_one_le_exp (V / 2)]
  have hh := mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg (27 * V / 2))
  have heq : Real.exp (27 * V / 2) * Real.exp (V / 2) = Real.exp (14 * V) := by
    rw [← Real.exp_add]; congr 1; ring
  change (originalFrequencyCutoff V : ℝ) ≤ _
  change (⌈Real.exp (27 * V / 2)⌉₊ : ℝ) ≤ _
  rw [heq] at hh
  linarith

theorem originalFrequencyCutoff_covers (V B R Q : ℝ)
    (hR : 0 ≤ R) (hQ : 0 ≤ Q) (hRU : R ≤ Real.exp (13 * V))
    (hQU : Q ≤ Real.exp (V / 50)) (hB : B ^ 2 ≤ Real.exp (12 * V / 25)) :
    B ^ 2 * R * Q ≤ (originalFrequencyCutoff V : ℝ) := by
  apply le_trans _ (Nat.le_ceil (Real.exp (27 * V / 2)))
  have hh := mul_le_mul (mul_le_mul hB hRU hR (Real.exp_nonneg _)) hQU hQ
    (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
  have heq : Real.exp (12 * V / 25) * Real.exp (13 * V) * Real.exp (V / 50) =
      Real.exp (27 * V / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  exact heq ▸ hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/OriginalEndpointTransfer.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem local_tail_size_transfer (a L V : ℝ) (ha : 0 ≤ a) (hL : 0 < L)
    (hLU : L ≤ 2 * V ^ 2) :
    (a / 8) * Real.exp (L / 2) / V ^ 6 ≤ a * Real.exp (L / 2) / L ^ 3 := by
  have hp : L ^ 3 ≤ 8 * V ^ 6 := by
    have hh := pow_le_pow_left₀ hL.le hLU 3
    nlinarith only [hh]
  calc
    (a / 8) * Real.exp (L / 2) / V ^ 6 = a * Real.exp (L / 2) / (8 * V ^ 6) := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hp

theorem dyadic_block_card_le (P : Finset ℕ) (z : ℕ)
    (hP : ∀ p ∈ P, z ≤ p ∧ p < 2 * z) : P.card ≤ z := by
  have hsub : P ⊆ Finset.Ico z (2 * z) := fun p hp => Finset.mem_Ico.mpr (hP p hp)
  have hh := Finset.card_le_card hsub
  simp only [Nat.card_Ico] at hh
  omega

theorem doubled_prime_endpoint_le_exp (z : ℕ) (hz : 0 < z) :
    ((2 * z : ℕ) : ℝ) ≤ Real.exp (Real.log z + 1) := by
  rw [Real.exp_add, Real.exp_log (by exact_mod_cast hz)]
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.mpr he) (Nat.cast_nonneg (α := ℝ) z)]

theorem original_upper_endpoint_power (z : ℕ) (L V : ℝ)
    (hz : 0 < z) (hV : 0 < V) (hLV : Real.log (z : ℝ) = V) (hL : 0 ≤ L)
    (hklog : (originalMomentOrder L V : ℝ) * Real.log 2 ≤ V) (h13 : 13 * V ≤ L) :
    (((2 * z : ℕ) : ℝ) ^ originalMomentOrder L V) ≤ Real.exp (2 * L) := by
  have hzpos : 0 < 2 * (z : ℝ) := by positivity
  have he : Real.log (2 * (z : ℝ)) = V + Real.log 2 := by
    rw [Real.log_mul (by norm_num) (by exact_mod_cast (Nat.ne_of_gt hz)), hLV, add_comm]
  push_cast
  rw [← Real.exp_log hzpos, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  rw [he]
  have hu := (originalMomentOrder_scale L V hL hV).2.2
  nlinarith only [hu, hklog, h13]

theorem original_tail_weight_cutoff (L V B Q : ℝ) (hV : 0 < V)
    (h13 : 13 * V ≤ L) (hQ : 0 < Q) (hQU : Q ≤ Real.exp (V / 50))
    (hB : B ^ 2 ≤ Real.exp (12 * V / 25)) : B ^ 2 < Real.exp L / Q := by
  apply (lt_div_iff₀ hQ).mpr
  have hh := mul_le_mul hB hQU hQ.le (Real.exp_nonneg _)
  have he : Real.exp (12 * V / 25) * Real.exp (V / 50) = Real.exp (V / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he] at hh
  exact hh.trans_lt (Real.exp_lt_exp.mpr (by linarith))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialHalfBulkProduct.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem initialHalfBulkWeight_product_lower {P : Type*} (value : P → ℕ)
    (hvalue : ∀ p, 0 < value p) (b d : ℕ) (cb cd : ℝ) (sl sr : Fin d → P)
    (bulk : Fin (b + b) → P)
    (h : initialHalfBulkWeight value b d cb cd sl sr bulk ≠ 0) :
    Real.exp (2 * cb - 2) ≤ ((∏ i, value (bulk i) : ℕ) : ℝ) := by
  let y : MovingRegularSlot 0 (0 + 0) (b + b) → P :=
    fun j => Sum.elim Fin.elim0 bulk j.2
  have he : (initialHalfBulkWeight value b d cb cd sl sr bulk : ℂ) =
      initialMovingCutoffWeight value b d 0 cb cd sl sr y := by
    exact Complex.ofReal_mul _ _
  have hh : initialMovingCutoffWeight value b d 0 cb cd sl sr y ≠ 0 := by
    rw [← he]
    exact Complex.ofReal_ne_zero.mpr h
  have hl := initialMovingCutoffWeight_bulk_product_lower value hvalue b d 0 cb cd sl sr y hh
  exact le_of_lt (by simpa only [y, Sum.elim_inr, Nat.cast_prod] using hl)

theorem initialHalfBulkProduct_product_lower {P : Type*} (value : P → ℕ)
    (hvalue : ∀ p, 0 < value p) (b d : ℕ) (cb cd : ℝ) (sl sr : Fin d → P)
    (n : ℕ) (slot : TreeLeafIndex n × Fin (b + b) → P)
    (h : initialHalfBulkProduct value b d cb cd sl sr n slot ≠ 0) :
    Real.exp ((2 ^ n : ℕ) * (2 * cb - 2)) ≤ ((∏ j, value (slot j) : ℕ) : ℝ) := by
  induction n with
  | zero =>
    have hl := initialHalfBulkWeight_product_lower value hvalue b d cb cd sl sr
      (fun i => slot ((), i)) h
    have hp := Fintype.prod_prod_type (fun j : Unit × Fin (b + b) => value (slot j))
    simp only [Fintype.prod_unique] at hp
    rw [pow_zero, Nat.cast_one, one_mul]
    change Real.exp (2 * cb - 2) ≤ ↑(∏ j : Unit × Fin (b + b), value (slot j))
    simp only [finite_univ_canonical] at hp hl ⊢
    rw [hp]
    exact hl
  | succ n ih =>
    have hL := ih (fun j => slot (.inl j.1, j.2)) (left_ne_zero_of_mul h)
    have hR := ih (fun j => slot (.inr j.1, j.2)) (right_ne_zero_of_mul h)
    have he : Real.exp ((2 ^ (n + 1) : ℕ) * (2 * cb - 2)) =
        Real.exp ((2 ^ n : ℕ) * (2 * cb - 2)) * Real.exp ((2 ^ n : ℕ) * (2 * cb - 2)) := by
      rw [← Real.exp_add, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
      congr 1
      ring
    rw [he]
    convert mul_le_mul hL hR (Real.exp_nonneg _) (Nat.cast_nonneg _) using 1
    rw [← Nat.cast_mul]
    congr 1
    have hp := Fintype.prod_prod_type
      (fun j : (TreeLeafIndex n ⊕ TreeLeafIndex n) × Fin (b + b) => value (slot j))
    have hs := Fintype.prod_sum_type
      (fun j : TreeLeafIndex n ⊕ TreeLeafIndex n => ∏ i : Fin (b + b), value (slot (j, i)))
    have hpL := Fintype.prod_prod_type
      (fun j : TreeLeafIndex n × Fin (b + b) => value (slot (.inl j.1, j.2)))
    have hpR := Fintype.prod_prod_type
      (fun j : TreeLeafIndex n × Fin (b + b) => value (slot (.inr j.1, j.2)))
    simp only [finite_univ_canonical] at hp hs hpL hpR ⊢
    exact hp.trans (hs.trans (congrArg₂ (· * ·) hpL.symm hpR.symm))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialMovingOriginalFactor.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem movingOriginalLeaf_initial_halves {P I : Type}
    (value : P → ℕ) (b d r : ℕ) (cb cd : ℝ) (sl sr : Fin d → P) (fallback : P)
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (g : ∀ i, ZMod (q i) → ℂ)
    (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (x : MovingSlotState P) (s : ℤ) :
    movingOriginalLeaf value q (initialMovingDataCutoff value b d r cb cd sl sr fallback)
      g Dq S ψ X lo hi x s =
    (initialMovingRealWeight value b d r cb cd sl sr
      (initialRegularFromList b r fallback x.data.regularSlots) : ℂ) *
      movingOriginalLeaf value q (fun _ s => if s = 0 then 0 else 1) g Dq S ψ X lo hi x s := by
  unfold movingOriginalLeaf movingWindowLeaf movingDataLeaf
  dsimp only
  rw [initialMovingDataCutoff_factor]
  split_ifs <;> ring

theorem movingFrequencyCoefficient_original_initial_halves {P I : Type} [Fintype P]
    (value : P → ℕ) (b d r : ℕ) (cb cd : ℝ) (sl sr : Fin d → P) (fallback : P)
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (g : ∀ i, ZMod (q i) → ℂ)
    (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (outside : List ℕ) (μ : ℕ → P → ℝ) (childBound pivotBound V : ℕ → ℕ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n a : ℕ) (s : ℤ)
    (small : TreeLeafTuple (List P) n) (slot : TreeLeafIndex n × Fin (b + b) → P)
    (hsmall : MovingLeafLengthEq n small a) (hlen : a + 4 * n = r + r) (XL XR : ℕ) :
    movingFrequencyCoefficient value outside μ childBound pivotBound V
      (movingOriginalLeaf value q (initialMovingDataCutoff value b d r cb cd sl sr fallback)
        g Dq S ψ X lo hi) φ G n s small (bulkSlotLeaves n (b + b) slot) XL XR =
    (initialHalfBulkProduct value b d cb cd sl sr n slot : ℂ) *
      movingFrequencyCoefficient value outside μ childBound pivotBound V
        (movingOriginalLeaf value q (fun _ s => if s = 0 then 0 else 1) g Dq S ψ X lo hi)
        φ G n s small (bulkSlotLeaves n (b + b) slot) XL XR := by
  have he : movingOriginalLeaf value q (initialMovingDataCutoff value b d r cb cd sl sr fallback)
      g Dq S ψ X lo hi = fun x s =>
      (initialMovingRealWeight value b d r cb cd sl sr
        (initialRegularFromList b r fallback x.data.regularSlots) : ℂ) *
      movingOriginalLeaf value q (fun _ s => if s = 0 then 0 else 1) g Dq S ψ X lo hi x s := by
    funext x s
    exact movingOriginalLeaf_initial_halves value b d r cb cd sl sr fallback q g Dq S ψ X lo hi x s
  rw [he]
  exact movingFrequencyCoefficient_initial_halves value b d r cb cd sl sr fallback outside μ
    childBound pivotBound V _ φ G n a s small slot hsmall hlen XL XR

theorem movingFrequencyCoefficient_original_initial_product_lower {P I : Type} [Fintype P]
    (value : P → ℕ) (hvalue : ∀ p, 0 < value p)
    (b d r : ℕ) (cb cd : ℝ) (sl sr : Fin d → P) (fallback : P)
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (g : ∀ i, ZMod (q i) → ℂ)
    (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (outside : List ℕ) (μ : ℕ → P → ℝ) (childBound pivotBound V : ℕ → ℕ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n a : ℕ) (s : ℤ)
    (small : TreeLeafTuple (List P) n) (slot : TreeLeafIndex n × Fin (b + b) → P)
    (hsmall : MovingLeafLengthEq n small a) (hlen : a + 4 * n = r + r) (XL XR : ℕ)
    (h : movingFrequencyCoefficient value outside μ childBound pivotBound V
      (movingOriginalLeaf value q (initialMovingDataCutoff value b d r cb cd sl sr fallback)
        g Dq S ψ X lo hi) φ G n s small (bulkSlotLeaves n (b + b) slot) XL XR ≠ 0) :
    Real.exp ((2 ^ n : ℕ) * (2 * cb - 2)) ≤ ((∏ j, value (slot j) : ℕ) : ℝ) := by
  rw [movingFrequencyCoefficient_original_initial_halves value b d r cb cd sl sr fallback
    q g Dq S ψ X lo hi outside μ childBound pivotBound V φ G n a s small slot hsmall hlen XL XR] at h
  apply initialHalfBulkProduct_product_lower value hvalue b d cb cd sl sr n slot
  exact Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul h)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialMovingTemplateProduct.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem movingLeafLengthEq_map {P Q : Type*} (f : P → Q) (n : ℕ)
    (x : TreeLeafTuple (List P) n) (a : ℕ) (hx : MovingLeafLengthEq n x a) :
    MovingLeafLengthEq n (treeLeafMap (List.map f) n x) a := by
  induction n with
  | zero => simpa only [MovingLeafLengthEq, treeLeafMap, List.length_map] using hx
  | succ n ih => exact ⟨ih x.1 hx.1, ih x.2 hx.2⟩

theorem bulkSlotLeaves_length_eq {P : Type*} (n m : ℕ)
    (slot : TreeLeafIndex n × Fin m → P) :
    MovingLeafLengthEq n (bulkSlotLeaves n m slot) m := by
  induction n with
  | zero => exact List.length_ofFn
  | succ n ih =>
    change MovingLeafLengthEq n (bulkSlotLeaves n m (fun j => slot (.inl j.1, j.2))) m ∧
      MovingLeafLengthEq n (bulkSlotLeaves n m (fun j => slot (.inr j.1, j.2))) m
    exact ⟨ih _, ih _⟩

theorem movingTemplateCoefficient_original_initial_bulk_lower {P I : Type} [Fintype P]
    (value : P → ℕ) (hvalue : ∀ p, 0 < value p)
    (b d r : ℕ) (cb cd : ℝ) (sl sr : Fin d → P) (fallback : P)
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (g : ∀ i, ZMod (q i) → ℂ)
    (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (outside : List ℕ) (μ : ℕ → P → ℝ) (childBound pivotBound V : ℕ → ℕ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n a : ℕ) (s : ℤ)
    (y : MovingRegularSlot n a (b + b) → P) (hlen : a + 4 * n = r + r) (XL XR : ℕ)
    (h : movingTemplateCoefficient value outside μ childBound pivotBound V
      (movingOriginalLeaf value q (initialMovingDataCutoff value b d r cb cd sl sr fallback)
        g Dq S ψ X lo hi) φ G n a (b + b) s y XL XR ≠ 0) :
    Real.exp ((2 ^ n : ℕ) * (2 * cb - 2)) ≤
      ((∏ j : TreeLeafIndex n × Fin (b + b), value (y (j.1, .inr j.2)) : ℕ) : ℝ) := by
  unfold movingTemplateCoefficient at h
  rw [bulkSlotLeaves_map] at h
  exact movingFrequencyCoefficient_original_initial_product_lower value hvalue b d r cb cd sl sr
    fallback q g Dq S ψ X lo hi outside μ childBound pivotBound V φ G n a s _ _
    (movingLeafLengthEq_map y n _ a (bulkSlotLeaves_length_eq n a _)) hlen XL XR h

theorem movingTemplateCoefficient_original_initial_full_lower {P I : Type} [Fintype P]
    (value : P → ℕ) (hvalue : ∀ p, 0 < value p)
    (b d r : ℕ) (cb cd : ℝ) (sl sr : Fin d → P) (fallback : P)
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (g : ∀ i, ZMod (q i) → ℂ)
    (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (outside : List ℕ) (μ : ℕ → P → ℝ) (childBound pivotBound V : ℕ → ℕ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n a : ℕ) (s : ℤ)
    (u : TreeLeafIndex n × Fin 4 → P) (y : MovingRegularSlot n a (b + b) → P)
    (hlen : 4 + a + 4 * n = r + r)
    (lower : TreeLeafIndex n × Fin a → ℝ)
    (hlower : ∀ j, Real.exp (lower j) ≤ (value (y (j.1, .inl j.2)) : ℝ)) (XL XR : ℕ)
    (h : movingTemplateCoefficient value outside μ childBound pivotBound V
      (movingOriginalLeaf value q (initialMovingDataCutoff value b d r cb cd sl sr fallback)
        g Dq S ψ X lo hi) φ G n (4 + a) (b + b) s
          (movingRestoreSample n a (b + b) u y) XL XR ≠ 0) :
    Real.exp ((∑ j, lower j) + (2 ^ n : ℕ) * (2 * cb - 2)) ≤
      ((∏ i, value (y i) : ℕ) : ℝ) := by
  have hb := movingTemplateCoefficient_original_initial_bulk_lower value hvalue b d r cb cd sl sr
    fallback q g Dq S ψ X lo hi outside μ childBound pivotBound V φ G n (4 + a) s
    (movingRestoreSample n a (b + b) u y) hlen XL XR h
  have he : (∏ j : TreeLeafIndex n × Fin (b + b),
      value (movingRestoreSample n a (b + b) u y (j.1, .inr j.2))) =
      ∏ j : TreeLeafIndex n × Fin (b + b), value (y (j.1, .inr j.2)) := by
    apply Finset.prod_congr rfl
    intro j _
    change value (movingRestoreSample n a (b + b) u y
      (movingTemplateBulk n (4 + a) (b + b) j)) = _
    rw [movingRestoreSample_bulk]
    rfl
  rw [he] at hb
  have hs := movingTemplate_small_product_lower value n a (b + b) y lower hlower
  rw [Real.exp_add]
  convert mul_le_mul hs hb (Real.exp_nonneg _) (Nat.cast_nonneg _) using 1
  rw [← Nat.cast_mul]
  congr 1
  simp only [MovingRegularSlot, Fintype.prod_prod_type, Fintype.prod_sum_type,
    Finset.prod_mul_distrib]

theorem movingSymmetrizedTemplateCoefficient_original_initial_full_lower {P I : Type} [Fintype P]
    (value : P → ℕ) (hvalue : ∀ p, 0 < value p)
    (b d r : ℕ) (cb cd : ℝ) (sl sr : Fin d → P) (fallback : P)
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (g : ∀ i, ZMod (q i) → ℂ)
    (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (outside : List ℕ) (μ : ℕ → P → ℝ) (childBound pivotBound V : ℕ → ℕ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n a : ℕ) (s : ℤ)
    (u : TreeLeafIndex n × Fin 4 → P) (y : MovingRegularSlot n a (b + b) → P)
    (hlen : 4 + a + 4 * n = r + r)
    (lower : TreeLeafIndex n × Fin a → ℝ)
    (hlower : ∀ j, Real.exp (lower j) ≤ (value (y (j.1, .inl j.2)) : ℝ)) (XL XR : ℕ)
    (h : movingSymmetrizedTemplateCoefficient value outside μ childBound pivotBound V
      (movingOriginalLeaf value q (initialMovingDataCutoff value b d r cb cd sl sr fallback)
        g Dq S ψ X lo hi) φ G n a (b + b) s u y XL XR ≠ 0) :
    Real.exp ((∑ j, lower j) + (2 ^ n : ℕ) * (2 * cb - 2)) ≤
      ((∏ i, value (y i) : ℕ) : ℝ) := by
  obtain ⟨e, he⟩ := mixedBulkSymmetrize_ne_zero n (b + b)
    (movingTemplateBulk n a (b + b)) _ 0 y 0 0 h
  have hl (j : TreeLeafIndex n × Fin a) : Real.exp (lower j) ≤
      (value (selectedBulkSample (movingTemplateBulk n a (b + b)) e y (j.1, .inl j.2)) : ℝ) := by
    rw [selectedBulkSample_template_small]
    exact hlower j
  have hp := movingTemplateCoefficient_original_initial_full_lower value hvalue b d r cb cd sl sr
    fallback q g Dq S ψ X lo hi outside μ childBound pivotBound V φ G n a s u
    (selectedBulkSample (movingTemplateBulk n a (b + b)) e y) hlen lower hl XL XR he
  rwa [selectedBulkSample_prod] at hp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialSelectedPrior.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem smoothGiantPrior_log_distance (P : Finset ℕ) (G : ℝ) (q : P)
    (hq : smoothGiantPrior P logCellProfile G q ≠ 0) :
    |Real.log (q : ℝ) - G| ≤ 1 := by
  by_contra hn
  have hz := logCellProfile_zero_outside (Real.log (q : ℝ) - G) (le_of_not_ge hn)
  apply hq
  simp only [smoothGiantPrior, hz, mul_zero, zero_div]

theorem smoothGiantPrior_prime_bound (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime)
    (G : ℝ) (q : P) : (q : ℝ) * smoothGiantPrior P logCellProfile G q ≤
      Real.exp (smoothGiantLogNormalizer P logCellProfile G) := by
  rw [smoothGiantPrior_cancel_prime P hP]
  exact mul_le_of_le_one_right (Real.exp_nonneg _) (logCellProfile_le_one _)

theorem SelectedSmallTailCell.prior_properties
    {A B : Set ℕ} {N hi j : ℕ} {a C L X target : ℝ} {D : Finset ℕ}
    (h : SelectedSmallTailCell A B N a C L X hi D target j)
    (P : Finset ℕ)
    (hsub : selectedTailCellPrimes A B N X hi D j ⊆ P) :
    let μ := primeSubsetPrior P (selectedTailCellPrimes A B N X hi D j)
    (∑ q : P, μ q) = 1 ∧
      (∀ q, 0 ≤ μ q) ∧
      (∀ q : P, (q : ℝ) * μ q ≤ Real.exp (2 * L)) ∧
      (∀ q : P, μ q ≠ 0 → |Real.log (q : ℝ) - j| ≤ 1) ∧
      (∀ q : P, μ q ≠ 0 → (1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A N q) ∧
        residueDensity (tailDensityMask A N q) ≤ 2 / 3) := by
  intro μ
  obtain ⟨_, _, _, _hmass, hpos, hnorm, hprop⟩ := h
  refine ⟨primeSubsetPrior_mass P _ hsub hpos.ne', primeSubsetPrior_nonneg P _, ?_, ?_, ?_⟩
  · intro q
    exact (prime_mul_primeSubsetPrior_le P _ q).trans hnorm
  · intro q hq
    have hmem := primeSubsetPrior_support P _ q hq
    obtain ⟨hp, hlo, hhi, _, _⟩ := hprop q hmem
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hp.pos
    have hl : (j : ℝ) < Real.log (q : ℝ) := (Real.lt_log_iff_exp_lt hq0).mpr hlo
    have hu : Real.log (q : ℝ) ≤ (j : ℝ) + 1 := (Real.log_le_iff_le_exp hq0).mpr hhi
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro q hq
    have hmem := primeSubsetPrior_support P _ q hq
    obtain ⟨hp, _, _, hlo, hhi⟩ := hprop q hmem
    exact (tailDensityMask_balanced_iff A N q hp.pos).mpr ⟨hlo, hhi⟩

end Ostmann

end OAI

end
