import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart033
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart034
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart035
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart036

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKSupportReduction

noncomputable section

open Classical Finset Filter

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem signedError_sq_le_lowOmega_twoGCD_support_truncated_kscale
    {ι : Type*} {κ k i j : ℕ} (A : ℕ)
    {T : ι → ℝ} {N : ι → Finset ℕ} {β : ι → ℕ → ℝ}
    (hSW : BetaCoprimeSWFamily κ T N β) (hT : ∀ z, 1 ≤ T z)
    (hN : ∀ z, ∀ n ∈ N z, T z ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T z)
    (hβ : ∀ z, ∀ n ∈ N z, |β z n| ≤ (fouvryTau k n : ℝ))
    {Cscale ε η : ℝ} (hCscale : 1 ≤ Cscale) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∀ z : ι, ∀ M L : ℝ,
      1 ≤ M → 1 ≤ L → 4 * M * T z = x →
      x ^ ε ≤ T z → T z ≤ x ^ (1 / 9 : ℝ) → L ≤ x ^ (5 / 9 : ℝ) →
      ∀ S Q : Finset ℕ,
      (∀ m ∈ S, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
      Q ⊆ Ioc 0 ⌊L⌋₊ → ∀ α c : ℕ → ℝ,
      (∀ m ∈ S, |α m| ≤ (fouvryTau i m : ℝ)) →
      (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
      ∀ a : ℤ, a ≠ 0 → |(a : ℝ)| ≤ Cscale*x →
      signedError S (N z) Q α (β z) c a ^ 2 ≤
        4 * (∑ m ∈ S, α m ^ 2) *
          wMaskedTruncated M (wUniformCutoff M (x ^ η)) (N z) Q
            (betaClean (β z) a) c a
            (fun t ↦ (((t.2.1.gcd t.2.2 : ℝ) ≤ x ^ η ∧
              (t.2.1.primeFactors.card : ℝ) ≤ highOmegaCutoff x ∧
              (t.2.2.primeFactors.card : ℝ) ≤ highOmegaCutoff x) ∧
              (t.1.1.gcd t.1.2 : ℝ) ≤ x ^ η) ∧
              ((wGCDData t.1.1 t.1.2 t.2.1 t.2.2).d₁ : ℝ) ≤ x ^ η) +
          x ^ 2 / Real.log x ^ A := by
  filter_upwards [
    signedError_sq_le_lowOmega_twoGCD_truncated_kscale
      (i := i) (j := j) (A + 2) hSW hT hN hβ hCscale hε hη,
    betaClean_wMaskedTruncated_largeSupport_dyadic_kscale i k j (A + 2) hη hCscale,
    eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (3 : ℝ)]
    with x hentry hsupport hx hlog
  intro z M L hM hL hscale hlow hhigh hlevel S Q hS hQ α c hα hc a ha hax
  let P : WOriginalTuple → Prop := fun t ↦
    ((t.2.1.gcd t.2.2 : ℝ) ≤ x ^ η ∧
      (t.2.1.primeFactors.card : ℝ) ≤ highOmegaCutoff x ∧
      (t.2.2.primeFactors.card : ℝ) ≤ highOmegaCutoff x) ∧
      (t.1.1.gcd t.1.2 : ℝ) ≤ x ^ η
  have hLx : L ≤ x := hlevel.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx (show (5 / 9 : ℝ) ≤ 1 by norm_num))
  have hg := hsupport M (T z) L hM (hT z) hL hscale hLx
    S (N z) Q hS (hN z) hQ α (β z) c hα (hβ z) hc a hax
    (fun t ↦ P t ∧ x ^ η < ((wGCDData t.1.1 t.1.2 t.2.1 t.2.2).d₁ : ℝ))
    (fun _ _ hp ↦ hp.2)
  have hα0 : 0 ≤ ∑ m ∈ S, α m ^ 2 := sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hgSigned :
      (∑ m ∈ S, α m ^ 2) *
        wMaskedTruncated M (wUniformCutoff M (x ^ η)) (N z) Q
          (betaClean (β z) a) c a
          (fun t ↦ P t ∧ x ^ η < ((wGCDData t.1.1 t.1.2 t.2.1 t.2.2).d₁ : ℝ)) ≤
        x ^ 2 / Real.log x ^ (A + 2) :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hα0).trans hg
  have he := hentry z M L hM hL hscale hlow hhigh hlevel
    S Q hS hQ α c hα hc a ha hax
  rw [wMaskedTruncated_eq_support_small_add_large M (x ^ η)
    (wUniformCutoff M (x ^ η)) (N z) Q (betaClean (β z) a) c a P] at he
  have hlog0 : 0 < Real.log x := by linarith
  have hpay : 5 * (x ^ 2 / Real.log x ^ (A + 2)) ≤ x ^ 2 / Real.log x ^ A := by
    rw [pow_add, div_mul_eq_div_div, ← mul_div_assoc]
    apply (div_le_iff₀ (sq_pos_of_pos hlog0)).mpr
    nlinarith [mul_nonneg (by positivity : 0 ≤ x ^ 2 / Real.log x ^ A)
      (show 0 ≤ Real.log x ^ 2 - 5 by nlinarith)]
  dsimp only [P] at he hgSigned
  linarith

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKFiveSmall

noncomputable section

open Classical Finset Filter

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem signedError_sq_le_lowOmega_five_small_truncated_kscale
    {ι : Type*} {κ k i j : ℕ} (A : ℕ)
    {T : ι → ℝ} {N : ι → Finset ℕ} {β : ι → ℕ → ℝ}
    (hSW : BetaCoprimeSWFamily κ T N β) (hT : ∀ z, 1 ≤ T z)
    (hN : ∀ z, ∀ n ∈ N z, T z ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T z)
    (hβ : ∀ z, ∀ n ∈ N z, |β z n| ≤ (fouvryTau k n : ℝ))
    {Cscale ε η : ℝ} (hCscale : 1 ≤ Cscale) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∀ z : ι, ∀ M L : ℝ,
      1 ≤ M → 1 ≤ L → 4 * M * T z = x →
      x ^ ε ≤ T z → T z ≤ x ^ (1 / 9 : ℝ) → L ≤ x ^ (5 / 9 : ℝ) →
      ∀ S Q : Finset ℕ,
      (∀ m ∈ S, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
      Q ⊆ Ioc 0 ⌊L⌋₊ → ∀ α c : ℕ → ℝ,
      (∀ m ∈ S, |α m| ≤ (fouvryTau i m : ℝ)) →
      (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
      ∀ a : ℤ, a ≠ 0 → |(a : ℝ)| ≤ Cscale*x →
      signedError S (N z) Q α (β z) c a ^ 2 ≤
        4 * (∑ m ∈ S, α m ^ 2) *
          wMaskedTruncated M (wUniformCutoff M (x ^ η)) (N z) Q
            (betaClean (β z) a) c a
            (fun t ↦ ((((t.2.1.gcd t.2.2 : ℝ) ≤ x ^ η ∧
              (t.2.1.primeFactors.card : ℝ) ≤ highOmegaCutoff x ∧
              (t.2.2.primeFactors.card : ℝ) ≤ highOmegaCutoff x) ∧
              (t.1.1.gcd t.1.2 : ℝ) ≤ x ^ η) ∧
              ((wGCDTuple t).d₁ : ℝ) ≤ x ^ η) ∧
              ((wGCDTuple t).δ₁ : ℝ) ≤ x ^ η ∧
              ((wGCDTuple t).δ₂ : ℝ) ≤ x ^ η) +
          x ^ 2 / Real.log x ^ A := by
  filter_upwards [
    signedError_sq_le_lowOmega_twoGCD_support_truncated_kscale
      (i := i) (j := j) (A + 2) hSW hT hN hβ hCscale hε hη,
    betaClean_wMaskedTruncated_modulus_support_dyadic_kscale Cscale hCscale i k j (A + 2) hη,
    Real.tendsto_log_atTop.eventually_ge_atTop (3 : ℝ)]
    with x hentry hsupport hlog
  intro z M L hM hL hscale hlow hhigh hlevel S Q hS hQ α c hα hc a ha hax
  let P : WOriginalTuple → Prop := fun t ↦
    (((t.2.1.gcd t.2.2 : ℝ) ≤ x ^ η ∧
      (t.2.1.primeFactors.card : ℝ) ≤ highOmegaCutoff x ∧
      (t.2.2.primeFactors.card : ℝ) ≤ highOmegaCutoff x) ∧
      (t.1.1.gcd t.1.2 : ℝ) ≤ x ^ η) ∧
      ((wGCDTuple t).d₁ : ℝ) ≤ x ^ η
  have hg := hsupport M (T z) L hM (hT z) hL hscale hhigh hlevel
    S (N z) Q hS (hN z) hQ α (β z) c hα (hβ z) hc a hax
    (fun t ↦ P t ∧
      (x ^ η < ((wGCDTuple t).δ₁ : ℝ) ∨ x ^ η < ((wGCDTuple t).δ₂ : ℝ)))
    (fun _ _ hp ↦ hp.2)
  have hα0 : 0 ≤ ∑ m ∈ S, α m ^ 2 := sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hgSigned :
      (∑ m ∈ S, α m ^ 2) *
        wMaskedTruncated M (wUniformCutoff M (x ^ η)) (N z) Q
          (betaClean (β z) a) c a
          (fun t ↦ P t ∧
            (x ^ η < ((wGCDTuple t).δ₁ : ℝ) ∨ x ^ η < ((wGCDTuple t).δ₂ : ℝ))) ≤
        x ^ 2 / Real.log x ^ (A + 2) :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hα0).trans hg
  have he := hentry z M L hM hL hscale hlow hhigh hlevel
    S Q hS hQ α c hα hc a ha hax
  change signedError S (N z) Q α (β z) c a ^ 2 ≤
    4 * (∑ m ∈ S, α m ^ 2) *
      wMaskedTruncated M (wUniformCutoff M (x ^ η)) (N z) Q
        (betaClean (β z) a) c a P + x ^ 2 / Real.log x ^ (A + 2) at he
  rw [wMaskedTruncated_eq_modulus_support_small_add_large M (x ^ η)
    (wUniformCutoff M (x ^ η)) (N z) Q (betaClean (β z) a) c a P] at he
  have hlog0 : 0 < Real.log x := by linarith
  have hpay : 5 * (x ^ 2 / Real.log x ^ (A + 2)) ≤ x ^ 2 / Real.log x ^ A := by
    rw [pow_add, div_mul_eq_div_div, ← mul_div_assoc]
    apply (div_le_iff₀ (sq_pos_of_pos hlog0)).mpr
    nlinarith [mul_nonneg (by positivity : 0 ≤ x ^ 2 / Real.log x ^ A)
      (show 0 ≤ Real.log x ^ 2 - 5 by nlinarith)]
  dsimp only [P] at he hgSigned
  linarith

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKFactorDifference

noncomputable section

open Classical Finset Filter

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem factorLowOmega_signedError_difference_payment_kscale (i k u v A : ℕ)
    {Cscale ε : ℝ} (hCscale : 1 ≤ Cscale) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ M T L : ℝ,
      1 ≤ M → 1 ≤ T → 1 ≤ L → x = 4 * M * T →
      x ^ ε ≤ T → L ≤ x ^ (5 / 9 : ℝ) →
      ∀ S N Q : Finset ℕ,
      (∀ m ∈ S, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
      (∀ n ∈ N, T ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T) →
      Q ⊆ Ioc 0 ⌊L⌋₊ → ∀ α β γ ζ : ℕ → ℝ,
      (∀ m ∈ S, |α m| ≤ (fouvryTau i m : ℝ)) →
      (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
      (∀ r, |γ r| ≤ (fouvryTau u r : ℝ)) →
      (∀ s, |ζ s| ≤ (fouvryTau v s : ℝ)) →
      ∀ a : ℤ, a ≠ 0 → |(a : ℝ)| ≤ Cscale*x →
      |signedError S N Q α β (factorConvolution γ ζ) a -
        signedError S N Q α β
          (factorConvolution γ (betaLowOmega ζ (highOmegaCutoff x))) a| ≤
        x / Real.log x ^ A := by
  filter_upwards [modulusHighOmega_signedError_dyadic_log_payment_kscale i k (u + v) A hCscale hε]
    with x hpay
  intro M T L hM hT hL hscale hlow hlevel S N Q hS hN hQ α β γ ζ hα hβ hγ hζ a ha hax
  rw [signedError_sub_factorLowOmega]
  exact hpay M T L hM hT hL hscale hlow hlevel S N Q hS hN hQ
    α β (factorConvolution γ (betaHighOmega ζ (highOmegaCutoff x))) hα hβ
    (fun q _ => factorConvolution_abs_le u v γ _ hγ
      (fun s => (abs_betaHighOmega_le ζ _ s).trans (hζ s)) q)
    (fun _ _ h => factorConvolution_high_nonzero h) a ha hax

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKFactored

noncomputable section

open Classical Finset Filter

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem signedError_sq_le_five_small_factored_kscale
    {ι : Type*} {κ k i u v : ℕ} (A : ℕ)
    {T : ι → ℝ} {N : ι → Finset ℕ} {β : ι → ℕ → ℝ}
    (hSW : BetaCoprimeSWFamily κ T N β) (hT : ∀ z, 1 ≤ T z)
    (hN : ∀ z, ∀ n ∈ N z, T z ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T z)
    (hβ : ∀ z, ∀ n ∈ N z, |β z n| ≤ (fouvryTau k n : ℝ))
    {Cscale ε η : ℝ} (hCscale : 1 ≤ Cscale) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∀ z : ι, ∀ M L R₀ S₀ : ℝ,
      1 ≤ M → 1 ≤ L → 4 * M * T z = x →
      x ^ ε ≤ T z → T z ≤ x ^ (1 / 9 : ℝ) → L ≤ x ^ (5 / 9 : ℝ) →
      ∀ S Q : Finset ℕ,
      (∀ m ∈ S, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
      Q ⊆ Ioc 0 ⌊L⌋₊ → ∀ α c γ ζ : ℕ → ℝ,
      (∀ m ∈ S, |α m| ≤ (fouvryTau i m : ℝ)) →
      (∀ r, |γ r| ≤ (fouvryTau u r : ℝ)) →
      (∀ s, |ζ s| ≤ (fouvryTau v s : ℝ)) →
      factorSupported R₀ γ → factorSupported S₀ ζ → c = factorConvolution γ ζ →
      ∀ a : ℤ, a ≠ 0 → |(a : ℝ)| ≤ Cscale*x →
      signedError S (N z) Q α (β z) c a ^ 2 ≤
        8 * (∑ m ∈ S, α m ^ 2) *
          wMaskedFactoredTruncated M (wUniformCutoff M (x ^ η)) (N z) Q
            (betaClean (β z) a)
            (factorConvolution γ (betaLowOmega ζ (highOmegaCutoff x)))
            γ ζ a (c2FiveSmallMask x η) R₀ S₀ (highOmegaCutoff x) +
          x ^ 2 / Real.log x ^ A := by
  filter_upwards [
    signedError_sq_le_lowOmega_five_small_truncated_kscale
      (i := i) (j := u + v) (A + 2) hSW hT hN hβ hCscale hε hη,
    factorLowOmega_signedError_difference_payment_kscale i k u v (A + 2) hCscale hε,
    Real.tendsto_log_atTop.eventually_ge_atTop (2 : ℝ)]
    with x hentry hdiff hlog
  intro z M L R₀ S₀ hM hL hscale hlow hhigh hlevel S Q hS hQ α c γ ζ
    hα hγ hζ hγs hζs hc a ha hax
  let c' := factorConvolution γ (betaLowOmega ζ (highOmegaCutoff x))
  have hc' (q : ℕ) : |c' q| ≤ (fouvryTau (u + v) q : ℝ) :=
    factorConvolution_abs_le u v γ _ hγ
      (fun s => (abs_betaLowOmega_le ζ _ s).trans (hζ s)) q
  have he := hentry z M L hM hL hscale hlow hhigh hlevel
    S Q hS hQ α c' hα (fun q _ => hc' q) a ha hax
  change signedError S (N z) Q α (β z) c' a ^ 2 ≤
    4 * (∑ m ∈ S, α m ^ 2) *
      wMaskedTruncated M (wUniformCutoff M (x ^ η)) (N z) Q
        (betaClean (β z) a) c' a (c2FiveSmallMask x η) +
      x ^ 2 / Real.log x ^ (A + 2) at he
  rw [wMaskedTruncated_eq_factored_of_eq hγs hζs rfl] at he
  have hd := hdiff M (T z) L hM (hT z) hL hscale.symm hlow hlevel
    S (N z) Q hS (hN z) hQ α (β z) γ ζ hα (hβ z) hγ hζ a ha hax
  rw [← hc] at hd
  have hlog0 : 0 < Real.log x := by linarith
  have hp : 1 ≤ Real.log x ^ (A + 2) := one_le_pow₀ (by linarith)
  have hdSq :
      (signedError S (N z) Q α (β z) c a -
        signedError S (N z) Q α (β z) c' a) ^ 2 ≤
          x ^ 2 / Real.log x ^ (A + 2) := by
    calc
      _ ≤ (x / Real.log x ^ (A + 2)) ^ 2 :=
        sq_le_sq' (abs_le.mp hd).1 (abs_le.mp hd).2
      _ = x ^ 2 / (Real.log x ^ (A + 2)) ^ 2 := div_pow _ _ _
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg x) (by positivity)
        (by nlinarith)
  have hpay : 4 * (x ^ 2 / Real.log x ^ (A + 2)) ≤ x ^ 2 / Real.log x ^ A := by
    rw [pow_add, div_mul_eq_div_div, ← mul_div_assoc]
    apply (div_le_iff₀ (sq_pos_of_pos hlog0)).mpr
    nlinarith [mul_nonneg (by positivity : 0 ≤ x ^ 2 / Real.log x ^ A)
      (show 0 ≤ Real.log x ^ 2 - 4 by nlinarith)]
  have hsquare :
      signedError S (N z) Q α (β z) c a ^ 2 ≤
        2 * signedError S (N z) Q α (β z) c' a ^ 2 +
        2 * (signedError S (N z) Q α (β z) c a -
          signedError S (N z) Q α (β z) c' a) ^ 2 := by
    nlinarith [sq_nonneg (signedError S (N z) Q α (β z) c a -
      2 * signedError S (N z) Q α (β z) c' a)]
  change signedError S (N z) Q α (β z) c a ^ 2 ≤
    8 * (∑ m ∈ S, α m ^ 2) *
      wMaskedFactoredTruncated M (wUniformCutoff M (x ^ η)) (N z) Q
        (betaClean (β z) a) c' γ ζ a (c2FiveSmallMask x η)
        R₀ S₀ (highOmegaCutoff x) + x ^ 2 / Real.log x ^ A
  linarith

theorem wellFactorable_signedError_sq_le_five_small_factored_kscale
    {ι : Type*} {κ k i j : ℕ} (A : ℕ)
    {T : ι → ℝ} {N : ι → Finset ℕ} {β : ι → ℕ → ℝ}
    (hSW : BetaCoprimeSWFamily κ T N β) (hT : ∀ z, 1 ≤ T z)
    (hN : ∀ z, ∀ n ∈ N z, T z ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T z)
    (hβ : ∀ z, ∀ n ∈ N z, |β z n| ≤ (fouvryTau k n : ℝ))
    {Cscale ε η : ℝ} (hCscale : 1 ≤ Cscale) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∀ z : ι, ∀ M ν : ℝ,
      1 ≤ M → 4 * M * T z = x →
      ε ≤ ν → ν ≤ 1 / 10+ε/10 → T z = x ^ ν →
      ∀ S Q : Finset ℕ,
      (∀ m ∈ S, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
      Q ⊆ Ioc 0 ⌊x ^ ((5 - 5 * ν) / 9 - ε)⌋₊ →
      ∀ α c : ℕ → ℝ,
      (∀ m ∈ S, |α m| ≤ (fouvryTau i m : ℝ)) →
      SignedWellFactorable j (x ^ ((5 - 5 * ν) / 9 - ε)) c →
      let R₀ := x ^ c2RExponent ν ε
      let S₀ := x ^ c2SExponent ν ε
      R₀ * S₀ = x ^ ((5 - 5 * ν) / 9 - ε) ∧
        ∃ γ ζ : ℕ → ℝ,
          factorSupported R₀ γ ∧ factorSupported S₀ ζ ∧
          (∀ r, |γ r| ≤ (fouvryTau j r : ℝ)) ∧
          (∀ s, |ζ s| ≤ (fouvryTau j s : ℝ)) ∧ c = factorConvolution γ ζ ∧
          ∀ a : ℤ, a ≠ 0 → |(a : ℝ)| ≤ Cscale*x →
          signedError S (N z) Q α (β z) c a ^ 2 ≤
            8 * (∑ m ∈ S, α m ^ 2) *
              wMaskedFactoredTruncated M (wUniformCutoff M (x ^ η)) (N z) Q
                (betaClean (β z) a)
                (factorConvolution γ (betaLowOmega ζ (highOmegaCutoff x)))
                γ ζ a (c2FiveSmallMask x η) R₀ S₀ (highOmegaCutoff x) +
              x ^ 2 / Real.log x ^ A := by
  filter_upwards [
    signedError_sq_le_five_small_factored_kscale
      (i := i) (u := j) (v := j) A hSW hT hN hβ hCscale hε hη,
    eventually_ge_atTop (1 : ℝ)] with x hentry hx
  intro z M ν hM hscale hεν hν hpower S Q hS hQ α c hα hWF
  obtain ⟨hR, hS₀, hRS, _⟩ := c2_extended_factor_levels hx hε hεν hν
  obtain ⟨γ, ζ, hγs, hζs, hγ, hζ, hc⟩ := hWF.2 _ _ hR hS₀ hRS
  refine ⟨hRS, γ, ζ, hγs, hζs, hγ, hζ, hc, ?_⟩
  intro a ha hax
  have hL : 1 ≤ x ^ ((5 - 5 * ν) / 9 - ε) := by
    rw [← hRS]
    nlinarith
  have hlevel : x ^ ((5 - 5 * ν) / 9 - ε) ≤ x ^ (5 / 9 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hlow : x ^ ε ≤ T z := by
    rw [hpower]
    exact Real.rpow_le_rpow_of_exponent_le hx hεν
  have hhigh : T z ≤ x ^ (1 / 9 : ℝ) := by
    rw [hpower]
    exact Real.rpow_le_rpow_of_exponent_le hx (c2_extended_parameter_caps hεν hν).2
  exact hentry z M _ _ _ hM hL hscale hlow hhigh hlevel
    S Q hS hQ α c γ ζ hα hγ hζ hγs hζs hc a ha hax

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKExtracted

noncomputable section

open Classical Finset Filter

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem wellFactorable_signedError_sq_le_five_small_extracted_kscale
    {ι : Type*} {κ k i j : ℕ} (A : ℕ)
    {T : ι → ℝ} {N : ι → Finset ℕ} {β : ι → ℕ → ℝ}
    (hSW : BetaCoprimeSWFamily κ T N β) (hT : ∀ z, 1 ≤ T z)
    (hN : ∀ z, ∀ n ∈ N z, T z ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T z)
    (hβ : ∀ z, ∀ n ∈ N z, |β z n| ≤ (fouvryTau k n : ℝ))
    {Cscale ε η : ℝ} (hCscale : 1 ≤ Cscale) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∀ z : ι, ∀ M ν : ℝ,
      1 ≤ M → 4 * M * T z = x →
      ε ≤ ν → ν ≤ 1 / 10+ε/10 → T z = x ^ ν →
      ∀ S Q : Finset ℕ,
      (∀ m ∈ S, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
      Q ⊆ Ioc 0 ⌊x ^ ((5 - 5 * ν) / 9 - ε)⌋₊ →
      ∀ α c : ℕ → ℝ,
      (∀ m ∈ S, |α m| ≤ (fouvryTau i m : ℝ)) →
      SignedWellFactorable j (x ^ ((5 - 5 * ν) / 9 - ε)) c →
      let R₀ := x ^ c2RExponent ν ε
      let S₀ := x ^ c2SExponent ν ε
      R₀ * S₀ = x ^ ((5 - 5 * ν) / 9 - ε) ∧
        ∃ γ ζ : ℕ → ℝ,
          factorSupported R₀ γ ∧ factorSupported S₀ ζ ∧
          (∀ r, |γ r| ≤ (fouvryTau j r : ℝ)) ∧
          (∀ s, |ζ s| ≤ (fouvryTau j s : ℝ)) ∧ c = factorConvolution γ ζ ∧
          ∀ a : ℤ, a ≠ 0 → |(a : ℝ)| ≤ Cscale*x →
          signedError S (N z) Q α (β z) c a ^ 2 ≤
            8 * (∑ m ∈ S, α m ^ 2) *
              wMaskedFactorExtractedTruncated M (wUniformCutoff M (x ^ η)) (N z) Q
                (betaClean (β z) a)
                (factorConvolution γ (betaLowOmega ζ (highOmegaCutoff x)))
                γ ζ a (c2FiveSmallMask x η) R₀ S₀ (highOmegaCutoff x) +
              x ^ 2 / Real.log x ^ A := by
  simpa only [c2FiveSmall_factored_eq_extracted] using
    (wellFactorable_signedError_sq_le_five_small_factored_kscale
      (i := i) (j := j) A hSW hT hN hβ hCscale hε hη)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryFrequencyCount

noncomputable section

open Filter

open scoped Topology

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem log_two_ceil_rpow_bound {x C : ℝ} (hx : 1 ≤ x) (hC : 0 ≤ C) :
    (Nat.log 2 ⌈x ^ C⌉₊ + 1 : ℕ) ≤
      2 + C * Real.log x / Real.log 2 := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hp := Real.rpow_pos_of_pos hx0 C
  have hp1 : 1 ≤ x ^ C := Real.one_le_rpow hx hC
  have hc : (⌈x ^ C⌉₊ : ℝ) ≤ 2 * x ^ C := by
    have hh := Nat.ceil_lt_add_one hp.le
    linarith
  have hcp : (0 : ℝ) < ⌈x ^ C⌉₊ := by
    exact_mod_cast Nat.ceil_pos.mpr hp
  have hlog : Real.log (⌈x ^ C⌉₊ : ℝ) ≤ Real.log 2 + C * Real.log x := by
    calc
      _ ≤ Real.log (2 * x ^ C) := Real.log_le_log hcp hc
      _ = _ := by rw [Real.log_mul (by norm_num) hp.ne', Real.log_rpow hx0]
  have hn := Real.natLog_le_logb ⌈x ^ C⌉₊ 2
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [Real.logb, Nat.cast_ofNat] at hn
  have hb := hn.trans (div_le_div_of_nonneg_right hlog htwo.le)
  push_cast
  calc
    (Nat.log 2 ⌈x ^ C⌉₊ : ℝ) + 1 ≤
        (Real.log 2 + C * Real.log x) / Real.log 2 + 1 := by linarith
    _ = _ := by field_simp; ring

theorem fullLevel_frequency_count_bound {x L M η : ℝ}
    (hx : 1 ≤ x) (hL0 : 0 ≤ L) (hL : L ≤ x) (hM : 1 ≤ M) (hη : 0 ≤ η) :
    (Nat.log 2 ⌈L ^ 2 / M * x ^ η⌉₊ + 1 : ℕ) ≤
      2 + (η + 2) * Real.log x / Real.log 2 := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hb : L ^ 2 / M * x ^ η ≤ x ^ (η + 2) := by
    calc
      _ ≤ L ^ 2 * x ^ η := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ hM0).mpr (by nlinarith [sq_nonneg L]))
        (Real.rpow_nonneg hx0.le η)
      _ ≤ x ^ 2 * x ^ η := mul_le_mul_of_nonneg_right
        (by nlinarith) (Real.rpow_nonneg hx0.le η)
      _ = x ^ (η + 2) := by
        rw [Real.rpow_add hx0, Real.rpow_two]
        ring
  have hn := Nat.add_le_add_right (Nat.log_mono_right (b := 2) (Nat.ceil_mono hb)) 1
  exact (Nat.cast_le.mpr hn).trans (log_two_ceil_rpow_bound hx (by linarith))

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: U8OptimalPrefix

noncomputable section

open Finset

open scoped BigOperators

namespace U8Literal.SmallProduct

open AnalyticNumberTheory.Mertens TwoDimensional

theorem prime_window_mass_bound :
    ∃ E : ℝ, 0 < E ∧ ∀ (N : ℕ) (a : ℝ), 0 < a → a ≤ 1 → 1 < N →
      3 ≤ (N : ℝ)^a → ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ (N : ℝ)^a ≤ p ∧ p ≤ N) →
      (∑ p ∈ S, 1/(p : ℝ)) ≤ Real.log (1/a)+E := by
  classical
  obtain ⟨E,hE,hbound⟩ := primeReciprocalSum_range_le
  refine ⟨E,hE,?_⟩
  intro N a ha ha1 hN hNa S hS
  let A : ℕ := ⌈(N : ℝ)^a⌉₊
  have hceil : (N : ℝ)^a ≤ A := Nat.le_ceil _
  have hA3 : 3 ≤ A := by exact_mod_cast hNa.trans hceil
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hlogN : 0 < Real.log N := Real.log_pos hN'
  have hlogA : 0 < Real.log A := Real.log_pos (by exact_mod_cast (by omega : 1 < A))
  have hloglower : a * Real.log N ≤ Real.log A := by
    rw [← Real.log_rpow (by positivity)]
    exact Real.log_le_log (by positivity) hceil
  have hAN : A ≤ N := Nat.ceil_le.mpr (by
    simpa using Real.rpow_le_rpow_of_exponent_le hN'.le ha1)
  have hsub : S ⊆ (range (N+1)).filter (fun p => p.Prime ∧ A ≤ p) := by
    intro p hp
    have hd := hS p hp
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hd.1, Nat.ceil_le.mpr hd.2.1⟩
  have hratio : Real.log N / Real.log A ≤ 1/a := by
    apply (div_le_div_iff₀ hlogA ha).mpr
    nlinarith [hloglower]
  have hlogratio := Real.log_le_log (div_pos hlogN hlogA) hratio
  calc
    _ ≤ ∑ p ∈ (range (N+1)).filter (fun p => p.Prime ∧ A ≤ p), 1/(p : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = primeReciprocalSum N - primeReciprocalSum (A-1) :=
      primeReciprocalSum_range_eq A N (by omega) hAN
    _ ≤ Real.log (Real.log N / Real.log A)+E := hbound A N hA3 hAN
    _ ≤ _ := add_le_add hlogratio le_rfl

theorem pair_reciprocal_mass_bounded :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (e : ℝ), 1 < N →
      3 ≤ (N : ℝ)^originalAlpha →
      (∑ t ∈ pairs N e, 1/((t.1 : ℝ)*t.2)) ≤ C := by
  classical
  obtain ⟨E,hE,hbound⟩ := prime_window_mass_bound
  let A := Real.log (1/originalAlpha)+E
  let B := Real.log (1/(1/3 : ℝ))+E
  have hA : 0 < A := add_pos_of_nonneg_of_pos
    (Real.log_nonneg (by norm_num [originalAlpha])) hE
  have hB : 0 < B := add_pos_of_nonneg_of_pos
    (Real.log_nonneg (by norm_num)) hE
  refine ⟨A*B,mul_pos hA hB,?_⟩
  intro N e hN hNa
  let S := (pairs N e).image Prod.fst
  let T := (pairs N e).image Prod.snd
  have hS : ∀ p ∈ S, p.Prime ∧ (N : ℝ)^originalAlpha ≤ p ∧ p ≤ N := by
    intro p hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    have hd := pairs_data ht
    have hbox := mem_product.mp (pairs_subset_box N e ht)
    exact ⟨hd.1,hd.2.2.2.1,by have := mem_range.mp hbox.1; omega⟩
  have hT : ∀ p ∈ T, p.Prime ∧ (N : ℝ)^(1/3 : ℝ) ≤ p ∧ p ≤ N := by
    intro p hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    have hd := pairs_data ht
    have hbox := mem_product.mp (pairs_subset_box N e ht)
    exact ⟨hd.2.1,hd.2.2.2.2.2.1,by have := mem_range.mp hbox.2; omega⟩
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
  have hNb : 3 ≤ (N : ℝ)^(1/3 : ℝ) := hNa.trans
    (Real.rpow_le_rpow_of_exponent_le hN' (by norm_num [originalAlpha]))
  have hsumS : (∑ p ∈ S, 1/(p : ℝ)) ≤ A :=
    hbound N originalAlpha (by norm_num [originalAlpha]) (by norm_num [originalAlpha]) hN hNa S hS
  have hsumT : (∑ p ∈ T, 1/(p : ℝ)) ≤ B :=
    hbound N (1/3) (by norm_num) (by norm_num) hN hNb T hT
  calc
    _ ≤ ∑ t ∈ S ×ˢ T, 1/((t.1 : ℝ)*t.2) :=
      sum_le_sum_of_subset_of_nonneg (fun t ht => mem_product.mpr
        ⟨mem_image.mpr ⟨t,ht,rfl⟩,mem_image.mpr ⟨t,ht,rfl⟩⟩)
        (fun _ _ _ => by positivity)
    _ = (∑ p ∈ S, 1/(p : ℝ))*(∑ p ∈ T, 1/(p : ℝ)) := by
      rw [sum_product, primeReciprocal_doubleSum_eq]
    _ ≤ A*B := mul_le_mul hsumS hsumT (sum_nonneg (fun _ _ => by positivity)) hA.le

theorem smallPrefix_optimal_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), Even N → 4 ≤ N →
      3 ≤ (N : ℝ)^originalAlpha → ∀ (e R : ℝ), 0 ≤ e → e ≤ 1/2 →
      1 ≤ R → R < (N : ℝ)^originalAlpha →
      ((smallPrefix N e).card : ℝ) ≤
        C*e*(N : ℝ)/denominator N ((N : ℝ)^(1/3 : ℝ)) R +
        8*(N : ℝ)^(3/5 : ℝ)*(R+1)^2*R^4 := by
  obtain ⟨C,hC,hmass⟩ := pair_reciprocal_mass_bounded
  refine ⟨C,hC,?_⟩
  intro N hNe hN hNa e R he0 he hR hRa
  have hden : 0 < denominator N ((N : ℝ)^(1/3 : ℝ)) R := by
    rw [← denominator_eq N hNe]
    exact TruncatedSelberg.G_pos _ hR
  have hlength : (∑ t ∈ pairs N e, ((interval N e t).card : ℝ)) ≤ C*e*N := by
    calc
      _ ≤ ∑ t ∈ pairs N e, e*(N : ℝ)/((t.1 : ℝ)*t.2) :=
        sum_le_sum fun _ ht => interval_card_le_cutoff ht he0
      _ = e*(N : ℝ)*(∑ t ∈ pairs N e, 1/((t.1 : ℝ)*t.2)) := by
        rw [mul_sum]
        exact sum_congr rfl (fun _ _ => by ring)
      _ ≤ e*(N : ℝ)*C := mul_le_mul_of_nonneg_left (hmass N e (by omega) hNa) (by positivity)
      _ = _ := by ring
  apply (smallPrefix_optimal_card_bound N hNe e R hN he hR hRa).trans
  apply add_le_add (div_le_div_of_nonneg_right hlength hden.le)
  calc
    _ ≤ (4*(N : ℝ)^(3/5 : ℝ))*(2*(R+1)^2*R^4) :=
      mul_le_mul_of_nonneg_right (pairs_card_le_three_fifths (by omega : 1 ≤ N)
        (by linarith : e ≤ 1)) (by positivity)
    _ = _ := by ring

theorem smallPrefix_optimal_power_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ), 0 < β → β < originalAlpha →
      ∀ (N : ℕ), Even N → 4 ≤ N → 3 ≤ (N : ℝ)^originalAlpha →
      ∀ e : ℝ, 0 ≤ e → e ≤ 1/2 →
      ((smallPrefix N e).card : ℝ) ≤
        C*e*(N : ℝ)/denominator N ((N : ℝ)^(1/3 : ℝ)) ((N : ℝ)^β) +
        8*(N : ℝ)^(3/5 : ℝ)*((N : ℝ)^β+1)^2*((N : ℝ)^β)^4 := by
  obtain ⟨C,hC,hbound⟩ := smallPrefix_optimal_upper
  refine ⟨C,hC,?_⟩
  intro β hβ hβα N hNe hN hNa e he0 he
  have hlegal := power_cutoff_legal (by omega : 1 < N) hβ hβα
  exact hbound N hNe hN hNa e ((N : ℝ)^β) he0 he hlegal.1 hlegal.2.1

open Filter in

theorem smallPrefix_optimal_eventually_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ (e β : ℝ), 0 ≤ e → e ≤ 1/2 →
      0 < β → β < originalAlpha → ∀ᶠ N : ℕ in atTop, Even N →
      ((smallPrefix N e).card : ℝ) ≤
        C*e*(N : ℝ)/denominator N ((N : ℝ)^(1/3 : ℝ)) ((N : ℝ)^β) +
        8*(N : ℝ)^(3/5 : ℝ)*((N : ℝ)^β+1)^2*((N : ℝ)^β)^4 := by
  obtain ⟨C,hC,hbound⟩ := smallPrefix_optimal_power_upper
  refine ⟨C,hC,?_⟩
  intro e β he0 he hβ hβα
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpow := (tendsto_rpow_atTop (by norm_num [originalAlpha] : 0 < originalAlpha)).comp hcast
  have hlarge : ∀ᶠ N : ℕ in atTop, 3 ≤ (N : ℝ)^originalAlpha :=
    hpow.eventually_ge_atTop 3
  filter_upwards [hlarge, eventually_ge_atTop 4] with N hNa hN
  intro hNe
  exact hbound β hβ hβα N hNe hN hNa e he0 he

open Filter Asymptotics in

theorem polynomial_remainder_littleO {β : ℝ} (hβ : 0 < β) (hsmall : β < 1/15) :
    (fun N : ℕ => 8*(N : ℝ)^(3/5 : ℝ)*((N : ℝ)^β+1)^2*((N : ℝ)^β)^4)
      =o[atTop] (fun N : ℕ => (N : ℝ)/(Real.log N)^2) := by
  let q : ℝ := 3/5+6*β
  have hq : 0 < 1-q := by dsimp [q]; linarith
  have hlog : Tendsto (fun N : ℕ => (Real.log N)^2 / (N : ℝ)^(1-q)) atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hq).tendsto_div_nhds_zero
    have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hh := h.comp hcast
    apply hh.congr'
    filter_upwards [] with N
    exact Real.rpow_two (Real.log N) ▸ rfl
  refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hN' : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    have hn : (N : ℝ)/(Real.log N)^2 ≠ 0 :=
      div_ne_zero (by positivity) (pow_ne_zero _ (Real.log_pos hN').ne')
    exact fun h => (hn h).elim
  apply squeeze_zero' ?_ ?_ (by simpa using hlog.const_mul 32)
  · filter_upwards [eventually_ge_atTop 2] with N hN
    positivity
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hNb : 1 ≤ (N : ℝ)^β := Real.one_le_rpow hN1 hβ.le
    have hp : (N : ℝ)^(3/5 : ℝ)*((N : ℝ)^β)^2*((N : ℝ)^β)^4 = (N : ℝ)^q := by
      rw [mul_assoc, ← pow_add, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le,
        ← Real.rpow_add hN0]
      congr 1
      dsimp [q]
      ring
    have herr : 8*(N : ℝ)^(3/5 : ℝ)*((N : ℝ)^β+1)^2*((N : ℝ)^β)^4 ≤ 32*(N : ℝ)^q := by
      calc
        _ ≤ 8*(N : ℝ)^(3/5 : ℝ)*(2*(N : ℝ)^β)^2*((N : ℝ)^β)^4 := by
          gcongr
          linarith
        _ = 32*((N : ℝ)^(3/5 : ℝ)*((N : ℝ)^β)^2*((N : ℝ)^β)^4) := by ring
        _ = _ := by rw [hp]
    have heq : (N : ℝ)^q / ((N : ℝ)/(Real.log N)^2) =
        (Real.log N)^2 / (N : ℝ)^(1-q) := by
      rw [Real.rpow_sub hN0, Real.rpow_one]
      field_simp
    calc
      _ ≤ (32*(N : ℝ)^q) / ((N : ℝ)/(Real.log N)^2) :=
        div_le_div_of_nonneg_right herr (by positivity)
      _ = 32*((Real.log N)^2/(N : ℝ)^(1-q)) := by rw [mul_div_assoc, heq]

end U8Literal.SmallProduct

end

end

section

-- Source: U8TwoLogDenominator

noncomputable section

open Finset Filter

open scoped BigOperators Topology

namespace U8Literal.SmallProduct.TwoDimensional

open scoped Classical

open MathlibNt.SieveTheory MathlibNt.SieveTheory.LiuWeight

theorem liuFactor_eq_arithmetic {N d : ℕ} (hd : Squarefree d) :
    liuFactor N d = liuSelbergArithmetic N d := by
  rw [liuFactor, ArithmeticFunction.prodPrimeFactors_apply hd.ne_zero]
  by_cases hc : Nat.Coprime d N
  · rw [liuSelbergArithmetic_eq_prod hd.ne_zero hd hc]
    apply prod_congr rfl
    intro p hp
    have hnot : ¬ p ∣ N := (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
      (hc.of_dvd_left (Nat.dvd_of_mem_primeFactors hp))
    simp [hnot]
  · rw [liuSelbergArithmetic_eq_zero_of_not_squarefree_or_not_coprime (by tauto)]
    obtain ⟨p,hp,hpg⟩ := Nat.exists_prime_and_dvd
      (show Nat.gcd d N ≠ 1 from fun h => hc (Nat.coprime_iff_gcd_eq_one.mpr h))
    have hpd := hpg.trans (Nat.gcd_dvd_left d N)
    have hpN := hpg.trans (Nat.gcd_dvd_right d N)
    apply prod_eq_zero_iff.mpr
    exact ⟨p, Nat.mem_primeFactors_of_ne_zero hd.ne_zero |>.mpr ⟨hp,hpd⟩, by simp [hpN]⟩

theorem liuDenominator_eq_prefix {N : ℕ} (hN : Even N) {ε : ℝ}
    (hT : 1 ≤ paperQSourceCutoff N ε) :
    liuSelbergDenominator N ε =
      ∑ d ∈ squarefreePrefix (paperQSourceCutoff N ε), liuFactor N d := by
  rw [liuSelbergDenominator_eq_sum_Icc hN hT, squarefreePrefix, sum_filter]
  apply sum_congr rfl
  intro d _
  by_cases hd : Squarefree d
  · rw [ite_eq_left hd, liuFactor_eq_arithmetic hd]
  · rw [ite_eq_right hd, liuSelbergArithmetic_eq_zero_of_not_squarefree_or_not_coprime (by tauto)]

theorem floor_half_power_square_le (N : ℕ) (β : ℝ) :
    ((⌊(N : ℝ)^(β/2)⌋₊ : ℕ) : ℝ)^2 ≤ (N : ℝ)^β := by
  have hf := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) (β/2))
  calc
    _ ≤ ((N : ℝ)^(β/2))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hf 2
    _ = (N : ℝ)^β := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
      congr 1
      ring

theorem eventually_denominator_two_log {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ Z : ℝ, (N : ℝ)^β < Z →
      (β^2/64) * (Real.log N)^2 / SingularSeries.liuSingularSeries N ≤
        denominator N Z ((N : ℝ)^β) := by
  let ε : ℝ := 1/2-β
  have hexp : 1/4-ε/2 = β/2 := by dsimp [ε]; ring
  have hhalf : 0 < β/2 := by positivity
  have hlim := tendsto_liuSelbergDenominator_normalized_even ε (by rw [hexp]; exact hhalf)
  have hlow := hlim.eventually (Ioi_mem_nhds (show β/8 < (1/4-ε/2)/2 by rw [hexp]; linarith))
  rw [eventually_inf_principal] at hlow
  have hlog := (tendsto_log_floor_rpow_div_log (β/2) hhalf).eventually
    (Ioi_mem_nhds (show β/4 < β/2 by linarith))
  filter_upwards [hlow, hlog, eventually_ge_atTop (2 : ℕ)] with N hL hH hN
  intro heven Z hZ
  let T := ⌊(N : ℝ)^(β/2)⌋₊
  let S := SingularSeries.liuSingularSeries N
  let L := Real.log (N : ℝ)
  have hLpos : 0 < L := Real.log_pos (by exact_mod_cast hN)
  have hSpos : 0 < S := SingularSeries.liuSingularSeries_pos N
  have hT : 1 ≤ T := by
    apply Nat.le_floor
    simpa using Real.one_le_rpow (show (1 : ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega)) hhalf.le
  have hcut : paperQSourceCutoff N ε = T := by simp only [paperQSourceCutoff, hexp, T]
  have hfirst : (β/8)*L/S ≤ ∑ d ∈ squarefreePrefix T, liuFactor N d := by
    have hh := le_of_lt (hL heven)
    change β/8 ≤ liuSelbergDenominator N ε * S / L at hh
    have hm := (le_div_iff₀ hLpos).mp hh
    apply (div_le_iff₀ hSpos).mpr
    rw [← hcut, ← liuDenominator_eq_prefix heven (by rwa [hcut])]
    exact hm
  have hsecond : (β/8)*L ≤ ∑ e ∈ squarefreePrefix T, harmonicFactor e := by
    have hh : β/4 ≤ Real.log T / L := le_of_lt hH
    have hm := (le_div_iff₀ hLpos).mp hh
    have ht := log_le_twice_harmonicFactor_sum T
    linarith
  have hfirst0 : 0 ≤ (β/8)*L/S := by positivity
  have hmul := mul_le_mul hfirst hsecond (by positivity : 0 ≤ (β/8)*L) (hfirst0.trans hfirst)
  have hrect := denominator_ge_prefix_product heven hZ (floor_half_power_square_le N β)
  have hid : ((β/8)*L/S)*((β/8)*L) = (β^2/64)*L^2/S := by ring
  rw [hid] at hmul
  exact hmul.trans hrect

end U8Literal.SmallProduct.TwoDimensional

end

end

section

-- Source: U8FixedPrefixPayment

noncomputable section

open Filter

namespace U8Literal.SmallProduct

open TwoDimensional MathlibNt.SieveTheory MathlibNt.SieveTheory.LiuWeight

theorem smallPrefix_sigma_payment (σ : ℝ) (hσ : 0 < σ) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1/2 ∧ ∃ N0 : ℕ, ∀ N ≥ N0, Even N →
      ((smallPrefix N e).card : ℝ) ≤
        σ * SingularSeries.liuSingularSeries N * (N : ℝ) / (Real.log N)^2 := by
  let β : ℝ := originalAlpha/2
  have hβ : 0 < β := by norm_num [β, originalAlpha]
  have hβα : β < originalAlpha := by norm_num [β, originalAlpha]
  have hβsmall : β < 1/15 := by norm_num [β, originalAlpha]
  obtain ⟨C,hC,hupper⟩ := smallPrefix_optimal_eventually_upper
  let K : ℝ := C*64/β^2
  have hK : 0 < K := by dsimp [K]; positivity
  let e : ℝ := min (1/2) (σ/(2*K))
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have hehalf : e ≤ 1/2 := min_le_left _ _
  have hKe : K*e ≤ σ/2 := by
    have hh := (le_div_iff₀ (show 0 < 2*K by positivity)).mp
      (min_le_right (1/2 : ℝ) (σ/(2*K)))
    change e*(2*K) ≤ σ at hh
    nlinarith
  have hU := hupper e β he.le hehalf hβ hβα
  have hD := eventually_denominator_two_log hβ
  have hS0 := SingularSeries.liuUniversalProduct_pos
  have hE := (polynomial_remainder_littleO hβ hβsmall).def
    (show 0 < (σ/2)*SingularSeries.liuUniversalProduct by positivity)
  have hall : ∀ᶠ N : ℕ in atTop, Even N →
      ((smallPrefix N e).card : ℝ) ≤
        σ * SingularSeries.liuSingularSeries N * (N : ℝ) / (Real.log N)^2 := by
    filter_upwards [hU,hD,hE,eventually_ge_atTop (2 : ℕ)] with N hUN hDN hEN hN
    intro hEven
    have hNtwo : 1 < N := by omega
    have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hNtwo)
    have hS : 0 < SingularSeries.liuSingularSeries N := SingularSeries.liuSingularSeries_pos N
    have hden := hDN hEven _ (power_cutoff_legal hNtwo hβ hβα).2.2
    have hbase : 0 < (β^2/64)*(Real.log N)^2/SingularSeries.liuSingularSeries N := by positivity
    have hmain : C*e*(N : ℝ)/denominator N ((N : ℝ)^(1/3 : ℝ)) ((N : ℝ)^β) ≤
        (σ/2)*(SingularSeries.liuSingularSeries N*(N : ℝ)/(Real.log N)^2) := by
      calc
        _ = (C*e*(N : ℝ))*(1/denominator N ((N : ℝ)^(1/3 : ℝ)) ((N : ℝ)^β)) := by ring
        _ ≤ (C*e*(N : ℝ))*(1/((β^2/64)*(Real.log N)^2/SingularSeries.liuSingularSeries N)) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hbase hden) (by positivity)
        _ = (K*e)*(SingularSeries.liuSingularSeries N*(N : ℝ)/(Real.log N)^2) := by
          dsimp [K]
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hKe (by positivity)
    have hrem : 8*(N : ℝ)^(3/5 : ℝ)*((N : ℝ)^β+1)^2*((N : ℝ)^β)^4 ≤
        (σ/2)*(SingularSeries.liuSingularSeries N*(N : ℝ)/(Real.log N)^2) := by
      have hn0 : 0 ≤ (N : ℝ)/(Real.log N)^2 := by positivity
      have hr0 : 0 ≤ 8*(N : ℝ)^(3/5 : ℝ)*((N : ℝ)^β+1)^2*((N : ℝ)^β)^4 := by positivity
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr0, abs_of_nonneg hn0] at hEN
      calc
        _ ≤ ((σ/2)*SingularSeries.liuUniversalProduct)*((N : ℝ)/(Real.log N)^2) := hEN
        _ ≤ ((σ/2)*SingularSeries.liuSingularSeries N)*((N : ℝ)/(Real.log N)^2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (SingularSeries.liuUniversalProduct_le_liuSingularSeries N) (by positivity)) hn0
        _ = _ := by ring
    calc
      _ ≤ _ := hUN hEven
      _ ≤ (σ/2)*(SingularSeries.liuSingularSeries N*(N : ℝ)/(Real.log N)^2) +
          (σ/2)*(SingularSeries.liuSingularSeries N*(N : ℝ)/(Real.log N)^2) := add_le_add hmain hrem
      _ = _ := by ring
  obtain ⟨N0,hN0⟩ := eventually_atTop.1 hall
  exact ⟨e,he,hehalf,N0,hN0⟩

end U8Literal.SmallProduct

end

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiProposition131iiLowerFinal

open scoped Classical BigOperators Interval

open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory

open SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1600000 in

noncomputable def proposition131iiPhaseConstant : ℝ :=
  Section10CanonicalXi.xi (Real.exp 2) +
    Real.log (Section10CanonicalXi.xi (Real.exp 2) + 3)

set_option maxHeartbeats 1600000 in

lemma proposition1023_coarse_phase_exported :
    ∀ᶠ s : ℝ in atTop,
      (∫ t in (1 : ℝ)..s, Section10CanonicalXi.xi t) ≤
        s * Real.log s + s * Real.log (Real.log (3 * s)) +
          proposition131iiPhaseConstant * s := by
  filter_upwards [eventually_ge_atTop (Real.exp 2)] with s hs
  have hs1 : 1 ≤ s := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)).le.trans hs
  have hxiInt : IntervalIntegrable Section10CanonicalXi.xi volume (1 : ℝ) s :=
    Section10CanonicalXi.xi_continuous.intervalIntegrable 1 s
  let M := Real.log s + Real.log (Real.log (3 * s)) + proposition131iiPhaseConstant
  have hMInt : IntervalIntegrable (fun _ : ℝ => M) volume 1 s :=
    continuous_const.intervalIntegrable 1 s
  have hmono : (∫ t in (1 : ℝ)..s, Section10CanonicalXi.xi t) ≤
      ∫ _t in (1 : ℝ)..s, M := by
    apply intervalIntegral.integral_mono_on hs1 hxiInt hMInt
    intro t ht
    have h := Section10CanonicalXi.coarse_phase_uniform_on_Icc hs ht
    change Section10CanonicalXi.xi t ≤
      Real.log s + Real.log (Real.log (3 * s)) + proposition131iiPhaseConstant at h
    exact h
  rw [intervalIntegral.integral_const] at hmono
  change (∫ t in (1 : ℝ)..s, Section10CanonicalXi.xi t) ≤ (s - 1) * M at hmono
  have hspos : 0 < s := (Real.exp_pos 2).trans_le hs
  have hlogs : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
  have hloglog : 0 ≤ Real.log (Real.log (3 * s)) := by
    apply Real.log_nonneg
    have hlogs2 : 2 ≤ Real.log s := by
      rw [← Real.exp_log hspos] at hs
      exact Real.exp_le_exp.mp hs
    have hm : Real.log s ≤ Real.log (3 * s) :=
      Real.strictMonoOn_log.monotoneOn hspos
      (mul_pos (show (0 : ℝ) < 3 by norm_num) hspos) (by nlinarith : s ≤ 3 * s)
    linarith
  have hA0 : 0 ≤ proposition131iiPhaseConstant := by
    unfold proposition131iiPhaseConstant
    have hx := Section10CanonicalXi.xi_pos
      (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2))
    have hl : 0 ≤ Real.log (Section10CanonicalXi.xi (Real.exp 2) + 3) :=
      Real.log_nonneg (by linarith)
    linarith
  have hM : 0 ≤ M := by dsimp [M]; positivity
  calc
    (∫ t in (1 : ℝ)..s, Section10CanonicalXi.xi t) ≤ (s - 1) * M := hmono
    _ ≤ s * M := by nlinarith
    _ = s * Real.log s + s * Real.log (Real.log (3 * s)) +
        proposition131iiPhaseConstant * s := by dsimp [M]; ring

set_option maxHeartbeats 1600000 in

theorem proposition131iiUniformQuantitativeLower_of_source
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Proposition131iiUniformQuantitativeLower H := by
  have hlocal := section13Qhat_lemma1022_local_premise hH
  have hlocal' : ∀ᶠ s : ℝ in atTop,
      (s + 1) * section13Qhat H s ≥
        1 * ∫ t in s - 1..s, section13Qhat H t := by
    simpa only [one_mul] using hlocal
  obtain ⟨c, hc, hbarrier⟩ :=
    Section10Lemma1022.lemma10_22_lower_barrier_one
      (E := (1 : ℝ)) (s₀ := (1 : ℝ))
      (f := section13Qhat H) (by norm_num) (by norm_num)
      (section13Qhat_continuousOn hH.toSection13HatContract |>.mono (by
        intro s hs
        exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hs))
      (fun s hs => section13Qhat_pos hH.toSection13HatContract
        (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hs))
      (by simpa only [one_mul] using hlocal')
  let A : ℝ := proposition131iiPhaseConstant
  have hphase : ∀ᶠ s : ℝ in atTop,
      (∫ t in (1 : ℝ)..s, Section10CanonicalXi.xi t) ≤
        s * Real.log s + s * Real.log (Real.log (3 * s)) + A * s := by
    simpa [A] using proposition1023_coarse_phase_exported
  obtain ⟨η, hη, hη1, hcomparison⟩ :=
    BridgeAssembly.section13_global_uniform_eta hH
  let a : ℝ := (1 - η) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  let C : ℝ := max 0 A + c * (1 + Real.exp 1) + |Real.log a|
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have htail : ∀ᶠ s : ℝ in atTop,
      ∀ sign : ErrorSign, proposition131iiLowerProfile C s ≤ H.T sign s := by
    filter_upwards [hbarrier, hphase, eventually_ge_atTop (3 : ℝ)] with s hbar hph hs
    have hspos : 0 < s := by linarith
    have harg : 0 < s + Real.exp 1 := add_pos hspos (Real.exp_pos 1)
    have hlogarg : Real.log (s + Real.exp 1) ≤ s + Real.exp 1 := by
      have h := Real.log_le_sub_one_of_pos harg
      linarith
    have hc0 : 0 ≤ c := le_trans (by norm_num) hc
    have hclog : c * Real.log (s + Real.exp 1) ≤ c * (1 + Real.exp 1) * s := by
      have hmul := mul_le_mul_of_nonneg_left hlogarg hc0
      have hce : c * Real.exp 1 ≤ c * Real.exp 1 * s := by
        nlinarith [mul_nonneg hc0 (Real.exp_pos 1).le]
      nlinarith
    have hA : A ≤ max 0 A := le_max_right 0 A
    have hmaxA0 : 0 ≤ max 0 A := le_max_left 0 A
    have habs0 : 0 ≤ |Real.log a| := abs_nonneg _
    have hlogA : -Real.log a ≤ |Real.log a| := neg_le_abs _
    have hlogScaled : -Real.log a ≤ |Real.log a| * s := by
      calc
        -Real.log a ≤ |Real.log a| := hlogA
        _ ≤ |Real.log a| * s := by nlinarith
    have hexponent :
        -s * Real.log s - s * Real.log (Real.log (3 * s)) - C * s ≤
          Real.log a -
            ((∫ t in (1 : ℝ)..s, Section10CanonicalXi.xi t) +
              c * Real.log (s + Real.exp 1)) := by
      dsimp [C]
      nlinarith [mul_le_mul_of_nonneg_right hA hspos.le]
    have hbar' :
        Real.exp (-(∫ t in (1 : ℝ)..s, Section10CanonicalXi.xi t) -
          c * Real.log (s + Real.exp 1)) < section13Qhat H s := by
      simpa using hbar
    have hprofileQ : proposition131iiLowerProfile C s <
        a * section13Qhat H s := by
      have hexp := Real.exp_le_exp.mpr hexponent
      have halog : Real.exp (Real.log a -
            ((∫ t in (1 : ℝ)..s, Section10CanonicalXi.xi t) +
              c * Real.log (s + Real.exp 1))) =
          a * Real.exp (-(∫ t in (1 : ℝ)..s, Section10CanonicalXi.xi t) -
              c * Real.log (s + Real.exp 1)) := by
        rw [Real.exp_sub, Real.exp_log ha]
        rw [div_eq_mul_inv, ← Real.exp_neg]
        congr 2
        ring
      unfold proposition131iiLowerProfile
      rw [halog] at hexp
      exact hexp.trans_lt (mul_lt_mul_of_pos_left hbar' ha)
    intro sign
    have hcmp := section13_comparison_of_P_abs_le hη.le hη1 (hcomparison s hs)
    cases sign with
    | plus =>
        exact hprofileQ.le.trans hcmp.1
    | minus =>
        exact hprofileQ.le.trans hcmp.2.2.1
  rcases eventually_atTop.1 htail with ⟨M₀, hM₀⟩
  let M : ℝ := max 3 M₀
  refine ⟨C, M, hC, le_max_left _ _, ?_⟩
  intro sign s hs
  exact hM₀ s (le_trans (le_max_right 3 M₀) hs) sign

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiMovingDerivativeDDELargeRange

open scoped Classical BigOperators Interval

open Set Filter Topology MeasureTheory intervalIntegral

open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

open BridgeAssembly CutoffCorrectedRatio SourceClaim146AssemblyNext

set_option maxHeartbeats 1200000 in

private lemma wu320_shifted_slope_le_log
    {D d t : ℝ} (hlog : 0 < Real.log D) (hd : 0 ≤ d) (ht : 0 < t) :
    perturbationSlope D d 1 t ≤
      (d + 1) * Real.log (1 + (t + 1) ^ d / Real.log D) := by
  let u : ℝ := (t + 1) ^ d / Real.log D
  have htp : 0 < t + 1 := by linarith
  have hu0 : 0 ≤ u :=
    div_nonneg (Real.rpow_nonneg htp.le _) hlog.le
  have hb : 0 < 1 + u := by linarith
  have hulog : u / (1 + u) ≤ Real.log (1 + u) := by
    have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hb)
    rw [Real.log_inv] at hi
    have heq : u / (1 + u) = 1 - (1 + u)⁻¹ := by
      field_simp [hb.ne']
      ring
    rw [heq]
    linarith
  have hpow : (t + 1) * (t + 1) ^ (d - 1) = (t + 1) ^ d := by
    calc
      (t + 1) * (t + 1) ^ (d - 1) =
          (t + 1) ^ (1 : ℝ) * (t + 1) ^ (d - 1) := by rw [Real.rpow_one]
      _ = (t + 1) ^ ((1 : ℝ) + (d - 1)) :=
        (Real.rpow_add htp _ _).symm
      _ = (t + 1) ^ d := by ring_nf
  have hnum :
      t * (d * (t + 1) ^ (d - 1) / Real.log D) ≤ d * u := by
    have hfac : 0 ≤ d * (t + 1) ^ (d - 1) / Real.log D :=
      div_nonneg (mul_nonneg hd (Real.rpow_nonneg htp.le _)) hlog.le
    calc
      t * (d * (t + 1) ^ (d - 1) / Real.log D) ≤
          (t + 1) * (d * (t + 1) ^ (d - 1) / Real.log D) := by
            exact mul_le_mul_of_nonneg_right (by linarith) hfac
      _ = d * u := by
        dsimp [u]
        rw [show (t + 1) * (d * (t + 1) ^ (d - 1) / Real.log D) =
          d * ((t + 1) * (t + 1) ^ (d - 1)) / Real.log D by ring, hpow]
        ring
  have hterm :
      t * (d * (t + 1) ^ (d - 1) / Real.log D) / (1 + u) ≤
        d * (u / (1 + u)) := by
    rw [show d * (u / (1 + u)) = (d * u) / (1 + u) by ring]
    exact (div_le_div_iff_of_pos_right hb).2 hnum
  rw [perturbationSlope]
  change Real.log (1 + u) +
      t * (d * (t + 1) ^ (d - 1) / Real.log D) / (1 + u) ≤ _
  calc
    Real.log (1 + u) +
        t * (d * (t + 1) ^ (d - 1) / Real.log D) / (1 + u) ≤
      Real.log (1 + u) + d * (u / (1 + u)) := add_le_add_right hterm _
    _ ≤ Real.log (1 + u) + d * Real.log (1 + u) := by gcongr
    _ = (d + 1) * Real.log (1 + u) := by ring

set_option maxHeartbeats 1200000 in

private lemma wu320_shifted_log_le_two_max
    {D d t : ℝ} (hlog : 0 < Real.log D) (hd : 0 < d)
    (ht : 0 < t) (hdt : d ≤ t) :
    Real.log (1 + (t + 1) ^ d / Real.log D) ≤
      2 * max 1 (Real.log (1 + t ^ d / Real.log D)) := by
  let z : ℝ := t ^ d / Real.log D
  let r : ℝ := (t + 1) / t
  have hz0 : 0 ≤ z := div_nonneg (Real.rpow_nonneg ht.le _) hlog.le
  have hrpos : 0 < r := div_pos (by linarith) ht
  have hrone : 1 ≤ r := by
    dsimp [r]
    apply (le_div_iff₀ ht).2
    linarith
  have hrform : r = 1 + 1 / t := by
    dsimp [r]
    field_simp [ne_of_gt ht]
  have hlogr : Real.log r ≤ 1 / t := by
    rw [hrform]
    have hp : 0 < 1 + 1 / t := by positivity
    linarith [Real.log_le_sub_one_of_pos hp]
  have hdtdiv : d / t ≤ 1 := (div_le_one ht).2 hdt
  have hdlog : d * Real.log r ≤ 1 := by
    have hd0 : 0 ≤ d := hd.le
    calc
      d * Real.log r ≤ d * (1 / t) := mul_le_mul_of_nonneg_left hlogr hd0
      _ = d / t := by ring
      _ ≤ 1 := hdtdiv
  have hrpow : r ^ d ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hrpos]
    exact Real.exp_le_exp.mpr (by simpa [mul_comm] using hdlog)
  have hpoweq : (t + 1) ^ d = t ^ d * r ^ d := by
    have htr : t * r = t + 1 := by
      dsimp [r]
      field_simp [ne_of_gt ht]
    rw [← Real.mul_rpow ht.le hrpos.le, htr]
  have hu : (t + 1) ^ d / Real.log D ≤ Real.exp 1 * z := by
    rw [hpoweq]
    dsimp [z]
    have htd0 : 0 ≤ t ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg ht.le _) hlog.le
    calc
      (t ^ d * r ^ d) / Real.log D = (t ^ d / Real.log D) * r ^ d := by ring
      _ ≤ (t ^ d / Real.log D) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left hrpow htd0
      _ = Real.exp 1 * (t ^ d / Real.log D) := by ring
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hbase :
      1 + (t + 1) ^ d / Real.log D ≤ Real.exp 1 * (1 + z) := by
    calc
      1 + (t + 1) ^ d / Real.log D ≤ 1 + Real.exp 1 * z := by linarith
      _ ≤ Real.exp 1 + Real.exp 1 * z := by linarith
      _ = Real.exp 1 * (1 + z) := by ring
  have hleftpos : 0 < 1 + (t + 1) ^ d / Real.log D := by
    have : 0 ≤ (t + 1) ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ t + 1) _) hlog.le
    linarith
  have hlogcmp : Real.log (1 + (t + 1) ^ d / Real.log D) ≤
      1 + Real.log (1 + z) := by
    have hm : Real.log (1 + (t + 1) ^ d / Real.log D) ≤ Real.log (Real.exp 1 * (1 + z)) :=
      Real.strictMonoOn_log.monotoneOn hleftpos
      (mul_pos (Real.exp_pos 1) (by linarith : 0 < 1 + z)) hbase
    rw [Real.log_mul (Real.exp_ne_zero 1) (by linarith : 1 + z ≠ 0), Real.log_exp] at hm
    exact hm
  have hmax1 : 1 ≤ max 1 (Real.log (1 + z)) := le_max_left _ _
  have hmaxlog : Real.log (1 + z) ≤ max 1 (Real.log (1 + z)) := le_max_right _ _
  calc
    Real.log (1 + (t + 1) ^ d / Real.log D) ≤ 1 + Real.log (1 + z) := hlogcmp
    _ ≤ 2 * max 1 (Real.log (1 + z)) := by linarith
    _ = 2 * max 1 (Real.log (1 + t ^ d / Real.log D)) := by rfl

set_option maxHeartbeats 1200000 in

private lemma wu320_both_slopes_le_ratio_coefficient
    {D d t : ℝ} (hlog : 0 < Real.log D) (hd : 0 < d)
    (ht : 0 < t) (hdt : d ≤ t) {ε : ℝ} (hε : ε = 0 ∨ ε = 1) :
    perturbationSlope D d ε t ≤
      2 * (d + 1) * max 1 (Real.log (1 + t ^ d / Real.log D)) := by
  rcases hε with rfl | rfl
  · have hs : perturbationSlope D d 0 t ≤
        (d + 1) * Real.log (1 + t ^ d / Real.log D) := by

      let z : ℝ := t ^ d / Real.log D
      have hz0 : 0 ≤ z := div_nonneg (Real.rpow_nonneg ht.le _) hlog.le
      have hb : 0 < 1 + z := by linarith
      have hzlog : z / (1 + z) ≤ Real.log (1 + z) := by
        have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hb)
        rw [Real.log_inv] at hi
        have heq : z / (1 + z) = 1 - (1 + z)⁻¹ := by
          field_simp [hb.ne']
          ring
        rw [heq]
        linarith
      have htpow : t * t ^ (d - 1) = t ^ d := by
        calc
          t * t ^ (d - 1) = t ^ (1 : ℝ) * t ^ (d - 1) := by rw [Real.rpow_one]
          _ = t ^ ((1 : ℝ) + (d - 1)) := (Real.rpow_add ht _ _).symm
          _ = t ^ d := by ring_nf
      have hterm : t * (d * t ^ (d - 1) / Real.log D) /
          (1 + t ^ d / Real.log D) = d * (z / (1 + z)) := by
        dsimp [z]
        rw [show t * (d * t ^ (d - 1) / Real.log D) =
          d * (t * t ^ (d - 1)) / Real.log D by ring, htpow]
        ring
      rw [perturbationSlope]
      simp only [add_zero]
      rw [hterm]
      calc
        Real.log (1 + z) + d * (z / (1 + z)) ≤
            Real.log (1 + z) + d * Real.log (1 + z) := by gcongr
        _ = (d + 1) * Real.log (1 + z) := by ring
    have hlogmax : Real.log (1 + t ^ d / Real.log D) ≤
        max 1 (Real.log (1 + t ^ d / Real.log D)) := le_max_right _ _
    have hd1 : 0 ≤ d + 1 := by linarith
    calc
      perturbationSlope D d 0 t ≤
          (d + 1) * Real.log (1 + t ^ d / Real.log D) := hs
      _ ≤ (d + 1) * max 1 (Real.log (1 + t ^ d / Real.log D)) :=
        mul_le_mul_of_nonneg_left hlogmax hd1
      _ ≤ 2 * (d + 1) * max 1 (Real.log (1 + t ^ d / Real.log D)) := by
        have hm0 : 0 ≤ max 1 (Real.log (1 + t ^ d / Real.log D)) :=
          zero_le_one.trans (le_max_left _ _)
        nlinarith
  · have hs := wu320_shifted_slope_le_log hlog hd.le ht
    have hshift := wu320_shifted_log_le_two_max hlog hd ht hdt
    have hd1 : 0 ≤ d + 1 := by linarith
    calc
      perturbationSlope D d 1 t ≤
          (d + 1) * Real.log (1 + (t + 1) ^ d / Real.log D) := hs
      _ ≤ (d + 1) *
          (2 * max 1 (Real.log (1 + t ^ d / Real.log D))) :=
        mul_le_mul_of_nonneg_left hshift hd1
      _ = 2 * (d + 1) * max 1 (Real.log (1 + t ^ d / Real.log D)) := by ring

set_option maxHeartbeats 1200000 in

theorem moving_derivativeDDE_largeRange_of_section13HatSourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {d : ℝ} (hd : 0 < d)
    (Q : CutoffMajorant (section13Qhat H)) :
    ∃ M D₀ : ℝ, 1 < M ∧ 4 ≤ M ∧ 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      M ≤ sourceSigma D d ∧
      ∀ (sign : ErrorSign) (ε t : ℝ), (ε = 0 ∨ ε = 1) →
        M ≤ t → t ≤ sourceSigma D d →
        weightedHat H sign t * perturbationSlope D d ε t ≤
          t * H.T sign.opposite (t - 1) := by
  obtain ⟨M₀, hM₀, hratio₀⟩ :=
    exists_common_ratioOnSource_of_cutoffMajorants hH hd (fun _ => Q)
  let M : ℝ := max M₀ (max 4 d)
  have hM₀M : M₀ ≤ M := le_max_left _ _
  have hM1 : 1 < M := hM₀.trans_le hM₀M
  have hdM : d ≤ M := (le_max_right (4 : ℝ) d).trans (le_max_right M₀ _)
  have hratio : ∀ sign,
      Proposition131MovingDelayedCurrentRatioOnSource H sign d M := by
    intro sign
    exact proposition131MovingDelayedCurrentRatioOnSource_mono sign hd hM₀M
      (hratio₀ sign)
  obtain ⟨_, _, Dp, hDp, hratioD⟩ := hratio ErrorSign.plus
  obtain ⟨_, _, Dm, hDm, hratioDm⟩ := hratio ErrorSign.minus
  let D₀ : ℝ := max Dp Dm
  refine ⟨M, D₀, hM1, (le_max_left 4 d).trans (le_max_right M₀ _),
    hDp.trans_le (le_max_left _ _), ?_⟩
  intro D hD
  have hDpD : Dp ≤ D := (le_max_left Dp Dm).trans hD
  have hDmD : Dm ≤ D := (le_max_right Dp Dm).trans hD
  rcases hratioD D hDpD with ⟨hMσp, hp⟩
  rcases hratioDm D hDmD with ⟨hMσm, hm⟩
  refine ⟨hMσp, ?_⟩
  intro sign ε t hε hMt htσ
  have hD1 : 1 < D := hDp.trans_le hDpD
  have hlog : 0 < Real.log D := Real.log_pos hD1
  have ht : 0 < t := (zero_lt_one.trans hM1).trans_le hMt
  have hdt : d ≤ t := hdM.trans hMt
  have hW0 : 0 ≤ weightedHat H sign t := by
    exact mul_nonneg (sq_nonneg t) (hH.toSection13HatContract.positive sign t ht).le
  have hslope := wu320_both_slopes_le_ratio_coefficient hlog hd ht hdt hε
  have hmul : weightedHat H sign t * perturbationSlope D d ε t ≤
      2 * (d + 1) * max 1 (Real.log (1 + t ^ d / Real.log D)) *
        weightedHat H sign t := by
    calc
      weightedHat H sign t * perturbationSlope D d ε t ≤
          weightedHat H sign t *
            (2 * (d + 1) * max 1 (Real.log (1 + t ^ d / Real.log D))) :=
        mul_le_mul_of_nonneg_left hslope hW0
      _ = 2 * (d + 1) * max 1 (Real.log (1 + t ^ d / Real.log D)) *
          weightedHat H sign t := by ring
  by_cases hcut : t ≤ (Real.log D) ^ (1 / d)
  ·
    cases sign with
    | plus => exact hmul.trans (hp t hMt htσ)
    | minus => exact hmul.trans (hm t hMt htσ)
  ·
    have _habove : (Real.log D) ^ (1 / d) < t := lt_of_not_ge hcut
    cases sign with
    | plus => exact hmul.trans (hp t hMt htσ)
    | minus => exact hmul.trans (hm t hMt htσ)

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma143NatCeilSupport

open scoped Classical BigOperators

open Finset Set

namespace MathlibNt.SieveTheory

open SwitchingPrinciple

private theorem wu273_nat_pow_lt_of_lt_rpow_one_div
    {p D m : ℕ} {s : ℝ} (hD : 1 < D) (hs : 0 < s)
    (hp : (p : ℝ) < (D : ℝ) ^ (1 / s)) (hp1 : 1 ≤ p)
    (hm : (m : ℝ) ≤ s) :
    p ^ m < D := by
  have hbase : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  have hmono : (p : ℝ) ^ (m : ℝ) ≤ (p : ℝ) ^ s :=
    Real.rpow_le_rpow_of_exponent_le hbase hm
  have hstrict :
      (p : ℝ) ^ s < ((D : ℝ) ^ (1 / s)) ^ s :=
    Real.rpow_lt_rpow (by positivity) hp hs
  have hD0 : (0 : ℝ) ≤ D := by positivity
  rw [← Real.rpow_mul hD0] at hstrict
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hone : (1 / s) * s = (1 : ℝ) := by field_simp
  rw [hone, Real.rpow_one] at hstrict
  have hcast : ((p ^ m : ℕ) : ℝ) < (D : ℝ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    exact hmono.trans_lt hstrict
  exact_mod_cast hcast

theorem suzukiSourceLowerCarrier_rpow_eq_empty
    (S : BoundingSieve) {n D : ℕ} {s : ℝ}
    (hD : 1 < D) (hs : 0 < s) (hns : (n : ℝ) + 2 ≤ s) :
    (suzukiSupportedBelowPowerReal S ((D : ℝ) ^ (1 / s))).filter
        (fun p => D ≤ p ^ (n + 2)) = ∅ := by
  ext p
  constructor
  · intro hp
    simp only [Finset.mem_filter, suzukiSupportedBelowPowerReal] at hp
    rcases hp with ⟨⟨hpP, hplt⟩, hDpow⟩
    have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hpP
    have hpowlt : p ^ (n + 2) < D :=
      wu273_nat_pow_lt_of_lt_rpow_one_div hD hs hplt hpPrime.one_le (by
        exact_mod_cast hns)
    omega
  · intro hp
    simp at hp

theorem suzukiSourceOuterCarrier_rpow_eq_empty
    (S : BoundingSieve) {n D : ℕ} {s : ℝ}
    (hD : 1 < D) (hs : 0 < s) (hns : (n : ℝ) + 2 ≤ s) :
    suzukiSourceOuterCarrierPowerReal n D ((D : ℝ) ^ (1 / s))
        S.prodPrimes.primeFactors = ∅ := by
  have hempty := suzukiSourceLowerCarrier_rpow_eq_empty S hD hs hns
  ext prime
  constructor
  · intro hp
    have hpLower : prime ∈
        (suzukiSupportedBelowPowerReal S ((D : ℝ) ^ (1 / s))).filter
          (fun p => D ≤ p ^ (n + 2)) :=
      Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
    rw [hempty] at hpLower
    exact hpLower
  · intro hp
    simp at hp

theorem suzukiSourceV_eq_zero_below_natCeil_rpow
    (S : BoundingSieve) {n D z : ℕ} {s : ℝ}
    (hD : 1 < D) (hs : 2 ≤ s)
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊)
    (hn : n ≤ ⌊s - 2⌋₊) :
    suzukiSourceV S n D z = 0 := by
  have hs0 : 0 < s := by linarith
  have hfloor : (⌊s - 2⌋₊ : ℝ) ≤ s - 2 :=
    Nat.floor_le (sub_nonneg.mpr hs)
  have hns : (n : ℝ) + 2 ≤ s := by
    have hcast : (n : ℝ) ≤ (⌊s - 2⌋₊ : ℕ) := by exact_mod_cast hn
    linarith
  cases n with
  | zero => rfl
  | succ k =>
      cases k with
      | zero =>
          rw [suzukiSourceV_one]
          rw [suzukiSourceBaseCarrier_natCeil_eq_powerReal S D
            (natCast_rpow_one_div_pos (by omega : 0 < D) s) hz]
          have hempty := suzukiSourceLowerCarrier_rpow_eq_empty
            (S := S) (n := 1) hD hs0 (by simpa using hns)
          rw [hempty]
          simp
      | succ k =>
          rw [suzukiSourceV_succ_natCeil_rpow_eq S
            (n := k + 1) (D := D) (z := z) (s := s)
            (by omega) (by omega) hz]
          have hempty := suzukiSourceOuterCarrier_rpow_eq_empty
            (S := S) (n := k + 2) hD hs0 (by
              norm_num at hns ⊢
              linarith)
          rw [hempty]
          simp

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma143FullTail

open scoped Classical BigOperators

open Finset

namespace MathlibNt.SieveTheory

open SwitchingPrinciple

noncomputable def suzukiSourceL (z K : ℝ) : ℝ :=
  Real.log (Real.log z / Real.log 2) +
    Real.log (1 + K / Real.log 2)

theorem suzukiPrimeMassBelow_natCast (S : BoundingSieve) (z : ℕ) :
    (∑ p ∈ suzukiSupportedBelow S z, S.nu p) =
      suzukiPrimeMassBelow S (z : ℝ) := by
  unfold suzukiSupportedBelow suzukiPrimeMassBelow
  congr 1
  ext p
  simp

theorem suzukiLemma14_1_pointwise_of_localProduct
    (S : BoundingSieve) {K : ℝ} (n D z : ℕ)
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hz : 2 ≤ z) :
    suzukiSourceV S n D z ≤
      suzukiSourceL (z : ℝ) K ^ n / (n.factorial : ℝ) := by
  let A : ℝ := ∑ p ∈ suzukiSupportedBelow S z, S.nu p
  have hA : 0 ≤ A := by
    apply Finset.sum_nonneg
    intro p hp
    have hpP := (Finset.mem_filter.mp hp).1
    exact (S.nu_pos_of_prime p (Nat.prime_of_mem_primeFactors hpP)
      (Nat.mem_primeFactors.mp hpP).2.1).le
  have hzR : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hAL : A ≤ suzukiSourceL (z : ℝ) K := by
    dsimp only [A]
    rw [suzukiPrimeMassBelow_natCast S z]
    exact lemmaFourteenOne_localProduct_mass hlocal hzR
  have hpow : A ^ n ≤ suzukiSourceL (z : ℝ) K ^ n := by
    exact pow_le_pow_left₀ hA hAL n
  exact (suzukiSourceV_le_pow_div_factorial S n D z).trans
    (div_le_div_of_nonneg_right hpow (by positivity))

theorem suzukiLemma14_3_natCeil_uniform_explicit
    (S : BoundingSieve) {N D z : ℕ} {s K : ℝ}
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hD : 1 < D) (hs : 2 ≤ s)
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊) :
    suzukiActualT S N D z ≤
      suzukiSourceL (z : ℝ) K ^ (⌊s - 2⌋₊ + 1) /
          ((⌊s - 2⌋₊ + 1).factorial : ℝ) *
        Real.exp (suzukiSourceL (z : ℝ) K) := by
  let L := suzukiSourceL (z : ℝ) K
  let M := ⌊s - 2⌋₊ + 1
  have hs0 : 0 < s := by linarith
  have hDreal : (1 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hpow_gt_one : (1 : ℝ) < (D : ℝ) ^ (1 / s) := by
    exact Real.one_lt_rpow hDreal (one_div_pos.mpr hs0)
  have hzgt : 1 < z := by
    rw [hz, Nat.lt_ceil]
    simpa [one_div] using hpow_gt_one
  have hz2 : 2 ≤ z := by omega
  have hL : 0 ≤ L := by
    let A : ℝ := ∑ p ∈ suzukiSupportedBelow S z, S.nu p
    have hA : 0 ≤ A := by
      apply Finset.sum_nonneg
      intro p hp
      have hpP := (Finset.mem_filter.mp hp).1
      exact (S.nu_pos_of_prime p (Nat.prime_of_mem_primeFactors hpP)
        (Nat.mem_primeFactors.mp hpP).2.1).le
    have hzR : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz2
    have hAL : A ≤ L := by
      dsimp only [A, L]
      rw [suzukiPrimeMassBelow_natCast S z]
      exact lemmaFourteenOne_localProduct_mass hlocal hzR
    exact hA.trans hAL
  have htail : suzukiActualT S N D z ≤ suzukiExponentialTail L M := by
    apply suzukiActualT_le_exponentialTail_of_support S hL
    · intro n hn
      dsimp only [M] at hn
      exact suzukiSourceV_eq_zero_below_natCeil_rpow S hD hs hz (by omega)
    · intro n
      dsimp only [L]
      exact suzukiLemma14_1_pointwise_of_localProduct S n D z hlocal hz2
  have hexp :
      suzukiExponentialTail L M ≤
        L ^ M / (M.factorial : ℝ) * Real.exp L := by
    exact (suzuki_lemma14_2_infinite_tail L M hL).2
  exact htail.trans hexp

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCaseIIIntegralTransportRelative

open scoped Classical BigOperators Interval

open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open SwitchingPrinciple

open SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in

theorem caseIIPositiveDeltaIntegralPart_source_exact_relative
    (H : Section13HatLayers) {N : ℕ} {D d Δ σ C K s : ℝ}
    (hD : 1 < D) (hs : 0 < s) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hcut : 0 ≤ (1 - 1 / σ) ^ (1 - Δ))
    (hiii : (∫ t in (3 : ℝ)..σ,
        qD H (ErrorSign.ofDepth N).opposite D d Δ t) ≤
      (1 - 1 / σ) ^ (1 - Δ) *
        lambda H (ErrorSign.ofDepth N) D d 0 3)
    (hcubic : lambda H (ErrorSign.ofDepth N) D d 0 3 ≤
      perturbation D d 0 3 *
        lambda H (ErrorSign.ofDepth N) D d 0 s) :
    caseIIPositiveDeltaIntegralPart H N D (D ^ (1 / (3 : ℝ)))
        d Δ σ C K s ≤
      C * Real.exp (Real.sqrt K) * errorEnvelope H N D d s *
        (Real.log D) ^ (-Δ) *
        ((1 + 3 * K / Real.log D) *
          (1 - 1 / σ) ^ (1 - Δ) * perturbation D d 0 3) := by
  let c : ℝ := (1 - 1 / σ) ^ (1 - Δ)
  let R : ℝ := perturbation D d 0 3
  let E : ℝ := errorEnvelope H N D d s
  let L : ℝ := (Real.log D) ^ (-Δ)
  let P : ℝ := C * Real.exp (Real.sqrt K)
  let I : ℝ := ∫ t in (3 : ℝ)..σ,
    qD H (ErrorSign.ofDepth N).opposite D d Δ t
  have hlog : 0 < Real.log D := Real.log_pos hD
  have hlogy : Real.log (D ^ (1 / (3 : ℝ))) = (1 / 3 : ℝ) * Real.log D := by
    rw [Real.log_rpow (zero_lt_one.trans hD)]
  have hratio : 1 + K / Real.log (D ^ (1 / (3 : ℝ))) =
      1 + 3 * K / Real.log D := by
    rw [hlogy]
    field_simp [ne_of_gt hlog]

  have hlambda : lambda H (ErrorSign.ofDepth N) D d 0 s = s * E := by
    dsimp [E]
    unfold lambda errorEnvelope
    norm_num
    simp only [Real.rpow_add hs, Real.rpow_one]
    ring
  have hI : (1 / s) * I ≤ (c * R) * E := by
    have hchain : I ≤ c * (R * lambda H (ErrorSign.ofDepth N) D d 0 s) := by
      calc
        I ≤ c * lambda H (ErrorSign.ofDepth N) D d 0 3 := by
          simpa [I, c] using hiii
        _ ≤ c * (R * lambda H (ErrorSign.ofDepth N) D d 0 s) :=
          mul_le_mul_of_nonneg_left (by simpa [R] using hcubic)
            (by simpa [c] using hcut)
    have hscaled := mul_le_mul_of_nonneg_left hchain (one_div_nonneg.mpr hs.le)
    calc
      (1 / s) * I ≤ (1 / s) *
          (c * (R * lambda H (ErrorSign.ofDepth N) D d 0 s)) := hscaled
      _ = (c * R) * E := by
        rw [hlambda]
        field_simp [ne_of_gt hs]

  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hL : 0 ≤ L := by dsimp [L]; exact Real.rpow_nonneg hlog.le _
  have hr : 0 ≤ 1 + 3 * K / Real.log D := by positivity
  have hscale : 0 ≤ (1 + 3 * K / Real.log D) * P * L := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hI hscale
  rw [caseIIPositiveDeltaIntegralPart, hratio]
  change (3 / s) * (1 + 3 * K / Real.log D) *
      (P * L * ((1 / 3) * I)) ≤
    P * E * L * ((1 + 3 * K / Real.log D) * c * R)
  calc
    _ = ((1 + 3 * K / Real.log D) * P * L) * ((1 / s) * I) := by ring
    _ ≤ ((1 + 3 * K / Real.log D) * P * L) * ((c * R) * E) := hscaled
    _ = _ := by ring

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiRoundedEndpointError

open scoped Classical BigOperators Interval

open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

open SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in

theorem suzukiVProduct_natCeil_real_eq
    (S : BoundingSieve) {x : ℝ} {z : ℕ} (hz : z = ⌈x⌉₊) :
    suzukiVProduct S (z : ℝ) = suzukiVProduct S x := by
  exact suzukiVProduct_natCeil_eq S hz

set_option maxHeartbeats 800000 in

theorem caseIIRoundedIntegralPart_source_relative
    (H : Section13HatLayers) {N : ℕ} {D yr d Δ σ C K s : ℝ}
    (hyr : yr = D ^ (1 / (3 : ℝ)))
    (hD : 1 < D) (hs : 0 < s) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hcut : 0 ≤ (1 - 1 / σ) ^ (1 - Δ))
    (hiii : (∫ t in (3 : ℝ)..σ,
        qD H (ErrorSign.ofDepth N).opposite D d Δ t) ≤
      (1 - 1 / σ) ^ (1 - Δ) *
        lambda H (ErrorSign.ofDepth N) D d 0 3)
    (hcubic : lambda H (ErrorSign.ofDepth N) D d 0 3 ≤
      perturbation D d 0 3 *
        lambda H (ErrorSign.ofDepth N) D d 0 s) :
    caseIIPositiveDeltaIntegralPart H N D yr d Δ σ C K s ≤
      C * Real.exp (Real.sqrt K) * errorEnvelope H N D d s *
        (Real.log D) ^ (-Δ) *
        ((1 + 3 * K / Real.log D) *
          (1 - 1 / σ) ^ (1 - Δ) * perturbation D d 0 3) := by
  rw [hyr]
  exact caseIIPositiveDeltaIntegralPart_source_exact_relative
    H hD hs hC hK hcut hiii hcubic

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiRoundedEndpointTransport

open scoped Classical BigOperators Interval

open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

open SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in

noncomputable def caseIIRoundedTransportErr
    (S : BoundingSieve) (H : Section13HatLayers) (N : ℕ)
    (D yr zr d Δ σ C K B0 s : ℝ) : ℝ :=
  B0 + suzukiVProduct S zr *
    ((3 / s) * (K / Real.log yr) * finiteSourceLayer 1 2 N 3 +
      (3 / s) * (1 + K / Real.log yr) *
        caseIIEndpointSigma11 K N D σ +
      (3 / s) * (1 + K / Real.log yr) *
        caseIIEndpointQD H N D d Δ σ C K)

set_option maxHeartbeats 1200000 in

theorem caseII_total_le_concrete_finiteSourceLayer_add_rawBase_natCeil
    (S : BoundingSieve)
    {K s endpointErr : ℝ} {N D y z : ℕ}
    (hN : Odd N)
    (hD : Real.exp 1 ≤ (D : ℝ))
    (hs : 0 < s) (hs3 : s ≤ 3) (hK : 0 ≤ K)
    (hyz : y ≤ z) (hyLower : (y - 1) ^ 3 < D) (hyUpper : D ≤ y ^ 3)
    (hzceil : z = ⌈(D : ℝ) ^ (1 / s)⌉₊)
    (hzr2 : 2 ≤ (D : ℝ) ^ (1 / s))
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hendpoint :
      (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) ≤
        suzukiVProduct S ((D : ℝ) ^ (1 / s)) *
          ((3 / s) * finiteSourceLayer 1 2 N 3) + endpointErr) :
    (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D z) ≤
      suzukiVProduct S (z : ℝ) * finiteSourceLayer 1 2 N s + endpointErr +
        suzukiVProduct S (z : ℝ) * (9 * K / (s * Real.log (D : ℝ))) := by
  have hDone : 1 < (D : ℝ) :=
    (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hD
  have hVz : suzukiVProduct S (z : ℝ) =
      suzukiVProduct S ((D : ℝ) ^ (1 / s)) :=
    suzukiVProduct_natCeil_eq S hzceil
  have hDnat : 0 < D := by omega
  have hzr0 : 0 < (D : ℝ) ^ (1 / s) :=
    natCast_rpow_one_div_pos hDnat s
  have hVOneRound :
      suzukiVOne S (D : ℝ) 2 (z : ℝ) =
        suzukiVOne S (D : ℝ) 2 ((D : ℝ) ^ (1 / s)) := by
    have hNorm :
        suzukiVOneNormalized S (D : ℝ) 2 (z : ℝ) =
          suzukiVOneNormalized S (D : ℝ) 2 ((D : ℝ) ^ (1 / s)) := by
      unfold suzukiVOneNormalized suzukiLemmaEightSixPrimeSum
      apply Finset.sum_congr
      · ext p
        simp only [mem_filter]
        rw [Nat.cast_lt, nat_lt_natCeil_iff_lt_real hzr0 hzceil]
      · intro p hp
        have hsuffix :
            (∏ q ∈ S.prodPrimes.primeFactors.filter
                (fun q : ℕ => p ≤ q ∧ (q : ℝ) < (z : ℝ)),
              (1 - S.nu q)⁻¹) =
              ∏ q ∈ S.prodPrimes.primeFactors.filter
                (fun q : ℕ => p ≤ q ∧
                  (q : ℝ) < (D : ℝ) ^ (1 / s)),
                (1 - S.nu q)⁻¹ := by
          congr 1
          ext q
          simp only [mem_filter]
          rw [Nat.cast_lt, nat_lt_natCeil_iff_lt_real hzr0 hzceil]
        rw [hsuffix]
    unfold suzukiVOne
    rw [suzukiVProduct_natCeil_eq S hzceil, hNorm]
  have hbase0 : suzukiSourceV S 1 D z ≤
      suzukiVProduct S ((D : ℝ) ^ (1 / s)) *
        (finiteSourceLayer 1 2 1 s +
          K * 3 ^ 2 / (s * Real.log (D : ℝ))) := by
    rw [suzukiSourceV_one_eq_suzukiVOne_two, hVOneRound]
    convert suzukiVOne_le_V_mul_fOne_add_localError
      (S := S) (D := (D : ℝ)) (β := (2 : ℝ))
      (z := (D : ℝ) ^ (1 / s)) (s := s) (K := K)
      hDone (by norm_num) hs (by norm_num at hs3 ⊢; exact hs3)
      rfl hzr2 hK hlocal using 1; ring
  have hbase : suzukiSourceV S 1 D z ≤
      suzukiVProduct S (z : ℝ) *
        (finiteSourceLayer 1 2 1 s + 9 * K / (s * Real.log (D : ℝ))) := by
    rw [hVz]
    convert hbase0 using 1; ring
  have hendpoint' :
      (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) ≤
        suzukiVProduct S (z : ℝ) *
          (((2 : ℝ) + 1) / s * finiteSourceLayer 1 2 N ((2 : ℝ) + 1)) +
          endpointErr := by
    rw [hVz]
    convert hendpoint using 1; norm_num
  have hbase' : suzukiSourceV S 1 D z ≤
      suzukiVProduct S (z : ℝ) *
        (finiteSourceLayer 1 2 1 s +
          K * ((2 : ℝ) + 1) ^ 2 / (s * Real.log (D : ℝ))) := by
    convert hbase using 1; ring
  have hraw := caseII_source_finite_assembly
    (S := S) (β := (2 : ℝ)) (s := s) (K := K)
    (Vz := suzukiVProduct S (z : ℝ)) (endpointErr := endpointErr)
    hN hs (by norm_num at hs3 ⊢; exact hs3)
    hyz hyLower hyUpper hendpoint' hbase'
  convert hraw using 1; ring

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiMovingClaim146iIICorrected

open Set Filter Topology

open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

open BridgeAssembly CutoffCorrectedRatio

set_option maxHeartbeats 1200000 in

def MovingDerivativeDDECertificateOnSource
    (H : Section13HatLayers) (d : ℝ) : Prop :=
  ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
    4 ≤ sourceSigma D d ∧
    ∀ (sign : ErrorSign) (ε t : ℝ),
      (ε = 0 ∨ ε = 1) → 2 + sign.epsilon < t →
      t < sourceSigma D d →
      weightedHat H sign t * perturbationSlope D d ε t ≤
        t * H.T sign.opposite (t - 1)

set_option maxHeartbeats 1200000 in

private lemma wu323_corrected_lambda_nonneg
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {D d : ℝ} (hD : 1 < D) (sign : ErrorSign) {t : ℝ} (ht : 0 < t) :
    0 ≤ lambda H sign D d 1 t := by
  rw [lambda_eq_perturb_mul_weightedHat]
  apply mul_nonneg
  · apply Real.rpow_nonneg
    have hu : 0 ≤ (t + 1) ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_pos hD).le
    linarith
  · exact mul_nonneg (sq_nonneg t) (hH.positive sign t ht).le

set_option maxHeartbeats 1200000 in

theorem eventually_claim14_6_i_ii_at_sourceSigma_of_derivativeDDE
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {d Δ : ℝ} (hd1 : 1 < d) (hΔ : -1 < Δ)
    (hcert : MovingDerivativeDDECertificateOnSource H d) :
    ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      Claim14_6_MonotoneLambdaPremise H D d (sourceSigma D d) ∧
      Claim14_6_MonotoneQPremise H D d Δ (sourceSigma D d) := by
  rcases hcert with ⟨Da, hDa, hcert⟩
  let ρ : ℝ := (1 + Δ) / 12
  let C : ℝ := (1 + 4 * d) * 5 ^ d
  have hρ : 0 < ρ := by
    dsimp [ρ]
    have : 0 < 1 + Δ := by linarith
    exact div_pos this (by norm_num)
  have hC : 0 ≤ C := by
    dsimp [C]
    have hfactor : 0 ≤ 1 + 4 * d := by linarith
    exact mul_nonneg hfactor (Real.rpow_nonneg (by norm_num) _)
  let X : ℝ := max 1 (C / ρ)
  let Db : ℝ := Real.exp X
  have hX : 0 < X := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hDb : 1 < Db := by
    dsimp [Db]
    exact Real.one_lt_exp_iff.mpr hX
  let D₀ : ℝ := max Da Db
  refine ⟨D₀, hDa.trans_le (le_max_left _ _), ?_⟩
  intro D hD
  have hDaD : Da ≤ D := (le_max_left Da Db).trans hD
  have hDbD : Db ≤ D := (le_max_right Da Db).trans hD
  have hD1 : 1 < D := hDa.trans_le hDaD
  have hlog : 0 < Real.log D := Real.log_pos hD1
  rcases hcert D hDaD with ⟨hσ4, hdom⟩
  have hXD : X ≤ Real.log D := by
    apply (Real.le_log_iff_exp_le (zero_lt_one.trans hD1)).2
    simpa [Db] using hDbD
  have hClog : C ≤ ρ * Real.log D := by
    have hCrho : C / ρ ≤ X := le_max_right _ _
    have := hCrho.trans hXD
    simpa [mul_comm] using (div_le_iff₀ hρ).mp this
  have hi : Claim14_6_MonotoneLambdaPremise H D d (sourceSigma D d) :=
    claim14_6_i_of_explicit_derivative_domination hH hlog hdom
  have hi' := hi
  unfold Claim14_6_MonotoneLambdaPremise at hi'
  rw [hH.betaHat_eq] at hi'
  refine ⟨hi, ?_⟩
  unfold Claim14_6_MonotoneQPremise
  rw [hH.betaHat_eq]
  intro sign
  cases sign with
  | plus =>
      have hshift : AntitoneOn
          (fun t => lambda H ErrorSign.minus D d 1 (t - 1))
          (Ioc (2 + 1) (sourceSigma D d)) := by
        intro x hx y hy hxy
        apply hi' ErrorSign.minus 1 (Or.inr rfl)
        · constructor
          · simp [ErrorSign.epsilon]; linarith [hx.1]
          · linarith [hx.2]
        · constructor
          · simp [ErrorSign.epsilon]; linarith [hy.1]
          · linarith [hy.2]
        · linarith
      apply qD_mul_antitoneOn_of_shifted_lambda H ErrorSign.plus D d Δ hΔ.le
        (S := Ioc (2 + 1) (sourceSigma D d))
      · intro t ht
        change 1 < t
        have ht3 : 3 < t := by norm_num at ht ⊢; exact ht.1
        linarith
      · exact hshift
      · intro t ht
        exact wu323_corrected_lambda_nonneg hH hD1 ErrorSign.minus (by linarith [ht.1])
  | minus =>
      have hlargeFixed : (1 + 4 * d) * (4 + 1) ^ d ≤ ρ * Real.log D := by
        norm_num [C] at hClog ⊢
        exact hClog
      have hshortFixed : ρ * (4 * (4 - 1)) ≤ 1 + Δ := by
        dsimp [ρ]
        ring_nf
        exact le_rfl
      have hlow : AntitoneOn
          (fun t => qD H ErrorSign.plus D d Δ t * t) (Ioc 2 4) := by
        exact qD_mul_antitoneOn_short_minus
          (H := H) (β := 2) (D := D) (d := d) (Δ := Δ)
          (τ := 4) (σ := 4) (ρ := ρ) hH (by linarith) hΔ.le hρ hlog
          hlargeFixed (by norm_num) (by norm_num) le_rfl hshortFixed
      have hshift : AntitoneOn
          (fun t => lambda H ErrorSign.plus D d 1 (t - 1))
          (Icc 4 (sourceSigma D d)) := by
        intro x hx y hy hxy
        apply hi' ErrorSign.plus 1 (Or.inr rfl)
        · constructor
          · simp [ErrorSign.epsilon]; linarith [hx.1]
          · linarith [hx.2]
        · constructor
          · simp [ErrorSign.epsilon]; linarith [hy.1]
          · linarith [hy.2]
        · linarith
      have hhigh : AntitoneOn
          (fun t => qD H ErrorSign.plus D d Δ t * t)
          (Icc 4 (sourceSigma D d)) := by
        apply qD_mul_antitoneOn_of_shifted_lambda H ErrorSign.minus D d Δ hΔ.le
        · intro t ht
          change 1 < t
          have ht4 : 4 ≤ t := ht.1
          linarith
        · exact hshift
        · intro t ht
          exact wu323_corrected_lambda_nonneg hH hD1 ErrorSign.plus (by linarith [ht.1])
      intro x hx y hy hxy
      simp [ErrorSign.epsilon] at hx hy
      by_cases hy4 : y ≤ 4
      · exact hlow ⟨hx.1, hxy.trans hy4⟩ ⟨hy.1, hy4⟩ hxy
      · have h4y : 4 ≤ y := (lt_of_not_ge hy4).le
        by_cases hx4 : x ≤ 4
        · exact (hhigh ⟨le_rfl, hσ4⟩ ⟨h4y, hy.2⟩ h4y).trans
            (hlow ⟨hx.1, hx4⟩ ⟨by norm_num, le_rfl⟩ hx4)
        · exact hhigh ⟨(lt_of_not_ge hx4).le, hx.2⟩ ⟨h4y, hy.2⟩ hxy

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim146FullInternal

open scoped Classical BigOperators Interval

open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

open SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne

open SwitchingPrinciple.SuzukiLemma144KappaOne.Section13QhatMajorantClosure

open SwitchingPrinciple.SuzukiLemma144KappaOne.BridgeAssembly

open SwitchingPrinciple.SuzukiLemma144KappaOne.CutoffCorrectedRatio

namespace SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1600000 in

theorem derivativeDDECertificateOnSource_of_singleQhatMajorant
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {d : ℝ} (hd : 0 < d)
    (Q : CutoffMajorant (section13Qhat H)) :
    MovingDerivativeDDECertificateOnSource H d := by
  obtain ⟨M, Dl, hM1, hM4, hDl, hlarge⟩ :=
    moving_derivativeDDE_largeRange_of_section13HatSourceContract hH hd Q
  obtain ⟨Dc, hDc, hcompact⟩ :=
    eventually_derivativeDDE_domination_on_compactRange
      (M := M) hH.toSection13HatContract hd.le (by linarith [hM4])
  let D₀ : ℝ := max Dl Dc
  refine ⟨D₀, hDl.trans_le (le_max_left _ _), ?_⟩
  intro D hD
  have hDlD : Dl ≤ D := (le_max_left Dl Dc).trans hD
  have hDcD : Dc ≤ D := (le_max_right Dl Dc).trans hD
  rcases hlarge D hDlD with ⟨hMσ, hlargeD⟩
  refine ⟨hM4.trans hMσ, ?_⟩
  intro sign ε t hε ht htσ
  by_cases htM : t ≤ M
  · exact hcompact D hDcD sign ε t hε ht htM
  · exact hlargeD sign ε t hε (le_of_not_ge htM) htσ.le

set_option maxHeartbeats 1600000 in

theorem eventually_claim14_6_full_internal_at_sourceSigma
    {H : Section13HatLayers} {d Δ : ℝ}
    (hH : Section13HatSourceContract H) (hd1 : 1 < d)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) :
    ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      Claim14_6_MonotoneLambdaPremise H D d (sourceSigma D d) ∧
      Claim14_6_MonotoneQPremise H D d Δ (sourceSigma D d) ∧
      (∀ (sign : ErrorSign) (s : ℝ),
        2 + sign.epsilon ≤ s → s ≤ sourceSigma D d →
        (∫ t in s..sourceSigma D d, qD H sign.opposite D d Δ t) <
          (1 - 1 / sourceSigma D d) ^ (1 - Δ) *
            lambda H sign D d 0 s) := by
  let Q : CutoffMajorant (section13Qhat H) :=
    section13Qhat_cutoffMajorant_internal hH
  have hcert : MovingDerivativeDDECertificateOnSource H d :=
    derivativeDDECertificateOnSource_of_singleQhatMajorant hH (by linarith) Q
  obtain ⟨D12, hD12, h12⟩ :=
    eventually_claim14_6_i_ii_at_sourceSigma_of_derivativeDDE
      hH.toSection13HatContract hd1 (by linarith) hcert
  obtain ⟨D3, hD3, h3⟩ :=
    moving_claim14_6_iii_of_section13HatSourceContract
      (d := d) (Δ := Δ) hH (by linarith) hΔ0 hΔ1
  let D₀ : ℝ := max D12 D3
  refine ⟨D₀, hD12.trans_le (le_max_left _ _), ?_⟩
  intro D hD
  have hD12D : D12 ≤ D := (le_max_left D12 D3).trans hD
  have hD3D : D3 ≤ D := (le_max_right D12 D3).trans hD
  exact ⟨(h12 D hD12D).1, (h12 D hD12D).2, h3 D hD3D⟩

end SwitchingPrinciple.SuzukiLemma144KappaOne

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144Sigma12NatCeil

open scoped Classical BigOperators Interval

open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

open SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

open SwitchingPrinciple.SuzukiLemma144KappaOne.Section13QhatMajorantClosure

set_option maxHeartbeats 1600000 in

noncomputable def sigma12ContractionMultiplier (σ Δ : ℝ) : ℝ :=
  (1 - 1 / σ) ^ (1 - Δ)

set_option maxHeartbeats 1600000 in

noncomputable def sigma12InheritedBudget
    (S : BoundingSieve) (H : Section13HatLayers)
    (N D z : ℕ) (C K d Δ s : ℝ) : ℝ :=
  C * Real.exp (Real.sqrt K) * suzukiVProduct S (z : ℝ) *
    (Real.log (D : ℝ)) ^ (-Δ) * errorEnvelope H N (D : ℝ) d s

set_option maxHeartbeats 1600000 in

noncomputable def sigma12EndpointRemainder
    (S : BoundingSieve) (H : Section13HatLayers)
    (N D z : ℕ) (C K d Δ s σ : ℝ) : ℝ :=
  C * Real.exp (Real.sqrt K) * suzukiVProduct S (z : ℝ) *
    (Real.log (D : ℝ)) ^ (-Δ) *
      ((6 * K ^ 2 * qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ s /
          Real.log ((D : ℝ) ^ (1 / σ))) * (s / s))

set_option maxHeartbeats 1600000 in

theorem exists_sigma12_sameC_strictFactor
    {σ Δ : ℝ} (hσ : 1 < σ) (hΔ : Δ < 1) :
    ∃ q : Lemma144StrictFactor,
      q.ρ = (1 + sigma12ContractionMultiplier σ Δ) / 2 ∧
      sigma12ContractionMultiplier σ Δ < q.ρ := by
  have hσ0 : 0 < σ := zero_lt_one.trans hσ
  have hbasepos : 0 < 1 - 1 / σ := sub_pos.mpr ((div_lt_one hσ0).2 hσ)
  have hbaselt : 1 - 1 / σ < 1 := by
    have : 0 < 1 / σ := one_div_pos.mpr hσ0
    linarith
  have hexp : 0 < 1 - Δ := sub_pos.mpr hΔ
  have ha0 : 0 ≤ sigma12ContractionMultiplier σ Δ := by
    exact Real.rpow_nonneg hbasepos.le _
  have ha1 : sigma12ContractionMultiplier σ Δ < 1 := by
    exact Real.rpow_lt_one hbasepos.le hbaselt hexp
  let q : Lemma144StrictFactor :=
    { ρ := (1 + sigma12ContractionMultiplier σ Δ) / 2
      nonneg := by linarith
      lt_one := by linarith }
  refine ⟨q, rfl, ?_⟩
  dsimp [q]
  linarith

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIICubicClosedEndpoint

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

namespace SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 3000000 in

lemma qDClamp_conditions_of_claim14_6_ii_closed
    {H : Section13HatLayers} {β D d Δ τ σ : ℝ}
    (hH : Section13HatContract H β) (sign : ErrorSign)
    (hD : 1 < D) (hτ : H.betaHat + sign.epsilon ≤ τ) (_hτσ : τ ≤ σ)
    (hii : Claim14_6_MonotoneQPremise H D d Δ σ) :
    Continuous (qDClamp H sign.opposite D d Δ τ) ∧
      (∀ t ∈ Icc τ σ, 0 ≤ qDClamp H sign.opposite D d Δ τ t) ∧
      AntitoneOn (fun t => qDClamp H sign.opposite D d Δ τ t * t) (Icc τ σ) := by
  have heps : 0 ≤ sign.epsilon := by cases sign <;> simp [ErrorSign.epsilon]
  have hτ1 : 1 < τ := by
    rw [hH.betaHat_eq] at hτ
    linarith [hH.beta_gt_one]
  have hqcont : ContinuousOn (qD H sign.opposite D d Δ) (Ioi 1) := by
    unfold qD
    have hlog : 0 < Real.log D := Real.log_pos hD
    have htpos : ∀ t ∈ Ioi (1 : ℝ), 0 < t := fun t ht => zero_lt_one.trans ht
    have htmpos : ∀ t ∈ Ioi (1 : ℝ), 0 < t - 1 := fun t ht => sub_pos.mpr ht
    have htpow : ContinuousOn (fun t : ℝ => t ^ d) (Ioi 1) :=
      continuousOn_id.rpow continuousOn_const
        (fun t ht => Or.inl (ne_of_gt (htpos t ht)))
    have hbase : ContinuousOn (fun t : ℝ => 1 + t ^ d / Real.log D) (Ioi 1) :=
      continuousOn_const.add (htpow.div_const _)
    have hbasePos : ∀ t ∈ Ioi (1 : ℝ), 0 < 1 + t ^ d / Real.log D := by
      intro t ht
      have : 0 ≤ t ^ d / Real.log D :=
        div_nonneg (Real.rpow_nonneg (htpos t ht).le _) hlog.le
      linarith
    have houter : ContinuousOn
        (fun t : ℝ => (1 + t ^ d / Real.log D) ^ (t - 1)) (Ioi 1) :=
      hbase.rpow (continuousOn_id.sub continuousOn_const)
        (fun t ht => Or.inl (ne_of_gt (hbasePos t ht)))
    have hshift : ContinuousOn
        (fun t : ℝ => (t - 1) ^ (H.kappaHat - 1 + 1)) (Ioi 1) :=
      (continuousOn_id.sub continuousOn_const).rpow continuousOn_const
        (fun t ht => Or.inl (ne_of_gt (htmpos t ht)))
    have hratio : ContinuousOn (fun t : ℝ => t / (t - 1)) (Ioi 1) :=
      continuousOn_id.div (continuousOn_id.sub continuousOn_const)
        (fun t ht => ne_of_gt (htmpos t ht))
    have hratioPow : ContinuousOn (fun t : ℝ => (t / (t - 1)) ^ Δ) (Ioi 1) :=
      hratio.rpow continuousOn_const (fun t ht =>
        Or.inl (ne_of_gt (div_pos (htpos t ht) (htmpos t ht))))
    have hTshift : ContinuousOn (fun t : ℝ => H.T sign.opposite (t - 1)) (Ioi 1) :=
      (hH.continuous sign.opposite).comp
        (continuousOn_id.sub continuousOn_const) (by
          intro t ht
          exact show 0 < t - 1 from sub_pos.mpr (show 1 < t from ht))
    exact ((houter.mul hshift).mul hTshift).mul hratioPow
  have hcont : Continuous (qDClamp H sign.opposite D d Δ τ) := by
    apply hqcont.comp_continuous (continuous_const.max continuous_id)
    intro t
    exact hτ1.trans_le (le_max_left τ t)
  refine ⟨hcont, ?_, ?_⟩
  · intro t ht
    rw [qDClamp_eq_of_le H sign.opposite D d Δ ht.1]
    exact (qD_pos H sign.opposite hD (hτ1.trans_le ht.1)
      (hH.positive sign.opposite (t - 1)
        (sub_pos.mpr (hτ1.trans_le ht.1)))).le
  · let f : ℝ → ℝ := fun t => qDClamp H sign.opposite D d Δ τ t * t
    have hfcont : Continuous f := hcont.mul continuous_id
    intro x hx y hy hxy
    change f y ≤ f x
    by_cases hxy' : x = y
    · simp [hxy']
    have hxylt : x < y := lt_of_le_of_ne hxy hxy'
    by_cases hxopen : H.betaHat + sign.epsilon < x
    · dsimp [f]
      rw [qDClamp_eq_of_le H sign.opposite D d Δ hx.1,
        qDClamp_eq_of_le H sign.opposite D d Δ hy.1]
      exact hii sign ⟨hxopen, hx.2⟩
        ⟨hxopen.trans hxylt, hy.2⟩ hxy
    · have hxeq : x = H.betaHat + sign.epsilon :=
        le_antisymm (le_of_not_gt hxopen) (hτ.trans hx.1)
      have hsub : Ioc x y ⊆ {u | f y ≤ f u} := by
        intro u hu
        change qDClamp H sign.opposite D d Δ τ y * y ≤
          qDClamp H sign.opposite D d Δ τ u * u
        rw [qDClamp_eq_of_le H sign.opposite D d Δ hy.1,
          qDClamp_eq_of_le H sign.opposite D d Δ (hx.1.trans hu.1.le)]
        exact hii sign
          ⟨by simpa [hxeq] using hu.1, hu.2.trans hy.2⟩
          ⟨by simpa [hxeq] using hxylt, hy.2⟩ hu.2
      have hclosed : IsClosed {u | f y ≤ f u} :=
        isClosed_le continuous_const hfcont
      apply (closure_minimal hsub hclosed)
      rw [closure_Ioc (ne_of_lt hxylt)]
      exact ⟨le_rfl, hxy⟩

set_option maxHeartbeats 3000000 in

theorem lemma8_7_qD_of_claim14_6_ii_closed
    {S : BoundingSieve} {H : Section13HatLayers}
    {β D z v w s τ σ K d Δ : ℝ} (sign : ErrorSign)
    (hH : Section13HatContract H β)
    (hD : 1 < D) (hz2 : 2 ≤ z) (hv2 : 2 ≤ v) (hw2 : 2 ≤ w)
    (hwv : w ≤ v) (hvz : v ≤ z)
    (hz : z = D ^ (1 / s)) (hv : v = D ^ (1 / τ))
    (hw : w = D ^ (1 / σ))
    (hτ : H.betaHat + sign.epsilon ≤ τ) (hτσ : τ ≤ σ)
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K)
    (hii : Claim14_6_MonotoneQPremise H D d Δ σ) :
    suzukiLemmaEightSevenPrimeSum S D w v z
        (qD H sign.opposite D d Δ) ≤
      (1 / s) * (∫ t in τ..σ, qD H sign.opposite D d Δ t) +
        (6 * K ^ 2 * qD H sign.opposite D d Δ τ / Real.log w) * (τ / s) := by
  let Q := qDClamp H sign.opposite D d Δ τ
  obtain ⟨hcont, hnonneg, hanti⟩ :=
    qDClamp_conditions_of_claim14_6_ii_closed hH sign hD hτ hτσ hii
  have h87 := suzukiLemmaEightSevenDimensionOne hD hz2 hv2 hw2 hwv hvz
    hz hv hw hcont hnonneg hanti hK hlocal
  have hτpos : 0 < τ := by
    have heps : 0 ≤ sign.epsilon := by cases sign <;> simp [ErrorSign.epsilon]
    rw [hH.betaHat_eq] at hτ
    linarith [hH.beta_gt_one]
  have hcoord : ∀ x ∈ Icc w v, Real.log D / Real.log x ∈ Icc τ σ := by
    intro x hx
    exact SuzukiPowerCoordinates.log_div_log_mem_Icc hD hτpos hτσ hv hw hx
  have hprime : suzukiLemmaEightSevenPrimeSum S D w v z Q =
      suzukiLemmaEightSevenPrimeSum S D w v z (qD H sign.opposite D d Δ) := by
    unfold suzukiLemmaEightSevenPrimeSum
    apply Finset.sum_congr rfl
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have ht := hcoord (p : ℝ) ⟨hp'.1, hp'.2.le⟩
    rw [show Q (Real.log D / Real.log p) =
        qD H sign.opposite D d Δ (Real.log D / Real.log p) by
      exact qDClamp_eq_of_le H sign.opposite D d Δ ht.1]
  have hint : (∫ t in τ..σ, Q t) =
      ∫ t in τ..σ, qD H sign.opposite D d Δ t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hτσ]
    intro t ht
    exact qDClamp_eq_of_le H sign.opposite D d Δ ht.1
  rw [hprime, hint, qDClamp_eq_of_le H sign.opposite D d Δ le_rfl] at h87
  exact h87

set_option maxHeartbeats 3000000 in

theorem sigma12_middle_le_qD_lemma8_7_closed
    {S : BoundingSieve} {H : Section13HatLayers}
    {β D z v w s τ σ K d Δ : ℝ} (sign : ErrorSign) (R : ℝ → ℝ)
    (hmajorant : ∀ p ∈ S.prodPrimes.primeFactors,
      w ≤ (p : ℝ) → (p : ℝ) < v →
      R (Real.log D / Real.log p) ≤
        qD H sign.opposite D d Δ (Real.log D / Real.log p))
    (hH : Section13HatContract H β)
    (hD : 1 < D) (hz2 : 2 ≤ z) (hv2 : 2 ≤ v) (hw2 : 2 ≤ w)
    (hwv : w ≤ v) (hvz : v ≤ z)
    (hz : z = D ^ (1 / s)) (hv : v = D ^ (1 / τ))
    (hw : w = D ^ (1 / σ))
    (hτ : H.betaHat + sign.epsilon ≤ τ) (hτσ : τ ≤ σ)
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K)
    (hii : Claim14_6_MonotoneQPremise H D d Δ σ) :
    suzukiLemmaEightSevenPrimeSum S D w v z R ≤
      (1 / s) * (∫ t in τ..σ, qD H sign.opposite D d Δ t) +
        (6 * K ^ 2 * qD H sign.opposite D d Δ τ / Real.log w) *
          (τ / s) := by
  exact (suzukiLemmaEightSevenPrimeSum_mono_on_middle
    S D w v z R (qD H sign.opposite D d Δ) hmajorant).trans
      (lemma8_7_qD_of_claim14_6_ii_closed (S := S) (H := H) (sign := sign)
        hH hD hz2 hv2 hw2 hwv hvz hz hv hw hτ hτσ hK hlocal hii)

end SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 3000000 in

theorem sigmaTwelve_suzukiVProduct_le_qD_lemma8_7_natCeil_closed
    {S : BoundingSieve} {H : Section13HatLayers}
    {β C K d Δ w v s τ σ : ℝ} {N D znat : ℕ}
    (hH : Section13HatContract H β)
    (hD : 1 < (D : ℝ))
    (hv2 : 2 ≤ v) (hw2 : 2 ≤ w)
    (hwv : w ≤ v) (hvz : v ≤ (D : ℝ) ^ (1 / s))
    (hz : znat = ⌈(D : ℝ) ^ (1 / s)⌉₊)
    (hv : v = (D : ℝ) ^ (1 / τ))
    (hw : w = (D : ℝ) ^ (1 / σ))
    (hτ : H.betaHat + (ErrorSign.ofDepth N).epsilon ≤ τ)
    (hτσ : τ ≤ σ) (hK : 2 ≤ K)
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hii : Claim14_6_MonotoneQPremise H (D : ℝ) d Δ σ)
    (hC : 0 ≤ C) (hΔ : 0 ≤ Δ)
    (hCeil : ∀ p ∈ S.prodPrimes.primeFactors,
      w ≤ (p : ℝ) → (p : ℝ) < v → 2 ≤ p ∧ 2 * p ≤ D)
    (hT : ∀ p ∈ S.prodPrimes.primeFactors,
      w ≤ (p : ℝ) → (p : ℝ) < v →
      0 ≤ H.T (ErrorSign.ofDepth (N - 1)) (inheritedCoordinate D p))
    (h1413 : ∀ p ∈ S.prodPrimes.primeFactors,
      w ≤ (p : ℝ) → (p : ℝ) < v →
      Claim14_13PointwisePremise H N (D : ℝ) d Δ
        (Real.log (D : ℝ) / Real.log (p : ℝ)) ((D : ℝ) / (p : ℝ))) :
    sigmaTwelve S.prodPrimes.primeFactors S.nu
        (fun p => suzukiVProduct S (p : ℝ))
        (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
        (suzukiVProduct S (znat : ℝ)) C K Δ N D σ τ ≤
      C * Real.exp (Real.sqrt K) * suzukiVProduct S (znat : ℝ) *
        ((Real.log (D : ℝ)) ^ (-Δ) *
          ((1 / s) * (∫ t in τ..σ,
              qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) +
            (6 * K ^ 2 *
                qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ τ /
              Real.log w) * (τ / s))) := by
  classical
  let x : ℝ := (D : ℝ) ^ (1 / s)
  let Q : ℝ → ℝ := qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ
  have hDnat : 0 < D := by exact_mod_cast (show (0 : ℝ) < D by linarith)
  have hx : 0 < x := natCast_rpow_one_div_pos hDnat s
  have hV : suzukiVProduct S (znat : ℝ) = suzukiVProduct S x :=
    suzukiVProduct_natCeil_eq_power S hx (by simpa [x] using hz)
  have hcarrier : sigmaOneCarrier S.prodPrimes.primeFactors D σ τ =
      S.prodPrimes.primeFactors.filter
        (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < v) := by
    ext p
    simp only [sigmaOneCarrier, Finset.mem_filter]
    rw [hw, hv]
  have hsum :
      (∑ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D σ τ,
        S.nu p * suzukiVProduct S (p : ℝ) / suzukiVProduct S (znat : ℝ) *
          errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
            (inheritedCoordinate D p) *
          Real.log ((D ⌈/⌉ p : ℕ) : ℝ) ^ (-Δ)) ≤
        (Real.log (D : ℝ)) ^ (-Δ) *
          suzukiLemmaEightSevenPrimeSum S (D : ℝ) w v x Q := by
    rw [hcarrier]
    unfold suzukiLemmaEightSevenPrimeSum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp'.1
    have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hp'.1).2.1
    have hnu : 0 ≤ S.nu p := (S.nu_pos_of_prime p hpprime hpdiv).le
    have hpv : (p : ℝ) < v := hp'.2.2
    have hpx : (p : ℝ) < x := hpv.trans_le (by simpa [x] using hvz)
    have hsuffix : 0 ≤ ∏ q ∈ S.prodPrimes.primeFactors.filter
        (fun q : ℕ => p ≤ q ∧ (q : ℝ) < x), (1 - S.nu q)⁻¹ := by
      apply Finset.prod_nonneg
      intro q hq
      have hq' := Finset.mem_filter.mp hq
      have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq'.1
      have hqdiv : q ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hq'.1).2.1
      exact inv_nonneg.mpr
        (sub_nonneg.mpr (S.nu_lt_one_of_prime q hqprime hqdiv).le)
    have herr := naturalCeil_inherited_error_le_claim14_13 H
      (hCeil p hp'.1 hp'.2.1 hp'.2.2).1
      (hCeil p hp'.1 hp'.2.1 hp'.2.2).2 hΔ
      (hT p hp'.1 hp'.2.1 hp'.2.2)
      (h1413 p hp'.1 hp'.2.1 hp'.2.2)
    rw [show S.nu p * suzukiVProduct S (p : ℝ) /
        suzukiVProduct S (znat : ℝ) =
        S.nu p * (suzukiVProduct S (p : ℝ) /
          suzukiVProduct S (znat : ℝ)) by ring]
    rw [hV, suzukiVProduct_div_eq_suffix S hpx]
    dsimp [Q]
    have hmul := mul_le_mul_of_nonneg_left herr (mul_nonneg hnu hsuffix)
    nlinarith
  have houter : 0 ≤ C * Real.exp (Real.sqrt K) * suzukiVProduct S (znat : ℝ) :=
    mul_nonneg (mul_nonneg hC (Real.exp_nonneg _)) (suzukiVProduct_pos S _).le
  unfold sigmaTwelve
  apply (mul_le_mul_of_nonneg_left hsum houter).trans
  apply mul_le_mul_of_nonneg_left _ houter
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Real.log_nonneg hD.le) _)
  exact sigma12_middle_le_qD_lemma8_7_closed (S := S) (H := H)
    (ErrorSign.ofDepth N) Q (fun p hp hpw hpv => le_rfl)
    hH hD (by simpa [x] using hv2.trans hvz) hv2 hw2 hwv
    (by simpa [x] using hvz)
    (by simp [x]) hv hw hτ hτσ hK hlocal hii

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIAbsorption

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in

noncomputable def caseISourceOrderCoefficient (A D d : ℝ) : ℝ :=
  A / (Real.log (Real.log D) * sourceSigma D d)

set_option maxHeartbeats 1200000 in

theorem caseI_rpow_contraction_gap
    {Δ σ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hσ : 1 < σ) :
    (1 - Δ) / σ ≤ 1 - (1 - 1 / σ) ^ (1 - Δ) := by
  exact MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne.rpow_contraction_gap
    hΔ0 hΔ1 hσ

set_option maxHeartbeats 1200000 in

theorem caseI_midpoint_gap_lower
    {Δ σ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hσ : 1 < σ) :
    ∃ q : Lemma144StrictFactor,
      q.ρ = (1 + sigma12ContractionMultiplier σ Δ) / 2 ∧
      (1 - Δ) / (2 * σ) ≤ 1 - q.ρ := by
  obtain ⟨q, hq, _⟩ := exists_sigma12_sameC_strictFactor hσ hΔ1
  refine ⟨q, hq, ?_⟩
  have hgap := caseI_rpow_contraction_gap hΔ0 hΔ1 hσ
  rw [hq]
  unfold sigma12ContractionMultiplier
  calc
    (1 - Δ) / (2 * σ) = ((1 - Δ) / σ) / 2 := by ring
    _ ≤ (1 - (1 - 1 / σ) ^ (1 - Δ)) / 2 :=
      div_le_div_of_nonneg_right hgap (by norm_num)
    _ = 1 - (1 + (1 - 1 / σ) ^ (1 - Δ)) / 2 := by ring

set_option maxHeartbeats 1200000 in

theorem eventually_caseISourceOrderCoefficient_le_sameC_gap
    {A d Δ : ℝ} (_hA : 0 ≤ A) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hd : 7 / (1 - Δ) < d) :
    ∀ᶠ D : ℝ in atTop,
      ∃ q : Lemma144StrictFactor,
        q.ρ = (1 + sigma12ContractionMultiplier (sourceSigma D d) Δ) / 2 ∧
        caseISourceOrderCoefficient A D d ≤ 1 - q.ρ := by
  have hβ : 0 < 1 - Δ := sub_pos.mpr hΔ1
  have hd0 : 0 < d := by
    have : 0 < 7 / (1 - Δ) := by positivity
    linarith
  have hloglog : Tendsto (fun D : ℝ => Real.log (Real.log D)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  let L : ℝ := max 1 (2 * A / (1 - Δ))
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1)),
      hloglog.eventually_ge_atTop L] with D hD hll
  have hDpos : 0 < D := (Real.exp_pos (Real.exp 1)).trans_le hD
  have hlogDlower : Real.exp 1 ≤ Real.log D :=
    (Real.le_log_iff_exp_le hDpos).2 hD
  have hlogD1 : 1 ≤ Real.log D :=
    (Real.one_lt_exp_iff.mpr zero_lt_one).le.trans hlogDlower
  have hlog27D : Real.log (27 * D) = Real.log 27 + Real.log D := by
    rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt hDpos)]
  have hinner : Real.exp 1 < Real.log (27 * D) := by
    rw [hlog27D]
    have : 0 < Real.log (27 : ℝ) := Real.log_pos (by norm_num)
    linarith
  have hinnerpos : 0 < Real.log (27 * D) := (Real.exp_pos 1).trans hinner
  have hll27 : 1 < Real.log (Real.log (27 * D)) := by
    exact (Real.lt_log_iff_exp_lt hinnerpos).2 hinner
  have hfirst : 1 ≤ (Real.log D) ^ (1 / d) :=
    Real.one_le_rpow hlogD1 (one_div_nonneg.mpr hd0.le)
  have hσ : 1 < sourceSigma D d := by
    rw [sourceSigma]
    have hfirst0 : 0 < (Real.log D) ^ (1 / d) := by positivity
    calc
      1 ≤ (Real.log D) ^ (1 / d) := hfirst
      _ < (Real.log D) ^ (1 / d) * Real.log (Real.log (27 * D)) := by
        simpa only [mul_one] using mul_lt_mul_of_pos_left hll27 hfirst0
  obtain ⟨q, hq, hqgap⟩ := caseI_midpoint_gap_lower hΔ0 hΔ1 hσ
  refine ⟨q, hq, ?_⟩
  have hll1 : 1 ≤ Real.log (Real.log D) := (le_max_left 1 _).trans hll
  have hllpos : 0 < Real.log (Real.log D) := zero_lt_one.trans_le hll1
  have hσpos : 0 < sourceSigma D d := zero_lt_one.trans hσ
  have hL : 2 * A / (1 - Δ) ≤ Real.log (Real.log D) :=
    (le_max_right 1 _).trans hll
  have hAover : A / Real.log (Real.log D) ≤ (1 - Δ) / 2 := by
    rw [div_le_iff₀ hllpos]
    have := mul_le_mul_of_nonneg_right hL (show 0 ≤ (1 - Δ) / 2 by positivity)
    field_simp [ne_of_gt hβ] at this ⊢
    nlinarith
  unfold caseISourceOrderCoefficient
  have hdivide := div_le_div_of_nonneg_right hAover hσpos.le
  calc
    A / (Real.log (Real.log D) * sourceSigma D d) =
        (A / Real.log (Real.log D)) / sourceSigma D d := by ring
    _ ≤ ((1 - Δ) / 2) / sourceSigma D d := hdivide
    _ = (1 - Δ) / (2 * sourceSigma D d) := by ring
    _ ≤ 1 - q.ρ := hqgap

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIErrorTransportUniform

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 2000000 in

def CaseIErrorEnvelopeTransport
    (S : BoundingSieve) (H : Section13HatLayers)
    (N D : ℕ) (d σ s : ℝ) : Prop :=
  ∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D σ s,
    errorEnvelope H (N - 1) (D ⌈/⌉ p : ℕ) d (recursiveCoordinate D p) ≤
      errorEnvelope H (N - 1) (D ⌈/⌉ p : ℕ) d (inheritedCoordinate D p)

set_option maxHeartbeats 2000000 in

theorem exists_caseI_errorEnvelope_transport_quotient_cutoff_uniform_in_S
    (H : Section13HatLayers) {d Δ : ℝ}
    (hH : Section13HatSourceContract H) (hd1 : 1 < d)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) :
    ∃ Dmin : ℕ, 2 ≤ Dmin ∧
      ∀ (S : BoundingSieve) (D N : ℕ) (s : ℝ),
        CarrierQuotientThresholdGeometry S.prodPrimes.primeFactors D Dmin
          (sourceSigma (D : ℝ) d) s →
        (∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D
            (sourceSigma (D : ℝ) d) s,
          inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1)) →
        (∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D
            (sourceSigma (D : ℝ) d) s,
          recursiveCoordinate D p ≤
            sourceSigma ((D ⌈/⌉ p : ℕ) : ℝ) d) →
        CaseIErrorEnvelopeTransport S H N D d (sourceSigma (D : ℝ) d) s := by
  obtain ⟨D146, hD146, h146⟩ :=
    eventually_claim14_6_full_internal_at_sourceSigma
      hH hd1 hΔ0 hΔ1
  let C : ℝ := (1 + 3 * d) * (4 : ℝ) ^ d
  let A : ℝ := max D146 (Real.exp (3 * C))
  obtain ⟨Dmin, hDminA⟩ := exists_nat_gt A
  have hA1 : 1 < A := hD146.trans_le (le_max_left _ _)
  have hDmin2 : 2 ≤ Dmin := by
    have : (1 : ℝ) < (Dmin : ℝ) := hA1.trans hDminA
    exact_mod_cast this
  refine ⟨Dmin, hDmin2, ?_⟩
  intro S D N s hscale hinherited hrecursiveUpper p hpCarrier
  have hpSupport : p ∈ S.prodPrimes.primeFactors :=
    (Finset.mem_filter.mp hpCarrier).1
  have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hpSupport
  have hp2 : 2 ≤ p := hpPrime.two_le
  have hp0 : 0 < p := hpPrime.pos
  have hqThreshold : Dmin ≤ D ⌈/⌉ p :=
    ceilDiv_ge_threshold_of_scale hp0 (hscale p hpCarrier)
  have hq2 : 2 ≤ D ⌈/⌉ p := hDmin2.trans hqThreshold
  have h2pD : 2 * p ≤ D :=
    (Nat.mul_le_mul_right p hDmin2).trans (hscale p hpCarrier)
  have hD146A : D146 ≤ A := le_max_left _ _
  have hD146min : D146 ≤ (Dmin : ℝ) :=
    hD146A.trans (le_of_lt hDminA)
  have hD146q : D146 ≤ ((D ⌈/⌉ p : ℕ) : ℝ) := by
    exact hD146min.trans (by exact_mod_cast hqThreshold)
  have hi : Claim14_6_MonotoneLambdaPremise H
      ((D ⌈/⌉ p : ℕ) : ℝ) d
      (sourceSigma ((D ⌈/⌉ p : ℕ) : ℝ) d) :=
    (h146 ((D ⌈/⌉ p : ℕ) : ℝ) hD146q).1
  have hq1 : 1 < ((D ⌈/⌉ p : ℕ) : ℝ) := by exact_mod_cast (show 1 < D ⌈/⌉ p by omega)
  have hC0 : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (by nlinarith) (Real.rpow_nonneg (by norm_num) _)
  have hExpA : Real.exp (3 * C) ≤ A := le_max_right _ _
  have hExpq : Real.exp (3 * C) ≤ ((D ⌈/⌉ p : ℕ) : ℝ) :=
    hExpA.trans ((le_of_lt hDminA).trans (by exact_mod_cast hqThreshold))
  have hlogLarge : 3 * C ≤ Real.log ((D ⌈/⌉ p : ℕ) : ℝ) :=
    (Real.le_log_iff_exp_le (by positivity)).2 hExpq
  have hlarge : (1 + 3 * d) * (4 : ℝ) ^ d ≤
      (1 / 3 : ℝ) * Real.log ((D ⌈/⌉ p : ℕ) : ℝ) := by
    dsimp [C] at hlogLarge ⊢
    nlinarith
  exact errorEnvelope_coordinate_transport_full hH.toSection13HatContract
    (zero_le_one.trans hd1.le) hq1 hlarge hi
    (hinherited p hpCarrier) (coordinate_bounds hp2 h2pD).1
    (hrecursiveUpper p hpCarrier)

set_option maxHeartbeats 2000000 in

theorem caseI_carrier_quotient_scale
    (S : BoundingSieve) {D Dmin : ℕ} {σ s : ℝ}
    (hDmin : 2 ≤ Dmin) (hD : Dmin ^ 2 ≤ D) (hs : 2 ≤ s) :
    CarrierQuotientThresholdGeometry S.prodPrimes.primeFactors D Dmin σ s := by
  intro p hp
  have hp' := hp
  simp only [sigmaOneCarrier, Finset.mem_filter] at hp'
  have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp'.1
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast (show 1 ≤ D by nlinarith)
  have hrootOrder : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) ^ (1 / (2 : ℝ)) :=
    rpow_one_div_mono_of_le hD1 (by norm_num) hs
  have hpRoot : (p : ℝ) < (D : ℝ) ^ (1 / (2 : ℝ)) :=
    hp'.2.2.trans_le hrootOrder
  have hsquareR : (p : ℝ) ^ (2 : ℕ) < (D : ℝ) := by
    have hiff := Real.lt_rpow_inv_iff_of_pos
      (x := (p : ℝ)) (y := (D : ℝ)) (z := (2 : ℝ))
      (by positivity) (by positivity) (by norm_num)
    norm_num [one_div] at hiff hpRoot ⊢
    exact hiff.mp hpRoot
  have hsquare : p ^ 2 < D := by exact_mod_cast hsquareR
  by_cases hminp : Dmin ≤ p
  · calc
      Dmin * p ≤ p * p := Nat.mul_le_mul_right p hminp
      _ = p ^ 2 := by ring
      _ ≤ D := Nat.le_of_lt hsquare
  · have hpmin : p < Dmin := Nat.lt_of_not_ge hminp
    calc
      Dmin * p ≤ Dmin * Dmin := Nat.mul_le_mul_left Dmin (Nat.le_of_lt hpmin)
      _ = Dmin ^ 2 := by ring
      _ ≤ D := hD

set_option maxHeartbeats 2000000 in

theorem eventually_caseI_errorEnvelope_transport_uniform_in_S
    (H : Section13HatLayers) {d Δ : ℝ}
    (hH : Section13HatSourceContract H) (hd1 : 1 < d)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) :
    ∀ᶠ D : ℕ in atTop, ∀ (S : BoundingSieve) (N : ℕ) (s : ℝ), 2 ≤ s →
      (∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D
          (sourceSigma (D : ℝ) d) s,
        inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1)) →
      (∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D
          (sourceSigma (D : ℝ) d) s,
        recursiveCoordinate D p ≤
          sourceSigma ((D ⌈/⌉ p : ℕ) : ℝ) d) →
      CaseIErrorEnvelopeTransport S H N D d (sourceSigma (D : ℝ) d) s := by
  obtain ⟨Dmin, hDmin, htransport⟩ :=
    exists_caseI_errorEnvelope_transport_quotient_cutoff_uniform_in_S
      H hH hd1 hΔ0 hΔ1
  filter_upwards [eventually_ge_atTop (Dmin ^ 2)] with D hD
  intro S N s hs hinherited hrecursiveUpper
  exact htransport S D N s
    (caseI_carrier_quotient_scale S hDmin hD hs)
    hinherited hrecursiveUpper

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144Remainder1423

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne

noncomputable def caseI1423RemainderUnit (B D σ : ℝ) : ℝ :=
  B / (Real.log (Real.log D) * σ)

noncomputable def caseI1423Sigma11Endpoint
    (S : BoundingSieve) (N D z : ℕ) (K s σ : ℝ) : ℝ :=
  suzukiVProduct S (z : ℝ) *
    (6 * K ^ 2 * finiteSourceLayer 1 2 (N - 1) (s - 1) /
      Real.log ((D : ℝ) ^ (1 / σ)))

noncomputable def caseI1423Sigma12Endpoint
    (S : BoundingSieve) (H : Section13HatLayers)
    (N D z : ℕ) (C K d Δ s σ : ℝ) : ℝ :=
  C * Real.exp (Real.sqrt K) * suzukiVProduct S (z : ℝ) *
    (Real.log (D : ℝ)) ^ (-Δ) *
      (6 * K ^ 2 * qD H (ErrorSign.ofDepth N).opposite
        (D : ℝ) d Δ s / Real.log ((D : ℝ) ^ (1 / σ)))

end MathlibNt.SieveTheory

end
