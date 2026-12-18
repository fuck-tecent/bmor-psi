import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothFamilyEnvelopes
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteLogBlockMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ProgressionConstantRestriction
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseConductorCutoff
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterHorizontalGrowth
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RieszFiniteSum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseProductCharacter
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterContourLogGrowth
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TailBroadPriorBalance
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityWeightedCauchy

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SmoothNonprincipalDecay.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem smooth_nonprincipal_decay (Z : ∀ χ, ComplexZeroEnumeration χ)
    (hD : PublishedComplexZeroDensity Z) (hR : PublishedComplexZeroRegion Z)
    (P : PublishedSmoothExplicitFormula Z) (a D : ℝ) (ha : 0 < a) :
    ∀ᶠ L : ℝ in atTop, ∀ Q : ℕ, 101 ≤ Q →
      L ^ 2 ≤ Real.log Q → Real.log Q ≤ a * L * Real.exp ((9 / 10 : ℝ) * L) →
      ∃ exception : Option PrimitiveComplexCharacter,
      ∀ F : Finset PrimitiveComplexCharacter,
        (∀ χ ∈ F, χ.modulus ≤ Q) → (∀ χ ∈ F, some χ ≠ exception) →
        (∑ χ ∈ F, ‖smoothMangoldtMean χ.modulus χ.character (Real.exp (Real.exp L))‖) ≤
          Real.exp (Real.exp L) * Real.exp (-D * L) := by
  have hm := P.mellinConstant_pos.le
  have hz := P.zeroCountConstant_pos.le
  have he := P.errorConstant_pos.le
  filter_upwards [retained_low_zero_decay Z hD hR a (D + 1) ha,
    eventual_conductor_exponential_decay a 8 (16 * P.mellinConstant * P.zeroCountConstant)
      (D + 1) ha (by norm_num),
    eventual_conductor_negative_decay (128 * P.mellinConstant * P.zeroCountConstant ^ 2) (D + 1),
    eventual_conductor_exponential_decay a 3 (P.mellinConstant + 2 * P.errorConstant)
      (D + 1) ha (by norm_num),
    Real.tendsto_exp_atTop.eventually_ge_atTop (P.mellinConstant + 3),
    eventually_ge_atTop (1 : ℝ)] with L hlow hmid hhigh hrem hcoef hL
  intro Q hQ hQL hQU
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hq : 0 ≤ Real.log Q := Real.log_nonneg hQ1
  have hX1 : 1 ≤ Real.exp (Real.exp L) := Real.one_le_exp (Real.exp_nonneg _)
  have hX2 : 2 ≤ Real.exp (Real.exp L) := by
    have hh := Real.add_one_le_exp (Real.exp L)
    have hh' : 1 ≤ Real.exp L := Real.one_le_exp (by linarith)
    linarith
  obtain ⟨exception, hlow⟩ := hlow Q hQ hQU
  refine ⟨exception, ?_⟩
  intro F hF hFE
  have hmain := smooth_nonprincipal_family_bound P Q (by omega) F hF
    ((Q : ℝ) ^ 5) (Real.exp (Real.exp L)) (by positivity) hX2
  have hl := hlow F hF hFE
  have hl' := mul_le_mul_of_nonneg_left hl
    (mul_nonneg (Real.exp_nonneg (Real.exp L)) hm)
  have hmid0 := smooth_middle_zero_envelope P.mellinConstant P.zeroCountConstant
    (Q : ℝ) (Real.exp (Real.exp L)) hm hz hQ1 (Real.exp_pos _)
  have hhigh0 := smooth_high_zero_envelope P.mellinConstant P.zeroCountConstant
    (Q : ℝ) (Real.exp (Real.exp L)) hm hz hQ1 (Real.exp_nonneg _)
  have hrem0 := smooth_family_remainder_envelope P.mellinConstant P.errorConstant
    (Q : ℝ) (Real.exp (Real.exp L)) F.card hm he hQ1 hX1
    (by exact_mod_cast primitive_character_family_card F Q hF)
  simp only [Real.log_exp] at hmain hmid0 hrem0
  have hmid1 := mul_le_mul_of_nonneg_left (hmid (Real.log Q) hq hQU)
    (Real.exp_nonneg (Real.exp L))
  have hhigh1 := mul_le_mul_of_nonneg_left (hhigh (Real.log Q) hQL)
    (Real.exp_nonneg (Real.exp L))
  have hrem1 := mul_le_mul_of_nonneg_left (hrem (Real.log Q) hq hQU)
    (Real.exp_nonneg (Real.exp L))
  have hsum : (∑ χ ∈ F, ‖smoothMangoldtMean χ.modulus χ.character
      (Real.exp (Real.exp L))‖) ≤ Real.exp (Real.exp L) *
        ((P.mellinConstant + 3) * Real.exp (-(D + 1) * L)) := by
    nlinarith [hmain, hl', hmid0, hmid1, hhigh0, hhigh1, hrem0, hrem1]
  apply hsum.trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  calc
    _ ≤ Real.exp L * Real.exp (-(D + 1) * L) :=
      mul_le_mul_of_nonneg_right hcoef (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SmoothPrincipalMean.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter MeasureTheory
open scoped Classical BigOperators

noncomputable def smoothPrincipalMain (X : ℝ) : ℂ :=
  ((X * ∫ t : ℝ, primeMeanTest t : ℝ) : ℂ)

noncomputable def smoothPrincipalError (X : ℝ) : ℝ :=
  ‖smoothMangoldtMean 1 1 X - smoothPrincipalMain X‖

def PublishedSmoothPrincipalPNT : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ X : ℝ, 2 ≤ X →
    smoothPrincipalError X ≤ C * X * Real.exp (-c * Real.sqrt (Real.log X))

theorem smooth_principal_decay (hPNT : PublishedSmoothPrincipalPNT) (D : ℝ) :
    ∀ᶠ L : ℝ in atTop, smoothPrincipalError (Real.exp (Real.exp L)) ≤
      Real.exp (Real.exp L) * Real.exp (-D * L) := by
  obtain ⟨C, c, _, hc, hPNT⟩ := hPNT
  have hsmall := ((isLittleO_pow_exp_pos_mul_atTop 1
    (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul_left |D + 1|).bound hc
  filter_upwards [hsmall, Real.tendsto_exp_atTop.eventually_ge_atTop C,
    eventually_ge_atTop (1 : ℝ)] with L hs hC hL
  have hL0 : 0 ≤ L := by linarith
  have hX : 2 ≤ Real.exp (Real.exp L) := by
    have hh := Real.add_one_le_exp (Real.exp L)
    have hh' := Real.one_le_exp hL0
    linarith
  have hs' : |D + 1| * L ≤ c * Real.exp (L / 2) := by
    simpa only [pow_one, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hL0),
      abs_of_pos (Real.exp_pos _), show (1 / 2 : ℝ) * L = L / 2 by ring] using hs
  have hr : C * Real.exp (-c * Real.sqrt (Real.log (Real.exp (Real.exp L)))) ≤
      Real.exp (-D * L) := by
    rw [Real.log_exp, ← Real.exp_half]
    calc
      _ ≤ Real.exp L * Real.exp (-c * Real.exp (L / 2)) :=
        mul_le_mul_of_nonneg_right hC (Real.exp_nonneg _)
      _ = Real.exp (L - c * Real.exp (L / 2)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by
        have hh := mul_le_mul_of_nonneg_right (le_abs_self (D + 1)) hL0
        linarith)
  calc
    _ ≤ C * Real.exp (Real.exp L) *
        Real.exp (-c * Real.sqrt (Real.log (Real.exp (Real.exp L)))) := hPNT _ hX
    _ = Real.exp (Real.exp L) *
        (C * Real.exp (-c * Real.sqrt (Real.log (Real.exp (Real.exp L))))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (Real.exp_nonneg _)

theorem smooth_primitive_family_decay (Z : ∀ χ, ComplexZeroEnumeration χ)
    (hD : PublishedComplexZeroDensity Z) (hR : PublishedComplexZeroRegion Z)
    (P : PublishedSmoothExplicitFormula Z) (hPNT : PublishedSmoothPrincipalPNT)
    (a D : ℝ) (ha : 0 < a) :
    ∀ᶠ L : ℝ in atTop, ∀ Q : ℕ, 101 ≤ Q →
      L ^ 2 ≤ Real.log Q → Real.log Q ≤ a * L * Real.exp ((9 / 10 : ℝ) * L) →
      ∃ exception : Option PrimitiveComplexCharacter,
      ∀ F : Finset PrimitiveComplexCharacter,
        (∀ χ ∈ F, χ.modulus ≤ Q) → (∀ χ ∈ F, some χ ≠ exception) →
        smoothPrincipalError (Real.exp (Real.exp L)) +
          (∑ χ ∈ F, ‖smoothMangoldtMean χ.modulus χ.character (Real.exp (Real.exp L))‖) ≤
          Real.exp (Real.exp L) * Real.exp (-D * L) := by
  filter_upwards [smooth_nonprincipal_decay Z hD hR P a (D + 1) ha,
    smooth_principal_decay hPNT (D + 1), eventually_ge_atTop (1 : ℝ)] with L hn hp hL
  intro Q hQ hl hu
  obtain ⟨exception, hn⟩ := hn Q hQ hl hu
  refine ⟨exception, ?_⟩
  intro F hF he
  have htwo : 2 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  calc
    _ ≤ Real.exp (Real.exp L) * (2 * Real.exp (-(D + 1) * L)) := by
      linarith [hn F hF he]
    _ ≤ Real.exp (Real.exp L) * (Real.exp L * Real.exp (-(D + 1) * L)) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/WeightedSmoothCharacterMean.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem weighted_smooth_character_error (F : Finset PrimitiveComplexCharacter)
    (c : PrimitiveComplexCharacter → ℂ) (c₀ : ℂ) (B X : ℝ)
    (hc₀ : ‖c₀‖ ≤ B) (hc : ∀ χ ∈ F, ‖c χ‖ ≤ B) :
    ‖c₀ * smoothMangoldtMean 1 1 X +
        ∑ χ ∈ F, c χ * smoothMangoldtMean χ.modulus χ.character X -
        c₀ * smoothPrincipalMain X‖ ≤
      B * (smoothPrincipalError X +
        ∑ χ ∈ F, ‖smoothMangoldtMean χ.modulus χ.character X‖) := by
  have he : c₀ * smoothMangoldtMean 1 1 X +
      ∑ χ ∈ F, c χ * smoothMangoldtMean χ.modulus χ.character X -
      c₀ * smoothPrincipalMain X =
      c₀ * (smoothMangoldtMean 1 1 X - smoothPrincipalMain X) +
      ∑ χ ∈ F, c χ * smoothMangoldtMean χ.modulus χ.character X := by ring
  rw [he]
  calc
    _ ≤ ‖c₀ * (smoothMangoldtMean 1 1 X - smoothPrincipalMain X)‖ +
        ∑ χ ∈ F, ‖c χ * smoothMangoldtMean χ.modulus χ.character X‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
    _ ≤ B * smoothPrincipalError X +
        ∑ χ ∈ F, B * ‖smoothMangoldtMean χ.modulus χ.character X‖ := by
      simp only [norm_mul, smoothPrincipalError]
      gcongr
      exact hc _ (by assumption)
    _ = _ := by rw [← Finset.mul_sum, mul_add]

theorem weighted_sparse_character_decay (Z : ∀ χ, ComplexZeroEnumeration χ)
    (hD : PublishedComplexZeroDensity Z) (hR : PublishedComplexZeroRegion Z)
    (P : PublishedSmoothExplicitFormula Z) (hPNT : PublishedSmoothPrincipalPNT)
    (C A D : ℝ) (hC : 0 < C) :
    ∀ᶠ L : ℝ in atTop, ∃ exception : Option PrimitiveComplexCharacter,
      ∀ (F : Finset PrimitiveComplexCharacter) (c : PrimitiveComplexCharacter → ℂ) (c₀ : ℂ),
        (∀ χ ∈ F, χ.modulus ≤ sparseConductorCutoff C L) →
        (∀ χ ∈ F, some χ ≠ exception) → ‖c₀‖ ≤ Real.exp (A * L) →
        (∀ χ ∈ F, ‖c χ‖ ≤ Real.exp (A * L)) →
        ‖c₀ * smoothMangoldtMean 1 1 (Real.exp (Real.exp L)) +
          ∑ χ ∈ F, c χ * smoothMangoldtMean χ.modulus χ.character (Real.exp (Real.exp L)) -
          c₀ * smoothPrincipalMain (Real.exp (Real.exp L))‖ ≤
          Real.exp (Real.exp L) * Real.exp (-D * L) := by
  filter_upwards [smooth_primitive_family_decay Z hD hR P hPNT (2 * C + 3) (D + A)
    (by linarith), eventual_sparseConductorCutoff C hC] with L hmean hcut
  obtain ⟨exception, hmean⟩ := hmean (sparseConductorCutoff C L) hcut.1 hcut.2.1 hcut.2.2
  refine ⟨exception, ?_⟩
  intro F c c₀ hF hFE hc₀ hc
  have hh := weighted_smooth_character_error F c c₀ (Real.exp (A * L))
    (Real.exp (Real.exp L)) hc₀ hc
  calc
    _ ≤ _ := hh
    _ ≤ Real.exp (A * L) * (Real.exp (Real.exp L) * Real.exp (-(D + A) * L)) :=
      mul_le_mul_of_nonneg_left (hmean F hF hFE) (Real.exp_nonneg _)
    _ = _ := by
      rw [mul_left_comm (Real.exp (A * L)), ← Real.exp_add]
      congr 2
      ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CanonicalRieszKernelBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

noncomputable def pageRieszKernelNorm (q : ℕ) : ℝ :=
  ‖rieszMellinKernel (pageBeta (actualLocalZero q) : ℂ)‖

theorem page_beta_half_for_large_modulus : ∃ N : ℕ, ∀ q : ℕ, N ≤ q →
    1 / 2 ≤ pageBeta (actualLocalZero q) := by
  let N := ⌈Real.exp (2 * actualPageConstant)⌉₊ + 1
  refine ⟨N, ?_⟩
  intro q hq
  have hqpos : 1 ≤ q := by dsimp [N] at hq; omega
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hqpos
  have he : Real.exp (2 * actualPageConstant) ≤ (q : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp (2 * actualPageConstant)⌉₊ ≤ q by dsimp [N] at hq; omega))
  have hL : 2 * actualPageConstant ≤ Real.log (4 * (q : ℝ)) :=
    (Real.le_log_iff_exp_le (by linarith : 0 < 4 * (q : ℝ))).mpr (he.trans (by linarith))
  have hLp : 0 < Real.log (4 * (q : ℝ)) := Real.log_pos (by linarith)
  have hfrac : actualPageConstant / Real.log (4 * (q : ℝ)) ≤ 1 / 2 :=
    (div_le_iff₀ hLp).mpr (by linarith)
  cases heq : actualLocalZero q with
  | none => norm_num [pageBeta]
  | some e =>
    have hb := (actualLocalZero_spec q e heq).2
    change 1 / 2 ≤ e.beta
    linarith

theorem canonical_riesz_kernel_bound : ∃ C : ℝ, 0 < C ∧
    ∀ q : ℕ, pageRieszKernelNorm q ≤ C := by
  classical
  obtain ⟨N, hN⟩ := page_beta_half_for_large_modulus
  let S := ∑ q ∈ Finset.range N, pageRieszKernelNorm q
  have hS : 0 ≤ S := Finset.sum_nonneg (fun q _ => norm_nonneg _)
  refine ⟨10 + S, by positivity, ?_⟩
  intro q
  by_cases hq : N ≤ q
  · have hh := rieszMellinKernel_half_strip (pageBeta (actualLocalZero q) : ℂ)
      (by simpa using hN q hq)
    have hk : pageRieszKernelNorm q ≤ 9 := by
      simpa [pageRieszKernelNorm, rieszLineMajorant] using hh
    linarith
  · have hs : pageRieszKernelNorm q ≤ S := Finset.single_le_sum (f := pageRieszKernelNorm) (a := q)
      (fun k _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_of_not_ge hq))
    linarith

theorem canonicalCharacterRieszTerm_norm_bound (χ : PrimitiveComplexCharacter)
    (q : ℕ) (X C : ℝ) (hX : 0 < X) (hC : 0 ≤ C)
    (hbound : pageRieszKernelNorm q ≤ C) :
    ‖canonicalCharacterRieszTerm χ q X‖ ≤ C * X ^ pageBeta (actualLocalZero q) := by
  classical
  cases he : actualLocalZero q with
  | none => simp only [canonicalCharacterRieszTerm, he, norm_zero, pageBeta]; positivity
  | some e =>
    by_cases hc : e.asRealCharacter.asComplex = χ
    · simp only [canonicalCharacterRieszTerm, he, hc, ↓reduceIte, norm_neg,
        rieszContourWeight, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX,
        Complex.ofReal_re, pageBeta]
      have hh : ‖rieszMellinKernel (e.beta : ℂ)‖ ≤ C := by
        simpa only [pageRieszKernelNorm, he, pageBeta] using hbound
      nlinarith [Real.rpow_pos_of_pos hX e.beta]
    · simp only [canonicalCharacterRieszTerm, he, hc, ↓reduceIte, norm_zero, pageBeta]
      positivity

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CharacterCanonicalRieszComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem character_riesz_term_comparison (χ : PrimitiveComplexCharacter) (q : ℕ)
    (T c X C : ℝ) (e : Option ℕ)
    (hq : 1 ≤ q) (hdvd : χ.modulus ∣ q) (hqT : (q : ℝ) ≤ T) (hT : 2 ≤ T)
    (hc : 0 < c) (hcp : c ≤ actualPageConstant / 10) (hX : 1 ≤ X) (hC : 0 ≤ C)
    (hkernel : pageRieszKernelNorm q ≤ C)
    (he : ∀ i, e = some i →
      1 - 2 * c / (Real.log χ.modulus + Real.log (T + 4) + 1) <
        ((actualCharacterZeros χ).zeros i).re ∧
      χ.character ^ 2 = 1 ∧ ((actualCharacterZeros χ).zeros i).im = 0)
    (hec : ∀ i, 1 - c / (Real.log χ.modulus + Real.log (T + 4) + 1) ≤
      ((actualCharacterZeros χ).zeros i).re →
      |((actualCharacterZeros χ).zeros i).im| ≤ T → e = some i) :
    ‖characterRieszZeroTerm χ X e - canonicalCharacterRieszTerm χ q X‖ ≤
      C * X ^ (1 - c / (Real.log χ.modulus + Real.log (T + 4) + 1)) := by
  classical
  have hXp : 0 < X := by linarith
  cases e with
  | some i =>
    obtain ⟨hbeta, hsq, him⟩ := he i rfl
    rw [selected_riesz_term_eq_canonical χ q i T c X hq hdvd hqT hT hc hcp hsq him hbeta,
      sub_self, norm_zero]
    positivity
  | none =>
    simp only [characterRieszZeroTerm, zero_sub, norm_neg]
    cases hpage : actualLocalZero q with
    | none => simp only [canonicalCharacterRieszTerm, hpage, norm_zero]; positivity
    | some r =>
      by_cases hχ : r.asRealCharacter.asComplex = χ
      · have hzero : χ.L (r.beta : ℂ) = 0 := by
          rw [← hχ]
          exact r.zero
        obtain ⟨i, hi⟩ := character_zero_enumerated_of_re_pos χ (r.beta : ℂ)
          (by simpa using r.beta_pos) hzero
        have hβ : r.beta < 1 - c / (Real.log χ.modulus + Real.log (T + 4) + 1) := by
          by_contra hn
          have hh := hec i (by simpa only [hi, Complex.ofReal_re] using not_lt.mp hn)
            (by simp only [hi, Complex.ofReal_im, abs_zero]; linarith)
          cases hh
        have hh := canonicalCharacterRieszTerm_norm_bound χ q X C hXp hC hkernel
        have hp : pageBeta (actualLocalZero q) = r.beta := by simp only [hpage, pageBeta]
        rw [hp] at hh
        exact hh.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hX hβ.le) hC)
      · simp only [canonicalCharacterRieszTerm, hpage, hχ, ↓reduceIte, norm_zero]
        positivity

theorem character_riesz_canonical_bound : ∃ c A B E : ℝ,
    0 < c ∧ c ≤ 1 / 4 ∧ 0 < A ∧ 0 < B ∧ 0 < E ∧
    ∀ (q : ℕ) (χ : PrimitiveComplexCharacter) (T X b : ℝ),
      1 ≤ q → χ.modulus ∣ q → (q : ℝ) ≤ T → 2 ≤ T → 1 ≤ X → 1 < b → b ≤ 2 →
      let H := Real.log χ.modulus + Real.log (T + 4) + 1
      ‖characterRieszMean χ X - canonicalCharacterRieszTerm χ q X‖ ≤
        A * H ^ 2 * X ^ (1 - c / H) + B * H ^ 2 * X ^ b / T ^ 2 +
          2 * (1 / (b - 1) + E) * X ^ b / T := by
  obtain ⟨c, A, B, E, hc, hc4, hcp, hA, hB, hE, hbound⟩ := character_riesz_local_bound
  obtain ⟨C, hC, hkernel⟩ := canonical_riesz_kernel_bound
  refine ⟨c, A + C, B, E, hc, hc4, by positivity, hB, hE, ?_⟩
  intro q χ T X b hq hdvd hqT hT hX hb hb2
  dsimp only
  let H := Real.log χ.modulus + Real.log (T + 4) + 1
  have hqlog : 0 ≤ Real.log χ.modulus := Real.log_nonneg (by exact_mod_cast χ.positive)
  have hTlog : 0 ≤ Real.log (T + 4) := Real.log_nonneg (by linarith)
  have hH : 1 ≤ H := by dsimp [H]; linarith
  obtain ⟨e, he, hec, hr⟩ := hbound χ T hT
  have hlocal := hr X b hX hb hb2
  have hd := character_riesz_term_comparison χ q T c X C e hq hdvd hqT hT hc hcp hX hC.le
    (hkernel q) he hec
  have ht := norm_sub_le_norm_sub_add_norm_sub (characterRieszMean χ X)
    (characterRieszZeroTerm χ X e) (canonicalCharacterRieszTerm χ q X)
  have hsq : 1 ≤ H ^ 2 := by nlinarith
  have hx : 0 ≤ X ^ (1 - c / H) := Real.rpow_nonneg (by linarith) _
  have hcost : C * X ^ (1 - c / H) ≤ C * H ^ 2 * X ^ (1 - c / H) := by
    have hh := mul_le_mul_of_nonneg_left hsq (mul_nonneg hC.le hx)
    convert hh using 1 <;> ring
  change ‖characterRieszMean χ X - canonicalCharacterRieszTerm χ q X‖ ≤
    (A + C) * H ^ 2 * X ^ (1 - c / H) + B * H ^ 2 * X ^ b / T ^ 2 +
      2 * (1 / (b - 1) + E) * X ^ b / T
  change ‖characterRieszMean χ X - characterRieszZeroTerm χ X e‖ ≤
    A * H ^ 2 * X ^ (1 - c / H) + B * H ^ 2 * X ^ b / T ^ 2 +
      2 * (1 / (b - 1) + E) * X ^ b / T at hlocal
  change ‖characterRieszZeroTerm χ X e - canonicalCharacterRieszTerm χ q X‖ ≤
    C * X ^ (1 - c / H) at hd
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CharacterCanonicalRieszDecay.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter

theorem character_riesz_canonical_decay : ∃ d : ℝ, 0 < d ∧
    ∀ᶠ y : ℝ in atTop, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.exp y →
      ∀ χ : PrimitiveComplexCharacter, χ.modulus ∣ q →
        ‖characterRieszMean χ (Real.exp (y ^ 2)) -
            canonicalCharacterRieszTerm χ q (Real.exp (y ^ 2))‖ ≤
          3 * Real.exp (y ^ 2 - d * y) := by
  obtain ⟨c, A, B, E, hc, hc4, hA, hB, hE, hbound⟩ := character_riesz_canonical_bound
  refine ⟨c / 6, by positivity, ?_⟩
  filter_upwards [riesz_exponential_error c A B E hc hc4 hA.le hB.le hE.le,
    eventually_ge_atTop (5 : ℝ)] with y hy hy5
  intro q hq hqy χ hdvd
  have hy0 : 0 < y := by linarith
  have hT : 2 ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have hb1 : 1 < 1 + 1 / y ^ 2 := by
    have hh : 0 < 1 / y ^ 2 := by positivity
    linarith
  have hb2 : 1 + 1 / y ^ 2 ≤ 2 := by
    have hys : 1 ≤ y ^ 2 := by nlinarith
    have hh : 1 / y ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hys
    linarith
  have hr := hbound q χ (Real.exp y) (Real.exp (y ^ 2)) (1 + 1 / y ^ 2)
    hq hdvd hqy hT (Real.one_le_exp (sq_nonneg y)) hb1 hb2
  have hχq : (χ.modulus : ℝ) ≤ q := by
    exact_mod_cast Nat.le_of_dvd (by omega : 0 < q) hdvd
  have hχ : (χ.modulus : ℝ) ≤ Real.exp y := hχq.trans hqy
  obtain ⟨hH, hHy⟩ := character_riesz_height_log_bound χ y hy5 hχ
  exact hr.trans (hy _ hH hHy)

theorem character_riesz_canonical_sqrt_decay : ∃ d : ℝ, 0 < d ∧
    ∀ᶠ X : ℝ in atTop, ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.exp (Real.sqrt (Real.log X)) →
      ∀ χ : PrimitiveComplexCharacter, χ.modulus ∣ q →
        ‖characterRieszMean χ X - canonicalCharacterRieszTerm χ q X‖ ≤
          3 * X * Real.exp (-d * Real.sqrt (Real.log X)) := by
  obtain ⟨d, hd, h⟩ := character_riesz_canonical_decay
  refine ⟨d, hd, ?_⟩
  have ht := Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  filter_upwards [ht.eventually h, eventually_ge_atTop (1 : ℝ)] with X hX hX1
  have hx : 0 < X := by linarith
  have heq : Real.exp ((Real.sqrt (Real.log X)) ^ 2) = X := by
    rw [Real.sq_sqrt (Real.log_nonneg hX1), Real.exp_log hx]
  intro q hq hqX χ hχ
  have hh := hX q hq hqX χ hχ
  dsimp only [Function.comp_apply] at hh
  rw [heq, Real.exp_sub, Real.sq_sqrt (Real.log_nonneg hX1), Real.exp_log hx] at hh
  simpa only [div_eq_mul_inv, ← Real.exp_neg, mul_assoc, neg_mul] using hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ArithmeticRieszMean.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex
open scoped BigOperators

noncomputable def rieszTwistMean (g : ℕ → ℂ) (X : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * g n * rieszPrimeTest (n / X)

noncomputable def rieszResidueMean (q : ℕ) (a : ZMod q) (X : ℝ) : ℂ :=
  rieszTwistMean (fun n => if (n : ZMod q) = a then 1 else 0) X

theorem rieszPrimeTest_norm_le_one (u : ℝ) (hu : 0 ≤ u) : ‖rieszPrimeTest u‖ ≤ 1 := by
  rw [rieszPrimeTest, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith) zero_le_one

theorem rieszTwistMean_eq_character (χ : PrimitiveComplexCharacter) (X : ℝ) (hX : 0 < X) :
    rieszTwistMean (fun n => χ.character (n : ZMod χ.modulus)) X = characterRieszMean χ X := by
  have hs (n : ℕ) (hn : n ∉ Finset.Ioc 0 ⌊X⌋₊) :
      characterMangoldtCoefficient χ n * rieszPrimeTest (n / X) = 0 := by
    by_cases hn0 : n = 0
    · subst n; simp [characterMangoldtCoefficient]
    · have hnlarge : ⌊X⌋₊ < n := by simp only [Finset.mem_Ioc] at hn; omega
      have hlarge : X < n := Nat.lt_of_floor_lt hnlarge
      have hdiv : 1 < (n : ℝ) / X := (one_lt_div hX).mpr hlarge
      simp only [rieszPrimeTest, max_eq_right (by linarith : 1 - (n : ℝ) / X ≤ 0),
        Complex.ofReal_zero, mul_zero]
  rw [characterRieszMean, tsum_eq_sum hs]
  unfold rieszTwistMean
  apply Finset.sum_congr rfl
  intro n _
  unfold characterMangoldtCoefficient
  ring

theorem rieszTwistMean_eq_principal (X : ℝ) (hX : 0 < X) :
    rieszTwistMean (fun _ => 1) X = principalRieszMean X := by
  have hs (n : ℕ) (hn : n ∉ Finset.Ioc 0 ⌊X⌋₊) :
      principalMangoldtCoefficient n * rieszPrimeTest (n / X) = 0 := by
    by_cases hn0 : n = 0
    · subst n; simp [principalMangoldtCoefficient]
    · have hnlarge : ⌊X⌋₊ < n := by simp only [Finset.mem_Ioc] at hn; omega
      have hlarge : X < n := Nat.lt_of_floor_lt hnlarge
      have hdiv : 1 < (n : ℝ) / X := (one_lt_div hX).mpr hlarge
      simp only [rieszPrimeTest, max_eq_right (by linarith : 1 - (n : ℝ) / X ≤ 0),
        Complex.ofReal_zero, mul_zero]
  rw [principalRieszMean, tsum_eq_sum hs]
  simp only [rieszTwistMean, principalMangoldtCoefficient, mul_one]

theorem rieszResidueMean_orthogonality (q : ℕ) [NeZero q] (a : ZMod q)
    (ha : IsUnit a) (X : ℝ) :
    (q.totient : ℂ) * rieszResidueMean q a X =
      ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * rieszTwistMean (fun n => χ (n : ZMod q)) X := by
  classical
  simp only [rieszResidueMean, rieszTwistMean, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  have ho := DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha (n : ZMod q)
  calc
    _ = (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ (n : ZMod q)) *
        (ArithmeticFunction.vonMangoldt n : ℂ) * rieszPrimeTest (n / X) := by
      rw [ho]
      by_cases hn : (n : ZMod q) = a
      · rw [ite_eq_left hn, ite_eq_left hn.symm]
        ring
      · rw [ite_eq_right hn, ite_eq_right (Ne.symm hn)]
        ring
    _ = _ := by
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro χ _
      ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RieszPrimeRemoval.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex
open scoped BigOperators

noncomputable def rieszPrimeMean (g : ℕ → ℂ) (X : ℝ) : ℂ :=
  ∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter Nat.Prime,
    (Real.log n : ℂ) * g n * rieszPrimeTest (n / X)

theorem rieszTwistMean_sub (g h : ℕ → ℂ) (X : ℝ) :
    rieszTwistMean g X - rieszTwistMean h X = rieszTwistMean (fun n => g n - h n) X := by
  simp only [rieszTwistMean, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  ring

theorem rieszTwistMean_sub_prime (g : ℕ → ℂ) (X : ℝ) :
    rieszTwistMean g X - rieszPrimeMean g X =
      ∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => ¬ n.Prime),
        (ArithmeticFunction.vonMangoldt n : ℂ) * g n * rieszPrimeTest (n / X) := by
  have hh := Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊X⌋₊) Nat.Prime
    (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * g n * rieszPrimeTest (n / X))
  have hp : (∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter Nat.Prime,
      (ArithmeticFunction.vonMangoldt n : ℂ) * g n * rieszPrimeTest (n / X)) = rieszPrimeMean g X := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hn).2]
  rw [hp] at hh
  change rieszPrimeMean g X + _ = rieszTwistMean g X at hh
  linear_combination -hh

theorem rieszTwistMean_prime_error (g : ℕ → ℂ) (X B : ℝ)
    (hX : 1 ≤ X) (hB : 0 ≤ B) (hg : ∀ n, ‖g n‖ ≤ B) :
    ‖rieszTwistMean g X - rieszPrimeMean g X‖ ≤ B * (2 * Real.sqrt X * Real.log X) := by
  rw [rieszTwistMean_sub_prime]
  calc
    _ ≤ ∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => ¬ n.Prime),
        ‖(ArithmeticFunction.vonMangoldt n : ℂ) * g n * rieszPrimeTest (n / X)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => ¬ n.Prime),
        B * ArithmeticFunction.vonMangoldt n := by
      apply Finset.sum_le_sum
      intro n _
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hw := rieszPrimeTest_norm_le_one (n / X) (by positivity)
      calc
        _ ≤ (ArithmeticFunction.vonMangoldt n * B) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hg n) ArithmeticFunction.vonMangoldt_nonneg)
            hw (norm_nonneg _) (by positivity)
        _ = _ := by ring
    _ = B * (Chebyshev.psi X - Chebyshev.theta X) := by
      rw [← Finset.mul_sum, nonprime_mangoldt_sum]
    _ ≤ B * (2 * Real.sqrt X * Real.log X) := mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hX)) hB

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RieszCoprimeComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex
open scoped BigOperators

theorem rieszPrimeMean_norm_le_of_coprime_zero (g : ℕ → ℂ) (q : ℕ) (X B : ℝ)
    (hq : 0 < q) (hX : 1 ≤ X) (hB : 0 ≤ B)
    (hg : ∀ n, ‖g n‖ ≤ B) (hz : ∀ n, n.Coprime q → g n = 0) :
    ‖rieszPrimeMean g X‖ ≤ B * q * Real.log X := by
  classical
  let S := (Finset.Ioc 0 ⌊X⌋₊).filter Nat.Prime
  let D := S.filter (fun n => ¬n.Coprime q)
  have hsub : D ⊆ Finset.Ioc 0 q := by
    intro n hn
    obtain ⟨hnS, hnq⟩ := Finset.mem_filter.mp hn
    obtain ⟨_, hnp⟩ := Finset.mem_filter.mp hnS
    have hd : n ∣ q := by
      by_contra hd
      exact hnq (hnp.coprime_iff_not_dvd.mpr hd)
    exact Finset.mem_Ioc.mpr ⟨hnp.pos, Nat.le_of_dvd hq hd⟩
  have hcard : D.card ≤ q := by
    simpa using Finset.card_le_card hsub
  have heq : rieszPrimeMean g X = ∑ n ∈ D,
      (Real.log n : ℂ) * g n * rieszPrimeTest (n / X) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hnd
    have hnq : n.Coprime q := by
      by_contra hh
      exact hnd (Finset.mem_filter.mpr ⟨hn, hh⟩)
    rw [hz n hnq, mul_zero, zero_mul]
  have hlog : 0 ≤ Real.log X := Real.log_nonneg hX
  have hb (n : ℕ) (hn : n ∈ D) :
      ‖(Real.log n : ℂ) * g n * rieszPrimeTest (n / X)‖ ≤ B * Real.log X := by
    obtain ⟨hnS, _⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnI, _⟩ := Finset.mem_filter.mp hnS
    obtain ⟨hn0, hnX⟩ := Finset.mem_Ioc.mp hnI
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hnX' : (n : ℝ) ≤ X := (Nat.le_floor_iff (by linarith : 0 ≤ X)).mp hnX
    have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn0)
    have hlogle : Real.log n ≤ Real.log X := Real.log_le_log hnR hnX'
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogn]
    calc
      _ ≤ (Real.log n * B) * 1 := mul_le_mul
        (mul_le_mul_of_nonneg_left (hg n) hlogn)
        (rieszPrimeTest_norm_le_one (n / X) (by positivity)) (norm_nonneg _) (by positivity)
      _ ≤ B * Real.log X := by nlinarith
  rw [heq]
  calc
    _ ≤ ∑ n ∈ D, ‖(Real.log n : ℂ) * g n * rieszPrimeTest (n / X)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ D, B * Real.log X := Finset.sum_le_sum hb
    _ = (D.card : ℝ) * (B * Real.log X) := by simp
    _ ≤ B * q * Real.log X := by
      have hc : (D.card : ℝ) ≤ q := by exact_mod_cast hcard
      have hh := mul_le_mul_of_nonneg_right hc (mul_nonneg hB hlog)
      convert hh using 1
      ring

theorem rieszTwistMean_norm_le_of_coprime_zero (g : ℕ → ℂ) (q : ℕ) (X B : ℝ)
    (hq : 0 < q) (hX : 1 ≤ X) (hB : 0 ≤ B)
    (hg : ∀ n, ‖g n‖ ≤ B) (hz : ∀ n, n.Coprime q → g n = 0) :
    ‖rieszTwistMean g X‖ ≤ B * q * Real.log X + B * (2 * Real.sqrt X * Real.log X) := by
  have hp := rieszPrimeMean_norm_le_of_coprime_zero g q X B hq hX hB hg hz
  have he := rieszTwistMean_prime_error g X B hX hB hg
  have ht := norm_le_norm_sub_add (rieszTwistMean g X) (rieszPrimeMean g X)
  linarith

theorem rieszTwistMean_coprime_comparison (g h : ℕ → ℂ) (q : ℕ) (X : ℝ)
    (hq : 0 < q) (hX : 1 ≤ X) (hg : ∀ n, ‖g n‖ ≤ 1) (hh : ∀ n, ‖h n‖ ≤ 1)
    (he : ∀ n, n.Coprime q → g n = h n) :
    ‖rieszTwistMean g X - rieszTwistMean h X‖ ≤
      2 * q * Real.log X + 4 * Real.sqrt X * Real.log X := by
  rw [rieszTwistMean_sub]
  have hb (n : ℕ) : ‖g n - h n‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hg n, hh n])
  have hz (n : ℕ) (hn : n.Coprime q) : g n - h n = 0 := by rw [he n hn, sub_self]
  have ht := rieszTwistMean_norm_le_of_coprime_zero (fun n => g n - h n) q X 2
    hq hX (by norm_num) hb hz
  convert ht using 1
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/PrimitiveRieszComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

noncomputable def reducedRieszMean (e : Option PrimitiveComplexCharacter) (X : ℝ) : ℂ :=
  match e with
  | none => principalRieszMean X
  | some χ => characterRieszMean χ X

theorem primitiveReduction_divides {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (ρ : PrimitiveComplexCharacter) (hρ : primitiveCharacterReduction χ = some ρ) : ρ.modulus ∣ q := by
  rw [primitiveCharacterReduction_modulus χ ρ hρ]
  exact χ.conductor_dvd_level

theorem primitiveReduction_agrees {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (ρ : PrimitiveComplexCharacter) (hρ : primitiveCharacterReduction χ = some ρ)
    (n : ℕ) (hn : n.Coprime q) : χ (n : ZMod q) = ρ.character (n : ZMod ρ.modulus) := by
  have hd := primitiveReduction_divides χ ρ hρ
  have he := lift_primitiveCharacterReduction χ
  rw [hρ] at he
  simp only [liftPrimitiveCharacter, dite_eq_left hd] at he
  rw [← he]
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime n q).mpr hn
  rw [← hu, DirichletCharacter.changeLevel_eq_cast_of_dvd, hu, ZMod.cast_natCast hd]

theorem rieszTwistMean_primitive_comparison {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (X : ℝ) (hX : 1 ≤ X) :
    ‖rieszTwistMean (fun n => χ (n : ZMod q)) X -
        reducedRieszMean (primitiveCharacterReduction χ) X‖ ≤
      2 * q * Real.log X + 4 * Real.sqrt X * Real.log X := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hXp : 0 < X := by linarith
  cases he : primitiveCharacterReduction χ with
  | none =>
    have hχ : χ = 1 := by
      have hh := lift_primitiveCharacterReduction χ
      rw [he] at hh
      exact hh.symm
    simp only [reducedRieszMean]
    rw [← rieszTwistMean_eq_principal X hXp]
    apply rieszTwistMean_coprime_comparison _ _ q X hq hX
      (fun n => χ.norm_le_one _) (by intro n; simp)
    intro n hn
    rw [hχ]
    exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr hn)
  | some ρ =>
    simp only [reducedRieszMean]
    rw [← rieszTwistMean_eq_character ρ X hXp]
    exact rieszTwistMean_coprime_comparison _ _ q X hq hX
      (fun n => χ.norm_le_one _) (fun n => ρ.character.norm_le_one _)
      (primitiveReduction_agrees χ ρ he)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/PrimitiveRieszErrorDecay.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter

theorem primitive_riesz_error_decay_log (d : ℝ) (hd : 0 < d) :
    ∀ᶠ y : ℝ in atTop, ∀ q : ℕ, (q : ℝ) ≤ Real.exp y →
      2 * q * Real.log (Real.exp (y ^ 2)) +
          4 * Real.sqrt (Real.exp (y ^ 2)) * Real.log (Real.exp (y ^ 2)) ≤
        Real.exp (y ^ 2) * Real.exp (-d * y) := by
  filter_upwards [riesz_polynomial_absorption 6 1 (by norm_num),
    eventually_ge_atTop (2 * (d + 1)), eventually_ge_atTop (2 : ℝ)] with y hp hy hy2
  intro q hq
  simp only [one_mul] at hp
  have he : (q : ℝ) ≤ Real.exp (y ^ 2 / 2) := hq.trans
    (Real.exp_le_exp.mpr (by nlinarith))
  have hp' : 6 * y ^ 2 ≤ Real.exp y := by linarith
  have hmul := mul_le_mul_of_nonneg_left hp' (Real.exp_nonneg (y ^ 2 / 2))
  have hqmul := mul_le_mul_of_nonneg_right he (sq_nonneg y)
  rw [Real.log_exp, ← Real.exp_half]
  calc
    _ ≤ Real.exp (y ^ 2 / 2) * (6 * y ^ 2) := by nlinarith
    _ ≤ Real.exp (y ^ 2 / 2) * Real.exp y := hmul
    _ = Real.exp (y ^ 2 / 2 + y) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (y ^ 2 - d * y) := Real.exp_le_exp.mpr (by nlinarith)
    _ = _ := by simp only [Real.exp_sub, neg_mul, Real.exp_neg, div_eq_mul_inv]

theorem primitive_riesz_error_decay (d : ℝ) (hd : 0 < d) :
    ∀ᶠ X : ℝ in atTop, ∀ q : ℕ, (q : ℝ) ≤ Real.exp (Real.sqrt (Real.log X)) →
      2 * q * Real.log X + 4 * Real.sqrt X * Real.log X ≤
        X * Real.exp (-d * Real.sqrt (Real.log X)) := by
  have ht := Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  filter_upwards [ht.eventually (primitive_riesz_error_decay_log d hd),
    eventually_ge_atTop (1 : ℝ)] with X hX hX1
  intro q hq
  have hx : 0 < X := by linarith
  have heq : Real.exp ((Real.sqrt (Real.log X)) ^ 2) = X := by
    rw [Real.sq_sqrt (Real.log_nonneg hX1), Real.exp_log hx]
  have hh := hX q hq
  dsimp only [Function.comp_apply] at hh
  simpa only [heq] using hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/InducedCharacterRieszDecay.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter

noncomputable def reducedRieszMain (q : ℕ) (e : Option PrimitiveComplexCharacter) (X : ℝ) : ℂ :=
  match e with
  | none => (X / 2 : ℝ)
  | some χ => canonicalCharacterRieszTerm χ q X

theorem induced_character_riesz_decay : ∃ d : ℝ, 0 < d ∧
    ∀ᶠ X : ℝ in atTop, ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.exp (Real.sqrt (Real.log X)) →
      ∀ [NeZero q] (χ : DirichletCharacter ℂ q),
        ‖rieszTwistMean (fun n => χ (n : ZMod q)) X -
            reducedRieszMain q (primitiveCharacterReduction χ) X‖ ≤
          4 * X * Real.exp (-d * Real.sqrt (Real.log X)) := by
  obtain ⟨dp, hdp, hp⟩ := principal_riesz_sqrt_decay
  obtain ⟨dc, hdc, hc⟩ := character_riesz_canonical_sqrt_decay
  let d := min dp dc
  have hd : 0 < d := lt_min hdp hdc
  refine ⟨d, hd, ?_⟩
  filter_upwards [hp, hc, primitive_riesz_error_decay d hd,
    eventually_ge_atTop (1 : ℝ)] with X hprincipal hcharacter herror hX
  intro q hq hqX inst χ
  have hXp : 0 < X := by linarith
  have hdec (D : ℝ) (hD : d ≤ D) :
      3 * X * Real.exp (-D * Real.sqrt (Real.log X)) ≤
        3 * X * Real.exp (-d * Real.sqrt (Real.log X)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    nlinarith [Real.sqrt_nonneg (Real.log X)]
  have hr : ‖reducedRieszMean (primitiveCharacterReduction χ) X -
      reducedRieszMain q (primitiveCharacterReduction χ) X‖ ≤
      3 * X * Real.exp (-d * Real.sqrt (Real.log X)) := by
    cases he : primitiveCharacterReduction χ with
    | none =>
      exact hprincipal.trans (hdec dp (min_le_left _ _))
    | some ρ =>
      exact (hcharacter q hq hqX ρ (primitiveReduction_divides χ ρ he)).trans
        (hdec dc (min_le_right _ _))
  have he := (rieszTwistMean_primitive_comparison χ X hX).trans (herror q hqX)
  have ht := norm_sub_le_norm_sub_add_norm_sub
    (rieszTwistMean (fun n => χ (n : ZMod q)) X)
    (reducedRieszMean (primitiveCharacterReduction χ) X)
    (reducedRieszMain q (primitiveCharacterReduction χ) X)
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RieszResidueError.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Filter
open scoped BigOperators

theorem rieszResidueMean_error_bound (q : ℕ) [NeZero q] (a : ZMod q)
    (ha : IsUnit a) (X E : ℝ) (_hE : 0 ≤ E) (M : DirichletCharacter ℂ q → ℂ)
    (herror : ∀ χ, ‖rieszTwistMean (fun n => χ (n : ZMod q)) X - M χ‖ ≤ E) :
    ‖(q.totient : ℂ) * rieszResidueMean q a X - ∑ χ, χ a⁻¹ * M χ‖ ≤ (q.totient : ℝ) * E := by
  rw [rieszResidueMean_orthogonality q a ha X, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ χ : DirichletCharacter ℂ q,
        ‖χ a⁻¹ * rieszTwistMean (fun n => χ (n : ZMod q)) X - χ a⁻¹ * M χ‖ := norm_sum_le _ _
    _ ≤ ∑ _χ : DirichletCharacter ℂ q, E := by
      apply Finset.sum_le_sum
      intro χ _
      rw [← mul_sub, norm_mul]
      exact (mul_le_mul (χ.norm_le_one _) (herror χ) (norm_nonneg _) zero_le_one).trans_eq (one_mul E)
    _ = (q.totient : ℝ) * E := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]

theorem rieszResidueMean_average_error_bound (q : ℕ) [NeZero q] (a : ZMod q)
    (ha : IsUnit a) (X E : ℝ) (hE : 0 ≤ E) (M : DirichletCharacter ℂ q → ℂ)
    (herror : ∀ χ, ‖rieszTwistMean (fun n => χ (n : ZMod q)) X - M χ‖ ≤ E) :
    ‖rieszResidueMean q a X - (q.totient : ℂ)⁻¹ * ∑ χ, χ a⁻¹ * M χ‖ ≤ E := by
  have ht := rieszResidueMean_error_bound q a ha X E hE M herror
  have hpos : 0 < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hne : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have heq : (q.totient : ℂ) * (rieszResidueMean q a X -
      (q.totient : ℂ)⁻¹ * ∑ χ, χ a⁻¹ * M χ) =
      (q.totient : ℂ) * rieszResidueMean q a X - ∑ χ, χ a⁻¹ * M χ := by
    field_simp
  rw [← heq, norm_mul, Complex.norm_natCast] at ht
  exact (mul_le_mul_iff_right₀ hpos).mp (by simpa only [mul_comm] using ht)

theorem rieszResidueMean_reduced_error : ∃ d : ℝ, 0 < d ∧
    ∀ᶠ X : ℝ in atTop, ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.exp (Real.sqrt (Real.log X)) →
      ∀ [NeZero q] (a : ZMod q), IsUnit a →
        ‖rieszResidueMean q a X - (q.totient : ℂ)⁻¹ *
            ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ *
              reducedRieszMain q (primitiveCharacterReduction χ) X‖ ≤
          4 * X * Real.exp (-d * Real.sqrt (Real.log X)) := by
  obtain ⟨d, hd, h⟩ := induced_character_riesz_decay
  refine ⟨d, hd, ?_⟩
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with X hX hX1
  intro q hq hqX inst a ha
  exact rieszResidueMean_average_error_bound q a ha X _ (by positivity) _ (hX q hq hqX)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CompletedCompensationPrior.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

def completedCompensationCell (top : ℕ) (cs : List ℕ) (n : ℕ) : ℕ :=
  (cs.drop n).headD top

noncomputable def completedCompensationSets (A B : Set ℕ) (N : ℕ) (X : ℝ)
    (hi : ℕ) (D : Finset ℕ) (top : ℕ) (cs : List ℕ) (n : ℕ) : Finset ℕ :=
  selectedTailCellPrimes A B N X hi D (completedCompensationCell top cs n)

noncomputable def completedCompensationPrior (A B : Set ℕ) (N : ℕ) (X : ℝ)
    (hi : ℕ) (D P : Finset ℕ) (top : ℕ) (cs : List ℕ) (n : ℕ) : P → ℝ :=
  primeSubsetPrior P (completedCompensationSets A B N X hi D top cs n)

theorem completedCompensationCell_used (top : ℕ) (cs : List ℕ) (n : ℕ)
    (hn : n < cs.length) : completedCompensationCell top cs n = (cs.drop n).headD 0 := by
  unfold completedCompensationCell
  rw [list_headD_drop_get cs top n hn, list_headD_drop_get cs 0 n hn]

theorem completedCompensationPrior_used (A B : Set ℕ) (N : ℕ) (X : ℝ)
    (hi : ℕ) (D P : Finset ℕ) (top : ℕ) (cs : List ℕ) (n : ℕ) (hn : n < cs.length) :
    completedCompensationPrior A B N X hi D P top cs n =
      selectedCompensationPrior A B N X hi D P cs n := by
  unfold completedCompensationPrior completedCompensationSets selectedCompensationPrior
  rw [completedCompensationCell_used top cs n hn]

theorem completedCompensationCell_selected
    {A B : Set ℕ} {N hi top : ℕ} {a C L X target : ℝ} {D : Finset ℕ}
    {cs : List ℕ} {targets : List ℝ}
    (htop : SelectedSmallTailCell A B N a C L X hi D target top)
    (hcs : List.Forall₂
      (fun j w => SelectedSmallTailCell A B N a C L X hi D (w / 4) j) cs targets)
    (n : ℕ) :
    ∃ t, SelectedSmallTailCell A B N a C L X hi D t (completedCompensationCell top cs n) := by
  by_cases hn : n < cs.length
  · refine ⟨(targets.drop n).headD 0 / 4, ?_⟩
    rw [completedCompensationCell_used top cs n hn]
    exact forall₂_headD_drop hcs n hn
  · refine ⟨target, ?_⟩
    simpa only [completedCompensationCell, List.drop_eq_nil_of_le (Nat.le_of_not_gt hn),
      List.headD_nil] using htop

theorem completedCompensationPrior_data
    {A B : Set ℕ} {N hi top : ℕ} {a C L X target : ℝ} {D : Finset ℕ}
    {cs : List ℕ} {targets : List ℝ}
    (htop : SelectedSmallTailCell A B N a C L X hi D target top)
    (hcs : List.Forall₂
      (fun j w => SelectedSmallTailCell A B N a C L X hi D (w / 4) j) cs targets)
    (P : Finset ℕ) (hP : initialRegularPrimeRange L ⊆ P) (n : ℕ) :
    let Q := completedCompensationSets A B N X hi D top cs n
    Q ⊆ P ∧ Real.exp (-(2 * L)) ≤ ∑ p ∈ Q, (p : ℝ)⁻¹ ∧
      (∑ p : P, completedCompensationPrior A B N X hi D P top cs n p) = 1 ∧
      (∀ p : P, 0 ≤ completedCompensationPrior A B N X hi D P top cs n p ∧
        (p : ℝ) * completedCompensationPrior A B N X hi D P top cs n p ≤ Real.exp (2 * L)) := by
  intro Q
  obtain ⟨t, ht⟩ := completedCompensationCell_selected htop hcs n
  have hQP := ht.subset_initialRegularPrimeRange.trans hP
  have hd := ht.prior_data P hQP
  exact ⟨hQP, ht.2.2.2.1, hd.1, hd.2.1⟩

theorem completedCompensationPrior_lower (A B : Set ℕ) (N : ℕ) (X : ℝ)
    (hi : ℕ) (D P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (top : ℕ) (cs : List ℕ) (n : ℕ) (q : P)
    (hq : completedCompensationPrior A B N X hi D P top cs n q ≠ 0) :
    Real.exp (selectedCompensationCenter cs n - 1) ≤ (q : ℝ) := by
  by_cases hn : n < cs.length
  · rw [completedCompensationPrior_used A B N X hi D P top cs n hn] at hq
    exact selectedCompensationPrior_lower A B N X hi D P cs n q hq
  · have he : selectedCompensationCenter cs n = 1 := by
      simp only [selectedCompensationCenter, List.drop_eq_nil_of_le (Nat.le_of_not_gt hn),
        List.headD_nil, Nat.cast_zero, zero_add]
    rw [he, sub_self, Real.exp_zero]
    exact_mod_cast (hP q q.property).one_le

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityGaussianCauchy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory

noncomputable def densityHalfGaussian (u : ℝ) : ℝ := Real.exp (-(u ^ 2) / 2)

 theorem densityHalfGaussian_integrable : Integrable densityHalfGaussian := by
  convert integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num) using 1
  funext u
  unfold densityHalfGaussian
  congr 1
  ring

 theorem densityHalfGaussian_pos (u : ℝ) : 0 < densityHalfGaussian u := Real.exp_pos _

 theorem densityHalfGaussian_continuous : Continuous densityHalfGaussian := by
  unfold densityHalfGaussian
  fun_prop

 theorem densityHalfGaussian_integral_pos : 0 < ∫ u, densityHalfGaussian u :=
  integral_exp_pos densityHalfGaussian_integrable

 theorem density_gaussian_integral_cauchy (f : ℝ → ℂ) (p : ℝ → ℝ) (M A : ℝ)
    (hp : Continuous p) (hp0 : ∀ u, 0 ≤ p u) (hpA : ∀ u, p u ≤ A)
    (hb : ∀ u, ‖f u‖ ≤ M * densityHalfGaussian u * p u) :
    ‖∫ u, f u‖ ^ 2 ≤ M ^ 2 * (∫ u, densityHalfGaussian u) *
      ∫ u, densityHalfGaussian u * (p u) ^ 2 := by
  have hg := densityHalfGaussian_integrable
  have hc := densityHalfGaussian_continuous
  have hA : 0 ≤ A := (hp0 0).trans (hpA 0)
  have hgp : Integrable (fun u => densityHalfGaussian u * p u) := by
    apply (hg.const_mul A).mono' (hc.mul hp).aestronglyMeasurable
    filter_upwards with u
    simp only [Pi.mul_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (densityHalfGaussian_pos u).le (hp0 u))]
    nlinarith [densityHalfGaussian_pos u, hpA u]
  have hgpp : Integrable (fun u => densityHalfGaussian u * (p u) ^ 2) := by
    apply (hg.const_mul (A ^ 2)).mono' (hc.mul (hp.pow 2)).aestronglyMeasurable
    filter_upwards with u
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (densityHalfGaussian_pos u).le (sq_nonneg _))]
    have hh := pow_le_pow_left₀ (hp0 u) (hpA u) 2
    nlinarith [densityHalfGaussian_pos u]
  have hn : ‖∫ u, f u‖ ≤ M * ∫ u, densityHalfGaussian u * p u := by
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le (hgp.const_mul M)
    filter_upwards with u
    simpa only [mul_assoc] using hb u
  have hs := density_weighted_cauchy densityHalfGaussian p hg hgp hgpp
    (fun u => (densityHalfGaussian_pos u).le) densityHalfGaussian_integral_pos
  calc
    _ ≤ (M * ∫ u, densityHalfGaussian u * p u) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ = M ^ 2 * (∫ u, densityHalfGaussian u * p u) ^ 2 := mul_pow _ _ _
    _ ≤ M ^ 2 * ((∫ u, densityHalfGaussian u) * ∫ u, densityHalfGaussian u * (p u) ^ 2) :=
      mul_le_mul_of_nonneg_left hs (sq_nonneg M)
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityKernelLineBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

 theorem densitySquareKernel_short_line (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : s.re = 1 / 2) (c u : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
    ‖densitySquareKernel χ s ((c : ℂ) + u * I)‖ ≤
      (Real.exp (2 * (59 + |Real.eulerMascheroniConstant|) + 4 +
        2 * (59 + |Real.eulerMascheroniConstant|) ^ 2) *
        ((χ.modulus : ℝ) * (|s.im| + 2)) ^ c / c) * densityHalfGaussian u := by
  have hb := densityCompletedSquareWeight_bound χ s ((c : ℂ) + u * I) hs
    (by simp; linarith) (by simp; linarith)
  have he : ((c : ℂ) + u * I).re = c := by simp
  have hi : ((c : ℂ) + u * I).im = u := by simp
  rw [he, hi] at hb
  have hn : c ≤ ‖(c : ℂ) + u * I‖ := by simpa only [he] using Complex.re_le_norm ((c : ℂ) + u * I)
  rw [densitySquareKernel, norm_div]
  apply (div_le_div_of_nonneg_left (norm_nonneg _) hc hn).trans
  have hd := div_le_div_of_nonneg_right hb hc.le
  unfold densityHalfGaussian
  convert hd using 1
  ring

end Ostmann

end OAI

end
