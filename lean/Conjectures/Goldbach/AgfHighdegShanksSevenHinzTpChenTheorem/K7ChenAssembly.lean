import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7Primary
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7EmbBox
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7Mertens
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7LinearSieve1
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7LinearSieve2
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7LinearSieve3
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7BoxSW
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7ChenDefs
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7ChenSieveCore
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7TargetReduction
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7ChenAsmA

/-
Adapted from Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen (Zneg2ChenAssembly)
in https://github.com/CGandGameEngineLearner/goldbach-proofs (Apache-2.0).
-/

/-! Chen weighted sieve assembly on `boxW w` in `𝓞 K7`:
1. Term 1 Rosser-Iwaniec lower bound (`chen_term1_lower`).
2. Term 2 switched Rosser-Iwaniec + Mertens bucketing upper bound (`chen_term2_upper`).
3. Term 3 rescaled-box bilinear total upper bound (`chen_bilin_total_upper`) and sieve upper bound (`chen_term3_upper`).
4. Main balanced totally-positive Chen theorem (`balancedChen_of_bv`). -/

namespace Shanks7

open NumberField Filter Topology Finset BigOperators CMGold
open scoped Classical

noncomputable section

/-! ### Part 3: Term 3 Rescaled-Box Bilinear Total Upper Bound and Sieve Upper Bound -/

/-- Constant `c_box = (κ7 / 7) * (2 / 10000)^3` such that `boxWMain w = boxWCoeff * N(w)`. -/
def boxWCoeff : ℝ := (κ7 / 7) * (2 / 10000 : ℝ) ^ 3

lemma boxWCoeff_pos : 0 < boxWCoeff := by
  unfold boxWCoeff
  have hκ := κ7_pos
  positivity

lemma boxWMain_eq_boxWCoeff (w : 𝓞 K7) : boxWMain w = boxWCoeff * (CMGold.nrm w : ℝ) := by
  unfold boxWMain boxWCoeff; rfl

/-- Inner sum bound over `q₂` for Chen's switched count in `rescaledBoxWPrimes`. -/
private lemma chen_bilin_inner_bound {w : 𝓞 K7} (hw_tp : ∀ v, 0 < realVal w v)
    {C_res C_b : ℝ} (hCres : 0 < C_res)
    (hres : ∀ {d : 𝓞 K7}, IsPrimary d → 2 ≤ (CMGold.nrm w : ℝ) / (CMGold.nrm d : ℝ) →
      ((rescaledBoxWPrimes w d).card : ℝ) ≤
        boxWMain w / ((CMGold.nrm d : ℝ) * Real.log ((CMGold.nrm w : ℝ) / (CMGold.nrm d : ℝ))) +
        C_res * ((CMGold.nrm w : ℝ) / (CMGold.nrm d : ℝ)) /
          (Real.log ((CMGold.nrm w : ℝ) / (CMGold.nrm d : ℝ))) ^ 2)
    (hCb : 1 ≤ C_b)
    (hbuck : ∀ (Y a b F_max L : ℝ) (M w_lo w_hi : ℕ),
      Real.exp 2 ≤ Y → 0 < a → a ≤ b → 2 ≤ Y ^ a → Y ^ a ≤ (w_lo : ℝ) → (w_hi : ℝ) ≤ Y ^ b →
      1 ≤ M → 0 ≤ F_max → 0 ≤ L → ∀ f : ℝ → ℝ,
      (∀ t ∈ Set.Icc a b, 0 ≤ f t ∧ f t ≤ F_max) →
      (∀ x ∈ Set.Icc a b, ∀ y' ∈ Set.Icc a b, |f x - f y'| ≤ L * |x - y'|) →
      ∑ p ∈ kPrimeAnnulus w_lo w_hi,
          (1 / (CMGold.nrm p : ℝ)) * f (Real.log (CMGold.nrm p : ℝ) / Real.log Y) ≤
        (∫ t in a..b, f t / t) + 2 * L * ((b - a) / (M : ℝ)) * Real.log (b / a) +
        (M : ℝ) * (F_max + L * ((b - a) / (M : ℝ))) * (C_b / (a * Real.log Y)))
    {X Xtilde z y : ℕ}
    (hz10 : 10 ≤ z) (hX_le_Xt : X ≤ Xtilde) (hXt_le_Nw : Xtilde ≤ CMGold.nrm w)
    (hExp2 : Real.exp 2 ≤ (X : ℝ))
    (hy_le_XTHi : (y : ℝ) ≤ (X : ℝ) ^ chenTHi)
    (hXtTLo_le_z : (Xtilde : ℝ) ^ chenTLo ≤ (z : ℝ))
    (hy_le_XtTHi : (y : ℝ) ≤ (Xtilde : ℝ) ^ chenTHi)
    (hXtULo_le_y : (Xtilde : ℝ) ^ chenULo ≤ (y : ℝ))
    (h2_le_XtULo : 2 ≤ (Xtilde : ℝ) ^ chenULo)
    (h16_X14 : (16 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ))
    (hres_in_err : (C_res / boxWCoeff) / (Real.log (X : ℝ) / 4) ≤ 1 / 2500)
    (hbuck_in_err : (20000 : ℝ) * (4 + 16 * ((1 / 2 - chenULo) / 20000)) *
      (C_b / (chenULo * Real.log (X : ℝ))) ≤ 1 / 10000)
    (hsqrt_q : ∀ q : ℕ, z ≤ q → q < y →
      (Real.sqrt ((Xtilde : ℝ) / (q : ℝ)) + 1 : ℝ) ≤
        (Xtilde : ℝ) ^ ((1 - Real.log (q : ℝ) / Real.log (Xtilde : ℝ)) / 2 + 1 / 100000))
    {q₁ : 𝓞 K7} (hq₁ : q₁ ∈ kPrimeAnnulus z y) :
    ∑ q₂ ∈ kPrimeAnnulus y (⌊Real.sqrt ((Xtilde : ℝ) / (CMGold.nrm q₁ : ℝ))⌋₊ + 1),
        ((rescaledBoxWPrimes w (primary (q₁ * q₂))).card : ℝ) ≤
    (1 + 1 / 2500) * (boxWMain w / Real.log (Xtilde : ℝ)) *
      ((1 / (CMGold.nrm q₁ : ℝ)) *
        (chenOuterFn (Real.log (CMGold.nrm q₁ : ℝ) / Real.log (Xtilde : ℝ)) + 1 / 1000)) := by
  have hmain_pos : 0 < boxWMain w := boxWMain_pos hw_tp
  have hcbox_pos : 0 < boxWCoeff := boxWCoeff_pos
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 2) hExp2
  have hXt_ge_X : (X : ℝ) ≤ (Xtilde : ℝ) := by exact_mod_cast hX_le_Xt
  have hNw_ge_Xt : (Xtilde : ℝ) ≤ (CMGold.nrm w : ℝ) := by exact_mod_cast hXt_le_Nw
  have hXt_pos : (0 : ℝ) < (Xtilde : ℝ) := lt_of_lt_of_le hX_pos hXt_ge_X
  have hExp2_Xt : Real.exp 2 ≤ (Xtilde : ℝ) := hExp2.trans hXt_ge_X
  have hlogX_pos : 0 < Real.log (X : ℝ) := by
    have := Real.log_le_log (Real.exp_pos 2) hExp2; rw [Real.log_exp] at this; linarith only [this]
  have hlogXt_ge : Real.log (X : ℝ) ≤ Real.log (Xtilde : ℝ) := Real.log_le_log hX_pos hXt_ge_X
  have hlogXt_pos : 0 < Real.log (Xtilde : ℝ) := lt_of_lt_of_le hlogX_pos hlogXt_ge
  rcases mem_kPrimeAnnulus.1 hq₁ with ⟨hq₁_pp, hq₁_ge, hq₁_lt⟩
  have hq₁_pos : (0 : ℝ) < (CMGold.nrm q₁ : ℝ) := by exact_mod_cast (by omega : 0 < CMGold.nrm q₁)
  set t₁ : ℝ := Real.log (CMGold.nrm q₁ : ℝ) / Real.log (Xtilde : ℝ)
  have ht₁_lo : chenTLo ≤ t₁ := by
    dsimp only [t₁]; rw [le_div_iff₀ hlogXt_pos]
    have h := Real.log_le_log (Real.rpow_pos_of_pos hXt_pos _)
      (hXtTLo_le_z.trans (by exact_mod_cast hq₁_ge : (z : ℝ) ≤ (CMGold.nrm q₁ : ℝ)))
    rwa [Real.log_rpow hXt_pos] at h
  have ht₁_hi : t₁ ≤ chenTHi := by
    dsimp only [t₁]; rw [div_le_iff₀ hlogXt_pos]
    have h := Real.log_le_log hq₁_pos
      ((by exact_mod_cast hq₁_lt.le : (CMGold.nrm q₁ : ℝ) ≤ (y : ℝ)).trans hy_le_XtTHi)
    rwa [Real.log_rpow hXt_pos] at h
  have h1mt₁ : 1 / 2 ≤ 1 - t₁ := by unfold chenTHi at ht₁_hi; linarith only [ht₁_hi]
  set w₂ := ⌊Real.sqrt ((Xtilde : ℝ) / (CMGold.nrm q₁ : ℝ))⌋₊ + 1
  by_cases hemp : w₂ ≤ y
  · have hempty : kPrimeAnnulus y w₂ = ∅ := by
      ext q₂; simp only [mem_kPrimeAnnulus, Finset.notMem_empty, iff_false]
      rintro ⟨_, h1, h2⟩; omega
    rw [hempty, Finset.sum_empty]
    have houter_nn : 0 ≤ chenOuterFn t₁ := by
      unfold chenOuterFn
      have h1 : 1 ≤ (1 - t₁ - chenULo) / chenULo := by
        unfold chenULo chenTHi at *; linarith only [ht₁_hi]
      exact div_nonneg (Real.log_nonneg h1) (by linarith only [h1mt₁])
    have hnn : 0 ≤ chenOuterFn t₁ + 1 / 1000 := by linarith only [houter_nn]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) hnn)
  have hterm_q₂ : ∀ q₂ ∈ kPrimeAnnulus y w₂,
      ((rescaledBoxWPrimes w (primary (q₁ * q₂))).card : ℝ) ≤
      (1 + 1 / 2500) * (boxWMain w / Real.log (Xtilde : ℝ)) * (1 / (CMGold.nrm q₁ : ℝ)) *
        ((1 / (CMGold.nrm q₂ : ℝ)) * (1 / (1 - t₁ - Real.log (CMGold.nrm q₂ : ℝ) / Real.log (Xtilde : ℝ)))) := by
    intro q₂ hq₂
    rcases mem_kPrimeAnnulus.1 hq₂ with ⟨hq₂_pp, _, hq₂_lt⟩
    have hq₂_le_fl : CMGold.nrm q₂ ≤ ⌊Real.sqrt ((Xtilde : ℝ) / (CMGold.nrm q₁ : ℝ))⌋₊ := by omega
    have hq₂_le_sq : (CMGold.nrm q₂ : ℝ) ≤ Real.sqrt ((Xtilde : ℝ) / (CMGold.nrm q₁ : ℝ)) :=
      (by exact_mod_cast hq₂_le_fl :
          (CMGold.nrm q₂ : ℝ) ≤ (⌊Real.sqrt ((Xtilde : ℝ) / (CMGold.nrm q₁ : ℝ))⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    have hq₂_pos : (0 : ℝ) < (CMGold.nrm q₂ : ℝ) := by
      have h7 := nrm_prime_ge_seven hq₂_pp.2; exact_mod_cast (by omega : 0 < CMGold.nrm q₂)
    set d := primary (q₁ * q₂)
    have hd_p : IsPrimary d :=
      isPrimary_primary (mul_ne_zero (isPrimary_ne_zero hq₁_pp.1) (isPrimary_ne_zero hq₂_pp.1))
    have hd_nrm : (CMGold.nrm d : ℝ) = (CMGold.nrm q₁ : ℝ) * (CMGold.nrm q₂ : ℝ) := by
      dsimp only [d]; rw [nrm_primary, CMGold.nrm_mul, Nat.cast_mul]
    have hd_pos : 0 < (CMGold.nrm d : ℝ) := by rw [hd_nrm]; positivity
    set t₂ : ℝ := Real.log (CMGold.nrm q₂ : ℝ) / Real.log (Xtilde : ℝ)
    have ht₂_le : t₂ ≤ (1 - t₁) / 2 := by
      dsimp only [t₂, t₁]
      rw [div_le_iff₀ hlogXt_pos]
      have h1 := Real.log_le_log hq₂_pos hq₂_le_sq
      rw [Real.log_sqrt (by positivity), Real.log_div hXt_pos.ne' hq₁_pos.ne'] at h1
      have hrew : (1 - Real.log (CMGold.nrm q₁ : ℝ) / Real.log (Xtilde : ℝ)) / 2 * Real.log (Xtilde : ℝ) =
          (Real.log (Xtilde : ℝ) - Real.log (CMGold.nrm q₁ : ℝ)) / 2 := by
        field_simp [hlogXt_pos.ne']
      linarith only [h1, hrew]
    have hden_ge : 1 / 4 ≤ 1 - t₁ - t₂ := by linarith only [h1mt₁, ht₂_le]
    set R₃ : ℝ := (Xtilde : ℝ) / ((CMGold.nrm q₁ : ℝ) * (CMGold.nrm q₂ : ℝ))
    set R_w : ℝ := (CMGold.nrm w : ℝ) / (CMGold.nrm d : ℝ)
    have hR₃_ge : (X : ℝ) ^ (1 / 4 : ℝ) ≤ R₃ := by
      have h1 : (CMGold.nrm q₁ : ℝ) * (CMGold.nrm q₂ : ℝ) ≤
          Real.sqrt ((Xtilde : ℝ) * (CMGold.nrm q₁ : ℝ)) := by
        have h := mul_le_mul_of_nonneg_left hq₂_le_sq hq₁_pos.le
        have heq : (CMGold.nrm q₁ : ℝ) * Real.sqrt ((Xtilde : ℝ) / (CMGold.nrm q₁ : ℝ)) =
            Real.sqrt ((Xtilde : ℝ) * (CMGold.nrm q₁ : ℝ)) := by
          rw [Real.sqrt_div hXt_pos.le, Real.sqrt_mul hXt_pos.le]
          have hsq := Real.mul_self_sqrt hq₁_pos.le
          field_simp [(Real.sqrt_pos.2 hq₁_pos).ne']; nlinarith only [hsq]
        linarith only [h, heq]
      have h2 : Real.sqrt ((Xtilde : ℝ) / (CMGold.nrm q₁ : ℝ)) ≤ R₃ := by
        dsimp only [R₃]
        rw [le_div_iff₀ (mul_pos hq₁_pos hq₂_pos)]
        have hsq : Real.sqrt ((Xtilde : ℝ) / (CMGold.nrm q₁ : ℝ)) *
            Real.sqrt ((Xtilde : ℝ) * (CMGold.nrm q₁ : ℝ)) = (Xtilde : ℝ) := by
          rw [← Real.sqrt_mul (by positivity)]
          have heq : (Xtilde : ℝ) / (CMGold.nrm q₁ : ℝ) * ((Xtilde : ℝ) * (CMGold.nrm q₁ : ℝ)) =
              (Xtilde : ℝ) ^ 2 := by field_simp [hq₁_pos.ne']
          rw [heq, Real.sqrt_sq hXt_pos.le]
        have hmul := mul_le_mul_of_nonneg_left h1
          (Real.sqrt_nonneg ((Xtilde : ℝ) / (CMGold.nrm q₁ : ℝ)))
        linarith only [hmul, hsq]
      have h3 : (X : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt ((Xtilde : ℝ) / (CMGold.nrm q₁ : ℝ)) := by
        rw [Real.le_sqrt (Real.rpow_nonneg hX_pos.le _) (by positivity), le_div_iff₀ hq₁_pos]
        have hsq : ((X : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (X : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
        rw [hsq]
        have h4 : (X : ℝ) ^ (1 / 2 : ℝ) * (CMGold.nrm q₁ : ℝ) ≤
            (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ chenTHi :=
          mul_le_mul_of_nonneg_left
            ((by exact_mod_cast hq₁_lt.le : (CMGold.nrm q₁ : ℝ) ≤ (y : ℝ)).trans hy_le_XTHi)
            (by positivity)
        rw [← Real.rpow_add hX_pos] at h4
        have hX1 : (1 : ℝ) ≤ (X : ℝ) :=
          le_trans (by have := Real.add_one_le_exp (2 : ℝ); linarith only [this]) hExp2
        have h5 : (X : ℝ) ^ ((1 / 2 : ℝ) + chenTHi) ≤ (X : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by unfold chenTHi; norm_num)
        rw [Real.rpow_one] at h5
        exact h4.trans (h5.trans hXt_ge_X)
      exact h3.trans h2
    have hR₃_le_Rw : R₃ ≤ R_w := by
      dsimp only [R₃, R_w]; rw [hd_nrm]
      exact div_le_div_of_nonneg_right hNw_ge_Xt (mul_pos hq₁_pos hq₂_pos).le
    have hR₃_pos : 0 < R₃ := by linarith only [h16_X14, hR₃_ge]
    have h2_le_Rw : 2 ≤ R_w := by linarith only [h16_X14, hR₃_ge, hR₃_le_Rw]
    have hlogR₃ : Real.log R₃ = (1 - t₁ - t₂) * Real.log (Xtilde : ℝ) := by
      dsimp only [R₃, t₁, t₂]
      rw [Real.log_div hXt_pos.ne' (mul_pos hq₁_pos hq₂_pos).ne', Real.log_mul hq₁_pos.ne' hq₂_pos.ne']
      field_simp [hlogXt_pos.ne']; ring
    have hlogR₃_ge : Real.log (X : ℝ) / 4 ≤ Real.log R₃ := by
      rw [hlogR₃]; nlinarith only [hden_ge, hlogXt_ge, hlogX_pos]
    have hlogR₃_pos : 0 < Real.log R₃ := by linarith only [hlogR₃_ge, hlogX_pos]
    have hlogRw_ge : Real.log R₃ ≤ Real.log R_w := Real.log_le_log hR₃_pos hR₃_le_Rw
    have hlogRw_pos : 0 < Real.log R_w := lt_of_lt_of_le hlogR₃_pos hlogRw_ge
    have hres_bd := hres hd_p h2_le_Rw
    have herr_rew : C_res * R_w / (Real.log R_w) ^ 2 =
        ((C_res / boxWCoeff) / Real.log R_w) * (boxWMain w / ((CMGold.nrm d : ℝ) * Real.log R_w)) := by
      dsimp only [R_w]
      rw [boxWMain_eq_boxWCoeff w]
      field_simp [hcbox_pos.ne', hd_pos.ne', hlogRw_pos.ne']
    have herr_ratio : (C_res / boxWCoeff) / Real.log R_w ≤ 1 / 2500 :=
      (div_le_div_of_nonneg_left (div_nonneg hCres.le hcbox_pos.le) (by positivity)
        (hlogR₃_ge.trans hlogRw_ge)).trans hres_in_err
    have hstep1 : ((rescaledBoxWPrimes w d).card : ℝ) ≤
        (1 + 1 / 2500) * (boxWMain w / ((CMGold.nrm d : ℝ) * Real.log R_w)) := by
      have hmul := mul_le_mul_of_nonneg_right herr_ratio
        (div_nonneg hmain_pos.le (mul_pos hd_pos hlogRw_pos).le)
      linarith only [hres_bd, herr_rew, hmul]
    have hstep2 : boxWMain w / ((CMGold.nrm d : ℝ) * Real.log R_w) ≤
        boxWMain w / ((CMGold.nrm d : ℝ) * Real.log R₃) :=
      div_le_div_of_nonneg_left hmain_pos.le (mul_pos hd_pos hlogR₃_pos)
        (mul_le_mul_of_nonneg_left hlogRw_ge hd_pos.le)
    have hrew_R₃ : boxWMain w / ((CMGold.nrm d : ℝ) * Real.log R₃) =
        (boxWMain w / Real.log (Xtilde : ℝ)) * (1 / (CMGold.nrm q₁ : ℝ)) *
          ((1 / (CMGold.nrm q₂ : ℝ)) * (1 / (1 - t₁ - t₂))) := by
      rw [hd_nrm, hlogR₃]
      have hden0 : 1 - t₁ - t₂ ≠ 0 := by linarith only [hden_ge]
      field_simp [hq₁_pos.ne', hq₂_pos.ne', hlogXt_pos.ne', hden0]
    have hmul2 := mul_le_mul_of_nonneg_left hstep2 (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2500)
    rw [hrew_R₃] at hmul2
    linarith only [hstep1, hmul2]
  set b₂ : ℝ := (1 - t₁) / 2 + 1 / 100000
  have hlo_b2 : chenULo ≤ b₂ := by dsimp only [b₂]; unfold chenULo chenTHi at *; linarith only [ht₁_hi]
  have hw2_le_b2 : (w₂ : ℝ) ≤ (Xtilde : ℝ) ^ b₂ := by
    have h1 : (w₂ : ℝ) ≤ Real.sqrt ((Xtilde : ℝ) / (CMGold.nrm q₁ : ℝ)) + 1 := by
      dsimp only [w₂]; push_cast
      have := Nat.floor_le (Real.sqrt_nonneg ((Xtilde : ℝ) / (CMGold.nrm q₁ : ℝ)))
      linarith only [this]
    exact h1.trans (hsqrt_q (CMGold.nrm q₁) hq₁_ge hq₁_lt)
  have hbuck_in := hbuck (Xtilde : ℝ) chenULo b₂ 4 16 20000 y w₂ hExp2_Xt
    (by unfold chenULo; norm_num) hlo_b2 h2_le_XtULo hXtULo_le_y hw2_le_b2
    (by norm_num) (by norm_num) (by norm_num) (fun t₂ => 1 / (1 - t₁ - t₂))
    (fun t₂ ht₂ => by
      have hden : (1 / 4 : ℝ) ≤ 1 - t₁ - t₂ := by
        dsimp only [b₂] at ht₂; unfold chenTHi at ht₁_hi; linarith only [ht₂.2, ht₁_hi]
      exact ⟨div_nonneg zero_le_one (by linarith only [hden]),
        (one_div_le_one_div_of_le (by norm_num) hden).trans (by norm_num)⟩)
    (fun x hx y' hy' => by
      have hx1 : (1 / 4 : ℝ) ≤ 1 - t₁ - x := by
        dsimp only [b₂] at hx; unfold chenTHi at ht₁_hi; linarith only [hx.2, ht₁_hi]
      have hy1 : (1 / 4 : ℝ) ≤ 1 - t₁ - y' := by
        dsimp only [b₂] at hy'; unfold chenTHi at ht₁_hi; linarith only [hy'.2, ht₁_hi]
      have hdiff : 1 / (1 - t₁ - x) - 1 / (1 - t₁ - y') =
          (x - y') / ((1 - t₁ - x) * (1 - t₁ - y')) := by
        field_simp [(show 1 - t₁ - x ≠ 0 by linarith only [hx1]),
          (show 1 - t₁ - y' ≠ 0 by linarith only [hy1])]; ring
      rw [hdiff, abs_div, abs_of_pos (show 0 < (1 - t₁ - x) * (1 - t₁ - y') by nlinarith only [hx1, hy1])]
      rw [div_le_iff₀ (show 0 < (1 - t₁ - x) * (1 - t₁ - y') by nlinarith only [hx1, hy1])]
      have hprod : (1 / 16 : ℝ) ≤ (1 - t₁ - x) * (1 - t₁ - y') := by nlinarith only [hx1, hy1]
      nlinarith only [hprod, abs_nonneg (x - y')])
  simp only [Nat.cast_ofNat] at hbuck_in
  have hint_in_le : ∫ t₂ in chenULo..b₂, (1 / (1 - t₁ - t₂)) / t₂ ≤ chenOuterFn t₁ + 16 / 100000 := by
    have hmid_ge : chenULo ≤ (1 - t₁) / 2 := by unfold chenULo chenTHi at *; linarith only [ht₁_hi]
    have hmid_le : (1 - t₁) / 2 ≤ b₂ := by dsimp only [b₂]; linarith only
    have hcont_in : ContinuousOn (fun t₂ : ℝ => (1 / (1 - t₁ - t₂)) / t₂) (Set.Icc chenULo b₂) := by
      refine (continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun t₂ ht₂ => by
        change 1 - t₁ - t₂ ≠ 0; dsimp only [b₂] at ht₂; unfold chenTHi at ht₁_hi
        linarith only [ht₂.2, ht₁_hi]).div
        continuousOn_id fun t₂ ht₂ => by change t₂ ≠ 0; unfold chenULo at ht₂; linarith only [ht₂.1]
    have hi1 : IntervalIntegrable (fun t₂ : ℝ => (1 / (1 - t₁ - t₂)) / t₂)
        MeasureTheory.volume chenULo ((1 - t₁) / 2) :=
      (hcont_in.mono (by rw [Set.uIcc_of_le hmid_ge]; exact Set.Icc_subset_Icc le_rfl hmid_le)).intervalIntegrable
    have hi2 : IntervalIntegrable (fun t₂ : ℝ => (1 / (1 - t₁ - t₂)) / t₂)
        MeasureTheory.volume ((1 - t₁) / 2) b₂ :=
      (hcont_in.mono (by rw [Set.uIcc_of_le hmid_le]; exact Set.Icc_subset_Icc hmid_ge le_rfl)).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      chen_term3_inner_integral_eq ht₁_lo ht₁_hi]
    have htail : ∫ t₂ in ((1 - t₁) / 2)..b₂, (1 / (1 - t₁ - t₂)) / t₂ ≤ 16 / 100000 := by
      have h1 : ∫ t₂ in ((1 - t₁) / 2)..b₂, (1 / (1 - t₁ - t₂)) / t₂ ≤
          ∫ _t₂ in ((1 - t₁) / 2)..b₂, (16 : ℝ) := by
        refine intervalIntegral.integral_mono_on hmid_le hi2 intervalIntegrable_const fun t₂ ht₂ => ?_
        have hden1 : (1 / 4 : ℝ) ≤ 1 - t₁ - t₂ := by
          dsimp only [b₂] at ht₂; unfold chenTHi at ht₁_hi; linarith only [ht₂.2, ht₁_hi]
        have hden2 : (1 / 4 : ℝ) ≤ t₂ := by
          have : chenULo ≤ t₂ := le_trans hmid_ge ht₂.1; unfold chenULo at this; linarith only [this]
        rw [div_div, div_le_iff₀ (mul_pos (by linarith only [hden1]) (by linarith only [hden2]))]
        nlinarith only [hden1, hden2]
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      have hsub : b₂ - (1 - t₁) / 2 = 1 / 100000 := by dsimp only [b₂]; ring
      rw [hsub] at h1; linarith only [h1]
    linarith only [htail]
  have hb2_le : b₂ ≤ 1 / 2 := by dsimp only [b₂]; unfold chenTLo at ht₁_lo; linarith only [ht₁_lo]
  have hlog_in_le : Real.log (b₂ / chenULo) ≤ 1 := by
    have h1 : b₂ / chenULo ≤ 2 := by unfold chenULo; linarith only [hb2_le]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
    have h := Real.log_le_log
      (div_pos (by unfold chenULo at hlo_b2; linarith only [hlo_b2]) (by unfold chenULo; norm_num))
      (h1.trans h2)
    rwa [Real.log_exp] at h
  have hdisc_in : 2 * 16 * ((b₂ - chenULo) / (20000 : ℝ)) * Real.log (b₂ / chenULo) ≤ 4 / 10000 := by
    have h1 : 2 * 16 * ((b₂ - chenULo) / (20000 : ℝ)) ≤ 4 / 10000 := by
      unfold chenULo; linarith only [hb2_le]
    have hnn : 0 ≤ 2 * 16 * ((b₂ - chenULo) / (20000 : ℝ)) :=
      mul_nonneg (by norm_num) (div_nonneg (sub_nonneg.2 hlo_b2) (by norm_num))
    have h2 := mul_le_mul_of_nonneg_left hlog_in_le hnn
    linarith only [h1, h2]
  have hmert_in : (20000 : ℝ) * (4 + 16 * ((b₂ - chenULo) / (20000 : ℝ))) *
      (C_b / (chenULo * Real.log (Xtilde : ℝ))) ≤ 1 / 10000 := by
    have h1 : (20000 : ℝ) * (4 + 16 * ((b₂ - chenULo) / (20000 : ℝ))) ≤
        (20000 : ℝ) * (4 + 16 * ((1 / 2 - chenULo) / (20000 : ℝ))) := by linarith only [hb2_le]
    have h2 : C_b / (chenULo * Real.log (Xtilde : ℝ)) ≤ C_b / (chenULo * Real.log (X : ℝ)) :=
      div_le_div_of_nonneg_left (by linarith only [hCb])
        (mul_pos (by unfold chenULo; norm_num) hlogX_pos)
        (mul_le_mul_of_nonneg_left hlogXt_ge (by unfold chenULo; norm_num))
    have h3 := mul_le_mul h1 h2 (by unfold chenULo; positivity) (by unfold chenULo; norm_num)
    exact h3.trans hbuck_in_err
  have hsum_q₂ : ∑ q₂ ∈ kPrimeAnnulus y w₂,
        ((rescaledBoxWPrimes w (primary (q₁ * q₂))).card : ℝ) ≤
      (1 + 1 / 2500) * (boxWMain w / Real.log (Xtilde : ℝ)) * (1 / (CMGold.nrm q₁ : ℝ)) *
        (chenOuterFn t₁ + 1 / 1000) := by
    refine (Finset.sum_le_sum hterm_q₂).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith only [hbuck_in, hint_in_le, hdisc_in, hmert_in]
  have hrew : (1 + 1 / 2500) * (boxWMain w / Real.log (Xtilde : ℝ)) * (1 / (CMGold.nrm q₁ : ℝ)) *
      (chenOuterFn t₁ + 1 / 1000) =
    (1 + 1 / 2500) * (boxWMain w / Real.log (Xtilde : ℝ)) *
      ((1 / (CMGold.nrm q₁ : ℝ)) * (chenOuterFn t₁ + 1 / 1000)) := by ring
  linarith only [hsum_q₂, hrew]

/-- Asymptotic upper bound on `(chenPairs w z y).card` via `rescaledBoxW_prime_upper` and `boxW_prime_asymp`. -/
lemma chen_bilin_total_upper :
    ∃ N : ℕ, 1000000000 ≤ N ∧ ∀ w : 𝓞 K7,
      IsBalancedTP w → N ≤ CMGold.nrm w →
      let X : ℕ := boxWX w
      let z : ℕ := ⌊(X : ℝ) ^ (1 / 8 : ℝ)⌋₊
      let y : ℕ := ⌊((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ)⌋₊
      ((chenPairs w z y).card : ℝ) ≤
        ((boxWPrimes w).card : ℝ) * (1002001 / 1000000 : ℝ) *
          ((∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 4 / 1000) := by
  obtain ⟨C_box, hCbox, hbox_asymp⟩ := boxW_prime_asymp
  obtain ⟨C_res, hCres, hres_up⟩ := rescaledBoxW_prime_upper
  obtain ⟨C_b, hCb, hbuck⟩ := sum_kPrimeAnnulus_comp_le
  obtain ⟨C_m, hCm, hmert⟩ := kMertens_sum_inv_error
  obtain ⟨N₀, _, hpar⟩ := chen_param_asymptotics 1 le_rfl
  have hev : ∀ᶠ x : ℝ in atTop,
      (C_res / boxWCoeff) / (Real.log x / 4) ≤ 1 / 2500 ∧
      (C_box / boxWCoeff) / Real.log x ≤ 1 / 10000 ∧
      8 / Real.log x ≤ 2001 / 1000000 ∧
      (16 : ℝ) ≤ x ^ (1 / 4 : ℝ) ∧
      (20000 : ℝ) * (4 + 16 * ((1 / 2 - chenULo) / 20000)) * (C_b / (chenULo * Real.log x)) ≤ 1 / 10000 ∧
      (20000 : ℝ) * (2 + 12 * ((chenTHi - chenTLo) / 20000)) * (C_b / (chenTLo * Real.log x)) ≤ 1 / 10000 ∧
      C_m / ((1 / 8 - 1 / 1000000 : ℝ) * Real.log x) ≤ 1 / 10 := by
    have h1 : Tendsto (fun x : ℝ => (C_res / boxWCoeff) / (Real.log x / 4)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.atTop_div_const (by norm_num))
    have h2 : Tendsto (fun x : ℝ => (C_box / boxWCoeff) / Real.log x) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h3 : Tendsto (fun x : ℝ => 8 / Real.log x) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h4 : ∀ᶠ x : ℝ in atTop, (16 : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually (eventually_ge_atTop (16 : ℝ))
    have h5 : Tendsto (fun x : ℝ =>
        (20000 : ℝ) * (4 + 16 * ((1 / 2 - chenULo) / 20000)) * (C_b / (chenULo * Real.log x)))
        atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop (by unfold chenULo; norm_num) Real.tendsto_log_atTop))
    have h6 : Tendsto (fun x : ℝ =>
        (20000 : ℝ) * (2 + 12 * ((chenTHi - chenTLo) / 20000)) * (C_b / (chenTLo * Real.log x)))
        atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop (by unfold chenTLo; norm_num) Real.tendsto_log_atTop))
    have h7 : Tendsto (fun x : ℝ => C_m / ((1 / 8 - 1 / 1000000 : ℝ) * Real.log x)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num) Real.tendsto_log_atTop)
    filter_upwards [h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2500)),
      h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000)),
      h3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 2001 / 1000000)),
      h4,
      h5.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000)),
      h6.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000)),
      h7.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))] with
      x hx1 hx2 hx3 hx4 hx5 hx6 hx7
    exact ⟨hx1.le, hx2.le, hx3.le, hx4, hx5.le, hx6.le, hx7.le⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X1, hX1⟩ := hev
  let N_req : ℕ := max 1000000000 (9 * max N₀ (⌈X1⌉₊ + 1))
  refine ⟨N_req, le_max_left _ _, fun w hw_bal hw_ge => ?_⟩
  have hw_1e9 : 1000000000 ≤ CMGold.nrm w := le_trans (le_max_left _ _) hw_ge
  obtain ⟨hX_1e7, hX_le_Xt, hXt_mar, h7Xt, hnw_le_9X⟩ := boxWX_scale_bounds hw_1e9
  set X : ℕ := boxWX w
  set Xtilde : ℕ := boxWXtilde w
  set z : ℕ := ⌊(X : ℝ) ^ (1 / 8 : ℝ)⌋₊
  set z' : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
  set y : ℕ := ⌊((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ)⌋₊
  set D : ℝ := Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (1 : ℝ)
  have hX_ge_max : max N₀ (⌈X1⌉₊ + 1) ≤ X := by
    have h1 : 9 * max N₀ (⌈X1⌉₊ + 1) ≤ CMGold.nrm w :=
      le_trans (le_max_right 1000000000 _) hw_ge
    omega
  have hp := hpar X Xtilde (le_trans (le_max_left _ _) hX_ge_max) hX_le_Xt hXt_mar
    z z' y D rfl rfl rfl rfl
  rcases hp with ⟨hz10, _, _, _, _, _, _, _, hy_le_XTHi,
    hXtTLo_le_z, hy_le_XtTHi, hXtULo_le_y, hExp2, h2_le_XTLo, h2_le_XtULo, _, _, _, _, _, _,
    _, _, _, _, hlogz_ge, _, _, _, _, hsqrt_q⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 2) hExp2
  have hXt_ge_X : (X : ℝ) ≤ (Xtilde : ℝ) := by exact_mod_cast hX_le_Xt
  have hNw_ge_Xt : (Xtilde : ℝ) ≤ (CMGold.nrm w : ℝ) := by exact_mod_cast (show Xtilde ≤ CMGold.nrm w by omega)
  have hXt_pos : (0 : ℝ) < (Xtilde : ℝ) := lt_of_lt_of_le hX_pos hXt_ge_X
  have hNw_pos : (0 : ℝ) < (CMGold.nrm w : ℝ) := lt_of_lt_of_le hXt_pos hNw_ge_Xt
  have hExp2_Xt : Real.exp 2 ≤ (Xtilde : ℝ) := hExp2.trans hXt_ge_X
  have hlogX_pos : 0 < Real.log (X : ℝ) := by
    have := Real.log_le_log (Real.exp_pos 2) hExp2; rw [Real.log_exp] at this; linarith only [this]
  have hlogXt_ge : Real.log (X : ℝ) ≤ Real.log (Xtilde : ℝ) := Real.log_le_log hX_pos hXt_ge_X
  have hlogXt_pos : 0 < Real.log (Xtilde : ℝ) := lt_of_lt_of_le hlogX_pos hlogXt_ge
  have hlogNw_ge : Real.log (Xtilde : ℝ) ≤ Real.log (CMGold.nrm w : ℝ) :=
    Real.log_le_log hXt_pos hNw_ge_Xt
  have hlogNw_pos : 0 < Real.log (CMGold.nrm w : ℝ) := lt_of_lt_of_le hlogXt_pos hlogNw_ge
  have hX_ge_X1 : X1 ≤ (X : ℝ) := by
    have h1 : X1 ≤ (⌈X1⌉₊ : ℝ) := Nat.le_ceil X1
    have h2 : (⌈X1⌉₊ : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast (by have := le_trans (le_max_right N₀ _) hX_ge_max; omega : ⌈X1⌉₊ ≤ X)
    linarith only [h1, h2]
  obtain ⟨hres_in_err, hbox_X_err, hlog8_err, h16_X14, hbuck_in_err, hbuck_out_err, hCm_err⟩ :=
    hX1 (X : ℝ) hX_ge_X1
  -- Step 1: Combinatorial surjection onto chenPairs w z y
  have hcomb_nat : (chenPairs w z y).card ≤
      ∑ q₁ ∈ kPrimeAnnulus z y,
        ∑ q₂ ∈ kPrimeAnnulus y (⌊Real.sqrt ((Xtilde : ℝ) / (CMGold.nrm q₁ : ℝ))⌋₊ + 1),
          (rescaledBoxWPrimes w (primary (q₁ * q₂))).card := by
    set T_src := (kPrimeAnnulus z y).sigma fun q₁ =>
      (kPrimeAnnulus y (⌊Real.sqrt ((Xtilde : ℝ) / (CMGold.nrm q₁ : ℝ))⌋₊ + 1)).sigma fun q₂ =>
        rescaledBoxWPrimes w (primary (q₁ * q₂))
    have hcard_T : T_src.card = ∑ q₁ ∈ kPrimeAnnulus z y,
        ∑ q₂ ∈ kPrimeAnnulus y (⌊Real.sqrt ((Xtilde : ℝ) / (CMGold.nrm q₁ : ℝ))⌋₊ + 1),
          (rescaledBoxWPrimes w (primary (q₁ * q₂))).card := by
      simp only [T_src, Finset.card_sigma]
    rw [← hcard_T]
    refine Finset.card_le_card_of_surjOn
      (fun s => (primary (s.2.1 * s.2.2), primary (s.1 * s.2.1) * s.2.2)) ?_
    rintro ⟨m', n'⟩ ht
    simp only [Finset.mem_coe, chenPairs, Finset.mem_filter, Finset.mem_product] at ht
    rcases ht with ⟨⟨_, hn'_box⟩,
      ⟨_, q₂, q₃, hq₂_pp, hq₃_pp, hq₂_ge, hq₂₃, hm_eq⟩, k, hk_prime, hk_ge, hk_lt, hn'_eq⟩
    set q₁ := primary k
    have hq₁_pp : IsPrimaryPrime q₁ := isPrimaryPrime_primary hk_prime
    have hq₁_nrm : CMGold.nrm q₁ = CMGold.nrm k := nrm_primary k
    set d := primary (q₁ * q₂)
    have hd_p : IsPrimary d :=
      isPrimary_primary (mul_ne_zero (isPrimary_ne_zero hq₁_pp.1) (isPrimary_ne_zero hq₂_pp.1))
    have hass_dn : Associated (d * q₃) n' := by
      have h1 : Associated (d * q₃) ((q₁ * q₂) * q₃) :=
        (primary_associated (q₁ * q₂)).mul_right q₃
      have h2 : Associated ((q₁ * q₂) * q₃) ((k * q₂) * q₃) :=
        ((primary_associated k).mul_right q₂).mul_right q₃
      have h3 : (k * q₂) * q₃ = (q₂ * q₃) * k := by ring
      have h4 : Associated ((q₂ * q₃) * k) (m' * k) := by
        rw [hm_eq]; exact (primary_associated (q₂ * q₃)).symm.mul_right k
      rw [hn'_eq]
      exact h1.trans (h2.trans (h3 ▸ h4))
    rcases hass_dn with ⟨u, hu⟩
    let q₃' : 𝓞 K7 := q₃ * (u : 𝓞 K7)
    have hdq₃' : d * q₃' = n' := by dsimp only [q₃']; rw [← mul_assoc]; exact hu
    have hass_q₃' : Associated q₃ q₃' := ⟨u, rfl⟩
    have hq₃'_prime : Prime q₃' := hass_q₃'.prime hq₃_pp.2
    have hq₃'_mem : q₃' ∈ rescaledBoxWPrimes w d :=
      Finset.mem_filter.2
        ⟨(mem_rescaledBoxW_iff (realVal_pos_of_isPrimary hd_p)).2 (hdq₃' ▸ hn'_box), hq₃'_prime⟩
    have hn'_le : CMGold.nrm n' ≤ Xtilde := (boxW_nrm_bounds hw_bal.1 hn'_box).2
    have hprod_le : CMGold.nrm q₂ * CMGold.nrm q₃ * CMGold.nrm q₁ ≤ Xtilde := by
      have hn'_nrm : CMGold.nrm n' = CMGold.nrm q₂ * CMGold.nrm q₃ * CMGold.nrm q₁ := by
        rw [hn'_eq, CMGold.nrm_mul, hm_eq, nrm_primary, CMGold.nrm_mul, hq₁_nrm]
      linarith only [hn'_le, hn'_nrm]
    have hq₁_pos : 0 < CMGold.nrm q₁ := by omega
    have hq₂_sq : CMGold.nrm q₂ ^ 2 * CMGold.nrm q₁ ≤ Xtilde := by
      calc CMGold.nrm q₂ ^ 2 * CMGold.nrm q₁ = CMGold.nrm q₂ * CMGold.nrm q₂ * CMGold.nrm q₁ := by ring
        _ ≤ CMGold.nrm q₂ * CMGold.nrm q₃ * CMGold.nrm q₁ :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq₂₃)
        _ ≤ Xtilde := hprod_le
    have hq₂_le_sqrt : CMGold.nrm q₂ ≤ ⌊Real.sqrt ((Xtilde : ℝ) / (CMGold.nrm q₁ : ℝ))⌋₊ := by
      refine Nat.le_floor ?_
      rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity), le_div_iff₀ (by exact_mod_cast hq₁_pos)]
      exact_mod_cast hq₂_sq
    refine ⟨⟨q₁, ⟨q₂, q₃'⟩⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, T_src, Finset.mem_sigma, mem_kPrimeAnnulus]
      exact ⟨⟨hq₁_pp, hq₁_nrm ▸ hk_ge, hq₁_nrm ▸ hk_lt⟩, ⟨hq₂_pp, hq₂_ge, by omega⟩, hq₃'_mem⟩
    · refine Prod.ext ?_ hdq₃'
      dsimp only [q₃']
      rw [show q₂ * (q₃ * (u : 𝓞 K7)) = (u : 𝓞 K7) * (q₂ * q₃) by ring,
        primary_mul_unit u.isUnit, ← hm_eq]
  have hcomb_r : ((chenPairs w z y).card : ℝ) ≤
      ∑ q₁ ∈ kPrimeAnnulus z y,
        ∑ q₂ ∈ kPrimeAnnulus y (⌊Real.sqrt ((Xtilde : ℝ) / (CMGold.nrm q₁ : ℝ))⌋₊ + 1),
          ((rescaledBoxWPrimes w (primary (q₁ * q₂))).card : ℝ) := by
    exact_mod_cast hcomb_nat
  -- Step 2: Bound inner sum over q₂ via chen_bilin_inner_bound
  have hinner : ∀ q₁ ∈ kPrimeAnnulus z y,
      ∑ q₂ ∈ kPrimeAnnulus y (⌊Real.sqrt ((Xtilde : ℝ) / (CMGold.nrm q₁ : ℝ))⌋₊ + 1),
          ((rescaledBoxWPrimes w (primary (q₁ * q₂))).card : ℝ) ≤
      (1 + 1 / 2500) * (boxWMain w / Real.log (Xtilde : ℝ)) *
        ((1 / (CMGold.nrm q₁ : ℝ)) *
          (chenOuterFn (Real.log (CMGold.nrm q₁ : ℝ) / Real.log (Xtilde : ℝ)) + 1 / 1000)) :=
    fun q₁ hq₁ => chen_bilin_inner_bound hw_bal.1 hCres (fun hd h2 => hres_up hw_bal hd h2)
      hCb hbuck hz10 hX_le_Xt (by omega) hExp2 hy_le_XTHi hXtTLo_le_z hy_le_XtTHi
      hXtULo_le_y h2_le_XtULo h16_X14 hres_in_err hbuck_in_err hsqrt_q hq₁
  -- Step 3: Sum over q₁ ∈ kPrimeAnnulus z y and apply sum_kPrimeAnnulus_comp_le to chenOuterFn
  have hsum_outer := hcomb_r.trans (Finset.sum_le_sum hinner)
  rw [← Finset.mul_sum] at hsum_outer
  have hsplit_q₁ : ∑ q₁ ∈ kPrimeAnnulus z y, (1 / (CMGold.nrm q₁ : ℝ)) *
        (chenOuterFn (Real.log (CMGold.nrm q₁ : ℝ) / Real.log (Xtilde : ℝ)) + 1 / 1000) =
      (∑ q₁ ∈ kPrimeAnnulus z y,
        (1 / (CMGold.nrm q₁ : ℝ)) * chenOuterFn (Real.log (CMGold.nrm q₁ : ℝ) / Real.log (Xtilde : ℝ))) +
      (1 / 1000 : ℝ) * ∑ q₁ ∈ kPrimeAnnulus z y, (1 : ℝ) / (CMGold.nrm q₁ : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hsplit_q₁] at hsum_outer
  have hbuck_out := hbuck (Xtilde : ℝ) chenTLo chenTHi 2 12 20000 z y hExp2_Xt
    (by unfold chenTLo; norm_num) (by unfold chenTLo chenTHi; norm_num)
    (h2_le_XTLo.trans (Real.rpow_le_rpow hX_pos.le hXt_ge_X (by unfold chenTLo; norm_num)))
    hXtTLo_le_z hy_le_XtTHi (by norm_num) (by norm_num) (by norm_num) chenOuterFn
    (fun t ht => by
      unfold chenOuterFn
      have h1 : 1 ≤ (1 - t - chenULo) / chenULo := by unfold chenULo chenTHi at *; linarith only [ht.2]
      have h2 : (1 - t - chenULo) / chenULo ≤ 2 := by unfold chenULo chenTLo at *; linarith only [ht.1]
      have h1mt : 1 / 2 ≤ 1 - t := by unfold chenTHi at ht; linarith only [ht.2]
      have hlog_le : Real.log ((1 - t - chenULo) / chenULo) ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (by linarith only [h1] : 0 < (1 - t - chenULo) / chenULo)
        linarith only [h, h2]
      exact ⟨div_nonneg (Real.log_nonneg h1) (by linarith only [h1mt]),
        by rw [div_le_iff₀ (by linarith only [h1mt])]; linarith only [hlog_le, h1mt]⟩)
    (fun x hx y' hy' => by
      have hlip_le : ∀ a b : ℝ, a ∈ Set.Icc chenTLo chenTHi → b ∈ Set.Icc chenTLo chenTHi → a ≤ b →
          |chenOuterFn a - chenOuterFn b| ≤ 12 * (b - a) := by
        intro a b ha hb hab
        unfold chenOuterFn
        set Aa := (1 - a - chenULo) / chenULo
        set Ab := (1 - b - chenULo) / chenULo
        have hAb1 : 1 ≤ Ab := by dsimp only [Ab]; unfold chenULo chenTHi at *; linarith only [hb.2]
        have hAb2 : Ab ≤ 2 := by dsimp only [Ab]; unfold chenULo chenTLo at *; linarith only [hb.1]
        have hAa_ge : Ab ≤ Aa := by dsimp only [Aa, Ab]; unfold chenULo; linarith only [hab]
        have h1ma : 1 / 2 ≤ 1 - a := by unfold chenTHi at ha; linarith only [ha.2]
        have h1mb : 1 / 2 ≤ 1 - b := by unfold chenTHi at hb; linarith only [hb.2]
        have hlog_diff : |Real.log Aa - Real.log Ab| ≤ 4 * (b - a) := by
          have hAa_pos : 0 < Aa := by linarith only [hAb1, hAa_ge]
          have hAb_pos : 0 < Ab := by linarith only [hAb1]
          rw [abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hAb_pos hAa_ge)),
            ← Real.log_div hAa_pos.ne' hAb_pos.ne']
          have h1 := Real.log_le_sub_one_of_pos (div_pos hAa_pos hAb_pos)
          have h2 : Aa / Ab - 1 = (Aa - Ab) / Ab := by field_simp [hAb_pos.ne']
          have h3 : (Aa - Ab) / Ab ≤ Aa - Ab := div_le_self (by linarith only [hAa_ge]) hAb1
          have h4 : Aa - Ab = (b - a) / chenULo := by dsimp only [Aa, Ab]; ring
          have h5 : (b - a) / chenULo ≤ 4 * (b - a) := by unfold chenULo; linarith only [hab]
          linarith only [h1, h2, h3, h4, h5]
        have hlogAb_le : |Real.log Ab| ≤ 1 := by
          rw [abs_of_nonneg (Real.log_nonneg hAb1)]
          have := Real.log_le_sub_one_of_pos (by linarith only [hAb1] : 0 < Ab)
          linarith only [this, hAb2]
        have hinv_diff : |1 / (1 - a) - 1 / (1 - b)| ≤ 4 * (b - a) := by
          have h1 : 1 / (1 - a) - 1 / (1 - b) = -(b - a) / ((1 - a) * (1 - b)) := by
            field_simp [(show 1 - a ≠ 0 by linarith only [h1ma]),
              (show 1 - b ≠ 0 by linarith only [h1mb])]; ring
          rw [h1, abs_div, abs_neg, abs_of_nonneg (sub_nonneg.2 hab),
            abs_of_pos (show 0 < (1 - a) * (1 - b) by nlinarith only [h1ma, h1mb]),
            div_le_iff₀ (show 0 < (1 - a) * (1 - b) by nlinarith only [h1ma, h1mb])]
          have hprod : (1 / 4 : ℝ) ≤ (1 - a) * (1 - b) := by nlinarith only [h1ma, h1mb]
          nlinarith only [hprod, hab]
        have hsplit : Real.log Aa / (1 - a) - Real.log Ab / (1 - b) =
            (Real.log Aa - Real.log Ab) / (1 - a) + Real.log Ab * (1 / (1 - a) - 1 / (1 - b)) := by ring
        rw [hsplit]
        have htri := abs_add_le ((Real.log Aa - Real.log Ab) / (1 - a))
          (Real.log Ab * (1 / (1 - a) - 1 / (1 - b)))
        rw [abs_div, abs_of_pos (show 0 < 1 - a by linarith only [h1ma]), abs_mul] at htri
        have ht1 : |Real.log Aa - Real.log Ab| / (1 - a) ≤ 8 * (b - a) := by
          rw [div_le_iff₀ (by linarith only [h1ma])]; nlinarith only [hlog_diff, h1ma, hab]
        have ht2 : |Real.log Ab| * |1 / (1 - a) - 1 / (1 - b)| ≤ 4 * (b - a) := by
          have := mul_le_mul hlogAb_le hinv_diff (abs_nonneg _) (by norm_num); linarith only [this]
        linarith only [htri, ht1, ht2]
      rcases le_total x y' with hxy | hyx
      · rw [abs_sub_comm x y', abs_of_nonneg (sub_nonneg.2 hxy)]; exact hlip_le x y' hx hy' hxy
      · rw [abs_sub_comm (chenOuterFn x), abs_of_nonneg (sub_nonneg.2 hyx)]; exact hlip_le y' x hy' hx hyx)
  simp only [Nat.cast_ofNat] at hbuck_out
  have hlog_ra : Real.log (chenTHi / chenTLo) ≤ 1 := by
    have hexp : chenTHi / chenTLo ≤ Real.exp 1 := by
      unfold chenTHi chenTLo; have := Real.exp_one_gt_d9; linarith only [this]
    have h := Real.log_le_log (by unfold chenTHi chenTLo; norm_num) hexp; rwa [Real.log_exp] at h
  have hdisc_out : 2 * 12 * ((chenTHi - chenTLo) / (20000 : ℝ)) * Real.log (chenTHi / chenTLo) ≤
      3 / 10000 := by
    have h1 : 2 * 12 * ((chenTHi - chenTLo) / (20000 : ℝ)) ≤ 3 / 10000 := by
      unfold chenTLo chenTHi; norm_num
    have hnn : 0 ≤ 2 * 12 * ((chenTHi - chenTLo) / (20000 : ℝ)) := by
      unfold chenTLo chenTHi; norm_num
    have h2 := mul_le_mul_of_nonneg_left hlog_ra hnn; linarith only [h1, h2]
  have hmert_out : (20000 : ℝ) * (2 + 12 * ((chenTHi - chenTLo) / (20000 : ℝ))) *
      (C_b / (chenTLo * Real.log (Xtilde : ℝ))) ≤ 1 / 10000 := by
    have h1 : C_b / (chenTLo * Real.log (Xtilde : ℝ)) ≤ C_b / (chenTLo * Real.log (X : ℝ)) :=
      div_le_div_of_nonneg_left (by linarith only [hCb]) (mul_pos (by unfold chenTLo; norm_num) hlogX_pos)
        (mul_le_mul_of_nonneg_left hlogXt_ge (by unfold chenTLo; norm_num))
    exact (mul_le_mul_of_nonneg_left h1 (by unfold chenTLo chenTHi; norm_num)).trans hbuck_out_err
  have hinv_q₁ : ∑ q₁ ∈ kPrimeAnnulus z y, (1 : ℝ) / (CMGold.nrm q₁ : ℝ) ≤ 2 := by
    have hm := (abs_le.1 (hmert z y (by omega) (by omega))).2
    have hlogz_pos : 0 < Real.log (z : ℝ) := by linarith only [hlogz_ge, hlogX_pos]
    have hlogy_le : Real.log (y : ℝ) ≤ chenTHi * Real.log (X : ℝ) := by
      have h := Real.log_le_log (by exact_mod_cast (by omega : 0 < y)) hy_le_XTHi
      rwa [Real.log_rpow hX_pos] at h
    have hratio : Real.log (y : ℝ) / Real.log (z : ℝ) ≤ 3 := by
      rw [div_le_iff₀ hlogz_pos]; unfold chenTHi at hlogy_le; nlinarith only [hlogy_le, hlogz_ge, hlogX_pos]
    have hlog3 : Real.log (Real.log (y : ℝ) / Real.log (z : ℝ)) ≤ 3 / 2 := by
      have h1 : Real.log (Real.log (y : ℝ) / Real.log (z : ℝ)) ≤ Real.log 3 :=
        Real.log_le_log (div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < y))) hlogz_pos) hratio
      have h2 : (3 : ℝ) ≤ Real.exp (3 / 2 : ℝ) := by
        have h := Real.sum_le_exp_of_nonneg (x := (3 / 2 : ℝ)) (by norm_num) 4
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
        norm_num at h; linarith only [h]
      have h3 := Real.log_le_log (by norm_num) h2
      rw [Real.log_exp] at h3; linarith only [h1, h3]
    have hCm_le : C_m / Real.log (z : ℝ) ≤ 1 / 10 :=
      (div_le_div_of_nonneg_left hCm.le (by linarith only [hlogX_pos]) hlogz_ge).trans hCm_err
    linarith only [hm, hlog3, hCm_le]
  -- Step 4: Compare boxWMain w / log Xtilde to ((boxWPrimes w).card : ℝ) * (1002001 / 1000000)
  have hmain_pos : 0 < boxWMain w := boxWMain_pos hw_bal.1
  have hcbox_pos : 0 < boxWCoeff := boxWCoeff_pos
  have hbox_ge : (1 - 1 / 10000) * (boxWMain w / Real.log (CMGold.nrm w : ℝ)) ≤
      ((boxWPrimes w).card : ℝ) := by
    have h1 := (abs_le.1 (hbox_asymp hw_bal (by omega))).1
    have h2 : C_box * (CMGold.nrm w : ℝ) / (Real.log (CMGold.nrm w : ℝ)) ^ 2 =
        ((C_box / boxWCoeff) / Real.log (CMGold.nrm w : ℝ)) *
          (boxWMain w / Real.log (CMGold.nrm w : ℝ)) := by
      rw [boxWMain_eq_boxWCoeff w]
      field_simp [hcbox_pos.ne', hlogNw_pos.ne']
    have h3 : (C_box / boxWCoeff) / Real.log (CMGold.nrm w : ℝ) ≤ 1 / 10000 :=
      (div_le_div_of_nonneg_left (div_nonneg hCbox.le hcbox_pos.le) hlogX_pos
        (hlogXt_ge.trans hlogNw_ge)).trans hbox_X_err
    have h4 := mul_le_mul_of_nonneg_right h3 (div_nonneg hmain_pos.le hlogNw_pos.le)
    linarith only [h1, h2, h4]
  have hXt_div_le : boxWMain w / Real.log (Xtilde : ℝ) ≤
      (1002001 / 1000000 : ℝ) * (1 / (1 - 1 / 10000)) * ((boxWPrimes w).card : ℝ) := by
    have hlog9_le8 : Real.log (9 : ℝ) ≤ 8 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)
      linarith only [h]
    have hNw_le_9Xt : (CMGold.nrm w : ℝ) ≤ 9 * (Xtilde : ℝ) := by
      exact_mod_cast (show CMGold.nrm w ≤ 9 * Xtilde by omega)
    have hlogNw_le : Real.log (CMGold.nrm w : ℝ) ≤ Real.log (9 : ℝ) + Real.log (Xtilde : ℝ) := by
      have h := Real.log_le_log hNw_pos hNw_le_9Xt
      rwa [Real.log_mul (by norm_num) hXt_pos.ne'] at h
    have hlog8_Xt : 8 ≤ (2001 / 1000000 : ℝ) * Real.log (Xtilde : ℝ) := by
      have h := (div_le_iff₀ hlogX_pos).1 hlog8_err
      nlinarith only [h, hlogXt_ge]
    have hlog_mar : Real.log (CMGold.nrm w : ℝ) ≤
        (1002001 / 1000000 : ℝ) * Real.log (Xtilde : ℝ) := by
      linarith only [hlogNw_le, hlog9_le8, hlog8_Xt]
    have h1 : boxWMain w / Real.log (Xtilde : ℝ) ≤
        (1002001 / 1000000 : ℝ) * (boxWMain w / Real.log (CMGold.nrm w : ℝ)) := by
      rw [div_le_iff₀ hlogXt_pos]
      have hmul := mul_le_mul_of_nonneg_left hlog_mar (div_nonneg hmain_pos.le hlogNw_pos.le)
      have hcancel : (boxWMain w / Real.log (CMGold.nrm w : ℝ)) * Real.log (CMGold.nrm w : ℝ) =
          boxWMain w := div_mul_cancel₀ _ hlogNw_pos.ne'
      linarith only [hmul, hcancel]
    nlinarith only [h1, hbox_ge]
  have hI_chen_le1 : ∫ t in chenTLo..chenTHi, chenOuterFn t / t ≤ 1 := chen_outer_integral_le_one
  have hI_chen_nn : 0 ≤ ∫ t in chenTLo..chenTHi, chenOuterFn t / t := by
    refine intervalIntegral.integral_nonneg (by unfold chenTLo chenTHi; norm_num) fun t ht => ?_
    unfold chenOuterFn
    have h1 : 1 ≤ (1 - t - chenULo) / chenULo := by unfold chenULo chenTHi at *; linarith only [ht.2]
    have h1mt : 0 < 1 - t := by unfold chenTHi at ht; linarith only [ht.2]
    have ht_pos : 0 < t := by unfold chenTLo at ht; linarith only [ht.1]
    exact div_nonneg (div_nonneg (Real.log_nonneg h1) h1mt.le) ht_pos.le
  have houter_bd : (∑ q₁ ∈ kPrimeAnnulus z y,
        (1 / (CMGold.nrm q₁ : ℝ)) * chenOuterFn (Real.log (CMGold.nrm q₁ : ℝ) / Real.log (Xtilde : ℝ))) +
      (1 / 1000 : ℝ) * ∑ q₁ ∈ kPrimeAnnulus z y, (1 : ℝ) / (CMGold.nrm q₁ : ℝ) ≤
      (∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 24 / 10000 := by
    linarith only [hbuck_out, hdisc_out, hmert_out, hinv_q₁]
  have h1 := hsum_outer.trans
    (mul_le_mul_of_nonneg_left houter_bd (mul_nonneg (by norm_num) (div_nonneg hmain_pos.le hlogXt_pos.le)))
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hXt_div_le (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2500))
    (by linarith only [hI_chen_nn] : 0 ≤ (∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 24 / 10000)
  have hrew : (1 + 1 / 2500) *
      ((1002001 / 1000000 : ℝ) * (1 / (1 - 1 / 10000)) * ((boxWPrimes w).card : ℝ)) *
      ((∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 24 / 10000) =
    ((boxWPrimes w).card : ℝ) * (1002001 / 1000000 : ℝ) *
      (((1 + 1 / 2500) / (1 - 1 / 10000)) *
        ((∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 24 / 10000)) := by ring
  have hcoef : ((1 + 1 / 2500 : ℝ) / (1 - 1 / 10000)) *
      ((∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 24 / 10000) ≤
      (∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 4 / 1000 := by
    nlinarith only [hI_chen_le1, hI_chen_nn]
  have h3 := mul_le_mul_of_nonneg_left hcoef
    (mul_nonneg (Nat.cast_nonneg (boxWPrimes w).card) (by norm_num : (0 : ℝ) ≤ 1002001 / 1000000))
  exact h1.trans (h2.trans (hrew.trans_le h3))

/-- Term 3 upper bound on `chenPairs w z y`. -/
lemma chen_term3_upper (hbv2 : BVChenBilinearProp) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∃ N : ℕ, 1000000000 ≤ N ∧ ∀ w : 𝓞 K7,
      IsBalancedTP w → N ≤ CMGold.nrm w →
      let X : ℕ := boxWX w
      let z : ℕ := ⌊(X : ℝ) ^ (1 / 8 : ℝ)⌋₊
      let z' : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
      let y : ℕ := ⌊((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ)⌋₊
      let S3 := ((chenPairs w z y).filter
        (fun t => ∀ r ∈ chenSiftPrimes w z', ¬ r ∣ w - t.2)).card
      (1 / 2 : ℝ) * (S3 : ℝ) ≤
        ((boxWPrimes w).card : ℝ) * chenV w z *
          ((sieveConst / 8) *
            ((1002001 / 1000000 : ℝ) * (∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 6 / 1000)) +
        C₃ * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ) := by
  obtain ⟨Cs, hCs, hsieve⟩ := shanks_linear_sieve_upper
  obtain ⟨B_bv, C_bv, hBbv, hCbv, hbv⟩ := hbv2 20 (by norm_num)
  obtain ⟨_, _, N_V, _, hVbds⟩ := chen_V_bounds
  obtain ⟨N_tot, _, htot_bd⟩ := chen_bilin_total_upper
  let B₃ : ℝ := B_bv + 10
  have hB₃ : 1 ≤ B₃ := by dsimp only [B₃]; linarith only [hBbv]
  obtain ⟨N₀, _, hpar⟩ := chen_param_asymptotics B₃ hB₃
  have hev : ∀ᶠ x : ℝ in atTop,
      (2 : ℝ) ^ B_bv ≤ (Real.log x) ^ (10 : ℝ) ∧
      3 * Cs * (Real.log x / 8) ^ (-(1 / 10 : ℝ)) ≤ 1 / 10000 := by
    have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ (10 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 10)).comp Real.tendsto_log_atTop
    have h2 : Tendsto (fun x : ℝ => 3 * Cs * (Real.log x / 8) ^ (-(1 / 10 : ℝ))) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
        (Real.tendsto_log_atTop.atTop_div_const (by norm_num)))
    filter_upwards [h1.eventually (eventually_ge_atTop ((2 : ℝ) ^ B_bv)),
      h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000))] with x hx1 hx2
    exact ⟨hx1, hx2.le⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X1, hX1⟩ := hev
  let N_req : ℕ := max (max 1000000000 N_V) (max N_tot (9 * max N₀ (⌈X1⌉₊ + 1)))
  refine ⟨9 * C_bv / 2, by positivity, N_req,
    le_trans (le_max_left _ _) (le_max_left _ _), fun w hw_bal hw_ge => ?_⟩
  have hw_1e9 : 1000000000 ≤ CMGold.nrm w :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hw_ge
  have hw_NV : N_V ≤ CMGold.nrm w :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hw_ge
  have hw_Ntot : N_tot ≤ CMGold.nrm w :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hw_ge
  obtain ⟨hX_1e7, hX_le_Xt, hXt_mar, h7Xt, hnw_le_9X⟩ := boxWX_scale_bounds hw_1e9
  set X : ℕ := boxWX w
  set Xtilde : ℕ := boxWXtilde w
  set z : ℕ := ⌊(X : ℝ) ^ (1 / 8 : ℝ)⌋₊
  set z' : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
  set y : ℕ := ⌊((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ)⌋₊
  set D : ℝ := Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ B₃
  have hX_ge_max : max N₀ (⌈X1⌉₊ + 1) ≤ X := by
    have h1 : 9 * max N₀ (⌈X1⌉₊ + 1) ≤ CMGold.nrm w :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hw_ge
    omega
  have hp := hpar X Xtilde (le_trans (le_max_left _ _) hX_ge_max) hX_le_Xt hXt_mar
    z z' y D rfl rfl rfl rfl
  rcases hp with ⟨hz10, hz_lt_z', hz'_lt_y, _, _, h9X10_le_z, hy_le_X910, _, _, _, _, _,
    hExp2, _, _, hD_ge1, _, _, hz'_le_D, _, _, _, _, hs2_ge, hs2_le, _, _, _, _, hlogDy, _⟩
  obtain ⟨hVz_pos, _, hVz'_le⟩ := hVbds w hw_NV
  have htot := htot_bd w hw_bal hw_Ntot
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 2) hExp2
  have hlogX_pos : 0 < Real.log (X : ℝ) := by
    have := Real.log_le_log (Real.exp_pos 2) hExp2; rw [Real.log_exp] at this; linarith only [this]
  have hw0 : w ≠ 0 := (nrm_pos_iff w).1 (by omega)
  have hX_ge_X1 : X1 ≤ (X : ℝ) := by
    have h1 : X1 ≤ (⌈X1⌉₊ : ℝ) := Nat.le_ceil X1
    have h2 : (⌈X1⌉₊ : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast (by have := le_trans (le_max_right N₀ _) hX_ge_max; omega : ⌈X1⌉₊ ≤ X)
    linarith only [h1, h2]
  obtain ⟨h2B_le, hCs_small⟩ := hX1 (X : ℝ) hX_ge_X1
  obtain ⟨hQ_le_bv, herr_tr⟩ := bv_scale_transfer hBbv hCbv.le (by omega) (by omega) hnw_le_9X rfl h2B_le
  have hup := hsieve (chenPairs w z y) (fun t => w - t.2) (chenSiftPrimes w z')
    ((chenPairs w z y).card : ℝ) D (z' : ℝ)
    (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 2 ≤ z')) hz'_le_D
    (fun p hp => by
      rcases (mem_chenSiftPrimes (by omega)).1 hp with ⟨hpp, hlt, _⟩
      exact ⟨hpp, nrm_prime_ge_three hpp.2, by exact_mod_cast hlt.le⟩)
  have hNw10_le_z : (CMGold.nrm w : ℝ) ^ (1 / 10 : ℝ) ≤ (z : ℝ) :=
    (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast hnw_le_9X : (CMGold.nrm w : ℝ) ≤ 9 * (X : ℝ)) (by norm_num)).trans h9X10_le_z
  have hy_le_Nw910 : (y : ℝ) ≤ (CMGold.nrm w : ℝ) ^ (9 / 10 : ℝ) :=
    hy_le_X910.trans (Real.rpow_le_rpow hX_pos.le
      (by exact_mod_cast (show X ≤ CMGold.nrm w by omega)) (by norm_num))
  have hrem_le : ∑ d ∈ (kPrimaryBall ⌊D⌋₊).filter
        (fun d => kSquarefree d ∧ ∀ p ∈ kPrimeFactors d, p ∈ chenSiftPrimes w z'),
        |(((chenPairs w z y).filter (fun t => d ∣ w - t.2)).card : ℝ) -
          ((chenPairs w z y).card : ℝ) / (kPhi d : ℝ)| ≤
      (9 * C_bv) * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ) := by
    have hsub : (kPrimaryBall ⌊D⌋₊).filter
          (fun d => kSquarefree d ∧ ∀ p ∈ kPrimeFactors d, p ∈ chenSiftPrimes w z') ⊆
        (kPrimaryBall ⌊D⌋₊).filter (fun d => IsCoprime w d) := fun d hd => by
      rcases Finset.mem_filter.1 hd with ⟨hdb, _, hpf⟩
      exact Finset.mem_filter.2 ⟨hdb, isCoprime_of_sift_factors hw0 (mem_kPrimaryBall.1 hdb).1 hpf⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _).trans
      ((hbv w hw_bal (by omega) ⌊D⌋₊ hD_ge1 hQ_le_bv z y hNw10_le_z hy_le_Nw910).trans herr_tr)
  set s₂ := Real.log D / Real.log (z' : ℝ)
  have hF2_le : sieveF s₂ + Cs * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s₂ ≤
      (sieveConst / 2) * (1 + 1 / 2000) := by
    have hF_eq : sieveF s₂ = sieveConst / s₂ :=
      sieveF_Icc_one_three (by linarith only [hs2_ge]) (by linarith only [hs2_le])
    have hF_bd : sieveF s₂ ≤ (sieveConst / 2) * (1 + 1 / 5000) := by
      rw [hF_eq, div_le_iff₀ (by linarith only [hs2_ge])]
      have hsc_pos : 0 < sieveConst := by linarith only [sieveConst_bounds.1]
      nlinarith only [hs2_ge, hsc_pos]
    have hD_ge_Dy : Real.log (X : ℝ) / 8 ≤ Real.log D := by
      have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 1 ≤ y)
      have hD_pos : 0 < D := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < z')) hz'_le_D
      exact hlogDy.trans (Real.log_le_log (div_pos hD_pos (by linarith only [hy1])) (div_le_self hD_pos.le hy1))
    have hH_le3 : sieveHPlus s₂ ≤ 3 := by
      unfold sieveHPlus; rw [ite_eq_left (by linarith only [hs2_le])]
      have hdiv : 3 / s₂ ≤ 3 := div_le_self (by norm_num) (by linarith only [hs2_ge])
      have he3 : Real.exp (-3) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
      nlinarith only [hdiv, he3, Real.exp_pos (-3 : ℝ)]
    have hrp : (Real.log D) ^ (-(1 / 10 : ℝ)) ≤ (Real.log (X : ℝ) / 8) ^ (-(1 / 10 : ℝ)) := by
      rw [Real.rpow_neg (by linarith only [hD_ge_Dy, hlogX_pos]), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) hD_ge_Dy (by norm_num))
    have herr_bd : Cs * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s₂ ≤ 1 / 10000 := by
      have h1 := mul_le_mul_of_nonneg_left hH_le3
        (mul_nonneg (by linarith only [hCs] : 0 ≤ Cs)
          (Real.rpow_nonneg (by linarith only [hD_ge_Dy, hlogX_pos] : 0 ≤ Real.log D) (-(1 / 10 : ℝ))))
      have h2 := mul_le_mul_of_nonneg_left hrp (by linarith only [hCs] : 0 ≤ Cs)
      linarith only [h1, h2, hCs_small]
    have hsc3 := sieveConst_bounds.1
    linarith only [hF_bd, herr_bd, hsc3]
  have hI_chen_le1 : ∫ t in chenTLo..chenTHi, chenOuterFn t / t ≤ 1 := chen_outer_integral_le_one
  have hI_chen_nn : 0 ≤ ∫ t in chenTLo..chenTHi, chenOuterFn t / t := by
    refine intervalIntegral.integral_nonneg (by unfold chenTLo chenTHi; norm_num) fun t ht => ?_
    unfold chenOuterFn
    have h1 : 1 ≤ (1 - t - chenULo) / chenULo := by unfold chenULo chenTHi at *; linarith only [ht.2]
    have h1mt : 0 < 1 - t := by unfold chenTHi at ht; linarith only [ht.2]
    have ht_pos : 0 < t := by unfold chenTLo at ht; linarith only [ht.1]
    exact div_nonneg (div_nonneg (Real.log_nonneg h1) h1mt.le) ht_pos.le
  have hVz'_nn : 0 ≤ chenV w z' := by
    unfold chenV
    refine Finset.prod_nonneg fun p hp => ?_
    rcases (mem_chenSiftPrimes (by omega)).1 hp with ⟨hpp, _, _⟩
    have h3 : (3 : ℝ) ≤ (CMGold.nrm p : ℝ) := by exact_mod_cast nrm_prime_ge_three hpp.2
    have h1 : 1 / ((CMGold.nrm p : ℝ) - 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [h3])
    linarith only [h1]
  have hmain_le : (1 / 2 : ℝ) * (((chenPairs w z y).card : ℝ) * chenV w z' *
        (sieveF s₂ + Cs * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s₂)) ≤
      ((boxWPrimes w).card : ℝ) * chenV w z *
        ((sieveConst / 8) *
          ((1002001 / 1000000 : ℝ) * (∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 6 / 1000)) := by
    have hprod_le := mul_le_mul (mul_le_mul htot hVz'_le hVz'_nn (by positivity)) hF2_le
      (by
        have hFnn : 0 ≤ sieveF s₂ := by
          rw [sieveF_Icc_one_three (by linarith only [hs2_ge]) (by linarith only [hs2_le])]
          exact div_nonneg (by linarith only [sieveConst_bounds.1]) (by linarith only [hs2_ge])
        have hEnn : 0 ≤ Cs * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s₂ :=
          mul_nonneg (mul_nonneg (by linarith only [hCs]) (Real.rpow_nonneg (by
            have : (1 : ℝ) ≤ D := le_trans (by exact_mod_cast (by omega : 1 ≤ z')) hz'_le_D
            exact Real.log_nonneg this) _)) (sieveHPlus_pos (by linarith only [hs2_ge])).le
        linarith only [hFnn, hEnn])
      (mul_nonneg (by positivity) (mul_nonneg (by norm_num) hVz_pos.le))
    have h1 := mul_le_mul_of_nonneg_left hprod_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hrew : (1 / 2 : ℝ) * (((boxWPrimes w).card : ℝ) * (1002001 / 1000000 : ℝ) *
        ((∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 4 / 1000) *
        ((1 / 2 + 1 / 5000 : ℝ) * chenV w z) * ((sieveConst / 2) * (1 + 1 / 2000))) =
      ((boxWPrimes w).card : ℝ) * chenV w z * ((sieveConst / 8) *
        ((1002001 / 1000000 : ℝ) * ((1 + 2 / 5000) * (1 + 1 / 2000)) *
          ((∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 4 / 1000))) := by ring
    rw [hrew] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
      (by linarith only [sieveConst_bounds.1] : 0 ≤ sieveConst / 8))
      (mul_nonneg (Nat.cast_nonneg _) hVz_pos.le))
    nlinarith only [hI_chen_le1, hI_chen_nn]
  change (1 / 2 : ℝ) * _ ≤ _
  change _ ≤ ((chenPairs w z y).card : ℝ) * chenV w z' *
        (sieveF s₂ + Cs * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s₂) +
      ∑ d ∈ (kPrimaryBall ⌊D⌋₊).filter
          (fun d => kSquarefree d ∧ ∀ p ∈ kPrimeFactors d, p ∈ chenSiftPrimes w z'),
        |(((chenPairs w z y).filter (fun t => d ∣ w - t.2)).card : ℝ) -
          ((chenPairs w z y).card : ℝ) / (kPhi d : ℝ)| at hup
  have hdiv2 : (1 / 2 : ℝ) * ((9 * C_bv) * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ)) =
      (9 * C_bv / 2) * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ) := by ring
  nlinarith only [hup, hmain_le, hrem_le, hdiv2]

/-! ### Part 4: Main Balanced Totally-Positive Chen Theorem on `boxW w` -/

set_option maxHeartbeats 800000 in
/-- For every balanced totally-positive `w : 𝓞 K7` of sufficiently large norm,
there exists a prime `p ∈ boxW w` such that `w - p` is prime or a product of two primes. -/
theorem balancedChen_of_bv (hbv1 : BVBoxWPrimeCountProp) (hbv2 : BVChenBilinearProp) :
    BalancedChen := by
  obtain ⟨c_M, hcM, N_V, _, hVbds⟩ := chen_V_bounds
  obtain ⟨C₁, hC₁, N₁, _, ht1⟩ := chen_term1_lower hbv1
  obtain ⟨C₂, hC₂, N₂, _, ht2⟩ := chen_term2_upper hbv1
  obtain ⟨C₃, hC₃, N₃, _, ht3⟩ := chen_term3_upper hbv2
  obtain ⟨C_box, hCbox, hbox_asymp⟩ := boxW_prime_asymp
  obtain ⟨N₀, _, hpar⟩ := chen_param_asymptotics 1 le_rfl
  have hcbox_pos : 0 < boxWCoeff := boxWCoeff_pos
  let c₀ : ℝ := (3 * c_M * boxWCoeff) / 100
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  let C_cong : ℝ := 500 * (1 + 1 / cmin7 ^ 2)
  let C_bad : ℝ := 4 + 72 * kBallConst + 2 * C_cong * kBallConst +
    36 * C_cong * kBallConst * cmax7 ^ 2
  have hCbad_pos : 0 < C_bad := by
    dsimp only [C_bad, C_cong]
    have h1 := kBallConst_pos
    have h2 := cmin7_pos
    have h3 := cmax7_pos
    positivity
  have hev : ∀ᶠ x : ℝ in atTop,
      (C_box / boxWCoeff) / Real.log x ≤ 1 / 2 ∧
      (C₁ + C₂ + C₃) / (Real.log x) ^ (18 : ℝ) < c₀ / 2 ∧
      C_bad * x ^ (7 / 8 : ℝ) < (c₀ / 2) * (x / (Real.log x) ^ 2) := by
    have h1 : Tendsto (fun x : ℝ => (C_box / boxWCoeff) / Real.log x) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h2 : Tendsto (fun x : ℝ => (C₁ + C₂ + C₃) / (Real.log x) ^ (18 : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 18)).comp Real.tendsto_log_atTop)
    have h3 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (2 : ℝ) ≤ x ^ (1 / 16 : ℝ) :=
      eventually_log_rpow_le_rpow 2 (1 / 16) (by norm_num)
    have h4 : ∀ᶠ x : ℝ in atTop, ((4 * C_bad) / c₀) * x ^ (7 / 8 : ℝ) ≤ x ^ (15 / 16 : ℝ) :=
      eventually_mul_rpow_le_rpow (by norm_num) _
    have h5 : ∀ᶠ x : ℝ in atTop, Real.exp 10 ≤ x := eventually_ge_atTop _
    filter_upwards [h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      h2.eventually (gt_mem_nhds (by positivity : 0 < c₀ / 2)), h3, h4, h5] with x hx1 hx2 hx3 hx4 hx5
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 10) hx5
    have hlog_pos : 0 < Real.log x := by
      have := Real.log_le_log (Real.exp_pos 10) hx5; rw [Real.log_exp] at this; linarith only [this]
    refine ⟨hx1.le, hx2, ?_⟩
    have hrhs_ge : (c₀ / 2) * x ^ (15 / 16 : ℝ) ≤ (c₀ / 2) * (x / (Real.log x) ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [le_div_iff₀ (sq_pos_of_pos hlog_pos)]
      rw [Real.rpow_two] at hx3
      have h1' := mul_le_mul_of_nonneg_left hx3 (Real.rpow_nonneg hx_pos.le (15 / 16 : ℝ))
      rw [← Real.rpow_add hx_pos, show (15 / 16 : ℝ) + 1 / 16 = 1 by norm_num, Real.rpow_one] at h1'
      exact h1'
    have h2bad : 2 * C_bad * x ^ (7 / 8 : ℝ) ≤ (c₀ / 2) * x ^ (15 / 16 : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hx4 (by positivity : 0 ≤ c₀ / 2)
      have hrew : (c₀ / 2) * (((4 * C_bad) / c₀) * x ^ (7 / 8 : ℝ)) = 2 * C_bad * x ^ (7 / 8 : ℝ) := by
        field_simp [hc₀.ne']; ring
      linarith only [h, hrew]
    have hpos_term : 0 < C_bad * x ^ (7 / 8 : ℝ) := mul_pos hCbad_pos (Real.rpow_pos_of_pos hx_pos _)
    linarith only [hrhs_ge, h2bad, hpos_term]
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X1, hX1⟩ := hev
  let N_all : ℕ := max (max (max 1000000000 N_V) (max N₁ N₂))
    (max N₃ (9 * max N₀ (⌈X1⌉₊ + 1)))
  refine ⟨N_all, fun w hw_tp hw_bal_bds hw_ge => ?_⟩
  have hw_bal : IsBalancedTP w := ⟨hw_tp, hw_bal_bds⟩
  have hw_1e9 : 1000000000 ≤ CMGold.nrm w :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hw_ge
  have hw_NV : N_V ≤ CMGold.nrm w :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hw_ge
  have hw_N1 : N₁ ≤ CMGold.nrm w :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hw_ge
  have hw_N2 : N₂ ≤ CMGold.nrm w :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hw_ge
  have hw_N3 : N₃ ≤ CMGold.nrm w :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hw_ge
  obtain ⟨hX_1e7, hX_le_Xt, hXt_mar, h7Xt, hnw_le_9X⟩ := boxWX_scale_bounds hw_1e9
  set X : ℕ := boxWX w
  set Xtilde : ℕ := boxWXtilde w
  set z : ℕ := ⌊(X : ℝ) ^ (1 / 8 : ℝ)⌋₊
  set z' : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
  set y : ℕ := ⌊((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ)⌋₊
  set D : ℝ := Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (1 : ℝ)
  have hX_ge_max : max N₀ (⌈X1⌉₊ + 1) ≤ X := by
    have h1 : 9 * max N₀ (⌈X1⌉₊ + 1) ≤ CMGold.nrm w :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hw_ge
    omega
  have hp := hpar X Xtilde (le_trans (le_max_left _ _) hX_ge_max) hX_le_Xt hXt_mar
    z z' y D rfl rfl rfl rfl
  rcases hp with ⟨hz10, hz_lt_z', hz'_lt_y, hy_lt_X, hXt_lt_y3, _, _, _, _, _, _, _,
    hExp2, _, _, _, _, _, _, _, _, _, _, _, _, hlogz_ge, hlogz_le, _, _, _, _⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 2) hExp2
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) :=
    le_trans (by have := Real.add_one_le_exp (2 : ℝ); linarith only [this]) hExp2
  have hlogX_pos : 0 < Real.log (X : ℝ) := by
    have := Real.log_le_log (Real.exp_pos 2) hExp2; rw [Real.log_exp] at this; linarith only [this]
  have hlogz_pos : 0 < Real.log (z : ℝ) := by linarith only [hlogz_ge, hlogX_pos]
  have hX_ge_X1 : X1 ≤ (X : ℝ) := by
    have h1 : X1 ≤ (⌈X1⌉₊ : ℝ) := Nat.le_ceil X1
    have h2 : (⌈X1⌉₊ : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast (by have := le_trans (le_max_right N₀ _) hX_ge_max; omega : ⌈X1⌉₊ ≤ X)
    linarith only [h1, h2]
  obtain ⟨hbox_err, hrem_small, hbad_small⟩ := hX1 (X : ℝ) hX_ge_X1
  -- 1. Weighted sieve combinatorial inequality
  have hineq := chen_weighted_sieve_ineq w z z' y hw_tp
    (by omega) hz_lt_z'.le (le_trans hz'_lt_y.le hy_lt_X.le) (le_trans hz_lt_z'.le hz'_lt_y.le) hXt_lt_y3
  set S1 := ((boxWPrimes w).filter (fun p => ∀ r ∈ chenSiftPrimes w z, ¬ r ∣ w - p)).card
  set Qw := (kPrimeAnnulus z y).filter (fun q => ¬ q ∣ w)
  set S2 := fun q => (((boxWPrimes w).filter (fun p => q ∣ w - p)).filter
    (fun p => ∀ r ∈ chenSiftPrimes w z, ¬ r ∣ w - p)).card
  set S3 := ((chenPairs w z y).filter (fun t => ∀ r ∈ chenSiftPrimes w z', ¬ r ∣ w - t.2)).card
  set P2 := ((boxWPrimes w).filter (fun p => IsShanksP2 (w - p))).card
  -- 2. Combine Term 1, Term 2, Term 3, and chen_integral_margin ≥ 1 / 50
  have hb1 := ht1 w hw_bal hw_N1
  have hb2 := ht2 w hw_bal hw_N2
  have hb3 := ht3 w hw_bal hw_N3
  obtain ⟨hVz_pos, hVz_low, _⟩ := hVbds w hw_NV
  have hmar := chen_integral_margin
  have hsieve_diff : ((boxWPrimes w).card : ℝ) * chenV w z * ((sieveConst / 8) * (1 / 100)) -
      (C₁ + C₂ + C₃) * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ) ≤
      (S1 : ℝ) - (1 / 2 : ℝ) * (∑ q ∈ Qw, (S2 q : ℝ)) - (1 / 2 : ℝ) * (S3 : ℝ) := by
    have hcoef_ge : ((boxWPrimes w).card : ℝ) * chenV w z * ((sieveConst / 8) * (1 / 100)) ≤
        ((boxWPrimes w).card : ℝ) * chenV w z *
          ((sieveConst / 8) * ((Real.log 9 - 1 / 1000) -
            (4 * (∫ t in chenTLo..chenTHi, (1 / (4 - 8 * t)) / t) + 3 / 1000) -
            ((1002001 / 1000000 : ℝ) * (∫ t in chenTLo..chenTHi, chenOuterFn t / t) + 6 / 1000))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
        (by linarith only [sieveConst_bounds.1] : 0 ≤ sieveConst / 8))
        (mul_nonneg (Nat.cast_nonneg _) hVz_pos.le)
      linarith only [hmar]
    have hrem_eq : C₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ) +
        C₂ * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ) +
        C₃ * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ) =
        (C₁ + C₂ + C₃) * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ) := by ring
    change _ - _ ≤ (S1 : ℝ) at hb1
    change (1 / 2 : ℝ) * (∑ q ∈ Qw, (S2 q : ℝ)) ≤ _ + _ at hb2
    change (1 / 2 : ℝ) * (S3 : ℝ) ≤ _ + _ at hb3
    linarith only [hb1, hb2, hb3, hcoef_ge, hrem_eq]
  -- 3. Lower bound main term ≥ c₀ * (X / (log X)^2)
  have hNw_pos : (0 : ℝ) < (CMGold.nrm w : ℝ) := by exact_mod_cast (by omega : 0 < CMGold.nrm w)
  have hlogNw_ge : Real.log (X : ℝ) ≤ Real.log (CMGold.nrm w : ℝ) :=
    Real.log_le_log hX_pos (by exact_mod_cast (show X ≤ CMGold.nrm w by omega))
  have hlogNw_pos : 0 < Real.log (CMGold.nrm w : ℝ) := lt_of_lt_of_le hlogX_pos hlogNw_ge
  have hlogNw_le : Real.log (CMGold.nrm w : ℝ) ≤ 2 * Real.log (X : ℝ) := by
    have hsq : (CMGold.nrm w : ℝ) ≤ (X : ℝ) ^ (2 : ℕ) := by
      have h9 : (9 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 9 ≤ X by omega)
      have hnw : (CMGold.nrm w : ℝ) ≤ 9 * (X : ℝ) := by exact_mod_cast hnw_le_9X
      nlinarith only [hnw, h9]
    have h := Real.log_le_log hNw_pos hsq
    rw [Real.log_pow] at h; push_cast at h; linarith only [h]
  have hbox_ge : boxWCoeff * ((X : ℝ) / Real.log (X : ℝ)) ≤ ((boxWPrimes w).card : ℝ) := by
    have hmain_pos : 0 < boxWMain w := boxWMain_pos hw_tp
    have h1 := (abs_le.1 (hbox_asymp hw_bal (by omega))).1
    have h2 : C_box * (CMGold.nrm w : ℝ) / (Real.log (CMGold.nrm w : ℝ)) ^ 2 =
        ((C_box / boxWCoeff) / Real.log (CMGold.nrm w : ℝ)) *
          (boxWMain w / Real.log (CMGold.nrm w : ℝ)) := by
      rw [boxWMain_eq_boxWCoeff w]; field_simp [hcbox_pos.ne', hlogNw_pos.ne']
    have h3 : (C_box / boxWCoeff) / Real.log (CMGold.nrm w : ℝ) ≤ 1 / 2 :=
      (div_le_div_of_nonneg_left (div_nonneg hCbox.le hcbox_pos.le) hlogX_pos hlogNw_ge).trans hbox_err
    have h4 := mul_le_mul_of_nonneg_right h3 (div_nonneg hmain_pos.le hlogNw_pos.le)
    have hhalf : (1 / 2) * (boxWMain w / Real.log (CMGold.nrm w : ℝ)) ≤ ((boxWPrimes w).card : ℝ) := by
      linarith only [h1, h2, h4]
    have h7X_le : 7 * (X : ℝ) ≤ (CMGold.nrm w : ℝ) := by
      exact_mod_cast (show 7 * X ≤ CMGold.nrm w by omega)
    have hquot : (7 * boxWCoeff * (X : ℝ)) / (2 * Real.log (X : ℝ)) ≤
        boxWMain w / Real.log (CMGold.nrm w : ℝ) := by
      rw [boxWMain_eq_boxWCoeff w]
      refine div_le_div₀ (by positivity) ?_ hlogNw_pos hlogNw_le
      have hmul := mul_le_mul_of_nonneg_left h7X_le hcbox_pos.le
      linarith only [hmul]
    have h74 : boxWCoeff * ((X : ℝ) / Real.log (X : ℝ)) ≤
        (1 / 2) * ((7 * boxWCoeff * (X : ℝ)) / (2 * Real.log (X : ℝ))) := by
      have hnn : 0 ≤ boxWCoeff * ((X : ℝ) / Real.log (X : ℝ)) := by positivity
      linarith only [hnn,
        (show (1 / 2) * ((7 * boxWCoeff * (X : ℝ)) / (2 * Real.log (X : ℝ))) =
          (7 / 4) * (boxWCoeff * ((X : ℝ) / Real.log (X : ℝ))) by ring)]
    exact h74.trans ((mul_le_mul_of_nonneg_left hquot (by norm_num)).trans hhalf)
  have hVz_ge_X : (8 * c_M) / Real.log (X : ℝ) ≤ chenV w z := by
    have h1 : c_M / (Real.log (X : ℝ) / 8) ≤ c_M / Real.log (z : ℝ) :=
      div_le_div_of_nonneg_left hcM.le hlogz_pos hlogz_le
    have hrew : c_M / (Real.log (X : ℝ) / 8) = (8 * c_M) / Real.log (X : ℝ) := by ring
    exact (hrew ▸ h1).trans hVz_low
  have hmain_c0 : c₀ * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) ≤
      ((boxWPrimes w).card : ℝ) * chenV w z * ((sieveConst / 8) * (1 / 100)) := by
    have h1 := mul_le_mul hbox_ge hVz_ge_X (by positivity) (Nat.cast_nonneg _)
    have hsc : (3 / 800 : ℝ) ≤ (sieveConst / 8) * (1 / 100) := by linarith only [sieveConst_bounds.1]
    have h2 := mul_le_mul h1 hsc (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hVz_pos.le)
    have hrew : (boxWCoeff * ((X : ℝ) / Real.log (X : ℝ))) * ((8 * c_M) / Real.log (X : ℝ)) * (3 / 800) =
        c₀ * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
      dsimp only [c₀]; field_simp [hlogX_pos.ne']; ring
    rwa [hrew] at h2
  -- 4. Upper bound chenBadK w z y ≤ C_bad * X^(7/8) < (c₀ / 2) * (X / (log X)^2)
  have hbad_le : ((chenBadK w z y).card : ℝ) ≤ C_bad * (X : ℝ) ^ (7 / 8 : ℝ) := by
    have hbad0 := chen_bad_card_bound w z y hw_tp (fun v => (hw_bal_bds v).2)
      (by omega) (by omega) (le_trans hz_lt_z'.le hz'_lt_y.le)
    dsimp only [C_cong] at hbad0 ⊢
    have hz_ge_half : (X : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (z : ℝ) := by
      have hz_sub : (X : ℝ) ^ (1 / 8 : ℝ) - 1 ≤ (z : ℝ) := by
        linarith only [Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 8 : ℝ))]
      have hz_10 : (10 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz10
      linarith only [hz_sub, hz_10]
    have hz_pos_r : 0 < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
    have hy_le_2 : (y : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 3 : ℝ) := by
      have hfl : (y : ℝ) ≤ ((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
      rw [Real.mul_rpow (by norm_num) hX_pos.le] at hfl
      have hc : (1003 / 1000 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
        have hle8 := Real.rpow_le_rpow (by norm_num) (by norm_num : (1003 / 1000 : ℝ) ≤ 8)
          (by norm_num : (0 : ℝ) ≤ 1 / 3)
        have h8 : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
          rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num), show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num,
            Real.rpow_one]
        linarith only [hle8, h8]
      exact hfl.trans (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hX_pos.le _))
    have hNw_le_r : (CMGold.nrm w : ℝ) ≤ 9 * (X : ℝ) := by exact_mod_cast hnw_le_9X
    have hNw23_le : (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) ≤ 9 * (X : ℝ) ^ (2 / (3 : ℝ)) := by
      have h1 : (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) ≤ (9 * (X : ℝ)) ^ (2 / (3 : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hNw_le_r (by norm_num)
      rw [Real.mul_rpow (by norm_num) hX_pos.le] at h1
      have h9 : (9 : ℝ) ^ (2 / (3 : ℝ)) ≤ 9 := by
        conv_rhs => rw [← Real.rpow_one (9 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      exact h1.trans (mul_le_mul_of_nonneg_right h9 (Real.rpow_nonneg hX_pos.le _))
    have ht_log : 2 * Real.log (CMGold.nrm w : ℝ) ≤ 4 * (X : ℝ) ^ (7 / 8 : ℝ) := by
      have h1 : Real.log (X : ℝ) ≤ (X : ℝ) ^ (7 / 8 : ℝ) := by
        have hs1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos (1 / 2 : ℝ))
        rw [Real.log_rpow hX_pos] at hs1
        have hs2 : 2 * (X : ℝ) ^ (1 / 2 : ℝ) ≤ (X : ℝ) ^ (7 / 8 : ℝ) := by
          have hge2 : (2 : ℝ) ≤ (X : ℝ) ^ (3 / 8 : ℝ) := by
            have h256 : (256 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 256 ≤ X by omega)
            have hpow : (2 : ℝ) ≤ (256 : ℝ) ^ (3 / 8 : ℝ) := by
              rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num),
                show ((8 : ℕ) : ℝ) * (3 / 8 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              norm_num
            exact hpow.trans (Real.rpow_le_rpow (by norm_num) h256 (by norm_num))
          have hmul := mul_le_mul_of_nonneg_right hge2 (Real.rpow_nonneg hX_pos.le (1 / 2 : ℝ))
          rwa [← Real.rpow_add hX_pos, show (3 / 8 : ℝ) + 1 / 2 = 7 / 8 by norm_num] at hmul
        linarith only [hs1, hs2]
      linarith only [hlogNw_le, h1]
    have hX_div_z : (X : ℝ) / (z : ℝ) ≤ 2 * (X : ℝ) ^ (7 / 8 : ℝ) := by
      have h1 : (X : ℝ) / (z : ℝ) ≤ (X : ℝ) / ((X : ℝ) ^ (1 / 8 : ℝ) / 2) :=
        div_le_div_of_nonneg_left hX_pos.le (by positivity) hz_ge_half
      have h2 : (X : ℝ) / ((X : ℝ) ^ (1 / 8 : ℝ) / 2) = 2 * (X : ℝ) ^ (7 / 8 : ℝ) := by
        have hp8 : 0 < (X : ℝ) ^ (1 / 8 : ℝ) / 2 := by positivity
        rw [div_eq_iff hp8.ne']
        calc (X : ℝ) = (X : ℝ) ^ (7 / 8 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ) := by
              rw [← Real.rpow_add hX_pos]; norm_num
          _ = 2 * (X : ℝ) ^ (7 / 8 : ℝ) * ((X : ℝ) ^ (1 / 8 : ℝ) / 2) := by ring
      rwa [h2] at h1
    have ht_1 : (4 * kBallConst) * (CMGold.nrm w : ℝ) / (z : ℝ) ≤
        (72 * kBallConst) * (X : ℝ) ^ (7 / 8 : ℝ) := by
      have hkb := kBallConst_pos.le
      have h1 : (4 * kBallConst) * (CMGold.nrm w : ℝ) / (z : ℝ) ≤
          (36 * kBallConst) * ((X : ℝ) / (z : ℝ)) := by
        have hm : (4 * kBallConst) * (CMGold.nrm w : ℝ) ≤ (36 * kBallConst) * (X : ℝ) := by
          have h := mul_le_mul_of_nonneg_left hNw_le_r (by positivity : 0 ≤ 4 * kBallConst)
          linarith only [h]
        have hrw : (36 * kBallConst) * ((X : ℝ) / (z : ℝ)) = (36 * kBallConst) * (X : ℝ) / (z : ℝ) := by ring
        rw [hrw]; exact div_le_div_of_nonneg_right hm hz_pos_r.le
      have h2 := mul_le_mul_of_nonneg_left hX_div_z (by positivity : 0 ≤ 36 * kBallConst)
      linarith only [h1, h2]
    have ht_2 : (C_cong * kBallConst) * (y : ℝ) ≤
        (2 * C_cong * kBallConst) * (X : ℝ) ^ (7 / 8 : ℝ) := by
      have hkb := kBallConst_pos.le
      have hcc : 0 ≤ C_cong * kBallConst := by dsimp only [C_cong]; have := cmin7_pos; positivity
      have h13_78 : (X : ℝ) ^ (1 / 3 : ℝ) ≤ (X : ℝ) ^ (7 / 8 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
      have h1 := mul_le_mul_of_nonneg_left (hy_le_2.trans (mul_le_mul_of_nonneg_left h13_78 (by norm_num))) hcc
      linarith only [h1]
    have ht_3 : (C_cong * kBallConst * cmax7 ^ 2) * (y : ℝ) *
          (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) / (z : ℝ) ≤
        (36 * C_cong * kBallConst * cmax7 ^ 2) * (X : ℝ) ^ (7 / 8 : ℝ) := by
      have hcc : 0 ≤ C_cong * kBallConst * cmax7 ^ 2 := by
        dsimp only [C_cong]; have := kBallConst_pos; have := cmin7_pos; have := cmax7_pos; positivity
      have hyNw : (y : ℝ) * (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) ≤ 18 * (X : ℝ) := by
        have hm := mul_le_mul hy_le_2 hNw23_le (by positivity) (by positivity)
        have hrew : (2 * (X : ℝ) ^ (1 / 3 : ℝ)) * (9 * (X : ℝ) ^ (2 / (3 : ℝ))) = 18 * (X : ℝ) := by
          have hadd : (X : ℝ) ^ (1 / 3 : ℝ) * (X : ℝ) ^ (2 / (3 : ℝ)) = (X : ℝ) := by
            rw [← Real.rpow_add hX_pos, show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, Real.rpow_one]
          calc (2 * (X : ℝ) ^ (1 / 3 : ℝ)) * (9 * (X : ℝ) ^ (2 / (3 : ℝ)))
              = 18 * ((X : ℝ) ^ (1 / 3 : ℝ) * (X : ℝ) ^ (2 / (3 : ℝ))) := by ring
            _ = 18 * (X : ℝ) := by rw [hadd]
        rwa [hrew] at hm
      have h1 : (C_cong * kBallConst * cmax7 ^ 2) * (y : ℝ) *
            (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) / (z : ℝ) ≤
          (18 * C_cong * kBallConst * cmax7 ^ 2) * ((X : ℝ) / (z : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_left hyNw hcc
        have hdiv := div_le_div_of_nonneg_right hm hz_pos_r.le
        linarith only [hdiv,
          (show (C_cong * kBallConst * cmax7 ^ 2) * ((y : ℝ) * (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ))) / (z : ℝ) =
            (C_cong * kBallConst * cmax7 ^ 2) * (y : ℝ) * (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) / (z : ℝ) by ring),
          (show (C_cong * kBallConst * cmax7 ^ 2) * (18 * (X : ℝ)) / (z : ℝ) =
            (18 * C_cong * kBallConst * cmax7 ^ 2) * ((X : ℝ) / (z : ℝ)) by ring)]
      have h2 := mul_le_mul_of_nonneg_left hX_div_z (by linarith only [hcc] : 0 ≤ 18 * C_cong * kBallConst * cmax7 ^ 2)
      linarith only [h1, h2]
    dsimp only [C_bad, C_cong]
    dsimp only [C_cong] at ht_2 ht_3
    linarith only [hbad0, ht_log, ht_1, ht_2, ht_3]
  -- 5. Deduce 0 < P2 and extract p ∈ boxW w
  have hrem_lt : (C₁ + C₂ + C₃) * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ) <
      (c₀ / 2) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
    have hfactor : (C₁ + C₂ + C₃) * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ) =
        ((C₁ + C₂ + C₃) / (Real.log (X : ℝ)) ^ (18 : ℝ)) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
      have hsplit : (Real.log (X : ℝ)) ^ (20 : ℝ) =
          (Real.log (X : ℝ)) ^ (18 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
        rw [← Real.rpow_two, ← Real.rpow_add hlogX_pos]; norm_num
      rw [hsplit]; field_simp [hlogX_pos.ne']
    rw [hfactor]
    exact mul_lt_mul_of_pos_right hrem_small (div_pos hX_pos (sq_pos_of_pos hlogX_pos))
  have hbad_lt : ((chenBadK w z y).card : ℝ) < (c₀ / 2) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) :=
    lt_of_le_of_lt hbad_le hbad_small
  have hP2_pos_r : (0 : ℝ) < (P2 : ℝ) := by
    change _ - _ - _ - _ ≤ (P2 : ℝ) at hineq
    linarith only [hineq, hsieve_diff, hmain_c0, hrem_lt, hbad_lt]
  have hP2_pos : 0 < P2 := by exact_mod_cast hP2_pos_r
  obtain ⟨p, hp⟩ := Finset.card_pos.1 hP2_pos
  rcases Finset.mem_filter.1 hp with ⟨hpB, hpP2⟩
  rcases Finset.mem_filter.1 hpB with ⟨hpBox, hpPrime⟩
  exact ⟨p, hpBox, hpPrime, hpP2⟩

end
end Shanks7
