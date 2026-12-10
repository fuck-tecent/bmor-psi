import Mathlib
import Conjectures.Goldbach.KcOmegaSatheShift.Spec
import Conjectures.Goldbach.KcOmegaSatheShift.Euler
import Conjectures.Goldbach.KcOmegaBeyondPbClt.Common
import Conjectures.Goldbach.KcOmegaBeyondPbClt.SliceMainPeakCore
import Conjectures.Goldbach.KcOmegaBeyondPbClt.SliceMainPeakSieve

/-!
# Main-peak uniform slice asymptotic for `L-goldbach-kc-omega-beyond-pb-clt`

Bridges `MainPeak.slicePset_asymp` to the frozen interface contract
`KcBeyondPbClt.SliceMainPeakStmt` in `Common.lean`, aligning `sliceCount`
(via `Nat.factorization`) with `MainPeak.slicePset` and converting
`Afun false (bShift b) (i / mb (bShift b) x) * (Hstar (bShift b) x i / P^h)`
into `sliceMain b h i x`.
-/

namespace KcBeyondPbClt

open Real Filter Finset
open scoped BigOperators Classical

noncomputable section

/-! ### 1. Exact alignment of `sliceCount` with `MainPeak.slicePset` -/

lemma factorization_eq_iff_exactPow {P h n : ℕ} (hP : P.Prime) (hn : n ≠ 0) :
    n.factorization P = h ↔ MainPeak.ExactPow P h n := by
  unfold MainPeak.ExactPow
  rw [hP.pow_dvd_iff_le_factorization hn, hP.pow_dvd_iff_le_factorization hn]
  omega

lemma sliceCount_eq_card_slicePset {b : ℤ} (hb : b ≠ 0) (h i x : ℕ) :
    sliceCount b h i x = (MainPeak.slicePset b h i x).card := by
  unfold sliceCount MainPeak.slicePset
  congr 1
  apply Finset.filter_congr
  intro p _
  constructor
  · rintro ⟨hp, hfac, hΩ⟩
    have hn0 : KcSatheShift.shiftNat b p ≠ 0 := by
      intro h0; rw [h0, ArithmeticFunction.cardFactors_zero] at hΩ; omega
    exact ⟨hp, (factorization_eq_iff_exactPow (Pb_prime hb) hn0).mp hfac, hΩ⟩
  · rintro ⟨hp, hex, hΩ⟩
    have hn0 : KcSatheShift.shiftNat b p ≠ 0 := by
      intro h0; rw [h0, ArithmeticFunction.cardFactors_zero] at hΩ; omega
    exact ⟨hp, (factorization_eq_iff_exactPow (Pb_prime hb) hn0).mpr hex, hΩ⟩

/-! ### 2. Exact constant conversion and elementary `log`/`exp` error bounds -/

lemma mainCoeff_eq_Sb_mul_Afun {b : ℤ} (hb : b ≠ 0) (hbe : Even b) :
    mainCoeff b =
      KcSatheShift.Sb (bShift b) *
        KcSatheShift.Afun false (bShift b) (KcSatheShift.Pb b : ℝ) *
        Real.exp (-(KcSatheShift.sb (bShift b) * (KcSatheShift.Pb b : ℝ))) := by
  have hSb := Sb_bShift_eq hb hbe
  have hEul := (euler_frozen_props hb hbe).2.2
  unfold mainCoeff KcSatheShift.Afun
  have hmul : Real.exp (KcSatheShift.sb (bShift b) * (KcSatheShift.Pb b : ℝ)) *
      Real.exp (-(KcSatheShift.sb (bShift b) * (KcSatheShift.Pb b : ℝ))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc gP b * (KcSatheShift.Sb b / Real.Gamma (1 + (KcSatheShift.Pb b : ℝ)) *
          Real.exp ((KcSatheShift.Pb b : ℝ) * Real.log (1 - 1 / (KcSatheShift.Pb b : ℝ))) *
          Gfrozen b)
      = (gP b * KcSatheShift.Sb b) *
          (Real.exp ((KcSatheShift.Pb b : ℝ) * Real.log (1 - 1 / (KcSatheShift.Pb b : ℝ))) *
            Gfrozen b) / Real.Gamma (1 + (KcSatheShift.Pb b : ℝ)) := by ring
    _ = KcSatheShift.Sb (bShift b) *
          KcSatheShift.Glim false (bShift b) (KcSatheShift.Pb b : ℝ) /
          Real.Gamma (1 + (KcSatheShift.Pb b : ℝ)) := by rw [hSb, hEul]
    _ = KcSatheShift.Sb (bShift b) *
          (Real.exp (KcSatheShift.sb (bShift b) * (KcSatheShift.Pb b : ℝ)) *
            Real.exp (-(KcSatheShift.sb (bShift b) * (KcSatheShift.Pb b : ℝ)))) *
          KcSatheShift.Glim false (bShift b) (KcSatheShift.Pb b : ℝ) /
          Real.Gamma (1 + (KcSatheShift.Pb b : ℝ)) := by rw [hmul, mul_one]
    _ = _ := by ring

lemma abs_log_one_sub_add_le {t : ℝ} (ht12 : t ≤ 1 / 2) :
    |Real.log (1 - t) + t| ≤ 2 * t ^ 2 := by
  have h1t : 0 < 1 - t := by linarith only [ht12]
  have hup : Real.log (1 - t) ≤ -t := by
    have := Real.log_le_sub_one_of_pos h1t
    linarith only [this]
  have hlo : -t - 2 * t ^ 2 ≤ Real.log (1 - t) := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1t)
    rw [Real.log_inv] at h1
    have h2 : (1 - t)⁻¹ - 1 = t / (1 - t) := by field_simp [h1t.ne']; ring
    rw [h2] at h1
    have h3 : t / (1 - t) ≤ t + 2 * t ^ 2 := by
      rw [div_le_iff₀ h1t]
      nlinarith only [ht12]
    linarith only [h1, h3]
  rw [abs_le]
  constructor <;> linarith only [hup, hlo, sq_nonneg t]

lemma abs_exp_sub_one_le {z : ℝ} (hz : |z| ≤ 1 / 2) :
    |Real.exp z - 1| ≤ 2 * |z| := by
  obtain ⟨hzlo, hzhi⟩ := abs_le.mp hz
  have h1 : z ≤ Real.exp z - 1 := by linarith only [Real.add_one_le_exp z]
  have h2 : 1 - z ≤ Real.exp (-z) := by linarith only [Real.add_one_le_exp (-z)]
  have h1mz : 0 < 1 - z := by linarith only [hzhi]
  have hup : Real.exp z - 1 ≤ 2 * |z| := by
    have hinv : Real.exp z ≤ (1 - z)⁻¹ := by
      rw [show Real.exp z = (Real.exp (-z))⁻¹ by rw [Real.exp_neg, inv_inv]]
      exact inv_anti₀ h1mz h2
    have hdiv : (1 - z)⁻¹ - 1 = z / (1 - z) := by field_simp [h1mz.ne']; ring
    have hbd : z / (1 - z) ≤ 2 * |z| := by
      rw [div_le_iff₀ h1mz]
      have hza := le_abs_self z
      have hz0 : 0 ≤ |z| := abs_nonneg z
      nlinarith only [hza, hz0, hzhi]
    linarith only [hinv, hdiv, hbd]
  have hlo : -(2 * |z|) ≤ Real.exp z - 1 := by
    have hza := neg_abs_le z
    have hz0 : 0 ≤ |z| := abs_nonneg z
    linarith only [h1, hza, hz0]
  exact abs_le.mpr ⟨hlo, hup⟩

lemma sliceMain_pos {b : ℤ} (hb : b ≠ 0) (hbe : Even b) {x h i : ℕ} (hx : 16 ≤ x) :
    0 < sliceMain b h i x := by
  unfold sliceMain
  have hmc : 0 < mainCoeff b := mainCoeff_pos hb hbe
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hPpos : (0 : ℝ) < (KcSatheShift.Pb b : ℝ) := by exact_mod_cast (Pb_prime hb).pos
  have hL_gt1 : 1 < Real.log (x : ℝ) := by
    have h1 : Real.exp 1 < (x : ℝ) := by
      have he := Real.exp_one_lt_d9
      have hx16 : (16 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      linarith only [he, hx16]
    have := Real.log_lt_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hLpos : 0 < Real.log (x : ℝ) := by linarith only [hL_gt1]
  have hL2pos : 0 < Real.log (Real.log (x : ℝ)) := Real.log_pos hL_gt1
  have hfac : (0 : ℝ) < (Nat.factorial i : ℝ) := by exact_mod_cast Nat.factorial_pos i
  positivity

/-! ### 3. Main-term comparison: `Afun false b' (i / mb b' x) * (Hstar b' x i / P^h) ≈ sliceMain` -/

set_option maxHeartbeats 800000 in
lemma main_term_approx {b : ℤ} (hb : b ≠ 0) (hbe : Even b) {M0 θ : ℝ}
    (hM0 : 0 < M0) (hθ : 0 < θ) (hθ12 : θ ≤ 1 / 2) :
    ∃ x0 : ℕ, 16 ≤ x0 ∧
      ∀ x : ℕ, x0 ≤ x →
      ∀ h i : ℕ,
        |(i : ℝ) - (KcSatheShift.Pb b : ℝ) * Real.log (Real.log (x : ℝ))| ≤
          M0 * Real.sqrt ((KcSatheShift.Pb b : ℝ) * Real.log (Real.log (x : ℝ))) →
        |KcSatheShift.Afun false (bShift b) ((i : ℝ) / KcSatheShift.mb (bShift b) x) *
            (KcSatheShift.Hstar (bShift b) x i / (KcSatheShift.Pb b : ℝ) ^ h) -
          sliceMain b h i x| ≤
          θ * sliceMain b h i x := by
  set P : ℕ := KcSatheShift.Pb b with hPdef
  set b' : ℤ := bShift b with hb'def
  have hb' : b' ≠ 0 := bShift_ne_zero hb
  have hP3 : 3 ≤ P := by have := Pb_gt_two hb hbe; omega
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (Pb_prime hb).pos
  set R : ℝ := MainPeak.R_of b with hRdef
  have hR : 0 < R := MainPeak.R_of_pos b
  have hRC : KcSatheShift.RCond false b' R := MainPeak.RCond_mul_Pb hb hbe
  obtain ⟨K1, hK1, hE'⟩ := KcSatheShift.blkEuler_proof R hR
  have hK1pos : 0 < K1 := by linarith only [hK1]
  have hEul := hE' false b' hb' hRC
  set s : ℝ := KcSatheShift.sb b' with hsdef
  have hs0 : 0 ≤ s := KcSatheShift.sb_nonneg b'
  set τ : ℝ := θ / 4 with hτdef
  have hτ0 : 0 < τ := by positivity
  have hτ12 : τ ≤ 1 / 2 := by rw [hτdef]; linarith only [hθ12]
  -- Threshold on `L2 = log log x`
  set C_A : ℝ := 2 * K1 ^ 2 * (M0 * Real.sqrt (P : ℝ) + (P : ℝ) * s) with hCA
  set C_E : ℝ := 2 * (4 * (P : ℝ) * s ^ 2 + M0 * s * Real.sqrt (P : ℝ)) with hCE
  have hCA0 : 0 ≤ C_A := by positivity
  have hCE0 : 0 ≤ C_E := by positivity
  set L2_min : ℝ := max (max 4 (2 * s + 1))
    (max (4 * M0 ^ 2 * (P : ℝ))
      (max ((C_A / τ) ^ 2 + 1)
        (max ((C_E / τ) ^ 2 + 1)
          (max (4 * (C_E) ^ 2 + 1)
            (1 + (2 * (P : ℝ) * s + 1) ^ 2))))) with hL2min
  obtain ⟨x1, hx1⟩ := KcSatheShift.ev_log2_ge L2_min
  obtain ⟨x2, hx2⟩ := KcSatheShift.sb_small b' ((KcSatheShift.Qr R - R) / KcSatheShift.Qr R) (by
    have := KcSatheShift.R_lt_Qr R; exact div_pos (by linarith only [this]) (by linarith only [hR, this]))
  refine ⟨max (max x1 x2) 16, le_max_right _ _, fun x hx h i hi_box => ?_⟩
  have hx1' : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2' : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx16 : 16 ≤ x := le_trans (le_max_right _ _) hx
  have hL2_big : L2_min ≤ Real.log (Real.log (x : ℝ)) := hx1 x hx1'
  obtain ⟨_, hsb_qr⟩ := hx2 x hx2'
  set L : ℝ := Real.log (x : ℝ) with hLdef
  set L2 : ℝ := Real.log L with hL2def
  have hL2_4 : 4 ≤ L2 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL2_big
  have hL2_2s : 2 * s + 1 ≤ L2 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL2_big
  have hL2_M0 : 4 * M0 ^ 2 * (P : ℝ) ≤ L2 :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL2_big
  have hL2_CA : (C_A / τ) ^ 2 + 1 ≤ L2 :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL2_big
  have hL2_CE : (C_E / τ) ^ 2 + 1 ≤ L2 :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans
      (le_max_right _ _) (le_max_right _ _)))) hL2_big
  have hL2_CE2 : 4 * C_E ^ 2 + 1 ≤ L2 :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans
      (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hL2_big
  have hL2pos : 0 < L2 := by linarith only [hL2_4]
  have hsqL2_pos : 0 < Real.sqrt L2 := Real.sqrt_pos.mpr hL2pos
  have hsqL2_ge1 : 1 ≤ Real.sqrt L2 := by
    calc (1 : ℝ) = Real.sqrt 1 := by norm_num
      _ ≤ Real.sqrt L2 := Real.sqrt_le_sqrt (by linarith only [hL2_4])
  have hsq_PL2 : Real.sqrt ((P : ℝ) * L2) = Real.sqrt (P : ℝ) * Real.sqrt L2 :=
    Real.sqrt_mul hPpos.le L2
  have hM0_half : M0 * Real.sqrt ((P : ℝ) * L2) ≤ L2 / 2 := by
    have hsq : (M0 * Real.sqrt ((P : ℝ) * L2)) ^ 2 ≤ (L2 / 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have h1 : 4 * M0 ^ 2 * (P : ℝ) * L2 ≤ L2 * L2 := mul_le_mul_of_nonneg_right hL2_M0 hL2pos.le
      have e1 : M0 ^ 2 * ((P : ℝ) * L2) = (4 * M0 ^ 2 * (P : ℝ) * L2) / 4 := by ring
      have e2 : (L2 / 2) ^ 2 = L2 * L2 / 4 := by ring
      linarith only [h1, e1, e2]
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h1
    exact h1
  have hi_hi : (i : ℝ) ≤ R * L2 := by
    have h1 := (abs_le.mp hi_box).2
    have hR_eq : R = (P : ℝ) + 1 / 2 := rfl
    rw [hR_eq]; linarith only [h1, hM0_half]
  have hi_le_2P : (i : ℝ) ≤ 2 * (P : ℝ) * L2 := by
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (show 1 ≤ P by omega)
    have hR_eq : R = (P : ℝ) + 1 / 2 := rfl
    rw [hR_eq] at hi_hi
    nlinarith only [hi_hi, hP1, hL2pos]
  set m : ℝ := KcSatheShift.mb b' x with hmdef
  have hm_eq : m = L2 - s := rfl
  have hm_ge : L2 / 2 ≤ m := by rw [hm_eq]; linarith only [hL2_2s]
  have hm_pos : 0 < m := by linarith only [hm_ge, hL2pos]
  have hαR : (i : ℝ) / m ≤ KcSatheShift.Rq false R :=
    (KcSatheShift.alpha_le_Rq b' R hR false (by linarith only [hL2_4]) hsb_qr hi_hi).2
  have hPR : (P : ℝ) ≤ KcSatheShift.Rq false R := by
    have h1 : (P : ℝ) ≤ R := by rw [hRdef]; unfold MainPeak.R_of; linarith only
    have h2 : R ≤ KcSatheShift.Qr R := (KcSatheShift.R_lt_Qr R).le
    exact h1.trans (h2.trans (KcSatheShift.Qr_le_Rq false R))
  obtain ⟨_, hAP_lo, _⟩ := hEul.1 (P : ℝ) hPpos.le hPR
  have hAP_pos : 0 < KcSatheShift.Afun false b' (P : ℝ) := lt_of_lt_of_le (by positivity) hAP_lo
  -- Factor 1: `|Afun (i / m) / Afun P - 1| ≤ τ`
  set α : ℝ := (i : ℝ) / m with hαdef
  have hα_diff : |α - (P : ℝ)| ≤ 2 * (M0 * Real.sqrt (P : ℝ) + (P : ℝ) * s) / Real.sqrt L2 := by
    have heq : α - (P : ℝ) = (((i : ℝ) - (P : ℝ) * L2) + (P : ℝ) * s) / m := by
      rw [hαdef]; field_simp [hm_pos.ne']; rw [hm_eq]; ring
    rw [heq, abs_div, abs_of_pos hm_pos]
    have hnum : |((i : ℝ) - (P : ℝ) * L2) + (P : ℝ) * s| ≤
        (M0 * Real.sqrt (P : ℝ) + (P : ℝ) * s) * Real.sqrt L2 := by
      have h1 : |((i : ℝ) - (P : ℝ) * L2) + (P : ℝ) * s| ≤
          M0 * Real.sqrt (P : ℝ) * Real.sqrt L2 + (P : ℝ) * s := by
        calc |((i : ℝ) - (P : ℝ) * L2) + (P : ℝ) * s|
            ≤ |(i : ℝ) - (P : ℝ) * L2| + |(P : ℝ) * s| := abs_add_le _ _
          _ ≤ M0 * Real.sqrt ((P : ℝ) * L2) + (P : ℝ) * s := by
              rw [abs_of_nonneg (mul_nonneg hPpos.le hs0)]; linarith only [hi_box]
          _ = M0 * Real.sqrt (P : ℝ) * Real.sqrt L2 + (P : ℝ) * s := by rw [hsq_PL2]; ring
      have h2 : (P : ℝ) * s ≤ (P : ℝ) * s * Real.sqrt L2 :=
        le_mul_of_one_le_right (mul_nonneg hPpos.le hs0) hsqL2_ge1
      linarith only [h1, h2]
    calc |((i : ℝ) - (P : ℝ) * L2) + (P : ℝ) * s| / m
        ≤ ((M0 * Real.sqrt (P : ℝ) + (P : ℝ) * s) * Real.sqrt L2) / (L2 / 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hm_ge
      _ = 2 * (M0 * Real.sqrt (P : ℝ) + (P : ℝ) * s) / Real.sqrt L2 := by
          rw [div_eq_div_iff (by positivity) hsqL2_pos.ne']
          have hsq : Real.sqrt L2 * Real.sqrt L2 = L2 := Real.mul_self_sqrt hL2pos.le
          calc (M0 * Real.sqrt (P : ℝ) + (P : ℝ) * s) * Real.sqrt L2 * Real.sqrt L2
              = (M0 * Real.sqrt (P : ℝ) + (P : ℝ) * s) * (Real.sqrt L2 * Real.sqrt L2) := by ring
            _ = (M0 * Real.sqrt (P : ℝ) + (P : ℝ) * s) * L2 := by rw [hsq]
            _ = 2 * (M0 * Real.sqrt (P : ℝ) + (P : ℝ) * s) * (L2 / 2) := by ring
  have hLip := hEul.2 α (P : ℝ) (div_nonneg (Nat.cast_nonneg i) hm_pos.le) hαR hPpos.le hPR
  set u : ℝ := KcSatheShift.Afun false b' α / KcSatheShift.Afun false b' (P : ℝ) with hudef
  have hu_err : |u - 1| ≤ τ := by
    have heq : u - 1 = (KcSatheShift.Afun false b' α - KcSatheShift.Afun false b' (P : ℝ)) /
        KcSatheShift.Afun false b' (P : ℝ) := by rw [hudef]; field_simp [hAP_pos.ne']
    rw [heq, abs_div, abs_of_pos hAP_pos]
    have hdiv : |KcSatheShift.Afun false b' α - KcSatheShift.Afun false b' (P : ℝ)| /
        KcSatheShift.Afun false b' (P : ℝ) ≤ K1 ^ 2 * |α - (P : ℝ)| := by
      calc |KcSatheShift.Afun false b' α - KcSatheShift.Afun false b' (P : ℝ)| /
              KcSatheShift.Afun false b' (P : ℝ)
          ≤ (K1 * |α - (P : ℝ)|) / (1 / K1) :=
            div_le_div₀ (by positivity) hLip (by positivity) hAP_lo
        _ = K1 ^ 2 * |α - (P : ℝ)| := by field_simp [hK1pos.ne']
    have hCA_le : C_A / τ ≤ Real.sqrt L2 := by
      have h1 : (C_A / τ) ^ 2 ≤ L2 := by linarith only [hL2_CA]
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by positivity)] at h2
    have hbd : C_A / Real.sqrt L2 ≤ τ := by
      rw [div_le_iff₀ hsqL2_pos]
      have := (div_le_iff₀ hτ0).mp hCA_le
      linarith only [this]
    have hCA_eq : K1 ^ 2 * (2 * (M0 * Real.sqrt (P : ℝ) + (P : ℝ) * s) / Real.sqrt L2) =
        C_A / Real.sqrt L2 := by rw [hCA]; ring
    exact hdiv.trans ((mul_le_mul_of_nonneg_left hα_diff (sq_nonneg K1)).trans (hCA_eq ▸ hbd))
  -- Factor 2: `|((L2 - s) / L2)^i * exp(s * P) - 1| ≤ τ`
  set t : ℝ := s / L2 with htdef
  have ht0 : 0 ≤ t := div_nonneg hs0 hL2pos.le
  have ht12 : t ≤ 1 / 2 := by rw [htdef, div_le_iff₀ hL2pos]; linarith only [hL2_2s]
  have h1mt_eq : (L2 - s) / L2 = 1 - t := by rw [htdef]; field_simp [hL2pos.ne']
  have h1mt_pos : 0 < 1 - t := by linarith only [ht12]
  set z : ℝ := (i : ℝ) * Real.log (1 - t) + s * (P : ℝ) with hzdef
  have hz_abs : |z| ≤ (C_E / 2) / Real.sqrt L2 := by
    have hrew : z = (i : ℝ) * (Real.log (1 - t) + t) - ((i : ℝ) - (P : ℝ) * L2) * t := by
      rw [hzdef, htdef]; field_simp [hL2pos.ne']; ring
    rw [hrew]
    have htri : |(i : ℝ) * (Real.log (1 - t) + t) - ((i : ℝ) - (P : ℝ) * L2) * t| ≤
        (i : ℝ) * |Real.log (1 - t) + t| + |(i : ℝ) - (P : ℝ) * L2| * t := by
      have h1 := abs_sub ((i : ℝ) * (Real.log (1 - t) + t)) (((i : ℝ) - (P : ℝ) * L2) * t)
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) i), abs_mul, abs_of_nonneg ht0] at h1
      exact h1
    have ht1 : (i : ℝ) * |Real.log (1 - t) + t| ≤ 4 * (P : ℝ) * s ^ 2 / L2 := by
      have h1 := mul_le_mul hi_le_2P (abs_log_one_sub_add_le ht12) (abs_nonneg _) (by positivity)
      have h2 : 2 * (P : ℝ) * L2 * (2 * t ^ 2) = 4 * (P : ℝ) * s ^ 2 / L2 := by
        rw [htdef]; field_simp [hL2pos.ne']; ring
      linarith only [h1, h2]
    have ht1' : 4 * (P : ℝ) * s ^ 2 / L2 ≤ 4 * (P : ℝ) * s ^ 2 / Real.sqrt L2 := by
      have hsq_le : Real.sqrt L2 ≤ L2 := by
        have := Real.sqrt_le_sqrt (show L2 ≤ L2 ^ 2 by nlinarith only [hL2_4])
        rwa [Real.sqrt_sq hL2pos.le] at this
      exact div_le_div_of_nonneg_left (by positivity) hsqL2_pos hsq_le
    have ht2 : |(i : ℝ) - (P : ℝ) * L2| * t ≤ M0 * s * Real.sqrt (P : ℝ) / Real.sqrt L2 := by
      have h1 := mul_le_mul_of_nonneg_right hi_box ht0
      have h2 : M0 * Real.sqrt ((P : ℝ) * L2) * t = M0 * s * Real.sqrt (P : ℝ) / Real.sqrt L2 := by
        rw [hsq_PL2, htdef, eq_div_iff hsqL2_pos.ne']
        have hsq : Real.sqrt L2 * Real.sqrt L2 = L2 := Real.mul_self_sqrt hL2pos.le
        calc M0 * (Real.sqrt (P : ℝ) * Real.sqrt L2) * (s / L2) * Real.sqrt L2
            = M0 * s * Real.sqrt (P : ℝ) * ((Real.sqrt L2 * Real.sqrt L2) / L2) := by ring
          _ = M0 * s * Real.sqrt (P : ℝ) * (L2 / L2) := by rw [hsq]
          _ = M0 * s * Real.sqrt (P : ℝ) := by rw [div_self hL2pos.ne', mul_one]
      linarith only [h1, h2]
    have hsum : 4 * (P : ℝ) * s ^ 2 / Real.sqrt L2 + M0 * s * Real.sqrt (P : ℝ) / Real.sqrt L2 =
        (C_E / 2) / Real.sqrt L2 := by rw [hCE]; ring
    linarith only [htri, ht1, ht1', ht2, hsum]
  have hz_le12 : |z| ≤ 1 / 2 := by
    have h1 : 2 * C_E ≤ Real.sqrt L2 := by
      have h2 : (2 * C_E) ^ 2 ≤ L2 := by linarith only [hL2_CE2]
      have h3 := Real.sqrt_le_sqrt h2
      rwa [Real.sqrt_sq (by positivity)] at h3
    have h2 : (C_E / 2) / Real.sqrt L2 ≤ 1 / 2 := by
      rw [div_le_iff₀ hsqL2_pos]; linarith only [h1, hCE0]
    exact hz_abs.trans h2
  set v : ℝ := ((L2 - s) / L2) ^ i * Real.exp (s * (P : ℝ)) with hvdef
  have hv_eq_exp : v = Real.exp z := by
    rw [hvdef, h1mt_eq, hzdef, Real.exp_add, Real.exp_nat_mul, Real.exp_log h1mt_pos]
  have hv_err : |v - 1| ≤ τ := by
    rw [hv_eq_exp]
    have h1 := (abs_exp_sub_one_le hz_le12).trans (mul_le_mul_of_nonneg_left hz_abs zero_le_two)
    have hCE_le : C_E / τ ≤ Real.sqrt L2 := by
      have h2 : (C_E / τ) ^ 2 ≤ L2 := by linarith only [hL2_CE]
      have h3 := Real.sqrt_le_sqrt h2
      rwa [Real.sqrt_sq (by positivity)] at h3
    have hbd : C_E / Real.sqrt L2 ≤ τ := by
      rw [div_le_iff₀ hsqL2_pos]
      have := (div_le_iff₀ hτ0).mp hCE_le
      linarith only [this]
    have heq : 2 * (C_E / 2 / Real.sqrt L2) = C_E / Real.sqrt L2 := by ring
    exact h1.trans (heq ▸ hbd)
  -- Exact factorization: `LHS = u * v * sliceMain`
  have hprod_eq : KcSatheShift.Afun false b' α * (KcSatheShift.Hstar b' x i / (P : ℝ) ^ h) =
      (u * v) * sliceMain b h i x := by
    unfold sliceMain KcSatheShift.Hstar KcSatheShift.mb
    rw [mainCoeff_eq_Sb_mul_Afun hb hbe, hudef, hvdef]
    have hL2_ne : L2 ≠ 0 := hL2pos.ne'
    have hL_ne : L ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1 < x by omega))).ne'
    have hPh_ne : (P : ℝ) ^ h ≠ 0 := (pow_pos hPpos h).ne'
    have hfac_ne : (Nat.factorial i : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
    have hAP_ne : KcSatheShift.Afun false b' (P : ℝ) ≠ 0 := hAP_pos.ne'
    have hexp_mul : Real.exp (-(s * (P : ℝ))) * Real.exp (s * (P : ℝ)) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [div_pow, ← hLdef, ← hL2def, ← hb'def, ← hPdef, ← hsdef]
    calc KcSatheShift.Afun false b' α *
            (KcSatheShift.Sb b' * (x : ℝ) * (L2 - s) ^ i / ((Nat.factorial i : ℝ) * L ^ 2) / (P : ℝ) ^ h)
        = (KcSatheShift.Afun false b' α / KcSatheShift.Afun false b' (P : ℝ) *
            ((L2 - s) ^ i / L2 ^ i)) *
          (KcSatheShift.Sb b' * KcSatheShift.Afun false b' (P : ℝ) *
            (x : ℝ) * L2 ^ i /
            ((P : ℝ) ^ h * (Nat.factorial i : ℝ) * L ^ 2)) *
          (Real.exp (-(s * (P : ℝ))) * Real.exp (s * (P : ℝ))) := by
          rw [hexp_mul, mul_one]
          field_simp [hAP_ne, hL2_ne, hL_ne, hPh_ne, hfac_ne]
      _ = (KcSatheShift.Afun false b' α / KcSatheShift.Afun false b' (P : ℝ) *
            ((L2 - s) ^ i / L2 ^ i * Real.exp (s * (P : ℝ)))) *
          (KcSatheShift.Sb b' * KcSatheShift.Afun false b' (P : ℝ) *
            Real.exp (-(s * (P : ℝ))) * (x : ℝ) * L2 ^ i /
            ((P : ℝ) ^ h * (Nat.factorial i : ℝ) * L ^ 2)) := by ring
  have huv_err : |u * v - 1| ≤ θ := by
    have hrew : u * v - 1 = (u - 1) * v + (v - 1) := by ring
    have hv_abs : |v| ≤ 3 / 2 := by
      have h1 := (abs_le.mp hv_err).2
      have h2 := (abs_le.mp hv_err).1
      rw [abs_le]; constructor <;> linarith only [h1, h2, hτ12]
    rw [hrew]
    calc |(u - 1) * v + (v - 1)|
        ≤ |u - 1| * |v| + |v - 1| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ τ * (3 / 2) + τ := add_le_add (mul_le_mul hu_err hv_abs (abs_nonneg _) hτ0.le) hv_err
      _ ≤ θ := by rw [hτdef]; linarith only [hθ]
  have hsm_pos : 0 < sliceMain b h i x := sliceMain_pos hb hbe hx16
  rw [hprod_eq, show (u * v) * sliceMain b h i x - sliceMain b h i x = (u * v - 1) * sliceMain b h i x by ring,
    abs_mul, abs_of_pos hsm_pos]
  exact mul_le_mul_of_nonneg_right huv_err hsm_pos.le

/-! ### 4. Exported theorem: `KcBeyondPbClt.sliceMainPeak_proof : SliceMainPeakStmt` -/

theorem sliceMainPeak_proof : SliceMainPeakStmt := by
  intro b hb hbe M hM M0 hM0 δ hδ
  set P : ℕ := KcSatheShift.Pb b with hPdef
  have hP3 : 3 ≤ P := by have := Pb_gt_two hb hbe; omega
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (Pb_prime hb).pos
  set Hc : ℝ := (M + M0) * Real.sqrt (P : ℝ) with hHcdef
  have hHc : 0 ≤ Hc := by positivity
  set δ1 : ℝ := min (δ / 3) 1 with hδ1def
  have hδ1 : 0 < δ1 := lt_min (by positivity) one_pos
  set θ : ℝ := min (δ / 4) (1 / 2) with hθdef
  have hθ : 0 < θ := lt_min (by positivity) (by norm_num)
  have hθ12 : θ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨x1, hx1⟩ := MainPeak.slicePset_asymp b hb hbe Hc hHc δ1 hδ1
  obtain ⟨x2, hx2_16, hx2⟩ := main_term_approx hb hbe hM0 hθ hθ12
  obtain ⟨x3, hx3⟩ := KcSatheShift.ev_log2_ge (max 4 (4 * M0 ^ 2 * (P : ℝ) + 1))
  refine ⟨max (max x1 x2) (max x3 16), le_trans (le_max_right x3 16) (le_max_right _ _), ?_⟩
  intro x hx r hr h hh1 hhr hi_box
  have hx1' : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2' : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3' : x3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx16 : 16 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  set L2 : ℝ := Real.log (Real.log (x : ℝ)) with hL2def
  have hL2_big : max 4 (4 * M0 ^ 2 * (P : ℝ) + 1) ≤ L2 := hx3 x hx3'
  have hL2_4 : 4 ≤ L2 := le_trans (le_max_left _ _) hL2_big
  have hL2_M0 : 4 * M0 ^ 2 * (P : ℝ) ≤ L2 := by
    have := le_trans (le_max_right _ _) hL2_big; linarith only [this]
  have hL2pos : 0 < L2 := by linarith only [hL2_4]
  have hM0_half : M0 * Real.sqrt ((P : ℝ) * L2) ≤ L2 / 2 := by
    have hsq : (M0 * Real.sqrt ((P : ℝ) * L2)) ^ 2 ≤ (L2 / 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have h1 : 4 * M0 ^ 2 * (P : ℝ) * L2 ≤ L2 * L2 := mul_le_mul_of_nonneg_right hL2_M0 hL2pos.le
      have e1 : M0 ^ 2 * ((P : ℝ) * L2) = (4 * M0 ^ 2 * (P : ℝ) * L2) / 4 := by ring
      have e2 : (L2 / 2) ^ 2 = L2 * L2 / 4 := by ring
      linarith only [h1, e1, e2]
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h1
    exact h1
  set i : ℕ := r - h with hidef
  have hh_cast : (h : ℝ) = (r : ℝ) - (i : ℝ) := by
    have hcast : ((r - h : ℕ) : ℝ) = (r : ℝ) - (h : ℝ) := Nat.cast_sub hhr
    rw [hidef, hcast]; ring
  have hh_le : (h : ℝ) ≤ Hc * Real.sqrt L2 := by
    have h1 : (h : ℝ) = ((r : ℝ) - (P : ℝ) * L2) - ((i : ℝ) - (P : ℝ) * L2) := by linarith only [hh_cast]
    have h2 : (h : ℝ) ≤ |(r : ℝ) - (P : ℝ) * L2| + |(i : ℝ) - (P : ℝ) * L2| := by
      calc (h : ℝ) ≤ |(h : ℝ)| := le_abs_self _
        _ ≤ _ := by rw [h1]; exact abs_sub _ _
    have hsq_PL2 : Real.sqrt ((P : ℝ) * L2) = Real.sqrt (P : ℝ) * Real.sqrt L2 :=
      Real.sqrt_mul hPpos.le L2
    have h3 : (M + M0) * Real.sqrt ((P : ℝ) * L2) = Hc * Real.sqrt L2 := by
      rw [hHcdef, hsq_PL2]; ring
    linarith only [h2, hr, hi_box, h3]
  have hi_lo : ((P : ℝ) / 2) * L2 ≤ (i : ℝ) := by
    have h1 := (abs_le.mp hi_box).1
    have hP3R : (3 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP3
    nlinarith only [h1, hM0_half, hP3R, hL2pos]
  have hi1 : 1 ≤ i := by
    have hP3R : (3 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP3
    have : (1 : ℝ) ≤ (i : ℝ) := by nlinarith only [hi_lo, hP3R, hL2_4]
    exact_mod_cast this
  have hi_hi : (i : ℝ) ≤ MainPeak.R_of b * L2 := by
    have h1 := (abs_le.mp hi_box).2
    unfold MainPeak.R_of
    linarith only [h1, hM0_half]
  have hbox : MainPeak.InSliceBox b Hc x h i := ⟨hh1, hi1, hh_le, hi_lo, hi_hi⟩
  have hS1 := hx1 x hx1' h i hbox
  have hS2 := hx2 x hx2' h i hi_box
  set M_app : ℝ := KcSatheShift.Afun false (bShift b) ((i : ℝ) / KcSatheShift.mb (bShift b) x) *
      (KcSatheShift.Hstar (bShift b) x i / (P : ℝ) ^ h) with hMapp
  set M_ref : ℝ := sliceMain b h i x with hMref
  have hMref_pos : 0 < M_ref := sliceMain_pos hb hbe hx16
  have hMapp_le : M_app ≤ (3 / 2) * M_ref := by
    have h1 := (abs_le.mp hS2).2
    have h2 : θ * M_ref ≤ (1 / 2) * M_ref := mul_le_mul_of_nonneg_right hθ12 hMref_pos.le
    linarith only [h1, h2]
  have hδ1_le : δ1 ≤ δ / 3 := min_le_left _ _
  have hθ_le : θ ≤ δ / 4 := min_le_left _ _
  have hS1' : |(sliceCount b h i x : ℝ) - M_app| ≤ (δ / 2) * M_ref := by
    rw [sliceCount_eq_card_slicePset hb h i x]
    have hMapp_nn : 0 ≤ M_app := by
      have h1 := (abs_le.mp hS2).1
      have h2 : θ * M_ref ≤ (1 / 2) * M_ref := mul_le_mul_of_nonneg_right hθ12 hMref_pos.le
      linarith only [h1, h2, hMref_pos]
    calc |((MainPeak.slicePset b h i x).card : ℝ) - M_app|
        ≤ δ1 * M_app := hS1
      _ ≤ (δ / 3) * ((3 / 2) * M_ref) := mul_le_mul hδ1_le hMapp_le hMapp_nn (by positivity)
      _ = (δ / 2) * M_ref := by ring
  have htri : |(sliceCount b h i x : ℝ) - M_ref| ≤
      |(sliceCount b h i x : ℝ) - M_app| + |M_app - M_ref| := by
    have h1 : (sliceCount b h i x : ℝ) - M_ref =
        ((sliceCount b h i x : ℝ) - M_app) + (M_app - M_ref) := by ring
    rw [h1]; exact abs_add_le _ _
  have hS2' : |M_app - M_ref| ≤ (δ / 4) * M_ref :=
    hS2.trans (mul_le_mul_of_nonneg_right hθ_le hMref_pos.le)
  have hδ_pos : 0 ≤ (δ / 4) * M_ref := by positivity
  linarith only [htri, hS1', hS2', hδ_pos]

end

end KcBeyondPbClt
