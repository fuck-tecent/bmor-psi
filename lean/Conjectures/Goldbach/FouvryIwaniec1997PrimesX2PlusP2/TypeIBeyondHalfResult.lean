import Mathlib
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.Basic
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIElementary
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeISmallD
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIBeyondHalf
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIBeyondHalfMain
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIBeyondHalfAssemble
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIBeyondHalfFinal
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIBeyondHalfTheorem
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIBeyondHalfComplete

open scoped BigOperators Classical
open Finset Filter Topology MeasureTheory ArithmeticFunction

namespace FouvryIwaniec1997

noncomputable section

/-! ### Dyadic Shell Type I Bound and Final `typeI_beyond_half` Theorem -/

/-- Dyadic shell bound on `∑_{d ∈ (D0, 2 D0], good} |divMassCong X d - (rho d / d) * (1/2) ∑ Λ(l) √(X - l^2)|`. -/
lemma dyadic_shell_cong_err :
    ∃ C : ℝ, 0 < C ∧ ∀ (X D0 : ℕ), 1000 ≤ X →
      (X : ℝ) ^ (1 / 4 : ℝ) ≤ (D0 : ℝ) → (D0 : ℝ) ≤ (X : ℝ) ^ (56 / 100 : ℝ) →
      ∑ d ∈ (Finset.Ioc D0 (2 * D0)).filter IsGoodModulus,
        |divMassCong X d - ((rhoSqNegOne d : ℝ) / (d : ℝ)) *
          ((1 / 2 : ℝ) * ∑ l ∈ (Finset.Icc 1 (Nat.sqrt X)).filter (fun l => l % 2 = 1),
            vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2))| ≤
        C * (X : ℝ) ^ (985 / 1000 : ℝ) := by
  obtain ⟨Cf, hCf, hfour⟩ := dyadic_fourier_sum_bound
  obtain ⟨Cd, hCd, hdiv⟩ := card_divisors_le_rpow (ε := 1 / 200) (by norm_num)
  obtain ⟨Klog1, hKlog1, hlog1⟩ := log_pow_le_rpow 1 (ε := 5 / 1000) (by norm_num)
  refine ⟨2 * Cf + 80 * Cd * Klog1 + 1, by positivity, fun X D0 hX hD0_lo hD0_hi => ?_⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hD0_ge1 : 1 ≤ D0 := by
    have : (1 : ℝ) ≤ (D0 : ℝ) := (Real.one_le_rpow hX1 (by norm_num)).trans hD0_lo
    exact_mod_cast this
  have hD0X : D0 ≤ X := by
    have : (D0 : ℝ) ≤ (X : ℝ) := hD0_hi.trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le hX1 (show (56 / 100 : ℝ) ≤ 1 by norm_num))
    exact_mod_cast this
  set δ : ℝ := (X : ℝ) ^ (-(85 / 1000 : ℝ))
  set H1 : ℕ := max 1 ⌊(X : ℝ) ^ (12 / 100 : ℝ)⌋₊
  set L : ℕ := Nat.sqrt X
  set Hset : Finset ℤ := (Finset.Icc (-(H1 : ℤ)) (H1 : ℤ)).filter (· ≠ 0)
  have hδpos : 0 < δ := Real.rpow_pos_of_pos hXpos _
  have hH1_ge1 : 1 ≤ H1 := le_max_left _ _
  -- Lower bound H1 ≥ (1/2) X^{12/100} (since 1000^{12/100} ≥ 512^{12/100} = 2^{108/100} ≥ 2!)
  have hH1_lo : (1 / 2 : ℝ) * (X : ℝ) ^ (12 / 100 : ℝ) ≤ (H1 : ℝ) := by
    have hX12_ge2 : (2 : ℝ) ≤ (X : ℝ) ^ (12 / 100 : ℝ) := by
      have h512 : (512 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 512 ≤ X)
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ ((9 : ℕ) * (12 / 100 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = ((2 : ℝ) ^ (9 : ℕ)) ^ (12 / 100 : ℝ) := by
            rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
        _ = (512 : ℝ) ^ (12 / 100 : ℝ) := by norm_num
        _ ≤ (X : ℝ) ^ (12 / 100 : ℝ) := Real.rpow_le_rpow (by norm_num) h512 (by norm_num)
    have hfl : (X : ℝ) ^ (12 / 100 : ℝ) - 1 ≤ (⌊(X : ℝ) ^ (12 / 100 : ℝ)⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one ((X : ℝ) ^ (12 / 100 : ℝ))]
    have hleH : (⌊(X : ℝ) ^ (12 / 100 : ℝ)⌋₊ : ℝ) ≤ (H1 : ℝ) := by exact_mod_cast le_max_right 1 _
    linarith
  have htail_coef : 2 / (δ ^ 4 * (H1 : ℝ) ^ 4) ≤ 32 * δ := by
    have hδH : (1 / 2 : ℝ) * (X : ℝ) ^ (35 / 1000 : ℝ) ≤ δ * (H1 : ℝ) := by
      calc (1 / 2 : ℝ) * (X : ℝ) ^ (35 / 1000 : ℝ)
          = δ * ((1 / 2 : ℝ) * (X : ℝ) ^ (12 / 100 : ℝ)) := by
            dsimp only [δ]; rw [mul_left_comm, ← Real.rpow_add hXpos]; norm_num
        _ ≤ δ * (H1 : ℝ) := mul_le_mul_of_nonneg_left hH1_lo hδpos.le
    have hpow4 : (1 / 16 : ℝ) * (X : ℝ) ^ (14 / 100 : ℝ) ≤ δ ^ 4 * (H1 : ℝ) ^ 4 := by
      have h1 := pow_le_pow_left₀ (by positivity) hδH 4
      rw [mul_pow, mul_pow] at h1
      have h2 : ((X : ℝ) ^ (35 / 1000 : ℝ)) ^ 4 = (X : ℝ) ^ (14 / 100 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
      have h3 : ((1 / 2 : ℝ) ^ 4) = 1 / 16 := by norm_num
      rw [h2, h3] at h1; exact h1
    have hinv_le : 2 / (δ ^ 4 * (H1 : ℝ) ^ 4) ≤ 32 * (X : ℝ) ^ (-(14 / 100 : ℝ)) := by
      calc 2 / (δ ^ 4 * (H1 : ℝ) ^ 4)
          ≤ 2 / ((1 / 16 : ℝ) * (X : ℝ) ^ (14 / 100 : ℝ)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow4
        _ = 32 * (X : ℝ) ^ (-(14 / 100 : ℝ)) := by
            rw [Real.rpow_neg hXpos.le]; field_simp; ring
    have hcmp : (X : ℝ) ^ (-(14 / 100 : ℝ)) ≤ δ :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    linarith
  -- Define b_up and b_lo and check monotonicity conditions for dyadic_fourier_sum_bound
  let b_up : ℕ → ℕ → ℝ := fun d l => Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) / (2 * (d : ℝ)) + 2 * δ
  let b_lo : ℕ → ℕ → ℝ := fun d l => max (2 * δ) (Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) / (2 * (d : ℝ)) - 2 * δ)
  have hmono_up : ∀ d ∈ (Finset.Ioc D0 (2 * D0)).filter IsGoodModulus,
      ∀ l ∈ Finset.Icc 1 (L - 1),
        0 ≤ b_up d l - b_up d (l + 1) ∧
        b_up d l - b_up d (l + 1) ≤
          (Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) - Real.sqrt ((X : ℝ) - ((l + 1 : ℕ) : ℝ) ^ 2)) / (2 * (d : ℝ)) := by
    intro d hd l _
    have hdpos : (0 : ℝ) < (d : ℝ) := by
      have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hd).1).1; exact_mod_cast (by omega : 0 < d)
    have heq : b_up d l - b_up d (l + 1) =
        (Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) - Real.sqrt ((X : ℝ) - ((l + 1 : ℕ) : ℝ) ^ 2)) / (2 * (d : ℝ)) := by
      dsimp only [b_up]; ring
    rw [heq]
    have hle : (X : ℝ) - ((l + 1 : ℕ) : ℝ) ^ 2 ≤ (X : ℝ) - (l : ℝ) ^ 2 := by
      have : (l : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ l
      nlinarith
    exact ⟨div_nonneg (sub_nonneg.2 (Real.sqrt_le_sqrt hle)) (by positivity), le_rfl⟩
  have hmono_lo : ∀ d ∈ (Finset.Ioc D0 (2 * D0)).filter IsGoodModulus,
      ∀ l ∈ Finset.Icc 1 (L - 1),
        0 ≤ b_lo d l - b_lo d (l + 1) ∧
        b_lo d l - b_lo d (l + 1) ≤
          (Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) - Real.sqrt ((X : ℝ) - ((l + 1 : ℕ) : ℝ) ^ 2)) / (2 * (d : ℝ)) := by
    intro d hd l _
    have hdpos : (0 : ℝ) < (d : ℝ) := by
      have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hd).1).1; exact_mod_cast (by omega : 0 < d)
    set u := Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) / (2 * (d : ℝ)) - 2 * δ
    set v := Real.sqrt ((X : ℝ) - ((l + 1 : ℕ) : ℝ) ^ 2) / (2 * (d : ℝ)) - 2 * δ
    have hvu : v ≤ u := by
      dsimp only [u, v]
      have hle : (X : ℝ) - ((l + 1 : ℕ) : ℝ) ^ 2 ≤ (X : ℝ) - (l : ℝ) ^ 2 := by
        have : (l : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ l
        nlinarith
      linarith [div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hle) (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ))]
    have huv_eq : u - v =
        (Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) - Real.sqrt ((X : ℝ) - ((l + 1 : ℕ) : ℝ) ^ 2)) / (2 * (d : ℝ)) := by
      dsimp only [u, v]; ring
    change 0 ≤ max (2 * δ) u - max (2 * δ) v ∧ max (2 * δ) u - max (2 * δ) v ≤ _
    rw [← huv_eq]
    rcases le_total (2 * δ) u with h1 | h1 <;> rcases le_total (2 * δ) v with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2]; exact ⟨by linarith, le_rfl⟩
    · rw [max_eq_right h1, max_eq_left h2]; exact ⟨by linarith, by linarith⟩
    · rw [max_eq_left h1, max_eq_left (hvu.trans h1)]; exact ⟨by linarith, by linarith⟩
    · rw [max_eq_left h1, max_eq_left (hvu.trans h1)]; exact ⟨by linarith, by linarith⟩
  -- Pointwise sandwich bound for every d ∈ (Ioc D0 (2 * D0)).filter IsGoodModulus!
  let Fsum (a0 : ℝ) (b0 : ℕ → ℕ → ℝ) (d : ℕ) : ℂ :=
    ∑ r ∈ (Finset.range d).filter (fun r => (r ^ 2 + 1) % d = 0),
      ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1),
        ((vonMangoldt l : ℝ) : ℂ) *
          ∑ h ∈ Hset, stepCoeff a0 (b0 d l) h * (boxMult δ h) ^ 4 *
            e1 ((h : ℝ) * (((r * ((d + 1) / 2) * l : ℕ) : ℝ) / (d : ℝ)))
  have hpt_d : ∀ d ∈ (Finset.Ioc D0 (2 * D0)).filter IsGoodModulus,
      |divMassCong X d - ((rhoSqNegOne d : ℝ) / (d : ℝ)) *
        ((1 / 2 : ℝ) * ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1),
          vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2))| ≤
      36 * δ * (rhoSqNegOne d : ℝ) * (∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1), vonMangoldt l) +
        ‖Fsum (-2 * δ) b_up d‖ + ‖Fsum (2 * δ) b_lo d‖ := by
    intro d hd
    have hdg : IsGoodModulus d := (Finset.mem_filter.1 hd).2
    have hd1 : 1 ≤ d := hdg.1
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    set R := (Finset.range d).filter (fun r => (r ^ 2 + 1) % d = 0)
    set Ls := (Finset.Icc 1 L).filter (fun l => l % 2 = 1)
    -- Rewrite main term as ∑_{r ∈ R} ∑_{l ∈ Ls} Λ(l) * (√(X - l^2) / (2 d))
    have hmain_eq : ((rhoSqNegOne d : ℝ) / (d : ℝ)) *
        ((1 / 2 : ℝ) * ∑ l ∈ Ls, vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)) =
        ∑ _r ∈ R, ∑ l ∈ Ls, vonMangoldt l * (Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) / (2 * (d : ℝ))) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hR : (R.card : ℝ) = (rhoSqNegOne d : ℝ) := rfl
      rw [hR, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    -- Pointwise upper & lower bounds for each r ∈ R, l ∈ Ls!
    have hup_pt : ∀ r ∈ R, ∀ l ∈ Ls,
        vonMangoldt l * (((Finset.Icc 1 (Nat.sqrt (X - l ^ 2) / 2)).filter
            (fun k => k % d = (r * ((d + 1) / 2) * l) % d)).card : ℝ) -
          vonMangoldt l * (Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) / (2 * (d : ℝ))) ≤
        vonMangoldt l * (36 * δ) +
          (((vonMangoldt l : ℝ) : ℂ) * ∑ h ∈ Hset, stepCoeff (-2 * δ) (b_up d l) h * (boxMult δ h) ^ 4 *
            e1 ((h : ℝ) * (((r * ((d + 1) / 2) * l : ℕ) : ℝ) / (d : ℝ)))).re := by
      intro r _ l hl
      have hl_sq : l ^ 2 ≤ X := by simpa [sq] using Nat.le_sqrt.1 (Finset.mem_Icc.1 (Finset.mem_filter.1 hl).1).2
      set B : ℝ := Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) / (2 * (d : ℝ))
      set x : ℝ := ((r * ((d + 1) / 2) * l : ℕ) : ℝ) / (d : ℝ)
      rw [card_Icc_mod_eq_stepPer_sqrt X l d _ hl_sq hd1]
      have h1 : stepPer 0 B x ≤ (smoothStep4 (-2 * δ) (b_up d l) δ x).re :=
        stepPer_le_smoothStep4_re hδpos x
      have hab : -2 * δ ≤ b_up d l := by
        dsimp only [b_up]
        have hBnn : 0 ≤ Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) / (2 * (d : ℝ)) := by positivity
        linarith
      have htr := smoothStep4_trunc_err hab hδpos H1 hH1_ge1 x
      have hre_tr : (smoothStep4 (-2 * δ) (b_up d l) δ x).re - (b_up d l - (-2 * δ)) -
          (∑ h ∈ Hset, stepCoeff (-2 * δ) (b_up d l) h * (boxMult δ h) ^ 4 * e1 ((h : ℝ) * x)).re ≤
          2 / (δ ^ 4 * (H1 : ℝ) ^ 4) := by
        have := (Complex.re_le_norm _).trans htr
        simpa [Complex.sub_re, Complex.ofReal_re] using this
      have hb_diff : b_up d l - (-2 * δ) = B + 4 * δ := by dsimp only [b_up, B]; ring
      have hstep_le : stepPer 0 B x - B ≤ 36 * δ +
          (∑ h ∈ Hset, stepCoeff (-2 * δ) (b_up d l) h * (boxMult δ h) ^ 4 * e1 ((h : ℝ) * x)).re := by
        linarith [h1, hre_tr, hb_diff, htail_coef]
      have hmul := mul_le_mul_of_nonneg_left hstep_le (vonMangoldt_nonneg (n := l))
      rw [mul_sub, mul_add] at hmul
      rw [Complex.re_ofReal_mul]; exact hmul
    have hlo_pt : ∀ r ∈ R, ∀ l ∈ Ls,
        vonMangoldt l * (Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) / (2 * (d : ℝ))) -
          vonMangoldt l * (((Finset.Icc 1 (Nat.sqrt (X - l ^ 2) / 2)).filter
            (fun k => k % d = (r * ((d + 1) / 2) * l) % d)).card : ℝ) ≤
        vonMangoldt l * (36 * δ) -
          (((vonMangoldt l : ℝ) : ℂ) * ∑ h ∈ Hset, stepCoeff (2 * δ) (b_lo d l) h * (boxMult δ h) ^ 4 *
            e1 ((h : ℝ) * (((r * ((d + 1) / 2) * l : ℕ) : ℝ) / (d : ℝ)))).re := by
      intro r _ l hl
      have hl_sq : l ^ 2 ≤ X := by simpa [sq] using Nat.le_sqrt.1 (Finset.mem_Icc.1 (Finset.mem_filter.1 hl).1).2
      set B : ℝ := Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) / (2 * (d : ℝ))
      set x : ℝ := ((r * ((d + 1) / 2) * l : ℕ) : ℝ) / (d : ℝ)
      rw [card_Icc_mod_eq_stepPer_sqrt X l d _ hl_sq hd1]
      have h1 : (smoothStep4 (2 * δ) (b_lo d l) δ x).re ≤ stepPer 0 B x :=
        smoothStep4_re_le_stepPer hδpos x
      have hab : 2 * δ ≤ b_lo d l := le_max_left _ _
      have htr := smoothStep4_trunc_err hab hδpos H1 hH1_ge1 x
      have hre_tr : -(2 / (δ ^ 4 * (H1 : ℝ) ^ 4)) ≤
          (smoothStep4 (2 * δ) (b_lo d l) δ x).re - (b_lo d l - 2 * δ) -
          (∑ h ∈ Hset, stepCoeff (2 * δ) (b_lo d l) h * (boxMult δ h) ^ 4 * e1 ((h : ℝ) * x)).re := by
        set z := smoothStep4 (2 * δ) (b_lo d l) δ x - ((b_lo d l - 2 * δ : ℝ) : ℂ) -
          ∑ h ∈ Hset, stepCoeff (2 * δ) (b_lo d l) h * (boxMult δ h) ^ 4 * e1 ((h : ℝ) * x)
        have hneg : -z.re ≤ ‖z‖ := by linarith [(abs_le.1 (Complex.abs_re_le_norm z)).1]
        have := hneg.trans htr
        simp only [z, Complex.sub_re, Complex.ofReal_re] at this
        linarith
      have hb_ge : B - 4 * δ ≤ b_lo d l - 2 * δ := by
        have : B - 2 * δ ≤ b_lo d l := le_max_right _ _
        linarith
      have hstep_le : B - stepPer 0 B x ≤ 36 * δ -
          (∑ h ∈ Hset, stepCoeff (2 * δ) (b_lo d l) h * (boxMult δ h) ^ 4 * e1 ((h : ℝ) * x)).re := by
        linarith [h1, hre_tr, hb_ge, htail_coef]
      have hmul := mul_le_mul_of_nonneg_left hstep_le (vonMangoldt_nonneg (n := l))
      rw [mul_sub, mul_sub] at hmul
      rw [Complex.re_ofReal_mul]; exact hmul
    -- Sum hup_pt and hlo_pt over r ∈ R and l ∈ Ls!
    rw [abs_le]
    have hconst_sum : ∑ _r ∈ R, ∑ l ∈ Ls, vonMangoldt l * (36 * δ) =
        36 * δ * (rhoSqNegOne d : ℝ) * (∑ l ∈ Ls, vonMangoldt l) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
      change (rhoSqNegOne d : ℝ) * ((∑ l ∈ Ls, vonMangoldt l) * (36 * δ)) = _
      ring
    constructor
    · have hsum_lo : ((rhoSqNegOne d : ℝ) / (d : ℝ)) *
          ((1 / 2 : ℝ) * ∑ l ∈ Ls, vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)) - divMassCong X d ≤
          36 * δ * (rhoSqNegOne d : ℝ) * (∑ l ∈ Ls, vonMangoldt l) - (Fsum (2 * δ) b_lo d).re := by
        rw [hmain_eq, divMassCong, ← Finset.sum_sub_distrib]
        calc ∑ r ∈ R, ((∑ l ∈ Ls, vonMangoldt l * (Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) / (2 * (d : ℝ)))) -
              ∑ l ∈ Ls, vonMangoldt l * (((Finset.Icc 1 (Nat.sqrt (X - l ^ 2) / 2)).filter
                (fun k => k % d = (r * ((d + 1) / 2) * l) % d)).card : ℝ))
            = ∑ r ∈ R, ∑ l ∈ Ls, (vonMangoldt l * (Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) / (2 * (d : ℝ))) -
                vonMangoldt l * (((Finset.Icc 1 (Nat.sqrt (X - l ^ 2) / 2)).filter
                  (fun k => k % d = (r * ((d + 1) / 2) * l) % d)).card : ℝ)) := by
              refine Finset.sum_congr rfl fun r _ => by rw [← Finset.sum_sub_distrib]
          _ ≤ ∑ r ∈ R, ∑ l ∈ Ls, (vonMangoldt l * (36 * δ) -
                (((vonMangoldt l : ℝ) : ℂ) * ∑ h ∈ Hset, stepCoeff (2 * δ) (b_lo d l) h * (boxMult δ h) ^ 4 *
                  e1 ((h : ℝ) * (((r * ((d + 1) / 2) * l : ℕ) : ℝ) / (d : ℝ)))).re) :=
              Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun l hl => hlo_pt r hr l hl
          _ = 36 * δ * (rhoSqNegOne d : ℝ) * (∑ l ∈ Ls, vonMangoldt l) - (Fsum (2 * δ) b_lo d).re := by
              simp_rw [Finset.sum_sub_distrib, hconst_sum, ← Complex.re_sum]
              rfl
      have hre_bd : -(Fsum (2 * δ) b_lo d).re ≤ ‖Fsum (2 * δ) b_lo d‖ := by
        linarith [(abs_le.1 (Complex.abs_re_le_norm (Fsum (2 * δ) b_lo d))).1]
      linarith [norm_nonneg (Fsum (-2 * δ) b_up d)]
    · have hsum_up : divMassCong X d - ((rhoSqNegOne d : ℝ) / (d : ℝ)) *
          ((1 / 2 : ℝ) * ∑ l ∈ Ls, vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)) ≤
          36 * δ * (rhoSqNegOne d : ℝ) * (∑ l ∈ Ls, vonMangoldt l) + (Fsum (-2 * δ) b_up d).re := by
        rw [hmain_eq, divMassCong, ← Finset.sum_sub_distrib]
        calc ∑ r ∈ R, ((∑ l ∈ Ls, vonMangoldt l * (((Finset.Icc 1 (Nat.sqrt (X - l ^ 2) / 2)).filter
                (fun k => k % d = (r * ((d + 1) / 2) * l) % d)).card : ℝ)) -
              ∑ l ∈ Ls, vonMangoldt l * (Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) / (2 * (d : ℝ))))
            = ∑ r ∈ R, ∑ l ∈ Ls, (vonMangoldt l * (((Finset.Icc 1 (Nat.sqrt (X - l ^ 2) / 2)).filter
                  (fun k => k % d = (r * ((d + 1) / 2) * l) % d)).card : ℝ) -
                vonMangoldt l * (Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) / (2 * (d : ℝ)))) := by
              refine Finset.sum_congr rfl fun r _ => by rw [← Finset.sum_sub_distrib]
          _ ≤ ∑ r ∈ R, ∑ l ∈ Ls, (vonMangoldt l * (36 * δ) +
                (((vonMangoldt l : ℝ) : ℂ) * ∑ h ∈ Hset, stepCoeff (-2 * δ) (b_up d l) h * (boxMult δ h) ^ 4 *
                  e1 ((h : ℝ) * (((r * ((d + 1) / 2) * l : ℕ) : ℝ) / (d : ℝ)))).re) :=
              Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun l hl => hup_pt r hr l hl
          _ = 36 * δ * (rhoSqNegOne d : ℝ) * (∑ l ∈ Ls, vonMangoldt l) + (Fsum (-2 * δ) b_up d).re := by
              simp_rw [Finset.sum_add_distrib, hconst_sum, ← Complex.re_sum]
              rfl
      have hre_bd : (Fsum (-2 * δ) b_up d).re ≤ ‖Fsum (-2 * δ) b_up d‖ := Complex.re_le_norm _
      linarith [norm_nonneg (Fsum (2 * δ) b_lo d)]
  -- Sum hpt_d over d ∈ (Ioc D0 (2 * D0)).filter IsGoodModulus!
  have hF_up := hfour X D0 (-2 * δ) b_up hX hD0_lo hD0_hi hmono_up
  have hF_lo := hfour X D0 (2 * δ) b_lo hX hD0_lo hD0_hi hmono_lo
  have hsum_von : ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1), vonMangoldt l ≤
      Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
    calc ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1), vonMangoldt l
        ≤ ∑ l ∈ Finset.Icc 1 L, vonMangoldt l :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => vonMangoldt_nonneg
      _ ≤ ∑ _l ∈ Finset.Icc 1 L, Real.log (X : ℝ) := by
          refine Finset.sum_le_sum fun l hl => ?_
          rcases Finset.mem_Icc.1 hl with ⟨hl1, hlL⟩
          exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hl1)
            (by exact_mod_cast (hlL.trans (Nat.sqrt_le_self X))))
      _ = (L : ℝ) * Real.log (X : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
      _ ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg hX1)
          rw [Real.le_sqrt (by positivity) hXpos.le, sq]; exact_mod_cast Nat.sqrt_le X
  have hsum_rho : ∑ d ∈ (Finset.Ioc D0 (2 * D0)).filter IsGoodModulus, (rhoSqNegOne d : ℝ) ≤
      2 * Cd * (X : ℝ) ^ (565 / 1000 : ℝ) := by
    have h2pow : (2 : ℝ) ^ (1 / 200 : ℝ) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 200 : ℝ) ≤ 1)
    calc ∑ d ∈ (Finset.Ioc D0 (2 * D0)).filter IsGoodModulus, (rhoSqNegOne d : ℝ)
        ≤ ∑ _d ∈ Finset.Ioc D0 (2 * D0), (2 * Cd * (X : ℝ) ^ (1 / 200 : ℝ)) := by
          refine (Finset.sum_le_sum fun d hd => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
          rcases Finset.mem_filter.1 hd with ⟨hdIoc, hdg⟩
          rcases Finset.mem_Ioc.1 hdIoc with ⟨hd_gt, hd_le⟩
          have h1 : (rhoSqNegOne d : ℝ) ≤ ((Nat.divisors d).card : ℝ) := by
            exact_mod_cast rhoSqNegOne_le_card_divisors hdg
          have h2 : ((Nat.divisors d).card : ℝ) ≤ Cd * (d : ℝ) ^ (1 / 200 : ℝ) := hdiv d (by omega)
          have hd2X : (d : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (hd_le.trans (by omega : 2 * D0 ≤ 2 * X))
          have h3 : (d : ℝ) ^ (1 / 200 : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 200 : ℝ) := by
            calc (d : ℝ) ^ (1 / 200 : ℝ) ≤ (2 * (X : ℝ)) ^ (1 / 200 : ℝ) :=
                  Real.rpow_le_rpow (by positivity) hd2X (by norm_num)
              _ = (2 : ℝ) ^ (1 / 200 : ℝ) * (X : ℝ) ^ (1 / 200 : ℝ) := Real.mul_rpow (by norm_num) hXpos.le
              _ ≤ 2 * (X : ℝ) ^ (1 / 200 : ℝ) := mul_le_mul_of_nonneg_right h2pow (by positivity)
          exact h1.trans (h2.trans (by nlinarith [hCd]))
      _ = 2 * Cd * (D0 : ℝ) * (X : ℝ) ^ (1 / 200 : ℝ) := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
          have : ((2 * D0 - D0 : ℕ) : ℝ) = (D0 : ℝ) := by exact_mod_cast (show 2 * D0 - D0 = D0 by omega)
          rw [this]; ring
      _ ≤ 2 * Cd * (X : ℝ) ^ (56 / 100 : ℝ) * (X : ℝ) ^ (1 / 200 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD0_hi (by positivity)) (by positivity)
      _ = 2 * Cd * (X : ℝ) ^ (565 / 1000 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hXpos]; norm_num
  have hlogX := hlog1 (X : ℝ) (by exact_mod_cast (by omega : 4 ≤ X))
  rw [pow_one] at hlogX
  have hshift_bd : 36 * δ * (∑ d ∈ (Finset.Ioc D0 (2 * D0)).filter IsGoodModulus, (rhoSqNegOne d : ℝ)) *
      (∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1), vonMangoldt l) ≤
      72 * Cd * Klog1 * (X : ℝ) ^ (985 / 1000 : ℝ) := by
    have hexp : δ * (X : ℝ) ^ (565 / 1000 : ℝ) * Real.sqrt (X : ℝ) * (X : ℝ) ^ (5 / 1000 : ℝ) =
        (X : ℝ) ^ (985 / 1000 : ℝ) := by
      dsimp only [δ]; rw [Real.sqrt_eq_rpow, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
      norm_num
    calc 36 * δ * (∑ d ∈ (Finset.Ioc D0 (2 * D0)).filter IsGoodModulus, (rhoSqNegOne d : ℝ)) *
            (∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1), vonMangoldt l)
        ≤ 36 * δ * (2 * Cd * (X : ℝ) ^ (565 / 1000 : ℝ)) * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsum_rho (by positivity)) hsum_von
            (Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg) (by positivity)
      _ ≤ 36 * δ * (2 * Cd * (X : ℝ) ^ (565 / 1000 : ℝ)) * (Real.sqrt (X : ℝ) * (Klog1 * (X : ℝ) ^ (5 / 1000 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogX (by positivity)) (by positivity)
      _ = 72 * Cd * Klog1 * (δ * (X : ℝ) ^ (565 / 1000 : ℝ) * Real.sqrt (X : ℝ) * (X : ℝ) ^ (5 / 1000 : ℝ)) := by ring
      _ = 72 * Cd * Klog1 * (X : ℝ) ^ (985 / 1000 : ℝ) := by rw [hexp]
  calc _ ≤ ∑ d ∈ (Finset.Ioc D0 (2 * D0)).filter IsGoodModulus,
            (36 * δ * (rhoSqNegOne d : ℝ) * (∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1), vonMangoldt l) +
              ‖Fsum (-2 * δ) b_up d‖ + ‖Fsum (2 * δ) b_lo d‖) := Finset.sum_le_sum hpt_d
    _ = 36 * δ * (∑ d ∈ (Finset.Ioc D0 (2 * D0)).filter IsGoodModulus, (rhoSqNegOne d : ℝ)) *
          (∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1), vonMangoldt l) +
        (∑ d ∈ (Finset.Ioc D0 (2 * D0)).filter IsGoodModulus, ‖Fsum (-2 * δ) b_up d‖) +
        (∑ d ∈ (Finset.Ioc D0 (2 * D0)).filter IsGoodModulus, ‖Fsum (2 * δ) b_lo d‖) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ 72 * Cd * Klog1 * (X : ℝ) ^ (985 / 1000 : ℝ) + Cf * (X : ℝ) ^ (985 / 1000 : ℝ) + Cf * (X : ℝ) ^ (985 / 1000 : ℝ) :=
          (add_le_add (add_le_add hshift_bd hF_up) hF_lo)
    _ ≤ (2 * Cf + 80 * Cd * Klog1 + 1) * (X : ℝ) ^ (985 / 1000 : ℝ) := by
          rw [← add_mul, ← add_mul]
          exact mul_le_mul_of_nonneg_right (by nlinarith only [hCf, hCd, hKlog1]) (by positivity)

/-- **Pillar 1 Main Theorem (`typeI_beyond_half`)**:
Level of distribution beyond `X^{1/2}` up to `D = ⌊X^{56/100}⌋₊` with power saving `O(X^{99/100})`! -/
theorem typeI_beyond_half :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 16 ≤ X →
      ∑ d ∈ (Finset.Icc 1 ⌊(X : ℝ) ^ (56 / 100 : ℝ)⌋₊).filter IsGoodModulus,
        |divMass X d - ((rhoSqNegOne d : ℝ) / (d : ℝ)) * totalMass X| ≤
        C * (X : ℝ) ^ (99 / 100 : ℝ) := by
  obtain ⟨Csm, hCsm, hsmall⟩ := typeI_small_d_sum
  obtain ⟨Csh, hCsh, hshell⟩ := dyadic_shell_cong_err
  obtain ⟨Cdc, hCdc, hcong_drop⟩ := divMassCong_sub_divMass_sum_le
  obtain ⟨Ctot, hCtot, htot⟩ := totalMass_asymp
  obtain ⟨Csq, hCsq, hsqrt⟩ := sum_odd_vonMangoldt_sqrt_asymp
  obtain ⟨Cd, hCd, hdiv⟩ := card_divisors_le_rpow (ε := 1 / 200) (by norm_num)
  obtain ⟨Klog1, hKlog1, hlog1⟩ := log_pow_le_rpow 1 (ε := 5 / 1000) (by norm_num)
  obtain ⟨Klog4, hKlog4, hlog4⟩ := log_pow_le_rpow 4 (ε := 1 / 10) (by norm_num)
  -- Finite-range constant for 16 ≤ X < 1000
  let C_fin : ℝ := (Finset.Ico (16 : ℕ) 1000).sum (fun X =>
    ∑ d ∈ (Finset.Icc 1 ⌊(X : ℝ) ^ (56 / 100 : ℝ)⌋₊).filter IsGoodModulus,
      |divMass X d - ((rhoSqNegOne d : ℝ) / (d : ℝ)) * totalMass X|)
  let C_big : ℝ := 2 * Csm + 3 * Csh * Klog1 + Cdc + 4 * Cd * (Ctot + Csq) * Klog4 + 1
  refine ⟨max C_fin C_big + 1, by positivity, fun X hX => ?_⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  by_cases hX1000 : X < 1000
  · have hmem : X ∈ Finset.Ico 16 1000 := Finset.mem_Ico.2 ⟨hX, hX1000⟩
    have hle_fin : ∑ d ∈ (Finset.Icc 1 ⌊(X : ℝ) ^ (56 / 100 : ℝ)⌋₊).filter IsGoodModulus,
        |divMass X d - ((rhoSqNegOne d : ℝ) / (d : ℝ)) * totalMass X| ≤ C_fin := by
      dsimp only [C_fin]
      exact Finset.single_le_sum
        (f := fun Y : ℕ => ∑ d ∈ (Finset.Icc 1 ⌊(Y : ℝ) ^ (56 / 100 : ℝ)⌋₊).filter IsGoodModulus,
          |divMass Y d - ((rhoSqNegOne d : ℝ) / (d : ℝ)) * totalMass Y|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hmem
    have hpow1 : (1 : ℝ) ≤ (X : ℝ) ^ (99 / 100 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
    have hCfin_nn : 0 ≤ C_fin := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hmax : C_fin ≤ max C_fin C_big + 1 := by linarith only [le_max_left C_fin C_big]
    calc _ ≤ C_fin := hle_fin
      _ ≤ (max C_fin C_big + 1) * 1 := by linarith only [hmax]
      _ ≤ (max C_fin C_big + 1) * (X : ℝ) ^ (99 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_left hpow1 (by linarith only [hCfin_nn, hmax])
  · push Not at hX1000
    set D : ℕ := ⌊(X : ℝ) ^ (56 / 100 : ℝ)⌋₊
    set Dsm : ℕ := ⌊(X : ℝ) ^ (47 / 100 : ℝ)⌋₊
    have hDsm_le_D : Dsm ≤ D :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
    have hD_le_X : D ≤ X := Nat.floor_le_of_le (by
      simpa using Real.rpow_le_rpow_of_exponent_le hX1 (show (56 / 100 : ℝ) ≤ 1 by norm_num))
    have hDsm_le_X : Dsm ≤ X := hDsm_le_D.trans hD_le_X
    -- Split Icc 1 D = Icc 1 Dsm ∪ Ioc Dsm D
    have hsplit_D : ∑ d ∈ (Finset.Icc 1 D).filter IsGoodModulus,
          |divMass X d - ((rhoSqNegOne d : ℝ) / (d : ℝ)) * totalMass X| =
        (∑ d ∈ (Finset.Icc 1 Dsm).filter IsGoodModulus,
          |divMass X d - ((rhoSqNegOne d : ℝ) / (d : ℝ)) * totalMass X|) +
        (∑ d ∈ (Finset.Ioc Dsm D).filter IsGoodModulus,
          |divMass X d - ((rhoSqNegOne d : ℝ) / (d : ℝ)) * totalMass X|) := by
      rw [← Finset.sum_union]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext d; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hg⟩
          by_cases h : d ≤ Dsm
          · left; exact ⟨⟨h1, h⟩, hg⟩
          · right; exact ⟨⟨by omega, h2⟩, hg⟩
        · rintro (⟨⟨h1, h2⟩, hg⟩ | ⟨⟨h1, h2⟩, hg⟩) <;> exact ⟨⟨by omega, by omega⟩, hg⟩
      · rw [Finset.disjoint_left]; intro d hd1 hd2
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hd1 hd2; omega
    rw [hsplit_D]
    -- Part A: small d ≤ Dsm via typeI_small_d_sum!
    have hpartA : ∑ d ∈ (Finset.Icc 1 Dsm).filter IsGoodModulus,
        |divMass X d - ((rhoSqNegOne d : ℝ) / (d : ℝ)) * totalMass X| ≤
        2 * Csm * (X : ℝ) ^ (99 / 100 : ℝ) := by
      have h1 := hsmall X Dsm (by omega) hDsm_le_X
      have hDsm_le : (Dsm : ℝ) ≤ (X : ℝ) ^ (47 / 100 : ℝ) := Nat.floor_le (by positivity)
      have ht1 : (Dsm : ℝ) * (X : ℝ) ^ (51 / 100 : ℝ) ≤ (X : ℝ) ^ (99 / 100 : ℝ) := by
        calc (Dsm : ℝ) * (X : ℝ) ^ (51 / 100 : ℝ)
            ≤ (X : ℝ) ^ (47 / 100 : ℝ) * (X : ℝ) ^ (51 / 100 : ℝ) :=
              mul_le_mul_of_nonneg_right hDsm_le (by positivity)
          _ = (X : ℝ) ^ (98 / 100 : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
          _ ≤ (X : ℝ) ^ (99 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      have ht2 : (X : ℝ) ^ (7 / 8 : ℝ) ≤ (X : ℝ) ^ (99 / 100 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      calc _ ≤ Csm * ((Dsm : ℝ) * (X : ℝ) ^ (51 / 100 : ℝ) + (X : ℝ) ^ (7 / 8 : ℝ)) := h1
        _ ≤ Csm * ((X : ℝ) ^ (99 / 100 : ℝ) + (X : ℝ) ^ (99 / 100 : ℝ)) :=
            mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) hCsm.le
        _ = 2 * Csm * (X : ℝ) ^ (99 / 100 : ℝ) := by ring
    -- Part B: large d ∈ (Dsm, D] via triangle inequality + dyadic cover!
    set M_sqrt : ℝ := (1 / 2 : ℝ) * ∑ l ∈ (Finset.Icc 1 (Nat.sqrt X)).filter (fun l => l % 2 = 1),
      vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)
    have htri_B : ∑ d ∈ (Finset.Ioc Dsm D).filter IsGoodModulus,
          |divMass X d - ((rhoSqNegOne d : ℝ) / (d : ℝ)) * totalMass X| ≤
        (∑ d ∈ (Finset.Icc 1 D).filter IsGoodModulus, |divMassCong X d - divMass X d|) +
        (∑ d ∈ (Finset.Ioc Dsm D).filter IsGoodModulus, |divMassCong X d - ((rhoSqNegOne d : ℝ) / (d : ℝ)) * M_sqrt|) +
        (∑ d ∈ (Finset.Icc 1 D).filter IsGoodModulus, ((rhoSqNegOne d : ℝ) / (d : ℝ)) * |M_sqrt - totalMass X|) := by
      have hsub1 : (Finset.Ioc Dsm D).filter IsGoodModulus ⊆ (Finset.Icc 1 D).filter IsGoodModulus := by
        intro d hd; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hd ⊢
        exact ⟨⟨by omega, hd.1.2⟩, hd.2⟩
      calc ∑ d ∈ (Finset.Ioc Dsm D).filter IsGoodModulus,
              |divMass X d - ((rhoSqNegOne d : ℝ) / (d : ℝ)) * totalMass X|
          ≤ ∑ d ∈ (Finset.Ioc Dsm D).filter IsGoodModulus,
              (|divMassCong X d - divMass X d| +
               |divMassCong X d - ((rhoSqNegOne d : ℝ) / (d : ℝ)) * M_sqrt| +
               ((rhoSqNegOne d : ℝ) / (d : ℝ)) * |M_sqrt - totalMass X|) := by
            refine Finset.sum_le_sum fun d _ => ?_
            have hr : |((rhoSqNegOne d : ℝ) / (d : ℝ)) * M_sqrt - ((rhoSqNegOne d : ℝ) / (d : ℝ)) * totalMass X| =
                ((rhoSqNegOne d : ℝ) / (d : ℝ)) * |M_sqrt - totalMass X| := by
              rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
            have h1 := abs_sub_le (divMass X d) (divMassCong X d) (((rhoSqNegOne d : ℝ) / (d : ℝ)) * totalMass X)
            have h2 := abs_sub_le (divMassCong X d) (((rhoSqNegOne d : ℝ) / (d : ℝ)) * M_sqrt)
              (((rhoSqNegOne d : ℝ) / (d : ℝ)) * totalMass X)
            rw [abs_sub_comm (divMass X d) (divMassCong X d)] at h1
            linarith
        _ = (∑ d ∈ (Finset.Ioc Dsm D).filter IsGoodModulus, |divMassCong X d - divMass X d|) +
            (∑ d ∈ (Finset.Ioc Dsm D).filter IsGoodModulus, |divMassCong X d - ((rhoSqNegOne d : ℝ) / (d : ℝ)) * M_sqrt|) +
            (∑ d ∈ (Finset.Ioc Dsm D).filter IsGoodModulus, ((rhoSqNegOne d : ℝ) / (d : ℝ)) * |M_sqrt - totalMass X|) := by
            simp_rw [Finset.sum_add_distrib]
        _ ≤ _ := add_le_add (add_le_add
            (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => abs_nonneg _) le_rfl)
            (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => by positivity)
    -- Bound term B1 (coprime drop): ≤ Cdc * X^{6/10} ≤ Cdc * X^{99/100}
    have hB1 : ∑ d ∈ (Finset.Icc 1 D).filter IsGoodModulus, |divMassCong X d - divMass X d| ≤
        Cdc * (X : ℝ) ^ (99 / 100 : ℝ) :=
      (hcong_drop X D (by omega) hD_le_X).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)) hCdc.le)
    -- Bound term B3 (M_sqrt vs totalMass): ≤ 4 * Cd * (Ctot + Csq) * Klog4 * X^{99/100}
    have hB3 : ∑ d ∈ (Finset.Icc 1 D).filter IsGoodModulus,
        ((rhoSqNegOne d : ℝ) / (d : ℝ)) * |M_sqrt - totalMass X| ≤
        4 * Cd * (Ctot + Csq) * Klog4 * (X : ℝ) ^ (99 / 100 : ℝ) := by
      rw [← Finset.sum_mul]
      have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
        have h4 : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 4 ≤ X)
        have hl4 : (1 : ℝ) ≤ Real.log 4 := by
          rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
          linarith [Real.log_two_gt_d9]
        exact hl4.trans (Real.log_le_log (by norm_num) h4)
      have hdiff_M : |M_sqrt - totalMass X| ≤ (Ctot + Csq) * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 3 := by
        have h1 := htot X (by omega)
        have h2 := hsqrt X (by omega)
        have h2' : |M_sqrt - (Real.pi / 8) * (X : ℝ)| ≤ Csq * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
          have heq : M_sqrt - (Real.pi / 8) * (X : ℝ) =
              (1 / 2 : ℝ) * ((∑ l ∈ (Finset.Icc 1 (Nat.sqrt X)).filter (fun l => l % 2 = 1),
                vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)) - (Real.pi / 4) * (X : ℝ)) := by
            dsimp only [M_sqrt]; ring
          rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          have : 0 ≤ Csq * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by positivity
          linarith
        have hlog_pow : (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X : ℝ)) ^ 3 := by nlinarith
        have htri := abs_sub_le M_sqrt ((Real.pi / 8) * (X : ℝ)) (totalMass X)
        rw [abs_sub_comm ((Real.pi / 8) * (X : ℝ)) (totalMass X)] at htri
        have hpos34 : 0 ≤ Csq * (X : ℝ) ^ (3 / 4 : ℝ) := by positivity
        nlinarith
      have hsum_rd : ∑ d ∈ (Finset.Icc 1 D).filter IsGoodModulus, (rhoSqNegOne d : ℝ) / (d : ℝ) ≤
          4 * Cd * (X : ℝ) ^ (1 / 200 : ℝ) * Real.log (X : ℝ) := by
        have hharm_D : ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (d : ℝ) ≤ 2 * Real.log (X : ℝ) := by
          have hind : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (n : ℝ) := by
            intro n hn; induction n with
            | zero => omega
            | succ m ih =>
              by_cases hm0 : m = 0
              · subst hm0; simp
              · have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hIcc, Finset.sum_insert (by simp)]
                have hm1 : 1 ≤ m := by omega
                have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
                have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
                have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
                  rw [← Real.log_div hm1pos.ne' hmpos.ne']
                  have hinv : 1 - (1 / (((m + 1 : ℕ) : ℝ) / (m : ℝ))) = 1 / ((m + 1 : ℕ) : ℝ) := by
                    push_cast; field_simp [hmpos.ne', (show (m : ℝ) + 1 ≠ 0 by linarith)]; ring
                  rw [← hinv, one_div]; exact Real.one_sub_inv_le_log_of_pos (div_pos hm1pos hmpos)
                linarith [ih hm1]
          have hD1 : 1 ≤ D := Nat.floor_pos.2 (Real.one_le_rpow hX1 (by norm_num))
          have h1 := hind D hD1
          have hlogD : Real.log (D : ℝ) ≤ Real.log (X : ℝ) :=
            Real.log_le_log (by exact_mod_cast hD1) (by exact_mod_cast hD_le_X)
          linarith
        calc ∑ d ∈ (Finset.Icc 1 D).filter IsGoodModulus, (rhoSqNegOne d : ℝ) / (d : ℝ)
            ≤ ∑ d ∈ Finset.Icc 1 D, (Cd * (X : ℝ) ^ (1 / 200 : ℝ)) * (1 / (d : ℝ)) := by
              refine (Finset.sum_le_sum fun d hd => ?_).trans
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
              rcases Finset.mem_filter.1 hd with ⟨hdIcc, hdg⟩
              rcases Finset.mem_Icc.1 hdIcc with ⟨hd1, hdD⟩
              have h1 : (rhoSqNegOne d : ℝ) ≤ Cd * (X : ℝ) ^ (1 / 200 : ℝ) := by
                have ha : (rhoSqNegOne d : ℝ) ≤ ((Nat.divisors d).card : ℝ) := by
                  exact_mod_cast rhoSqNegOne_le_card_divisors hdg
                have hb : ((Nat.divisors d).card : ℝ) ≤ Cd * (d : ℝ) ^ (1 / 200 : ℝ) := hdiv d hd1
                have hc : (d : ℝ) ^ (1 / 200 : ℝ) ≤ (X : ℝ) ^ (1 / 200 : ℝ) :=
                  Real.rpow_le_rpow (by positivity) (by exact_mod_cast hdD.trans hD_le_X) (by norm_num)
                exact ha.trans (hb.trans (mul_le_mul_of_nonneg_left hc hCd.le))
              rw [mul_one_div]
              exact div_le_div_of_nonneg_right h1 (by positivity)
          _ = Cd * (X : ℝ) ^ (1 / 200 : ℝ) * ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (d : ℝ) := by
              rw [← Finset.mul_sum]
          _ ≤ Cd * (X : ℝ) ^ (1 / 200 : ℝ) * (2 * Real.log (X : ℝ)) :=
              mul_le_mul_of_nonneg_left hharm_D (by positivity)
          _ ≤ 4 * Cd * (X : ℝ) ^ (1 / 200 : ℝ) * Real.log (X : ℝ) := by
              have : 0 ≤ Cd * (X : ℝ) ^ (1 / 200 : ℝ) * Real.log (X : ℝ) := by positivity
              linarith
      have hl4 := hlog4 (X : ℝ) (by exact_mod_cast (by omega : 4 ≤ X))
      have hexp : (X : ℝ) ^ (1 / 200 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 10 : ℝ) ≤ (X : ℝ) ^ (99 / 100 : ℝ) := by
        rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
        exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      calc (∑ d ∈ (Finset.Icc 1 D).filter IsGoodModulus, (rhoSqNegOne d : ℝ) / (d : ℝ)) * |M_sqrt - totalMass X|
          ≤ (4 * Cd * (X : ℝ) ^ (1 / 200 : ℝ) * Real.log (X : ℝ)) *
              ((Ctot + Csq) * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 3) :=
            mul_le_mul hsum_rd hdiff_M (abs_nonneg _) (by positivity)
        _ = 4 * Cd * (Ctot + Csq) * ((X : ℝ) ^ (1 / 200 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ)) * (Real.log (X : ℝ)) ^ 4 := by ring
        _ ≤ 4 * Cd * (Ctot + Csq) * ((X : ℝ) ^ (1 / 200 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ)) * (Klog4 * (X : ℝ) ^ (1 / 10 : ℝ)) :=
            mul_le_mul_of_nonneg_left hl4 (by positivity)
        _ = 4 * Cd * (Ctot + Csq) * Klog4 * ((X : ℝ) ^ (1 / 200 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 10 : ℝ)) := by ring
        _ ≤ 4 * Cd * (Ctot + Csq) * Klog4 * (X : ℝ) ^ (99 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
    -- Bound term B2 via dyadic shell cover!
    have hDsm_ge_X14 : (X : ℝ) ^ (1 / 4 : ℝ) ≤ (Dsm : ℝ) := by
      have hX22 : (2 : ℝ) ≤ (X : ℝ) ^ (22 / 100 : ℝ) := by
        have h512 : (512 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 512 ≤ X)
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ ((9 : ℕ) * (22 / 100 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = ((2 : ℝ) ^ (9 : ℕ)) ^ (22 / 100 : ℝ) := by
              rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
          _ = (512 : ℝ) ^ (22 / 100 : ℝ) := by norm_num
          _ ≤ (X : ℝ) ^ (22 / 100 : ℝ) := Real.rpow_le_rpow (by norm_num) h512 (by norm_num)
      have hX47 : 2 * (X : ℝ) ^ (1 / 4 : ℝ) ≤ (X : ℝ) ^ (47 / 100 : ℝ) := by
        calc 2 * (X : ℝ) ^ (1 / 4 : ℝ)
            ≤ (X : ℝ) ^ (22 / 100 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right hX22 (by positivity)
          _ = (X : ℝ) ^ (47 / 100 : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
      have hX14_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
      have hfl : (X : ℝ) ^ (47 / 100 : ℝ) - 1 ≤ (Dsm : ℝ) := by
        dsimp only [Dsm]; linarith [Nat.lt_floor_add_one ((X : ℝ) ^ (47 / 100 : ℝ))]
      linarith
    have hDsm_pos : 1 ≤ Dsm := by
      have : (1 : ℝ) ≤ (Dsm : ℝ) := (Real.one_le_rpow hX1 (by norm_num)).trans hDsm_ge_X14
      exact_mod_cast this
    set J := (Finset.range (Nat.log 2 X + 1)).filter (fun j => 2 ^ j * Dsm ≤ D)
    have hcover : (Finset.Ioc Dsm D).filter IsGoodModulus ⊆
        J.biUnion (fun j => (Finset.Ioc (2 ^ j * Dsm) (2 * (2 ^ j * Dsm))).filter IsGoodModulus) := by
      intro d hd
      rcases Finset.mem_filter.1 hd with ⟨hdIoc, hdg⟩
      rcases Finset.mem_Ioc.1 hdIoc with ⟨hd_gt, hd_le⟩
      let q : ℕ := (d - 1) / Dsm
      have hq1 : 1 ≤ q := Nat.div_pos (by omega) hDsm_pos
      let j : ℕ := Nat.log 2 q
      have hj_lo : 2 ^ j ≤ q := Nat.pow_log_le_self 2 (by omega)
      have hj_hi : q < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
      have hq_le_X : q ≤ X := (Nat.div_le_self _ _).trans (by omega)
      have hj_lt : j < Nat.log 2 X + 1 := Nat.lt_succ_of_le (Nat.log_mono_right hq_le_X)
      have h2j_le_d1 : 2 ^ j * Dsm ≤ d - 1 := by
        calc 2 ^ j * Dsm ≤ q * Dsm := Nat.mul_le_mul_right Dsm hj_lo
          _ ≤ d - 1 := Nat.div_mul_le_self (d - 1) Dsm
      have hd1_lt : d - 1 < 2 ^ (j + 1) * Dsm := by
        have hlt := Nat.lt_mul_of_div_lt hj_hi (show 0 < Dsm by omega)
        simpa [mul_comm] using hlt
      have h2j_le_D : 2 ^ j * Dsm ≤ D := by omega
      refine Finset.mem_biUnion.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj_lt, h2j_le_D⟩,
        Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨by omega, ?_⟩, hdg⟩⟩
      have : 2 ^ (j + 1) * Dsm = 2 * (2 ^ j * Dsm) := by ring
      omega
    have hJ_card : (J.card : ℝ) ≤ 3 * Real.log (X : ℝ) := by
      have hle_r : J.card ≤ Nat.log 2 X + 1 := (Finset.card_filter_le _ _).trans (by simp)
      have hlog2_le : (Nat.log 2 X : ℝ) ≤ 2 * Real.log (X : ℝ) := by
        have h2pow : ((2 : ℝ) ^ (Nat.log 2 X)) ≤ (X : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
        have hl := Real.log_le_log (by positivity) h2pow
        rw [Real.log_pow] at hl
        have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 X)]
      have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
        have h4 : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 4 ≤ X)
        have hl4 : (1 : ℝ) ≤ Real.log 4 := by
          rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
          linarith [Real.log_two_gt_d9]
        exact hl4.trans (Real.log_le_log (by norm_num) h4)
      have hcardR : (J.card : ℝ) ≤ (Nat.log 2 X : ℝ) + 1 := by exact_mod_cast hle_r
      linarith
    have hl1 := hlog1 (X : ℝ) (by exact_mod_cast (by omega : 4 ≤ X))
    rw [pow_one] at hl1
    have hB2 : ∑ d ∈ (Finset.Ioc Dsm D).filter IsGoodModulus,
        |divMassCong X d - ((rhoSqNegOne d : ℝ) / (d : ℝ)) * M_sqrt| ≤
        3 * Csh * Klog1 * (X : ℝ) ^ (99 / 100 : ℝ) := by
      calc ∑ d ∈ (Finset.Ioc Dsm D).filter IsGoodModulus,
              |divMassCong X d - ((rhoSqNegOne d : ℝ) / (d : ℝ)) * M_sqrt|
          ≤ ∑ d ∈ J.biUnion (fun j => (Finset.Ioc (2 ^ j * Dsm) (2 * (2 ^ j * Dsm))).filter IsGoodModulus),
              |divMassCong X d - ((rhoSqNegOne d : ℝ) / (d : ℝ)) * M_sqrt| :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => abs_nonneg _
        _ ≤ ∑ j ∈ J, ∑ d ∈ (Finset.Ioc (2 ^ j * Dsm) (2 * (2 ^ j * Dsm))).filter IsGoodModulus,
              |divMassCong X d - ((rhoSqNegOne d : ℝ) / (d : ℝ)) * M_sqrt| :=
            sum_biUnion_le_of_nonneg J _ _ fun _ => abs_nonneg _
        _ ≤ ∑ _j ∈ J, (Csh * (X : ℝ) ^ (985 / 1000 : ℝ)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj_le_D : 2 ^ j * Dsm ≤ D := (Finset.mem_filter.1 hj).2
            have hD0_lo : (X : ℝ) ^ (1 / 4 : ℝ) ≤ ((2 ^ j * Dsm : ℕ) : ℝ) := by
              have h1 : Dsm ≤ 2 ^ j * Dsm := Nat.le_mul_of_pos_left Dsm (by positivity)
              exact hDsm_ge_X14.trans (by exact_mod_cast h1)
            have hD0_hi : ((2 ^ j * Dsm : ℕ) : ℝ) ≤ (X : ℝ) ^ (56 / 100 : ℝ) :=
              (by exact_mod_cast hj_le_D : ((2 ^ j * Dsm : ℕ) : ℝ) ≤ (D : ℝ)).trans (Nat.floor_le (by positivity))
            exact hshell X (2 ^ j * Dsm) hX1000 hD0_lo hD0_hi
        _ = (J.card : ℝ) * (Csh * (X : ℝ) ^ (985 / 1000 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 * Real.log (X : ℝ)) * (Csh * (X : ℝ) ^ (985 / 1000 : ℝ)) :=
            mul_le_mul_of_nonneg_right hJ_card (by positivity)
        _ ≤ (3 * (Klog1 * (X : ℝ) ^ (5 / 1000 : ℝ))) * (Csh * (X : ℝ) ^ (985 / 1000 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl1 (by norm_num)) (by positivity)
        _ = 3 * Csh * Klog1 * ((X : ℝ) ^ (5 / 1000 : ℝ) * (X : ℝ) ^ (985 / 1000 : ℝ)) := by ring
        _ = 3 * Csh * Klog1 * (X : ℝ) ^ (99 / 100 : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
    have hsum_all : (∑ d ∈ (Finset.Icc 1 Dsm).filter IsGoodModulus,
            |divMass X d - ((rhoSqNegOne d : ℝ) / (d : ℝ)) * totalMass X|) +
          (∑ d ∈ (Finset.Ioc Dsm D).filter IsGoodModulus,
            |divMass X d - ((rhoSqNegOne d : ℝ) / (d : ℝ)) * totalMass X|) ≤
        C_big * (X : ℝ) ^ (99 / 100 : ℝ) := by
      dsimp only [C_big]
      have : 0 ≤ (X : ℝ) ^ (99 / 100 : ℝ) := by positivity
      linarith [hpartA, htri_B, hB1, hB2, hB3]
    have hmax : C_big ≤ max C_fin C_big + 1 := by linarith [le_max_right C_fin C_big]
    exact hsum_all.trans (mul_le_mul_of_nonneg_right hmax (by positivity))

end

end FouvryIwaniec1997
