import Mathlib
import Conjectures.Goldbach.OaildLegRough.Window
import Conjectures.Goldbach.OaildLegRough.Bilinear
import Conjectures.Goldbach.OaildLegRough.Level
import Conjectures.Goldbach.OaildLegRough.Density

/- SPDX-License-Identifier: Apache-2.0
Sieve estimates adapted from zhilizeng6648, Goldbach-Proofs ed3d2a671,
IwaniecLaborde1981P2ShortIntervals9over20/LinearSieveBridge.lean.
The square gap permits the lower parameter 5/2 and upper parameter 2. -/

open Finset Filter BigOperators
open Dyadic2k.RI MathlibNt.SieveTheory IwaniecLaborde

namespace Conjectures.Goldbach.OaildLegRough_aux
noncomputable section
theorem siftSum_quarter (hBil : StripBilinear)
    (ε η : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 100) (hη : 0 < η) :
    let r : ℕ := ⌈4 / ε⌉₊ + 4
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧
      ∀ x y D : ℝ, X₀ ≤ x → x ^ ((2 : ℝ) / 5) ≤ y → y ≤ x ^ ((1 : ℝ) / 2) →
        D = y ^ 2 * x ^ (-(5 : ℝ) / 14 - 3 * ε) →
        ((y / 2) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / (5/2))))) *
          (suzukiContinuousLowerFactor (5/2) - η) ≤
        siftSum (fWeight r x y) ⌊x⌋₊ 1 ⌈D ^ ((1 : ℝ) / (5/2))⌉₊ := by
  classical
  intro r
  set fLo : ℝ := suzukiContinuousLowerFactor (5/2)
  set FUp : ℝ := suzukiContinuousUpperFactor 2
  have hfLo : 0 < fLo := lowerFactor_pos
  have hFUp : 0 ≤ FUp := suzukiUpperFactor_nonneg (by norm_num) (by norm_num)
  let η₁ : ℝ := min (fLo / 2) (η / 8)
  have hη₁ : 0 < η₁ := lt_min (by positivity) (by positivity)
  let e : ℝ := min 1 (η / (48 * (FUp + η₁ + 1)))
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have hexp_err : (Real.exp e - 1 + e * Real.exp e) * (FUp + η₁) ≤ η / 8 := by
    have h1 : Real.exp e - 1 ≤ e * Real.exp e := by
      have hsub : 1 - e ≤ Real.exp (-e) := by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-e)
      have hmul := mul_le_mul_of_nonneg_right hsub (Real.exp_pos e).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      linarith
    have h2 : Real.exp e ≤ 3 := by
      have h := Real.exp_le_exp.mpr (min_le_left 1 (η / (48 * (FUp + η₁ + 1))))
      linarith [Real.exp_one_lt_d9]
    have h3 : Real.exp e - 1 + e * Real.exp e ≤ 6 * e := by nlinarith
    have h5 : 48 * e * (FUp + η₁ + 1) ≤ η := by
      have := (le_div_iff₀ (by positivity : 0 < 48 * (FUp + η₁ + 1))).mp
        (min_le_right 1 (η / (48 * (FUp + η₁ + 1))))
      linarith
    exact (mul_le_mul_of_nonneg_right h3 (by positivity)).trans (by nlinarith)
  let ρ : ℝ := min (1 / 2) (η / (4 * (fLo + 1)))
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  obtain ⟨M, hM, hSmall⟩ := exists_natDiv_smallPrime_sieve_weights e he
  let β₀ : ℝ := ε / (2 * (M : ℝ))
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hβ₀ : 0 < β₀ := by dsimp [β₀]; positivity
  let b : ℝ := β₀ / 2
  have hb : 0 < b := by dsimp [b]; positivity
  let R : ℕ := ⌈1 / b⌉₊
  obtain ⟨δ, Cbil, hδ, hCbil, hBilApp⟩ := hBil ε (R + 2) hε hε'
  obtain ⟨Dlo, hDlo⟩ := eventually_atTop.mp (natDiv_rosser_lower_density (s := 5/2) (by norm_num) hη₁)
  obtain ⟨Dup, hDup⟩ := eventually_atTop.mp (natDiv_rosser_upper_density_uniform hη₁)
  obtain ⟨Z₀, _, hMert⟩ := allPrimesProdLt_asymptotic (ρ / 2) (by positivity)
  obtain ⟨Ccost, hCcost, hCostBd⟩ := rosserWholeCost_dyadic R
  obtain ⟨X₁, hX₁, hAB⟩ := level_AB_setup hε hε'
  obtain ⟨X₂, _, hpowβ⟩ := rpow_eventually_ge β₀ 2 hβ₀
  obtain ⟨X₃, _, hpowb⟩ := rpow_eventually_ge b (2 ^ b) hb
  obtain ⟨X₄, _, hpowD⟩ := rpow_eventually_ge ((2 : ℝ) / 5) (max (max 2 Dlo) Dup : ℝ) (by norm_num)
  obtain ⟨X₅, _, hpowZ⟩ := rpow_eventually_ge ((4 : ℝ) / 25) (max 3 Z₀ : ℝ) (by norm_num)
  obtain ⟨X₆, _, hpowGap⟩ := rpow_eventually_ge ((4 : ℝ) / 25 - β₀) 2 (by
    dsimp [β₀]
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have : ε / (2 * (M : ℝ)) ≤ ε / 2 := div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
    linarith)
  obtain ⟨X₇, _, hpowLev⟩ := rpow_eventually_ge (ε / 2) (16 * (2 : ℝ) ^ (R + 2)) (by positivity)
  obtain ⟨X₈, _, hpowA⟩ := rpow_eventually_ge ((2 : ℝ) / 5 - 3 * ε / 2) 4 (by linarith)
  obtain ⟨X₉, _, hlogZ⟩ := rpow_eventually_ge ((4 : ℝ) / 25) (Real.exp (2 * Real.log 2 / ρ)) (by norm_num)
  let Ctot : ℝ := Cbil * (3 * (Ccost * 4 ^ ((R + 1) ^ 2)))
  have hCtot : 0 ≤ Ctot := by dsimp [Ctot]; positivity
  obtain ⟨X₁₀, _, hRemAbs⟩ := log_pow_mul_rpow_neg_eventually Ctot δ
    ((η / 4) * Real.exp (-Real.eulerMascheroniConstant)) hCtot hδ (by positivity) ((R + 1) ^ 2 + 1)
  let X₀ : ℝ := max (max (max (max X₁ X₂) (max X₃ X₄)) (max (max X₅ X₆) (max X₇ X₈))) (max X₉ X₁₀)
  have hX₀16 : 16 ≤ X₀ :=
    hX₁.trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
  refine ⟨X₀, hX₀16, fun x y D hx hy1 hy2 hD => ?_⟩
  have hx1 : X₁ ≤ x := ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))).trans hx
  have hx2 : X₂ ≤ x := ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))).trans hx
  have hx3 : X₃ ≤ x := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))).trans hx
  have hx4 : X₄ ≤ x := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))).trans hx
  have hx5 : X₅ ≤ x := ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))).trans hx
  have hx6 : X₆ ≤ x := ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))).trans hx
  have hx7 : X₇ ≤ x := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))).trans hx
  have hx8 : X₈ ≤ x := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))).trans hx
  have hx9 : X₉ ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx10 : X₁₀ ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx16 : 16 ≤ x := hX₀16.trans hx
  have hxpos : 0 < x := by linarith
  have hypos : 0 < y := (Real.rpow_pos_of_pos hxpos _).trans_le hy1
  obtain ⟨hA2, hB2, hAle, hBle, hAhalf, hABle, hDloX, hDhiX⟩ := hAB x y D hx1 hy1 hy2 hD
  set A := ⌊y * x ^ (-ε)⌋₊
  set B := ⌊y * x ^ (-(5 : ℝ) / 14 - ε)⌋₊
  set K := Nat.log 2 ⌊x⌋₊ + 1
  have hK := dyadic_top_bounds hx16
  set z₀ := ⌊x ^ β₀⌋₊
  set U := z₀ ^ M
  set Deff := ⌈D⌉₊
  set z := ⌈D ^ ((1 : ℝ) / (5/2))⌉₊
  have hz₀2 : 2 ≤ z₀ := Nat.le_floor (by norm_num; exact hpowβ x hx2)
  have hUle : (U : ℝ) ≤ x ^ (ε / 2) := by
    dsimp [U, z₀]; rw [Nat.cast_pow]
    calc
      (⌊x ^ β₀⌋₊ : ℝ) ^ M ≤ (x ^ β₀) ^ M :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) M
      _ = x ^ (β₀ * (M : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
      _ = x ^ (ε / 2) := by congr 1; dsimp [β₀]; field_simp [hMpos.ne']
  have hDpos : 0 < D := (Real.rpow_pos_of_pos hxpos _).trans_le hDloX
  have hDge2 : (2 : ℝ) ≤ D :=
    ((le_max_left (2 : ℝ) (Dlo : ℝ)).trans (le_max_left _ _)).trans ((hpowD x hx4).trans hDloX)
  have hD1 : 1 ≤ D := by linarith
  have hCut : x ^ ((4 : ℝ) / 25) ≤ D ^ ((1 : ℝ) / (5/2)) := by
    calc
      x ^ ((4 : ℝ) / 25) = (x ^ ((2 : ℝ) / 5)) ^ ((1 : ℝ) / (5/2)) := by
        rw [← Real.rpow_mul hxpos.le]; congr 1; norm_num
      _ ≤ D ^ ((1 : ℝ) / (5/2)) := Real.rpow_le_rpow (by positivity) hDloX (by norm_num)
  have hzZ₀ : max 3 Z₀ ≤ z := by
    have h2 : ((max 3 Z₀ : ℕ) : ℝ) ≤ (z : ℝ) := by
      calc
        ((max 3 Z₀ : ℕ) : ℝ) = max (3 : ℝ) (Z₀ : ℝ) := by push_cast; rfl
        _ ≤ D ^ ((1 : ℝ) / (5/2)) := (hpowZ x hx5).trans hCut
        _ ≤ (z : ℝ) := Nat.le_ceil _
    exact_mod_cast h2
  have hz3 : 3 ≤ z := (le_max_left 3 Z₀).trans hzZ₀
  have hzZ : Z₀ ≤ z := (le_max_right 3 Z₀).trans hzZ₀
  have hzz₀ : z₀ < z := by
    have h1 : x ^ β₀ < D ^ ((1 : ℝ) / (5/2)) := by
      calc
        x ^ β₀ < 2 * x ^ β₀ := by linarith [Real.rpow_pos_of_pos hxpos β₀]
        _ ≤ x ^ ((4 : ℝ) / 25 - β₀) * x ^ β₀ := mul_le_mul_of_nonneg_right (hpowGap x hx6) (by positivity)
        _ = x ^ ((4 : ℝ) / 25) := by rw [← Real.rpow_add hxpos, sub_add_cancel]
        _ ≤ D ^ ((1 : ℝ) / (5/2)) := hCut
    exact Nat.lt_ceil.mpr ((Nat.floor_le (by positivity)).trans_lt h1)
  have hDeffLo : max (max 2 Dlo) Dup ≤ Deff := by
    have h1 : ((max (max 2 Dlo) Dup : ℕ) : ℝ) ≤ (Deff : ℝ) := by
      calc
        ((max (max 2 Dlo) Dup : ℕ) : ℝ) = max (max (2 : ℝ) (Dlo : ℝ)) (Dup : ℝ) := by push_cast; rfl
        _ ≤ D := (hpowD x hx4).trans hDloX
        _ ≤ (Deff : ℝ) := Nat.le_ceil D
    exact_mod_cast h1
  have hDeff2 : 2 ≤ Deff := (le_max_left 2 Dlo).trans ((le_max_left _ _).trans hDeffLo)
  have hDeffDlo : Dlo ≤ Deff := (le_max_right 2 Dlo).trans ((le_max_left _ _).trans hDeffLo)
  have hDeffDup : Dup ≤ Deff := (le_max_right _ _).trans hDeffLo
  have hDeffLe2D : (Deff : ℝ) ≤ 2 * D := by
    have h := Nat.ceil_lt_add_one hDpos.le
    change (Deff : ℝ) < D + 1 at h
    linarith
  have hDeffK : Deff ≤ 2 ^ K := by
    have h1 : Deff ≤ ⌊x⌋₊ + 1 := Nat.ceil_le.mpr (by push_cast; exact hDhiX.trans (Nat.lt_floor_add_one x).le)
    exact h1.trans hK.1
  have hzDeff : z ≤ Deff := Nat.ceil_mono (Real.rpow_le_self_of_one_le hD1 (by norm_num))
  have h2UA : 2 * U ≤ A := by
    have h1 : ((2 * U : ℕ) : ℝ) ≤ (A : ℝ) := by
      calc
        ((2 * U : ℕ) : ℝ) = 2 * (U : ℝ) := by push_cast; ring
        _ ≤ 2 * x ^ (ε / 2) := by linarith
        _ ≤ (1 / 2) * (y * x ^ (-ε)) := by
          have hstep : 4 * x ^ (ε / 2) ≤ y * x ^ (-ε) := by
            calc
              4 * x ^ (ε / 2) ≤ x ^ ((2 : ℝ) / 5 - 3 * ε / 2) * x ^ (ε / 2) :=
                mul_le_mul_of_nonneg_right (hpowA x hx8) (by positivity)
              _ = x ^ ((2 : ℝ) / 5) * x ^ (-ε) := by
                rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
              _ ≤ y * x ^ (-ε) := mul_le_mul_of_nonneg_right hy1 (by positivity)
          linarith
        _ ≤ (A : ℝ) := hAhalf
    exact_mod_cast h1
  have hLevel : (2 * U) * (2 ^ (R + 2) * Deff) ≤ A * B := by
    have h1 : (((2 * U) * (2 ^ (R + 2) * Deff) : ℕ) : ℝ) ≤ ((A * B : ℕ) : ℝ) := by
      calc
        (((2 * U) * (2 ^ (R + 2) * Deff) : ℕ) : ℝ)
            = 2 * (U : ℝ) * ((2 : ℝ) ^ (R + 2) * (Deff : ℝ)) := by push_cast; ring
        _ ≤ 2 * x ^ (ε / 2) * ((2 : ℝ) ^ (R + 2) * (2 * D)) :=
            mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hDeffLe2D (by positivity))
              (by positivity) (by positivity)
        _ = (1 / 4) * D * ((16 * (2 : ℝ) ^ (R + 2)) * x ^ (ε / 2)) := by ring
        _ ≤ (1 / 4) * D * (x ^ (ε / 2) * x ^ (ε / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hpowLev x hx7) (by positivity)) (by positivity)
        _ = (1 / 4) * D * x ^ ε := by rw [← Real.rpow_add hxpos]; congr 2; ring
        _ ≤ ((A * B : ℕ) : ℝ) := hABle
    exact_mod_cast h1
  obtain ⟨sL, sU, hsSupp, hsAbs, hsLp, hsUp, hsPt, hsLmass, hsUmass, hsVle, hsLU⟩ :=
    hSmall z₀ U hz₀2 le_rfl
  let Q := largeOddPrimes z₀ z
  let w := evenFilter * presievedLower sL sU
    (rosserArithmeticWeight Q Deff false) (rosserArithmeticWeight Q Deff true)
  have hQpr : ∀ p ∈ Q, p.Prime ∧ 2 < p := fun p hp =>
    ⟨(largeOddPrimes_mem hp).1, (largeOddPrimes_mem hp).2.2.1⟩
  have hQprOdd : ∀ p ∈ Q, p.Prime ∧ Odd p := fun p hp =>
    ⟨(largeOddPrimes_mem hp).1, (largeOddPrimes_mem hp).2.1⟩
  have hQcutLow : ∀ p ∈ Q, p < ⌈(Deff : ℝ) ^ ((1 : ℝ) / (5/2))⌉₊ := fun p hp =>
    (largeOddPrimes_mem hp).2.2.2.2.trans_le
      (Nat.ceil_mono (Real.rpow_le_rpow hDpos.le (Nat.le_ceil D) (by norm_num)))
  have hQcutUp : ∀ p ∈ Q, p < ⌈(Deff : ℝ) ^ ((1 : ℝ) / 2)⌉₊ := fun p hp =>
    (hQcutLow p hp).trans_le
      (Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ Deff by omega)) (by norm_num)))
  have hQhead : ∀ p ∈ Q, p ^ 2 ≤ Deff := by
    intro p hp
    have hlt : (p : ℝ) < D ^ ((1 : ℝ) / (5/2)) := Nat.lt_ceil.mp (largeOddPrimes_mem hp).2.2.2.2
    have hsq : ((p ^ 2 : ℕ) : ℝ) ≤ (Deff : ℝ) := by
      rw [Nat.cast_pow]
      calc
        (p : ℝ) ^ 2 ≤ (D ^ ((1 : ℝ) / (5/2))) ^ (2 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg p) hlt.le 2
        _ = D ^ ((4 : ℝ) / 5) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hDpos.le]; congr 1; norm_num
        _ ≤ D := Real.rpow_le_self_of_one_le hD1 (by norm_num)
        _ ≤ (Deff : ℝ) := Nat.le_ceil D
    exact_mod_cast hsq
  have hQrange : ∀ p ∈ Q, p.Prime ∧ (((2 ^ K : ℕ) : ℝ) ^ b) ≤ (p : ℝ) ∧ p ≤ 2 ^ K := by
    intro p hp
    have hm := largeOddPrimes_mem hp
    refine ⟨hm.1, ?_, (hm.2.2.2.2.le.trans hzDeff).trans hDeffK⟩
    have h2K : ((2 ^ K : ℕ) : ℝ) ^ b ≤ x ^ β₀ := by
      calc
        ((2 ^ K : ℕ) : ℝ) ^ b ≤ (2 * x) ^ b := Real.rpow_le_rpow (by positivity) hK.2.1 hb.le
        _ = (2 : ℝ) ^ b * x ^ b := Real.mul_rpow (by norm_num) hxpos.le
        _ ≤ x ^ b * x ^ b := mul_le_mul_of_nonneg_right (hpowb x hx3) (by positivity)
        _ = x ^ β₀ := by rw [← Real.rpow_add hxpos]; congr 1; dsimp [b]; ring
    have hlt : x ^ β₀ < (z₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hle : ((z₀ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show z₀ + 1 ≤ p by omega)
    push_cast at hle
    exact h2K.trans (hlt.le.trans hle)
  have hsLs : ∀ n, U < n → sL n = 0 := fun n hn => (hsSupp n (fun h => by omega)).1
  have hsUs : ∀ n, U < n → sU n = 0 := fun n hn => (hsSupp n (fun h => by omega)).2
  have h2UDeff : 2 * (U * Deff) ≤ A * B := by
    have hpow1 : 1 ≤ 2 ^ (R + 2) := Nat.one_le_pow _ _ (by norm_num)
    calc
      2 * (U * Deff) = (2 * U) * (1 * Deff) := by ring
      _ ≤ (2 * U) * (2 ^ (R + 2) * Deff) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow1)
      _ ≤ A * B := hLevel
  have hwSupp : ∀ n, A * B < n → w n = 0 := by
    refine convolution_support_le h2UDeff evenFilter_support (fun n hn => ?_)
    have hrLs : ∀ d, Deff < d → rosserArithmeticWeight Q Deff false d = 0 := fun d hd => by
      by_contra hne
      have := (rosserArithmeticWeight_support Q Deff false hQprOdd hne).2.2.1; omega
    have hrUs : ∀ d, Deff < d → rosserArithmeticWeight Q Deff true d = 0 := fun d hd => by
      by_contra hne
      have := (rosserArithmeticWeight_support Q Deff true hQprOdd hne).2.2.1; omega
    change (sU * rosserArithmeticWeight Q Deff false +
      (sL - sU) * rosserArithmeticWeight Q Deff true) n = 0
    rw [add_apply, convolution_support_le le_rfl hsUs hrLs n hn,
      convolution_support_le le_rfl
        (fun d hd => by rw [sub_apply, hsLs d hd, hsUs d hd, sub_zero]) hrUs n hn, add_zero]
  have hfnn : ∀ t, 0 ≤ fWeight r x y t := (fWeight_props (by dsimp [r]; omega) hypos).1
  have hSieve := siftSum_one_lower_of_weight hfnn ⌊x⌋₊ (A * B) z (y / 2) w hwSupp
    (fun m hm => presievedLower_full_pointwise hz3 hzz₀ hDeff2 hzDeff hsLp hsUp hsPt hm)
  have hlogCutbig : 2 * Real.log 2 / ρ ≤ Real.log (D ^ ((1 : ℝ) / (5/2))) := by
    have h := Real.log_le_log (Real.exp_pos _) ((hlogZ x hx9).trans hCut)
    rwa [Real.log_exp] at h
  have hMainGe := one_lower_main_estimate hypos hD1 hη hη₁ (min_le_right _ _) (min_le_left _ _)
    hρ (min_le_left _ _) (min_le_right _ _) hexp_err hz3 hzz₀ rfl h2UDeff hlogCutbig
    (hMert z hzZ).1 (hMert z hzZ).2 hsLs hsUs hsLmass hsUmass hsVle hsLU
    (hDlo Deff hDeffDlo Q hQpr hQcutLow) (hDup Deff hDeffDup 2 (by norm_num) (by norm_num) Q hQpr hQcutUp)
  have hExp := evenFilter_presievedLower_real_expansion hb hDeff2 hDeffK le_rfl Q hQrange
    hQhead hLevel sL sU (Finset.Ioc 0 (A * B)) h2UA (by omega : 1 ≤ B) hsLs hsUs
    (fun n => (hsAbs n).1) (fun n => (hsAbs n).2)
  have hCostNN : 0 ≤ 3 * ∑ r' : Fin (R + 1), rosserExpansionCost (2 ^ K) r'.val :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun r' _ => rosserExpansionCost_nonneg _ _)
  have hRem := hBilApp x y A B w _ hx16 hy1 hy2 (by omega) (by omega) hAle hBle hCostNN hExp
  have hCostLe := sum_rosserExpansionCost_le hCostBd hCcost hx16
  have hRemSmall : |∑ d ∈ Finset.Ioc 0 (A * B), w d * remA (fWeight r x y) ⌊x⌋₊ d (y / 2)| ≤
      ((y / 2) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / (5/2))))) * (η / 2) := by
    have hlogCutpos : 0 < Real.log (D ^ ((1 : ℝ) / (5/2))) :=
      Real.log_pos (Real.one_lt_rpow (by linarith) (by norm_num))
    have hlogCutx : Real.log (D ^ ((1 : ℝ) / (5/2))) ≤ Real.log x :=
      Real.log_le_log (Real.rpow_pos_of_pos hDpos _)
        ((Real.rpow_le_self_of_one_le hD1 (by norm_num)).trans hDhiX)
    have hlogxpos : 0 < Real.log x := Real.log_pos (by linarith)
    have h1 : Cbil * (3 * ∑ r' : Fin (R + 1), rosserExpansionCost (2 ^ K) r'.val) * y * x ^ (-δ) ≤
        Ctot * (Real.log x) ^ ((R + 1) ^ 2) * y * x ^ (-δ) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hxpos.le _)
      refine mul_le_mul_of_nonneg_right ?_ hypos.le
      dsimp [Ctot]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCostLe (by norm_num : (0 : ℝ) ≤ 3)) hCbil.le
      linarith
    have h2 : Ctot * (Real.log x) ^ ((R + 1) ^ 2) * x ^ (-δ) ≤
        ((η / 4) * Real.exp (-Real.eulerMascheroniConstant)) / Real.log x := by
      rw [le_div_iff₀ hlogxpos]
      have h3 := hRemAbs x hx10
      rw [pow_succ] at h3
      linarith
    have h3 : ((η / 4) * Real.exp (-Real.eulerMascheroniConstant)) / Real.log x ≤
        ((η / 4) * Real.exp (-Real.eulerMascheroniConstant)) / Real.log (D ^ ((1 : ℝ) / (5/2))) :=
      div_le_div_of_nonneg_left (by positivity) hlogCutpos hlogCutx
    have h4 : Ctot * (Real.log x) ^ ((R + 1) ^ 2) * y * x ^ (-δ) ≤
        ((y / 2) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / (5/2))))) * (η / 2) := by
      have hmul := mul_le_mul_of_nonneg_right (h2.trans h3) hypos.le
      calc
        Ctot * (Real.log x) ^ ((R + 1) ^ 2) * y * x ^ (-δ)
            = Ctot * (Real.log x) ^ ((R + 1) ^ 2) * x ^ (-δ) * y := by ring
        _ ≤ ((η / 4) * Real.exp (-Real.eulerMascheroniConstant)) / Real.log (D ^ ((1 : ℝ) / (5/2))) * y := hmul
        _ = ((y / 2) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / (5/2))))) * (η / 2) := by ring
    exact (hRem.trans h1).trans h4
  have hAbsLo := (abs_le.mp hRemSmall).1
  linarith

end
end Conjectures.Goldbach.OaildLegRough_aux

theorem Conjectures.Goldbach.OaildLegRough : (by
  classical
  exact
    let rough := fun m : ℕ => 1 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → m < p^4
    let Ω := fun m : ℕ => m.primeFactorsList.length
    let F := fun N : ℕ => (Finset.Ioo (N^2) ((N+1)^2)).filter (fun n => rough (n))
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N → 0 < (F N).card) := by
  exact Conjectures.Goldbach.OaildLegRough_aux.in_gap (Conjectures.Goldbach.OaildLegRough_aux.strip_pos
    Conjectures.Goldbach.OaildLegRough_aux.lowerFactor_pos (Conjectures.Goldbach.OaildLegRough_aux.siftSum_quarter
      Conjectures.Goldbach.OaildLegRough_aux.strip_bilinear))
