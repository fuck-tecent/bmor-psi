import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.FiniteSingularProductLower
import Conjectures.Goldbach.RhSchoenfeldPiAssembly
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.KcDeviationMultipleOfEven.P0
import Conjectures.Goldbach.KcDeviationMultipleOfEven.B1
import Conjectures.Goldbach.KcDeviationMultipleOfEven.B2
import Conjectures.Goldbach.KcDeviationMultipleOfEven.B4
import Conjectures.Goldbach.KcDeviationMultipleOfEven.B3d
import Conjectures.Goldbach.KcDeviationMultipleOfEven.B5
import Conjectures.Goldbach.KcDeviationMultipleOfEven.B6
import Conjectures.Goldbach.KcDeviationMultipleOfEven.B7
import Conjectures.Goldbach.KcDeviationMultipleOfEven.B8

namespace KCDevMult

open Real Finset Filter
open scoped BigOperators Classical Topology

private lemma exists_large_A_pow_log (C K : ℝ) (d : ℕ) (hC : 0 < C) (hK : 0 ≤ K) (A0 : ℝ) :
    ∃ A : ℝ, max 5 A0 ≤ A ∧ C * (K + Real.log (2 * (A + 1))) ^ d < Real.sqrt A := by
  have hlim : Tendsto (fun A : ℝ => C * (K + Real.log (2 * (A + 1))) ^ d / Real.sqrt A)
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun A : ℝ => A ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    let M : ℝ := C * (K + 4 * ((d : ℝ) + 1) * (4 : ℝ) ^ (1 / (4 * ((d : ℝ) + 1)))) ^ d
    have hM : 0 ≤ M := by dsimp [M]; positivity
    refine squeeze_zero_norm' (a := fun A => M * A ^ (-(1 / 4 : ℝ))) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with A hA
      have hApos : 0 < A := by linarith
      have h2A : 2 * (A + 1) ≤ 4 * A := by linarith
      have hlogA : Real.log (2 * (A + 1)) ≤ Real.log (4 * A) :=
        Real.log_le_log (by linarith) h2A
      have hα : 0 < (1 / (4 * ((d : ℝ) + 1)) : ℝ) := by positivity
      have hrp := Real.log_le_rpow_div (show 0 ≤ 4 * A by linarith) hα
      have h4A : (4 * A) ^ (1 / (4 * ((d : ℝ) + 1))) =
          (4 : ℝ) ^ (1 / (4 * ((d : ℝ) + 1))) * A ^ (1 / (4 * ((d : ℝ) + 1))) :=
        Real.mul_rpow (by norm_num) hApos.le
      have h1le : (1 : ℝ) ≤ A ^ (1 / (4 * ((d : ℝ) + 1))) :=
        Real.one_le_rpow hA hα.le
      have hlog_bd : K + Real.log (2 * (A + 1)) ≤
          (K + 4 * ((d : ℝ) + 1) * (4 : ℝ) ^ (1 / (4 * ((d : ℝ) + 1)))) *
            A ^ (1 / (4 * ((d : ℝ) + 1))) := by
        have hdiv : (4 * A) ^ (1 / (4 * ((d : ℝ) + 1))) / (1 / (4 * ((d : ℝ) + 1))) =
            4 * ((d : ℝ) + 1) * (4 : ℝ) ^ (1 / (4 * ((d : ℝ) + 1))) *
              A ^ (1 / (4 * ((d : ℝ) + 1))) := by
          rw [h4A, div_eq_mul_inv, one_div, inv_inv]; ring
        have hK1 : K ≤ K * A ^ (1 / (4 * ((d : ℝ) + 1))) :=
          le_mul_of_one_le_right hK h1le
        linarith
      have hlog_nn : 0 ≤ K + Real.log (2 * (A + 1)) := by
        have : 0 ≤ Real.log (2 * (A + 1)) := Real.log_nonneg (by linarith)
        linarith
      have hpow_bd : (K + Real.log (2 * (A + 1))) ^ d ≤
          (K + 4 * ((d : ℝ) + 1) * (4 : ℝ) ^ (1 / (4 * ((d : ℝ) + 1)))) ^ d *
            A ^ (1 / 4 : ℝ) := by
        have h1 := pow_le_pow_left₀ hlog_nn hlog_bd d
        rw [mul_pow, ← Real.rpow_natCast (A ^ _), ← Real.rpow_mul hApos.le] at h1
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        apply Real.rpow_le_rpow_of_exponent_le hA
        rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * ((d : ℝ) + 1))]
        linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hApos.le]
      calc
        C * (K + Real.log (2 * (A + 1))) ^ d * A ^ (-(1 / 2 : ℝ))
            ≤ C * ((K + 4 * ((d : ℝ) + 1) * (4 : ℝ) ^ (1 / (4 * ((d : ℝ) + 1)))) ^ d *
                A ^ (1 / 4 : ℝ)) * A ^ (-(1 / 2 : ℝ)) := by gcongr
        _ = M * (A ^ (1 / 4 : ℝ) * A ^ (-(1 / 2 : ℝ))) := by dsimp [M]; ring
        _ = M * A ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_add hApos]; norm_num
    · simpa only [mul_zero] using hpow.const_mul M
  have hev := (hlim.eventually (gt_mem_nhds zero_lt_one)).and (eventually_ge_atTop (max 5 A0))
  obtain ⟨A, hlt, hge⟩ := hev.exists
  have hApos : 0 < A := by
    have : (5 : ℝ) ≤ A := (le_max_left 5 A0).trans hge
    linarith
  exact ⟨A, hge, (div_lt_one (Real.sqrt_pos.mpr hApos)).mp hlt⟩

private lemma one_lt_log_three_mul {M : ℕ} (hM : 2 ≤ M) : (1 : ℝ) < Real.log (3 * (M : ℝ)) := by
  have h6 : (6 : ℝ) ≤ 3 * (M : ℝ) := by
    have hMR : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have he : Real.exp 1 < 6 := by linarith [Real.exp_one_lt_d9]
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le he h6)

private lemma half_main_of_not_negDev {N : ℝ} {P : Finset ℕ} {n : ℕ}
    (hnP : n ∈ P) (hnot : n ∉ negDevSet N P)
    (hlo : N ≤ (n : ℝ)) (hhi : (n : ℝ) ≤ 2 * N) (hn2 : 2 ≤ n) (heven : Even n) :
    (1 / 2 : ℝ) * (n : ℝ) * SSing n ≤ RPrime n := by
  have hge : -(1 / 2 : ℝ) * (n : ℝ) ≤ RPrime n - (n : ℝ) * SSing n := by
    by_contra hlt
    push Not at hlt
    exact hnot (Finset.mem_filter.mpr ⟨hnP, hlo, hhi, heven, hlt⟩)
  have hS : (1 : ℝ) < SSing n := SSing_gt_one n hn2 heven
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith only [hge, hS, hn0]

private lemma main_part1 {C6 A1 A0 : ℝ} (hC6 : 0 < C6) (hA1_5 : 5 ≤ A1)
    (hA1_lt : C6 * (7 + Real.log (2 * (A1 + 1))) ^ 3 < Real.sqrt A1)
    (hA1A0 : 2 * (A1 + 1) ≤ A0)
    (hDev : ∀ (N : ℝ) (a0 k m : ℕ), 9 ≤ N → 1 ≤ k → 2 ≤ m →
      let P := (Finset.range m).image (fun i => a0 + i * k)
      (∀ n ∈ P, N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) →
      ((negDevSet N P).card : ℝ) ≤ C6 * Real.sqrt (m : ℝ) * (LVal N) ^ 3)
    {M : ℕ} (hM : 2 ≤ M) (hMeven : Even M) :
    ∃ k : ℕ, 0 < k ∧ (k : ℝ) ≤ A0 * (Real.log (3 * (M : ℝ))) ^ 6 ∧
      (1 / 2 : ℝ) * ((k * M : ℕ) : ℝ) * SSing (k * M) ≤ RPrime (k * M) := by
  have hMpos : 0 < M := by omega
  let ell : ℝ := Real.log (3 * (M : ℝ))
  have hell_gt1 : 1 < ell := one_lt_log_three_mul hM
  have hell_pos : 0 < ell := by linarith
  let R0 : ℕ := Nat.ceil (A1 * ell ^ 6)
  have hR0_lo : A1 * ell ^ 6 ≤ (R0 : ℝ) := Nat.le_ceil _
  have hR0_hi : (R0 : ℝ) ≤ (A1 + 1) * ell ^ 6 := by
    have h1 : (R0 : ℝ) < A1 * ell ^ 6 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hpow : (1 : ℝ) ≤ ell ^ 6 := one_le_pow₀ hell_gt1.le
    nlinarith only [h1, hpow]
  have hR0_ge5 : 5 ≤ R0 := by
    have hpow : (1 : ℝ) ≤ ell ^ 6 := one_le_pow₀ hell_gt1.le
    have h5 : (5 : ℝ) ≤ (R0 : ℝ) := by nlinarith only [hR0_lo, hA1_5, hpow]
    exact_mod_cast h5
  have hR0_pos : (0 : ℝ) < (R0 : ℝ) := by exact_mod_cast (show 0 < R0 by omega)
  let N1 : ℝ := ((R0 * M : ℕ) : ℝ)
  have hN1_ge9 : 9 ≤ N1 := by
    have h10 : 10 ≤ R0 * M := by nlinarith only [hR0_ge5, hM]
    have h10R : (10 : ℝ) ≤ ((R0 * M : ℕ) : ℝ) := by exact_mod_cast h10
    dsimp [N1]; linarith
  let P1 : Finset ℕ := (Finset.range R0).image (fun i => R0 * M + i * M)
  have hP1_in : ∀ n ∈ P1, N1 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N1 := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨i, hi, rfl⟩
    have hi' : i < R0 := Finset.mem_range.mp hi
    constructor
    · dsimp [N1]; push_cast; nlinarith only [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) M]
    · have hle : R0 * M + i * M ≤ 2 * (R0 * M) := by nlinarith only [hi', hMpos]
      have hleR : ((R0 * M + i * M : ℕ) : ℝ) ≤ ((2 * (R0 * M) : ℕ) : ℝ) := by exact_mod_cast hle
      dsimp [N1]; push_cast at hleR ⊢; linarith
  have hP1_card : P1.card = R0 := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range R0
    · intro i j hij
      exact Nat.eq_of_mul_eq_mul_right hMpos (Nat.add_left_cancel hij)
  have hL1 : LVal N1 ≤ (7 + Real.log (2 * (A1 + 1))) * ell := by
    have h3N : 3 * N1 = (3 * (M : ℝ)) * (R0 : ℝ) := by dsimp [N1]; push_cast; ring
    have hL1_eq : LVal N1 = ell + Real.log (R0 : ℝ) := by
      unfold LVal; rw [h3N, Real.log_mul (by positivity) hR0_pos.ne']
    have h1 : (R0 : ℝ) ≤ (2 * (A1 + 1)) * ell ^ 6 := by
      have : 0 ≤ (A1 + 1) * ell ^ 6 := by positivity
      linarith only [hR0_hi, this]
    have h2 := Real.log_le_log hR0_pos h1
    rw [Real.log_mul (by positivity) (pow_ne_zero 6 hell_pos.ne'), Real.log_pow] at h2
    have hle : Real.log ell ≤ ell := by linarith only [Real.log_le_sub_one_of_pos hell_pos]
    have hlog_nn : 0 ≤ Real.log (2 * (A1 + 1)) := Real.log_nonneg (by linarith)
    push_cast at h2
    rw [hL1_eq]
    nlinarith only [h2, hle, hlog_nn, hell_gt1]
  have hcard_lt : (negDevSet N1 P1).card < P1.card := by
    have hbd := hDev N1 (R0 * M) M R0 hN1_ge9 (by omega) (by omega) hP1_in
    have hsqrt_lo : Real.sqrt A1 * ell ^ 3 ≤ Real.sqrt (R0 : ℝ) := by
      have h1 : Real.sqrt (A1 * ell ^ 6) ≤ Real.sqrt (R0 : ℝ) := Real.sqrt_le_sqrt hR0_lo
      rw [Real.sqrt_mul (by linarith), show ell ^ 6 = (ell ^ 3) ^ 2 by ring,
        Real.sqrt_sq (by positivity)] at h1
      exact h1
    have hL1_nn : 0 ≤ LVal N1 := Real.log_nonneg (by linarith)
    have hL1_cube : (LVal N1) ^ 3 ≤ (7 + Real.log (2 * (A1 + 1))) ^ 3 * ell ^ 3 := by
      have := pow_le_pow_left₀ hL1_nn hL1 3
      rwa [mul_pow] at this
    have hR0_eq : (R0 : ℝ) = Real.sqrt (R0 : ℝ) * Real.sqrt (R0 : ℝ) :=
      (Real.mul_self_sqrt hR0_pos.le).symm
    have hltR : ((negDevSet N1 P1).card : ℝ) < (P1.card : ℝ) := by
      rw [hP1_card]
      calc
        ((negDevSet N1 P1).card : ℝ)
            ≤ C6 * Real.sqrt (R0 : ℝ) * (LVal N1) ^ 3 := hbd
        _ ≤ C6 * Real.sqrt (R0 : ℝ) * ((7 + Real.log (2 * (A1 + 1))) ^ 3 * ell ^ 3) := by gcongr
        _ = (C6 * (7 + Real.log (2 * (A1 + 1))) ^ 3) * (Real.sqrt (R0 : ℝ) * ell ^ 3) := by ring
        _ < Real.sqrt A1 * (Real.sqrt (R0 : ℝ) * ell ^ 3) :=
            mul_lt_mul_of_pos_right hA1_lt (by positivity)
        _ = Real.sqrt (R0 : ℝ) * (Real.sqrt A1 * ell ^ 3) := by ring
        _ ≤ Real.sqrt (R0 : ℝ) * Real.sqrt (R0 : ℝ) :=
            mul_le_mul_of_nonneg_left hsqrt_lo (Real.sqrt_nonneg _)
        _ = (R0 : ℝ) := hR0_eq.symm
    exact_mod_cast hltR
  obtain ⟨n, hnP1, hnNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  rcases Finset.mem_image.mp hnP1 with ⟨i, hi, rfl⟩
  have hi' : i < R0 := Finset.mem_range.mp hi
  let k : ℕ := R0 + i
  have hkM : R0 * M + i * M = k * M := by dsimp [k]; ring
  rw [hkM] at hnP1 hnNot
  obtain ⟨hlo, hhi⟩ := hP1_in (k * M) hnP1
  have hk_pos : 0 < k := by dsimp [k]; omega
  have hk_le : (k : ℝ) ≤ A0 * ell ^ 6 := by
    have hk2 : (k : ℝ) ≤ 2 * (R0 : ℝ) := by
      have : k ≤ 2 * R0 := by dsimp [k]; omega
      exact_mod_cast this
    nlinarith only [hk2, hR0_hi, hA1A0, pow_nonneg hell_pos.le 6]
  have hkM_ge2 : 2 ≤ k * M := by nlinarith only [hk_pos, hM]
  have hkM_even : Even (k * M) := hMeven.mul_left k
  exact ⟨k, hk_pos, hk_le, half_main_of_not_negDev hnP1 hnNot hlo hhi hkM_ge2 hkM_even⟩

private lemma main_part2 {C6 A2 A0 : ℝ} {Rmin : ℕ} (hC6 : 0 < C6) (hA2_5 : 5 ≤ A2)
    (hA2_Rmin : (Rmin : ℝ) ≤ A2)
    (hA2_lt : 2 * Real.sqrt 2 * C6 * (9 + Real.log (2 * (A2 + 1))) ^ 4 < Real.sqrt A2)
    (hA2A0 : 2 * (A2 + 1) ≤ A0)
    (hDev : ∀ (N : ℝ) (a0 k m : ℕ), 9 ≤ N → 1 ≤ k → 2 ≤ m →
      let P := (Finset.range m).image (fun i => a0 + i * k)
      (∀ n ∈ P, N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) →
      ((negDevSet N P).card : ℝ) ≤ C6 * Real.sqrt (m : ℝ) * (LVal N) ^ 3)
    (hPrimes : ∀ R0 : ℕ, Rmin ≤ R0 →
      (R0 : ℝ) / (2 * Real.log (2 * (R0 : ℝ))) ≤
        (((Finset.Icc R0 (2 * R0)).filter Nat.Prime).card : ℝ))
    {M : ℕ} (hM : 2 ≤ M) (hMeven : Even M) :
    ∃ k' : ℕ, Nat.Prime k' ∧
      (k' : ℝ) ≤ A0 * (Real.log (3 * (M : ℝ))) ^ 6 *
        (1 + Real.log (Real.log (3 * (M : ℝ)))) ^ 2 ∧
      (1 / 2 : ℝ) * ((k' * M : ℕ) : ℝ) * SSing (k' * M) ≤ RPrime (k' * M) := by
  have hMpos : 0 < M := by omega
  let ell : ℝ := Real.log (3 * (M : ℝ))
  have hell_gt1 : 1 < ell := one_lt_log_three_mul hM
  have hell_pos : 0 < ell := by linarith
  let HM : ℝ := 1 + Real.log ell
  have hHM_ge1 : 1 ≤ HM := by dsimp [HM]; linarith only [Real.log_pos hell_gt1]
  have hHM_le_ell : HM ≤ ell := by dsimp [HM]; linarith only [Real.log_le_sub_one_of_pos hell_pos]
  let R0 : ℕ := Nat.ceil (A2 * ell ^ 6 * HM ^ 2)
  have hpow_ge1 : (1 : ℝ) ≤ ell ^ 6 * HM ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hell_gt1.le) (one_le_pow₀ hHM_ge1)
  have hR0_lo : A2 * ell ^ 6 * HM ^ 2 ≤ (R0 : ℝ) := Nat.le_ceil _
  have hR0_hi : (R0 : ℝ) ≤ (A2 + 1) * ell ^ 6 * HM ^ 2 := by
    have h1 : (R0 : ℝ) < A2 * ell ^ 6 * HM ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith only [h1, hpow_ge1]
  have hR0_ge5 : 5 ≤ R0 := by
    have h5 : (5 : ℝ) ≤ (R0 : ℝ) := by nlinarith only [hR0_lo, hA2_5, hpow_ge1]
    exact_mod_cast h5
  have hR0_geRmin : Rmin ≤ R0 := by
    have hR : (Rmin : ℝ) ≤ (R0 : ℝ) := by nlinarith only [hR0_lo, hA2_Rmin, hpow_ge1]
    exact_mod_cast hR
  have hR0_pos : (0 : ℝ) < (R0 : ℝ) := by exact_mod_cast (show 0 < R0 by omega)
  have hR0_ge5R : (5 : ℝ) ≤ (R0 : ℝ) := by exact_mod_cast hR0_ge5
  let N2 : ℝ := ((R0 * M : ℕ) : ℝ)
  have hN2_ge9 : 9 ≤ N2 := by
    have h10 : 10 ≤ R0 * M := by nlinarith only [hR0_ge5, hM]
    have h10R : (10 : ℝ) ≤ ((R0 * M : ℕ) : ℝ) := by exact_mod_cast h10
    dsimp [N2]; linarith
  let P2 : Finset ℕ := (Finset.range (R0 + 1)).image (fun i => R0 * M + i * M)
  have hP2_in : ∀ n ∈ P2, N2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N2 := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨i, hi, rfl⟩
    have hi' : i ≤ R0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    constructor
    · dsimp [N2]; push_cast; nlinarith only [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) M]
    · have hle : R0 * M + i * M ≤ 2 * (R0 * M) := by nlinarith only [hi', hMpos]
      have hleR : ((R0 * M + i * M : ℕ) : ℝ) ≤ ((2 * (R0 * M) : ℕ) : ℝ) := by exact_mod_cast hle
      dsimp [N2]; push_cast at hleR ⊢; linarith
  have h2R0_le : 2 * (R0 : ℝ) ≤ (2 * (A2 + 1)) * ell ^ 8 := by
    have hHM2 : HM ^ 2 ≤ ell ^ 2 := pow_le_pow_left₀ (by linarith) hHM_le_ell 2
    have hmul : ell ^ 6 * HM ^ 2 ≤ ell ^ 8 := by
      calc
        ell ^ 6 * HM ^ 2 ≤ ell ^ 6 * ell ^ 2 := by gcongr
        _ = ell ^ 8 := by ring
    nlinarith only [hR0_hi, hmul, hA2_5]
  have hlog2R0_raw : Real.log (2 * (R0 : ℝ)) ≤ Real.log (2 * (A2 + 1)) + 8 * Real.log ell := by
    have h2 := Real.log_le_log (by positivity : (0 : ℝ) < 2 * (R0 : ℝ)) h2R0_le
    rw [Real.log_mul (by positivity) (pow_ne_zero 8 hell_pos.ne'), Real.log_pow] at h2
    push_cast at h2
    exact h2
  have hlogA2_nn : 0 ≤ Real.log (2 * (A2 + 1)) := Real.log_nonneg (by linarith)
  have hlog2R0_pos : 0 < Real.log (2 * (R0 : ℝ)) := Real.log_pos (by linarith only [hR0_ge5R])
  have hlog2R0_le : Real.log (2 * (R0 : ℝ)) ≤ (9 + Real.log (2 * (A2 + 1))) * HM := by
    have hlog_ell_nn : 0 ≤ Real.log ell := (Real.log_pos hell_gt1).le
    have h1 : HM = 1 + Real.log ell := rfl
    nlinarith only [hlog2R0_raw, hlogA2_nn, hlog_ell_nn, h1]
  have hL2 : LVal N2 ≤ (9 + Real.log (2 * (A2 + 1))) * ell := by
    have h3N : 3 * N2 = (3 * (M : ℝ)) * (R0 : ℝ) := by dsimp [N2]; push_cast; ring
    have hL2_eq : LVal N2 = ell + Real.log (R0 : ℝ) := by
      unfold LVal; rw [h3N, Real.log_mul (by positivity) hR0_pos.ne']
    have hlogR0 : Real.log (R0 : ℝ) ≤ Real.log (2 * (R0 : ℝ)) :=
      Real.log_le_log hR0_pos (by linarith only [hR0_pos])
    have hle_ell : Real.log ell ≤ ell := by linarith only [Real.log_le_sub_one_of_pos hell_pos]
    rw [hL2_eq]
    nlinarith only [hlogR0, hlog2R0_raw, hle_ell, hlogA2_nn, hell_gt1]
  let PrimesSet : Finset ℕ := (Finset.Icc R0 (2 * R0)).filter Nat.Prime
  let PrimesImg : Finset ℕ := PrimesSet.image (fun p => p * M)
  have hPrimesImg_sub : PrimesImg ⊆ P2 := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    refine Finset.mem_image.mpr ⟨p - R0, Finset.mem_range.mpr (by omega), ?_⟩
    have hadd : R0 + (p - R0) = p := Nat.add_sub_of_le hlo
    calc
      R0 * M + (p - R0) * M = (R0 + (p - R0)) * M := (Nat.add_mul _ _ _).symm
      _ = p * M := by rw [hadd]
  have hPrimesImg_card : PrimesImg.card = PrimesSet.card := by
    rw [Finset.card_image_of_injective]
    intro p q hpq
    exact Nat.eq_of_mul_eq_mul_right hMpos hpq
  have hcard_lt : (negDevSet N2 P2).card < PrimesImg.card := by
    rw [hPrimesImg_card]
    have hbd := hDev N2 (R0 * M) M (R0 + 1) hN2_ge9 (by omega) (by omega) hP2_in
    have hpr := hPrimes R0 hR0_geRmin
    have hsqrt_R01 : Real.sqrt ((R0 + 1 : ℕ) : ℝ) ≤ Real.sqrt 2 * Real.sqrt (R0 : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      apply Real.sqrt_le_sqrt
      push_cast; linarith only [hR0_ge5R]
    have hsqrt_lo : Real.sqrt A2 * ell ^ 3 * HM ≤ Real.sqrt (R0 : ℝ) := by
      have h1 : Real.sqrt (A2 * ell ^ 6 * HM ^ 2) ≤ Real.sqrt (R0 : ℝ) := Real.sqrt_le_sqrt hR0_lo
      have h2 : A2 * ell ^ 6 * HM ^ 2 = A2 * (ell ^ 3 * HM) ^ 2 := by ring
      rw [h2, Real.sqrt_mul (by linarith), Real.sqrt_sq (by positivity)] at h1
      linarith only [h1]
    have hL2_nn : 0 ≤ LVal N2 := Real.log_nonneg (by linarith only [hN2_ge9])
    have hL2_cube : (LVal N2) ^ 3 ≤ (9 + Real.log (2 * (A2 + 1))) ^ 3 * ell ^ 3 := by
      have := pow_le_pow_left₀ hL2_nn hL2 3
      rwa [mul_pow] at this
    have hR0_eq : (R0 : ℝ) = Real.sqrt (R0 : ℝ) * Real.sqrt (R0 : ℝ) :=
      (Real.mul_self_sqrt hR0_pos.le).symm
    have hltR : ((negDevSet N2 P2).card : ℝ) < (PrimesSet.card : ℝ) := by
      apply lt_of_lt_of_le _ hpr
      rw [lt_div_iff₀ (by positivity : 0 < 2 * Real.log (2 * (R0 : ℝ)))]
      calc
        ((negDevSet N2 P2).card : ℝ) * (2 * Real.log (2 * (R0 : ℝ)))
            ≤ (C6 * Real.sqrt ((R0 + 1 : ℕ) : ℝ) * (LVal N2) ^ 3) *
                (2 * ((9 + Real.log (2 * (A2 + 1))) * HM)) := by gcongr
        _ ≤ (C6 * (Real.sqrt 2 * Real.sqrt (R0 : ℝ)) *
              ((9 + Real.log (2 * (A2 + 1))) ^ 3 * ell ^ 3)) *
              (2 * ((9 + Real.log (2 * (A2 + 1))) * HM)) := by gcongr
        _ = (2 * Real.sqrt 2 * C6 * (9 + Real.log (2 * (A2 + 1))) ^ 4) *
              (Real.sqrt (R0 : ℝ) * (ell ^ 3 * HM)) := by ring
        _ < Real.sqrt A2 * (Real.sqrt (R0 : ℝ) * (ell ^ 3 * HM)) :=
              mul_lt_mul_of_pos_right hA2_lt (by positivity)
        _ = Real.sqrt (R0 : ℝ) * (Real.sqrt A2 * ell ^ 3 * HM) := by ring
        _ ≤ Real.sqrt (R0 : ℝ) * Real.sqrt (R0 : ℝ) :=
              mul_le_mul_of_nonneg_left hsqrt_lo (Real.sqrt_nonneg _)
        _ = (R0 : ℝ) := hR0_eq.symm
    exact_mod_cast hltR
  obtain ⟨n, hnImg, hnNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  rcases Finset.mem_image.mp hnImg with ⟨k', hk', rfl⟩
  have hk'P2 : k' * M ∈ P2 := hPrimesImg_sub hnImg
  obtain ⟨hk'Icc, hk'Prime⟩ := Finset.mem_filter.mp hk'
  obtain ⟨_, hk'hi⟩ := Finset.mem_Icc.mp hk'Icc
  obtain ⟨hlo, hhi⟩ := hP2_in (k' * M) hk'P2
  have hk'_le : (k' : ℝ) ≤ A0 * ell ^ 6 * HM ^ 2 := by
    have hk'2 : (k' : ℝ) ≤ 2 * (R0 : ℝ) := by exact_mod_cast hk'hi
    nlinarith only [hk'2, hR0_hi, hA2A0, hpow_ge1]
  have hk'M_ge2 : 2 ≤ k' * M := by nlinarith only [hk'Prime.two_le, hM]
  have hk'M_even : Even (k' * M) := hMeven.mul_left k'
  exact ⟨k', hk'Prime, hk'_le, half_main_of_not_negDev hk'P2 hnNot hlo hhi hk'M_ge2 hk'M_even⟩

theorem main_theorem :
    ∃ A0 : ℝ, 1 ≤ A0 ∧ ∀ M : ℕ, 2 ≤ M → Even M →
      ∃ k : ℕ, 0 < k ∧ (k : ℝ) ≤ A0 * (Real.log (3 * (M : ℝ))) ^ 6 ∧
        (1 / 2 : ℝ) * ((k * M : ℕ) : ℝ) * SSing (k * M) ≤ RPrime (k * M) ∧
        ∃ k' : ℕ, Nat.Prime k' ∧
          (k' : ℝ) ≤ A0 * (Real.log (3 * (M : ℝ))) ^ 6 *
            (1 + Real.log (Real.log (3 * (M : ℝ)))) ^ 2 ∧
          (1 / 2 : ℝ) * ((k' * M : ℕ) : ℝ) * SSing (k' * M) ≤ RPrime (k' * M) := by
  obtain ⟨C6, hC6_ge1, hDev⟩ := lemma17_neg_dev_bound
  obtain ⟨Rmin, _, hPrimes⟩ := dyadic_primes_lower
  have hC6_pos : 0 < C6 := by linarith
  obtain ⟨A1, hA1_ge, hA1_lt⟩ := exists_large_A_pow_log C6 7 3 hC6_pos (by norm_num) 5
  obtain ⟨A2, hA2_ge, hA2_lt⟩ :=
    exists_large_A_pow_log (2 * Real.sqrt 2 * C6) 9 4 (by positivity) (by norm_num) (max 5 (Rmin : ℝ))
  have hA1_5 : (5 : ℝ) ≤ A1 := (le_max_left 5 5).trans hA1_ge
  have hA2_5 : (5 : ℝ) ≤ A2 := (le_max_left 5 _).trans hA2_ge
  have hA2_Rmin : (Rmin : ℝ) ≤ A2 := (le_max_right 5 (Rmin : ℝ)).trans ((le_max_right 5 _).trans hA2_ge)
  let A0 : ℝ := max (2 * (A1 + 1)) (2 * (A2 + 1))
  refine ⟨A0, by dsimp [A0]; linarith [le_max_left (2 * (A1 + 1)) (2 * (A2 + 1))], ?_⟩
  intro M hM hMeven
  obtain ⟨k, hk1, hk2, hk3⟩ := main_part1 hC6_pos hA1_5 hA1_lt (le_max_left _ _) hDev hM hMeven
  obtain ⟨k', hk'1, hk'2, hk'3⟩ :=
    main_part2 hC6_pos hA2_5 hA2_Rmin hA2_lt (le_max_right _ _) hDev hPrimes hM hMeven
  exact ⟨k, hk1, hk2, hk3, k', hk'1, hk'2, hk'3⟩

end KCDevMult

theorem Conjectures.Goldbach.KcDeviationMultipleOfEven : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let R := fun n : ℕ => ∑ p ∈ Finset.range (n+1), w p * w (n-p); let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∃ A0 : ℝ, 1 ≤ A0 ∧ ∀ M : ℕ, 2 ≤ M → Even M → ∃ k : ℕ, 0 < k ∧ (k : ℝ) ≤ A0 * (Real.log (3 * (M : ℝ))) ^ 6 ∧ (1 / 2 : ℝ) * ((k * M : ℕ) : ℝ) * S (k * M) ≤ R (k * M) ∧ ∃ k' : ℕ, Nat.Prime k' ∧ (k' : ℝ) ≤ A0 * (Real.log (3 * (M : ℝ))) ^ 6 * (1 + Real.log (Real.log (3 * (M : ℝ)))) ^ 2 ∧ (1 / 2 : ℝ) * ((k' * M : ℕ) : ℝ) * S (k' * M) ≤ R (k' * M)
) := by
  exact KCDevMult.main_theorem
