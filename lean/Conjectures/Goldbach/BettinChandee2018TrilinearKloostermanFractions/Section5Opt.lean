import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.OffDiagDefs
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Amplifier
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Diagonal

open Finset BigOperators

namespace BettinChandee

lemma real_log_le_rpow_div {x s : ℝ} (hx : 1 ≤ x) (hs : 0 < s) :
    Real.log x ≤ x ^ s / s := by
  have hx_pos : 0 < x := by linarith only [hx]
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos s)
  rw [Real.log_rpow hx_pos] at h1
  rw [le_div_iff₀ hs]
  linarith only [h1]

private lemma rpow_three_halves_add_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (3 / 2 : ℝ) ≤ 4 * (a ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ)) := by
  set m := max a b
  have hm : 0 ≤ m := le_trans ha (le_max_left a b)
  have hsum : a + b ≤ 2 * m := by
    have h1 : a ≤ m := le_max_left a b
    have h2 : b ≤ m := le_max_right a b
    linarith only [h1, h2]
  have hpow : (a + b) ^ (3 / 2 : ℝ) ≤ (2 * m) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (by linarith only [ha, hb]) hsum (by norm_num)
  have h2pow : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
    calc (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by norm_num
  have hmax : m ^ (3 / 2 : ℝ) ≤ a ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ) := by
    rcases le_total a b with hab | hba
    · have hm_eq : m = b := max_eq_right hab
      rw [hm_eq]
      have : 0 ≤ a ^ (3 / 2 : ℝ) := Real.rpow_nonneg ha _
      linarith only [this]
    · have hm_eq : m = a := max_eq_left hba
      rw [hm_eq]
      have : 0 ≤ b ^ (3 / 2 : ℝ) := Real.rpow_nonneg hb _
      linarith only [this]
  calc
    (a + b) ^ (3 / 2 : ℝ) ≤ (2 * m) ^ (3 / 2 : ℝ) := hpow
    _ = (2 : ℝ) ^ (3 / 2 : ℝ) * m ^ (3 / 2 : ℝ) := Real.mul_rpow (by norm_num) hm
    _ ≤ 4 * m ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hm _)
    _ ≤ 4 * (a ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hmax (by norm_num)

private lemma rpow_three_halves_add_three {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b + c) ^ (3 / 2 : ℝ) ≤ 16 * (a ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ) + c ^ (3 / 2 : ℝ)) := by
  have h1 := rpow_three_halves_add_two (add_nonneg ha hb) hc
  have h2 := rpow_three_halves_add_two ha hb
  have hc_nn : 0 ≤ c ^ (3 / 2 : ℝ) := Real.rpow_nonneg hc _
  linarith only [h1, h2, hc_nn]

private lemma amp_log_cond_of_ge {Z L_R δ : ℝ} (hZ : 2 ≤ Z) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hL : ((384 / δ) ^ 2) * Z ^ δ ≤ L_R) :
    24 * Real.log (2 * L_R) * Real.log Z ≤ L_R := by
  have hZ_pos : 0 < Z := by linarith only [hZ]
  have hK_ge : (384 : ℝ) ≤ 384 / δ := by
    rw [le_div_iff₀ hδ]; nlinarith only [hδ1]
  have hK2_ge : (384 : ℝ) ^ 2 ≤ (384 / δ) ^ 2 := by nlinarith only [hK_ge]
  have hZpow_ge : (1 : ℝ) ≤ Z ^ δ := Real.one_le_rpow (by linarith only [hZ]) hδ.le
  have hL_ge1 : (1 : ℝ) ≤ L_R := by nlinarith only [hL, hK2_ge, hZpow_ge]
  have hL_pos : 0 < L_R := by linarith only [hL_ge1]
  have hlog2L : Real.log (2 * L_R) ≤ 8 * L_R ^ (1 / 4 : ℝ) := by
    have h1 := real_log_le_rpow_div (x := 2 * L_R) (s := 1 / 4) (by linarith only [hL_ge1]) (by norm_num)
    have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    rw [Real.mul_rpow (by norm_num) hL_pos.le] at h1
    have h3 : (2 : ℝ) ^ (1 / 4 : ℝ) * L_R ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) =
        4 * (2 : ℝ) ^ (1 / 4 : ℝ) * L_R ^ (1 / 4 : ℝ) := by ring
    have h4 : 0 ≤ L_R ^ (1 / 4 : ℝ) := Real.rpow_nonneg hL_pos.le _
    nlinarith only [h1, h2, h3, h4]
  have hlogZ : Real.log Z ≤ (2 / δ) * Z ^ (δ / 2) := by
    have h1 := real_log_le_rpow_div (x := Z) (s := δ / 2) (by linarith only [hZ]) (by linarith only [hδ])
    have h2 : Z ^ (δ / 2) / (δ / 2) = (2 / δ) * Z ^ (δ / 2) := by field_simp [hδ.ne']
    linarith only [h1, h2]
  have hlogZ_nn : 0 ≤ Real.log Z := Real.log_nonneg (by linarith only [hZ])
  have hmul : 24 * Real.log (2 * L_R) * Real.log Z ≤ (384 / δ) * L_R ^ (1 / 4 : ℝ) * Z ^ (δ / 2) := by
    have h1 : Real.log (2 * L_R) * Real.log Z ≤ (8 * L_R ^ (1 / 4 : ℝ)) * ((2 / δ) * Z ^ (δ / 2)) :=
      mul_le_mul hlog2L hlogZ hlogZ_nn (by positivity)
    have h2 : 24 * ((8 * L_R ^ (1 / 4 : ℝ)) * ((2 / δ) * Z ^ (δ / 2))) =
        (384 / δ) * L_R ^ (1 / 4 : ℝ) * Z ^ (δ / 2) := by ring
    linarith only [h1, h2]
  have hL34 : (384 / δ) * Z ^ (δ / 2) ≤ L_R ^ (3 / 4 : ℝ) := by
    have hpow := Real.rpow_le_rpow (by positivity) hL (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rw [Real.mul_rpow (by positivity) (by positivity)] at hpow
    have hK34 : 384 / δ ≤ ((384 / δ) ^ 2) ^ (3 / 4 : ℝ) := by
      have hsq : ((384 / δ) ^ 2) ^ (3 / 4 : ℝ) = (384 / δ) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast (384 / δ) 2, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [hsq]
      calc 384 / δ = (384 / δ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (384 / δ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hK_ge]) (by norm_num)
    have hZ34 : Z ^ (δ / 2) ≤ (Z ^ δ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_mul hZ_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hZ]) (by linarith only [hδ])
    calc
      (384 / δ) * Z ^ (δ / 2)
        ≤ ((384 / δ) ^ 2) ^ (3 / 4 : ℝ) * (Z ^ δ) ^ (3 / 4 : ℝ) :=
          mul_le_mul hK34 hZ34 (by positivity) (by positivity)
      _ ≤ L_R ^ (3 / 4 : ℝ) := hpow
  have hL_split : L_R ^ (1 / 4 : ℝ) * L_R ^ (3 / 4 : ℝ) = L_R := by
    rw [← Real.rpow_add hL_pos]; norm_num
  have hfin : (384 / δ) * L_R ^ (1 / 4 : ℝ) * Z ^ (δ / 2) ≤ L_R := by
    calc
      (384 / δ) * L_R ^ (1 / 4 : ℝ) * Z ^ (δ / 2)
        = L_R ^ (1 / 4 : ℝ) * ((384 / δ) * Z ^ (δ / 2)) := by ring
      _ ≤ L_R ^ (1 / 4 : ℝ) * L_R ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hL34 (Real.rpow_nonneg hL_pos.le _)
      _ = L_R := hL_split
  exact hmul.trans hfin

abbrev OffDiagBoundProp : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (b L : ℕ) (M N A : ℝ) (ϑ : ℤ) (lam : ℝ) (β ν : ℕ → ℂ),
      1 ≤ b → 1 ≤ L → 1 ≤ M → 1 ≤ N → 1 ≤ A → ϑ ≠ 0 → |lam| ≤ 1 →
      Nat.Coprime b ϑ.natAbs →
      IsSquarefreeSupport b ϑ β →
      ‖sumOb b M N A (primeDyadic L) ϑ lam β ν‖ ≤
        C * ((2 * (b : ℝ) * (L : ℝ) * M * N * A) ^ ε) *
          Real.sqrt (1 + ((Int.natAbs ϑ : ℝ) * A) / ((b : ℝ) * M * N)) *
          (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 * (L : ℝ) *
          (((b : ℝ) ^ (3 / 4 : ℝ) * A * N ^ (5 / 4 : ℝ) * (L : ℝ) ^ (1 / 2 : ℝ)) / M ^ (1 / 2 : ℝ) +
           ((b : ℝ) ^ (1 / 2 : ℝ) * A * (L : ℝ) ^ (5 / 2 : ℝ) * N ^ (7 / 4 : ℝ)) / M +
           (b : ℝ) ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) * N)

private lemma opt_eq_t1 {b M N A : ℝ} (hb_pos : 0 < b) (hM_pos : 0 < M) (hN_pos : 0 < N) :
    A * M ^ 2 / (b * (M ^ (4 / 5 : ℝ) / (b ^ (3 / 5 : ℝ) * N ^ (11 / 10 : ℝ))) * N) =
      A * M ^ (6 / 5 : ℝ) * N ^ (1 / 10 : ℝ) / b ^ (2 / 5 : ℝ) := by
  have hM2 : M ^ (6 / 5 : ℝ) * M ^ (4 / 5 : ℝ) = M ^ 2 := by
    rw [← Real.rpow_add hM_pos, show (6 / 5 : ℝ) + 4 / 5 = 2 by norm_num, Real.rpow_two]
  have hb1 : b ^ (2 / 5 : ℝ) * b ^ (3 / 5 : ℝ) = b := by
    rw [← Real.rpow_add hb_pos, show (2 / 5 : ℝ) + 3 / 5 = 1 by norm_num, Real.rpow_one]
  have hN1 : N * N ^ (1 / 10 : ℝ) = N ^ (11 / 10 : ℝ) := by
    rw [show (11 / 10 : ℝ) = 1 + 1 / 10 by norm_num, Real.rpow_add hN_pos, Real.rpow_one]
  have hdn : (b ^ (3 / 5 : ℝ) * N ^ (11 / 10 : ℝ)) ≠ 0 := by positivity
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have hmul : b * (M ^ (4 / 5 : ℝ) / (b ^ (3 / 5 : ℝ) * N ^ (11 / 10 : ℝ))) * N =
      (b * M ^ (4 / 5 : ℝ) * N) / (b ^ (3 / 5 : ℝ) * N ^ (11 / 10 : ℝ)) := by ring
  rw [hmul, mul_div_assoc', eq_div_iff hdn]
  calc
    A * M ^ 2 * b ^ (2 / 5 : ℝ) * (b ^ (3 / 5 : ℝ) * N ^ (11 / 10 : ℝ))
      = A * M ^ 2 * (b ^ (2 / 5 : ℝ) * b ^ (3 / 5 : ℝ)) * N ^ (11 / 10 : ℝ) := by ring
    _ = A * (M ^ (6 / 5 : ℝ) * M ^ (4 / 5 : ℝ)) * b * (N * N ^ (1 / 10 : ℝ)) := by rw [hM2, hb1, hN1]
    _ = A * M ^ (6 / 5 : ℝ) * N ^ (1 / 10 : ℝ) * (b * M ^ (4 / 5 : ℝ) * N) := by ring

private lemma opt_eq_t2 {b M N A : ℝ} (_hb_pos : 0 < b) (hM_pos : 0 < M) (_hN_pos : 0 < N) (_hA_pos : 0 < A) :
    M ^ 2 / (M ^ (4 / 5 : ℝ) / (b ^ (1 / 5 : ℝ) * A ^ (2 / 5 : ℝ) * N ^ (7 / 10 : ℝ))) =
      b ^ (1 / 5 : ℝ) * A ^ (2 / 5 : ℝ) * M ^ (6 / 5 : ℝ) * N ^ (7 / 10 : ℝ) := by
  have hM2 : M ^ (6 / 5 : ℝ) * M ^ (4 / 5 : ℝ) = M ^ 2 := by
    rw [← Real.rpow_add hM_pos, show (6 / 5 : ℝ) + 4 / 5 = 2 by norm_num, Real.rpow_two]
  rw [div_div_eq_mul_div, div_eq_iff (by positivity)]
  rw [← hM2]; ring

private lemma opt_eq_t3 {b M N A : ℝ} (hM_pos : 0 < M) (hN_pos : 0 < N) (hA_pos : 0 < A) :
    b ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) * M * N / (M ^ (2 / 5 : ℝ) / (A ^ (1 / 5 : ℝ) * N ^ (3 / 10 : ℝ))) =
      A ^ (7 / 10 : ℝ) * b ^ (1 / 2 : ℝ) * M ^ (3 / 5 : ℝ) * N ^ (13 / 10 : ℝ) := by
  have hM1 : M ^ (3 / 5 : ℝ) * M ^ (2 / 5 : ℝ) = M := by
    rw [← Real.rpow_add hM_pos, show (3 / 5 : ℝ) + 2 / 5 = 1 by norm_num, Real.rpow_one]
  have hA7 : A ^ (1 / 2 : ℝ) * A ^ (1 / 5 : ℝ) = A ^ (7 / 10 : ℝ) := by
    rw [← Real.rpow_add hA_pos]; norm_num
  have hN13 : N * N ^ (3 / 10 : ℝ) = N ^ (13 / 10 : ℝ) := by
    rw [show (13 / 10 : ℝ) = 1 + 3 / 10 by norm_num, Real.rpow_add hN_pos, Real.rpow_one]
  rw [div_div_eq_mul_div, div_eq_iff (by positivity)]
  calc
    b ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) * M * N * (A ^ (1 / 5 : ℝ) * N ^ (3 / 10 : ℝ))
      = (A ^ (1 / 2 : ℝ) * A ^ (1 / 5 : ℝ)) * b ^ (1 / 2 : ℝ) * M * (N * N ^ (3 / 10 : ℝ)) := by ring
    _ = A ^ (7 / 10 : ℝ) * b ^ (1 / 2 : ℝ) * (M ^ (3 / 5 : ℝ) * M ^ (2 / 5 : ℝ)) * N ^ (13 / 10 : ℝ) := by
        rw [hA7, hN13, hM1]
    _ = A ^ (7 / 10 : ℝ) * b ^ (1 / 2 : ℝ) * M ^ (3 / 5 : ℝ) * N ^ (13 / 10 : ℝ) * M ^ (2 / 5 : ℝ) := by ring

private lemma opt_t1_32 {b M N A : ℝ} (hb_pos : 0 < b) (hM_pos : 0 < M) (hN_pos : 0 < N) :
    b ^ (1 / 2 : ℝ) * A * (M ^ (4 / 5 : ℝ) / (b ^ (3 / 5 : ℝ) * N ^ (11 / 10 : ℝ))) ^ (3 / 2 : ℝ) *
      N ^ (7 / 4 : ℝ) = A * M ^ (6 / 5 : ℝ) * N ^ (1 / 10 : ℝ) / b ^ (2 / 5 : ℝ) := by
  rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hM_pos.le, ← Real.rpow_mul hb_pos.le, ← Real.rpow_mul hN_pos.le]
  have e1 : (4 / 5 : ℝ) * (3 / 2 : ℝ) = 6 / 5 := by norm_num
  have e2 : (3 / 5 : ℝ) * (3 / 2 : ℝ) = 9 / 10 := by norm_num
  have e3 : (11 / 10 : ℝ) * (3 / 2 : ℝ) = 33 / 20 := by norm_num
  rw [e1, e2, e3]
  have hb_eq : b ^ (1 / 2 : ℝ) * b ^ (2 / 5 : ℝ) = b ^ (9 / 10 : ℝ) := by
    rw [← Real.rpow_add hb_pos]; norm_num
  have hN_eq : N ^ (33 / 20 : ℝ) * N ^ (1 / 10 : ℝ) = N ^ (7 / 4 : ℝ) := by
    rw [← Real.rpow_add hN_pos]; norm_num
  have hrew : b ^ (1 / 2 : ℝ) * A * (M ^ (6 / 5 : ℝ) / (b ^ (9 / 10 : ℝ) * N ^ (33 / 20 : ℝ))) * N ^ (7 / 4 : ℝ) =
      (b ^ (1 / 2 : ℝ) * A * M ^ (6 / 5 : ℝ) * N ^ (7 / 4 : ℝ)) / (b ^ (9 / 10 : ℝ) * N ^ (33 / 20 : ℝ)) := by ring
  rw [hrew, div_eq_div_iff (by positivity) (by positivity)]
  calc
    b ^ (1 / 2 : ℝ) * A * M ^ (6 / 5 : ℝ) * N ^ (7 / 4 : ℝ) * b ^ (2 / 5 : ℝ)
      = A * M ^ (6 / 5 : ℝ) * (b ^ (1 / 2 : ℝ) * b ^ (2 / 5 : ℝ)) * N ^ (7 / 4 : ℝ) := by ring
    _ = A * M ^ (6 / 5 : ℝ) * b ^ (9 / 10 : ℝ) * (N ^ (33 / 20 : ℝ) * N ^ (1 / 10 : ℝ)) := by
        rw [hb_eq, hN_eq]
    _ = A * M ^ (6 / 5 : ℝ) * N ^ (1 / 10 : ℝ) * (b ^ (9 / 10 : ℝ) * N ^ (33 / 20 : ℝ)) := by ring

private lemma opt_t2_32 {b M N A : ℝ} (hb_pos : 0 < b) (hM_pos : 0 < M) (hN_pos : 0 < N) (hA_pos : 0 < A) :
    b ^ (1 / 2 : ℝ) * A * (M ^ (4 / 5 : ℝ) / (b ^ (1 / 5 : ℝ) * A ^ (2 / 5 : ℝ) * N ^ (7 / 10 : ℝ))) ^ (3 / 2 : ℝ) *
      N ^ (7 / 4 : ℝ) = b ^ (1 / 5 : ℝ) * A ^ (2 / 5 : ℝ) * M ^ (6 / 5 : ℝ) * N ^ (7 / 10 : ℝ) := by
  rw [Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hM_pos.le, ← Real.rpow_mul hb_pos.le, ← Real.rpow_mul hA_pos.le,
    ← Real.rpow_mul hN_pos.le]
  have e1 : (4 / 5 : ℝ) * (3 / 2 : ℝ) = 6 / 5 := by norm_num
  have e2 : (1 / 5 : ℝ) * (3 / 2 : ℝ) = 3 / 10 := by norm_num
  have e3 : (2 / 5 : ℝ) * (3 / 2 : ℝ) = 3 / 5 := by norm_num
  have e4 : (7 / 10 : ℝ) * (3 / 2 : ℝ) = 21 / 20 := by norm_num
  rw [e1, e2, e3, e4]
  have hb_eq : b ^ (1 / 5 : ℝ) * b ^ (3 / 10 : ℝ) = b ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hb_pos]; norm_num
  have hA_eq : A ^ (2 / 5 : ℝ) * A ^ (3 / 5 : ℝ) = A := by
    rw [← Real.rpow_add hA_pos, show (2 / 5 : ℝ) + 3 / 5 = 1 by norm_num, Real.rpow_one]
  have hN_eq : N ^ (21 / 20 : ℝ) * N ^ (7 / 10 : ℝ) = N ^ (7 / 4 : ℝ) := by
    rw [← Real.rpow_add hN_pos]; norm_num
  have hrew : b ^ (1 / 2 : ℝ) * A *
      (M ^ (6 / 5 : ℝ) / (b ^ (3 / 10 : ℝ) * A ^ (3 / 5 : ℝ) * N ^ (21 / 20 : ℝ))) * N ^ (7 / 4 : ℝ) =
      (b ^ (1 / 2 : ℝ) * A * M ^ (6 / 5 : ℝ) * N ^ (7 / 4 : ℝ)) /
        (b ^ (3 / 10 : ℝ) * A ^ (3 / 5 : ℝ) * N ^ (21 / 20 : ℝ)) := by ring
  rw [hrew, div_eq_iff (by positivity)]
  calc
    b ^ (1 / 2 : ℝ) * A * M ^ (6 / 5 : ℝ) * N ^ (7 / 4 : ℝ)
      = (b ^ (1 / 5 : ℝ) * b ^ (3 / 10 : ℝ)) * (A ^ (2 / 5 : ℝ) * A ^ (3 / 5 : ℝ)) *
          M ^ (6 / 5 : ℝ) * (N ^ (21 / 20 : ℝ) * N ^ (7 / 10 : ℝ)) := by rw [hb_eq, hA_eq, hN_eq]
    _ = b ^ (1 / 5 : ℝ) * A ^ (2 / 5 : ℝ) * M ^ (6 / 5 : ℝ) * N ^ (7 / 10 : ℝ) *
          (b ^ (3 / 10 : ℝ) * A ^ (3 / 5 : ℝ) * N ^ (21 / 20 : ℝ)) := by ring

private lemma opt_t3_32 {b M N A : ℝ} (hM_pos : 0 < M) (hN_pos : 0 < N) (hA_pos : 0 < A) :
    b ^ (1 / 2 : ℝ) * A * (M ^ (2 / 5 : ℝ) / (A ^ (1 / 5 : ℝ) * N ^ (3 / 10 : ℝ))) ^ (3 / 2 : ℝ) *
      N ^ (7 / 4 : ℝ) = A ^ (7 / 10 : ℝ) * b ^ (1 / 2 : ℝ) * M ^ (3 / 5 : ℝ) * N ^ (13 / 10 : ℝ) := by
  rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hM_pos.le, ← Real.rpow_mul hA_pos.le, ← Real.rpow_mul hN_pos.le]
  have e1 : (2 / 5 : ℝ) * (3 / 2 : ℝ) = 3 / 5 := by norm_num
  have e2 : (1 / 5 : ℝ) * (3 / 2 : ℝ) = 3 / 10 := by norm_num
  have e3 : (3 / 10 : ℝ) * (3 / 2 : ℝ) = 9 / 20 := by norm_num
  rw [e1, e2, e3]
  have hA_eq : A ^ (7 / 10 : ℝ) * A ^ (3 / 10 : ℝ) = A := by
    rw [← Real.rpow_add hA_pos, show (7 / 10 : ℝ) + 3 / 10 = 1 by norm_num, Real.rpow_one]
  have hN_eq : N ^ (9 / 20 : ℝ) * N ^ (13 / 10 : ℝ) = N ^ (7 / 4 : ℝ) := by
    rw [← Real.rpow_add hN_pos]; norm_num
  have hrew : b ^ (1 / 2 : ℝ) * A *
      (M ^ (3 / 5 : ℝ) / (A ^ (3 / 10 : ℝ) * N ^ (9 / 20 : ℝ))) * N ^ (7 / 4 : ℝ) =
      (b ^ (1 / 2 : ℝ) * A * M ^ (3 / 5 : ℝ) * N ^ (7 / 4 : ℝ)) /
        (A ^ (3 / 10 : ℝ) * N ^ (9 / 20 : ℝ)) := by ring
  rw [hrew, div_eq_iff (by positivity)]
  calc
    b ^ (1 / 2 : ℝ) * A * M ^ (3 / 5 : ℝ) * N ^ (7 / 4 : ℝ)
      = b ^ (1 / 2 : ℝ) * (A ^ (7 / 10 : ℝ) * A ^ (3 / 10 : ℝ)) * M ^ (3 / 5 : ℝ) *
          (N ^ (9 / 20 : ℝ) * N ^ (13 / 10 : ℝ)) := by rw [hA_eq, hN_eq]
    _ = A ^ (7 / 10 : ℝ) * b ^ (1 / 2 : ℝ) * M ^ (3 / 5 : ℝ) * N ^ (13 / 10 : ℝ) *
          (A ^ (3 / 10 : ℝ) * N ^ (9 / 20 : ℝ)) := by ring

private lemma opt_terms_bound {b M N A L_opt L_R X_min : ℝ}
    (hb : 1 ≤ b) (hM : 1 ≤ M) (hN : 1 ≤ N) (hA : 1 ≤ A)
    (hX : 1 ≤ X_min)
    (hLopt_def : L_opt = M ^ (4 / 5 : ℝ) / (b ^ (3 / 5 : ℝ) * N ^ (11 / 10 : ℝ)) +
      M ^ (4 / 5 : ℝ) / (b ^ (1 / 5 : ℝ) * A ^ (2 / 5 : ℝ) * N ^ (7 / 10 : ℝ)) +
      M ^ (2 / 5 : ℝ) / (A ^ (1 / 5 : ℝ) * N ^ (3 / 10 : ℝ)))
    (hL_lo : L_opt + X_min ≤ L_R) (hL_hi : L_R ≤ L_opt + X_min + 1) :
    (A * M * (b * N) ^ (1 / 2 : ℝ) / L_R ^ (1 / 2 : ℝ) +
     A * M ^ 2 / (b * L_R * N) +
     M ^ 2 / L_R +
     b ^ (3 / 4 : ℝ) * A * M ^ (1 / 2 : ℝ) * N ^ (5 / 4 : ℝ) / L_R ^ (1 / 2 : ℝ) +
     b ^ (1 / 2 : ℝ) * A * L_R ^ (3 / 2 : ℝ) * N ^ (7 / 4 : ℝ) +
     b ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) * M * N / L_R) ≤
    81 * X_min ^ (3 / 2 : ℝ) *
      (A * M * (b * N) ^ (1 / 2 : ℝ) +
       b ^ (3 / 4 : ℝ) * A * M ^ (1 / 2 : ℝ) * N ^ (5 / 4 : ℝ) +
       A * M ^ (6 / 5 : ℝ) * N ^ (1 / 10 : ℝ) / b ^ (2 / 5 : ℝ) +
       b ^ (1 / 5 : ℝ) * A ^ (2 / 5 : ℝ) * M ^ (6 / 5 : ℝ) * N ^ (7 / 10 : ℝ) +
       A ^ (7 / 10 : ℝ) * b ^ (1 / 2 : ℝ) * M ^ (3 / 5 : ℝ) * N ^ (13 / 10 : ℝ) +
       b ^ (1 / 2 : ℝ) * A * N ^ (7 / 4 : ℝ)) := by
  have hb_pos : 0 < b := by linarith only [hb]
  have hM_pos : 0 < M := by linarith only [hM]
  have hN_pos : 0 < N := by linarith only [hN]
  have hA_pos : 0 < A := by linarith only [hA]
  set t₁ : ℝ := M ^ (4 / 5 : ℝ) / (b ^ (3 / 5 : ℝ) * N ^ (11 / 10 : ℝ))
  set t₂ : ℝ := M ^ (4 / 5 : ℝ) / (b ^ (1 / 5 : ℝ) * A ^ (2 / 5 : ℝ) * N ^ (7 / 10 : ℝ))
  set t₃ : ℝ := M ^ (2 / 5 : ℝ) / (A ^ (1 / 5 : ℝ) * N ^ (3 / 10 : ℝ))
  have ht₁_pos : 0 < t₁ := by dsimp [t₁]; positivity
  have ht₂_pos : 0 < t₂ := by dsimp [t₂]; positivity
  have ht₃_pos : 0 < t₃ := by dsimp [t₃]; positivity
  have hLopt_eq : L_opt = t₁ + t₂ + t₃ := hLopt_def
  have hL_ge1 : 1 ≤ L_R := by linarith only [hL_lo, hLopt_eq, ht₁_pos, ht₂_pos, ht₃_pos, hX]
  have hL_pos : 0 < L_R := by linarith only [hL_ge1]
  have ht₁_le_L : t₁ ≤ L_R := by linarith only [hL_lo, hLopt_eq, ht₂_pos, ht₃_pos, hX]
  have ht₂_le_L : t₂ ≤ L_R := by linarith only [hL_lo, hLopt_eq, ht₁_pos, ht₃_pos, hX]
  have ht₃_le_L : t₃ ≤ L_R := by linarith only [hL_lo, hLopt_eq, ht₁_pos, ht₂_pos, hX]
  have hL12_ge1 : (1 : ℝ) ≤ L_R ^ (1 / 2 : ℝ) := Real.one_le_rpow hL_ge1 (by norm_num)
  have hX32_ge1 : (1 : ℝ) ≤ X_min ^ (3 / 2 : ℝ) := Real.one_le_rpow hX (by norm_num)
  have h1 : A * M * (b * N) ^ (1 / 2 : ℝ) / L_R ^ (1 / 2 : ℝ) ≤ A * M * (b * N) ^ (1 / 2 : ℝ) :=
    div_le_self (by positivity) hL12_ge1
  have h4 : b ^ (3 / 4 : ℝ) * A * M ^ (1 / 2 : ℝ) * N ^ (5 / 4 : ℝ) / L_R ^ (1 / 2 : ℝ) ≤
      b ^ (3 / 4 : ℝ) * A * M ^ (1 / 2 : ℝ) * N ^ (5 / 4 : ℝ) :=
    div_le_self (by positivity) hL12_ge1
  have h2 : A * M ^ 2 / (b * L_R * N) ≤ A * M ^ (6 / 5 : ℝ) * N ^ (1 / 10 : ℝ) / b ^ (2 / 5 : ℝ) := by
    have hden : b * t₁ * N ≤ b * L_R * N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht₁_le_L hb_pos.le) hN_pos.le
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans
      (le_of_eq (opt_eq_t1 hb_pos hM_pos hN_pos))
  have h3 : M ^ 2 / L_R ≤ b ^ (1 / 5 : ℝ) * A ^ (2 / 5 : ℝ) * M ^ (6 / 5 : ℝ) * N ^ (7 / 10 : ℝ) :=
    (div_le_div_of_nonneg_left (by positivity) ht₂_pos ht₂_le_L).trans
      (le_of_eq (opt_eq_t2 hb_pos hM_pos hN_pos hA_pos))
  have h6 : b ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) * M * N / L_R ≤
      A ^ (7 / 10 : ℝ) * b ^ (1 / 2 : ℝ) * M ^ (3 / 5 : ℝ) * N ^ (13 / 10 : ℝ) :=
    (div_le_div_of_nonneg_left (by positivity) ht₃_pos ht₃_le_L).trans
      (le_of_eq (opt_eq_t3 hM_pos hN_pos hA_pos))
  have hL32 : L_R ^ (3 / 2 : ℝ) ≤
      64 * (t₁ ^ (3 / 2 : ℝ) + t₂ ^ (3 / 2 : ℝ) + t₃ ^ (3 / 2 : ℝ)) + 16 * X_min ^ (3 / 2 : ℝ) := by
    have hle1 : L_R ≤ L_opt + 2 * X_min := by linarith only [hL_hi, hX]
    have hpow1 : L_R ^ (3 / 2 : ℝ) ≤ (L_opt + 2 * X_min) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow hL_pos.le hle1 (by norm_num)
    have hpow2 := rpow_three_halves_add_two (a := L_opt) (b := 2 * X_min)
      (by linarith only [hLopt_eq, ht₁_pos, ht₂_pos, ht₃_pos]) (by positivity)
    have hpow3 : L_opt ^ (3 / 2 : ℝ) ≤ 16 * (t₁ ^ (3 / 2 : ℝ) + t₂ ^ (3 / 2 : ℝ) + t₃ ^ (3 / 2 : ℝ)) := by
      rw [hLopt_eq]
      exact rpow_three_halves_add_three ht₁_pos.le ht₂_pos.le ht₃_pos.le
    have h2X : (2 * X_min) ^ (3 / 2 : ℝ) ≤ 4 * X_min ^ (3 / 2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by linarith only [hX])]
      have h232 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
        calc (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 4 := by norm_num
      exact mul_le_mul_of_nonneg_right h232 (by positivity)
    linarith only [hpow1, hpow2, hpow3, h2X]
  have ht₁_32 := opt_t1_32 (A := A) hb_pos hM_pos hN_pos
  have ht₂_32 := opt_t2_32 hb_pos hM_pos hN_pos hA_pos
  have ht₃_32 := opt_t3_32 (b := b) hM_pos hN_pos hA_pos
  have h5 : b ^ (1 / 2 : ℝ) * A * L_R ^ (3 / 2 : ℝ) * N ^ (7 / 4 : ℝ) ≤
      64 * (A * M ^ (6 / 5 : ℝ) * N ^ (1 / 10 : ℝ) / b ^ (2 / 5 : ℝ) +
            b ^ (1 / 5 : ℝ) * A ^ (2 / 5 : ℝ) * M ^ (6 / 5 : ℝ) * N ^ (7 / 10 : ℝ) +
            A ^ (7 / 10 : ℝ) * b ^ (1 / 2 : ℝ) * M ^ (3 / 5 : ℝ) * N ^ (13 / 10 : ℝ)) +
      16 * X_min ^ (3 / 2 : ℝ) * (b ^ (1 / 2 : ℝ) * A * N ^ (7 / 4 : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hL32 (by positivity : 0 ≤ b ^ (1 / 2 : ℝ) * A))
      (by positivity : 0 ≤ N ^ (7 / 4 : ℝ))
    have hexp : b ^ (1 / 2 : ℝ) * A *
        (64 * (t₁ ^ (3 / 2 : ℝ) + t₂ ^ (3 / 2 : ℝ) + t₃ ^ (3 / 2 : ℝ)) + 16 * X_min ^ (3 / 2 : ℝ)) *
        N ^ (7 / 4 : ℝ) =
        64 * (b ^ (1 / 2 : ℝ) * A * t₁ ^ (3 / 2 : ℝ) * N ^ (7 / 4 : ℝ) +
              b ^ (1 / 2 : ℝ) * A * t₂ ^ (3 / 2 : ℝ) * N ^ (7 / 4 : ℝ) +
              b ^ (1 / 2 : ℝ) * A * t₃ ^ (3 / 2 : ℝ) * N ^ (7 / 4 : ℝ)) +
        16 * X_min ^ (3 / 2 : ℝ) * (b ^ (1 / 2 : ℝ) * A * N ^ (7 / 4 : ℝ)) := by ring
    rw [hexp, ht₁_32, ht₂_32, ht₃_32] at hm
    exact hm
  set S_rhs : ℝ := A * M * (b * N) ^ (1 / 2 : ℝ) +
    b ^ (3 / 4 : ℝ) * A * M ^ (1 / 2 : ℝ) * N ^ (5 / 4 : ℝ) +
    A * M ^ (6 / 5 : ℝ) * N ^ (1 / 10 : ℝ) / b ^ (2 / 5 : ℝ) +
    b ^ (1 / 5 : ℝ) * A ^ (2 / 5 : ℝ) * M ^ (6 / 5 : ℝ) * N ^ (7 / 10 : ℝ) +
    A ^ (7 / 10 : ℝ) * b ^ (1 / 2 : ℝ) * M ^ (3 / 5 : ℝ) * N ^ (13 / 10 : ℝ) +
    b ^ (1 / 2 : ℝ) * A * N ^ (7 / 4 : ℝ)
  have hS_nn : 0 ≤ S_rhs := by dsimp [S_rhs]; positivity
  have h65 : (A * M * (b * N) ^ (1 / 2 : ℝ) +
      b ^ (3 / 4 : ℝ) * A * M ^ (1 / 2 : ℝ) * N ^ (5 / 4 : ℝ) +
      65 * (A * M ^ (6 / 5 : ℝ) * N ^ (1 / 10 : ℝ) / b ^ (2 / 5 : ℝ) +
            b ^ (1 / 5 : ℝ) * A ^ (2 / 5 : ℝ) * M ^ (6 / 5 : ℝ) * N ^ (7 / 10 : ℝ) +
            A ^ (7 / 10 : ℝ) * b ^ (1 / 2 : ℝ) * M ^ (3 / 5 : ℝ) * N ^ (13 / 10 : ℝ))) ≤
      65 * S_rhs := by
    have p1 : 0 ≤ A * M * (b * N) ^ (1 / 2 : ℝ) := by positivity
    have p2 : 0 ≤ b ^ (3 / 4 : ℝ) * A * M ^ (1 / 2 : ℝ) * N ^ (5 / 4 : ℝ) := by positivity
    have p6 : 0 ≤ b ^ (1 / 2 : ℝ) * A * N ^ (7 / 4 : ℝ) := by positivity
    dsimp [S_rhs]
    linarith only [p1, p2, p6]
  have h16 : 16 * X_min ^ (3 / 2 : ℝ) * (b ^ (1 / 2 : ℝ) * A * N ^ (7 / 4 : ℝ)) ≤
      16 * X_min ^ (3 / 2 : ℝ) * S_rhs := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have p1 : 0 ≤ A * M * (b * N) ^ (1 / 2 : ℝ) := by positivity
    have p2 : 0 ≤ b ^ (3 / 4 : ℝ) * A * M ^ (1 / 2 : ℝ) * N ^ (5 / 4 : ℝ) := by positivity
    have p3 : 0 ≤ A * M ^ (6 / 5 : ℝ) * N ^ (1 / 10 : ℝ) / b ^ (2 / 5 : ℝ) := by positivity
    have p4 : 0 ≤ b ^ (1 / 5 : ℝ) * A ^ (2 / 5 : ℝ) * M ^ (6 / 5 : ℝ) * N ^ (7 / 10 : ℝ) := by positivity
    have p5 : 0 ≤ A ^ (7 / 10 : ℝ) * b ^ (1 / 2 : ℝ) * M ^ (3 / 5 : ℝ) * N ^ (13 / 10 : ℝ) := by positivity
    dsimp [S_rhs]
    linarith only [p1, p2, p3, p4, p5]
  have htot : (A * M * (b * N) ^ (1 / 2 : ℝ) / L_R ^ (1 / 2 : ℝ) +
      A * M ^ 2 / (b * L_R * N) +
      M ^ 2 / L_R +
      b ^ (3 / 4 : ℝ) * A * M ^ (1 / 2 : ℝ) * N ^ (5 / 4 : ℝ) / L_R ^ (1 / 2 : ℝ) +
      b ^ (1 / 2 : ℝ) * A * L_R ^ (3 / 2 : ℝ) * N ^ (7 / 4 : ℝ) +
      b ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) * M * N / L_R) ≤
      65 * S_rhs + 16 * X_min ^ (3 / 2 : ℝ) * S_rhs := by
    linarith only [h1, h2, h3, h4, h5, h6, h65, h16]
  nlinarith only [htot, hX32_ge1, hS_nn]

theorem sumCb_sqfree_bound (hOb : OffDiagBoundProp) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (b : ℕ) (M N A : ℝ) (ϑ : ℤ) (lam : ℝ) (β ν : ℕ → ℂ),
      1 ≤ b → 1 ≤ M → 1 ≤ N → 1 ≤ A → ϑ ≠ 0 → |lam| ≤ 1 →
      Nat.Coprime b ϑ.natAbs →
      IsSquarefreeSupport b ϑ β →
      sumCb b M N A ϑ lam β ν ≤
        C * ((2 * (b : ℝ) * M * N * A * (ϑ.natAbs : ℝ)) ^ ε) *
          (1 + ((Int.natAbs ϑ : ℝ) * A) / ((b : ℝ) * M * N)) *
          (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 *
          (A * M * ((b : ℝ) * N) ^ (1 / 2 : ℝ) +
           (b : ℝ) ^ (3 / 4 : ℝ) * A * M ^ (1 / 2 : ℝ) * N ^ (5 / 4 : ℝ) +
           A * M ^ (6 / 5 : ℝ) * N ^ (1 / 10 : ℝ) / (b : ℝ) ^ (2 / 5 : ℝ) +
           (b : ℝ) ^ (1 / 5 : ℝ) * A ^ (2 / 5 : ℝ) * M ^ (6 / 5 : ℝ) * N ^ (7 / 10 : ℝ) +
           A ^ (7 / 10 : ℝ) * (b : ℝ) ^ (1 / 2 : ℝ) * M ^ (3 / 5 : ℝ) * N ^ (13 / 10 : ℝ) +
           (b : ℝ) ^ (1 / 2 : ℝ) * A * N ^ (7 / 4 : ℝ)) := by
  obtain ⟨L₀, hL₀_ge, hamp⟩ := sumCb_le_sumAmpD
  set δ : ℝ := min (ε / 10) (1 / 10)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_eps : δ ≤ ε / 10 := min_le_left _ _
  have hδ_le_1 : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  obtain ⟨C_D, hCD_pos, hDb⟩ := sumDb_bound δ hδ_pos
  obtain ⟨C_O, hCO_pos, hOb'⟩ := hOb δ hδ_pos
  set K_min : ℝ := max (L₀ : ℝ) ((384 / δ) ^ 2)
  have hKmin_ge10 : 10 ≤ K_min := le_trans (by exact_mod_cast hL₀_ge) (le_max_left _ _)
  have hKmin_pos : 0 < K_min := by linarith only [hKmin_ge10]
  set C_log : ℝ := (4 / δ ^ 2) * (6 + 4 * K_min)
  set C_all : ℝ := 144 * 81 * C_log * (C_D + C_O) * (3 + 2 * K_min) * K_min ^ (3 / 2 : ℝ)
  refine ⟨C_all, by positivity, ?_⟩
  intro b M N A ϑ lam β ν hb hM hN hA hϑ hlam hcop_bϑ hsupp
  have hb_R : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hϑ_R : (1 : ℝ) ≤ (ϑ.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hϑ
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith only [hb_R]
  have hM_pos : 0 < M := by linarith only [hM]
  have hN_pos : 0 < N := by linarith only [hN]
  have hA_pos : 0 < A := by linarith only [hA]
  set Z : ℝ := 2 * (b : ℝ) * M * N * A * (ϑ.natAbs : ℝ)
  have hZ_ge2 : 2 ≤ Z := by
    dsimp [Z]
    have h1 : 1 ≤ (b : ℝ) * M * N * A * (ϑ.natAbs : ℝ) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hb_R hM) hN) hA) hϑ_R
    linarith only [h1]
  have hZ_pos : 0 < Z := by linarith only [hZ_ge2]
  set X_min : ℝ := K_min * Z ^ δ
  have hZδ_ge1 : 1 ≤ Z ^ δ := Real.one_le_rpow (by linarith only [hZ_ge2]) hδ_pos.le
  have hX_ge10 : 10 ≤ X_min := by dsimp [X_min]; nlinarith only [hKmin_ge10, hZδ_ge1]
  set L_opt : ℝ := M ^ (4 / 5 : ℝ) / ((b : ℝ) ^ (3 / 5 : ℝ) * N ^ (11 / 10 : ℝ)) +
    M ^ (4 / 5 : ℝ) / ((b : ℝ) ^ (1 / 5 : ℝ) * A ^ (2 / 5 : ℝ) * N ^ (7 / 10 : ℝ)) +
    M ^ (2 / 5 : ℝ) / (A ^ (1 / 5 : ℝ) * N ^ (3 / 10 : ℝ))
  have hLopt_nn : 0 ≤ L_opt := by dsimp [L_opt]; positivity
  have hLopt_le_3M : L_opt ≤ 3 * M := by
    have hM45 : M ^ (4 / 5 : ℝ) ≤ M := by
      calc M ^ (4 / 5 : ℝ) ≤ M ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
        _ = M := Real.rpow_one M
    have hM25 : M ^ (2 / 5 : ℝ) ≤ M := by
      calc M ^ (2 / 5 : ℝ) ≤ M ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
        _ = M := Real.rpow_one M
    have d1 : 1 ≤ (b : ℝ) ^ (3 / 5 : ℝ) * N ^ (11 / 10 : ℝ) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hb_R (by norm_num)) (Real.one_le_rpow hN (by norm_num))
    have d2 : 1 ≤ (b : ℝ) ^ (1 / 5 : ℝ) * A ^ (2 / 5 : ℝ) * N ^ (7 / 10 : ℝ) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hb_R (by norm_num)) (Real.one_le_rpow hA (by norm_num)))
        (Real.one_le_rpow hN (by norm_num))
    have d3 : 1 ≤ A ^ (1 / 5 : ℝ) * N ^ (3 / 10 : ℝ) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hA (by norm_num)) (Real.one_le_rpow hN (by norm_num))
    have q1 : M ^ (4 / 5 : ℝ) / ((b : ℝ) ^ (3 / 5 : ℝ) * N ^ (11 / 10 : ℝ)) ≤ M :=
      (div_le_self (by positivity) d1).trans hM45
    have q2 : M ^ (4 / 5 : ℝ) / ((b : ℝ) ^ (1 / 5 : ℝ) * A ^ (2 / 5 : ℝ) * N ^ (7 / 10 : ℝ)) ≤ M :=
      (div_le_self (by positivity) d2).trans hM45
    have q3 : M ^ (2 / 5 : ℝ) / (A ^ (1 / 5 : ℝ) * N ^ (3 / 10 : ℝ)) ≤ M :=
      (div_le_self (by positivity) d3).trans hM25
    dsimp [L_opt]; linarith only [q1, q2, q3]
  set L : ℕ := Nat.ceil (L_opt + X_min)
  have hL_lo : L_opt + X_min ≤ (L : ℝ) := Nat.le_ceil _
  have hL_hi : (L : ℝ) ≤ L_opt + X_min + 1 := (Nat.ceil_lt_add_one (by linarith only [hLopt_nn, hX_ge10])).le
  have hL_ge_L₀ : L₀ ≤ L := by
    have h1 : (L₀ : ℝ) ≤ (L : ℝ) := by
      have h2 : (L₀ : ℝ) ≤ K_min := le_max_left _ _
      have h3 : K_min ≤ X_min := by dsimp [X_min]; nlinarith only [hKmin_pos, hZδ_ge1]
      linarith only [h2, h3, hL_lo, hLopt_nn]
    exact_mod_cast h1
  have hL_pos : 1 ≤ L := le_trans (by omega : 1 ≤ L₀) hL_ge_L₀
  have hL_R_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
  have hL_R_pos : (0 : ℝ) < (L : ℝ) := by linarith only [hL_R_ge1]
  have hL_log_cond : 24 * Real.log (2 * (L : ℝ)) * Real.log (M * (b : ℝ) * (ϑ.natAbs : ℝ)) ≤ (L : ℝ) := by
    have hK2 : ((384 / δ) ^ 2) * Z ^ δ ≤ (L : ℝ) := by
      have h1 : (384 / δ) ^ 2 ≤ K_min := le_max_right _ _
      have h2 : ((384 / δ) ^ 2) * Z ^ δ ≤ X_min := mul_le_mul_of_nonneg_right h1 (by positivity)
      linarith only [h2, hL_lo, hLopt_nn]
    have hZ_bound := amp_log_cond_of_ge hZ_ge2 hδ_pos hδ_le_1 hK2
    have hMb_le_Z : M * (b : ℝ) * (ϑ.natAbs : ℝ) ≤ Z := by
      dsimp [Z]
      have h1 : 1 ≤ 2 * N * A := by nlinarith only [hN, hA]
      have h2 : (M * (b : ℝ) * (ϑ.natAbs : ℝ)) * 1 ≤ (M * (b : ℝ) * (ϑ.natAbs : ℝ)) * (2 * N * A) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith only [h2]
    have hlog_mono : Real.log (M * (b : ℝ) * (ϑ.natAbs : ℝ)) ≤ Real.log Z :=
      Real.log_le_log (by positivity) hMb_le_Z
    have hlog2L_nn : 0 ≤ Real.log (2 * (L : ℝ)) := Real.log_nonneg (by linarith only [hL_R_ge1])
    have hm := mul_le_mul_of_nonneg_left hlog_mono (mul_nonneg (by norm_num : (0 : ℝ) ≤ 24) hlog2L_nn)
    linarith only [hm, hZ_bound]
  have hM_le_Z : M ≤ Z := by
    dsimp [Z]
    have h1 : 1 ≤ 2 * (b : ℝ) * N * A * (ϑ.natAbs : ℝ) := by
      have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hb_R hN)
        (one_le_mul_of_one_le_of_one_le hA hϑ_R)
      linarith only [this]
    have h2 : M * 1 ≤ M * (2 * (b : ℝ) * N * A * (ϑ.natAbs : ℝ)) := mul_le_mul_of_nonneg_left h1 hM_pos.le
    linarith only [h2]
  have hZδ_le_Z : Z ^ δ ≤ Z := by
    calc Z ^ δ ≤ Z ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hZ_ge2]) hδ_le_1
      _ = Z := Real.rpow_one Z
  have hL_le_Z : (L : ℝ) ≤ (3 + 2 * K_min) * Z := by
    have h1 : X_min + 1 ≤ 2 * X_min := by linarith only [hX_ge10]
    have h2 : X_min ≤ K_min * Z := mul_le_mul_of_nonneg_left hZδ_le_Z hKmin_pos.le
    linarith only [hL_hi, hLopt_le_3M, hM_le_Z, h1, h2]
  have hbase_le : 2 * (b : ℝ) * (L : ℝ) * M * N * A ≤ (3 + 2 * K_min) * Z ^ 2 := by
    have h1 : 2 * (b : ℝ) * M * N * A ≤ Z := by
      dsimp [Z]
      have := mul_le_mul_of_nonneg_left hϑ_R (by positivity : 0 ≤ 2 * (b : ℝ) * M * N * A)
      linarith only [this]
    have h2 : (2 * (b : ℝ) * M * N * A) * (L : ℝ) ≤ Z * ((3 + 2 * K_min) * Z) :=
      mul_le_mul h1 hL_le_Z hL_R_pos.le hZ_pos.le
    linarith only [h2]
  have hbase_rpow : (2 * (b : ℝ) * (L : ℝ) * M * N * A) ^ δ ≤ (3 + 2 * K_min) * Z ^ (2 * δ) := by
    have hK_pow : (3 + 2 * K_min) ^ δ ≤ 3 + 2 * K_min := by
      calc (3 + 2 * K_min) ^ δ ≤ (3 + 2 * K_min) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hKmin_ge10]) hδ_le_1
        _ = 3 + 2 * K_min := Real.rpow_one _
    have hZ2 : (Z ^ 2) ^ δ = Z ^ (2 * δ) := by
      rw [← Real.rpow_natCast Z 2, ← Real.rpow_mul hZ_pos.le]; push_cast; rfl
    calc
      (2 * (b : ℝ) * (L : ℝ) * M * N * A) ^ δ
        ≤ ((3 + 2 * K_min) * Z ^ 2) ^ δ := Real.rpow_le_rpow (by positivity) hbase_le hδ_pos.le
      _ = (3 + 2 * K_min) ^ δ * (Z ^ 2) ^ δ := Real.mul_rpow (by positivity) (by positivity)
      _ = (3 + 2 * K_min) ^ δ * Z ^ (2 * δ) := by rw [hZ2]
      _ ≤ (3 + 2 * K_min) * Z ^ (2 * δ) := mul_le_mul_of_nonneg_right hK_pow (by positivity)
  have hlog2L_sq : (Real.log (2 * (L : ℝ))) ^ 2 ≤ C_log * Z ^ δ := by
    have h1 : Real.log (2 * (L : ℝ)) ≤ (2 * (L : ℝ)) ^ (δ / 2) / (δ / 2) :=
      real_log_le_rpow_div (by linarith only [hL_R_ge1]) (by linarith only [hδ_pos])
    have hlog_nn : 0 ≤ Real.log (2 * (L : ℝ)) := Real.log_nonneg (by linarith only [hL_R_ge1])
    have h2 : (Real.log (2 * (L : ℝ))) ^ 2 ≤ ((2 * (L : ℝ)) ^ (δ / 2) / (δ / 2)) ^ 2 :=
      pow_le_pow_left₀ hlog_nn h1 2
    have h3 : ((2 * (L : ℝ)) ^ (δ / 2) / (δ / 2)) ^ 2 = (4 / δ ^ 2) * (2 * (L : ℝ)) ^ δ := by
      rw [div_pow, ← Real.rpow_natCast ((2 * (L : ℝ)) ^ (δ / 2)) 2, ← Real.rpow_mul (by positivity)]
      have he : δ / 2 * ((2 : ℕ) : ℝ) = δ := by push_cast; ring
      rw [he]; field_simp [hδ_pos.ne']; ring
    have h2L_le : 2 * (L : ℝ) ≤ (6 + 4 * K_min) * Z := by linarith only [hL_le_Z]
    have h4 : (2 * (L : ℝ)) ^ δ ≤ (6 + 4 * K_min) * Z ^ δ := by
      have ha := Real.rpow_le_rpow (by positivity) h2L_le hδ_pos.le
      rw [Real.mul_rpow (by positivity) hZ_pos.le] at ha
      have hK_p : (6 + 4 * K_min) ^ δ ≤ 6 + 4 * K_min := by
        calc (6 + 4 * K_min) ^ δ ≤ (6 + 4 * K_min) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hKmin_ge10]) hδ_le_1
          _ = 6 + 4 * K_min := Real.rpow_one _
      exact ha.trans (mul_le_mul_of_nonneg_right hK_p (by positivity))
    calc (Real.log (2 * (L : ℝ))) ^ 2
        ≤ (4 / δ ^ 2) * (2 * (L : ℝ)) ^ δ := h2.trans (le_of_eq h3)
      _ ≤ (4 / δ ^ 2) * ((6 + 4 * K_min) * Z ^ δ) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = C_log * Z ^ δ := by dsimp [C_log]; ring
  have hCb_amp := hamp b L M N A ϑ lam β ν hb hM hϑ hL_ge_L₀ hL_log_cond hsupp
  have hDb_app := hDb b L M N A (primeDyadic L) ϑ lam β ν hb hM hN hA hϑ hlam
    (isAmpSet_primeDyadic hL_pos) hcop_bϑ hsupp
  have hOb_app := hOb' b L M N A ϑ lam β ν hb hL_pos hM hN hA hϑ hlam hcop_bϑ hsupp
  set F_ϑ : ℝ := 1 + ((Int.natAbs ϑ : ℝ) * A) / ((b : ℝ) * M * N)
  have hF_ge1 : 1 ≤ F_ϑ := by
    dsimp [F_ϑ]; linarith [show (0 : ℝ) ≤ ((Int.natAbs ϑ : ℝ) * A) / ((b : ℝ) * M * N) by positivity]
  have hsqrtF_le_F : Real.sqrt F_ϑ ≤ F_ϑ := by
    rw [Real.sqrt_le_left (by linarith only [hF_ge1])]
    nlinarith only [hF_ge1]
  have hbase_comm : 2 * (b : ℝ) * (L : ℝ) * N * M * A = 2 * (b : ℝ) * (L : ℝ) * M * N * A := by ring
  rw [hbase_comm] at hDb_app
  set E_base : ℝ := (2 * (b : ℝ) * (L : ℝ) * M * N * A) ^ δ
  set Norm2 : ℝ := (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2
  set T_D : ℝ := A * Real.sqrt ((b : ℝ) * (L : ℝ) * N) + A * M / ((b : ℝ) * N) + M
  set T_O : ℝ := ((b : ℝ) ^ (3 / 4 : ℝ) * A * N ^ (5 / 4 : ℝ) * (L : ℝ) ^ (1 / 2 : ℝ)) / M ^ (1 / 2 : ℝ) +
    ((b : ℝ) ^ (1 / 2 : ℝ) * A * (L : ℝ) ^ (5 / 2 : ℝ) * N ^ (7 / 4 : ℝ)) / M +
    (b : ℝ) ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) * N
  have hT_D_nn : 0 ≤ T_D := by dsimp [T_D]; positivity
  have hT_O_nn : 0 ≤ T_O := by dsimp [T_O]; positivity
  have hamp_bound : ‖sumAmpD b M N A (primeDyadic L) ϑ lam β ν‖ ≤
      (C_D + C_O) * E_base * F_ϑ * Norm2 * (L : ℝ) * (T_D + T_O) := by
    rw [sumAmpD_eq_add]
    have htri := norm_add_le (sumDb b M N A (primeDyadic L) ϑ lam β ν)
      (sumOb b M N A (primeDyadic L) ϑ lam β ν)
    have hO2 : ‖sumOb b M N A (primeDyadic L) ϑ lam β ν‖ ≤
        C_O * E_base * F_ϑ * Norm2 * (L : ℝ) * T_O := by
      refine hOb_app.trans ?_
      have h1 : C_O * E_base * Real.sqrt F_ϑ * (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 *
          (L : ℝ) * T_O = (C_O * E_base * Norm2 * (L : ℝ) * T_O) * Real.sqrt F_ϑ := by dsimp [Norm2]; ring
      have h2 : C_O * E_base * F_ϑ * Norm2 * (L : ℝ) * T_O =
          (C_O * E_base * Norm2 * (L : ℝ) * T_O) * F_ϑ := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left hsqrtF_le_F (by dsimp [E_base, Norm2]; positivity)
    have hD1 : ‖sumDb b M N A (primeDyadic L) ϑ lam β ν‖ ≤ C_D * E_base * F_ϑ * Norm2 * (L : ℝ) * T_D := by
      dsimp [Norm2]; linarith only [hDb_app]
    have hD2 : C_D * E_base * F_ϑ * Norm2 * (L : ℝ) * T_D ≤
        C_D * E_base * F_ϑ * Norm2 * (L : ℝ) * (T_D + T_O) := by
      have : 0 ≤ C_D * E_base * F_ϑ * Norm2 * (L : ℝ) := by dsimp [E_base, F_ϑ, Norm2]; positivity
      nlinarith only [this, hT_O_nn]
    have hO3 : C_O * E_base * F_ϑ * Norm2 * (L : ℝ) * T_O ≤
        C_O * E_base * F_ϑ * Norm2 * (L : ℝ) * (T_D + T_O) := by
      have : 0 ≤ C_O * E_base * F_ϑ * Norm2 * (L : ℝ) := by dsimp [E_base, F_ϑ, Norm2]; positivity
      nlinarith only [this, hT_D_nn]
    linarith only [htri, hD1, hO2, hD2, hO3]
  have hML_eq : (M / (L : ℝ) ^ 2) * ((L : ℝ) * (T_D + T_O)) =
      A * M * ((b : ℝ) * N) ^ (1 / 2 : ℝ) / (L : ℝ) ^ (1 / 2 : ℝ) +
      A * M ^ 2 / ((b : ℝ) * (L : ℝ) * N) +
      M ^ 2 / (L : ℝ) +
      (b : ℝ) ^ (3 / 4 : ℝ) * A * M ^ (1 / 2 : ℝ) * N ^ (5 / 4 : ℝ) / (L : ℝ) ^ (1 / 2 : ℝ) +
      (b : ℝ) ^ (1 / 2 : ℝ) * A * (L : ℝ) ^ (3 / 2 : ℝ) * N ^ (7 / 4 : ℝ) +
      (b : ℝ) ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) * M * N / (L : ℝ) := by
    have hL12_ne : ((L : ℝ) ^ (1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hL_R_pos _).ne'
    have hM12_ne : (M ^ (1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hM_pos _).ne'
    have hL1 : (L : ℝ) ^ (1 / 2 : ℝ) * (L : ℝ) ^ (1 / 2 : ℝ) = (L : ℝ) := by
      rw [← Real.rpow_add hL_R_pos]; norm_num
    have hM1 : M ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) = M := by
      rw [← Real.rpow_add hM_pos]; norm_num
    have hL52 : (L : ℝ) * (L : ℝ) ^ (3 / 2 : ℝ) = (L : ℝ) ^ (5 / 2 : ℝ) := by
      rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add hL_R_pos, Real.rpow_one]
    have hsqrt_bLN : Real.sqrt ((b : ℝ) * (L : ℝ) * N) = ((b : ℝ) * N) ^ (1 / 2 : ℝ) * (L : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (b : ℝ) * (L : ℝ) * N = ((b : ℝ) * N) * (L : ℝ) by ring, Real.sqrt_eq_rpow,
        Real.mul_rpow (by positivity) hL_R_pos.le]
    have hfac : (M / (L : ℝ) ^ 2) * ((L : ℝ) * (T_D + T_O)) = (M / (L : ℝ)) * (T_D + T_O) := by
      field_simp [hL_R_pos.ne']
    have he1 : (M / (L : ℝ)) * (A * Real.sqrt ((b : ℝ) * (L : ℝ) * N)) =
        A * M * ((b : ℝ) * N) ^ (1 / 2 : ℝ) / (L : ℝ) ^ (1 / 2 : ℝ) := by
      rw [hsqrt_bLN]
      field_simp [hL_R_pos.ne', hL12_ne]
      rw [sq, hL1]
    have he2 : (M / (L : ℝ)) * (A * M / ((b : ℝ) * N)) = A * M ^ 2 / ((b : ℝ) * (L : ℝ) * N) := by
      field_simp [hL_R_pos.ne', hb_pos.ne', hN_pos.ne']
    have he3 : (M / (L : ℝ)) * M = M ^ 2 / (L : ℝ) := by field_simp [hL_R_pos.ne']
    have he4 : (M / (L : ℝ)) * (((b : ℝ) ^ (3 / 4 : ℝ) * A * N ^ (5 / 4 : ℝ) * (L : ℝ) ^ (1 / 2 : ℝ)) / M ^ (1 / 2 : ℝ)) =
        (b : ℝ) ^ (3 / 4 : ℝ) * A * M ^ (1 / 2 : ℝ) * N ^ (5 / 4 : ℝ) / (L : ℝ) ^ (1 / 2 : ℝ) := by
      field_simp [hL_R_pos.ne', hM12_ne, hL12_ne]
      rw [sq, sq, hL1, hM1]; ring
    have he5 : (M / (L : ℝ)) * (((b : ℝ) ^ (1 / 2 : ℝ) * A * (L : ℝ) ^ (5 / 2 : ℝ) * N ^ (7 / 4 : ℝ)) / M) =
        (b : ℝ) ^ (1 / 2 : ℝ) * A * (L : ℝ) ^ (3 / 2 : ℝ) * N ^ (7 / 4 : ℝ) := by
      rw [← hL52]
      field_simp [hL_R_pos.ne', hM_pos.ne']
    have he6 : (M / (L : ℝ)) * ((b : ℝ) ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) * N) =
        (b : ℝ) ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) * M * N / (L : ℝ) := by
      field_simp [hL_R_pos.ne']
    rw [hfac]
    dsimp [T_D, T_O]
    have hdist : (M / (L : ℝ)) *
        ((A * Real.sqrt ((b : ℝ) * (L : ℝ) * N) + A * M / ((b : ℝ) * N) + M) +
         (((b : ℝ) ^ (3 / 4 : ℝ) * A * N ^ (5 / 4 : ℝ) * (L : ℝ) ^ (1 / 2 : ℝ)) / M ^ (1 / 2 : ℝ) +
          ((b : ℝ) ^ (1 / 2 : ℝ) * A * (L : ℝ) ^ (5 / 2 : ℝ) * N ^ (7 / 4 : ℝ)) / M +
          (b : ℝ) ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) * N)) =
        (M / (L : ℝ)) * (A * Real.sqrt ((b : ℝ) * (L : ℝ) * N)) +
        (M / (L : ℝ)) * (A * M / ((b : ℝ) * N)) +
        (M / (L : ℝ)) * M +
        (M / (L : ℝ)) * (((b : ℝ) ^ (3 / 4 : ℝ) * A * N ^ (5 / 4 : ℝ) * (L : ℝ) ^ (1 / 2 : ℝ)) / M ^ (1 / 2 : ℝ)) +
        (M / (L : ℝ)) * (((b : ℝ) ^ (1 / 2 : ℝ) * A * (L : ℝ) ^ (5 / 2 : ℝ) * N ^ (7 / 4 : ℝ)) / M) +
        (M / (L : ℝ)) * ((b : ℝ) ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) * N) := by ring
    rw [hdist, he1, he2, he3, he4, he5, he6]
  have hopt := opt_terms_bound hb_R hM hN hA (by linarith only [hX_ge10]) rfl hL_lo hL_hi
  have hX32_eq : X_min ^ (3 / 2 : ℝ) = K_min ^ (3 / 2 : ℝ) * Z ^ (3 * δ / 2) := by
    dsimp [X_min]
    rw [Real.mul_rpow hKmin_pos.le (by positivity), ← Real.rpow_mul hZ_pos.le]
    congr 1; ring
  have hZpow_tot : Z ^ δ * Z ^ (2 * δ) * Z ^ (3 * δ / 2) ≤ Z ^ ε := by
    rw [← Real.rpow_add hZ_pos, ← Real.rpow_add hZ_pos]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hZ_ge2]) (by linarith only [hδ_le_eps, hδ_pos])
  set S_rhs : ℝ := A * M * ((b : ℝ) * N) ^ (1 / 2 : ℝ) +
    (b : ℝ) ^ (3 / 4 : ℝ) * A * M ^ (1 / 2 : ℝ) * N ^ (5 / 4 : ℝ) +
    A * M ^ (6 / 5 : ℝ) * N ^ (1 / 10 : ℝ) / (b : ℝ) ^ (2 / 5 : ℝ) +
    (b : ℝ) ^ (1 / 5 : ℝ) * A ^ (2 / 5 : ℝ) * M ^ (6 / 5 : ℝ) * N ^ (7 / 10 : ℝ) +
    A ^ (7 / 10 : ℝ) * (b : ℝ) ^ (1 / 2 : ℝ) * M ^ (3 / 5 : ℝ) * N ^ (13 / 10 : ℝ) +
    (b : ℝ) ^ (1 / 2 : ℝ) * A * N ^ (7 / 4 : ℝ)
  calc
    sumCb b M N A ϑ lam β ν
      ≤ (144 * (Real.log (2 * (L : ℝ))) ^ 2 * M / (L : ℝ) ^ 2) *
          ‖sumAmpD b M N A (primeDyadic L) ϑ lam β ν‖ := hCb_amp
    _ ≤ (144 * (Real.log (2 * (L : ℝ))) ^ 2 * M / (L : ℝ) ^ 2) *
          ((C_D + C_O) * E_base * F_ϑ * Norm2 * (L : ℝ) * (T_D + T_O)) :=
        mul_le_mul_of_nonneg_left hamp_bound (by positivity)
    _ = 144 * (Real.log (2 * (L : ℝ))) ^ 2 * (C_D + C_O) * E_base * F_ϑ * Norm2 *
          ((M / (L : ℝ) ^ 2) * ((L : ℝ) * (T_D + T_O))) := by ring
    _ ≤ 144 * (C_log * Z ^ δ) * (C_D + C_O) * ((3 + 2 * K_min) * Z ^ (2 * δ)) * F_ϑ * Norm2 *
          (81 * (K_min ^ (3 / 2 : ℝ) * Z ^ (3 * δ / 2)) * S_rhs) := by
        rw [hML_eq, ← hX32_eq]
        have hF_nn : 0 ≤ F_ϑ := by linarith only [hF_ge1]
        have hN2_nn : 0 ≤ Norm2 := by dsimp [Norm2]; positivity
        have hpart1 : 144 * (Real.log (2 * (L : ℝ))) ^ 2 * (C_D + C_O) * E_base ≤
            144 * (C_log * Z ^ δ) * (C_D + C_O) * ((3 + 2 * K_min) * Z ^ (2 * δ)) := by
          have ha := mul_le_mul hlog2L_sq hbase_rpow (by dsimp [E_base]; positivity) (by positivity)
          have hb1 : 0 ≤ 144 * (C_D + C_O) := by positivity
          nlinarith only [ha, hb1]
        have hpart2 : 144 * (Real.log (2 * (L : ℝ))) ^ 2 * (C_D + C_O) * E_base * F_ϑ * Norm2 ≤
            144 * (C_log * Z ^ δ) * (C_D + C_O) * ((3 + 2 * K_min) * Z ^ (2 * δ)) * F_ϑ * Norm2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpart1 hF_nn) hN2_nn
        exact mul_le_mul hpart2 hopt (by positivity) (by positivity)
    _ = C_all * (Z ^ δ * Z ^ (2 * δ) * Z ^ (3 * δ / 2)) * F_ϑ * Norm2 * S_rhs := by
        dsimp [C_all]; ring
    _ ≤ C_all * Z ^ ε * F_ϑ * Norm2 * S_rhs := by
        have h1 : 0 ≤ C_all := by dsimp [C_all]; positivity
        have h2 : 0 ≤ F_ϑ * Norm2 * S_rhs := by dsimp [F_ϑ, Norm2, S_rhs]; positivity
        have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZpow_tot h1) h2
        linarith only [h3]
    _ = C_all * Z ^ ε * F_ϑ * (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 * S_rhs := by
        dsimp [Norm2]; ring

end BettinChandee
