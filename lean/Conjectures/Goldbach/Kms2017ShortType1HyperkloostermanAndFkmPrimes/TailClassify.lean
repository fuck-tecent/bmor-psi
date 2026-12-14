import Conjectures.Goldbach.Kms2017ShortType1HyperkloostermanAndFkmPrimes.TailBoxI
import Conjectures.Goldbach.Kms2017ShortType1HyperkloostermanAndFkmPrimes.TailBoxII

-- Adapted from Fkm2014KloostermanSumOverPrimesCancellation.lean at 20cc8a5a in goldbach-proofs.
-- Apache License 2.0, see LICENSE at repository root.
-- Separate the three cases with explicit scales beyond the modulus.

namespace KmsFkm.Medium
open Fkm2014Kl Finset KcSqrtLogInterval KcSqrtLogCutoff

lemma long_side {p X m : ℕ} [Fact p.Prime] {s : ℝ}
    (hX : (X : ℝ) ≤ (p : ℝ) ^ (17 / 16 : ℝ))
    (hm : (p : ℝ) ^ s = (m : ℝ)) (hs : (1 / 12 : ℝ) ≤ s) : X < p * m := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h := hX.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hp (show (17 / 16 : ℝ) < 1 + s by linarith))
  rw [Real.rpow_add (by linarith), Real.rpow_one, hm] at h
  exact_mod_cast h

lemma long_step_II
    {p : ℕ} [Fact (Nat.Prime p)] {c : ZMod p} (hc : c ≠ 0)
    {j : ℕ} (hj3 : j ≤ 3) (r : Fin j) (eu ev : Fin j → ℕ)
    (Z X' : ℕ) (hZX' : Z ≤ X') (hXhi : (X' : ℝ) ≤ (p : ℝ) ^ (17 / 16 : ℝ))
    (ε C_d Φ T_tgt : ℝ) (hε : 0 < ε) (hCd1 : 1 ≤ C_d)
    (hDiv : ∀ m : ℕ, 0 < m → (m.divisors.card : ℝ) ≤ C_d * (m : ℝ) ^ ε)
    (Su Sv : Finset (Fin j))
    (hΔ : Φ - T_tgt ≥ 0)
    (hMlo : (1 / 12 : ℝ) ≤
      (∑ i ∈ Su, Real.log ((2 ^ (eu i) : ℕ) : ℝ) / Real.log (p : ℝ)) +
      (∑ i ∈ Sv, Real.log ((2 ^ (ev i) : ℕ) : ℝ) / Real.log (p : ℝ)))
    (hpΦ : (p : ℝ) ^ Φ = (((∏ i : Fin j, 2 ^ (eu i)) * (∏ i : Fin j, 2 ^ (ev i)) : ℕ) : ℝ))
    (hII_lo : 2 * (Φ - T_tgt) ≤
      (∑ i ∈ Su, Real.log ((2 ^ (eu i) : ℕ) : ℝ) / Real.log (p : ℝ)) +
      (∑ i ∈ Sv, Real.log ((2 ^ (ev i) : ℕ) : ℝ) / Real.log (p : ℝ)))
    (hII_hi :
      (∑ i ∈ Su, Real.log ((2 ^ (eu i) : ℕ) : ℝ) / Real.log (p : ℝ)) +
      (∑ i ∈ Sv, Real.log ((2 ^ (ev i) : ℕ) : ℝ) / Real.log (p : ℝ)) ≤
      Φ - 2 * (Φ - T_tgt) - (1 : ℝ) / 2) :
    ‖∑ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
      ∑ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
        if (∏ i, u i) * (∏ i, v i) ≤ X' then
          (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
            normKl p (c * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
        else 0‖ ≤
      8192 * C_d ^ 12 * (3 + 2 * Real.log (p : ℝ)) ^ 4 * (p : ℝ) ^ (12 * ε) * (p : ℝ) ^ T_tgt := by
  have hp : Nat.Prime p := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := hlogp_pos.le
  let P : ℕ := (∏ i : Fin j, 2 ^ (eu i)) * (∏ i : Fin j, 2 ^ (ev i))
  let M : ℕ := (∏ i ∈ Su, 2 ^ (eu i)) * (∏ i ∈ Sv, 2 ^ (ev i))
  let N : ℕ := (∏ i ∈ Suᶜ, 2 ^ (eu i)) * (∏ i ∈ Svᶜ, 2 ^ (ev i))
  have hMN : M * N = P := by
    dsimp only [M, N, P]
    have h1 := Finset.prod_mul_prod_compl Su (fun i => 2 ^ (eu i))
    have h2 := Finset.prod_mul_prod_compl Sv (fun i => 2 ^ (ev i))
    calc ((∏ i ∈ Su, 2 ^ eu i) * (∏ i ∈ Sv, 2 ^ ev i)) *
          ((∏ i ∈ Suᶜ, 2 ^ eu i) * (∏ i ∈ Svᶜ, 2 ^ ev i))
        = ((∏ i ∈ Su, 2 ^ eu i) * (∏ i ∈ Suᶜ, 2 ^ eu i)) *
          ((∏ i ∈ Sv, 2 ^ ev i) * (∏ i ∈ Svᶜ, 2 ^ ev i)) := by ring
      _ = (∏ i, 2 ^ eu i) * (∏ i, 2 ^ ev i) := by rw [h1, h2]
  have hM_pos : 1 ≤ M := Nat.mul_pos
    (Finset.one_le_prod (fun i _ => Nat.one_le_pow _ 2 (by norm_num)))
    (Finset.one_le_prod (fun i _ => Nat.one_le_pow _ 2 (by norm_num)))
  set s : ℝ := (∑ i ∈ Su, Real.log ((2 ^ (eu i) : ℕ) : ℝ) / Real.log (p : ℝ)) +
    (∑ i ∈ Sv, Real.log ((2 ^ (ev i) : ℕ) : ℝ) / Real.log (p : ℝ))
  have hpM : (p : ℝ) ^ s = (M : ℝ) := by
    have hs_eq : s = Real.log (M : ℝ) / Real.log (p : ℝ) := by
      show (∑ i ∈ Su, Real.log ((2 ^ (eu i) : ℕ) : ℝ) / Real.log (p : ℝ)) +
        (∑ i ∈ Sv, Real.log ((2 ^ (ev i) : ℕ) : ℝ) / Real.log (p : ℝ)) = Real.log (M : ℝ) / Real.log (p : ℝ)
      rw [← Finset.sum_div, ← Finset.sum_div, ← add_div]
      congr 1
      dsimp only [M]
      rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (Finset.prod_pos (fun i _ => Nat.two_pow_pos (eu i))).ne')
            (by exact_mod_cast (Finset.prod_pos (fun i _ => Nat.two_pow_pos (ev i))).ne')]
      congr 1
      · rw [Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (Nat.two_pow_pos (eu i)).ne')]
      · rw [Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (Nat.two_pow_pos (ev i)).ne')]
    rw [Real.rpow_def_of_pos hp_pos, hs_eq]
    have h1 : Real.log (p : ℝ) * (Real.log (M : ℝ) / Real.log (p : ℝ)) = Real.log (M : ℝ) := by
      field_simp [hlogp_pos.ne']
    rw [h1, Real.exp_log (by exact_mod_cast hM_pos)]
  have hpN : (p : ℝ) ^ (Φ - s) = (N : ℝ) := by
    rw [Real.rpow_sub hp_pos, hpΦ, hpM]
    have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    have hMN_R : (M : ℝ) * (N : ℝ) = (P : ℝ) := by exact_mod_cast hMN
    field_simp [hMR]; linarith
  have hterm1 : Real.sqrt (M : ℝ) * (N : ℝ) ≤ (p : ℝ) ^ T_tgt := by
    rw [Real.sqrt_eq_rpow, ← hpM, ← hpN, ← Real.rpow_mul hp_pos.le, ← Real.rpow_add hp_pos]
    exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
  have hterm2 : (M : ℝ) * Real.sqrt (N : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 4) ≤ (p : ℝ) ^ T_tgt := by
    rw [Real.sqrt_eq_rpow, ← hpM, ← hpN, ← Real.rpow_mul hp_pos.le,
        ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
    exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
  have hMlarge := long_side hXhi hpM hMlo
  have hNlarge := long_side hXhi hpN (by linarith)
  have hII := long_box_II hc hj3 Z X' hZX' eu ev r Su Sv hMlarge hNlarge hCd1 hε hDiv
  refine le_trans hII ?_
  have hsqL : Real.sqrt (3 + 2 * Real.log (p : ℝ)) ≤ 3 + 2 * Real.log (p : ℝ) := by
    have hge1 : 1 ≤ 3 + 2 * Real.log (p : ℝ) := by linarith
    calc Real.sqrt (3 + 2 * Real.log (p : ℝ)) ≤ Real.sqrt ((3 + 2 * Real.log (p : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = 3 + 2 * Real.log (p : ℝ) := Real.sqrt_sq (by linarith)
  have h1L : (1 + Real.log (p : ℝ)) ^ 2 ≤ (3 + 2 * Real.log (p : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hinner : 4096 * Real.sqrt (M : ℝ) * (N : ℝ) +
        4096 * (M : ℝ) * Real.sqrt (N : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 4) *
          Real.sqrt (3 + 2 * Real.log (p : ℝ)) ≤
      8192 * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := by
    have ha1 : 4096 * Real.sqrt (M : ℝ) * (N : ℝ) ≤ 4096 * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := by
      have h1 := mul_le_mul_of_nonneg_left hterm1 (by norm_num : (0 : ℝ) ≤ 4096)
      have h2 : (1 : ℝ) ≤ 3 + 2 * Real.log (p : ℝ) := by linarith
      calc 4096 * Real.sqrt (M : ℝ) * (N : ℝ) = 4096 * (Real.sqrt (M : ℝ) * (N : ℝ)) := by ring
        _ ≤ 4096 * (p : ℝ) ^ T_tgt := h1
        _ = 4096 * 1 * (p : ℝ) ^ T_tgt := by ring
        _ ≤ 4096 * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) (by positivity)
    have ha2 : 4096 * (M : ℝ) * Real.sqrt (N : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 4) *
          Real.sqrt (3 + 2 * Real.log (p : ℝ)) ≤
        4096 * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := by
      calc 4096 * (M : ℝ) * Real.sqrt (N : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 4) *
            Real.sqrt (3 + 2 * Real.log (p : ℝ))
          = 4096 * (((M : ℝ) * Real.sqrt (N : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 4)) *
            Real.sqrt (3 + 2 * Real.log (p : ℝ))) := by ring
        _ ≤ 4096 * ((p : ℝ) ^ T_tgt * (3 + 2 * Real.log (p : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hterm2 hsqL (by positivity) (by positivity)) (by norm_num)
        _ = 4096 * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := by ring
    calc _ ≤ 4096 * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt +
          4096 * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := add_le_add ha1 ha2
      _ = 8192 * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := by ring
  have hmul_a := mul_le_mul_of_nonneg_left h1L (show 0 ≤ (3 + 2 * Real.log (p : ℝ)) * C_d ^ 12 * (p : ℝ) ^ (12 * ε) by positivity)
  have hmul_b := mul_le_mul hmul_a hinner (by positivity) (by positivity)
  calc (3 + 2 * Real.log (p : ℝ)) * C_d ^ 12 * (p : ℝ) ^ (12 * ε) * (1 + Real.log (p : ℝ)) ^ 2 *
        (4096 * Real.sqrt (M : ℝ) * (N : ℝ) +
          4096 * (M : ℝ) * Real.sqrt (N : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 4) *
            Real.sqrt (3 + 2 * Real.log (p : ℝ)))
      ≤ (3 + 2 * Real.log (p : ℝ)) * C_d ^ 12 * (p : ℝ) ^ (12 * ε) * (3 + 2 * Real.log (p : ℝ)) ^ 2 *
        (8192 * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt) := hmul_b
    _ = 8192 * C_d ^ 12 * (3 + 2 * Real.log (p : ℝ)) ^ 4 * (p : ℝ) ^ (12 * ε) * (p : ℝ) ^ T_tgt := by ring

lemma long_step_I
    {p : ℕ} [Fact (Nat.Prime p)] {c : ZMod p} (hc : c ≠ 0)
    {j : ℕ} (r r₀ : Fin j) (eu ev : Fin j → ℕ)
    (Z X' : ℕ) (hZX' : Z ≤ X') (hX2 : X' ≤ p ^ 2)
    (hlog : 1 ≤ Real.log (p : ℝ)) (hLong : X' < p * 2 ^ (ev r₀))
    (ε C_d Φ T_tgt : ℝ) (hε : 0 < ε) (hCd1 : 1 ≤ C_d)
    (hpΦ : (p : ℝ) ^ Φ = (((∏ i : Fin j, 2 ^ (eu i)) * (∏ i : Fin j, 2 ^ (ev i)) : ℕ) : ℝ))
    (hI_exp : Φ - Real.log ((2 ^ (ev r₀) : ℕ) : ℝ) / Real.log (p : ℝ) + (1 : ℝ) / 2 ≤ T_tgt) :
    ‖∑ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
      ∑ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
        if (∏ i, u i) * (∏ i, v i) ≤ X' then
          (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
            normKl p (c * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
        else 0‖ ≤
      8192 * C_d ^ 12 * (3 + 2 * Real.log (p : ℝ)) ^ 4 * (p : ℝ) ^ (12 * ε) * (p : ℝ) ^ T_tgt := by
  have hp : Nat.Prime p := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := hlogp_pos.le
  have hI := long_box_I hc Z X' hZX' hX2 hlog eu ev r r₀ hLong
  refine le_trans hI ?_
  let P : ℕ := (∏ i : Fin j, 2 ^ (eu i)) * (∏ i : Fin j, 2 ^ (ev i))
  let D : ℕ := (∏ i : Fin j, 2 ^ (eu i)) *
    (∏ i ∈ (Finset.univ : Finset (Fin j)).erase r₀, 2 ^ (ev i))
  have hDP : D * 2 ^ (ev r₀) = P := by
    dsimp only [D, P]
    rw [mul_assoc, mul_comm _ (2 ^ (ev r₀)), Finset.mul_prod_erase Finset.univ (fun i => 2 ^ (ev i)) (Finset.mem_univ r₀)]
  have hD_le : (D : ℝ) * Real.sqrt (p : ℝ) ≤ (p : ℝ) ^ T_tgt := by
    have hpv : (p : ℝ) ^ (Real.log ((2 ^ (ev r₀) : ℕ) : ℝ) / Real.log (p : ℝ)) = ((2 ^ (ev r₀) : ℕ) : ℝ) := by
      rw [Real.rpow_def_of_pos hp_pos]
      have h1 : Real.log (p : ℝ) * (Real.log ((2 ^ (ev r₀) : ℕ) : ℝ) / Real.log (p : ℝ)) = Real.log ((2 ^ (ev r₀) : ℕ) : ℝ) := by
        field_simp [hlogp_pos.ne']
      rw [h1, Real.exp_log (by exact_mod_cast Nat.one_le_pow (ev r₀) 2 (by norm_num))]
    have hpD : (D : ℝ) = (p : ℝ) ^ (Φ - Real.log ((2 ^ (ev r₀) : ℕ) : ℝ) / Real.log (p : ℝ)) := by
      rw [Real.rpow_sub hp_pos, hpΦ, hpv]
      have hne : ((2 ^ (ev r₀) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.two_pow_pos (ev r₀)).ne'
      have hDP_R : (D : ℝ) * ((2 ^ (ev r₀) : ℕ) : ℝ) = (P : ℝ) := by exact_mod_cast hDP
      field_simp [hne]; linarith
    rw [hpD, Real.sqrt_eq_rpow, ← Real.rpow_add hp_pos]
    exact Real.rpow_le_rpow_of_exponent_le hp_ge1 hI_exp
  have hCd12 : 1 ≤ C_d ^ 12 := one_le_pow₀ hCd1
  have hp12 : 1 ≤ (p : ℝ) ^ (12 * ε) := Real.one_le_rpow hp_ge1 (by positivity)
  have h12 : (1 + 2 * Real.log (p : ℝ)) ^ 2 ≤ (3 + 2 * Real.log (p : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h34 : (3 + 2 * Real.log (p : ℝ)) ^ 3 ≤ (3 + 2 * Real.log (p : ℝ)) ^ 4 := by
    have hge1 : 1 ≤ 3 + 2 * Real.log (p : ℝ) := by linarith
    calc (3 + 2 * Real.log (p : ℝ)) ^ 3 = (3 + 2 * Real.log (p : ℝ)) ^ 3 * 1 := (mul_one _).symm
      _ ≤ (3 + 2 * Real.log (p : ℝ)) ^ 3 * (3 + 2 * Real.log (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hge1 (by positivity)
      _ = (3 + 2 * Real.log (p : ℝ)) ^ 4 := by ring
  have hstep1 : (1 + 2 * Real.log (p : ℝ)) ^ 2 * (3 + 2 * Real.log (p : ℝ)) * ((D : ℝ) * Real.sqrt (p : ℝ)) ≤
      (3 + 2 * Real.log (p : ℝ)) ^ 3 * (p : ℝ) ^ T_tgt := by
    have h1 := mul_le_mul_of_nonneg_right h12 (by positivity : 0 ≤ 3 + 2 * Real.log (p : ℝ))
    have h2 := mul_le_mul h1 hD_le (by positivity) (by positivity)
    calc _ ≤ (3 + 2 * Real.log (p : ℝ)) ^ 2 * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := h2
      _ = (3 + 2 * Real.log (p : ℝ)) ^ 3 * (p : ℝ) ^ T_tgt := by ring
  have hstep2 : (3 + 2 * Real.log (p : ℝ)) ^ 3 * (p : ℝ) ^ T_tgt ≤
      8192 * C_d ^ 12 * (3 + 2 * Real.log (p : ℝ)) ^ 4 * (p : ℝ) ^ (12 * ε) * (p : ℝ) ^ T_tgt := by
    have ha : (1 : ℝ) ≤ 8192 * C_d ^ 12 := by linarith
    have hb := mul_le_mul ha h34 (by positivity) (by positivity)
    have hc := mul_le_mul hb hp12 zero_le_one (by positivity)
    have hd := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (p : ℝ) ^ T_tgt)
    linarith
  calc (D : ℝ) * (1 + 2 * Real.log (p : ℝ)) ^ 2 * Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ))
      = (1 + 2 * Real.log (p : ℝ)) ^ 2 * (3 + 2 * Real.log (p : ℝ)) * ((D : ℝ) * Real.sqrt (p : ℝ)) := by ring
    _ ≤ (3 + 2 * Real.log (p : ℝ)) ^ 3 * (p : ℝ) ^ T_tgt := hstep1
    _ ≤ 8192 * C_d ^ 12 * (3 + 2 * Real.log (p : ℝ)) ^ 4 * (p : ℝ) ^ (12 * ε) * (p : ℝ) ^ T_tgt := hstep2

lemma long_step_I2
    {p : ℕ} [Fact (Nat.Prime p)] {c : ZMod p} (hc : c ≠ 0)
    {j : ℕ} (r s₁ s₂ : Fin j) (hs12 : s₁ ≠ s₂) (hsr2 : r ≠ s₂) (eu ev : Fin j → ℕ)
    (Z X' Tsub : ℕ) (hZX' : Z ≤ X') (hX2 : X' ≤ p ^ 2)
    (hLong : X' < p * 2 ^ (ev s₁)) (hb₁ : 2 ^ (ev s₁ + 1) ≤ p) (hb₂ : 2 ^ (ev s₂ + 1) ≤ p)
    (hTsub_pos : 1 ≤ Tsub)
    (hTsub_le : (Tsub : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 10))
    (hTsub_ge : (p : ℝ) ^ ((1 : ℝ) / 10) / 2 ≤ (Tsub : ℝ))
    (ε C_d θ Φ T_tgt : ℝ) (hε : 0 < ε) (hCd1 : 1 ≤ C_d)
    (hDiv : ∀ m : ℕ, 0 < m → (m.divisors.card : ℝ) ≤ C_d * (m : ℝ) ^ ε)
    (hpθ : (p : ℝ) ^ θ = (X' : ℝ))
    (hpΦ : (p : ℝ) ^ Φ = (((∏ i : Fin j, 2 ^ (eu i)) * (∏ i : Fin j, 2 ^ (ev i)) : ℕ) : ℝ))
    (he1 : Φ - (1 : ℝ) / 2 ≤ T_tgt)
    (he2 : Φ - Real.log ((2 ^ (ev s₁) : ℕ) : ℝ) / Real.log (p : ℝ) -
      Real.log ((2 ^ (ev s₂) : ℕ) : ℝ) / Real.log (p : ℝ) + (1 : ℝ) / 10 + (1 : ℝ) / 2 ≤ T_tgt)
    (he3 : θ - (1 : ℝ) / 10 ≤ T_tgt)
    (he4 : θ - Real.log ((2 ^ (ev s₁) : ℕ) : ℝ) / Real.log (p : ℝ) ≤ T_tgt)
    (he5 : Φ - Real.log ((2 ^ (ev s₂) : ℕ) : ℝ) / Real.log (p : ℝ) ≤ T_tgt) :
    ‖∑ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
      ∑ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
        if (∏ i, u i) * (∏ i, v i) ≤ X' then
          (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
            normKl p (c * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
        else 0‖ ≤
      8192 * C_d ^ 12 * (3 + 2 * Real.log (p : ℝ)) ^ 4 * (p : ℝ) ^ (12 * ε) * (p : ℝ) ^ T_tgt := by
  have hp : Nat.Prime p := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := hlogp_pos.le
  have hCd_pos : 0 < C_d := by linarith
  have hI2 := long_box_I2 hc Z X' Tsub hZX' hX2 hTsub_pos eu ev r s₁ s₂ hs12 hsr2
    hLong hb₁ hb₂ hCd_pos hε hDiv
  refine le_trans hI2 ?_
  let P : ℕ := (∏ i : Fin j, 2 ^ (eu i)) * (∏ i : Fin j, 2 ^ (ev i))
  let D : ℕ := (∏ i : Fin j, 2 ^ (eu i)) *
    (∏ i ∈ ((Finset.univ : Finset (Fin j)).erase s₁).erase s₂, 2 ^ (ev i))
  let N₁ : ℕ := 2 ^ (ev s₁)
  let N₂ : ℕ := 2 ^ (ev s₂)
  have hDN12 : D * N₁ * N₂ = P := by
    dsimp only [D, N₁, N₂, P]
    have hmem2 : s₂ ∈ (Finset.univ : Finset (Fin j)).erase s₁ :=
      Finset.mem_erase.mpr ⟨hs12.symm, Finset.mem_univ _⟩
    have h1 : ∏ i : Fin j, 2 ^ (ev i) =
        2 ^ (ev s₁) * (2 ^ (ev s₂) * ∏ i ∈ ((Finset.univ : Finset (Fin j)).erase s₁).erase s₂, 2 ^ (ev i)) := by
      rw [Finset.mul_prod_erase ((Finset.univ : Finset (Fin j)).erase s₁) (fun i => 2 ^ (ev i)) hmem2,
          Finset.mul_prod_erase Finset.univ (fun i => 2 ^ (ev i)) (Finset.mem_univ s₁)]
    rw [h1]; ring
  set v1 : ℝ := Real.log ((2 ^ (ev s₁) : ℕ) : ℝ) / Real.log (p : ℝ)
  set v2 : ℝ := Real.log ((2 ^ (ev s₂) : ℕ) : ℝ) / Real.log (p : ℝ)
  have hpN1 : (p : ℝ) ^ v1 = (N₁ : ℝ) := by
    rw [Real.rpow_def_of_pos hp_pos]
    have h1 : Real.log (p : ℝ) * v1 = Real.log (N₁ : ℝ) := by
      show Real.log (p : ℝ) * (Real.log ((2 ^ (ev s₁) : ℕ) : ℝ) / Real.log (p : ℝ)) = Real.log (N₁ : ℝ)
      dsimp only [N₁]; field_simp [hlogp_pos.ne']
    rw [h1, Real.exp_log (by exact_mod_cast Nat.one_le_pow (ev s₁) 2 (by norm_num))]
  have hpN2 : (p : ℝ) ^ v2 = (N₂ : ℝ) := by
    rw [Real.rpow_def_of_pos hp_pos]
    have h1 : Real.log (p : ℝ) * v2 = Real.log (N₂ : ℝ) := by
      show Real.log (p : ℝ) * (Real.log ((2 ^ (ev s₂) : ℕ) : ℝ) / Real.log (p : ℝ)) = Real.log (N₂ : ℝ)
      dsimp only [N₂]; field_simp [hlogp_pos.ne']
    rw [h1, Real.exp_log (by exact_mod_cast Nat.one_le_pow (ev s₂) 2 (by norm_num))]
  have hpD : (D : ℝ) = (p : ℝ) ^ (Φ - v1 - v2) := by
    rw [Real.rpow_sub hp_pos, Real.rpow_sub hp_pos, hpΦ, hpN1, hpN2]
    have hN1_ne : (N₁ : ℝ) ≠ 0 := by exact_mod_cast (Nat.two_pow_pos (ev s₁)).ne'
    have hN2_ne : (N₂ : ℝ) ≠ 0 := by exact_mod_cast (Nat.two_pow_pos (ev s₂)).ne'
    have hDN_R : (D : ℝ) * (N₁ : ℝ) * (N₂ : ℝ) = (P : ℝ) := by exact_mod_cast hDN12
    field_simp [hN1_ne, hN2_ne]; linarith
  have hb1 : ((D * N₁ * N₂ : ℕ) : ℝ) / Real.sqrt (p : ℝ) ≤ (p : ℝ) ^ T_tgt := by
    rw [hDN12, ← hpΦ, Real.sqrt_eq_rpow, ← Real.rpow_sub hp_pos]
    exact Real.rpow_le_rpow_of_exponent_le hp_ge1 he1
  have hb2 : (D : ℝ) * (Tsub : ℝ) * Real.sqrt (p : ℝ) ≤ (p : ℝ) ^ T_tgt := by
    have h1 : (D : ℝ) * (Tsub : ℝ) * Real.sqrt (p : ℝ) ≤
        (p : ℝ) ^ (Φ - v1 - v2) * (p : ℝ) ^ ((1 : ℝ) / 10) * (p : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [hpD, Real.sqrt_eq_rpow]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hTsub_le (by positivity)) (by positivity)
    refine le_trans h1 ?_
    rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
    exact Real.rpow_le_rpow_of_exponent_le hp_ge1 he2
  have hb3 : (X' : ℝ) / (Tsub : ℝ) ≤ 2 * (p : ℝ) ^ T_tgt := by
    have h1 : (X' : ℝ) / (Tsub : ℝ) ≤ (p : ℝ) ^ θ / ((p : ℝ) ^ ((1 : ℝ) / 10) / 2) := by
      rw [hpθ]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hTsub_ge
    refine le_trans h1 ?_
    rw [div_div_eq_mul_div, mul_comm, mul_div_assoc, ← Real.rpow_sub hp_pos]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hp_ge1 he3) (by norm_num)
  have hb4 : (X' : ℝ) / (N₁ : ℝ) ≤ (p : ℝ) ^ T_tgt := by
    rw [← hpθ, ← hpN1, ← Real.rpow_sub hp_pos]
    exact Real.rpow_le_rpow_of_exponent_le hp_ge1 he4
  have hb5 : (D : ℝ) * (N₁ : ℝ) ≤ (p : ℝ) ^ T_tgt := by
    rw [hpD, ← hpN1, ← Real.rpow_add hp_pos]
    exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
  have hL_ge1 : 1 ≤ 3 + 2 * Real.log (p : ℝ) := by linarith
  have h1L : 1 + Real.log (p : ℝ) ≤ 3 + 2 * Real.log (p : ℝ) := by linarith
  have h12L : (1 + 2 * Real.log (p : ℝ)) ^ 2 ≤ (3 + 2 * Real.log (p : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hCd_le : C_d ≤ C_d ^ 12 := le_self_pow₀ hCd1 (by norm_num)
  have hp_le : (p : ℝ) ^ (2 * ε) ≤ (p : ℝ) ^ (12 * ε) :=
    Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
  have hCd12 : 1 ≤ C_d ^ 12 := one_le_pow₀ hCd1
  have hp12 : 1 ≤ (p : ℝ) ^ (12 * ε) := Real.one_le_rpow hp_ge1 (by positivity)
  have hbracket : 4 * C_d * (p : ℝ) ^ (2 * ε) *
        ((((D * N₁ * N₂ : ℕ) : ℝ) / Real.sqrt (p : ℝ)) +
          (D : ℝ) * (Tsub : ℝ) * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) +
      2 * ((X' : ℝ) / (Tsub : ℝ) + (X' : ℝ) / (N₁ : ℝ) + 2 * (D : ℝ) * (N₁ : ℝ)) ≤
      20 * C_d ^ 12 * (p : ℝ) ^ (12 * ε) * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := by
    have hp1 : 4 * C_d * (p : ℝ) ^ (2 * ε) *
          ((((D * N₁ * N₂ : ℕ) : ℝ) / Real.sqrt (p : ℝ)) +
            (D : ℝ) * (Tsub : ℝ) * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) ≤
        8 * C_d ^ 12 * (p : ℝ) ^ (12 * ε) * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := by
      have hsum2 : (((D * N₁ * N₂ : ℕ) : ℝ) / Real.sqrt (p : ℝ)) +
            (D : ℝ) * (Tsub : ℝ) * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) ≤
          2 * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := by
        have ha1 : ((D * N₁ * N₂ : ℕ) : ℝ) / Real.sqrt (p : ℝ) ≤ (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := by
          calc _ ≤ 1 * (p : ℝ) ^ T_tgt := by rw [one_mul]; exact hb1
            _ ≤ (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt :=
                mul_le_mul_of_nonneg_right hL_ge1 (by positivity)
        have ha2 : (D : ℝ) * (Tsub : ℝ) * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) ≤
            (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := by
          calc _ ≤ (p : ℝ) ^ T_tgt * (3 + 2 * Real.log (p : ℝ)) :=
                mul_le_mul hb2 h1L (by positivity) (by positivity)
            _ = (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := by ring
        calc _ ≤ (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt +
              (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := add_le_add ha1 ha2
          _ = 2 * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := by ring
      have hfac : 4 * C_d * (p : ℝ) ^ (2 * ε) ≤ 4 * C_d ^ 12 * (p : ℝ) ^ (12 * ε) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hCd_le (by norm_num)) hp_le (by positivity) (by positivity)
      calc 4 * C_d * (p : ℝ) ^ (2 * ε) * _
          ≤ (4 * C_d ^ 12 * (p : ℝ) ^ (12 * ε)) * (2 * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt) :=
            mul_le_mul hfac hsum2 (by positivity) (by positivity)
        _ = 8 * C_d ^ 12 * (p : ℝ) ^ (12 * ε) * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := by ring
    have hp2 : 2 * ((X' : ℝ) / (Tsub : ℝ) + (X' : ℝ) / (N₁ : ℝ) + 2 * (D : ℝ) * (N₁ : ℝ)) ≤
        10 * C_d ^ 12 * (p : ℝ) ^ (12 * ε) * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := by
      have hsum3 : 2 * ((X' : ℝ) / (Tsub : ℝ) + (X' : ℝ) / (N₁ : ℝ) + 2 * (D : ℝ) * (N₁ : ℝ)) ≤
          10 * (p : ℝ) ^ T_tgt := by linarith [hb3, hb4, hb5]
      have hfac : (1 : ℝ) ≤ C_d ^ 12 * (p : ℝ) ^ (12 * ε) * (3 + 2 * Real.log (p : ℝ)) := by
        have ha := mul_le_mul hCd12 hp12 zero_le_one (by positivity)
        have hb := mul_le_mul ha hL_ge1 zero_le_one (by positivity)
        linarith
      have h1 := mul_le_mul_of_nonneg_left hfac (show 0 ≤ 10 * (p : ℝ) ^ T_tgt by positivity)
      linarith
    calc _ ≤ 8 * C_d ^ 12 * (p : ℝ) ^ (12 * ε) * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt +
          10 * C_d ^ 12 * (p : ℝ) ^ (12 * ε) * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := add_le_add hp1 hp2
      _ ≤ 20 * C_d ^ 12 * (p : ℝ) ^ (12 * ε) * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := by
          have hnn : 0 ≤ C_d ^ 12 * (p : ℝ) ^ (12 * ε) * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt := by positivity
          linarith
  have h34 : (3 + 2 * Real.log (p : ℝ)) ^ 3 ≤ (3 + 2 * Real.log (p : ℝ)) ^ 4 := by
    calc (3 + 2 * Real.log (p : ℝ)) ^ 3 = (3 + 2 * Real.log (p : ℝ)) ^ 3 * 1 := (mul_one _).symm
      _ ≤ (3 + 2 * Real.log (p : ℝ)) ^ 3 * (3 + 2 * Real.log (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hL_ge1 (by positivity)
      _ = (3 + 2 * Real.log (p : ℝ)) ^ 4 := by ring
  have hstep1 := mul_le_mul h12L hbracket (by positivity) (by positivity)
  have hstep2 : 20 * C_d ^ 12 * (3 + 2 * Real.log (p : ℝ)) ^ 3 * (p : ℝ) ^ (12 * ε) * (p : ℝ) ^ T_tgt ≤
      8192 * C_d ^ 12 * (3 + 2 * Real.log (p : ℝ)) ^ 4 * (p : ℝ) ^ (12 * ε) * (p : ℝ) ^ T_tgt := by
    have ha : (20 : ℝ) * C_d ^ 12 ≤ 8192 * C_d ^ 12 := by linarith
    have hb := mul_le_mul ha h34 (by positivity) (by positivity)
    have hc := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (p : ℝ) ^ (12 * ε))
    exact mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (p : ℝ) ^ T_tgt)
  calc (1 + 2 * Real.log (p : ℝ)) ^ 2 * _
      ≤ (3 + 2 * Real.log (p : ℝ)) ^ 2 *
          (20 * C_d ^ 12 * (p : ℝ) ^ (12 * ε) * (3 + 2 * Real.log (p : ℝ)) * (p : ℝ) ^ T_tgt) := hstep1
    _ = 20 * C_d ^ 12 * (3 + 2 * Real.log (p : ℝ)) ^ 3 * (p : ℝ) ^ (12 * ε) * (p : ℝ) ^ T_tgt := by ring
    _ ≤ 8192 * C_d ^ 12 * (3 + 2 * Real.log (p : ℝ)) ^ 4 * (p : ℝ) ^ (12 * ε) * (p : ℝ) ^ T_tgt := hstep2

end KmsFkm.Medium

-- Adapted from Fkm2014KloostermanSumOverPrimesCancellation.lean at 20cc8a5a in goldbach-proofs.
-- Apache License 2.0, see LICENSE at repository root.
-- Use lower scale 1/12, upper scale Φ − 2Δ − 1/2 and target θ − 1/32.

namespace KmsFkm.Medium
open Fkm2014Kl Finset KcSqrtLogInterval KcSqrtLogCutoff

lemma exp_eq {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) :
    (p : ℝ) ^ (Real.log (m : ℝ) / Real.log (p : ℝ)) = (m : ℝ) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlog := Real.log_pos hp1
  rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < p),
    mul_div_cancel₀ _ hlog.ne', Real.exp_log (by exact_mod_cast hm : (0 : ℝ) < m)]

lemma upper_side {p e : ℕ} [Fact p.Prime]
    (h : Real.log ((2 ^ e : ℕ) : ℝ) / Real.log (p : ℝ) + Real.log 2 / Real.log (p : ℝ) ≤ 1) :
    2 ^ (e + 1) ≤ p := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hl := Real.log_pos hp1
  rw [← add_div, div_le_iff₀ hl, one_mul] at h
  have hv : (0 : ℝ) < ((2 ^ e : ℕ) : ℝ) := by positivity
  rw [← Real.log_mul hv.ne' (by norm_num)] at h
  have ht := (Real.log_le_log_iff (by positivity) (show (0 : ℝ) < p by linarith)).mp h
  rw [pow_succ]
  exact_mod_cast ht

set_option maxHeartbeats 1600000 in
lemma long_box_bound
    {p : ℕ} [Fact (Nat.Prime p)] {c : ZMod p} (hc : c ≠ 0)
    {j : ℕ} (hj3 : j ≤ 3) (r : Fin j) (eu ev : Fin j → ℕ)
    (Z X' Tsub : ℕ) (hZX' : Z ≤ X') (hX2 : X' ≤ p ^ 2) (hX'_pos : (0 : ℝ) < (X' : ℝ))
    (hZ_le_2 : (Z : ℝ) ≤ 2 * (X' : ℝ) ^ ((1 : ℝ) / 3))
    (hTsub_pos : 1 ≤ Tsub)
    (hTsub_le : (Tsub : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 10))
    (hTsub_ge : (p : ℝ) ^ ((1 : ℝ) / 10) / 2 ≤ (Tsub : ℝ))
    (γ ε C_d θ T_tgt : ℝ) (hγ : γ = (1 : ℝ) / 256)
    (hlog : 1 ≤ Real.log (p : ℝ))

    (hε : 0 < ε) (hCd1 : 1 ≤ C_d)
    (hDiv : ∀ m : ℕ, 0 < m → (m.divisors.card : ℝ) ≤ C_d * (m : ℝ) ^ ε)
    (hθ_def : θ = Real.log (X' : ℝ) / Real.log (p : ℝ))
    (hθ_lo : 1 ≤ θ) (hθ_hi : θ ≤ 17 / 16)
    (hT_tgt : T_tgt = θ - 1 / 32)
    (hlog2_div : Real.log 2 / Real.log (p : ℝ) ≤ γ) :
    ‖∑ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
      ∑ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
        if (∏ i, u i) * (∏ i, v i) ≤ X' then
          (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
            normKl p (c * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
        else 0‖ ≤
      8192 * C_d ^ 12 * (3 + 2 * Real.log (p : ℝ)) ^ 4 * (p : ℝ) ^ (12 * ε) * (p : ℝ) ^ T_tgt := by
  have hp : Nat.Prime p := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := hlogp_pos.le
  have hCd_pos : 0 < C_d := by linarith
  have hpθ : (p : ℝ) ^ θ = (X' : ℝ) := by
    rw [Real.rpow_def_of_pos hp_pos, hθ_def]
    have h1 : Real.log (p : ℝ) * (Real.log (X' : ℝ) / Real.log (p : ℝ)) = Real.log (X' : ℝ) := by
      field_simp [hlogp_pos.ne']
    rw [h1, Real.exp_log hX'_pos]

  by_cases hemp : (∃ i : Fin j, dyad Z (eu i) = ∅) ∨ (∃ i : Fin j, dyad X' (ev i) = ∅)
  · have hzero : ∑ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
        ∑ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
          (if (∏ i, u i) * (∏ i, v i) ≤ X' then
            (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
              normKl p (c * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
          else 0) = 0 := by
      rcases hemp with ⟨i₀, hi₀⟩ | ⟨i₀, hi₀⟩
      · have hpi : Fintype.piFinset (fun i : Fin j => dyad Z (eu i)) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro u hu; rw [Fintype.mem_piFinset] at hu; have := hu i₀; rw [hi₀] at this; exact Finset.notMem_empty _ this
        rw [hpi, Finset.sum_empty]
      · refine Finset.sum_eq_zero (fun _ _ => ?_)
        have hpi : Fintype.piFinset (fun i : Fin j => dyad X' (ev i)) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro v hv; rw [Fintype.mem_piFinset] at hv; have := hv i₀; rw [hi₀] at this; exact Finset.notMem_empty _ this
        rw [hpi, Finset.sum_empty]
    rw [hzero, norm_zero]; positivity
  · push Not at hemp
    have heu_le_Z : ∀ i : Fin j, 2 ^ (eu i) ≤ Z := by
      intro i
      obtain ⟨x, hx⟩ := hemp.1 i
      have hb := dyad_mem_bounds hx; omega
    let P : ℕ := (∏ i : Fin j, 2 ^ (eu i)) * (∏ i : Fin j, 2 ^ (ev i))
    have hP_pos : 1 ≤ P := Nat.mul_pos
      (Finset.one_le_prod (fun i _ => Nat.one_le_pow _ 2 (by norm_num)))
      (Finset.one_le_prod (fun i _ => Nat.one_le_pow _ 2 (by norm_num)))
    by_cases hPX' : X' < P
    · have hzero : ∑ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
          ∑ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
            (if (∏ i, u i) * (∏ i, v i) ≤ X' then
              (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
                normKl p (c * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
            else 0) = 0 := by
        refine Finset.sum_eq_zero (fun u hu => Finset.sum_eq_zero (fun v hv => ?_))
        rw [Fintype.mem_piFinset] at hu hv
        have h1 : ∏ i, 2 ^ (eu i) ≤ ∏ i, u i := Finset.prod_le_prod (fun i _ => (dyad_mem_bounds (hu i)).1)
        have h2 : ∏ i, 2 ^ (ev i) ≤ ∏ i, v i := Finset.prod_le_prod (fun i _ => (dyad_mem_bounds (hv i)).1)
        have hge : P ≤ (∏ i, u i) * (∏ i, v i) := Nat.mul_le_mul h1 h2
        rw [ite_eq_right (by omega)]
      rw [hzero, norm_zero]; positivity
    by_cases hP_small : (P : ℝ) ≤ (p : ℝ) ^ T_tgt
    · refine le_trans (norm_sum_le _ _) ?_
      have htriv_box : ∑ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
            ‖∑ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
              if (∏ i, u i) * (∏ i, v i) ≤ X' then
                (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
                  normKl p (c * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
              else 0‖ ≤
          4 * Real.log (p : ℝ) * (P : ℝ) := by
        have hper : ∀ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
            ‖∑ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
              if (∏ i, u i) * (∏ i, v i) ≤ X' then
                (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
                  normKl p (c * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
              else 0‖ ≤
            ((∏ i : Fin j, 2 ^ (ev i) : ℕ) : ℝ) * (4 * Real.log (p : ℝ)) := by
          intro u _
          refine le_trans (norm_sum_le _ _) ?_
          have hper_v : ∀ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
              ‖if (∏ i, u i) * (∏ i, v i) ≤ X' then
                (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
                  normKl p (c * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
              else 0‖ ≤ 4 * Real.log (p : ℝ) := by
            intro v hv
            split_ifs
            · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
              have hmu : |∏ i : Fin j, (ArithmeticFunction.moebius (u i) : ℝ)| ≤ 1 :=
                abs_prod_moebius_le_one Finset.univ u
              rw [Fintype.mem_piFinset] at hv
              have hvb := dyad_mem_bounds (hv r)
              have h1 : (1 : ℝ) ≤ (v r : ℝ) := by
                have := Nat.one_le_pow (ev r) 2 (by norm_num); exact_mod_cast (show 1 ≤ v r by omega)
              have hlogv : |Real.log (v r : ℝ)| ≤ 2 * Real.log (p : ℝ) := by
                rw [abs_of_nonneg (Real.log_nonneg h1)]
                have ht := Real.log_le_log (show (0 : ℝ) < v r by linarith)
                  (show (v r : ℝ) ≤ (p : ℝ) ^ 2 by exact_mod_cast hvb.2.2.trans hX2)
                rw [Real.log_pow] at ht
                norm_num only [Nat.cast_ofNat] at ht
                exact ht
              have hkl := norm_normKl_le p (c * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
              calc |∏ i, (ArithmeticFunction.moebius (u i) : ℝ)| * |Real.log (v r : ℝ)| *
                    ‖normKl p _‖
                  ≤ 1 * (2 * Real.log (p : ℝ)) * 2 :=
                    mul_le_mul (mul_le_mul hmu hlogv (abs_nonneg _) zero_le_one) hkl (norm_nonneg _) (by positivity)
                _ = 4 * Real.log (p : ℝ) := by ring
            · rw [norm_zero]; positivity
          refine le_trans (Finset.sum_le_sum hper_v) ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcv : ((Fintype.piFinset (fun i : Fin j => dyad X' (ev i))).card : ℝ) ≤
              ((∏ i : Fin j, 2 ^ (ev i) : ℕ) : ℝ) := by
            rw [Fintype.card_piFinset]; exact_mod_cast Finset.prod_le_prod (fun i _ => dyad_card_le X' (ev i))
          exact mul_le_mul_of_nonneg_right hcv (by positivity)
        refine le_trans (Finset.sum_le_sum hper) ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcu : ((Fintype.piFinset (fun i : Fin j => dyad Z (eu i))).card : ℝ) ≤
            ((∏ i : Fin j, 2 ^ (eu i) : ℕ) : ℝ) := by
          rw [Fintype.card_piFinset]; exact_mod_cast Finset.prod_le_prod (fun i _ => dyad_card_le Z (eu i))
        have hmul := mul_le_mul_of_nonneg_right hcu (show 0 ≤ ((∏ i : Fin j, 2 ^ (ev i) : ℕ) : ℝ) * (4 * Real.log (p : ℝ)) by positivity)
        refine le_trans hmul ?_
        dsimp only [P]; push_cast; ring_nf; rfl
      refine le_trans htriv_box ?_
      have h1 : 4 * Real.log (p : ℝ) ≤ 8192 * C_d ^ 12 * (3 + 2 * Real.log (p : ℝ)) ^ 4 * (p : ℝ) ^ (12 * ε) := by
        have hCd12 : 1 ≤ C_d ^ 12 := one_le_pow₀ hCd1
        have hp12 : 1 ≤ (p : ℝ) ^ (12 * ε) := Real.one_le_rpow hp_ge1 (by positivity)
        have hL1 : 1 ≤ 3 + 2 * Real.log (p : ℝ) := by linarith
        have hL4 : 2 * Real.log (p : ℝ) ≤ (3 + 2 * Real.log (p : ℝ)) ^ 4 := by
          have h2 : 3 + 2 * Real.log (p : ℝ) ≤ (3 + 2 * Real.log (p : ℝ)) ^ 4 :=
            le_self_pow₀ hL1 (by norm_num)
          linarith
        have ha1 : (2 : ℝ) ≤ 8192 * C_d ^ 12 := by linarith
        have hb1 := mul_le_mul ha1 hL4 (by positivity) (by positivity)
        have hc1 := mul_le_mul hb1 hp12 zero_le_one (by positivity)
        linarith
      exact mul_le_mul h1 hP_small (Nat.cast_nonneg P) (by positivity)

    push Not at hPX' hP_small
    set Φ : ℝ := Real.log (P : ℝ) / Real.log (p : ℝ)
    have hΦ_gt : T_tgt < Φ := by
      rw [lt_div_iff₀ hlogp_pos]
      have h1 := Real.log_lt_log (by positivity : (0 : ℝ) < (p : ℝ) ^ T_tgt) hP_small
      rwa [Real.log_rpow hp_pos] at h1
    have hΦ_le : Φ ≤ θ := by
      rw [hθ_def]
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (by exact_mod_cast hP_pos) (by exact_mod_cast hPX')) hlogp_pos.le
    have hpΦ : (p : ℝ) ^ Φ = (P : ℝ) := by
      rw [Real.rpow_def_of_pos hp_pos]
      have h1 : Real.log (p : ℝ) * Φ = Real.log (P : ℝ) := by
        show Real.log (p : ℝ) * (Real.log (P : ℝ) / Real.log (p : ℝ)) = Real.log (P : ℝ)
        field_simp [hlogp_pos.ne']
      rw [h1, Real.exp_log (by exact_mod_cast hP_pos)]
    set Δ : ℝ := Φ - T_tgt with hΔ_def
    have hΔ_pos : 0 < Δ := sub_pos.mpr hΦ_gt
    have hΔ_le : Δ ≤ θ - T_tgt := sub_le_sub_right hΦ_le T_tgt
    set L : ℝ := 1 / 12 with hL_def
    set R : ℝ := Φ - 2 * Δ - (1 : ℝ) / 2 with hR_def
    let u_exp : Fin j → ℝ := fun i => Real.log ((2 ^ (eu i) : ℕ) : ℝ) / Real.log (p : ℝ)
    let v_exp : Fin j → ℝ := fun i => Real.log ((2 ^ (ev i) : ℕ) : ℝ) / Real.log (p : ℝ)
    have hsum_exp : (∑ i, u_exp i) + (∑ i, v_exp i) = Φ := by
      show (∑ i, Real.log ((2 ^ (eu i) : ℕ) : ℝ) / Real.log (p : ℝ)) +
        (∑ i, Real.log ((2 ^ (ev i) : ℕ) : ℝ) / Real.log (p : ℝ)) = Real.log (P : ℝ) / Real.log (p : ℝ)
      rw [← Finset.sum_div, ← Finset.sum_div, ← add_div]
      congr 1
      dsimp only [P]
      rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (Finset.prod_pos (fun i _ => Nat.two_pow_pos (eu i))).ne')
            (by exact_mod_cast (Finset.prod_pos (fun i _ => Nat.two_pow_pos (ev i))).ne')]
      congr 1
      · rw [Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (Nat.two_pow_pos (eu i)).ne')]
      · rw [Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (Nat.two_pow_pos (ev i)).ne')]
    have hu_nn : ∀ i, 0 ≤ u_exp i := fun i =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_pow (eu i) 2 (by norm_num))) hlogp_pos.le
    have hv_nn : ∀ i, 0 ≤ v_exp i := fun i =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_pow (ev i) 2 (by norm_num))) hlogp_pos.le
    have hu_le : ∀ i, u_exp i ≤ R - L := by
      intro i
      have h1 : ((2 ^ (eu i) : ℕ) : ℝ) ≤ 2 * (X' : ℝ) ^ ((1 : ℝ) / 3) :=
        le_trans (by exact_mod_cast heu_le_Z i) hZ_le_2
      have h2 : Real.log ((2 ^ (eu i) : ℕ) : ℝ) ≤ Real.log 2 + ((1 : ℝ) / 3) * Real.log (X' : ℝ) := by
        have hl := Real.log_le_log (by exact_mod_cast Nat.one_le_pow (eu i) 2 (by norm_num)) h1
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hX'_pos] at hl
        exact hl
      have h3 : u_exp i ≤ θ / 3 + γ := by
        have hdiv := div_le_div_of_nonneg_right h2 hlogp_pos.le
        rw [add_div, mul_div_assoc, ← hθ_def] at hdiv
        linarith
      have h4 : θ / 3 + γ ≤ R - L := by linarith
      exact le_trans h3 h4
    have hLR : L ≤ R - L := by dsimp only [L]; linarith
    have hΦ_ge : L ≤ (∑ i, u_exp i) + (∑ i, v_exp i) := by rw [hsum_exp]; linarith
    have h3R : (∑ i, u_exp i) + (∑ i, v_exp i) < 3 * R := by rw [hsum_exp]; linarith
    have hcomb := hb_combinatorics hj3 u_exp v_exp L R (by norm_num [L]) hLR
      hu_nn hv_nn hu_le hΦ_ge h3R
    have hXhi : (X' : ℝ) ≤ (p : ℝ) ^ (17 / 16 : ℝ) := by
      rw [← hpθ]
      exact Real.rpow_le_rpow_of_exponent_le hp_ge1 hθ_hi
    have hvlarge : ∀ i, L ≤ v_exp i → X' < p * 2 ^ (ev i) := fun i hi =>
      long_side hXhi (exp_eq (p := p) (Nat.one_le_pow (ev i) 2 (by norm_num))) hi
    rcases hcomb with ⟨Su, Sv, hII_lo, hII_hi⟩ | ⟨r₀, hI_lt⟩ | ⟨r₁, r₂, hr12, hvr1, hvr2, hI2_lt⟩
    · exact long_step_II hc hj3 r eu ev Z X' hZX' hXhi ε C_d Φ T_tgt hε hCd1 hDiv
        Su Sv hΔ_pos.le hII_lo hpΦ (le_trans (by dsimp only [L]; linarith) hII_lo) hII_hi
    · rw [hsum_exp] at hI_lt
      exact long_step_I hc r r₀ eu ev Z X' hZX' hX2 hlog (hvlarge r₀ (by linarith))
        ε C_d Φ T_tgt hε hCd1 hpΦ (by linarith)

    · obtain ⟨s₁, s₂, hs12, hsr2, hvs1, hvs2, hI2'⟩ :
          ∃ s₁ s₂ : Fin j, s₁ ≠ s₂ ∧ r ≠ s₂ ∧ R < v_exp s₁ ∧ R < v_exp s₂ ∧ Φ - v_exp s₁ - v_exp s₂ < L := by
        rw [hsum_exp] at hI2_lt
        by_cases hrr2 : r = r₂
        · exact ⟨r₂, r₁, hr12.symm, by rw [hrr2]; exact hr12.symm, hvr2, hvr1, by linarith⟩
        · exact ⟨r₁, r₂, hr12, hrr2, hvr1, hvr2, hI2_lt⟩
      have hR_gt : (1 : ℝ) / 5 < R := by linarith
      have hvle : v_exp s₁ + v_exp s₂ ≤ Φ := by
        have hpair := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ ({s₁, s₂} : Finset (Fin j))) (f := v_exp) (fun i _ _ => hv_nn i)
        rw [Finset.sum_pair hs12] at hpair
        linarith [Finset.sum_nonneg (s := univ) (fun i _ => hu_nn i)]
      have hb₁ : 2 ^ (ev s₁ + 1) ≤ p := upper_side (by linarith)
      have hb₂ : 2 ^ (ev s₂ + 1) ≤ p := upper_side (by linarith)
      exact long_step_I2 hc r s₁ s₂ hs12 hsr2 eu ev Z X' Tsub hZX' hX2
        (hvlarge s₁ (by linarith)) hb₁ hb₂ hTsub_pos
        hTsub_le hTsub_ge ε C_d θ Φ T_tgt hε hCd1 hDiv hpθ hpΦ
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

end KmsFkm.Medium
