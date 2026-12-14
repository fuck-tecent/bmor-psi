import Mathlib
import Conjectures.Goldbach.AlpogeAquilaSmoothProfileMarkedSmallFactorTail.HenriotEuler

/-!
# Shifted-Prime Henriot Upper Bound

Assembles the dyadic decomposition and Selberg sieve bounds from `HenriotEuler`
to prove `shifted_prime_radProd_upper`.
-/

namespace AlpogeAquilaSmoothTail

open scoped BigOperators
open Filter Topology

noncomputable section

private lemma henriot_G1_bound {w : ℕ → ℝ} (hw0 : ∀ p, 0 ≤ w p) (hwB : ∀ p, w p ≤ 11 / 5)
    {N U D₀ : ℕ} {C_rad C_eul : ℝ}
    (hNeven : Even N) (hN16 : 16 ≤ N) (hU1 : 1 ≤ U) (hD₀4 : 4 ≤ D₀) (hD₀_le_U : D₀ ≤ U)
    (hU_def : U = ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊) (hD₀_def : D₀ = ⌊(N : ℝ) ^ (1 / 12 : ℝ)⌋₊)
    (hC_rad : 0 < C_rad) (hC_eul_eq : C_eul = 225 * Real.exp (200 * Real.exp 20 + 20 * Real.exp 40 + 20))
    (hC_eul_pos : 0 < C_eul)
    (hlogN_e100 : Real.exp 100 ≤ Real.log (N : ℝ))
    (hsmall_absorb : (C_rad * 10 + 20) * (N : ℝ) ^ (95 / 96 : ℝ) * (Real.log (N : ℝ) + 1) ^ 4 ≤
      (N : ℝ) / Real.log (N : ℝ))
    (G1 : Finset ℕ)
    (hG1_sub : G1 ⊆ Finset.Ico 2 N)
    (hG1_spec : ∀ n ∈ G1, Nat.Prime (N - n) ∧ U < N - n ∧
      ∃ a b : ℕ, a * b = n ∧ Nat.Coprime a b ∧ 1 ≤ a ∧ a ≤ U ∧ Nat.Coprime a N ∧
        1 < b ∧ D₀ < b.minFac ∧ b.primeFactors.card ≤ 11) :
    ∑ n ∈ G1, radProd w n ≤
      (12 * 169 * (11 / 5 : ℝ) ^ 11 * C_eul + 1) * AlpogeAquilaHingeAux.oddEuler N *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith [Real.exp_pos 100]
  have hexp_ge1 : 1 ≤ Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) :=
    Real.one_le_exp (Finset.sum_nonneg fun p _ => div_nonneg (hw0 p) (Nat.cast_nonneg p))
  have hoe_ge1 : 1 ≤ AlpogeAquilaHingeAux.oddEuler N := AlpogeAquilaHingeAux.oddEuler_ge_one N
  have hsb := sieved_block_bound hw0 hwB hNeven hN16 hU1 (by omega : 2 ≤ N) le_rfl (by omega : 2 ≤ D₀)
    (A_lo := 1) (α := 0) le_rfl le_rfl (by norm_num) (by simp) G1 hG1_sub
    (fun n hn => by
      obtain ⟨hpr_sub, hU_lt, a, b, hab, hcop, ha1, haU, haN, hb1, hbD, hbcard⟩ := hG1_spec n hn
      have haN_le : a ≤ N := haU.trans (hU_def ▸ Nat.floor_le_of_le (by
        simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num : (1 / 4 : ℝ) ≤ 1)))
      exact ⟨hpr_sub, lt_of_le_of_lt hD₀_le_U hU_lt, a, b, hab, hcop, ha1, haU,
        by exact_mod_cast ha1, haN,
        fun p hp => (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans haN_le,
        hb1, hbD, hbcard⟩)
  have hlogD₀ : Real.log (N : ℝ) / 13 ≤ Real.log (D₀ : ℝ) := by
    have hD_lb : (N : ℝ) ^ (1 / 12 : ℝ) / 2 ≤ (D₀ : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 12 : ℝ))
      rw [← hD₀_def] at hfl
      have h4 : (4 : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hD₀4
      linarith
    have h1 := Real.log_le_log (by positivity) hD_lb
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hNpos] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_log (by norm_num)
        (Real.exp_one_gt_d9.le.trans' (by norm_num : (2 : ℝ) ≤ 2.7182818283))
      rwa [Real.log_exp] at h
    have hlogN_big : 160 ≤ Real.log (N : ℝ) := by
      have h100 : (160 : ℝ) ≤ Real.exp 100 := by
        have he6 : (160 : ℝ) ≤ Real.exp 6 := by
          have hgt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
          have hp : (2.7 : ℝ) ^ 6 < (Real.exp 1) ^ 6 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
          rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
        exact he6.trans (Real.exp_le_exp.mpr (by norm_num))
      linarith
    linarith
  have hinv_sq : 1 / (Real.log (D₀ : ℝ)) ^ 2 ≤ 169 / (Real.log (N : ℝ)) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hlogD₀ 2
    rw [div_pow] at hsq
    have h1 := one_div_le_one_div_of_le (by positivity) hsq
    rw [one_div_div] at h1
    have h169 : (13 : ℝ) ^ 2 = 169 := by norm_num
    rwa [h169] at h1
  -- Bound error term (11/5)^11 * D₀^4 * U * (log U + 1)^2 ≤ N / (log N)^2!
  have herr_G1 : (11 / 5 : ℝ) ^ 11 * ((D₀ : ℝ) ^ 4 * (U : ℝ) * (Real.log (U : ℝ) + 1) ^ 2) ≤
      (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    have hD4 : (D₀ : ℝ) ^ 4 ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
      calc (D₀ : ℝ) ^ 4 ≤ ((N : ℝ) ^ (1 / 12 : ℝ)) ^ 4 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (hD₀_def ▸ Nat.floor_le (by positivity)) 4
        _ = (N : ℝ) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
    have hU_le : (U : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := hU_def ▸ Nat.floor_le (by positivity)
    have hlogU : Real.log (U : ℝ) + 1 ≤ Real.log (N : ℝ) + 1 := by
      have hN14_le : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num : (1 / 4 : ℝ) ≤ 1)
      have hUN : (U : ℝ) ≤ (N : ℝ) := hU_le.trans hN14_le
      linarith [Real.log_le_log (by exact_mod_cast hU1 : (0 : ℝ) < (U : ℝ)) hUN]
    have hpow : (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (95 / 96 : ℝ) := by
      rw [← Real.rpow_add hNpos]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    -- Note (11/5)^11 ≤ 6000 ≤ (Real.log N + 1) * 20 (since log N ≥ exp 100 > 10^43)!
    have h11_5 : (11 / 5 : ℝ) ^ 11 ≤ 20 * (Real.log (N : ℝ) + 1) := by
      have hlt : (11 / 5 : ℝ) ^ 11 ≤ 6000 := by norm_num
      have hlog6000 : (300 : ℝ) ≤ Real.log (N : ℝ) := by
        have he6 : (300 : ℝ) ≤ Real.exp 6 := by
          have hgt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
          have hp : (2.7 : ℝ) ^ 6 < (Real.exp 1) ^ 6 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
          rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
        linarith only [hlogN_e100, he6.trans (Real.exp_le_exp.mpr (by norm_num : (6 : ℝ) ≤ 100))]
      linarith only [hlt, hlog6000]
    calc (11 / 5 : ℝ) ^ 11 * ((D₀ : ℝ) ^ 4 * (U : ℝ) * (Real.log (U : ℝ) + 1) ^ 2)
        ≤ (20 * (Real.log (N : ℝ) + 1)) * ((N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) *
            (Real.log (N : ℝ) + 1) ^ 2) := by
          apply mul_le_mul h11_5 _ (by positivity) (by positivity)
          exact mul_le_mul (mul_le_mul hD4 hU_le (Nat.cast_nonneg _) (by positivity))
            (pow_le_pow_left₀ (by linarith [Real.log_nonneg (by exact_mod_cast hU1 : (1 : ℝ) ≤ (U : ℝ))]) hlogU 2)
            (by positivity) (by positivity)
      _ ≤ (C_rad * 10 + 20) * (N : ℝ) ^ (95 / 96 : ℝ) * (Real.log (N : ℝ) + 1) ^ 3 := by
          have h1 : 20 * ((N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) ≤
              (C_rad * 10 + 20) * (N : ℝ) ^ (95 / 96 : ℝ) :=
            mul_le_mul (by linarith) hpow (by positivity) (by positivity)
          have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (Real.log (N : ℝ) + 1) ^ 3)
          linarith [show (20 * (Real.log (N : ℝ) + 1)) *
              ((N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * (Real.log (N : ℝ) + 1) ^ 2) =
              (20 * ((N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ))) * (Real.log (N : ℝ) + 1) ^ 3 by ring]
      _ ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hlogN_pos)]
          have h1 := (le_div_iff₀ hlogN_pos).mp hsmall_absorb
          have h2 : (Real.log (N : ℝ) + 1) ^ 3 * (Real.log (N : ℝ)) ^ 2 ≤
              (Real.log (N : ℝ) + 1) ^ 4 * Real.log (N : ℝ) := by
            have hle : Real.log (N : ℝ) ≤ Real.log (N : ℝ) + 1 := by linarith
            have he1 : (Real.log (N : ℝ) + 1) ^ 3 * (Real.log (N : ℝ)) ^ 2 =
                ((Real.log (N : ℝ) + 1) ^ 3 * Real.log (N : ℝ)) * Real.log (N : ℝ) := by ring
            have he2 : (Real.log (N : ℝ) + 1) ^ 4 * Real.log (N : ℝ) =
                ((Real.log (N : ℝ) + 1) ^ 3 * (Real.log (N : ℝ) + 1)) * Real.log (N : ℝ) := by ring
            rw [he1, he2]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) hlogN_pos.le
          have h3 : (C_rad * 10 + 20) * (N : ℝ) ^ (95 / 96 : ℝ) * (Real.log (N : ℝ) + 1) ^ 3 *
              (Real.log (N : ℝ)) ^ 2 ≤
              (C_rad * 10 + 20) * (N : ℝ) ^ (95 / 96 : ℝ) * (Real.log (N : ℝ) + 1) ^ 4 * Real.log (N : ℝ) := by
            rw [mul_assoc _ _ (Real.log (N : ℝ) ^ 2), mul_assoc _ _ (Real.log (N : ℝ))]
            exact mul_le_mul_of_nonneg_left h2 (by positivity)
          linarith only [h1, h3]
  simp only [neg_zero, Real.rpow_zero, mul_one, ← hC_eul_eq] at hsb
  have hmain_G1 : (11 / 5 : ℝ) ^ 11 * (12 * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) /
      (Real.log (D₀ : ℝ)) ^ 2 * C_eul *
      Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ))) ≤
      (12 * 169 * (11 / 5 : ℝ) ^ 11 * C_eul) * AlpogeAquilaHingeAux.oddEuler N *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) := by
    have h1 : (12 * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ)) * (1 / (Real.log (D₀ : ℝ)) ^ 2) ≤
        (12 * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ)) * (169 / (Real.log (N : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left hinv_sq (mul_nonneg (mul_nonneg (by norm_num)
        (AlpogeAquilaHingeAux.oddEuler_pos N).le) hNpos.le)
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (11 / 5 : ℝ) ^ 11))
      (mul_nonneg hC_eul_pos.le (Real.exp_pos (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ))).le)
    linarith [show (11 / 5 : ℝ) ^ 11 * (12 * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) /
        (Real.log (D₀ : ℝ)) ^ 2 * C_eul *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ))) =
        (11 / 5 : ℝ) ^ 11 * (12 * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) * (1 / (Real.log (D₀ : ℝ)) ^ 2)) *
        (C_eul * Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ))) by ring,
      show (12 * 169 * (11 / 5 : ℝ) ^ 11 * C_eul) * AlpogeAquilaHingeAux.oddEuler N *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) =
        (11 / 5 : ℝ) ^ 11 * (12 * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) * (169 / (Real.log (N : ℝ)) ^ 2)) *
        (C_eul * Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ))) by ring]
  have herr_G1' : (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤
      1 * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) := by
    have h1 : 1 ≤ AlpogeAquilaHingeAux.oddEuler N *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) :=
      one_le_mul_of_one_le_of_one_le hoe_ge1 hexp_ge1
    have := mul_le_mul_of_nonneg_left h1 (div_nonneg hNpos.le (sq_nonneg (Real.log (N : ℝ))))
    linarith [show (N : ℝ) / (Real.log (N : ℝ)) ^ 2 * (AlpogeAquilaHingeAux.oddEuler N *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ))) =
        1 * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) by ring]
  rw [mul_add] at hsb
  have hrhs_eq : (12 * 169 * (11 / 5 : ℝ) ^ 11 * C_eul + 1) * AlpogeAquilaHingeAux.oddEuler N *
      (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
      Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) =
      (12 * 169 * (11 / 5 : ℝ) ^ 11 * C_eul) * AlpogeAquilaHingeAux.oddEuler N *
      (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
      Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) +
      1 * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
      Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) := by ring
  linarith only [hsb, hmain_G1, herr_G1, herr_G1', hrhs_eq]

private lemma henriot_G2b_tiny_bound {w : ℕ → ℝ} (hw0 : ∀ p, 0 ≤ w p) (hwB : ∀ p, w p ≤ 11 / 5)
    {N Y₀ : ℕ} {C_eul : ℝ}
    (hN16 : 16 ≤ N) (hY₀_ge2 : 2 ≤ Y₀)
    (hY₀_def : Y₀ = ⌊(Real.log (N : ℝ)) ^ 10⌋₊)
    (hC_eul_eq : C_eul = 225 * Real.exp (200 * Real.exp 20 + 20 * Real.exp 40 + 20))
    (hC_eul_pos : 0 < C_eul)
    (hlogN_e100 : Real.exp 100 ≤ Real.log (N : ℝ))
    (htiny_absorb : C_eul * (Real.log (N : ℝ) + 1) ^ 100 *
      Real.exp (-(Real.log (N : ℝ) / (100 * Real.log (Real.log (N : ℝ))))) ≤ 1)
    (G2b_tiny : Finset ℕ)
    (hG2b_sub : G2b_tiny ⊆ Finset.Ico 2 N)
    (hG2b_spec : ∀ n ∈ G2b_tiny,
      ∃ a b : ℕ, a * b = n ∧ Nat.Coprime a b ∧ 1 ≤ a ∧ a ≤ N ∧ (N : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (a : ℝ) ∧
        (∀ p ∈ a.primeFactors, p ≤ Y₀) ∧ 1 ≤ b) :
    ∑ n ∈ G2b_tiny, radProd w n ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith [Real.exp_pos 100]
  have hllN_ge100 : 100 ≤ Real.log (Real.log (N : ℝ)) := by
    have h := Real.log_le_log (Real.exp_pos 100) hlogN_e100
    rwa [Real.log_exp] at h
  let Atiny := (Finset.Icc 1 N).filter (fun a : ℕ =>
    (N : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (a : ℝ) ∧ ∀ p ∈ a.primeFactors, p ≤ Y₀)
  let Ptiny : Finset (ℕ × ℕ) := Atiny.biUnion (fun a => (Finset.Icc 1 (N / a)).map
    ⟨fun b => (a, b), fun _ _ h => (Prod.mk.inj h).2⟩)
  have hch : ∀ n ∈ G2b_tiny, ∃ ab : ℕ × ℕ, ab.1 ∈ Atiny ∧ ab.2 ∈ Finset.Icc 1 (N / ab.1) ∧
      ab.1 * ab.2 = n ∧ Nat.Coprime ab.1 ab.2 := by
    intro n hn
    obtain ⟨a, b, hab, hcop, ha1, haN, ha_lb, haY, hb1⟩ := hG2b_spec n hn
    have hnN : n < N := (Finset.mem_Ico.mp (hG2b_sub hn)).2
    have hb_le : b ≤ N / a := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hab.le.trans hnN.le)
    exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩, ha_lb, haY⟩,
      Finset.mem_Icc.mpr ⟨hb1, hb_le⟩, hab, hcop⟩
  choose f hf using hch
  let g : ℕ → ℕ × ℕ := fun n => if h : n ∈ G2b_tiny then f n h else (0, 0)
  have hinj : Set.InjOn g G2b_tiny := by
    intro n₁ h1 n₂ h2 heq
    have h1' := Finset.mem_coe.mp h1; have h2' := Finset.mem_coe.mp h2
    have hg1 : g n₁ = f n₁ h1' := dif_pos h1'; have hg2 : g n₂ = f n₂ h2' := dif_pos h2'
    rw [← (hf n₁ h1').2.2.1, ← (hf n₂ h2').2.2.1, ← hg1, ← hg2, heq]
  have hsum_le : ∑ n ∈ G2b_tiny, radProd w n ≤
      ∑ a ∈ Atiny, radProd w a * ∑ b ∈ Finset.Icc 1 (N / a), radProd w b := by
    have hsum_P : ∑ ab ∈ Ptiny, radProd w ab.1 * radProd w ab.2 =
        ∑ a ∈ Atiny, radProd w a * ∑ b ∈ Finset.Icc 1 (N / a), radProd w b := by
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_map, Finset.mul_sum]; rfl
      · intro a₁ _ a₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_map] at hx1 hx2
        obtain ⟨b₁, _, rfl⟩ := hx1; obtain ⟨b₂, _, h2⟩ := hx2
        exact hne (Prod.mk.inj h2).1.symm
    rw [← hsum_P]
    calc ∑ n ∈ G2b_tiny, radProd w n
        = ∑ n ∈ G2b_tiny, radProd w (g n).1 * radProd w (g n).2 := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hgn : g n = f n hn := dif_pos hn
          rw [hgn]
          obtain ⟨haA, hbI, hab, hcop⟩ := hf n hn
          have ha0 : (f n hn).1 ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp haA).1).1; omega
          have hb0 : (f n hn).2 ≠ 0 := by have := (Finset.mem_Icc.mp hbI).1; omega
          conv_lhs => rw [← hab]
          exact radProd_mul_of_coprime w ha0 hb0 hcop
      _ = ∑ ab ∈ G2b_tiny.image g, radProd w ab.1 * radProd w ab.2 := by
          rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
      _ ≤ ∑ ab ∈ Ptiny, radProd w ab.1 * radProd w ab.2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro ab hab
            obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hab
            have hgn : g n = f n hn := dif_pos hn; rw [hgn]
            exact Finset.mem_biUnion.mpr ⟨(f n hn).1, (hf n hn).1,
              Finset.mem_map.mpr ⟨(f n hn).2, (hf n hn).2.1, rfl⟩⟩
          · intro ab _ _; exact mul_nonneg (radProd_nonneg hw0 _) (radProd_nonneg hw0 _)
  -- Apply sum_radProd_Icc_le to inner sum and Rankin with α₀ = 1/(10 log log N) to outer sum!
  set α₀ : ℝ := 1 / (10 * Real.log (Real.log (N : ℝ)))
  have hα₀0 : 0 ≤ α₀ := by positivity
  have hα₀4 : α₀ ≤ 1 / 4 := by
    simp only [α₀]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hα₀Y : α₀ * Real.log (Y₀ : ℝ) ≤ 20 := by
    have hY0_le : (Y₀ : ℝ) ≤ (Real.log (N : ℝ)) ^ 10 := hY₀_def ▸ Nat.floor_le (by positivity)
    have hlogY : Real.log (Y₀ : ℝ) ≤ 10 * Real.log (Real.log (N : ℝ)) := by
      have := Real.log_le_log (by exact_mod_cast (by omega : 0 < Y₀)) hY0_le
      rwa [Real.log_pow] at this
    calc α₀ * Real.log (Y₀ : ℝ) ≤ α₀ * (10 * Real.log (Real.log (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hlogY hα₀0
      _ = 1 := by simp only [α₀]; field_simp [(by linarith : 10 * Real.log (Real.log (N : ℝ)) ≠ 0)]
      _ ≤ 20 := by norm_num
  have hinner_tiny : ∀ a ∈ Atiny,
      radProd w a * ∑ b ∈ Finset.Icc 1 (N / a), radProd w b ≤
        ((N : ℝ) * (Real.log (N : ℝ) + 1) ^ 2 * ((N : ℝ) ^ (1 / 8 : ℝ) / 2) ^ (-α₀)) *
          (radProd w a * AlpogeAquilaHingeAux.oddEuler a * (a : ℝ) ^ α₀ / (a : ℝ)) := by
    intro a ha
    obtain ⟨haI, ha_lb, _⟩ := Finset.mem_filter.mp ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp haI).1
    have haN : a ≤ N := (Finset.mem_Icc.mp haI).2
    have hdiv1 : 1 ≤ N / a := Nat.div_pos haN (by omega)
    have hb_bd : ∑ b ∈ Finset.Icc 1 (N / a), radProd w b ≤
        ((N : ℝ) / (a : ℝ)) * (Real.log (N : ℝ) + 1) ^ 2 := by
      have h1 := sum_radProd_Icc_le hw0 hwB hdiv1
      have h2 : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / (a : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < a))]
        exact_mod_cast Nat.div_mul_le_self N a
      have h3 : Real.log ((N / a : ℕ) : ℝ) + 1 ≤ Real.log (N : ℝ) + 1 := by
        linarith [Real.log_le_log (by exact_mod_cast hdiv1 : (0 : ℝ) < ((N / a : ℕ) : ℝ))
          (by exact_mod_cast Nat.div_le_self N a : ((N / a : ℕ) : ℝ) ≤ (N : ℝ))]
      exact h1.trans (mul_le_mul h2 (pow_le_pow_left₀ (by linarith [Real.log_nonneg (by exact_mod_cast hdiv1 : (1 : ℝ) ≤ ((N / a : ℕ) : ℝ))]) h3 2)
        (by positivity) (by positivity))
    have h1_le : 1 ≤ AlpogeAquilaHingeAux.oddEuler a * (((N : ℝ) ^ (1 / 8 : ℝ) / 2) ^ (-α₀) * (a : ℝ) ^ α₀) := by
      have hpow : 1 ≤ ((N : ℝ) ^ (1 / 8 : ℝ) / 2) ^ (-α₀) * (a : ℝ) ^ α₀ := by
        rw [Real.rpow_neg (by positivity), inv_mul_eq_div, one_le_div (by positivity)]
        exact Real.rpow_le_rpow (by positivity) ha_lb hα₀0
      exact one_le_mul_of_one_le_of_one_le (AlpogeAquilaHingeAux.oddEuler_ge_one a) hpow
    have hmul := mul_le_mul_of_nonneg_left hb_bd (radProd_nonneg hw0 a)
    have hmul2 := mul_le_mul_of_nonneg_left h1_le
      (mul_nonneg (radProd_nonneg hw0 a) (by positivity : 0 ≤ ((N : ℝ) / (a : ℝ)) * (Real.log (N : ℝ) + 1) ^ 2))
    linarith [show radProd w a * ((N : ℝ) / (a : ℝ) * (Real.log (N : ℝ) + 1) ^ 2) *
        (AlpogeAquilaHingeAux.oddEuler a * (((N : ℝ) ^ (1 / 8 : ℝ) / 2) ^ (-α₀) * (a : ℝ) ^ α₀)) =
        ((N : ℝ) * (Real.log (N : ℝ) + 1) ^ 2 * ((N : ℝ) ^ (1 / 8 : ℝ) / 2) ^ (-α₀)) *
          (radProd w a * AlpogeAquilaHingeAux.oddEuler a * (a : ℝ) ^ α₀ / (a : ℝ)) by ring]
  have hAtiny_sub : Atiny ⊆ (Finset.Icc 1 N).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, p ≤ Y₀) := by
    intro a ha; obtain ⟨haI, _, haY⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨haI, haY⟩
  have heul_tiny : ∑ a ∈ Atiny, radProd w a * AlpogeAquilaHingeAux.oddEuler a * (a : ℝ) ^ α₀ / (a : ℝ) ≤
      C_eul * Real.exp (∑ p ∈ (Finset.Icc 1 Y₀).filter Nat.Prime, w p / (p : ℝ)) := by
    rw [hC_eul_eq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hAtiny_sub (fun a _ _ =>
      div_nonneg (mul_nonneg (mul_nonneg (radProd_nonneg hw0 a) (AlpogeAquilaHingeAux.oddEuler_pos a).le)
        (Real.rpow_nonneg (Nat.cast_nonneg a) α₀)) (Nat.cast_nonneg a))).trans
      (sum_radProd_oddEuler_rpow_div_le hw0 hwB (by omega) hY₀_ge2 hα₀0 hα₀4 hα₀Y)
  -- Bound exp(∑_{p ≤ Y₀} w p / p) ≤ (log N)^70 (via sum_log_div_prime_le!)
  have hexp_Y₀ : Real.exp (∑ p ∈ (Finset.Icc 1 Y₀).filter Nat.Prime, w p / (p : ℝ)) ≤
      (Real.log (N : ℝ) + 1) ^ 90 := by
    have hsum_Y₀ : ∑ p ∈ (Finset.Icc 1 Y₀).filter Nat.Prime, w p / (p : ℝ) ≤
        90 * Real.log (Real.log (N : ℝ) + 1) := by
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h1 : Real.exp (1 / 2) ≤ 2 := by
          have hsq : Real.exp (1 / 2) ^ 2 ≤ 4 := by
            rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num]
            exact Real.exp_one_lt_d9.le.trans (by norm_num)
          nlinarith only [hsq, Real.exp_pos (1 / 2)]
        have h2 := Real.log_le_log (Real.exp_pos (1 / 2)) h1
        rwa [Real.log_exp] at h2
      have h1 : ∑ p ∈ (Finset.Icc 1 Y₀).filter Nat.Prime, w p / (p : ℝ) ≤
          (22 / 5 : ℝ) * ∑ p ∈ (Finset.Icc 1 Y₀).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp => ?_
        have hpr := (Finset.mem_filter.mp hp).2
        have hlogp : (1 / 2 : ℝ) ≤ Real.log (p : ℝ) :=
          hlog2_ge.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hpr.two_le))
        have hwp : w p ≤ (22 / 5 : ℝ) * Real.log (p : ℝ) := by linarith [hwB p]
        calc w p / (p : ℝ) ≤ ((22 / 5 : ℝ) * Real.log (p : ℝ)) / (p : ℝ) :=
              div_le_div_of_nonneg_right hwp (Nat.cast_nonneg p)
          _ = (22 / 5 : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) := by ring
      have h2 := AlpogeAquilaHingeAux.sum_log_div_prime_le Y₀ hY₀_ge2
      have h3 : Real.log (Y₀ : ℝ) ≤ 10 * Real.log (Real.log (N : ℝ) + 1) := by
        have hY0_le : (Y₀ : ℝ) ≤ (Real.log (N : ℝ) + 1) ^ 10 :=
          (hY₀_def ▸ Nat.floor_le (by positivity)).trans (pow_le_pow_left₀ hlogN_pos.le (by linarith) 10)
        have := Real.log_le_log (by exact_mod_cast (by omega : 0 < Y₀)) hY0_le
        rwa [Real.log_pow] at this
      have hll_nn : 0 ≤ Real.log (Real.log (N : ℝ) + 1) := Real.log_nonneg (by linarith)
      nlinarith only [h1, h2, h3, hll_nn]
    calc Real.exp (∑ p ∈ (Finset.Icc 1 Y₀).filter Nat.Prime, w p / (p : ℝ))
        ≤ Real.exp (90 * Real.log (Real.log (N : ℝ) + 1)) := Real.exp_le_exp.mpr hsum_Y₀
      _ = (Real.log (N : ℝ) + 1) ^ 90 := by
          rw [mul_comm, Real.exp_mul, Real.exp_log (by linarith),
            show (90 : ℝ) = ((90 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  -- Bound ((N^(1/8) / 2))^(-α₀) ≤ 2 * exp(-log N / (100 log log N))
  have hrankin_tiny : ((N : ℝ) ^ (1 / 8 : ℝ) / 2) ^ (-α₀) ≤
      2 * Real.exp (-(Real.log (N : ℝ) / (100 * Real.log (Real.log (N : ℝ))))) := by
    have hbase : (N : ℝ) ^ (1 / 10 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) / 2 := by
      have h2_le : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 40 : ℝ) := by
        have h1 : (N : ℝ) ^ (1 / 12 : ℝ) ≤ ((N : ℝ) ^ (1 / 40 : ℝ)) ^ 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
        have h4_le : (2 : ℝ) ^ 4 ≤ ((N : ℝ) ^ (1 / 40 : ℝ)) ^ 4 := by
          have h16 : (16 : ℝ) ≤ (N : ℝ) ^ (1 / 12 : ℝ) := by
            have h12 : Real.exp 100 / 12 ≤ (1 / 12 : ℝ) * Real.log (N : ℝ) := by linarith
            have he3 : (16 : ℝ) ≤ Real.exp 3 := by
              have hgt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
              have hp : (2.7 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
              rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
            have h3le : (3 : ℝ) ≤ (1 / 12 : ℝ) * Real.log (N : ℝ) := by
              have : (36 : ℝ) ≤ Real.exp 100 := by
                have hgt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
                have hp : (2.7 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
                rw [← Real.exp_nat_mul] at hp; norm_num at hp
                exact (by linarith : (36 : ℝ) ≤ Real.exp 4).trans (Real.exp_le_exp.mpr (by norm_num))
              linarith
            rw [Real.rpow_def_of_pos hNpos]
            exact he3.trans (Real.exp_le_exp.mpr (by linarith))
          linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
        by_contra hlt; push Not at hlt
        have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 4 ≠ 0)
        linarith
      have hmul : 2 * (N : ℝ) ^ (1 / 10 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
        calc 2 * (N : ℝ) ^ (1 / 10 : ℝ) ≤ (N : ℝ) ^ (1 / 40 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) :=
              mul_le_mul_of_nonneg_right h2_le (by positivity)
          _ = (N : ℝ) ^ (1 / 8 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
      linarith
    have h1 : ((N : ℝ) ^ (1 / 8 : ℝ) / 2) ^ (-α₀) ≤ ((N : ℝ) ^ (1 / 10 : ℝ)) ^ (-α₀) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hbase hα₀0)
    have h2 : ((N : ℝ) ^ (1 / 10 : ℝ)) ^ (-α₀) =
        Real.exp (-(Real.log (N : ℝ) / (100 * Real.log (Real.log (N : ℝ))))) := by
      rw [← Real.rpow_mul hNpos.le, Real.rpow_def_of_pos hNpos]
      congr 1; simp only [α₀]; ring
    linarith [Real.exp_pos (-(Real.log (N : ℝ) / (100 * Real.log (Real.log (N : ℝ)))))]
  calc ∑ n ∈ G2b_tiny, radProd w n
      ≤ ∑ a ∈ Atiny, radProd w a * ∑ b ∈ Finset.Icc 1 (N / a), radProd w b := hsum_le
    _ ≤ ∑ a ∈ Atiny, ((N : ℝ) * (Real.log (N : ℝ) + 1) ^ 2 * ((N : ℝ) ^ (1 / 8 : ℝ) / 2) ^ (-α₀)) *
          (radProd w a * AlpogeAquilaHingeAux.oddEuler a * (a : ℝ) ^ α₀ / (a : ℝ)) :=
        Finset.sum_le_sum hinner_tiny
    _ = ((N : ℝ) * (Real.log (N : ℝ) + 1) ^ 2 * ((N : ℝ) ^ (1 / 8 : ℝ) / 2) ^ (-α₀)) *
          ∑ a ∈ Atiny, radProd w a * AlpogeAquilaHingeAux.oddEuler a * (a : ℝ) ^ α₀ / (a : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ((N : ℝ) * (Real.log (N : ℝ) + 1) ^ 2 *
          (2 * Real.exp (-(Real.log (N : ℝ) / (100 * Real.log (Real.log (N : ℝ))))))) *
          (C_eul * (Real.log (N : ℝ) + 1) ^ 90) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hrankin_tiny (by positivity)
        · exact heul_tiny.trans (mul_le_mul_of_nonneg_left hexp_Y₀ hC_eul_pos.le)
        · exact Finset.sum_nonneg fun a _ =>
            div_nonneg (mul_nonneg (mul_nonneg (radProd_nonneg hw0 a) (AlpogeAquilaHingeAux.oddEuler_pos a).le)
              (Real.rpow_nonneg (Nat.cast_nonneg a) α₀)) (Nat.cast_nonneg a)
        · positivity
    _ ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hlogN_pos)]
        have hpow100 : 2 * (Real.log (N : ℝ) + 1) ^ 2 * (Real.log (N : ℝ) + 1) ^ 90 * (Real.log (N : ℝ)) ^ 2 ≤
            (Real.log (N : ℝ) + 1) ^ 100 := by
          have h1 : (2 : ℝ) ≤ (Real.log (N : ℝ) + 1) ^ 6 := by
            have hge2 : (2 : ℝ) ≤ Real.log (N : ℝ) + 1 := by linarith [Real.add_one_le_exp (100 : ℝ)]
            have := pow_le_pow_left₀ (by norm_num) hge2 6
            linarith [show (2 : ℝ) ^ 6 = 64 by norm_num]
          have h2 : (Real.log (N : ℝ)) ^ 2 ≤ (Real.log (N : ℝ) + 1) ^ 2 :=
            pow_le_pow_left₀ hlogN_pos.le (by linarith) 2
          have heq : (Real.log (N : ℝ) + 1) ^ 100 =
              (Real.log (N : ℝ) + 1) ^ 6 * (Real.log (N : ℝ) + 1) ^ 2 *
              (Real.log (N : ℝ) + 1) ^ 90 * (Real.log (N : ℝ) + 1) ^ 2 := by ring
          rw [heq]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity))
            h2 (by positivity) (by positivity)
        calc (N : ℝ) * (Real.log (N : ℝ) + 1) ^ 2 *
              (2 * Real.exp (-(Real.log (N : ℝ) / (100 * Real.log (Real.log (N : ℝ)))))) *
              (C_eul * (Real.log (N : ℝ) + 1) ^ 90) * (Real.log (N : ℝ)) ^ 2
            = (N : ℝ) * (C_eul * (2 * (Real.log (N : ℝ) + 1) ^ 2 * (Real.log (N : ℝ) + 1) ^ 90 *
                (Real.log (N : ℝ)) ^ 2) *
                Real.exp (-(Real.log (N : ℝ) / (100 * Real.log (Real.log (N : ℝ)))))) := by ring
          _ ≤ (N : ℝ) * (C_eul * (Real.log (N : ℝ) + 1) ^ 100 *
                Real.exp (-(Real.log (N : ℝ) / (100 * Real.log (Real.log (N : ℝ)))))) := by
              apply mul_le_mul_of_nonneg_left _ hNpos.le
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow100 hC_eul_pos.le) (by positivity)
          _ ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left htiny_absorb hNpos.le
          _ = (N : ℝ) := mul_one _

private lemma henriot_G2b_dyad_scale_bound {w : ℕ → ℝ} (hw0 : ∀ p, 0 ≤ w p) (hwB : ∀ p, w p ≤ 11 / 5)
    {N U J j : ℕ} {C_eul : ℝ}
    (hNeven : Even N) (hN16 : 16 ≤ N) (hU1 : 1 ≤ U)
    (hU_def : U = ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊)
    (hJ_def : J = Nat.log 2 ⌊Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ)))⌋₊ + 2)
    (hC_eul_eq : C_eul = 225 * Real.exp (200 * Real.exp 20 + 20 * Real.exp 40 + 20))
    (hC_eul_pos : 0 < C_eul)
    (hlogN_e100 : Real.exp 100 ≤ Real.log (N : ℝ))
    (hN12_4 : 4 ≤ (N : ℝ) ^ (1 / 12 : ℝ))
    (hdyad_pow : Real.exp (Real.log (11 / 5 : ℝ) * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)))) ≤
      (N : ℝ) ^ (1 / 16 : ℝ))
    (hj : j ∈ Finset.Icc 3 J)
    (E : Finset ℕ) (hE_sub : E ⊆ Finset.Ico 2 N)
    (hE_spec : ∀ n ∈ E, Nat.Prime (N - n) ∧ U < N - n ∧
      ∃ a b : ℕ, a * b = n ∧ Nat.Coprime a b ∧ 1 ≤ a ∧ a ≤ U ∧ (N : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (a : ℝ) ∧
        Nat.Coprime a N ∧ (∀ p ∈ a.primeFactors, p ≤ ⌊(N : ℝ) ^ (1 / (2 : ℝ) ^ j)⌋₊) ∧
        1 < b ∧ ⌊(N : ℝ) ^ (1 / (2 : ℝ) ^ (j + 1))⌋₊ < b.minFac ∧ b.primeFactors.card ≤ 2 ^ (j + 1)) :
    ∑ n ∈ E, radProd w n ≤
      (12 * (1500 * (1 / 2 : ℝ) ^ j) * C_eul) * AlpogeAquilaHingeAux.oddEuler N *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) +
      (N : ℝ) ^ (19 / 32 : ℝ) * (Real.log (N : ℝ) + 1) ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith [Real.exp_pos 100]
  have hllN_ge100 : 100 ≤ Real.log (Real.log (N : ℝ)) := by
    have h := Real.log_le_log (Real.exp_pos 100) hlogN_e100
    rwa [Real.log_exp] at h
  obtain ⟨hj3, hjJ⟩ := Finset.mem_Icc.mp hj
  set Yj : ℕ := ⌊(N : ℝ) ^ (1 / (2 : ℝ) ^ j)⌋₊
  set Dj : ℕ := ⌊(N : ℝ) ^ (1 / (2 : ℝ) ^ (j + 1))⌋₊
  -- Check 2^j ≤ 4 * log N / (10 log log N), so log(N^(1/2^(j+1))) ≥ (5/4) * log log N ≥ 125!
  have h2j_le : (2 : ℝ) ^ j ≤ 4 * (Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ)))) := by
    have h1 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ J := pow_le_pow_right₀ (by norm_num) hjJ
    have h2 : (2 : ℝ) ^ (Nat.log 2 ⌊Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ)))⌋₊) ≤
        (⌊Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ)))⌋₊ : ℝ) := by
      have hpos : ⌊Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ)))⌋₊ ≠ 0 := by
        have hge1 : 1 ≤ Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ))) := by
          rw [one_le_div (by positivity)]
          have h := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.log (N : ℝ) / 20)
          rw [Real.log_div hlogN_pos.ne' (by norm_num)] at h
          have hlog20 : Real.log 20 ≤ 4 := by
            have hgt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
            have hp : (2.7 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
            rw [← Real.exp_nat_mul] at hp; norm_num at hp
            have := Real.log_le_log (by norm_num) (by linarith : (20 : ℝ) ≤ Real.exp 4)
            rwa [Real.log_exp] at this
          have hlogN100 : 100 ≤ Real.log (N : ℝ) := by linarith [Real.add_one_le_exp (100 : ℝ)]
          linarith only [h, hlog20, hlogN100]
        have hfl1 : 1 ≤ ⌊Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ)))⌋₊ :=
          Nat.le_floor (by push_cast; exact hge1)
        omega
      exact_mod_cast Nat.pow_log_le_self 2 hpos
    have h3 : (2 : ℝ) ^ J = 4 * (2 : ℝ) ^ (Nat.log 2 ⌊Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ)))⌋₊) := by
      rw [hJ_def, pow_add]; ring
    have h4 : (⌊Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ)))⌋₊ : ℝ) ≤
        Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ))) := Nat.floor_le (by positivity)
    linarith
  -- Lower bound log(N^(1/2^(j+1))) ≥ 125!
  have hlog_powD : 125 ≤ Real.log (N : ℝ) / (2 : ℝ) ^ (j + 1) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul : 125 * (2 : ℝ) ^ (j + 1) = 250 * (2 : ℝ) ^ j := by rw [pow_succ]; ring
    rw [hmul]
    have h1 : 250 * (2 : ℝ) ^ j ≤ 100 * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) := by
      have := mul_le_mul_of_nonneg_left h2j_le (by norm_num : (0 : ℝ) ≤ 250)
      linarith [show 250 * (4 * (Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ))))) =
        100 * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) by ring]
    have h2 : 100 * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) ≤ Real.log (N : ℝ) := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith only [hllN_ge100, hlogN_pos]
    linarith
  have hDj_ge16 : 16 ≤ Dj := by
    apply Nat.le_floor
    rw [Real.rpow_def_of_pos hNpos]
    have he3 : (16 : ℝ) ≤ Real.exp 3 := by
      have hgt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hp : (2.7 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
    exact he3.trans (Real.exp_le_exp.mpr (by rw [mul_one_div]; linarith))
  have hDj_le_Yj : Dj ≤ Yj :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N))
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j))))
  have hYj_le_U : Yj ≤ U :=
    hU_def ▸ Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N))
      (by have : (8 : ℝ) ≤ (2 : ℝ) ^ j := by
            have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj3
            linarith [show (2 : ℝ) ^ 3 = 8 by norm_num]
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith))
  have hYj_le_N : Yj ≤ N := by
    have hU_le_N : U ≤ N := hU_def ▸ Nat.floor_le_of_le (by
      simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num : (1 / 4 : ℝ) ≤ 1))
    exact hYj_le_U.trans hU_le_N
  have hlogDj_lb : Real.log (N : ℝ) / (2 : ℝ) ^ (j + 2) ≤ Real.log (Dj : ℝ) := by
    have hD_lb : (N : ℝ) ^ (1 / (2 : ℝ) ^ (j + 1)) / 2 ≤ (Dj : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / (2 : ℝ) ^ (j + 1)))
      have h16 : (16 : ℝ) ≤ (Dj : ℝ) := by exact_mod_cast hDj_ge16
      linarith
    have h1 := Real.log_le_log (by positivity) hD_lb
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hNpos] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_log (by norm_num)
        (Real.exp_one_gt_d9.le.trans' (by norm_num : (2 : ℝ) ≤ 2.7182818283))
      rwa [Real.log_exp] at h
    have hhalf : Real.log (N : ℝ) / (2 : ℝ) ^ (j + 2) = (Real.log (N : ℝ) / (2 : ℝ) ^ (j + 1)) / 2 := by
      rw [pow_succ, div_div]
    have hmul1 : 1 / (2 : ℝ) ^ (j + 1) * Real.log (N : ℝ) = Real.log (N : ℝ) / (2 : ℝ) ^ (j + 1) := by ring
    linarith
  have hlogYj_ge80 : 80 ≤ Real.log (Yj : ℝ) := by
    have h1 : Real.log (Dj : ℝ) ≤ Real.log (Yj : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < Dj)) (by exact_mod_cast hDj_le_Yj)
    have h2 : Real.log (N : ℝ) / (2 : ℝ) ^ (j + 2) ≥ 62 := by
      have hhalf : Real.log (N : ℝ) / (2 : ℝ) ^ (j + 2) = (Real.log (N : ℝ) / (2 : ℝ) ^ (j + 1)) / 2 := by
        rw [pow_succ, div_div]
      linarith
    -- Wait: Yj ≥ N^(1/2^j) / 2, and log(N^(1/2^j)) = 2 * log(N^(1/2^(j+1))) ≥ 250!
    have hY_lb : (N : ℝ) ^ (1 / (2 : ℝ) ^ j) / 2 ≤ (Yj : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / (2 : ℝ) ^ j))
      have h16 : (16 : ℝ) ≤ (Yj : ℝ) := by exact_mod_cast (hDj_ge16.trans hDj_le_Yj)
      linarith
    have h3 := Real.log_le_log (by positivity) hY_lb
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hNpos] at h3
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_log (by norm_num)
        (Real.exp_one_gt_d9.le.trans' (by norm_num : (2 : ℝ) ≤ 2.7182818283))
      rwa [Real.log_exp] at h
    have h250 : 250 ≤ 1 / (2 : ℝ) ^ j * Real.log (N : ℝ) := by
      have : 1 / (2 : ℝ) ^ j * Real.log (N : ℝ) = 2 * (Real.log (N : ℝ) / (2 : ℝ) ^ (j + 1)) := by
        rw [pow_succ]; field_simp
      linarith
    linarith
  set αj : ℝ := 20 / Real.log (Yj : ℝ)
  have hαj0 : 0 ≤ αj := by positivity
  have hαj4 : αj ≤ 1 / 4 := by
    simp only [αj]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hαjY : αj * Real.log (Yj : ℝ) ≤ 20 := by
    simp only [αj]; rw [div_mul_cancel₀ _ (by linarith)]
  have hAlo_ge1 : 1 ≤ (N : ℝ) ^ (1 / 8 : ℝ) / 2 := by
    have h1 : (4 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) :=
      hN12_4.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num))
    linarith
  have hsb := sieved_block_bound hw0 hwB hNeven hN16 hU1 (by omega : 2 ≤ Yj) hYj_le_N
    (by omega : 2 ≤ Dj) hAlo_ge1 hαj0 hαj4 hαjY E hE_sub
    (fun n hn => by
      obtain ⟨hpr_sub, hU_lt, a, b, hab, hcop, ha1, haU, haAlo, haN, haY, hb1, hbD, hbcard⟩ := hE_spec n hn
      exact ⟨hpr_sub, lt_of_le_of_lt (hDj_le_Yj.trans hYj_le_U) hU_lt,
        a, b, hab, hcop, ha1, haU, haAlo, haN, haY, hb1, hbD, hbcard⟩)
  -- Main term bound: (11/5)^(2^(j+1)) * (1/(log Dj)^2) * (N^(1/8)/2)^(-αj) ≤ 1500 * (1/2)^j / (log N)^2!
  have hmain_coeff : (11 / 5 : ℝ) ^ (2 ^ (j + 1)) * (1 / (Real.log (Dj : ℝ)) ^ 2) *
    ((N : ℝ) ^ (1 / 8 : ℝ) / 2) ^ (-αj) ≤ (1500 * (1 / 2 : ℝ) ^ j) / (Real.log (N : ℝ)) ^ 2 := by
    have hinv_sq : 1 / (Real.log (Dj : ℝ)) ^ 2 ≤ (4 : ℝ) ^ (j + 2) / (Real.log (N : ℝ)) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hlogDj_lb 2
      rw [div_pow, ← pow_mul, mul_comm (j + 2) 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
      have h1 := one_div_le_one_div_of_le (by positivity) hsq
      rwa [one_div_div] at h1
    have hpow_11 : (11 / 5 : ℝ) ^ (2 ^ (j + 1)) ≤ Real.exp (2 * (2 : ℝ) ^ j) := by
      have hbase : (11 / 5 : ℝ) ^ 2 ≤ Real.exp 2 := by
        have hgt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have hp : (2.7 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
        rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
      calc (11 / 5 : ℝ) ^ (2 ^ (j + 1)) = ((11 / 5 : ℝ) ^ 2) ^ (2 ^ j) := by
            rw [← pow_mul, pow_succ']
        _ ≤ (Real.exp 2) ^ (2 ^ j) := pow_le_pow_left₀ (by norm_num) hbase _
        _ = Real.exp (2 * (2 : ℝ) ^ j) := by
            rw [← Real.exp_nat_mul]; push_cast; ring_nf
    have hαj_lb : 20 * (2 : ℝ) ^ j / Real.log (N : ℝ) ≤ αj := by
      have hlogYj_le : Real.log (Yj : ℝ) ≤ Real.log (N : ℝ) / (2 : ℝ) ^ j := by
        have hYj_pos : (0 : ℝ) < (Yj : ℝ) := by exact_mod_cast (by omega : 0 < Yj)
        have h1 := Real.log_le_log hYj_pos (Nat.floor_le (by positivity) : (Yj : ℝ) ≤ (N : ℝ) ^ (1 / (2 : ℝ) ^ j))
        rw [Real.log_rpow hNpos] at h1; linarith [show 1 / (2 : ℝ) ^ j * Real.log (N : ℝ) = Real.log (N : ℝ) / (2 : ℝ) ^ j by ring]
      simp only [αj]
      calc 20 * (2 : ℝ) ^ j / Real.log (N : ℝ) = 20 / (Real.log (N : ℝ) / (2 : ℝ) ^ j) := by
            field_simp [hlogN_pos.ne']
        _ ≤ 20 / Real.log (Yj : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) (by linarith) hlogYj_le
    have hrankin_j : ((N : ℝ) ^ (1 / 8 : ℝ) / 2) ^ (-αj) ≤ Real.exp (-(24 / 10 : ℝ) * (2 : ℝ) ^ j) := by
      have hbase : (N : ℝ) ^ (12 / 100 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) / 2 := by
        -- N^(1/200) ≥ 2 since (1/200) log N ≥ (1/200) exp 100 > 1 > log 2!
        have h2_le : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 200 : ℝ) := by
          rw [Real.rpow_def_of_pos hNpos]
          have hlog2_le : Real.log 2 ≤ 1 := by
            have h := Real.log_le_log (by norm_num)
              (Real.exp_one_gt_d9.le.trans' (by norm_num : (2 : ℝ) ≤ 2.7182818283))
            rwa [Real.log_exp] at h
          have h200 : 200 ≤ Real.log (N : ℝ) := by
            have he6 : (200 : ℝ) ≤ Real.exp 6 := by
              have hgt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
              have hp : (2.7 : ℝ) ^ 6 < (Real.exp 1) ^ 6 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
              rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
            linarith [he6.trans (Real.exp_le_exp.mpr (by norm_num : (6 : ℝ) ≤ 100))]
          calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
            _ ≤ Real.exp (Real.log (N : ℝ) * (1 / 200 : ℝ)) :=
                Real.exp_le_exp.mpr (by linarith)
        have hmul : 2 * (N : ℝ) ^ (12 / 100 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
          calc 2 * (N : ℝ) ^ (12 / 100 : ℝ) ≤ (N : ℝ) ^ (1 / 200 : ℝ) * (N : ℝ) ^ (12 / 100 : ℝ) :=
                mul_le_mul_of_nonneg_right h2_le (by positivity)
            _ = (N : ℝ) ^ (1 / 8 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
        linarith
      have h1 : ((N : ℝ) ^ (1 / 8 : ℝ) / 2) ^ (-αj) ≤ ((N : ℝ) ^ (12 / 100 : ℝ)) ^ (-αj) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hbase hαj0)
      have h2 : ((N : ℝ) ^ (12 / 100 : ℝ)) ^ (-αj) ≤ Real.exp (-(24 / 10 : ℝ) * (2 : ℝ) ^ j) := by
        rw [← Real.rpow_mul hNpos.le, Real.rpow_def_of_pos hNpos]
        apply Real.exp_le_exp.mpr
        have hmul := mul_le_mul_of_nonneg_left hαj_lb (by positivity : 0 ≤ (12 / 100 : ℝ) * Real.log (N : ℝ))
        have heq : (12 / 100 : ℝ) * Real.log (N : ℝ) * (20 * (2 : ℝ) ^ j / Real.log (N : ℝ)) =
            (24 / 10 : ℝ) * (2 : ℝ) ^ j := by field_simp [hlogN_pos.ne']; ring
        linarith [show Real.log (N : ℝ) * ((12 / 100 : ℝ) * -αj) = -((12 / 100 : ℝ) * Real.log (N : ℝ) * αj) by ring]
      exact h1.trans h2
    -- Combine: exp((2 - 2.4) * 2^j) * 4^(j+2) = 16 * 4^j * exp(-0.4 * 2^j) ≤ 1500 * (1/2)^j!
    have hexp_decay : Real.exp (2 * (2 : ℝ) ^ j) * Real.exp (-(24 / 10 : ℝ) * (2 : ℝ) ^ j) * (4 : ℝ) ^ (j + 2) ≤
        1500 * (1 / 2 : ℝ) ^ j := by
      rw [← Real.exp_add, show 2 * (2 : ℝ) ^ j + -(24 / 10 : ℝ) * (2 : ℝ) ^ j = -((2 / 5 : ℝ) * (2 : ℝ) ^ j) by ring,
        Real.exp_neg]
      -- Use exp(x) ≥ x^3 / 6 for x = (2/5) * 2^j > 0!
      have hx_pos : 0 < (2 / 5 : ℝ) * (2 : ℝ) ^ j := by positivity
      have hexp_ge : ((2 / 5 : ℝ) * (2 : ℝ) ^ j) ^ 3 / 6 ≤ Real.exp ((2 / 5 : ℝ) * (2 : ℝ) ^ j) := by
        have h := Real.sum_le_exp_of_nonneg hx_pos.le 4
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_zero] at h
        simp only [Nat.factorial] at h; norm_num at h
        have h1 : 0 ≤ ((2 / 5 : ℝ) * (2 : ℝ) ^ j) ^ 2 / 2 := by positivity
        linarith
      have hinv_le : (Real.exp ((2 / 5 : ℝ) * (2 : ℝ) ^ j))⁻¹ ≤
          6 / ((2 / 5 : ℝ) * (2 : ℝ) ^ j) ^ 3 := by
        rw [← one_div]
        have h1 := one_div_le_one_div_of_le (by positivity) hexp_ge
        rwa [one_div_div] at h1
      have hcalc : (6 / ((2 / 5 : ℝ) * (2 : ℝ) ^ j) ^ 3) * (4 : ℝ) ^ (j + 2) =
          1500 * (1 / 2 : ℝ) ^ j := by
        have h4j : (4 : ℝ) ^ (j + 2) = 16 * ((2 : ℝ) ^ j) ^ 2 := by
          rw [pow_add, show (4 : ℝ) ^ 2 = 16 by norm_num, show (4 : ℝ) = 2 ^ 2 by norm_num,
            ← pow_mul, mul_comm 2 j, pow_mul]; ring
        rw [h4j, one_div_pow]
        have h2j_ne : (2 : ℝ) ^ j ≠ 0 := by positivity
        field_simp [h2j_ne]; ring
      calc (Real.exp ((2 / 5 : ℝ) * (2 : ℝ) ^ j))⁻¹ * (4 : ℝ) ^ (j + 2)
          ≤ (6 / ((2 / 5 : ℝ) * (2 : ℝ) ^ j) ^ 3) * (4 : ℝ) ^ (j + 2) :=
            mul_le_mul_of_nonneg_right hinv_le (by positivity)
        _ = 1500 * (1 / 2 : ℝ) ^ j := hcalc
    calc (11 / 5 : ℝ) ^ (2 ^ (j + 1)) * (1 / (Real.log (Dj : ℝ)) ^ 2) *
          ((N : ℝ) ^ (1 / 8 : ℝ) / 2) ^ (-αj)
        ≤ Real.exp (2 * (2 : ℝ) ^ j) * ((4 : ℝ) ^ (j + 2) / (Real.log (N : ℝ)) ^ 2) *
          Real.exp (-(24 / 10 : ℝ) * (2 : ℝ) ^ j) := by
          apply mul_le_mul
          · exact mul_le_mul hpow_11 hinv_sq (by positivity) (by positivity)
          · exact hrankin_j
          · positivity
          · positivity
      _ = (Real.exp (2 * (2 : ℝ) ^ j) * Real.exp (-(24 / 10 : ℝ) * (2 : ℝ) ^ j) * (4 : ℝ) ^ (j + 2)) /
            (Real.log (N : ℝ)) ^ 2 := by ring
      _ ≤ (1500 * (1 / 2 : ℝ) ^ j) / (Real.log (N : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_right hexp_decay (sq_nonneg _)
  -- Error term bound: (11/5)^(2^(j+1)) * Dj^4 * U * (log U + 1)^2 ≤ N^(19/32) * (log N + 1)^2!
  have herr_j : (11 / 5 : ℝ) ^ (2 ^ (j + 1)) * ((Dj : ℝ) ^ 4 * (U : ℝ) * (Real.log (U : ℝ) + 1) ^ 2) ≤
    (N : ℝ) ^ (19 / 32 : ℝ) * (Real.log (N : ℝ) + 1) ^ 2 := by
    have h11_bd : (11 / 5 : ℝ) ^ (2 ^ (j + 1)) ≤ (N : ℝ) ^ (1 / 16 : ℝ) := by
      have h2j1 : (2 : ℝ) ^ (j + 1) ≤ Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by
        have hmul : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ]; ring
        have h1 := mul_le_mul_of_nonneg_left h2j_le (by norm_num : (0 : ℝ) ≤ 2)
        have h2 : 2 * (4 * (Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ))))) =
            (4 / 5 : ℝ) * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) := by ring
        have hpos : 0 ≤ Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by positivity
        linarith
      have hpow_eq : (11 / 5 : ℝ) ^ (2 ^ (j + 1)) =
          Real.exp (Real.log (11 / 5 : ℝ) * (2 : ℝ) ^ (j + 1)) := by
        rw [Real.exp_mul, Real.exp_log (by norm_num), ← Real.rpow_natCast]; push_cast; rfl
      rw [hpow_eq]
      exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h2j1 (Real.log_nonneg (by norm_num)))).trans hdyad_pow
    have hDj4 : (Dj : ℝ) ^ 4 ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
        have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 4 ≤ j + 1 by omega)
        linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
      have hexp : 1 / (2 : ℝ) ^ (j + 1) ≤ 1 / 16 :=
        one_div_le_one_div_of_le (by norm_num) h16
      have hDj_le : (Dj : ℝ) ≤ (N : ℝ) ^ (1 / 16 : ℝ) :=
        (Nat.floor_le (by positivity)).trans
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) hexp)
      calc (Dj : ℝ) ^ 4 ≤ ((N : ℝ) ^ (1 / 16 : ℝ)) ^ 4 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hDj_le 4
        _ = (N : ℝ) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
    have hU_le : (U : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := hU_def ▸ Nat.floor_le (by positivity)
    have hlogU : Real.log (U : ℝ) + 1 ≤ Real.log (N : ℝ) + 1 := by
      have hN14_le : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num : (1 / 4 : ℝ) ≤ 1)
      have hUN : (U : ℝ) ≤ (N : ℝ) := hU_le.trans hN14_le
      linarith [Real.log_le_log (by exact_mod_cast hU1 : (0 : ℝ) < (U : ℝ)) hUN]
    have hpow_tot : (N : ℝ) ^ (1 / 16 : ℝ) * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) ≤
        (N : ℝ) ^ (19 / 32 : ℝ) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    calc (11 / 5 : ℝ) ^ (2 ^ (j + 1)) * ((Dj : ℝ) ^ 4 * (U : ℝ) * (Real.log (U : ℝ) + 1) ^ 2)
        ≤ (N : ℝ) ^ (1 / 16 : ℝ) * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) *
            (Real.log (N : ℝ) + 1) ^ 2) := by
          apply mul_le_mul h11_bd _ (by positivity) (by positivity)
          exact mul_le_mul (mul_le_mul hDj4 hU_le (Nat.cast_nonneg _) (by positivity))
            (pow_le_pow_left₀ (by linarith [Real.log_nonneg (by exact_mod_cast hU1 : (1 : ℝ) ≤ (U : ℝ))]) hlogU 2)
            (by positivity) (by positivity)
      _ = ((N : ℝ) ^ (1 / 16 : ℝ) * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ))) *
            (Real.log (N : ℝ) + 1) ^ 2 := by ring
      _ ≤ (N : ℝ) ^ (19 / 32 : ℝ) * (Real.log (N : ℝ) + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right hpow_tot (by positivity)
  -- Combine main and error terms from hsb!
  rw [← hC_eul_eq, mul_add] at hsb
  have hmain_j : (11 / 5 : ℝ) ^ (2 ^ (j + 1)) * (12 * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) /
    (Real.log (Dj : ℝ)) ^ 2 * ((N : ℝ) ^ (1 / 8 : ℝ) / 2) ^ (-αj) * C_eul *
    Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ))) ≤
    (12 * (1500 * (1 / 2 : ℝ) ^ j) * C_eul) * AlpogeAquilaHingeAux.oddEuler N *
      (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
      Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) := by
    have hpos_fac : 0 ≤ 12 * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) * C_eul *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (AlpogeAquilaHingeAux.oddEuler_pos N).le) hNpos.le) hC_eul_pos.le) (Real.exp_pos _).le
    have hmul := mul_le_mul_of_nonneg_left hmain_coeff hpos_fac
    linarith only [hmul, show (11 / 5 : ℝ) ^ (2 ^ (j + 1)) * (12 * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) /
        (Real.log (Dj : ℝ)) ^ 2 * ((N : ℝ) ^ (1 / 8 : ℝ) / 2) ^ (-αj) * C_eul *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ))) =
        (12 * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) * C_eul *
          Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ))) *
          ((11 / 5 : ℝ) ^ (2 ^ (j + 1)) * (1 / (Real.log (Dj : ℝ)) ^ 2) *
            ((N : ℝ) ^ (1 / 8 : ℝ) / 2) ^ (-αj)) by ring,
      show (12 * (1500 * (1 / 2 : ℝ) ^ j) * C_eul) * AlpogeAquilaHingeAux.oddEuler N *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) =
        (12 * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) * C_eul *
          Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ))) *
          ((1500 * (1 / 2 : ℝ) ^ j) / (Real.log (N : ℝ)) ^ 2) by ring]
  exact hsb.trans (add_le_add hmain_j herr_j)

private lemma henriot_G2b_dyad_bound {w : ℕ → ℝ} (hw0 : ∀ p, 0 ≤ w p)
    {N J : ℕ} {C_rad C_eul : ℝ}
    (hN16 : 16 ≤ N)
    (hJ_def : J = Nat.log 2 ⌊Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ)))⌋₊ + 2)
    (hC_rad : 0 < C_rad) (hC_eul_pos : 0 < C_eul)
    (hlogN_e100 : Real.exp 100 ≤ Real.log (N : ℝ))
    (hsmall_absorb : (C_rad * 10 + 20) * (N : ℝ) ^ (95 / 96 : ℝ) * (Real.log (N : ℝ) + 1) ^ 4 ≤
      (N : ℝ) / Real.log (N : ℝ))
    (E : ℕ → Finset ℕ)
    (hscale : ∀ j ∈ Finset.Icc 3 J,
      ∑ n ∈ E j, radProd w n ≤
        (12 * (1500 * (1 / 2 : ℝ) ^ j) * C_eul) * AlpogeAquilaHingeAux.oddEuler N *
          (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
          Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) +
        (N : ℝ) ^ (19 / 32 : ℝ) * (Real.log (N : ℝ) + 1) ^ 2) :
    ∑ j ∈ Finset.Icc 3 J, ∑ n ∈ E j, radProd w n ≤
      (12 * 3000 * C_eul + 1) * AlpogeAquilaHingeAux.oddEuler N *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith [Real.exp_pos 100]
  have hllN_ge100 : 100 ≤ Real.log (Real.log (N : ℝ)) := by
    have h := Real.log_le_log (Real.exp_pos 100) hlogN_e100
    rwa [Real.log_exp] at h
  have hexp_ge1 : 1 ≤ Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) :=
    Real.one_le_exp (Finset.sum_nonneg fun p _ => div_nonneg (hw0 p) (Nat.cast_nonneg p))
  have hoe_ge1 : 1 ≤ AlpogeAquilaHingeAux.oddEuler N := AlpogeAquilaHingeAux.oddEuler_ge_one N
  have hgeom : ∑ j ∈ Finset.Icc 3 J, (1 / 2 : ℝ) ^ j ≤ 2 := by
    have hsub : Finset.Icc 3 J ⊆ Finset.range (J + 1) := fun j hj =>
      Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).2; omega)
    calc ∑ j ∈ Finset.Icc 3 J, (1 / 2 : ℝ) ^ j
        ≤ ∑ j ∈ Finset.range (J + 1), (1 / 2 : ℝ) ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = (1 - (1 / 2 : ℝ) ^ (J + 1)) / (1 / 2) := by
          rw [geom_sum_eq (by norm_num)]; ring
      _ ≤ 1 / (1 / 2) := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (J + 1) by positivity]
      _ = 2 := by norm_num
  have hcard_J : ((Finset.Icc 3 J).card : ℝ) ≤ Real.log (N : ℝ) + 1 := by
    have h1 : (Finset.Icc 3 J).card ≤ J := by simp
    have hJ_le : (J : ℝ) ≤ Real.log (N : ℝ) + 1 := by
      have hlog_le : Nat.log 2 ⌊Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ)))⌋₊ ≤
          ⌊Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ)))⌋₊ := Nat.log_le_self _ _
      have hfl_le : (⌊Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ)))⌋₊ : ℝ) ≤
          Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ))) := Nat.floor_le (by positivity)
      have hdiv_le : Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ))) ≤ Real.log (N : ℝ) / 1000 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [hllN_ge100, hlogN_pos]
      have hJ_cast : (J : ℝ) ≤ Real.log (N : ℝ) / 1000 + 2 := by
        have : (J : ℝ) = (Nat.log 2 ⌊Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ)))⌋₊ : ℝ) + 2 := by
          rw [hJ_def]; push_cast; rfl
        have hlogR : (Nat.log 2 ⌊Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ)))⌋₊ : ℝ) ≤
            (⌊Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ)))⌋₊ : ℝ) := by exact_mod_cast hlog_le
        linarith
      have hlogN10 : (10 : ℝ) ≤ Real.log (N : ℝ) := by linarith [Real.add_one_le_exp (100 : ℝ)]
      linarith
    exact (by exact_mod_cast h1 : ((Finset.Icc 3 J).card : ℝ) ≤ (J : ℝ)).trans hJ_le
  have herr_dyad : ∑ _j ∈ Finset.Icc 3 J, (N : ℝ) ^ (19 / 32 : ℝ) * (Real.log (N : ℝ) + 1) ^ 2 ≤
      (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hpow : (N : ℝ) ^ (19 / 32 : ℝ) ≤ (N : ℝ) ^ (95 / 96 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    calc ((Finset.Icc 3 J).card : ℝ) * ((N : ℝ) ^ (19 / 32 : ℝ) * (Real.log (N : ℝ) + 1) ^ 2)
        ≤ (Real.log (N : ℝ) + 1) * ((N : ℝ) ^ (95 / 96 : ℝ) * (Real.log (N : ℝ) + 1) ^ 2) :=
          mul_le_mul hcard_J (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity) (by positivity)
      _ = 1 * (N : ℝ) ^ (95 / 96 : ℝ) * (Real.log (N : ℝ) + 1) ^ 3 := by ring
      _ ≤ (C_rad * 10 + 20) * (N : ℝ) ^ (95 / 96 : ℝ) * (Real.log (N : ℝ) + 1) ^ 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
      _ ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hlogN_pos)]
          have h1 := (le_div_iff₀ hlogN_pos).mp hsmall_absorb
          have h2 : (Real.log (N : ℝ) + 1) ^ 3 * (Real.log (N : ℝ)) ^ 2 ≤
              (Real.log (N : ℝ) + 1) ^ 4 * Real.log (N : ℝ) := by
            have hle : Real.log (N : ℝ) ≤ Real.log (N : ℝ) + 1 := by linarith
            have he1 : (Real.log (N : ℝ) + 1) ^ 3 * (Real.log (N : ℝ)) ^ 2 =
                ((Real.log (N : ℝ) + 1) ^ 3 * Real.log (N : ℝ)) * Real.log (N : ℝ) := by ring
            have he2 : (Real.log (N : ℝ) + 1) ^ 4 * Real.log (N : ℝ) =
                ((Real.log (N : ℝ) + 1) ^ 3 * (Real.log (N : ℝ) + 1)) * Real.log (N : ℝ) := by ring
            rw [he1, he2]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) hlogN_pos.le
          have h3 : (C_rad * 10 + 20) * (N : ℝ) ^ (95 / 96 : ℝ) * (Real.log (N : ℝ) + 1) ^ 3 *
              (Real.log (N : ℝ)) ^ 2 ≤
              (C_rad * 10 + 20) * (N : ℝ) ^ (95 / 96 : ℝ) * (Real.log (N : ℝ) + 1) ^ 4 * Real.log (N : ℝ) := by
            rw [mul_assoc _ _ (Real.log (N : ℝ) ^ 2), mul_assoc _ _ (Real.log (N : ℝ))]
            exact mul_le_mul_of_nonneg_left h2 (by positivity)
          linarith only [h1, h3]
  have hmain_dyad : ∑ j ∈ Finset.Icc 3 J,
      (12 * (1500 * (1 / 2 : ℝ) ^ j) * C_eul) * AlpogeAquilaHingeAux.oddEuler N *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) ≤
      (12 * 3000 * C_eul) * AlpogeAquilaHingeAux.oddEuler N *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) := by
    have heq : ∑ j ∈ Finset.Icc 3 J,
        (12 * (1500 * (1 / 2 : ℝ) ^ j) * C_eul) * AlpogeAquilaHingeAux.oddEuler N *
          (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
          Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) =
        (12 * 1500 * C_eul * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
          Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ))) *
        ∑ j ∈ Finset.Icc 3 J, (1 / 2 : ℝ) ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [heq]
    have hpos_fac : 0 ≤ 12 * 1500 * C_eul * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) :=
      mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC_eul_pos.le)
        (AlpogeAquilaHingeAux.oddEuler_pos N).le) hNpos.le) (sq_nonneg _)) (Real.exp_pos _).le
    calc _ ≤ (12 * 1500 * C_eul * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
          Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ))) * 2 :=
          mul_le_mul_of_nonneg_left hgeom hpos_fac
      _ = _ := by ring
  have herr_dyad' : (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤
      1 * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) := by
    have h1 : 1 ≤ AlpogeAquilaHingeAux.oddEuler N *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) :=
      one_le_mul_of_one_le_of_one_le hoe_ge1 hexp_ge1
    have := mul_le_mul_of_nonneg_left h1 (div_nonneg hNpos.le (sq_nonneg (Real.log (N : ℝ))))
    linarith [show (N : ℝ) / (Real.log (N : ℝ)) ^ 2 * (AlpogeAquilaHingeAux.oddEuler N *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ))) =
        1 * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) by ring]
  calc ∑ j ∈ Finset.Icc 3 J, ∑ n ∈ E j, radProd w n
      ≤ ∑ j ∈ Finset.Icc 3 J,
          ((12 * (1500 * (1 / 2 : ℝ) ^ j) * C_eul) * AlpogeAquilaHingeAux.oddEuler N *
            (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
            Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) +
          (N : ℝ) ^ (19 / 32 : ℝ) * (Real.log (N : ℝ) + 1) ^ 2) :=
        Finset.sum_le_sum hscale
    _ = (∑ j ∈ Finset.Icc 3 J,
          (12 * (1500 * (1 / 2 : ℝ) ^ j) * C_eul) * AlpogeAquilaHingeAux.oddEuler N *
            (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
            Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ))) +
        ∑ _j ∈ Finset.Icc 3 J, (N : ℝ) ^ (19 / 32 : ℝ) * (Real.log (N : ℝ) + 1) ^ 2 :=
        Finset.sum_add_distrib
    _ ≤ (12 * 3000 * C_eul) * AlpogeAquilaHingeAux.oddEuler N *
          (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
          Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) +
        1 * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
          Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) :=
        (add_le_add hmain_dyad (herr_dyad.trans herr_dyad'))
    _ = _ := by ring

private lemma henriot_bad_bound {w : ℕ → ℝ} (hw0 : ∀ p, 0 ≤ w p)
    {N U : ℕ} {C_rad : ℝ}
    (hN16 : 16 ≤ N) (hU_def : U = ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊)
    (hC_rad : 0 < C_rad)
    (hlogN_e100 : Real.exp 100 ≤ Real.log (N : ℝ))
    (hsmall_absorb : (C_rad * 10 + 20) * (N : ℝ) ^ (95 / 96 : ℝ) * (Real.log (N : ℝ) + 1) ^ 4 ≤
      (N : ℝ) / Real.log (N : ℝ))
    (hrad_N : ∀ n ∈ Finset.Ico 2 N, radProd w n ≤ C_rad * (N : ℝ) ^ (1 / 32 : ℝ))
    (hΛ_le : ∀ n ∈ Finset.Ico 2 N, ArithmeticFunction.vonMangoldt (N - n) ≤ Real.log (N : ℝ))
    (Bad : Finset ℕ) (hBad_sub' : Bad ⊆ Finset.Ico 2 N)
    (hBad_not : ∀ n ∈ Bad, ¬ (Nat.Prime (N - n) ∧ U < N - n)) :
    ∑ n ∈ Bad, ArithmeticFunction.vonMangoldt (N - n) * radProd w n ≤
      (N : ℝ) / Real.log (N : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith [Real.exp_pos 100]
  let BadPP := Bad.filter (fun n : ℕ => ∃ p e : ℕ, Nat.Prime p ∧ 2 ≤ e ∧ N - n = p ^ e)
  let BadSm := Bad.filter (fun n : ℕ => N - n ≤ U)
  have hBad_sub : ∀ n ∈ Bad, ArithmeticFunction.vonMangoldt (N - n) ≠ 0 → n ∈ BadPP ∪ BadSm := by
    intro n hn hΛ0
    rw [Finset.mem_union]
    have hpp : IsPrimePow (N - n) := by
      by_contra hnot
      exact hΛ0 (by simp [ArithmeticFunction.vonMangoldt_apply, hnot])
    obtain ⟨p, e, hp, he, hpe⟩ := (isPrimePow_nat_iff (N - n)).mp hpp
    by_cases he1 : e = 1
    · subst he1; simp only [pow_one] at hpe
      have hpr : Nat.Prime (N - n) := hpe ▸ hp
      have hnot := hBad_not n hn
      right
      exact Finset.mem_filter.mpr ⟨hn, by by_contra hgt; push Not at hgt; exact hnot ⟨hpr, hgt⟩⟩
    · left
      exact Finset.mem_filter.mpr ⟨hn, p, e, hp, by omega, hpe.symm⟩
  have hcard_PP : (BadPP.card : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (2 * Real.log (N : ℝ) + 1) := by
    have hinj : Set.InjOn (fun n => N - n) BadPP := by
      intro n₁ h1 n₂ h2 heq
      dsimp only at heq
      have h1' := (Finset.mem_Ico.mp (hBad_sub' (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).1)).2
      have h2' := (Finset.mem_Ico.mp (hBad_sub' (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).1)).2
      omega
    have hmaps : Set.MapsTo (fun n => N - n) BadPP
        ((Finset.Icc 1 N).filter (fun m : ℕ => ∃ p e : ℕ, Nat.Prime p ∧ 2 ≤ e ∧ m = p ^ e)) := by
      intro n hn
      obtain ⟨hnB, p, e, hp, he2, hpe⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hn)
      have hnN := (Finset.mem_Ico.mp (hBad_sub' hnB)).2
      rw [Finset.mem_coe]; dsimp only
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le N n⟩, p, e, hp, he2, hpe⟩
    have hle : BadPP.card ≤
        ((Finset.Icc 1 N).filter (fun m : ℕ => ∃ p e : ℕ, Nat.Prime p ∧ 2 ≤ e ∧ m = p ^ e)).card :=
      Finset.card_le_card_of_injOn _ hmaps hinj
    exact (by exact_mod_cast hle : (BadPP.card : ℝ) ≤ _).trans (card_proper_prime_pows_le N (by omega))
  have hcard_Sm : (BadSm.card : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have hinj : Set.InjOn (fun n => N - n) BadSm := by
      intro n₁ h1 n₂ h2 heq
      dsimp only at heq
      have h1' := (Finset.mem_Ico.mp (hBad_sub' (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).1)).2
      have h2' := (Finset.mem_Ico.mp (hBad_sub' (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).1)).2
      omega
    have hmaps : Set.MapsTo (fun n => N - n) BadSm (Finset.Icc 1 U) := by
      intro n hn
      obtain ⟨hnB, hleU⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hn)
      have hnN := (Finset.mem_Ico.mp (hBad_sub' hnB)).2
      rw [Finset.mem_coe]; dsimp only
      exact Finset.mem_Icc.mpr ⟨by omega, hleU⟩
    have hle : BadSm.card ≤ U := (Finset.card_le_card_of_injOn _ hmaps hinj).trans (by simp)
    exact (by exact_mod_cast hle : _ ≤ (U : ℝ)).trans (hU_def ▸ Nat.floor_le (by positivity))
  have hterm_bd : ∀ n ∈ Bad, ArithmeticFunction.vonMangoldt (N - n) * radProd w n ≤
      if n ∈ BadPP ∪ BadSm then Real.log (N : ℝ) * (C_rad * (N : ℝ) ^ (1 / 32 : ℝ)) else 0 := by
    intro n hn
    split_ifs with hmem
    · have hnI := hBad_sub' hn
      exact mul_le_mul (hΛ_le n hnI) (hrad_N n hnI) (radProd_nonneg hw0 n) hlogN_pos.le
    · have h0 : ArithmeticFunction.vonMangoldt (N - n) = 0 := by
        by_contra hne; exact hmem (hBad_sub n hn hne)
      simp [h0]
  have hcard_union : ((BadPP ∪ BadSm).card : ℝ) ≤ 3 * (N : ℝ) ^ (1 / 2 : ℝ) * (Real.log (N : ℝ) + 1) := by
    have h1 : ((BadPP ∪ BadSm).card : ℝ) ≤ (BadPP.card : ℝ) + (BadSm.card : ℝ) := by
      exact_mod_cast Finset.card_union_le BadPP BadSm
    have hN14_le : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    nlinarith only [h1, hcard_PP, hcard_Sm, hN14_le, hlogN_pos]
  have hpow_le : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 32 : ℝ) ≤ (N : ℝ) ^ (95 / 96 : ℝ) := by
    rw [← Real.rpow_add hNpos]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
  have hlog_pow : (Real.log (N : ℝ) + 1) * Real.log (N : ℝ) ≤ (Real.log (N : ℝ) + 1) ^ 4 := by
    have h1 : 1 ≤ Real.log (N : ℝ) + 1 := by linarith
    nlinarith only [hlogN_pos, h1, show (Real.log (N : ℝ) + 1) ^ 2 ≤ (Real.log (N : ℝ) + 1) ^ 4 by
      exact pow_le_pow_right₀ h1 (by norm_num)]
  calc ∑ n ∈ Bad, ArithmeticFunction.vonMangoldt (N - n) * radProd w n
      ≤ ∑ n ∈ Bad, (if n ∈ BadPP ∪ BadSm then Real.log (N : ℝ) * (C_rad * (N : ℝ) ^ (1 / 32 : ℝ)) else 0) :=
        Finset.sum_le_sum hterm_bd
    _ = ((Bad.filter (fun n => n ∈ BadPP ∪ BadSm)).card : ℝ) *
          (Real.log (N : ℝ) * (C_rad * (N : ℝ) ^ (1 / 32 : ℝ))) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((BadPP ∪ BadSm).card : ℝ) * (Real.log (N : ℝ) * (C_rad * (N : ℝ) ^ (1 / 32 : ℝ))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hsub : Bad.filter (fun n => n ∈ BadPP ∪ BadSm) ⊆ BadPP ∪ BadSm := fun x hx => (Finset.mem_filter.mp hx).2
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ (3 * (N : ℝ) ^ (1 / 2 : ℝ) * (Real.log (N : ℝ) + 1)) *
          (Real.log (N : ℝ) * (C_rad * (N : ℝ) ^ (1 / 32 : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard_union (by positivity)
    _ = (3 * C_rad) * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 32 : ℝ)) *
          ((Real.log (N : ℝ) + 1) * Real.log (N : ℝ)) := by ring
    _ ≤ (C_rad * 10 + 20) * (N : ℝ) ^ (95 / 96 : ℝ) * (Real.log (N : ℝ) + 1) ^ 4 := by
        apply mul_le_mul
        · exact mul_le_mul (by linarith) hpow_le (by positivity) (by positivity)
        · exact hlog_pow
        · positivity
        · positivity
    _ ≤ (N : ℝ) / Real.log (N : ℝ) := hsmall_absorb

/-- Main shifted-prime Henriot / Nair-Tenenbaum upper bound:
for any radical-multiplicative weight `0 ≤ w p ≤ 11/5` and any sufficiently large even `N`,
`∑_{2 ≤ n < N} Λ(N - n) * radProd w n ≤ C_H * oddEuler N * (N / log N) * exp(∑_{p ≤ N} w p / p)`. -/
theorem shifted_prime_radProd_upper :
    ∃ (C_H : ℝ) (N₀ : ℕ), 0 < C_H ∧ 16 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N → Even N →
        ∀ (w : ℕ → ℝ), (∀ p, 0 ≤ w p) → (∀ p, w p ≤ 11 / 5) →
          ∑ n ∈ Finset.Ico 2 N, ArithmeticFunction.vonMangoldt (N - n) * radProd w n ≤
            C_H * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / Real.log (N : ℝ) *
              Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) := by
  classical
  obtain ⟨C_rad, hC_rad, hrad_bd⟩ :=
    pow_card_primeFactors_le_rpow (B := (11 / 5 : ℝ)) (δ := (1 / 32 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨C_eul, hC_eul_eq⟩ : ∃ C : ℝ, C = 225 * Real.exp (200 * Real.exp 20 + 20 * Real.exp 40 + 20) := ⟨_, rfl⟩
  have hC_eul_pos : 0 < C_eul := by rw [hC_eul_eq]; positivity
  -- Collect all eventual N-thresholds (independent of w!)
  have hev1 : ∀ᶠ N : ℕ in atTop,
      Real.exp 100 ≤ Real.log (N : ℝ) ∧
      (Real.log (N : ℝ)) ^ 10 ≤ (N : ℝ) ^ (1 / 32 : ℝ) ∧
      4 ≤ (N : ℝ) ^ (1 / 12 : ℝ) := by
    have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h1 := hlog.eventually_ge_atTop (Real.exp 100)
    have h2 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ 10 ≤ x ^ (1 / 32 : ℝ) := by
      have hlo := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 320)
      have hlt := (hlo.bound (by norm_num : (0 : ℝ) < 1)).mono fun x hx => hx
      filter_upwards [hlt, eventually_ge_atTop (2 : ℝ)] with x hx hx2
      have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      rw [Real.norm_of_nonneg hlog0, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at hx
      calc (Real.log x) ^ 10 ≤ (x ^ (1 / 320 : ℝ)) ^ 10 := pow_le_pow_left₀ hlog0 hx 10
        _ = x ^ (1 / 32 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    have h3 : ∀ᶠ x : ℝ in atTop, (4 : ℝ) ≤ x ^ (1 / 12 : ℝ) :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).eventually_ge_atTop 4
    exact h1.and ((tendsto_natCast_atTop_atTop.eventually h2).and (tendsto_natCast_atTop_atTop.eventually h3))
  have hev2 : ∀ᶠ N : ℕ in atTop,
      (C_rad * 10 + 20) * (N : ℝ) ^ (95 / 96 : ℝ) * (Real.log (N : ℝ) + 1) ^ 4 ≤
        (N : ℝ) / Real.log (N : ℝ) := by
    have hlo := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 500)
    have h1 := (hlo.bound (by norm_num : (0 : ℝ) < 1)).mono fun x hx => hx
    have h2 : ∀ᶠ x : ℝ in atTop,
        (C_rad * 10 + 20) * 32 ≤ x ^ (1 / 96 - 5 / 500 : ℝ) :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 96 - 5 / 500)).eventually_ge_atTop _
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (h1.and (h2.and (eventually_ge_atTop (16 : ℝ))))]
      with N ⟨hlog_bd, hpow_bd, hN16⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos 1)
        (Real.exp_one_lt_d9.le.trans ((by norm_num : (2.7182818286 : ℝ) ≤ 16).trans hN16))
      rwa [Real.log_exp] at h
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity), one_mul] at hlog_bd
    have hlog1 : Real.log (N : ℝ) + 1 ≤ 2 * (N : ℝ) ^ (1 / 500 : ℝ) := by linarith
    have hpow5 : (Real.log (N : ℝ) + 1) ^ 4 * Real.log (N : ℝ) ≤ 32 * (N : ℝ) ^ (5 / 500 : ℝ) := by
      have hp4 : (Real.log (N : ℝ) + 1) ^ 4 ≤ 16 * (N : ℝ) ^ (4 / 500 : ℝ) := by
        calc (Real.log (N : ℝ) + 1) ^ 4 ≤ (2 * (N : ℝ) ^ (1 / 500 : ℝ)) ^ 4 :=
              pow_le_pow_left₀ (by linarith) hlog1 4
          _ = 16 * ((N : ℝ) ^ (1 / 500 : ℝ)) ^ 4 := by ring
          _ = 16 * (N : ℝ) ^ (4 / 500 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
      calc (Real.log (N : ℝ) + 1) ^ 4 * Real.log (N : ℝ)
          ≤ (16 * (N : ℝ) ^ (4 / 500 : ℝ)) * (2 * (N : ℝ) ^ (1 / 500 : ℝ)) :=
            mul_le_mul hp4 (by linarith) (by linarith) (by positivity)
        _ = 32 * ((N : ℝ) ^ (4 / 500 : ℝ) * (N : ℝ) ^ (1 / 500 : ℝ)) := by ring
        _ = 32 * (N : ℝ) ^ (5 / 500 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
    rw [le_div_iff₀ (by linarith)]
    calc (C_rad * 10 + 20) * (N : ℝ) ^ (95 / 96 : ℝ) * (Real.log (N : ℝ) + 1) ^ 4 * Real.log (N : ℝ)
        = (C_rad * 10 + 20) * (N : ℝ) ^ (95 / 96 : ℝ) * ((Real.log (N : ℝ) + 1) ^ 4 * Real.log (N : ℝ)) := by ring
      _ ≤ (C_rad * 10 + 20) * (N : ℝ) ^ (95 / 96 : ℝ) * (32 * (N : ℝ) ^ (5 / 500 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow5 (by positivity)
      _ = ((C_rad * 10 + 20) * 32) * ((N : ℝ) ^ (95 / 96 : ℝ) * (N : ℝ) ^ (5 / 500 : ℝ)) := by ring
      _ ≤ (N : ℝ) ^ (1 / 96 - 5 / 500 : ℝ) * ((N : ℝ) ^ (95 / 96 : ℝ) * (N : ℝ) ^ (5 / 500 : ℝ)) :=
          mul_le_mul_of_nonneg_right hpow_bd (by positivity)
      _ = (N : ℝ) := by
          rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
  -- Also eventual bound for Subcase 2b-tiny: C_eul * (log N)^60 * exp(-log N / (100 log log N)) ≤ 1 / (log N)^2
  have hev3 : ∀ᶠ N : ℕ in atTop,
      C_eul * (Real.log (N : ℝ) + 1) ^ 100 *
        Real.exp (-(Real.log (N : ℝ) / (100 * Real.log (Real.log (N : ℝ))))) ≤ 1 := by
    have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hsub : ∀ᶠ u : ℝ in atTop,
        Real.log C_eul + 100 * Real.log (u + 1) ≤ u / (100 * Real.log u) := by
      -- Since (log u)^2 / u → 0, for large u: 100 * log u * (log C_eul + 100 * log(u+1)) ≤ u!
      have hlo := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)
      have h1 := (hlo.bound (by norm_num : (0 : ℝ) < 1)).mono fun u hu => hu
      have h2 : ∀ᶠ u : ℝ in atTop, 100 * (|Real.log C_eul| + 200) ≤ u ^ (1 / 2 : ℝ) :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop _
      filter_upwards [h1, h2, eventually_ge_atTop (16 : ℝ)] with u hu h2u hu16
      have hlogu_pos : 0 < Real.log u := Real.log_pos (by linarith)
      rw [Real.norm_of_nonneg hlogu_pos.le, Real.norm_of_nonneg (by positivity), one_mul] at hu
      have hlogu1 : Real.log (u + 1) ≤ 2 * u ^ (1 / 4 : ℝ) := by
        have h1' : u + 1 ≤ u ^ 2 := by nlinarith
        have h2' : Real.log (u + 1) ≤ 2 * Real.log u := by
          have := Real.log_le_log (by linarith) h1'
          rwa [Real.log_pow] at this
        linarith
      rw [le_div_iff₀ (by positivity)]
      have hmul1 : Real.log C_eul + 100 * Real.log (u + 1) ≤
          (|Real.log C_eul| + 200) * u ^ (1 / 4 : ℝ) := by
        have hu14 : 1 ≤ u ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        have habs : Real.log C_eul ≤ |Real.log C_eul| := le_abs_self _
        have hnn : 0 ≤ |Real.log C_eul| := abs_nonneg _
        nlinarith only [habs, hnn, hu14, hlogu1]
      have hsq : u ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) = u ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add (by linarith)]; norm_num
      have hfull : u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) = u := by
        rw [← Real.rpow_add (by linarith)]; norm_num
      calc (Real.log C_eul + 100 * Real.log (u + 1)) * (100 * Real.log u)
          ≤ ((|Real.log C_eul| + 200) * u ^ (1 / 4 : ℝ)) * (100 * u ^ (1 / 4 : ℝ)) :=
            mul_le_mul hmul1 (mul_le_mul_of_nonneg_left hu (by norm_num)) (by positivity) (by positivity)
        _ = (100 * (|Real.log C_eul| + 200)) * (u ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ)) := by ring
        _ = (100 * (|Real.log C_eul| + 200)) * u ^ (1 / 2 : ℝ) := by rw [hsq]
        _ ≤ u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right h2u (by positivity)
        _ = u := hfull
    filter_upwards [hlog.eventually (hsub.and (eventually_ge_atTop (16 : ℝ)))] with N ⟨hsubN, hlogN16⟩
    dsimp only [Function.comp_apply] at hsubN hlogN16
    have hexp := Real.exp_le_exp.mpr hsubN
    rw [Real.exp_add, Real.exp_log hC_eul_pos, mul_comm (100 : ℝ), Real.exp_mul, Real.exp_log (by linarith),
      show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hexp
    rw [Real.exp_neg]
    calc C_eul * (Real.log (N : ℝ) + 1) ^ 100 *
          (Real.exp (Real.log (N : ℝ) / (100 * Real.log (Real.log (N : ℝ)))))⁻¹
        ≤ Real.exp (Real.log (N : ℝ) / (100 * Real.log (Real.log (N : ℝ)))) *
          (Real.exp (Real.log (N : ℝ) / (100 * Real.log (Real.log (N : ℝ)))))⁻¹ :=
          mul_le_mul_of_nonneg_right hexp (by positivity)
      _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
  -- Also eventual bound for dyadic error term: (11/5)^(log N / log log N) ≤ N^(1/16)
  have hev4 : ∀ᶠ N : ℕ in atTop,
      Real.exp (Real.log (11 / 5 : ℝ) * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)))) ≤
        (N : ℝ) ^ (1 / 16 : ℝ) := by
    have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hll := Real.tendsto_log_atTop.comp hlog
    filter_upwards [hlog.eventually_ge_atTop 2, hll.eventually_ge_atTop (16 * Real.log (11 / 5 : ℝ) + 1)]
      with N hlogN hllN
    dsimp only [Function.comp_apply] at hlogN hllN
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      by_contra h0; push Not at h0
      have hN0 : N = 0 := by exact_mod_cast le_antisymm h0 (Nat.cast_nonneg N)
      subst hN0; simp at hlogN; linarith
    rw [Real.rpow_def_of_pos hNpos]
    apply Real.exp_le_exp.mpr
    have hlog11 : 0 ≤ Real.log (11 / 5 : ℝ) := Real.log_nonneg (by norm_num)
    have hdiv : Real.log (11 / 5 : ℝ) / Real.log (Real.log (N : ℝ)) ≤ 1 / 16 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    calc Real.log (11 / 5 : ℝ) * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)))
        = Real.log (N : ℝ) * (Real.log (11 / 5 : ℝ) / Real.log (Real.log (N : ℝ))) := by ring
      _ ≤ Real.log (N : ℝ) * (1 / 16 : ℝ) := mul_le_mul_of_nonneg_left hdiv (by linarith)
  have hev_all := (hev1.and (hev2.and (hev3.and hev4))).and (eventually_ge_atTop 16)
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨N₀, hN₀⟩ := hev_all
  -- Define explicit absolute constant C_H!
  set C_H : ℝ := 100 + 12 * 169 * (11 / 5 : ℝ) ^ 11 * C_eul + 12 * 3000 * C_eul
  refine ⟨C_H, max N₀ 16, by positivity, le_max_right _ _, ?_⟩
  intro N hN hNeven w hw0 hwB
  obtain ⟨⟨⟨hlogN_e100, hlog10_le, hN12_4⟩, hsmall_absorb, htiny_absorb, hdyad_pow⟩, hN16⟩ :=
    hN₀ N (le_trans (le_max_left _ _) hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by
    have := Real.exp_pos 100; linarith
  have hllN_ge100 : 100 ≤ Real.log (Real.log (N : ℝ)) := by
    have h := Real.log_le_log (Real.exp_pos 100) hlogN_e100
    rwa [Real.log_exp] at h
  have hexp_ge1 : 1 ≤ Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) :=
    Real.one_le_exp (Finset.sum_nonneg fun p _ => div_nonneg (hw0 p) (Nat.cast_nonneg p))
  have hoe_ge1 : 1 ≤ AlpogeAquilaHingeAux.oddEuler N := AlpogeAquilaHingeAux.oddEuler_ge_one N
  have hrad_N : ∀ n ∈ Finset.Ico 2 N, radProd w n ≤ C_rad * (N : ℝ) ^ (1 / 32 : ℝ) := by
    intro n hn
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
    have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).2.le
    calc radProd w n ≤ (11 / 5 : ℝ) ^ n.primeFactors.card := radProd_le_pow_card hw0 hwB n
      _ ≤ C_rad * (n : ℝ) ^ (1 / 32 : ℝ) := hrad_bd n hn1
      _ ≤ C_rad * (N : ℝ) ^ (1 / 32 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg n) hnN (by norm_num)) hC_rad.le
  have hΛ_le : ∀ n ∈ Finset.Ico 2 N, ArithmeticFunction.vonMangoldt (N - n) ≤ Real.log (N : ℝ) := by
    intro n hn
    have hle : N - n ≤ N := Nat.sub_le N n
    calc ArithmeticFunction.vonMangoldt (N - n) ≤ Real.log ((N - n : ℕ) : ℝ) :=
          ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log (N : ℝ) := by
          by_cases h0 : N - n = 0
          · simp [h0]; exact hlogN_pos.le
          · exact Real.log_le_log (by exact_mod_cast (by omega : 0 < N - n)) (by exact_mod_cast hle)
  -- Split Ico 2 N into Bad (N-n not prime, or N-n ≤ U) and Good (N-n prime ∧ U < N-n)
  set U : ℕ := ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊
  set D₀ : ℕ := ⌊(N : ℝ) ^ (1 / 12 : ℝ)⌋₊
  have hD₀4 : 4 ≤ D₀ := Nat.le_floor hN12_4
  have hD₀_le_U : D₀ ≤ U := by
    apply Nat.floor_mono
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
  have hU1 : 1 ≤ U := by omega
  let Good := (Finset.Ico 2 N).filter (fun n : ℕ => Nat.Prime (N - n) ∧ U < N - n)
  let Bad := (Finset.Ico 2 N).filter (fun n : ℕ => ¬ (Nat.Prime (N - n) ∧ U < N - n))
  have hsplit_BG : ∑ n ∈ Finset.Ico 2 N, ArithmeticFunction.vonMangoldt (N - n) * radProd w n =
      (∑ n ∈ Bad, ArithmeticFunction.vonMangoldt (N - n) * radProd w n) +
      (∑ n ∈ Good, ArithmeticFunction.vonMangoldt (N - n) * radProd w n) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm.trans (add_comm _ _)
  have hBad_bd : ∑ n ∈ Bad, ArithmeticFunction.vonMangoldt (N - n) * radProd w n ≤
      (N : ℝ) / Real.log (N : ℝ) :=
    henriot_bad_bound hw0 hN16 rfl hC_rad hlogN_e100 hsmall_absorb hrad_N hΛ_le Bad
      (Finset.filter_subset _ _) (fun n hn => (Finset.mem_filter.mp hn).2)
  -- 2. On Good, Λ(N-n) ≤ log N, so it suffices to bound ∑_{n ∈ Good} radProd w n ≤ (C_H - 1) * oddEuler N * N / (log N)^2 * exp(...)!
  -- For every n ∈ Good, let (a_n, b_n) be given by factor_split n U.
  have hGood_split : ∀ n ∈ Good,
      ∃ a b : ℕ, a * b = n ∧ Nat.Coprime a b ∧ 1 ≤ a ∧ a ≤ U ∧ Nat.Coprime a N ∧ 1 ≤ b ∧ b ≤ n ∧
        (∀ p ∈ a.primeFactors, ∀ q ∈ b.primeFactors, p < q) ∧
        (1 < b → U < a * b.minFac ^ (n.factorization b.minFac)) := by
    intro n hn
    obtain ⟨hnI, hpr_sub, hU_lt⟩ := Finset.mem_filter.mp hn
    have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hnI).1
    have hnN : n < N := (Finset.mem_Ico.mp hnI).2
    obtain ⟨a, b, hab, hcop, ha1, haU, hb1, hbn, hlt, hgt⟩ := factor_split n U hn2 hU1
    have haN : Nat.Coprime a N := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      set p := (Nat.gcd a N).minFac
      have hpr : Nat.Prime p := Nat.minFac_prime hne
      have hpa : p ∣ a := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left a N)
      have hpN : p ∣ N := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right a N)
      have hpn : p ∣ n := hab ▸ dvd_trans hpa (dvd_mul_right a b)
      have hpsub : p ∣ N - n := Nat.dvd_sub hpN hpn
      have heq : p = N - n := (Nat.prime_dvd_prime_iff_eq hpr hpr_sub).mp hpsub
      have hple : p ≤ a := Nat.le_of_dvd (by omega) hpa
      omega
    exact ⟨a, b, hab, hcop, ha1, haU, haN, hb1, hbn, hlt, hgt⟩
  -- Partition Good into 5 pieces:
  -- G0: n ≤ U (covers b = 1)
  -- G1: ∃ (a, b) with b > 1 ∧ D₀ < b.minFac
  -- G2a: ∃ q e, q.Prime ∧ q ≤ D₀ ∧ N^(1/8) < q^e ∧ q^e ∣ n
  -- G2b_tiny: ∃ (a, b) with N^(1/8) / 2 ≤ a ∧ ∀ p ∈ a.primeFactors, p ≤ ⌊(log N)^10⌋₊
  -- G2b_dyad j (3 ≤ j ≤ J): ∃ (a, b) with N^(1/8) / 2 ≤ a ≤ U, P⁺(a) ≤ ⌊N^(1/2^j)⌋₊, ⌊N^(1/2^(j+1))⌋₊ < b.minFac
  set Y₀ : ℕ := ⌊(Real.log (N : ℝ)) ^ 10⌋₊
  have hY₀_ge2 : 2 ≤ Y₀ := by
    apply Nat.le_floor
    have h1 : (2 : ℝ) ≤ Real.log (N : ℝ) := by linarith [Real.add_one_le_exp (100 : ℝ)]
    have h2 : (2 : ℝ) ^ 10 ≤ (Real.log (N : ℝ)) ^ 10 := pow_le_pow_left₀ (by norm_num) h1 10
    push_cast; linarith [show (2 : ℝ) ^ 10 = 1024 by norm_num]
  have hY₀_le_N : Y₀ ≤ N := by
    have h1 : (Real.log (N : ℝ)) ^ 10 ≤ (N : ℝ) :=
      hlog10_le.trans (by simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num : (1 / 32 : ℝ) ≤ 1))
    exact Nat.floor_le_of_le (by exact_mod_cast h1)
  set J : ℕ := Nat.log 2 ⌊Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ)))⌋₊ + 2
  let G0 := Good.filter (fun n : ℕ => n ≤ U)
  let G1 := Good.filter (fun n : ℕ =>
    ∃ a b : ℕ, a * b = n ∧ Nat.Coprime a b ∧ 1 ≤ a ∧ a ≤ U ∧ Nat.Coprime a N ∧
      1 < b ∧ D₀ < b.minFac ∧ b.primeFactors.card ≤ 11)
  let G2a := Good.filter (fun n : ℕ =>
    ∃ q e : ℕ, Nat.Prime q ∧ q ≤ D₀ ∧ (N : ℝ) ^ (1 / 8 : ℝ) < ((q ^ e : ℕ) : ℝ) ∧ q ^ e ∣ n)
  let G2b_tiny := Good.filter (fun n : ℕ =>
    ∃ a b : ℕ, a * b = n ∧ Nat.Coprime a b ∧ 1 ≤ a ∧ a ≤ N ∧ (N : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (a : ℝ) ∧
      (∀ p ∈ a.primeFactors, p ≤ Y₀) ∧ 1 ≤ b)
  let G2b_dyad : ℕ → Finset ℕ := fun j =>
    Good.filter (fun n : ℕ =>
      ∃ a b : ℕ, a * b = n ∧ Nat.Coprime a b ∧ 1 ≤ a ∧ a ≤ U ∧ (N : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (a : ℝ) ∧
        Nat.Coprime a N ∧ (∀ p ∈ a.primeFactors, p ≤ ⌊(N : ℝ) ^ (1 / (2 : ℝ) ^ j)⌋₊) ∧
        1 < b ∧ ⌊(N : ℝ) ^ (1 / (2 : ℝ) ^ (j + 1))⌋₊ < b.minFac ∧ b.primeFactors.card ≤ 2 ^ (j + 1))
  -- Prove Good ⊆ G0 ∪ G1 ∪ G2a ∪ G2b_tiny ∪ (Icc 3 J).biUnion G2b_dyad!
  have hGood_cov : Good ⊆ G0 ∪ G1 ∪ G2a ∪ G2b_tiny ∪ (Finset.Icc 3 J).biUnion G2b_dyad := by
    intro n hn
    obtain ⟨a, b, hab, hcop, ha1, haU, haN, hb1, hbn, hlt, hgt⟩ := hGood_split n hn
    have hnN : n < N := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).2
    by_cases hb_eq1 : b = 1
    · subst hb_eq1; rw [mul_one] at hab
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, hab ▸ haU⟩))))
    · have hb_gt1 : 1 < b := by omega
      by_cases hD0 : D₀ < b.minFac
      · -- Case G1! Check b.primeFactors.card ≤ 11
        have hcard11 : b.primeFactors.card ≤ 11 := by
          by_contra h12; push Not at h12
          have h12' : 12 ≤ b.primeFactors.card := h12
          have hmin_gt : (N : ℝ) ^ (1 / 12 : ℝ) < (b.minFac : ℝ) := by
            have hfl : (N : ℝ) ^ (1 / 12 : ℝ) < (D₀ : ℝ) + 1 := Nat.lt_floor_add_one _
            have hle : (D₀ : ℝ) + 1 ≤ (b.minFac : ℝ) := by exact_mod_cast hD0
            linarith
          have hprod_ge : ((b.minFac : ℝ) ^ b.primeFactors.card) ≤ (b : ℝ) := by
            have h1 : b.minFac ^ b.primeFactors.card ≤ ∏ p ∈ b.primeFactors, p := by
              calc b.minFac ^ b.primeFactors.card = ∏ _p ∈ b.primeFactors, b.minFac := by simp
                _ ≤ ∏ p ∈ b.primeFactors, p := Finset.prod_le_prod' fun p hp =>
                    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le
                      (Nat.dvd_of_mem_primeFactors hp)
            have h2 : (∏ p ∈ b.primeFactors, p) ≤ b := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd b)
            exact_mod_cast h1.trans h2
          have hN_lt : (N : ℝ) < (b : ℝ) := by
            calc (N : ℝ) = ((N : ℝ) ^ (1 / 12 : ℝ)) ^ 12 := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
              _ < (b.minFac : ℝ) ^ 12 := pow_lt_pow_left₀ hmin_gt (by positivity) (by norm_num)
              _ ≤ (b.minFac : ℝ) ^ b.primeFactors.card :=
                  pow_le_pow_right₀ (by exact_mod_cast (Nat.minFac_prime (by omega)).pos) h12'
              _ ≤ (b : ℝ) := hprod_ge
          have : (b : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_le_of_lt hbn hnN
          linarith
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨hn, a, b, hab, hcop, ha1, haU, haN, hb_gt1, hD0, hcard11⟩))))
      · push Not at hD0
        set q := b.minFac
        set e := n.factorization q
        have hq_pr : Nat.Prime q := Nat.minFac_prime (by omega)
        have hq_b : q ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_pr, Nat.minFac_dvd b, by omega⟩
        by_cases hqe_big : (N : ℝ) ^ (1 / 8 : ℝ) < ((q ^ e : ℕ) : ℝ)
        · -- Case G2a!
          have hqe_dvd : q ^ e ∣ n := Nat.ordProj_dvd n q
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hn, q, e, hq_pr, hD0, hqe_big, hqe_dvd⟩)))
        · push Not at hqe_big
          -- Now a > N^(1/8) / 2!
          have ha_lb : (N : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (a : ℝ) := by
            have hU_gt : (N : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ (U : ℝ) + 1 := by
              have := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 4 : ℝ))
              linarith [Real.rpow_nonneg hNpos.le (1 / 4 : ℝ)]
            have haqe : (U : ℝ) + 1 ≤ (a : ℝ) * ((q ^ e : ℕ) : ℝ) := by
              exact_mod_cast hgt hb_gt1
            have h1 : (N : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ (a : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) :=
              (hU_gt.trans haqe).trans (mul_le_mul_of_nonneg_left hqe_big (Nat.cast_nonneg a))
            have hsplit4 : (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) := by
              rw [← Real.rpow_add hNpos]; norm_num
            rw [hsplit4] at h1
            have hpos8 : 0 < (N : ℝ) ^ (1 / 8 : ℝ) := by positivity
            nlinarith only [h1, hpos8]
          have ha_lt_q : ∀ p ∈ a.primeFactors, p ≤ q := fun p hp => (hlt p hp q hq_b).le
          by_cases hq_tiny : q ≤ Y₀
          · -- Case G2b_tiny!
            have haN_le : a ≤ N := haU.trans (Nat.floor_le_of_le (by
              simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num : (1 / 4 : ℝ) ≤ 1)))
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hn, a, b, hab, hcop, ha1, haN_le, ha_lb,
                fun p hp => (ha_lt_q p hp).trans hq_tiny, hb1⟩))
          · push Not at hq_tiny
            -- Case G2b_dyad j! Find j ∈ [3, J] with N^(1/2^(j+1)) < q ≤ N^(1/2^j)!
            have hq_le_8 : (q : ℝ) ≤ (N : ℝ) ^ (1 / (2 : ℝ) ^ 3) := by
              have h1 : (q : ℝ) ≤ (N : ℝ) ^ (1 / 12 : ℝ) :=
                (by exact_mod_cast hD0 : (q : ℝ) ≤ (D₀ : ℝ)).trans (Nat.floor_le (by positivity))
              exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num))
            have hq_gt_J : (N : ℝ) ^ (1 / (2 : ℝ) ^ (J + 1)) < (q : ℝ) := by
              have hlog_div_pos : 0 < Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ))) := by positivity
              have h2J : Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ))) < (2 : ℝ) ^ (J + 1) := by
                have hfl : Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ))) <
                    (⌊Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ)))⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
                have hpow : ⌊Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ)))⌋₊ <
                    2 ^ (Nat.log 2 ⌊Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ)))⌋₊ + 1) :=
                  Nat.lt_pow_succ_log_self (by norm_num) _
                have hpowR : (⌊Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ)))⌋₊ : ℝ) + 1 ≤
                    (2 : ℝ) ^ (Nat.log 2 ⌊Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ)))⌋₊ + 1) := by
                  exact_mod_cast hpow
                have hmono : (2 : ℝ) ^ (Nat.log 2 ⌊Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ)))⌋₊ + 1) ≤
                    (2 : ℝ) ^ (J + 1) :=
                  pow_le_pow_right₀ (by norm_num) (by dsimp only [J]; omega)
                linarith
              have hexp_lt : (N : ℝ) ^ (1 / (2 : ℝ) ^ (J + 1)) < (Real.log (N : ℝ)) ^ 10 := by
                rw [Real.rpow_def_of_pos hNpos]
                have hlog_eq : (Real.log (N : ℝ)) ^ 10 = Real.exp (10 * Real.log (Real.log (N : ℝ))) := by
                  rw [mul_comm, Real.exp_mul, Real.exp_log hlogN_pos,
                    show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
                rw [hlog_eq]
                apply Real.exp_lt_exp.mpr
                have hmul := (div_lt_iff₀ (by positivity : 0 < 10 * Real.log (Real.log (N : ℝ)))).mp h2J
                rw [mul_one_div, div_lt_iff₀ (by positivity)]
                linarith
              have hq_ge : (Real.log (N : ℝ)) ^ 10 < (q : ℝ) := by
                have hfl : (Real.log (N : ℝ)) ^ 10 < (Y₀ : ℝ) + 1 := Nat.lt_floor_add_one _
                have hle : (Y₀ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hq_tiny
                linarith
              linarith
            have hJ3 : 3 ≤ J := by
              have hge2 : 2 ≤ ⌊Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ)))⌋₊ := by
                apply Nat.le_floor
                push_cast
                rw [le_div_iff₀ (by positivity)]
                have h := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.log (N : ℝ) / 40)
                rw [Real.log_div hlogN_pos.ne' (by norm_num)] at h
                have hlog40 : Real.log 40 ≤ 4 := by
                  have hgt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
                  have hp : (2.7 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
                  rw [← Real.exp_nat_mul] at hp; norm_num at hp
                  have := Real.log_le_log (by norm_num) (by linarith : (40 : ℝ) ≤ Real.exp 4)
                  rwa [Real.log_exp] at this
                have hlogN200 : 200 ≤ Real.log (N : ℝ) := by
                  have hgt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
                  have hp : (2.7 : ℝ) ^ 6 < (Real.exp 1) ^ 6 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
                  rw [← Real.exp_nat_mul] at hp; norm_num at hp
                  linarith [(by linarith : (200 : ℝ) ≤ Real.exp 6).trans (Real.exp_le_exp.mpr (by norm_num : (6 : ℝ) ≤ 100))]
                linarith only [h, hlog40, hlogN200]
              have hlog1 : 1 ≤ Nat.log 2 ⌊Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ)))⌋₊ :=
                (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by simpa using hge2)
              dsimp only [J]; omega
            have hex_j : ∃ j ∈ Finset.Icc 3 J,
                (N : ℝ) ^ (1 / (2 : ℝ) ^ (j + 1)) < (q : ℝ) ∧ (q : ℝ) ≤ (N : ℝ) ^ (1 / (2 : ℝ) ^ j) := by
              have hex' : ∃ j, 3 ≤ j ∧ (N : ℝ) ^ (1 / (2 : ℝ) ^ (j + 1)) < (q : ℝ) :=
                ⟨J, hJ3, hq_gt_J⟩
              set j := Nat.find hex'
              have hj_spec := Nat.find_spec hex'
              have hj_le_J : j ≤ J := Nat.find_min' hex' ⟨hJ3, hq_gt_J⟩
              have hj_ub : (q : ℝ) ≤ (N : ℝ) ^ (1 / (2 : ℝ) ^ j) := by
                by_cases hj3 : j = 3
                · rw [hj3]; exact hq_le_8
                · by_contra hgt; push Not at hgt
                  have hlt_j : j - 1 < j := by omega
                  have hprev : 3 ≤ j - 1 ∧ (N : ℝ) ^ (1 / (2 : ℝ) ^ (j - 1 + 1)) < (q : ℝ) :=
                    ⟨by omega, by rwa [show j - 1 + 1 = j by omega]⟩
                  exact Nat.find_min hex' hlt_j hprev
              exact ⟨j, Finset.mem_Icc.mpr ⟨hj_spec.1, hj_le_J⟩, hj_spec.2, hj_ub⟩
            obtain ⟨j, hjI, hq_lo, hq_hi⟩ := hex_j
            have hq_gt_fl : ⌊(N : ℝ) ^ (1 / (2 : ℝ) ^ (j + 1))⌋₊ < q := by
              have h1 : (⌊(N : ℝ) ^ (1 / (2 : ℝ) ^ (j + 1))⌋₊ : ℝ) ≤ (N : ℝ) ^ (1 / (2 : ℝ) ^ (j + 1)) :=
                Nat.floor_le (by positivity)
              exact_mod_cast lt_of_le_of_lt h1 hq_lo
            have ha_le_fl : ∀ p ∈ a.primeFactors, p ≤ ⌊(N : ℝ) ^ (1 / (2 : ℝ) ^ j)⌋₊ := by
              intro p hp
              exact Nat.le_floor ((by exact_mod_cast ha_lt_q p hp : (p : ℝ) ≤ (q : ℝ)).trans hq_hi)
            have hcard_b : b.primeFactors.card ≤ 2 ^ (j + 1) := by
              by_contra hgt; push Not at hgt
              have hprod_ge : ((q : ℝ) ^ b.primeFactors.card) ≤ (b : ℝ) := by
                have h1 : q ^ b.primeFactors.card ≤ ∏ p ∈ b.primeFactors, p := by
                  calc q ^ b.primeFactors.card = ∏ _p ∈ b.primeFactors, q := by simp
                    _ ≤ ∏ p ∈ b.primeFactors, p := Finset.prod_le_prod' fun p hp =>
                        Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le
                          (Nat.dvd_of_mem_primeFactors hp)
                have h2 : (∏ p ∈ b.primeFactors, p) ≤ b := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd b)
                exact_mod_cast h1.trans h2
              have hN_lt : (N : ℝ) < (b : ℝ) := by
                calc (N : ℝ) = ((N : ℝ) ^ (1 / (2 : ℝ) ^ (j + 1))) ^ (2 ^ (j + 1)) := by
                      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
                      push_cast; rw [one_div_mul_cancel (by positivity), Real.rpow_one]
                  _ < (q : ℝ) ^ (2 ^ (j + 1)) :=
                      pow_lt_pow_left₀ hq_lo (by positivity) (by positivity)
                  _ ≤ (q : ℝ) ^ b.primeFactors.card :=
                      pow_le_pow_right₀ (by exact_mod_cast hq_pr.pos) hgt.le
                  _ ≤ (b : ℝ) := hprod_ge
              have : (b : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_le_of_lt hbn hnN
              linarith
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hjI,
              Finset.mem_filter.mpr ⟨hn, a, b, hab, hcop, ha1, haU, ha_lb, haN, ha_le_fl,
                hb_gt1, hq_gt_fl, hcard_b⟩⟩)
  -- Now bound each of the 5 pieces on Good!
  -- Piece G0: n ≤ U ≤ N^(1/4)
  have hG0_bd : ∑ n ∈ G0, radProd w n ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    have hcard : (G0.card : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      have hsub : G0 ⊆ Finset.Icc 1 U := fun n hn => by
        obtain ⟨hnG, hnU⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hnG).1).1; omega, hnU⟩
      have hle : G0.card ≤ U := (Finset.card_le_card hsub).trans (by simp)
      exact (by exact_mod_cast hle : _ ≤ (U : ℝ)).trans (Nat.floor_le (by positivity))
    have hpow : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 32 : ℝ) ≤ (N : ℝ) ^ (95 / 96 : ℝ) := by
      rw [← Real.rpow_add hNpos]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    calc ∑ n ∈ G0, radProd w n
        ≤ ∑ _n ∈ G0, C_rad * (N : ℝ) ^ (1 / 32 : ℝ) :=
          Finset.sum_le_sum fun n hn => hrad_N n (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
      _ = (G0.card : ℝ) * (C_rad * (N : ℝ) ^ (1 / 32 : ℝ)) := by simp
      _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (C_rad * (N : ℝ) ^ (1 / 32 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = C_rad * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 32 : ℝ)) := by ring
      _ ≤ (C_rad * 10 + 20) * (N : ℝ) ^ (95 / 96 : ℝ) * (Real.log (N : ℝ) + 1) ^ 3 := by
          have h1 : 1 ≤ (Real.log (N : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
          have h2 : C_rad * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 32 : ℝ)) ≤
              (C_rad * 10 + 20) * (N : ℝ) ^ (95 / 96 : ℝ) :=
            mul_le_mul (by linarith) hpow (by positivity) (by positivity)
          exact h2.trans (le_mul_of_one_le_right (by positivity) h1)
      _ ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hlogN_pos)]
          have h1 := (le_div_iff₀ hlogN_pos).mp hsmall_absorb
          have h2 : (Real.log (N : ℝ) + 1) ^ 3 * (Real.log (N : ℝ)) ^ 2 ≤
              (Real.log (N : ℝ) + 1) ^ 4 * Real.log (N : ℝ) := by
            have hle : Real.log (N : ℝ) ≤ Real.log (N : ℝ) + 1 := by linarith
            have : (Real.log (N : ℝ) + 1) ^ 3 * (Real.log (N : ℝ)) ^ 2 =
                ((Real.log (N : ℝ) + 1) ^ 3 * Real.log (N : ℝ)) * Real.log (N : ℝ) := by ring
            rw [this]
            have : (Real.log (N : ℝ) + 1) ^ 4 * Real.log (N : ℝ) =
                ((Real.log (N : ℝ) + 1) ^ 3 * (Real.log (N : ℝ) + 1)) * Real.log (N : ℝ) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) hlogN_pos.le
          have h3 : (C_rad * 10 + 20) * (N : ℝ) ^ (95 / 96 : ℝ) * (Real.log (N : ℝ) + 1) ^ 3 *
              (Real.log (N : ℝ)) ^ 2 ≤
              (C_rad * 10 + 20) * (N : ℝ) ^ (95 / 96 : ℝ) * (Real.log (N : ℝ) + 1) ^ 4 * Real.log (N : ℝ) := by
            rw [mul_assoc _ _ (Real.log (N : ℝ) ^ 2), mul_assoc _ _ (Real.log (N : ℝ))]
            exact mul_le_mul_of_nonneg_left h2 (by positivity)
          linarith only [h1, h3]
  -- Piece G2a: card ≤ N^(23/24), each ≤ C_rad * N^(1/32), product ≤ C_rad * N^(95/96) ≤ N / (log N)^2!
  have hG2a_bd : ∑ n ∈ G2a, radProd w n ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    have hsub : G2a ⊆ (Finset.Ico 2 N).filter (fun n : ℕ =>
        ∃ q e : ℕ, Nat.Prime q ∧ q ≤ D₀ ∧ (N : ℝ) ^ (1 / 8 : ℝ) < ((q ^ e : ℕ) : ℝ) ∧ q ^ e ∣ n) := by
      intro n hn
      obtain ⟨hnG, hrest⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hnG).1, hrest⟩
    have hcard : (G2a.card : ℝ) ≤ (N : ℝ) ^ (23 / 24 : ℝ) :=
      (by exact_mod_cast Finset.card_le_card hsub : (G2a.card : ℝ) ≤ _).trans (card_high_prime_pow_mult_le N hN16)
    have hpow : (N : ℝ) ^ (23 / 24 : ℝ) * (N : ℝ) ^ (1 / 32 : ℝ) = (N : ℝ) ^ (95 / 96 : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    calc ∑ n ∈ G2a, radProd w n
        ≤ ∑ _n ∈ G2a, C_rad * (N : ℝ) ^ (1 / 32 : ℝ) :=
          Finset.sum_le_sum fun n hn => hrad_N n (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
      _ = (G2a.card : ℝ) * (C_rad * (N : ℝ) ^ (1 / 32 : ℝ)) := by simp
      _ ≤ (N : ℝ) ^ (23 / 24 : ℝ) * (C_rad * (N : ℝ) ^ (1 / 32 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = C_rad * (N : ℝ) ^ (95 / 96 : ℝ) := by rw [← hpow]; ring
      _ ≤ (C_rad * 10 + 20) * (N : ℝ) ^ (95 / 96 : ℝ) * (Real.log (N : ℝ) + 1) ^ 3 := by
          have h1 : 1 ≤ (Real.log (N : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
          exact (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans
            (le_mul_of_one_le_right (by positivity) h1)
      _ ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hlogN_pos)]
          have h1 := (le_div_iff₀ hlogN_pos).mp hsmall_absorb
          have h2 : (Real.log (N : ℝ) + 1) ^ 3 * (Real.log (N : ℝ)) ^ 2 ≤
              (Real.log (N : ℝ) + 1) ^ 4 * Real.log (N : ℝ) := by
            have hle : Real.log (N : ℝ) ≤ Real.log (N : ℝ) + 1 := by linarith
            have he1 : (Real.log (N : ℝ) + 1) ^ 3 * (Real.log (N : ℝ)) ^ 2 =
                ((Real.log (N : ℝ) + 1) ^ 3 * Real.log (N : ℝ)) * Real.log (N : ℝ) := by ring
            have he2 : (Real.log (N : ℝ) + 1) ^ 4 * Real.log (N : ℝ) =
                ((Real.log (N : ℝ) + 1) ^ 3 * (Real.log (N : ℝ) + 1)) * Real.log (N : ℝ) := by ring
            rw [he1, he2]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) hlogN_pos.le
          have h3 : (C_rad * 10 + 20) * (N : ℝ) ^ (95 / 96 : ℝ) * (Real.log (N : ℝ) + 1) ^ 3 *
              (Real.log (N : ℝ)) ^ 2 ≤
              (C_rad * 10 + 20) * (N : ℝ) ^ (95 / 96 : ℝ) * (Real.log (N : ℝ) + 1) ^ 4 * Real.log (N : ℝ) := by
            rw [mul_assoc _ _ (Real.log (N : ℝ) ^ 2), mul_assoc _ _ (Real.log (N : ℝ))]
            exact mul_le_mul_of_nonneg_left h2 (by positivity)
          linarith only [h1, h3]
  have hG1_bd : ∑ n ∈ G1, radProd w n ≤
      (12 * 169 * (11 / 5 : ℝ) ^ 11 * C_eul + 1) * AlpogeAquilaHingeAux.oddEuler N *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) :=
    henriot_G1_bound hw0 hwB hNeven hN16 hU1 hD₀4 hD₀_le_U rfl rfl hC_rad hC_eul_eq hC_eul_pos
      hlogN_e100 hsmall_absorb G1
      (fun n hn => (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1)
      (fun n hn => by
        obtain ⟨hnG, hrest⟩ := Finset.mem_filter.mp hn
        obtain ⟨_, hpr, hU_lt⟩ := Finset.mem_filter.mp hnG
        exact ⟨hpr, hU_lt, hrest⟩)
  have hG2b_tiny_bd : ∑ n ∈ G2b_tiny, radProd w n ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 :=
    henriot_G2b_tiny_bound hw0 hwB hN16 hY₀_ge2 rfl hC_eul_eq hC_eul_pos hlogN_e100 htiny_absorb G2b_tiny
      (fun n hn => (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1)
      (fun n hn => (Finset.mem_filter.mp hn).2)
  have hG2b_dyad_bd : ∑ j ∈ Finset.Icc 3 J, ∑ n ∈ G2b_dyad j, radProd w n ≤
      (12 * 3000 * C_eul + 1) * AlpogeAquilaHingeAux.oddEuler N *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) :=
    henriot_G2b_dyad_bound hw0 hN16 rfl hC_rad hC_eul_pos hlogN_e100 hsmall_absorb G2b_dyad
      (fun j hj => henriot_G2b_dyad_scale_bound hw0 hwB hNeven hN16 hU1 rfl rfl hC_eul_eq hC_eul_pos
        hlogN_e100 hN12_4 hdyad_pow hj (G2b_dyad j)
        (fun n hn => (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1)
        (fun n hn => by
          obtain ⟨hnG, hrest⟩ := Finset.mem_filter.mp hn
          obtain ⟨_, hpr, hU_lt⟩ := Finset.mem_filter.mp hnG
          exact ⟨hpr, hU_lt, hrest⟩))
  -- Combine all 5 pieces of Good!
  have hGood_rad : ∑ n ∈ Good, radProd w n ≤
      (5 + 12 * 169 * (11 / 5 : ℝ) ^ 11 * C_eul + 12 * 3000 * C_eul) *
        AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) := by
    have hnn : ∀ n, 0 ≤ radProd w n := fun n => radProd_nonneg hw0 n
    have hsum_union_le : ∀ (A B : Finset ℕ),
        ∑ n ∈ A ∪ B, radProd w n ≤ (∑ n ∈ A, radProd w n) + ∑ n ∈ B, radProd w n := fun A B => by
      have := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := radProd w)
      have h0 : 0 ≤ ∑ n ∈ A ∩ B, radProd w n := Finset.sum_nonneg fun n _ => hnn n
      linarith
    have hbiUnion_le : ∀ S : Finset ℕ,
        ∑ n ∈ S.biUnion G2b_dyad, radProd w n ≤ ∑ j ∈ S, ∑ n ∈ G2b_dyad j, radProd w n := by
      intro S
      refine Finset.induction_on S (by simp) fun j s hjs ih => ?_
      rw [Finset.biUnion_insert, Finset.sum_insert hjs]
      exact (hsum_union_le _ _).trans (add_le_add le_rfl ih)
    have hcov_le : ∑ n ∈ Good, radProd w n ≤
        (∑ n ∈ G0, radProd w n) + (∑ n ∈ G1, radProd w n) + (∑ n ∈ G2a, radProd w n) +
        (∑ n ∈ G2b_tiny, radProd w n) + ∑ j ∈ Finset.Icc 3 J, ∑ n ∈ G2b_dyad j, radProd w n := by
      calc ∑ n ∈ Good, radProd w n
          ≤ ∑ n ∈ G0 ∪ G1 ∪ G2a ∪ G2b_tiny ∪ (Finset.Icc 3 J).biUnion G2b_dyad, radProd w n :=
            Finset.sum_le_sum_of_subset_of_nonneg hGood_cov (fun n _ _ => hnn n)
        _ ≤ (∑ n ∈ G0 ∪ G1 ∪ G2a ∪ G2b_tiny, radProd w n) +
              ∑ n ∈ (Finset.Icc 3 J).biUnion G2b_dyad, radProd w n := hsum_union_le _ _
        _ ≤ ((∑ n ∈ G0 ∪ G1 ∪ G2a, radProd w n) + ∑ n ∈ G2b_tiny, radProd w n) +
              ∑ j ∈ Finset.Icc 3 J, ∑ n ∈ G2b_dyad j, radProd w n :=
            (add_le_add (hsum_union_le _ _) (hbiUnion_le _))
        _ ≤ (((∑ n ∈ G0 ∪ G1, radProd w n) + ∑ n ∈ G2a, radProd w n) + ∑ n ∈ G2b_tiny, radProd w n) +
              ∑ j ∈ Finset.Icc 3 J, ∑ n ∈ G2b_dyad j, radProd w n :=
            (add_le_add (add_le_add (hsum_union_le _ _) le_rfl) le_rfl)
        _ ≤ ((((∑ n ∈ G0, radProd w n) + ∑ n ∈ G1, radProd w n) + ∑ n ∈ G2a, radProd w n) +
              ∑ n ∈ G2b_tiny, radProd w n) +
              ∑ j ∈ Finset.Icc 3 J, ∑ n ∈ G2b_dyad j, radProd w n :=
            (add_le_add (add_le_add (add_le_add (hsum_union_le _ _) le_rfl) le_rfl) le_rfl)
    have hunit : (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤
        AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
          Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) := by
      have h1 : 1 ≤ AlpogeAquilaHingeAux.oddEuler N *
          Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) :=
        one_le_mul_of_one_le_of_one_le hoe_ge1 hexp_ge1
      have := mul_le_mul_of_nonneg_left h1 (div_nonneg hNpos.le (sq_nonneg (Real.log (N : ℝ))))
      linarith [show (N : ℝ) / (Real.log (N : ℝ)) ^ 2 * (AlpogeAquilaHingeAux.oddEuler N *
          Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ))) =
          AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
          Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) by ring]
    have hsum_bd := add_le_add (add_le_add (add_le_add (add_le_add
      (hG0_bd.trans hunit) hG1_bd) (hG2a_bd.trans hunit)) (hG2b_tiny_bd.trans hunit)) hG2b_dyad_bd
    have hrhs : (AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
          Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) +
        (12 * 169 * (11 / 5 : ℝ) ^ 11 * C_eul + 1) * AlpogeAquilaHingeAux.oddEuler N *
          (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
          Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) +
        AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
          Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) +
        AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
          Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) +
        (12 * 3000 * C_eul + 1) * AlpogeAquilaHingeAux.oddEuler N *
          (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
          Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ))) =
        (5 + 12 * 169 * (11 / 5 : ℝ) ^ 11 * C_eul + 12 * 3000 * C_eul) *
          AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
          Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) := by ring
    linarith only [hcov_le, hsum_bd, hrhs]
  -- Finally combine Bad and Good!
  have hGood_bd : ∑ n ∈ Good, ArithmeticFunction.vonMangoldt (N - n) * radProd w n ≤
      (5 + 12 * 169 * (11 / 5 : ℝ) ^ 11 * C_eul + 12 * 3000 * C_eul) *
        AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / Real.log (N : ℝ) *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) := by
    calc ∑ n ∈ Good, ArithmeticFunction.vonMangoldt (N - n) * radProd w n
        ≤ ∑ n ∈ Good, Real.log (N : ℝ) * radProd w n :=
          Finset.sum_le_sum fun n hn =>
            mul_le_mul_of_nonneg_right (hΛ_le n (Finset.mem_filter.mp hn).1) (radProd_nonneg hw0 n)
      _ = Real.log (N : ℝ) * ∑ n ∈ Good, radProd w n := (Finset.mul_sum _ _ _).symm
      _ ≤ Real.log (N : ℝ) * ((5 + 12 * 169 * (11 / 5 : ℝ) ^ 11 * C_eul + 12 * 3000 * C_eul) *
            AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
            Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ))) :=
          mul_le_mul_of_nonneg_left hGood_rad hlogN_pos.le
      _ = _ := by field_simp [hlogN_pos.ne']
  have hBad_bd' : ∑ n ∈ Bad, ArithmeticFunction.vonMangoldt (N - n) * radProd w n ≤
      1 * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / Real.log (N : ℝ) *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) := by
    have h1 : 1 ≤ AlpogeAquilaHingeAux.oddEuler N *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) :=
      one_le_mul_of_one_le_of_one_le hoe_ge1 hexp_ge1
    have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hNpos.le hlogN_pos.le)
    linarith [hBad_bd, show (N : ℝ) / Real.log (N : ℝ) * (AlpogeAquilaHingeAux.oddEuler N *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ))) =
        1 * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / Real.log (N : ℝ) *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) by ring]
  have htot := add_le_add hBad_bd' hGood_bd
  have hpos_unit : 0 ≤ AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / Real.log (N : ℝ) *
      Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) :=
    mul_nonneg (div_nonneg (mul_nonneg (AlpogeAquilaHingeAux.oddEuler_pos N).le hNpos.le) hlogN_pos.le)
      (Real.exp_pos _).le
  have hC_le : 1 + (5 + 12 * 169 * (11 / 5 : ℝ) ^ 11 * C_eul + 12 * 3000 * C_eul) ≤ C_H := by
    dsimp only [C_H]; linarith
  have hfinal := mul_le_mul_of_nonneg_right hC_le hpos_unit
  rw [hsplit_BG]
  linarith [show (1 + (5 + 12 * 169 * (11 / 5 : ℝ) ^ 11 * C_eul + 12 * 3000 * C_eul)) *
      (AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / Real.log (N : ℝ) *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ))) =
      1 * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / Real.log (N : ℝ) *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) +
      (5 + 12 * 169 * (11 / 5 : ℝ) ^ 11 * C_eul + 12 * 3000 * C_eul) *
        AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / Real.log (N : ℝ) *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) by ring,
    show C_H * (AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / Real.log (N : ℝ) *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ))) =
      C_H * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / Real.log (N : ℝ) *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) by ring]

end

end AlpogeAquilaSmoothTail
