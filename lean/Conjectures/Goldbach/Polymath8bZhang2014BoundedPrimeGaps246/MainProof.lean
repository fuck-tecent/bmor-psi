import Conjectures.Goldbach.Polymath8bZhang2014BoundedPrimeGaps246.TupleH50
import Conjectures.Goldbach.Polymath8bZhang2014BoundedPrimeGaps246.SieveQ1
import Conjectures.Goldbach.Polymath8bZhang2014BoundedPrimeGaps246.SieveQ2B
import Conjectures.Goldbach.Polymath8bZhang2014BoundedPrimeGaps246.IrwinHallC
import Conjectures.Goldbach.Polymath8bZhang2014BoundedPrimeGaps246.NatOffsum

namespace Polymath246
noncomputable section

open Finset BigOperators

/-!
Main asymptotic assembly proving DHL[50, 2] and bounded prime gaps <= 246
under DirichletLZerosOnLine, with zero placeholders.
-/

/-- Elementary asymptotic domination: M * (log X)^E <= X^alpha for all sufficiently large X. -/
private lemma main_exists_X_poly_log_le (M : ℝ) (α : ℝ) (hα : 0 < α) (E : ℕ) :
    ∃ X0 : ℕ, 100 ≤ X0 ∧ ∀ X : ℕ, X0 ≤ X → M * (Real.log (X : ℝ)) ^ E ≤ (X : ℝ) ^ α := by
  set t : ℝ := α / (2 * ((E + 1 : ℕ) : ℝ))
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  set B : ℝ := max 1 (|M| * (1 / t) ^ E)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  obtain ⟨N0, hN0⟩ := exists_nat_gt (B ^ (2 / α))
  refine ⟨max N0 100, le_max_right _ _, fun X hX => ?_⟩
  have hX100 : 100 ≤ X := le_trans (le_max_right _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  have hlog_le : Real.log (X : ℝ) ≤ (1 / t) * (X : ℝ) ^ t := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos t)
    rw [Real.log_rpow hX_pos] at h1
    have h2 : t * Real.log (X : ℝ) ≤ (X : ℝ) ^ t := by linarith only [h1]
    have hm := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr ht_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul, ← one_div] at hm
    exact hm
  have hpow_le : (Real.log (X : ℝ)) ^ E ≤ (1 / t) ^ E * (X : ℝ) ^ (α / 2) := by
    have h1 := pow_le_pow_left₀ hlogX_nn hlog_le E
    rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ t) E, ← Real.rpow_mul hX_pos.le] at h1
    have hEt : t * (E : ℝ) ≤ α / 2 := by
      dsimp only [t]
      have hE_le : (E : ℝ) ≤ ((E + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ E
      have hE1_pos : (0 : ℝ) < ((E + 1 : ℕ) : ℝ) := by positivity
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hE_le, hα]
    have hrp : (X : ℝ) ^ (t * (E : ℝ)) ≤ (X : ℝ) ^ (α / 2) :=
      Real.rpow_le_rpow_of_exponent_le hX1 hEt
    exact h1.trans (mul_le_mul_of_nonneg_left hrp (by positivity))
  have hB_le_X : B ≤ (X : ℝ) ^ (α / 2) := by
    have hN_le : B ^ (2 / α) ≤ (X : ℝ) :=
      le_trans hN0.le (by exact_mod_cast le_trans (le_max_left _ _) hX)
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hB_pos.le _) hN_le (show 0 ≤ α / 2 by positivity)
    rw [← Real.rpow_mul hB_pos.le] at h1
    have hmul : (2 / α) * (α / 2) = 1 := by field_simp [hα.ne']
    rwa [hmul, Real.rpow_one] at h1
  have hM_le : M * (Real.log (X : ℝ)) ^ E ≤ |M| * (Real.log (X : ℝ)) ^ E :=
    mul_le_mul_of_nonneg_right (le_abs_self M) (pow_nonneg hlogX_nn E)
  have hstep : |M| * (Real.log (X : ℝ)) ^ E ≤ (X : ℝ) ^ (α / 2) * (X : ℝ) ^ (α / 2) := by
    have h1 := mul_le_mul_of_nonneg_left hpow_le (abs_nonneg M)
    have h2 : |M| * ((1 / t) ^ E * (X : ℝ) ^ (α / 2)) = (|M| * (1 / t) ^ E) * (X : ℝ) ^ (α / 2) := by ring
    rw [h2] at h1
    have h3 : |M| * (1 / t) ^ E ≤ (X : ℝ) ^ (α / 2) := (le_max_right _ _).trans hB_le_X
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hX_pos.le _))
  rw [← Real.rpow_add hX_pos, show α / 2 + α / 2 = α by ring] at hstep
  exact hM_le.trans hstep

/-- Elementary numerical bounds for (1 - 10^-8)^50 and (1 + 10^-8)^49. -/
private lemma main_eta0_pow_bounds :
    (999999 / 1000000 : ℝ) ≤ (1 - (1 / 100000000 : ℝ)) ^ 50 ∧
    (1 + (1 / 100000000 : ℝ)) ^ 49 ≤ (1000001 / 1000000 : ℝ) := by
  constructor
  · have hbern : ∀ n : ℕ, 1 - (n : ℝ) * (1 / 100000000 : ℝ) ≤ (1 - (1 / 100000000 : ℝ)) ^ n := by
      intro n
      induction n with
      | zero => norm_num
      | succ n ih =>
        rw [pow_succ, Nat.cast_succ]
        have h1 : (0 : ℝ) ≤ 1 - (1 / 100000000 : ℝ) := by norm_num
        have h2 := mul_le_mul_of_nonneg_right ih h1
        have h3 : (0 : ℝ) ≤ (n : ℝ) * ((1 / 100000000 : ℝ) * (1 / 100000000 : ℝ)) := by positivity
        nlinarith only [h2, h3]
    have h50 := hbern 50
    have hnum : (999999 / 1000000 : ℝ) ≤ 1 - (50 : ℕ) * (1 / 100000000 : ℝ) := by norm_num
    linarith only [h50, hnum]
  · have hexp_each : (1 + (1 / 100000000 : ℝ)) ^ 49 ≤ Real.exp (49 / 100000000 : ℝ) := by
      have h1 : (1 + (1 / 100000000 : ℝ)) ≤ Real.exp (1 / 100000000 : ℝ) := by
        linarith [Real.add_one_le_exp (1 / 100000000 : ℝ)]
      have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 + 1 / 100000000) h1 49
      rw [← Real.exp_nat_mul] at h2
      have heq : (49 : ℕ) * (1 / 100000000 : ℝ) = 49 / 100000000 := by norm_num
      rwa [heq] at h2
    have hexp_ub : Real.exp (49 / 100000000 : ℝ) ≤ 1000001 / 1000000 := by
      have hneg := Real.add_one_le_exp (-(49 / 100000000 : ℝ))
      have hpos : (0 : ℝ) < Real.exp (49 / 100000000 : ℝ) := Real.exp_pos _
      have hm := mul_le_mul_of_nonneg_right hneg hpos.le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
      linarith only [hm]
    exact hexp_each.trans hexp_ub

/-- Main-term comparison: given the asymptotic inequalities at a single scale (X, R, W),
the main term beats the S1 + S2 combined error by a strictly positive margin. -/
private lemma main_term_gap {Den Num Dsqf D49 logR log3X L : ℝ}
    (hDen : 0 < Den) (hRatio : (4001 / 1000 : ℝ) * Den < Num)
    (hlogR_pos : 0 < logR) (hlog3X_pos : 0 < log3X)
    (hL_pos : 0 < L)
    (hlogR_lo : (1 / 4 - 2 / 1000000 : ℝ) * log3X ≤ logR)
    (hlogR_hi : logR ≤ (1 / 4 : ℝ) * log3X)
    (hD50 : (999997 / 1000000 : ℝ) * Num * L ^ 50 ≤ Dsqf)
    (hD49 : D49 ≤ (1000002 / 1000000 : ℝ) * Den * L ^ 49) :
    (1 / 5000 : ℝ) * Num * log3X * L ^ 50 ≤
      (8 * logR - log3X) * Dsqf - 16 * logR * L * D49 -
      (1 / 1000000 : ℝ) * Num * (logR + log3X) * L ^ 50 := by
  have hNum : 0 < Num := by linarith only [hDen, hRatio]
  have hL50 : 0 < L ^ 50 := pow_pos hL_pos 50
  have hcoeff_pos : 0 ≤ 8 * logR - log3X := by linarith only [hlogR_lo, hlog3X_pos]
  have h1 : (999984 / 1000000 : ℝ) * log3X ≤ 8 * logR - log3X := by linarith only [hlogR_lo]
  have h2 : (999984 / 1000000 : ℝ) * log3X * ((999997 / 1000000 : ℝ) * Num * L ^ 50) ≤
      (8 * logR - log3X) * Dsqf := by
    have ha := mul_le_mul_of_nonneg_left hD50 hcoeff_pos
    have hb := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (999997 / 1000000 : ℝ) * Num * L ^ 50)
    exact hb.trans ha
  have h3' : 16 * logR * L * D49 ≤
      4 * (1000002 / 1000000 : ℝ) * (1000 / 4001 : ℝ) * Num * log3X * L ^ 50 := by
    have hDen_le : Den ≤ (1000 / 4001 : ℝ) * Num := by linarith only [hRatio]
    have ha : 16 * logR * L * D49 ≤ 16 * logR * L * ((1000002 / 1000000 : ℝ) * Den * L ^ 49) :=
      mul_le_mul_of_nonneg_left hD49 (by positivity)
    have hb : 16 * logR * L * ((1000002 / 1000000 : ℝ) * Den * L ^ 49) =
        (16 * logR) * ((1000002 / 1000000 : ℝ) * Den * L ^ 50) := by
      have : L * L ^ 49 = L ^ 50 := by rw [← pow_succ']
      calc
        16 * logR * L * ((1000002 / 1000000 : ℝ) * Den * L ^ 49) =
            (16 * logR) * ((1000002 / 1000000 : ℝ) * Den * (L * L ^ 49)) := by ring
        _ = (16 * logR) * ((1000002 / 1000000 : ℝ) * Den * L ^ 50) := by rw [this]
    have hc : (16 * logR) * ((1000002 / 1000000 : ℝ) * Den * L ^ 50) ≤
        (4 * log3X) * ((1000002 / 1000000 : ℝ) * ((1000 / 4001 : ℝ) * Num) * L ^ 50) := by
      refine mul_le_mul (by linarith only [hlogR_hi]) ?_ (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hDen_le (by norm_num : (0 : ℝ) ≤ 1000002 / 1000000)) hL50.le
    calc
      16 * logR * L * D49 ≤ (4 * log3X) * ((1000002 / 1000000 : ℝ) * ((1000 / 4001 : ℝ) * Num) * L ^ 50) :=
        (ha.trans_eq hb).trans hc
      _ = 4 * (1000002 / 1000000 : ℝ) * (1000 / 4001 : ℝ) * Num * log3X * L ^ 50 := by ring
  have h4 : (1 / 1000000 : ℝ) * Num * (logR + log3X) * L ^ 50 ≤
      (5 / 4000000 : ℝ) * Num * log3X * L ^ 50 := by
    have hsum : logR + log3X ≤ (5 / 4 : ℝ) * log3X := by linarith only [hlogR_hi]
    have hm := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (1 / 1000000 : ℝ) * Num)
    have hm2 := mul_le_mul_of_nonneg_right hm hL50.le
    calc
      (1 / 1000000 : ℝ) * Num * (logR + log3X) * L ^ 50
          ≤ (1 / 1000000 : ℝ) * Num * ((5 / 4 : ℝ) * log3X) * L ^ 50 := hm2
      _ = (5 / 4000000 : ℝ) * Num * log3X * L ^ 50 := by ring
  have hconst : (1 / 5000 : ℝ) ≤
      (999984 / 1000000 : ℝ) * (999997 / 1000000 : ℝ) -
      4 * (1000002 / 1000000 : ℝ) * (1000 / 4001 : ℝ) -
      (5 / 4000000 : ℝ) := by norm_num
  have hscale : (1 / 5000 : ℝ) * (Num * log3X * L ^ 50) ≤
      ((999984 / 1000000 : ℝ) * (999997 / 1000000 : ℝ) -
        4 * (1000002 / 1000000 : ℝ) * (1000 / 4001 : ℝ) -
        (5 / 4000000 : ℝ)) * (Num * log3X * L ^ 50) :=
    mul_le_mul_of_nonneg_right hconst (by positivity)
  have h2' : (999984 / 1000000 : ℝ) * (999997 / 1000000 : ℝ) * (Num * log3X * L ^ 50) ≤
      (8 * logR - log3X) * Dsqf := by
    have hre : (999984 / 1000000 : ℝ) * (999997 / 1000000 : ℝ) * (Num * log3X * L ^ 50) =
        (999984 / 1000000 : ℝ) * log3X * ((999997 / 1000000 : ℝ) * Num * L ^ 50) := by ring
    linarith only [h2, hre]
  have h3'' : 16 * logR * L * D49 ≤
      (4 * (1000002 / 1000000 : ℝ) * (1000 / 4001 : ℝ)) * (Num * log3X * L ^ 50) := by
    have hre : (4 * (1000002 / 1000000 : ℝ) * (1000 / 4001 : ℝ)) * (Num * log3X * L ^ 50) =
        4 * (1000002 / 1000000 : ℝ) * (1000 / 4001 : ℝ) * Num * log3X * L ^ 50 := by ring
    linarith only [h3', hre]
  have h4' : (1 / 1000000 : ℝ) * Num * (logR + log3X) * L ^ 50 ≤
      (5 / 4000000 : ℝ) * (Num * log3X * L ^ 50) := by
    have hre : (5 / 4000000 : ℝ) * (Num * log3X * L ^ 50) =
        (5 / 4000000 : ℝ) * Num * log3X * L ^ 50 := by ring
    linarith only [h4, hre]
  have hre0 : (1 / 5000 : ℝ) * Num * log3X * L ^ 50 = (1 / 5000 : ℝ) * (Num * log3X * L ^ 50) := by ring
  linarith only [hscale, h2', h3'', h4', hre0]

/-- Extract an integer n in A with at least 2 primes in n + H from sum_m S2^(m) > S1. -/
private lemma main_extract_two_primes (A : Finset ℕ) (w : ℕ → ℝ) (hw_nn : ∀ n ∈ A, 0 ≤ w n)
    (H : Finset ℕ) (h : Fin 50 → ℕ)
    (hinj : Function.Injective h)
    (hh_mem : ∀ i : Fin 50, h i ∈ H)
    (hstrict : (∑ n ∈ A, w n) <
      ∑ m : Fin 50, ∑ n ∈ A.filter (fun n => (n + h m).Prime), w n) :
    ∃ n ∈ A, 2 ≤ ((H.filter (fun x : ℕ => (n + x).Prime)).card) := by
  have hswap : (∑ m : Fin 50, ∑ n ∈ A.filter (fun n => (n + h m).Prime), w n) =
      ∑ n ∈ A, w n * (((Finset.univ : Finset (Fin 50)).filter (fun m => (n + h m).Prime)).card : ℝ) := by
    have h1 : ∀ m : Fin 50, (∑ n ∈ A.filter (fun n => (n + h m).Prime), w n) =
        ∑ n ∈ A, if (n + h m).Prime then w n else 0 := fun m => by
      rw [Finset.sum_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hswap] at hstrict
  have hdiff_pos : 0 < ∑ n ∈ A, w n *
      ((((Finset.univ : Finset (Fin 50)).filter (fun m => (n + h m).Prime)).card : ℝ) - 1) := by
    have hre : (∑ n ∈ A, w n *
        ((((Finset.univ : Finset (Fin 50)).filter (fun m => (n + h m).Prime)).card : ℝ) - 1)) =
        (∑ n ∈ A, w n * (((Finset.univ : Finset (Fin 50)).filter (fun m => (n + h m).Prime)).card : ℝ)) -
        (∑ n ∈ A, w n) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => by ring
    linarith only [hstrict, hre]
  have hex : ∃ n ∈ A, 0 < w n *
      ((((Finset.univ : Finset (Fin 50)).filter (fun m => (n + h m).Prime)).card : ℝ) - 1) := by
    by_contra hall
    push Not at hall
    have hle : (∑ n ∈ A, w n *
        ((((Finset.univ : Finset (Fin 50)).filter (fun m => (n + h m).Prime)).card : ℝ) - 1)) ≤ 0 :=
      Finset.sum_nonpos hall
    linarith only [hdiff_pos, hle]
  obtain ⟨n, hnA, hn_pos⟩ := hex
  have hcard_fin : 2 ≤ ((Finset.univ : Finset (Fin 50)).filter (fun m => (n + h m).Prime)).card := by
    by_contra hlt
    have hle1 : ((Finset.univ : Finset (Fin 50)).filter (fun m => (n + h m).Prime)).card ≤ 1 := by omega
    have hle1R : (((Finset.univ : Finset (Fin 50)).filter (fun m => (n + h m).Prime)).card : ℝ) ≤ 1 := by
      exact_mod_cast hle1
    have hprod_le : w n *
        ((((Finset.univ : Finset (Fin 50)).filter (fun m => (n + h m).Prime)).card : ℝ) - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hw_nn n hnA) (by linarith only [hle1R])
    linarith only [hn_pos, hprod_le]
  have hsub : (((Finset.univ : Finset (Fin 50)).filter (fun m => (n + h m).Prime)).image h) ⊆
      H.filter (fun x => (n + x).Prime) := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨hh_mem m, (mem_filter.mp hm).2⟩
  have hcard_img : (((Finset.univ : Finset (Fin 50)).filter (fun m => (n + h m).Prime)).image h).card =
      ((Finset.univ : Finset (Fin 50)).filter (fun m => (n + h m).Prime)).card :=
    Finset.card_image_of_injective _ hinj
  exact ⟨n, hnA, hcard_fin.trans (hcard_img ▸ Finset.card_le_card hsub)⟩

/-- Combine S1, S2, Dsqf49, Dsqf50, and error bounds at a fixed valid scale (D, X, R) to produce n. -/
private lemma main_combine_at_scale
    {D X R v0 : ℕ} {H : Finset ℕ} {h : Fin 50 → ℕ}
    {Den Num C1 C2 E1 E2 : ℝ}
    (hinj : Function.Injective h) (hh_mem : ∀ i : Fin 50, h i ∈ H)
    (hX3 : 3 ≤ X) (hR2 : 2 ≤ R)
    (hDen_pos : 0 < Den) (hRatio : (4001 / 1000 : ℝ) * Den < Num)
    (hC1_pos : 0 < C1) (hC2_pos : 0 < C2) (hD_pos : (0 : ℝ) < (D : ℝ))
    (hC1_le : (C1 / (D : ℝ)) * (2 : ℝ) ^ 50 ≤ (1 / 1000000 : ℝ) * Num)
    (hC2_le : 50 * (C2 / (D : ℝ)) * (8 * (2 : ℝ) ^ 50 + 16 * (2 : ℝ) ^ 49) ≤ (1 / 1000000 : ℝ) * Num)
    (hlogR_lo : (1 / 4 - 2 / 1000000 : ℝ) * Real.log (3 * (X : ℝ)) ≤ Real.log (R : ℝ))
    (hlogR_hi : Real.log (R : ℝ) ≤ (1 / 4 : ℝ) * Real.log (3 * (X : ℝ)))
    (hL_ge1 : 1 ≤ (((TZPS.primorial D).totient : ℝ) / (TZPS.primorial D : ℝ)) * Real.log (R : ℝ))
    (hsqf_le : TZPS.sqfHarmonic (TZPS.primorial D) (Rplus R) ≤
      2 * ((((TZPS.primorial D).totient : ℝ) / (TZPS.primorial D : ℝ)) * Real.log (R : ℝ)))
    (hD49_at : (∑ m : Fin 50, Dsqf49 R (TZPS.primorial D) m) ≤
      (1000002 / 1000000 : ℝ) * Den *
        ((((TZPS.primorial D).totient : ℝ) / (TZPS.primorial D : ℝ)) * Real.log (R : ℝ)) ^ 49)
    (hD50_at : (999997 / 1000000 : ℝ) * Num *
        ((((TZPS.primorial D).totient : ℝ) / (TZPS.primorial D : ℝ)) * Real.log (R : ℝ)) ^ 50 ≤
      TZPS.D_sqf 50 (Rplus R) (TZPS.primorial D) (yWeight R (TZPS.primorial D)))
    (hE1_le : Real.log (3 * (X : ℝ)) * E1 ≤
      (1 / 3 : ℝ) * ((1 / 5000 : ℝ) * Num / (TZPS.primorial D : ℝ)) * (X : ℝ) * Real.log (3 * (X : ℝ)) *
        ((((TZPS.primorial D).totient : ℝ) / (TZPS.primorial D : ℝ)) * Real.log (R : ℝ)) ^ 50)
    (hE2_le : 50 * E2 ≤
      (1 / 3 : ℝ) * ((1 / 5000 : ℝ) * Num / (TZPS.primorial D : ℝ)) * (X : ℝ) * Real.log (3 * (X : ℝ)) *
        ((((TZPS.primorial D).totient : ℝ) / (TZPS.primorial D : ℝ)) * Real.log (R : ℝ)) ^ 50)
    (hS1_at : (∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % TZPS.primorial D = v0 % TZPS.primorial D),
        (∑ d ∈ TZPS.SqfTupleBox 50 (Rplus R) (TZPS.primorial D),
          if ∀ i : Fin 50, d i ∣ n + h i then lamWeight R (TZPS.primorial D) d else 0) ^ 2) ≤
      ((X : ℝ) / (TZPS.primorial D : ℝ)) *
        (TZPS.D_sqf 50 (Rplus R) (TZPS.primorial D) (yWeight R (TZPS.primorial D)) +
          (C1 / (D : ℝ)) * (TZPS.sqfHarmonic (TZPS.primorial D) (Rplus R)) ^ 50) + E1)
    (hS2_at : ∀ m : Fin 50,
      ((X : ℝ) / ((TZPS.primorial D).totient : ℝ)) *
        (2 * (4 * ((((TZPS.primorial D).totient : ℝ) / (TZPS.primorial D : ℝ)) * Real.log (R : ℝ))) *
          (∑ a ∈ TminusM R (TZPS.primorial D) m,
            Yminus R (TZPS.primorial D) m (yWeight R (TZPS.primorial D)) a * GStep m (tOf R a) /
              (∏ i : Fin 50, ((a i).totient : ℝ))) -
          (4 * ((((TZPS.primorial D).totient : ℝ) / (TZPS.primorial D : ℝ)) * Real.log (R : ℝ))) ^ 2 *
            Dsqf49 R (TZPS.primorial D) m -
          (C2 / (D : ℝ)) *
            (2 * (4 * ((((TZPS.primorial D).totient : ℝ) / (TZPS.primorial D : ℝ)) * Real.log (R : ℝ))) *
              (TZPS.sqfHarmonic (TZPS.primorial D) (Rplus R)) ^ 50 +
              (4 * ((((TZPS.primorial D).totient : ℝ) / (TZPS.primorial D : ℝ)) * Real.log (R : ℝ))) ^ 2 *
              (TZPS.sqfHarmonic (TZPS.primorial D) (Rplus R)) ^ 49)) - E2 ≤
      Real.log (3 * (X : ℝ)) *
        ∑ n ∈ ((Finset.Icc X (2 * X)).filter (fun n => n % TZPS.primorial D = v0 % TZPS.primorial D)).filter
            (fun n => (n + h m).Prime),
          (∑ d ∈ TZPS.SqfTupleBox 50 (Rplus R) (TZPS.primorial D),
            if ∀ i : Fin 50, d i ∣ n + h i then lamWeight R (TZPS.primorial D) d else 0) ^ 2) :
    ∃ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % TZPS.primorial D = v0 % TZPS.primorial D),
      2 ≤ ((H.filter (fun x : ℕ => (n + x).Prime)).card) := by
  set W : ℕ := TZPS.primorial D
  have hW_pos : 1 ≤ W := TZPS.primorial_pos D
  have hW_R_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW_pos
  have hphiW_pos : (0 : ℝ) < (W.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW_pos
  set cW : ℝ := (W.totient : ℝ) / (W : ℝ)
  have hcW_pos : 0 < cW := div_pos hphiW_pos hW_R_pos
  set L : ℝ := cW * Real.log (R : ℝ)
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hlog3X_pos : 0 < Real.log (3 * (X : ℝ)) := Real.log_pos (by
    have hX3R : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
    linarith only [hX3R])
  have hNum_pos : 0 < Num := by linarith only [hDen_pos, hRatio]
  set c_main : ℝ := (1 / 5000 : ℝ) * Num / (W : ℝ)
  have hc_main_pos : 0 < c_main := by dsimp only [c_main]; positivity
  set α : ℝ := 4 * L
  set A : Finset ℕ := (Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W)
  let w : ℕ → ℝ := fun n =>
    (∑ d ∈ TZPS.SqfTupleBox 50 (Rplus R) W,
      if ∀ i : Fin 50, d i ∣ n + h i then lamWeight R W d else 0) ^ 2
  have hw_nn : ∀ n ∈ A, 0 ≤ w n := fun _ _ => sq_nonneg _
  have hsqf_nn : 0 ≤ TZPS.sqfHarmonic W (Rplus R) := Finset.sum_nonneg fun _ _ => by positivity
  have hS2_sum := Finset.sum_le_sum fun m (_ : m ∈ (Finset.univ : Finset (Fin 50))) => hS2_at m
  have hS2_lhs :
      (∑ m : Fin 50,
        (((X : ℝ) / (W.totient : ℝ)) *
          (2 * α * (∑ a ∈ TminusM R W m,
              Yminus R W m (yWeight R W) a * GStep m (tOf R a) / (∏ i : Fin 50, ((a i).totient : ℝ))) -
            α ^ 2 * Dsqf49 R W m -
            (C2 / (D : ℝ)) *
              (2 * α * (TZPS.sqfHarmonic W (Rplus R)) ^ 50 +
                α ^ 2 * (TZPS.sqfHarmonic W (Rplus R)) ^ 49)) - E2)) =
      ((X : ℝ) / (W.totient : ℝ)) *
        (2 * α * TZPS.D_sqf 50 (Rplus R) W (yWeight R W) -
          α ^ 2 * (∑ m : Fin 50, Dsqf49 R W m) -
          50 * (C2 / (D : ℝ)) *
            (2 * α * (TZPS.sqfHarmonic W (Rplus R)) ^ 50 +
              α ^ 2 * (TZPS.sqfHarmonic W (Rplus R)) ^ 49)) - 50 * E2 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, discrete_adjoint_identity hR2 hW_pos]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [hS2_lhs, ← Finset.mul_sum] at hS2_sum
  have hgap := main_term_gap hDen_pos hRatio hlogR_pos hlog3X_pos hL_pos hlogR_lo hlogR_hi hD50_at hD49_at
  have hXW_ratio : (X : ℝ) / (W.totient : ℝ) = ((X : ℝ) / (W : ℝ)) / cW := by
    dsimp only [cW]; field_simp [hW_R_pos.ne', hphiW_pos.ne']
  have hC1_term : (C1 / (D : ℝ)) * (TZPS.sqfHarmonic W (Rplus R)) ^ 50 ≤
      (1 / 1000000 : ℝ) * Num * L ^ 50 := by
    have hp : (TZPS.sqfHarmonic W (Rplus R)) ^ 50 ≤ (2 : ℝ) ^ 50 * L ^ 50 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hsqf_nn hsqf_le 50
    have hm := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ C1 / (D : ℝ))
    have hm2 := mul_le_mul_of_nonneg_right hC1_le (pow_nonneg hL_pos.le 50)
    have hre : (C1 / (D : ℝ)) * ((2 : ℝ) ^ 50 * L ^ 50) = ((C1 / (D : ℝ)) * (2 : ℝ) ^ 50) * L ^ 50 := by ring
    linarith only [hm, hm2, hre]
  have hC2_term : (1 / cW) * (50 * (C2 / (D : ℝ)) *
      (2 * α * (TZPS.sqfHarmonic W (Rplus R)) ^ 50 + α ^ 2 * (TZPS.sqfHarmonic W (Rplus R)) ^ 49)) ≤
      (1 / 1000000 : ℝ) * Num * Real.log (R : ℝ) * L ^ 50 := by
    have hp50 : (TZPS.sqfHarmonic W (Rplus R)) ^ 50 ≤ (2 : ℝ) ^ 50 * L ^ 50 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hsqf_nn hsqf_le 50
    have hp49 : (TZPS.sqfHarmonic W (Rplus R)) ^ 49 ≤ (2 : ℝ) ^ 49 * L ^ 49 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hsqf_nn hsqf_le 49
    have hinner : 2 * α * (TZPS.sqfHarmonic W (Rplus R)) ^ 50 + α ^ 2 * (TZPS.sqfHarmonic W (Rplus R)) ^ 49 ≤
        (8 * (2 : ℝ) ^ 50 + 16 * (2 : ℝ) ^ 49) * L ^ 51 := by
      have ha : 2 * α * (TZPS.sqfHarmonic W (Rplus R)) ^ 50 ≤ 2 * (4 * L) * ((2 : ℝ) ^ 50 * L ^ 50) :=
        mul_le_mul_of_nonneg_left hp50 (by positivity)
      have hb : α ^ 2 * (TZPS.sqfHarmonic W (Rplus R)) ^ 49 ≤ (4 * L) ^ 2 * ((2 : ℝ) ^ 49 * L ^ 49) :=
        mul_le_mul_of_nonneg_left hp49 (by positivity)
      have hre : 2 * (4 * L) * ((2 : ℝ) ^ 50 * L ^ 50) + (4 * L) ^ 2 * ((2 : ℝ) ^ 49 * L ^ 49) =
          (8 * (2 : ℝ) ^ 50 + 16 * (2 : ℝ) ^ 49) * L ^ 51 := by ring
      linarith only [ha, hb, hre]
    have h1 := mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ (1 / cW) * (50 * (C2 / (D : ℝ))))
    have hre2 : (1 / cW) * (50 * (C2 / (D : ℝ))) * ((8 * (2 : ℝ) ^ 50 + 16 * (2 : ℝ) ^ 49) * L ^ 51) =
        (50 * (C2 / (D : ℝ)) * (8 * (2 : ℝ) ^ 50 + 16 * (2 : ℝ) ^ 49)) * (Real.log (R : ℝ) * L ^ 50) := by
      have hL51 : L ^ 51 = cW * Real.log (R : ℝ) * L ^ 50 := by rw [pow_succ']
      rw [hL51]; field_simp [hcW_pos.ne']
    have h2 := mul_le_mul_of_nonneg_right hC2_le (by positivity : 0 ≤ Real.log (R : ℝ) * L ^ 50)
    have h3 : (1 / cW) * (50 * (C2 / (D : ℝ)) *
        (2 * α * (TZPS.sqfHarmonic W (Rplus R)) ^ 50 + α ^ 2 * (TZPS.sqfHarmonic W (Rplus R)) ^ 49)) =
        (1 / cW) * (50 * (C2 / (D : ℝ))) *
          (2 * α * (TZPS.sqfHarmonic W (Rplus R)) ^ 50 + α ^ 2 * (TZPS.sqfHarmonic W (Rplus R)) ^ 49) := by ring
    have hre3 : (1 / 1000000 : ℝ) * Num * (Real.log (R : ℝ) * L ^ 50) =
        (1 / 1000000 : ℝ) * Num * Real.log (R : ℝ) * L ^ 50 := by ring
    linarith only [h1, hre2, h2, h3, hre3]
  have hS1_mul : Real.log (3 * (X : ℝ)) * (∑ n ∈ A, w n) ≤
      ((X : ℝ) / (W : ℝ)) * Real.log (3 * (X : ℝ)) *
        (TZPS.D_sqf 50 (Rplus R) W (yWeight R W) + (1 / 1000000 : ℝ) * Num * L ^ 50) +
      (1 / 3 : ℝ) * c_main * (X : ℝ) * Real.log (3 * (X : ℝ)) * L ^ 50 := by
    have hm := mul_le_mul_of_nonneg_left hS1_at hlog3X_pos.le
    have hsub : Real.log (3 * (X : ℝ)) * (((X : ℝ) / (W : ℝ)) *
        (TZPS.D_sqf 50 (Rplus R) W (yWeight R W) + (C1 / (D : ℝ)) * (TZPS.sqfHarmonic W (Rplus R)) ^ 50)) ≤
        ((X : ℝ) / (W : ℝ)) * Real.log (3 * (X : ℝ)) *
          (TZPS.D_sqf 50 (Rplus R) W (yWeight R W) + (1 / 1000000 : ℝ) * Num * L ^ 50) := by
      have hre : Real.log (3 * (X : ℝ)) * (((X : ℝ) / (W : ℝ)) *
          (TZPS.D_sqf 50 (Rplus R) W (yWeight R W) + (C1 / (D : ℝ)) * (TZPS.sqfHarmonic W (Rplus R)) ^ 50)) =
          ((X : ℝ) / (W : ℝ)) * Real.log (3 * (X : ℝ)) *
            (TZPS.D_sqf 50 (Rplus R) W (yWeight R W) + (C1 / (D : ℝ)) * (TZPS.sqfHarmonic W (Rplus R)) ^ 50) := by ring
      rw [hre]
      exact mul_le_mul_of_nonneg_left (by linarith only [hC1_term]) (by positivity)
    have hdist : Real.log (3 * (X : ℝ)) * (((X : ℝ) / (W : ℝ)) *
        (TZPS.D_sqf 50 (Rplus R) W (yWeight R W) + (C1 / (D : ℝ)) * (TZPS.sqfHarmonic W (Rplus R)) ^ 50) + E1) =
        Real.log (3 * (X : ℝ)) * (((X : ℝ) / (W : ℝ)) *
          (TZPS.D_sqf 50 (Rplus R) W (yWeight R W) + (C1 / (D : ℝ)) * (TZPS.sqfHarmonic W (Rplus R)) ^ 50)) +
        Real.log (3 * (X : ℝ)) * E1 := by ring
    linarith only [hm, hdist, hsub, hE1_le]
  have hS2_main : ((X : ℝ) / (W : ℝ)) *
      (8 * Real.log (R : ℝ) * TZPS.D_sqf 50 (Rplus R) W (yWeight R W) -
        16 * Real.log (R : ℝ) * L * (∑ m : Fin 50, Dsqf49 R W m) -
        (1 / 1000000 : ℝ) * Num * Real.log (R : ℝ) * L ^ 50) -
      (1 / 3 : ℝ) * c_main * (X : ℝ) * Real.log (3 * (X : ℝ)) * L ^ 50 ≤
      Real.log (3 * (X : ℝ)) * ∑ m : Fin 50, ∑ n ∈ A.filter (fun n => (n + h m).Prime), w n := by
    have hre1 : ((X : ℝ) / (W.totient : ℝ)) *
        (2 * α * TZPS.D_sqf 50 (Rplus R) W (yWeight R W) -
          α ^ 2 * (∑ m : Fin 50, Dsqf49 R W m) -
          50 * (C2 / (D : ℝ)) *
            (2 * α * (TZPS.sqfHarmonic W (Rplus R)) ^ 50 +
              α ^ 2 * (TZPS.sqfHarmonic W (Rplus R)) ^ 49)) =
        ((X : ℝ) / (W : ℝ)) *
          (8 * Real.log (R : ℝ) * TZPS.D_sqf 50 (Rplus R) W (yWeight R W) -
            16 * Real.log (R : ℝ) * L * (∑ m : Fin 50, Dsqf49 R W m) -
            (1 / cW) * (50 * (C2 / (D : ℝ)) *
              (2 * α * (TZPS.sqfHarmonic W (Rplus R)) ^ 50 +
                α ^ 2 * (TZPS.sqfHarmonic W (Rplus R)) ^ 49))) := by
      rw [hXW_ratio]
      have hα_cW : α / cW = 4 * Real.log (R : ℝ) := by dsimp only [α, L]; field_simp [hcW_pos.ne']
      have hα2_cW : α ^ 2 / cW = 16 * Real.log (R : ℝ) * L := by
        dsimp only [α, L]; field_simp [hcW_pos.ne']; ring
      have hdiv : ∀ u v z : ℝ, ((X : ℝ) / (W : ℝ)) / cW * (u - v - z) =
          ((X : ℝ) / (W : ℝ)) * (u / cW - v / cW - (1 / cW) * z) := fun u v z => by
        field_simp [hcW_pos.ne', hW_R_pos.ne']
      rw [hdiv]
      have hA : 2 * α * TZPS.D_sqf 50 (Rplus R) W (yWeight R W) / cW =
          8 * Real.log (R : ℝ) * TZPS.D_sqf 50 (Rplus R) W (yWeight R W) := by
        rw [show 2 * α * TZPS.D_sqf 50 (Rplus R) W (yWeight R W) / cW =
            2 * (α / cW) * TZPS.D_sqf 50 (Rplus R) W (yWeight R W) by ring, hα_cW]; ring
      have hB : α ^ 2 * (∑ m : Fin 50, Dsqf49 R W m) / cW =
          16 * Real.log (R : ℝ) * L * (∑ m : Fin 50, Dsqf49 R W m) := by
        rw [show α ^ 2 * (∑ m : Fin 50, Dsqf49 R W m) / cW =
            (α ^ 2 / cW) * (∑ m : Fin 50, Dsqf49 R W m) by ring, hα2_cW]
      rw [hA, hB]
    rw [hre1] at hS2_sum
    have hstep := mul_le_mul_of_nonneg_left hC2_term (by positivity : 0 ≤ (X : ℝ) / (W : ℝ))
    have hre2 : ∀ a b c : ℝ, ((X : ℝ) / (W : ℝ)) * (a - b) - ((X : ℝ) / (W : ℝ)) * (a - c) =
        ((X : ℝ) / (W : ℝ)) * c - ((X : ℝ) / (W : ℝ)) * b := fun a b c => by ring
    have hsub_le := hre2 (8 * Real.log (R : ℝ) * TZPS.D_sqf 50 (Rplus R) W (yWeight R W) -
        16 * Real.log (R : ℝ) * L * (∑ m : Fin 50, Dsqf49 R W m))
      ((1 / 1000000 : ℝ) * Num * Real.log (R : ℝ) * L ^ 50)
      ((1 / cW) * (50 * (C2 / (D : ℝ)) *
        (2 * α * (TZPS.sqfHarmonic W (Rplus R)) ^ 50 +
          α ^ 2 * (TZPS.sqfHarmonic W (Rplus R)) ^ 49)))
    linarith only [hS2_sum, hstep, hsub_le, hE2_le]
  have hmargin_pos : 0 < (1 / 3 : ℝ) * c_main * (X : ℝ) * Real.log (3 * (X : ℝ)) * L ^ 50 := by
    positivity
  have hgap_scaled : c_main * (X : ℝ) * Real.log (3 * (X : ℝ)) * L ^ 50 ≤
      ((X : ℝ) / (W : ℝ)) *
        ((8 * Real.log (R : ℝ) - Real.log (3 * (X : ℝ))) * TZPS.D_sqf 50 (Rplus R) W (yWeight R W) -
          16 * Real.log (R : ℝ) * L * (∑ m : Fin 50, Dsqf49 R W m) -
          (1 / 1000000 : ℝ) * Num * (Real.log (R : ℝ) + Real.log (3 * (X : ℝ))) * L ^ 50) := by
    have hm := mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ (X : ℝ) / (W : ℝ))
    have hre : ((X : ℝ) / (W : ℝ)) * ((1 / 5000 : ℝ) * Num * Real.log (3 * (X : ℝ)) * L ^ 50) =
        c_main * (X : ℝ) * Real.log (3 * (X : ℝ)) * L ^ 50 := by
      dsimp only [c_main]; ring
    linarith only [hm, hre]
  have hstrict_log : Real.log (3 * (X : ℝ)) * (∑ n ∈ A, w n) <
      Real.log (3 * (X : ℝ)) * ∑ m : Fin 50, ∑ n ∈ A.filter (fun n => (n + h m).Prime), w n := by
    have hdiff_eq :
        ((X : ℝ) / (W : ℝ)) *
          (8 * Real.log (R : ℝ) * TZPS.D_sqf 50 (Rplus R) W (yWeight R W) -
            16 * Real.log (R : ℝ) * L * (∑ m : Fin 50, Dsqf49 R W m) -
            (1 / 1000000 : ℝ) * Num * Real.log (R : ℝ) * L ^ 50) -
        ((X : ℝ) / (W : ℝ)) * Real.log (3 * (X : ℝ)) *
          (TZPS.D_sqf 50 (Rplus R) W (yWeight R W) + (1 / 1000000 : ℝ) * Num * L ^ 50) =
        ((X : ℝ) / (W : ℝ)) *
          ((8 * Real.log (R : ℝ) - Real.log (3 * (X : ℝ))) * TZPS.D_sqf 50 (Rplus R) W (yWeight R W) -
            16 * Real.log (R : ℝ) * L * (∑ m : Fin 50, Dsqf49 R W m) -
            (1 / 1000000 : ℝ) * Num * (Real.log (R : ℝ) + Real.log (3 * (X : ℝ))) * L ^ 50) := by ring
    linarith only [hS1_mul, hS2_main, hgap_scaled, hdiff_eq, hmargin_pos]
  have hstrict : (∑ n ∈ A, w n) <
      ∑ m : Fin 50, ∑ n ∈ A.filter (fun n => (n + h m).Prime), w n :=
    lt_of_mul_lt_mul_left hstrict_log hlog3X_pos.le
  exact main_extract_two_primes A w hw_nn H h hinj hh_mem hstrict

/-- Helper for floor lower bound: if x < r + 1 and 2 <= x then (1/2) * x <= r. -/
private lemma main_half_of_floor {x r : ℝ} (hlt : x < r + 1) (hge2 : 2 ≤ x) :
    (1 / 2 : ℝ) * x ≤ r := by
  linarith

/-- Helper for R_min <= R from 2*a + 2 <= x and (1/2)*x <= r. -/
private lemma main_le_of_half {a x r : ℝ} (h1 : 2 * a + 2 ≤ x) (h2 : (1 / 2 : ℝ) * x ≤ r) :
    a ≤ r := by
  linarith

/-- Abstract-constant core proof of DHL[50, 2] choosing Q, D, X, R and invoking main_combine_at_scale. -/
private theorem dhl50_abstract (hGRH : DirichletLZerosOnLine) (Den Num : ℝ)
    (hDen_pos : 0 < Den) (hRatio : (4001 / 1000 : ℝ) * Den < Num)
    (CQ_49 CQ_50 CD_50 : ℝ)
    (hD49 : ∀ (Q : ℕ), 100 ≤ Q → ∀ (η0 : ℝ), 0 < η0 → η0 ≤ 1 / 10 →
      ∀ (W : ℕ), 1 ≤ W → ∃ R0 : ℕ, 2 ≤ R0 ∧ ∀ (R : ℕ), R0 ≤ R →
        (∑ m : Fin 50, Dsqf49 R W m) ≤
          (((1 + η0) ^ 49) * Den + CQ_49 / (Q : ℝ)) *
            (((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ)) ^ 49)
    (hD50 : ∀ (Q : ℕ), 100 ≤ Q → ∀ (η0 : ℝ), 0 < η0 → η0 ≤ 1 / 10 →
      ∀ (D : ℕ), 10 ≤ D → ∃ R0 : ℕ, 2 ≤ R0 ∧ ∀ (R : ℕ), R0 ≤ R →
        (((1 - η0) ^ 50) * Num - CQ_50 / (Q : ℝ) - CD_50 / (D : ℝ)) *
          ((((TZPS.primorial D).totient : ℝ) / (TZPS.primorial D : ℝ)) * Real.log (R : ℝ)) ^ 50 ≤
        TZPS.D_sqf 50 (Rplus R) (TZPS.primorial D) (yWeight R (TZPS.primorial D))) :
    ∀ H : Finset ℕ,
      H.card = 50 →
      (∀ p : ℕ, p.Prime → ((H.image (fun h : ℕ => h % p)).card < p)) →
      ∀ N₀ : ℕ,
        ∃ n : ℕ, N₀ ≤ n ∧
          2 ≤ ((H.filter (fun h : ℕ => (n + h).Prime)).card) := by
  obtain ⟨C_grh, hC_grh, hgrh⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  obtain ⟨M_F, hMF, hF_bd, hG_bd⟩ := FStep_nonneg_and_le
  have hNum_pos : 0 < Num := by linarith only [hDen_pos, hRatio]
  obtain ⟨C1, C_err1, D0_1, hC1, hCerr1, hD0_1, hS1⟩ := S1_upper_bound_eta M_F hMF hF_bd
  obtain ⟨C2, C_err2, D0_2, hC2, hCerr2, hD0_2, hS2⟩ :=
    S2_lower_bound_eta M_F hMF hF_bd hG_bd hC_grh hgrh
  intro H hcard hadm N₀
  obtain ⟨h, hinj, hh_mem, _hh_surj, hadm_h⟩ := finset_admissible_to_TZPS H hcard hadm
  -- Choose Q
  obtain ⟨Q1, hQ1⟩ := exists_nat_gt (1000000 * CQ_49 / Den)
  obtain ⟨Q2, hQ2⟩ := exists_nat_gt (1000000 * CQ_50 / Num)
  obtain ⟨Q, hQ100, hQ1_leN, hQ2_leN⟩ : ∃ Q : ℕ, 100 ≤ Q ∧ Q1 ≤ Q ∧ Q2 ≤ Q :=
    ⟨max 100 (max Q1 Q2), le_max_left _ _,
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hCQ49_le : CQ_49 / (Q : ℝ) ≤ (1 / 1000000 : ℝ) * Den := by
    have hgt : 1000000 * CQ_49 / Den < (Q : ℝ) := lt_of_lt_of_le hQ1 (by exact_mod_cast hQ1_leN)
    rw [div_lt_iff₀ hDen_pos] at hgt; rw [div_le_iff₀ hQ_pos]; linarith only [hgt]
  have hCQ50_le : CQ_50 / (Q : ℝ) ≤ (1 / 1000000 : ℝ) * Num := by
    have hgt : 1000000 * CQ_50 / Num < (Q : ℝ) := lt_of_lt_of_le hQ2 (by exact_mod_cast hQ2_leN)
    rw [div_lt_iff₀ hNum_pos] at hgt; rw [div_le_iff₀ hQ_pos]; linarith only [hgt]
  -- Choose D
  obtain ⟨D1, hD1⟩ := exists_nat_gt (1000000 * CD_50 / Num)
  obtain ⟨D2, hD2⟩ := exists_nat_gt (1000000 * C1 * (2 : ℝ) ^ 50 / Num)
  obtain ⟨D3, hD3⟩ := exists_nat_gt (1000000 * 50 * C2 * (8 * (2 : ℝ) ^ 50 + 16 * (2 : ℝ) ^ 49) / Num)
  obtain ⟨D, hD_D01, hD_D02, hD20, hHsup_le_D, hD1_le, hD2_le, hD3_le⟩ :
      ∃ D : ℕ, D0_1 ≤ D ∧ D0_2 ≤ D ∧ 20 ≤ D ∧ H.sup id ≤ D ∧ D1 ≤ D ∧ D2 ≤ D ∧ D3 ≤ D :=
    ⟨max (max (max D0_1 D0_2) (max 20 (H.sup id))) (max D1 (max D2 D3)),
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _),
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _),
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _),
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _),
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _),
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)⟩
  have hD10 : 10 ≤ D := by omega
  have hh_le_D : ∀ i : Fin 50, h i ≤ D := fun i => le_trans (Finset.le_sup (f := id) (hh_mem i)) hHsup_le_D
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hCD50_le : CD_50 / (D : ℝ) ≤ (1 / 1000000 : ℝ) * Num := by
    have hgt : 1000000 * CD_50 / Num < (D : ℝ) := lt_of_lt_of_le hD1 (by exact_mod_cast hD1_le)
    rw [div_lt_iff₀ hNum_pos] at hgt; rw [div_le_iff₀ hD_pos]; linarith only [hgt]
  have hC1_le : (C1 / (D : ℝ)) * (2 : ℝ) ^ 50 ≤ (1 / 1000000 : ℝ) * Num := by
    have hgt : 1000000 * C1 * (2 : ℝ) ^ 50 / Num < (D : ℝ) := lt_of_lt_of_le hD2 (by exact_mod_cast hD2_le)
    rw [div_lt_iff₀ hNum_pos] at hgt; rw [div_mul_eq_mul_div, div_le_iff₀ hD_pos]; linarith only [hgt]
  have hC2_le : 50 * (C2 / (D : ℝ)) * (8 * (2 : ℝ) ^ 50 + 16 * (2 : ℝ) ^ 49) ≤ (1 / 1000000 : ℝ) * Num := by
    have hgt : 1000000 * 50 * C2 * (8 * (2 : ℝ) ^ 50 + 16 * (2 : ℝ) ^ 49) / Num < (D : ℝ) :=
      lt_of_lt_of_le hD3 (by exact_mod_cast hD3_le)
    rw [div_lt_iff₀ hNum_pos] at hgt
    have hre : 50 * (C2 / (D : ℝ)) * (8 * (2 : ℝ) ^ 50 + 16 * (2 : ℝ) ^ 49) =
        (50 * C2 * (8 * (2 : ℝ) ^ 50 + 16 * (2 : ℝ) ^ 49)) / (D : ℝ) := by ring
    rw [hre, div_le_iff₀ hD_pos]; linarith only [hgt]
  -- W, v0, R_min
  set W : ℕ := TZPS.primorial D
  have hW_pos : 1 ≤ W := TZPS.primorial_pos D
  have hW_R_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW_pos
  set cW : ℝ := (W.totient : ℝ) / (W : ℝ)
  have hcW_pos : 0 < cW := div_pos (by exact_mod_cast Nat.totient_pos.mpr hW_pos) hW_R_pos
  have hcW_le1 : cW ≤ 1 := by rw [div_le_one hW_R_pos]; exact_mod_cast Nat.totient_le W
  obtain ⟨v0, _hv0_lt, hv0_cop⟩ := TZPS.exists_good_v0 hadm_h D
  obtain ⟨C_harm, _hCharm, hHarm⟩ := TZPS.sqfHarmonic_approx hW_pos
  obtain ⟨R0_49, _hR0_49, hBound49⟩ := hD49 Q hQ100 (1 / 100000000) (by norm_num) (by norm_num) W hW_pos
  obtain ⟨R0_50, _hR0_50, hBound50⟩ := hD50 Q hQ100 (1 / 100000000) (by norm_num) (by norm_num) D hD10
  obtain ⟨R_log, hR_log⟩ := exists_nat_gt (Real.exp (max (1 / cW) (2 * C_harm / cW)))
  obtain ⟨R_min, hRmin_10, hRmin_49, hRmin_50, hRmin_log⟩ :
      ∃ R_min : ℕ, 10 ≤ R_min ∧ R0_49 ≤ R_min ∧ R0_50 ≤ R_min ∧ R_log ≤ R_min :=
    ⟨max 10 (max (max R0_49 R0_50) R_log), le_max_left _ _,
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _),
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  -- Choose X and R
  set c_main : ℝ := (1 / 5000 : ℝ) * Num / (W : ℝ)
  have hc_main_pos : 0 < c_main := by dsimp only [c_main]; positivity
  set M1 : ℝ := (3 / c_main) * C_err1 * (2 : ℝ) ^ 301
  obtain ⟨X_err1, _hX_err1_100, hX_err1⟩ := main_exists_X_poly_log_le M1 (48 / 100 : ℝ) (by norm_num) 301
  set M2 : ℝ := (3 / c_main) * 50 * C_err2 * 25 * Real.sqrt 3 * (5 : ℝ) ^ 420
  obtain ⟨X_err2, _hX_err2_100, hX_err2⟩ := main_exists_X_poly_log_le M2 (2 / 1000000 : ℝ) (by norm_num) 422
  obtain ⟨X_Rmin, hX_Rmin⟩ := exists_nat_gt (((2 * (R_min : ℝ)) + 2) ^ (5 : ℕ))
  obtain ⟨X_logR, hX_logR⟩ := exists_nat_gt ((6 : ℝ) ^ (1000000 : ℝ))
  obtain ⟨X_logC, hX_logC⟩ := exists_nat_gt (Real.exp (max (max C_err1 C_err2) (max 10 (Real.log (6 * (W : ℝ))))))
  obtain ⟨X, hX_N0, hX_D, hX_e1, hX_e2, hX_Rmin', hX_logR', hX_logC', hX_100⟩ :
      ∃ X : ℕ, N₀ ≤ X ∧ D ≤ X ∧ X_err1 ≤ X ∧ X_err2 ≤ X ∧ X_Rmin ≤ X ∧ X_logR ≤ X ∧ X_logC ≤ X ∧ 100 ≤ X :=
    ⟨max (max (max N₀ D) (max X_err1 X_err2)) (max (max X_Rmin X_logR) (max X_logC 100)),
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _),
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _),
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _),
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _),
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _),
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _),
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _),
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hX3 : 3 ≤ X := by omega
  obtain ⟨R, hR_eq⟩ : ∃ R : ℕ, R = Nat.floor ((X : ℝ) ^ (1 / 4 - 1 / 1000000 : ℝ)) := ⟨_, rfl⟩
  have hX_pow_ge : 2 * (R_min : ℝ) + 2 ≤ (X : ℝ) ^ (1 / 4 - 1 / 1000000 : ℝ) := by
    have h1 : (2 * (R_min : ℝ) + 2) ^ (5 : ℕ) ≤ (X : ℝ) := le_trans hX_Rmin.le (by exact_mod_cast hX_Rmin')
    have h2 : (2 * (R_min : ℝ) + 2) ≤ (X : ℝ) ^ (1 / 5 : ℝ) := by
      have hbase_nn : 0 ≤ 2 * (R_min : ℝ) + 2 := by positivity
      have hrp := Real.rpow_le_rpow (pow_nonneg hbase_nn 5) h1 (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn] at hrp
      norm_num at hrp; exact hrp
    exact h2.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
  have hR_ge_half : (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 - 1 / 1000000 : ℝ) ≤ (R : ℝ) :=
    main_half_of_floor (by rw [hR_eq]; exact Nat.lt_floor_add_one _)
      (by
        have hnn : (0 : ℝ) ≤ 2 * (R_min : ℝ) := by positivity
        linarith only [hX_pow_ge, hnn])
  have hR_le_pow : (R : ℝ) ≤ (X : ℝ) ^ (1 / 4 - 1 / 1000000 : ℝ) := by
    rw [hR_eq]; exact Nat.floor_le (Real.rpow_nonneg hX_pos.le _)
  have hR_ge_Rmin : R_min ≤ R := by exact_mod_cast main_le_of_half hX_pow_ge hR_ge_half
  have hR_10 : 10 ≤ R := le_trans hRmin_10 hR_ge_Rmin
  have hR_2 : 2 ≤ R := by omega
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hRplus_le_rpow : (Rplus R : ℝ) ≤ (R : ℝ) ^ ((26 : ℝ) / 25) :=
    Nat.floor_le (Real.rpow_nonneg hR_pos.le _)
  have hRplus_le_X26 : (Rplus R : ℝ) ≤ (X : ℝ) ^ ((26 : ℝ) / 100) := by
    have h1 : (R : ℝ) ^ ((26 : ℝ) / 25) ≤ ((X : ℝ) ^ (1 / 4 - 1 / 1000000 : ℝ)) ^ ((26 : ℝ) / 25) :=
      Real.rpow_le_rpow hR_pos.le hR_le_pow (by norm_num)
    rw [← Real.rpow_mul hX_pos.le] at h1
    exact hRplus_le_rpow.trans (h1.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)))
  have hRplus_lt_X : Rplus R < X := by
    have hlt : (X : ℝ) ^ ((26 : ℝ) / 100) < (X : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt
        (by exact_mod_cast (show 1 < X by omega) : (1 : ℝ) < (X : ℝ)) (by norm_num : (26 : ℝ) / 100 < 1)
    exact_mod_cast lt_of_le_of_lt hRplus_le_X26 hlt
  have hRplus_ge1 : 1 ≤ Rplus R :=
    Nat.le_floor (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ R by omega)) (by norm_num))
  -- Log & harmonic bounds
  set L : ℝ := cW * Real.log (R : ℝ)
  have hlogR_gt : max (1 / cW) (2 * C_harm / cW) < Real.log (R : ℝ) :=
    (Real.lt_log_iff_exp_lt hR_pos).mpr (lt_of_lt_of_le hR_log (by exact_mod_cast le_trans hRmin_log hR_ge_Rmin))
  have hL_ge1 : 1 ≤ L := by
    have hm := mul_le_mul_of_nonneg_left (lt_of_le_of_lt (le_max_left _ _) hlogR_gt).le hcW_pos.le
    rwa [mul_one_div_cancel hcW_pos.ne'] at hm
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hlog3X_ge1 : 1 ≤ Real.log (3 * (X : ℝ)) :=
    ((Real.lt_log_iff_exp_lt (by positivity)).mpr (lt_trans Real.exp_one_lt_d9 (by linarith only [hX1]))).le
  have hlogR_hi : Real.log (R : ℝ) ≤ (1 / 4 : ℝ) * Real.log (3 * (X : ℝ)) := by
    have h1 : (R : ℝ) ≤ (3 * (X : ℝ)) ^ ((1 : ℝ) / 4) :=
      hR_le_pow.trans ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)).trans
        (Real.rpow_le_rpow hX_pos.le (by linarith only [hX_pos]) (by norm_num)))
    have h2 := Real.log_le_log hR_pos h1
    rwa [Real.log_rpow (by positivity)] at h2
  have hlogR_lo : (1 / 4 - 2 / 1000000 : ℝ) * Real.log (3 * (X : ℝ)) ≤ Real.log (R : ℝ) := by
    have h6_le_X : (6 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 1000000) := by
      have h1 : (6 : ℝ) ^ (1000000 : ℝ) ≤ (X : ℝ) := le_trans hX_logR.le (by exact_mod_cast hX_logR')
      have hrp := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 6) (1000000 : ℝ)) h1 (by norm_num : (0 : ℝ) ≤ 1 / 1000000)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)] at hrp
      have heq : (1000000 : ℝ) * (1 / 1000000 : ℝ) = 1 := by norm_num
      rwa [heq, Real.rpow_one] at hrp
    have hpow_le : (3 * (X : ℝ)) ^ (1 / 4 - 2 / 1000000 : ℝ) ≤ (R : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hX_pos.le]
      have h3_le : (3 : ℝ) ^ (1 / 4 - 2 / 1000000 : ℝ) ≤ 3 := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (1 / 4 - 2 / 1000000 : ℝ) ≤ 1)
      have hsplit : (X : ℝ) ^ (1 / 4 - 1 / 1000000 : ℝ) =
          (X : ℝ) ^ (1 / 1000000 : ℝ) * (X : ℝ) ^ (1 / 4 - 2 / 1000000 : ℝ) := by
        have hexp : (1 / 4 - 1 / 1000000 : ℝ) = (1 / 1000000 : ℝ) + (1 / 4 - 2 / 1000000) := by norm_num
        rw [hexp, Real.rpow_add hX_pos]
      have hstep : 3 * (X : ℝ) ^ (1 / 4 - 2 / 1000000 : ℝ) ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 - 1 / 1000000 : ℝ) := by
        rw [hsplit]
        have hm := mul_le_mul_of_nonneg_right h6_le_X (Real.rpow_nonneg hX_pos.le (1 / 4 - 2 / 1000000 : ℝ))
        linarith only [hm]
      exact (mul_le_mul_of_nonneg_right h3_le (Real.rpow_nonneg hX_pos.le _)).trans (hstep.trans hR_ge_half)
    have h2 := Real.log_le_log (Real.rpow_pos_of_pos (by positivity) _) hpow_le
    rwa [Real.log_rpow (by positivity)] at h2
  have hsqf_le_2L : TZPS.sqfHarmonic W (Rplus R) ≤ 2 * L := by
    have ha := (abs_le.mp (hHarm (Rplus R) hRplus_ge1)).2
    have hlogRp : Real.log (Rplus R : ℝ) ≤ (26 / 25 : ℝ) * Real.log (R : ℝ) := by
      have h1 := Real.log_le_log (by exact_mod_cast hRplus_ge1) hRplus_le_rpow
      rwa [Real.log_rpow hR_pos] at h1
    have hCh_le : C_harm ≤ (1 / 2 : ℝ) * L := by
      have hm := mul_le_mul_of_nonneg_left (lt_of_le_of_lt (le_max_right _ _) hlogR_gt).le hcW_pos.le
      rw [mul_div_cancel₀ _ hcW_pos.ne'] at hm; dsimp only [L]; linarith only [hm]
    have hcW_log : cW * Real.log (Rplus R : ℝ) ≤ (26 / 25 : ℝ) * L := by
      dsimp only [L]; linarith only [mul_le_mul_of_nonneg_left hlogRp hcW_pos.le]
    have hha : TZPS.sqfHarmonic W (Rplus R) - cW * Real.log (Rplus R : ℝ) ≤ C_harm := ha
    linarith only [hha, hcW_log, hCh_le, hL_pos]
  -- D49, D50, E1, E2 bounds
  obtain ⟨hη_lo, hη_hi⟩ := main_eta0_pow_bounds
  have hD49_at : (∑ m : Fin 50, Dsqf49 R W m) ≤ (1000002 / 1000000 : ℝ) * Den * L ^ 49 := by
    refine (hBound49 R (le_trans hRmin_49 hR_ge_Rmin)).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hL_pos.le 49))
    linarith only [mul_le_mul_of_nonneg_right hη_hi hDen_pos.le, hCQ49_le]
  have hD50_at : (999997 / 1000000 : ℝ) * Num * L ^ 50 ≤ TZPS.D_sqf 50 (Rplus R) W (yWeight R W) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hL_pos.le 50)) (hBound50 R (le_trans hRmin_50 hR_ge_Rmin))
    linarith only [mul_le_mul_of_nonneg_right hη_lo hNum_pos.le, hCQ50_le, hCD50_le]
  have hlogX_gt : max (max C_err1 C_err2) (max 10 (Real.log (6 * (W : ℝ)))) < Real.log (X : ℝ) :=
    (Real.lt_log_iff_exp_lt hX_pos).mpr (lt_of_lt_of_le hX_logC (by exact_mod_cast hX_logC'))
  have hlogX_ge_C1 : C_err1 ≤ Real.log (X : ℝ) := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hlogX_gt.le
  have hlogX_ge_C2 : C_err2 ≤ Real.log (X : ℝ) := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hlogX_gt.le
  have hlogX_ge10 : 10 ≤ Real.log (X : ℝ) := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hlogX_gt.le
  have hlogX_ge_6W : Real.log (6 * (W : ℝ)) ≤ Real.log (X : ℝ) := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hlogX_gt.le
  have hE1_le : Real.log (3 * (X : ℝ)) *
      (C_err1 * ((Rplus R : ℝ) ^ 2) * (Real.log (Rplus R : ℝ) + C_err1) ^ 300) ≤
      (1 / 3 : ℝ) * c_main * (X : ℝ) * Real.log (3 * (X : ℝ)) * L ^ 50 := by
    have hlog3X_le : Real.log (3 * (X : ℝ)) ≤ 2 * Real.log (X : ℝ) := by
      rw [Real.log_mul (by norm_num) hX_pos.ne']
      have hlog3 : Real.log 3 ≤ 2 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith only [this]
      linarith only [hlog3, hlogX_ge10]
    have hlogRp_le : Real.log (Rplus R : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by exact_mod_cast hRplus_ge1) (by exact_mod_cast hRplus_lt_X.le)
    have hRp_sq : (Rplus R : ℝ) ^ 2 ≤ (X : ℝ) ^ ((52 : ℝ) / 100) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hRplus_le_X26 2
      rw [← Real.rpow_natCast ((X : ℝ) ^ ((26 : ℝ) / 100)) 2, ← Real.rpow_mul hX_pos.le] at h1
      have heq : ((26 : ℝ) / 100) * ((2 : ℕ) : ℝ) = (52 : ℝ) / 100 := by norm_num
      rwa [heq] at h1
    have hpow : (Real.log (Rplus R : ℝ) + C_err1) ^ 300 ≤ (2 : ℝ) ^ 300 * (Real.log (X : ℝ)) ^ 300 := by
      rw [← mul_pow]
      have hnn : 0 ≤ Real.log (Rplus R : ℝ) + C_err1 := by
        have hlr : 0 ≤ Real.log (Rplus R : ℝ) := Real.log_nonneg (show (1 : ℝ) ≤ (Rplus R : ℝ) by exact_mod_cast hRplus_ge1)
        linarith only [hlr, hCerr1]
      exact pow_le_pow_left₀ hnn (by linarith only [hlogRp_le, hlogX_ge_C1]) 300
    have hprod_le : Real.log (3 * (X : ℝ)) * (C_err1 * ((Rplus R : ℝ) ^ 2) * (Real.log (Rplus R : ℝ) + C_err1) ^ 300) ≤
        ((1 / 3 : ℝ) * c_main) * (M1 * (Real.log (X : ℝ)) ^ 301) * (X : ℝ) ^ ((52 : ℝ) / 100) := by
      have hre : ((1 / 3 : ℝ) * c_main) * (M1 * (Real.log (X : ℝ)) ^ 301) * (X : ℝ) ^ ((52 : ℝ) / 100) =
          (2 * Real.log (X : ℝ)) * (C_err1 * (X : ℝ) ^ ((52 : ℝ) / 100) * ((2 : ℝ) ^ 300 * (Real.log (X : ℝ)) ^ 300)) := by
        dsimp only [M1]; field_simp [hc_main_pos.ne']
      rw [hre]
      exact mul_le_mul hlog3X_le (mul_le_mul (mul_le_mul_of_nonneg_left hRp_sq hCerr1.le) hpow (by positivity) (by positivity))
        (by positivity) (by positivity)
    have hstep2 : ((1 / 3 : ℝ) * c_main) * (M1 * (Real.log (X : ℝ)) ^ 301) * (X : ℝ) ^ ((52 : ℝ) / 100) ≤
        (1 / 3 : ℝ) * c_main * (X : ℝ) := by
      have hd1 : M1 * (Real.log (X : ℝ)) ^ 301 ≤ (X : ℝ) ^ ((48 : ℝ) / 100) := hX_err1 X hX_e1
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd1 (by positivity : 0 ≤ (1 / 3 : ℝ) * c_main))
        (Real.rpow_nonneg hX_pos.le ((52 : ℝ) / 100))
      have hX_split : (X : ℝ) ^ ((48 : ℝ) / 100) * (X : ℝ) ^ ((52 : ℝ) / 100) = (X : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
      calc
        _ ≤ ((1 / 3 : ℝ) * c_main) * (X : ℝ) ^ ((48 : ℝ) / 100) * (X : ℝ) ^ ((52 : ℝ) / 100) := hm
        _ = (1 / 3 : ℝ) * c_main * ((X : ℝ) ^ ((48 : ℝ) / 100) * (X : ℝ) ^ ((52 : ℝ) / 100)) := by ring
        _ = (1 / 3 : ℝ) * c_main * (X : ℝ) := by rw [hX_split]
    have hstep3 : (1 / 3 : ℝ) * c_main * (X : ℝ) ≤ (1 / 3 : ℝ) * c_main * (X : ℝ) * Real.log (3 * (X : ℝ)) * L ^ 50 := by
      have h1 : 1 ≤ Real.log (3 * (X : ℝ)) * L ^ 50 := one_le_mul_of_one_le_of_one_le hlog3X_ge1 (one_le_pow₀ hL_ge1)
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1 / 3 : ℝ) * c_main * (X : ℝ))
      linarith only [hm]
    exact (hprod_le.trans hstep2).trans hstep3
  have hE2_le : 50 * (C_err2 * (1 + 4 * L) ^ 2 * ((R : ℝ) ^ 2) * Real.sqrt (3 * (X : ℝ)) *
      (Real.log (6 * (W : ℝ) * ((R : ℝ) ^ 2) * (X : ℝ)) + C_err2) ^ 420) ≤
      (1 / 3 : ℝ) * c_main * (X : ℝ) * Real.log (3 * (X : ℝ)) * L ^ 50 := by
    have h1a_le : 1 + 4 * L ≤ 5 * Real.log (X : ℝ) := by
      have hR_le_X : (R : ℝ) ≤ (X : ℝ) :=
        hR_le_pow.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 / 4 - 1 / 1000000 : ℝ) ≤ 1))
      have hlogR_le_X : Real.log (R : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log hR_pos hR_le_X
      have hL_le : L ≤ Real.log (X : ℝ) := by dsimp only [L]; nlinarith only [hcW_le1, hlogR_pos, hlogR_le_X]
      linarith only [hL_le, hlogX_ge10]
    have h1a_sq : (1 + 4 * L) ^ 2 ≤ 25 * (Real.log (X : ℝ)) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + 4 * L) h1a_le 2
      have hre : (5 * Real.log (X : ℝ)) ^ 2 = 25 * (Real.log (X : ℝ)) ^ 2 := by ring
      linarith only [h, hre]
    have hR2_le : (R : ℝ) ^ 2 ≤ (X : ℝ) ^ (1 / 2 - 2 / 1000000 : ℝ) := by
      have h1 := pow_le_pow_left₀ hR_pos.le hR_le_pow 2
      rw [← Real.rpow_natCast ((X : ℝ) ^ (1 / 4 - 1 / 1000000 : ℝ)) 2, ← Real.rpow_mul hX_pos.le] at h1
      have h2 : (1 / 4 - 1 / 1000000 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 - 2 / 1000000 := by norm_num
      rwa [h2] at h1
    have hR2_sqrt : ((R : ℝ) ^ 2) * Real.sqrt (3 * (X : ℝ)) ≤ Real.sqrt 3 * (X : ℝ) ^ (1 - 2 / 1000000 : ℝ) := by
      have hsqrt_eq : Real.sqrt (3 * (X : ℝ)) = Real.sqrt 3 * (X : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (X : ℝ)]
      rw [hsqrt_eq]
      have hm := mul_le_mul_of_nonneg_right hR2_le (by positivity : 0 ≤ Real.sqrt 3 * (X : ℝ) ^ ((1 : ℝ) / 2))
      have hexp : (1 / 2 - 2 / 1000000 : ℝ) + (1 / 2 : ℝ) = 1 - 2 / 1000000 := by norm_num
      calc
        ((R : ℝ) ^ 2) * (Real.sqrt 3 * (X : ℝ) ^ ((1 : ℝ) / 2))
            ≤ (X : ℝ) ^ (1 / 2 - 2 / 1000000 : ℝ) * (Real.sqrt 3 * (X : ℝ) ^ ((1 : ℝ) / 2)) := hm
        _ = Real.sqrt 3 * ((X : ℝ) ^ (1 / 2 - 2 / 1000000 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2)) := by ring
        _ = Real.sqrt 3 * (X : ℝ) ^ (1 - 2 / 1000000 : ℝ) := by rw [← Real.rpow_add hX_pos, hexp]
    have hlog_pow : (Real.log (6 * (W : ℝ) * ((R : ℝ) ^ 2) * (X : ℝ)) + C_err2) ^ 420 ≤
        (5 : ℝ) ^ 420 * (Real.log (X : ℝ)) ^ 420 := by
      have hR2_le_X : (R : ℝ) ^ 2 ≤ (X : ℝ) :=
        hR2_le.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 / 2 - 2 / 1000000 : ℝ) ≤ 1))
      have hl : Real.log (6 * (W : ℝ) * ((R : ℝ) ^ 2) * (X : ℝ)) ≤ Real.log (6 * (W : ℝ) * (X : ℝ) * (X : ℝ)) :=
        Real.log_le_log (by positivity : (0 : ℝ) < 6 * (W : ℝ) * ((R : ℝ) ^ 2) * (X : ℝ))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR2_le_X (by positivity)) hX_pos.le)
      have hl2 : Real.log (6 * (W : ℝ) * (X : ℝ) * (X : ℝ)) = Real.log (6 * (W : ℝ)) + 2 * Real.log (X : ℝ) := by
        rw [Real.log_mul (by positivity) hX_pos.ne', Real.log_mul (by positivity) hX_pos.ne']; ring
      have hnn : 0 ≤ Real.log (6 * (W : ℝ) * ((R : ℝ) ^ 2) * (X : ℝ)) + C_err2 := by
        have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW_pos
        have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
        have h1 : (1 : ℝ) ≤ 6 * (W : ℝ) * ((R : ℝ) ^ 2) * (X : ℝ) := by
          have hR2_1 : (1 : ℝ) ≤ (R : ℝ) ^ 2 := one_le_pow₀ hR1
          have hc := one_le_mul_of_one_le_of_one_le (by linarith only [hW1] : (1 : ℝ) ≤ 6 * (W : ℝ))
            (one_le_mul_of_one_le_of_one_le hR2_1 hX1)
          linarith only [hc]
        linarith only [Real.log_nonneg h1, hCerr2]
      rw [← mul_pow]
      exact pow_le_pow_left₀ hnn (by linarith only [hl, hl2, hlogX_ge_6W, hlogX_ge_C2, hlogX_ge10]) 420
    have hprod_le : 50 * (C_err2 * (1 + 4 * L) ^ 2 * ((R : ℝ) ^ 2) * Real.sqrt (3 * (X : ℝ)) *
        (Real.log (6 * (W : ℝ) * ((R : ℝ) ^ 2) * (X : ℝ)) + C_err2) ^ 420) ≤
        ((1 / 3 : ℝ) * c_main) * (M2 * (Real.log (X : ℝ)) ^ 422) * (X : ℝ) ^ (1 - 2 / 1000000 : ℝ) := by
      have hre : ((1 / 3 : ℝ) * c_main) * (M2 * (Real.log (X : ℝ)) ^ 422) * (X : ℝ) ^ (1 - 2 / 1000000 : ℝ) =
          50 * (C_err2 * (25 * (Real.log (X : ℝ)) ^ 2) * (Real.sqrt 3 * (X : ℝ) ^ (1 - 2 / 1000000 : ℝ)) *
            ((5 : ℝ) ^ 420 * (Real.log (X : ℝ)) ^ 420)) := by
        dsimp only [M2]; field_simp [hc_main_pos.ne']
      rw [hre]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hA := mul_le_mul (mul_le_mul_of_nonneg_left h1a_sq hCerr2.le) hR2_sqrt (by positivity) (by positivity)
      have hB : C_err2 * (1 + 4 * L) ^ 2 * ((R : ℝ) ^ 2) * Real.sqrt (3 * (X : ℝ)) =
          C_err2 * (1 + 4 * L) ^ 2 * (((R : ℝ) ^ 2) * Real.sqrt (3 * (X : ℝ))) := by ring
      rw [hB]
      exact mul_le_mul hA hlog_pow (by positivity) (by positivity)
    have hstep2 : ((1 / 3 : ℝ) * c_main) * (M2 * (Real.log (X : ℝ)) ^ 422) * (X : ℝ) ^ (1 - 2 / 1000000 : ℝ) ≤
        (1 / 3 : ℝ) * c_main * (X : ℝ) := by
      have hd2 : M2 * (Real.log (X : ℝ)) ^ 422 ≤ (X : ℝ) ^ (2 / 1000000 : ℝ) := hX_err2 X hX_e2
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd2 (by positivity : 0 ≤ (1 / 3 : ℝ) * c_main))
        (Real.rpow_nonneg hX_pos.le (1 - 2 / 1000000 : ℝ))
      have hX_split : (X : ℝ) ^ (2 / 1000000 : ℝ) * (X : ℝ) ^ (1 - 2 / 1000000 : ℝ) = (X : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
      calc
        _ ≤ ((1 / 3 : ℝ) * c_main) * (X : ℝ) ^ (2 / 1000000 : ℝ) * (X : ℝ) ^ (1 - 2 / 1000000 : ℝ) := hm
        _ = (1 / 3 : ℝ) * c_main * ((X : ℝ) ^ (2 / 1000000 : ℝ) * (X : ℝ) ^ (1 - 2 / 1000000 : ℝ)) := by ring
        _ = (1 / 3 : ℝ) * c_main * (X : ℝ) := by rw [hX_split]
    have hstep3 : (1 / 3 : ℝ) * c_main * (X : ℝ) ≤ (1 / 3 : ℝ) * c_main * (X : ℝ) * Real.log (3 * (X : ℝ)) * L ^ 50 := by
      have h1 : 1 ≤ Real.log (3 * (X : ℝ)) * L ^ 50 := one_le_mul_of_one_le_of_one_le hlog3X_ge1 (one_le_pow₀ hL_ge1)
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1 / 3 : ℝ) * c_main * (X : ℝ))
      linarith only [hm]
    exact (hprod_le.trans hstep2).trans hstep3
  obtain ⟨n, hnA, hn2⟩ := main_combine_at_scale hinj hh_mem hX3 hR_2 hDen_pos hRatio hC1 hC2 hD_pos
    hC1_le hC2_le hlogR_lo hlogR_hi hL_ge1 hsqf_le_2L hD49_at hD50_at hE1_le hE2_le
    (hS1 (v0 := v0) hinj hh_le_D hD_D01 (by omega) hR_2)
    (fun m => hS2 (α := 4 * L) hinj hh_le_D hD_D02 hX3 hR_2 hRplus_lt_X
      (fun i => (hh_le_D i).trans hX_D) hv0_cop (by positivity) m)
  exact ⟨n, hX_N0.trans (mem_Icc.mp (mem_filter.mp hnA).1).1, hn2⟩

/-- Proof of Part (1) (DHL[50, 2]) under standard Decidable instances. -/
private theorem dhl50_of_grh (hGRH : DirichletLZerosOnLine) :
    ∀ H : Finset ℕ,
      H.card = 50 →
      (∀ p : ℕ, p.Prime → ((H.image (fun h : ℕ => h % p)).card < p)) →
      ∀ N₀ : ℕ,
        ∃ n : ℕ, N₀ ≤ n ∧
          2 ≤ ((H.filter (fun h : ℕ => (n + h).Prime)).card) := by
  obtain ⟨hDen_pos, hRatio⟩ := polymath8b_certificate_ratio
  obtain ⟨CQ_49, _hCQ_49, hD49⟩ := Dsqf49_sum_upper_bound
  obtain ⟨CQ_50, CD_50, _hCQ_50, _hCD_50, hD50⟩ := Dsqf_yWeight_lower_bound
  exact dhl50_abstract hGRH DenExact (DiagExact + OffExact) hDen_pos hRatio
    CQ_49 CQ_50 CD_50 hD49 hD50

/-- Bridge Finset.image cardinality between any two DecidableEq instances. -/
private lemma image_card_congr_dec {α β : Type*} (s : Finset α) (f : α → β)
    (d1 d2 : DecidableEq β) :
    (@Finset.image α β d1 f s).card = (@Finset.image α β d2 f s).card := by
  congr 1
  ext x
  simp only [Finset.mem_image]

/-- Bridge Finset.filter cardinality between any two DecidablePred instances. -/
private lemma filter_card_congr_dec {α : Type*} (s : Finset α) (P : α → Prop)
    (d1 d2 : DecidablePred P) :
    (@Finset.filter α P d1 s).card = (@Finset.filter α P d2 s).card := by
  congr 1
  ext x
  simp only [Finset.mem_filter]

/-- Full target theorem parameterized by DirichletLZerosOnLine (complete proof from interface). -/
theorem main_of_grh (hGRH : DirichletLZerosOnLine) :
    letI := Classical.propDecidable;
    (∀ H : Finset ℕ,
      H.card = 50 →
      (∀ p : ℕ, p.Prime → ((H.image (fun h : ℕ => h % p)).card < p)) →
      ∀ N₀ : ℕ,
        ∃ n : ℕ, N₀ ≤ n ∧
          2 ≤ ((H.filter (fun h : ℕ => (n + h).Prime)).card)) ∧
    (∃ H : Finset ℕ,
      H.card = 50 ∧ 0 ∈ H ∧ 246 ∈ H ∧ (∀ h ∈ H, h ≤ 246) ∧
        (∀ p : ℕ, p.Prime → ((H.image (fun h : ℕ => h % p)).card < p))) ∧
    (∀ N₀ : ℕ,
      ∃ (p q : ℕ),
        N₀ ≤ p ∧ p < q ∧ q - p ≤ 246 ∧ p.Prime ∧ q.Prime) := by
  have h1 := dhl50_of_grh hGRH
  have h2 := H50_properties
  have h3 := prime_gap_246_of_dhl50 h1
  refine ⟨?_, ?_, h3⟩
  · intro H hcard hadm N₀
    have hadm' : ∀ p : ℕ, p.Prime → ((H.image (fun h : ℕ => h % p)).card < p) := fun p hp => by
      have hc := image_card_congr_dec H (fun h : ℕ => h % p) instDecidableEqNat (fun a b => Classical.propDecidable (a = b))
      rw [hc]
      exact hadm p hp
    obtain ⟨n, hn, hflt⟩ := h1 H hcard hadm' N₀
    refine ⟨n, hn, ?_⟩
    have hc := filter_card_congr_dec H (fun h : ℕ => (n + h).Prime)
      (fun h => Nat.decidablePrime (n + h)) (fun h => Classical.propDecidable (n + h).Prime)
    rwa [← hc]
  · refine ⟨H50, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, fun p hp => ?_⟩
    have hc := image_card_congr_dec H50 (fun h : ℕ => h % p) (fun a b => Classical.propDecidable (a = b)) instDecidableEqNat
    rw [hc]
    exact h2.2.2.2.2 p hp

end
end Polymath246

