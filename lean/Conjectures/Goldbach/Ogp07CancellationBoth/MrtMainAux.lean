import Mathlib
import Conjectures.Goldbach.Ogp07CancellationBoth.L1Interface
import Conjectures.Goldbach.Ogp07CancellationBoth.MrtMinorArc
import Conjectures.Goldbach.Ogp07CancellationBoth.MrtHalaszA

namespace Conjectures.Goldbach.Ogp07.Mrt

open Finset Real Complex Filter Topology
open scoped Classical BigOperators
open AnalyticNumberTheory.PrimeDistribution
open Conjectures.Goldbach.AnalyticLargeSieve_aux
open Conjectures.Goldbach.Ogp07.Common

noncomputable section

/-!
# MrtMainAux: Dirichlet Approximation, Abel Summation, Smooth Factorization & Character Expansion

Self-contained arithmetic helpers for MrtMain.mrt_global_u2_proved:
1. eC helpers (eC_eq_Ex, eC_add, eC_add_int, 
orm_eC, 
orm_eC_sub_eC_le).
2. dirichlet_approx: Pigeonhole Dirichlet approximation.
3. 
orm_sum_mul_eC_le_abel, sum_rpow_neg_half_smooth_le, sum_Icc_eq_sum_smooth_coprime,
   
orm_sum_coprime_eC_le_sum_chars, dirichletChar_star_inv, sum_inv_primeFactors_le_log.
-/

/-! ## Section 1: Shared Helper Adapters (`MvMinorArcHyp` & `HalaszMeanValueHyp`) -/

lemma eC_eq_Ex (x : ℝ) : eC x = Ex x := by
  unfold eC Ex
  push_cast
  congr 1
  ring

lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eC_add_int (x : ℝ) (k : ℤ) : eC (x + (k : ℝ)) = eC x := by
  rw [eC_add]
  have hk : eC (k : ℝ) = 1 := by
    unfold eC
    rw [show (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  rw [hk, mul_one]

lemma norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  rw [show (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (x : ℂ) = (((2 * Real.pi * x : ℝ) : ℂ)) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma norm_eC_sub_eC_le (x y : ℝ) : ‖eC x - eC y‖ ≤ 7 * |x - y| := by
  have hdiff : eC x - eC y = eC y * (eC (x - y) - 1) := by
    rw [mul_sub, mul_one, ← eC_add, add_sub_cancel]
  rw [hdiff, norm_mul, norm_eC, one_mul]
  have h1 : ‖eC (x - y) - 1‖ ≤ |2 * Real.pi * (x - y)| := by
    unfold eC
    set θ : ℝ := 2 * Real.pi * (x - y)
    have harg : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((x - y : ℝ) : ℂ) = (θ : ℂ) * Complex.I := by
      dsimp [θ]; push_cast; ring
    rw [harg]
    have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.I_im, sub_zero, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im,
        Complex.mul_im, mul_one, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
      have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have h := Real.cos_two_mul (θ / 2)
        have hs := Real.sin_sq_add_cos_sq (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring] at h; linarith
      have hsc := Real.sin_sq_add_cos_sq θ
      nlinarith
    have habs : |2 * Real.sin (θ / 2)| ≤ |θ| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
      linarith
    have hsq_le : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
      rw [hsq, ← sq_abs (2 * Real.sin (θ / 2))]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    nlinarith [norm_nonneg (Complex.exp ((θ : ℂ) * Complex.I) - 1), abs_nonneg θ]
  refine h1.trans ?_
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have hpi : 2 * Real.pi ≤ 7 := by linarith [Real.pi_lt_d4]
  exact mul_le_mul_of_nonneg_right hpi (abs_nonneg _)


/-! ## Section 2: Dirichlet's Approximation Theorem (Pigeonhole) -/

/-- Classical Dirichlet approximation: for any `α : ℝ` and `Q ≥ 1`, there exist coprime `a : ℤ`, `q : ℕ`
with `1 ≤ q ≤ Q` and `|α - a / q| ≤ 1 / (q * Q)`. -/
lemma dirichlet_approx (α : ℝ) {Q : ℕ} (hQ : 1 ≤ Q) :
    ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ Q ∧ Nat.Coprime a.natAbs q ∧
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (Q : ℝ)) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  let bucket : Fin (Q + 1) → Fin Q := fun k =>
    ⟨⌊(Q : ℝ) * Int.fract ((k.val : ℝ) * α)⌋₊, by
      have hlt : (Q : ℝ) * Int.fract ((k.val : ℝ) * α) < (Q : ℝ) := by
        have hfr := Int.fract_lt_one ((k.val : ℝ) * α)
        nlinarith
      exact (Nat.floor_lt (mul_nonneg hQ_pos.le (Int.fract_nonneg _))).mpr hlt⟩
  have hcard : Fintype.card (Fin Q) < Fintype.card (Fin (Q + 1)) := by simp
  obtain ⟨k₁, k₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  have hval_ne : k₁.val ≠ k₂.val := fun h => hne (Fin.ext h)
  -- Order (i, j) so i < j
  have hex_ord : ∃ i j : ℕ, i < j ∧ j ≤ Q ∧
      ⌊(Q : ℝ) * Int.fract ((i : ℝ) * α)⌋₊ = ⌊(Q : ℝ) * Int.fract ((j : ℝ) * α)⌋₊ := by
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact ⟨k₁.val, k₂.val, hlt, Nat.lt_succ_iff.mp k₂.isLt, congrArg Fin.val heq⟩
    · exact ⟨k₂.val, k₁.val, hgt, Nat.lt_succ_iff.mp k₁.isLt, (congrArg Fin.val heq).symm⟩
  obtain ⟨i, j, hij, hjQ, hfl_eq⟩ := hex_ord
  let q₀ : ℕ := j - i
  let a₀ : ℤ := ⌊(j : ℝ) * α⌋ - ⌊(i : ℝ) * α⌋
  have hq₀_pos : 1 ≤ q₀ := by dsimp [q₀]; omega
  have hq₀_le : q₀ ≤ Q := by dsimp [q₀]; omega
  have hdiff_lt : |(q₀ : ℝ) * α - (a₀ : ℝ)| ≤ 1 / (Q : ℝ) := by
    have hfr_eq : (q₀ : ℝ) * α - (a₀ : ℝ) =
        Int.fract ((j : ℝ) * α) - Int.fract ((i : ℝ) * α) := by
      have hqR : (q₀ : ℝ) = (j : ℝ) - (i : ℝ) := by
        dsimp [q₀]; rw [Nat.cast_sub hij.le]
      dsimp [a₀]; rw [hqR, Int.cast_sub, Int.fract, Int.fract]; ring
    rw [hfr_eq]
    have hmul_abs : |(Q : ℝ) * Int.fract ((j : ℝ) * α) - (Q : ℝ) * Int.fract ((i : ℝ) * α)| ≤ 1 := by
      set b : ℕ := ⌊(Q : ℝ) * Int.fract ((i : ℝ) * α)⌋₊
      have hi_lo : (b : ℝ) ≤ (Q : ℝ) * Int.fract ((i : ℝ) * α) :=
        Nat.floor_le (mul_nonneg hQ_pos.le (Int.fract_nonneg _))
      have hi_hi : (Q : ℝ) * Int.fract ((i : ℝ) * α) < (b : ℝ) + 1 := Nat.lt_floor_add_one _
      have hj_lo : (b : ℝ) ≤ (Q : ℝ) * Int.fract ((j : ℝ) * α) := by
        rw [hfl_eq]; exact Nat.floor_le (mul_nonneg hQ_pos.le (Int.fract_nonneg _))
      have hj_hi : (Q : ℝ) * Int.fract ((j : ℝ) * α) < (b : ℝ) + 1 := by
        rw [hfl_eq]; exact Nat.lt_floor_add_one _
      rw [abs_le]; constructor <;> linarith
    have hfac : (Q : ℝ) * Int.fract ((j : ℝ) * α) - (Q : ℝ) * Int.fract ((i : ℝ) * α) =
        (Q : ℝ) * (Int.fract ((j : ℝ) * α) - Int.fract ((i : ℝ) * α)) := by ring
    rw [hfac, abs_mul, abs_of_pos hQ_pos] at hmul_abs
    exact (le_div_iff₀' hQ_pos).mpr (by linarith)
  -- Reduce fraction a₀ / q₀
  let g : ℕ := Nat.gcd a₀.natAbs q₀
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a₀.natAbs (by omega)
  let q : ℕ := q₀ / g
  let a : ℤ := a₀ / (g : ℤ)
  have hg_dvd_q₀ : g ∣ q₀ := Nat.gcd_dvd_right _ _
  have hg_dvd_a₀ : (g : ℤ) ∣ a₀ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hq_mul : g * q = q₀ := Nat.mul_div_cancel' hg_dvd_q₀
  have ha_mul : (g : ℤ) * a = a₀ := Int.mul_ediv_cancel' hg_dvd_a₀
  have hq_pos : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h0 | hp
    · rw [h0, mul_zero] at hq_mul; omega
    · exact hp
  have hq_le : q ≤ Q := (Nat.div_le_self q₀ g).trans hq₀_le
  have hcop : Nat.Coprime a.natAbs q := by
    have ha_nat : a.natAbs = a₀.natAbs / g := by
      have h1 : g * a.natAbs = a₀.natAbs := by
        have := congrArg Int.natAbs ha_mul
        simpa [Int.natAbs_mul, Int.natAbs_natCast] using this
      rw [← h1, Nat.mul_div_cancel_left _ hg_pos]
    rw [ha_nat]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  have hfrac_eq : (a : ℝ) / (q : ℝ) = (a₀ : ℝ) / (q₀ : ℝ) := by
    have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hq₀R : (q₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : q₀ ≠ 0)
    have h1 : (g : ℝ) * (q : ℝ) = (q₀ : ℝ) := by exact_mod_cast hq_mul
    have h2 : (g : ℝ) * (a : ℝ) = (a₀ : ℝ) := by exact_mod_cast ha_mul
    rw [← h1, ← h2]; field_simp [hgR, hqR]
  refine ⟨a, q, hq_pos, hq_le, hcop, ?_⟩
  rw [hfrac_eq]
  have hq₀_posR : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pos
  have hdiv : |α - (a₀ : ℝ) / (q₀ : ℝ)| = |(q₀ : ℝ) * α - (a₀ : ℝ)| / (q₀ : ℝ) := by
    rw [show α - (a₀ : ℝ) / (q₀ : ℝ) = ((q₀ : ℝ) * α - (a₀ : ℝ)) / (q₀ : ℝ) by
      field_simp [hq₀_posR.ne'], abs_div, abs_of_pos hq₀_posR]
  rw [hdiv]
  have h1 : |(q₀ : ℝ) * α - (a₀ : ℝ)| / (q₀ : ℝ) ≤ (1 / (Q : ℝ)) / (q₀ : ℝ) :=
    div_le_div_of_nonneg_right hdiff_lt hq₀_posR.le
  refine h1.trans ?_
  rw [div_div, mul_comm (Q : ℝ) (q₀ : ℝ)]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_le_self q₀ g) hQ_pos.le)

/-! ## Section 3: Abel Summation, `q`-Smooth Factorization & Character Expansion -/

/-- Abel summation by parts for `∑_{n=1}^M a(n) * eC(β * n)`. -/
lemma norm_sum_mul_eC_le_abel (a : ℕ → ℂ) (β : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    ‖∑ n ∈ Finset.Icc 1 M, a n * eC (β * (n : ℝ))‖ ≤
      ‖∑ n ∈ Finset.Icc 1 M, a n‖ +
      7 * |β| * ∑ u ∈ Finset.Icc 1 (M - 1), ‖∑ n ∈ Finset.Icc 1 u, a n‖ := by
  let S : ℕ → ℂ := fun u => ∑ n ∈ Finset.Icc 1 u, a n
  have habel : (∑ n ∈ Finset.Icc 1 M, a n * eC (β * (n : ℝ))) =
      S M * eC (β * (M : ℝ)) +
      ∑ u ∈ Finset.Icc 1 (M - 1), S u * (eC (β * (u : ℝ)) - eC (β * ((u + 1 : ℕ) : ℝ))) := by
    induction M with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp [S]
      · have hk1 : 1 ≤ k := by omega
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hIcc_m : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot1 : k + 1 ∉ Finset.Icc 1 k := by simp
        have hnot2 : k ∉ Finset.Icc 1 (k - 1) := by simp; omega
        rw [hIcc, Finset.sum_insert hnot1, ih hk1]
        simp only [Nat.add_sub_cancel]
        rw [hIcc_m, Finset.sum_insert hnot2]
        have hSk : S (k + 1) = a (k + 1) + S k := by
          dsimp [S]; rw [hIcc, Finset.sum_insert hnot1]
        rw [hSk]
        ring
  rw [habel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_eC, mul_one]
  refine add_le_add le_rfl ?_
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [norm_mul]
  have hdiff : ‖eC (β * (u : ℝ)) - eC (β * ((u + 1 : ℕ) : ℝ))‖ ≤ 7 * |β| := by
    have h1 := norm_eC_sub_eC_le (β * (u : ℝ)) (β * ((u + 1 : ℕ) : ℝ))
    have heq : β * (u : ℝ) - β * ((u + 1 : ℕ) : ℝ) = -β := by push_cast; ring
    rwa [heq, abs_neg] at h1
  calc
    ‖S u‖ * ‖eC (β * (u : ℝ)) - eC (β * ((u + 1 : ℕ) : ℝ))‖
      ≤ ‖S u‖ * (7 * |β|) := mul_le_mul_of_nonneg_left hdiff (norm_nonneg _)
    _ = 7 * |β| * ‖S u‖ := by ring

/-- Upper bound `∏_{p ∈ q.primeFactors} (1 - p^(-1/2))⁻¹ ≤ 4096 * q^(1/4)` for all `1 ≤ q`. -/
lemma prod_inv_one_sub_rpow_half_le {q : ℕ} (hq : 1 ≤ q) :
    (∏ p ∈ q.primeFactors, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) ≤ 4096 * (q : ℝ) ^ (1 / 4 : ℝ) := by
  let S_sm := q.primeFactors.filter (fun p => p < 16)
  let S_bg := q.primeFactors.filter (fun p => ¬ p < 16)
  have hsplit : (∏ p ∈ q.primeFactors, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) =
      (∏ p ∈ S_sm, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) *
      (∏ p ∈ S_bg, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) :=
    (Finset.prod_filter_mul_prod_filter_not q.primeFactors (fun p => p < 16) _).symm
  rw [hsplit]
  have h1m_pos : ∀ p ∈ q.primeFactors, 0 < 1 - (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    have hlt : (p : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
      rw [Real.rpow_neg (by positivity), inv_lt_one_iff₀]
      right; exact Real.one_lt_rpow (by linarith) (by norm_num)
    linarith
  have hsm_bd : (∏ p ∈ S_sm, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) ≤
      4096 * ∏ p ∈ S_sm, (p : ℝ) ^ (1 / 4 : ℝ) := by
    have hterm : ∀ p ∈ S_sm, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ≤ 4 * (p : ℝ) ^ (1 / 4 : ℝ) := by
      intro p hp
      have hpq := (Finset.mem_filter.mp hp).1
      have hpp := Nat.prime_of_mem_primeFactors hpq
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
      have hge14 : (1 / 4 : ℝ) ≤ 1 - (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have hsq : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
          have h1 : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by norm_num)
          refine h1.trans ?_
          have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 2)⁻¹ := by
            rw [Real.rpow_neg (by norm_num), Real.sqrt_eq_rpow]
          rw [h2]
          have hrt : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
            rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
          have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 4 / 3) hrt
          norm_num at hinv; linarith
        linarith
      have hinv4 : (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ≤ 4 := by
        have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hge14
        norm_num at h; exact h
      have hp14 : (1 : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      nlinarith
    have hprod1 := prod_le_prod_nonneg (s := S_sm)
      (fun p hp => inv_nonneg.mpr (h1m_pos p (Finset.mem_filter.mp hp).1).le) hterm
    rw [Finset.prod_mul_distrib, Finset.prod_const] at hprod1
    have hcard6 : S_sm.card ≤ 6 := by
      have hsub : S_sm ⊆ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by
        intro p hp
        obtain ⟨hpq, hlt⟩ := Finset.mem_filter.mp hp
        have hpp := Nat.prime_of_mem_primeFactors hpq
        have : p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by
          interval_cases p <;> first | exact absurd hpp (by decide) | decide
        exact this
      exact (Finset.card_le_card hsub).trans (by decide)
    have h46 : (4 : ℝ) ^ S_sm.card ≤ 4096 := by
      calc (4 : ℝ) ^ S_sm.card ≤ (4 : ℝ) ^ 6 := pow_le_pow_right₀ (by norm_num) hcard6
        _ = 4096 := by norm_num
    exact hprod1.trans (mul_le_mul_of_nonneg_right h46 (Finset.prod_nonneg fun _ _ => by positivity))
  have hbg_bd : (∏ p ∈ S_bg, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) ≤
      ∏ p ∈ S_bg, (p : ℝ) ^ (1 / 4 : ℝ) := by
    refine prod_le_prod_nonneg (fun p hp => inv_nonneg.mpr (h1m_pos p (Finset.mem_filter.mp hp).1).le) ?_
    intro p hp
    have hge16 : (16 : ℝ) ≤ (p : ℝ) := by
      have := (Finset.mem_filter.mp hp).2; exact_mod_cast (show 16 ≤ p by omega)
    have hinv_le2 : (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ≤ 2 := by
      have h1 : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
        have h16 : (16 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 4 := by
          rw [Real.rpow_neg (by norm_num), show (16 : ℝ) = 4 ^ (2 : ℕ) by norm_num,
            ← Real.rpow_natCast (4 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
          norm_num
        have hle := Real.rpow_le_rpow_of_nonpos (by norm_num) hge16 (by norm_num : (-(1 / 2 : ℝ)) ≤ 0)
        linarith
      have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : 1 / 2 ≤ 1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))
      norm_num at h2; exact h2
    have h2_le_p14 : (2 : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by
      have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
        rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 4,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [← h16]
      exact Real.rpow_le_rpow (by norm_num) hge16 (by norm_num)
    linarith
  have hmul := mul_le_mul hsm_bd hbg_bd (Finset.prod_nonneg fun p hp => inv_nonneg.mpr (h1m_pos p (Finset.mem_filter.mp hp).1).le) (by positivity)
  refine hmul.trans ?_
  dsimp only [S_sm, S_bg]
  rw [mul_assoc, Finset.prod_filter_mul_prod_filter_not q.primeFactors (fun p => p < 16) (fun p => (p : ℝ) ^ (1 / 4 : ℝ))]
  have hprod_le_q : (∏ p ∈ q.primeFactors, (p : ℝ) ^ (1 / 4 : ℝ)) ≤ (q : ℝ) ^ (1 / 4 : ℝ) := by
    have hprod_rpow : ∀ S : Finset ℕ, (∏ p ∈ S, (p : ℝ) ^ (1 / 4 : ℝ)) = ((∏ p ∈ S, p : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s' ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Nat.cast_mul,
          Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    rw [hprod_rpow]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)) (by norm_num)
  exact mul_le_mul_of_nonneg_left hprod_le_q (by norm_num)

/-- Finite `q`-smooth reciprocal square-root sum bound:
`∑_{d ∈ Icc 1 U, d.primeFactors ⊆ q.primeFactors} d^(-1/2) ≤ 4096 * q^(1/4)`. -/
lemma sum_rpow_neg_half_smooth_le {q : ℕ} (hq : 1 ≤ q) (U : ℕ) :
    (∑ d ∈ (Finset.Icc 1 U).filter (fun d => d.primeFactors ⊆ q.primeFactors),
      (d : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 4096 * (q : ℝ) ^ (1 / 4 : ℝ) := by
  have hprod_eq : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → ∀ K : ℕ,
      (∑ d ∈ (Finset.Icc 1 (∏ p ∈ S, p ^ K)).filter (fun d => d.primeFactors ⊆ S ∧ ∀ p ∈ S, d.factorization p ≤ K),
        (d : ℝ) ^ (-(1 / 2 : ℝ))) =
      ∏ p ∈ S, ∑ k ∈ Finset.range (K + 1), ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ k := by
    intro S hS K
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      have hset : (Finset.Icc 1 1).filter (fun d => d.primeFactors ⊆ ∅ ∧ ∀ p ∈ (∅ : Finset ℕ), d.factorization p ≤ K) = {1} := by
        ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨h1, h2⟩, _⟩; omega
        · rintro rfl; simp
      rw [hset, Finset.sum_singleton]; norm_num
    | insert r s' hr ih =>
      have hrp : Nat.Prime r := hS r (Finset.mem_insert_self r s')
      have hs'p : ∀ p ∈ s', Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
      conv_rhs => rw [Finset.prod_insert hr, ← ih hs'p]
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      symm
      refine Finset.sum_bij (fun km _ => r ^ km.1 * km.2) ?_ ?_ ?_ ?_
      · intro km hkm
        obtain ⟨hk, hm⟩ := Finset.mem_product.mp hkm
        have hk_le : km.1 ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        obtain ⟨hmI, hmpf, hmfac⟩ := Finset.mem_filter.mp hm
        obtain ⟨hm1, hmhi⟩ := Finset.mem_Icc.mp hmI
        have hr_nd : ¬ r ∣ km.2 := fun hd => hr (hmpf (Nat.mem_primeFactors.mpr ⟨hrp, hd, by omega⟩))
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos (pow_pos hrp.pos _) (by omega), ?_⟩, ?_, ?_⟩
        · rw [Finset.prod_insert hr]; exact Nat.mul_le_mul (Nat.pow_le_pow_right hrp.pos hk_le) hmhi
        · intro p hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          rcases hpp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp) with hd1 | hd2
          · have heq : p = r := (Nat.prime_dvd_prime_iff_eq hpp hrp).mp (hpp.dvd_of_dvd_pow hd1)
            exact heq ▸ Finset.mem_insert_self r s'
          · exact Finset.mem_insert_of_mem (hmpf (Nat.mem_primeFactors.mpr ⟨hpp, hd2, by omega⟩))
        · intro p hp
          rw [Nat.factorization_mul (pow_pos hrp.pos _).ne' (by omega), Finsupp.add_apply]
          rcases Finset.mem_insert.mp hp with hpr | hps'
          · rw [hpr]
            rw [Nat.factorization_eq_zero_of_not_dvd hr_nd, add_zero, Nat.factorization_pow,
              Finsupp.smul_apply, smul_eq_mul, hrp.factorization_self, mul_one]; exact hk_le
          · have hne : p ≠ r := fun heq => hr (heq ▸ hps')
            have hr0 : (r ^ km.1).factorization p = 0 := by
              rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                Nat.factorization_eq_zero_of_not_dvd (fun hd => hne ((Nat.prime_dvd_prime_iff_eq (hs'p p hps') hrp).mp hd)),
                mul_zero]
            rw [hr0, zero_add]; exact hmfac p hps'
      · intro x₁ h1 x₂ h2 heq
        obtain ⟨_, hm1⟩ := Finset.mem_product.mp h1
        obtain ⟨_, hm2⟩ := Finset.mem_product.mp h2
        have h1p : 0 < x₁.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm1).1).1
        have h2p : 0 < x₂.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm2).1).1
        have hrnd1 : ¬ r ∣ x₁.2 := fun hd => hr ((Finset.mem_filter.mp hm1).2.1 (Nat.mem_primeFactors.mpr ⟨hrp, hd, by omega⟩))
        have hrnd2 : ¬ r ∣ x₂.2 := fun hd => hr ((Finset.mem_filter.mp hm2).2.1 (Nat.mem_primeFactors.mpr ⟨hrp, hd, by omega⟩))
        have hk_eq : x₁.1 = x₂.1 := by
          have h := congrArg (fun n => n.factorization r) heq
          rw [Nat.factorization_mul (pow_pos hrp.pos _).ne' h1p.ne',
            Nat.factorization_mul (pow_pos hrp.pos _).ne' h2p.ne',
            Finsupp.add_apply, Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hrnd1, Nat.factorization_eq_zero_of_not_dvd hrnd2, add_zero, add_zero,
            Nat.factorization_pow, Nat.factorization_pow,
            Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
            hrp.factorization_self, mul_one, mul_one] at h
          exact h
        exact Prod.ext hk_eq (Nat.eq_of_mul_eq_mul_left (pow_pos hrp.pos _) (by rwa [hk_eq] at heq))
      · intro n hn
        obtain ⟨hI, hpf, hfac⟩ := Finset.mem_filter.mp hn
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hI).1
        have hn0 : n ≠ 0 := by omega
        set k : ℕ := n.factorization r
        set m : ℕ := n / r ^ k
        have hpow_dvd : r ^ k ∣ n := Nat.ordProj_dvd n r
        have hmul_eq : r ^ k * m = n := Nat.mul_div_cancel' hpow_dvd
        have hm_pos : 0 < m := by
          rcases Nat.eq_zero_or_pos m with h0 | hp
          · rw [h0, mul_zero] at hmul_eq; omega
          · exact hp
        have hm_pf : m.primeFactors ⊆ s' := fun p hp => by
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hpd := Nat.dvd_of_mem_primeFactors hp
          rcases Finset.mem_insert.mp (hpf (Nat.mem_primeFactors.mpr ⟨hpp, hpd.trans (Nat.div_dvd_of_dvd hpow_dvd), hn0⟩)) with rfl | hps'
          · exact absurd hpd (Nat.not_dvd_ordCompl hrp hn0)
          · exact hps'
        have hm_fac : ∀ p ∈ s', m.factorization p ≤ K := fun p hps' =>
          ((Nat.factorization_le_iff_dvd hm_pos.ne' hn0).mpr (Nat.div_dvd_of_dvd hpow_dvd) p).trans
            (hfac p (Finset.mem_insert_of_mem hps'))
        have hm_hi : m ≤ ∏ p ∈ s', p ^ K := by
          rw [Nat.prod_primeFactors_pow_factorization hm_pos.ne']
          calc
            ∏ p ∈ m.primeFactors, p ^ m.factorization p
              ≤ ∏ p ∈ m.primeFactors, p ^ K :=
                Finset.prod_le_prod fun p hp => Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (hm_fac p (hm_pf hp))
            _ ≤ ∏ p ∈ s', p ^ K :=
                Finset.prod_le_prod_of_subset_of_one_le hm_pf fun p hps' _ => Nat.one_le_pow K p (hs'p p hps').pos
        exact ⟨(k, m), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hfac r (Finset.mem_insert_self r s'))),
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_hi⟩, hm_pf, hm_fac⟩⟩, hmul_eq⟩
      · intro km hkm
        obtain ⟨_, hm⟩ := Finset.mem_product.mp hkm
        have hm1 : 1 ≤ km.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
        push_cast
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (r : ℝ) km.1,
          ← Real.rpow_mul (by positivity), ← Real.rpow_natCast ((r : ℝ) ^ (-(1 / 2 : ℝ))) km.1,
          ← Real.rpow_mul (by positivity), mul_comm ((km.1 : ℝ)) (-(1 / 2 : ℝ))]
  have hsub : (Finset.Icc 1 U).filter (fun d => d.primeFactors ⊆ q.primeFactors) ⊆
      (Finset.Icc 1 (∏ p ∈ q.primeFactors, p ^ U)).filter
        (fun d => d.primeFactors ⊆ q.primeFactors ∧ ∀ p ∈ q.primeFactors, d.factorization p ≤ U) := by
    intro d hd
    obtain ⟨hI, hpf⟩ := Finset.mem_filter.mp hd
    obtain ⟨hd1, hdU⟩ := Finset.mem_Icc.mp hI
    have hfac : ∀ p ∈ q.primeFactors, d.factorization p ≤ U := fun p hp => by
      have hpp := Nat.prime_of_mem_primeFactors hp
      have h1 : d.factorization p < p ^ d.factorization p := Nat.lt_pow_self hpp.one_lt
      have h2 : p ^ d.factorization p ≤ d := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd d p)
      omega
    have hd_hi : d ≤ ∏ p ∈ q.primeFactors, p ^ U := by
      rw [Nat.prod_primeFactors_pow_factorization (by omega : d ≠ 0)]
      calc
        ∏ p ∈ d.primeFactors, p ^ d.factorization p
          ≤ ∏ p ∈ d.primeFactors, p ^ U :=
            Finset.prod_le_prod fun p hp => Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (hfac p (hpf hp))
        _ ≤ ∏ p ∈ q.primeFactors, p ^ U :=
            Finset.prod_le_prod_of_subset_of_one_le hpf fun p hp _ => Nat.one_le_pow U p (Nat.prime_of_mem_primeFactors hp).pos
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hd_hi⟩, hpf, hfac⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  rw [hprod_eq q.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) U]
  refine (prod_le_prod_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) ?_).trans
    (prod_inv_one_sub_rpow_half_le hq)
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
  have hr_lt : (p : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
    rw [Real.rpow_neg (by positivity), inv_lt_one_iff₀]
    right; exact Real.one_lt_rpow (by linarith) (by norm_num)
  rw [geom_sum_eq hr_lt.ne]
  have hrew : (((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ (U + 1) - 1) / ((p : ℝ) ^ (-(1 / 2 : ℝ)) - 1) =
      (1 - ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ (U + 1)) / (1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) := by
    rw [← neg_div_neg_eq]; congr 1 <;> ring
  rw [hrew, inv_eq_one_div]
  exact div_le_div_of_nonneg_right
    (by linarith [pow_nonneg (show (0 : ℝ) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) by positivity) (U + 1)]) (by linarith)

/-- `q`-smooth factorization of a sum over `Icc 1 u`: every `n` splits uniquely as `d * m` with
`d.primeFactors ⊆ q.primeFactors` and `Nat.Coprime m q`. -/
lemma sum_Icc_eq_sum_smooth_coprime {u q : ℕ} (hq : 1 ≤ q) (F : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 u, F n) =
      ∑ d ∈ (Finset.Icc 1 u).filter (fun d => d.primeFactors ⊆ q.primeFactors),
        ∑ m ∈ (Finset.Icc 1 (u / d)).filter (fun m => Nat.Coprime m q), F (d * m) := by
  have hsig :
      (∑ d ∈ (Finset.Icc 1 u).filter (fun d => d.primeFactors ⊆ q.primeFactors),
        ∑ m ∈ (Finset.Icc 1 (u / d)).filter (fun m => Nat.Coprime m q), F (d * m)) =
      ∑ dm ∈ ((Finset.Icc 1 u).filter (fun d => d.primeFactors ⊆ q.primeFactors)).sigma
        (fun d => (Finset.Icc 1 (u / d)).filter (fun m => Nat.Coprime m q)), F (dm.1 * dm.2) :=
    (Finset.sum_sigma _ _ (fun dm : Σ _ : ℕ, ℕ => F (dm.1 * dm.2))).symm
  rw [hsig]
  symm
  refine Finset.sum_bij (fun dm _ => dm.1 * dm.2) ?_ ?_ ?_ ?_
  · intro dm hdm
    obtain ⟨hd, hm⟩ := Finset.mem_sigma.mp hdm
    have hd1 : 1 ≤ dm.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    obtain ⟨hmI, _⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hmu⟩ := Finset.mem_Icc.mp hmI
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 hm1, (Nat.mul_le_mul_left dm.1 hmu).trans (Nat.mul_div_le u dm.1)⟩
  · intro x₁ h1 x₂ h2 heq
    obtain ⟨hd1, hm1⟩ := Finset.mem_sigma.mp h1
    obtain ⟨hd2, hm2⟩ := Finset.mem_sigma.mp h2
    have h1p : 0 < x₁.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd1).1).1
    have h2p : 0 < x₂.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd2).1).1
    have hm1p : 0 < x₁.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm1).1).1
    have hm2p : 0 < x₂.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm2).1).1
    have hpf1 := (Finset.mem_filter.mp hd1).2
    have hpf2 := (Finset.mem_filter.mp hd2).2
    have hcop1 := (Finset.mem_filter.mp hm1).2
    have hcop2 := (Finset.mem_filter.mp hm2).2
    have hd_eq : x₁.1 = x₂.1 := by
      have hfac_eq : ∀ p, x₁.1.factorization p = x₂.1.factorization p := by
        intro p
        by_cases hpq : p ∈ q.primeFactors
        · have hpp := Nat.prime_of_mem_primeFactors hpq
          have hpq_dvd := Nat.dvd_of_mem_primeFactors hpq
          have hm10 : x₁.2.factorization p = 0 :=
            Nat.factorization_eq_zero_of_not_dvd fun hd =>
              hpp.not_dvd_one (hcop1.gcd_eq_one ▸ Nat.dvd_gcd hd hpq_dvd)
          have hm20 : x₂.2.factorization p = 0 :=
            Nat.factorization_eq_zero_of_not_dvd fun hd =>
              hpp.not_dvd_one (hcop2.gcd_eq_one ▸ Nat.dvd_gcd hd hpq_dvd)
          have h := congrArg (fun n => n.factorization p) heq
          rw [Nat.factorization_mul h1p.ne' hm1p.ne', Nat.factorization_mul h2p.ne' hm2p.ne',
            Finsupp.add_apply, Finsupp.add_apply, hm10, hm20, add_zero, add_zero] at h
          exact h
        · have h10 : x₁.1.factorization p = 0 := by
            by_contra hne
            exact hpq (hpf1 (Nat.support_factorization x₁.1 ▸ Finsupp.mem_support_iff.mpr hne))
          have h20 : x₂.1.factorization p = 0 := by
            by_contra hne
            exact hpq (hpf2 (Nat.support_factorization x₂.1 ▸ Finsupp.mem_support_iff.mpr hne))
          rw [h10, h20]
      exact Nat.factorization_inj h1p.ne' h2p.ne' (Finsupp.ext hfac_eq)
    have hm_eq : x₁.2 = x₂.2 := Nat.eq_of_mul_eq_mul_left h2p (by rwa [hd_eq] at heq)
    exact Sigma.ext hd_eq (heq_of_eq hm_eq)
  · intro n hn
    obtain ⟨hn1, hnu⟩ := Finset.mem_Icc.mp hn
    have hn0 : n ≠ 0 := by omega
    let d : ℕ := ∏ p ∈ q.primeFactors, p ^ n.factorization p
    have hd_pos : 1 ≤ d := Finset.one_le_prod fun p hp =>
      Nat.one_le_pow _ p (Nat.prime_of_mem_primeFactors hp).pos
    have hd_dvd : d ∣ n := by
      have hprod_n := Nat.prod_primeFactors_pow_factorization hn0
      have hsub : q.primeFactors ∩ n.primeFactors ⊆ n.primeFactors := Finset.inter_subset_right
      have hd_eq_inter : d = ∏ p ∈ q.primeFactors ∩ n.primeFactors, p ^ n.factorization p := by
        symm
        refine Finset.prod_subset Finset.inter_subset_left fun p _ hnot => ?_
        have hnot_n : p ∉ n.primeFactors := fun hpn => hnot (Finset.mem_inter.mpr ⟨‹_›, hpn⟩)
        have h0 : n.factorization p = 0 := by
          by_contra hne
          exact hnot_n (Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr hne)
        rw [h0, pow_zero]
      rw [hd_eq_inter]
      conv_rhs => rw [hprod_n]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
    let m : ℕ := n / d
    have hdm : d * m = n := Nat.mul_div_cancel' hd_dvd
    have hm_pos : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h0 | hp
      · rw [h0, mul_zero] at hdm; omega
      · exact hp
    have hd_pf : d.primeFactors ⊆ q.primeFactors := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      have hprod_dvd : ∀ s : Finset ℕ, p ∣ (∏ r ∈ s, r ^ n.factorization r) →
          ∃ r ∈ s, p ∣ r ^ n.factorization r := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [hpp.not_dvd_one]
        | insert a s' ha ih =>
          rw [Finset.prod_insert ha]; intro h
          rcases hpp.dvd_mul.mp h with h1 | h2
          · exact ⟨a, Finset.mem_insert_self a s', h1⟩
          · obtain ⟨r, hr, hpr⟩ := ih h2
            exact ⟨r, Finset.mem_insert_of_mem hr, hpr⟩
      obtain ⟨r, hr, hpr⟩ := hprod_dvd q.primeFactors hpd
      have hrp := Nat.prime_of_mem_primeFactors hr
      have heq : p = r := (Nat.prime_dvd_prime_iff_eq hpp hrp).mp (hpp.dvd_of_dvd_pow hpr)
      exact heq ▸ hr
    have hm_cop : Nat.Coprime m q := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      let p := (Nat.gcd m q).minFac
      have hpp : Nat.Prime p := Nat.minFac_prime hne
      have hpm : p ∣ m := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left m q)
      have hpq : p ∣ q := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right m q)
      have hp_mem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpq, by omega⟩
      have hfac_m : 1 ≤ m.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        (Nat.support_factorization m ▸ Nat.mem_primeFactors.mpr ⟨hpp, hpm, by omega⟩))
      have hfac_d : n.factorization p ≤ d.factorization p := by
        have hpow_dvd_d : p ^ n.factorization p ∣ d :=
          Finset.dvd_prod_of_mem (fun r => r ^ n.factorization r) hp_mem
        exact (hpp.pow_dvd_iff_le_factorization (by omega)).mp hpow_dvd_d
      have hfac_n : n.factorization p = d.factorization p + m.factorization p := by
        rw [← hdm, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
      omega
    have hd_le_u : d ≤ u := (Nat.le_of_dvd (by omega) hd_dvd).trans hnu
    have hm_le_ud : m ≤ u / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm, hdm]; exact hnu)
    exact ⟨⟨d, m⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le_u⟩, hd_pf⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le_ud⟩, hm_cop⟩⟩, hdm⟩
  · intro _ _; rfl

/-- Additive-to-multiplicative character expansion on coprime integers mod `r` (`1 ≤ r`):
`‖∑_{m ∈ Icc 1 U, Coprime m q} f m * eC (a' * m / r)‖ ≤ ∑ χ : DirichletCharacter ℂ r, ‖∑_{m ∈ Icc 1 U} h_χ m‖`. -/
lemma norm_sum_coprime_eC_le_sum_chars {r q U : ℕ} (hr : 1 ≤ r) (hrq : r ∣ q)
    (a' : ℤ) (f : ℕ → ℂ) :
    have : NeZero r := ⟨by omega⟩
    ‖∑ m ∈ (Finset.Icc 1 U).filter (fun m => Nat.Coprime m q), f m * eC ((a' : ℝ) * (m : ℝ) / (r : ℝ))‖ ≤
      ∑ χ : DirichletCharacter ℂ r,
        ‖∑ m ∈ Finset.Icc 1 U, (if Nat.Coprime m q then f m else 0) * χ (m : ZMod r)‖ := by
  have : NeZero r := ⟨by omega⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hphi_pos : 0 < r.totient := Nat.totient_pos.mpr hr
  have hphi_ne : (r.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hphi_pos.ne'
  let UnitsR := (Finset.univ : Finset (ZMod r)).filter IsUnit
  have hUnits_card : UnitsR.card = r.totient := by
    have h1 : UnitsR.card = Fintype.card (ZMod r)ˣ := by
      change UnitsR.card = (Finset.univ : Finset (ZMod r)ˣ).card
      refine Finset.card_bij (fun b hb => (Finset.mem_filter.mp hb).2.unit) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro b₁ h1 b₂ h2 heq
        have := congrArg Units.val heq
        simpa [IsUnit.unit_spec] using this
      · intro u _
        refine ⟨(u : ZMod r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩, ?_⟩
        ext; simp
    rw [h1, ZMod.card_units_eq_totient]
  -- Coefficient c_χ = (φ(r))⁻¹ * ∑_{b ∈ UnitsR} eC(a' * b.val / r) * χ(b⁻¹)
  let cχ : DirichletCharacter ℂ r → ℂ := fun χ =>
    (r.totient : ℂ)⁻¹ * ∑ b ∈ UnitsR, eC ((a' : ℝ) * ((b.val : ℕ) : ℝ) / (r : ℝ)) * χ b⁻¹
  have hcχ_norm : ∀ χ : DirichletCharacter ℂ r, ‖cχ χ‖ ≤ 1 := by
    intro χ
    dsimp [cχ]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ b ∈ UnitsR, eC ((a' : ℝ) * ((b.val : ℕ) : ℝ) / (r : ℝ)) * χ b⁻¹‖ ≤ (r.totient : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      calc
        (∑ b ∈ UnitsR, ‖eC ((a' : ℝ) * ((b.val : ℕ) : ℝ) / (r : ℝ)) * χ b⁻¹‖)
          ≤ ∑ _b ∈ UnitsR, (1 : ℝ) := by
            refine Finset.sum_le_sum fun b _ => ?_
            rw [norm_mul, norm_eC, one_mul]
            exact DirichletCharacter.norm_le_one χ b⁻¹
        _ = (r.totient : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hUnits_card]
    have hphiR : (0 : ℝ) < (r.totient : ℝ) := by exact_mod_cast hphi_pos
    calc
      (r.totient : ℝ)⁻¹ * ‖∑ b ∈ UnitsR, _‖ ≤ (r.totient : ℝ)⁻¹ * (r.totient : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hphiR.le)
      _ = 1 := inv_mul_cancel₀ hphiR.ne'
  -- Exact identity for every m with Nat.Coprime m q
  have hexpand : ∀ m : ℕ, Nat.Coprime m q →
      eC ((a' : ℝ) * (m : ℝ) / (r : ℝ)) = ∑ χ : DirichletCharacter ℂ r, cχ χ * χ (m : ZMod r) := by
    intro m hcop_q
    have hcop_r : Nat.Coprime m r := hcop_q.coprime_dvd_right hrq
    have hunit : IsUnit (m : ZMod r) := (ZMod.isUnit_iff_coprime m r).mpr hcop_r
    have heC_mod : eC ((a' : ℝ) * (m : ℝ) / (r : ℝ)) =
        eC ((a' : ℝ) * ((((m : ZMod r).val : ℕ) : ℝ)) / (r : ℝ)) := by
      set qm : ℕ := m / r
      have hdiv : (m : ℕ) = (m : ZMod r).val + r * qm := by
        dsimp [qm]; rw [ZMod.val_natCast]; exact (Nat.mod_add_div m r).symm
      have harg : (a' : ℝ) * (m : ℝ) / (r : ℝ) =
          (a' : ℝ) * ((((m : ZMod r).val : ℕ) : ℝ)) / (r : ℝ) + ((a' * (qm : ℤ) : ℤ) : ℝ) := by
        have h1 : (m : ℝ) = (((m : ZMod r).val : ℕ) : ℝ) + (r : ℝ) * (qm : ℝ) := by
          exact_mod_cast hdiv
        rw [h1]; push_cast; field_simp [hr_pos.ne']
      rw [harg, eC_add_int]
    rw [heC_mod]
    have hrhs : (∑ χ : DirichletCharacter ℂ r, cχ χ * χ (m : ZMod r)) =
        (r.totient : ℂ)⁻¹ * ∑ b ∈ UnitsR,
          eC ((a' : ℝ) * ((b.val : ℕ) : ℝ) / (r : ℝ)) *
            ∑ χ : DirichletCharacter ℂ r, χ b⁻¹ * χ (m : ZMod r) := by
      dsimp [cχ]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => by ring
    rw [hrhs]
    have horth : (∑ b ∈ UnitsR,
          eC ((a' : ℝ) * ((b.val : ℕ) : ℝ) / (r : ℝ)) *
            ∑ χ : DirichletCharacter ℂ r, χ b⁻¹ * χ (m : ZMod r)) =
        eC ((a' : ℝ) * ((((m : ZMod r).val : ℕ) : ℝ)) / (r : ℝ)) * (r.totient : ℂ) := by
      have hmem : (m : ZMod r) ∈ UnitsR := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hunit⟩
      rw [Finset.sum_eq_single (m : ZMod r)]
      · rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hunit]; simp
      · intro b hb hne
        rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ (Finset.mem_filter.mp hb).2]
        simp [hne]
      · intro h; exact absurd hmem h
    rw [horth]
    field_simp [hphi_ne]
  -- Swap sums and apply triangle inequality
  have hsum_eq : (∑ m ∈ (Finset.Icc 1 U).filter (fun m => Nat.Coprime m q),
        f m * eC ((a' : ℝ) * (m : ℝ) / (r : ℝ))) =
      ∑ χ : DirichletCharacter ℂ r, cχ χ *
        ∑ m ∈ Finset.Icc 1 U, (if Nat.Coprime m q then f m else 0) * χ (m : ZMod r) := by
    have h1 : (∑ m ∈ (Finset.Icc 1 U).filter (fun m => Nat.Coprime m q),
          f m * eC ((a' : ℝ) * (m : ℝ) / (r : ℝ))) =
        ∑ m ∈ Finset.Icc 1 U, (if Nat.Coprime m q then f m else 0) *
          ∑ χ : DirichletCharacter ℂ r, cχ χ * χ (m : ZMod r) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs with hcop
      · rw [hexpand m hcop]
      · simp
    rw [h1]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ _ => ?_
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hsum_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => ?_)
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (hcχ_norm χ) (norm_nonneg _)).trans_eq (one_mul _)

/-- Star-inverse identity for complex Dirichlet characters: `star (χ⁻¹ x) = χ x`. -/
lemma dirichletChar_star_inv {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (x : ZMod r) :
    star ((χ⁻¹ : DirichletCharacter ℂ r) x) = χ x := by
  by_cases hu : IsUnit x
  · obtain ⟨u, rfl⟩ := hu
    have hord : 0 < orderOf u := orderOf_pos u
    have hpow : (χ (u : ZMod r)) ^ orderOf u = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one u]; simp
    have hnorm : ‖χ (u : ZMod r)‖ = 1 := by
      have h1 : ‖χ (u : ZMod r)‖ ^ orderOf u = 1 := by rw [← norm_pow, hpow, norm_one]
      have hnn := norm_nonneg (χ (u : ZMod r))
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ‖χ (u : ZMod r)‖ ^ orderOf u < 1 := pow_lt_one₀ hnn hlt hord.ne'
        linarith
      · have : 1 < ‖χ (u : ZMod r)‖ ^ orderOf u := one_lt_pow₀ hgt hord.ne'
        linarith
    have hmul_star : χ (u : ZMod r) * star (χ (u : ZMod r)) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
    have hmul_inv : χ (u : ZMod r) * (χ⁻¹ : DirichletCharacter ℂ r) (u : ZMod r) = 1 := by
      have h1 := MulChar.mul_apply χ χ⁻¹ (u : ZMod r)
      rw [mul_inv_cancel, MulChar.one_apply u.isUnit] at h1
      exact h1.symm
    have hne0 : χ (u : ZMod r) ≠ 0 := by intro h; rw [h, zero_mul] at hmul_star; exact zero_ne_one hmul_star
    have hinv_eq : (χ⁻¹ : DirichletCharacter ℂ r) (u : ZMod r) = star (χ (u : ZMod r)) :=
      mul_left_cancel₀ hne0 (hmul_inv.trans hmul_star.symm)
    rw [hinv_eq, star_star]
  · rw [MulChar.map_nonunit χ hu, MulChar.map_nonunit (χ⁻¹ : DirichletCharacter ℂ r) hu, star_zero]

/-- Elementary 3-line bound: `∑_{p ∈ q.primeFactors} 1 / p ≤ Real.log q` for `1 ≤ q`. -/
lemma sum_inv_primeFactors_le_log {q : ℕ} (hq : 1 ≤ q) :
    (∑ p ∈ q.primeFactors, (1 : ℝ) / (p : ℝ)) ≤ Real.log (q : ℝ) := by
  have hterm : ∀ p ∈ q.primeFactors, (1 : ℝ) / (p : ℝ) ≤ Real.log (p : ℝ) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    have h1 : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) hp2
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h3 : Real.log 2 ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hp2
    linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero),
    ← Nat.cast_prod]
  exact Real.log_le_log (by exact_mod_cast Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    (by exact_mod_cast Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q))


end

end Conjectures.Goldbach.Ogp07.Mrt
