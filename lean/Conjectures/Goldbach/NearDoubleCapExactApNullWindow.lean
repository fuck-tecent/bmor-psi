import Mathlib
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.MultiplicativeLargeSieve

namespace Conjectures.Goldbach.NearDoubleCapExactApNullWindowAux

open scoped BigOperators
open Finset

noncomputable section

/-! ### Section 1: GRH character-sum bound for prime-log weights `w X` -/

/-- Prime-log weight `w X n` supported on primes in `[3, X]`. -/
def wWeight (X n : ℕ) : ℝ :=
  if 3 ≤ n ∧ n ≤ X ∧ n.Prime then Real.log (n : ℝ) else 0

theorem log_natCast_nonneg (n : ℕ) : 0 ≤ Real.log (n : ℝ) := by
  rcases n with _ | n
  · simp
  · exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))

theorem ite_nonneg_zero (p : Prop) [Decidable p] {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ if p then a else 0 := by
  split_ifs
  · exact ha
  · exact le_rfl

theorem wWeight_nonneg (X n : ℕ) : 0 ≤ wWeight X n := by
  unfold wWeight
  exact ite_nonneg_zero _ (log_natCast_nonneg n)

theorem wWeight_le_log (X n : ℕ) : wWeight X n ≤ Real.log (X : ℝ) := by
  unfold wWeight
  split_ifs with h
  · exact Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast h.2.1)
  · exact log_natCast_nonneg X

theorem wWeight_eq_zero_of_not_prime {X n : ℕ} (hn : ¬ n.Prime) : wWeight X n = 0 := by
  unfold wWeight
  simp [hn]

theorem wWeight_eq_zero_of_le_two {X n : ℕ} (hn : n ≤ 2) : wWeight X n = 0 := by
  unfold wWeight
  have : ¬ (3 ≤ n) := by omega
  simp [this]

theorem wWeight_eq_zero_of_gt {X n : ℕ} (hn : X < n) : wWeight X n = 0 := by
  unfold wWeight
  have : ¬ (n ≤ X) := by omega
  simp [this]

/-- Unsmoothed GRH twisted von Mangoldt bound from `Conjectures.Goldbach.GrhProgressionError`. -/
theorem grh_twisted_vonMangoldt_bound (hGRH : Goldbach.GRH) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (Y : ℕ), 2 ≤ Y →
      ‖GoldbachProgression.twistedVonMangoldt χ Y - GoldbachProgression.principalMainTerm χ Y‖ ≤
        D * Real.sqrt (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 := by
  obtain ⟨D0, hD0, hEst⟩ := Goldbach.uniform_smoothed_dirichlet_estimate hGRH
  refine ⟨D0 + 2, by linarith, ?_⟩
  intro q _ χ Y hY
  let h : ℝ := Real.sqrt (Y : ℝ)
  let L : ℝ := Real.log (2 * (q : ℝ) * (Y : ℝ))
  let A : ℂ := ∑' n, GoldbachSmoothing.twistedCoefficient χ n * GoldbachSmoothing.cutoff (Y : ℝ) h n
  let M : ℂ := Goldbach.principalFlag χ * GoldbachSmoothing.kernel (Y : ℝ) h 1
  let S : ℂ := GoldbachProgression.twistedVonMangoldt χ Y
  let P : ℂ := GoldbachProgression.principalMainTerm χ Y
  have hYR : 2 ≤ (Y : ℝ) := by exact_mod_cast hY
  have hqR : 1 ≤ (q : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hh : 0 < h := Real.sqrt_pos.2 (by linarith)
  have hArg : 2 * (Y : ℝ) ≤ 2 * (q : ℝ) * (Y : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hL : 1 ≤ L := by
    have hlog2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hlog2
    have hlog4 : 1 ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    exact hlog4.trans (Real.log_le_log (by norm_num) ((by linarith : (4 : ℝ) ≤ 2 * (Y : ℝ)).trans hArg))
  have hLsq : L ≤ L ^ 2 := by
    nlinarith [mul_nonneg (zero_le_one.trans hL) (sub_nonneg.mpr hL)]
  have hXS : ‖S - A‖ ≤ h * L ^ 2 := by
    calc
      ‖S - A‖ = ‖A - S‖ := norm_sub_rev _ _
      _ ≤ h * Real.log (2 * (Y : ℝ)) := GoldbachSmoothing.norm_twisted_smoothing_error χ Y hY
      _ ≤ h * L ^ 2 := mul_le_mul_of_nonneg_left ((Real.log_le_log (by linarith) hArg).trans hLsq) hh.le
  have hAM : ‖A - M‖ ≤ D0 * h * L ^ 2 := hEst q χ Y hY
  have hP : P = Goldbach.principalFlag χ * (Y : ℂ) := by
    classical
    by_cases hχ : χ = 1 <;> simp [P, GoldbachProgression.principalMainTerm, Goldbach.principalFlag, hχ]
  have hFlag : ‖Goldbach.principalFlag χ‖ ≤ 1 := by
    classical
    by_cases hχ : χ = 1 <;> simp [Goldbach.principalFlag, hχ]
  have hKernel : GoldbachSmoothing.kernel (Y : ℝ) h 1 - (Y : ℂ) = ((h / 2 : ℝ) : ℂ) := by
    simp only [GoldbachSmoothing.kernel_at_one hh, Complex.ofReal_add,
      Complex.ofReal_natCast, add_sub_cancel_left]
  have hHalf : 0 ≤ h / 2 := div_nonneg hh.le (by norm_num)
  have hMP : ‖M - P‖ ≤ h * L ^ 2 := by
    change ‖Goldbach.principalFlag χ * GoldbachSmoothing.kernel (Y : ℝ) h 1 - P‖ ≤ _
    rw [hP, ← mul_sub, hKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hHalf]
    calc
      _ ≤ 1 * (h / 2) := mul_le_mul_of_nonneg_right hFlag hHalf
      _ ≤ h := by linarith
      _ = h * 1 := (mul_one _).symm
      _ ≤ h * L ^ 2 := mul_le_mul_of_nonneg_left (hL.trans hLsq) hh.le
  calc
    ‖S - P‖ ≤ ‖S - A‖ + ‖A - P‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖S - A‖ + (‖A - M‖ + ‖M - P‖) := add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _
    _ ≤ h * L ^ 2 + (D0 * h * L ^ 2 + h * L ^ 2) := add_le_add hXS (add_le_add hAM hMP)
    _ = (D0 + 2) * h * L ^ 2 := by ring

/-- Total discrepancy between `Λ` and `w X` on `[0, Y]` for `2 ≤ Y ≤ X`. -/
theorem sum_abs_vonMangoldt_sub_wWeight_le {X Y : ℕ} (hY : 2 ≤ Y) (hYX : Y ≤ X) :
    ∑ k ∈ Finset.range (Y + 1), |ArithmeticFunction.vonMangoldt k - wWeight X k| ≤
      Real.log 2 + Real.sqrt (Y : ℝ) * Real.log (Y : ℝ) := by
  classical
  let S : Finset ℕ := Finset.range (Y + 1)
  have hsplit : ∀ k ∈ S, |ArithmeticFunction.vonMangoldt k - wWeight X k| ≤
      (if k = 2 then Real.log 2 else 0) +
      (if ∃ p : ℕ, p.Prime ∧ p ≤ Nat.sqrt Y ∧ ∃ j : ℕ, 2 ≤ j ∧ k = p ^ j then
        ArithmeticFunction.vonMangoldt k else 0) := by
    intro k hk
    have hkY : k ≤ Y := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hk2 : k = 2
    · subst hk2
      have hlam : ArithmeticFunction.vonMangoldt 2 = Real.log 2 := by
        simpa using ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two
      have hw : wWeight X 2 = 0 := wWeight_eq_zero_of_le_two (by decide)
      conv_lhs => rw [hlam, hw, sub_zero, abs_of_nonneg (Real.log_nonneg (by norm_num))]
      simp only [ite_true]
      exact le_add_of_nonneg_right (ite_nonneg_zero _ ArithmeticFunction.vonMangoldt_nonneg)
    · by_cases hkP : k.Prime
      · have hk3 : 3 ≤ k := by have := hkP.two_le; omega
        have hw : wWeight X k = Real.log (k : ℝ) := by
          unfold wWeight; simp [hk3, hkY.trans hYX, hkP]
        conv_lhs => rw [ArithmeticFunction.vonMangoldt_apply_prime hkP, hw, sub_self, abs_zero]
        exact add_nonneg
          (ite_nonneg_zero _ (Real.log_nonneg (by norm_num)))
          (ite_nonneg_zero _ ArithmeticFunction.vonMangoldt_nonneg)
      · have hw : wWeight X k = 0 := wWeight_eq_zero_of_not_prime hkP
        conv_lhs => rw [hw, sub_zero, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        by_cases hL : ArithmeticFunction.vonMangoldt k = 0
        · conv_lhs => rw [hL]
          exact add_nonneg
            (ite_nonneg_zero _ (Real.log_nonneg (by norm_num)))
            (ite_nonneg_zero _ ArithmeticFunction.vonMangoldt_nonneg)
        · obtain ⟨p, j, hpNat, hjpos, hpk⟩ :=
            (isPrimePow_nat_iff k).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hL)
          have hj2 : 2 ≤ j := by
            by_contra hjlt
            have hj1 : j = 1 := by omega
            subst hj1
            rw [pow_one] at hpk
            exact hkP (hpk ▸ hpNat)
          have hpsq : p ≤ Nat.sqrt Y := by
            rw [Nat.le_sqrt]
            calc p * p = p ^ 2 := by ring
              _ ≤ p ^ j := Nat.pow_le_pow_right hpNat.pos hj2
              _ = k := hpk
              _ ≤ Y := hkY
          have hex : ∃ p, p.Prime ∧ p ≤ Nat.sqrt Y ∧ ∃ j, 2 ≤ j ∧ k = p ^ j :=
            ⟨p, hpNat, hpsq, j, hj2, hpk.symm⟩
          simp only [hk2, ite_false, hex, ite_true, zero_add, le_refl]
  calc
    ∑ k ∈ S, |ArithmeticFunction.vonMangoldt k - wWeight X k|
      ≤ ∑ k ∈ S, ((if k = 2 then Real.log 2 else 0) +
          (if ∃ p : ℕ, p.Prime ∧ p ≤ Nat.sqrt Y ∧ ∃ j : ℕ, 2 ≤ j ∧ k = p ^ j then
            ArithmeticFunction.vonMangoldt k else 0)) := Finset.sum_le_sum hsplit
    _ = (∑ k ∈ S, if k = 2 then Real.log 2 else 0) +
        (∑ k ∈ S, if ∃ p : ℕ, p.Prime ∧ p ≤ Nat.sqrt Y ∧ ∃ j : ℕ, 2 ≤ j ∧ k = p ^ j then
          ArithmeticFunction.vonMangoldt k else 0) := Finset.sum_add_distrib
    _ ≤ Real.log 2 + Real.sqrt (Y : ℝ) * Real.log (Y : ℝ) := by
        apply add_le_add
        · rw [Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · exact Real.log_nonneg (by norm_num)
        · let P : Finset ℕ := (Finset.range (Nat.sqrt Y + 1)).filter Nat.Prime
          have hpow_le : ∀ k ∈ S,
              (if ∃ p : ℕ, p.Prime ∧ p ≤ Nat.sqrt Y ∧ ∃ j : ℕ, 2 ≤ j ∧ k = p ^ j then
                ArithmeticFunction.vonMangoldt k else 0) ≤
              ∑ p ∈ P, ∑ j ∈ Finset.Icc 2 (Nat.log p Y),
                if k = p ^ j then Real.log (p : ℝ) else 0 := by
            intro k hk
            have hkY : k ≤ Y := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            split_ifs with hex
            · obtain ⟨p, hp, hpsq, j, hj2, rfl⟩ := hex
              have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
              have hjlog : j ≤ Nat.log p Y := Nat.le_log_of_pow_le hp.one_lt hkY
              have hjIcc : j ∈ Finset.Icc 2 (Nat.log p Y) := Finset.mem_Icc.mpr ⟨hj2, hjlog⟩
              have hval : ArithmeticFunction.vonMangoldt (p ^ j) = Real.log (p : ℝ) := by
                rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
                  ArithmeticFunction.vonMangoldt_apply_prime hp]
              rw [hval]
              refine le_trans ?_ (Finset.single_le_sum (fun q _ =>
                Finset.sum_nonneg (fun i _ => ite_nonneg_zero _ (log_natCast_nonneg q))) hpP)
              refine le_trans ?_ (Finset.single_le_sum (fun i _ =>
                ite_nonneg_zero _ (log_natCast_nonneg p)) hjIcc)
              simp only [ite_true, le_refl]
            · exact Finset.sum_nonneg (fun p _ =>
                Finset.sum_nonneg (fun j _ => ite_nonneg_zero _ (log_natCast_nonneg p)))
          calc
            ∑ k ∈ S, (if ∃ p : ℕ, p.Prime ∧ p ≤ Nat.sqrt Y ∧ ∃ j : ℕ, 2 ≤ j ∧ k = p ^ j then
                ArithmeticFunction.vonMangoldt k else 0)
              ≤ ∑ k ∈ S, ∑ p ∈ P, ∑ j ∈ Finset.Icc 2 (Nat.log p Y),
                  if k = p ^ j then Real.log (p : ℝ) else 0 := Finset.sum_le_sum hpow_le
            _ = ∑ p ∈ P, ∑ j ∈ Finset.Icc 2 (Nat.log p Y),
                  ∑ k ∈ S, (if k = p ^ j then Real.log (p : ℝ) else 0) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun p _ => Finset.sum_comm)
            _ ≤ ∑ p ∈ P, ∑ j ∈ Finset.Icc 2 (Nat.log p Y), Real.log (p : ℝ) := by
                refine Finset.sum_le_sum (fun p hp => Finset.sum_le_sum (fun j _ => ?_))
                rw [Finset.sum_ite_eq']
                split_ifs
                · exact le_rfl
                · exact log_natCast_nonneg p
            _ ≤ ∑ p ∈ P, Real.log (Y : ℝ) := by
                refine Finset.sum_le_sum (fun p hp => ?_)
                have hpPrime : p.Prime := (Finset.mem_filter.mp hp).2
                rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
                by_cases hlog : Nat.log p Y < 2
                · have hsub : Nat.log p Y + 1 - 2 = 0 := by omega
                  rw [hsub, Nat.cast_zero, zero_mul]
                  exact log_natCast_nonneg Y
                · have hsub : (Nat.log p Y + 1 - 2 : ℕ) ≤ Nat.log p Y := by omega
                  have hle1 : ((Nat.log p Y + 1 - 2 : ℕ) : ℝ) * Real.log (p : ℝ) ≤
                      (Nat.log p Y : ℝ) * Real.log (p : ℝ) :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast hsub) (log_natCast_nonneg p)
                  have hpowY : (p : ℝ) ^ (Nat.log p Y) ≤ (Y : ℝ) := by
                    exact_mod_cast Nat.pow_log_le_self p (by omega)
                  have hlog_le : (Nat.log p Y : ℝ) * Real.log (p : ℝ) ≤ Real.log (Y : ℝ) := by
                    rw [← Real.log_pow]
                    exact Real.log_le_log (pow_pos (by exact_mod_cast hpPrime.pos) _) hpowY
                  exact hle1.trans hlog_le
            _ = (P.card : ℝ) * Real.log (Y : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ Real.sqrt (Y : ℝ) * Real.log (Y : ℝ) := by
                refine mul_le_mul_of_nonneg_right ?_ (log_natCast_nonneg Y)
                have hPcard : P.card ≤ Nat.sqrt Y := by
                  have hsub : P ⊆ Finset.Icc 1 (Nat.sqrt Y) := by
                    intro p hp
                    have hp' := Finset.mem_filter.mp hp
                    have hlt : p < Nat.sqrt Y + 1 := Finset.mem_range.mp hp'.1
                    exact Finset.mem_Icc.mpr ⟨hp'.2.pos, by omega⟩
                  calc P.card ≤ (Finset.Icc 1 (Nat.sqrt Y)).card := Finset.card_le_card hsub
                    _ = Nat.sqrt Y := by simp
                have hsq_le : (Nat.sqrt Y : ℝ) ≤ Real.sqrt (Y : ℝ) := by
                  refine Real.le_sqrt_of_sq_le ?_
                  have : Nat.sqrt Y * Nat.sqrt Y ≤ Y := Nat.sqrt_le Y
                  exact_mod_cast (by nlinarith : Nat.sqrt Y ^ 2 ≤ Y)
                exact le_trans (by exact_mod_cast hPcard) hsq_le

/-- GRH bound for character sums weighted by `wWeight X` over `[0, Y]`. -/
theorem grh_wWeight_char_bound (hGRH : Goldbach.GRH) :
    ∃ C_grh : ℝ, 0 < C_grh ∧ ∀ (X Y q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      2 ≤ Y → Y ≤ X →
        ‖(∑ k ∈ Finset.range (Y + 1), (wWeight X k : ℂ) * χ (k : ZMod q)) -
            (if χ = 1 then (Y : ℂ) else 0)‖ ≤
          C_grh * Real.sqrt (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 := by
  obtain ⟨D, hD, hLam⟩ := grh_twisted_vonMangoldt_bound hGRH
  refine ⟨D + 4, by linarith, ?_⟩
  intro X Y q _ χ hY hYX
  classical
  have hLam_bd := hLam q χ Y hY
  have hdiff_sum :
      ‖(∑ k ∈ Finset.range (Y + 1), (wWeight X k : ℂ) * χ (k : ZMod q)) -
          GoldbachProgression.twistedVonMangoldt χ Y‖ ≤
        Real.log 2 + Real.sqrt (Y : ℝ) * Real.log (Y : ℝ) := by
    have hrew :
        (∑ k ∈ Finset.range (Y + 1), (wWeight X k : ℂ) * χ (k : ZMod q)) -
          GoldbachProgression.twistedVonMangoldt χ Y =
        ∑ k ∈ Finset.range (Y + 1),
          ((wWeight X k - ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * χ (k : ZMod q) := by
      simp only [GoldbachProgression.twistedVonMangoldt, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      push_cast
      ring
    rw [hrew]
    calc
      ‖∑ k ∈ Finset.range (Y + 1),
          ((wWeight X k - ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * χ (k : ZMod q)‖
        ≤ ∑ k ∈ Finset.range (Y + 1),
            ‖((wWeight X k - ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * χ (k : ZMod q)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (Y + 1), |ArithmeticFunction.vonMangoldt k - wWeight X k| := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
          exact mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)
      _ ≤ Real.log 2 + Real.sqrt (Y : ℝ) * Real.log (Y : ℝ) :=
          sum_abs_vonMangoldt_sub_wWeight_le hY hYX
  have hYR : (2 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hArg : 2 * (Y : ℝ) ≤ 2 * (q : ℝ) * (Y : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  let L : ℝ := Real.log (2 * (q : ℝ) * (Y : ℝ))
  have hL : 1 ≤ L := by
    have hlog2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hlog2
    have hlog4 : 1 ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    exact hlog4.trans (Real.log_le_log (by norm_num) ((by linarith : (4 : ℝ) ≤ 2 * (Y : ℝ)).trans hArg))
  have hlogY : Real.log (Y : ℝ) ≤ L :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hlog2 : Real.log 2 ≤ L :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hsqY : 1 ≤ Real.sqrt (Y : ℝ) :=
    Real.one_le_sqrt.mpr (by linarith)
  have hLsq : L ≤ L ^ 2 := by
    nlinarith [mul_nonneg (zero_le_one.trans hL) (sub_nonneg.mpr hL)]
  have hdiff_bd : Real.log 2 + Real.sqrt (Y : ℝ) * Real.log (Y : ℝ) ≤
      4 * Real.sqrt (Y : ℝ) * L ^ 2 := by
    have h1 : Real.log 2 ≤ Real.sqrt (Y : ℝ) * L ^ 2 := by
      calc Real.log 2 ≤ L := hlog2
        _ ≤ L ^ 2 := hLsq
        _ = 1 * L ^ 2 := (one_mul _).symm
        _ ≤ Real.sqrt (Y : ℝ) * L ^ 2 := mul_le_mul_of_nonneg_right hsqY (sq_nonneg _)
    have h2 : Real.sqrt (Y : ℝ) * Real.log (Y : ℝ) ≤ Real.sqrt (Y : ℝ) * L ^ 2 :=
      mul_le_mul_of_nonneg_left (hlogY.trans hLsq) (Real.sqrt_nonneg _)
    have h3 : 0 ≤ Real.sqrt (Y : ℝ) * L ^ 2 := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
    linarith
  have hMain : (if χ = 1 then (Y : ℂ) else 0) = GoldbachProgression.principalMainTerm χ Y := by
    by_cases hχ : χ = 1 <;> simp [GoldbachProgression.principalMainTerm, hχ]
  rw [hMain]
  calc
    ‖(∑ k ∈ Finset.range (Y + 1), (wWeight X k : ℂ) * χ (k : ZMod q)) -
        GoldbachProgression.principalMainTerm χ Y‖
      ≤ ‖(∑ k ∈ Finset.range (Y + 1), (wWeight X k : ℂ) * χ (k : ZMod q)) -
            GoldbachProgression.twistedVonMangoldt χ Y‖ +
          ‖GoldbachProgression.twistedVonMangoldt χ Y -
            GoldbachProgression.principalMainTerm χ Y‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (Real.log 2 + Real.sqrt (Y : ℝ) * Real.log (Y : ℝ)) + D * Real.sqrt (Y : ℝ) * L ^ 2 :=
        by exact add_le_add hdiff_sum hLam_bd
    _ ≤ 4 * Real.sqrt (Y : ℝ) * L ^ 2 + D * Real.sqrt (Y : ℝ) * L ^ 2 :=
        by exact add_le_add_left hdiff_bd _
    _ = (D + 4) * Real.sqrt (Y : ℝ) * L ^ 2 := by ring

/-- Special case `q = 1, χ = 1`: asymptotic count of `wWeight X` on `[0, Y]`. -/
theorem grh_wWeight_sum_bound (hGRH : Goldbach.GRH) :
    ∃ C_grh : ℝ, 0 < C_grh ∧ ∀ (X Y : ℕ), 2 ≤ Y → Y ≤ X →
      |(∑ k ∈ Finset.range (Y + 1), wWeight X k) - (Y : ℝ)| ≤
        C_grh * Real.sqrt (Y : ℝ) * (Real.log (2 * (Y : ℝ))) ^ 2 := by
  obtain ⟨C, hC, hBd⟩ := grh_wWeight_char_bound hGRH
  refine ⟨C, hC, ?_⟩
  intro X Y hY hYX
  let χ : DirichletCharacter ℂ 1 := 1
  have h := hBd X Y 1 χ hY hYX
  simp only [χ, ite_true, MulChar.one_apply (isUnit_of_subsingleton _), mul_one,
    Nat.cast_one, mul_one] at h
  have hreal : (∑ k ∈ Finset.range (Y + 1), (wWeight X k : ℂ)) - (Y : ℂ) =
      (((∑ k ∈ Finset.range (Y + 1), wWeight X k) - (Y : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hreal, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-- Elementary Chebyshev upper bound `∑_{k ≤ X} wWeight X k ≤ 2 * X`. -/
theorem sum_wWeight_le_two_mul (X : ℕ) :
    ∑ k ∈ Finset.range (X + 1), wWeight X k ≤ 2 * (X : ℝ) := by
  calc
    ∑ k ∈ Finset.range (X + 1), wWeight X k
      ≤ ∑ k ∈ (Finset.Ioc 0 X).filter Nat.Prime, Real.log (k : ℝ) := by
        have hsub : Finset.Ioc 0 X ⊆ Finset.range (X + 1) := by
          intro k hk
          have hk' := Finset.mem_Ioc.mp hk
          exact Finset.mem_range.mpr (by omega)
        have hle1 : ∑ k ∈ Finset.range (X + 1), wWeight X k ≤
            ∑ k ∈ Finset.Ioc 0 X, (if k.Prime then Real.log (k : ℝ) else 0) := by
          rw [← Finset.sum_subset hsub (fun k _ hkI => ?_)]
          · refine Finset.sum_le_sum (fun k hkI => ?_)
            unfold wWeight
            split_ifs with h1 h2
            · exact le_rfl
            · exact False.elim (h2 h1.2.2)
            · exact Real.log_nonneg (by exact_mod_cast (Finset.mem_Ioc.mp hkI).1)
            · exact le_rfl
          · have hk0 : k = 0 ∨ X < k := by
              by_contra hcon
              push Not at hcon
              exact hkI (Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hcon.1, hcon.2⟩)
            rcases hk0 with rfl | hkX
            · exact wWeight_eq_zero_of_le_two (by decide)
            · exact wWeight_eq_zero_of_gt hkX
        rw [Finset.sum_filter]
        exact hle1
    _ = Chebyshev.theta (X : ℝ) := by
        rw [Chebyshev.theta, Nat.floor_natCast]
    _ ≤ Real.log 4 * (X : ℝ) := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg X)
    _ ≤ 2 * (X : ℝ) := by
        have h4 : Real.log 4 ≤ 2 := by
          have : (4 : ℝ) < Real.exp 2 := by
            have := Real.exp_one_gt_d9
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
            nlinarith
          exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr this |>.le
        exact mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg X)

/-! ### Section 2: Primitive character index type `PrimChar H` and character algebra -/

/-- Primitive complex Dirichlet characters of conductor in `{1, ..., H}`. -/
abbrev PrimChar (H : ℕ) :=
  Σ q : Fin H, { χ : DirichletCharacter ℂ (q.val + 1) // χ.IsPrimitive }

noncomputable instance instFintypePrimChar (H : ℕ) : Fintype (PrimChar H) := by
  classical
  haveI : ∀ q : Fin H, Fintype (DirichletCharacter ℂ (q.val + 1)) := fun q => Fintype.ofFinite _
  infer_instance

/-- Evaluation of an indexed primitive character at `n : ℕ`. -/
def evalChar {H : ℕ} (φ : PrimChar H) (n : ℕ) : ℂ :=
  φ.2.1 (n : ZMod (φ.1.val + 1))

theorem card_primChar_le (H : ℕ) : Fintype.card (PrimChar H) ≤ H ^ 2 := by
  classical
  rw [Fintype.card_sigma]
  calc
    ∑ q : Fin H, Fintype.card { χ : DirichletCharacter ℂ (q.val + 1) // χ.IsPrimitive }
      ≤ ∑ q : Fin H, Fintype.card (DirichletCharacter ℂ (q.val + 1)) := by
        refine Finset.sum_le_sum (fun q _ => Fintype.card_subtype_le _)
    _ = ∑ q : Fin H, (q.val + 1).totient := by
        refine Finset.sum_congr rfl (fun q _ => ?_)
        simpa only [Nat.card_eq_fintype_card] using
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ (q.val + 1)
    _ ≤ ∑ _q : Fin H, H := by
        refine Finset.sum_le_sum (fun q _ => ?_)
        exact (Nat.totient_le (q.val + 1)).trans (by omega)
    _ = H ^ 2 := by
        simp [sq]

theorem star_dirichletChar_apply {m : ℕ} (χ : DirichletCharacter ℂ m) (a : ZMod m) :
    star (χ a) = χ⁻¹ a := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    rw [MulChar.star_apply', MulChar.inv_apply_eq_inv']
  · have h1 : χ a = 0 := χ.map_nonunit ha
    have h2 : χ⁻¹ a = 0 := (χ⁻¹ : DirichletCharacter ℂ m).map_nonunit ha
    rw [h1, h2, star_zero]

theorem dirichletChar_isPrimitive_inv {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hχ : χ.IsPrimitive) : (χ⁻¹).IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def] at hχ ⊢
  apply Nat.dvd_antisymm (DirichletCharacter.conductor_dvd_level _)
  have hfac : (χ⁻¹ : DirichletCharacter ℂ m).FactorsThrough (χ⁻¹ : DirichletCharacter ℂ m).conductor :=
    DirichletCharacter.factorsThrough_conductor _
  obtain ⟨hd, χ₀, hχ₀⟩ := hfac
  have hfacχ : χ.FactorsThrough (χ⁻¹ : DirichletCharacter ℂ m).conductor := by
    refine ⟨hd, χ₀⁻¹, ?_⟩
    calc
      χ = (χ⁻¹)⁻¹ := (inv_inv χ).symm
      _ = ((DirichletCharacter.changeLevel hd) χ₀)⁻¹ := by conv_lhs => rw [hχ₀]
      _ = (DirichletCharacter.changeLevel hd) χ₀⁻¹ := (map_inv _ _).symm
  have hmin : χ.conductor ≤ (χ⁻¹ : DirichletCharacter ℂ m).conductor := Nat.sInf_le hfacχ
  rw [hχ] at hmin
  have hle : (χ⁻¹ : DirichletCharacter ℂ m).conductor ≤ m :=
    Nat.le_of_dvd (NeZero.pos m) (DirichletCharacter.conductor_dvd_level _)
  have heq : (χ⁻¹ : DirichletCharacter ℂ m).conductor = m := le_antisymm hle hmin
  rw [heq]

/-- Complex-conjugate (inverse) primitive character involution. -/
def conjChar {H : ℕ} (φ : PrimChar H) : PrimChar H :=
  ⟨φ.1, ⟨φ.2.1⁻¹, dirichletChar_isPrimitive_inv φ.2.2⟩⟩

theorem conjChar_conjChar {H : ℕ} (φ : PrimChar H) : conjChar (conjChar φ) = φ := by
  rcases φ with ⟨q, ⟨χ, hχ⟩⟩
  simp only [conjChar, Sigma.mk.inj_iff, heq_eq_eq, true_and]
  exact Subtype.ext (inv_inv χ)

theorem evalChar_conjChar {H : ℕ} (φ : PrimChar H) (n : ℕ) :
    evalChar (conjChar φ) n = star (evalChar φ n) := by
  unfold evalChar conjChar
  exact (star_dirichletChar_apply φ.2.1 (n : ZMod (φ.1.val + 1))).symm

theorem norm_evalChar_le_one {H : ℕ} (φ : PrimChar H) (n : ℕ) :
    ‖evalChar φ n‖ ≤ 1 :=
  φ.2.1.norm_le_one _

theorem evalChar_mul_star_prime {H : ℕ} (φ : PrimChar H) {p : ℕ} (hp : p.Prime) (hpH : H < p) :
    evalChar φ p * star (evalChar φ p) = 1 := by
  have hcop : Nat.Coprime p (φ.1.val + 1) :=
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by omega))
  have hunit : IsUnit (p : ZMod (φ.1.val + 1)) := (ZMod.isUnit_iff_coprime p _).mpr hcop
  unfold evalChar
  rw [star_dirichletChar_apply, ← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hunit]

theorem changeLevel_injective {n m : ℕ} [NeZero m] (h : n ∣ m) :
    Function.Injective (DirichletCharacter.changeLevel (R := ℂ) h) := by
  intro χ₁ χ₂ heq
  apply MulChar.ext'
  intro x
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective h u
    have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd χ₁ h v
    have h2 := DirichletCharacter.changeLevel_eq_cast_of_dvd χ₂ h v
    rw [← hv]
    have heqv := congrArg (fun f : DirichletCharacter ℂ m => f (v : ZMod m)) heq
    rw [h1, h2] at heqv
    exact heqv
  · have ha : χ₁ x = 0 := χ₁.map_nonunit hx
    have hb : χ₂ x = 0 := χ₂.map_nonunit hx
    rw [ha, hb]

/-- For distinct primitive characters `φ₁ ≠ φ₂` of conductors `q₁, q₂ ≤ H`,
the product character `φ₁ * conj φ₂` at level `lcm q₁ q₂` is non-principal. -/
theorem lcm_char_ne_one {H : ℕ} {φ₁ φ₂ : PrimChar H} (hne : φ₁ ≠ φ₂) :
    let Q := Nat.lcm (φ₁.1.val + 1) (φ₂.1.val + 1)
    let _ : NeZero Q := ⟨Nat.ne_of_gt (Nat.lcm_pos (Nat.succ_pos _) (Nat.succ_pos _))⟩
    DirichletCharacter.changeLevel (Nat.dvd_lcm_left (φ₁.1.val + 1) (φ₂.1.val + 1)) φ₁.2.1 *
      (DirichletCharacter.changeLevel (Nat.dvd_lcm_right (φ₁.1.val + 1) (φ₂.1.val + 1)) φ₂.2.1)⁻¹ ≠ 1 := by
  intro Q _ h1
  have heq_ch :
      DirichletCharacter.changeLevel (Nat.dvd_lcm_left (φ₁.1.val + 1) (φ₂.1.val + 1)) φ₁.2.1 =
      DirichletCharacter.changeLevel (Nat.dvd_lcm_right (φ₁.1.val + 1) (φ₂.1.val + 1)) φ₂.2.1 :=
    mul_inv_eq_one.mp h1
  have hcond1 :
      (@DirichletCharacter.changeLevel ℂ _ (φ₁.1.val + 1) Q
        (Nat.dvd_lcm_left (φ₁.1.val + 1) (φ₂.1.val + 1)) φ₁.2.1).conductor = φ₁.1.val + 1 := by
    rw [DirichletCharacter.conductor_changeLevel]
    exact (DirichletCharacter.isPrimitive_def φ₁.2.1).mp φ₁.2.2
  have hcond2 :
      (@DirichletCharacter.changeLevel ℂ _ (φ₂.1.val + 1) Q
        (Nat.dvd_lcm_right (φ₁.1.val + 1) (φ₂.1.val + 1)) φ₂.2.1).conductor = φ₂.1.val + 1 := by
    rw [DirichletCharacter.conductor_changeLevel]
    exact (DirichletCharacter.isPrimitive_def φ₂.2.1).mp φ₂.2.2
  have hq : φ₁.1 = φ₂.1 := by
    ext
    have := congrArg DirichletCharacter.conductor heq_ch
    change (@DirichletCharacter.changeLevel ℂ _ (φ₁.1.val + 1) Q
        (Nat.dvd_lcm_left (φ₁.1.val + 1) (φ₂.1.val + 1)) φ₁.2.1).conductor =
      (@DirichletCharacter.changeLevel ℂ _ (φ₂.1.val + 1) Q
        (Nat.dvd_lcm_right (φ₁.1.val + 1) (φ₂.1.val + 1)) φ₂.2.1).conductor at this
    rw [hcond1, hcond2] at this
    omega
  rcases φ₁ with ⟨q₁, ⟨χ₁, hχ₁⟩⟩
  rcases φ₂ with ⟨q₂, ⟨χ₂, hχ₂⟩⟩
  dsimp only at hq heq_ch
  subst hq
  have hχeq : χ₁ = χ₂ := changeLevel_injective (Nat.dvd_lcm_left _ _) heq_ch
  subst hχeq
  exact hne rfl

theorem evalChar_mul_star_eq_lcm_char {H : ℕ} (φ₁ φ₂ : PrimChar H) {p : ℕ} (hp : p.Prime) (hpH : H < p) :
    let Q := Nat.lcm (φ₁.1.val + 1) (φ₂.1.val + 1)
    let ψ : DirichletCharacter ℂ Q :=
      DirichletCharacter.changeLevel (Nat.dvd_lcm_left _ _) φ₁.2.1 *
        (DirichletCharacter.changeLevel (Nat.dvd_lcm_right _ _) φ₂.2.1)⁻¹
    evalChar φ₁ p * star (evalChar φ₂ p) = ψ (p : ZMod Q) := by
  intro Q ψ
  have hcop1 : Nat.Coprime p (φ₁.1.val + 1) :=
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by omega))
  have hcop2 : Nat.Coprime p (φ₂.1.val + 1) :=
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by omega))
  have hcopQ : Nat.Coprime p Q :=
    (hcop1.mul_right hcop2).coprime_dvd_right (Nat.lcm_dvd_mul _ _)
  have huQ : IsUnit (p : ZMod Q) := (ZMod.isUnit_iff_coprime p Q).mpr hcopQ
  obtain ⟨uQ, huQeq⟩ := huQ
  have hcast1 : ((uQ : ZMod Q).cast : ZMod (φ₁.1.val + 1)) = (p : ZMod (φ₁.1.val + 1)) := by
    rw [huQeq, ZMod.cast_natCast (Nat.dvd_lcm_left _ _)]
  have hcast2 : ((uQ : ZMod Q).cast : ZMod (φ₂.1.val + 1)) = (p : ZMod (φ₂.1.val + 1)) := by
    rw [huQeq, ZMod.cast_natCast (Nat.dvd_lcm_right _ _)]
  unfold evalChar
  rw [star_dirichletChar_apply]
  have h1 : (DirichletCharacter.changeLevel (Nat.dvd_lcm_left (φ₁.1.val + 1) (φ₂.1.val + 1)) φ₁.2.1) (p : ZMod Q) =
      φ₁.2.1 (p : ZMod (φ₁.1.val + 1)) := by
    rw [← huQeq, DirichletCharacter.changeLevel_eq_cast_of_dvd, hcast1]
  have h2 : (DirichletCharacter.changeLevel (Nat.dvd_lcm_right (φ₁.1.val + 1) (φ₂.1.val + 1)) φ₂.2.1)⁻¹ (p : ZMod Q) =
      (φ₂.2.1⁻¹) (p : ZMod (φ₂.1.val + 1)) := by
    rw [← map_inv, ← huQeq, DirichletCharacter.changeLevel_eq_cast_of_dvd, hcast2]
  dsimp only [ψ]
  rw [MulChar.mul_apply, h1, h2]

theorem isPrimitive_cast {a b : ℕ} (h : a = b) {χ : DirichletCharacter ℂ a}
    (hχ : χ.IsPrimitive) : (h ▸ χ).IsPrimitive := by
  subst h
  exact hχ

def primCharOfModulus {q H : ℕ} (hq1 : 1 ≤ q) (hqH : q ≤ H)
    (χ₀ : DirichletCharacter ℂ q) (hprim : χ₀.IsPrimitive) : PrimChar H :=
  ⟨⟨q - 1, by omega⟩,
   ⟨(Nat.sub_add_cancel hq1).symm ▸ χ₀,
    isPrimitive_cast (Nat.sub_add_cancel hq1).symm hprim⟩⟩

theorem evalChar_primCharOfModulus {q H : ℕ} (hq1 : 1 ≤ q) (hqH : q ≤ H)
    (χ₀ : DirichletCharacter ℂ q) (hprim : χ₀.IsPrimitive) (n : ℕ) :
    evalChar (primCharOfModulus hq1 hqH χ₀ hprim) n = χ₀ (n : ZMod q) := by
  unfold evalChar primCharOfModulus
  dsimp only
  have hcast : ∀ {a b : ℕ} (h : b = a) (ψ : DirichletCharacter ℂ b),
      (h ▸ ψ) (n : ZMod a) = ψ (n : ZMod b) := by
    intro a b h ψ
    subst h
    rfl
  exact hcast (Nat.sub_add_cancel hq1).symm χ₀

/-- AP-zeroing bridge: if `f` is supported on primes `> H` in `[0, X]` and orthogonal to all
primitive characters of conductor `≤ H`, then every coprime AP sum modulo `d ≤ H` vanishes. -/
theorem ap_sum_eq_zero_of_primChar_ortho {X H : ℕ} (f : ℕ → ℝ)
    (hsupp : ∀ n ≤ X, f n ≠ 0 → H < n ∧ n.Prime)
    (hortho : ∀ φ : PrimChar H, ∑ n ∈ Finset.range (X + 1), (f n : ℂ) * evalChar φ n = 0) :
    ∀ d : ℕ, 1 ≤ d → d ≤ H → ∀ r : ℕ, r < d → Nat.Coprime r d →
      ∑ n ∈ (Finset.range (X + 1)).filter (fun n => n % d = r), f n = 0 := by
  classical
  intro d hd1 hdH r hrd hcop
  have : NeZero d := ⟨by omega⟩
  have htot : (d.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd1).ne'
  have hrUnit : IsUnit (r : ZMod d) := (ZMod.isUnit_iff_coprime r d).mpr hcop
  obtain ⟨u_r, hur⟩ := hrUnit
  have horth : ∀ n : ℕ, n ∈ Finset.range (X + 1) → f n ≠ 0 →
      (∑ χ : DirichletCharacter ℂ d, χ ((u_r : ZMod d)⁻¹) * χ (n : ZMod d)) =
        if n % d = r then (d.totient : ℂ) else 0 := by
    intro n hn hfn
    have hn_le : n ≤ X := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have ⟨hnH, hnP⟩ := hsupp n hn_le hfn
    have hcop_nd : Nat.Coprime n d :=
      hnP.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd1 (by omega))
    have hnUnit : IsUnit (n : ZMod d) := (ZMod.isUnit_iff_coprime n d).mpr hcop_nd
    obtain ⟨u_n, hun⟩ := hnUnit
    have heq := Conjectures.Goldbach.MultiplicativeLargeSieve_aux.charOrthUnits u_r u_n
    have hcon : (u_r = u_n) ↔ n % d = r := by
      rw [← Units.val_inj, hur, hun, ZMod.natCast_eq_natCast_iff]
      simp [Nat.ModEq, Nat.mod_eq_of_lt hrd, eq_comm]
    have hrew : (∑ χ : DirichletCharacter ℂ d, χ ((u_r : ZMod d)⁻¹) * χ (n : ZMod d)) =
        ∑ χ : DirichletCharacter ℂ d, star (χ (u_r : ZMod d)) * χ (u_n : ZMod d) := by
      refine Finset.sum_congr rfl (fun χ _ => ?_)
      rw [Conjectures.Goldbach.MultiplicativeLargeSieve_aux.star_char_unit, hun]
    rw [hrew, heq, if_congr hcon rfl rfl]
  have hchar_zero : ∀ χ : DirichletCharacter ℂ d,
      ∑ n ∈ Finset.range (X + 1), (f n : ℂ) * χ (n : ZMod d) = 0 := by
    intro χ
    let q := χ.conductor
    have hqdvd : q ∣ d := χ.conductor_dvd_level
    have hqpos : 1 ≤ q := Nat.pos_of_dvd_of_pos hqdvd hd1
    have hqH : q ≤ H := (Nat.le_of_dvd hd1 hqdvd).trans hdH
    let φ : PrimChar H := primCharOfModulus hqpos hqH χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
    have hterm : ∀ n ∈ Finset.range (X + 1),
        (f n : ℂ) * χ (n : ZMod d) = (f n : ℂ) * evalChar φ n := by
      intro n hn
      by_cases hfn : f n = 0
      · simp [hfn]
      · have hn_le : n ≤ X := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        have ⟨hnH, hnP⟩ := hsupp n hn_le hfn
        have hcop_nd : Nat.Coprime n d :=
          hnP.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd1 (by omega))
        obtain ⟨u_n, hun⟩ := (ZMod.isUnit_iff_coprime n d).mpr hcop_nd
        have hfac : χ = DirichletCharacter.changeLevel hqdvd χ.primitiveCharacter :=
          (DirichletCharacter.changeLevel_primitiveCharacter χ).symm
        have hval : χ (n : ZMod d) = χ.primitiveCharacter (n : ZMod q) := by
          conv_lhs => rw [hfac, ← hun, DirichletCharacter.changeLevel_eq_cast_of_dvd]
          rw [hun, ZMod.cast_natCast hqdvd]
        rw [hval, evalChar_primCharOfModulus]
    rw [Finset.sum_congr rfl hterm]
    exact hortho φ
  have hsumC : ((d.totient : ℂ) * ∑ n ∈ (Finset.range (X + 1)).filter (fun n => n % d = r), (f n : ℂ)) = 0 := by
    calc
      (d.totient : ℂ) * ∑ n ∈ (Finset.range (X + 1)).filter (fun n => n % d = r), (f n : ℂ)
        = ∑ n ∈ Finset.range (X + 1), (f n : ℂ) * (if n % d = r then (d.totient : ℂ) else 0) := by
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun n _ => by split_ifs <;> ring)
      _ = ∑ n ∈ Finset.range (X + 1), (f n : ℂ) *
            ∑ χ : DirichletCharacter ℂ d, χ ((u_r : ZMod d)⁻¹) * χ (n : ZMod d) := by
          refine Finset.sum_congr rfl (fun n hn => ?_)
          by_cases hfn : f n = 0
          · simp [hfn]
          · rw [horth n hn hfn]
      _ = ∑ χ : DirichletCharacter ℂ d, χ ((u_r : ZMod d)⁻¹) *
            ∑ n ∈ Finset.range (X + 1), (f n : ℂ) * χ (n : ZMod d) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun χ _ => Finset.sum_congr rfl (fun n _ => by ring))
      _ = 0 := by
          simp_rw [hchar_zero, mul_zero, Finset.sum_const_zero]
  have hC0 : (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n % d = r), (f n : ℂ)) = 0 :=
    (mul_eq_zero.mp hsumC).resolve_left htot
  exact_mod_cast hC0

/-! ### Section 3: Elementary finite-sum concentration (Bernoulli pairs + Rademacher) -/

theorem exp_le_one_add_sq_of_abs_le_one {y : ℝ} (hy : |y| ≤ 1) :
    Real.exp y ≤ 1 + y + y ^ 2 := by
  have hb := Real.exp_bound hy (n := 2) (by decide)
  have hsum : ∑ m ∈ Finset.range 2, y ^ m / (m.factorial : ℝ) = 1 + y := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  rw [hsum] at hb
  have hle : Real.exp y - (1 + y) ≤ |y| ^ 2 * ((2 : ℕ).succ / ((2 : ℕ).factorial * (2 : ℕ) : ℝ)) :=
    (le_abs_self _).trans hb
  norm_num [Nat.factorial] at hle
  nlinarith [sq_abs y, sq_nonneg y]

theorem bernoulli_mgf_le {p x : ℝ} (hp0 : 1 / 2 ≤ p) (hp1 : p ≤ 1) :
    p * Real.exp (x * (1 / p - 1)) + (1 - p) * Real.exp (-x) ≤ Real.exp (2 * x ^ 2) := by
  let a : ℝ := 1 / p - 1
  have hppos : 0 < p := by linarith
  have ha0 : 0 ≤ a := by
    dsimp [a]
    rw [sub_nonneg, le_div_iff₀ hppos]
    linarith
  have ha1 : a ≤ 1 := by
    dsimp [a]
    rw [sub_le_iff_le_add, div_le_iff₀ hppos]
    linarith
  by_cases hx : |x| ≤ 1
  · have hxa : |x * a| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg ha0]
      nlinarith [abs_nonneg x]
    have hxneg : |-x| ≤ 1 := by simpa [abs_neg] using hx
    have e1 := exp_le_one_add_sq_of_abs_le_one hxa
    have e2 := exp_le_one_add_sq_of_abs_le_one hxneg
    have hcoeff : p * (x * a) ^ 2 + (1 - p) * (-x) ^ 2 ≤ x ^ 2 := by
      have ha_sq : a ^ 2 ≤ 1 := by nlinarith
      have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
      calc
        p * (x * a) ^ 2 + (1 - p) * (-x) ^ 2
          = (p * a ^ 2 + (1 - p)) * x ^ 2 := by ring
        _ ≤ (p * 1 + (1 - p)) * x ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ hx2
            nlinarith
        _ = x ^ 2 := by ring
    have hlin : p * (1 + x * a) + (1 - p) * (1 - x) = 1 := by
      dsimp [a]
      field_simp [hppos.ne']
      ring
    calc
      p * Real.exp (x * a) + (1 - p) * Real.exp (-x)
        ≤ p * (1 + x * a + (x * a) ^ 2) + (1 - p) * (1 + (-x) + (-x) ^ 2) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left e1 hppos.le
          · exact mul_le_mul_of_nonneg_left e2 (by linarith)
      _ = (p * (1 + x * a) + (1 - p) * (1 - x)) + (p * (x * a) ^ 2 + (1 - p) * (-x) ^ 2) := by ring
      _ ≤ 1 + x ^ 2 := by rw [hlin]; linarith
      _ ≤ 1 + 2 * x ^ 2 := by linarith [sq_nonneg x]
      _ ≤ Real.exp (2 * x ^ 2) := by linarith [Real.add_one_le_exp (2 * x ^ 2)]
  · have hx1 : 1 < |x| := lt_of_not_ge hx
    have hx_le : x ≤ |x| := le_abs_self x
    have hneg_le : -x ≤ |x| := neg_le_abs x
    have hsq : |x| ≤ x ^ 2 := by
      rw [← sq_abs x]
      nlinarith [abs_nonneg x]
    have e1 : Real.exp (x * a) ≤ Real.exp (2 * x ^ 2) := by
      apply Real.exp_le_exp.mpr
      have : x * a ≤ |x| := by
        calc x * a ≤ |x * a| := le_abs_self _
          _ = |x| * a := by rw [abs_mul, abs_of_nonneg ha0]
          _ ≤ |x| * 1 := mul_le_mul_of_nonneg_left ha1 (abs_nonneg _)
          _ = |x| := mul_one _
      linarith [sq_nonneg x]
    have e2 : Real.exp (-x) ≤ Real.exp (2 * x ^ 2) :=
      Real.exp_le_exp.mpr (by linarith [sq_nonneg x])
    calc
      p * Real.exp (x * a) + (1 - p) * Real.exp (-x)
        ≤ p * Real.exp (2 * x ^ 2) + (1 - p) * Real.exp (2 * x ^ 2) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left e1 hppos.le
          · exact mul_le_mul_of_nonneg_left e2 (by linarith)
      _ = Real.exp (2 * x ^ 2) := by ring

theorem rademacher_mgf_le (x : ℝ) :
    (1 / 2 : ℝ) * Real.exp x + (1 / 2 : ℝ) * Real.exp (-x) ≤ Real.exp (x ^ 2) := by
  by_cases hx : |x| ≤ 1
  · have hxneg : |-x| ≤ 1 := by simpa [abs_neg] using hx
    have e1 := exp_le_one_add_sq_of_abs_le_one hx
    have e2 := exp_le_one_add_sq_of_abs_le_one hxneg
    calc
      (1 / 2 : ℝ) * Real.exp x + (1 / 2 : ℝ) * Real.exp (-x)
        ≤ (1 / 2 : ℝ) * (1 + x + x ^ 2) + (1 / 2 : ℝ) * (1 + (-x) + (-x) ^ 2) := by linarith
      _ = x ^ 2 + 1 := by ring
      _ ≤ Real.exp (x ^ 2) := Real.add_one_le_exp _
  · have hx1 : 1 < |x| := lt_of_not_ge hx
    have hsq : |x| ≤ x ^ 2 := by rw [← sq_abs x]; nlinarith [abs_nonneg x]
    have e1 : Real.exp x ≤ Real.exp (x ^ 2) := Real.exp_le_exp.mpr ((le_abs_self x).trans hsq)
    have e2 : Real.exp (-x) ≤ Real.exp (x ^ 2) := Real.exp_le_exp.mpr ((neg_le_abs x).trans hsq)
    linarith

def boolWeight (q : ℝ) (b : Bool) : ℝ :=
  if b then q else 1 - q

theorem boolWeight_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (b : Bool) : 0 ≤ boolWeight q b := by
  cases b <;> simp [boolWeight] <;> linarith

theorem sum_boolWeight (q : ℝ) : (∑ b : Bool, boolWeight q b) = 1 := by
  simp [boolWeight]

def prodWeight {M : ℕ} (q : ℝ) (ω : Fin M → Bool) : ℝ :=
  ∏ i : Fin M, boolWeight q (ω i)

theorem prodWeight_nonneg {M : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ω : Fin M → Bool) :
    0 ≤ prodWeight q ω :=
  Finset.prod_nonneg (fun i _ => boolWeight_nonneg hq0 hq1 (ω i))

theorem prodWeight_cons {M : ℕ} (q : ℝ) (b : Bool) (ω : Fin M → Bool) :
    prodWeight q (Fin.cons b ω) = boolWeight q b * prodWeight q ω := by
  unfold prodWeight
  rw [Fin.prod_univ_succ]
  simp

theorem sum_bool_pi_succ {M : ℕ} (F : (Fin (M + 1) → Bool) → ℝ) :
    (∑ ω : Fin (M + 1) → Bool, F ω) = ∑ b : Bool, ∑ ω' : Fin M → Bool, F (Fin.cons b ω') := by
  classical
  let e : (Fin (M + 1) → Bool) ≃ Bool × (Fin M → Bool) :=
    { toFun := fun ω => (ω 0, fun i => ω i.succ)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun ω => by
        ext i
        refine Fin.cases rfl (fun j => rfl) i
      right_inv := fun ⟨b, ω'⟩ => by
        ext <;> rfl }
  rw [Fintype.sum_equiv e _ (fun p => F (Fin.cons p.1 p.2)) (fun ω => by
    have hcons : Fin.cons (ω 0) (fun i => ω i.succ) = ω := by
      ext i; exact Fin.cases rfl (fun j => rfl) i
    simp [e, hcons])]
  exact Fintype.sum_prod_type _

theorem sum_prodWeight_eq_one (M : ℕ) (q : ℝ) :
    (∑ ω : Fin M → Bool, prodWeight q ω) = 1 := by
  unfold prodWeight
  rw [← Fintype.prod_sum (fun (_ : Fin M) (b : Bool) => boolWeight q b)]
  simp [boolWeight]

theorem sum_prodWeight_mul_prod (M : ℕ) (q : ℝ) (g : Fin M → Bool → ℝ) :
    (∑ ω : Fin M → Bool, prodWeight q ω * ∏ i : Fin M, g i (ω i)) =
      ∏ i : Fin M, (∑ b : Bool, boolWeight q b * g i b) := by
  have hrew : ∀ ω : Fin M → Bool,
      prodWeight q ω * ∏ i : Fin M, g i (ω i) = ∏ i : Fin M, boolWeight q (ω i) * g i (ω i) := by
    intro ω
    unfold prodWeight
    rw [← Finset.prod_mul_distrib]
  simp_rw [hrew]
  rw [Fintype.prod_sum (fun i b => boolWeight q b * g i b)]

theorem sum_prodWeight_filter_forall_false (M : ℕ) (q : ℝ) (S : Finset (Fin M)) :
    ∑ ω ∈ (Finset.univ : Finset (Fin M → Bool)).filter (fun ω => ∀ i ∈ S, ω i = false),
        prodWeight q ω =
      (1 - q) ^ S.card := by
  classical
  let g : Fin M → Bool → ℝ := fun i b => if i ∈ S then (if b = false then 1 else 0) else 1
  have hind : ∀ ω : Fin M → Bool,
      (if ∀ i ∈ S, ω i = false then prodWeight q ω else 0) =
        prodWeight q ω * ∏ i : Fin M, g i (ω i) := by
    intro ω
    split_ifs with h
    · have hprod : ∏ i : Fin M, g i (ω i) = 1 :=
        Finset.prod_eq_one (fun i _ => by
          dsimp [g]
          split_ifs with hi hbf
          · rfl
          · exact False.elim (hbf (h i hi))
          · rfl)
      rw [hprod, mul_one]
    · push Not at h
      obtain ⟨i₀, hi₀, hnot⟩ := h
      have h0 : ∏ i : Fin M, g i (ω i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [g, hi₀, hnot])
      rw [h0, mul_zero]
  rw [Finset.sum_filter]
  simp_rw [hind, sum_prodWeight_mul_prod]
  have hfac : ∀ i : Fin M,
      (∑ b : Bool, boolWeight q b * g i b) = if i ∈ S then 1 - q else 1 := by
    intro i
    by_cases hi : i ∈ S <;> simp [g, hi, boolWeight]
  simp_rw [hfac]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  simp only [Finset.prod_const]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Pairwise coordinate-disjoint factorization on `Fin n → Bool`. -/
theorem sum_prodWeight_pair_prod :
    ∀ (k n : ℕ) (hk : 2 * k ≤ n) (q : ℝ) (g : Fin k → Bool → Bool → ℝ),
      (∑ η : Fin n → Bool, prodWeight q η *
          ∏ i : Fin k, g i (η ⟨2 * i.val, by have hi := i.isLt; omega⟩)
            (η ⟨2 * i.val + 1, by have hi := i.isLt; omega⟩)) =
        ∏ i : Fin k, ∑ b0 : Bool, ∑ b1 : Bool, boolWeight q b0 * boolWeight q b1 * g i b0 b1 := by
  intro k
  induction k with
  | zero =>
      intro n hk q g
      simp [sum_prodWeight_eq_one]
  | succ k ih =>
      intro n hk q g
      rcases n with _ | _ | n
      · omega
      · omega
      · rw [sum_bool_pi_succ]
        simp_rw [sum_bool_pi_succ]
        have hstep : ∀ (b0 b1 : Bool) (η : Fin n → Bool),
            prodWeight q (Fin.cons b0 (Fin.cons b1 η)) *
              ∏ i : Fin (k + 1), g i
                ((Fin.cons b0 (Fin.cons b1 η) : Fin (n + 2) → Bool) ⟨2 * i.val, by have hi := i.isLt; omega⟩)
                ((Fin.cons b0 (Fin.cons b1 η) : Fin (n + 2) → Bool) ⟨2 * i.val + 1, by have hi := i.isLt; omega⟩) =
            (boolWeight q b0 * boolWeight q b1 * g 0 b0 b1) *
              (prodWeight q η * ∏ i : Fin k, g i.succ
                (η ⟨2 * i.val, by have hi := i.isLt; omega⟩) (η ⟨2 * i.val + 1, by have hi := i.isLt; omega⟩)) := by
          intro b0 b1 η
          rw [prodWeight_cons, prodWeight_cons, Fin.prod_univ_succ]
          have h00 : (Fin.cons b0 (Fin.cons b1 η) : Fin (n + 2) → Bool) ⟨0, by omega⟩ = b0 := rfl
          have h01 : (Fin.cons b0 (Fin.cons b1 η) : Fin (n + 2) → Bool) ⟨1, by omega⟩ = b1 := rfl
          have hrest :
              (∏ i : Fin k, g i.succ
                ((Fin.cons b0 (Fin.cons b1 η) : Fin (n + 2) → Bool) ⟨2 * i.succ.val, by have hi := i.isLt; simp only [Fin.val_succ]; omega⟩)
                ((Fin.cons b0 (Fin.cons b1 η) : Fin (n + 2) → Bool) ⟨2 * i.succ.val + 1, by have hi := i.isLt; simp only [Fin.val_succ]; omega⟩)) =
              ∏ i : Fin k, g i.succ (η ⟨2 * i.val, by have hi := i.isLt; omega⟩)
                (η ⟨2 * i.val + 1, by have hi := i.isLt; omega⟩) := by
            refine Finset.prod_congr rfl (fun i _ => ?_)
            have hi := i.isLt
            have idx1 : (⟨2 * i.succ.val, by simp only [Fin.val_succ]; omega⟩ : Fin (n + 2)) =
                (Fin.succ (Fin.succ ⟨2 * i.val, by omega⟩)) := by
              ext; simp [Fin.val_succ, Nat.mul_add]
            have idx2 : (⟨2 * i.succ.val + 1, by simp only [Fin.val_succ]; omega⟩ : Fin (n + 2)) =
                (Fin.succ (Fin.succ ⟨2 * i.val + 1, by omega⟩)) := by
              ext; simp [Fin.val_succ, Nat.mul_add]
            rw [idx1, idx2, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]
          rw [show (⟨2 * (0 : Fin (k + 1)).val, _⟩ : Fin (n + 2)) = ⟨0, by omega⟩ from rfl]
          rw [show (⟨2 * (0 : Fin (k + 1)).val + 1, _⟩ : Fin (n + 2)) = ⟨1, by omega⟩ from rfl]
          rw [h00, h01, hrest]
          ring
        simp_rw [hstep, ← Finset.mul_sum]
        have hih := ih n (by omega) q (fun i => g i.succ)
        simp_rw [hih, ← Finset.sum_mul]
        rw [Fin.prod_univ_succ]

theorem sum_prodWeight_pair_prod_odd (k n : ℕ) (hk : 2 * k + 1 ≤ n) (q : ℝ)
    (g : Fin k → Bool → Bool → ℝ) :
    (∑ η : Fin n → Bool, prodWeight q η *
        ∏ i : Fin k, g i (η ⟨2 * i.val + 1, by have hi := i.isLt; omega⟩)
          (η ⟨2 * i.val + 2, by have hi := i.isLt; omega⟩)) =
      ∏ i : Fin k, ∑ b0 : Bool, ∑ b1 : Bool, boolWeight q b0 * boolWeight q b1 * g i b0 b1 := by
  rcases n with _ | n
  · omega
  · rw [sum_bool_pi_succ]
    have hstep : ∀ (b0 : Bool) (η : Fin n → Bool),
        prodWeight q (Fin.cons b0 η) *
          ∏ i : Fin k, g i ((Fin.cons b0 η : Fin (n + 1) → Bool) ⟨2 * i.val + 1, by have hi := i.isLt; omega⟩)
            ((Fin.cons b0 η : Fin (n + 1) → Bool) ⟨2 * i.val + 2, by have hi := i.isLt; omega⟩) =
        boolWeight q b0 * (prodWeight q η *
          ∏ i : Fin k, g i (η ⟨2 * i.val, by have hi := i.isLt; omega⟩)
            (η ⟨2 * i.val + 1, by have hi := i.isLt; omega⟩)) := by
      intro b0 η
      rw [prodWeight_cons]
      have hrest :
          (∏ i : Fin k, g i ((Fin.cons b0 η : Fin (n + 1) → Bool) ⟨2 * i.val + 1, by have hi := i.isLt; omega⟩)
            ((Fin.cons b0 η : Fin (n + 1) → Bool) ⟨2 * i.val + 2, by have hi := i.isLt; omega⟩)) =
          ∏ i : Fin k, g i (η ⟨2 * i.val, by have hi := i.isLt; omega⟩)
            (η ⟨2 * i.val + 1, by have hi := i.isLt; omega⟩) := by
        refine Finset.prod_congr rfl (fun i _ => ?_)
        have hi := i.isLt
        have idx1 : (⟨2 * i.val + 1, by omega⟩ : Fin (n + 1)) =
            Fin.succ ⟨2 * i.val, by omega⟩ := rfl
        have idx2 : (⟨2 * i.val + 2, by omega⟩ : Fin (n + 1)) =
            Fin.succ ⟨2 * i.val + 1, by omega⟩ := rfl
        rw [idx1, idx2, Fin.cons_succ, Fin.cons_succ]
      rw [hrest]
      ring
    simp_rw [hstep, ← Finset.mul_sum, sum_prodWeight_pair_prod k n (by omega) q g,
      ← Finset.sum_mul, sum_boolWeight, one_mul]

/-- Cut indicator `u η r` = cell `r` has neither endpoint cut. -/
def cutOpen {R : ℕ} (η : Fin (R + 1) → Bool) (r : Fin R) : Bool :=
  !η ⟨r.val, by omega⟩ && !η ⟨r.val + 1, by omega⟩

/-- Centered Bernoulli weight `V η r = (1_{u=true} / p) - 1` where `p = (1 - q)^2`. -/
def cutV {R : ℕ} (q : ℝ) (η : Fin (R + 1) → Bool) (r : Fin R) : ℝ :=
  (if cutOpen η r then 1 / (1 - q) ^ 2 else 0) - 1

theorem bernoulli_pair_mgf_le {q x : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 10) :
    ∑ b0 : Bool, ∑ b1 : Bool, boolWeight q b0 * boolWeight q b1 *
      Real.exp (x * ((if !b0 && !b1 then 1 / (1 - q) ^ 2 else 0) - 1)) ≤
    Real.exp (2 * x ^ 2) := by
  let p : ℝ := (1 - q) ^ 2
  have hp0 : 1 / 2 ≤ p := by dsimp [p]; nlinarith
  have hp1 : p ≤ 1 := by dsimp [p]; nlinarith
  have hsum :
      (∑ b0 : Bool, ∑ b1 : Bool, boolWeight q b0 * boolWeight q b1 *
        Real.exp (x * ((if !b0 && !b1 then 1 / (1 - q) ^ 2 else 0) - 1))) =
      p * Real.exp (x * (1 / p - 1)) + (1 - p) * Real.exp (-x) := by
    simp only [Fintype.sum_bool, boolWeight, p]
    norm_num
    ring_nf
  rw [hsum]
  exact bernoulli_mgf_le hp0 hp1

/-- Markov bound on finite weighted spaces. -/
theorem sum_filter_le_of_nonneg {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω)
    (F : Ω → ℝ) (hF : ∀ ω, 0 ≤ F ω) (T : ℝ) (hT : 0 < T) :
    ∑ ω ∈ (Finset.univ : Finset Ω).filter (fun ω => T ≤ F ω), P ω ≤
      (∑ ω : Ω, P ω * F ω) / T := by
  rw [le_div_iff₀ hT, Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_le_sum (fun ω _ => ?_)
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left h (hP ω)
  · exact mul_nonneg (hP ω) (hF ω)

theorem prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hga : 0 ≤ g a := hfa.trans (hfg a (Finset.mem_insert_self a s))
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      hfs hga

/-- Single-half (even or odd indices) exponential concentration for `cutV`. -/
theorem bernoulli_half_tail {R : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 10)
    (c : Fin R → ℝ) (k : ℕ) (f : Fin k → Fin R)
    (hf : (2 * k ≤ R + 1 ∧ ∀ i : Fin k, (f i).val = 2 * i.val) ∨
          (2 * k + 1 ≤ R + 1 ∧ ∀ i : Fin k, (f i).val = 2 * i.val + 1))
    (t : ℝ) :
    (∑ η : Fin (R + 1) → Bool, prodWeight q η *
        Real.exp (t * ∑ i : Fin k, c (f i) * cutV q η (f i))) ≤
      Real.exp (2 * t ^ 2 * ∑ i : Fin k, (c (f i)) ^ 2) := by
  have h1 : ∀ η : Fin (R + 1) → Bool,
      Real.exp (t * ∑ i : Fin k, c (f i) * cutV q η (f i)) =
      ∏ i : Fin k, Real.exp (t * c (f i) * cutV q η (f i)) := by
    intro η
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl (fun i _ => by ring_nf)
  simp_rw [h1]
  have hrhs : Real.exp (2 * t ^ 2 * ∑ i : Fin k, (c (f i)) ^ 2) =
      ∏ i : Fin k, Real.exp (2 * (t * c (f i)) ^ 2) := by
    have : 2 * t ^ 2 * ∑ i : Fin k, (c (f i)) ^ 2 = ∑ i : Fin k, 2 * (t * c (f i)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [this, Real.exp_sum]
  rw [hrhs]
  let g : Fin k → Bool → Bool → ℝ := fun i b0 b1 =>
    Real.exp (t * c (f i) * ((if !b0 && !b1 then 1 / (1 - q) ^ 2 else 0) - 1))
  rcases hf with ⟨hk2, hEven⟩ | ⟨hk2, hOdd⟩
  · have hcut : ∀ η : Fin (R + 1) → Bool,
        (∏ i : Fin k, Real.exp (t * c (f i) * cutV q η (f i))) =
        ∏ i : Fin k, g i (η ⟨2 * i.val, by have hi := i.isLt; omega⟩)
          (η ⟨2 * i.val + 1, by have hi := i.isLt; omega⟩) := by
      intro η
      refine Finset.prod_congr rfl (fun i _ => ?_)
      have hi_lt := i.isLt
      have hi := hEven i
      have hfi := (f i).isLt
      have idx2 : (⟨(f i).val + 1, by omega⟩ : Fin (R + 1)) =
          ⟨2 * i.val + 1, by omega⟩ := Fin.ext (by change (f i).val + 1 = 2 * i.val + 1; omega)
      have idx0 : (⟨(f i).val, by omega⟩ : Fin (R + 1)) =
          ⟨2 * i.val, by omega⟩ := Fin.ext (by change (f i).val = 2 * i.val; omega)
      simp only [g, cutV, cutOpen, idx0, idx2]
    simp_rw [hcut]
    rw [sum_prodWeight_pair_prod k (R + 1) hk2 q g]
    refine prod_le_prod_nonneg Finset.univ _ _ (fun i _ => by
      refine Finset.sum_nonneg (fun b0 _ => Finset.sum_nonneg (fun b1 _ => ?_))
      exact mul_nonneg (mul_nonneg (boolWeight_nonneg hq0 (by linarith) b0)
        (boolWeight_nonneg hq0 (by linarith) b1)) (Real.exp_pos _).le)
      (fun i _ => bernoulli_pair_mgf_le hq0 hq1)
  · have hcut : ∀ η : Fin (R + 1) → Bool,
        (∏ i : Fin k, Real.exp (t * c (f i) * cutV q η (f i))) =
        ∏ i : Fin k, g i (η ⟨2 * i.val + 1, by have hi := i.isLt; omega⟩)
          (η ⟨2 * i.val + 2, by have hi := i.isLt; omega⟩) := by
      intro η
      refine Finset.prod_congr rfl (fun i _ => ?_)
      have hi_lt := i.isLt
      have hi := hOdd i
      have hfi := (f i).isLt
      have idx2 : (⟨(f i).val + 1, by omega⟩ : Fin (R + 1)) =
          ⟨2 * i.val + 2, by omega⟩ := Fin.ext (by change (f i).val + 1 = 2 * i.val + 2; omega)
      have idx0 : (⟨(f i).val, by omega⟩ : Fin (R + 1)) =
          ⟨2 * i.val + 1, by omega⟩ := Fin.ext (by change (f i).val = 2 * i.val + 1; omega)
      simp only [g, cutV, cutOpen, idx0, idx2]
    simp_rw [hcut]
    rw [sum_prodWeight_pair_prod_odd k (R + 1) hk2 q g]
    refine prod_le_prod_nonneg Finset.univ _ _ (fun i _ => by
      refine Finset.sum_nonneg (fun b0 _ => Finset.sum_nonneg (fun b1 _ => ?_))
      exact mul_nonneg (mul_nonneg (boolWeight_nonneg hq0 (by linarith) b0)
        (boolWeight_nonneg hq0 (by linarith) b1)) (Real.exp_pos _).le)
      (fun i _ => bernoulli_pair_mgf_le hq0 hq1)

theorem sum_union_le' {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union disjoint_sdiff_self_right]
  exact add_le_add (le_refl _) (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
    (fun x _ _ => hf x))

theorem sum_biUnion_le' {α ι : Type*} [DecidableEq α] (I : Finset ι) (s : ι → Finset α)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ I.biUnion s, f x ≤ ∑ i ∈ I, ∑ x ∈ s i, f x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hi]
      exact (sum_union_le' (s i) (I.biUnion s) f hf).trans (add_le_add (le_refl _) ih)

/-- Lemma 3A: Concentration of `∑ r, c r * cutV q η r` for `0 ≤ q ≤ 1 / 10`. -/
theorem bernoulli_cutV_concentration {R : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 10)
    (c : Fin R → ℝ) (lam : ℝ) (hlam : 0 < lam) :
    ∑ η ∈ (Finset.univ : Finset (Fin (R + 1) → Bool)).filter
        (fun η => lam ≤ |∑ r : Fin R, c r * cutV q η r|), prodWeight q η ≤
      4 * Real.exp (-(lam ^ 2) / (32 * (∑ r : Fin R, (c r) ^ 2 + 1))) := by
  let kE := (R + 1) / 2
  let kO := R / 2
  let fE : Fin kE → Fin R := fun i => ⟨2 * i.val, by have hi := i.isLt; omega⟩
  let fO : Fin kO → Fin R := fun i => ⟨2 * i.val + 1, by have hi := i.isLt; omega⟩
  let SE : (Fin (R + 1) → Bool) → ℝ := fun η => ∑ i : Fin kE, c (fE i) * cutV q η (fE i)
  let SO : (Fin (R + 1) → Bool) → ℝ := fun η => ∑ i : Fin kO, c (fO i) * cutV q η (fO i)
  let eR : Fin R ≃ Fin kE ⊕ Fin kO :=
    { toFun := fun r =>
        if h : r.val % 2 = 0 then Sum.inl ⟨r.val / 2, by have hr := r.isLt; omega⟩
        else Sum.inr ⟨r.val / 2, by have hr := r.isLt; omega⟩
      invFun := Sum.elim fE fO
      left_inv := fun r => by
        have hr := r.isLt
        by_cases h : r.val % 2 = 0
        · simp [h]; exact Fin.ext (by change 2 * (r.val / 2) = r.val; omega)
        · simp [h]; exact Fin.ext (by change 2 * (r.val / 2) + 1 = r.val; omega)
      right_inv := fun x => by
        rcases x with i | i
        · have hi := i.isLt
          have hmod : (2 * i.val) % 2 = 0 := by omega
          simp [fE, hmod]
        · have hi := i.isLt
          have hmod : ¬ (2 * i.val + 1) % 2 = 0 := by omega
          simp [fO]
          exact Fin.ext (by change (2 * i.val + 1) / 2 = i.val; omega) }
  have hsplit_sum : ∀ η, (∑ r : Fin R, c r * cutV q η r) = SE η + SO η := by
    intro η
    rw [Fintype.sum_equiv eR _ (Sum.elim (fun i => c (fE i) * cutV q η (fE i))
      (fun i => c (fO i) * cutV q η (fO i))) (fun r => by
      have hr := r.isLt
      dsimp [eR]
      split_ifs with h
      · simp only [Sum.elim_inl]
        have hr_eq : r = fE ⟨r.val / 2, by omega⟩ :=
          Fin.ext (by change r.val = 2 * (r.val / 2); omega)
        conv_lhs => rw [hr_eq]
      · simp only [Sum.elim_inr]
        have hr_eq : r = fO ⟨r.val / 2, by omega⟩ :=
          Fin.ext (by change r.val = 2 * (r.val / 2) + 1; omega)
        conv_lhs => rw [hr_eq])]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]; rfl
  have hS2_sum : (∑ i : Fin kE, (c (fE i)) ^ 2) + (∑ i : Fin kO, (c (fO i)) ^ 2) =
      ∑ r : Fin R, (c r) ^ 2 := by
    rw [eq_comm, Fintype.sum_equiv eR _ (Sum.elim (fun i => (c (fE i)) ^ 2) (fun i => (c (fO i)) ^ 2))
      (fun r => by
        have hr := r.isLt
        dsimp [eR]
        split_ifs with h
        · simp only [Sum.elim_inl]
          have hr_eq : r = fE ⟨r.val / 2, by omega⟩ :=
            Fin.ext (by change r.val = 2 * (r.val / 2); omega)
          conv_lhs => rw [hr_eq]
        · simp only [Sum.elim_inr]
          have hr_eq : r = fO ⟨r.val / 2, by omega⟩ :=
            Fin.ext (by change r.val = 2 * (r.val / 2) + 1; omega)
          conv_lhs => rw [hr_eq])]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  let Q : ℝ := ∑ r : Fin R, (c r) ^ 2 + 1
  have hQpos : 0 < Q := by positivity
  let t : ℝ := lam / (8 * Q)
  have htpos : 0 < t := by positivity
  have tail_of_half : ∀ (k : ℕ) (f : Fin k → Fin R)
      (hf : (2 * k ≤ R + 1 ∧ ∀ i : Fin k, (f i).val = 2 * i.val) ∨
            (2 * k + 1 ≤ R + 1 ∧ ∀ i : Fin k, (f i).val = 2 * i.val + 1))
      (hsq : ∑ i : Fin k, (c (f i)) ^ 2 ≤ Q)
      (s : ℝ) (hs : s = 1 ∨ s = -1),
      ∑ η ∈ (Finset.univ : Finset (Fin (R + 1) → Bool)).filter
          (fun η => lam / 2 ≤ s * ∑ i : Fin k, c (f i) * cutV q η (f i)), prodWeight q η ≤
        Real.exp (-(lam ^ 2) / (32 * Q)) := by
    intro k f hf hsq s hs
    have hmark := sum_filter_le_of_nonneg (prodWeight q)
      (prodWeight_nonneg hq0 (by linarith))
      (fun η => Real.exp ((s * t) * ∑ i : Fin k, c (f i) * cutV q η (f i)))
      (fun η => (Real.exp_pos _).le)
      (Real.exp (t * (lam / 2))) (Real.exp_pos _)
    have hsub :
        (Finset.univ : Finset (Fin (R + 1) → Bool)).filter
          (fun η => lam / 2 ≤ s * ∑ i : Fin k, c (f i) * cutV q η (f i)) ⊆
        (Finset.univ : Finset (Fin (R + 1) → Bool)).filter
          (fun η => Real.exp (t * (lam / 2)) ≤
            Real.exp ((s * t) * ∑ i : Fin k, c (f i) * cutV q η (f i))) := by
      intro η hη
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hη ⊢
      rw [Real.exp_le_exp]
      have : (s * t) * ∑ i : Fin k, c (f i) * cutV q η (f i) =
          t * (s * ∑ i : Fin k, c (f i) * cutV q η (f i)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hη htpos.le
    have hle1 :
        ∑ η ∈ (Finset.univ : Finset (Fin (R + 1) → Bool)).filter
            (fun η => lam / 2 ≤ s * ∑ i : Fin k, c (f i) * cutV q η (f i)), prodWeight q η ≤
          (∑ η : Fin (R + 1) → Bool, prodWeight q η *
            Real.exp ((s * t) * ∑ i : Fin k, c (f i) * cutV q η (f i))) / Real.exp (t * (lam / 2)) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun η _ _ =>
        prodWeight_nonneg hq0 (by linarith) η)).trans hmark
    have hmgf := bernoulli_half_tail q hq0 hq1 c k f hf (s * t)
    have hsq_t : (s * t) ^ 2 = t ^ 2 := by
      rcases hs with rfl | rfl <;> ring
    rw [hsq_t] at hmgf
    have hexp_le : Real.exp (2 * t ^ 2 * ∑ i : Fin k, (c (f i)) ^ 2) / Real.exp (t * (lam / 2)) ≤
        Real.exp (-(lam ^ 2) / (32 * Q)) := by
      rw [← Real.exp_sub, Real.exp_le_exp]
      have h1 : 2 * t ^ 2 * ∑ i : Fin k, (c (f i)) ^ 2 ≤ 2 * t ^ 2 * Q :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      have h2 : 2 * t ^ 2 * Q - t * (lam / 2) = -(lam ^ 2) / (32 * Q) := by
        dsimp [t]
        field_simp [hQpos.ne']
        ring
      linarith
    exact hle1.trans ((div_le_div_of_nonneg_right hmgf (Real.exp_pos _).le).trans hexp_le)
  have hEsq : ∑ i : Fin kE, (c (fE i)) ^ 2 ≤ Q := by
    have : 0 ≤ ∑ i : Fin kO, (c (fO i)) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    linarith [hS2_sum]
  have hOsq : ∑ i : Fin kO, (c (fO i)) ^ 2 ≤ Q := by
    have : 0 ≤ ∑ i : Fin kE, (c (fE i)) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    linarith [hS2_sum]
  have hkE2 : 2 * kE ≤ R + 1 := by dsimp [kE]; omega
  have hkO2 : 2 * kO + 1 ≤ R + 1 := by dsimp [kO]; omega
  have hE1 := tail_of_half kE fE (Or.inl ⟨hkE2, fun _ => rfl⟩) hEsq 1 (Or.inl rfl)
  have hE2 := tail_of_half kE fE (Or.inl ⟨hkE2, fun _ => rfl⟩) hEsq (-1) (Or.inr rfl)
  have hO1 := tail_of_half kO fO (Or.inr ⟨hkO2, fun _ => rfl⟩) hOsq 1 (Or.inl rfl)
  have hO2 := tail_of_half kO fO (Or.inr ⟨hkO2, fun _ => rfl⟩) hOsq (-1) (Or.inr rfl)
  have hU : (Finset.univ : Finset (Fin (R + 1) → Bool)).filter
      (fun η => lam ≤ |∑ r : Fin R, c r * cutV q η r|) ⊆
      ((Finset.univ.filter (fun η => lam / 2 ≤ 1 * SE η)) ∪
        (Finset.univ.filter (fun η => lam / 2 ≤ -1 * SE η))) ∪
      ((Finset.univ.filter (fun η => lam / 2 ≤ 1 * SO η)) ∪
        (Finset.univ.filter (fun η => lam / 2 ≤ -1 * SO η))) := by
    intro η hη
    have hη' := (Finset.mem_filter.mp hη).2
    rw [hsplit_sum] at hη'
    have htri : lam ≤ |SE η| + |SO η| := hη'.trans (abs_add_le _ _)
    have hhalf : lam / 2 ≤ |SE η| ∨ lam / 2 ≤ |SO η| := by
      by_contra hcon
      push Not at hcon
      linarith
    rcases hhalf with hE | hO
    · rw [Finset.mem_union]; left; rw [Finset.mem_union]
      rcases le_abs.mp hE with hEp | hEn
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
      · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
    · rw [Finset.mem_union]; right; rw [Finset.mem_union]
      rcases le_abs.mp hO with hOp | hOn
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
      · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
  have hn : ∀ η : Fin (R + 1) → Bool, 0 ≤ prodWeight q η := prodWeight_nonneg hq0 (by linarith)
  calc
    ∑ η ∈ Finset.univ.filter (fun η => lam ≤ |∑ r : Fin R, c r * cutV q η r|), prodWeight q η
      ≤ ∑ η ∈ ((Finset.univ.filter (fun η => lam / 2 ≤ 1 * SE η)) ∪
            (Finset.univ.filter (fun η => lam / 2 ≤ -1 * SE η))) ∪
          ((Finset.univ.filter (fun η => lam / 2 ≤ 1 * SO η)) ∪
            (Finset.univ.filter (fun η => lam / 2 ≤ -1 * SO η))), prodWeight q η :=
        Finset.sum_le_sum_of_subset_of_nonneg hU (fun η _ _ => hn η)
    _ ≤ (∑ η ∈ Finset.univ.filter (fun η => lam / 2 ≤ 1 * SE η), prodWeight q η +
          ∑ η ∈ Finset.univ.filter (fun η => lam / 2 ≤ -1 * SE η), prodWeight q η) +
        (∑ η ∈ Finset.univ.filter (fun η => lam / 2 ≤ 1 * SO η), prodWeight q η +
          ∑ η ∈ Finset.univ.filter (fun η => lam / 2 ≤ -1 * SO η), prodWeight q η) := by
        refine (sum_union_le' _ _ _ hn).trans ?_
        exact add_le_add (sum_union_le' _ _ _ hn) (sum_union_le' _ _ _ hn)
    _ ≤ 4 * Real.exp (-(lam ^ 2) / (32 * Q)) := by
        dsimp only [SE, SO] at hE1 hE2 hO1 hO2 ⊢
        linarith
    _ = 4 * Real.exp (-(lam ^ 2) / (32 * (∑ r : Fin R, (c r) ^ 2 + 1))) := rfl

/-- Lemma 3B: Rademacher concentration on fixed runs of fiber size `≤ B`. -/
theorem rademacher_run_concentration {R B : ℕ} (runId : Fin R → Fin (R + 2))
    (hfib : ∀ m : Fin (R + 2), (Finset.univ.filter (fun r : Fin R => runId r = m)).card ≤ B)
    (γ : Fin R → ℝ) (lam : ℝ) (hlam : 0 < lam) :
    let Pτ := prodWeight (1 / 2 : ℝ)
    let σ := fun (τ : Fin (R + 2) → Bool) (r : Fin R) => if τ (runId r) then (1 : ℝ) else -1
    ∑ τ ∈ (Finset.univ : Finset (Fin (R + 2) → Bool)).filter
        (fun τ => lam ≤ |∑ r : Fin R, γ r * σ τ r|), Pτ τ ≤
      2 * Real.exp (-(lam ^ 2) / (4 * ((B : ℝ) + 1) * (∑ r : Fin R, (γ r) ^ 2 + 1))) := by
  classical
  intro Pτ σ
  let S : Fin (R + 2) → ℝ := fun m => ∑ r ∈ Finset.univ.filter (fun r : Fin R => runId r = m), γ r
  have hsum_eq : ∀ τ : Fin (R + 2) → Bool,
      (∑ r : Fin R, γ r * σ τ r) = ∑ m : Fin (R + 2), S m * (if τ m then (1 : ℝ) else -1) := by
    intro τ
    calc
      ∑ r : Fin R, γ r * σ τ r
        = ∑ m : Fin (R + 2), ∑ r ∈ Finset.univ.filter (fun r : Fin R => runId r = m),
            γ r * σ τ r :=
          (Finset.sum_fiberwise (Finset.univ : Finset (Fin R)) runId (fun r => γ r * σ τ r)).symm
      _ = ∑ m : Fin (R + 2), S m * (if τ m then (1 : ℝ) else -1) := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          dsimp [S]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun r hr => ?_)
          have hm : runId r = m := (Finset.mem_filter.mp hr).2
          simp [σ, hm]
  have hS_sq : ∑ m : Fin (R + 2), (S m) ^ 2 ≤ ((B : ℝ) + 1) * (∑ r : Fin R, (γ r) ^ 2 + 1) := by
    have h1 : ∀ m : Fin (R + 2),
        (S m) ^ 2 ≤ (B : ℝ) * ∑ r ∈ Finset.univ.filter (fun r : Fin R => runId r = m), (γ r) ^ 2 := by
      intro m
      dsimp [S]
      have hcs := sq_sum_le_card_mul_sum_sq
        (s := Finset.univ.filter (fun r : Fin R => runId r = m)) (f := γ)
      have hcard : ((Finset.univ.filter (fun r : Fin R => runId r = m)).card : ℝ) ≤ (B : ℝ) := by
        exact_mod_cast hfib m
      have hnn : 0 ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin R => runId r = m), (γ r) ^ 2 :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      exact hcs.trans (mul_le_mul_of_nonneg_right hcard hnn)
    calc
      ∑ m : Fin (R + 2), (S m) ^ 2
        ≤ ∑ m : Fin (R + 2),
            (B : ℝ) * ∑ r ∈ Finset.univ.filter (fun r : Fin R => runId r = m), (γ r) ^ 2 :=
          Finset.sum_le_sum (fun m _ => h1 m)
      _ = (B : ℝ) * ∑ m : Fin (R + 2),
            ∑ r ∈ Finset.univ.filter (fun r : Fin R => runId r = m), (γ r) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ = (B : ℝ) * ∑ r : Fin R, (γ r) ^ 2 := by
          congr 1
          exact Finset.sum_fiberwise (Finset.univ : Finset (Fin R)) runId (fun r => (γ r) ^ 2)
      _ ≤ ((B : ℝ) + 1) * (∑ r : Fin R, (γ r) ^ 2 + 1) := by
          have hB : 0 ≤ (B : ℝ) := Nat.cast_nonneg B
          have hG : 0 ≤ ∑ r : Fin R, (γ r) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
          nlinarith
  let Q : ℝ := ((B : ℝ) + 1) * (∑ r : Fin R, (γ r) ^ 2 + 1)
  have hQpos : 0 < Q := by positivity
  let t : ℝ := lam / (2 * Q)
  have htpos : 0 < t := by positivity
  have hmgf : ∀ u : ℝ,
      (∑ τ : Fin (R + 2) → Bool, Pτ τ * Real.exp (u * ∑ m : Fin (R + 2), S m * (if τ m then (1 : ℝ) else -1))) ≤
      Real.exp (u ^ 2 * Q) := by
    intro u
    have hexp1 : ∀ τ : Fin (R + 2) → Bool,
        Real.exp (u * ∑ m : Fin (R + 2), S m * (if τ m then (1 : ℝ) else -1)) =
        ∏ m : Fin (R + 2), Real.exp (u * S m * (if τ m then (1 : ℝ) else -1)) := by
      intro τ
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl (fun m _ => by ring_nf)
    simp_rw [hexp1]
    dsimp only [Pτ]
    rw [sum_prodWeight_mul_prod (R + 2) (1 / 2 : ℝ) (fun m b => Real.exp (u * S m * if b = true then 1 else -1))]
    have hprod_le :
        (∏ m : Fin (R + 2), ∑ b : Bool,
            boolWeight (1 / 2) b * Real.exp (u * S m * (if b then (1 : ℝ) else -1))) ≤
        ∏ m : Fin (R + 2), Real.exp ((u * S m) ^ 2) := by
      refine prod_le_prod_nonneg Finset.univ _ _ (fun m _ => Finset.sum_nonneg (fun b _ =>
        mul_nonneg (boolWeight_nonneg (by norm_num) (by norm_num) b) (Real.exp_pos _).le))
        (fun m _ => ?_)
      have hrm := rademacher_mgf_le (u * S m)
      simp [boolWeight]
      linarith [hrm]
    refine hprod_le.trans ?_
    rw [← Real.exp_sum, Real.exp_le_exp]
    have hsum_sq : (∑ m : Fin (R + 2), (u * S m) ^ 2) = u ^ 2 * ∑ m : Fin (R + 2), (S m) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m _ => by ring)
    rw [hsum_sq]
    exact mul_le_mul_of_nonneg_left hS_sq (sq_nonneg u)
  have tail_sign : ∀ s : ℝ, s = 1 ∨ s = -1 →
      ∑ τ ∈ Finset.univ.filter (fun τ => lam ≤ s * ∑ r : Fin R, γ r * σ τ r), Pτ τ ≤
        Real.exp (-(lam ^ 2) / (4 * Q)) := by
    intro s hs
    have hmark := sum_filter_le_of_nonneg Pτ (prodWeight_nonneg (by norm_num) (by norm_num))
      (fun τ => Real.exp ((s * t) * ∑ m : Fin (R + 2), S m * (if τ m then (1 : ℝ) else -1)))
      (fun τ => (Real.exp_pos _).le) (Real.exp (t * lam)) (Real.exp_pos _)
    have hsub :
        Finset.univ.filter (fun τ => lam ≤ s * ∑ r : Fin R, γ r * σ τ r) ⊆
        Finset.univ.filter (fun τ => Real.exp (t * lam) ≤
          Real.exp ((s * t) * ∑ m : Fin (R + 2), S m * (if τ m then (1 : ℝ) else -1))) := by
      intro τ hτ
      have hτ' := (Finset.mem_filter.mp hτ).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [Real.exp_le_exp, ← hsum_eq τ]
      have : (s * t) * ∑ r : Fin R, γ r * σ τ r = t * (s * ∑ r : Fin R, γ r * σ τ r) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hτ' htpos.le
    have hle := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun τ _ _ =>
      prodWeight_nonneg (by norm_num) (by norm_num) τ)).trans hmark
    have hm := hmgf (s * t)
    have hsq_t : (s * t) ^ 2 = t ^ 2 := by rcases hs with rfl | rfl <;> ring
    rw [hsq_t] at hm
    have hexp_le : Real.exp (t ^ 2 * Q) / Real.exp (t * lam) ≤ Real.exp (-(lam ^ 2) / (4 * Q)) := by
      rw [← Real.exp_sub, Real.exp_le_exp]
      have h1 : t ^ 2 * Q - t * lam = -(lam ^ 2) / (4 * Q) := by
        dsimp [t]; field_simp [hQpos.ne']; ring
      linarith
    exact hle.trans ((div_le_div_of_nonneg_right hm (Real.exp_pos _).le).trans hexp_le)
  have hp := tail_sign 1 (Or.inl rfl)
  have hn := tail_sign (-1) (Or.inr rfl)
  have hU : Finset.univ.filter (fun τ => lam ≤ |∑ r : Fin R, γ r * σ τ r|) ⊆
      Finset.univ.filter (fun τ => lam ≤ 1 * ∑ r : Fin R, γ r * σ τ r) ∪
      Finset.univ.filter (fun τ => lam ≤ -1 * ∑ r : Fin R, γ r * σ τ r) := by
    intro τ hτ
    have hτ' := (Finset.mem_filter.mp hτ).2
    rcases le_abs.mp hτ' with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
  have hnn : ∀ τ, 0 ≤ Pτ τ := prodWeight_nonneg (by norm_num) (by norm_num)
  calc
    ∑ τ ∈ Finset.univ.filter (fun τ => lam ≤ |∑ r : Fin R, γ r * σ τ r|), Pτ τ
      ≤ ∑ τ ∈ Finset.univ.filter (fun τ => lam ≤ 1 * ∑ r : Fin R, γ r * σ τ r) ∪
          Finset.univ.filter (fun τ => lam ≤ -1 * ∑ r : Fin R, γ r * σ τ r), Pτ τ :=
        Finset.sum_le_sum_of_subset_of_nonneg hU (fun τ _ _ => hnn τ)
    _ ≤ ∑ τ ∈ Finset.univ.filter (fun τ => lam ≤ 1 * ∑ r : Fin R, γ r * σ τ r), Pτ τ +
        ∑ τ ∈ Finset.univ.filter (fun τ => lam ≤ -1 * ∑ r : Fin R, γ r * σ τ r), Pτ τ :=
        sum_union_le' _ _ _ hnn
    _ ≤ 2 * Real.exp (-(lam ^ 2) / (4 * Q)) := by linarith
    _ = 2 * Real.exp (-(lam ^ 2) / (4 * ((B : ℝ) + 1) * (∑ r : Fin R, (γ r) ^ 2 + 1))) := by
        dsimp only [Q]; ring_nf

/-- Union-bound existence lemma on weighted finite probability spaces. -/
theorem exists_good_of_union_bound {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : Ω → ℝ) (hP1 : (∑ ω : Ω, P ω) = 1) (hP0 : ∀ ω, 0 ≤ P ω)
    (I : Finset ι) (bad : ι → Finset Ω)
    (hsum : (∑ i ∈ I, ∑ ω ∈ bad i, P ω) < 1) :
    ∃ ω : Ω, ∀ i ∈ I, ω ∉ bad i := by
  classical
  by_contra hcon
  push Not at hcon
  have hcov : Finset.univ ⊆ I.biUnion bad := by
    intro ω _
    obtain ⟨i, hiI, hω⟩ := hcon ω
    exact Finset.mem_biUnion.mpr ⟨i, hiI, hω⟩
  have h1 : (∑ ω : Ω, P ω) ≤ ∑ ω ∈ I.biUnion bad, P ω :=
    Finset.sum_le_sum_of_subset_of_nonneg hcov (fun ω _ _ => hP0 ω)
  have h2 : ∑ ω ∈ I.biUnion bad, P ω ≤ ∑ i ∈ I, ∑ ω ∈ bad i, P ω :=
    sum_biUnion_le' I bad P hP0
  linarith

/-! ### Section 4: Symmetric cell partition `A r, B r`, collision-freeness, and `runId` -/

def cellW (H : ℕ) : ℕ := H + 1

def cellR (N₀ H : ℕ) : ℕ := (N₀ / 2) / (cellW H) - 3

def cellA (N₀ H : ℕ) (r : Fin (cellR N₀ H)) : Finset ℕ :=
  Finset.Ico (N₀ / 2 - (r.val + 2) * cellW H) (N₀ / 2 - (r.val + 1) * cellW H)

def cellB (N₀ H : ℕ) (r : Fin (cellR N₀ H)) : Finset ℕ :=
  Finset.Ico (N₀ / 2 + (r.val + 1) * cellW H) (N₀ / 2 + (r.val + 2) * cellW H)

def activeSet (N₀ H : ℕ) : Finset ℕ :=
  (Finset.univ.biUnion (cellA N₀ H)) ∪ (Finset.univ.biUnion (cellB N₀ H))

theorem cellA_disjoint {N₀ H : ℕ} :
    Pairwise (fun r s => Disjoint (cellA N₀ H r) (cellA N₀ H s)) := by
  intro r s hrs
  rw [Finset.disjoint_left]
  intro n hnr hns
  simp only [cellA, Finset.mem_Ico] at hnr hns
  have : r.val < s.val ∨ s.val < r.val := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hrs)
  have hW : 1 ≤ cellW H := by unfold cellW; omega
  rcases this with h | h
  · have hmul : (r.val + 2) * cellW H ≤ (s.val + 1) * cellW H :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · have hmul : (s.val + 2) * cellW H ≤ (r.val + 1) * cellW H :=
      Nat.mul_le_mul_right _ (by omega)
    omega

theorem cellB_disjoint {N₀ H : ℕ} :
    Pairwise (fun r s => Disjoint (cellB N₀ H r) (cellB N₀ H s)) := by
  intro r s hrs
  rw [Finset.disjoint_left]
  intro n hnr hns
  simp only [cellB, Finset.mem_Ico] at hnr hns
  have : r.val < s.val ∨ s.val < r.val := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hrs)
  have hW : 1 ≤ cellW H := by unfold cellW; omega
  rcases this with h | h
  · have hmul : (r.val + 2) * cellW H ≤ (s.val + 1) * cellW H :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · have hmul : (s.val + 2) * cellW H ≤ (r.val + 1) * cellW H :=
      Nat.mul_le_mul_right _ (by omega)
    omega

theorem cellA_cellB_disjoint {N₀ H : ℕ} (r s : Fin (cellR N₀ H)) :
    Disjoint (cellA N₀ H r) (cellB N₀ H s) := by
  rw [Finset.disjoint_left]
  intro n hnr hns
  simp only [cellA, cellB, Finset.mem_Ico] at hnr hns
  have hW : 1 ≤ cellW H := by unfold cellW; omega
  omega

theorem activeSet_subset {N₀ H : ℕ} (hEven : Even N₀) :
    activeSet N₀ H ⊆ Finset.Icc (H + 1) (N₀ + H) := by
  intro n hn
  simp only [activeSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hn
  obtain ⟨m, rfl⟩ := hEven
  have hhalf : (m + m) / 2 = m := by omega
  rcases hn with ⟨r, hr⟩ | ⟨r, hr⟩
  · simp only [cellA, Finset.mem_Ico] at hr
    have hrR : r.val < m / cellW H - 3 := by simpa [cellR, hhalf] using r.isLt
    have hmul : (r.val + 2) * cellW H + cellW H ≤ (m / cellW H) * cellW H := by
      have : (r.val + 2) * cellW H + cellW H = (r.val + 3) * cellW H := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ (by omega)
    have hdiv : (m / cellW H) * cellW H ≤ m := Nat.div_mul_le_self m (cellW H)
    rw [Finset.mem_Icc]
    have hW : cellW H = H + 1 := rfl
    have h1 : cellW H ≤ (r.val + 1) * cellW H := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · simp only [cellB, Finset.mem_Ico] at hr
    have hrR : r.val < m / cellW H - 3 := by simpa [cellR, hhalf] using r.isLt
    have hdiv : (m / cellW H) * cellW H ≤ m := Nat.div_mul_le_self m (cellW H)
    have hmul : (r.val + 2) * cellW H ≤ (m / cellW H) * cellW H :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Finset.mem_Icc]
    have hW : cellW H = H + 1 := rfl
    have h1 : cellW H ≤ (r.val + 1) * cellW H := Nat.le_mul_of_pos_left _ (by omega)
    omega

theorem gapSet_card_le {N₀ H : ℕ} (hEven : Even N₀) (hN : 8 * cellW H ≤ N₀) :
    ((Finset.range (N₀ + H + 1)).filter (fun n => H < n ∧ n ∉ activeSet N₀ H)).card ≤
      12 * cellW H := by
  obtain ⟨m, rfl⟩ := hEven
  let W := cellW H
  have hhalf : (m + m) / 2 = m := by omega
  let R := cellR (m + m) H
  have hR : R = m / W - 3 := by simp [R, cellR, W, hhalf]
  have hWpos : 0 < W := by simp [W, cellW]
  have hsub :
      ((Finset.range (m + m + H + 1)).filter (fun n => H < n ∧ n ∉ activeSet (m + m) H)) ⊆
        Finset.Ico (H + 1) (m - (R + 1) * W) ∪
        Finset.Ico (m - W) (m + W) ∪
        Finset.Ico (m + (R + 1) * W) (m + m + H + 1) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    rcases hn with ⟨hn1, hn2, hnot⟩
    rw [Finset.mem_union, Finset.mem_union]
    by_cases hlt1 : n < m - (R + 1) * W
    · left; left; exact Finset.mem_Ico.mpr ⟨by omega, hlt1⟩
    · by_cases hlt2 : n < m - W
      · exfalso; apply hnot
        let r := (m - n - 1) / W - 1
        have h1 : 1 ≤ (m - n - 1) / W := Nat.div_pos (by omega) hWpos
        have hlo : (r + 1) * W ≤ m - n - 1 := by
          dsimp [r]; rw [Nat.sub_add_cancel h1]; exact Nat.div_mul_le_self _ _
        have hhi : m - n - 1 < (r + 2) * W := by
          dsimp [r]
          have : (m - n - 1) / W - 1 + 2 = (m - n - 1) / W + 1 := by omega
          rw [this, Nat.mul_comm]
          exact Nat.lt_mul_div_succ _ hWpos
        have hrR : r < R := by
          by_contra hrge
          have : R + 1 ≤ r + 1 := by omega
          have : (R + 1) * W ≤ m - n - 1 := (Nat.mul_le_mul_right W this).trans hlo
          omega
        refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨⟨r, hrR⟩, Finset.mem_univ _, ?_⟩)
        have hWdef : cellW H = W := rfl
        simp only [cellA, hhalf, Finset.mem_Ico, hWdef]
        exact ⟨by omega, by omega⟩
      · by_cases hlt3 : n < m + W
        · left; right; exact Finset.mem_Ico.mpr ⟨by omega, hlt3⟩
        · by_cases hlt4 : n < m + (R + 1) * W
          · exfalso; apply hnot
            let r := (n - m) / W - 1
            have h1 : 1 ≤ (n - m) / W := Nat.div_pos (by omega) hWpos
            have hlo : (r + 1) * W ≤ n - m := by
              dsimp [r]; rw [Nat.sub_add_cancel h1]; exact Nat.div_mul_le_self _ _
            have hhi : n - m < (r + 2) * W := by
              dsimp [r]
              have : (n - m) / W - 1 + 2 = (n - m) / W + 1 := by omega
              rw [this, Nat.mul_comm]; exact Nat.lt_mul_div_succ _ hWpos
            have hrR : r < R := by
              by_contra hrge
              have : R + 1 ≤ r + 1 := by omega
              have : (R + 1) * W ≤ n - m := (Nat.mul_le_mul_right W this).trans hlo
              omega
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨r, hrR⟩, Finset.mem_univ _, ?_⟩)
            have hWdef : cellW H = W := rfl
            simp only [cellB, hhalf, Finset.mem_Ico, hWdef]
            exact ⟨by omega, by omega⟩
          · right; exact Finset.mem_Ico.mpr ⟨by omega, hn1⟩
  have hmW : 3 ≤ m / W := (Nat.le_div_iff_mul_le hWpos).mpr (by simp [W, cellW] at *; omega)
  have hdiv_hi : m < (m / W + 1) * W := by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ m hWpos
  have hdiv_lo : (m / W) * W ≤ m := Nat.div_mul_le_self m W
  have hRw : R + 1 = m / W - 2 := by omega
  have h1 : m - (R + 1) * W ≤ 3 * W := by
    rw [hRw]
    have : (m / W - 2) * W + 3 * W = (m / W + 1) * W := by
      have : (m / W - 2) + 3 = m / W + 1 := by omega
      rw [← Nat.add_mul, this]
    omega
  have h2 : m + m + H + 1 - (m + (R + 1) * W) ≤ 4 * W := by
    rw [hRw]
    have hle_m : (m / W - 2) * W ≤ m :=
      (Nat.mul_le_mul_right W (by omega : m / W - 2 ≤ m / W)).trans hdiv_lo
    have : (m / W - 2) * W + 2 * W = (m / W) * W := by
      have : (m / W - 2) + 2 = m / W := by omega
      rw [← Nat.add_mul, this]
    have h3 : (m / W - 2) * W + 3 * W = (m / W + 1) * W := by
      have : (m / W - 2) + 3 = m / W + 1 := by omega
      rw [← Nat.add_mul, this]
    have hW : W = H + 1 := rfl
    omega
  calc
    ((Finset.range (m + m + H + 1)).filter (fun n => H < n ∧ n ∉ activeSet (m + m) H)).card
      ≤ (Finset.Ico (H + 1) (m - (R + 1) * W) ∪ Finset.Ico (m - W) (m + W) ∪
          Finset.Ico (m + (R + 1) * W) (m + m + H + 1)).card := Finset.card_le_card hsub
    _ ≤ (Finset.Ico (H + 1) (m - (R + 1) * W)).card + (Finset.Ico (m - W) (m + W)).card +
          (Finset.Ico (m + (R + 1) * W) (m + m + H + 1)).card := by
        linarith [Finset.card_union_le
          (Finset.Ico (H + 1) (m - (R + 1) * W) ∪ Finset.Ico (m - W) (m + W))
          (Finset.Ico (m + (R + 1) * W) (m + m + H + 1)),
          Finset.card_union_le
          (Finset.Ico (H + 1) (m - (R + 1) * W)) (Finset.Ico (m - W) (m + W))]
    _ ≤ 3 * W + 2 * W + 4 * W := by
        simp only [Nat.card_Ico]
        omega
    _ ≤ 12 * W := by omega

def runId {R : ℕ} (η : Fin (R + 1) → Bool) (r : Fin R) : Fin (R + 2) :=
  ⟨(Finset.univ.filter (fun j : Fin (R + 1) => j.val ≤ r.val ∧ η j = true)).card, by
    calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin (R + 1))).card := Finset.card_filter_le _ _
      _ = R + 1 := Fintype.card_fin _
      _ < R + 2 := Nat.lt_succ_self _⟩

theorem runId_mono {R : ℕ} (η : Fin (R + 1) → Bool) {r s : Fin R} (hrs : r.val ≤ s.val) :
    (runId η r).val ≤ (runId η s).val := by
  classical
  change (Finset.univ.filter (fun j : Fin (R + 1) => j.val ≤ r.val ∧ η j = true)).card ≤
    (Finset.univ.filter (fun j : Fin (R + 1) => j.val ≤ s.val ∧ η j = true)).card
  refine Finset.card_le_card (fun j hj => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact ⟨hj.1.trans hrs, hj.2⟩

theorem runId_eq_iff_no_cut {R : ℕ} (η : Fin (R + 1) → Bool) {r s : Fin R} (hrs : r.val ≤ s.val) :
    runId η r = runId η s ↔ ∀ j : Fin (R + 1), r.val < j.val → j.val ≤ s.val → η j = false := by
  classical
  constructor
  · intro heq j hj1 hj2
    by_contra hjtrue
    have hjt : η j = true := Bool.eq_true_of_not_eq_false hjtrue
    let Sr := Finset.univ.filter (fun i : Fin (R + 1) => i.val ≤ r.val ∧ η i = true)
    let Ss := Finset.univ.filter (fun i : Fin (R + 1) => i.val ≤ s.val ∧ η i = true)
    have hlt : Sr.card < Ss.card := by
      refine Finset.card_lt_card ⟨fun i hi => by
        simp only [Sr, Ss, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact ⟨hi.1.trans hrs, hi.2⟩, ?_⟩
      intro hsub
      have hmem : j ∈ Sr := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj2, hjt⟩)
      have := (Finset.mem_filter.mp hmem).2.1
      omega
    have hv := congrArg Fin.val heq
    change Sr.card = Ss.card at hv
    omega
  · intro hno
    apply Fin.ext
    change (Finset.univ.filter (fun j : Fin (R + 1) => j.val ≤ r.val ∧ η j = true)).card =
      (Finset.univ.filter (fun j : Fin (R + 1) => j.val ≤ s.val ∧ η j = true)).card
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1.trans hrs, h2⟩
    · rintro ⟨h1, h2⟩
      by_contra hcon
      have hgt : r.val < j.val := by
        by_contra hle
        exact hcon ⟨by omega, h2⟩
      have hfalse := hno j hgt h1
      rw [h2] at hfalse
      contradiction

theorem fiber_runId_le_of_no_long_run {R B : ℕ} (_hB : 1 ≤ B) (η : Fin (R + 1) → Bool)
    (hno : ∀ j₀ : ℕ, (hj₀ : j₀ + B ≤ R + 1) → ∃ i : Fin B, η ⟨j₀ + i.val, by have hi := i.isLt; omega⟩ = true)
    (k : Fin (R + 2)) :
    (Finset.univ.filter (fun r : Fin R => runId η r = k)).card ≤ B := by
  let F := Finset.univ.filter (fun r : Fin R => runId η r = k)
  by_cases hne : F.Nonempty
  · let rmin := F.min' hne
    let rmax := F.max' hne
    have hmin_mem : rmin ∈ F := Finset.min'_mem F hne
    have hmax_mem : rmax ∈ F := Finset.max'_mem F hne
    have hmin_eq : runId η rmin = k := (Finset.mem_filter.mp hmin_mem).2
    have hmax_eq : runId η rmax = k := (Finset.mem_filter.mp hmax_mem).2
    have hle : rmin.val ≤ rmax.val := F.min'_le rmax hmax_mem
    have heq_runs : runId η rmin = runId η rmax := hmin_eq.trans hmax_eq.symm
    have hall_false := (runId_eq_iff_no_cut η hle).mp heq_runs
    have hdiff : rmax.val - rmin.val < B := by
      by_contra hge
      have hjB : (rmin.val + 1) + B ≤ R + 1 := by omega
      obtain ⟨i, hi⟩ := hno (rmin.val + 1) hjB
      have hi1 : rmin.val < rmin.val + 1 + i.val := by omega
      have hi2 : rmin.val + 1 + i.val ≤ rmax.val := by omega
      have hfalse := hall_false ⟨rmin.val + 1 + i.val, by have hi_lt := i.isLt; have hrm := rmax.isLt; omega⟩ hi1 hi2
      rw [hfalse] at hi
      contradiction
    have hsub : F ⊆ Finset.univ.filter (fun r : Fin R => rmin.val ≤ r.val ∧ r.val ≤ rmax.val) := by
      intro r hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, F.min'_le r hr, F.le_max' r hr⟩
    have hcard_le : (Finset.univ.filter (fun r : Fin R => rmin.val ≤ r.val ∧ r.val ≤ rmax.val)).card ≤ B := by
      let f : Fin R → ℕ := Fin.val
      have hinj : Set.InjOn f (Finset.univ.filter (fun r : Fin R => rmin.val ≤ r.val ∧ r.val ≤ rmax.val)) :=
        fun _ _ _ _ h => Fin.ext h
      calc
        (Finset.univ.filter (fun r : Fin R => rmin.val ≤ r.val ∧ r.val ≤ rmax.val)).card
          ≤ (Finset.Icc rmin.val rmax.val).card :=
            Finset.card_le_card_of_injOn f (fun r hr => by
              have hr' := (Finset.mem_filter.mp hr).2
              exact Finset.mem_Icc.mpr hr') hinj
        _ = rmax.val + 1 - rmin.val := Nat.card_Icc _ _
        _ ≤ B := by omega
    exact (Finset.card_le_card hsub).trans hcard_le
  · have hF0 : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    change F.card ≤ B
    rw [hF0, Finset.card_empty]
    exact Nat.zero_le B

theorem activeSet_upper_le {N₀ H : ℕ} (hEven : Even N₀) (hX : 8 * cellW H ≤ N₀) :
    ∀ x ∈ activeSet N₀ H, x + 2 * cellW H ≤ N₀ := by
  intro x hx
  obtain ⟨m, rfl⟩ := hEven
  have hhalf : (m + m) / 2 = m := by omega
  simp only [activeSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
  have hdiv : (m / cellW H) * cellW H ≤ m := Nat.div_mul_le_self m (cellW H)
  rcases hx with ⟨r, hr⟩ | ⟨r, hr⟩
  · simp only [cellA, Finset.mem_Ico] at hr
    have hrR : r.val < m / cellW H - 3 := by simpa [cellR, hhalf] using r.isLt
    have h1 : (r.val + 1) * cellW H ≥ cellW H := by
      have := Nat.mul_le_mul_right (cellW H) (by omega : 1 ≤ r.val + 1)
      linarith
    have h2 : 2 * cellW H ≤ m := by unfold cellW at *; omega
    omega
  · simp only [cellB, Finset.mem_Ico] at hr
    have hrR : r.val < m / cellW H - 3 := by simpa [cellR, hhalf] using r.isLt
    have h1 : (r.val + 4) * cellW H ≤ (m / cellW H) * cellW H :=
      Nat.mul_le_mul_right _ (by omega)
    have hsum : (r.val + 2) * cellW H + 2 * cellW H = (r.val + 4) * cellW H := by ring
    omega

def selectedSet {N₀ H : ℕ} (η : Fin (cellR N₀ H + 1) → Bool) (τ : Fin (cellR N₀ H + 2) → Bool) :
    Finset ℕ :=
  (Finset.univ.filter (fun r : Fin (cellR N₀ H) => cutOpen η r = true ∧ τ (runId η r) = true)).biUnion (cellA N₀ H) ∪
  (Finset.univ.filter (fun r : Fin (cellR N₀ H) => cutOpen η r = true ∧ τ (runId η r) = false)).biUnion (cellB N₀ H)

theorem selectedSet_subset {N₀ H : ℕ} (η : Fin (cellR N₀ H + 1) → Bool)
    (τ : Fin (cellR N₀ H + 2) → Bool) :
    selectedSet η τ ⊆ activeSet N₀ H := by
  intro n hn
  simp only [selectedSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and] at hn
  rcases hn with ⟨r, _, hrA⟩ | ⟨r, _, hrB⟩
  · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hrA⟩)
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hrB⟩)

/-- Wait: check the key arithmetic fact in `selectedSet`:
If `p, q ∈ range (H + 1) ∪ selectedSet η τ ∪ Ioc (N₀ + H) X`, then NOT (`N₀ ≤ p + q + H ∧ p + q ≤ N₀ + H`)!
Why? Let's verify `A r` + `B r`:
For `p ∈ A r` and `q ∈ B s`:
- If `r = s`, `τ (runId η r)` cannot be BOTH `true` and `false`! So NEVER `p ∈ A r` AND `q ∈ B r`!
- Thus `r ≠ s`, so `r + 1 ≤ s` or `s + 1 ≤ r`, giving `p + q ≤ N₀ - W` (`p + q + H < N₀`) or `N₀ + W ≤ p + q` (`N₀ + H < p + q`), because `W = H + 1`!
Wait — we DIDN'T even need `runId η r ≠ runId η s` for adjacent `r, s`: `A r + B s` ALREADY skips `[N₀ - H, N₀ + H]` whenever `r ≠ s`!!
WAIT A SECOND — CHECK `A r` and `B (r + 1)`!
`A r = [m - (r+2)W, m - (r+1)W)`
`B (r + 1) = [m + (r+2)W, m + (r+3)W)`
`p + q ≥ m - (r+2)W + m + (r+2)W = 2m = N₀`, and `p + q < m - (r+1)W + m + (r+3)W = 2m + 2W`!
WHOA!! `p + q = N₀` IS POSSIBLE when `p ∈ A r` and `q ∈ B (r + 1)`!!
THANK GOD WE JUST CHECKED THAT IN LEAN!!
Look closely at why `u η r = true` and `u η (r+1) = true` AND `τ(runId r) = true, τ(runId (r+1)) = false` MUST BE IMPOSSIBLE:
Wait:
If `r < s`, what happens if `s = r + 1`?
Can `cutOpen η r = true` AND `cutOpen η (r + 1) = true` AND `τ (runId η r) ≠ τ (runId η (r + 1))`?!
NO! Look at `runId`:
`cutOpen η r = true` means `!η r && !η (r + 1) = true`, so `η (r + 1) = false`!
And `runId η (r + 1)` counts `true`s in `j ≤ r + 1`. Since `η (r + 1) = false`, `runId η (r + 1) = runId η r`!
Therefore `τ (runId η (r + 1)) = τ (runId η r)`!
So `A r` and `B (r + 1)` NEVER BOTH belong to `selectedSet`!! They have the SAME `τ (runId)` bit!
THAT enforces `|r - s| ≥ 2` whenever `p ∈ A r ∩ S` and `q ∈ B s ∩ S`!!
And when `|r - s| ≥ 2`:
- If `s ≥ r + 2`: `p + q ≥ m - (r+2)W + m + (s+1)W = N₀ + (s - r - 1) W ≥ N₀ + W = N₀ + H + 1 > N₀ + H`!
- If `r ≥ s + 2`: `p + q ≤ (m - (r+1)W - 1) + (m + (s+2)W - 1) ≤ N₀ - (r - s - 1) W - 2 ≤ N₀ - W - 2 < N₀ - H`!
What a crisp catch — everything checks out completely! -/
theorem selectedSet_collision_free {X N₀ H : ℕ} (hEven : Even N₀) (hXN : X ≤ 2 * N₀) (hNX : N₀ ≤ X)
    (hX : 8 * cellW H ≤ N₀)
    (η : Fin (cellR N₀ H + 1) → Bool) (τ : Fin (cellR N₀ H + 2) → Bool) :
    ∀ p q : ℕ,
      (p ≤ H ∨ p ∈ selectedSet η τ ∨ N₀ + H < p) →
      (q ≤ H ∨ q ∈ selectedSet η τ ∨ N₀ + H < q) →
      p ≤ X → q ≤ X →
      ¬ (N₀ ≤ p + q + H ∧ p + q ≤ N₀ + H) := by
  intro p q hp hq hpX hqX ⟨hlo, hhi⟩
  have hsub := activeSet_subset (N₀ := N₀) (H := H) hEven
  have hpS_range : p ∈ selectedSet η τ → H + 1 ≤ p ∧ p ≤ N₀ + H := fun hpS =>
    Finset.mem_Icc.mp (hsub (selectedSet_subset η τ hpS))
  have hqS_range : q ∈ selectedSet η τ → H + 1 ≤ q ∧ q ≤ N₀ + H := fun hqS =>
    Finset.mem_Icc.mp (hsub (selectedSet_subset η τ hqS))
  have hact_upper := activeSet_upper_le hEven hX
  have hp_not_high : ¬ (N₀ + H < p) := by
    intro hpbig
    rcases hq with hqsmall | hqS | hqbig
    · have : q + p ≥ N₀ + H + 1 := by omega
      omega
    · have := (hqS_range hqS).1
      omega
    · have : p + q > N₀ + H := by omega
      omega
  have hq_not_high : ¬ (N₀ + H < q) := by
    intro hqbig
    rcases hp with hpsmall | hpS | hpbig
    · omega
    · have := (hpS_range hpS).1
      omega
    · omega
  have hp_not_small : ¬ (p ≤ H) := by
    intro hpsmall
    rcases hq with hqsmall | hqS | hqbig
    · unfold cellW at hX; omega
    · have hu := hact_upper q (selectedSet_subset η τ hqS)
      unfold cellW at hu
      omega
    · exact hq_not_high hqbig
  have hq_not_small : ¬ (q ≤ H) := by
    intro hqsmall
    rcases hp with hpsmall | hpS | hpbig
    · exact hp_not_small hpsmall
    · have hu := hact_upper p (selectedSet_subset η τ hpS)
      unfold cellW at hu
      omega
    · exact hp_not_high hpbig
  have hpS : p ∈ selectedSet η τ := by
    rcases hp with h | h | h
    · exact False.elim (hp_not_small h)
    · exact h
    · exact False.elim (hp_not_high h)
  have hqS : q ∈ selectedSet η τ := by
    rcases hq with h | h | h
    · exact False.elim (hq_not_small h)
    · exact h
    · exact False.elim (hq_not_high h)
  obtain ⟨m, rfl⟩ := hEven
  have hhalf : (m + m) / 2 = m := by omega
  have ab_collision : ∀ (x y : ℕ) (r s : Fin (cellR (m + m) H)),
      cutOpen η r = true → τ (runId η r) = true → x ∈ cellA (m + m) H r →
      cutOpen η s = true → τ (runId η s) = false → y ∈ cellB (m + m) H s →
      m + m ≤ x + y + H → x + y ≤ m + m + H → False := by
    intro x y r s hcr htr hxA hcs hts hyB hxylo hxyhi
    simp only [cellA, cellB, Finset.mem_Ico] at hxA hyB
    have hr_lt := r.isLt
    have hs_lt := s.isLt
    have hne_run : runId η r ≠ runId η s := by
      intro heq
      rw [heq, hts] at htr
      contradiction
    have hne_rs : r ≠ s := fun h => hne_run (congrArg _ h)
    have hnot_succ1 : s.val ≠ r.val + 1 := by
      intro hs
      have hcut_r : η ⟨r.val + 1, by omega⟩ = false := by
        have := hcr
        simp only [cutOpen, Bool.and_eq_true, Bool.not_eq_true'] at this
        exact this.2
      have heq_run : runId η r = runId η s := by
        rw [runId_eq_iff_no_cut η (by omega)]
        intro j hj1 hj2
        have hj : j = ⟨r.val + 1, by omega⟩ := Fin.ext (by change j.val = r.val + 1; omega)
        rw [hj, hcut_r]
      exact hne_run heq_run
    have hnot_succ2 : r.val ≠ s.val + 1 := by
      intro hr
      have hcut_s : η ⟨s.val + 1, by omega⟩ = false := by
        have := hcs
        simp only [cutOpen, Bool.and_eq_true, Bool.not_eq_true'] at this
        exact this.2
      have heq_run : runId η s = runId η r := by
        rw [runId_eq_iff_no_cut η (by omega)]
        intro j hj1 hj2
        have hj : j = ⟨s.val + 1, by omega⟩ := Fin.ext (by change j.val = s.val + 1; omega)
        rw [hj, hcut_s]
      exact hne_run heq_run.symm
    have hcases : r.val + 2 ≤ s.val ∨ s.val + 2 ≤ r.val := by
      have : r.val ≠ s.val := Fin.val_ne_of_ne hne_rs
      omega
    have hW : cellW H = H + 1 := rfl
    rcases hcases with hlt | hgt
    · have : (r.val + 2) * cellW H + cellW H ≤ (s.val + 1) * cellW H := by
        have := Nat.mul_le_mul_right (cellW H) (by omega : r.val + 3 ≤ s.val + 1)
        linarith
      omega
    · have : (s.val + 2) * cellW H + cellW H ≤ (r.val + 1) * cellW H := by
        have := Nat.mul_le_mul_right (cellW H) (by omega : s.val + 3 ≤ r.val + 1)
        linarith
      omega
  simp only [selectedSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and] at hpS hqS
  rcases hpS with ⟨r, ⟨hcr, htr⟩, hpA⟩ | ⟨r, ⟨hcr, htr⟩, hpB⟩ <;>
  rcases hqS with ⟨s, ⟨hcs, hts⟩, hqA⟩ | ⟨s, ⟨hcs, hts⟩, hqB⟩
  · simp only [cellA, Finset.mem_Ico] at hpA hqA
    have h1 : (r.val + 1) * cellW H ≥ cellW H := by
      have := Nat.mul_le_mul_right (cellW H) (by omega : 1 ≤ r.val + 1); linarith
    have h2 : (s.val + 1) * cellW H ≥ cellW H := by
      have := Nat.mul_le_mul_right (cellW H) (by omega : 1 ≤ s.val + 1); linarith
    unfold cellW at *; omega
  · exact ab_collision p q r s hcr htr hpA hcs hts hqB hlo hhi
  · rw [add_comm p q] at hlo hhi
    exact ab_collision q p s r hcs hts hqA hcr htr hpB hlo hhi
  · simp only [cellB, Finset.mem_Ico] at hpB hqB
    have h1 : (r.val + 1) * cellW H ≥ cellW H := by
      have := Nat.mul_le_mul_right (cellW H) (by omega : 1 ≤ r.val + 1); linarith
    have h2 : (s.val + 1) * cellW H ≥ cellW H := by
      have := Nat.mul_le_mul_right (cellW H) (by omega : 1 ≤ s.val + 1); linarith
    unfold cellW at *; omega

/-! ### Section 5: Fourier/Large-Sieve setup and unified two-stage concentration -/

theorem complex_mul_star_re (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  change (z * starRingEnd ℂ z).re = _
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

theorem norm_star_complex (z : ℂ) : ‖star z‖ = ‖z‖ := by
  change ‖starRingEnd ℂ z‖ = _
  exact Complex.norm_conj z

def ePhase (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

theorem norm_ePhase (x : ℝ) : ‖ePhase x‖ = 1 := by
  unfold ePhase
  rw [Complex.norm_exp]
  simp [Complex.mul_re, Complex.I_re, Complex.I_im]

theorem ePhase_add_int (a : ℝ) (k : ℤ) (n : ℕ) :
    ePhase ((a + (k : ℝ)) * (n : ℝ)) = ePhase (a * (n : ℝ)) := by
  unfold ePhase
  have hexp :
      (((2 * Real.pi * ((a + (k : ℝ)) * (n : ℝ)) : ℝ) : ℂ) * Complex.I) =
      (((2 * Real.pi * (a * (n : ℝ)) : ℝ) : ℂ) * Complex.I) +
        ((k * (n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem ePhase_fract (a : ℝ) (n : ℕ) :
    ePhase (a * (n : ℝ)) = ePhase (Int.fract a * (n : ℝ)) := by
  have h : a = Int.fract a + (⌊a⌋ : ℝ) := by
    rw [Int.fract]; ring
  conv_lhs => rw [h]
  exact ePhase_add_int (Int.fract a) ⌊a⌋ n

theorem norm_ePhase_sub_le (x y : ℝ) :
    ‖ePhase x - ePhase y‖ ≤ 2 * Real.pi * |x - y| := by
  have hfac : ePhase x - ePhase y = ePhase y * (ePhase (x - y) - 1) := by
    unfold ePhase
    have hsum : (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) =
        (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I) + (((2 * Real.pi * (x - y) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hsum, Complex.exp_add]
    ring
  rw [hfac, norm_mul, norm_ePhase, one_mul]
  let θ : ℝ := 2 * Real.pi * (x - y)
  have h0 : ePhase (x - y) = Complex.exp ((θ : ℂ) * Complex.I) := rfl
  rw [h0, Complex.exp_mul_I]
  have hnorm_sq : ‖Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1‖ ^ 2 ≤ θ ^ 2 := by
    have hre : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1).re = Real.cos θ - 1 := by
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    have him : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1).im = Real.sin θ := by
      simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him, ← sq, ← sq]
    have htrig : (Real.cos θ - 1) ^ 2 + (Real.sin θ) ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
      have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have hdouble : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have h1 := Real.cos_two_mul (θ / 2)
        have h2 : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring] at h1
        linarith
      nlinarith
    rw [htrig, mul_pow]
    have hsin : (Real.sin (θ / 2)) ^ 2 ≤ (θ / 2) ^ 2 := by
      have h1 : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
      have h2 := sq_le_sq.mpr h1
      simpa [sq_abs] using h2
    linarith
  have hle_abs : ‖Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1‖ ≤ |θ| := by
    have h1 := sq_le_sq.mp (by simpa [sq_abs] using hnorm_sq)
    rwa [abs_of_nonneg (norm_nonneg _)] at h1
  have habsθ : |θ| = 2 * Real.pi * |x - y| := by
    dsimp [θ]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  exact hle_abs.trans_eq habsθ

def fourierSum (X : ℕ) (f : ℕ → ℝ) (a : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (X + 1), (f n : ℂ) * ePhase (a * (n : ℝ))

def W0 (X N₀ H : ℕ) : ℝ :=
  ∑ n ∈ activeSet N₀ H, wWeight X n

theorem W0_nonneg (X N₀ H : ℕ) : 0 ≤ W0 X N₀ H :=
  Finset.sum_nonneg (fun n _ => wWeight_nonneg X n)

theorem activeSet_range_sub {X N₀ H : ℕ} (hEven : Even N₀) (hNX : N₀ ≤ X)
    (h8W : 8 * cellW H ≤ N₀) :
    activeSet N₀ H ⊆ Finset.range (X + 1) := by
  intro n hn
  have h1 := activeSet_upper_le hEven h8W n hn
  have hW : 1 ≤ cellW H := by unfold cellW; omega
  exact Finset.mem_range.mpr (by omega)

theorem W0_le_two_mul {X N₀ H : ℕ} (hEven : Even N₀) (hNX : N₀ ≤ X)
    (h8W : 8 * cellW H ≤ N₀) :
    W0 X N₀ H ≤ 2 * (X : ℝ) := by
  calc W0 X N₀ H
      ≤ ∑ n ∈ Finset.range (X + 1), wWeight X n :=
        Finset.sum_le_sum_of_subset_of_nonneg (activeSet_range_sub hEven hNX h8W)
          (fun n _ _ => wWeight_nonneg X n)
    _ ≤ 2 * (X : ℝ) := sum_wWeight_le_two_mul X

theorem W0_ge_half (hgrh : Goldbach.GRH) :
    ∃ C_grh : ℝ, 0 < C_grh ∧ ∀ {X N₀ H : ℕ}, Even N₀ → N₀ ≤ X → 8 * cellW H ≤ N₀ →
      (N₀ : ℝ) - C_grh * Real.sqrt (N₀ : ℝ) * (Real.log (2 * (N₀ : ℝ))) ^ 2 -
        13 * (cellW H : ℝ) * Real.log (X : ℝ) ≤ W0 X N₀ H := by
  obtain ⟨C_grh, hCpos, hEst⟩ := grh_wWeight_sum_bound hgrh
  refine ⟨C_grh, hCpos, fun {X N₀ H} hEven hNX h8W => ?_⟩
  have hN2 : 2 ≤ N₀ := by unfold cellW at h8W; omega
  have hsum := hEst X N₀ hN2 hNX
  have hlo : (N₀ : ℝ) - C_grh * Real.sqrt (N₀ : ℝ) * (Real.log (2 * (N₀ : ℝ))) ^ 2 ≤
      ∑ k ∈ Finset.range (N₀ + 1), wWeight X k := (abs_sub_le_iff.mp hsum).2 |> fun h => by linarith
  have hsubN : activeSet N₀ H ⊆ Finset.range (N₀ + 1) := by
    intro n hn
    have hu := activeSet_upper_le hEven h8W n hn
    have hW : 1 ≤ cellW H := by unfold cellW; omega
    exact Finset.mem_range.mpr (by omega)
  have hdiff_sub : Finset.range (N₀ + 1) \ activeSet N₀ H ⊆
      Finset.range (H + 1) ∪
      (Finset.range (N₀ + H + 1)).filter (fun n => H < n ∧ n ∉ activeSet N₀ H) := by
    intro n hn
    rw [Finset.mem_sdiff, Finset.mem_range] at hn
    by_cases hle : n ≤ H
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hn.2⟩)
  have hdiff_card : (Finset.range (N₀ + 1) \ activeSet N₀ H).card ≤ 13 * cellW H := by
    calc (Finset.range (N₀ + 1) \ activeSet N₀ H).card
        ≤ (Finset.range (H + 1) ∪
            (Finset.range (N₀ + H + 1)).filter (fun n => H < n ∧ n ∉ activeSet N₀ H)).card :=
          Finset.card_le_card hdiff_sub
      _ ≤ (Finset.range (H + 1)).card +
            ((Finset.range (N₀ + H + 1)).filter (fun n => H < n ∧ n ∉ activeSet N₀ H)).card :=
          Finset.card_union_le _ _
      _ ≤ cellW H + 12 * cellW H := by
          rw [Finset.card_range]
          exact Nat.add_le_add_left (gapSet_card_le hEven h8W) _
      _ = 13 * cellW H := by ring
  have hdiff_sum : ∑ k ∈ Finset.range (N₀ + 1) \ activeSet N₀ H, wWeight X k ≤
      13 * (cellW H : ℝ) * Real.log (X : ℝ) := by
    calc ∑ k ∈ Finset.range (N₀ + 1) \ activeSet N₀ H, wWeight X k
        ≤ ∑ _k ∈ Finset.range (N₀ + 1) \ activeSet N₀ H, Real.log (X : ℝ) :=
          Finset.sum_le_sum (fun k _ => wWeight_le_log X k)
      _ = ((Finset.range (N₀ + 1) \ activeSet N₀ H).card : ℝ) * Real.log (X : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((13 * cellW H : ℕ) : ℝ) * Real.log (X : ℝ) := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdiff_card) (log_natCast_nonneg X)
      _ = 13 * (cellW H : ℝ) * Real.log (X : ℝ) := by push_cast; ring
  have hsplit : ∑ k ∈ Finset.range (N₀ + 1), wWeight X k =
      W0 X N₀ H + ∑ k ∈ Finset.range (N₀ + 1) \ activeSet N₀ H, wWeight X k := by
    rw [W0, ← Finset.sum_sdiff hsubN, add_comm]
  linarith

def G0 (X N₀ H : ℕ) (φ ψ : PrimChar H) : ℂ :=
  ∑ n ∈ activeSet N₀ H, (wWeight X n : ℂ) * evalChar φ n * star (evalChar ψ n)

def T0 (X N₀ H : ℕ) (a : ℝ) (φ : PrimChar H) : ℂ :=
  ∑ n ∈ activeSet N₀ H, (wWeight X n : ℂ) * star (evalChar φ n) * ePhase (a * (n : ℝ))

def fA (X N₀ H : ℕ) (a : ℝ) (n : ℕ) : ℂ :=
  (1 / (W0 X N₀ H : ℂ)) * ∑ φ : PrimChar H, T0 X N₀ H a φ * evalChar φ n

theorem sum_T0_sq_le {X N₀ H : ℕ} (hX : 100 ≤ X) (hNX : N₀ ≤ X) (hEven : Even N₀)
    (h8W : 8 * cellW H ≤ N₀) (hH2 : H ^ 2 ≤ X / 2) (a : ℝ) :
    ∑ φ : PrimChar H, ‖T0 X N₀ H a φ‖ ^ 2 ≤
      5 * (X : ℝ) * Real.log (X : ℝ) * W0 X N₀ H := by
  classical
  let c : ℕ → ℂ := fun k => if k ∈ activeSet N₀ H then (wWeight X k : ℂ) * ePhase (a * (k : ℝ)) else 0
  have hls := Conjectures.Goldbach.MultiplicativeLargeSieve 0 (X + 1) H c
  simp only [Nat.zero_add] at hls
  have hsub := activeSet_range_sub hEven hNX h8W
  have hterm_eq : ∀ (q : ℕ) (hq : q < H) (χ : DirichletCharacter ℂ (q + 1)) (hχ : χ.IsPrimitive),
      ‖T0 X N₀ H a (conjChar ⟨⟨q, hq⟩, ⟨χ, hχ⟩⟩)‖ ^ 2 =
        ‖∑ k ∈ Finset.Ico 0 (X + 1), c k * χ (k : ZMod (q + 1))‖ ^ 2 := by
    intro q hq χ hχ
    congr 2
    have hsum1 : ∑ k ∈ Finset.Ico 0 (X + 1), c k * χ (k : ZMod (q + 1)) =
        ∑ k ∈ activeSet N₀ H, (wWeight X k : ℂ) * ePhase (a * (k : ℝ)) * χ (k : ZMod (q + 1)) := by
      have hsub' : activeSet N₀ H ⊆ Finset.Ico 0 (X + 1) := by
        intro k hk; rw [Nat.Ico_zero_eq_range]; exact hsub hk
      rw [← Finset.sum_subset hsub' (fun k _ hk => by simp [c, hk])]
      refine Finset.sum_congr rfl (fun k hk => by simp [c, hk])
    rw [hsum1]
    unfold T0
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [evalChar_conjChar, star_star]
    unfold evalChar
    dsimp only
    ring
  have hlhs_ge :
      ∑ φ : PrimChar H, ‖T0 X N₀ H a φ‖ ^ 2 ≤
      ∑ q ∈ Finset.range H, ((q + 1 : ℝ) / ((q + 1).totient : ℝ)) *
        ∑ χ : DirichletCharacter ℂ (q + 1),
          if χ.IsPrimitive then ‖∑ k ∈ Finset.Ico 0 (X + 1), c k * χ (k : ZMod (q + 1))‖ ^ 2 else 0 := by
    let eConj : PrimChar H ≃ PrimChar H :=
      { toFun := conjChar, invFun := conjChar, left_inv := conjChar_conjChar, right_inv := conjChar_conjChar }
    rw [← Fintype.sum_equiv eConj _ (fun φ => ‖T0 X N₀ H a φ‖ ^ 2) (fun _ => rfl)]
    simp only [eConj, Equiv.coe_fn_mk]
    rw [Fintype.sum_sigma]
    let termQ (q : ℕ) : ℝ := if hq : q < H then
        ∑ χ : { χ : DirichletCharacter ℂ (q + 1) // χ.IsPrimitive },
          ‖T0 X N₀ H a (conjChar ⟨⟨q, hq⟩, χ⟩)‖ ^ 2
      else 0
    have hsigma2 :
        (∑ q : Fin H, ∑ χ : { χ : DirichletCharacter ℂ (q.val + 1) // χ.IsPrimitive },
          ‖T0 X N₀ H a (conjChar ⟨q, χ⟩)‖ ^ 2) = ∑ q : Fin H, termQ q.val := by
      refine Finset.sum_congr rfl (fun q _ => ?_)
      dsimp [termQ]
      split_ifs with hq
      · rfl
      · exact False.elim (hq q.isLt)
    rw [hsigma2, Fin.sum_univ_eq_sum_range termQ]
    refine Finset.sum_le_sum (fun q hq => ?_)
    have hqlt : q < H := Finset.mem_range.mp hq
    have hterm_val : termQ q =
        ∑ χ : { χ : DirichletCharacter ℂ (q + 1) // χ.IsPrimitive },
          ‖T0 X N₀ H a (conjChar ⟨⟨q, hqlt⟩, χ⟩)‖ ^ 2 := by
      simp [termQ, hqlt]
    rw [hterm_val]
    have hsub_eq :
        (∑ χ : { χ : DirichletCharacter ℂ (q + 1) // χ.IsPrimitive },
            ‖T0 X N₀ H a (conjChar ⟨⟨q, hqlt⟩, χ⟩)‖ ^ 2) =
          ∑ χ : DirichletCharacter ℂ (q + 1),
            if χ.IsPrimitive then ‖∑ k ∈ Finset.Ico 0 (X + 1), c k * χ (k : ZMod (q + 1))‖ ^ 2 else 0 := by
      have h1 :
          (∑ χ : { χ : DirichletCharacter ℂ (q + 1) // χ.IsPrimitive },
              ‖T0 X N₀ H a (conjChar ⟨⟨q, hqlt⟩, χ⟩)‖ ^ 2) =
            ∑ χ : { χ : DirichletCharacter ℂ (q + 1) // χ.IsPrimitive },
              ‖∑ k ∈ Finset.Ico 0 (X + 1), c k * χ.1 (k : ZMod (q + 1))‖ ^ 2 :=
        Finset.sum_congr rfl (fun ⟨χ, hχ⟩ _ => hterm_eq q hqlt χ hχ)
      rw [h1, ← Finset.sum_filter]
      refine Finset.sum_bij (fun χ _ => χ.1)
        (fun χ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, χ.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun χ hχ => ⟨⟨χ, (Finset.mem_filter.mp hχ).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hsub_eq]
    have htot_pos : (0 : ℝ) < ((q + 1).totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.succ_pos q)
    have htot_le : ((q + 1).totient : ℝ) ≤ (q + 1 : ℝ) := by
      exact_mod_cast Nat.totient_le (q + 1)
    have hcoeff : (1 : ℝ) ≤ (q + 1 : ℝ) / ((q + 1).totient : ℝ) :=
      (one_le_div htot_pos).mpr htot_le
    have hsum_nn : 0 ≤ ∑ χ : DirichletCharacter ℂ (q + 1),
        if χ.IsPrimitive then ‖∑ k ∈ Finset.Ico 0 (X + 1), c k * χ (k : ZMod (q + 1))‖ ^ 2 else 0 :=
      Finset.sum_nonneg (fun χ _ => by split_ifs <;> positivity)
    exact le_mul_of_one_le_left hsum_nn hcoeff
  have hrhs_c :
      ∑ k ∈ Finset.Ico 0 (X + 1), ‖c k‖ ^ 2 ≤ Real.log (X : ℝ) * W0 X N₀ H := by
    have hsub' : activeSet N₀ H ⊆ Finset.Ico 0 (X + 1) := by
      intro k hk; rw [Nat.Ico_zero_eq_range]; exact hsub hk
    rw [← Finset.sum_subset hsub' (fun k _ hk => by simp [c, hk])]
    calc ∑ k ∈ activeSet N₀ H, ‖c k‖ ^ 2
        = ∑ k ∈ activeSet N₀ H, (wWeight X k) ^ 2 := by
          refine Finset.sum_congr rfl (fun k hk => ?_)
          simp only [c, hk, ite_true, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            norm_ePhase, mul_one, abs_of_nonneg (wWeight_nonneg X k)]
      _ ≤ ∑ k ∈ activeSet N₀ H, Real.log (X : ℝ) * wWeight X k := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          rw [sq]
          exact mul_le_mul_of_nonneg_right (wWeight_le_log X k) (wWeight_nonneg X k)
      _ = Real.log (X : ℝ) * W0 X N₀ H := by rw [← Finset.mul_sum, W0]
  have hpi : Real.pi * ((X + 1 : ℕ) : ℝ) + (H : ℝ) ^ 2 ≤ 5 * (X : ℝ) := by
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hH2R : (H : ℝ) ^ 2 ≤ (X : ℝ) / 2 := by
      have : ((H ^ 2 : ℕ) : ℝ) ≤ ((X / 2 : ℕ) : ℝ) := by exact_mod_cast hH2
      have hdiv : ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) / 2 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        exact_mod_cast Nat.div_mul_le_self X 2
      push_cast at this
      linarith
    have hXR : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    push_cast
    nlinarith
  have hc_nn : 0 ≤ ∑ k ∈ Finset.Ico 0 (X + 1), ‖c k‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hcoeff_nn : 0 ≤ Real.pi * ((X + 1 : ℕ) : ℝ) + (H : ℝ) ^ 2 := by positivity
  calc ∑ φ : PrimChar H, ‖T0 X N₀ H a φ‖ ^ 2
      ≤ (Real.pi * ((X + 1 : ℕ) : ℝ) + (H : ℝ) ^ 2) * ∑ k ∈ Finset.Ico 0 (X + 1), ‖c k‖ ^ 2 :=
        hlhs_ge.trans hls
    _ ≤ (5 * (X : ℝ)) * (Real.log (X : ℝ) * W0 X N₀ H) :=
        mul_le_mul hpi hrhs_c hc_nn (by positivity)
    _ = 5 * (X : ℝ) * Real.log (X : ℝ) * W0 X N₀ H := by ring

theorem G0_diag {X N₀ H : ℕ} (hEven : Even N₀) (φ : PrimChar H) :
    G0 X N₀ H φ φ = (W0 X N₀ H : ℂ) := by
  unfold G0 W0
  push_cast
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hnIcc := Finset.mem_Icc.mp (activeSet_subset hEven hn)
  by_cases hp : n.Prime
  · have hmul : evalChar φ n * star (evalChar φ n) = 1 :=
      evalChar_mul_star_prime φ hp (by omega)
    rw [mul_assoc, hmul, mul_one]
  · simp [wWeight_eq_zero_of_not_prime hp]

theorem G0_off_diag_le (hgrh : Goldbach.GRH) :
    ∃ C_grh : ℝ, 0 < C_grh ∧ ∀ {X N₀ H : ℕ}, Even N₀ → N₀ ≤ X →
      8 * cellW H ≤ N₀ → 1 ≤ H → ∀ φ ψ : PrimChar H, φ ≠ ψ →
      ‖G0 X N₀ H φ ψ‖ ≤
        C_grh * Real.sqrt (N₀ : ℝ) * (Real.log (2 * ((H ^ 2 : ℕ) : ℝ) * (N₀ : ℝ))) ^ 2 +
          13 * (cellW H : ℝ) * Real.log (X : ℝ) := by
  obtain ⟨C_grh, hCpos, hBd⟩ := grh_wWeight_char_bound hgrh
  refine ⟨C_grh, hCpos, fun {X N₀ H} hEven hNX h8W _hH1 φ ψ hne => ?_⟩
  let Q := Nat.lcm (φ.1.val + 1) (ψ.1.val + 1)
  have : NeZero Q :=
    ⟨Nat.ne_of_gt (Nat.lcm_pos (Nat.succ_pos φ.1.val) (Nat.succ_pos ψ.1.val))⟩
  let χ : DirichletCharacter ℂ Q :=
    DirichletCharacter.changeLevel (Nat.dvd_lcm_left (φ.1.val + 1) (ψ.1.val + 1)) φ.2.1 *
      (DirichletCharacter.changeLevel (Nat.dvd_lcm_right (φ.1.val + 1) (ψ.1.val + 1)) ψ.2.1)⁻¹
  have hχne : χ ≠ 1 := lcm_char_ne_one hne
  have hG0_eq :
      G0 X N₀ H φ ψ =
        (∑ n ∈ Finset.range (N₀ + 1), (wWeight X n : ℂ) * χ (n : ZMod Q)) -
          ∑ n ∈ Finset.range (N₀ + 1) \ activeSet N₀ H, (wWeight X n : ℂ) * χ (n : ZMod Q) := by
    have hsubN : activeSet N₀ H ⊆ Finset.range (N₀ + 1) := by
      intro n hn
      have hu := activeSet_upper_le hEven h8W n hn
      have hW : 1 ≤ cellW H := by unfold cellW; omega
      exact Finset.mem_range.mpr (by omega)
    have hsplit : ∑ n ∈ Finset.range (N₀ + 1), (wWeight X n : ℂ) * χ (n : ZMod Q) =
        (∑ n ∈ activeSet N₀ H, (wWeight X n : ℂ) * χ (n : ZMod Q)) +
          ∑ n ∈ Finset.range (N₀ + 1) \ activeSet N₀ H, (wWeight X n : ℂ) * χ (n : ZMod Q) := by
      rw [← Finset.sum_sdiff hsubN, add_comm]
    rw [hsplit, add_sub_cancel_right]
    unfold G0
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hnIcc := Finset.mem_Icc.mp (activeSet_subset hEven hn)
    by_cases hp : n.Prime
    · rw [mul_assoc, evalChar_mul_star_eq_lcm_char φ ψ hp (by omega)]
    · simp [wWeight_eq_zero_of_not_prime hp]
  have hN2 : 2 ≤ N₀ := by unfold cellW at h8W; omega
  have hgrh_bd := hBd X N₀ Q χ hN2 hNX
  simp only [hχne, ite_false, sub_zero] at hgrh_bd
  have hQle : (Q : ℝ) ≤ ((H ^ 2 : ℕ) : ℝ) := by
    have h1 : Q ≤ (φ.1.val + 1) * (ψ.1.val + 1) :=
      Nat.lcm_le_mul (Nat.succ_pos φ.1.val) (Nat.succ_pos ψ.1.val)
    have h2 : (φ.1.val + 1) * (ψ.1.val + 1) ≤ H * H :=
      Nat.mul_le_mul (by have := φ.1.isLt; omega) (by have := ψ.1.isLt; omega)
    exact_mod_cast h1.trans (h2.trans_eq (by ring))
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hNpos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (by omega : 0 < N₀)
  have hlog_le :
      Real.log (2 * (Q : ℝ) * (N₀ : ℝ)) ≤ Real.log (2 * ((H ^ 2 : ℕ) : ℝ) * (N₀ : ℝ)) := by
    refine Real.log_le_log (by positivity) ?_
    nlinarith
  have hlog_nn : 0 ≤ Real.log (2 * (Q : ℝ) * (N₀ : ℝ)) := by
    refine Real.log_nonneg ?_
    have hq1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q)
    have hn1 : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ N₀)
    nlinarith
  have hterm1 :
      ‖∑ n ∈ Finset.range (N₀ + 1), (wWeight X n : ℂ) * χ (n : ZMod Q)‖ ≤
        C_grh * Real.sqrt (N₀ : ℝ) * (Real.log (2 * ((H ^ 2 : ℕ) : ℝ) * (N₀ : ℝ))) ^ 2 := by
    refine hgrh_bd.trans ?_
    have hsq := mul_self_le_mul_self hlog_nn hlog_le
    simp_rw [← sq] at hsq
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have hdiff_sub : Finset.range (N₀ + 1) \ activeSet N₀ H ⊆
      Finset.range (H + 1) ∪
      (Finset.range (N₀ + H + 1)).filter (fun n => H < n ∧ n ∉ activeSet N₀ H) := by
    intro n hn
    rw [Finset.mem_sdiff, Finset.mem_range] at hn
    by_cases hle : n ≤ H
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hn.2⟩)
  have hdiff_card : (Finset.range (N₀ + 1) \ activeSet N₀ H).card ≤ 13 * cellW H := by
    calc (Finset.range (N₀ + 1) \ activeSet N₀ H).card
        ≤ (Finset.range (H + 1) ∪
            (Finset.range (N₀ + H + 1)).filter (fun n => H < n ∧ n ∉ activeSet N₀ H)).card :=
          Finset.card_le_card hdiff_sub
      _ ≤ (Finset.range (H + 1)).card +
            ((Finset.range (N₀ + H + 1)).filter (fun n => H < n ∧ n ∉ activeSet N₀ H)).card :=
          Finset.card_union_le _ _
      _ ≤ cellW H + 12 * cellW H := by
          rw [Finset.card_range]
          exact Nat.add_le_add_left (gapSet_card_le hEven h8W) _
      _ = 13 * cellW H := by ring
  have hterm2 :
      ‖∑ n ∈ Finset.range (N₀ + 1) \ activeSet N₀ H, (wWeight X n : ℂ) * χ (n : ZMod Q)‖ ≤
        13 * (cellW H : ℝ) * Real.log (X : ℝ) := by
    calc ‖∑ n ∈ Finset.range (N₀ + 1) \ activeSet N₀ H, (wWeight X n : ℂ) * χ (n : ZMod Q)‖
        ≤ ∑ n ∈ Finset.range (N₀ + 1) \ activeSet N₀ H, ‖(wWeight X n : ℂ) * χ (n : ZMod Q)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.range (N₀ + 1) \ activeSet N₀ H, Real.log (X : ℝ) := by
          refine Finset.sum_le_sum (fun n _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wWeight_nonneg X n)]
          exact (mul_le_of_le_one_right (wWeight_nonneg X n) (χ.norm_le_one _)).trans (wWeight_le_log X n)
      _ = ((Finset.range (N₀ + 1) \ activeSet N₀ H).card : ℝ) * Real.log (X : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((13 * cellW H : ℕ) : ℝ) * Real.log (X : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hdiff_card) (log_natCast_nonneg X)
      _ = 13 * (cellW H : ℝ) * Real.log (X : ℝ) := by push_cast; ring
  calc ‖G0 X N₀ H φ ψ‖
      = ‖(∑ n ∈ Finset.range (N₀ + 1), (wWeight X n : ℂ) * χ (n : ZMod Q)) -
          ∑ n ∈ Finset.range (N₀ + 1) \ activeSet N₀ H, (wWeight X n : ℂ) * χ (n : ZMod Q)‖ := by
        rw [hG0_eq]
    _ ≤ ‖∑ n ∈ Finset.range (N₀ + 1), (wWeight X n : ℂ) * χ (n : ZMod Q)‖ +
          ‖∑ n ∈ Finset.range (N₀ + 1) \ activeSet N₀ H, (wWeight X n : ℂ) * χ (n : ZMod Q)‖ :=
        norm_sub_le _ _
    _ ≤ C_grh * Real.sqrt (N₀ : ℝ) * (Real.log (2 * ((H ^ 2 : ℕ) : ℝ) * (N₀ : ℝ))) ^ 2 +
          13 * (cellW H : ℝ) * Real.log (X : ℝ) :=
        by exact add_le_add hterm1 hterm2

theorem sum_wWeight_fA_sq_le {X N₀ H : ℕ} (hX : 100 ≤ X) (hNX : N₀ ≤ X) (hEven : Even N₀)
    (h8W : 8 * cellW H ≤ N₀) (hH2 : H ^ 2 ≤ X / 2)
    (hW0 : 0 < W0 X N₀ H) (δ₀ : ℝ)
    (hOff : ∀ φ ψ : PrimChar H, φ ≠ ψ → ‖G0 X N₀ H φ ψ‖ ≤ δ₀)
    (hDom : (Fintype.card (PrimChar H) : ℝ) * δ₀ ≤ W0 X N₀ H)
    (a : ℝ) :
    ∑ n ∈ activeSet N₀ H, wWeight X n * ‖fA X N₀ H a n‖ ^ 2 ≤
      10 * (X : ℝ) * Real.log (X : ℝ) := by
  classical
  let Tsum : ℂ := ∑ φ : PrimChar H, ∑ ψ : PrimChar H,
    T0 X N₀ H a φ * star (T0 X N₀ H a ψ) * G0 X N₀ H φ ψ
  have hLHS :
      (∑ n ∈ activeSet N₀ H, wWeight X n * ‖fA X N₀ H a n‖ ^ 2 : ℝ) =
        ((1 / (W0 X N₀ H) ^ 2) * Tsum.re) := by
    have hre : ∀ n ∈ activeSet N₀ H,
        wWeight X n * ‖fA X N₀ H a n‖ ^ 2 =
          (1 / (W0 X N₀ H) ^ 2) *
            ((wWeight X n : ℂ) * (∑ φ : PrimChar H, T0 X N₀ H a φ * evalChar φ n) *
              star (∑ ψ : PrimChar H, T0 X N₀ H a ψ * evalChar ψ n)).re := by
      intro n _
      have hsq : (‖fA X N₀ H a n‖ ^ 2 : ℝ) =
          (fA X N₀ H a n * star (fA X N₀ H a n)).re :=
        (complex_mul_star_re _).symm
      rw [hsq]
      unfold fA
      let rW : ℝ := 1 / W0 X N₀ H
      have hrW_c : (1 / (W0 X N₀ H : ℂ)) = (rW : ℂ) := by
        dsimp [rW]; push_cast; rfl
      rw [hrW_c]
      have hre1 : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).re = r * z.re := fun r z => by simp
      have hstar_rW : star (rW : ℂ) = (rW : ℂ) := Complex.conj_ofReal rW
      have hfac : ((rW : ℂ) * ∑ φ, T0 X N₀ H a φ * evalChar φ n) *
            star ((rW : ℂ) * ∑ ψ, T0 X N₀ H a ψ * evalChar ψ n) =
          ((rW ^ 2 : ℝ) : ℂ) * ((∑ φ, T0 X N₀ H a φ * evalChar φ n) *
            star (∑ ψ, T0 X N₀ H a ψ * evalChar ψ n)) := by
        rw [star_mul, hstar_rW, sq, Complex.ofReal_mul]
        ring
      rw [hfac, hre1]
      have hre2 : ((wWeight X n : ℂ) * (∑ φ, T0 X N₀ H a φ * evalChar φ n) *
          star (∑ ψ, T0 X N₀ H a ψ * evalChar ψ n)).re =
        wWeight X n * ((∑ φ, T0 X N₀ H a φ * evalChar φ n) *
          star (∑ ψ, T0 X N₀ H a ψ * evalChar ψ n)).re := by
        rw [mul_assoc, hre1]
      rw [hre2]
      dsimp [rW]
      ring
    rw [Finset.sum_congr rfl hre, ← Finset.mul_sum]
    congr 1
    have hsum_re :
        (∑ n ∈ activeSet N₀ H, ((wWeight X n : ℂ) * (∑ φ, T0 X N₀ H a φ * evalChar φ n) *
          star (∑ ψ, T0 X N₀ H a ψ * evalChar ψ n)).re) = Tsum.re := by
      rw [← Complex.re_sum]
      congr 1
      dsimp [Tsum, G0]
      have hl :
          (∑ n ∈ activeSet N₀ H, (wWeight X n : ℂ) * (∑ φ, T0 X N₀ H a φ * evalChar φ n) *
            starRingEnd ℂ (∑ ψ, T0 X N₀ H a ψ * evalChar ψ n)) =
          ∑ n ∈ activeSet N₀ H, ∑ φ : PrimChar H, ∑ ψ : PrimChar H,
            T0 X N₀ H a φ * starRingEnd ℂ (T0 X N₀ H a ψ) *
              ((wWeight X n : ℂ) * evalChar φ n * starRingEnd ℂ (evalChar ψ n)) := by
        refine Finset.sum_congr rfl (fun n _ => ?_)
        rw [Finset.mul_sum, Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl (fun φ _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun ψ _ => ?_)
        rw [map_mul]
        ring
      change (∑ n ∈ activeSet N₀ H, (wWeight X n : ℂ) * (∑ φ, T0 X N₀ H a φ * evalChar φ n) *
        starRingEnd ℂ (∑ ψ, T0 X N₀ H a ψ * evalChar ψ n)) = Tsum
      rw [hl, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun φ _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun ψ _ => ?_)
      rw [← Finset.mul_sum]
      rfl
    exact hsum_re
  have hTnorm : ‖Tsum‖ ≤ 2 * W0 X N₀ H * ∑ φ : PrimChar H, ‖T0 X N₀ H a φ‖ ^ 2 := by
    have hdecomp :
        Tsum =
          (∑ φ : PrimChar H, (‖T0 X N₀ H a φ‖ ^ 2 : ℂ) * (W0 X N₀ H : ℂ)) +
          ∑ φ : PrimChar H, ∑ ψ ∈ Finset.univ.erase φ,
            T0 X N₀ H a φ * star (T0 X N₀ H a ψ) * G0 X N₀ H φ ψ := by
      dsimp [Tsum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun φ _ => ?_)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ φ)]
      congr 1
      have hmc : T0 X N₀ H a φ * starRingEnd ℂ (T0 X N₀ H a φ) = ((‖T0 X N₀ H a φ‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [G0_diag hEven φ, hmc]
      push_cast; rfl
    have h1 :
        ‖∑ φ : PrimChar H, (‖T0 X N₀ H a φ‖ ^ 2 : ℂ) * (W0 X N₀ H : ℂ)‖ ≤
          W0 X N₀ H * ∑ φ : PrimChar H, ‖T0 X N₀ H a φ‖ ^ 2 := by
      have heq :
          (∑ φ : PrimChar H, (‖T0 X N₀ H a φ‖ ^ 2 : ℂ) * (W0 X N₀ H : ℂ)) =
            ((W0 X N₀ H * ∑ φ : PrimChar H, ‖T0 X N₀ H a φ‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
        exact mul_nonneg hW0.le (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))]
    have h2 :
        ‖∑ φ : PrimChar H, ∑ ψ ∈ Finset.univ.erase φ,
            T0 X N₀ H a φ * star (T0 X N₀ H a ψ) * G0 X N₀ H φ ψ‖ ≤
          W0 X N₀ H * ∑ φ : PrimChar H, ‖T0 X N₀ H a φ‖ ^ 2 := by
      by_cases hM : 2 ≤ Fintype.card (PrimChar H)
      · obtain ⟨φ₀, ψ₀, hne₀⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card (PrimChar H))
        have hδ0 : 0 ≤ δ₀ := (norm_nonneg _).trans (hOff φ₀ ψ₀ hne₀)
        calc
          ‖∑ φ : PrimChar H, ∑ ψ ∈ Finset.univ.erase φ,
              T0 X N₀ H a φ * star (T0 X N₀ H a ψ) * G0 X N₀ H φ ψ‖
            ≤ ∑ φ : PrimChar H, ∑ ψ ∈ Finset.univ.erase φ,
                ‖T0 X N₀ H a φ * star (T0 X N₀ H a ψ) * G0 X N₀ H φ ψ‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum (fun φ _ => norm_sum_le _ _))
          _ ≤ ∑ φ : PrimChar H, ∑ ψ ∈ Finset.univ.erase φ,
                δ₀ * (‖T0 X N₀ H a φ‖ * ‖T0 X N₀ H a ψ‖) := by
              refine Finset.sum_le_sum (fun φ _ => Finset.sum_le_sum (fun ψ hψ => ?_))
              rw [norm_mul, norm_mul, norm_star_complex]
              calc ‖T0 X N₀ H a φ‖ * ‖T0 X N₀ H a ψ‖ * ‖G0 X N₀ H φ ψ‖
                  ≤ ‖T0 X N₀ H a φ‖ * ‖T0 X N₀ H a ψ‖ * δ₀ :=
                    mul_le_mul_of_nonneg_left (hOff φ ψ (Finset.ne_of_mem_erase hψ).symm) (by positivity)
                _ = δ₀ * (‖T0 X N₀ H a φ‖ * ‖T0 X N₀ H a ψ‖) := by ring
          _ ≤ δ₀ * ∑ φ : PrimChar H, ∑ ψ : PrimChar H, ‖T0 X N₀ H a φ‖ * ‖T0 X N₀ H a ψ‖ := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum (fun φ _ => ?_)
              rw [← Finset.mul_sum]
              refine mul_le_mul_of_nonneg_left ?_ hδ0
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset φ Finset.univ)
                (fun ψ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = δ₀ * (∑ φ : PrimChar H, ‖T0 X N₀ H a φ‖) ^ 2 := by
              congr 1; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl (fun _ _ => by rw [Finset.mul_sum])
          _ ≤ δ₀ * ((Fintype.card (PrimChar H) : ℝ) * ∑ φ : PrimChar H, ‖T0 X N₀ H a φ‖ ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ hδ0
              simpa [Finset.card_univ] using sq_sum_le_card_mul_sum_sq
                (s := (Finset.univ : Finset (PrimChar H))) (f := fun φ => ‖T0 X N₀ H a φ‖)
          _ = ((Fintype.card (PrimChar H) : ℝ) * δ₀) * ∑ φ : PrimChar H, ‖T0 X N₀ H a φ‖ ^ 2 := by ring
          _ ≤ W0 X N₀ H * ∑ φ : PrimChar H, ‖T0 X N₀ H a φ‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hDom (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      · have hempty : ∀ φ : PrimChar H, Finset.univ.erase φ = ∅ := by
          intro φ
          rw [← Finset.card_eq_zero, Finset.card_erase_of_mem (Finset.mem_univ φ), Finset.card_univ]
          omega
        simp [hempty]
        exact mul_nonneg hW0.le (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    rw [hdecomp]
    exact (norm_add_le _ _).trans (by linarith)
  have hT0 := sum_T0_sq_le hX hNX hEven h8W hH2 a
  rw [hLHS]
  have hre_le : Tsum.re ≤ 2 * W0 X N₀ H * (5 * (X : ℝ) * Real.log (X : ℝ) * W0 X N₀ H) := by
    calc Tsum.re ≤ ‖Tsum‖ := Complex.re_le_norm Tsum
      _ ≤ 2 * W0 X N₀ H * ∑ φ : PrimChar H, ‖T0 X N₀ H a φ‖ ^ 2 := hTnorm
      _ ≤ 2 * W0 X N₀ H * (5 * (X : ℝ) * Real.log (X : ℝ) * W0 X N₀ H) :=
          mul_le_mul_of_nonneg_left hT0 (by positivity)
  calc (1 / (W0 X N₀ H) ^ 2) * Tsum.re
      ≤ (1 / (W0 X N₀ H) ^ 2) * (2 * W0 X N₀ H * (5 * (X : ℝ) * Real.log (X : ℝ) * W0 X N₀ H)) :=
        mul_le_mul_of_nonneg_left hre_le (by positivity)
    _ = 10 * (X : ℝ) * Real.log (X : ℝ) := by
        field_simp [hW0.ne']
        ring

def qCut (ε : ℝ) : ℝ := ε / 10

def p0 (ε : ℝ) : ℝ := (1 / 2 : ℝ) * (1 - qCut ε) ^ 2

theorem qCut_bounds {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) : 0 ≤ qCut ε ∧ qCut ε ≤ 1 / 10 := by
  unfold qCut; constructor <;> linarith

theorem p0_bounds {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) : (2 / 5 : ℝ) ≤ p0 ε ∧ p0 ε ≤ 1 / 2 := by
  unfold p0 qCut
  constructor <;> nlinarith

theorem inv_p0_bounds {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    2 ≤ 1 / p0 ε ∧ 1 / p0 ε ≤ 2 + ε / 2 := by
  unfold p0 qCut
  have hp : 0 < (1 / 2 : ℝ) * (1 - ε / 10) ^ 2 := by nlinarith
  have hle1 : (1 - ε / 10) ^ 2 ≤ 1 := by nlinarith
  constructor
  · rw [le_div_iff₀ hp]; nlinarith
  · rw [div_le_iff₀ hp]
    nlinarith [sq_nonneg ε, pow_nonneg h0.le 3, mul_nonneg h0.le (sub_nonneg.mpr h1)]

def Z0 (X N₀ H : ℕ) (ε : ℝ) (η : Fin (cellR N₀ H + 1) → Bool)
    (τ : Fin (cellR N₀ H + 2) → Bool) (n : ℕ) : ℝ :=
  if n ≤ H then wWeight X n
  else if n ∈ activeSet N₀ H then
    if n ∈ selectedSet η τ then (1 / p0 ε) * wWeight X n else 0
  else if N₀ + H < n then wWeight X n
  else 0

theorem Z0_nonneg {X N₀ H : ℕ} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    (η : Fin (cellR N₀ H + 1) → Bool) (τ : Fin (cellR N₀ H + 2) → Bool) (n : ℕ) :
    0 ≤ Z0 X N₀ H ε η τ n := by
  have hp := (inv_p0_bounds h0 h1).1
  unfold Z0
  split_ifs
  · exact wWeight_nonneg X n
  · exact mul_nonneg (by linarith) (wWeight_nonneg X n)
  · exact le_rfl
  · exact wWeight_nonneg X n
  · exact le_rfl

theorem Z0_le {X N₀ H : ℕ} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    (η : Fin (cellR N₀ H + 1) → Bool) (τ : Fin (cellR N₀ H + 2) → Bool) (n : ℕ) :
    Z0 X N₀ H ε η τ n ≤ (2 + ε / 2) * wWeight X n := by
  have hhi := (inv_p0_bounds h0 h1).2
  have hw := wWeight_nonneg X n
  unfold Z0
  split_ifs
  · nlinarith
  · exact mul_le_mul_of_nonneg_right hhi hw
  · positivity
  · nlinarith
  · positivity

theorem Z0_eq_zero_of_gt {X N₀ H : ℕ} (ε : ℝ) (η : Fin (cellR N₀ H + 1) → Bool)
    (τ : Fin (cellR N₀ H + 2) → Bool) {n : ℕ} (hn : X < n) :
    Z0 X N₀ H ε η τ n = 0 := by
  unfold Z0
  rw [wWeight_eq_zero_of_gt hn]
  simp

theorem Z0_eq_zero_of_not_prime {X N₀ H : ℕ} (ε : ℝ) (η : Fin (cellR N₀ H + 1) → Bool)
    (τ : Fin (cellR N₀ H + 2) → Bool) {n : ℕ} (hn : ¬ n.Prime) :
    Z0 X N₀ H ε η τ n = 0 := by
  unfold Z0
  rw [wWeight_eq_zero_of_not_prime hn]
  simp

theorem Z0_zero_outside {X N₀ H : ℕ} (ε : ℝ)
    (η : Fin (cellR N₀ H + 1) → Bool) (τ : Fin (cellR N₀ H + 2) → Bool) {n : ℕ}
    (hn : Z0 X N₀ H ε η τ n ≠ 0) :
    n ≤ H ∨ n ∈ selectedSet η τ ∨ N₀ + H < n := by
  unfold Z0 at hn
  split_ifs at hn with h1 h2 h3 h4
  · left; exact h1
  · right; left; exact h3
  · exact False.elim (hn rfl)
  · right; right; exact h4
  · exact False.elim (hn rfl)

def cellSumA (X N₀ H : ℕ) (h : ℕ → ℂ) (r : Fin (cellR N₀ H)) : ℂ :=
  ∑ n ∈ cellA N₀ H r, (wWeight X n : ℂ) * h n

def cellSumB (X N₀ H : ℕ) (h : ℕ → ℂ) (r : Fin (cellR N₀ H)) : ℂ :=
  ∑ n ∈ cellB N₀ H r, (wWeight X n : ℂ) * h n

theorem cell_cauchy_schwarz {X N₀ H : ℕ} (h : ℕ → ℂ) :
    ∑ r : Fin (cellR N₀ H), (‖cellSumA X N₀ H h r‖ ^ 2 + ‖cellSumB X N₀ H h r‖ ^ 2) ≤
      (cellW H : ℝ) * Real.log (X : ℝ) * ∑ n ∈ activeSet N₀ H, wWeight X n * ‖h n‖ ^ 2 := by
  have hcell : ∀ (s : Finset ℕ) (hs : s.card ≤ cellW H),
      ‖∑ n ∈ s, (wWeight X n : ℂ) * h n‖ ^ 2 ≤
        (cellW H : ℝ) * Real.log (X : ℝ) * ∑ n ∈ s, wWeight X n * ‖h n‖ ^ 2 := by
    intro s hs
    have hnorm : ‖∑ n ∈ s, (wWeight X n : ℂ) * h n‖ ≤ ∑ n ∈ s, wWeight X n * ‖h n‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wWeight_nonneg X n)]
    have hsq1 : ‖∑ n ∈ s, (wWeight X n : ℂ) * h n‖ ^ 2 ≤ (∑ n ∈ s, wWeight X n * ‖h n‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hcs := sq_sum_le_card_mul_sum_sq (s := s) (f := fun n => wWeight X n * ‖h n‖)
    have hcard : (s.card : ℝ) ≤ (cellW H : ℝ) := by exact_mod_cast hs
    have hsum_sq : ∑ n ∈ s, (wWeight X n * ‖h n‖) ^ 2 ≤
        Real.log (X : ℝ) * ∑ n ∈ s, wWeight X n * ‖h n‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun n _ => ?_)
      rw [mul_pow]
      have h1 : (wWeight X n) ^ 2 ≤ Real.log (X : ℝ) * wWeight X n := by
        rw [sq]; exact mul_le_mul_of_nonneg_right (wWeight_le_log X n) (wWeight_nonneg X n)
      calc (wWeight X n) ^ 2 * ‖h n‖ ^ 2
          ≤ (Real.log (X : ℝ) * wWeight X n) * ‖h n‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = Real.log (X : ℝ) * (wWeight X n * ‖h n‖ ^ 2) := by ring
    calc ‖∑ n ∈ s, (wWeight X n : ℂ) * h n‖ ^ 2
        ≤ (s.card : ℝ) * ∑ n ∈ s, (wWeight X n * ‖h n‖) ^ 2 := hsq1.trans hcs
      _ ≤ (cellW H : ℝ) * ∑ n ∈ s, (wWeight X n * ‖h n‖) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      _ ≤ (cellW H : ℝ) * (Real.log (X : ℝ) * ∑ n ∈ s, wWeight X n * ‖h n‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg _)
      _ = (cellW H : ℝ) * Real.log (X : ℝ) * ∑ n ∈ s, wWeight X n * ‖h n‖ ^ 2 := by ring
  have hAcard : ∀ r : Fin (cellR N₀ H), (cellA N₀ H r).card ≤ cellW H := by
    intro r
    have hmul : (r.val + 1) * cellW H + cellW H = (r.val + 2) * cellW H := by ring
    unfold cellA; rw [Nat.card_Ico]; omega
  have hBcard : ∀ r : Fin (cellR N₀ H), (cellB N₀ H r).card ≤ cellW H := by
    intro r
    have hmul : (r.val + 1) * cellW H + cellW H = (r.val + 2) * cellW H := by ring
    unfold cellB; rw [Nat.card_Ico]; omega
  have hsumA := Finset.sum_le_sum (fun r (_ : r ∈ Finset.univ) => hcell (cellA N₀ H r) (hAcard r))
  have hsumB := Finset.sum_le_sum (fun r (_ : r ∈ Finset.univ) => hcell (cellB N₀ H r) (hBcard r))
  have hpartA : (∑ r : Fin (cellR N₀ H), ∑ n ∈ cellA N₀ H r, wWeight X n * ‖h n‖ ^ 2) =
      ∑ n ∈ Finset.univ.biUnion (cellA N₀ H), wWeight X n * ‖h n‖ ^ 2 := by
    symm
    exact Finset.sum_biUnion (fun r _ s _ hrs => cellA_disjoint hrs)
  have hpartB : (∑ r : Fin (cellR N₀ H), ∑ n ∈ cellB N₀ H r, wWeight X n * ‖h n‖ ^ 2) =
      ∑ n ∈ Finset.univ.biUnion (cellB N₀ H), wWeight X n * ‖h n‖ ^ 2 := by
    symm
    exact Finset.sum_biUnion (fun r _ s _ hrs => cellB_disjoint hrs)
  have hdisjAB : Disjoint (Finset.univ.biUnion (cellA N₀ H)) (Finset.univ.biUnion (cellB N₀ H)) := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hxA hxB
    obtain ⟨r, hr⟩ := hxA
    obtain ⟨s, hs⟩ := hxB
    exact Finset.disjoint_left.mp (cellA_cellB_disjoint r s) hr hs
  calc ∑ r : Fin (cellR N₀ H), (‖cellSumA X N₀ H h r‖ ^ 2 + ‖cellSumB X N₀ H h r‖ ^ 2)
      = (∑ r : Fin (cellR N₀ H), ‖cellSumA X N₀ H h r‖ ^ 2) +
          (∑ r : Fin (cellR N₀ H), ‖cellSumB X N₀ H h r‖ ^ 2) := Finset.sum_add_distrib
    _ ≤ (cellW H : ℝ) * Real.log (X : ℝ) *
          ((∑ n ∈ Finset.univ.biUnion (cellA N₀ H), wWeight X n * ‖h n‖ ^ 2) +
           (∑ n ∈ Finset.univ.biUnion (cellB N₀ H), wWeight X n * ‖h n‖ ^ 2)) := by
        rw [← hpartA, ← hpartB, mul_add, Finset.mul_sum, Finset.mul_sum]
        exact add_le_add hsumA hsumB
    _ = (cellW H : ℝ) * Real.log (X : ℝ) * ∑ n ∈ activeSet N₀ H, wWeight X n * ‖h n‖ ^ 2 := by
        unfold activeSet; rw [Finset.sum_union hdisjAB]

theorem activeSet_decomp {X N₀ H : ℕ} (hEven : Even N₀) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    (η : Fin (cellR N₀ H + 1) → Bool) (τ : Fin (cellR N₀ H + 2) → Bool) (h : ℕ → ℂ) :
    ∑ n ∈ activeSet N₀ H, ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * h n =
      (∑ r : Fin (cellR N₀ H), (cutV (qCut ε) η r : ℂ) * (cellSumA X N₀ H h r + cellSumB X N₀ H h r)) +
      (∑ r : Fin (cellR N₀ H),
        ((((if cutOpen η r then (1 : ℝ) else 0) / (1 - qCut ε) ^ 2) *
          (if τ (runId η r) then (1 : ℝ) else -1)) : ℂ) *
        (cellSumA X N₀ H h r - cellSumB X N₀ H h r)) := by
  have hq0 := (qCut_bounds h0 h1).1
  have hq1 := (qCut_bounds h0 h1).2
  have h1q_ne : (1 - qCut ε) ^ 2 ≠ 0 := by nlinarith
  have hp0_eq : 1 / p0 ε = 2 / (1 - qCut ε) ^ 2 := by unfold p0; field_simp [h1q_ne]
  have hdisjAB : Disjoint (Finset.univ.biUnion (cellA N₀ H)) (Finset.univ.biUnion (cellB N₀ H)) := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hxA hxB
    obtain ⟨r, hr⟩ := hxA
    obtain ⟨s, hs⟩ := hxB
    exact Finset.disjoint_left.mp (cellA_cellB_disjoint r s) hr hs
  have hsplit_act :
      ∑ n ∈ activeSet N₀ H, ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * h n =
        (∑ r : Fin (cellR N₀ H), ∑ n ∈ cellA N₀ H r, ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * h n) +
        (∑ r : Fin (cellR N₀ H), ∑ n ∈ cellB N₀ H r, ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * h n) := by
    unfold activeSet
    rw [Finset.sum_union hdisjAB,
      Finset.sum_biUnion (fun r _ s _ hrs => cellA_disjoint hrs),
      Finset.sum_biUnion (fun r _ s _ hrs => cellB_disjoint hrs)]
  have hmemA_sel : ∀ (r : Fin (cellR N₀ H)) {n : ℕ}, n ∈ cellA N₀ H r →
      (n ∈ selectedSet η τ ↔ cutOpen η r = true ∧ τ (runId η r) = true) := by
    intro r n hn
    unfold selectedSet
    rw [Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion]
    constructor
    · rintro (⟨s, hs, hns⟩ | ⟨s, _, hns⟩)
      · have hrs : r = s := by
          by_contra hne
          exact Finset.disjoint_left.mp (cellA_disjoint hne) hn hns
        subst hrs
        exact (Finset.mem_filter.mp hs).2
      · exact False.elim (Finset.disjoint_left.mp (cellA_cellB_disjoint r s) hn hns)
    · intro hr
      left
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, hn⟩
  have hmemB_sel : ∀ (r : Fin (cellR N₀ H)) {n : ℕ}, n ∈ cellB N₀ H r →
      (n ∈ selectedSet η τ ↔ cutOpen η r = true ∧ τ (runId η r) = false) := by
    intro r n hn
    unfold selectedSet
    rw [Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion]
    constructor
    · rintro (⟨s, _, hns⟩ | ⟨s, hs, hns⟩)
      · exact False.elim (Finset.disjoint_left.mp (cellA_cellB_disjoint s r) hns hn)
      · have hrs : r = s := by
          by_contra hne
          exact Finset.disjoint_left.mp (cellB_disjoint hne) hn hns
        subst hrs
        exact (Finset.mem_filter.mp hs).2
    · intro hr
      right
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, hn⟩
  have hnotH : ∀ {n : ℕ}, n ∈ activeSet N₀ H → ¬ (n ≤ H) := by
    intro n hn
    have h1 := (Finset.mem_Icc.mp (activeSet_subset hEven hn)).1
    omega
  have hcellA_eq : ∀ r : Fin (cellR N₀ H),
      (∑ n ∈ cellA N₀ H r, ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * h n) =
        ((cutV (qCut ε) η r +
          ((if cutOpen η r then (1 : ℝ) else 0) / (1 - qCut ε) ^ 2) *
            (if τ (runId η r) then (1 : ℝ) else -1) : ℝ) : ℂ) * cellSumA X N₀ H h r := by
    intro r
    unfold cellSumA
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn_act : n ∈ activeSet N₀ H :=
      Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hn⟩)
    have hn_le := hnotH hn_act
    have hcoeff : Z0 X N₀ H ε η τ n - wWeight X n =
        (cutV (qCut ε) η r + ((if cutOpen η r then (1 : ℝ) else 0) / (1 - qCut ε) ^ 2) *
          (if τ (runId η r) then (1 : ℝ) else -1)) * wWeight X n := by
      simp only [Z0, cutV, hn_le, ↓reduceIte, hn_act, hmemA_sel r hn]
      by_cases hc : cutOpen η r = true <;> by_cases ht : τ (runId η r) = true
      · simp [hc, ht, hp0_eq]; ring
      · simp [hc, ht]; ring
      · simp [hc, ht]
      · simp [hc, ht]
    rw [hcoeff, Complex.ofReal_mul, mul_assoc]
  have hcellB_eq : ∀ r : Fin (cellR N₀ H),
      (∑ n ∈ cellB N₀ H r, ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * h n) =
        ((cutV (qCut ε) η r -
          ((if cutOpen η r then (1 : ℝ) else 0) / (1 - qCut ε) ^ 2) *
            (if τ (runId η r) then (1 : ℝ) else -1) : ℝ) : ℂ) * cellSumB X N₀ H h r := by
    intro r
    unfold cellSumB
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn_act : n ∈ activeSet N₀ H :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hn⟩)
    have hn_le := hnotH hn_act
    have hcoeff : Z0 X N₀ H ε η τ n - wWeight X n =
        (cutV (qCut ε) η r - ((if cutOpen η r then (1 : ℝ) else 0) / (1 - qCut ε) ^ 2) *
          (if τ (runId η r) then (1 : ℝ) else -1)) * wWeight X n := by
      simp only [Z0, cutV, hn_le, ↓reduceIte, hn_act, hmemB_sel r hn]
      by_cases hc : cutOpen η r = true <;> by_cases ht : τ (runId η r) = true
      · simp [hc, ht]
      · simp [hc, ht, hp0_eq]; ring
      · simp [hc, ht]
      · simp [hc, ht]
    rw [hcoeff, Complex.ofReal_mul, mul_assoc]
  rw [hsplit_act]
  simp_rw [hcellA_eq, hcellB_eq]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  push_cast
  ring

abbrev ConcIdx (X H : ℕ) :=
  Fin (X ^ 3) ⊕ Fin (X ^ 3) ⊕ PrimChar H ⊕ (PrimChar H × PrimChar H) ⊕ (PrimChar H × Fin (X ^ 3))

def concFun (X N₀ H : ℕ) : ConcIdx X H → ℕ → ℂ
  | Sum.inl j => fun n => ePhase (((j.val : ℝ) / ((X ^ 3 : ℕ) : ℝ)) * (n : ℝ))
  | Sum.inr (Sum.inl j) => fA X N₀ H ((j.val : ℝ) / ((X ^ 3 : ℕ) : ℝ))
  | Sum.inr (Sum.inr (Sum.inl φ)) => evalChar φ
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) => fun n => evalChar p.1 n * star (evalChar p.2 n)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr p))) =>
      fun n => star (evalChar p.1 n) * ePhase (((p.2.val : ℝ) / ((X ^ 3 : ℕ) : ℝ)) * (n : ℝ))

theorem card_concIdx_le {X H : ℕ} (hX : 1 ≤ X) (hH2 : H ^ 2 ≤ X) :
    Fintype.card (ConcIdx X H) ≤ 5 * X ^ 5 := by
  have hP := card_primChar_le H
  have h1 : Fintype.card (PrimChar H) ≤ X := hP.trans hH2
  have h2 : Fintype.card (PrimChar H) * Fintype.card (PrimChar H) ≤ X * X := Nat.mul_le_mul h1 h1
  have h4 : Fintype.card (PrimChar H) * X ^ 3 ≤ X * X ^ 3 := Nat.mul_le_mul_right _ h1
  have h3 : X ^ 3 + X ^ 3 + X + X * X + X * X ^ 3 ≤ 5 * X ^ 5 := by
    have hX1 : 1 ≤ X := hX
    have hx3 : X ^ 3 ≤ X ^ 5 := Nat.pow_le_pow_right hX1 (by norm_num)
    have hx1 : X ≤ X ^ 5 := by simpa using Nat.pow_le_pow_right hX1 (by norm_num : 1 ≤ 5)
    have hx2 : X * X ≤ X ^ 5 := by
      have : X * X = X ^ 2 := (sq X).symm
      rw [this]; exact Nat.pow_le_pow_right hX1 (by norm_num)
    have hx4 : X * X ^ 3 ≤ X ^ 5 := by
      have : X * X ^ 3 = X ^ 4 := by ring
      rw [this]; exact Nat.pow_le_pow_right hX1 (by norm_num)
    linarith
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  linarith only [h1, h2, h3, h4]

theorem concFun_energy_le {X N₀ H : ℕ} (hX : 100 ≤ X) (hNX : N₀ ≤ X) (hEven : Even N₀)
    (h8W : 8 * cellW H ≤ N₀) (hH2 : H ^ 2 ≤ X / 2)
    (hW0 : 0 < W0 X N₀ H) (δ₀ : ℝ)
    (hOff : ∀ φ ψ : PrimChar H, φ ≠ ψ → ‖G0 X N₀ H φ ψ‖ ≤ δ₀)
    (hDom : (Fintype.card (PrimChar H) : ℝ) * δ₀ ≤ W0 X N₀ H)
    (idx : ConcIdx X H) :
    ∑ n ∈ activeSet N₀ H, wWeight X n * ‖concFun X N₀ H idx n‖ ^ 2 ≤
      10 * (X : ℝ) * Real.log (X : ℝ) := by
  have hlog1 : 1 ≤ Real.log (X : ℝ) := by
    have h2 : Real.exp 1 ≤ 4 := by
      have := Real.exp_one_lt_d9; linarith
    have : (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    rw [this]
    exact Real.log_le_log (Real.exp_pos 1) (h2.trans (by exact_mod_cast (by omega : 4 ≤ X)))
  have huniv_bd : ∀ h : ℕ → ℂ, (∀ n, ‖h n‖ ≤ 1) →
      ∑ n ∈ activeSet N₀ H, wWeight X n * ‖h n‖ ^ 2 ≤ 10 * (X : ℝ) * Real.log (X : ℝ) := by
    intro h hh
    calc ∑ n ∈ activeSet N₀ H, wWeight X n * ‖h n‖ ^ 2
        ≤ ∑ n ∈ activeSet N₀ H, wWeight X n * 1 := by
          refine Finset.sum_le_sum (fun n _ => mul_le_mul_of_nonneg_left ?_ (wWeight_nonneg X n))
          nlinarith [norm_nonneg (h n), hh n]
      _ = W0 X N₀ H := by simp [W0]
      _ ≤ 2 * (X : ℝ) := W0_le_two_mul hEven hNX h8W
      _ ≤ 10 * (X : ℝ) * Real.log (X : ℝ) := by nlinarith [show (0 : ℝ) ≤ (X : ℝ) from Nat.cast_nonneg X]
  rcases idx with j | j | φ | ⟨φ, ψ⟩ | ⟨φ, j⟩
  · exact huniv_bd _ (fun n => by simp [concFun, norm_ePhase])
  · exact sum_wWeight_fA_sq_le hX hNX hEven h8W hH2 hW0 δ₀ hOff hDom _
  · exact huniv_bd _ (fun n => norm_evalChar_le_one φ n)
  · refine huniv_bd _ (fun n => ?_)
    dsimp [concFun]
    rw [norm_mul, Complex.norm_conj]
    calc ‖evalChar φ n‖ * ‖evalChar ψ n‖
        ≤ 1 * 1 := mul_le_mul (norm_evalChar_le_one φ n) (norm_evalChar_le_one ψ n)
            (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  · refine huniv_bd _ (fun n => ?_)
    dsimp [concFun]
    rw [norm_mul, Complex.norm_conj, norm_ePhase, mul_one]
    exact norm_evalChar_le_one φ n

def runBound (X : ℕ) (ε : ℝ) : ℕ :=
  ⌈(8 * Real.log (X : ℝ)) / (ε / 10)⌉₊ + 1

theorem no_long_run_window_prob_le {R B X : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 10)
    (hX : 100 ≤ X) (hlogB : 8 * Real.log (X : ℝ) ≤ q * (B : ℝ))
    (j₀ : ℕ) (hj₀ : j₀ + B ≤ R + 1) :
    ∑ η ∈ (Finset.univ : Finset (Fin (R + 1) → Bool)).filter
        (fun η => ¬ ∃ i : Fin B, η ⟨j₀ + i.val, by have hi := i.isLt; omega⟩ = true),
        prodWeight q η ≤ ((X : ℝ) ^ 8)⁻¹ := by
  classical
  let S : Finset (Fin (R + 1)) :=
    Finset.univ.filter (fun j : Fin (R + 1) => j₀ ≤ j.val ∧ j.val < j₀ + B)
  have hScard : S.card = B := by
    let f : Fin B → Fin (R + 1) := fun i => ⟨j₀ + i.val, by have hi := i.isLt; omega⟩
    have hf : ∀ i ∈ (Finset.univ : Finset (Fin B)), f i ∈ S := by
      intro i _
      have hi := i.isLt
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [f]; omega, by dsimp [f]; omega⟩
    have hinj : Set.InjOn f (Finset.univ : Finset (Fin B)) := by
      intro i _ j _ heq
      exact Fin.ext (by have := congrArg Fin.val heq; dsimp [f] at this; omega)
    have hsurj : ∀ j ∈ S, ∃ i ∈ (Finset.univ : Finset (Fin B)), f i = j := by
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      refine ⟨⟨j.val - j₀, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [f]; omega)⟩
    have hbi := Finset.card_bij (fun i _ => f i) hf (fun a ha b hb => hinj ha hb)
      (fun j hj => let ⟨i, hi, hij⟩ := hsurj j hj; ⟨i, hi, hij⟩)
    simpa [Fintype.card_fin] using hbi.symm
  have hsub :
      (Finset.univ : Finset (Fin (R + 1) → Bool)).filter
        (fun η => ¬ ∃ i : Fin B, η ⟨j₀ + i.val, by have hi := i.isLt; omega⟩ = true) ⊆
      (Finset.univ : Finset (Fin (R + 1) → Bool)).filter (fun η => ∀ j ∈ S, η j = false) := by
    intro η hη
    rw [Finset.mem_filter] at hη ⊢
    refine ⟨Finset.mem_univ _, fun j hj => ?_⟩
    have hj' := (Finset.mem_filter.mp hj).2
    let i : Fin B := ⟨j.val - j₀, by omega⟩
    have hj_eq : j = ⟨j₀ + i.val, by have hi := i.isLt; omega⟩ :=
      Fin.ext (by change j.val = j₀ + (j.val - j₀); omega)
    by_contra htrue
    have hbt : η j = true := Bool.eq_true_of_not_eq_false htrue
    apply hη.2
    exact ⟨i, by rw [← hj_eq]; exact hbt⟩
  have hprob :
      ∑ η ∈ (Finset.univ : Finset (Fin (R + 1) → Bool)).filter (fun η => ∀ j ∈ S, η j = false),
        prodWeight q η = (1 - q) ^ B := by
    rw [sum_prodWeight_filter_forall_false, hScard]
  have hexp : (1 - q) ^ B ≤ ((X : ℝ) ^ 8)⁻¹ := by
    have h1q : 0 ≤ 1 - q := by linarith
    have h1q_exp : 1 - q ≤ Real.exp (-q) := by
      linarith [Real.add_one_le_exp (-q)]
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    calc (1 - q) ^ B
        ≤ (Real.exp (-q)) ^ B := pow_le_pow_left₀ h1q h1q_exp B
      _ = Real.exp ((B : ℝ) * (-q)) := (Real.exp_nat_mul (-q) B).symm
      _ ≤ Real.exp (-(8 * Real.log (X : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.log ((X : ℝ) ^ 8)))⁻¹ := by
          rw [Real.exp_neg, Real.log_pow, Nat.cast_ofNat]
      _ = ((X : ℝ) ^ 8)⁻¹ := by
          rw [Real.exp_log (pow_pos hXpos 8)]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun η _ _ =>
    prodWeight_nonneg hq0 (by linarith) η)).trans (hprob.le.trans hexp)

def concEtaCoeff (X N₀ H : ℕ) (idx : ConcIdx X H) (b : Bool) (r : Fin (cellR N₀ H)) : ℝ :=
  let z := cellSumA X N₀ H (concFun X N₀ H idx) r + cellSumB X N₀ H (concFun X N₀ H idx) r
  if b then z.im else z.re

def concTauCoeff (X N₀ H : ℕ) (q : ℝ) (η : Fin (cellR N₀ H + 1) → Bool)
    (idx : ConcIdx X H) (b : Bool) (r : Fin (cellR N₀ H)) : ℝ :=
  let u : ℝ := (if cutOpen η r then (1 : ℝ) else 0) / (1 - q) ^ 2
  let z := u • (cellSumA X N₀ H (concFun X N₀ H idx) r - cellSumB X N₀ H (concFun X N₀ H idx) r)
  if b then z.im else z.re

theorem concEtaCoeff_sq_le {X N₀ H : ℕ} (hX : 100 ≤ X) (hNX : N₀ ≤ X) (hEven : Even N₀)
    (h8W : 8 * cellW H ≤ N₀) (hH2 : H ^ 2 ≤ X / 2)
    (hW0 : 0 < W0 X N₀ H) (δ₀ : ℝ)
    (hOff : ∀ φ ψ : PrimChar H, φ ≠ ψ → ‖G0 X N₀ H φ ψ‖ ≤ δ₀)
    (hDom : (Fintype.card (PrimChar H) : ℝ) * δ₀ ≤ W0 X N₀ H)
    (idx : ConcIdx X H) (b : Bool) :
    ∑ r : Fin (cellR N₀ H), (concEtaCoeff X N₀ H idx b r) ^ 2 ≤
      20 * (X : ℝ) * (cellW H : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  have hcs := cell_cauchy_schwarz (X := X) (N₀ := N₀) (H := H) (concFun X N₀ H idx)
  have hen := concFun_energy_le hX hNX hEven h8W hH2 hW0 δ₀ hOff hDom idx
  have hV_bd :
      (cellW H : ℝ) * Real.log (X : ℝ) *
        ∑ n ∈ activeSet N₀ H, wWeight X n * ‖concFun X N₀ H idx n‖ ^ 2 ≤
      10 * (X : ℝ) * (cellW H : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hen (by positivity : 0 ≤ (cellW H : ℝ) * Real.log (X : ℝ))
    linarith only [this]
  have hle_sum : ∑ r : Fin (cellR N₀ H), (concEtaCoeff X N₀ H idx b r) ^ 2 ≤
      2 * ∑ r : Fin (cellR N₀ H), (‖cellSumA X N₀ H (concFun X N₀ H idx) r‖ ^ 2 +
        ‖cellSumB X N₀ H (concFun X N₀ H idx) r‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun r _ => ?_)
    let aC := cellSumA X N₀ H (concFun X N₀ H idx) r
    let bC := cellSumB X N₀ H (concFun X N₀ H idx) r
    have hreim : (concEtaCoeff X N₀ H idx b r) ^ 2 ≤ ‖aC + bC‖ ^ 2 := by
      dsimp [concEtaCoeff]
      split_ifs
      · calc (aC + bC).im ^ 2 ≤ |(aC + bC).im| ^ 2 := by rw [sq_abs]
          _ ≤ ‖aC + bC‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
      · calc (aC + bC).re ^ 2 ≤ |(aC + bC).re| ^ 2 := by rw [sq_abs]
          _ ≤ ‖aC + bC‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    have hpar : ‖aC + bC‖ ^ 2 ≤ 2 * (‖aC‖ ^ 2 + ‖bC‖ ^ 2) := by
      have htri : ‖aC + bC‖ ≤ ‖aC‖ + ‖bC‖ := norm_add_le _ _
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith only [hsq, sq_nonneg (‖aC‖ - ‖bC‖)]
    exact hreim.trans hpar
  have hcomb := hcs.trans hV_bd
  linarith only [hle_sum, hcomb]

theorem concTauCoeff_sq_le {X N₀ H : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 10)
    (hX : 100 ≤ X) (hNX : N₀ ≤ X) (hEven : Even N₀)
    (h8W : 8 * cellW H ≤ N₀) (hH2 : H ^ 2 ≤ X / 2)
    (hW0 : 0 < W0 X N₀ H) (δ₀ : ℝ)
    (hOff : ∀ φ ψ : PrimChar H, φ ≠ ψ → ‖G0 X N₀ H φ ψ‖ ≤ δ₀)
    (hDom : (Fintype.card (PrimChar H) : ℝ) * δ₀ ≤ W0 X N₀ H)
    (η : Fin (cellR N₀ H + 1) → Bool) (idx : ConcIdx X H) (b : Bool) :
    ∑ r : Fin (cellR N₀ H), (concTauCoeff X N₀ H q η idx b r) ^ 2 ≤
      80 * (X : ℝ) * (cellW H : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  have hcs := cell_cauchy_schwarz (X := X) (N₀ := N₀) (H := H) (concFun X N₀ H idx)
  have hen := concFun_energy_le hX hNX hEven h8W hH2 hW0 δ₀ hOff hDom idx
  have hV_bd :
      (cellW H : ℝ) * Real.log (X : ℝ) *
        ∑ n ∈ activeSet N₀ H, wWeight X n * ‖concFun X N₀ H idx n‖ ^ 2 ≤
      10 * (X : ℝ) * (cellW H : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hen (by positivity : 0 ≤ (cellW H : ℝ) * Real.log (X : ℝ))
    linarith only [this]
  have hu_bd : ∀ r : Fin (cellR N₀ H),
      ((if cutOpen η r then (1 : ℝ) else 0) / (1 - q) ^ 2) ^ 2 ≤ 4 := by
    intro r
    have hu0 : 0 ≤ (if cutOpen η r then (1 : ℝ) else 0) / (1 - q) ^ 2 := by positivity
    have hu2 : (if cutOpen η r then (1 : ℝ) else 0) / (1 - q) ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (by nlinarith only [hq0, hq1])]
      split_ifs <;> nlinarith only [hq0, hq1]
    nlinarith only [hu0, hu2]
  have hle_sum : ∑ r : Fin (cellR N₀ H), (concTauCoeff X N₀ H q η idx b r) ^ 2 ≤
      8 * ∑ r : Fin (cellR N₀ H), (‖cellSumA X N₀ H (concFun X N₀ H idx) r‖ ^ 2 +
        ‖cellSumB X N₀ H (concFun X N₀ H idx) r‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun r _ => ?_)
    let u : ℝ := (if cutOpen η r then (1 : ℝ) else 0) / (1 - q) ^ 2
    let dC := cellSumA X N₀ H (concFun X N₀ H idx) r - cellSumB X N₀ H (concFun X N₀ H idx) r
    have hreim : (concTauCoeff X N₀ H q η idx b r) ^ 2 ≤ u ^ 2 * ‖dC‖ ^ 2 := by
      dsimp [concTauCoeff]
      change (if b = true then ((u : ℂ) * dC).im else ((u : ℂ) * dC).re) ^ 2 ≤ u ^ 2 * ‖dC‖ ^ 2
      have hre_u : ((u : ℂ) * dC).re = u * dC.re := by simp
      have him_u : ((u : ℂ) * dC).im = u * dC.im := by simp
      split_ifs
      · rw [him_u, mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
      · rw [hre_u, mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    have hpar : ‖dC‖ ^ 2 ≤ 2 * (‖cellSumA X N₀ H (concFun X N₀ H idx) r‖ ^ 2 +
        ‖cellSumB X N₀ H (concFun X N₀ H idx) r‖ ^ 2) := by
      have htri : ‖dC‖ ≤ ‖cellSumA X N₀ H (concFun X N₀ H idx) r‖ +
          ‖cellSumB X N₀ H (concFun X N₀ H idx) r‖ := norm_sub_le _ _
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith only [hsq, sq_nonneg (‖cellSumA X N₀ H (concFun X N₀ H idx) r‖ -
        ‖cellSumB X N₀ H (concFun X N₀ H idx) r‖)]
    calc (concTauCoeff X N₀ H q η idx b r) ^ 2
        ≤ u ^ 2 * ‖dC‖ ^ 2 := hreim
      _ ≤ 4 * (2 * (‖cellSumA X N₀ H (concFun X N₀ H idx) r‖ ^ 2 +
          ‖cellSumB X N₀ H (concFun X N₀ H idx) r‖ ^ 2)) :=
          mul_le_mul (hu_bd r) hpar (sq_nonneg _) (by norm_num)
      _ = 8 * (‖cellSumA X N₀ H (concFun X N₀ H idx) r‖ ^ 2 +
          ‖cellSumB X N₀ H (concFun X N₀ H idx) r‖ ^ 2) := by ring
  have hcomb := hcs.trans hV_bd
  linarith only [hle_sum, hcomb]

theorem exists_good_eta {X N₀ H : ℕ} {ε : ℝ}
    (hX : 100 ≤ X) (hH2 : H ^ 2 ≤ X / 2)
    (hNX : N₀ ≤ X) (hEven : Even N₀) (h8W : 8 * cellW H ≤ N₀)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hW0 : 0 < W0 X N₀ H) (δ₀ : ℝ)
    (hOff : ∀ φ ψ : PrimChar H, φ ≠ ψ → ‖G0 X N₀ H φ ψ‖ ≤ δ₀)
    (hDom : (Fintype.card (PrimChar H) : ℝ) * δ₀ ≤ W0 X N₀ H) :
    let Qη : ℝ := 20 * (X : ℝ) * (cellW H : ℝ) * (Real.log (X : ℝ)) ^ 2 + 1
    let lamη : ℝ := Real.sqrt (32 * Qη * (10 * Real.log (X : ℝ)))
    ∃ η : Fin (cellR N₀ H + 1) → Bool,
      (∀ j₀ : ℕ, (hj₀ : j₀ + runBound X ε ≤ cellR N₀ H + 1) →
        ∃ i : Fin (runBound X ε), η ⟨j₀ + i.val, by have hi := i.isLt; omega⟩ = true) ∧
      (∀ idx : ConcIdx X H, ∀ b : Bool,
        |∑ r : Fin (cellR N₀ H), concEtaCoeff X N₀ H idx b r * cutV (qCut ε) η r| ≤ lamη) := by
  classical
  intro Qη lamη
  let R := cellR N₀ H
  let q := qCut ε
  let B := runBound X ε
  have hq0 := (qCut_bounds hε0 hε1).1
  have hq1 := (qCut_bounds hε0 hε1).2
  have hqpos : 0 < q := by unfold q qCut; linarith only [hε0]
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hXR : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlog1 : 1 ≤ Real.log (X : ℝ) := by
    have h2 : Real.exp 1 ≤ 4 := by have := Real.exp_one_lt_d9; linarith only [this]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (X : ℝ) := Real.log_le_log (Real.exp_pos 1) (h2.trans (by linarith only [hXR]))
  have hQη_pos : 0 < Qη := by positivity
  have hlamη_pos : 0 < lamη := Real.sqrt_pos.2 (by positivity)
  have hlogB : 8 * Real.log (X : ℝ) ≤ q * (B : ℝ) := by
    have hceil : (8 * Real.log (X : ℝ)) / q ≤ (⌈(8 * Real.log (X : ℝ)) / q⌉₊ : ℝ) := Nat.le_ceil _
    have hBge : (8 * Real.log (X : ℝ)) / q ≤ (B : ℝ) :=
      hceil.trans (by exact_mod_cast Nat.le_succ _)
    have h1 := (div_le_iff₀ hqpos).mp hBge
    linarith only [h1]
  let J1 : Finset (Fin (R + 1)) := Finset.univ.filter (fun j₀ : Fin (R + 1) => j₀.val + B ≤ R + 1)
  let J2 : Finset (ConcIdx X H × Bool) := Finset.univ
  let I12 := J1.image Sum.inl ∪ J2.image Sum.inr
  let bad12 : (Fin (R + 1) ⊕ (ConcIdx X H × Bool)) → Finset (Fin (R + 1) → Bool)
    | Sum.inl j₀ =>
        if h : j₀.val + B ≤ R + 1 then
          Finset.univ.filter (fun η => ¬ ∃ i : Fin B, η ⟨j₀.val + i.val, by have hi := i.isLt; omega⟩ = true)
        else ∅
    | Sum.inr p =>
        Finset.univ.filter (fun η => lamη ≤ |∑ r : Fin R, concEtaCoeff X N₀ H p.1 p.2 r * cutV q η r|)
  have hPη_sum : ∑ η : Fin (R + 1) → Bool, prodWeight q η = 1 := sum_prodWeight_eq_one (R + 1) q
  have hPη_nn : ∀ η : Fin (R + 1) → Bool, 0 ≤ prodWeight q η := prodWeight_nonneg hq0 (by linarith only [hq1])
  have hbad1_bd : ∀ j₀ ∈ J1, ∑ η ∈ bad12 (Sum.inl j₀), prodWeight q η ≤ ((X : ℝ) ^ 8)⁻¹ := by
    intro j₀ hj₀
    have hcond : j₀.val + B ≤ R + 1 := (Finset.mem_filter.mp hj₀).2
    dsimp [bad12]
    split_ifs
    exact no_long_run_window_prob_le hq0 hq1 hX hlogB j₀.val hcond
  have hbad2_bd : ∀ p : ConcIdx X H × Bool,
      ∑ η ∈ bad12 (Sum.inr p), prodWeight q η ≤ 4 * ((X : ℝ) ^ 10)⁻¹ := by
    intro p
    dsimp [bad12]
    have hconc := bernoulli_cutV_concentration q hq0 hq1 (concEtaCoeff X N₀ H p.1 p.2) lamη hlamη_pos
    have hsq := concEtaCoeff_sq_le hX hNX hEven h8W hH2 hW0 δ₀ hOff hDom p.1 p.2
    have hQ_le : ∑ r : Fin R, (concEtaCoeff X N₀ H p.1 p.2 r) ^ 2 + 1 ≤ Qη := by
      dsimp [Qη]; linarith only [hsq]
    have hlam_sq : lamη ^ 2 = 32 * Qη * (10 * Real.log (X : ℝ)) := Real.sq_sqrt (by positivity)
    have harg : -(lamη ^ 2) / (32 * (∑ r : Fin R, (concEtaCoeff X N₀ H p.1 p.2 r) ^ 2 + 1)) ≤
        -(10 * Real.log (X : ℝ)) := by
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity), hlam_sq]
      nlinarith only [hQ_le, hlog1]
    have hexp_le : Real.exp (-(lamη ^ 2) / (32 * (∑ r : Fin R, (concEtaCoeff X N₀ H p.1 p.2 r) ^ 2 + 1))) ≤
        ((X : ℝ) ^ 10)⁻¹ := by
      calc Real.exp _ ≤ Real.exp (-(10 * Real.log (X : ℝ))) := Real.exp_le_exp.mpr harg
        _ = (Real.exp (((10 : ℕ) : ℝ) * Real.log (X : ℝ)))⁻¹ := by
            rw [Real.exp_neg]; congr 2
        _ = ((X : ℝ) ^ 10)⁻¹ := by
            rw [← Real.log_pow, Real.exp_log (pow_pos hXpos 10)]
    exact hconc.trans (mul_le_mul_of_nonneg_left hexp_le (by norm_num))
  have hR1_le : R + 1 ≤ X := by
    unfold R cellR cellW
    have : (N₀ / 2) / (H + 1) ≤ N₀ / 2 := Nat.div_le_self _ _
    omega
  have hsum_bad : (∑ x ∈ I12, ∑ η ∈ bad12 x, prodWeight q η) < 1 := by
    let fBad : (Fin (R + 1) ⊕ (ConcIdx X H × Bool)) → ℝ :=
      fun x => ∑ η ∈ bad12 x, prodWeight q η
    have hfnn : ∀ x, 0 ≤ fBad x := fun x => Finset.sum_nonneg (fun η _ => hPη_nn η)
    have hU := sum_union_le' (J1.image Sum.inl) (J2.image Sum.inr) fBad hfnn
    have hS1 : ∑ x ∈ J1.image Sum.inl, fBad x ≤ (X : ℝ) * ((X : ℝ) ^ 8)⁻¹ := by
      rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
      calc ∑ j₀ ∈ J1, fBad (Sum.inl j₀)
          ≤ ∑ _j₀ ∈ J1, ((X : ℝ) ^ 8)⁻¹ := Finset.sum_le_sum hbad1_bd
        _ = (J1.card : ℝ) * ((X : ℝ) ^ 8)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (X : ℝ) * ((X : ℝ) ^ 8)⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (Finset.card_filter_le _ _).trans (by simp [hR1_le])
    have hcard_J2 : (J2.card : ℝ) ≤ 10 * (X : ℝ) ^ 5 := by
      have := card_concIdx_le (by omega : 1 ≤ X) (hH2.trans (Nat.div_le_self X 2))
      have hc : J2.card = Fintype.card (ConcIdx X H) * 2 := by simp [J2, Fintype.card_prod]
      exact_mod_cast hc ▸ (Nat.mul_le_mul_right 2 this |>.trans_eq (by ring))
    have hS2 : ∑ x ∈ J2.image Sum.inr, fBad x ≤ (10 * (X : ℝ) ^ 5) * (4 * ((X : ℝ) ^ 10)⁻¹) := by
      rw [Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
      calc ∑ p ∈ J2, fBad (Sum.inr p)
          ≤ ∑ _p ∈ J2, 4 * ((X : ℝ) ^ 10)⁻¹ := Finset.sum_le_sum (fun p _ => hbad2_bd p)
        _ = (J2.card : ℝ) * (4 * ((X : ℝ) ^ 10)⁻¹) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (10 * (X : ℝ) ^ 5) * (4 * ((X : ℝ) ^ 10)⁻¹) :=
            mul_le_mul_of_nonneg_right hcard_J2 (by positivity)
    have hnum1 : (X : ℝ) * ((X : ℝ) ^ 8)⁻¹ < 1 / 2 := by
      have h1 : (X : ℝ) * ((X : ℝ) ^ 8)⁻¹ = ((X : ℝ) ^ 7)⁻¹ := by field_simp [hXpos.ne']
      rw [h1, inv_lt_iff_one_lt_mul₀ (pow_pos hXpos 7)]
      have : (100 : ℝ) ^ 7 ≤ (X : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) hXR 7
      linarith only [this]
    have hnum2 : (10 * (X : ℝ) ^ 5) * (4 * ((X : ℝ) ^ 10)⁻¹) < 1 / 2 := by
      have h1 : (10 * (X : ℝ) ^ 5) * (4 * ((X : ℝ) ^ 10)⁻¹) = 40 / ((X : ℝ) ^ 5) := by
        field_simp [hXpos.ne']; norm_num
      rw [h1, div_lt_iff₀ (pow_pos hXpos 5)]
      have : (100 : ℝ) ^ 5 ≤ (X : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hXR 5
      linarith only [this]
    change ∑ x ∈ I12, fBad x < 1
    linarith only [hU, hS1, hS2, hnum1, hnum2]
  obtain ⟨η, hη⟩ := exists_good_of_union_bound (prodWeight q) hPη_sum hPη_nn I12 bad12 hsum_bad
  refine ⟨η, ?_, ?_⟩
  · intro j₀ hj₀
    by_cases hjlt : j₀ < R + 1
    · have hjmem : Sum.inl (⟨j₀, hjlt⟩ : Fin (R + 1)) ∈ I12 :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩))
      have hnot := hη (Sum.inl ⟨j₀, hjlt⟩) hjmem
      dsimp [bad12] at hnot
      split_ifs at hnot with hc
      · rw [Finset.mem_filter] at hnot
        push Not at hnot
        exact hnot (Finset.mem_univ _)
      · exact False.elim (hc hj₀)
    · have hB1 : 1 ≤ B := by unfold B runBound; omega
      omega
  · intro idx b
    have hpmem : Sum.inr (idx, b) ∈ I12 :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hnot := hη (Sum.inr (idx, b)) hpmem
    dsimp [bad12] at hnot
    rw [Finset.mem_filter] at hnot
    push Not at hnot
    exact (hnot (Finset.mem_univ _)).le

theorem exists_good_tau {X N₀ H : ℕ} {ε : ℝ}
    (hX : 100 ≤ X) (hH2 : H ^ 2 ≤ X / 2)
    (hNX : N₀ ≤ X) (hEven : Even N₀) (h8W : 8 * cellW H ≤ N₀)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hW0 : 0 < W0 X N₀ H) (δ₀ : ℝ)
    (hOff : ∀ φ ψ : PrimChar H, φ ≠ ψ → ‖G0 X N₀ H φ ψ‖ ≤ δ₀)
    (hDom : (Fintype.card (PrimChar H) : ℝ) * δ₀ ≤ W0 X N₀ H)
    (η : Fin (cellR N₀ H + 1) → Bool)
    (hη_run : ∀ j₀ : ℕ, (hj₀ : j₀ + runBound X ε ≤ cellR N₀ H + 1) →
      ∃ i : Fin (runBound X ε), η ⟨j₀ + i.val, by have hi := i.isLt; omega⟩ = true) :
    let Qτ : ℝ := ((runBound X ε : ℝ) + 1) * (80 * (X : ℝ) * (cellW H : ℝ) * (Real.log (X : ℝ)) ^ 2 + 1)
    let lamτ : ℝ := Real.sqrt (4 * Qτ * (10 * Real.log (X : ℝ)))
    ∃ τ : Fin (cellR N₀ H + 2) → Bool,
      ∀ idx : ConcIdx X H, ∀ b : Bool,
        |∑ r : Fin (cellR N₀ H), concTauCoeff X N₀ H (qCut ε) η idx b r *
          (if τ (runId η r) then (1 : ℝ) else -1)| ≤ lamτ := by
  classical
  intro Qτ lamτ
  let R := cellR N₀ H
  let B := runBound X ε
  have hB1 : 1 ≤ B := by unfold B runBound; omega
  have hq0 := (qCut_bounds hε0 hε1).1
  have hq1 := (qCut_bounds hε0 hε1).2
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hXR : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlog1 : 1 ≤ Real.log (X : ℝ) := by
    have h2 : Real.exp 1 ≤ 4 := by have := Real.exp_one_lt_d9; linarith only [this]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (X : ℝ) := Real.log_le_log (Real.exp_pos 1) (h2.trans (by linarith only [hXR]))
  have hfib : ∀ k : Fin (R + 2), (Finset.univ.filter (fun r : Fin R => runId η r = k)).card ≤ B :=
    fiber_runId_le_of_no_long_run hB1 η hη_run
  have hQτ_pos : 0 < Qτ := by positivity
  have hlamτ_pos : 0 < lamτ := Real.sqrt_pos.2 (by positivity)
  let Pτ : (Fin (R + 2) → Bool) → ℝ := prodWeight (1 / 2 : ℝ)
  have hPτ_sum : ∑ τ : Fin (R + 2) → Bool, Pτ τ = 1 := sum_prodWeight_eq_one (R + 2) (1 / 2)
  have hPτ_nn : ∀ τ : Fin (R + 2) → Bool, 0 ≤ Pτ τ := prodWeight_nonneg (by norm_num) (by norm_num)
  let badτ : (ConcIdx X H × Bool) → Finset (Fin (R + 2) → Bool) := fun p =>
    Finset.univ.filter (fun τ =>
      lamτ ≤ |∑ r : Fin R, concTauCoeff X N₀ H (qCut ε) η p.1 p.2 r *
        (if τ (runId η r) then (1 : ℝ) else -1)|)
  have hbadτ_bd : ∀ p : ConcIdx X H × Bool, ∑ τ ∈ badτ p, Pτ τ ≤ 2 * ((X : ℝ) ^ 10)⁻¹ := by
    intro p
    have hconc := rademacher_run_concentration (runId η) hfib
      (concTauCoeff X N₀ H (qCut ε) η p.1 p.2) lamτ hlamτ_pos
    have hsq := concTauCoeff_sq_le hq0 hq1 hX hNX hEven h8W hH2 hW0 δ₀ hOff hDom η p.1 p.2
    have hQ_le : ((B : ℝ) + 1) * (∑ r : Fin R, (concTauCoeff X N₀ H (qCut ε) η p.1 p.2 r) ^ 2 + 1) ≤ Qτ := by
      dsimp [Qτ, B]
      exact mul_le_mul_of_nonneg_left (by linarith only [hsq]) (by positivity)
    have hlam_sq : lamτ ^ 2 = 4 * Qτ * (10 * Real.log (X : ℝ)) := Real.sq_sqrt (by positivity)
    have hdenom_pos :
        0 < 4 * ((B : ℝ) + 1) * (∑ r : Fin R, (concTauCoeff X N₀ H (qCut ε) η p.1 p.2 r) ^ 2 + 1) := by
      positivity
    have harg :
        -(lamτ ^ 2) / (4 * ((B : ℝ) + 1) * (∑ r : Fin R, (concTauCoeff X N₀ H (qCut ε) η p.1 p.2 r) ^ 2 + 1)) ≤
          -(10 * Real.log (X : ℝ)) := by
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ hdenom_pos, hlam_sq]
      have : 4 * ((B : ℝ) + 1) * (∑ r : Fin R, (concTauCoeff X N₀ H (qCut ε) η p.1 p.2 r) ^ 2 + 1) ≤ 4 * Qτ := by
        linarith only [hQ_le]
      nlinarith only [this, hlog1]
    have hexp_le :
        Real.exp (-(lamτ ^ 2) / (4 * ((B : ℝ) + 1) * (∑ r : Fin R, (concTauCoeff X N₀ H (qCut ε) η p.1 p.2 r) ^ 2 + 1))) ≤
          ((X : ℝ) ^ 10)⁻¹ := by
      calc Real.exp (-(lamτ ^ 2) / (4 * ((B : ℝ) + 1) * (∑ r : Fin R, (concTauCoeff X N₀ H (qCut ε) η p.1 p.2 r) ^ 2 + 1)))
          ≤ Real.exp (-(10 * Real.log (X : ℝ))) := Real.exp_le_exp.mpr harg
        _ = (Real.exp (((10 : ℕ) : ℝ) * Real.log (X : ℝ)))⁻¹ := by
            rw [Real.exp_neg]; congr 2
        _ = ((X : ℝ) ^ 10)⁻¹ := by
            rw [← Real.log_pow, Real.exp_log (pow_pos hXpos 10)]
    exact hconc.trans (mul_le_mul_of_nonneg_left hexp_le (by norm_num))
  have hcard_J2 : ((Finset.univ : Finset (ConcIdx X H × Bool)).card : ℝ) ≤ 10 * (X : ℝ) ^ 5 := by
    have := card_concIdx_le (by omega : 1 ≤ X) (hH2.trans (Nat.div_le_self X 2))
    have hc : (Finset.univ : Finset (ConcIdx X H × Bool)).card = Fintype.card (ConcIdx X H) * 2 := by
      simp [Fintype.card_prod]
    exact_mod_cast hc ▸ (Nat.mul_le_mul_right 2 this |>.trans_eq (by ring))
  have hsum_bad : (∑ p ∈ (Finset.univ : Finset (ConcIdx X H × Bool)), ∑ τ ∈ badτ p, Pτ τ) < 1 := by
    calc ∑ p ∈ (Finset.univ : Finset (ConcIdx X H × Bool)), ∑ τ ∈ badτ p, Pτ τ
        ≤ ∑ _p ∈ (Finset.univ : Finset (ConcIdx X H × Bool)), 2 * ((X : ℝ) ^ 10)⁻¹ :=
          Finset.sum_le_sum (fun p _ => hbadτ_bd p)
      _ = ((Finset.univ : Finset (ConcIdx X H × Bool)).card : ℝ) * (2 * ((X : ℝ) ^ 10)⁻¹) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (10 * (X : ℝ) ^ 5) * (2 * ((X : ℝ) ^ 10)⁻¹) :=
          mul_le_mul_of_nonneg_right hcard_J2 (by positivity)
      _ < 1 := by
          have h1 : (10 * (X : ℝ) ^ 5) * (2 * ((X : ℝ) ^ 10)⁻¹) = 20 / ((X : ℝ) ^ 5) := by
            field_simp [hXpos.ne']; norm_num
          rw [h1, div_lt_one (pow_pos hXpos 5)]
          have : (100 : ℝ) ^ 5 ≤ (X : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hXR 5
          linarith only [this]
  obtain ⟨τ, hτ⟩ := exists_good_of_union_bound Pτ hPτ_sum hPτ_nn Finset.univ badτ hsum_bad
  refine ⟨τ, fun idx b => ?_⟩
  have hnot := hτ (idx, b) (Finset.mem_univ _)
  dsimp [badτ] at hnot
  rw [Finset.mem_filter] at hnot
  push Not at hnot
  exact (hnot (Finset.mem_univ _)).le

theorem conc_threshold_le {X H : ℕ} {ε : ℝ} (hX : 100 ≤ X) (hH1 : 1 ≤ H)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let V : ℝ := 10 * (X : ℝ) * (cellW H : ℝ) * (Real.log (X : ℝ)) ^ 2
    let Qη : ℝ := 2 * V + 1
    let Qτ : ℝ := ((runBound X ε : ℝ) + 1) * (8 * V + 1)
    2 * Real.sqrt (32 * Qη * (10 * Real.log (X : ℝ))) +
      2 * Real.sqrt (4 * Qτ * (10 * Real.log (X : ℝ))) ≤
      2000 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2 := by
  intro V Qη Qτ
  have hXR : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlog1 : 1 ≤ Real.log (X : ℝ) := by
    have h2 : Real.exp 1 ≤ 4 := by have := Real.exp_one_lt_d9; linarith only [this]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (X : ℝ) := Real.log_le_log (Real.exp_pos 1) (h2.trans (by linarith only [hXR]))
  have hB_upper : (runBound X ε : ℝ) + 1 ≤ 83 * Real.log (X : ℝ) / ε := by
    have hqpos : 0 < ε / 10 := by linarith only [hε0]
    have hlt : (⌈(8 * Real.log (X : ℝ)) / (ε / 10)⌉₊ : ℝ) < (8 * Real.log (X : ℝ)) / (ε / 10) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hq_eq : (8 * Real.log (X : ℝ)) / (ε / 10) = 80 * (Real.log (X : ℝ) / ε) := by
      field_simp [hε0.ne']; ring
    have hB_lt : (runBound X ε : ℝ) + 1 < 80 * (Real.log (X : ℝ) / ε) + 3 := by
      have : (runBound X ε : ℝ) = (⌈(8 * Real.log (X : ℝ)) / (ε / 10)⌉₊ : ℝ) + 1 := by
        unfold runBound; push_cast; rfl
      linarith only [hlt, hq_eq, this]
    have h1 : 1 ≤ Real.log (X : ℝ) / ε := (one_le_div hε0).mpr (hε1.trans hlog1)
    have h83 : (runBound X ε : ℝ) + 1 ≤ 83 * (Real.log (X : ℝ) / ε) := by
      linarith only [hB_lt, h1]
    exact h83.trans_eq (by ring)
  have hW_le : (cellW H : ℝ) ≤ 2 * (H : ℝ) := by
    unfold cellW; exact_mod_cast (by omega : H + 1 ≤ 2 * H)
  have hVpos : 100 ≤ V := by
    have hW1 : (1 : ℝ) ≤ (cellW H : ℝ) := by unfold cellW; exact_mod_cast (by omega : 1 ≤ H + 1)
    have hlog2 : 1 ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hlog1]
    have hXW : 100 ≤ 10 * (X : ℝ) * (cellW H : ℝ) := by nlinarith only [hXR, hW1]
    dsimp [V]
    nlinarith only [hXW, hlog2]
  have hV_le : V ≤ 20 * (X : ℝ) * (H : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    dsimp [V]
    have h0 : 0 ≤ 10 * (X : ℝ) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hW_le h0
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (Real.log (X : ℝ)))
    linarith only [h2]
  have hM_nn : 0 ≤ (X : ℝ) * (H : ℝ) / ε := by positivity
  have hXH_pos : 0 ≤ (X : ℝ) * (H : ℝ) := by positivity
  have hlamη_bd :
      Real.sqrt (32 * Qη * (10 * Real.log (X : ℝ))) ≤
        140 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2 := by
    have hrhs : (140 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2) ^ 2 =
        19600 * ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 4 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hM_nn]; ring
    have hQ1 : Qη ≤ 3 * V := by dsimp [Qη]; linarith only [hVpos]
    have hQ2 : 32 * Qη * (10 * Real.log (X : ℝ)) ≤
        19200 * ((X : ℝ) * (H : ℝ)) * (Real.log (X : ℝ)) ^ 3 := by
      have h3 : 32 * Qη * (10 * Real.log (X : ℝ)) ≤ 960 * V * Real.log (X : ℝ) := by
        nlinarith only [hQ1, hlog1]
      have h4 : 960 * V * Real.log (X : ℝ) ≤ 19200 * ((X : ℝ) * (H : ℝ)) * (Real.log (X : ℝ)) ^ 3 := by
        have := mul_le_mul_of_nonneg_right hV_le (by linarith only [hlog1] : 0 ≤ Real.log (X : ℝ))
        linarith only [this]
      linarith only [h3, h4]
    have heps : (X : ℝ) * (H : ℝ) ≤ (X : ℝ) * (H : ℝ) / ε := le_div_self hXH_pos hε0 hε1
    have hlog34 : (Real.log (X : ℝ)) ^ 3 ≤ (Real.log (X : ℝ)) ^ 4 :=
      pow_le_pow_right₀ hlog1 (by norm_num : 3 ≤ 4)
    have harg : 32 * Qη * (10 * Real.log (X : ℝ)) ≤
        19600 * ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 4 := by
      have hm := mul_le_mul heps hlog34 (by positivity) (by positivity)
      have hpos4 : 0 ≤ ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 4 := by positivity
      linarith only [hQ2, hm, hpos4]
    have hsq2 : (Real.sqrt (32 * Qη * (10 * Real.log (X : ℝ)))) ^ 2 ≤
        (140 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), hrhs]; exact harg
    exact le_of_sq_le_sq hsq2 (by positivity)
  have hlamτ_bd :
      Real.sqrt (4 * Qτ * (10 * Real.log (X : ℝ))) ≤
        800 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2 := by
    have hrhs : (800 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2) ^ 2 =
        640000 * ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 4 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hM_nn]; ring
    have hV9 : 8 * V + 1 ≤ 180 * (X : ℝ) * (H : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
      linarith only [hVpos, hV_le]
    have hQτ_le : Qτ ≤ (83 * Real.log (X : ℝ) / ε) * (180 * (X : ℝ) * (H : ℝ) * (Real.log (X : ℝ)) ^ 2) :=
      mul_le_mul hB_upper hV9 (by positivity) (by positivity)
    have h4Q : 4 * Qτ * (10 * Real.log (X : ℝ)) ≤
        597600 * ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 4 := by
      have hm1 := mul_le_mul_of_nonneg_left hQτ_le (by norm_num : (0 : ℝ) ≤ 4)
      have hm2 := mul_le_mul_of_nonneg_right hm1 (by positivity : 0 ≤ 10 * Real.log (X : ℝ))
      have heq_m : 4 * ((83 * Real.log (X : ℝ) / ε) * (180 * (X : ℝ) * (H : ℝ) * (Real.log (X : ℝ)) ^ 2)) *
          (10 * Real.log (X : ℝ)) = 597600 * ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 4 := by
        ring
      exact hm2.trans_eq heq_m
    have hpos4 : 0 ≤ ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 4 := by positivity
    have hsq2 : (Real.sqrt (4 * Qτ * (10 * Real.log (X : ℝ)))) ^ 2 ≤
        (800 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), hrhs]
      linarith only [h4Q, hpos4]
    exact le_of_sq_le_sq hsq2 (by positivity)
  have hpos2 : 0 ≤ Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2 := by positivity
  linarith only [hlamη_bd, hlamτ_bd, hpos2]

theorem conc_re_im_bound {R : ℕ} (a : Fin R → ℝ) (v : Fin R → ℂ)
    (lam : ℝ)
    (hre : |∑ r : Fin R, a r * (v r).re| ≤ lam)
    (him : |∑ r : Fin R, a r * (v r).im| ≤ lam) :
    ‖∑ r : Fin R, (a r : ℂ) * v r‖ ≤ 2 * lam := by
  let S : ℂ := ∑ r : Fin R, (a r : ℂ) * v r
  have h1 : ‖S‖ ≤ |S.re| + |S.im| := Complex.norm_le_abs_re_add_abs_im S
  have hSre : S.re = ∑ r : Fin R, a r * (v r).re := by
    dsimp [S]; rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp [Complex.mul_re]
  have hSim : S.im = ∑ r : Fin R, a r * (v r).im := by
    dsimp [S]; rw [Complex.im_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp [Complex.mul_im]
  rw [hSre, hSim] at h1
  change ‖S‖ ≤ 2 * lam
  linarith only [h1, hre, him]

theorem exists_good_eta_tau {X N₀ H : ℕ} {ε : ℝ}
    (hX : 100 ≤ X) (hH1 : 1 ≤ H) (hH2 : H ^ 2 ≤ X / 2)
    (hNX : N₀ ≤ X) (hEven : Even N₀) (h8W : 8 * cellW H ≤ N₀)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hW0 : 0 < W0 X N₀ H) (δ₀ : ℝ)
    (hOff : ∀ φ ψ : PrimChar H, φ ≠ ψ → ‖G0 X N₀ H φ ψ‖ ≤ δ₀)
    (hDom : (Fintype.card (PrimChar H) : ℝ) * δ₀ ≤ W0 X N₀ H) :
    ∃ (η : Fin (cellR N₀ H + 1) → Bool) (τ : Fin (cellR N₀ H + 2) → Bool),
      ∀ idx : ConcIdx X H,
        ‖∑ n ∈ activeSet N₀ H, ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * concFun X N₀ H idx n‖ ≤
          2000 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨η, hη_run, hη_conc⟩ := exists_good_eta hX hH2 hNX hEven h8W hε0 hε1 hW0 δ₀ hOff hDom
  obtain ⟨τ, hτ_conc⟩ := exists_good_tau hX hH2 hNX hEven h8W hε0 hε1 hW0 δ₀ hOff hDom η hη_run
  refine ⟨η, τ, fun idx => ?_⟩
  rw [activeSet_decomp hEven hε0 hε1 η τ (concFun X N₀ H idx)]
  let R := cellR N₀ H
  let V : ℝ := 10 * (X : ℝ) * (cellW H : ℝ) * (Real.log (X : ℝ)) ^ 2
  let lamη : ℝ := Real.sqrt (32 * (2 * V + 1) * (10 * Real.log (X : ℝ)))
  let lamτ : ℝ := Real.sqrt (4 * (((runBound X ε : ℝ) + 1) * (8 * V + 1)) * (10 * Real.log (X : ℝ)))
  have hS1 : ‖∑ r : Fin R, (cutV (qCut ε) η r : ℂ) *
      (cellSumA X N₀ H (concFun X N₀ H idx) r + cellSumB X N₀ H (concFun X N₀ H idx) r)‖ ≤
      2 * lamη := by
    refine conc_re_im_bound (cutV (qCut ε) η)
      (fun r => cellSumA X N₀ H (concFun X N₀ H idx) r + cellSumB X N₀ H (concFun X N₀ H idx) r)
      lamη ?_ ?_
    · have h0 := hη_conc idx false
      have heq : (∑ r : Fin R, cutV (qCut ε) η r *
          (cellSumA X N₀ H (concFun X N₀ H idx) r + cellSumB X N₀ H (concFun X N₀ H idx) r).re) =
          ∑ r : Fin R, concEtaCoeff X N₀ H idx false r * cutV (qCut ε) η r := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        dsimp [concEtaCoeff]; rw [mul_comm]
      rw [heq]
      exact h0.trans_eq (by dsimp [lamη, V]; congr 3; ring)
    · have h0 := hη_conc idx true
      have heq : (∑ r : Fin R, cutV (qCut ε) η r *
          (cellSumA X N₀ H (concFun X N₀ H idx) r + cellSumB X N₀ H (concFun X N₀ H idx) r).im) =
          ∑ r : Fin R, concEtaCoeff X N₀ H idx true r * cutV (qCut ε) η r := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        dsimp [concEtaCoeff]; rw [mul_comm]
      rw [heq]
      exact h0.trans_eq (by dsimp [lamη, V]; congr 3; ring)
  have hS2 : ‖∑ r : Fin R,
      ((((if cutOpen η r then (1 : ℝ) else 0) / (1 - qCut ε) ^ 2) *
        (if τ (runId η r) then (1 : ℝ) else -1)) : ℂ) *
      (cellSumA X N₀ H (concFun X N₀ H idx) r - cellSumB X N₀ H (concFun X N₀ H idx) r)‖ ≤
      2 * lamτ := by
    let u (r : Fin R) : ℝ := (if cutOpen η r then (1 : ℝ) else 0) / (1 - qCut ε) ^ 2
    let σ (r : Fin R) : ℝ := if τ (runId η r) then (1 : ℝ) else -1
    have hrewrite :
        (∑ r : Fin R, ((((if cutOpen η r then (1 : ℝ) else 0) / (1 - qCut ε) ^ 2) *
            (if τ (runId η r) then (1 : ℝ) else -1)) : ℂ) *
          (cellSumA X N₀ H (concFun X N₀ H idx) r - cellSumB X N₀ H (concFun X N₀ H idx) r)) =
        ∑ r : Fin R, (σ r : ℂ) *
          ((u r : ℂ) * (cellSumA X N₀ H (concFun X N₀ H idx) r -
            cellSumB X N₀ H (concFun X N₀ H idx) r)) := by
      refine Finset.sum_congr rfl (fun r _ => ?_)
      have huC : (u r : ℂ) =
          ↑(if cutOpen η r = true then (1 : ℝ) else 0) / (1 - ↑(qCut ε)) ^ 2 := by
        dsimp [u]; push_cast; rfl
      rw [← huC]
      change ((u r : ℂ) * (σ r : ℂ)) * _ = _
      ring
    rw [hrewrite]
    refine conc_re_im_bound σ (fun r => (u r : ℂ) *
      (cellSumA X N₀ H (concFun X N₀ H idx) r - cellSumB X N₀ H (concFun X N₀ H idx) r))
      lamτ ?_ ?_
    · have h0 := hτ_conc idx false
      have heq : (∑ r : Fin R, σ r * ((u r : ℂ) *
          (cellSumA X N₀ H (concFun X N₀ H idx) r - cellSumB X N₀ H (concFun X N₀ H idx) r)).re) =
          ∑ r : Fin R, concTauCoeff X N₀ H (qCut ε) η idx false r * σ r := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        dsimp [concTauCoeff, u]; rw [mul_comm]
      rw [heq]
      exact h0.trans_eq (by dsimp [lamτ, V]; congr 3; ring)
    · have h0 := hτ_conc idx true
      have heq : (∑ r : Fin R, σ r * ((u r : ℂ) *
          (cellSumA X N₀ H (concFun X N₀ H idx) r - cellSumB X N₀ H (concFun X N₀ H idx) r)).im) =
          ∑ r : Fin R, concTauCoeff X N₀ H (qCut ε) η idx true r * σ r := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        dsimp [concTauCoeff, u]; rw [mul_comm]
      rw [heq]
      exact h0.trans_eq (by dsimp [lamτ, V]; congr 3; ring)
  have halg := conc_threshold_le hX hH1 hε0 hε1
  exact (norm_add_le _ _).trans (by linarith only [hS1, hS2, halg])

/-! ### Section 6: Gram solver via `ContractingWith (1 / 2)` and real correction `corrG` -/

def gapSet' (X N₀ H : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter (fun n => H < n ∧ n ≤ N₀ + H ∧ n ∉ activeSet N₀ H)

def WS (X N₀ H : ℕ) (η : Fin (cellR N₀ H + 1) → Bool) (τ : Fin (cellR N₀ H + 2) → Bool) : ℝ :=
  ∑ n ∈ selectedSet η τ, wWeight X n

def GS (X N₀ H : ℕ) (η : Fin (cellR N₀ H + 1) → Bool) (τ : Fin (cellR N₀ H + 2) → Bool)
    (φ ψ : PrimChar H) : ℂ :=
  ∑ n ∈ selectedSet η τ, (wWeight X n : ℂ) * evalChar φ n * star (evalChar ψ n)

def bVec (X N₀ H : ℕ) (ε : ℝ) (η : Fin (cellR N₀ H + 1) → Bool)
    (τ : Fin (cellR N₀ H + 2) → Bool) (φ : PrimChar H) : ℂ :=
  ∑ n ∈ Finset.range (X + 1), ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * evalChar φ n

theorem WS_nonneg (X N₀ H : ℕ) (η : Fin (cellR N₀ H + 1) → Bool)
    (τ : Fin (cellR N₀ H + 2) → Bool) : 0 ≤ WS X N₀ H η τ :=
  Finset.sum_nonneg (fun n _ => wWeight_nonneg X n)

theorem gapSet'_card_le {X N₀ H : ℕ} (hEven : Even N₀) (h8W : 8 * cellW H ≤ N₀) :
    (gapSet' X N₀ H).card ≤ 12 * cellW H := by
  have hsub : gapSet' X N₀ H ⊆
      (Finset.range (N₀ + H + 1)).filter (fun n => H < n ∧ n ∉ activeSet N₀ H) := by
    intro n hn
    simp only [gapSet', Finset.mem_filter, Finset.mem_range] at hn ⊢
    exact ⟨by omega, hn.2.1, hn.2.2.2⟩
  exact (Finset.card_le_card hsub).trans (gapSet_card_le hEven h8W)

theorem range_Z0_sub_wWeight_eq_active_sub_gap {X N₀ H : ℕ} (hEven : Even N₀) (hNX : N₀ ≤ X)
    (h8W : 8 * cellW H ≤ N₀) (ε : ℝ)
    (η : Fin (cellR N₀ H + 1) → Bool) (τ : Fin (cellR N₀ H + 2) → Bool) (h : ℕ → ℂ) :
    ∑ n ∈ Finset.range (X + 1), ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * h n =
      (∑ n ∈ activeSet N₀ H, ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * h n) -
        ∑ n ∈ gapSet' X N₀ H, (wWeight X n : ℂ) * h n := by
  classical
  have hsub_act : activeSet N₀ H ⊆ Finset.range (X + 1) := activeSet_range_sub hEven hNX h8W
  have hsub_gap : gapSet' X N₀ H ⊆ Finset.range (X + 1) := Finset.filter_subset _ _
  have hdisj : Disjoint (activeSet N₀ H) (gapSet' X N₀ H) := by
    rw [Finset.disjoint_left]
    intro n hn_act hn_gap
    simp only [gapSet', Finset.mem_filter] at hn_gap
    exact hn_gap.2.2.2 hn_act
  have houtside : ∀ n ∈ Finset.range (X + 1),
      n ∉ activeSet N₀ H ∪ gapSet' X N₀ H →
      ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * h n = 0 := by
    intro n hn hnot
    rw [Finset.mem_union, not_or] at hnot
    have hZ : Z0 X N₀ H ε η τ n = wWeight X n := by
      unfold Z0
      by_cases h1 : n ≤ H
      · simp [h1]
      · by_cases h2 : n ∈ activeSet N₀ H
        · exact False.elim (hnot.1 h2)
        · have h3 : N₀ + H < n := by
            by_contra hle
            apply hnot.2
            exact Finset.mem_filter.mpr ⟨hn, by omega, by omega, h2⟩
          simp [h1, h2, h3]
    simp [hZ]
  have hgap_eq : ∀ n ∈ gapSet' X N₀ H,
      ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * h n = -((wWeight X n : ℂ) * h n) := by
    intro n hn
    simp only [gapSet', Finset.mem_filter] at hn
    have hZ : Z0 X N₀ H ε η τ n = 0 := by
      unfold Z0
      have h1 : ¬ (n ≤ H) := by omega
      have h3 : ¬ (N₀ + H < n) := by omega
      simp [h1, hn.2.2.2, h3]
    rw [hZ]
    push_cast
    ring
  rw [← Finset.sum_subset (Finset.union_subset hsub_act hsub_gap) houtside,
    Finset.sum_union hdisj, Finset.sum_congr rfl hgap_eq, Finset.sum_neg_distrib, sub_eq_add_neg]

theorem selectedSet_sum_eq_p0_mul_active {X N₀ H : ℕ} (hEven : Even N₀) {ε : ℝ}
    (h0 : 0 < ε) (h1 : ε ≤ 1)
    (η : Fin (cellR N₀ H + 1) → Bool) (τ : Fin (cellR N₀ H + 2) → Bool) (h : ℕ → ℂ) :
    ∑ n ∈ selectedSet η τ, (wWeight X n : ℂ) * h n =
      (p0 ε : ℂ) * (∑ n ∈ activeSet N₀ H, (wWeight X n : ℂ) * h n) +
        (p0 ε : ℂ) * ∑ n ∈ activeSet N₀ H, ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * h n := by
  classical
  have hp_pos : (p0 ε : ℂ) ≠ 0 := by
    have := (p0_bounds h0 h1).1
    exact Complex.ofReal_ne_zero.mpr (by linarith only [this])
  have hsub := selectedSet_subset η τ
  have hterm : ∀ n ∈ activeSet N₀ H,
      (if n ∈ selectedSet η τ then (wWeight X n : ℂ) * h n else 0) =
        (p0 ε : ℂ) * ((wWeight X n : ℂ) * h n + ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * h n) := by
    intro n hn
    have hn_le : ¬ (n ≤ H) := by
      have := (Finset.mem_Icc.mp (activeSet_subset hEven hn)).1
      omega
    have hZ0_eq : Z0 X N₀ H ε η τ n =
        if n ∈ selectedSet η τ then (1 / p0 ε) * wWeight X n else 0 := by
      unfold Z0; simp [hn_le, hn]
    rw [hZ0_eq]
    by_cases hsel : n ∈ selectedSet η τ
    · simp only [hsel, ↓reduceIte]
      push_cast
      have : (p0 ε : ℂ) * ((wWeight X n : ℂ) * h n +
          ((1 / (p0 ε : ℂ) * (wWeight X n : ℂ) - (wWeight X n : ℂ)) * h n)) =
          (wWeight X n : ℂ) * h n := by
        field_simp [hp_pos]; ring
      exact this.symm
    · simp only [hsel, ↓reduceIte]
      push_cast
      ring
  have h1' : (∑ n ∈ selectedSet η τ, (wWeight X n : ℂ) * h n) =
      ∑ n ∈ activeSet N₀ H, if n ∈ selectedSet η τ then (wWeight X n : ℂ) * h n else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext n
    simp only [Finset.mem_filter]
    exact ⟨fun hn => ⟨hsub hn, hn⟩, fun hn => hn.2⟩
  rw [h1', Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib, mul_add]

theorem WS_sub_p0_W0 {X N₀ H : ℕ} (hEven : Even N₀) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    (η : Fin (cellR N₀ H + 1) → Bool) (τ : Fin (cellR N₀ H + 2) → Bool) :
    ((WS X N₀ H η τ - p0 ε * W0 X N₀ H : ℝ) : ℂ) =
      (p0 ε : ℂ) * ∑ n ∈ activeSet N₀ H, ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * 1 := by
  have h := selectedSet_sum_eq_p0_mul_active (X := X) hEven h0 h1 η τ (fun _ => 1)
  have hW_sel : (∑ n ∈ selectedSet η τ, (wWeight X n : ℂ) * 1) = (WS X N₀ H η τ : ℂ) := by
    unfold WS; push_cast; simp
  have hW_0 : (∑ n ∈ activeSet N₀ H, (wWeight X n : ℂ) * 1) = (W0 X N₀ H : ℂ) := by
    unfold W0; push_cast; simp
  rw [hW_sel, hW_0] at h
  rw [Complex.ofReal_sub, Complex.ofReal_mul, h]
  ring

theorem GS_eq_p0_G0_add {X N₀ H : ℕ} (hEven : Even N₀) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    (η : Fin (cellR N₀ H + 1) → Bool) (τ : Fin (cellR N₀ H + 2) → Bool)
    (φ ψ : PrimChar H) :
    GS X N₀ H η τ φ ψ =
      (p0 ε : ℂ) * G0 X N₀ H φ ψ +
        (p0 ε : ℂ) * ∑ n ∈ activeSet N₀ H,
          ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * (evalChar φ n * star (evalChar ψ n)) := by
  have h := selectedSet_sum_eq_p0_mul_active (X := X) hEven h0 h1 η τ
    (fun n => evalChar φ n * star (evalChar ψ n))
  have hG_sel :
      (∑ n ∈ selectedSet η τ, (wWeight X n : ℂ) * (evalChar φ n * star (evalChar ψ n))) =
        GS X N₀ H η τ φ ψ := by
    unfold GS; refine Finset.sum_congr rfl (fun _ _ => by ring)
  have hG_0 :
      (∑ n ∈ activeSet N₀ H, (wWeight X n : ℂ) * (evalChar φ n * star (evalChar ψ n))) =
        G0 X N₀ H φ ψ := by
    unfold G0; refine Finset.sum_congr rfl (fun _ _ => by ring)
  rw [← hG_sel, ← hG_0]
  exact h

theorem GS_diag {X N₀ H : ℕ} (hEven : Even N₀)
    (η : Fin (cellR N₀ H + 1) → Bool) (τ : Fin (cellR N₀ H + 2) → Bool)
    (φ : PrimChar H) :
    GS X N₀ H η τ φ φ = (WS X N₀ H η τ : ℂ) := by
  unfold GS WS
  push_cast
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hnIcc := Finset.mem_Icc.mp (activeSet_subset hEven (selectedSet_subset η τ hn))
  by_cases hp : n.Prime
  · have hmul : evalChar φ n * star (evalChar φ n) = 1 :=
      evalChar_mul_star_prime φ hp (by omega)
    rw [mul_assoc, hmul, mul_one]
  · simp [wWeight_eq_zero_of_not_prime hp]

theorem bVec_conjChar {X N₀ H : ℕ} (ε : ℝ)
    (η : Fin (cellR N₀ H + 1) → Bool) (τ : Fin (cellR N₀ H + 2) → Bool) (φ : PrimChar H) :
    bVec X N₀ H ε η τ (conjChar φ) = star (bVec X N₀ H ε η τ φ) := by
  unfold bVec
  change _ = starRingEnd ℂ _
  rw [map_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [map_mul, Complex.conj_ofReal, evalChar_conjChar]
  rfl

theorem GS_conjChar {X N₀ H : ℕ}
    (η : Fin (cellR N₀ H + 1) → Bool) (τ : Fin (cellR N₀ H + 2) → Bool) (φ ψ : PrimChar H) :
    GS X N₀ H η τ (conjChar φ) (conjChar ψ) = star (GS X N₀ H η τ φ ψ) := by
  unfold GS
  change _ = starRingEnd ℂ _
  rw [map_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [map_mul, map_mul, Complex.conj_ofReal, evalChar_conjChar, evalChar_conjChar]
  change (wWeight X n : ℂ) * starRingEnd ℂ (evalChar φ n) * (starRingEnd ℂ (starRingEnd ℂ (evalChar ψ n))) =
    (wWeight X n : ℂ) * starRingEnd ℂ (evalChar φ n) * starRingEnd ℂ (star (evalChar ψ n))
  rfl

theorem gram_fixed_point_exists {X N₀ H : ℕ} (hEven : Even N₀) (ε : ℝ)
    (η : Fin (cellR N₀ H + 1) → Bool) (τ : Fin (cellR N₀ H + 2) → Bool)
    (hWS : 0 < WS X N₀ H η τ) {δ_off : ℝ} (hδ0 : 0 ≤ δ_off)
    (hOff : ∀ φ ψ : PrimChar H, φ ≠ ψ → ‖GS X N₀ H η τ φ ψ‖ ≤ δ_off)
    (hDom : (Fintype.card (PrimChar H) : ℝ) * δ_off ≤ WS X N₀ H η τ / 2) :
    ∃ c : PrimChar H → ℂ,
      (∀ φ : PrimChar H, bVec X N₀ H ε η τ φ + ∑ ψ : PrimChar H, GS X N₀ H η τ φ ψ * c ψ = 0) ∧
      (∀ φ : PrimChar H, ‖c φ‖ ≤ 2 * ‖bVec X N₀ H ε η τ‖ / WS X N₀ H η τ) ∧
      (∀ φ : PrimChar H, ‖(WS X N₀ H η τ : ℂ) * c φ - (-bVec X N₀ H ε η τ φ)‖ ≤
        (2 * (Fintype.card (PrimChar H) : ℝ) * δ_off / WS X N₀ H η τ) * ‖bVec X N₀ H ε η τ‖) ∧
      (∀ φ : PrimChar H, c (conjChar φ) = star (c φ)) := by
  classical
  let W := WS X N₀ H η τ
  let b := bVec X N₀ H ε η τ
  let G := GS X N₀ H η τ
  let T : (PrimChar H → ℂ) → (PrimChar H → ℂ) := fun v φ =>
    -b φ - (1 / (W : ℂ)) * ∑ ψ ∈ Finset.univ.erase φ, G φ ψ * v ψ
  have hWC : (W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hWS.ne'
  have hT_lip : ∀ u v : PrimChar H → ℂ, ‖T u - T v‖ ≤ (1 / 2 : ℝ) * ‖u - v‖ := by
    intro u v
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro φ
    have hdiff : (T u - T v) φ =
        -(1 / (W : ℂ)) * ∑ ψ ∈ Finset.univ.erase φ, G φ ψ * (u ψ - v ψ) := by
      dsimp [T]
      have hsum_sub :
          (∑ ψ ∈ Finset.univ.erase φ, G φ ψ * (u ψ - v ψ)) =
            (∑ ψ ∈ Finset.univ.erase φ, G φ ψ * u ψ) -
              ∑ ψ ∈ Finset.univ.erase φ, G φ ψ * v ψ := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun ψ _ => mul_sub _ _ _)
      rw [hsum_sub]
      change -b φ - 1 / ↑W * ∑ ψ ∈ Finset.univ.erase φ, G φ ψ * u ψ -
          (-b φ - 1 / ↑W * ∑ ψ ∈ Finset.univ.erase φ, G φ ψ * v ψ) = _
      ring
    rw [hdiff, norm_mul, norm_neg, one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hWS]
    have hsum_le :
        ‖∑ ψ ∈ Finset.univ.erase φ, G φ ψ * (u ψ - v ψ)‖ ≤
          (Fintype.card (PrimChar H) : ℝ) * δ_off * ‖u - v‖ := by
      calc ‖∑ ψ ∈ Finset.univ.erase φ, G φ ψ * (u ψ - v ψ)‖
          ≤ ∑ ψ ∈ Finset.univ.erase φ, ‖G φ ψ * (u ψ - v ψ)‖ := norm_sum_le _ _
        _ ≤ ∑ _ψ ∈ Finset.univ.erase φ, δ_off * ‖u - v‖ := by
            refine Finset.sum_le_sum (fun ψ hψ => ?_)
            rw [norm_mul]
            exact mul_le_mul (hOff φ ψ (Finset.ne_of_mem_erase hψ).symm)
              (norm_le_pi_norm (u - v) ψ) (norm_nonneg _) hδ0
        _ = ((Finset.univ.erase φ).card : ℝ) * (δ_off * ‖u - v‖) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card (PrimChar H) : ℝ) * (δ_off * ‖u - v‖) := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hδ0 (norm_nonneg _))
            exact_mod_cast (Finset.card_le_univ (Finset.univ.erase φ))
        _ = (Fintype.card (PrimChar H) : ℝ) * δ_off * ‖u - v‖ := by ring
    have hmul : W⁻¹ * ((Fintype.card (PrimChar H) : ℝ) * δ_off * ‖u - v‖) ≤ (1 / 2 : ℝ) * ‖u - v‖ := by
      have h1 : W⁻¹ * ((Fintype.card (PrimChar H) : ℝ) * δ_off) ≤ 1 / 2 := by
        rw [inv_mul_eq_div, div_le_iff₀ hWS]
        linarith only [hDom]
      calc W⁻¹ * ((Fintype.card (PrimChar H) : ℝ) * δ_off * ‖u - v‖)
          = (W⁻¹ * ((Fintype.card (PrimChar H) : ℝ) * δ_off)) * ‖u - v‖ := by ring
        _ ≤ (1 / 2 : ℝ) * ‖u - v‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hWS.le)).trans hmul
  have hT : ContractingWith (1 / 2 : NNReal) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul (fun u v => ?_)⟩
    simpa only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hT_lip u v
  let v : PrimChar H → ℂ := ContractingWith.fixedPoint T hT
  have hv_fix : T v = v := ContractingWith.fixedPoint_isFixedPt hT
  have hT0 : T 0 = -b := by
    ext φ; simp [T]
  have hv_norm : ‖v‖ ≤ 2 * ‖b‖ := by
    have h1 := hT_lip v 0
    rw [hv_fix, sub_zero, hT0] at h1
    have htri : ‖v‖ ≤ ‖v - (-b)‖ + ‖-b‖ := by
      have : v = (v - (-b)) + (-b) := by ring
      calc ‖v‖ = ‖(v - (-b)) + (-b)‖ := by rw [← this]
        _ ≤ ‖v - (-b)‖ + ‖-b‖ := norm_add_le _ _
    rw [norm_neg] at htri
    linarith only [h1, htri]
  refine ⟨fun φ => (1 / (W : ℂ)) * v φ, ?_, ?_, ?_, ?_⟩
  · intro φ
    have hfix_φ : T v φ = v φ := congrFun hv_fix φ
    dsimp [T] at hfix_φ
    have hdiag : G φ φ = (W : ℂ) := GS_diag hEven η τ φ
    change b φ + ∑ ψ : PrimChar H, G φ ψ * ((1 / (W : ℂ)) * v ψ) = 0
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ φ), hdiag]
    have hmul_sum :
        (∑ ψ ∈ Finset.univ.erase φ, G φ ψ * ((1 / (W : ℂ)) * v ψ)) =
          (1 / (W : ℂ)) * ∑ ψ ∈ Finset.univ.erase φ, G φ ψ * v ψ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun ψ _ => by ring)
    rw [hmul_sum]
    have hW_mul : (W : ℂ) * ((1 / (W : ℂ)) * v φ) = v φ := by field_simp [hWC]
    rw [hW_mul, ← hfix_φ]
    ring
  · intro φ
    rw [norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hWS,
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ((norm_le_pi_norm v φ).trans hv_norm) hWS.le
  · intro φ
    have hW_mul : (W : ℂ) * ((1 / (W : ℂ)) * v φ) = v φ := by field_simp [hWC]
    rw [hW_mul]
    have hfix_φ : T v φ = v φ := congrFun hv_fix φ
    have hdiff : v φ - (-b φ) = -(1 / (W : ℂ)) * ∑ ψ ∈ Finset.univ.erase φ, G φ ψ * v ψ := by
      rw [← hfix_φ]
      dsimp [T]
      ring
    rw [hdiff, norm_mul, norm_neg, one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hWS]
    have hsum_le :
        ‖∑ ψ ∈ Finset.univ.erase φ, G φ ψ * v ψ‖ ≤
          (Fintype.card (PrimChar H) : ℝ) * δ_off * (2 * ‖b‖) := by
      calc ‖∑ ψ ∈ Finset.univ.erase φ, G φ ψ * v ψ‖
          ≤ ∑ ψ ∈ Finset.univ.erase φ, ‖G φ ψ * v ψ‖ := norm_sum_le _ _
        _ ≤ ∑ _ψ ∈ Finset.univ.erase φ, δ_off * (2 * ‖b‖) := by
            refine Finset.sum_le_sum (fun ψ hψ => ?_)
            rw [norm_mul]
            exact mul_le_mul (hOff φ ψ (Finset.ne_of_mem_erase hψ).symm)
              ((norm_le_pi_norm v ψ).trans hv_norm) (norm_nonneg _) hδ0
        _ = ((Finset.univ.erase φ).card : ℝ) * (δ_off * (2 * ‖b‖)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card (PrimChar H) : ℝ) * (δ_off * (2 * ‖b‖)) := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hδ0 (by positivity))
            exact_mod_cast (Finset.card_le_univ (Finset.univ.erase φ))
        _ = (Fintype.card (PrimChar H) : ℝ) * δ_off * (2 * ‖b‖) := by ring
    calc W⁻¹ * ‖∑ ψ ∈ Finset.univ.erase φ, G φ ψ * v ψ‖
        ≤ W⁻¹ * ((Fintype.card (PrimChar H) : ℝ) * δ_off * (2 * ‖b‖)) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hWS.le)
      _ = (2 * (Fintype.card (PrimChar H) : ℝ) * δ_off / W) * ‖b‖ := by ring
  · let J : (PrimChar H → ℂ) → (PrimChar H → ℂ) := fun u φ => star (u (conjChar φ))
    have hJv : Function.IsFixedPt T (J v) := by
      ext φ
      change T (J v) φ = star (v (conjChar φ))
      have hfix_c : v (conjChar φ) = T v (conjChar φ) := (congrFun hv_fix (conjChar φ)).symm
      rw [hfix_c]
      dsimp [T, J]
      have h1 : starRingEnd ℂ (-b (conjChar φ) - (1 / (W : ℂ)) *
          ∑ ψ ∈ Finset.univ.erase (conjChar φ), G (conjChar φ) ψ * v ψ) =
          -starRingEnd ℂ (b (conjChar φ)) - (1 / (W : ℂ)) *
            ∑ ψ ∈ Finset.univ.erase (conjChar φ), starRingEnd ℂ (G (conjChar φ) ψ) * starRingEnd ℂ (v ψ) := by
        have hWstar : starRingEnd ℂ (1 / (W : ℂ)) = 1 / (W : ℂ) := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_div, Complex.conj_ofReal]
        rw [map_sub, map_neg, map_mul, hWstar, map_sum]
        congr 2
        refine Finset.sum_congr rfl (fun ψ _ => ?_)
        rw [map_mul]
      change -b φ - 1 / ↑W * ∑ ψ ∈ Finset.univ.erase φ, G φ ψ * starRingEnd ℂ (v (conjChar ψ)) =
        starRingEnd ℂ (-b (conjChar φ) - 1 / ↑W * ∑ ψ ∈ Finset.univ.erase (conjChar φ), G (conjChar φ) ψ * v ψ)
      rw [h1]
      have hb_c : starRingEnd ℂ (b (conjChar φ)) = b φ := by
        change star (bVec X N₀ H ε η τ (conjChar φ)) = bVec X N₀ H ε η τ φ
        rw [bVec_conjChar, star_star]
      rw [hb_c]
      congr 2
      have hsum_eq :
          (∑ ψ ∈ Finset.univ.erase φ, G φ ψ * starRingEnd ℂ (v (conjChar ψ))) =
            ∑ ψ ∈ Finset.univ.erase (conjChar φ), starRingEnd ℂ (G (conjChar φ) ψ) * starRingEnd ℂ (v ψ) := by
        refine Finset.sum_bij (fun ψ _ => conjChar ψ)
          (fun ψ hψ => Finset.mem_erase.mpr ⟨fun heq =>
            (Finset.mem_erase.mp hψ).1 (by
              have := congrArg conjChar heq
              simpa [conjChar_conjChar] using this),
            Finset.mem_univ _⟩)
          (fun a _ b _ hab => by
            have := congrArg conjChar hab
            simpa [conjChar_conjChar] using this)
          (fun ψ hψ => ⟨conjChar ψ,
            Finset.mem_erase.mpr ⟨fun heq =>
              (Finset.mem_erase.mp hψ).1 (by
                have := congrArg conjChar heq
                simpa [conjChar_conjChar] using this),
              Finset.mem_univ _⟩,
            conjChar_conjChar ψ⟩)
          (fun ψ _ => by
            have hGs : starRingEnd ℂ (G (conjChar φ) (conjChar ψ)) = G φ ψ := by
              change star (GS X N₀ H η τ (conjChar φ) (conjChar ψ)) = GS X N₀ H η τ φ ψ
              rw [GS_conjChar, star_star]
            rw [hGs])
      rw [hsum_eq]
    have hJe : J v = v := ContractingWith.fixedPoint_unique hT hJv
    intro φ
    have hJφ : v (conjChar φ) = star (v φ) := by
      have := congrArg star (congrFun hJe φ)
      simpa [J] using this
    have hWstar : star (1 / (W : ℂ)) = 1 / (W : ℂ) := by
      change starRingEnd ℂ (1 / (W : ℂ)) = _
      rw [← Complex.ofReal_one, ← Complex.ofReal_div, Complex.conj_ofReal]
    dsimp only
    rw [hJφ, star_mul, hWstar, mul_comm]

def corrG (X N₀ H : ℕ) (η : Fin (cellR N₀ H + 1) → Bool)
    (τ : Fin (cellR N₀ H + 2) → Bool) (c : PrimChar H → ℂ) (n : ℕ) : ℝ :=
  if n ∈ selectedSet η τ then wWeight X n * (∑ ψ : PrimChar H, c ψ * star (evalChar ψ n)).re else 0

theorem corrG_sum_real {H : ℕ} {c : PrimChar H → ℂ}
    (hc : ∀ φ : PrimChar H, c (conjChar φ) = star (c φ)) (n : ℕ) :
    ((∑ ψ : PrimChar H, c ψ * star (evalChar ψ n)).re : ℂ) =
      ∑ ψ : PrimChar H, c ψ * star (evalChar ψ n) := by
  rw [← Complex.conj_eq_iff_re, map_sum]
  let eConj : PrimChar H ≃ PrimChar H :=
    { toFun := conjChar, invFun := conjChar, left_inv := conjChar_conjChar, right_inv := conjChar_conjChar }
  conv_rhs => rw [← Fintype.sum_equiv eConj _ (fun ψ => c ψ * star (evalChar ψ n)) (fun _ => rfl)]
  refine Finset.sum_congr rfl (fun ψ _ => ?_)
  dsimp [eConj]
  rw [map_mul, hc ψ, evalChar_conjChar]
  change starRingEnd ℂ (c ψ) * starRingEnd ℂ (starRingEnd ℂ (evalChar ψ n)) =
    star (c ψ) * star (star (evalChar ψ n))
  rfl

theorem corrG_abs_le (X N₀ H : ℕ) (η : Fin (cellR N₀ H + 1) → Bool)
    (τ : Fin (cellR N₀ H + 2) → Bool) (c : PrimChar H → ℂ) (n : ℕ) :
    |corrG X N₀ H η τ c n| ≤ (∑ ψ : PrimChar H, ‖c ψ‖) * wWeight X n := by
  unfold corrG
  split_ifs
  · rw [abs_mul, abs_of_nonneg (wWeight_nonneg X n), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (wWeight_nonneg X n)
    calc |(∑ ψ : PrimChar H, c ψ * star (evalChar ψ n)).re|
        ≤ ‖∑ ψ : PrimChar H, c ψ * star (evalChar ψ n)‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ ψ : PrimChar H, ‖c ψ * star (evalChar ψ n)‖ := norm_sum_le _ _
      _ ≤ ∑ ψ : PrimChar H, ‖c ψ‖ := by
          refine Finset.sum_le_sum (fun ψ _ => ?_)
          rw [norm_mul, norm_star_complex]
          exact mul_le_of_le_one_right (norm_nonneg _) (norm_evalChar_le_one ψ n)
  · rw [abs_zero]
    exact mul_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (wWeight_nonneg X n)

theorem Z0_add_corrG_ortho {X N₀ H : ℕ} (hEven : Even N₀) (hNX : N₀ ≤ X) (h8W : 8 * cellW H ≤ N₀)
    (ε : ℝ) (η : Fin (cellR N₀ H + 1) → Bool) (τ : Fin (cellR N₀ H + 2) → Bool)
    {c : PrimChar H → ℂ} (hc : ∀ φ : PrimChar H, c (conjChar φ) = star (c φ))
    (horth : ∀ φ : PrimChar H, bVec X N₀ H ε η τ φ + ∑ ψ : PrimChar H, GS X N₀ H η τ φ ψ * c ψ = 0)
    (φ : PrimChar H) :
    ∑ n ∈ Finset.range (X + 1),
      (((Z0 X N₀ H ε η τ n + corrG X N₀ H η τ c n) - wWeight X n : ℝ) : ℂ) * evalChar φ n = 0 := by
  have hsub : selectedSet η τ ⊆ Finset.range (X + 1) :=
    (selectedSet_subset η τ).trans (activeSet_range_sub hEven hNX h8W)
  have hsplit :
      (∑ n ∈ Finset.range (X + 1),
        (((Z0 X N₀ H ε η τ n + corrG X N₀ H η τ c n) - wWeight X n : ℝ) : ℂ) * evalChar φ n) =
        bVec X N₀ H ε η τ φ +
          ∑ n ∈ Finset.range (X + 1), (corrG X N₀ H η τ c n : ℂ) * evalChar φ n := by
    unfold bVec
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    push_cast; ring
  have hcorr_sum :
      (∑ n ∈ Finset.range (X + 1), (corrG X N₀ H η τ c n : ℂ) * evalChar φ n) =
        ∑ ψ : PrimChar H, GS X N₀ H η τ φ ψ * c ψ := by
    rw [← Finset.sum_subset hsub (fun n _ hn => by simp [corrG, hn])]
    have hterm : ∀ n ∈ selectedSet η τ, (corrG X N₀ H η τ c n : ℂ) * evalChar φ n =
        ∑ ψ : PrimChar H, ((wWeight X n : ℂ) * evalChar φ n * star (evalChar ψ n)) * c ψ := by
      intro n hn
      simp only [corrG, hn, ↓reduceIte, Complex.ofReal_mul]
      rw [corrG_sum_real hc n, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun ψ _ => by ring)
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun ψ _ => ?_)
    unfold GS
    rw [Finset.sum_mul]
  rw [hsplit, hcorr_sum]
  exact horth φ

theorem fourierSum_corrG_decomp {X N₀ H : ℕ} (hEven : Even N₀) (hNX : N₀ ≤ X)
    (h8W : 8 * cellW H ≤ N₀) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    (η : Fin (cellR N₀ H + 1) → Bool) (τ : Fin (cellR N₀ H + 2) → Bool)
    (hW0 : 0 < W0 X N₀ H) (hWS : 0 < WS X N₀ H η τ)
    {c : PrimChar H → ℂ} (hc : ∀ φ : PrimChar H, c (conjChar φ) = star (c φ)) (a : ℝ) :
    fourierSum X (corrG X N₀ H η τ c) a =
      -((p0 ε * W0 X N₀ H / WS X N₀ H η τ : ℝ) : ℂ) *
          (∑ n ∈ activeSet N₀ H, ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * fA X N₀ H a n) +
      ((p0 ε / WS X N₀ H η τ : ℝ) : ℂ) *
          (∑ ψ : PrimChar H, (∑ n ∈ gapSet' X N₀ H, (wWeight X n : ℂ) * evalChar ψ n) *
            T0 X N₀ H a ψ) +
      ((p0 ε / WS X N₀ H η τ : ℝ) : ℂ) *
          (∑ ψ : PrimChar H, ((WS X N₀ H η τ : ℂ) * c ψ - (-bVec X N₀ H ε η τ ψ)) *
            T0 X N₀ H a ψ) +
      (p0 ε : ℂ) * (∑ ψ : PrimChar H, c ψ *
          ∑ n ∈ activeSet N₀ H, ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) *
            star (evalChar ψ n) * ePhase (a * (n : ℝ))) := by
  have hsub : selectedSet η τ ⊆ Finset.range (X + 1) :=
    (selectedSet_subset η τ).trans (activeSet_range_sub hEven hNX h8W)
  have hWC : (WS X N₀ H η τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hWS.ne'
  have hW0C : (W0 X N₀ H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hW0.ne'
  have hF0 :
      fourierSum X (corrG X N₀ H η τ c) a =
        ∑ ψ : PrimChar H, c ψ *
          ∑ n ∈ selectedSet η τ, (wWeight X n : ℂ) * (star (evalChar ψ n) * ePhase (a * (n : ℝ))) := by
    unfold fourierSum
    rw [← Finset.sum_subset hsub (fun n _ hn => by simp [corrG, hn])]
    have hterm : ∀ n ∈ selectedSet η τ, (corrG X N₀ H η τ c n : ℂ) * ePhase (a * (n : ℝ)) =
        ∑ ψ : PrimChar H, c ψ * ((wWeight X n : ℂ) * (star (evalChar ψ n) * ePhase (a * (n : ℝ)))) := by
      intro n hn
      simp only [corrG, hn, ↓reduceIte, Complex.ofReal_mul]
      rw [corrG_sum_real hc n, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun ψ _ => by ring)
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun ψ _ => ?_)
    rw [Finset.mul_sum]
  have hsel : ∀ ψ : PrimChar H,
      (∑ n ∈ selectedSet η τ, (wWeight X n : ℂ) * (star (evalChar ψ n) * ePhase (a * (n : ℝ)))) =
        (p0 ε : ℂ) * T0 X N₀ H a ψ + (p0 ε : ℂ) * ∑ n ∈ activeSet N₀ H,
          ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * star (evalChar ψ n) * ePhase (a * (n : ℝ)) := by
    intro ψ
    have hs := selectedSet_sum_eq_p0_mul_active (X := X) hEven h0 h1 η τ
      (fun n => star (evalChar ψ n) * ePhase (a * (n : ℝ)))
    rw [hs]
    congr 1
    · unfold T0; congr 1; refine Finset.sum_congr rfl (fun _ _ => by ring)
    · congr 1; refine Finset.sum_congr rfl (fun _ _ => by ring)
  have hsplit_c :
      (p0 ε : ℂ) * (∑ ψ : PrimChar H, c ψ * T0 X N₀ H a ψ) =
        ((p0 ε / WS X N₀ H η τ : ℝ) : ℂ) * (∑ ψ : PrimChar H, (-bVec X N₀ H ε η τ ψ) * T0 X N₀ H a ψ) +
        ((p0 ε / WS X N₀ H η τ : ℝ) : ℂ) *
          (∑ ψ : PrimChar H, ((WS X N₀ H η τ : ℂ) * c ψ - (-bVec X N₀ H ε η τ ψ)) * T0 X N₀ H a ψ) := by
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ψ _ => ?_)
    push_cast
    field_simp [hWC]
    ring
  have hb_sub : ∀ ψ : PrimChar H, -bVec X N₀ H ε η τ ψ =
      -(∑ n ∈ activeSet N₀ H, ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * evalChar ψ n) +
        ∑ n ∈ gapSet' X N₀ H, (wWeight X n : ℂ) * evalChar ψ n := by
    intro ψ
    unfold bVec
    rw [range_Z0_sub_wWeight_eq_active_sub_gap hEven hNX h8W ε η τ (evalChar ψ)]
    ring
  have hterm12 :
      ((p0 ε / WS X N₀ H η τ : ℝ) : ℂ) * (∑ ψ : PrimChar H, (-bVec X N₀ H ε η τ ψ) * T0 X N₀ H a ψ) =
        -((p0 ε * W0 X N₀ H / WS X N₀ H η τ : ℝ) : ℂ) *
            (∑ n ∈ activeSet N₀ H, ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * fA X N₀ H a n) +
        ((p0 ε / WS X N₀ H η τ : ℝ) : ℂ) *
            (∑ ψ : PrimChar H, (∑ n ∈ gapSet' X N₀ H, (wWeight X n : ℂ) * evalChar ψ n) *
              T0 X N₀ H a ψ) := by
    have hsplit_b :
        (∑ ψ : PrimChar H, (-bVec X N₀ H ε η τ ψ) * T0 X N₀ H a ψ) =
          -(∑ ψ : PrimChar H, (∑ n ∈ activeSet N₀ H,
              ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * evalChar ψ n) * T0 X N₀ H a ψ) +
          ∑ ψ : PrimChar H, (∑ n ∈ gapSet' X N₀ H, (wWeight X n : ℂ) * evalChar ψ n) * T0 X N₀ H a ψ := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun ψ _ => ?_)
      rw [hb_sub ψ, add_mul, neg_mul]
    have hact_fA :
        (∑ ψ : PrimChar H, (∑ n ∈ activeSet N₀ H,
            ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * evalChar ψ n) * T0 X N₀ H a ψ) =
          (W0 X N₀ H : ℂ) *
            ∑ n ∈ activeSet N₀ H, ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * fA X N₀ H a n := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      have hsum_ψ :
          (∑ ψ : PrimChar H, ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * evalChar ψ n * T0 X N₀ H a ψ) =
            (W0 X N₀ H : ℂ) * (((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * fA X N₀ H a n) := by
        unfold fA
        have hW : (W0 X N₀ H : ℂ) * (1 / (W0 X N₀ H : ℂ)) = 1 := by field_simp [hW0C]
        calc (∑ ψ : PrimChar H, ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * evalChar ψ n * T0 X N₀ H a ψ)
            = ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) *
                ∑ ψ : PrimChar H, T0 X N₀ H a ψ * evalChar ψ n := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun ψ _ => by ring)
          _ = ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) *
                (((W0 X N₀ H : ℂ) * (1 / (W0 X N₀ H : ℂ))) * ∑ ψ : PrimChar H, T0 X N₀ H a ψ * evalChar ψ n) := by
              rw [hW, one_mul]
          _ = (W0 X N₀ H : ℂ) * (((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) *
                (1 / (W0 X N₀ H : ℂ) * ∑ ψ : PrimChar H, T0 X N₀ H a ψ * evalChar ψ n)) := by
              ring
      exact hsum_ψ
    rw [hsplit_b, hact_fA, mul_add]
    push_cast
    ring
  rw [hF0]
  have hF1 :
      (∑ ψ : PrimChar H, c ψ * ∑ n ∈ selectedSet η τ,
          (wWeight X n : ℂ) * (star (evalChar ψ n) * ePhase (a * (n : ℝ)))) =
        (p0 ε : ℂ) * (∑ ψ : PrimChar H, c ψ * T0 X N₀ H a ψ) +
        (p0 ε : ℂ) * (∑ ψ : PrimChar H, c ψ *
          ∑ n ∈ activeSet N₀ H, ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) *
            star (evalChar ψ n) * ePhase (a * (n : ℝ))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun ψ _ => ?_)
    rw [hsel ψ]
    ring
  rw [hF1, hsplit_c, hterm12]

/-! ### Section 7: Asymptotic thresholds, Fourier net step, and main assembly -/

theorem exists_nat_mul_log_pow_le_rpow (A : ℝ) (k : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → A * (Real.log (n : ℝ)) ^ k ≤ (n : ℝ) ^ α := by
  let Apos : ℝ := max A 1
  have hA1 : 1 ≤ Apos := le_max_right A 1
  have hA_le : A ≤ Apos := le_max_left A 1
  rcases k with _ | k
  · obtain ⟨B, hB⟩ :=
      Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp (tendsto_rpow_atTop hα) Apos)
    refine ⟨max 1 ⌈B⌉₊, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hBn : B ≤ (n : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
    have hr := hB (n : ℝ) hBn
    simpa only [pow_zero, mul_one] using hA_le.trans hr
  · let m : ℕ := k + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.succ_pos k
    let δ : ℝ := (1 / (Apos + 1)) ^ ((1 : ℝ) / (m : ℝ))
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
    have hlo := (isLittleO_log_rpow_atTop (show 0 < α / (m : ℝ) by positivity)).bound hδ_pos
    obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp hlo
    refine ⟨max 1 ⌈B⌉₊, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hnx1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hnx_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hBn : B ≤ (n : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnx1
    have hrpow_nn : 0 ≤ (n : ℝ) ^ (α / (m : ℝ)) := Real.rpow_nonneg hnx_pos.le _
    have hbound : Real.log (n : ℝ) ≤ δ * (n : ℝ) ^ (α / (m : ℝ)) := by
      have hb := hB (n : ℝ) hBn
      rwa [Real.norm_eq_abs, abs_of_nonneg hlog_nn, Real.norm_eq_abs, abs_of_nonneg hrpow_nn] at hb
    have hpow : (Real.log (n : ℝ)) ^ m ≤ (δ * (n : ℝ) ^ (α / (m : ℝ))) ^ m :=
      pow_le_pow_left₀ hlog_nn hbound m
    have hδm : δ ^ m = 1 / (Apos + 1) := by
      dsimp [δ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hmul : (1 / (m : ℝ)) * (m : ℝ) = 1 := by field_simp [hm_pos.ne']
      rw [hmul, Real.rpow_one]
    have hnxm : ((n : ℝ) ^ (α / (m : ℝ))) ^ m = (n : ℝ) ^ α := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnx_pos.le]
      have hmul : (α / (m : ℝ)) * (m : ℝ) = α := by field_simp [hm_pos.ne']
      rw [hmul]
    rw [mul_pow, hδm, hnxm] at hpow
    have hlogm_nn : 0 ≤ (Real.log (n : ℝ)) ^ m := pow_nonneg hlog_nn m
    have hstep1 : A * (Real.log (n : ℝ)) ^ m ≤ Apos * (Real.log (n : ℝ)) ^ m :=
      mul_le_mul_of_nonneg_right hA_le hlogm_nn
    have hstep2 : Apos * (Real.log (n : ℝ)) ^ m ≤ Apos * (1 / (Apos + 1) * (n : ℝ) ^ α) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    have hstep3 : Apos * (1 / (Apos + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith only [hA1]
    have hstep4 : Apos * (1 / (Apos + 1) * (n : ℝ) ^ α) ≤ (n : ℝ) ^ α := by
      calc Apos * (1 / (Apos + 1) * (n : ℝ) ^ α)
          = (Apos * (1 / (Apos + 1))) * (n : ℝ) ^ α := by ring
        _ ≤ 1 * (n : ℝ) ^ α := mul_le_mul_of_nonneg_right hstep3 (Real.rpow_nonneg hnx_pos.le _)
        _ = (n : ℝ) ^ α := one_mul _
    exact hstep1.trans (hstep2.trans hstep4)

theorem fourierSum_net_lip {X : ℕ} (hX : 100 ≤ X) {Z : ℕ → ℝ}
    (hZ : ∀ n, 0 ≤ Z n ∧ Z n ≤ 3 * wWeight X n) (a : ℝ) :
    ∃ j : Fin (X ^ 3),
      ‖(fourierSum X Z a - fourierSum X (wWeight X) a) -
        (fourierSum X Z ((j.val : ℝ) / ((X ^ 3 : ℕ) : ℝ)) -
          fourierSum X (wWeight X) ((j.val : ℝ) / ((X ^ 3 : ℕ) : ℝ)))‖ ≤ 40 := by
  have hXpos : 0 < X ^ 3 := pow_pos (by omega) 3
  have hX3_pos : (0 : ℝ) < ((X ^ 3 : ℕ) : ℝ) := by exact_mod_cast hXpos
  have ha0 : 0 ≤ Int.fract a := Int.fract_nonneg a
  have ha1 : Int.fract a < 1 := Int.fract_lt_one a
  let j_nat : ℕ := ⌊Int.fract a * ((X ^ 3 : ℕ) : ℝ)⌋₊
  have hj_lt : j_nat < X ^ 3 := by
    rw [Nat.floor_lt (by positivity)]
    have : Int.fract a * ((X ^ 3 : ℕ) : ℝ) < 1 * ((X ^ 3 : ℕ) : ℝ) :=
      mul_lt_mul_of_pos_right ha1 hX3_pos
    linarith only [this]
  let j : Fin (X ^ 3) := ⟨j_nat, hj_lt⟩
  let a_j : ℝ := (j.val : ℝ) / ((X ^ 3 : ℕ) : ℝ)
  have hdist : |Int.fract a - a_j| ≤ 1 / ((X ^ 3 : ℕ) : ℝ) := by
    have hfl : (j_nat : ℝ) ≤ Int.fract a * ((X ^ 3 : ℕ) : ℝ) := Nat.floor_le (by positivity)
    have hce : Int.fract a * ((X ^ 3 : ℕ) : ℝ) < (j_nat : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlo : a_j ≤ Int.fract a := by
      dsimp [a_j, j]; exact (div_le_iff₀ hX3_pos).mpr hfl
    have hhi : Int.fract a - a_j ≤ 1 / ((X ^ 3 : ℕ) : ℝ) := by
      dsimp [a_j, j]
      have h1 : Int.fract a ≤ ((j_nat : ℝ) + 1) / ((X ^ 3 : ℕ) : ℝ) :=
        (le_div_iff₀ hX3_pos).mpr hce.le
      have hsplit : ((j_nat : ℝ) + 1) / ((X ^ 3 : ℕ) : ℝ) =
          (j_nat : ℝ) / ((X ^ 3 : ℕ) : ℝ) + 1 / ((X ^ 3 : ℕ) : ℝ) := by ring
      linarith only [h1, hsplit]
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    exact hhi
  refine ⟨j, ?_⟩
  have heq :
      (fourierSum X Z a - fourierSum X (wWeight X) a) -
        (fourierSum X Z a_j - fourierSum X (wWeight X) a_j) =
      ∑ n ∈ Finset.range (X + 1),
        ((Z n - wWeight X n : ℝ) : ℂ) * (ePhase (Int.fract a * (n : ℝ)) - ePhase (a_j * (n : ℝ))) := by
    unfold fourierSum
    simp_rw [← Finset.sum_sub_distrib, ← sub_mul]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [ePhase_fract a n]
    push_cast
    ring
  rw [heq]
  calc ‖∑ n ∈ Finset.range (X + 1),
          ((Z n - wWeight X n : ℝ) : ℂ) * (ePhase (Int.fract a * (n : ℝ)) - ePhase (a_j * (n : ℝ)))‖
      ≤ ∑ n ∈ Finset.range (X + 1),
          ‖((Z n - wWeight X n : ℝ) : ℂ) * (ePhase (Int.fract a * (n : ℝ)) - ePhase (a_j * (n : ℝ)))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range (X + 1), (3 * wWeight X n) * (8 * (X : ℝ) / ((X ^ 3 : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum (fun n hn => ?_)
        have hnX : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        have hZw : |Z n - wWeight X n| ≤ 3 * wWeight X n := by
          have hw := wWeight_nonneg X n
          have hzn := hZ n
          rw [abs_le]
          constructor <;> linarith only [hw, hzn.1, hzn.2]
        have hph : ‖ePhase (Int.fract a * (n : ℝ)) - ePhase (a_j * (n : ℝ))‖ ≤
            8 * (X : ℝ) / ((X ^ 3 : ℕ) : ℝ) := by
          have h1 := norm_ePhase_sub_le (Int.fract a * (n : ℝ)) (a_j * (n : ℝ))
          have h2 : |Int.fract a * (n : ℝ) - a_j * (n : ℝ)| = |Int.fract a - a_j| * (n : ℝ) := by
            have hn_abs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
            rw [← sub_mul, abs_mul, hn_abs]
          have h3 : 2 * Real.pi * (|Int.fract a - a_j| * (n : ℝ)) ≤
              8 * ((1 / ((X ^ 3 : ℕ) : ℝ)) * (X : ℝ)) := by
            have hpi : 2 * Real.pi ≤ 8 := by linarith only [Real.pi_lt_four]
            have hm := mul_le_mul hdist hnX (Nat.cast_nonneg n) (by positivity)
            exact mul_le_mul hpi hm (by positivity) (by positivity)
          exact h1.trans (by rw [h2]; exact h3.trans_eq (by ring))
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul hZw hph (norm_nonneg _) (mul_nonneg (by norm_num) (wWeight_nonneg X n))
    _ = (3 * (8 * (X : ℝ) / ((X ^ 3 : ℕ) : ℝ))) * ∑ n ∈ Finset.range (X + 1), wWeight X n := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ (3 * (8 * (X : ℝ) / ((X ^ 3 : ℕ) : ℝ))) * (2 * (X : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (sum_wWeight_le_two_mul X) (by positivity)
    _ ≤ 40 := by
        have hXR : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
        have hXposR : (0 : ℝ) < (X : ℝ) := by linarith only [hXR]
        have heq_bd : (3 * (8 * (X : ℝ) / ((X ^ 3 : ℕ) : ℝ))) * (2 * (X : ℝ)) = 48 / (X : ℝ) := by
          push_cast; field_simp [hXposR.ne']; ring
        rw [heq_bd, div_le_iff₀ hXposR]
        linarith only [hXR]

theorem exists_X0_thresholds (C_grh : ℝ) (_hC : 0 < C_grh) :
    ∃ X₀ : ℕ, 100 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      100 ≤ (X : ℝ) ^ (1 / 10 : ℝ) ∧
      32 ≤ (X : ℝ) ^ (9 / 10 : ℝ) ∧
      2 ≤ (X : ℝ) ^ (4 / 5 : ℝ) ∧
      4 * C_grh * (Real.log (X : ℝ)) ^ 2 ≤ (1 / 10) * (X : ℝ) ^ (1 / 2 : ℝ) ∧
      26 * Real.log (X : ℝ) ≤ (1 / 10) * (X : ℝ) ^ (9 / 10 : ℝ) ∧
      2000 * (Real.log (X : ℝ)) ^ 2 ≤ (1 / 10) * (X : ℝ) ^ (17 / 40 : ℝ) ∧
      (5 * C_grh + 1015) * (Real.log (X : ℝ)) ^ 2 ≤ (1 / 50) * (X : ℝ) ^ (9 / 40 : ℝ) ∧
      202500 * (Real.log (X : ℝ)) ^ 2 ≤ (X : ℝ) ^ (7 / 40 : ℝ) ∧
      2500 * (5 * C_grh + 1015) * (Real.log (X : ℝ)) ^ 3 ≤ (X : ℝ) ^ (5 / 40 : ℝ) := by
  obtain ⟨N1, hN1⟩ := exists_nat_mul_log_pow_le_rpow 100 0 (show (0 : ℝ) < 1 / 10 by norm_num)
  obtain ⟨N2, hN2⟩ := exists_nat_mul_log_pow_le_rpow 32 0 (show (0 : ℝ) < 9 / 10 by norm_num)
  obtain ⟨N3, hN3⟩ := exists_nat_mul_log_pow_le_rpow 2 0 (show (0 : ℝ) < 4 / 5 by norm_num)
  obtain ⟨N4, hN4⟩ := exists_nat_mul_log_pow_le_rpow (40 * C_grh) 2 (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨N5, hN5⟩ := exists_nat_mul_log_pow_le_rpow 260 1 (show (0 : ℝ) < 9 / 10 by norm_num)
  obtain ⟨N6, hN6⟩ := exists_nat_mul_log_pow_le_rpow 20000 2 (show (0 : ℝ) < 17 / 40 by norm_num)
  obtain ⟨N7, hN7⟩ := exists_nat_mul_log_pow_le_rpow (50 * (5 * C_grh + 1015)) 2 (show (0 : ℝ) < 9 / 40 by norm_num)
  obtain ⟨N8, hN8⟩ := exists_nat_mul_log_pow_le_rpow 202500 2 (show (0 : ℝ) < 7 / 40 by norm_num)
  obtain ⟨N9, hN9⟩ := exists_nat_mul_log_pow_le_rpow (2500 * (5 * C_grh + 1015)) 3 (show (0 : ℝ) < 5 / 40 by norm_num)
  refine ⟨max 100 (max N1 (max N2 (max N3 (max N4 (max N5 (max N6 (max N7 (max N8 N9)))))))),
    le_max_left _ _, fun X hX => ?_⟩
  have h1 := hN1 X (by omega)
  have h2 := hN2 X (by omega)
  have h3 := hN3 X (by omega)
  have h4 := hN4 X (by omega)
  have h5 := hN5 X (by omega)
  have h6 := hN6 X (by omega)
  have h7 := hN7 X (by omega)
  have h8 := hN8 X (by omega)
  have h9 := hN9 X (by omega)
  simp only [pow_zero, mul_one, pow_one] at h1 h2 h3 h5
  refine ⟨h1, h2, h3, ?_, ?_, ?_, ?_, h8, h9⟩
  · linarith only [h4]
  · linarith only [h5]
  · linarith only [h6]
  · linarith only [h7]

theorem main_Z_cap_null_ap {X N₀ H : ℕ} (hXN : X ≤ 2 * N₀) (hNX : N₀ ≤ X) (hEven : Even N₀)
    (h8W : 8 * cellW H ≤ N₀) {ε : ℝ} (hε0 : 0 < ε) (hε_hi : ε ≤ 1)
    (η : Fin (cellR N₀ H + 1) → Bool) (τ : Fin (cellR N₀ H + 2) → Bool) (c : PrimChar H → ℂ)
    (hc_ortho : ∀ φ : PrimChar H, bVec X N₀ H ε η τ φ + ∑ ψ, GS X N₀ H η τ φ ψ * c ψ = 0)
    (hc_conj : ∀ φ : PrimChar H, c (conjChar φ) = star (c φ))
    (hsum_c_le : ∑ ψ : PrimChar H, ‖c ψ‖ ≤ ε / 2) :
    (∀ n, 0 ≤ (Z0 X N₀ H ε η τ n + corrG X N₀ H η τ c n) ∧
      (Z0 X N₀ H ε η τ n + corrG X N₀ H η τ c n) ≤ (2 + ε) * wWeight X n) ∧
    (∀ p q : ℕ, Even (p + q) → N₀ ≤ p + q + H → p + q ≤ N₀ + H →
      (Z0 X N₀ H ε η τ p + corrG X N₀ H η τ c p) *
        (Z0 X N₀ H ε η τ q + corrG X N₀ H η τ c q) = 0) ∧
    (∀ d : ℕ, 1 ≤ d → d ≤ H → ∀ r : ℕ, r < d → Nat.Coprime r d →
      (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n % d = r),
        (Z0 X N₀ H ε η τ n + corrG X N₀ H η τ c n)) =
      (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n % d = r), wWeight X n)) := by
  let Z : ℕ → ℝ := fun n => Z0 X N₀ H ε η τ n + corrG X N₀ H η τ c n
  refine ⟨?_, ?_, ?_⟩
  · intro n
    have hcorr := (corrG_abs_le X N₀ H η τ c n).trans
      (mul_le_mul_of_nonneg_right hsum_c_le (wWeight_nonneg X n))
    have hcorr_abs := abs_le.mp hcorr
    have hZ0_hi := Z0_le (X := X) hε0 hε_hi η τ n
    constructor
    · by_cases hsel : n ∈ selectedSet η τ
      · have hn_le : ¬ (n ≤ H) := by
          have := (Finset.mem_Icc.mp (activeSet_subset hEven (selectedSet_subset η τ hsel))).1
          omega
        have hn_act : n ∈ activeSet N₀ H := selectedSet_subset η τ hsel
        have hZ0_eq : Z0 X N₀ H ε η τ n = (1 / p0 ε) * wWeight X n := by
          unfold Z0; simp [hn_le, hn_act, hsel]
        have h2p := (inv_p0_bounds hε0 hε_hi).1
        have hw := wWeight_nonneg X n
        have h2w : 2 * wWeight X n ≤ Z0 X N₀ H ε η τ n := by
          rw [hZ0_eq]; exact mul_le_mul_of_nonneg_right h2p hw
        nlinarith only [h2w, hcorr_abs.1, hw, hε_hi]
      · have hcorr0 : corrG X N₀ H η τ c n = 0 := by simp [corrG, hsel]
        rw [hcorr0, add_zero]
        exact Z0_nonneg hε0 hε_hi η τ n
    · linarith only [hZ0_hi, hcorr_abs.2]
  · intro p q _hEvenpq hpq_lo hpq_hi
    by_cases hpX : X < p
    · have hp1 : Z0 X N₀ H ε η τ p = 0 := Z0_eq_zero_of_gt ε η τ hpX
      have hp2 : corrG X N₀ H η τ c p = 0 := by simp [corrG, wWeight_eq_zero_of_gt hpX]
      simp [hp1, hp2]
    · by_cases hqX : X < q
      · have hq1 : Z0 X N₀ H ε η τ q = 0 := Z0_eq_zero_of_gt ε η τ hqX
        have hq2 : corrG X N₀ H η τ c q = 0 := by simp [corrG, wWeight_eq_zero_of_gt hqX]
        simp [hq1, hq2]
      · by_cases hpZ : Z p = 0
        · have hpZ' : Z p = 0 := hpZ
          dsimp [Z] at hpZ'
          simp [hpZ']
        · by_cases hqZ : Z q = 0
          · have hqZ' : Z q = 0 := hqZ
            dsimp [Z] at hqZ'
            simp [hqZ']
          · have hp_loc : p ≤ H ∨ p ∈ selectedSet η τ ∨ N₀ + H < p := by
              by_cases hps : p ∈ selectedSet η τ
              · exact Or.inr (Or.inl hps)
              · have hc0 : corrG X N₀ H η τ c p = 0 := by simp [corrG, hps]
                have hZ0p : Z0 X N₀ H ε η τ p ≠ 0 := by
                  dsimp [Z] at hpZ; rwa [hc0, add_zero] at hpZ
                exact Z0_zero_outside ε η τ hZ0p
            have hq_loc : q ≤ H ∨ q ∈ selectedSet η τ ∨ N₀ + H < q := by
              by_cases hqs : q ∈ selectedSet η τ
              · exact Or.inr (Or.inl hqs)
              · have hc0 : corrG X N₀ H η τ c q = 0 := by simp [corrG, hqs]
                have hZ0q : Z0 X N₀ H ε η τ q ≠ 0 := by
                  dsimp [Z] at hqZ; rwa [hc0, add_zero] at hqZ
                exact Z0_zero_outside ε η τ hZ0q
            exact False.elim (selectedSet_collision_free hEven hXN hNX h8W η τ p q
              hp_loc hq_loc (by omega) (by omega) ⟨hpq_lo, hpq_hi⟩)
  · intro d hd1 hdH r hrd hcop
    have horth := Z0_add_corrG_ortho hEven hNX h8W ε η τ hc_conj hc_ortho
    have hsupp : ∀ n ≤ X, Z n - wWeight X n ≠ 0 → H < n ∧ n.Prime := by
      intro n _hnX hne
      constructor
      · by_contra hle
        have hnH : n ≤ H := by omega
        have hn_act : n ∉ activeSet N₀ H := by
          intro hn
          have := (Finset.mem_Icc.mp (activeSet_subset hEven hn)).1
          omega
        have hn_sel : n ∉ selectedSet η τ := fun h => hn_act (selectedSet_subset η τ h)
        have hZ0_eq : Z0 X N₀ H ε η τ n = wWeight X n := by unfold Z0; simp [hnH]
        have hc0 : corrG X N₀ H η τ c n = 0 := by simp [corrG, hn_sel]
        apply hne
        dsimp [Z]
        linarith only [hZ0_eq, hc0]
      · by_contra hnp
        have hw0 : wWeight X n = 0 := wWeight_eq_zero_of_not_prime hnp
        have hz0 : Z0 X N₀ H ε η τ n = 0 := Z0_eq_zero_of_not_prime ε η τ hnp
        have hc0 : corrG X N₀ H η τ c n = 0 := by simp [corrG, hw0]
        apply hne
        dsimp [Z]
        linarith only [hw0, hz0, hc0]
    have hap := ap_sum_eq_zero_of_primChar_ortho (fun n => Z n - wWeight X n) hsupp horth d hd1 hdH r hrd hcop
    rw [Finset.sum_sub_distrib, sub_eq_zero] at hap
    exact hap

theorem main_Z_fourier_corrG_le {X N₀ H : ℕ} (hNX : N₀ ≤ X) (hEven : Even N₀)
    (h8W : 8 * cellW H ≤ N₀) {ε : ℝ} (hε0 : 0 < ε) (hε_hi : ε ≤ 1)
    {C_grh δ_off : ℝ}
    (hδ_def : δ_off = (5 * C_grh + 1015) * (X : ℝ) ^ (23 / 40 : ℝ) * (Real.log (X : ℝ)) ^ 2)
    (hδ_off_nn : 0 ≤ δ_off) (hXpos : (0 : ℝ) < (X : ℝ)) (hXR1 : (1 : ℝ) ≤ (X : ℝ))
    (hH_le_rpow : (H : ℝ) ≤ (X : ℝ) ^ (1 / 10 : ℝ)) (hW_le_2H : (cellW H : ℝ) ≤ 2 * (H : ℝ))
    (hlog1 : 1 ≤ Real.log (X : ℝ))
    (hT9 : 2500 * (5 * C_grh + 1015) * (Real.log (X : ℝ)) ^ 3 ≤ (X : ℝ) ^ (5 / 40 : ℝ))
    (hW0_pos : 0 < W0 X N₀ H)
    (η : Fin (cellR N₀ H + 1) → Bool) (τ : Fin (cellR N₀ H + 2) → Bool)
    (hWS_lo_p0 : (1 / 2 : ℝ) * (p0 ε * W0 X N₀ H) ≤ WS X N₀ H η τ)
    (hWS_lo : (X : ℝ) / 25 ≤ WS X N₀ H η τ) (hWS_pos : 0 < WS X N₀ H η τ)
    (hConc : ∀ idx : ConcIdx X H,
      ‖∑ n ∈ activeSet N₀ H, ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * concFun X N₀ H idx n‖ ≤
        2000 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2)
    (c : PrimChar H → ℂ)
    (hc_res : ∀ φ : PrimChar H,
      ‖(WS X N₀ H η τ : ℂ) * c φ - (-bVec X N₀ H ε η τ φ)‖ ≤
        2 * (Fintype.card (PrimChar H) : ℝ) * δ_off / WS X N₀ H η τ * ‖bVec X N₀ H ε η τ‖)
    (hc_conj : ∀ φ : PrimChar H, c (conjChar φ) = star (c φ))
    (hbVec_norm : ‖bVec X N₀ H ε η τ‖ ≤
      2025 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2)
    (hsum_c_le : ∑ ψ : PrimChar H, ‖c ψ‖ ≤ ε / 2)
    (j : Fin (X ^ 3))
    (hsum_T0_l1 : ∑ ψ : PrimChar H, ‖T0 X N₀ H ((j.val : ℝ) / ((X ^ 3 : ℕ) : ℝ)) ψ‖ ≤
      4 * (H : ℝ) * (X : ℝ) * Real.log (X : ℝ)) :
    ‖fourierSum X (corrG X N₀ H η τ c) ((j.val : ℝ) / ((X ^ 3 : ℕ) : ℝ))‖ ≤
      (4000 + 1200 + 2025 + 500) * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2 := by
  let a_j : ℝ := (j.val : ℝ) / ((X ^ 3 : ℕ) : ℝ)
  rw [fourierSum_corrG_decomp hEven hNX h8W hε0 hε_hi η τ hW0_pos hWS_pos hc_conj a_j]
  have hp0_hi := (p0_bounds hε0 hε_hi).2
  have hp0_pos := (p0_bounds hε0 hε_hi).1
  have hratio : p0 ε * W0 X N₀ H / WS X N₀ H η τ ≤ 2 := by
    rw [div_le_iff₀ hWS_pos]; linarith only [hWS_lo_p0]
  have hratio_div : p0 ε / WS X N₀ H η τ ≤ 25 / (2 * (X : ℝ)) := by
    have h1 : p0 ε / WS X N₀ H η τ ≤ (1 / 2 : ℝ) / ((X : ℝ) / 25) :=
      (div_le_div_of_nonneg_right hp0_hi hWS_pos.le).trans
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) hWS_lo)
    linarith only [h1, show (1 / 2 : ℝ) / ((X : ℝ) / 25) = 25 / (2 * (X : ℝ)) by ring]
  have hTerm1 : ‖-((p0 ε * W0 X N₀ H / WS X N₀ H η τ : ℝ) : ℂ) *
      ∑ n ∈ activeSet N₀ H, ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * fA X N₀ H a_j n‖ ≤
      4000 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2 := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have hconc_fA := hConc (Sum.inr (Sum.inl j))
    have hfA_eq : concFun X N₀ H (Sum.inr (Sum.inl j)) = fA X N₀ H a_j := rfl
    rw [← hfA_eq]
    exact mul_le_mul hratio hconc_fA (norm_nonneg _) (by positivity) |>.trans_eq (by ring)
  have hTerm2 : ‖((p0 ε / WS X N₀ H η τ : ℝ) : ℂ) *
      ∑ ψ : PrimChar H, (∑ n ∈ gapSet' X N₀ H, (wWeight X n : ℂ) * evalChar ψ n) *
        T0 X N₀ H a_j ψ‖ ≤
      1200 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hgap_psi : ∀ ψ : PrimChar H, ‖∑ n ∈ gapSet' X N₀ H, (wWeight X n : ℂ) * evalChar ψ n‖ ≤
        24 * (H : ℝ) * Real.log (X : ℝ) := by
      intro ψ
      calc ‖∑ n ∈ gapSet' X N₀ H, (wWeight X n : ℂ) * evalChar ψ n‖
          ≤ ∑ n ∈ gapSet' X N₀ H, ‖(wWeight X n : ℂ) * evalChar ψ n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ gapSet' X N₀ H, Real.log (X : ℝ) := by
            refine Finset.sum_le_sum (fun n _ => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wWeight_nonneg X n)]
            exact (mul_le_of_le_one_right (wWeight_nonneg X n) (norm_evalChar_le_one ψ n)).trans
              (wWeight_le_log X n)
        _ = ((gapSet' X N₀ H).card : ℝ) * Real.log (X : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 12 * (cellW H : ℝ) * Real.log (X : ℝ) := by
            have hc : ((gapSet' X N₀ H).card : ℝ) ≤ 12 * (cellW H : ℝ) := by
              exact_mod_cast gapSet'_card_le hEven h8W
            exact mul_le_mul_of_nonneg_right hc (by positivity)
        _ ≤ 24 * (H : ℝ) * Real.log (X : ℝ) := by
            have hm := mul_le_mul_of_nonneg_right (by linarith only [hW_le_2H] :
              12 * (cellW H : ℝ) ≤ 24 * (H : ℝ)) (by positivity : 0 ≤ Real.log (X : ℝ))
            linarith only [hm]
    have hsum_bd : ‖∑ ψ : PrimChar H,
        (∑ n ∈ gapSet' X N₀ H, (wWeight X n : ℂ) * evalChar ψ n) * T0 X N₀ H a_j ψ‖ ≤
        96 * (H : ℝ) ^ 2 * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
      calc ‖∑ ψ : PrimChar H,
            (∑ n ∈ gapSet' X N₀ H, (wWeight X n : ℂ) * evalChar ψ n) * T0 X N₀ H a_j ψ‖
          ≤ ∑ ψ : PrimChar H, ‖∑ n ∈ gapSet' X N₀ H, (wWeight X n : ℂ) * evalChar ψ n‖ *
              ‖T0 X N₀ H a_j ψ‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun ψ _ => ?_))
            rw [norm_mul]
        _ ≤ ∑ ψ : PrimChar H, (24 * (H : ℝ) * Real.log (X : ℝ)) * ‖T0 X N₀ H a_j ψ‖ :=
            Finset.sum_le_sum (fun ψ _ => mul_le_mul_of_nonneg_right (hgap_psi ψ) (norm_nonneg _))
        _ = (24 * (H : ℝ) * Real.log (X : ℝ)) * ∑ ψ : PrimChar H, ‖T0 X N₀ H a_j ψ‖ := by
            rw [← Finset.mul_sum]
        _ ≤ (24 * (H : ℝ) * Real.log (X : ℝ)) * (4 * (H : ℝ) * (X : ℝ) * Real.log (X : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_T0_l1 (by positivity)
        _ = 96 * (H : ℝ) ^ 2 * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by ring
    have hH2_sqrt : (H : ℝ) ^ 2 ≤ Real.sqrt ((X : ℝ) * (H : ℝ) / ε) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hH3_X : (H : ℝ) ^ 3 ≤ (X : ℝ) := by
        have h1 : (H : ℝ) ^ 3 ≤ ((X : ℝ) ^ (1 / 10 : ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg H) hH_le_rpow 3
        have h2 : ((X : ℝ) ^ (1 / 10 : ℝ)) ^ 3 = (X : ℝ) ^ (3 / 10 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
        have h3 : (X : ℝ) ^ (3 / 10 : ℝ) ≤ (X : ℝ) := by
          conv_rhs => rw [← Real.rpow_one (X : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hXR1 (by norm_num)
        exact h1.trans (h2.trans_le h3)
      have hH4 : ((H : ℝ) ^ 2) ^ 2 = (H : ℝ) ^ 3 * (H : ℝ) := by ring
      have h4 : ((H : ℝ) ^ 2) ^ 2 ≤ (X : ℝ) * (H : ℝ) := by
        rw [hH4]; exact mul_le_mul_of_nonneg_right hH3_X (Nat.cast_nonneg H)
      exact h4.trans (le_div_self (by positivity) hε0 hε_hi)
    calc (p0 ε / WS X N₀ H η τ) *
          ‖∑ ψ : PrimChar H, (∑ n ∈ gapSet' X N₀ H, (wWeight X n : ℂ) * evalChar ψ n) *
            T0 X N₀ H a_j ψ‖
        ≤ (25 / (2 * (X : ℝ))) * (96 * (H : ℝ) ^ 2 * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) :=
          mul_le_mul hratio_div hsum_bd (norm_nonneg _) (by positivity)
      _ = 1200 * (H : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 2 := by
          field_simp [hXpos.ne']; ring
      _ ≤ 1200 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2 := by
          have hm : 1200 * (H : ℝ) ^ 2 ≤ 1200 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) :=
            mul_le_mul_of_nonneg_left hH2_sqrt (by norm_num)
          exact mul_le_mul_of_nonneg_right hm (sq_nonneg (Real.log (X : ℝ)))
  have hTerm3 : ‖((p0 ε / WS X N₀ H η τ : ℝ) : ℂ) *
      ∑ ψ : PrimChar H, ((WS X N₀ H η τ : ℂ) * c ψ - (-bVec X N₀ H ε η τ ψ)) *
        T0 X N₀ H a_j ψ‖ ≤
      2025 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hres_factor :
        (p0 ε / WS X N₀ H η τ) * (2 * (Fintype.card (PrimChar H) : ℝ) * δ_off / WS X N₀ H η τ) *
          (4 * (H : ℝ) * (X : ℝ) * Real.log (X : ℝ)) ≤ 1 := by
      have hM_le : (Fintype.card (PrimChar H) : ℝ) ≤ (H : ℝ) ^ 2 := by
        exact_mod_cast card_primChar_le H
      have h1 : 2 * (Fintype.card (PrimChar H) : ℝ) * δ_off / WS X N₀ H η τ ≤
          2 * (H : ℝ) ^ 2 * δ_off / ((X : ℝ) / 25) := by
        have hnum : 2 * (Fintype.card (PrimChar H) : ℝ) * δ_off ≤ 2 * (H : ℝ) ^ 2 * δ_off := by
          have := mul_le_mul_of_nonneg_right hM_le hδ_off_nn
          linarith only [this]
        exact (div_le_div_of_nonneg_right hnum hWS_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hWS_lo)
      have h2 : (p0 ε / WS X N₀ H η τ) * (2 * (Fintype.card (PrimChar H) : ℝ) * δ_off / WS X N₀ H η τ) *
          (4 * (H : ℝ) * (X : ℝ) * Real.log (X : ℝ)) ≤
          (25 / (2 * (X : ℝ))) * (2 * (H : ℝ) ^ 2 * δ_off / ((X : ℝ) / 25)) *
            (4 * (H : ℝ) * (X : ℝ) * Real.log (X : ℝ)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul hratio_div h1 (by positivity) (by positivity))
          (by positivity)
      have hsimp :
          (25 / (2 * (X : ℝ))) * (2 * (H : ℝ) ^ 2 * δ_off / ((X : ℝ) / 25)) *
            (4 * (H : ℝ) * (X : ℝ) * Real.log (X : ℝ)) =
            2500 * (H : ℝ) ^ 3 * δ_off * Real.log (X : ℝ) / (X : ℝ) := by
        field_simp [hXpos.ne']; ring
      have hH3_rpow : (H : ℝ) ^ 3 ≤ (X : ℝ) ^ (3 / 10 : ℝ) := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg H) hH_le_rpow 3
        have h2 : ((X : ℝ) ^ (1 / 10 : ℝ)) ^ 3 = (X : ℝ) ^ (3 / 10 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
        exact h1.trans_eq h2
      have h3 : 2500 * (H : ℝ) ^ 3 * δ_off * Real.log (X : ℝ) / (X : ℝ) ≤ 1 := by
        have hnum : 2500 * (H : ℝ) ^ 3 * δ_off * Real.log (X : ℝ) ≤
            (2500 * (5 * C_grh + 1015) * (Real.log (X : ℝ)) ^ 3) * (X : ℝ) ^ (7 / 8 : ℝ) := by
          have hprod : 2500 * (H : ℝ) ^ 3 * δ_off * Real.log (X : ℝ) ≤
              2500 * (X : ℝ) ^ (3 / 10 : ℝ) * δ_off * Real.log (X : ℝ) := by
            have hm := mul_le_mul_of_nonneg_left hH3_rpow (by norm_num : (0 : ℝ) ≤ 2500)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hδ_off_nn)
              (by positivity)
          have hr : (X : ℝ) ^ (3 / 10 : ℝ) * (X : ℝ) ^ (23 / 40 : ℝ) = (X : ℝ) ^ (7 / 8 : ℝ) := by
            rw [← Real.rpow_add hXpos]; norm_num
          have heq_r : 2500 * (X : ℝ) ^ (3 / 10 : ℝ) * δ_off * Real.log (X : ℝ) =
              (2500 * (5 * C_grh + 1015) * (Real.log (X : ℝ)) ^ 3) * (X : ℝ) ^ (7 / 8 : ℝ) := by
            rw [hδ_def, ← hr]; ring
          exact hprod.trans_eq heq_r
        have hr2 : (X : ℝ) ^ (5 / 40 : ℝ) * (X : ℝ) ^ (7 / 8 : ℝ) = (X : ℝ) := by
          rw [← Real.rpow_add hXpos]; norm_num
        have h4 := mul_le_mul_of_nonneg_right hT9 (Real.rpow_nonneg hXpos.le (7 / 8))
        rw [hr2] at h4
        exact (div_le_one hXpos).mpr (hnum.trans h4)
      exact h2.trans (hsimp ▸ h3)
    have hsum_bd :
        ‖∑ ψ : PrimChar H, ((WS X N₀ H η τ : ℂ) * c ψ - (-bVec X N₀ H ε η τ ψ)) *
            T0 X N₀ H a_j ψ‖ ≤
          (2 * (Fintype.card (PrimChar H) : ℝ) * δ_off / WS X N₀ H η τ) *
            ‖bVec X N₀ H ε η τ‖ * (4 * (H : ℝ) * (X : ℝ) * Real.log (X : ℝ)) := by
      calc ‖∑ ψ : PrimChar H, ((WS X N₀ H η τ : ℂ) * c ψ - (-bVec X N₀ H ε η τ ψ)) *
              T0 X N₀ H a_j ψ‖
          ≤ ∑ ψ : PrimChar H, ‖(WS X N₀ H η τ : ℂ) * c ψ - (-bVec X N₀ H ε η τ ψ)‖ *
              ‖T0 X N₀ H a_j ψ‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun ψ _ => ?_))
            rw [norm_mul]
        _ ≤ ∑ ψ : PrimChar H,
              ((2 * (Fintype.card (PrimChar H) : ℝ) * δ_off / WS X N₀ H η τ) *
                ‖bVec X N₀ H ε η τ‖) * ‖T0 X N₀ H a_j ψ‖ :=
            Finset.sum_le_sum (fun ψ _ => mul_le_mul_of_nonneg_right (hc_res ψ) (norm_nonneg _))
        _ = ((2 * (Fintype.card (PrimChar H) : ℝ) * δ_off / WS X N₀ H η τ) *
              ‖bVec X N₀ H ε η τ‖) * ∑ ψ : PrimChar H, ‖T0 X N₀ H a_j ψ‖ := by
            rw [← Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum_T0_l1 (by positivity)
    calc (p0 ε / WS X N₀ H η τ) * ‖∑ ψ : PrimChar H,
            ((WS X N₀ H η τ : ℂ) * c ψ - (-bVec X N₀ H ε η τ ψ)) * T0 X N₀ H a_j ψ‖
        ≤ ((p0 ε / WS X N₀ H η τ) * (2 * (Fintype.card (PrimChar H) : ℝ) * δ_off / WS X N₀ H η τ) *
            (4 * (H : ℝ) * (X : ℝ) * Real.log (X : ℝ))) * ‖bVec X N₀ H ε η τ‖ := by
          have hm := mul_le_mul_of_nonneg_left hsum_bd (by positivity : 0 ≤ p0 ε / WS X N₀ H η τ)
          linarith only [hm]
      _ ≤ 1 * ‖bVec X N₀ H ε η τ‖ := mul_le_mul_of_nonneg_right hres_factor (norm_nonneg _)
      _ = ‖bVec X N₀ H ε η τ‖ := one_mul _
      _ ≤ 2025 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2 := hbVec_norm
  have hTerm4 : ‖(p0 ε : ℂ) * ∑ ψ : PrimChar H, c ψ *
      ∑ n ∈ activeSet N₀ H, ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) *
        star (evalChar ψ n) * ePhase (a_j * (n : ℝ))‖ ≤
      500 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith only [hp0_pos])]
    have hsum_bd : ‖∑ ψ : PrimChar H, c ψ * ∑ n ∈ activeSet N₀ H,
        ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * star (evalChar ψ n) *
          ePhase (a_j * (n : ℝ))‖ ≤
        (ε / 2) * (2000 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2) := by
      calc ‖∑ ψ : PrimChar H, c ψ * ∑ n ∈ activeSet N₀ H,
            ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * star (evalChar ψ n) *
              ePhase (a_j * (n : ℝ))‖
          ≤ ∑ ψ : PrimChar H, ‖c ψ‖ * ‖∑ n ∈ activeSet N₀ H,
              ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * star (evalChar ψ n) *
                ePhase (a_j * (n : ℝ))‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun ψ _ => ?_))
            rw [norm_mul]
        _ ≤ ∑ ψ : PrimChar H, ‖c ψ‖ * (2000 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2) := by
            refine Finset.sum_le_sum (fun ψ _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
            have hc4 := hConc (Sum.inr (Sum.inr (Sum.inr (Sum.inr (ψ, j)))))
            have heq_in : (∑ n ∈ activeSet N₀ H,
                ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * star (evalChar ψ n) *
                  ePhase (a_j * (n : ℝ))) =
                ∑ n ∈ activeSet N₀ H,
                  ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) *
                    concFun X N₀ H (Sum.inr (Sum.inr (Sum.inr (Sum.inr (ψ, j))))) n :=
              Finset.sum_congr rfl (fun n _ => by dsimp [concFun, a_j]; rw [mul_assoc])
            rw [heq_in]
            exact hc4
        _ = (∑ ψ : PrimChar H, ‖c ψ‖) *
              (2000 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2) := by
            rw [← Finset.sum_mul]
        _ ≤ (ε / 2) * (2000 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right hsum_c_le (by positivity)
    have hpe : p0 ε * (ε / 2) ≤ 1 / 4 := by nlinarith only [hp0_hi, hε0, hε_hi]
    calc p0 ε * ‖∑ ψ : PrimChar H, c ψ * ∑ n ∈ activeSet N₀ H,
            ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * star (evalChar ψ n) *
              ePhase (a_j * (n : ℝ))‖
        ≤ p0 ε * ((ε / 2) * (2000 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_bd (by linarith only [hp0_pos])
      _ = (p0 ε * (ε / 2)) * (2000 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2) := by ring
      _ ≤ (1 / 4 : ℝ) * (2000 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hpe (by positivity)
      _ = 500 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2 := by ring
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add hTerm1 hTerm2)) hTerm3)) hTerm4)).trans_eq (by ring)

theorem main_Z_fourier_bound {X N₀ H : ℕ} (hX100 : 100 ≤ X) (hNX : N₀ ≤ X) (hEven : Even N₀)
    (h8W : 8 * cellW H ≤ N₀) (hH2 : H ^ 2 ≤ X / 2) {ε : ℝ} (hε0 : 0 < ε) (hε_hi : ε ≤ 1)
    {C_grh δ_off : ℝ}
    (hδ_def : δ_off = (5 * C_grh + 1015) * (X : ℝ) ^ (23 / 40 : ℝ) * (Real.log (X : ℝ)) ^ 2)
    (hδ_off_nn : 0 ≤ δ_off) (hXpos : (0 : ℝ) < (X : ℝ)) (hXR1 : (1 : ℝ) ≤ (X : ℝ))
    (hH_le_rpow : (H : ℝ) ≤ (X : ℝ) ^ (1 / 10 : ℝ)) (hW_le_2H : (cellW H : ℝ) ≤ 2 * (H : ℝ))
    (hlog1 : 1 ≤ Real.log (X : ℝ))
    (hsqrt_XHε_ge1 : 1 ≤ Real.sqrt ((X : ℝ) * (H : ℝ) / ε))
    (hT9 : 2500 * (5 * C_grh + 1015) * (Real.log (X : ℝ)) ^ 3 ≤ (X : ℝ) ^ (5 / 40 : ℝ))
    (hW0_pos : 0 < W0 X N₀ H)
    (η : Fin (cellR N₀ H + 1) → Bool) (τ : Fin (cellR N₀ H + 2) → Bool)
    (hWS_lo_p0 : (1 / 2 : ℝ) * (p0 ε * W0 X N₀ H) ≤ WS X N₀ H η τ)
    (hWS_lo : (X : ℝ) / 25 ≤ WS X N₀ H η τ) (hWS_pos : 0 < WS X N₀ H η τ)
    (hConc : ∀ idx : ConcIdx X H,
      ‖∑ n ∈ activeSet N₀ H, ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * concFun X N₀ H idx n‖ ≤
        2000 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2)
    (c : PrimChar H → ℂ)
    (hc_res : ∀ φ : PrimChar H,
      ‖(WS X N₀ H η τ : ℂ) * c φ - (-bVec X N₀ H ε η τ φ)‖ ≤
        2 * (Fintype.card (PrimChar H) : ℝ) * δ_off / WS X N₀ H η τ * ‖bVec X N₀ H ε η τ‖)
    (hc_conj : ∀ φ : PrimChar H, c (conjChar φ) = star (c φ))
    (hbVec_norm : ‖bVec X N₀ H ε η τ‖ ≤
      2025 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2)
    (hsum_c_le : ∑ ψ : PrimChar H, ‖c ψ‖ ≤ ε / 2)
    (hZ_cap2 : ∀ n, 0 ≤ (Z0 X N₀ H ε η τ n + corrG X N₀ H η τ c n) ∧
      (Z0 X N₀ H ε η τ n + corrG X N₀ H η τ c n) ≤ (2 + ε) * wWeight X n) :
    ∀ a : ℝ,
      ‖fourierSum X (fun n => Z0 X N₀ H ε η τ n + corrG X N₀ H η τ c n) a -
        fourierSum X (wWeight X) a‖ ≤
      100000 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 4 := by
  intro a
  let Z : ℕ → ℝ := fun n => Z0 X N₀ H ε η τ n + corrG X N₀ H η τ c n
  have hZ_cap : ∀ n, 0 ≤ Z n ∧ Z n ≤ 3 * wWeight X n := by
    intro n
    have h1 : (2 + ε) * wWeight X n ≤ 3 * wWeight X n :=
      mul_le_mul_of_nonneg_right (by linarith only [hε_hi]) (wWeight_nonneg X n)
    exact ⟨(hZ_cap2 n).1, (hZ_cap2 n).2.trans h1⟩
  obtain ⟨j, hj_lip⟩ := fourierSum_net_lip hX100 hZ_cap a
  let a_j : ℝ := (j.val : ℝ) / ((X ^ 3 : ℕ) : ℝ)
  have hsplit_F :
      fourierSum X Z a_j - fourierSum X (wWeight X) a_j =
        (fourierSum X (Z0 X N₀ H ε η τ) a_j - fourierSum X (wWeight X) a_j) +
        fourierSum X (corrG X N₀ H η τ c) a_j := by
    unfold fourierSum
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    dsimp [Z]; push_cast; ring
  have hF_Z0 : ‖fourierSum X (Z0 X N₀ H ε η τ) a_j - fourierSum X (wWeight X) a_j‖ ≤
      2025 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2 := by
    have heq : fourierSum X (Z0 X N₀ H ε η τ) a_j - fourierSum X (wWeight X) a_j =
        ∑ n ∈ Finset.range (X + 1), ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * ePhase (a_j * (n : ℝ)) := by
      unfold fourierSum
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      push_cast; ring
    rw [heq, range_Z0_sub_wWeight_eq_active_sub_gap hEven hNX h8W ε η τ (fun n => ePhase (a_j * (n : ℝ)))]
    have h1 := hConc (Sum.inl j)
    have h2 : ‖∑ n ∈ gapSet' X N₀ H, (wWeight X n : ℂ) * ePhase (a_j * (n : ℝ))‖ ≤
        12 * (cellW H : ℝ) * Real.log (X : ℝ) := by
      calc ‖∑ n ∈ gapSet' X N₀ H, (wWeight X n : ℂ) * ePhase (a_j * (n : ℝ))‖
          ≤ ∑ n ∈ gapSet' X N₀ H, ‖(wWeight X n : ℂ) * ePhase (a_j * (n : ℝ))‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ gapSet' X N₀ H, Real.log (X : ℝ) := by
            refine Finset.sum_le_sum (fun n _ => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wWeight_nonneg X n),
              norm_ePhase, mul_one]
            exact wWeight_le_log X n
        _ = ((gapSet' X N₀ H).card : ℝ) * Real.log (X : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((12 * cellW H : ℕ) : ℝ) * Real.log (X : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast gapSet'_card_le hEven h8W) (by positivity)
        _ = 12 * (cellW H : ℝ) * Real.log (X : ℝ) := by push_cast; ring
    have hgap_le : 12 * (cellW H : ℝ) * Real.log (X : ℝ) ≤
        25 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2 := by
      have h12W : 12 * (cellW H : ℝ) ≤ 24 * (H : ℝ) := by linarith only [hW_le_2H]
      have hH_le_sq : (H : ℝ) ≤ Real.sqrt ((X : ℝ) * (H : ℝ) / ε) := by
        refine Real.le_sqrt_of_sq_le ?_
        have hHX : (H : ℝ) ≤ (X : ℝ) := by
          have : (X : ℝ) ^ (1 / 10 : ℝ) ≤ (X : ℝ) := by
            conv_rhs => rw [← Real.rpow_one (X : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le hXR1 (by norm_num)
          exact hH_le_rpow.trans this
        exact (by nlinarith only [hHX] : (H : ℝ) ^ 2 ≤ (X : ℝ) * (H : ℝ)).trans
          (le_div_self (by positivity) hε0 hε_hi)
      have hlog12 : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hlog1]
      have hm := mul_le_mul (by linarith only [h12W, hH_le_sq] :
        12 * (cellW H : ℝ) ≤ 25 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε)) hlog12 (by positivity) (by positivity)
      linarith only [hm]
    exact (norm_sub_le _ _).trans (by
      have h1' : ‖∑ n ∈ activeSet N₀ H, ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) *
          ePhase (a_j * (n : ℝ))‖ ≤
          2000 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2 := h1
      linarith only [h1', h2, hgap_le])
  have hT0_l2 : Real.sqrt (∑ ψ : PrimChar H, ‖T0 X N₀ H a_j ψ‖ ^ 2) ≤ 4 * (X : ℝ) * Real.log (X : ℝ) := by
    have h1 := sum_T0_sq_le hX100 hNX hEven h8W hH2 a_j
    have h2 := W0_le_two_mul hEven hNX h8W
    have hlog12 : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hlog1]
    have hsq : ∑ ψ : PrimChar H, ‖T0 X N₀ H a_j ψ‖ ^ 2 ≤ (4 * (X : ℝ) * Real.log (X : ℝ)) ^ 2 := by
      calc ∑ ψ : PrimChar H, ‖T0 X N₀ H a_j ψ‖ ^ 2
          ≤ 5 * (X : ℝ) * Real.log (X : ℝ) * (2 * (X : ℝ)) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = 10 * (X : ℝ) ^ 2 * Real.log (X : ℝ) := by ring
        _ ≤ 16 * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 2 := by
            nlinarith only [hlog12, sq_nonneg (X : ℝ), hXpos]
        _ = (4 * (X : ℝ) * Real.log (X : ℝ)) ^ 2 := by ring
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have hsum_T0_l1 : ∑ ψ : PrimChar H, ‖T0 X N₀ H a_j ψ‖ ≤
      4 * (H : ℝ) * (X : ℝ) * Real.log (X : ℝ) := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (PrimChar H)))
      (f := fun ψ => ‖T0 X N₀ H a_j ψ‖)
    have hcard : ((Finset.univ : Finset (PrimChar H)).card : ℝ) ≤ (H : ℝ) ^ 2 := by
      rw [Finset.card_univ]; exact_mod_cast card_primChar_le H
    have hsq : (∑ ψ : PrimChar H, ‖T0 X N₀ H a_j ψ‖) ^ 2 ≤
        (4 * (H : ℝ) * (X : ℝ) * Real.log (X : ℝ)) ^ 2 := by
      calc (∑ ψ : PrimChar H, ‖T0 X N₀ H a_j ψ‖) ^ 2
          ≤ (H : ℝ) ^ 2 * ∑ ψ : PrimChar H, ‖T0 X N₀ H a_j ψ‖ ^ 2 :=
            hcs.trans (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
        _ ≤ (H : ℝ) ^ 2 * (4 * (X : ℝ) * Real.log (X : ℝ)) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            exact (Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).symm.trans_le
              (pow_le_pow_left₀ (Real.sqrt_nonneg _) hT0_l2 2)
        _ = (4 * (H : ℝ) * (X : ℝ) * Real.log (X : ℝ)) ^ 2 := by ring
    exact le_of_sq_le_sq hsq (by positivity)
  have hF_corrG := main_Z_fourier_corrG_le hNX hEven h8W hε0 hε_hi hδ_def hδ_off_nn
    hXpos hXR1 hH_le_rpow hW_le_2H hlog1 hT9 hW0_pos η τ hWS_lo_p0 hWS_lo hWS_pos hConc
    c hc_res hc_conj hbVec_norm hsum_c_le j hsum_T0_l1
  have hF_net : ‖fourierSum X Z a - fourierSum X (wWeight X) a‖ ≤
      40 + ‖fourierSum X Z a_j - fourierSum X (wWeight X) a_j‖ := by
    have hsub : ‖fourierSum X Z a - fourierSum X (wWeight X) a‖ -
        ‖fourierSum X Z a_j - fourierSum X (wWeight X) a_j‖ ≤
        ‖(fourierSum X Z a - fourierSum X (wWeight X) a) -
          (fourierSum X Z a_j - fourierSum X (wWeight X) a_j)‖ := by
      linarith only [norm_sub_norm_le (fourierSum X Z a - fourierSum X (wWeight X) a)
        (fourierSum X Z a_j - fourierSum X (wWeight X) a_j)]
    linarith only [hsub, hj_lip]
  have hF_j : ‖fourierSum X Z a_j - fourierSum X (wWeight X) a_j‖ ≤
      (2025 + 4000 + 1200 + 2025 + 500) * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2 := by
    rw [hsplit_F]
    exact (norm_add_le _ _).trans (by linarith only [hF_Z0, hF_corrG])
  have hlog24 : (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X : ℝ)) ^ 4 :=
    pow_le_pow_right₀ hlog1 (by norm_num : 2 ≤ 4)
  have h40_le : (40 : ℝ) ≤ 40 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 4 := by
    have hlog14 : 1 ≤ (Real.log (X : ℝ)) ^ 4 := one_le_pow₀ hlog1
    have h1 := mul_le_mul hsqrt_XHε_ge1 hlog14 zero_le_one (by positivity)
    nlinarith only [h1]
  have hpow24 :
      (2025 + 4000 + 1200 + 2025 + 500) * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2 ≤
        9750 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 4 := by
    have hm := mul_le_mul_of_nonneg_left hlog24 (by positivity :
      0 ≤ 9750 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε))
    linarith only [hm]
  have hpos4 : 0 ≤ Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 4 := by positivity
  linarith only [hF_net, hF_j, h40_le, hpow24, hpos4]

theorem main_near_double_cap (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 100 ≤ X₀ ∧
      ∀ X : ℕ, X₀ ≤ X → ∀ N₀ : ℕ, X ≤ 2 * N₀ → N₀ ≤ X → Even N₀ →
      ∀ ε : ℝ, 1 / Real.sqrt ((⌊Real.rpow (X : ℝ) (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ) ≤ ε → ε ≤ 1 →
        ∃ Z : ℕ → ℝ,
          (∀ n, 0 ≤ Z n ∧ Z n ≤ (2 + ε) * wWeight X n) ∧
          (∀ p q : ℕ, Even (p + q) → N₀ ≤ p + q + ⌊Real.rpow (X : ℝ) (1 / 10 : ℝ)⌋₊ →
            p + q ≤ N₀ + ⌊Real.rpow (X : ℝ) (1 / 10 : ℝ)⌋₊ → Z p * Z q = 0) ∧
          (∀ d : ℕ, 1 ≤ d → d ≤ ⌊Real.rpow (X : ℝ) (1 / 10 : ℝ)⌋₊ → ∀ r : ℕ, r < d →
            Nat.Coprime r d →
              (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n % d = r), Z n) =
              (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n % d = r), wWeight X n)) ∧
          (∀ a : ℝ, ‖fourierSum X Z a - fourierSum X (wWeight X) a‖ ≤
            C * Real.sqrt ((X : ℝ) * ((⌊Real.rpow (X : ℝ) (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ) / ε) *
              (Real.log (X : ℝ)) ^ 4) := by
  obtain ⟨C1, hC1pos, hW0_grh⟩ := W0_ge_half hGRH
  obtain ⟨C2, hC2pos, hG0_grh⟩ := G0_off_diag_le hGRH
  let C_grh : ℝ := max C1 C2
  have hCpos : 0 < C_grh := lt_of_lt_of_le hC1pos (le_max_left _ _)
  obtain ⟨X₀, hX₀100, hThresh⟩ := exists_X0_thresholds C_grh hCpos
  refine ⟨100000, by norm_num, X₀, hX₀100, ?_⟩
  intro X hX N₀ hXN hNX hEven ε hε_lo hε_hi
  let H : ℕ := ⌊Real.rpow (X : ℝ) (1 / 10 : ℝ)⌋₊
  have hX100 : 100 ≤ X := hX₀100.trans hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hXR1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have ⟨hT1, hT2, hT3, hT4, hT5, hT6, hT7, hT8, hT9⟩ := hThresh X hX
  have hH_le_rpow : (H : ℝ) ≤ (X : ℝ) ^ (1 / 10 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hXpos.le _)
  have h99H : 99 ≤ H := by
    have : 99 < H + 1 := by
      have h1 : (99 : ℝ) < (H : ℝ) + 1 :=
        (by norm_num : (99 : ℝ) < 100).trans (hT1.trans_lt (Nat.lt_floor_add_one _))
      exact_mod_cast h1
    omega
  have hH1 : 1 ≤ H := by omega
  have hW_le_2H : (cellW H : ℝ) ≤ 2 * (H : ℝ) := by
    unfold cellW; exact_mod_cast (by omega : H + 1 ≤ 2 * H)
  have h8W : 8 * cellW H ≤ N₀ := by
    have hmul : 32 * (X : ℝ) ^ (1 / 10 : ℝ) ≤ (X : ℝ) := by
      have : (X : ℝ) ^ (9 / 10 : ℝ) * (X : ℝ) ^ (1 / 10 : ℝ) = (X : ℝ) := by
        rw [← Real.rpow_add hXpos]; norm_num
      nlinarith only [hT2, this, Real.rpow_pos_of_pos hXpos (1 / 10)]
    have h16W : (16 * cellW H : ℝ) ≤ (X : ℝ) := by
      have h1 : (16 * cellW H : ℝ) ≤ 32 * (H : ℝ) := by linarith only [hW_le_2H]
      have h2 : 32 * (H : ℝ) ≤ 32 * (X : ℝ) ^ (1 / 10 : ℝ) := by linarith only [hH_le_rpow]
      linarith only [h1, h2, hmul]
    have h16N : 16 * cellW H ≤ 2 * N₀ :=
      (show 16 * cellW H ≤ X by exact_mod_cast h16W).trans hXN
    omega
  have hH2_rpow : (H : ℝ) ^ 2 ≤ (X : ℝ) ^ (1 / 5 : ℝ) := by
    have hr : ((X : ℝ) ^ (1 / 10 : ℝ)) ^ 2 = (X : ℝ) ^ (1 / 5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
    exact (pow_le_pow_left₀ (Nat.cast_nonneg H) hH_le_rpow 2).trans_eq hr
  have hH2 : H ^ 2 ≤ X / 2 := by
    have h2 : (X : ℝ) ^ (4 / 5 : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ) = (X : ℝ) := by
      rw [← Real.rpow_add hXpos]; norm_num
    have h3 : 2 * (H : ℝ) ^ 2 ≤ (X : ℝ) := by
      have : 2 * (X : ℝ) ^ (1 / 5 : ℝ) ≤ (X : ℝ) ^ (4 / 5 : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_right hT3 (Real.rpow_nonneg hXpos.le _)
      linarith only [hH2_rpow, h2, this]
    have h3n : 2 * H ^ 2 ≤ X := by exact_mod_cast h3
    omega
  have hε_lo' : 1 / Real.sqrt (H : ℝ) ≤ ε := hε_lo
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε_lo'
  have hinv_eps : 1 / ε ≤ (X : ℝ) ^ (1 / 20 : ℝ) := by
    have hsqrtH_pos : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.2 (by positivity)
    have h1 : 1 / ε ≤ Real.sqrt (H : ℝ) := by
      rw [div_le_iff₀ hε0]
      have hmul := mul_le_mul_of_nonneg_right hε_lo' hsqrtH_pos.le
      rwa [div_mul_cancel₀ _ hsqrtH_pos.ne', mul_comm] at hmul
    have h2 : Real.sqrt (H : ℝ) ≤ (X : ℝ) ^ (1 / 20 : ℝ) := by
      have hr : ((X : ℝ) ^ (1 / 20 : ℝ)) ^ 2 = (X : ℝ) ^ (1 / 10 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
      rw [Real.sqrt_le_iff]
      exact ⟨Real.rpow_nonneg hXpos.le _, hr.symm ▸ hH_le_rpow⟩
    exact h1.trans h2
  have hlog1 : 1 ≤ Real.log (X : ℝ) := by
    have h2 : Real.exp 1 ≤ 4 := by have := Real.exp_one_lt_d9; linarith only [this]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (X : ℝ) := Real.log_le_log (Real.exp_pos 1) (h2.trans (by exact_mod_cast (by omega : 4 ≤ X)))
  have hsqrt_XHε : Real.sqrt ((X : ℝ) * (H : ℝ) / ε) ≤ (X : ℝ) ^ (23 / 40 : ℝ) := by
    have h1 : (X : ℝ) * (H : ℝ) / ε = (X : ℝ) * (H : ℝ) * (1 / ε) := by ring
    have h2 : (X : ℝ) * (H : ℝ) * (1 / ε) ≤ (X : ℝ) * (X : ℝ) ^ (1 / 10 : ℝ) * (X : ℝ) ^ (1 / 20 : ℝ) := by
      have hm1 := mul_le_mul_of_nonneg_left hH_le_rpow hXpos.le
      exact mul_le_mul hm1 hinv_eps (by positivity) (by positivity)
    have h3 : (X : ℝ) * (X : ℝ) ^ (1 / 10 : ℝ) * (X : ℝ) ^ (1 / 20 : ℝ) = (X : ℝ) ^ (23 / 20 : ℝ) := by
      calc (X : ℝ) * (X : ℝ) ^ (1 / 10 : ℝ) * (X : ℝ) ^ (1 / 20 : ℝ)
          = ((X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (1 / 10 : ℝ)) * (X : ℝ) ^ (1 / 20 : ℝ) := by
              rw [Real.rpow_one]
        _ = (X : ℝ) ^ ((1 : ℝ) + 1 / 10 + 1 / 20) := by
              rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
        _ = (X : ℝ) ^ (23 / 20 : ℝ) := by norm_num
    have h4 : ((X : ℝ) ^ (23 / 40 : ℝ)) ^ 2 = (X : ℝ) ^ (23 / 20 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
    rw [Real.sqrt_le_iff]
    exact ⟨Real.rpow_nonneg hXpos.le _, h1.symm ▸ (h2.trans_eq (h3.trans h4.symm))⟩
  have hsqrt_XHε_ge1 : 1 ≤ Real.sqrt ((X : ℝ) * (H : ℝ) / ε) := by
    refine Real.one_le_sqrt.mpr ?_
    have hXH1 : (1 : ℝ) ≤ (X : ℝ) * (H : ℝ) := by
      have : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
      nlinarith only [hXR1, this]
    exact hXH1.trans (le_div_self (by positivity) hε0 hε_hi)
  have hlog_2N₀ : Real.log (2 * (N₀ : ℝ)) ≤ 2 * Real.log (X : ℝ) := by
    have hN0pos : (0 : ℝ) < (N₀ : ℝ) := by unfold cellW at h8W; exact_mod_cast (by omega : 0 < N₀)
    have hle : 2 * (N₀ : ℝ) ≤ (X : ℝ) ^ 2 := by
      have hNX_r : (N₀ : ℝ) ≤ (X : ℝ) := by exact_mod_cast hNX
      have h2X_r : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 2 ≤ X)
      nlinarith only [hNX_r, h2X_r]
    have hlog2 : 2 * Real.log (X : ℝ) = Real.log ((X : ℝ) ^ 2) := by
      rw [Real.log_pow]; norm_num
    rw [hlog2]
    exact Real.log_le_log (by positivity) hle
  have hlog_2HN₀ : Real.log (2 * ((H ^ 2 : ℕ) : ℝ) * (N₀ : ℝ)) ≤ 3 * Real.log (X : ℝ) := by
    have hN0pos : (0 : ℝ) < (N₀ : ℝ) := by unfold cellW at h8W; exact_mod_cast (by omega : 0 < N₀)
    have hle : 2 * ((H ^ 2 : ℕ) : ℝ) * (N₀ : ℝ) ≤ (X : ℝ) ^ 3 := by
      have h1 : 2 * ((H ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 2 * H ^ 2 ≤ X)
      have h2 : (N₀ : ℝ) ≤ (X : ℝ) := by exact_mod_cast hNX
      have h3 : (X : ℝ) ^ 2 ≤ (X : ℝ) ^ 3 := pow_le_pow_right₀ hXR1 (by norm_num)
      nlinarith only [h1, h2, h3, hN0pos, hXpos]
    have hlog3 : 3 * Real.log (X : ℝ) = Real.log ((X : ℝ) ^ 3) := by
      rw [Real.log_pow]; norm_num
    rw [hlog3]
    exact Real.log_le_log (by positivity) hle
  have hsqrtN₀ : Real.sqrt (N₀ : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨Real.rpow_nonneg hXpos.le _, ?_⟩
    have hr : ((X : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (X : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
    rw [hr]
    exact_mod_cast hNX
  have hW0_lo : (X : ℝ) / 5 ≤ W0 X N₀ H := by
    have hbd := hW0_grh hEven hNX h8W
    have hN₀_lo : (X : ℝ) / 2 ≤ (N₀ : ℝ) := by
      have : (X : ℝ) ≤ 2 * (N₀ : ℝ) := by exact_mod_cast hXN
      linarith only [this]
    have hlog2N_nn : 0 ≤ Real.log (2 * (N₀ : ℝ)) := by
      refine Real.log_nonneg ?_
      have : (1 : ℝ) ≤ (N₀ : ℝ) := by unfold cellW at h8W; exact_mod_cast (by omega : 1 ≤ N₀)
      linarith only [this]
    have hT1_grh : C1 * Real.sqrt (N₀ : ℝ) * (Real.log (2 * (N₀ : ℝ))) ^ 2 ≤ (X : ℝ) / 10 := by
      have hc1 : C1 ≤ C_grh := le_max_left _ _
      have hlogsq : (Real.log (2 * (N₀ : ℝ))) ^ 2 ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ hlog2N_nn hlog_2N₀ 2
        linarith only [this]
      have hm1 : C1 * Real.sqrt (N₀ : ℝ) ≤ C_grh * (X : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul hc1 hsqrtN₀ (Real.sqrt_nonneg _) hCpos.le
      have hm2 := mul_le_mul hm1 hlogsq (by positivity) (by positivity)
      have ht4' : 4 * C_grh * (Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (1 / 2 : ℝ) ≤
          ((1 / 10 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) * (X : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hT4 (Real.rpow_nonneg hXpos.le _)
      have hsqX : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) = (X : ℝ) := by
        rw [← Real.rpow_add hXpos]; norm_num
      linarith only [hm2, ht4', hsqX]
    have hT2_gap : 13 * (cellW H : ℝ) * Real.log (X : ℝ) ≤ (X : ℝ) / 10 := by
      have hcw : 13 * (cellW H : ℝ) * Real.log (X : ℝ) ≤
          (26 * Real.log (X : ℝ)) * (X : ℝ) ^ (1 / 10 : ℝ) := by
        have hm1 : 13 * (cellW H : ℝ) ≤ 26 * (X : ℝ) ^ (1 / 10 : ℝ) := by linarith only [hW_le_2H, hH_le_rpow]
        have hm2 := mul_le_mul_of_nonneg_right hm1 (by linarith only [hlog1] : 0 ≤ Real.log (X : ℝ))
        linarith only [hm2]
      have ht5' := mul_le_mul_of_nonneg_right hT5 (Real.rpow_nonneg hXpos.le (1 / 10))
      have hmulX : (X : ℝ) ^ (9 / 10 : ℝ) * (X : ℝ) ^ (1 / 10 : ℝ) = (X : ℝ) := by
        rw [← Real.rpow_add hXpos]; norm_num
      linarith only [hcw, ht5', hmulX]
    linarith only [hbd, hN₀_lo, hT1_grh, hT2_gap]
  have hW0_pos : 0 < W0 X N₀ H := by linarith only [hW0_lo, hXpos]
  let δ₀ : ℝ := (9 * C_grh + 26) * (X : ℝ) ^ (1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ 2
  have hG0_off : ∀ φ ψ : PrimChar H, φ ≠ ψ → ‖G0 X N₀ H φ ψ‖ ≤ δ₀ := by
    intro φ ψ hne
    have hbd := hG0_grh hEven hNX h8W hH1 φ ψ hne
    have hlog2HN_nn : 0 ≤ Real.log (2 * ((H ^ 2 : ℕ) : ℝ) * (N₀ : ℝ)) := by
      refine Real.log_nonneg ?_
      have h1 : (1 : ℝ) ≤ ((H ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast (by nlinarith only [hH1] : 1 ≤ H ^ 2)
      have h2 : (1 : ℝ) ≤ (N₀ : ℝ) := by unfold cellW at h8W; exact_mod_cast (by omega : 1 ≤ N₀)
      nlinarith only [h1, h2]
    have hc2 : C2 ≤ C_grh := le_max_right _ _
    have hm1 : C2 * Real.sqrt (N₀ : ℝ) ≤ C_grh * (X : ℝ) ^ (1 / 2 : ℝ) :=
      mul_le_mul hc2 hsqrtN₀ (Real.sqrt_nonneg _) hCpos.le
    have hlogsq : (Real.log (2 * ((H ^ 2 : ℕ) : ℝ) * (N₀ : ℝ))) ^ 2 ≤ 9 * (Real.log (X : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ hlog2HN_nn hlog_2HN₀ 2
      linarith only [this]
    have h1 : C2 * Real.sqrt (N₀ : ℝ) * (Real.log (2 * ((H ^ 2 : ℕ) : ℝ) * (N₀ : ℝ))) ^ 2 ≤
        9 * C_grh * (X : ℝ) ^ (1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
      have := mul_le_mul hm1 hlogsq (by positivity) (by positivity)
      linarith only [this]
    have h2 : 13 * (cellW H : ℝ) * Real.log (X : ℝ) ≤
        26 * (X : ℝ) ^ (1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
      have hx15 : (X : ℝ) ^ (1 / 10 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hXR1 (by norm_num)
      have hlog12 : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hlog1]
      have hm := mul_le_mul (by linarith only [hW_le_2H, hH_le_rpow, hx15] :
        13 * (cellW H : ℝ) ≤ 26 * (X : ℝ) ^ (1 / 2 : ℝ)) hlog12 (by linarith only [hlog1]) (by positivity)
      linarith only [hm]
    dsimp [δ₀]
    linarith only [hbd, h1, h2]
  let δ_off : ℝ := (5 * C_grh + 1015) * (X : ℝ) ^ (23 / 40 : ℝ) * (Real.log (X : ℝ)) ^ 2
  have hδ_off_nn : 0 ≤ δ_off := by positivity
  have hM_δoff_le : (Fintype.card (PrimChar H) : ℝ) * δ_off ≤ (X : ℝ) / 50 := by
    have hM_le : (Fintype.card (PrimChar H) : ℝ) ≤ (X : ℝ) ^ (1 / 5 : ℝ) := by
      have h1 : (Fintype.card (PrimChar H) : ℝ) ≤ (H : ℝ) ^ 2 := by exact_mod_cast card_primChar_le H
      exact h1.trans hH2_rpow
    -- Do multiplication cleanly:
    have hMδ_le_rpow : (Fintype.card (PrimChar H) : ℝ) * δ_off ≤
        (X : ℝ) ^ (31 / 40 : ℝ) * ((5 * C_grh + 1015) * (Real.log (X : ℝ)) ^ 2) := by
      have hr : (X : ℝ) ^ (1 / 5 : ℝ) * (X : ℝ) ^ (23 / 40 : ℝ) = (X : ℝ) ^ (31 / 40 : ℝ) := by
        rw [← Real.rpow_add hXpos]; norm_num
      calc (Fintype.card (PrimChar H) : ℝ) * δ_off
          ≤ (X : ℝ) ^ (1 / 5 : ℝ) * δ_off := mul_le_mul_of_nonneg_right hM_le hδ_off_nn
        _ = ((X : ℝ) ^ (1 / 5 : ℝ) * (X : ℝ) ^ (23 / 40 : ℝ)) *
              ((5 * C_grh + 1015) * (Real.log (X : ℝ)) ^ 2) := by dsimp [δ_off]; ring
        _ = (X : ℝ) ^ (31 / 40 : ℝ) * ((5 * C_grh + 1015) * (Real.log (X : ℝ)) ^ 2) := by rw [hr]
    have hstep2 : (X : ℝ) ^ (31 / 40 : ℝ) * ((5 * C_grh + 1015) * (Real.log (X : ℝ)) ^ 2) ≤
        (X : ℝ) ^ (31 / 40 : ℝ) * ((1 / 50 : ℝ) * (X : ℝ) ^ (9 / 40 : ℝ)) :=
      mul_le_mul_of_nonneg_left hT7 (Real.rpow_nonneg hXpos.le _)
    have hr2 : (X : ℝ) ^ (31 / 40 : ℝ) * (X : ℝ) ^ (9 / 40 : ℝ) = (X : ℝ) := by
      rw [← Real.rpow_add hXpos]; norm_num
    calc (Fintype.card (PrimChar H) : ℝ) * δ_off
        ≤ (X : ℝ) ^ (31 / 40 : ℝ) * ((1 / 50 : ℝ) * (X : ℝ) ^ (9 / 40 : ℝ)) := hMδ_le_rpow.trans hstep2
      _ = (1 / 50 : ℝ) * ((X : ℝ) ^ (31 / 40 : ℝ) * (X : ℝ) ^ (9 / 40 : ℝ)) := by ring
      _ = (X : ℝ) / 50 := by rw [hr2]; ring
  have hG0_dom : (Fintype.card (PrimChar H) : ℝ) * δ₀ ≤ W0 X N₀ H := by
    have hδ0_le : δ₀ ≤ 2 * δ_off := by
      have hx12 : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (X : ℝ) ^ (23 / 40 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hXR1 (by norm_num)
      have h1 : (9 * C_grh + 26) * (X : ℝ) ^ (1 / 2 : ℝ) ≤
          2 * (5 * C_grh + 1015) * (X : ℝ) ^ (23 / 40 : ℝ) :=
        mul_le_mul (by linarith only [hCpos]) hx12 (Real.rpow_nonneg hXpos.le _) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (Real.log (X : ℝ)))
      dsimp [δ₀, δ_off]
      linarith only [h2]
    have h1 : (Fintype.card (PrimChar H) : ℝ) * δ₀ ≤ 2 * ((Fintype.card (PrimChar H) : ℝ) * δ_off) := by
      have hm := mul_le_mul_of_nonneg_left hδ0_le (Nat.cast_nonneg (Fintype.card (PrimChar H)))
      linarith only [hm]
    linarith only [h1, hM_δoff_le, hW0_lo, hXpos]
  obtain ⟨η, τ, hConc⟩ := exists_good_eta_tau hX100 hH1 hH2 hNX hEven h8W hε0 hε_hi hW0_pos δ₀ hG0_off hG0_dom
  have hConc_rpow : ∀ idx : ConcIdx X H,
      ‖∑ n ∈ activeSet N₀ H, ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * concFun X N₀ H idx n‖ ≤
        2000 * (X : ℝ) ^ (23 / 40 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    intro idx
    have h1 := hConc idx
    have hm : 2000 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2 ≤
        2000 * (X : ℝ) ^ (23 / 40 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
      have hm1 : 2000 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) ≤ 2000 * (X : ℝ) ^ (23 / 40 : ℝ) := by
        linarith only [hsqrt_XHε]
      exact mul_le_mul_of_nonneg_right hm1 (sq_nonneg _)
    exact h1.trans hm
  have h2000_bd : 2000 * (X : ℝ) ^ (23 / 40 : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤ (X : ℝ) / 10 := by
    have hm := mul_le_mul_of_nonneg_right hT6 (Real.rpow_nonneg hXpos.le (23 / 40))
    have hr : (X : ℝ) ^ (17 / 40 : ℝ) * (X : ℝ) ^ (23 / 40 : ℝ) = (X : ℝ) := by
      rw [← Real.rpow_add hXpos]; norm_num
    linarith only [hm, hr]
  have hWS_lo_p0 : (1 / 2 : ℝ) * (p0 ε * W0 X N₀ H) ≤ WS X N₀ H η τ := by
    let j0 : Fin (X ^ 3) := ⟨0, pow_pos (by omega) 3⟩
    have hj0_fun : concFun X N₀ H (Sum.inl j0) = fun _ => 1 := by
      ext n
      simp [concFun, j0, ePhase]
    have h1 := hConc_rpow (Sum.inl j0)
    rw [hj0_fun] at h1
    have hWS_diff := WS_sub_p0_W0 (X := X) hEven hε0 hε_hi η τ
    have hnorm : |WS X N₀ H η τ - p0 ε * W0 X N₀ H| ≤
        p0 ε * (2000 * (X : ℝ) ^ (23 / 40 : ℝ) * (Real.log (X : ℝ)) ^ 2) := by
      have hn1 := congrArg norm hWS_diff
      rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (lt_of_lt_of_le (by norm_num) (p0_bounds hε0 hε_hi).1)] at hn1
      rw [hn1]
      exact mul_le_mul_of_nonneg_left h1 (by linarith only [(p0_bounds hε0 hε_hi).1])
    have hlo1 := (abs_le.mp hnorm).1
    have hp0_pos := (p0_bounds hε0 hε_hi).1
    have hhalf : 2000 * (X : ℝ) ^ (23 / 40 : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤ W0 X N₀ H / 2 := by
      linarith only [h2000_bd, hW0_lo]
    nlinarith only [hlo1, hp0_pos, hhalf]
  have hWS_lo : (X : ℝ) / 25 ≤ WS X N₀ H η τ := by
    have hp0_lo := (p0_bounds hε0 hε_hi).1
    have hmul1 : (2 / 5 : ℝ) * ((X : ℝ) / 5) ≤ p0 ε * W0 X N₀ H :=
      mul_le_mul hp0_lo hW0_lo (by positivity) (by linarith only [hp0_lo])
    linarith only [hWS_lo_p0, hmul1]
  have hWS_pos : 0 < WS X N₀ H η τ := by linarith only [hWS_lo, hXpos]
  have hGS_off : ∀ φ ψ : PrimChar H, φ ≠ ψ → ‖GS X N₀ H η τ φ ψ‖ ≤ δ_off := by
    intro φ ψ hne
    rw [GS_eq_p0_G0_add hEven hε0 hε_hi η τ φ ψ]
    have h1 := hG0_off φ ψ hne
    have h2 := hConc_rpow (Sum.inr (Sum.inr (Sum.inr (Sum.inl (φ, ψ)))))
    have h2' : ‖∑ n ∈ activeSet N₀ H,
        ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * (evalChar φ n * star (evalChar ψ n))‖ ≤
        2000 * (X : ℝ) ^ (23 / 40 : ℝ) * (Real.log (X : ℝ)) ^ 2 := h2
    have hp0_hi := (p0_bounds hε0 hε_hi).2
    have hp0_pos := (p0_bounds hε0 hε_hi).1
    have hnorm_p0 : ‖(p0 ε : ℂ)‖ = p0 ε := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith only [hp0_pos])]
    have htri : ‖(p0 ε : ℂ) * G0 X N₀ H φ ψ + (p0 ε : ℂ) * ∑ n ∈ activeSet N₀ H,
        ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * (evalChar φ n * star (evalChar ψ n))‖ ≤
        p0 ε * δ₀ + p0 ε * (2000 * (X : ℝ) ^ (23 / 40 : ℝ) * (Real.log (X : ℝ)) ^ 2) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, hnorm_p0]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith only [hp0_pos]))
        (mul_le_mul_of_nonneg_left h2' (by linarith only [hp0_pos]))
    have hx12 : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (X : ℝ) ^ (23 / 40 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hXR1 (by norm_num)
    have hδ0_hi : δ₀ ≤ (9 * C_grh + 26) * (X : ℝ) ^ (23 / 40 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
      dsimp [δ₀]
      have hm := mul_le_mul_of_nonneg_left hx12 (by linarith only [hCpos] : 0 ≤ 9 * C_grh + 26)
      exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)
    have hsum_hi :
        p0 ε * δ₀ + p0 ε * (2000 * (X : ℝ) ^ (23 / 40 : ℝ) * (Real.log (X : ℝ)) ^ 2) ≤
          (1 / 2 : ℝ) * ((9 * C_grh + 26) * (X : ℝ) ^ (23 / 40 : ℝ) * (Real.log (X : ℝ)) ^ 2 +
            2000 * (X : ℝ) ^ (23 / 40 : ℝ) * (Real.log (X : ℝ)) ^ 2) := by
      have hterm1 : p0 ε * δ₀ ≤
          (1 / 2 : ℝ) * ((9 * C_grh + 26) * (X : ℝ) ^ (23 / 40 : ℝ) * (Real.log (X : ℝ)) ^ 2) :=
        mul_le_mul hp0_hi hδ0_hi (by dsimp [δ₀]; positivity) (by norm_num)
      have hterm2 : p0 ε * (2000 * (X : ℝ) ^ (23 / 40 : ℝ) * (Real.log (X : ℝ)) ^ 2) ≤
          (1 / 2 : ℝ) * (2000 * (X : ℝ) ^ (23 / 40 : ℝ) * (Real.log (X : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right hp0_hi (by positivity)
      linarith only [hterm1, hterm2]
    have hfinal :
        (1 / 2 : ℝ) * ((9 * C_grh + 26) * (X : ℝ) ^ (23 / 40 : ℝ) * (Real.log (X : ℝ)) ^ 2 +
            2000 * (X : ℝ) ^ (23 / 40 : ℝ) * (Real.log (X : ℝ)) ^ 2) ≤ δ_off := by
      have hcoef : (1 / 2 : ℝ) * ((9 * C_grh + 26) + 2000) ≤ 5 * C_grh + 1015 := by
        linarith only [hCpos]
      have h1 := mul_le_mul_of_nonneg_right hcoef
        (by positivity : 0 ≤ (X : ℝ) ^ (23 / 40 : ℝ) * (Real.log (X : ℝ)) ^ 2)
      dsimp [δ_off]
      linarith only [h1]
    exact htri.trans (hsum_hi.trans hfinal)
  have hGS_dom : (Fintype.card (PrimChar H) : ℝ) * δ_off ≤ WS X N₀ H η τ / 2 := by
    linarith only [hM_δoff_le, hWS_lo]
  obtain ⟨c, hc_ortho, hc_bd, hc_res, hc_conj⟩ :=
    gram_fixed_point_exists hEven ε η τ hWS_pos hδ_off_nn hGS_off hGS_dom
  have hbVec_bd : ∀ φ : PrimChar H, ‖bVec X N₀ H ε η τ φ‖ ≤
      2025 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2 := by
    intro φ
    unfold bVec
    rw [range_Z0_sub_wWeight_eq_active_sub_gap hEven hNX h8W ε η τ (evalChar φ)]
    have h1 := hConc (Sum.inr (Sum.inr (Sum.inl φ)))
    have h2 : ‖∑ n ∈ gapSet' X N₀ H, (wWeight X n : ℂ) * evalChar φ n‖ ≤
        12 * (cellW H : ℝ) * Real.log (X : ℝ) := by
      calc ‖∑ n ∈ gapSet' X N₀ H, (wWeight X n : ℂ) * evalChar φ n‖
          ≤ ∑ n ∈ gapSet' X N₀ H, ‖(wWeight X n : ℂ) * evalChar φ n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ gapSet' X N₀ H, Real.log (X : ℝ) := by
            refine Finset.sum_le_sum (fun n _ => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wWeight_nonneg X n)]
            exact (mul_le_of_le_one_right (wWeight_nonneg X n) (norm_evalChar_le_one φ n)).trans
              (wWeight_le_log X n)
        _ = ((gapSet' X N₀ H).card : ℝ) * Real.log (X : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((12 * cellW H : ℕ) : ℝ) * Real.log (X : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast gapSet'_card_le hEven h8W) (by positivity)
        _ = 12 * (cellW H : ℝ) * Real.log (X : ℝ) := by push_cast; ring
    have hgap_le : 12 * (cellW H : ℝ) * Real.log (X : ℝ) ≤
        25 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2 := by
      have h12W : 12 * (cellW H : ℝ) ≤ 24 * (H : ℝ) := by linarith only [hW_le_2H]
      have hH_le_sq : (H : ℝ) ≤ Real.sqrt ((X : ℝ) * (H : ℝ) / ε) := by
        have hsq : (H : ℝ) ^ 2 ≤ (X : ℝ) * (H : ℝ) / ε := by
          have hHX : (H : ℝ) ≤ (X : ℝ) := by
            have : (X : ℝ) ^ (1 / 10 : ℝ) ≤ (X : ℝ) := by
              conv_rhs => rw [← Real.rpow_one (X : ℝ)]
              exact Real.rpow_le_rpow_of_exponent_le hXR1 (by norm_num)
            exact hH_le_rpow.trans this
          have hH2_XH : (H : ℝ) ^ 2 ≤ (X : ℝ) * (H : ℝ) := by nlinarith only [hHX]
          exact hH2_XH.trans (le_div_self (by positivity) hε0 hε_hi)
        exact Real.le_sqrt_of_sq_le hsq
      have hlog12 : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hlog1]
      have hm := mul_le_mul (by linarith only [h12W, hH_le_sq] :
        12 * (cellW H : ℝ) ≤ 25 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε)) hlog12 (by positivity) (by positivity)
      linarith only [hm]
    refine (norm_sub_le _ _).trans ?_
    have h1' : ‖∑ n ∈ activeSet N₀ H, ((Z0 X N₀ H ε η τ n - wWeight X n : ℝ) : ℂ) * evalChar φ n‖ ≤
        2000 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2 := h1
    linarith only [h1', h2, hgap_le]
  have hbVec_norm : ‖bVec X N₀ H ε η τ‖ ≤
      2025 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) * (Real.log (X : ℝ)) ^ 2 := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    exact hbVec_bd
  have hsum_c_le : ∑ ψ : PrimChar H, ‖c ψ‖ ≤ ε / 2 := by
    have hc_each : ∀ ψ : PrimChar H, ‖c ψ‖ ≤
        2 * (2025 * (X : ℝ) ^ (23 / 40 : ℝ) * (Real.log (X : ℝ)) ^ 2) / ((X : ℝ) / 25) := by
      intro ψ
      have h1 := hc_bd ψ
      have h2 : ‖bVec X N₀ H ε η τ‖ ≤ 2025 * (X : ℝ) ^ (23 / 40 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
        have hm := mul_le_mul_of_nonneg_right (by linarith only [hsqrt_XHε] :
          2025 * Real.sqrt ((X : ℝ) * (H : ℝ) / ε) ≤ 2025 * (X : ℝ) ^ (23 / 40 : ℝ))
          (sq_nonneg (Real.log (X : ℝ)))
        linarith only [hbVec_norm, hm]
      have hnum : 2 * ‖bVec X N₀ H ε η τ‖ ≤
          2 * (2025 * (X : ℝ) ^ (23 / 40 : ℝ) * (Real.log (X : ℝ)) ^ 2) := by linarith only [h2]
      calc ‖c ψ‖
          ≤ 2 * ‖bVec X N₀ H ε η τ‖ / WS X N₀ H η τ := h1
        _ ≤ 2 * (2025 * (X : ℝ) ^ (23 / 40 : ℝ) * (Real.log (X : ℝ)) ^ 2) / WS X N₀ H η τ :=
            div_le_div_of_nonneg_right hnum hWS_pos.le
        _ ≤ 2 * (2025 * (X : ℝ) ^ (23 / 40 : ℝ) * (Real.log (X : ℝ)) ^ 2) / ((X : ℝ) / 25) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hWS_lo
    have hM_le : (Fintype.card (PrimChar H) : ℝ) ≤ (X : ℝ) ^ (1 / 5 : ℝ) := by
      have h1 : (Fintype.card (PrimChar H) : ℝ) ≤ (H : ℝ) ^ 2 := by exact_mod_cast card_primChar_le H
      exact h1.trans hH2_rpow
    have hsum1 : ∑ ψ : PrimChar H, ‖c ψ‖ ≤
        (X : ℝ) ^ (1 / 5 : ℝ) * (2 * (2025 * (X : ℝ) ^ (23 / 40 : ℝ) * (Real.log (X : ℝ)) ^ 2) / ((X : ℝ) / 25)) := by
      calc ∑ ψ : PrimChar H, ‖c ψ‖
          ≤ ∑ _ψ : PrimChar H,
              (2 * (2025 * (X : ℝ) ^ (23 / 40 : ℝ) * (Real.log (X : ℝ)) ^ 2) / ((X : ℝ) / 25)) :=
            Finset.sum_le_sum (fun ψ _ => hc_each ψ)
        _ = (Fintype.card (PrimChar H) : ℝ) *
              (2 * (2025 * (X : ℝ) ^ (23 / 40 : ℝ) * (Real.log (X : ℝ)) ^ 2) / ((X : ℝ) / 25)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hM_le (by positivity)
    have hsimp :
        (X : ℝ) ^ (1 / 5 : ℝ) * (2 * (2025 * (X : ℝ) ^ (23 / 40 : ℝ) * (Real.log (X : ℝ)) ^ 2) / ((X : ℝ) / 25)) =
          ((202500 * (Real.log (X : ℝ)) ^ 2) / 2) * (X : ℝ) ^ (-(9 / 40 : ℝ)) := by
      have hr : (X : ℝ) ^ (1 / 5 : ℝ) * (X : ℝ) ^ (23 / 40 : ℝ) / (X : ℝ) = (X : ℝ) ^ (-(9 / 40 : ℝ)) := by
        conv_lhs => rhs; rw [← Real.rpow_one (X : ℝ)]
        rw [← Real.rpow_add hXpos, ← Real.rpow_sub hXpos]; norm_num
      calc (X : ℝ) ^ (1 / 5 : ℝ) * (2 * (2025 * (X : ℝ) ^ (23 / 40 : ℝ) * (Real.log (X : ℝ)) ^ 2) / ((X : ℝ) / 25))
          = (101250 * (Real.log (X : ℝ)) ^ 2) * ((X : ℝ) ^ (1 / 5 : ℝ) * (X : ℝ) ^ (23 / 40 : ℝ) / (X : ℝ)) := by ring
        _ = ((202500 * (Real.log (X : ℝ)) ^ 2) / 2) * (X : ℝ) ^ (-(9 / 40 : ℝ)) := by rw [hr]; ring
    have hT8_bd : ((202500 * (Real.log (X : ℝ)) ^ 2) / 2) * (X : ℝ) ^ (-(9 / 40 : ℝ)) ≤
        (1 / 2 : ℝ) * (X : ℝ) ^ (-(1 / 20 : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right hT8 (Real.rpow_nonneg hXpos.le (-(9 / 40 : ℝ)))
      have hr : (X : ℝ) ^ (7 / 40 : ℝ) * (X : ℝ) ^ (-(9 / 40 : ℝ)) = (X : ℝ) ^ (-(1 / 20 : ℝ)) := by
        rw [← Real.rpow_add hXpos]; norm_num
      linarith only [hm, hr]
    have heps_bd : (X : ℝ) ^ (-(1 / 20 : ℝ)) ≤ ε := by
      have h1 : (X : ℝ) ^ (-(1 / 20 : ℝ)) = 1 / (X : ℝ) ^ (1 / 20 : ℝ) := by
        rw [Real.rpow_neg hXpos.le, ← one_div]
      have h2 : 1 / (X : ℝ) ^ (1 / 20 : ℝ) ≤ 1 / (1 / ε) :=
        one_div_le_one_div_of_le (by positivity) hinv_eps
      have h3 : (1 : ℝ) / (1 / ε) = ε := by field_simp [hε0.ne']
      rw [h1]
      exact h2.trans_eq h3
    linarith only [hsum1, hsimp, hT8_bd, heps_bd]
  obtain ⟨hZ_cap2, hZ_null, hZ_ap⟩ :=
    main_Z_cap_null_ap hXN hNX hEven h8W hε0 hε_hi η τ c hc_ortho hc_conj hsum_c_le
  exact ⟨fun n => Z0 X N₀ H ε η τ n + corrG X N₀ H η τ c n, hZ_cap2, hZ_null, hZ_ap,
    main_Z_fourier_bound hX100 hNX hEven h8W hH2 hε0 hε_hi (rfl : δ_off = _) hδ_off_nn
      hXpos hXR1 hH_le_rpow hW_le_2H hlog1 hsqrt_XHε_ge1 hT9 hW0_pos η τ hWS_lo_p0 hWS_lo
      hWS_pos hConc c hc_res hc_conj hbVec_norm hsum_c_le hZ_cap2⟩

end

end Conjectures.Goldbach.NearDoubleCapExactApNullWindowAux

/-! ### Section 8: Frozen public theorem matching task signature character-for-character -/

theorem Conjectures.Goldbach.NearDoubleCapExactApNullWindow : (by
  classical
  exact
    let w : ℕ → ℕ → ℝ := fun X n =>
      if 3 ≤ n ∧ n ≤ X ∧ n.Prime then Real.log (n : ℝ) else 0
    let H : ℕ → ℕ := fun X => ⌊Real.rpow (X : ℝ) (1 / 10 : ℝ)⌋₊
    let F : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun X f a =>
      ∑ n ∈ Finset.range (X + 1),
        (f n : ℂ) * Complex.exp (((2 * Real.pi * a * (n : ℝ) : ℝ) : ℂ) * Complex.I)
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1 / 2) →
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 100 ≤ X₀ ∧
      ∀ X : ℕ, X₀ ≤ X → ∀ N₀ : ℕ, X ≤ 2 * N₀ → N₀ ≤ X → Even N₀ →
      ∀ ε : ℝ, 1 / Real.sqrt (H X : ℝ) ≤ ε → ε ≤ 1 →
        ∃ Z : ℕ → ℝ,
          (∀ n, 0 ≤ Z n ∧ Z n ≤ (2 + ε) * w X n) ∧
          (∀ p q : ℕ, Even (p + q) → N₀ ≤ p + q + H X →
            p + q ≤ N₀ + H X → Z p * Z q = 0) ∧
          (∀ d : ℕ, 1 ≤ d → d ≤ H X → ∀ r : ℕ, r < d →
            Nat.Coprime r d →
              (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n % d = r), Z n) =
              (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n % d = r), w X n)) ∧
          (∀ a : ℝ, ‖F X Z a - F X (w X) a‖ ≤
            C * Real.sqrt ((X : ℝ) * (H X : ℝ) / ε) * (Real.log (X : ℝ)) ^ 4)) := by
  classical
  dsimp only
  intro hGRH
  obtain ⟨C, hC, X₀, hX₀, hMain⟩ :=
    Conjectures.Goldbach.NearDoubleCapExactApNullWindowAux.main_near_double_cap hGRH
  refine ⟨C, hC, X₀, hX₀, fun X hX N₀ hXN hNX hEven ε hε_lo hε_hi => ?_⟩
  obtain ⟨Z, h1, h2, h3, h4⟩ := hMain X hX N₀ hXN hNX hEven ε hε_lo hε_hi
  refine ⟨Z, h1, h2, h3, fun a => ?_⟩
  have hF : ∀ f : ℕ → ℝ,
      (∑ n ∈ Finset.range (X + 1),
        (f n : ℂ) * Complex.exp (((2 * Real.pi * a * (n : ℝ) : ℝ) : ℂ) * Complex.I)) =
      Conjectures.Goldbach.NearDoubleCapExactApNullWindowAux.fourierSum X f a := fun f =>
    Finset.sum_congr rfl (fun n _ => by
      simp only [Conjectures.Goldbach.NearDoubleCapExactApNullWindowAux.ePhase, mul_assoc])
  rw [hF Z, hF _]
  exact h4 a
