import Conjectures.Goldbach.AlpogeLiuChenDirectPrimitiveCharacterExplicitBound.NumericBounds
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Analysis.SpecificLimits.Normed

namespace AlcDirectBridge

open Complex Real DirichletCharacter AlcDirectNumeric

def PrimitiveZeroLineProp : Prop :=
  ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m) (s : ℂ),
    χ.IsPrimitive → 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

lemma norm_dirichletChar_le_one {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (n : ℕ) :
    ‖χ (n : ZMod m)‖ ≤ 1 := by
  by_cases hu : IsUnit ((n : ZMod m))
  · obtain ⟨u, hu⟩ := hu
    rw [← hu]
    have hpow : (χ (u : ZMod m)) ^ (Fintype.card (ZMod m)ˣ) = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have hpos : 0 < Fintype.card (ZMod m)ˣ := Fintype.card_pos
    have hnorm : ‖χ (u : ZMod m)‖ ^ (Fintype.card (ZMod m)ˣ) = 1 := by
      rw [← norm_pow, hpow, norm_one]
    by_contra hlt
    have hgt : 1 < ‖χ (u : ZMod m)‖ := lt_of_not_ge hlt
    have : 1 < ‖χ (u : ZMod m)‖ ^ (Fintype.card (ZMod m)ˣ) := one_lt_pow₀ hgt hpos.ne'
    linarith
  · rw [MulChar.map_nonunit χ hu, norm_zero]
    norm_num

lemma grh_of_primitiveZeroLine (hPZL : PrimitiveZeroLineProp) :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1 / 2 := by
  intro q _ χ z hz0 hz1 hLz
  have hz_ne1 : z ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hz1
    linarith
  have hdvd : χ.conductor ∣ q := χ.conductor_dvd_level
  have hcond_ne0 : χ.conductor ≠ 0 := by
    intro h0
    rw [h0] at hdvd
    exact NeZero.ne q (zero_dvd_iff.mp hdvd)
  have : NeZero χ.conductor := ⟨hcond_ne0⟩
  let χ₀ : DirichletCharacter ℂ χ.conductor := χ.primitiveCharacter
  have hch : changeLevel hdvd χ₀ = χ := χ.changeLevel_primitiveCharacter
  have hprim : χ₀.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hfac := DirichletCharacter.LFunction_changeLevel hdvd χ₀ (Or.inr hz_ne1)
  rw [hch, hLz] at hfac
  have hprod_ne : (∏ p ∈ q.primeFactors, (1 - χ₀ (p : ZMod χ.conductor) * (p : ℂ) ^ (-z))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hnorm_lt : ‖χ₀ (p : ZMod χ.conductor) * (p : ℂ) ^ (-z)‖ < 1 := by
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp_prime.pos, Complex.neg_re]
      have hrpow_lt : (p : ℝ) ^ (-z.re) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by linarith)
      have hchar : ‖χ₀ (p : ZMod χ.conductor)‖ ≤ 1 := norm_dirichletChar_le_one χ₀ p
      calc
        ‖χ₀ (p : ZMod χ.conductor)‖ * (p : ℝ) ^ (-z.re)
            ≤ 1 * (p : ℝ) ^ (-z.re) :=
          mul_le_mul_of_nonneg_right hchar (Real.rpow_nonneg hp_pos.le _)
        _ < 1 := by linarith
    intro h0
    have heq : χ₀ (p : ZMod χ.conductor) * (p : ℂ) ^ (-z) = 1 := by
      exact (sub_eq_zero.mp h0).symm
    rw [heq, norm_one] at hnorm_lt
    exact lt_irrefl 1 hnorm_lt
  have hL0 : χ₀.LFunction z = 0 := by
    rcases mul_eq_zero.mp hfac.symm with h0 | h0
    · exact h0
    · exact False.elim (hprod_ne h0)
  exact hPZL χ.conductor χ₀ z hprim hz0 hz1 hL0

lemma rh_of_primitiveZeroLine (hPZL : PrimitiveZeroLineProp) : RiemannHypothesis := by
  intro s hs htriv _hne1
  have h1 : (1 : DirichletCharacter ℂ 1).IsPrimitive := DirichletCharacter.isPrimitive_one_level_one
  have hL : (1 : DirichletCharacter ℂ 1).LFunction s = 0 := by
    simpa [DirichletCharacter.LFunction_modOne_eq] using hs
  have hs_lt1 : s.re < 1 := by
    by_contra hge
    exact riemannZeta_ne_zero_of_one_le_re (le_of_not_gt hge) hs
  have hs_pos : 0 < s.re := by
    by_contra hle
    have hiff := riemannZeta_eq_zero_iff_of_re_nonpos (le_of_not_gt hle)
    obtain ⟨n, hn⟩ := hiff.mp hs
    exact htriv ⟨n, hn⟩
  exact hPZL 1 1 s h1 hs_pos hs_lt1 hL

lemma eq_one_of_isPrimitive_eq_one {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hprim : χ.IsPrimitive) (h1 : χ = 1) : m = 1 := by
  rw [h1, DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hprim
  exact hprim.symm

lemma three_le_of_isPrimitive_ne_one {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hprim : χ.IsPrimitive) (hne : χ ≠ 1) : 3 ≤ m := by
  have hm0 : m ≠ 0 := NeZero.ne m
  have hm1 : m ≠ 1 := by
    intro h
    subst h
    exact hne (Subsingleton.elim χ 1)
  have hm2 : m ≠ 2 := by
    intro h
    subst h
    apply hne
    ext x
    have hx1 : x = 1 := Subsingleton.elim x 1
    subst hx1
    simp
  omega

theorem re_logDeriv_LFunction_le_s0val {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) :
    (deriv χ.LFunction (s0val : ℂ) / χ.LFunction (s0val : ℂ)).re ≤ (15 / 100 : ℝ) := by
  have hs0 : (1 : ℝ) < (s0val : ℂ).re := by
    simp only [Complex.ofReal_re]
    linarith [s0val_gt]
  have hEq : LSeries (fun n : ℕ => χ (n : ZMod m) * (ArithmeticFunction.vonMangoldt n : ℂ))
      (s0val : ℂ) = -(deriv χ.LFunction (s0val : ℂ) / χ.LFunction (s0val : ℂ)) := by
    rw [χ.deriv_LFunction_eq_deriv_LSeries hs0, χ.LFunction_eq_LSeries hs0, ← neg_div]
    exact χ.LSeries_twist_vonMangoldt_eq hs0
  have hsum_real := vonMangoldt_rpow_s0val_le.1
  have hbound_real := vonMangoldt_rpow_s0val_le.2
  have hnorm_term : ∀ n : ℕ,
      ‖LSeries.term (fun k : ℕ => χ (k : ZMod m) * (ArithmeticFunction.vonMangoldt k : ℂ))
        (s0val : ℂ) n‖ ≤ ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s0val := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      rw [LSeries.term_of_ne_zero hn, norm_div, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos hn_pos, Complex.ofReal_re]
      have hchar := norm_dirichletChar_le_one χ n
      have hnum : ‖χ (n : ZMod m)‖ * ArithmeticFunction.vonMangoldt n ≤
          ArithmeticFunction.vonMangoldt n :=
        mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg hchar
      exact div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hnr_pos.le _)
  have hsum_norm : Summable (fun n : ℕ =>
      ‖LSeries.term (fun k : ℕ => χ (k : ZMod m) * (ArithmeticFunction.vonMangoldt k : ℂ))
        (s0val : ℂ) n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_term hsum_real
  have hL_le : ‖LSeries (fun k : ℕ => χ (k : ZMod m) * (ArithmeticFunction.vonMangoldt k : ℂ))
      (s0val : ℂ)‖ ≤ (15 / 100 : ℝ) := by
    refine (norm_tsum_le_tsum_norm hsum_norm).trans ?_
    exact (hsum_norm.tsum_le_tsum hnorm_term hsum_real).trans hbound_real
  have hre_le : (deriv χ.LFunction (s0val : ℂ) / χ.LFunction (s0val : ℂ)).re ≤
      ‖deriv χ.LFunction (s0val : ℂ) / χ.LFunction (s0val : ℂ)‖ :=
    (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have hnorm_eq : ‖deriv χ.LFunction (s0val : ℂ) / χ.LFunction (s0val : ℂ)‖ =
      ‖LSeries (fun k : ℕ => χ (k : ZMod m) * (ArithmeticFunction.vonMangoldt k : ℂ))
        (s0val : ℂ)‖ := by
    rw [hEq, norm_neg]
  linarith

theorem trivial_zero_tsum_le {N : ℕ} (hN : 4 * 10 ^ 18 ≤ N) {a : ℝ} (ha : 0 ≤ a) :
    Summable (fun k : ℕ => (4 / 45 : ℝ) * Real.log (N : ℝ) * Real.exp (-(2 * (k : ℝ) + a) / 4)) ∧
    ∑' k : ℕ, (4 / 45 : ℝ) * Real.log (N : ℝ) * Real.exp (-(2 * (k : ℝ) + a) / 4) ≤
      (1 / 10000 : ℝ) * Real.sqrt (N : ℝ) := by
  have hNr : (4 * 10 ^ 18 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hL_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hr_nonneg : 0 ≤ Real.exp (-1 / 2 : ℝ) := (Real.exp_pos _).le
  have hr_lt : Real.exp (-1 / 2 : ℝ) < (2 / 3 : ℝ) := by
    have h1 : (3 / 2 : ℝ) < Real.exp (1 / 2 : ℝ) := by
      have h2 : (9 / 4 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h3 : (3 / 2 : ℝ) ^ 2 < (Real.exp (1 / 2 : ℝ)) ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
        linarith
      exact (pow_lt_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) (Real.exp_pos _).le
        (by norm_num : 2 ≠ 0)).mp h3
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg]
    rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hterm_eq : ∀ k : ℕ,
      (4 / 45 : ℝ) * Real.log (N : ℝ) * Real.exp (-(2 * (k : ℝ) + a) / 4) =
      ((4 / 45 : ℝ) * Real.log (N : ℝ) * Real.exp (-a / 4)) * (Real.exp (-1 / 2 : ℝ)) ^ k := by
    intro k
    rw [← Real.exp_nat_mul, mul_assoc ((4 / 45 : ℝ) * Real.log (N : ℝ)), ← Real.exp_add]
    congr 2
    ring
  simp_rw [hterm_eq]
  have hgeom : Summable (fun k : ℕ => (Real.exp (-1 / 2 : ℝ)) ^ k) :=
    summable_geometric_of_lt_one hr_nonneg (by linarith)
  refine ⟨hgeom.mul_left _, ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg (by linarith)]
  have hexp_a : Real.exp (-a / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hinv_le : (1 - Real.exp (-1 / 2 : ℝ))⁻¹ ≤ 3 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hL_le : Real.log (N : ℝ) ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNpos (1 / 4 : ℝ))
    rw [Real.log_rpow hNpos] at h1
    linarith
  have hN_pow_quarter : (40000 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (40000 : ℝ) ^ (4 : ℕ) ≤ ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul hNpos.le]
      norm_num
      linarith
    exact (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 40000)
      (Real.rpow_nonneg hNpos.le _) (by norm_num : 4 ≠ 0)).mp h1
  have hq : 40000 * (N : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = (1 / 4 : ℝ) + (1 / 4 : ℝ) by norm_num, Real.rpow_add hNpos]
    exact mul_le_mul_of_nonneg_right hN_pow_quarter (Real.rpow_nonneg hNpos.le _)
  have hstep1 : (4 / 45 : ℝ) * Real.log (N : ℝ) * Real.exp (-a / 4) ≤ (4 / 45 : ℝ) * Real.log (N : ℝ) :=
    mul_le_of_le_one_right (by positivity) hexp_a
  have hstep2 : ((4 / 45 : ℝ) * Real.log (N : ℝ) * Real.exp (-a / 4)) * (1 - Real.exp (-1 / 2 : ℝ))⁻¹ ≤
      ((4 / 45 : ℝ) * Real.log (N : ℝ)) * 3 :=
    mul_le_mul hstep1 hinv_le (inv_nonneg.mpr (by linarith)) (by positivity)
  linarith [Real.rpow_nonneg hNpos.le (1 / 4 : ℝ)]

theorem smoothing_time_err_le {N : ℕ} (hN : 4 * 10 ^ 18 ≤ N) :
    (∑ b ∈ Finset.Ico 1 N, ArithmeticFunction.vonMangoldt b * (1 / (N : ℝ))) ≤
      (1 / 10000 : ℝ) * Real.sqrt (N : ℝ) := by
  have hNr : (4 * 10 ^ 18 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hterm : ∀ b ∈ Finset.Ico 1 N,
      ArithmeticFunction.vonMangoldt b * (1 / (N : ℝ)) ≤ Real.log (N : ℝ) / (N : ℝ) := by
    intro b hb
    rw [Finset.mem_Ico] at hb
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb.1
    have hb_le : (b : ℝ) ≤ (N : ℝ) := by exact_mod_cast hb.2.le
    have hlam : ArithmeticFunction.vonMangoldt b ≤ Real.log (N : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hb_pos hb_le)
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hlam hNpos.le
  have hsum_le : ∑ b ∈ Finset.Ico 1 N, ArithmeticFunction.vonMangoldt b * (1 / (N : ℝ)) ≤
      Real.log (N : ℝ) := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hcard : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
    calc
      ((N - 1 : ℕ) : ℝ) * (Real.log (N : ℝ) / (N : ℝ))
          ≤ (N : ℝ) * (Real.log (N : ℝ) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard (div_nonneg (Real.log_nonneg (by linarith)) hNpos.le)
      _ = Real.log (N : ℝ) := mul_div_cancel₀ _ hNpos.ne'
  have hL_le : Real.log (N : ℝ) ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNpos (1 / 4 : ℝ))
    rw [Real.log_rpow hNpos] at h1
    linarith
  have hN_pow_quarter : (40000 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (40000 : ℝ) ^ (4 : ℕ) ≤ ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul hNpos.le]
      norm_num
      linarith
    exact (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 40000)
      (Real.rpow_nonneg hNpos.le _) (by norm_num : 4 ≠ 0)).mp h1
  have hq : 40000 * (N : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = (1 / 4 : ℝ) + (1 / 4 : ℝ) by norm_num, Real.rpow_add hNpos]
    exact mul_le_mul_of_nonneg_right hN_pow_quarter (Real.rpow_nonneg hNpos.le _)
  linarith [Real.rpow_nonneg hNpos.le (1 / 4 : ℝ)]

end AlcDirectBridge
