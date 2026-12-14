import Conjectures.Cuts.Task636e1b9182c92dbd48d71a41
import Conjectures.Erdos.P1201
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart001
import Conjectures.Goldbach.MertensSmallRangeCert
import Conjectures.Goldbach.RhSchoenfeldPsi
import Main
import Mathlib
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.NormNum.Prime

/- Copyright (c) 2026 Christopher Atherfold, Maxim Gerspach, Jad Hamdan.
Released under the Apache License, Version 2.0 (repository LICENSE).
Source: https://github.com/MaximGerspach/low-moments-extended-rademacher
Revision cc21674259519107483483117f4e7fc042c5ad7b. Adapted to the 4.36 library. -/

/- Source: PrimeNumberTheoremAnd.BrunTitchmarsh -/
section HarperUnit63

end HarperUnit63

/- Source: PrimeNumberTheoremAnd.IEANTN.Mertens -/
section HarperUnit64
namespace Mertens
export ExternalArithmetic.Mertens (E₁ E₁p E₂p M γ M_eq_summable M_eq_summand M_eq_summand_bound
  sum_M_eq_summand_le sum_log_prime_div_eq sum_log_prime_div_eq_log sum_prime_div_eq
  sum_prime_div_eq_log_log tsum_M_eq_summand_eq)
namespace E₁
export ExternalArithmetic.Mertens.E₁ (le nonneg)
end E₁
namespace E₁p
export ExternalArithmetic.Mertens.E₁p (le)
end E₁p
namespace E₂p
export ExternalArithmetic.Mertens.E₂p (abs_le)
end E₂p
namespace M
export ExternalArithmetic.Mertens.M (eq)
end M
namespace γ
export ExternalArithmetic.Mertens.γ (eq_eulerMascheroni)
end γ
end Mertens
end HarperUnit64

/- Source: PrimeNumberTheoremAnd.EulerMascheroniBounds -/
section HarperUnit65
lemma hγ_lo : (0.577215 : ℝ) ≤ Real.eulerMascheroniConstant := by
  linarith [SmallRangeInputs.gammaBound.1]

lemma hγ_hi : Real.eulerMascheroniConstant ≤ 0.577216 := by
  linarith [SmallRangeInputs.gammaBound.2]
end HarperUnit65

/- Source: PrimeNumberTheoremAnd.MediumPNT -/
section HarperUnit66
open Filter Asymptotics Chebyshev Real

theorem MediumPNT : ∃ c > 0, (ψ - id) =O[atTop]
    fun (x : ℝ) ↦ x * exp (-c * log x ^ ((1 : ℝ) / 10)) := by
  have hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
    intro s hs hs1
    simpa only [DirichletCharacter.LFunction_modOne_eq] using
      LFunction_ne_zero_of_half_lt_re 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hs1)
  have hlog := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : 0 < (1:ℝ)/6)).bound (c := 1) (by norm_num)
  refine ⟨1 / 3, by norm_num, isBigO_iff.2 ⟨1, ?_⟩⟩
  filter_upwards [eventually_ge_atTop (74 : ℝ), hlog] with x hx hlogx
  have hx0 : 0 < x := by linarith
  have hL : 1 ≤ log x := by
    rw [← Real.exp_le_exp, Real.exp_log hx0]
    linarith [Real.exp_one_lt_d9]
  have hψ := Conjectures.Goldbach.RhSchoenfeldPsi hRH x (by linarith)
  have hpsiId : Chebyshev.psi x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n := by
    change ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, _ = _
    congr 1
  rw [← hpsiId] at hψ
  have hpow : log x ^ 2 ≤ x ^ ((1:ℝ)/6) := by
    simpa only [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (log x)),
      abs_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] using hlogx
  have hden : 1 ≤ 8 * Real.pi := by linarith [Real.pi_gt_three]
  have hmul : Real.sqrt x * log x ^ 2 / (8 * Real.pi) ≤ x ^ ((2:ℝ)/3) := calc
    _ ≤ Real.sqrt x * log x ^ 2 := div_le_self (by positivity) hden
    _ ≤ Real.sqrt x * (x ^ ((1:ℝ)/6)) := mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)
    _ = x ^ ((2:ℝ)/3) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]; norm_num
  have he : x ^ ((2:ℝ)/3) ≤ x * exp (-(1/3:ℝ) * log x ^ ((1:ℝ)/10)) := by
    rw [Real.rpow_def_of_pos hx0]
    nth_rw 2 [← Real.exp_log hx0]
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [Real.rpow_le_self_of_one_le hL (by norm_num : (1:ℝ)/10 ≤ 1)]
  simpa [Real.norm_eq_abs, abs_of_pos hx0, abs_of_nonneg (mul_nonneg hx0.le (Real.exp_pos _).le)] using (hψ.trans (hmul.trans he))
end HarperUnit66

/- Source: PrimeNumberTheoremAnd.IEANTN.SecondaryDefinitions -/
section HarperUnit67

end HarperUnit67

/- Source: RMF.NumberTheory.MertensExplicit -/
section HarperUnit68
namespace RMF

open Real Finset

lemma mertens_error_const_le : Real.log 4 + 6 + Mertens.E₁ ≤ 9.0028 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  linarith [Mertens.E₁.le, Real.log_two_lt_d9]

lemma mertens_summand_eq {n : ℕ} (hn : n.Prime) :
    Mertens.M_eq_summand n = Real.log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ) := if_pos hn

lemma mertens_summand_nonpos (n : ℕ) : Mertens.M_eq_summand n ≤ 0 := by
  unfold Mertens.M_eq_summand
  split_ifs with hn
  · have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.two_le
    have hinv : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    have hpos : (0 : ℝ) < 1 - 1 / (n : ℝ) := by linarith
    linarith [Real.log_le_sub_one_of_pos hpos]
  · exact le_rfl

lemma mertens_const_le_add_sum (s : Finset ℕ) :
    Mertens.M ≤ Real.eulerMascheroniConstant + ∑ n ∈ s, Mertens.M_eq_summand n := by
  have hneg : Summable fun n ↦ -Mertens.M_eq_summand n := Mertens.M_eq_summable.neg
  have h := hneg.sum_le_tsum s fun i _ ↦ neg_nonneg.mpr (mertens_summand_nonpos i)
  rw [tsum_neg, Mertens.tsum_M_eq_summand_eq, Mertens.γ.eq_eulerMascheroni,
    sum_neg_distrib] at h
  linarith

lemma eulerMascheroni_lt : Real.eulerMascheroniConstant < 0.5777039 := by
  linarith [hγ_hi]

lemma log_one_sub_add_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    Real.log (1 - x) + x ≤ -(x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 4) + x ^ 5 / (1 - x) := by
  have habs : |x| = x := abs_of_pos hx0
  have hlt : |x| < 1 := by rw [habs]; linarith
  have key := Real.abs_log_sub_add_sum_range_le hlt 4
  rw [habs] at key
  have hup := (abs_le.mp key).2
  norm_num [Finset.sum_range_succ] at hup
  linarith

lemma mertens_summand_le {n : ℕ} (hn : n.Prime) :
    Mertens.M_eq_summand n
      ≤ -(1 / (2 * (n : ℝ) ^ 2) + 1 / (3 * (n : ℝ) ^ 3) + 1 / (4 * (n : ℝ) ^ 4))
        + 1 / ((n : ℝ) ^ 4 * ((n : ℝ) - 1)) := by
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.two_le
  have hx0 : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hx1 : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
  have hne : (n : ℝ) ≠ 0 := by positivity
  have hne1 : (n : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  rw [mertens_summand_eq hn]
  refine (log_one_sub_add_le hx0 hx1).trans (le_of_eq ?_)
  field_simp

lemma mertens_summand_le' (p : ℕ) (hp : p.Prime) (c : ℝ)
    (hc : -(1 / (2 * (p : ℝ) ^ 2) + 1 / (3 * (p : ℝ) ^ 3) + 1 / (4 * (p : ℝ) ^ 4))
      + 1 / ((p : ℝ) ^ 4 * ((p : ℝ) - 1)) ≤ c) :
    Mertens.M_eq_summand p ≤ c :=
  (mertens_summand_le hp).trans hc

lemma sum_mertens_summand_le :
    ∑ n ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47} : Finset ℕ),
      Mertens.M_eq_summand n ≤ -0.31366 := by
  have e2 : Mertens.M_eq_summand 2 = 1 / 2 - Real.log 2 := by
    rw [mertens_summand_eq Nat.prime_two,
      show (1 : ℝ) - 1 / ((2 : ℕ) : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    ring
  have e3 : Mertens.M_eq_summand 3 = 1 / 3 + Real.log 2 - Real.log 3 := by
    rw [mertens_summand_eq (by norm_num),
      show (1 : ℝ) - 1 / ((3 : ℕ) : ℝ) = (2 : ℝ) / 3 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    norm_num
    ring
  have e5 : Mertens.M_eq_summand 5 = 1 / 5 + 2 * Real.log 2 - Real.log 5 := by
    rw [mertens_summand_eq (by norm_num),
      show (1 : ℝ) - 1 / ((5 : ℕ) : ℝ) = (2 : ℝ) ^ 2 / 5 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    norm_num
    ring
  have h7 : Mertens.M_eq_summand 7 ≤ -0.0112106 :=
    mertens_summand_le' 7 (by norm_num) _ (by norm_num)
  have h11 : Mertens.M_eq_summand 11 ≤ -0.00439291 :=
    mertens_summand_le' 11 (by norm_num) _ (by norm_num)
  have h13 : Mertens.M_eq_summand 13 ≤ -0.00311613 :=
    mertens_summand_le' 13 (by norm_num) _ (by norm_num)
  have h17 : Mertens.M_eq_summand 17 ≤ -0.00180019 :=
    mertens_summand_le' 17 (by norm_num) _ (by norm_num)
  have h19 : Mertens.M_eq_summand 19 ≤ -0.00143513 :=
    mertens_summand_le' 19 (by norm_num) _ (by norm_num)
  have h23 : Mertens.M_eq_summand 23 ≤ -0.0009733 :=
    mertens_summand_le' 23 (by norm_num) _ (by norm_num)
  have h29 : Mertens.M_eq_summand 29 ≤ -0.0006085 :=
    mertens_summand_le' 29 (by norm_num) _ (by norm_num)
  have h31 : Mertens.M_eq_summand 31 ≤ -0.00053171 :=
    mertens_summand_le' 31 (by norm_num) _ (by norm_num)
  have h37 : Mertens.M_eq_summand 37 ≤ -0.00037192 :=
    mertens_summand_le' 37 (by norm_num) _ (by norm_num)
  have h41 : Mertens.M_eq_summand 41 ≤ -0.00030235 :=
    mertens_summand_le' 41 (by norm_num) _ (by norm_num)
  have h43 : Mertens.M_eq_summand 43 ≤ -0.00027467 :=
    mertens_summand_le' 43 (by norm_num) _ (by norm_num)
  have h47 : Mertens.M_eq_summand 47 ≤ -0.0002296 :=
    mertens_summand_le' 47 (by norm_num) _ (by norm_num)
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  linarith [Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]

theorem mertens_const_le : Mertens.M ≤ 0.2641 := by
  have h := mertens_const_le_add_sum
    ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47} : Finset ℕ)
  linarith [eulerMascheroni_lt, sum_mertens_summand_le]

theorem sum_primesBelow_inv_le {y : ℕ} (hy : 2 ≤ y) :
    ∑ p ∈ Nat.primesBelow y, ((p : ℝ))⁻¹
      ≤ Real.log (Real.log y) + 0.2641 + 9.003 / Real.log y := by
  have hy2 : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hlog : (0 : ℝ) < Real.log y := Real.log_pos (by linarith)
  have hsub : Nat.primesBelow y ⊆ {p ∈ Finset.Ioc 0 y | p.Prime} := by
    intro p hp
    rw [Nat.mem_primesBelow] at hp
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨hp.2.pos, hp.1.le⟩, hp.2⟩
  have hstep : ∑ p ∈ Nat.primesBelow y, ((p : ℝ))⁻¹
      ≤ ∑ p ∈ {p ∈ Finset.Ioc 0 y | p.Prime}, ((p : ℝ))⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ by positivity
  have hkey : ∑ p ∈ {p ∈ Finset.Ioc 0 y | p.Prime}, ((p : ℝ))⁻¹
      = Real.log (Real.log y) + Mertens.M + Mertens.E₂p (y : ℝ) := by
    have h := Mertens.sum_prime_div_eq (y : ℝ)
    rw [Nat.floor_natCast] at h
    rw [← h]
    exact Finset.sum_congr rfl fun p _ ↦ (one_div _).symm
  have hnum : Real.log 4 + 6 + Mertens.E₁ ≤ 9.003 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith [Mertens.E₁.le, Real.log_two_lt_d9]
  have hE : Mertens.E₂p (y : ℝ) ≤ 9.003 / Real.log y :=
    calc Mertens.E₂p (y : ℝ) ≤ |Mertens.E₂p (y : ℝ)| := le_abs_self _
      _ ≤ (Real.log 4 + 6 + Mertens.E₁) / Real.log y := Mertens.E₂p.abs_le hy2
      _ ≤ 9.003 / Real.log y := by gcongr
  linarith [mertens_const_le]

end RMF
end HarperUnit68

/- Source: PrimeNumberTheoremAnd.IEANTN.RosserSchoenfeld.RosserSchoenfeldPrime -/
section HarperUnit69
namespace RS_prime

open scoped Topology
open Chebyshev Finset Nat Real MeasureTheory Filter Asymptotics

theorem pntBigO : (θ - id) =O[atTop] fun (x : ℝ) ↦ x / log x ^ 2 := by
  obtain ⟨c, hc⟩ := MediumPNT
  have hl : (ψ - id) =O[atTop] fun (x : ℝ) ↦ x / log x ^ 2 := by
    have h_exp : (fun x : ℝ => exp (-c * (log x) ^ (1 / 10 : ℝ))) =O[atTop]
      (fun x : ℝ => (log x) ^ (-2 : ℝ)) := by
      
      have h_exp : Tendsto (fun x : ℝ => exp (-c * (log x) ^ (1 / 10 : ℝ)) * (log x) ^ 2)
        atTop (𝓝 0) := by
        suffices h_y : Tendsto (fun y : ℝ => exp (-c * y) * y ^ 20) atTop (nhds 0) by
          have h_subst : Tendsto (fun x : ℝ => exp (-c * (log x) ^ (1 / 10 : ℝ)) *
          ((log x) ^ (1 / 10 : ℝ)) ^ 20) atTop (𝓝 0) :=
          h_y.comp (tendsto_rpow_atTop (by norm_num) |> Tendsto.comp <| tendsto_log_atTop)
          refine h_subst.congr' ?_
          filter_upwards [eventually_gt_atTop 1] with x hx
          rw [← rpow_natCast, ← rpow_mul (log_nonneg hx.le)]
          norm_num
        suffices h_z : Tendsto (fun z : ℝ => exp (-z) * (z / c) ^ 20) atTop (nhds 0) by
          convert h_z.comp (tendsto_id.const_mul_atTop hc.1) using 2
          norm_num [hc.1.ne']
        convert (tendsto_pow_mul_exp_neg_atTop_nhds_zero 20).div_const (c ^ 20) using 2 <;> ring
      rw [isBigO_iff]
      obtain ⟨M, hM⟩ := eventually_atTop.mp (h_exp.eventually (Metric.ball_mem_nhds _ zero_lt_one))
      norm_cast
      norm_num
      refine ⟨1, Max.max M 2, fun x hx => ?_⟩
      rw [← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos <| log_pos <| by grind [le_max_right M 2])]
      have := abs_lt.mp (hM x <| le_trans (le_max_left M 2) hx)
      norm_num at *
      nlinarith
    refine hc.2.trans ?_
    convert! (isBigO_refl (fun x : ℝ => x) atTop).mul h_exp using 2
    simp [field]
  have : θ - id = (ψ - id) + (θ - ψ) := by ring
  refine this ▸ hl.add (isBigO_iff.2 ⟨432, ?_⟩)
  filter_upwards [Ioi_mem_atTop 1] with x hx
  simp only [Pi.sub_apply, norm_eq_abs, norm_div, norm_pow, sq_abs, mul_div]
  have nonnegx : 0 ≤ x := by grind
  calc
  _ ≤ 2 * √x * log x := by rw [← neg_sub, abs_neg]; exact abs_psi_sub_theta_le_sqrt_mul_log hx.le
  _ ≤ _ := by
    rw [le_div_iff₀ (sq_pos_of_pos (log_pos hx)), mul_assoc, ← pow_succ' _ 2]
    simp only [reduceAdd]
    have : log x ^ 3 ≤ 216 * x ^ (1 / 2 : ℝ) := by
      have := rpow_le_rpow (log_nonneg hx.le) (log_le_rpow_div nonnegx
        (by grind : 0 < 1 / (6 : ℝ))) (by grind : 0 ≤ (3 : ℝ))
      simp only [rpow_ofNat, one_div, div_inv_eq_mul, mul_comm,
        mul_rpow (by grind : 0 ≤ (6 : ℝ)) (rpow_nonneg nonnegx _), ← rpow_mul nonnegx] at this
      norm_num at this
      exact this
    have := mul_le_mul_of_nonneg_left this (mul_nonneg (by simp : 0 ≤ (2 : ℝ)) (by simp : 0 ≤ √x))
    rw [← sqrt_eq_rpow, mul_comm 216 √x, ← mul_assoc, mul_assoc 2 √x √x, mul_self_sqrt nonnegx,
      ← mul_comm 216, ← mul_assoc] at this
    nth_rewrite 3 [← abs_of_nonneg nonnegx] at this
    norm_num at this
    exact this

theorem pnt : ∃ C ≥ 0, ∀ x ≥ 2, |θ x - x| ≤ C * x / log x ^ 2 := by
  obtain ⟨c, hc⟩ := isBigO_iff'.1 pntBigO
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc.2
  by_cases! hn : 2 ≤ N
  · refine ⟨max c (4 * (θ N + N)), le_max_of_le_left hc.1.le, fun x hx => ?_⟩
    by_cases! h : x ≤ N
    · suffices |θ x - x| * log x ^ 2 / x ≤ 4 * (θ N + N) from by
        rw [le_div_iff₀ (sq_pos_of_pos (log_pos (by linarith))), ← div_le_iff₀ (by linarith)]
        exact this.trans (le_max_right c (4 * (θ N + N)))
      have : |θ x - x| ≤ θ N + N := calc
        _ ≤ |θ x| + |x| := abs_sub _ _
        _ = θ x + x := by rw [abs_of_nonneg (theta_nonneg _), abs_of_nonneg (by linarith)]
        _ ≤ _ := by gcongr
      calc
      _ ≤ (θ N + N) * log x ^ 2 / x := by gcongr
      _ ≤ (θ N + N) * (x ^ (1 / 2 : ℝ) / (1 / 2)) ^ 2 / x := by
        gcongr
        · exact log_nonneg (by linarith)
        · exact log_le_rpow_div (by linarith) (by linarith)
      _ = _ := by rw [← sqrt_eq_rpow, div_pow, sq_sqrt (by linarith)]; field_simp; ring
    · simpa [abs_of_nonneg (by grind : 0 ≤ x), mul_div] using (hN x h.le).trans <|
        mul_le_mul_of_nonneg_right (le_max_left c (4 * (θ N + N))) (norm_nonneg _)
  · refine ⟨c, hc.1.le, fun x hx => ?_⟩
    simpa [abs_of_nonneg (by grind : 0 ≤ x), mul_div] using hN x (hn.le.trans hx)
end RS_prime
end HarperUnit69

/- Source: RMF.NumberTheory.MertensBlockUniform -/
section HarperUnit70
namespace RMF

open Finset

lemma log_le_mul_log_two_add_div (n : ℕ) {w : ℝ} (hw : 0 < w) :
    Real.log w ≤ n * Real.log 2 + w / 2 ^ n - 1 := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hw h2)
  rw [Real.log_div hw.ne' h2.ne', Real.log_pow] at h
  linarith

lemma half_sub_log_le_half_sub_log {v V : ℝ} (hv : 2 ≤ v) (hvV : v ≤ V) :
    v / 2 - Real.log v ≤ V / 2 - Real.log V := by
  have hv0 : (0 : ℝ) < v := by linarith
  have hV0 : (0 : ℝ) < V := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hV0 hv0)
  rw [Real.log_div hV0.ne' hv0.ne'] at h
  have he : V / v - 1 = (V - v) / v := by field_simp
  have hd : (V - v) / v ≤ (V - v) / 2 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) hv
  rw [he] at h
  linarith

lemma log_eight : Real.log 8 = 3 * Real.log 2 := by
  rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
  push_cast
  ring

lemma log_eight_point_six_gt : (2.1492 : ℝ) ≤ Real.log 8.6 := by
  have h1 : Real.log (8.6 : ℝ) = Real.log 8 + Real.log 1.075 := by
    rw [show (8.6 : ℝ) = 8 * 1.075 by norm_num]
    exact Real.log_mul (by norm_num) (by norm_num)
  have h4 : (1 : ℝ) - (1.075 : ℝ)⁻¹ ≤ Real.log 1.075 :=
    Real.one_sub_inv_le_log_of_pos (by norm_num)
  have h5 : (1 : ℝ) - (1.075 : ℝ)⁻¹ = 3 / 43 := by norm_num
  rw [h1, log_eight]
  linarith [Real.log_two_gt_d9]

lemma log_sixty_four : Real.log 64 = 6 * Real.log 2 := by
  rw [show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.log_pow]
  push_cast
  ring

lemma log_nine_point_seven_five_lt : Real.log 9.75 ≤ 2.2826416 := by
  have h1 : Real.log ((8 : ℝ) * (39 / 32)) = Real.log 8 + Real.log (39 / 32) :=
    Real.log_mul (by norm_num) (by norm_num)
  rw [show (8 : ℝ) * (39 / 32) = 9.75 by norm_num] at h1
  have h2 : Real.log (39 / 32 : ℝ) ≤ Real.log ((1.0508 : ℝ) ^ (4 : ℕ)) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h2
  push_cast at h2
  have h3 : Real.log (1.0508 : ℝ) ≤ 1.0508 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  rw [h1, log_eight]
  linarith [Real.log_two_lt_d9]

lemma log_seventy_two : Real.log 72 = 3 * Real.log 2 + 2 * Real.log 3 := by
  have h1 : Real.log (72 : ℝ) = Real.log 8 + Real.log 9 := by
    rw [show (72 : ℝ) = 8 * 9 by norm_num]
    exact Real.log_mul (by norm_num) (by norm_num)
  have h2 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast
    ring
  rw [h1, log_eight, h2]

lemma two_div_le_log_add_one_sub_log_sub_one {t : ℝ} (ht : 2 ≤ t) :
    2 / t ≤ Real.log (t + 1) - Real.log (t - 1) := by
  have ht0 : (0 : ℝ) < t := by linarith
  have ht1 : (0 : ℝ) < t - 1 := by linarith
  have ht2 : (0 : ℝ) < t + 1 := by linarith
  have hx0 : (0 : ℝ) < 2 / t := by positivity
  have habs : |2 / t| ≤ 1 := by
    rw [abs_of_pos hx0, div_le_one ht0]
    linarith
  have hb := Real.exp_bound habs (n := 3) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 3, (2 / t) ^ m / (Nat.factorial m)
      = 1 + 2 / t + (2 / t) ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum, abs_of_pos hx0] at hb
  have hb' : Real.exp (2 / t) - (1 + 2 / t + (2 / t) ^ 2 / 2) ≤ (2 / t) ^ 3 * (2 / 9) := by
    refine (abs_le.1 hb).2.trans (le_of_eq ?_)
    norm_num [Nat.factorial]
  have hkey : 1 + 2 / t + (2 / t) ^ 2 / 2 + (2 / t) ^ 3 * (2 / 9) ≤ (t + 1) / (t - 1) := by
    rw [← sub_nonneg]
    have heq : (t + 1) / (t - 1) - (1 + 2 / t + (2 / t) ^ 2 / 2 + (2 / t) ^ 3 * (2 / 9))
        = (2 * t + 16) / (9 * t ^ 3 * (t - 1)) := by
      field_simp
      ring
    rw [heq]
    exact div_nonneg (by linarith) (mul_nonneg (by positivity) (by linarith))
  have hexp : Real.exp (2 / t) ≤ (t + 1) / (t - 1) := by linarith
  have h := (Real.le_log_iff_exp_le (div_pos ht2 ht1)).2 hexp
  rwa [Real.log_div ht2.ne' ht1.ne'] at h

lemma sum_prime_Ioc_inv_le_half_log_aux {y : ℕ} (hy : 2 ≤ y) (z : ℕ) (hz : y ≤ z) :
    (∑ p ∈ Finset.Ioc y z with Nat.Prime p, (1 : ℝ) / p)
      ≤ (Real.log ((2 * ((z + 1) / 2) : ℕ) : ℝ) - Real.log (y : ℝ)) / 2 := by
  induction z, hz using Nat.le_induction with
  | base =>
    have hy0 : (0 : ℝ) < (y : ℝ) := by
      have h : 0 < y := by omega
      exact_mod_cast h
    have h1 : (y : ℝ) ≤ ((2 * ((y + 1) / 2) : ℕ) : ℝ) := by
      have h : y ≤ 2 * ((y + 1) / 2) := by omega
      exact_mod_cast h
    have h2 := Real.log_le_log hy0 h1
    simp only [Finset.Ioc_self, Finset.filter_empty, Finset.sum_empty]
    linarith
  | succ z hz ih =>
    have hz2 : 2 ≤ z := le_trans hy hz
    have hsplit : (∑ p ∈ Finset.Ioc y (z + 1) with Nat.Prime p, (1 : ℝ) / p)
        = (∑ p ∈ Finset.Ioc y z with Nat.Prime p, (1 : ℝ) / p)
          + (if Nat.Prime (z + 1) then (1 : ℝ) / ((z : ℝ) + 1) else 0) := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_Ioc_succ_top hz]
      push_cast
      ring
    by_cases hp : Nat.Prime (z + 1)
    · have hze : z % 2 = 0 := by
        by_contra hcon
        have hev : Even (z + 1) := by
          rw [Nat.even_iff]
          omega
        have h := (Nat.Prime.even_iff hp).1 hev
        omega
      have hL : ((2 * ((z + 1) / 2) : ℕ) : ℝ) = (z : ℝ) := by
        have h : 2 * ((z + 1) / 2) = z := by omega
        rw [h]
      have hR : ((2 * ((z + 1 + 1) / 2) : ℕ) : ℝ) = (z : ℝ) + 2 := by
        have h : 2 * ((z + 1 + 1) / 2) = z + 2 := by omega
        rw [h]
        push_cast
        ring
      have hzR : (2 : ℝ) ≤ (z : ℝ) + 1 := by
        have h : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz2
        linarith
      have hkey := two_div_le_log_add_one_sub_log_sub_one hzR
      rw [show (z : ℝ) + 1 + 1 = (z : ℝ) + 2 by ring,
        show (z : ℝ) + 1 - 1 = (z : ℝ) by ring] at hkey
      rw [hL] at ih
      rw [hsplit, if_pos hp, hR]
      have hhalf : (1 : ℝ) / ((z : ℝ) + 1) = 2 / ((z : ℝ) + 1) / 2 := by
        field_simp
      rw [hhalf]
      linarith
    · rw [hsplit, if_neg hp, add_zero]
      refine ih.trans ?_
      have h1 : ((2 * ((z + 1) / 2) : ℕ) : ℝ) ≤ ((2 * ((z + 1 + 1) / 2) : ℕ) : ℝ) := by
        have h : 2 * ((z + 1) / 2) ≤ 2 * ((z + 1 + 1) / 2) := by omega
        exact_mod_cast h
      have h2 : (0 : ℝ) < ((2 * ((z + 1) / 2) : ℕ) : ℝ) := by
        have h : 0 < 2 * ((z + 1) / 2) := by omega
        exact_mod_cast h
      have h3 := Real.log_le_log h2 h1
      linarith

lemma sum_prime_Ioc_inv_le_half_log {y z : ℕ} (hy : 2 ≤ y) (hyz : y ≤ z) :
    (∑ p ∈ Finset.Ioc y z with Nat.Prime p, (1 : ℝ) / p)
      ≤ (Real.log ((z : ℝ) + 1) - Real.log (y : ℝ)) / 2 := by
  refine (sum_prime_Ioc_inv_le_half_log_aux hy z hyz).trans ?_
  have h1 : ((2 * ((z + 1) / 2) : ℕ) : ℝ) ≤ (z : ℝ) + 1 := by
    have h : 2 * ((z + 1) / 2) ≤ z + 1 := by omega
    calc ((2 * ((z + 1) / 2) : ℕ) : ℝ) ≤ ((z + 1 : ℕ) : ℝ) := by exact_mod_cast h
      _ = (z : ℝ) + 1 := by push_cast; ring
  have h2 : (0 : ℝ) < ((2 * ((z + 1) / 2) : ℕ) : ℝ) := by
    have h : 0 < 2 * ((z + 1) / 2) := by omega
    exact_mod_cast h
  have h3 := Real.log_le_log h2 h1
  linarith

lemma sum_le_sum_prime_Ioc_zero {y : ℕ} (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≤ y) :
    ∑ p ∈ s, (1 : ℝ) / p ≤ ∑ p ∈ Finset.Ioc 0 y with Nat.Prime p, (1 : ℝ) / p := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => by positivity
  intro p hp
  obtain ⟨h1, h2⟩ := hs p hp
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨⟨h1.pos, h2⟩, h1⟩

lemma half_le_sum_prime_Ioc_zero {y : ℕ} (hy : 2 ≤ y) :
    (1 : ℝ) / 2 ≤ ∑ p ∈ Finset.Ioc 0 y with Nat.Prime p, (1 : ℝ) / p := by
  refine le_trans (le_of_eq ?_) (sum_le_sum_prime_Ioc_zero ({2} : Finset ℕ) ?_)
  · rw [Finset.sum_singleton]
    norm_num
  · intro p hp
    simp only [Finset.mem_singleton] at hp
    subst hp
    exact ⟨by norm_num, hy⟩

lemma sum_prime_Ioc_zero_ge_eleven {y : ℕ} (hy : 11 ≤ y) :
    (1.267 : ℝ) ≤ ∑ p ∈ Finset.Ioc 0 y with Nat.Prime p, (1 : ℝ) / p := by
  refine le_trans ?_ (sum_le_sum_prime_Ioc_zero ({2, 3, 5, 7, 11} : Finset ℕ) ?_)
  · repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    norm_num
  · intro p hp
    fin_cases hp <;> exact ⟨by norm_num, by omega⟩

lemma sum_prime_Ioc_zero_ge_seventy_three {y : ℕ} (hy : 73 ≤ y) :
    (1.756 : ℝ) ≤ ∑ p ∈ Finset.Ioc 0 y with Nat.Prime p, (1 : ℝ) / p := by
  refine le_trans ?_ (sum_le_sum_prime_Ioc_zero
    ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73} :
      Finset ℕ) ?_)
  · repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    norm_num
  · intro p hp
    fin_cases hp <;> exact ⟨by norm_num, by omega⟩

lemma log_log_sub_sum_prime_le {y : ℕ} (hy : 2 ≤ y) (hy' : Real.log (y : ℝ) ≤ 9.75) :
    Real.log (Real.log (y : ℝ)) - (∑ p ∈ Finset.Ioc 0 y with Nat.Prime p, (1 : ℝ) / p)
      ≤ 0.535 := by
  have hy2 : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hly : (0 : ℝ) < Real.log (y : ℝ) := Real.log_pos (by linarith)
  rcases le_or_gt y 10 with h10 | h10
  · have hyR : (y : ℝ) ≤ 10 := by exact_mod_cast h10
    have hlog10 : Real.log (y : ℝ) ≤ 2.3025851 := by
      have h := Real.log_le_log (by linarith : (0 : ℝ) < (y : ℝ)) hyR
      have he : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := Real.log_ten_eq
      linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
    have h4 := log_le_mul_log_two_add_div 2 hly
    have hS := half_le_sum_prime_Ioc_zero hy
    push_cast at h4
    norm_num at h4
    linarith [Real.log_two_lt_d9]
  · rcases le_or_gt y 72 with h72 | h72
    · have hyR : (y : ℝ) ≤ 72 := by exact_mod_cast h72
      have hlog72 : Real.log (y : ℝ) ≤ 4.2766662 := by
        have h := Real.log_le_log (by linarith : (0 : ℝ) < (y : ℝ)) hyR
        linarith [log_seventy_two, Real.log_two_lt_d9, Real.log_three_lt_d9]
      have h4 := log_le_mul_log_two_add_div 2 hly
      have hS := sum_prime_Ioc_zero_ge_eleven h10
      push_cast at h4
      norm_num at h4
      linarith [Real.log_two_lt_d9]
    · have h4 : Real.log (Real.log (y : ℝ)) ≤ Real.log 9.75 := Real.log_le_log hly hy'
      have hS := sum_prime_Ioc_zero_ge_seventy_three h72
      linarith [log_nine_point_seven_five_lt]

theorem sum_prime_Ioc_inv_le_of_log_le' {y z : ℕ} {Λ : ℝ} (hy : 2 ≤ y) (hyz : y ≤ z)
    (hΛ : 1 ≤ Λ) (hlog : Real.log z ≤ Λ * Real.log y) :
    (∑ p ∈ Finset.Ioc y z with Nat.Prime p, (1 : ℝ) / p) ≤ Real.log Λ + 1.86 := by
  have hy2 : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hyzR : (y : ℝ) ≤ (z : ℝ) := by exact_mod_cast hyz
  have hz2 : (2 : ℝ) ≤ (z : ℝ) := le_trans hy2 hyzR
  have hly : (0 : ℝ) < Real.log (y : ℝ) := Real.log_pos (by linarith)
  have hlyz : Real.log (y : ℝ) ≤ Real.log (z : ℝ) := Real.log_le_log (by linarith) hyzR
  have hlz : (0 : ℝ) < Real.log (z : ℝ) := lt_of_lt_of_le hly hlyz
  have hΛ0 : (0 : ℝ) < Λ := lt_of_lt_of_le zero_lt_one hΛ
  have hmain : Real.log (Real.log (z : ℝ)) ≤ Real.log Λ + Real.log (Real.log (y : ℝ)) := by
    have h := Real.log_le_log hlz hlog
    rwa [Real.log_mul (ne_of_gt hΛ0) (ne_of_gt hly)] at h
  have hsum : (∑ p ∈ Finset.Ioc 0 y with Nat.Prime p, (1 : ℝ) / p)
      + (∑ p ∈ Finset.Ioc y z with Nat.Prime p, (1 : ℝ) / p)
      = ∑ p ∈ Finset.Ioc 0 z with Nat.Prime p, (1 : ℝ) / p := by
    simp only [Finset.sum_filter]
    exact Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hyz
  have hkey : (∑ p ∈ Finset.Ioc y z with Nat.Prime p, (1 : ℝ) / p)
      - (Real.log (Real.log (z : ℝ)) - Real.log (Real.log (y : ℝ))) ≤ 1.86 := by
    rcases le_or_gt (8.6 : ℝ) (Real.log (z : ℝ)) with hbig | hsmall
    · have hzE := Mertens.sum_prime_div_eq (z : ℝ)
      rw [Nat.floor_natCast, ← hsum] at hzE
      have hEz : Mertens.E₂p (z : ℝ) ≤ 9.003 / Real.log (z : ℝ) := by
        have hd : (0 : ℝ) ≤ (9.003 - (Real.log 4 + 6 + Mertens.E₁)) / Real.log (z : ℝ) :=
          div_nonneg (by linarith [mertens_error_const_le]) hlz.le
        rw [sub_div] at hd
        linarith [le_abs_self (Mertens.E₂p (z : ℝ)), Mertens.E₂p.abs_le hz2]
      rcases le_or_gt (9.75 : ℝ) (Real.log (y : ℝ)) with hbigy | hsmally
      · 
        have hyE := Mertens.sum_prime_div_eq (y : ℝ)
        rw [Nat.floor_natCast] at hyE
        have hEy : -Mertens.E₂p (y : ℝ) ≤ 9.003 / Real.log (y : ℝ) := by
          have hd : (0 : ℝ) ≤ (9.003 - (Real.log 4 + 6 + Mertens.E₁)) / Real.log (y : ℝ) :=
            div_nonneg (by linarith [mertens_error_const_le]) hly.le
          rw [sub_div] at hd
          linarith [(abs_le.1 (Mertens.E₂p.abs_le hy2)).1]
        have h1 : (9.003 : ℝ) / Real.log (z : ℝ) ≤ 9.003 / 9.75 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_trans hbigy hlyz)
        have h2 : (9.003 : ℝ) / Real.log (y : ℝ) ≤ 9.003 / 9.75 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hbigy
        rw [hyE] at hzE
        linarith
      · 
        have hbeta := log_log_sub_sum_prime_le hy (le_of_lt hsmally)
        have h1 : (9.003 : ℝ) / Real.log (z : ℝ) ≤ 9.003 / 8.6 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hbig
        have hM := mertens_const_le
        linarith
    · 
      have hhalf := sum_prime_Ioc_inv_le_half_log hy hyz
      have hll : Real.log (Real.log (y : ℝ)) ≤ Real.log (Real.log (z : ℝ)) :=
        Real.log_le_log hly hlyz
      rcases le_or_gt z 63 with hz63 | hz63
      · have hzR : (z : ℝ) + 1 ≤ 64 := by
          have h := (Nat.cast_le (α := ℝ)).2 hz63
          push_cast at h
          linarith
        have h1 : Real.log ((z : ℝ) + 1) ≤ Real.log 64 :=
          Real.log_le_log (by linarith) hzR
        have h2 : Real.log 2 ≤ Real.log (y : ℝ) := Real.log_le_log (by norm_num) hy2
        linarith [log_sixty_four, Real.log_two_lt_d9, Real.log_two_gt_d9]
      · have hz64 : (64 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz63
        have hv2 : (2 : ℝ) ≤ Real.log (z : ℝ) := by
          have h8 : Real.log 8 ≤ Real.log (z : ℝ) := Real.log_le_log (by norm_num) (by linarith)
          rw [log_eight] at h8
          linarith [Real.log_two_gt_d9]
        have hstep : Real.log ((z : ℝ) + 1) ≤ Real.log (z : ℝ) + 1 / 64 := by
          have h := Real.log_le_sub_one_of_pos
            (show (0 : ℝ) < ((z : ℝ) + 1) / (z : ℝ) by positivity)
          rw [Real.log_div (by linarith) (by linarith)] at h
          have he : ((z : ℝ) + 1) / (z : ℝ) - 1 = 1 / (z : ℝ) := by
            field_simp
            ring
          have hd : (1 : ℝ) / (z : ℝ) ≤ 1 / 64 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hz64
          linarith
        have hmono := half_sub_log_le_half_sub_log (v := Real.log (z : ℝ)) (V := 8.6) hv2
          (le_of_lt hsmall)
        have hu : Real.log (Real.log (y : ℝ)) - Real.log (y : ℝ) / 2 ≤ Real.log 2 - 1 := by
          have h := Real.log_le_sub_one_of_pos
            (show (0 : ℝ) < Real.log (y : ℝ) / 2 by positivity)
          rw [Real.log_div (ne_of_gt hly) (by norm_num)] at h
          linarith
        linarith [log_eight_point_six_gt, Real.log_two_lt_d9]
  linarith

end RMF
end HarperUnit70

/- Source: RMF.NumberTheory.MertensUniform -/
section HarperUnit71
namespace RMF

open Finset

lemma half_sub_log_le_of_Icc {a b L : ℝ} (ha : 0 < a) (haL : a ≤ L) (hLb : L ≤ b) (hb : 2 ≤ b) :
    L / 2 - Real.log L ≤ b / 2 - Real.log a - 1 + a / b := by
  have hL : (0 : ℝ) < L := lt_of_lt_of_le ha haL
  have hb0 : (0 : ℝ) < b := by linarith
  have h1 : 1 - (L / a)⁻¹ ≤ Real.log L - Real.log a := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hL ha)
    rwa [Real.log_div hL.ne' ha.ne'] at h
  rw [inv_div] at h1
  have h3 : (L - a) / b ≤ (L - a) / L :=
    div_le_div_of_nonneg_left (by linarith) hL hLb
  have h4 : (L - a) / L = 1 - a / L := by field_simp
  have hsd : (L - a) / b = L / b - a / b := sub_div L a b
  have hid : b / 2 - 1 - (L / 2 - L / b) = (b - L) * (b - 2) / (2 * b) := by
    field_simp
  have hnn : (0 : ℝ) ≤ (b - L) * (b - 2) / (2 * b) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  linarith

lemma log_four_point_five : Real.log 4.5 = 2 * Real.log 3 - Real.log 2 := by
  rw [show (4.5 : ℝ) = 3 ^ (2 : ℕ) / 2 by norm_num, Real.log_div (by positivity) (by norm_num),
    Real.log_pow]
  push_cast
  ring

lemma log_six_point_four : Real.log 6.4 = 5 * Real.log 2 - Real.log 5 := by
  rw [show (6.4 : ℝ) = 2 ^ (5 : ℕ) / 5 by norm_num, Real.log_div (by positivity) (by norm_num),
    Real.log_pow]
  push_cast
  ring

lemma log_hundred : Real.log 100 = 2 * Real.log 2 + 2 * Real.log 5 := by
  rw [show (100 : ℝ) = 2 ^ (2 : ℕ) * 5 ^ (2 : ℕ) by norm_num,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  ring

lemma neg_le_log_log_two : (-0.36933 : ℝ) ≤ Real.log (Real.log 2) := by
  have h1 : (0.6912 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2 : Real.log (0.6912 : ℝ) ≤ Real.log (Real.log 2) := Real.log_le_log (by norm_num) h1
  have h3 : Real.log (0.6912 : ℝ) = 4 * Real.log 2 + 3 * Real.log 3 - 4 * Real.log 5 := by
    rw [show (0.6912 : ℝ) = 2 ^ (4 : ℕ) * 3 ^ (3 : ℕ) / 5 ^ (4 : ℕ) by norm_num,
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_lt_d9]

lemma half_sub_log_le_of_le_log_hundred {L : ℝ} (hL : Real.log 2 ≤ L) (hL' : L ≤ 4.6052) :
    L / 2 - Real.log L ≤ 0.807 := by
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rcases le_or_gt L 2 with h2 | h2
  · have h := half_sub_log_le_of_Icc hl2 hL h2 (le_refl 2)
    linarith [neg_le_log_log_two, Real.log_two_lt_d9]
  · rcases le_or_gt L 4 with h4 | h4
    · have h := half_sub_log_le_of_Icc (by norm_num : (0 : ℝ) < 2) h2.le h4 (by norm_num)
      norm_num at h
      linarith [Real.log_two_gt_d9]
    · have h := half_sub_log_le_of_Icc (by norm_num : (0 : ℝ) < 4) h4.le hL' (by norm_num)
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
        push_cast
        ring
      norm_num at h
      linarith [Real.log_two_gt_d9]

lemma half_sub_log_le_of_log_hundred_le {L : ℝ} (hL : 4.6 ≤ L) (hL' : L ≤ 7.9) :
    L / 2 - Real.log L ≤ 1.904 := by
  rcases le_or_gt L 6.4 with h | h
  · have hb := half_sub_log_le_of_Icc (by norm_num : (0 : ℝ) < 4.5) (by linarith) h (by norm_num)
    rw [log_four_point_five] at hb
    norm_num at hb
    linarith [Real.log_two_lt_d9, Real.log_three_gt_d9]
  · have hb := half_sub_log_le_of_Icc (by norm_num : (0 : ℝ) < 6.4) h.le hL' (by norm_num)
    rw [log_six_point_four] at hb
    norm_num at hb
    linarith [Real.log_two_gt_d9, Real.log_five_lt_d9]

lemma sum_prime_Ioc_hundred_le :
    (∑ p ∈ Finset.Ioc 0 100 with Nat.Prime p, (1 : ℝ) / p) ≤ 1.80282 := by
  rw [show Finset.filter Nat.Prime (Finset.Ioc 0 100) =
      ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
        89, 97} : Finset ℕ) by decide]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  norm_num

theorem sum_prime_Ioc_inv_le_log_log_add {N : ℕ} (hN : 2 ≤ N) :
    (∑ p ∈ Finset.Ioc 0 N with Nat.Prime p, (1 : ℝ) / p) ≤ Real.log (Real.log N) + 1.42 := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlN : (0 : ℝ) < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hl2 : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hN2
  rcases le_or_gt (7.9 : ℝ) (Real.log (N : ℝ)) with hbig | hsmall
  · 
    have hE := Mertens.sum_prime_div_eq (N : ℝ)
    rw [Nat.floor_natCast] at hE
    have hEz : Mertens.E₂p (N : ℝ) ≤ 9.0028 / Real.log (N : ℝ) := by
      have hd : (0 : ℝ) ≤ (9.0028 - (Real.log 4 + 6 + Mertens.E₁)) / Real.log (N : ℝ) :=
        div_nonneg (by linarith [mertens_error_const_le]) hlN.le
      rw [sub_div] at hd
      linarith [le_abs_self (Mertens.E₂p (N : ℝ)), Mertens.E₂p.abs_le hN2]
    have h1 : (9.0028 : ℝ) / Real.log (N : ℝ) ≤ 9.0028 / 7.9 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hbig
    rw [hE]
    linarith [mertens_const_le]
  · 
    have hstep : Real.log ((N : ℝ) + 1) ≤ Real.log (N : ℝ) + 1 / (N : ℝ) := by
      have h := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < ((N : ℝ) + 1) / (N : ℝ) by positivity)
      rw [Real.log_div (by linarith) (by linarith)] at h
      have he : ((N : ℝ) + 1) / (N : ℝ) - 1 = 1 / (N : ℝ) := by
        field_simp
        ring
      linarith
    rcases le_or_gt N 100 with hlowN | hbigN
    · 
      have hsplit : (∑ p ∈ Finset.Ioc 0 2 with Nat.Prime p, (1 : ℝ) / p)
          + (∑ p ∈ Finset.Ioc 2 N with Nat.Prime p, (1 : ℝ) / p)
          = ∑ p ∈ Finset.Ioc 0 N with Nat.Prime p, (1 : ℝ) / p := by
        simp only [Finset.sum_filter]
        exact Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hN
      have hbase : (∑ p ∈ Finset.Ioc 0 2 with Nat.Prime p, (1 : ℝ) / p) = 1 / 2 := by
        rw [show (Finset.Ioc 0 2 : Finset ℕ) = {1, 2} by decide]
        norm_num [Finset.sum_filter]
      have htail := sum_prime_Ioc_inv_le_half_log (le_refl 2) hN
      rw [show (((2 : ℕ) : ℝ)) = (2 : ℝ) by norm_num] at htail
      have hinv : (1 : ℝ) / (N : ℝ) ≤ 1 / 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN2
      have hNle : (N : ℝ) ≤ 100 := by exact_mod_cast hlowN
      have hLle : Real.log (N : ℝ) ≤ 4.6052 := by
        have h := Real.log_le_log (by linarith : (0 : ℝ) < (N : ℝ)) hNle
        rw [log_hundred] at h
        linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
      linarith [half_sub_log_le_of_le_log_hundred hl2 hLle, Real.log_two_gt_d9]
    · 
      have h100 : (100 : ℕ) ≤ N := hbigN.le
      have hsplit : (∑ p ∈ Finset.Ioc 0 100 with Nat.Prime p, (1 : ℝ) / p)
          + (∑ p ∈ Finset.Ioc 100 N with Nat.Prime p, (1 : ℝ) / p)
          = ∑ p ∈ Finset.Ioc 0 N with Nat.Prime p, (1 : ℝ) / p := by
        simp only [Finset.sum_filter]
        exact Finset.sum_Ioc_consecutive _ (Nat.zero_le _) h100
      have htail := sum_prime_Ioc_inv_le_half_log (by norm_num : 2 ≤ 100) h100
      rw [show (((100 : ℕ) : ℝ)) = (100 : ℝ) by norm_num] at htail
      have hNge : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h100
      have hinv : (1 : ℝ) / (N : ℝ) ≤ 1 / 100 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hNge
      have hLge : (4.6 : ℝ) ≤ Real.log (N : ℝ) := by
        have h := Real.log_le_log (by norm_num : (0 : ℝ) < 100) hNge
        rw [log_hundred] at h
        linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
      linarith [half_sub_log_le_of_log_hundred_le hLge hsmall.le, sum_prime_Ioc_hundred_le,
        log_hundred, Real.log_two_gt_d9, Real.log_five_gt_d9]

theorem sum_primesBelow_inv_le_log_log_add {N : ℕ} (hN : 2 ≤ N) :
    ∑ p ∈ Nat.primesBelow (N + 1), ((p : ℝ))⁻¹ ≤ Real.log (Real.log N) + 1.42 := by
  have hset : Nat.primesBelow (N + 1) = {p ∈ Finset.Ioc 0 N | p.Prime} := by
    ext p
    simp only [Nat.mem_primesBelow, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨hlt, hp⟩
      exact ⟨⟨hp.pos, by omega⟩, hp⟩
    · rintro ⟨⟨_, hle⟩, hp⟩
      exact ⟨by omega, hp⟩
  rw [hset]
  refine le_trans (le_of_eq ?_) (sum_prime_Ioc_inv_le_log_log_add hN)
  exact Finset.sum_congr rfl fun p _ ↦ (one_div _).symm

end RMF
end HarperUnit71

/- Source: RMF.NumberTheory.CosinePrimeSum -/
section HarperUnit72
open Real MeasureTheory Finset

namespace RMF

noncomputable def cosLogDiv (τ t : ℝ) : ℝ := Real.cos (τ * Real.log t) / (t * Real.log t)

lemma mul_log_ne_zero {t : ℝ} (ht : 2 ≤ t) : t * Real.log t ≠ 0 := by
  have h1 : (1 : ℝ) < t := by linarith
  exact mul_ne_zero (by linarith) (Real.log_pos h1).ne'

lemma hasDerivAt_cosLogDiv (τ : ℝ) {t : ℝ} (ht : 2 ≤ t) :
    HasDerivAt (cosLogDiv τ)
      ((-(τ * Real.sin (τ * Real.log t) * Real.log t)
        - Real.cos (τ * Real.log t) * (Real.log t + 1)) / (t * Real.log t) ^ 2) t := by
  have ht0 : t ≠ 0 := by intro h; rw [h] at ht; linarith
  have hnum : HasDerivAt (fun u => Real.cos (τ * Real.log u))
      (-Real.sin (τ * Real.log t) * (τ * t⁻¹)) t :=
    ((Real.hasDerivAt_log ht0).const_mul τ).cos
  have hden : HasDerivAt (fun u => u * Real.log u) (1 * Real.log t + t * t⁻¹) t :=
    (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)
  refine (hnum.fun_div hden (mul_log_ne_zero ht)).congr_deriv ?_
  field_simp

lemma differentiableAt_cosLogDiv (τ : ℝ) {t : ℝ} (ht : 2 ≤ t) :
    DifferentiableAt ℝ (cosLogDiv τ) t := (hasDerivAt_cosLogDiv τ ht).differentiableAt

lemma abs_deriv_cosLogDiv_le (τ : ℝ) {t : ℝ} (ht : 2 ≤ t) :
    |deriv (cosLogDiv τ) t| ≤ (|τ| + 3) / (t ^ 2 * Real.log t) := by
  have ht0 : (0 : ℝ) < t := by linarith
  have hlt : (0 : ℝ) < Real.log t := Real.log_pos (by linarith)
  have hlow : (0.6931471803 : ℝ) < Real.log t :=
    lt_of_lt_of_le Real.log_two_gt_d9 (Real.log_le_log (by norm_num) ht)
  rw [(hasDerivAt_cosLogDiv τ ht).deriv]
  have hden : (0 : ℝ) < (t * Real.log t) ^ 2 := by positivity
  rw [abs_div, abs_of_pos hden, div_le_div_iff₀ hden (by positivity)]
  have h1 : |(-(τ * Real.sin (τ * Real.log t) * Real.log t))| ≤ |τ| * Real.log t := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos hlt]
    have hs : |Real.sin (τ * Real.log t)| ≤ 1 := Real.abs_sin_le_one _
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (abs_nonneg τ)) hlt.le]
  have h2 : |Real.cos (τ * Real.log t) * (Real.log t + 1)| ≤ Real.log t + 1 := by
    rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < Real.log t + 1)]
    nlinarith [Real.abs_cos_le_one (τ * Real.log t), abs_nonneg (Real.cos (τ * Real.log t))]
  have hnum : |(-(τ * Real.sin (τ * Real.log t) * Real.log t)
      - Real.cos (τ * Real.log t) * (Real.log t + 1))| ≤ |τ| * Real.log t + (Real.log t + 1) := by
    have htri : |(-(τ * Real.sin (τ * Real.log t) * Real.log t)
        - Real.cos (τ * Real.log t) * (Real.log t + 1))|
        ≤ |(-(τ * Real.sin (τ * Real.log t) * Real.log t))|
          + |Real.cos (τ * Real.log t) * (Real.log t + 1)| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le
        (-(τ * Real.sin (τ * Real.log t) * Real.log t))
        (Real.cos (τ * Real.log t) * (Real.log t + 1))
    linarith
  calc |(-(τ * Real.sin (τ * Real.log t) * Real.log t)
        - Real.cos (τ * Real.log t) * (Real.log t + 1))| * (t ^ 2 * Real.log t)
      ≤ (|τ| * Real.log t + (Real.log t + 1)) * (t ^ 2 * Real.log t) := by gcongr
    _ ≤ (|τ| + 3) * (t * Real.log t) ^ 2 := by
        have hkey : |τ| * Real.log t + (Real.log t + 1) ≤ (|τ| + 3) * Real.log t := by
          nlinarith [abs_nonneg τ]
        nlinarith [mul_pos ht0 hlt, sq_nonneg t, mul_nonneg (sq_nonneg t) hlt.le]

lemma continuousOn_log_Icc {a b : ℝ} (ha : 0 < a) : ContinuousOn Real.log (Set.Icc a b) :=
  ContinuousOn.log continuousOn_id fun _ ht => (ha.trans_le ht.1).ne'

lemma continuousOn_deriv_cosLogDiv (τ : ℝ) {y : ℝ} :
    ContinuousOn (deriv (cosLogDiv τ)) (Set.Icc 2 y) := by
  have hform : Set.EqOn (deriv (cosLogDiv τ))
      (fun t => (-(τ * Real.sin (τ * Real.log t) * Real.log t)
        - Real.cos (τ * Real.log t) * (Real.log t + 1)) / (t * Real.log t) ^ 2)
      (Set.Icc 2 y) := fun t ht => (hasDerivAt_cosLogDiv τ ht.1).deriv
  refine ContinuousOn.congr ?_ hform
  have hlog := continuousOn_log_Icc (a := 2) (b := y) (by norm_num)
  have hτlog : ContinuousOn (fun t => τ * Real.log t) (Set.Icc 2 y) := continuousOn_const.mul hlog
  refine ContinuousOn.div ?_ ?_ fun t ht => pow_ne_zero 2 (mul_log_ne_zero ht.1)
  · exact ((continuousOn_const.mul (Real.continuous_sin.comp_continuousOn hτlog)).mul hlog).neg.sub
      ((Real.continuous_cos.comp_continuousOn hτlog).mul (hlog.add continuousOn_const))
  · exact (continuousOn_id.mul hlog).pow 2

lemma integrableOn_deriv_cosLogDiv (τ : ℝ) {y : ℝ} :
    IntegrableOn (deriv (cosLogDiv τ)) (Set.Icc 2 y) :=
  (continuousOn_deriv_cosLogDiv τ).integrableOn_Icc

noncomputable def primeLog (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

@[simp] lemma primeLog_zero : primeLog 0 = 0 := if_neg Nat.not_prime_zero

@[simp] lemma primeLog_one : primeLog 1 = 0 := if_neg Nat.not_prime_one

lemma sum_primeLog_eq_theta (t : ℝ) : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, primeLog k = Chebyshev.theta t := by
  rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  rfl

theorem cos_prime_sum_eq (τ : ℝ) (y : ℝ) :
    ∑ p ∈ Finset.Icc 0 ⌊y⌋₊ with Nat.Prime p, Real.cos (τ * Real.log p) / p
      = cosLogDiv τ y * Chebyshev.theta y
        - ∫ t in Set.Ioc 2 y, deriv (cosLogDiv τ) t * Chebyshev.theta t := by
  have habel := sum_mul_eq_sub_integral_mul₁ (c := primeLog) (f := cosLogDiv τ)
    primeLog_zero primeLog_one y
    (fun t ht => differentiableAt_cosLogDiv τ ht.1) (integrableOn_deriv_cosLogDiv τ)
  simp_rw [sum_primeLog_eq_theta] at habel
  rw [← habel, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk => ?_
  by_cases hp : k.Prime
  · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hp.two_le
    have hlog : Real.log k ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    rw [if_pos hp, primeLog, if_pos hp, cosLogDiv]
    field_simp
  · rw [if_neg hp, primeLog, if_neg hp, mul_zero]

lemma intervalIntegrable_inv_mul_log_cube' {y₁ y₂ : ℝ} (hy₁ : 2 ≤ y₁) (hy : y₁ ≤ y₂) :
    IntervalIntegrable (fun t : ℝ => 1 / (t * Real.log t ^ 3)) volume y₁ y₂ := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hy]
  have hlog3 : ContinuousOn (fun t : ℝ => Real.log t ^ 3) (Set.Icc y₁ y₂) :=
    (continuousOn_log_Icc (a := y₁) (b := y₂) (by linarith)).pow 3
  refine ContinuousOn.div continuousOn_const (continuousOn_id.mul hlog3) fun t ht => ?_
  have ht0 : (0:ℝ) < t := by linarith [ht.1]
  have hlt : (0:ℝ) < Real.log t := Real.log_pos (by linarith [ht.1])
  exact mul_ne_zero ht0.ne' (pow_ne_zero 3 hlt.ne')

lemma integral_inv_mul_log_cube_le' {y₁ y₂ : ℝ} (hy₁ : 2 ≤ y₁) (hy : y₁ ≤ y₂) :
    (∫ t in y₁..y₂, 1 / (t * Real.log t ^ 3)) ≤ 1 / (2 * Real.log y₁ ^ 2) := by
  have hy₁pos : (0:ℝ) < y₁ := by linarith
  have hlog₁ : (0:ℝ) < Real.log y₁ := Real.log_pos (by linarith)
  have hderiv : ∀ t ∈ Set.uIcc y₁ y₂,
      HasDerivAt (fun u => -(1 / (2 * Real.log u ^ 2))) (1 / (t * Real.log t ^ 3)) t := by
    intro t ht
    rw [Set.uIcc_of_le hy] at ht
    have ht0 : t ≠ 0 := by have := ht.1; intro h; rw [h] at this; linarith
    have hlt : (0:ℝ) < Real.log t := Real.log_pos (by linarith [ht.1])
    have hl := (Real.hasDerivAt_log ht0).pow 2
    have h2 : HasDerivAt (fun u => 2 * Real.log u ^ 2)
        (2 * (2 * Real.log t ^ 1 * t⁻¹)) t := hl.const_mul 2
    refine (((h2.inv (by positivity)).const_mul (1:ℝ)).neg).congr_deriv ?_
    field_simp
  have hint := intervalIntegrable_inv_mul_log_cube' hy₁ hy
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hly : Real.log y₁ ≤ Real.log y₂ := Real.log_le_log hy₁pos hy
  have hpos : (0:ℝ) < Real.log y₂ := lt_of_lt_of_le hlog₁ hly
  have h2 : (0:ℝ) ≤ 1 / (2 * Real.log y₂ ^ 2) := by positivity
  linarith

lemma abs_deriv_cosLogDiv_le_const (τ : ℝ) {t : ℝ} (ht : 2 ≤ t) :
    |deriv (cosLogDiv τ) t| ≤ (|τ| + 3) / (4 * Real.log 2) := by
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : (0:ℝ) < Real.log t := Real.log_pos (by linarith)
  have hmono : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht
  refine (abs_deriv_cosLogDiv_le τ ht).trans ?_
  have ht2 : (4:ℝ) ≤ t ^ 2 := by nlinarith
  have hden : 4 * Real.log 2 ≤ t ^ 2 * Real.log t :=
    calc 4 * Real.log 2 ≤ 4 * Real.log t := by linarith
      _ ≤ t ^ 2 * Real.log t := mul_le_mul_of_nonneg_right ht2 hlt.le
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden

lemma integrableOn_deriv_mul_theta (τ : ℝ) {y : ℝ} :
    IntegrableOn (fun t => deriv (cosLogDiv τ) t * Chebyshev.theta t) (Set.Icc 2 y) := by
  by_cases hy : 2 ≤ y
  · have hmeas : AEStronglyMeasurable
        (fun t => deriv (cosLogDiv τ) t * Chebyshev.theta t) (volume.restrict (Set.Icc 2 y)) :=
      ((continuousOn_deriv_cosLogDiv τ).aestronglyMeasurable measurableSet_Icc).mul
        (Chebyshev.theta_mono.measurable.aestronglyMeasurable.restrict)
    refine MeasureTheory.Integrable.mono'
      (g := fun _ : ℝ => (|τ| + 3) / (4 * Real.log 2) * Chebyshev.theta y)
      (integrable_const _) hmeas ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Chebyshev.theta_nonneg t)]
    exact mul_le_mul (abs_deriv_cosLogDiv_le_const τ ht.1) (Chebyshev.theta_mono ht.2)
      (Chebyshev.theta_nonneg t) (by positivity)
  · rw [Set.Icc_eq_empty (by linarith [not_le.mp hy])]
    exact MeasureTheory.integrableOn_empty

lemma integrableOn_deriv_mul_id (τ : ℝ) {y : ℝ} :
    IntegrableOn (fun t => deriv (cosLogDiv τ) t * t) (Set.Icc 2 y) :=
  ((continuousOn_deriv_cosLogDiv τ).mul continuousOn_id).integrableOn_Icc

lemma integrableOn_deriv_mul_sub (τ : ℝ) {y : ℝ} :
    IntegrableOn (fun t => deriv (cosLogDiv τ) t * (Chebyshev.theta t - t)) (Set.Icc 2 y) := by
  have h := (integrableOn_deriv_mul_theta τ (y := y)).sub (integrableOn_deriv_mul_id τ (y := y))
  simpa only [mul_sub, Pi.sub_def] using h

lemma integral_deriv_mul_id (τ : ℝ) {y : ℝ} (hy : 2 ≤ y) :
    (∫ t in (2:ℝ)..y, deriv (cosLogDiv τ) t * t)
      = cosLogDiv τ y * y - 2 * cosLogDiv τ 2 - ∫ t in (2:ℝ)..y, cosLogDiv τ t := by
  have hu : ∀ t ∈ Set.uIcc (2:ℝ) y, HasDerivAt (cosLogDiv τ) (deriv (cosLogDiv τ) t) t := by
    intro t ht
    rw [Set.uIcc_of_le hy] at ht
    exact (hasDerivAt_cosLogDiv τ ht.1).congr_deriv ((hasDerivAt_cosLogDiv τ ht.1).deriv).symm
  have hv : ∀ t ∈ Set.uIcc (2:ℝ) y, HasDerivAt (fun u : ℝ => u) 1 t := fun t _ => hasDerivAt_id t
  have hu' : IntervalIntegrable (deriv (cosLogDiv τ)) volume 2 y := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hy]
    exact (continuousOn_deriv_cosLogDiv τ).integrableOn_Icc
  have hv' : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 2 y := intervalIntegrable_const
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  simp only [mul_one] at hparts
  rw [hparts]
  ring

theorem cos_prime_sum_eq_integral_add (τ : ℝ) {y : ℝ} (hy : 2 ≤ y) :
    ∑ p ∈ Finset.Icc 0 ⌊y⌋₊ with Nat.Prime p, Real.cos (τ * Real.log p) / p
      = (∫ t in (2:ℝ)..y, cosLogDiv τ t) + 2 * cosLogDiv τ 2
        + cosLogDiv τ y * (Chebyshev.theta y - y)
        - ∫ t in (2:ℝ)..y, deriv (cosLogDiv τ) t * (Chebyshev.theta t - t) := by
  have hIθ : IntervalIntegrable (fun t => deriv (cosLogDiv τ) t * Chebyshev.theta t) volume 2 y :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hy).mpr (integrableOn_deriv_mul_theta τ)
  have hIid : IntervalIntegrable (fun t => deriv (cosLogDiv τ) t * t) volume 2 y :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hy).mpr (integrableOn_deriv_mul_id τ)
  have hIE : IntervalIntegrable
      (fun t => deriv (cosLogDiv τ) t * (Chebyshev.theta t - t)) volume 2 y :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hy).mpr (integrableOn_deriv_mul_sub τ)
  have hsplit : (∫ t in (2:ℝ)..y, deriv (cosLogDiv τ) t * Chebyshev.theta t)
      = (∫ t in (2:ℝ)..y, deriv (cosLogDiv τ) t * t)
        + ∫ t in (2:ℝ)..y, deriv (cosLogDiv τ) t * (Chebyshev.theta t - t) := by
    rw [← intervalIntegral.integral_add hIid hIE]
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [cos_prime_sum_eq τ y, ← intervalIntegral.integral_of_le hy, hsplit,
    integral_deriv_mul_id τ hy]
  ring

theorem abs_integral_deriv_mul_sub_le' (τ : ℝ) {C : ℝ} (hC : 0 ≤ C)
    {y₁ y₂ : ℝ}
    (hE : ∀ t : ℝ, y₁ ≤ t → t ≤ y₂ → |Chebyshev.theta t - t| ≤ C * t / Real.log t ^ 2)
    (hy₁ : 2 ≤ y₁) (hy : y₁ ≤ y₂) :
    |∫ t in y₁..y₂, deriv (cosLogDiv τ) t * (Chebyshev.theta t - t)|
      ≤ C * (|τ| + 3) / (2 * Real.log y₁ ^ 2) := by
  have hlog₁ : (0:ℝ) < Real.log y₁ := Real.log_pos (by linarith)
  have hsub : IntegrableOn
      (fun t => deriv (cosLogDiv τ) t * (Chebyshev.theta t - t)) (Set.Icc y₁ y₂) :=
    (integrableOn_deriv_mul_sub τ (y := y₂)).mono_set (Set.Icc_subset_Icc hy₁ le_rfl)
  have hpt : ∀ t ∈ Set.Icc y₁ y₂,
      |deriv (cosLogDiv τ) t * (Chebyshev.theta t - t)|
        ≤ C * (|τ| + 3) * (1 / (t * Real.log t ^ 3)) := by
    intro t ht
    have ht2 : (2:ℝ) ≤ t := hy₁.trans ht.1
    have ht0 : (0:ℝ) < t := by linarith
    have hlt : (0:ℝ) < Real.log t := Real.log_pos (by linarith)
    rw [abs_mul]
    have hprod : |deriv (cosLogDiv τ) t| * |Chebyshev.theta t - t|
        ≤ ((|τ| + 3) / (t ^ 2 * Real.log t)) * (C * t / Real.log t ^ 2) :=
      mul_le_mul (abs_deriv_cosLogDiv_le τ ht2) (hE t ht.1 ht.2) (abs_nonneg _)
        (by positivity)
    refine hprod.trans_eq ?_
    field_simp
  calc |∫ t in y₁..y₂, deriv (cosLogDiv τ) t * (Chebyshev.theta t - t)|
      ≤ ∫ t in y₁..y₂, |deriv (cosLogDiv τ) t * (Chebyshev.theta t - t)| :=
        intervalIntegral.abs_integral_le_integral_abs hy
    _ ≤ ∫ t in y₁..y₂, C * (|τ| + 3) * (1 / (t * Real.log t ^ 3)) :=
        intervalIntegral.integral_mono_on hy
          (((intervalIntegrable_iff_integrableOn_Icc_of_le hy).mpr hsub).abs)
          ((intervalIntegrable_inv_mul_log_cube' hy₁ hy).const_mul _) hpt
    _ = C * (|τ| + 3) * ∫ t in y₁..y₂, 1 / (t * Real.log t ^ 3) := by
        rw [intervalIntegral.integral_const_mul]
    _ ≤ C * (|τ| + 3) * (1 / (2 * Real.log y₁ ^ 2)) :=
        mul_le_mul_of_nonneg_left (integral_inv_mul_log_cube_le' hy₁ hy)
          (mul_nonneg hC (by positivity))
    _ = C * (|τ| + 3) / (2 * Real.log y₁ ^ 2) := by ring

theorem abs_integral_deriv_mul_sub_le (τ : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hE : ∀ t : ℝ, 2 ≤ t → |Chebyshev.theta t - t| ≤ C * t / Real.log t ^ 2)
    {y : ℝ} (hy : 2 ≤ y) :
    |∫ t in (2:ℝ)..y, deriv (cosLogDiv τ) t * (Chebyshev.theta t - t)|
      ≤ C * (|τ| + 3) / (2 * Real.log 2 ^ 2) :=
  abs_integral_deriv_mul_sub_le' τ hC (fun s hs _ => hE s hs) le_rfl hy

lemma abs_cosLogDiv_mul_sub_le (τ : ℝ) {C y : ℝ} (hy : 2 ≤ y)
    (hE : |Chebyshev.theta y - y| ≤ C * y / Real.log y ^ 2) :
    |cosLogDiv τ y * (Chebyshev.theta y - y)| ≤ C / Real.log y ^ 3 := by
  have hy0 : (0:ℝ) < y := by linarith
  have hlty : (0:ℝ) < Real.log y := Real.log_pos (by linarith)
  have hg : |cosLogDiv τ y| ≤ 1 / (y * Real.log y) := by
    rw [cosLogDiv, abs_div, abs_of_pos (by positivity : (0:ℝ) < y * Real.log y),
      div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < y * Real.log y)]
    exact Real.abs_cos_le_one _
  rw [abs_mul]
  calc |cosLogDiv τ y| * |Chebyshev.theta y - y|
      ≤ 1 / (y * Real.log y) * (C * y / Real.log y ^ 2) :=
        mul_le_mul hg hE (abs_nonneg _) (by positivity)
    _ = C / Real.log y ^ 3 := by field_simp

theorem exists_abs_cos_prime_sum_sub_log_min_le :
    ∃ B > 0, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ y : ℝ, 2 ≤ y →
      |∑ p ∈ Finset.Icc 0 ⌊y⌋₊ with Nat.Prime p, Real.cos (τ * Real.log p) / p
        - Real.log (min (Real.log y) (1 / τ) / Real.log 2)| ≤ B := by
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨C, hC, hpnt⟩ := RS_prime.pnt
  refine ⟨4 + 1 / Real.log 2 + C / Real.log 2 ^ 3 + 2 * C / Real.log 2 ^ 2, by positivity, ?_⟩
  intro τ hτ hτ1 y hy
  have hy0 : (0:ℝ) < y := by linarith
  have hlogy : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hy
  have hlty : (0:ℝ) < Real.log y := lt_of_lt_of_le hlog2 hlogy
  rw [cos_prime_sum_eq_integral_add τ hy]
  
  have h1 : |(∫ t in (2:ℝ)..y, cosLogDiv τ t)
      - Real.log (min (Real.log y) (1 / τ) / Real.log 2)| ≤ 4 :=
    abs_integral_cos_log_div_sub_log_min_le hτ hτ1 hy
  
  have h2 : |2 * cosLogDiv τ 2| ≤ 1 / Real.log 2 := by
    rw [cosLogDiv, show (2:ℝ) * (Real.cos (τ * Real.log 2) / (2 * Real.log 2))
      = Real.cos (τ * Real.log 2) / Real.log 2 by field_simp, abs_div, abs_of_pos hlog2,
      div_le_div_iff_of_pos_right hlog2]
    exact Real.abs_cos_le_one _
  
  have h3 : |cosLogDiv τ y * (Chebyshev.theta y - y)| ≤ C / Real.log 2 ^ 3 :=
    (abs_cosLogDiv_mul_sub_le τ hy (hpnt y hy)).trans (by gcongr)
  
  have h4 : |∫ t in (2:ℝ)..y, deriv (cosLogDiv τ) t * (Chebyshev.theta t - t)|
      ≤ 2 * C / Real.log 2 ^ 2 := by
    refine (abs_integral_deriv_mul_sub_le τ hC hpnt hy).trans ?_
    rw [abs_of_pos hτ, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (0:ℝ) ≤ (1 - τ) * C := mul_nonneg (by linarith) hC
    nlinarith [mul_nonneg h1 (sq_nonneg (Real.log 2))]
  rw [abs_le] at h1 h2 h3 h4 ⊢
  constructor <;> [linarith [h1.1, h2.1, h3.1, h4.2]; linarith [h1.2, h2.2, h3.2, h4.1]]

lemma continuousOn_cosLogDiv (τ : ℝ) {a b : ℝ} (ha : 2 ≤ a) :
    ContinuousOn (cosLogDiv τ) (Set.Icc a b) := by
  have hlog := continuousOn_log_Icc (a := a) (b := b) (by linarith)
  refine ContinuousOn.congr (f := fun t => Real.cos (τ * Real.log t) / (t * Real.log t))
    ?_ fun _ _ => rfl
  exact ContinuousOn.div (Real.continuous_cos.comp_continuousOn (hlog.const_mul τ))
    (continuousOn_id.mul hlog) fun t ht => mul_log_ne_zero (ha.trans ht.1)

lemma intervalIntegrable_cosLogDiv (τ : ℝ) {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (cosLogDiv τ) volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (continuousOn_cosLogDiv τ ha).integrableOn_Icc

lemma sum_Ioc_eq_sub {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (c : ℕ → ℝ) :
    ∑ k ∈ Finset.Ioc n₁ n₂, c k
      = (∑ k ∈ Finset.Icc 0 n₂, c k) - ∑ k ∈ Finset.Icc 0 n₁, c k := by
  rw [← Finset.sum_sdiff_eq_sub (Finset.Icc_subset_Icc_right h)]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc, Nat.zero_le, true_and, not_le]
  omega

lemma sum_prime_Ioc_eq_sub {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (f : ℕ → ℝ) :
    ∑ p ∈ Finset.Ioc n₁ n₂ with Nat.Prime p, f p
      = (∑ p ∈ Finset.Icc 0 n₂ with Nat.Prime p, f p)
        - ∑ p ∈ Finset.Icc 0 n₁ with Nat.Prime p, f p := by
  simp only [Finset.sum_filter]
  exact sum_Ioc_eq_sub h _

theorem sum_mul_eq_sub_integral_mul_block (c : ℕ → ℝ) {f : ℝ → ℝ} {y₁ y₂ : ℝ}
    (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₂)
    (hf_diff : ∀ t ∈ Set.Icc y₁ y₂, DifferentiableAt ℝ f t)
    (hf_int : IntegrableOn (deriv f) (Set.Icc y₁ y₂)) :
    ∑ k ∈ Finset.Ioc ⌊y₁⌋₊ ⌊y₂⌋₊, f k * c k
      = f y₂ * (∑ k ∈ Finset.Ioc ⌊y₁⌋₊ ⌊y₂⌋₊, c k)
        - ∫ t in y₁..y₂, deriv f t * ∑ k ∈ Finset.Ioc ⌊y₁⌋₊ ⌊t⌋₊, c k := by
  have hf_int' : IntervalIntegrable (deriv f) volume y₁ y₂ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hy).mpr hf_int
  have habel := sum_mul_eq_sub_sub_integral_mul c hy₁ hy hf_diff hf_int
  rw [← intervalIntegral.integral_of_le hy] at habel
  have hftc : (∫ t in y₁..y₂, deriv f t) = f y₂ - f y₁ :=
    intervalIntegral.integral_deriv_eq_sub (by rwa [Set.uIcc_of_le hy]) hf_int'
  have hT : IntervalIntegrable
      (fun t => deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) volume y₁ y₂ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hy).mpr
      (integrableOn_mul_sum_Icc c (m := 0) hy₁ hf_int)
  have hconst : IntervalIntegrable
      (fun t => deriv f t * ∑ k ∈ Finset.Icc 0 ⌊y₁⌋₊, c k) volume y₁ y₂ := hf_int'.mul_const _
  have hsplit : (∫ t in y₁..y₂, deriv f t * ∑ k ∈ Finset.Ioc ⌊y₁⌋₊ ⌊t⌋₊, c k)
      = (∫ t in y₁..y₂, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k)
        - (f y₂ - f y₁) * ∑ k ∈ Finset.Icc 0 ⌊y₁⌋₊, c k := by
    rw [← hftc, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub hT hconst]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hy] at ht
    rw [sum_Ioc_eq_sub (Nat.floor_le_floor ht.1) c]
    ring
  rw [habel, hsplit, sum_Ioc_eq_sub (Nat.floor_le_floor hy) c]
  ring

theorem abs_sum_mul_le_of_abs_sum_Ioc_le (c : ℕ → ℝ) {f : ℝ → ℝ} {y₁ y₂ M : ℝ}
    (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₂)
    (hf_diff : ∀ t ∈ Set.Icc y₁ y₂, DifferentiableAt ℝ f t)
    (hf_int : IntegrableOn (deriv f) (Set.Icc y₁ y₂))
    (hM : ∀ u ∈ Set.Icc y₁ y₂, |∑ k ∈ Finset.Ioc ⌊y₁⌋₊ ⌊u⌋₊, c k| ≤ M) :
    |∑ k ∈ Finset.Ioc ⌊y₁⌋₊ ⌊y₂⌋₊, f k * c k|
      ≤ M * (|f y₂| + ∫ t in y₁..y₂, |deriv f t|) := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM y₁ ⟨le_rfl, hy⟩)
  have hf_int' : IntervalIntegrable (deriv f) volume y₁ y₂ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hy).mpr hf_int
  have hT : IntervalIntegrable
      (fun t => deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) volume y₁ y₂ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hy).mpr
      (integrableOn_mul_sum_Icc c (m := 0) hy₁ hf_int)
  have hconst : IntervalIntegrable
      (fun t => deriv f t * ∑ k ∈ Finset.Icc 0 ⌊y₁⌋₊, c k) volume y₁ y₂ := hf_int'.mul_const _
  
  have hcongr : (∫ t in y₁..y₂, deriv f t * ∑ k ∈ Finset.Ioc ⌊y₁⌋₊ ⌊t⌋₊, c k)
      = ∫ t in y₁..y₂, (deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k
          - deriv f t * ∑ k ∈ Finset.Icc 0 ⌊y₁⌋₊, c k) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hy] at ht
    rw [sum_Ioc_eq_sub (Nat.floor_le_floor ht.1) c]
    ring
  have hpt : ∀ t ∈ Set.Icc y₁ y₂,
      |deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k - deriv f t * ∑ k ∈ Finset.Icc 0 ⌊y₁⌋₊, c k|
        ≤ M * |deriv f t| := by
    intro t ht
    rw [← mul_sub, abs_mul, ← sum_Ioc_eq_sub (Nat.floor_le_floor ht.1) c, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM t ht) (abs_nonneg _)
  have hbound : |∫ t in y₁..y₂, deriv f t * ∑ k ∈ Finset.Ioc ⌊y₁⌋₊ ⌊t⌋₊, c k|
      ≤ M * ∫ t in y₁..y₂, |deriv f t| := by
    rw [hcongr]
    calc |∫ t in y₁..y₂, (deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k
            - deriv f t * ∑ k ∈ Finset.Icc 0 ⌊y₁⌋₊, c k)|
        ≤ ∫ t in y₁..y₂, |deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k
            - deriv f t * ∑ k ∈ Finset.Icc 0 ⌊y₁⌋₊, c k| :=
          intervalIntegral.abs_integral_le_integral_abs hy
      _ ≤ ∫ t in y₁..y₂, M * |deriv f t| :=
          intervalIntegral.integral_mono_on hy (hT.sub hconst).abs
            (hf_int'.abs.const_mul M) hpt
      _ = M * ∫ t in y₁..y₂, |deriv f t| := intervalIntegral.integral_const_mul _ _
  rw [sum_mul_eq_sub_integral_mul_block c hy₁ hy hf_diff hf_int]
  calc |f y₂ * (∑ k ∈ Finset.Ioc ⌊y₁⌋₊ ⌊y₂⌋₊, c k)
        - ∫ t in y₁..y₂, deriv f t * ∑ k ∈ Finset.Ioc ⌊y₁⌋₊ ⌊t⌋₊, c k|
      ≤ |f y₂ * (∑ k ∈ Finset.Ioc ⌊y₁⌋₊ ⌊y₂⌋₊, c k)|
        + |∫ t in y₁..y₂, deriv f t * ∑ k ∈ Finset.Ioc ⌊y₁⌋₊ ⌊t⌋₊, c k| := abs_sub _ _
    _ ≤ |f y₂| * M + M * ∫ t in y₁..y₂, |deriv f t| := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hM y₂ ⟨hy, le_rfl⟩) (abs_nonneg _)) hbound
    _ = M * (|f y₂| + ∫ t in y₁..y₂, |deriv f t|) := by ring

theorem cos_prime_sum_block_eq (τ : ℝ) {y₁ y₂ : ℝ} (hy₁ : 2 ≤ y₁) (hy : y₁ ≤ y₂) :
    ∑ p ∈ Finset.Ioc ⌊y₁⌋₊ ⌊y₂⌋₊ with Nat.Prime p, Real.cos (τ * Real.log p) / p
      = (∫ t in y₁..y₂, cosLogDiv τ t)
        + (cosLogDiv τ y₂ * (Chebyshev.theta y₂ - y₂)
          - cosLogDiv τ y₁ * (Chebyshev.theta y₁ - y₁))
        - ∫ t in y₁..y₂, deriv (cosLogDiv τ) t * (Chebyshev.theta t - t) := by
  have hy₂ : (2:ℝ) ≤ y₂ := hy₁.trans hy
  have herr : ∀ {y : ℝ}, 2 ≤ y → IntervalIntegrable
      (fun t => deriv (cosLogDiv τ) t * (Chebyshev.theta t - t)) volume 2 y := fun hyy =>
    (intervalIntegrable_iff_integrableOn_Icc_of_le hyy).mpr (integrableOn_deriv_mul_sub τ)
  rw [sum_prime_Ioc_eq_sub (Nat.floor_le_floor hy), cos_prime_sum_eq_integral_add τ hy₂,
    cos_prime_sum_eq_integral_add τ hy₁,
    ← intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_cosLogDiv τ le_rfl hy₂) (intervalIntegrable_cosLogDiv τ le_rfl hy₁),
    ← intervalIntegral.integral_interval_sub_left (herr hy₂) (herr hy₁)]
  ring

theorem abs_cos_prime_sum_block_le {τ C y₁ y₂ : ℝ} (hτ : 0 < τ) (hC : 0 ≤ C)
    (hE : ∀ t : ℝ, y₁ ≤ t → t ≤ y₂ → |Chebyshev.theta t - t| ≤ C * t / Real.log t ^ 2)
    (hy₁ : 2 ≤ y₁) (hy : y₁ ≤ y₂) :
    |∑ p ∈ Finset.Ioc ⌊y₁⌋₊ ⌊y₂⌋₊ with Nat.Prime p, Real.cos (τ * Real.log p) / p|
      ≤ 3 / (τ * Real.log y₁) + 2 * C / Real.log y₁ ^ 3
        + C * (|τ| + 3) / (2 * Real.log y₁ ^ 2) := by
  have hy₂ : (2:ℝ) ≤ y₂ := hy₁.trans hy
  have hlog₁ : (0:ℝ) < Real.log y₁ := Real.log_pos (by linarith)
  have hmono : Real.log y₁ ≤ Real.log y₂ := Real.log_le_log (by linarith) hy
  rw [cos_prime_sum_block_eq τ hy₁ hy]
  
  have h1 : |∫ t in y₁..y₂, cosLogDiv τ t| ≤ 3 / (τ * Real.log y₁) :=
    abs_integral_cos_log_div_tail_le hτ (by linarith) hy
  
  have h2 : |cosLogDiv τ y₂ * (Chebyshev.theta y₂ - y₂)| ≤ C / Real.log y₁ ^ 3 :=
    (abs_cosLogDiv_mul_sub_le τ hy₂ (hE y₂ hy le_rfl)).trans (by gcongr)
  have h3 : |cosLogDiv τ y₁ * (Chebyshev.theta y₁ - y₁)| ≤ C / Real.log y₁ ^ 3 :=
    abs_cosLogDiv_mul_sub_le τ hy₁ (hE y₁ le_rfl hy)
  
  have h4 : |∫ t in y₁..y₂, deriv (cosLogDiv τ) t * (Chebyshev.theta t - t)|
      ≤ C * (|τ| + 3) / (2 * Real.log y₁ ^ 2) := abs_integral_deriv_mul_sub_le' τ hC hE hy₁ hy
  have hb : 2 * C / Real.log y₁ ^ 3 = C / Real.log y₁ ^ 3 + C / Real.log y₁ ^ 3 := by ring
  rw [abs_le] at h1 h2 h3 h4 ⊢
  constructor <;>
    [linarith [h1.1, h2.1, h3.2, h4.2]; linarith [h1.2, h2.2, h3.1, h4.1]]

noncomputable def blockCosineConst (C : ℝ) : ℝ := 3 + 2 * C / Real.log 2 ^ 2 + 2 * C / Real.log 2

noncomputable def blockCosineWeightConst (C : ℝ) : ℝ := Real.exp 2 * blockCosineConst C

noncomputable def blockCosineSubConst (C : ℝ) : ℝ := 3 * blockCosineWeightConst C

lemma blockCosineConst_pos {C : ℝ} (hC : 0 ≤ C) : 0 < blockCosineConst C := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [blockCosineConst]
  positivity

lemma blockCosineWeightConst_pos {C : ℝ} (hC : 0 ≤ C) : 0 < blockCosineWeightConst C := by
  rw [blockCosineWeightConst]
  exact mul_pos (Real.exp_pos 2) (blockCosineConst_pos hC)

lemma blockCosineSubConst_pos {C : ℝ} (hC : 0 ≤ C) : 0 < blockCosineSubConst C := by
  rw [blockCosineSubConst]
  linarith [blockCosineWeightConst_pos hC]

theorem le_abs_cos_prime_sum_block_of_pnt {C : ℝ} (hC : 0 ≤ C)
    (hpnt : ∀ x ≥ 2, |Chebyshev.theta x - x| ≤ C * x / Real.log x ^ 2)
    :
    ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ y₁ y₂ : ℝ, 2 ≤ y₁ → y₁ ≤ y₂ →
    |∑ p ∈ Finset.Ioc ⌊y₁⌋₊ ⌊y₂⌋₊ with Nat.Prime p, Real.cos (τ * Real.log p) / p|
      ≤ blockCosineConst C / (τ * Real.log y₁) := by
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [blockCosineConst]
  intro τ hτ hτ1 y₁ y₂ hy₁ hy
  have hlog₁ : (0:ℝ) < Real.log y₁ := Real.log_pos (by linarith)
  have hmono : Real.log 2 ≤ Real.log y₁ := Real.log_le_log (by norm_num) hy₁
  refine (abs_cos_prime_sum_block_le hτ hC (fun s hs _ => hpnt s (le_trans hy₁ hs)) hy₁ hy).trans ?_
  rw [le_div_iff₀ (by positivity : (0:ℝ) < τ * Real.log y₁), add_mul, add_mul]
  have e1 : 3 / (τ * Real.log y₁) * (τ * Real.log y₁) = 3 := by field_simp
  have e2 : 2 * C / Real.log y₁ ^ 3 * (τ * Real.log y₁) = 2 * C * τ / Real.log y₁ ^ 2 := by
    field_simp
  have e3 : C * (|τ| + 3) / (2 * Real.log y₁ ^ 2) * (τ * Real.log y₁)
      = C * (τ + 3) * τ / (2 * Real.log y₁) := by
    rw [abs_of_pos hτ]; field_simp
  rw [e1, e2, e3]
  have hsq : Real.log 2 ^ 2 ≤ Real.log y₁ ^ 2 := by nlinarith
  have b1 : 2 * C * τ / Real.log y₁ ^ 2 ≤ 2 * C / Real.log 2 ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hC (sub_nonneg.mpr hsq),
      mul_nonneg (mul_nonneg hC (sq_nonneg (Real.log 2))) (sub_nonneg.mpr hτ1)]
  have b2 : C * (τ + 3) * τ / (2 * Real.log y₁) ≤ 2 * C / Real.log 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hC (sub_nonneg.mpr hmono), mul_nonneg hC (sub_nonneg.mpr hτ1),
      mul_nonneg (mul_nonneg hC hlog2.le) (sub_nonneg.mpr hτ1)]
  linarith

theorem exists_abs_cos_prime_sum_block_le' :
    ∃ K > 0, ∀ τ : ℝ, 0 < τ → ∀ y₁ y₂ : ℝ, Real.exp 1 ≤ y₁ → τ ^ 2 ≤ Real.log y₁ → y₁ ≤ y₂ →
      |∑ p ∈ Finset.Ioc ⌊y₁⌋₊ ⌊y₂⌋₊ with Nat.Prime p, Real.cos (τ * Real.log p) / p|
        ≤ K / (τ * Real.log y₁) := by
  obtain ⟨C, hC, hpnt⟩ := RS_prime.pnt
  refine ⟨3 + 4 * C, by positivity, ?_⟩
  intro τ hτ y₁ y₂ hy₁e hτ2 hy
  have hy₁ : (2 : ℝ) ≤ y₁ := by linarith [Real.exp_one_gt_d9]
  have hL1 : (1 : ℝ) ≤ Real.log y₁ := by
    have h := Real.log_le_log (Real.exp_pos 1) hy₁e
    rwa [Real.log_exp] at h
  have hL0 : (0 : ℝ) < Real.log y₁ := by linarith
  
  have hτL : τ ≤ Real.log y₁ := by nlinarith [sq_nonneg (τ - 1)]
  refine (abs_cos_prime_sum_block_le hτ hC (fun s hs _ => hpnt s (le_trans hy₁ hs)) hy₁ hy).trans ?_
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < τ * Real.log y₁), add_mul, add_mul]
  have e1 : 3 / (τ * Real.log y₁) * (τ * Real.log y₁) = 3 := by field_simp
  have e2 : 2 * C / Real.log y₁ ^ 3 * (τ * Real.log y₁) = 2 * C * τ / Real.log y₁ ^ 2 := by
    field_simp
  have e3 : C * (|τ| + 3) / (2 * Real.log y₁ ^ 2) * (τ * Real.log y₁)
      = C * (τ + 3) * τ / (2 * Real.log y₁) := by
    rw [abs_of_pos hτ]; field_simp
  rw [e1, e2, e3]
  have b1 : 2 * C * τ / Real.log y₁ ^ 2 ≤ 2 * C := by
    rw [div_le_iff₀ (by positivity)]
    have hLsq : τ ≤ Real.log y₁ ^ 2 := by
      nlinarith [mul_nonneg hL0.le (by linarith : (0 : ℝ) ≤ Real.log y₁ - 1)]
    nlinarith [mul_nonneg hC (by linarith : (0 : ℝ) ≤ Real.log y₁ ^ 2 - τ)]
  have b2 : C * (τ + 3) * τ / (2 * Real.log y₁) ≤ 2 * C := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hC (by linarith : (0 : ℝ) ≤ 4 * Real.log y₁ - (τ ^ 2 + 3 * τ))]
  linarith

lemma rpow_neg_two_mul_le_of_le {σ t η : ℝ} (ht : 1 ≤ t) (hσ : |σ| * Real.log t ≤ η) :
    t ^ (-(2 * σ)) ≤ rexp (2 * η) := by
  have ht0 : (0:ℝ) < t := by linarith
  have hlog : (0:ℝ) ≤ Real.log t := Real.log_nonneg ht
  rw [Real.rpow_def_of_pos ht0]
  refine Real.exp_le_exp.2 ?_
  have h2 : -|σ| * Real.log t ≤ σ * Real.log t :=
    mul_le_mul_of_nonneg_right (neg_abs_le σ) hlog
  nlinarith

lemma rpow_neg_two_mul_le {σ t : ℝ} (ht : 1 ≤ t) (hσ : |σ| * Real.log t ≤ 1) :
    t ^ (-(2 * σ)) ≤ rexp 2 := by
  simpa using rpow_neg_two_mul_le_of_le ht hσ

lemma le_rpow_neg_two_mul_of_le {σ t η : ℝ} (ht : 1 ≤ t) (hσ : |σ| * Real.log t ≤ η) :
    rexp (-(2 * η)) ≤ t ^ (-(2 * σ)) := by
  have ht0 : (0:ℝ) < t := by linarith
  have hlog : (0:ℝ) ≤ Real.log t := Real.log_nonneg ht
  rw [Real.rpow_def_of_pos ht0]
  refine Real.exp_le_exp.2 ?_
  have h2 : σ * Real.log t ≤ |σ| * Real.log t :=
    mul_le_mul_of_nonneg_right (le_abs_self σ) hlog
  nlinarith

theorem abs_cos_prime_sum_block_weight_le {τ σ M y₁ y₂ : ℝ} (hy₁ : 2 ≤ y₁) (hy : y₁ ≤ y₂)
    (hσ : |σ| * Real.log y₂ ≤ 1)
    (hM : ∀ u ∈ Set.Icc y₁ y₂,
      |∑ p ∈ Finset.Ioc ⌊y₁⌋₊ ⌊u⌋₊ with Nat.Prime p, Real.cos (τ * Real.log p) / p| ≤ M) :
    |∑ p ∈ Finset.Ioc ⌊y₁⌋₊ ⌊y₂⌋₊ with Nat.Prime p,
        Real.cos (τ * Real.log p) / (p : ℝ) ^ (1 + 2 * σ)|
      ≤ M * (rexp 2 * (1 + 2 * |σ| * Real.log (y₂ / y₁))) := by
  have hy₁0 : (0:ℝ) < y₁ := by linarith
  have hy₂0 : (0:ℝ) < y₂ := by linarith
  set c : ℕ → ℝ := fun k => if k.Prime then Real.cos (τ * Real.log k) / k else 0 with hc
  set f : ℝ → ℝ := fun u => u ^ (-(2 * σ)) with hfdef
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt f (-(2 * σ) * t ^ (-(2 * σ) - 1)) t :=
    fun t ht => Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hdeq : Set.EqOn (deriv f) (fun t => -(2 * σ) * t ^ (-(2 * σ) - 1)) (Set.Icc y₁ y₂) :=
    fun t ht => (hderiv t (lt_of_lt_of_le hy₁0 ht.1)).deriv
  have hf_diff : ∀ t ∈ Set.Icc y₁ y₂, DifferentiableAt ℝ f t :=
    fun t ht => (hderiv t (lt_of_lt_of_le hy₁0 ht.1)).differentiableAt
  have hf_int : IntegrableOn (deriv f) (Set.Icc y₁ y₂) := by
    refine (ContinuousOn.congr ?_ hdeq).integrableOn_Icc
    exact continuousOn_const.mul (continuousOn_id.rpow_const fun t ht =>
      Or.inl (lt_of_lt_of_le hy₁0 ht.1).ne')
  have hf_int' : IntervalIntegrable (deriv f) volume y₁ y₂ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hy).mpr hf_int
  have hMc : ∀ u ∈ Set.Icc y₁ y₂, |∑ k ∈ Finset.Ioc ⌊y₁⌋₊ ⌊u⌋₊, c k| ≤ M := by
    intro u hu
    have h := hM u hu
    rwa [Finset.sum_filter] at h
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hMc y₁ ⟨le_rfl, hy⟩)
  
  have hLHS : (∑ k ∈ Finset.Ioc ⌊y₁⌋₊ ⌊y₂⌋₊, f k * c k)
      = ∑ p ∈ Finset.Ioc ⌊y₁⌋₊ ⌊y₂⌋₊ with Nat.Prime p,
          Real.cos (τ * Real.log p) / (p : ℝ) ^ (1 + 2 * σ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hp : k.Prime
    · have hk0 : (0:ℝ) < k := by exact_mod_cast hp.pos
      have hpow : (k : ℝ) ^ (1 + 2 * σ) = (k : ℝ) * (k : ℝ) ^ (2 * σ) := by
        rw [Real.rpow_add hk0, Real.rpow_one]
      have hinv : (k : ℝ) ^ (-(2 * σ)) = ((k : ℝ) ^ (2 * σ))⁻¹ := Real.rpow_neg hk0.le _
      have hne : (k : ℝ) ^ (2 * σ) ≠ 0 := (Real.rpow_pos_of_pos hk0 _).ne'
      simp only [hc, hfdef, if_pos hp]
      rw [hpow, hinv]
      field_simp
    · simp only [hc, if_neg hp, mul_zero]
  rw [← hLHS]
  refine (abs_sum_mul_le_of_abs_sum_Ioc_le c hy₁0.le hy hf_diff hf_int hMc).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hM0
  
  have hfy₂ : |f y₂| ≤ rexp 2 := by
    rw [hfdef, abs_of_pos (Real.rpow_pos_of_pos hy₂0 _)]
    exact rpow_neg_two_mul_le (by linarith) hσ
  have hptd : ∀ t ∈ Set.Icc y₁ y₂, |deriv f t| ≤ 2 * |σ| * rexp 2 * (1 / t) := by
    intro t ht
    have ht0 : (0:ℝ) < t := lt_of_lt_of_le hy₁0 ht.1
    have hle : t ^ (-(2 * σ)) ≤ rexp 2 :=
      rpow_neg_two_mul_le (by linarith [ht.1])
        (le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log ht0 ht.2) (abs_nonneg σ)) hσ)
    have hsplit : t ^ (-(2 * σ) - 1) = t ^ (-(2 * σ)) * (1 / t) := by
      rw [Real.rpow_sub ht0, Real.rpow_one, div_eq_mul_one_div]
    have h2s : |(-(2 * σ))| = 2 * |σ| := by rw [abs_neg, abs_mul]; norm_num
    rw [hdeq ht, abs_mul, h2s, hsplit, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos ht0 _), abs_of_pos (by positivity : (0:ℝ) < 1 / t)]
    have hkey := mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 2 * |σ|)
      (by positivity : (0:ℝ) ≤ 1 / t)) (sub_nonneg.mpr hle)
    nlinarith [hkey]
  have hintbound : (∫ t in y₁..y₂, |deriv f t|) ≤ 2 * |σ| * rexp 2 * Real.log (y₂ / y₁) := by
    calc (∫ t in y₁..y₂, |deriv f t|)
        ≤ ∫ t in y₁..y₂, 2 * |σ| * rexp 2 * (1 / t) :=
          intervalIntegral.integral_mono_on hy hf_int'.abs
            ((intervalIntegrable_one_div hy₁0 hy).const_mul _) hptd
      _ = 2 * |σ| * rexp 2 * ∫ t in y₁..y₂, 1 / t := intervalIntegral.integral_const_mul _ _
      _ = 2 * |σ| * rexp 2 * Real.log (y₂ / y₁) := by
          rw [integral_one_div (zero_notMem_uIcc hy₁0 hy)]
  nlinarith [hfy₂, hintbound]

theorem abs_cos_prime_sum_block_weight_le_of_nonneg {τ σ M y₁ y₂ : ℝ} (hy₁ : 2 ≤ y₁)
    (hy : y₁ ≤ y₂) (hσ : 0 ≤ σ)
    (hM : ∀ u ∈ Set.Icc y₁ y₂,
      |∑ p ∈ Finset.Ioc ⌊y₁⌋₊ ⌊u⌋₊ with Nat.Prime p, Real.cos (τ * Real.log p) / p| ≤ M) :
    |∑ p ∈ Finset.Ioc ⌊y₁⌋₊ ⌊y₂⌋₊ with Nat.Prime p,
        Real.cos (τ * Real.log p) / (p : ℝ) ^ (1 + 2 * σ)| ≤ M := by
  have hy₁0 : (0:ℝ) < y₁ := by linarith
  have hy₂0 : (0:ℝ) < y₂ := by linarith
  set c : ℕ → ℝ := fun k => if k.Prime then Real.cos (τ * Real.log k) / k else 0 with hc
  set f : ℝ → ℝ := fun u => u ^ (-(2 * σ)) with hfdef
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt f (-(2 * σ) * t ^ (-(2 * σ) - 1)) t :=
    fun t ht => Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hdeq : Set.EqOn (deriv f) (fun t => -(2 * σ) * t ^ (-(2 * σ) - 1)) (Set.Icc y₁ y₂) :=
    fun t ht => (hderiv t (lt_of_lt_of_le hy₁0 ht.1)).deriv
  have hf_diff : ∀ t ∈ Set.Icc y₁ y₂, DifferentiableAt ℝ f t :=
    fun t ht => (hderiv t (lt_of_lt_of_le hy₁0 ht.1)).differentiableAt
  have hf_int : IntegrableOn (deriv f) (Set.Icc y₁ y₂) := by
    refine (ContinuousOn.congr ?_ hdeq).integrableOn_Icc
    exact continuousOn_const.mul (continuousOn_id.rpow_const fun t ht =>
      Or.inl (lt_of_lt_of_le hy₁0 ht.1).ne')
  have hf_int' : IntervalIntegrable (deriv f) volume y₁ y₂ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hy).mpr hf_int
  have hMc : ∀ u ∈ Set.Icc y₁ y₂, |∑ k ∈ Finset.Ioc ⌊y₁⌋₊ ⌊u⌋₊, c k| ≤ M := by
    intro u hu
    have h := hM u hu
    rwa [Finset.sum_filter] at h
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hMc y₁ ⟨le_rfl, hy⟩)
  have hLHS : (∑ k ∈ Finset.Ioc ⌊y₁⌋₊ ⌊y₂⌋₊, f k * c k)
      = ∑ p ∈ Finset.Ioc ⌊y₁⌋₊ ⌊y₂⌋₊ with Nat.Prime p,
          Real.cos (τ * Real.log p) / (p : ℝ) ^ (1 + 2 * σ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hp : k.Prime
    · have hk0 : (0:ℝ) < k := by exact_mod_cast hp.pos
      have hpow : (k : ℝ) ^ (1 + 2 * σ) = (k : ℝ) * (k : ℝ) ^ (2 * σ) := by
        rw [Real.rpow_add hk0, Real.rpow_one]
      have hinv : (k : ℝ) ^ (-(2 * σ)) = ((k : ℝ) ^ (2 * σ))⁻¹ := Real.rpow_neg hk0.le _
      have hne : (k : ℝ) ^ (2 * σ) ≠ 0 := (Real.rpow_pos_of_pos hk0 _).ne'
      simp only [hc, hfdef, if_pos hp]
      rw [hpow, hinv]
      field_simp
    · simp only [hc, if_neg hp, mul_zero]
  rw [← hLHS]
  refine (abs_sum_mul_le_of_abs_sum_Ioc_le c hy₁0.le hy hf_diff hf_int hMc).trans ?_
  
  have hneg : ∀ t ∈ Set.uIcc y₁ y₂, |deriv f t| = -deriv f t := by
    intro t ht
    rw [Set.uIcc_of_le hy] at ht
    have ht0 : (0:ℝ) < t := lt_of_lt_of_le hy₁0 ht.1
    have hle : deriv f t ≤ 0 := by
      rw [hdeq ht]
      have hp : (0:ℝ) ≤ t ^ (-(2 * σ) - 1) := (Real.rpow_pos_of_pos ht0 _).le
      simp only
      nlinarith
    exact abs_of_nonpos hle
  have hFTC : (∫ t in y₁..y₂, deriv f t) = f y₂ - f y₁ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => ?_) hf_int'
    rw [Set.uIcc_of_le hy] at ht
    have ht0 : (0:ℝ) < t := lt_of_lt_of_le hy₁0 ht.1
    rw [hdeq ht]
    exact hderiv t ht0
  have hint : (∫ t in y₁..y₂, |deriv f t|) = f y₁ - f y₂ := by
    rw [intervalIntegral.integral_congr hneg, intervalIntegral.integral_neg, hFTC]
    ring
  have hfy₂0 : (0:ℝ) < f y₂ := Real.rpow_pos_of_pos hy₂0 _
  have hfy₁1 : f y₁ ≤ 1 := by
    rw [hfdef]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  rw [hint, abs_of_pos hfy₂0]
  nlinarith [hfy₁1, hfy₂0, hM0]

theorem le_abs_cos_prime_sum_block_weight_of_block {C : ℝ} (hC : 0 ≤ C)
    (hbound :
      ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ y₁ y₂ : ℝ, 2 ≤ y₁ → y₁ ≤ y₂ →
      |∑ p ∈ Finset.Ioc ⌊y₁⌋₊ ⌊y₂⌋₊ with Nat.Prime p, Real.cos (τ * Real.log p) / p|
        ≤ blockCosineConst C / (τ * Real.log y₁)) :
    ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ σ y₁ y₂ : ℝ, 2 ≤ y₁ → y₁ ≤ y₂ →
      |σ| * Real.log y₂ ≤ 1 →
    |∑ p ∈ Finset.Ioc ⌊y₁⌋₊ ⌊y₂⌋₊ with Nat.Prime p,
        Real.cos (τ * Real.log p) / (p : ℝ) ^ (1 + 2 * σ)|
      ≤ blockCosineWeightConst C * (1 + 2 * |σ| * Real.log (y₂ / y₁)) / (τ * Real.log y₁) := by
  set K : ℝ := blockCosineConst C with hKdef
  have hK : (0 : ℝ) < K := blockCosineConst_pos hC
  rw [blockCosineWeightConst, ← hKdef]
  intro τ hτ hτ1 σ y₁ y₂ hy₁ hy hσ
  have hlog₁ : (0:ℝ) < Real.log y₁ := Real.log_pos (by linarith)
  refine (abs_cos_prime_sum_block_weight_le hy₁ hy hσ
    (fun u hu => hbound τ hτ hτ1 y₁ u hy₁ hu.1)).trans (le_of_eq ?_)
  field_simp

theorem exists_abs_cos_prime_sum_block_weight_le :
    ∃ K > 0, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ σ y₁ y₂ : ℝ, 2 ≤ y₁ → y₁ ≤ y₂ →
        |σ| * Real.log y₂ ≤ 1 →
      |∑ p ∈ Finset.Ioc ⌊y₁⌋₊ ⌊y₂⌋₊ with Nat.Prime p,
          Real.cos (τ * Real.log p) / (p : ℝ) ^ (1 + 2 * σ)|
        ≤ K * (1 + 2 * |σ| * Real.log (y₂ / y₁)) / (τ * Real.log y₁) := by
  obtain ⟨C, hC, hpnt⟩ := RS_prime.pnt
  exact ⟨blockCosineWeightConst C, blockCosineWeightConst_pos hC,
    le_abs_cos_prime_sum_block_weight_of_block hC (le_abs_cos_prime_sum_block_of_pnt hC hpnt)⟩

theorem exists_abs_cos_prime_sum_block_weight_le' :
    ∃ K > 0, ∀ τ : ℝ, 0 < τ → ∀ σ y₁ y₂ : ℝ, Real.exp 1 ≤ y₁ → τ ^ 2 ≤ Real.log y₁ → y₁ ≤ y₂ →
        |σ| * Real.log y₂ ≤ 1 →
      |∑ p ∈ Finset.Ioc ⌊y₁⌋₊ ⌊y₂⌋₊ with Nat.Prime p,
          Real.cos (τ * Real.log p) / (p : ℝ) ^ (1 + 2 * σ)|
        ≤ K * (1 + 2 * |σ| * Real.log (y₂ / y₁)) / (τ * Real.log y₁) := by
  obtain ⟨K, hK, hbound⟩ := exists_abs_cos_prime_sum_block_le'
  refine ⟨rexp 2 * K, by positivity, ?_⟩
  intro τ hτ σ y₁ y₂ hy₁e hτ2 hy hσ
  have hy₁ : (2 : ℝ) ≤ y₁ := by linarith [Real.exp_one_gt_d9]
  have hlog₁ : (0 : ℝ) < Real.log y₁ := Real.log_pos (by linarith)
  refine (abs_cos_prime_sum_block_weight_le hy₁ hy hσ
    (fun u hu => hbound τ hτ y₁ u hy₁e hτ2 hu.1)).trans (le_of_eq ?_)
  field_simp

lemma primesBelow_succ_eq_filter_Icc (n : ℕ) :
    Nat.primesBelow (n + 1) = {p ∈ Finset.Icc 0 n | p.Prime} :=
  Nat.primesLE_eq_filter_Icc_zero n

lemma primesBelow_succ_eq_filter_Ioc (n : ℕ) :
    Nat.primesBelow (n + 1) = {p ∈ Finset.Ioc 0 n | p.Prime} := by
  ext p
  simp only [Nat.mem_primesBelow, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨hlt, hp⟩
    exact ⟨⟨hp.pos, by omega⟩, hp⟩
  · rintro ⟨⟨_, hle⟩, hp⟩
    exact ⟨by omega, hp⟩

theorem exists_abs_cos_primesBelow_sub_log_min_le :
    ∃ B > 0, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ N : ℕ, 2 ≤ N →
      |∑ p ∈ Nat.primesBelow (N + 1), Real.cos (τ * Real.log p) / p
        - Real.log (min (Real.log N) (1 / τ) / Real.log 2)| ≤ B := by
  obtain ⟨B, hB, h⟩ := exists_abs_cos_prime_sum_sub_log_min_le
  refine ⟨B, hB, fun τ hτ hτ1 N hN => ?_⟩
  have hx : (2:ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hres := h τ hτ hτ1 (N : ℝ) hx
  rwa [Nat.floor_natCast, ← primesBelow_succ_eq_filter_Icc] at hres

theorem exists_abs_sum_primesBelow_inv_sub_log_log_le :
    ∃ C > 0, ∀ N : ℕ, 2 ≤ N →
      |∑ p ∈ Nat.primesBelow (N + 1), ((p : ℝ))⁻¹ - Real.log (Real.log N)| ≤ C := by
  obtain ⟨C, h⟩ := Mertens.sum_prime_div_eq_log_log
  refine ⟨|C| + 1, by positivity, fun N hN => ?_⟩
  have hx : (2:ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hres := h (N : ℝ) hx
  rw [Nat.floor_natCast, ← primesBelow_succ_eq_filter_Ioc] at hres
  simp only [one_div] at hres
  exact hres.trans (by linarith [le_abs_self C])

theorem exists_prod_one_add_le_rpow_log :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℕ, 2 ≤ y → ∀ c : ℝ, 0 ≤ c → ∀ a : ℕ → ℝ,
      (∀ p ∈ Nat.primesBelow (y + 1), 0 ≤ a p) →
      (∀ p ∈ Nat.primesBelow (y + 1), a p ≤ c * ((p : ℝ))⁻¹) →
      ∏ p ∈ Nat.primesBelow (y + 1), (1 + a p) ≤ Real.exp (c * C) * (Real.log y) ^ c := by
  refine ⟨1.42, by norm_num, ?_⟩
  intro y hy c hc a ha0 hale
  have hy2 : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hlogy : (0 : ℝ) < Real.log y := Real.log_pos (by linarith)
  calc ∏ p ∈ Nat.primesBelow (y + 1), (1 + a p)
      ≤ ∏ p ∈ Nat.primesBelow (y + 1), Real.exp (a p) :=
        Finset.prod_le_prod₀ (fun p hp => by linarith [ha0 p hp])
          (fun p _ => by linarith [Real.add_one_le_exp (a p)])
    _ = Real.exp (∑ p ∈ Nat.primesBelow (y + 1), a p) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (c * (Real.log (Real.log y) + 1.42)) := by
        refine Real.exp_le_exp.2 ?_
        have h1 : ∑ p ∈ Nat.primesBelow (y + 1), a p
            ≤ ∑ p ∈ Nat.primesBelow (y + 1), c * ((p : ℝ))⁻¹ := Finset.sum_le_sum hale
        rw [← Finset.mul_sum] at h1
        have h2 : ∑ p ∈ Nat.primesBelow (y + 1), ((p : ℝ))⁻¹
            ≤ Real.log (Real.log y) + 1.42 := sum_primesBelow_inv_le_log_log_add hy
        exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hc)
    _ = Real.exp (c * 1.42) * (Real.log y) ^ c := by
        rw [Real.rpow_def_of_pos hlogy, ← Real.exp_add]
        ring_nf

end RMF
end HarperUnit72
