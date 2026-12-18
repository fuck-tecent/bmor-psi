import Mathlib
import Conjectures.Goldbach.MontgomeryVaughan1974HilbertInequalityDirichletPolynomials.Weighted
import Conjectures.PaperProblems.PrimitiveLLineSimpleGain.Kernel
import Conjectures.PaperProblems.PrimitiveLLineSimpleGain.PrimeSum
import Conjectures.PaperProblems.PrimitiveLLineSimpleGain.QuarticMellin
import Conjectures.PaperProblems.PrimitiveLLineSimpleGain.ExplicitFormula

noncomputable section

open Complex Real Filter MeasureTheory Set
open scoped Topology BigOperators Classical
open Conjectures.PaperProblems.PrimitiveLLineSimpleGain.Kernel
open Conjectures.PaperProblems.PrimitiveLLineSimpleGain.PrimeSum
open Conjectures.PaperProblems.PrimitiveLLineSimpleGain.QuarticMellin
open Conjectures.PaperProblems.PrimitiveLLineSimpleGain.ExplicitFormula

namespace Conjectures.PaperProblems.PrimitiveLLineSimpleGain.MeanSquare

/-! ### 1. Continuity and uniform bounds for zeroSum and primeSum -/

lemma norm_zeroSum_le_const {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x t : ℝ) :
    ‖zeroSum χ x t‖ ≤
      48 * (2 + |t|) ^ 4 *
        ∑' z : ℂ, if 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 then
          (analyticOrderNatAt χ.LFunction z : ℝ) / (2 + |z.im|) ^ 3
        else 0 := by
  have hs := summable_norm_zeroSum χ x t
  have hc := summable_criticalZeros_inv_cube χ
  calc
    ‖zeroSum χ x t‖
      ≤ ∑' z : ℂ, ‖if 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 then
          (analyticOrderNatAt χ.LFunction z : ℂ) * (psi (t - z.im) : ℂ) *
            Complex.exp (((z.im * Real.log x : ℝ) : ℂ) * I)
        else 0‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' z : ℂ, 48 * (2 + |t|) ^ 4 *
          (if 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 then
            (analyticOrderNatAt χ.LFunction z : ℝ) / (2 + |z.im|) ^ 3
          else 0) := by
        refine hs.tsum_le_tsum (fun z => ?_) (hc.mul_left _)
        split_ifs with hz
        · rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
            Real.norm_of_nonneg (psi_nonneg _), Complex.norm_exp_ofReal_mul_I, mul_one]
          have hpsi := psi_le_const_div_fourth t z.im
          have h4to3 : 48 * (2 + |t|) ^ 4 / (2 + |z.im|) ^ 4 ≤ 48 * (2 + |t|) ^ 4 / (2 + |z.im|) ^ 3 := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            have h2 : (2 : ℝ) ≤ 2 + |z.im| := by linarith [abs_nonneg z.im]
            nlinarith [pow_pos (by linarith : (0 : ℝ) < 2 + |z.im|) 3]
          calc
            (analyticOrderNatAt χ.LFunction z : ℝ) * psi (t - z.im)
              ≤ (analyticOrderNatAt χ.LFunction z : ℝ) * (48 * (2 + |t|) ^ 4 / (2 + |z.im|) ^ 3) :=
                mul_le_mul_of_nonneg_left (hpsi.trans h4to3) (Nat.cast_nonneg _)
            _ = 48 * (2 + |t|) ^ 4 * ((analyticOrderNatAt χ.LFunction z : ℝ) / (2 + |z.im|) ^ 3) := by ring
        · simp
    _ = _ := tsum_mul_left

lemma continuous_zeroSum_pair {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T : ℝ} (hT : 0 < T) :
    Continuous (fun p : ℝ × ℝ => zeroSum χ (T ^ p.1) p.2) := by
  rw [continuous_iff_continuousAt]
  intro p0
  let M : ℝ := |p0.2| + 1
  let U : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo (p0.2 - 1) (p0.2 + 1)
  have hU_open : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have hU_mem : p0 ∈ U := ⟨Set.mem_univ _, by linarith, by linarith⟩
  have hcontOn : ContinuousOn (fun p : ℝ × ℝ => zeroSum χ (T ^ p.1) p.2) U := by
    let f : ℂ → ℝ × ℝ → ℂ := fun z p =>
      if 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 then
        (analyticOrderNatAt χ.LFunction z : ℂ) * (psi (p.2 - z.im) : ℂ) *
          Complex.exp (((z.im * Real.log (T ^ p.1) : ℝ) : ℂ) * I)
      else 0
    have hcont_f : ∀ z : ℂ, ContinuousOn (f z) U := fun z => by
      dsimp [f]
      split_ifs
      · refine Continuous.continuousOn ?_
        have h1 : Continuous (fun p : ℝ × ℝ => (psi (p.2 - z.im) : ℂ)) :=
          Complex.continuous_ofReal.comp (psi_continuous.comp (continuous_snd.sub continuous_const))
        have h2 : Continuous (fun p : ℝ × ℝ => Complex.exp (((z.im * Real.log (T ^ p.1) : ℝ) : ℂ) * I)) := by
          simp_rw [Real.log_rpow hT]
          exact Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_fst.mul continuous_const))).mul
              continuous_const)
        exact (continuous_const.mul h1).mul h2
      · exact continuousOn_const
    have hbound : ∀ z : ℂ, ∀ p ∈ U,
        ‖f z p‖ ≤ 48 * (2 + M) ^ 4 *
          (if 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 then
            (analyticOrderNatAt χ.LFunction z : ℝ) / (2 + |z.im|) ^ 3
          else 0) := by
      intro z p hp
      dsimp [f]
      split_ifs with hz
      · rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
          Real.norm_of_nonneg (psi_nonneg _), Complex.norm_exp_ofReal_mul_I, mul_one]
        have hp2 : |p.2| ≤ M := by
          dsimp [M]; rw [abs_le]
          have h1 := neg_abs_le p0.2
          have h2 := le_abs_self p0.2
          constructor <;> linarith [hp.2.1, hp.2.2]
        have hpsi := psi_le_const_div_fourth p.2 z.im
        have h4to3 : 48 * (2 + |p.2|) ^ 4 / (2 + |z.im|) ^ 4 ≤ 48 * (2 + M) ^ 4 / (2 + |z.im|) ^ 3 := by
          have hnum : (2 + |p.2|) ^ 4 ≤ (2 + M) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
          have hden : (2 + |z.im|) ^ 3 ≤ (2 + |z.im|) ^ 4 := by
            have h2 : (2 : ℝ) ≤ 2 + |z.im| := by linarith [abs_nonneg z.im]
            nlinarith [pow_pos (by linarith : (0 : ℝ) < 2 + |z.im|) 3]
          calc
            48 * (2 + |p.2|) ^ 4 / (2 + |z.im|) ^ 4
              ≤ 48 * (2 + M) ^ 4 / (2 + |z.im|) ^ 4 := by gcongr
            _ ≤ 48 * (2 + M) ^ 4 / (2 + |z.im|) ^ 3 :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        calc
          (analyticOrderNatAt χ.LFunction z : ℝ) * psi (p.2 - z.im)
            ≤ (analyticOrderNatAt χ.LFunction z : ℝ) * (48 * (2 + M) ^ 4 / (2 + |z.im|) ^ 3) :=
              mul_le_mul_of_nonneg_left (hpsi.trans h4to3) (Nat.cast_nonneg _)
          _ = 48 * (2 + M) ^ 4 * ((analyticOrderNatAt χ.LFunction z : ℝ) / (2 + |z.im|) ^ 3) := by ring
      · simp
    exact continuousOn_tsum hcont_f ((summable_criticalZeros_inv_cube χ).mul_left (48 * (2 + M) ^ 4)) hbound
  exact hcontOn.continuousAt (hU_open.mem_nhds hU_mem)

lemma continuous_primeSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 1 ≤ x) :
    Continuous (fun t : ℝ => primeSum χ x t) := by
  have hx0 : 0 < x := by linarith
  let f : ℕ → ℝ → ℂ := fun n t => χ (n : ZMod q) * (dirCoeff x n : ℂ) * ((n : ℂ) ^ (-(t : ℂ) * I))
  have hcont : ∀ n : ℕ, Continuous (f n) := fun n => by
    dsimp [f]
    by_cases hn : n = 0
    · subst hn; simp [dirCoeff_zero]; exact continuous_const
    · have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      simp_rw [Complex.cpow_def_of_ne_zero hne]
      exact continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul ((Complex.continuous_ofReal.neg).mul continuous_const)))
  have hbd : ∀ n : ℕ, ∀ t : ℝ, ‖f n t‖ ≤ |dirCoeff x n| := fun n t => by
    dsimp [f]
    rw [abs_of_nonneg (dirCoeff_nonneg hx0 n)]
    by_cases hn : n = 0
    · subst hn; simp [dirCoeff_zero]
    · have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (dirCoeff_nonneg hx0 n),
        show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast, Complex.norm_cpow_eq_rpow_re_of_pos hnp]
      have hre : (-(t : ℂ) * I).re = 0 := by simp
      rw [hre, Real.rpow_zero, mul_one]
      exact mul_le_of_le_one_left (dirCoeff_nonneg hx0 n) (χ.norm_le_one _)
  exact continuous_tsum hcont (summable_abs_dirCoeff hx) hbd

/-! ### 2. Weighted elementary AM-GM inequality -/

private lemma norm_add_sq_le_weighted (u v : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ‖u + v‖ ^ 2 ≤ (1 + δ) * ‖u‖ ^ 2 + (1 + δ⁻¹) * ‖v‖ ^ 2 := by
  have htri : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  have hsq : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have ham : 2 * ‖u‖ * ‖v‖ ≤ δ * ‖u‖ ^ 2 + δ⁻¹ * ‖v‖ ^ 2 := by
    have h0 : 0 ≤ (δ * ‖u‖ - ‖v‖) ^ 2 / δ := div_nonneg (sq_nonneg _) hδ.le
    have hid : (δ * ‖u‖ - ‖v‖) ^ 2 / δ = δ * ‖u‖ ^ 2 - 2 * ‖u‖ * ‖v‖ + δ⁻¹ * ‖v‖ ^ 2 := by
      field_simp [hδ.ne']; ring
    linarith
  nlinarith

private lemma norm_sub_sq_le_weighted (u v : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ‖u - v‖ ^ 2 ≤ (1 + δ⁻¹) * ‖u‖ ^ 2 + (1 + δ) * ‖v‖ ^ 2 := by
  have h := norm_add_sq_le_weighted (-v) u hδ
  rw [norm_neg, show -v + u = u - v by ring] at h
  linarith

/-! ### 3. Prime-sum mean square via Montgomery-Vaughan 1974 -/

private lemma four_le_log_of_hundred_le {T : ℝ} (hT : 100 ≤ T) : 4 ≤ Real.log T := by
  have he4 : Real.exp 4 ≤ 100 := by
    have h := Real.exp_bound (x := (1 : ℝ)) (n := 5) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial] at h
    have he1 : Real.exp 1 ≤ 2.75 := by linarith [(abs_le.mp h).2]
    have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have hp := pow_le_pow_left₀ (Real.exp_pos 1).le he1 4
    norm_num at hp
    linarith
  calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
    _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 4) (he4.trans hT)

private lemma sq_log_le_four_mul {T : ℝ} (hT : 100 ≤ T) : (Real.log T) ^ 2 ≤ 4 * T := by
  have hTpos : 0 < T := by linarith
  have hlog_ge := four_le_log_of_hundred_le hT
  have hsq' : Real.log T ≤ 2 * Real.sqrt T := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hTpos)
    rw [Real.log_sqrt hTpos.le] at h; linarith
  have h1 := pow_le_pow_left₀ (by linarith) hsq' 2
  rw [mul_pow, Real.sq_sqrt hTpos.le] at h1
  linarith

private lemma log_le_quarter_of_hundred_le {T : ℝ} (hT : 100 ≤ T) : Real.log T ≤ T / 4 := by
  have hTpos : 0 < T := by linarith
  have hsq' : Real.log T ≤ 2 * Real.sqrt T := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hTpos)
    rw [Real.log_sqrt hTpos.le] at h; linarith
  have hs10 : 10 ≤ Real.sqrt T := by
    rw [Real.le_sqrt (by norm_num) hTpos.le]; norm_num; linarith
  have hst : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hTpos.le
  nlinarith

private lemma primeSum_tail_norm_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x : ℝ} (hx : 1 ≤ x) {M : ℕ} (hM : x ≤ (M : ℝ)) (t : ℝ) :
    ‖primeSum χ x t -
      GoldbachMV74.dirichletPoly (fun n => χ (n : ZMod q) * (dirCoeff x n : ℂ)) M ((0 : ℂ) + (t : ℂ) * I)‖ ≤
      16 * x / (M : ℝ) ^ (1 / 4 : ℝ) := by
  have hx0 : 0 < x := by linarith
  let f : ℕ → ℂ := fun n => χ (n : ZMod q) * (dirCoeff x n : ℂ) * ((n : ℂ) ^ (-(t : ℂ) * I))
  have hfs : Summable (fun n : ℕ => ‖f n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (summable_abs_dirCoeff hx)
    dsimp [f]
    rw [abs_of_nonneg (dirCoeff_nonneg hx0 n)]
    by_cases hn : n = 0
    · subst hn; simp [dirCoeff_zero]
    · have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (dirCoeff_nonneg hx0 n),
        show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast, Complex.norm_cpow_eq_rpow_re_of_pos hnp]
      have hre : (-(t : ℂ) * I).re = 0 := by simp
      rw [hre, Real.rpow_zero, mul_one]
      exact mul_le_of_le_one_left (dirCoeff_nonneg hx0 n) (χ.norm_le_one _)
  have hpoly : GoldbachMV74.dirichletPoly (fun n => χ (n : ZMod q) * (dirCoeff x n : ℂ)) M ((0 : ℂ) + (t : ℂ) * I) =
      ∑ n ∈ Finset.range (M + 1), f n := by
    unfold GoldbachMV74.dirichletPoly
    have hsplit : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hf0 : f 0 = 0 := by simp [f, dirCoeff_zero]
    rw [hf0, zero_add (∑ n ∈ Finset.Icc 1 M, f n)]
    refine Finset.sum_congr rfl fun n _ => by simp [f]
  rw [hpoly]
  have hlim : Tendsto (fun K : ℕ => (∑ n ∈ Finset.range (K + 1), f n) - ∑ n ∈ Finset.range (M + 1), f n)
      atTop (𝓝 (primeSum χ x t - ∑ n ∈ Finset.range (M + 1), f n)) := by
    have hs1 : Tendsto (fun K : ℕ => ∑ n ∈ Finset.range (K + 1), f n) atTop (𝓝 (∑' n : ℕ, f n)) :=
      hfs.of_norm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    exact hs1.sub tendsto_const_nhds
  refine le_of_tendsto hlim.norm ?_
  filter_upwards [eventually_ge_atTop M] with K hMK
  have hsub : Finset.range (M + 1) ⊆ Finset.range (K + 1) := Finset.range_mono (by omega)
  have hsdiff : Finset.range (K + 1) \ Finset.range (M + 1) = Finset.Ioc M K := by
    ext n; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ioc]; omega
  have hrew : (∑ n ∈ Finset.range (K + 1), f n) - ∑ n ∈ Finset.range (M + 1), f n =
      ∑ n ∈ Finset.Ioc M K, f n := by
    rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]
  rw [hrew]
  calc
    ‖∑ n ∈ Finset.Ioc M K, f n‖ ≤ ∑ n ∈ Finset.Ioc M K, ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Ioc M K, |dirCoeff x n| := by
        refine Finset.sum_le_sum fun n hn => ?_
        dsimp [f]
        rw [abs_of_nonneg (dirCoeff_nonneg hx0 n)]
        have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
        have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (dirCoeff_nonneg hx0 n),
          show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast, Complex.norm_cpow_eq_rpow_re_of_pos hnp]
        have hre : (-(t : ℂ) * I).re = 0 := by simp
        rw [hre, Real.rpow_zero, mul_one]
        exact mul_le_of_le_one_left (dirCoeff_nonneg hx0 n) (χ.norm_le_one _)
    _ ≤ 16 * x / (M : ℝ) ^ (1 / 4 : ℝ) := primeSum_abs_tail_le hx hM

private lemma weightedHilbertConstant_nonneg :
    0 ≤ AnalyticNumberTheory.AnalyticTools.weightedHilbertConstant := by
  have h0 := GoldbachMV74.weighted_dirichletPoly_mean_square
    (fun n : ℕ => if n = 1 then (1 : ℂ) else 0) 1 0 0 1
  have hrhs : (∑ n ∈ Finset.Icc (1 : ℕ) 1,
      (n : ℝ) * ‖if n = 1 then (1 : ℂ) else 0‖ ^ 2 * (n : ℝ) ^ (-2 * (0 : ℝ))) = 1 := by
    simp
  rw [hrhs, mul_one] at h0
  exact (mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < 4)).mp ((abs_nonneg _).trans h0)

private lemma continuous_dirichletPoly_norm_sq (a : ℕ → ℂ) (M : ℕ) :
    Continuous (fun t : ℝ => ‖GoldbachMV74.dirichletPoly a M ((0 : ℂ) + (t : ℂ) * I)‖ ^ 2) := by
  refine (continuous_norm.comp ?_).pow 2
  unfold GoldbachMV74.dirichletPoly
  have hterm : ∀ n ∈ Finset.Icc 1 M,
      Continuous (fun t : ℝ => a n * (n : ℂ) ^ (-((0 : ℂ) + (t : ℂ) * I))) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp_rw [Complex.cpow_def_of_ne_zero hne]
    exact continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg)))
  refine Finset.induction_on (Finset.Icc 1 M) (by simpa using continuous_const) (fun n s hns ih => ?_) hterm
  intro ht
  have h1 := ht n (Finset.mem_insert_self n s)
  have h2 := ih fun k hk => ht k (Finset.mem_insert_of_mem hk)
  have hrew : (fun t : ℝ => ∑ k ∈ insert n s, a k * (k : ℂ) ^ (-((0 : ℂ) + (t : ℂ) * I))) =
      fun t : ℝ => a n * (n : ℂ) ^ (-((0 : ℂ) + (t : ℂ) * I)) +
        ∑ k ∈ s, a k * (k : ℂ) ^ (-((0 : ℂ) + (t : ℂ) * I)) := by
    ext t; exact Finset.sum_insert hns
  rw [hrew]
  exact h1.add h2

private lemma primeSum_tail_sq_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T α : ℝ} (hT : 100 ≤ T) (hα0 : 0 ≤ α) (hαb : α ≤ beta) (t : ℝ) :
    let x : ℝ := T ^ α
    let M : ℕ := ⌈T ^ (6 : ℝ)⌉₊
    ‖primeSum χ x t -
      GoldbachMV74.dirichletPoly (fun n => χ (n : ZMod q) * (dirCoeff x n : ℂ)) M ((0 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
      256 / T := by
  intro x M
  have hTpos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hx1 : 1 ≤ x := Real.one_le_rpow hT1 hα0
  have hx_le_T : x ≤ T := by
    calc x ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (hαb.trans beta_lt_one.le)
      _ = T := Real.rpow_one T
  have hT6_le_M : T ^ (6 : ℝ) ≤ (M : ℝ) := Nat.le_ceil _
  have hx_le_M : x ≤ (M : ℝ) := by
    have hT_le_T6 : T ≤ T ^ (6 : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num : (1 : ℝ) ≤ 6)
    exact hx_le_T.trans (hT_le_T6.trans hT6_le_M)
  have ht1 := primeSum_tail_norm_le χ hx1 hx_le_M t
  have hM14 : T ^ (3 / 2 : ℝ) ≤ (M : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hT6_le_M (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_mul hTpos.le] at h1
    norm_num at h1; exact h1
  have ht2 : 16 * x / (M : ℝ) ^ (1 / 4 : ℝ) ≤ 16 / Real.sqrt T := by
    have hdiv : 16 * x / (M : ℝ) ^ (1 / 4 : ℝ) ≤ 16 * T / T ^ (3 / 2 : ℝ) :=
      div_le_div₀ (by positivity) (by linarith) (by positivity) hM14
    refine hdiv.trans_eq ?_
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hTpos, Real.rpow_one]
    field_simp [hTpos.ne', (Real.rpow_pos_of_pos hTpos (1 / 2 : ℝ)).ne']
  have ht3 := pow_le_pow_left₀ (norm_nonneg _) (ht1.trans ht2) 2
  rw [div_pow, Real.sq_sqrt hTpos.le] at ht3
  exact ht3.trans_eq (by norm_num)

private lemma primeSum_meanSquare_upper {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ T α : ℝ, 100 ≤ T → 0 ≤ α → α ≤ beta →
      (∫ t in (T - Real.log T)..(2 * T + Real.log T), ‖primeSum χ (T ^ α) t‖ ^ 2) ≤
        (11 / 96 : ℝ) * α * (T * Real.log T) + C * (T + T ^ beta * Real.log T) := by
  obtain ⟨Csq, hCsq, hsq⟩ := primeSum_sq_le hRH
  obtain ⟨Clin, hClin, hlin⟩ := primeSum_lin_sq_le
  let H : ℝ := AnalyticNumberTheory.AnalyticTools.weightedHilbertConstant
  have hH : 0 ≤ H := weightedHilbertConstant_nonneg
  let C : ℝ := 4 * Csq + 16 * H * Clin + 2000
  refine ⟨C, by dsimp [C]; positivity, fun T α hT hα0 hαb => ?_⟩
  have hTpos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hlogT_ge : 4 ≤ Real.log T := four_le_log_of_hundred_le hT
  have hlogT_le : Real.log T ≤ T / 4 := log_le_quarter_of_hundred_le hT
  have hsq_log : (Real.log T) ^ 2 ≤ 4 * T := sq_log_le_four_mul hT
  let A : ℝ := T - Real.log T
  let B : ℝ := 2 * T + Real.log T
  have hAB : A ≤ B := by dsimp [A, B]; linarith
  have hBA : B - A = T + 2 * Real.log T := by dsimp [A, B]; ring
  have hBA_le : B - A ≤ 2 * T := by rw [hBA]; linarith
  let x : ℝ := T ^ α
  have hx1 : 1 ≤ x := Real.one_le_rpow hT1 hα0
  have hx0 : 0 < x := by linarith
  have hx_le : x ≤ T ^ beta := Real.rpow_le_rpow_of_exponent_le hT1 hαb
  have hx_le_T : x ≤ T := by
    calc x ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by dsimp [beta] at hαb; linarith)
      _ = T := Real.rpow_one T
  have hlogx : Real.log x = α * Real.log T := Real.log_rpow hTpos α
  let M : ℕ := ⌈T ^ (6 : ℝ)⌉₊
  have hT6_le_M : T ^ (6 : ℝ) ≤ (M : ℝ) := Nat.le_ceil _
  have hx_le_M : x ≤ (M : ℝ) := by
    have hT_le_T6 : T ≤ T ^ (6 : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num : (1 : ℝ) ≤ 6)
    exact hx_le_T.trans (hT_le_T6.trans hT6_le_M)
  let a : ℕ → ℂ := fun n => χ (n : ZMod q) * (dirCoeff x n : ℂ)
  let P : ℝ → ℂ := fun t => GoldbachMV74.dirichletPoly a M ((0 : ℂ) + (t : ℂ) * I)
  have hmv := GoldbachMV74.weighted_dirichletPoly_mean_square a M 0 A B
  simp only [mul_zero, Real.rpow_zero, mul_one] at hmv
  have ha_le : ∀ n : ℕ, ‖a n‖ ^ 2 ≤ (dirCoeff x n) ^ 2 := fun n => by
    dsimp [a]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (dirCoeff_nonneg hx0 n)]
    have hle := mul_le_of_le_one_left (dirCoeff_nonneg hx0 n) (χ.norm_le_one (n : ZMod q))
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (dirCoeff_nonneg hx0 n)) hle 2
  have hdiag : (∑ n ∈ Finset.Icc 1 M, ‖a n‖ ^ 2) ≤ (11 / 96 : ℝ) * Real.log x + Csq :=
    (Finset.sum_le_sum fun n _ => ha_le n).trans (hsq x hx1 M)
  have hoff : (∑ n ∈ Finset.Icc 1 M, (n : ℝ) * ‖a n‖ ^ 2) ≤ Clin * x * (Real.log x + 1) :=
    (Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (ha_le n) (Nat.cast_nonneg n)).trans (hlin x hx1 M)
  have hP_int_le : (∫ t in A..B, ‖P t‖ ^ 2) ≤
      (B - A) * ((11 / 96 : ℝ) * Real.log x + Csq) + 4 * H * (Clin * x * (Real.log x + 1)) := by
    have h1 := (abs_le.mp hmv).2
    have h2 : (B - A) * (∑ n ∈ Finset.Icc 1 M, ‖a n‖ ^ 2) ≤
        (B - A) * ((11 / 96 : ℝ) * Real.log x + Csq) :=
      mul_le_mul_of_nonneg_left hdiag (by linarith)
    have h3 : 4 * H * (∑ n ∈ Finset.Icc 1 M, (n : ℝ) * ‖a n‖ ^ 2) ≤
        4 * H * (Clin * x * (Real.log x + 1)) :=
      mul_le_mul_of_nonneg_left hoff (by positivity)
    dsimp [P, H] at h1 ⊢
    linarith
  have htail_pt : ∀ t : ℝ, ‖primeSum χ x t - P t‖ ^ 2 ≤ 256 / T :=
    fun t => primeSum_tail_sq_le χ hT hα0 hαb t
  let δ : ℝ := (Real.log T)⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hpt_sq : ∀ t ∈ Set.Icc A B,
      ‖primeSum χ x t‖ ^ 2 ≤ (1 + δ) * ‖P t‖ ^ 2 + (1 + δ⁻¹) * (256 / T) := by
    intro t _
    have h1 := norm_add_sq_le_weighted (P t) (primeSum χ x t - P t) hδ
    rw [add_sub_cancel] at h1
    have h2 : (1 + δ⁻¹) * ‖primeSum χ x t - P t‖ ^ 2 ≤ (1 + δ⁻¹) * (256 / T) :=
      mul_le_mul_of_nonneg_left (htail_pt t) (by positivity)
    linarith
  have hP_cont : Continuous (fun t : ℝ => ‖P t‖ ^ 2) := continuous_dirichletPoly_norm_sq a M
  have hPS_cont : Continuous (fun t : ℝ => ‖primeSum χ x t‖ ^ 2) :=
    (continuous_norm.comp (continuous_primeSum χ hx1)).pow 2
  have hi_P : IntervalIntegrable (fun t : ℝ => (1 + δ) * ‖P t‖ ^ 2) volume A B :=
    (hP_cont.const_mul (1 + δ)).intervalIntegrable A B
  have hi_c : IntervalIntegrable (fun _ : ℝ => (1 + δ⁻¹) * (256 / T)) volume A B :=
    continuous_const.intervalIntegrable A B
  have hint_le := intervalIntegral.integral_mono_on hAB
    (hPS_cont.intervalIntegrable (μ := volume) A B) (hi_P.add hi_c) hpt_sq
  rw [intervalIntegral.integral_add hi_P hi_c,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hint_le
  have hδ_le : δ ≤ 1 / 4 := by
    dsimp [δ]; exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  have h1δ_le : 1 + δ ≤ 2 := by linarith
  have hterm1 : (1 + δ) * ((B - A) * ((11 / 96 : ℝ) * Real.log x + Csq)) ≤
      (11 / 96 : ℝ) * α * (T * Real.log T) + (4 * Csq + 2) * T := by
    rw [hBA, hlogx]
    have hα1 : α ≤ 1 := by dsimp [beta] at hαb; linarith
    have hmain_exp : (1 + δ) * ((T + 2 * Real.log T) * ((11 / 96 : ℝ) * (α * Real.log T) + Csq)) =
        (11 / 96 : ℝ) * α * (T * Real.log T) +
        (11 / 96 : ℝ) * α * (T * (δ * Real.log T)) +
        (1 + δ) * (2 * Real.log T) * ((11 / 96 : ℝ) * (α * Real.log T)) +
        (1 + δ) * (T + 2 * Real.log T) * Csq := by ring
    rw [hmain_exp]
    have hδlog : δ * Real.log T = 1 := inv_mul_cancel₀ (by linarith)
    rw [hδlog, mul_one]
    have h1 : (11 / 96 : ℝ) * α * T ≤ (11 / 96 : ℝ) * T := by nlinarith only [hα1, hTpos]
    have h2 : (1 + δ) * (2 * Real.log T) * ((11 / 96 : ℝ) * (α * Real.log T)) ≤ (11 / 6 : ℝ) * T := by
      have ha : (1 + δ) * α ≤ 2 := by nlinarith only [h1δ_le, hα0, hα1]
      have hrew : (1 + δ) * (2 * Real.log T) * ((11 / 96 : ℝ) * (α * Real.log T)) =
          ((1 + δ) * α) * ((11 / 48 : ℝ) * (Real.log T) ^ 2) := by ring
      rw [hrew]
      nlinarith only [ha, hsq_log, hTpos]
    have h3 : (1 + δ) * (T + 2 * Real.log T) * Csq ≤ 4 * Csq * T := by
      have hBA3 : T + 2 * Real.log T ≤ 2 * T := by linarith only [hlogT_le, hTpos]
      have h12 : (1 + δ) * (T + 2 * Real.log T) ≤ 4 * T := by nlinarith only [h1δ_le, hBA3, hTpos, hlogT_ge]
      nlinarith only [h12, hCsq]
    linarith only [h1, h2, h3, hTpos]
  have hterm2 : (1 + δ) * (4 * H * (Clin * x * (Real.log x + 1))) ≤
      16 * H * Clin * (T ^ beta * Real.log T) := by
    have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hlogx_le : Real.log x + 1 ≤ 2 * Real.log T := by
      rw [hlogx]
      have hα1 : α ≤ 1 := by dsimp [beta] at hαb; linarith only [hαb]
      nlinarith only [hα1, hlogT_ge]
    have hprod : x * (Real.log x + 1) ≤ T ^ beta * (2 * Real.log T) :=
      mul_le_mul hx_le hlogx_le (by linarith only [hlogx_nn]) (by positivity)
    have h1 : 4 * H * (Clin * x * (Real.log x + 1)) ≤ 8 * H * Clin * (T ^ beta * Real.log T) := by
      have heq1 : 4 * H * (Clin * x * (Real.log x + 1)) = (4 * H * Clin) * (x * (Real.log x + 1)) := by ring
      have heq2 : 8 * H * Clin * (T ^ beta * Real.log T) = (4 * H * Clin) * (T ^ beta * (2 * Real.log T)) := by ring
      rw [heq1, heq2]
      exact mul_le_mul_of_nonneg_left hprod (by positivity)
    have hnn : 0 ≤ 8 * H * Clin * (T ^ beta * Real.log T) := by positivity
    nlinarith only [h1δ_le, h1, hnn, hδ]
  have hterm3 : (B - A) * ((1 + δ⁻¹) * (256 / T)) ≤ 1024 * T := by
    have hδinv : δ⁻¹ = Real.log T := inv_inv (Real.log T)
    rw [hδinv]
    have h1 : 1 + Real.log T ≤ 2 * Real.log T := by linarith only [hlogT_ge]
    have h2 : (B - A) * ((1 + Real.log T) * (256 / T)) ≤ (2 * T) * ((2 * Real.log T) * (256 / T)) := by
      refine mul_le_mul hBA_le (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity) (by positivity)
    have h3 : (2 * T) * ((2 * Real.log T) * (256 / T)) = 1024 * Real.log T := by
      field_simp [hTpos.ne']; ring
    linarith only [h2, h3, hlogT_le, hTpos]
  have hcomb : (1 + δ) * (∫ t in A..B, ‖P t‖ ^ 2) ≤
      (1 + δ) * ((B - A) * ((11 / 96 : ℝ) * Real.log x + Csq)) +
      (1 + δ) * (4 * H * (Clin * x * (Real.log x + 1))) := by
    have hmul := mul_le_mul_of_nonneg_left hP_int_le (by positivity : 0 ≤ 1 + δ)
    rw [mul_add] at hmul
    exact hmul
  have hfinal : (∫ t in A..B, ‖primeSum χ x t‖ ^ 2) ≤
      (11 / 96 : ℝ) * α * (T * Real.log T) + (4 * Csq + 1026) * T +
      16 * H * Clin * (T ^ beta * Real.log T) := by
    linarith only [hint_le, hcomb, hterm1, hterm2, hterm3]
  have hC1 : (4 * Csq + 1026) * T ≤ C * T := by
    have hHC : 0 ≤ H * Clin := mul_nonneg hH hClin.le
    dsimp [C]; nlinarith only [hTpos, hHC]
  have hC2 : 16 * H * Clin * (T ^ beta * Real.log T) ≤ C * (T ^ beta * Real.log T) := by
    dsimp [C]
    have hnn : 0 ≤ T ^ beta * Real.log T := by positivity
    nlinarith only [hCsq, hnn]
  have hCsplit : C * (T + T ^ beta * Real.log T) = C * T + C * (T ^ beta * Real.log T) := by ring
  linarith only [hfinal, hC1, hC2, hCsplit]

/-! ### 4. Elementary kernel upper bounds and archimedean main-term integral -/

private lemma r_le_r_zero_add_linear {α : ℝ} (hα0 : 0 ≤ α) (hαb : α ≤ beta) :
    r α ≤ r 0 + 18 * α := by
  let u : ℝ := 5 * (α / beta) ^ 2
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hα_div : α / beta ≤ 1 := (div_le_one beta_pos).mpr hαb
  have hu5 : u ≤ 5 := by
    dsimp [u]
    have hsq : (α / beta) ^ 2 ≤ 1 := by nlinarith [div_nonneg hα0 beta_pos.le]
    linarith
  have hu_lin : u ≤ 6 * α := by
    dsimp [u]
    have h1 : (α / beta) ^ 2 ≤ α / beta := by nlinarith [div_nonneg hα0 beta_pos.le]
    have h2 : 5 * (α / beta) ≤ 6 * α := by
      have : (5 : ℝ) / beta ≤ 6 := by unfold beta; norm_num
      have hrew : 5 * (α / beta) = (5 / beta) * α := by ring
      rw [hrew]; nlinarith
    linarith
  have hr0 : r 0 = 127879 / 160000 := by
    unfold r rBase P; norm_num
  have hPu_nn : 0 ≤ P u := by
    rw [P_eq_sub_mul_S]
    exact mul_nonneg (by linarith) (S_nonneg hu0)
  have hexp_le : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hr_le_P : r α ≤ P u := by
    have hrew : r α = P u * Real.exp (-u) := by
      unfold r rBase; dsimp [u]; ring_nf
    rw [hrew]
    exact mul_le_of_le_one_right hPu_nn hexp_le
  have hP_le : P u ≤ 127879 / 160000 + 3 * u := by
    unfold P
    have hu2 : u ^ 2 ≤ 5 * u := by nlinarith
    have hu3_nn : 0 ≤ u ^ 3 := pow_nonneg hu0 3
    have hu4 : u ^ 4 ≤ 125 * u := by
      have h1 : u ^ 3 ≤ 125 := by
        have := pow_le_pow_left₀ hu0 hu5 3; norm_num at this; exact this
      nlinarith
    have hu5_nn : 0 ≤ u ^ 5 := pow_nonneg hu0 5
    linarith
  linarith

private lemma r_le_twenty {α : ℝ} (hα0 : 0 ≤ α) (hαb : α ≤ beta) : r α ≤ 20 := by
  have h1 := r_le_r_zero_add_linear hα0 hαb
  have hr0 : r 0 = 127879 / 160000 := by unfold r rBase P; norm_num
  have hα1 : α ≤ 1 := hαb.trans beta_lt_one.le
  linarith

private lemma integral_rpow_neg_mul {T c : ℝ} (hT : 1 < T) (hc : 0 < c) :
    (∫ α in (0 : ℝ)..beta, T ^ (-c * α)) = (1 - T ^ (-c * beta)) / (c * Real.log T) := by
  have hTpos : 0 < T := by linarith
  have hlog_pos : 0 < Real.log T := Real.log_pos hT
  let k : ℝ := c * Real.log T
  have hk_pos : 0 < k := mul_pos hc hlog_pos
  have hrew : (fun α : ℝ => T ^ (-c * α)) = fun α : ℝ => Real.exp (-k * α) := by
    ext α
    rw [Real.rpow_def_of_pos hTpos]
    congr 1; dsimp [k]; ring
  rw [hrew]
  have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) beta,
      HasDerivAt (fun x : ℝ => -(Real.exp (-k * x) / k)) (Real.exp (-k * α)) α := fun α _ => by
    have h1 : HasDerivAt (fun x : ℝ => -k * x) (-k) α := by
      simpa only [mul_one] using (hasDerivAt_id' α).const_mul (-k)
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-k * x)) (Real.exp (-k * α) * (-k)) α :=
      (Real.hasDerivAt_exp _).comp α h1
    have h3 : HasDerivAt (fun x : ℝ => -(Real.exp (-k * x) / k)) (-(Real.exp (-k * α) * (-k) / k)) α :=
      (h2.div_const k).neg
    convert h3 using 1
    field_simp [hk_pos.ne']
  have hint : IntervalIntegrable (fun α : ℝ => Real.exp (-k * α)) volume 0 beta :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 beta
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hbeta_eq : Real.exp (-k * beta) = T ^ (-c * beta) := by
    rw [Real.rpow_def_of_pos hTpos]; congr 1; dsimp [k]; ring
  rw [mul_zero, Real.exp_zero, hbeta_eq]
  dsimp [k]; ring

private lemma integral_rpow_neg_mul_le {T c : ℝ} (hT : 1 < T) (hc : 0 < c) :
    (∫ α in (0 : ℝ)..beta, T ^ (-c * α)) ≤ 1 / (c * Real.log T) := by
  rw [integral_rpow_neg_mul hT hc]
  have hTpos : 0 < T := by linarith
  have hlog_pos : 0 < Real.log T := Real.log_pos hT
  have hnn : 0 ≤ T ^ (-c * beta) := Real.rpow_nonneg hTpos.le _
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma integral_alpha_mul_rpow_neg_two_le {T : ℝ} (hT : 1 < T) :
    (∫ α in (0 : ℝ)..beta, α * T ^ (-(2 : ℝ) * α)) ≤ 1 / (Real.log T) ^ 2 := by
  have hTpos : 0 < T := by linarith
  have hlog_pos : 0 < Real.log T := Real.log_pos hT
  have hpt : ∀ α ∈ Set.Icc (0 : ℝ) beta,
      α * T ^ (-(2 : ℝ) * α) ≤ (Real.log T)⁻¹ * T ^ (-(1 : ℝ) * α) := by
    intro α hα
    have h1 : α * Real.log T ≤ Real.exp (α * Real.log T) := by
      linarith [Real.add_one_le_exp (α * Real.log T)]
    have h2 : α * Real.log T * Real.exp (-(α * Real.log T)) ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(α * Real.log T))).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      exact hmul
    have hrew1 : T ^ (-(2 : ℝ) * α) = Real.exp (-(α * Real.log T)) * T ^ (-(1 : ℝ) * α) := by
      rw [Real.rpow_def_of_pos hTpos, Real.rpow_def_of_pos hTpos, ← Real.exp_add]
      congr 1; ring
    rw [hrew1]
    have h3 : α * Real.exp (-(α * Real.log T)) ≤ (Real.log T)⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hlog_pos.le)
      have hleft : (Real.log T)⁻¹ * (α * Real.log T * Real.exp (-(α * Real.log T))) =
          α * Real.exp (-(α * Real.log T)) := by
        field_simp [hlog_pos.ne']
      linarith [hleft, mul_one (Real.log T)⁻¹]
    have hmul := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hTpos.le (-(1 : ℝ) * α))
    linarith [show α * (Real.exp (-(α * Real.log T)) * T ^ (-(1 : ℝ) * α)) =
      (α * Real.exp (-(α * Real.log T))) * T ^ (-(1 : ℝ) * α) by ring]
  have hcont_l : Continuous (fun α : ℝ => α * T ^ (-(2 : ℝ) * α)) :=
    continuous_id.mul (continuous_const.rpow (continuous_const.mul continuous_id) fun _ => Or.inl hTpos.ne')
  have hcont_r : Continuous (fun α : ℝ => (Real.log T)⁻¹ * T ^ (-(1 : ℝ) * α)) :=
    continuous_const.mul (continuous_const.rpow (continuous_const.mul continuous_id) fun _ => Or.inl hTpos.ne')
  have hmono := intervalIntegral.integral_mono_on beta_pos.le
    (hcont_l.intervalIntegrable (μ := volume) 0 beta)
    (hcont_r.intervalIntegrable (μ := volume) 0 beta) hpt
  rw [intervalIntegral.integral_const_mul] at hmono
  have hbd := integral_rpow_neg_mul_le hT (c := 1) one_pos
  rw [one_mul] at hbd
  calc
    (∫ α in (0 : ℝ)..beta, α * T ^ (-(2 : ℝ) * α))
      ≤ (Real.log T)⁻¹ * ∫ α in (0 : ℝ)..beta, T ^ (-(1 : ℝ) * α) := hmono
    _ ≤ (Real.log T)⁻¹ * (1 / Real.log T) := mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = 1 / (Real.log T) ^ 2 := by field_simp [hlog_pos.ne']

private lemma integral_log_sq_window_le {T : ℝ} (hT : 100 ≤ T) :
    (∫ t in (T - Real.log T)..(2 * T + Real.log T), (Real.log t) ^ 2) ≤
      T * (Real.log T) ^ 2 + 16 * T * Real.log T := by
  have hTpos : 0 < T := by linarith
  have hlogT_ge : 4 ≤ Real.log T := four_le_log_of_hundred_le hT
  have hsq_log : (Real.log T) ^ 2 ≤ 4 * T := sq_log_le_four_mul hT
  have hlogT_le : Real.log T ≤ T / 4 := log_le_quarter_of_hundred_le hT
  have hlog3 : Real.log 3 ≤ 1.5 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    have h3 : Real.log 3 = Real.log (3 / 2) + Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    linarith [Real.log_two_lt_d9]
  let A : ℝ := T - Real.log T
  let B : ℝ := 2 * T + Real.log T
  have hApos : 1 ≤ A := by dsimp [A]; linarith
  have hAB : A ≤ B := by dsimp [A, B]; linarith
  have hB3T : B ≤ 3 * T := by dsimp [B]; linarith
  have hpt : ∀ t ∈ Set.Icc A B, (Real.log t) ^ 2 ≤ (Real.log T + 1.5) ^ 2 := by
    intro t ht
    have ht1 : 1 ≤ t := hApos.trans ht.1
    have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg ht1
    have hlogt_le : Real.log t ≤ Real.log T + 1.5 := by
      calc Real.log t ≤ Real.log (3 * T) := Real.log_le_log (by linarith) (ht.2.trans hB3T)
        _ = Real.log 3 + Real.log T := Real.log_mul (by norm_num) hTpos.ne'
        _ ≤ Real.log T + 1.5 := by linarith
    exact pow_le_pow_left₀ hlogt_nn hlogt_le 2
  have hcont : ContinuousOn (fun t : ℝ => (Real.log t) ^ 2) (Set.Icc A B) :=
    (Real.continuousOn_log.mono fun t ht => ne_of_gt (by linarith [ht.1, hApos])).pow 2
  have hmono := intervalIntegral.integral_mono_on hAB
    (hcont.intervalIntegrable_of_Icc hAB) (continuous_const.intervalIntegrable (μ := volume) A B) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hBA : B - A = T + 2 * Real.log T := by dsimp [A, B]; ring
  rw [hBA] at hmono
  have hexp : (T + 2 * Real.log T) * (Real.log T + 1.5) ^ 2 =
      T * (Real.log T) ^ 2 + 3 * T * Real.log T + 2.25 * T +
      2 * (Real.log T) ^ 2 * Real.log T + 6 * (Real.log T) ^ 2 + 4.5 * Real.log T := by ring
  rw [hexp] at hmono
  have h1 : 2 * (Real.log T) ^ 2 * Real.log T ≤ 8 * T * Real.log T := by nlinarith
  have h2 : 6 * (Real.log T) ^ 2 ≤ 1.5 * T * Real.log T := by nlinarith
  have h3 : 2.25 * T ≤ T * Real.log T := by nlinarith
  have h4 : 4.5 * Real.log T ≤ T * Real.log T := by nlinarith
  linarith

private lemma mainLog_weighted_integral_upper {T : ℝ} (hT : 100 ≤ T) :
    2 * (∫ α in (0 : ℝ)..beta, r α *
        ((1 / 2 : ℝ) * (T ^ α)⁻¹ - (1 / 4 : ℝ) * ((T ^ α) ^ 2)⁻¹) ^ 2) *
      (∫ t in (T - Real.log T)..(2 * T + Real.log T), (Real.log t) ^ 2) ≤
      (11 / 96 : ℝ) * r 0 * (T * Real.log T) + 200 * T := by
  have hTpos : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  have hlogT_ge : 4 ≤ Real.log T := four_le_log_of_hundred_le hT
  have hlogT_pos : 0 < Real.log T := by linarith
  let g : ℝ → ℝ := fun α => ((1 / 2 : ℝ) * (T ^ α)⁻¹ - (1 / 4 : ℝ) * ((T ^ α) ^ 2)⁻¹) ^ 2
  have hg_eq : ∀ α : ℝ, g α =
      (1 / 4 : ℝ) * T ^ (-(2 : ℝ) * α) - (1 / 4 : ℝ) * T ^ (-(3 : ℝ) * α) +
      (1 / 16 : ℝ) * T ^ (-(4 : ℝ) * α) := by
    intro α
    dsimp [g]
    have hinv : (T ^ α)⁻¹ = T ^ (-α) := (Real.rpow_neg hTpos.le α).symm
    have hpow2 : ((T ^ α) ^ 2)⁻¹ = T ^ (-(2 : ℝ) * α) := by
      rw [← inv_pow, hinv, ← Real.rpow_natCast, ← Real.rpow_mul hTpos.le]; congr 1; push_cast; ring
    have h2 : (T ^ (-α)) ^ 2 = T ^ (-(2 : ℝ) * α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hTpos.le]; congr 1; push_cast; ring
    have h3 : T ^ (-α) * T ^ (-(2 : ℝ) * α) = T ^ (-(3 : ℝ) * α) := by
      rw [← Real.rpow_add hTpos]; congr 1; ring
    have h4 : (T ^ (-(2 : ℝ) * α)) ^ 2 = T ^ (-(4 : ℝ) * α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hTpos.le]; congr 1; push_cast; ring
    rw [hinv, hpow2]
    calc
      ((1 / 2 : ℝ) * T ^ (-α) - (1 / 4 : ℝ) * T ^ (-(2 : ℝ) * α)) ^ 2
        = (1 / 4 : ℝ) * (T ^ (-α)) ^ 2 - (1 / 4 : ℝ) * (T ^ (-α) * T ^ (-(2 : ℝ) * α)) +
          (1 / 16 : ℝ) * (T ^ (-(2 : ℝ) * α)) ^ 2 := by ring
      _ = _ := by rw [h2, h3, h4]
  have hg_le : ∀ α : ℝ, 0 ≤ α → g α ≤ (1 / 4 : ℝ) * T ^ (-(2 : ℝ) * α) := by
    intro α hα
    rw [hg_eq]
    have h34 : (1 / 16 : ℝ) * T ^ (-(4 : ℝ) * α) ≤ (1 / 4 : ℝ) * T ^ (-(3 : ℝ) * α) := by
      have hr : T ^ (-(4 : ℝ) * α) ≤ T ^ (-(3 : ℝ) * α) :=
        Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith)
      have hnn : 0 ≤ T ^ (-(3 : ℝ) * α) := Real.rpow_nonneg hTpos.le _
      linarith
    linarith
  have hcont_g : Continuous g := by
    dsimp [g]
    have h1 : Continuous (fun α : ℝ => T ^ α) :=
      continuous_const.rpow continuous_id fun _ => Or.inl hTpos.ne'
    exact (((continuous_const.mul (h1.inv₀ fun α => (Real.rpow_pos_of_pos hTpos α).ne')).sub
      (continuous_const.mul ((h1.pow 2).inv₀ fun α => (pow_pos (Real.rpow_pos_of_pos hTpos α) 2).ne'))).pow 2)
  have hpt : ∀ α ∈ Set.Icc (0 : ℝ) beta,
      r α * g α ≤ r 0 * g α + (9 / 2 : ℝ) * (α * T ^ (-(2 : ℝ) * α)) := by
    intro α hα
    have hr := r_le_r_zero_add_linear hα.1 hα.2
    have hgnn : 0 ≤ g α := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_right hr hgnn
    have hlin := mul_le_mul_of_nonneg_left (hg_le α hα.1) (by linarith [hα.1] : 0 ≤ 18 * α)
    linarith
  have hcont_lin : Continuous (fun α : ℝ => (9 / 2 : ℝ) * (α * T ^ (-(2 : ℝ) * α))) :=
    continuous_const.mul (continuous_id.mul (continuous_const.rpow (continuous_const.mul continuous_id)
      fun _ => Or.inl hTpos.ne'))
  have hi_rg : IntervalIntegrable (fun α : ℝ => r α * g α) volume 0 beta :=
    (r_continuous.mul hcont_g).intervalIntegrable 0 beta
  have hi_g0 : IntervalIntegrable (fun α : ℝ => r 0 * g α) volume 0 beta :=
    (hcont_g.const_mul (r 0)).intervalIntegrable 0 beta
  have hi_lin0 : IntervalIntegrable (fun α : ℝ => (9 / 2 : ℝ) * (α * T ^ (-(2 : ℝ) * α))) volume 0 beta :=
    hcont_lin.intervalIntegrable 0 beta
  have hmono := intervalIntegral.integral_mono_on beta_pos.le hi_rg (hi_g0.add hi_lin0) hpt
  rw [intervalIntegral.integral_add hi_g0 hi_lin0,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have hint_g : (∫ α in (0 : ℝ)..beta, g α) ≤ (11 / 192 : ℝ) / Real.log T + 1 / (12 * T * Real.log T) := by
    have hcongr : (∫ α in (0 : ℝ)..beta, g α) =
        ∫ α in (0 : ℝ)..beta, ((1 / 4 : ℝ) * T ^ (-(2 : ℝ) * α) -
          (1 / 4 : ℝ) * T ^ (-(3 : ℝ) * α) + (1 / 16 : ℝ) * T ^ (-(4 : ℝ) * α)) :=
      intervalIntegral.integral_congr fun α _ => hg_eq α
    rw [hcongr]
    have hi2 : IntervalIntegrable (fun α : ℝ => (1 / 4 : ℝ) * T ^ (-(2 : ℝ) * α)) volume 0 beta :=
      (continuous_const.mul (continuous_const.rpow (continuous_const.mul continuous_id)
        fun _ => Or.inl hTpos.ne')).intervalIntegrable 0 beta
    have hi3 : IntervalIntegrable (fun α : ℝ => (1 / 4 : ℝ) * T ^ (-(3 : ℝ) * α)) volume 0 beta :=
      (continuous_const.mul (continuous_const.rpow (continuous_const.mul continuous_id)
        fun _ => Or.inl hTpos.ne')).intervalIntegrable 0 beta
    have hi4 : IntervalIntegrable (fun α : ℝ => (1 / 16 : ℝ) * T ^ (-(4 : ℝ) * α)) volume 0 beta :=
      (continuous_const.mul (continuous_const.rpow (continuous_const.mul continuous_id)
        fun _ => Or.inl hTpos.ne')).intervalIntegrable 0 beta
    rw [intervalIntegral.integral_add (hi2.sub hi3) hi4, intervalIntegral.integral_sub hi2 hi3,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      integral_rpow_neg_mul hT1 (by norm_num : (0 : ℝ) < 2),
      integral_rpow_neg_mul hT1 (by norm_num : (0 : ℝ) < 3),
      integral_rpow_neg_mul hT1 (by norm_num : (0 : ℝ) < 4)]
    have h2nn : 0 ≤ T ^ (-(2 : ℝ) * beta) := Real.rpow_nonneg hTpos.le _
    have h4nn : 0 ≤ T ^ (-(4 : ℝ) * beta) := Real.rpow_nonneg hTpos.le _
    have h3le : T ^ (-(3 : ℝ) * beta) ≤ T⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hT1.le (by unfold beta; norm_num)
    have h1 : (1 / 4 : ℝ) * ((1 - T ^ (-(2 : ℝ) * beta)) / (2 * Real.log T)) ≤ 1 / (8 * Real.log T) := by
      have : (1 - T ^ (-(2 : ℝ) * beta)) / (2 * Real.log T) ≤ 1 / (2 * Real.log T) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith [show (1 / 4 : ℝ) * (1 / (2 * Real.log T)) = 1 / (8 * Real.log T) by ring]
    have h2 : (1 / 16 : ℝ) * ((1 - T ^ (-(4 : ℝ) * beta)) / (4 * Real.log T)) ≤ 1 / (64 * Real.log T) := by
      have : (1 - T ^ (-(4 : ℝ) * beta)) / (4 * Real.log T) ≤ 1 / (4 * Real.log T) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith [show (1 / 16 : ℝ) * (1 / (4 * Real.log T)) = 1 / (64 * Real.log T) by ring]
    have h3 : 1 / (12 * Real.log T) - 1 / (12 * T * Real.log T) ≤
        (1 / 4 : ℝ) * ((1 - T ^ (-(3 : ℝ) * beta)) / (3 * Real.log T)) := by
      have hsub : 1 - T⁻¹ ≤ 1 - T ^ (-(3 : ℝ) * beta) := by linarith
      have hdiv := div_le_div_of_nonneg_right hsub (by positivity : 0 ≤ 3 * Real.log T)
      have hmul := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 1 / 4)
      refine le_trans ?_ hmul
      field_simp [hTpos.ne', hlogT_pos.ne']; ring_nf; linarith
    have halg : 1 / (8 * Real.log T) - 1 / (12 * Real.log T) + 1 / (64 * Real.log T) =
        (11 / 192 : ℝ) / Real.log T := by field_simp [hlogT_pos.ne']; ring
    linarith
  have hr0_pos : 0 < r 0 := by unfold r rBase P; norm_num
  have hr0_le : r 0 ≤ 1 := by unfold r rBase P; norm_num
  have halpha_bd := integral_alpha_mul_rpow_neg_two_le hT1
  have hI_le : 2 * (∫ α in (0 : ℝ)..beta, r α * g α) ≤
      (11 / 96 : ℝ) * r 0 / Real.log T + 10 / (Real.log T) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hint_g hr0_pos.le
    have h2 : 2 * (r 0 * (1 / (12 * T * Real.log T))) ≤ 1 / (Real.log T) ^ 2 := by
      have hlogT_le_T : Real.log T ≤ T := by linarith [Real.log_le_sub_one_of_pos hTpos]
      have hden : (Real.log T) ^ 2 ≤ 6 * T * Real.log T := by nlinarith
      have hinv : 1 / (6 * T * Real.log T) ≤ 1 / (Real.log T) ^ 2 :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) hden
      have hrew : 2 * (r 0 * (1 / (12 * T * Real.log T))) = r 0 * (1 / (6 * T * Real.log T)) := by ring
      rw [hrew]
      exact (mul_le_of_le_one_left (by positivity) hr0_le).trans hinv
    have h3 : 2 * ((9 / 2 : ℝ) * ∫ α in (0 : ℝ)..beta, α * T ^ (-(2 : ℝ) * α)) ≤ 9 / (Real.log T) ^ 2 := by
      have h9 := mul_le_mul_of_nonneg_left halpha_bd (by norm_num : (0 : ℝ) ≤ 9)
      rw [mul_one_div] at h9
      linarith only [h9]
    have hrew : 2 * (r 0 * ((11 / 192 : ℝ) / Real.log T)) = (11 / 96 : ℝ) * r 0 / Real.log T := by ring
    have hadd : 1 / (Real.log T) ^ 2 + 9 / (Real.log T) ^ 2 = 10 / (Real.log T) ^ 2 := by ring
    rw [mul_add] at h1
    linarith only [hmono, h1, h2, h3, hrew, hadd]
  have hI_nn : 0 ≤ 2 * ∫ α in (0 : ℝ)..beta, r α * g α := by
    refine mul_nonneg (by norm_num) ?_
    exact intervalIntegral.integral_nonneg beta_pos.le fun α hα =>
      mul_nonneg (r_nonneg_of_abs_le (by rw [abs_of_nonneg hα.1]; exact hα.2)) (sq_nonneg _)
  have hW_nn : 0 ≤ ∫ t in (T - Real.log T)..(2 * T + Real.log T), (Real.log t) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => sq_nonneg _
  have hW_le := integral_log_sq_window_le hT
  have hprod := mul_le_mul hI_le hW_le hW_nn (by positivity)
  have hexp : ((11 / 96 : ℝ) * r 0 / Real.log T + 10 / (Real.log T) ^ 2) *
      (T * (Real.log T) ^ 2 + 16 * T * Real.log T) =
      (11 / 96 : ℝ) * r 0 * (T * Real.log T) +
      (11 / 6 : ℝ) * r 0 * T + 10 * T + 160 * T / Real.log T := by
    field_simp [hlogT_pos.ne']; ring
  rw [hexp] at hprod
  have hlast : 160 * T / Real.log T ≤ 40 * T := by
    rw [div_le_iff₀ hlogT_pos]; nlinarith only [hTpos, hlogT_ge]
  dsimp only [g] at hprod
  nlinarith only [hprod, hlast, hr0_le, hTpos]

/-! ### 5. Combined upper bound on the r-weighted zero-sum mean square -/

private lemma zeroSum_pt_sq_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {Cef T α t : ℝ}
    (hef : ∀ x t : ℝ, 1 ≤ x → 4 ≤ t →
      ‖zeroSum χ x t - (mainLog x t - Complex.exp (((t * Real.log x : ℝ) : ℂ) * I) * primeSum χ x t)‖ ≤
        Cef * (x⁻¹ + Real.sqrt x / t ^ 2))
    (hT : 100 ≤ T) (hα : α ∈ Set.Icc (0 : ℝ) beta)
    (ht : t ∈ Set.Icc (T - Real.log T) (2 * T + Real.log T)) :
    let x : ℝ := T ^ α
    let ε : ℝ := (Real.log T)⁻¹
    let η : ℝ := T ^ (-α) * Real.sqrt (Real.log T)
    let g : ℝ := ((1 / 2 : ℝ) * (T ^ α)⁻¹ - (1 / 4 : ℝ) * ((T ^ α) ^ 2)⁻¹) ^ 2
    ‖zeroSum χ x t‖ ^ 2 ≤
      (1 + ε) * (1 + η⁻¹) * (g * (Real.log t) ^ 2) +
      (1 + ε) * (1 + η) * ‖primeSum χ x t‖ ^ 2 +
      (1 + ε⁻¹) * (2 * Cef ^ 2 * (x⁻¹ ^ 2 + 16 / T ^ 3)) := by
  intro x ε η g
  have hTpos : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  have hlogT_ge : 4 ≤ Real.log T := four_le_log_of_hundred_le hT
  have hlogT_pos : 0 < Real.log T := by linarith
  have hlogT_le : Real.log T ≤ T / 4 := log_le_quarter_of_hundred_le hT
  have hx1 : 1 ≤ x := Real.one_le_rpow hT1.le hα.1
  have hx0 : 0 < x := by linarith
  have hx_le_T : x ≤ T := by
    calc x ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1.le (hα.2.trans beta_lt_one.le)
      _ = T := Real.rpow_one T
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have ht4 : 4 ≤ t := by linarith [ht.1]
  have ht_half : T / 2 ≤ t := by linarith [ht.1]
  let Pterm : ℂ := Complex.exp (((t * Real.log x : ℝ) : ℂ) * I) * primeSum χ x t
  let Eterm : ℂ := zeroSum χ x t - (mainLog x t - Pterm)
  have hsplit : zeroSum χ x t = (mainLog x t - Pterm) + Eterm := by dsimp [Eterm]; ring
  have h1 := norm_add_sq_le_weighted (mainLog x t - Pterm) Eterm hε_pos
  rw [← hsplit] at h1
  have h2 := norm_sub_sq_le_weighted (mainLog x t) Pterm hη_pos
  have hml_sq : ‖mainLog x t‖ ^ 2 = g * (Real.log t) ^ 2 := by
    unfold mainLog
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, mul_pow]
  have hP_sq : ‖Pterm‖ ^ 2 = ‖primeSum χ x t‖ ^ 2 := by
    dsimp [Pterm]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hE_sq : ‖Eterm‖ ^ 2 ≤ 2 * Cef ^ 2 * (x⁻¹ ^ 2 + 16 / T ^ 3) := by
    have hEf : ‖Eterm‖ ≤ Cef * (x⁻¹ + Real.sqrt x / t ^ 2) := hef x t hx1 ht4
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hEf 2
    have hab : (x⁻¹ + Real.sqrt x / t ^ 2) ^ 2 ≤ 2 * (x⁻¹ ^ 2 + (Real.sqrt x / t ^ 2) ^ 2) := by
      nlinarith [sq_nonneg (x⁻¹ - Real.sqrt x / t ^ 2)]
    have hrt : (Real.sqrt x / t ^ 2) ^ 2 ≤ 16 / T ^ 3 := by
      rw [div_pow, Real.sq_sqrt hx0.le]
      have ht4_ge : (T / 2) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by positivity) ht_half 4
      calc
        x / (t ^ 2) ^ 2 = x / t ^ 4 := by ring
        _ ≤ T / (T / 2) ^ 4 := div_le_div₀ (by positivity) hx_le_T (by positivity) ht4_ge
        _ = 16 / T ^ 3 := by field_simp [hTpos.ne']; ring
    have hstep : (Cef * (x⁻¹ + Real.sqrt x / t ^ 2)) ^ 2 =
        Cef ^ 2 * (x⁻¹ + Real.sqrt x / t ^ 2) ^ 2 := by ring
    nlinarith [sq_nonneg Cef]
  have hmul1 : (1 + ε) * ‖mainLog x t - Pterm‖ ^ 2 ≤
      (1 + ε) * ((1 + η⁻¹) * (g * (Real.log t) ^ 2) + (1 + η) * ‖primeSum χ x t‖ ^ 2) := by
    rw [hml_sq, hP_sq] at h2
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hmul2 : (1 + ε⁻¹) * ‖Eterm‖ ^ 2 ≤
      (1 + ε⁻¹) * (2 * Cef ^ 2 * (x⁻¹ ^ 2 + 16 / T ^ 3)) :=
    mul_le_mul_of_nonneg_left hE_sq (by positivity)
  linarith

private lemma zeroSum_t_integral_upper {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {Cef Cps T α : ℝ} (hCef_pos : 0 < Cef) (hCps_pos : 0 < Cps)
    (hef : ∀ x t : ℝ, 1 ≤ x → 4 ≤ t →
      ‖zeroSum χ x t - (mainLog x t - Complex.exp (((t * Real.log x : ℝ) : ℂ) * I) * primeSum χ x t)‖ ≤
        Cef * (x⁻¹ + Real.sqrt x / t ^ 2))
    (hps : ∀ T α : ℝ, 100 ≤ T → 0 ≤ α → α ≤ beta →
      (∫ t in (T - Real.log T)..(2 * T + Real.log T), ‖primeSum χ (T ^ α) t‖ ^ 2) ≤
        (11 / 96 : ℝ) * α * (T * Real.log T) + Cps * (T + T ^ beta * Real.log T))
    (hT : 100 ≤ T) (hα : α ∈ Set.Icc (0 : ℝ) beta) :
    let A : ℝ := T - Real.log T
    let B : ℝ := 2 * T + Real.log T
    let ε : ℝ := (Real.log T)⁻¹
    let W : ℝ := ∫ t in A..B, (Real.log t) ^ 2
    let g : ℝ → ℝ := fun α => ((1 / 2 : ℝ) * (T ^ α)⁻¹ - (1 / 4 : ℝ) * ((T ^ α) ^ 2)⁻¹) ^ 2
    (∫ t in A..B, ‖zeroSum χ (T ^ α) t‖ ^ 2) ≤
      (1 + ε) * g α * W +
      (1 + ε) * ((11 / 96 : ℝ) * α * (T * Real.log T) + Cps * (T + T ^ beta * Real.log T)) +
      (10 * T * (Real.log T) ^ (3 / 2 : ℝ) + 4 * (1 + 2 * Cps) * T * (Real.log T) ^ (3 / 2 : ℝ)) *
        T ^ (-(1 : ℝ) * α) +
      (16 * Cef ^ 2 * T * Real.log T) * T ^ (-(2 : ℝ) * α) +
      (256 * Cef ^ 2) := by
  intro A B ε W g
  have hTpos : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  have hlogT_ge : 4 ≤ Real.log T := four_le_log_of_hundred_le hT
  have hlogT_pos : 0 < Real.log T := by linarith
  have hlogT_le : Real.log T ≤ T / 4 := log_le_quarter_of_hundred_le hT
  have hAB : A ≤ B := by dsimp [A, B]; linarith
  have hA4 : 4 ≤ A := by dsimp [A]; linarith
  have hBA_le : B - A ≤ 2 * T := by dsimp [A, B]; linarith
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_le : ε ≤ 1 / 4 := by
    dsimp [ε]; exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  have h1ε_le : 1 + ε ≤ 2 := by linarith
  have hW_nn : 0 ≤ W := intervalIntegral.integral_nonneg hAB fun t _ => sq_nonneg _
  have hW_le : W ≤ 5 * T * (Real.log T) ^ 2 := by
    have h1 := integral_log_sq_window_le hT
    have hTL_pos : 0 < T * Real.log T := mul_pos hTpos hlogT_pos
    have h2 : 16 * T * Real.log T ≤ 4 * T * (Real.log T) ^ 2 := by nlinarith only [hTL_pos, hlogT_ge]
    dsimp [W]; linarith only [h1, h2]
  let x : ℝ := T ^ α
  have hx1 : 1 ≤ x := Real.one_le_rpow hT1.le hα.1
  have hg_le : g α ≤ (1 / 4 : ℝ) * T ^ (-(2 : ℝ) * α) := by
    dsimp [g]
    have hinv_le1 : (T ^ α)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx1
    have hinv_nn : 0 ≤ (T ^ α)⁻¹ := by positivity
    have hsq_le : ((T ^ α) ^ 2)⁻¹ ≤ (T ^ α)⁻¹ := by
      rw [← inv_pow]; nlinarith only [hinv_le1, hinv_nn]
    have hdiff_nn : 0 ≤ (1 / 2 : ℝ) * (T ^ α)⁻¹ - (1 / 4 : ℝ) * ((T ^ α) ^ 2)⁻¹ := by
      linarith only [hsq_le, hinv_nn]
    have hdiff_le : (1 / 2 : ℝ) * (T ^ α)⁻¹ - (1 / 4 : ℝ) * ((T ^ α) ^ 2)⁻¹ ≤ (1 / 2 : ℝ) * (T ^ α)⁻¹ := by
      have h0 : 0 ≤ (1 / 4 : ℝ) * ((T ^ α) ^ 2)⁻¹ := by positivity
      linarith only [h0]
    have hsq := pow_le_pow_left₀ hdiff_nn hdiff_le 2
    have hpow : ((1 / 2 : ℝ) * (T ^ α)⁻¹) ^ 2 = (1 / 4 : ℝ) * T ^ (-(2 : ℝ) * α) := by
      rw [mul_pow, ← Real.rpow_neg hTpos.le, ← Real.rpow_natCast (T ^ (-α)) 2, ← Real.rpow_mul hTpos.le]
      norm_num; congr 2; ring
    linarith only [hsq, hpow]
  let η : ℝ := T ^ (-α) * Real.sqrt (Real.log T)
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_inv : η⁻¹ = T ^ α / Real.sqrt (Real.log T) := by
    dsimp [η]; rw [mul_inv, ← Real.rpow_neg hTpos.le, neg_neg, div_eq_mul_inv]
  have hpt_t : ∀ t ∈ Set.Icc A B,
      ‖zeroSum χ x t‖ ^ 2 ≤
        (1 + ε) * (1 + η⁻¹) * (g α * (Real.log t) ^ 2) +
        (1 + ε) * (1 + η) * ‖primeSum χ x t‖ ^ 2 +
        (1 + ε⁻¹) * (2 * Cef ^ 2 * (x⁻¹ ^ 2 + 16 / T ^ 3)) :=
    fun t ht => zeroSum_pt_sq_le χ hef hT hα ht
  have hcont_z : Continuous (fun t : ℝ => ‖zeroSum χ x t‖ ^ 2) :=
    (continuous_norm.comp ((continuous_zeroSum_pair χ hTpos).comp (continuous_const.prodMk continuous_id))).pow 2
  have hcont_log : ContinuousOn (fun t : ℝ => (Real.log t) ^ 2) (Set.Icc A B) :=
    (Real.continuousOn_log.mono fun t ht => ne_of_gt (by linarith [ht.1, hA4])).pow 2
  have hcont_ps : Continuous (fun t : ℝ => ‖primeSum χ x t‖ ^ 2) :=
    (continuous_norm.comp (continuous_primeSum χ hx1)).pow 2
  have hi_lhs := hcont_z.intervalIntegrable (μ := volume) A B
  have hi_t1 : IntervalIntegrable (fun t : ℝ => (1 + ε) * (1 + η⁻¹) * (g α * (Real.log t) ^ 2)) volume A B :=
    (((hcont_log.const_mul (g α)).const_mul ((1 + ε) * (1 + η⁻¹))).intervalIntegrable_of_Icc hAB)
  have hi_t2 : IntervalIntegrable (fun t : ℝ => (1 + ε) * (1 + η) * ‖primeSum χ x t‖ ^ 2) volume A B :=
    (hcont_ps.const_mul _).intervalIntegrable (μ := volume) A B
  have hi_t3 : IntervalIntegrable (fun _ : ℝ => (1 + ε⁻¹) * (2 * Cef ^ 2 * (x⁻¹ ^ 2 + 16 / T ^ 3))) volume A B :=
    continuous_const.intervalIntegrable (μ := volume) A B
  have hmono := intervalIntegral.integral_mono_on hAB hi_lhs ((hi_t1.add hi_t2).add hi_t3) hpt_t
  rw [intervalIntegral.integral_add (hi_t1.add hi_t2) hi_t3, intervalIntegral.integral_add hi_t1 hi_t2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hps_bd := hps T α hT hα.1 hα.2
  have hps_rough : (11 / 96 : ℝ) * α * (T * Real.log T) + Cps * (T + T ^ beta * Real.log T) ≤
      (1 + 2 * Cps) * (T * Real.log T) := by
    have hα1 : α ≤ 1 := hα.2.trans beta_lt_one.le
    have hTb : T ^ beta ≤ T := by
      calc T ^ beta ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1.le beta_lt_one.le
        _ = T := Real.rpow_one T
    have hT_le_Tlog : T ≤ T * Real.log T := by nlinarith only [hTpos, hlogT_ge]
    have hTblog : T ^ beta * Real.log T ≤ T * Real.log T :=
      mul_le_mul_of_nonneg_right hTb hlogT_pos.le
    have hTL_nn : 0 ≤ T * Real.log T := mul_nonneg hTpos.le hlogT_pos.le
    nlinarith only [hα1, hT_le_Tlog, hTblog, hCps_pos, hTL_nn]
  have hpiece1 : (1 + ε) * (1 + η⁻¹) * (g α * W) ≤
      (1 + ε) * g α * W + 10 * T * (Real.log T) ^ (3 / 2 : ℝ) * T ^ (-(1 : ℝ) * α) := by
    have hexp : (1 + ε) * (1 + η⁻¹) * (g α * W) = (1 + ε) * g α * W + (1 + ε) * η⁻¹ * g α * W := by ring
    rw [hexp]
    have hηg : η⁻¹ * g α ≤ (1 / 4 : ℝ) * (Real.sqrt (Real.log T))⁻¹ * T ^ (-(1 : ℝ) * α) := by
      rw [hη_inv]
      have hmul := mul_le_mul_of_nonneg_left hg_le (by positivity : 0 ≤ T ^ α / Real.sqrt (Real.log T))
      refine hmul.trans_eq ?_
      have hpow : T ^ α * T ^ (-(2 : ℝ) * α) = T ^ (-(1 : ℝ) * α) := by
        rw [← Real.rpow_add hTpos]; congr 1; ring
      calc
        T ^ α / Real.sqrt (Real.log T) * ((1 / 4 : ℝ) * T ^ (-(2 : ℝ) * α))
          = (1 / 4 : ℝ) * (Real.sqrt (Real.log T))⁻¹ * (T ^ α * T ^ (-(2 : ℝ) * α)) := by
            rw [div_eq_mul_inv]; ring
        _ = (1 / 4 : ℝ) * (Real.sqrt (Real.log T))⁻¹ * T ^ (-(1 : ℝ) * α) := by rw [hpow]
    have hlog32 : (Real.sqrt (Real.log T))⁻¹ * (Real.log T) ^ 2 = (Real.log T) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hlogT_pos.le, ← Real.rpow_natCast (Real.log T) 2,
        ← Real.rpow_add hlogT_pos]
      congr 1; norm_num
    have h1 : (1 + ε) * η⁻¹ * g α * W ≤ 2 * ((1 / 4 : ℝ) * (Real.sqrt (Real.log T))⁻¹ * T ^ (-(1 : ℝ) * α)) *
        (5 * T * (Real.log T) ^ 2) := by
      have ha : (1 + ε) * (η⁻¹ * g α) ≤ 2 * ((1 / 4 : ℝ) * (Real.sqrt (Real.log T))⁻¹ * T ^ (-(1 : ℝ) * α)) :=
        mul_le_mul h1ε_le hηg (by positivity) (by norm_num)
      have hb := mul_le_mul ha hW_le hW_nn (by positivity)
      linarith
    have hrew : 2 * ((1 / 4 : ℝ) * (Real.sqrt (Real.log T))⁻¹ * T ^ (-(1 : ℝ) * α)) *
        (5 * T * (Real.log T) ^ 2) =
        (5 / 2 : ℝ) * T * ((Real.sqrt (Real.log T))⁻¹ * (Real.log T) ^ 2) * T ^ (-(1 : ℝ) * α) := by ring
    rw [hrew, hlog32] at h1
    have hnn : 0 ≤ T * (Real.log T) ^ (3 / 2 : ℝ) * T ^ (-(1 : ℝ) * α) := by positivity
    linarith
  have hpiece2 : (1 + ε) * (1 + η) * (∫ t in A..B, ‖primeSum χ x t‖ ^ 2) ≤
      (1 + ε) * ((11 / 96 : ℝ) * α * (T * Real.log T) + Cps * (T + T ^ beta * Real.log T)) +
      4 * (1 + 2 * Cps) * T * (Real.log T) ^ (3 / 2 : ℝ) * T ^ (-(1 : ℝ) * α) := by
    have h1 := mul_le_mul_of_nonneg_left hps_bd (by positivity : 0 ≤ (1 + ε) * (1 + η))
    have hexp : (1 + ε) * (1 + η) * ((11 / 96 : ℝ) * α * (T * Real.log T) + Cps * (T + T ^ beta * Real.log T)) =
        (1 + ε) * ((11 / 96 : ℝ) * α * (T * Real.log T) + Cps * (T + T ^ beta * Real.log T)) +
        (1 + ε) * η * ((11 / 96 : ℝ) * α * (T * Real.log T) + Cps * (T + T ^ beta * Real.log T)) := by ring
    rw [hexp] at h1
    have h2 : (1 + ε) * η * ((11 / 96 : ℝ) * α * (T * Real.log T) + Cps * (T + T ^ beta * Real.log T)) ≤
        2 * η * ((1 + 2 * Cps) * (T * Real.log T)) := by
      have hα0 : 0 ≤ α := hα.1
      have ha : (1 + ε) * η ≤ 2 * η := mul_le_mul_of_nonneg_right h1ε_le hη_pos.le
      exact mul_le_mul ha hps_rough (by positivity) (by positivity)
    have hη_rew : η * (T * Real.log T) = T * (Real.log T) ^ (3 / 2 : ℝ) * T ^ (-(1 : ℝ) * α) := by
      dsimp [η]
      have h1' : Real.sqrt (Real.log T) * Real.log T = (Real.log T) ^ (3 / 2 : ℝ) := by
        calc
          Real.sqrt (Real.log T) * Real.log T
            = (Real.log T) ^ (1 / 2 : ℝ) * (Real.log T) ^ (1 : ℝ) := by
              rw [Real.sqrt_eq_rpow, Real.rpow_one]
          _ = (Real.log T) ^ ((1 / 2 : ℝ) + 1) := (Real.rpow_add hlogT_pos _ _).symm
          _ = (Real.log T) ^ (3 / 2 : ℝ) := by norm_num
      have h2' : T ^ (-α) = T ^ (-(1 : ℝ) * α) := by congr 1; ring
      rw [h2']
      calc
        T ^ (-(1 : ℝ) * α) * Real.sqrt (Real.log T) * (T * Real.log T)
          = T * (Real.sqrt (Real.log T) * Real.log T) * T ^ (-(1 : ℝ) * α) := by ring
        _ = T * (Real.log T) ^ (3 / 2 : ℝ) * T ^ (-(1 : ℝ) * α) := by rw [h1']
    have h3 : 2 * η * ((1 + 2 * Cps) * (T * Real.log T)) =
        2 * (1 + 2 * Cps) * T * (Real.log T) ^ (3 / 2 : ℝ) * T ^ (-(1 : ℝ) * α) := by
      calc
        2 * η * ((1 + 2 * Cps) * (T * Real.log T))
          = 2 * (1 + 2 * Cps) * (η * (T * Real.log T)) := by ring
        _ = _ := by rw [hη_rew]; ring
    have hnn : 0 ≤ (1 + 2 * Cps) * T * (Real.log T) ^ (3 / 2 : ℝ) * T ^ (-(1 : ℝ) * α) := by positivity
    linarith
  have hpiece3 : (B - A) * ((1 + ε⁻¹) * (2 * Cef ^ 2 * (x⁻¹ ^ 2 + 16 / T ^ 3))) ≤
      (16 * Cef ^ 2 * T * Real.log T) * T ^ (-(2 : ℝ) * α) + 256 * Cef ^ 2 := by
    have hεinv : ε⁻¹ = Real.log T := inv_inv (Real.log T)
    rw [hεinv]
    have h1log : 1 + Real.log T ≤ 2 * Real.log T := by linarith
    have hx2 : x⁻¹ ^ 2 = T ^ (-(2 : ℝ) * α) := by
      dsimp [x]
      rw [← Real.rpow_neg hTpos.le, ← Real.rpow_natCast, ← Real.rpow_mul hTpos.le]
      congr 1; push_cast; ring
    rw [hx2]
    have hmul := mul_le_mul hBA_le (mul_le_mul_of_nonneg_right h1log
      (by positivity : 0 ≤ 2 * Cef ^ 2 * (T ^ (-(2 : ℝ) * α) + 16 / T ^ 3)))
      (by positivity) (by positivity)
    have hexp : (2 * T) * ((2 * Real.log T) * (2 * Cef ^ 2 * (T ^ (-(2 : ℝ) * α) + 16 / T ^ 3))) =
        (8 * Cef ^ 2 * T * Real.log T) * T ^ (-(2 : ℝ) * α) +
        128 * Cef ^ 2 * (Real.log T / T ^ 2) := by
      field_simp [hTpos.ne']; ring
    rw [hexp] at hmul
    have hlogT_div : Real.log T / T ^ 2 ≤ 1 := by
      rw [div_le_one (pow_pos hTpos 2)]; nlinarith only [hT, hlogT_le]
    have hnn1 : 0 ≤ Cef ^ 2 * T * Real.log T * T ^ (-(2 : ℝ) * α) := by positivity
    nlinarith only [hmul, hlogT_div, hnn1, sq_nonneg Cef]
  linarith only [hmono, hpiece1, hpiece2, hpiece3]

theorem exists_zeroSum_meanSquare_upper {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive)
    (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    (hGRH : ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2) :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ T : ℝ, 100 ≤ T →
      2 * (∫ α in (0 : ℝ)..beta, r α *
          (∫ t in (T - Real.log T)..(2 * T + Real.log T), ‖zeroSum χ (T ^ α) t‖ ^ 2)) ≤
        ((11 / 96 : ℝ) * (r 0 + 2 * ∫ α in (0 : ℝ)..beta, α * r α) + e T) *
          (T * Real.log T) := by
  obtain ⟨Cef, hCef_pos, hef⟩ := explicit_formula_bound hχ hGRH
  obtain ⟨Cps, hCps_pos, hps⟩ := primeSum_meanSquare_upper χ hRH
  let K : ℝ := 1000 + 400 * Cps + 1000 * Cef ^ 2
  have hK_pos : 0 < K := by dsimp [K]; positivity
  let e : ℝ → ℝ := fun T => K * ((Real.sqrt (Real.log T))⁻¹ + T ^ (beta - 1))
  have he_tend : Tendsto e atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => (Real.sqrt (Real.log T))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((Real.tendsto_sqrt_atTop).comp Real.tendsto_log_atTop)
    have h2 : Tendsto (fun T : ℝ => T ^ (beta - 1)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by unfold beta; norm_num : (0 : ℝ) < -(beta - 1)) |>.congr fun T => by
        congr 1; ring
    simpa only [add_zero, mul_zero] using (h1.add h2).const_mul K
  refine ⟨e, he_tend, fun T hT => ?_⟩
  have hTpos : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  have hlogT_ge : 4 ≤ Real.log T := four_le_log_of_hundred_le hT
  have hlogT_pos : 0 < Real.log T := by linarith
  have hsqrt_log_ge : 2 ≤ Real.sqrt (Real.log T) := by
    rw [Real.le_sqrt (by norm_num) hlogT_pos.le]; norm_num; linarith
  have hsqrt_log_pos : 0 < Real.sqrt (Real.log T) := by linarith
  let A : ℝ := T - Real.log T
  let B : ℝ := 2 * T + Real.log T
  let ε : ℝ := (Real.log T)⁻¹
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_le : ε ≤ 1 / 4 := by
    dsimp [ε]; exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  have h1ε_le : 1 + ε ≤ 2 := by linarith
  let W : ℝ := ∫ t in A..B, (Real.log t) ^ 2
  let g : ℝ → ℝ := fun α => ((1 / 2 : ℝ) * (T ^ α)⁻¹ - (1 / 4 : ℝ) * ((T ^ α) ^ 2)⁻¹) ^ 2
  have hpt_α : ∀ α ∈ Set.Icc (0 : ℝ) beta,
      (∫ t in A..B, ‖zeroSum χ (T ^ α) t‖ ^ 2) ≤
        (1 + ε) * g α * W +
        (1 + ε) * ((11 / 96 : ℝ) * α * (T * Real.log T) + Cps * (T + T ^ beta * Real.log T)) +
        (10 * T * (Real.log T) ^ (3 / 2 : ℝ) + 4 * (1 + 2 * Cps) * T * (Real.log T) ^ (3 / 2 : ℝ)) *
          T ^ (-(1 : ℝ) * α) +
        (16 * Cef ^ 2 * T * Real.log T) * T ^ (-(2 : ℝ) * α) +
        (256 * Cef ^ 2) :=
    fun α hα => zeroSum_t_integral_upper χ hCef_pos hCps_pos hef hps hT hα
  -- Multiply by r α >= 0 and integrate over α in [0, beta]
  have hcont_lhs : Continuous (fun α : ℝ => r α * (∫ t in A..B, ‖zeroSum χ (T ^ α) t‖ ^ 2)) := by
    refine r_continuous.mul ?_
    have hjoint : Continuous (Function.uncurry fun α t : ℝ => ‖zeroSum χ (T ^ α) t‖ ^ 2) :=
      (continuous_norm.comp (continuous_zeroSum_pair χ hTpos)).pow 2
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint A B
  let M1 : ℝ := 10 * T * (Real.log T) ^ (3 / 2 : ℝ) + 4 * (1 + 2 * Cps) * T * (Real.log T) ^ (3 / 2 : ℝ)
  let M2 : ℝ := 16 * Cef ^ 2 * T * Real.log T
  let M3 : ℝ := 256 * Cef ^ 2
  let Rhs : ℝ → ℝ := fun α =>
    r α * ((1 + ε) * g α * W) +
    r α * ((1 + ε) * ((11 / 96 : ℝ) * α * (T * Real.log T) + Cps * (T + T ^ beta * Real.log T))) +
    (20 * M1) * T ^ (-(1 : ℝ) * α) +
    (20 * M2) * T ^ (-(2 : ℝ) * α) +
    20 * M3
  have hpt_rα : ∀ α ∈ Set.Icc (0 : ℝ) beta,
      r α * (∫ t in A..B, ‖zeroSum χ (T ^ α) t‖ ^ 2) ≤ Rhs α := by
    intro α hα
    have hr_nn : 0 ≤ r α := r_nonneg_of_abs_le (by rw [abs_of_nonneg hα.1]; exact hα.2)
    have hr_20 : r α ≤ 20 := r_le_twenty hα.1 hα.2
    have h1 := mul_le_mul_of_nonneg_left (hpt_α α hα) hr_nn
    have hm1_nn : 0 ≤ M1 * T ^ (-(1 : ℝ) * α) := by dsimp [M1]; positivity
    have hm2_nn : 0 ≤ M2 * T ^ (-(2 : ℝ) * α) := by dsimp [M2]; positivity
    have hm3_nn : 0 ≤ M3 := by dsimp [M3]; positivity
    have h2 : r α * (M1 * T ^ (-(1 : ℝ) * α)) ≤ (20 * M1) * T ^ (-(1 : ℝ) * α) := by
      have := mul_le_mul_of_nonneg_right hr_20 hm1_nn; linarith
    have h3 : r α * (M2 * T ^ (-(2 : ℝ) * α)) ≤ (20 * M2) * T ^ (-(2 : ℝ) * α) := by
      have := mul_le_mul_of_nonneg_right hr_20 hm2_nn; linarith
    have h4 : r α * M3 ≤ 20 * M3 := mul_le_mul_of_nonneg_right hr_20 hm3_nn
    dsimp [Rhs, M1, M2, M3] at h1 h2 h3 h4 ⊢
    linarith
  have hcont_g : Continuous g := by
    dsimp [g]
    have h1 : Continuous (fun α : ℝ => T ^ α) :=
      continuous_const.rpow continuous_id fun _ => Or.inl hTpos.ne'
    exact (((continuous_const.mul (h1.inv₀ fun α => (Real.rpow_pos_of_pos hTpos α).ne')).sub
      (continuous_const.mul ((h1.pow 2).inv₀ fun α => (pow_pos (Real.rpow_pos_of_pos hTpos α) 2).ne'))).pow 2)
  have hi_1 : IntervalIntegrable (fun α : ℝ => r α * ((1 + ε) * g α * W)) volume 0 beta :=
    (r_continuous.mul ((continuous_const.mul hcont_g).mul continuous_const)).intervalIntegrable 0 beta
  have hi_2a : IntervalIntegrable (fun α : ℝ => r α * ((1 + ε) * ((11 / 96 : ℝ) * α * (T * Real.log T)))) volume 0 beta :=
    (r_continuous.mul (continuous_const.mul ((continuous_const.mul continuous_id).mul continuous_const))).intervalIntegrable 0 beta
  have hi_2b : IntervalIntegrable (fun α : ℝ => r α * ((1 + ε) * (Cps * (T + T ^ beta * Real.log T)))) volume 0 beta :=
    (r_continuous.mul continuous_const).intervalIntegrable 0 beta
  have hi_2 : IntervalIntegrable (fun α : ℝ => r α * ((1 + ε) * ((11 / 96 : ℝ) * α * (T * Real.log T) + Cps * (T + T ^ beta * Real.log T)))) volume 0 beta := by
    convert hi_2a.add hi_2b using 1; ext α; ring
  have hi_3 : IntervalIntegrable (fun α : ℝ => (20 * M1) * T ^ (-(1 : ℝ) * α)) volume 0 beta :=
    (continuous_const.mul (continuous_const.rpow (continuous_const.mul continuous_id)
      fun _ => Or.inl hTpos.ne')).intervalIntegrable 0 beta
  have hi_4 : IntervalIntegrable (fun α : ℝ => (20 * M2) * T ^ (-(2 : ℝ) * α)) volume 0 beta :=
    (continuous_const.mul (continuous_const.rpow (continuous_const.mul continuous_id)
      fun _ => Or.inl hTpos.ne')).intervalIntegrable 0 beta
  have hi_5 : IntervalIntegrable (fun _ : ℝ => 20 * M3) volume 0 beta :=
    continuous_const.intervalIntegrable 0 beta
  have hmono := intervalIntegral.integral_mono_on beta_pos.le
    (hcont_lhs.intervalIntegrable 0 beta) ((((hi_1.add hi_2).add hi_3).add hi_4).add hi_5) hpt_rα
  have hRhs_eq : (∫ α in (0 : ℝ)..beta, Rhs α) =
      (1 + ε) * ((∫ α in (0 : ℝ)..beta, r α * g α) * W) +
      (1 + ε) * ((11 / 96 : ℝ) * (T * Real.log T) * (∫ α in (0 : ℝ)..beta, α * r α)) +
      (1 + ε) * (Cps * (T + T ^ beta * Real.log T)) * (∫ α in (0 : ℝ)..beta, r α) +
      (20 * M1) * (∫ α in (0 : ℝ)..beta, T ^ (-(1 : ℝ) * α)) +
      (20 * M2) * (∫ α in (0 : ℝ)..beta, T ^ (-(2 : ℝ) * α)) +
      beta * (20 * M3) := by
    dsimp [Rhs]
    rw [intervalIntegral.integral_add (((hi_1.add hi_2).add hi_3).add hi_4) hi_5,
      intervalIntegral.integral_add ((hi_1.add hi_2).add hi_3) hi_4,
      intervalIntegral.integral_add (hi_1.add hi_2) hi_3,
      intervalIntegral.integral_add hi_1 hi_2]
    have h2split : (∫ α in (0 : ℝ)..beta, r α * ((1 + ε) * ((11 / 96 : ℝ) * α * (T * Real.log T) + Cps * (T + T ^ beta * Real.log T)))) =
        (∫ α in (0 : ℝ)..beta, r α * ((1 + ε) * ((11 / 96 : ℝ) * α * (T * Real.log T)))) +
        (∫ α in (0 : ℝ)..beta, r α * ((1 + ε) * (Cps * (T + T ^ beta * Real.log T)))) := by
      rw [← intervalIntegral.integral_add hi_2a hi_2b]
      exact intervalIntegral.integral_congr fun α _ => by ring
    rw [h2split]
    have h1eq : (∫ α in (0 : ℝ)..beta, r α * ((1 + ε) * g α * W)) =
        (1 + ε) * ((∫ α in (0 : ℝ)..beta, r α * g α) * W) := by
      rw [show (fun α : ℝ => r α * ((1 + ε) * g α * W)) = fun α => ((1 + ε) * W) * (r α * g α) by ext α; ring,
        intervalIntegral.integral_const_mul]; ring
    have h2aeq : (∫ α in (0 : ℝ)..beta, r α * ((1 + ε) * ((11 / 96 : ℝ) * α * (T * Real.log T)))) =
        (1 + ε) * ((11 / 96 : ℝ) * (T * Real.log T) * (∫ α in (0 : ℝ)..beta, α * r α)) := by
      rw [show (fun α : ℝ => r α * ((1 + ε) * ((11 / 96 : ℝ) * α * (T * Real.log T)))) =
          fun α => ((1 + ε) * ((11 / 96 : ℝ) * (T * Real.log T))) * (α * r α) by ext α; ring,
        intervalIntegral.integral_const_mul]; ring
    have h2beq : (∫ α in (0 : ℝ)..beta, r α * ((1 + ε) * (Cps * (T + T ^ beta * Real.log T)))) =
        (1 + ε) * (Cps * (T + T ^ beta * Real.log T)) * (∫ α in (0 : ℝ)..beta, r α) := by
      rw [show (fun α : ℝ => r α * ((1 + ε) * (Cps * (T + T ^ beta * Real.log T)))) =
          fun α => ((1 + ε) * (Cps * (T + T ^ beta * Real.log T))) * r α by ext α; ring,
        intervalIntegral.integral_const_mul]
    rw [h1eq, h2aeq, h2beq, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  rw [hRhs_eq] at hmono
  -- Bound each of the 6 pieces after multiplying by 2
  have hml := mainLog_weighted_integral_upper hT
  have hr0_le : r 0 ≤ 1 := by unfold r rBase P; norm_num
  have hr0_nn : 0 ≤ r 0 := by unfold r rBase P; norm_num
  have hIar_nn : 0 ≤ ∫ α in (0 : ℝ)..beta, α * r α :=
    intervalIntegral.integral_nonneg beta_pos.le fun α hα =>
      mul_nonneg hα.1 (r_nonneg_of_abs_le (by rw [abs_of_nonneg hα.1]; exact hα.2))
  have hIar_le : (∫ α in (0 : ℝ)..beta, α * r α) ≤ 20 := by
    have h1 := intervalIntegral.integral_mono_on (f := fun α : ℝ => α * r α) (g := fun _ : ℝ => (20 : ℝ))
      beta_pos.le
      ((continuous_id.mul r_continuous).intervalIntegrable (μ := volume) 0 beta)
      (continuous_const.intervalIntegrable (μ := volume) 0 beta)
      (fun α hα => by
        have hα1 : α ≤ 1 := hα.2.trans beta_lt_one.le
        have hr20 := r_le_twenty hα.1 hα.2
        have hr0' := r_nonneg_of_abs_le (by rw [abs_of_nonneg hα.1]; exact hα.2)
        nlinarith only [hα.1, hα1, hr20, hr0'])
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    linarith only [h1, beta_lt_one]
  have hIr_le : (∫ α in (0 : ℝ)..beta, r α) ≤ 20 := by
    have h1 := intervalIntegral.integral_mono_on (f := r) (g := fun _ : ℝ => (20 : ℝ))
      beta_pos.le
      (r_continuous.intervalIntegrable (μ := volume) 0 beta)
      (continuous_const.intervalIntegrable (μ := volume) 0 beta)
      (fun α hα => r_le_twenty hα.1 hα.2)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    linarith only [h1, beta_lt_one]
  have hIr_nn : 0 ≤ ∫ α in (0 : ℝ)..beta, r α :=
    intervalIntegral.integral_nonneg beta_pos.le fun α hα =>
      r_nonneg_of_abs_le (by rw [abs_of_nonneg hα.1]; exact hα.2)
  have hb1 : 2 * ((1 + ε) * ((∫ α in (0 : ℝ)..beta, r α * g α) * W)) ≤
      (11 / 96 : ℝ) * r 0 * (T * Real.log T) + 401 * T := by
    have hrew : 2 * ((1 + ε) * ((∫ α in (0 : ℝ)..beta, r α * g α) * W)) =
        (1 + ε) * (2 * (∫ α in (0 : ℝ)..beta, r α * g α) * W) := by ring
    rw [hrew]
    have h1 := mul_le_mul_of_nonneg_left hml (by positivity : 0 ≤ 1 + ε)
    have hεlog : ε * (T * Real.log T) = T := by dsimp [ε]; field_simp [hlogT_pos.ne']
    have hexp : (1 + ε) * ((11 / 96 : ℝ) * r 0 * (T * Real.log T) + 200 * T) =
        (11 / 96 : ℝ) * r 0 * (T * Real.log T) + (11 / 96 : ℝ) * r 0 * (ε * (T * Real.log T)) +
        (1 + ε) * (200 * T) := by ring
    rw [hexp, hεlog] at h1
    nlinarith
  have hb2 : 2 * ((1 + ε) * ((11 / 96 : ℝ) * (T * Real.log T) * (∫ α in (0 : ℝ)..beta, α * r α))) ≤
      (11 / 96 : ℝ) * (2 * ∫ α in (0 : ℝ)..beta, α * r α) * (T * Real.log T) + 5 * T := by
    have hεlog : ε * (T * Real.log T) = T := by dsimp [ε]; field_simp [hlogT_pos.ne']
    have hexp : 2 * ((1 + ε) * ((11 / 96 : ℝ) * (T * Real.log T) * (∫ α in (0 : ℝ)..beta, α * r α))) =
        (11 / 96 : ℝ) * (2 * ∫ α in (0 : ℝ)..beta, α * r α) * (T * Real.log T) +
        (11 / 48 : ℝ) * (∫ α in (0 : ℝ)..beta, α * r α) * (ε * (T * Real.log T)) := by ring
    rw [hexp, hεlog]
    nlinarith
  have hb3 : 2 * ((1 + ε) * (Cps * (T + T ^ beta * Real.log T)) * (∫ α in (0 : ℝ)..beta, r α)) ≤
      80 * Cps * T + 80 * Cps * (T ^ beta * Real.log T) := by
    have h1 : 2 * ((1 + ε) * (Cps * (T + T ^ beta * Real.log T)) * (∫ α in (0 : ℝ)..beta, r α)) ≤
        2 * (2 * (Cps * (T + T ^ beta * Real.log T)) * 20) := by
      have ha : (1 + ε) * (Cps * (T + T ^ beta * Real.log T)) ≤ 2 * (Cps * (T + T ^ beta * Real.log T)) :=
        mul_le_mul_of_nonneg_right h1ε_le (by positivity)
      have hb := mul_le_mul ha hIr_le hIr_nn (by positivity)
      linarith
    linarith
  have hb4 : 2 * ((20 * M1) * (∫ α in (0 : ℝ)..beta, T ^ (-(1 : ℝ) * α))) ≤
      (560 + 320 * Cps) * T * Real.sqrt (Real.log T) := by
    have hint1 := integral_rpow_neg_mul_le hT1 (c := 1) one_pos
    rw [one_mul] at hint1
    have hM1_nn : 0 ≤ M1 := by dsimp [M1]; positivity
    have h1 := mul_le_mul_of_nonneg_left hint1 (by positivity : 0 ≤ 2 * (20 * M1))
    have hpow : (Real.log T) ^ (3 / 2 : ℝ) * (1 / Real.log T) = Real.sqrt (Real.log T) := by
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg_one, ← Real.rpow_add hlogT_pos]
      congr 1; norm_num
    have hrew : 2 * (20 * M1) * (1 / Real.log T) =
        (400 + 160 * (1 + 2 * Cps)) * T * ((Real.log T) ^ (3 / 2 : ℝ) * (1 / Real.log T)) := by
      dsimp [M1]; ring
    rw [hrew, hpow] at h1
    linarith
  have hb5 : 2 * ((20 * M2) * (∫ α in (0 : ℝ)..beta, T ^ (-(2 : ℝ) * α))) ≤ 320 * Cef ^ 2 * T := by
    have hint2 := integral_rpow_neg_mul_le hT1 (c := 2) (by norm_num)
    have hM2_nn : 0 ≤ M2 := by dsimp [M2]; positivity
    have h1 := mul_le_mul_of_nonneg_left hint2 (by positivity : 0 ≤ 2 * (20 * M2))
    have hrew : 2 * (20 * M2) * (1 / (2 * Real.log T)) = 320 * Cef ^ 2 * T := by
      dsimp [M2]; field_simp [hlogT_pos.ne']; ring
    rw [hrew] at h1
    linarith
  have hb6 : 2 * (beta * (20 * M3)) ≤ 200 * Cef ^ 2 * T := by
    dsimp [M3]
    have hbeta1 : beta ≤ 1 := beta_lt_one.le
    have hCef2 : 0 ≤ Cef ^ 2 := sq_nonneg Cef
    nlinarith only [hbeta1, hT, hCef2]
  have hT_le_sqrt : T ≤ T * Real.sqrt (Real.log T) := by
    nlinarith only [hTpos, hsqrt_log_ge]
  have hTb_eq : T ^ beta * Real.log T = T ^ (beta - 1) * (T * Real.log T) := by
    have hpow : T ^ (beta - 1) * T = T ^ beta := by
      calc T ^ (beta - 1) * T = T ^ (beta - 1) * T ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = T ^ ((beta - 1) + 1) := (Real.rpow_add hTpos _ _).symm
        _ = T ^ beta := by congr 1; ring
    calc T ^ beta * Real.log T = (T ^ (beta - 1) * T) * Real.log T := by rw [hpow]
      _ = T ^ (beta - 1) * (T * Real.log T) := by ring
  have hsqrt_eq : T * Real.sqrt (Real.log T) = (Real.sqrt (Real.log T))⁻¹ * (T * Real.log T) := by
    have hsq : (Real.sqrt (Real.log T))⁻¹ * Real.log T = Real.sqrt (Real.log T) := by
      calc (Real.sqrt (Real.log T))⁻¹ * Real.log T
          = (Real.sqrt (Real.log T))⁻¹ * (Real.sqrt (Real.log T) * Real.sqrt (Real.log T)) := by
            rw [Real.mul_self_sqrt hlogT_pos.le]
        _ = ((Real.sqrt (Real.log T))⁻¹ * Real.sqrt (Real.log T)) * Real.sqrt (Real.log T) := by ring
        _ = Real.sqrt (Real.log T) := by rw [inv_mul_cancel₀ hsqrt_log_pos.ne', one_mul]
    calc T * Real.sqrt (Real.log T) = T * ((Real.sqrt (Real.log T))⁻¹ * Real.log T) := by rw [hsq]
      _ = _ := by ring
  have herr_sum : (401 + 5 + 80 * Cps + 320 * Cef ^ 2 + 200 * Cef ^ 2) * T +
      (560 + 320 * Cps) * T * Real.sqrt (Real.log T) +
      80 * Cps * (T ^ beta * Real.log T) ≤
      e T * (T * Real.log T) := by
    have h1 : (406 + 80 * Cps + 520 * Cef ^ 2) * T ≤
        (406 + 80 * Cps + 520 * Cef ^ 2) * (T * Real.sqrt (Real.log T)) :=
      mul_le_mul_of_nonneg_left hT_le_sqrt (by positivity)
    have h2 : (406 + 80 * Cps + 520 * Cef ^ 2) + (560 + 320 * Cps) ≤ K := by
      dsimp [K]; linarith only [sq_nonneg Cef]
    have h3 : 80 * Cps ≤ K := by dsimp [K]; linarith only [hCps_pos, sq_nonneg Cef]
    have hnn1 : 0 ≤ T * Real.sqrt (Real.log T) := mul_nonneg hTpos.le hsqrt_log_pos.le
    have hnn2 : 0 ≤ T ^ beta * Real.log T := mul_nonneg (Real.rpow_nonneg hTpos.le beta) hlogT_pos.le
    have hK_eq : e T * (T * Real.log T) =
        K * (T * Real.sqrt (Real.log T)) + K * (T ^ beta * Real.log T) := by
      dsimp [e]
      calc K * ((Real.sqrt (Real.log T))⁻¹ + T ^ (beta - 1)) * (T * Real.log T)
          = K * ((Real.sqrt (Real.log T))⁻¹ * (T * Real.log T)) +
            K * (T ^ (beta - 1) * (T * Real.log T)) := by ring
        _ = K * (T * Real.sqrt (Real.log T)) + K * (T ^ beta * Real.log T) := by rw [← hsqrt_eq, ← hTb_eq]
    rw [hK_eq]
    nlinarith only [h1, h2, h3, hnn1, hnn2]
  have h2mono : 2 * (∫ α in (0 : ℝ)..beta, r α * (∫ t in A..B, ‖zeroSum χ (T ^ α) t‖ ^ 2)) ≤
      2 * (∫ α in (0 : ℝ)..beta, Rhs α) := by linarith only [hmono, hRhs_eq]
  linarith only [h2mono, hRhs_eq, hb1, hb2, hb3, hb4, hb5, hb6, herr_sum,
    show ((11 / 96 : ℝ) * (r 0 + 2 * ∫ α in (0 : ℝ)..beta, α * r α) + e T) * (T * Real.log T) =
      (11 / 96 : ℝ) * r 0 * (T * Real.log T) +
      (11 / 96 : ℝ) * (2 * ∫ α in (0 : ℝ)..beta, α * r α) * (T * Real.log T) +
      e T * (T * Real.log T) by ring]

end Conjectures.PaperProblems.PrimitiveLLineSimpleGain.MeanSquare
