import Mathlib
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity
import Conjectures.Goldbach.AlpogeLiuChenGrhSmoothedPrimitivePrimeSeries.DigammaAndZetaBounds
import Conjectures.Goldbach.AlpogeLiuChenGrhSmoothedPrimitivePrimeSeries.PrimePowerTail
import Conjectures.Goldbach.AlpogeLiuChenGrhSmoothedPrimitivePrimeSeries.ExplicitFormulaBridge

/-!
# Analytic Continuation and Explicit Norm Bound for the Smoothed Primitive Prime Series

Defines
`F_Lambda χ x a s := ∫ u in Set.Ioi (0 : ℝ), H_explicit χ x a (s + (u : ℂ))`
and `F_main χ x a s := F_Lambda χ x a s - primePowSeries χ x a s`.
Proves:
1. `DifferentiableOn ℂ (F_main χ x a) {s : ℂ | 1 / 2 < s.re}`.
2. `F_main χ x a s = LSeries (bPrime χ x a) s` for all `1 < s.re`.
3. The exact explicit norm bound at `s = σ + t * I` for `1/2 < σ < 1` and `1 < s0`.
-/

noncomputable section

namespace Conjectures.Goldbach.AlcSmoothedPrimeSeries

open Complex Real Filter Set MeasureTheory Finset DirichletCharacter GoldbachR581
open scoped Topology BigOperators

def F_Lambda {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (x a : ℝ) (s : ℂ) : ℂ :=
  ∫ u in Set.Ioi (0 : ℝ), H_explicit χ x a (s + (u : ℂ))

def F_main {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (x a : ℝ) (s : ℂ) : ℂ :=
  F_Lambda χ x a s - primePowSeries χ x a s

/-! ### Elementary real integrals and trivial-zero tail bound -/

private lemma integrableOn_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u : ℝ => Real.exp (-c * u)) (Set.Ioi 0) :=
  integrableOn_exp_mul_Ioi (by linarith : -c < 0) 0

private lemma integral_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (-c * u) = 1 / c := by
  rw [integral_exp_mul_Ioi (by linarith : -c < 0) 0]
  simp only [mul_zero, Real.exp_zero]
  field_simp [hc.ne']

private lemma tsum_trivial_zero_tail_le {σ a : ℝ} (hσ : 0 < σ) (ha : 0 < a) :
    Summable (fun k : ℕ => a / ((σ + 2 * ((k + 1 : ℕ) : ℝ)) * (σ + 2 * ((k + 1 : ℕ) : ℝ) + a))) ∧
    ∑' k : ℕ, a / ((σ + 2 * ((k + 1 : ℕ) : ℝ)) * (σ + 2 * ((k + 1 : ℕ) : ℝ) + a)) ≤
      Real.log (1 + a / σ) / 2 := by
  let g : ℝ → ℝ := fun v => a / ((σ + 2 * v) * (σ + 2 * v + a))
  let G : ℝ → ℝ := fun v => (Real.log (σ + 2 * v) - Real.log (σ + 2 * v + a)) / 2
  have hg_nn : ∀ v : ℝ, 0 ≤ v → 0 ≤ g v := fun v hv => by
    dsimp only [g]; positivity
  have hG_deriv : ∀ v : ℝ, 0 ≤ v → HasDerivAt G (g v) v := fun v hv => by
    have h1 : 0 < σ + 2 * v := by linarith
    have h2 : 0 < σ + 2 * v + a := by linarith
    have hd1 : HasDerivAt (fun t : ℝ => σ + 2 * t) 2 v := by
      simpa using (hasDerivAt_id v |>.const_mul 2).const_add σ
    have hd2 : HasDerivAt (fun t : ℝ => σ + 2 * t + a) 2 v := by
      simpa using hd1.add_const a
    have hlog1 : HasDerivAt (fun t : ℝ => Real.log (σ + 2 * t)) (2 / (σ + 2 * v)) v :=
      hd1.log h1.ne'
    have hlog2 : HasDerivAt (fun t : ℝ => Real.log (σ + 2 * t + a)) (2 / (σ + 2 * v + a)) v :=
      hd2.log h2.ne'
    refine ((hlog1.sub hlog2).div_const 2).congr_deriv ?_
    dsimp only [g]
    field_simp [h1.ne', h2.ne']
    ring
  have hg_anti : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → g v ≤ g u := fun {u v} hu huv => by
    dsimp only [g]
    have h1 : 0 < (σ + 2 * u) * (σ + 2 * u + a) := by positivity
    refine div_le_div_of_nonneg_left ha.le h1 ?_
    nlinarith
  have hstep : ∀ k : ℕ, g ((k + 1 : ℕ) : ℝ) ≤ G ((k + 1 : ℕ) : ℝ) - G (k : ℝ) := fun k => by
    have hlt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hcont : ContinuousOn G (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := fun v hv =>
      (hG_deriv v ((Nat.cast_nonneg k).trans hv.1)).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ G (Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ)) := fun v hv =>
      (hG_deriv v ((Nat.cast_nonneg k).trans hv.1.le)).differentiableAt.differentiableWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope G hlt hcont hdiff
    have hden : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
    rw [hden, div_one, (hG_deriv ξ ((Nat.cast_nonneg k).trans hξ.1.le)).deriv] at hslope
    rw [← hslope]
    exact hg_anti ((Nat.cast_nonneg k).trans hξ.1.le) hξ.2.le
  have hpartial : ∀ N : ℕ, ∑ k ∈ Finset.range N, g ((k + 1 : ℕ) : ℝ) ≤ Real.log (1 + a / σ) / 2 := fun N => by
    have h1 : ∑ k ∈ Finset.range N, g ((k + 1 : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.range N, (G ((k + 1 : ℕ) : ℝ) - G (k : ℝ)) :=
      Finset.sum_le_sum fun k _ => hstep k
    have htel : ∑ k ∈ Finset.range N, (G ((k + 1 : ℕ) : ℝ) - G (k : ℝ)) = G (N : ℝ) - G 0 := by
      have := Finset.sum_range_sub (fun n : ℕ => G (n : ℝ)) N
      simpa using this
    have hGN : G (N : ℝ) ≤ 0 := by
      dsimp only [G]
      have hlog : Real.log (σ + 2 * (N : ℝ)) ≤ Real.log (σ + 2 * (N : ℝ) + a) :=
        Real.log_le_log (by positivity) (by linarith)
      linarith
    have hG0 : -G 0 = Real.log (1 + a / σ) / 2 := by
      dsimp only [G]
      simp only [mul_zero, add_zero]
      have hdiv : (σ + a) / σ = 1 + a / σ := by field_simp [hσ.ne']
      rw [← hdiv, Real.log_div (by linarith) hσ.ne']
      ring
    linarith only [h1, htel, hGN, hG0]
  have hsum : Summable (fun k : ℕ => g ((k + 1 : ℕ) : ℝ)) :=
    summable_of_sum_range_le (fun k => hg_nn _ (Nat.cast_nonneg _)) hpartial
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpartial⟩

/-! ### Holomorphicity and uniform exponential decay of `H_explicit` -/

private lemma explicitKernel_differentiableAt {x a : ℝ} (ha : 0 < a) {z s : ℂ} (hzs : z.re < s.re) :
    DifferentiableAt ℂ (fun w => explicitKernel x a z w) s := by
  unfold explicitKernel
  have h1 : s - z ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have h2 : s - z + (a : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hnum : DifferentiableAt ℂ (fun w : ℂ => Complex.exp ((z - w) * (Real.log x : ℂ)) * (a : ℂ)) s := by
    exact (((differentiableAt_const z).sub differentiableAt_id).mul_const _).cexp.mul_const _
  have hden : DifferentiableAt ℂ (fun w : ℂ => (w - z) * (w - z + (a : ℂ))) s :=
    (differentiableAt_id.sub_const z).mul ((differentiableAt_id.sub_const z).add_const (a : ℂ))
  exact hnum.div hden (mul_ne_zero h1 h2)

private lemma dirichletTrivialZero_re_le {m : ℕ} (χ : DirichletCharacter ℂ m) (k : ℕ) :
    (dirichletTrivialZero χ k).re ≤ -(2 * (k : ℝ)) := by
  unfold dirichletTrivialZero; split_ifs <;> simp

private lemma norm_explicitKernel_trivial_le {m : ℕ} (χ : DirichletCharacter ℂ m)
    {x a δ : ℝ} (hx : 4 ≤ x) (ha : 0 < a) (hδ : 0 < δ)
    {w : ℂ} (hw : 1 / 2 + δ ≤ w.re) {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    ‖explicitKernel x a (dirichletTrivialZero χ k) (w + (u : ℂ))‖ ≤
      Real.exp (-u * Real.log x) *
        ((a / (1 / 2 + δ) ^ 2 * Real.exp (-(1 / 2 + δ) * Real.log x)) *
          (Real.exp (-2 * Real.log x)) ^ k) := by
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have htr : (dirichletTrivialZero χ k).re ≤ -(2 * (k : ℝ)) := dirichletTrivialZero_re_le χ k
  unfold explicitKernel
  rw [norm_div, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real,
    Real.norm_of_nonneg ha.le]
  have hexp_re : ((dirichletTrivialZero χ k - (w + (u : ℂ))) * (Real.log x : ℂ)).re =
      ((dirichletTrivialZero χ k).re - w.re - u) * Real.log x := by
    simp only [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]; ring
  rw [hexp_re]
  have hexp_le : Real.exp (((dirichletTrivialZero χ k).re - w.re - u) * Real.log x) ≤
      Real.exp (-u * Real.log x) * Real.exp (-(1 / 2 + δ) * Real.log x) *
        (Real.exp (-2 * Real.log x)) ^ k := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hd1 : 1 / 2 + δ ≤ ‖w + (u : ℂ) - dirichletTrivialZero χ k‖ := by
    have hre : 1 / 2 + δ ≤ (w + (u : ℂ) - dirichletTrivialZero χ k).re := by
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    exact hre.trans (Complex.re_le_norm _)
  have hd2 : 1 / 2 + δ ≤ ‖w + (u : ℂ) - dirichletTrivialZero χ k + (a : ℂ)‖ := by
    have hre : 1 / 2 + δ ≤ (w + (u : ℂ) - dirichletTrivialZero χ k + (a : ℂ)).re := by
      simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    exact hre.trans (Complex.re_le_norm _)
  have hden : (1 / 2 + δ) ^ 2 ≤
      ‖w + (u : ℂ) - dirichletTrivialZero χ k‖ * ‖w + (u : ℂ) - dirichletTrivialZero χ k + (a : ℂ)‖ := by
    rw [sq]; exact mul_le_mul hd1 hd2 (by positivity) (norm_nonneg _)
  have hdiv : Real.exp (((dirichletTrivialZero χ k).re - w.re - u) * Real.log x) * a /
      (‖w + (u : ℂ) - dirichletTrivialZero χ k‖ * ‖w + (u : ℂ) - dirichletTrivialZero χ k + (a : ℂ)‖) ≤
      (Real.exp (-u * Real.log x) * Real.exp (-(1 / 2 + δ) * Real.log x) *
        (Real.exp (-2 * Real.log x)) ^ k) * a / (1 / 2 + δ) ^ 2 := by
    have hnum := mul_le_mul_of_nonneg_right hexp_le ha.le
    exact (div_le_div_of_nonneg_right hnum (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
  exact hdiv.trans_eq (by ring)

private lemma norm_explicitKernel_crit_le {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    {x a δ M : ℝ} (hx : 4 ≤ x) (ha : 0 < a) (hδ : 0 < δ) (hM : 0 < M)
    {w : ℂ} (hw : 1 / 2 + δ ≤ w.re) (hwim : |w.im| ≤ M) {u : ℝ} (hu : 0 ≤ u) (γ : ℝ) :
    let c : ℝ := min (δ ^ 2 / (1 + 2 * M ^ 2)) (1 / 2)
    ‖(zeroMult χ γ : ℂ) * explicitKernel x a (critPt γ) (w + (u : ℂ))‖ ≤
      Real.exp (-u * Real.log x) *
        ((a * Real.exp (-δ * Real.log x) / c) * ((zeroMult χ γ : ℝ) / (1 + γ ^ 2))) := by
  intro c
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hcpos : 0 < c := lt_min (by positivity) (by norm_num)
  rw [norm_mul, Complex.norm_natCast]
  unfold explicitKernel
  rw [norm_div, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real,
    Real.norm_of_nonneg ha.le]
  have hexp_re : ((critPt γ - (w + (u : ℂ))) * (Real.log x : ℂ)).re =
      (1 / 2 - w.re - u) * Real.log x := by
    simp only [critPt, Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]; ring
  rw [hexp_re]
  have hexp_le : Real.exp ((1 / 2 - w.re - u) * Real.log x) ≤
      Real.exp (-u * Real.log x) * Real.exp (-δ * Real.log x) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hsq1 : δ ^ 2 + (w.im - γ) ^ 2 ≤ ‖w + (u : ℂ) - critPt γ‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (w + (u : ℂ) - critPt γ).re = w.re + u - 1 / 2 := by simp [critPt]
    have him : (w + (u : ℂ) - critPt γ).im = w.im - γ := by simp [critPt]
    rw [hre, him]
    nlinarith
  have hnorm_le : ‖w + (u : ℂ) - critPt γ‖ ≤ ‖w + (u : ℂ) - critPt γ + (a : ℂ)‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    have hre1 : (w + (u : ℂ) - critPt γ).re = w.re + u - 1 / 2 := by simp [critPt]
    have hre2 : (w + (u : ℂ) - critPt γ + (a : ℂ)).re = w.re + u - 1 / 2 + a := by simp [critPt]
    have him1 : (w + (u : ℂ) - critPt γ).im = w.im - γ := by simp [critPt]
    have him2 : (w + (u : ℂ) - critPt γ + (a : ℂ)).im = w.im - γ := by simp [critPt]
    rw [hre1, hre2, him1, him2]
    nlinarith
  have hden1 : δ ^ 2 + (w.im - γ) ^ 2 ≤
      ‖w + (u : ℂ) - critPt γ‖ * ‖w + (u : ℂ) - critPt γ + (a : ℂ)‖ :=
    hsq1.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg _))
  have hc_comp : c * (1 + γ ^ 2) ≤ δ ^ 2 + (w.im - γ) ^ 2 := by
    have hγ2 : γ ^ 2 ≤ 2 * (w.im - γ) ^ 2 + 2 * M ^ 2 := by
      have hw2 : w.im ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs w.im]; exact pow_le_pow_left₀ (abs_nonneg _) hwim 2
      nlinarith [sq_nonneg (2 * w.im - γ), sq_nonneg (w.im - 2 * γ), sq_nonneg (w.im + γ)]
    have hc1 : c * (1 + 2 * M ^ 2) ≤ δ ^ 2 := by
      have hmin : c ≤ δ ^ 2 / (1 + 2 * M ^ 2) := min_le_left _ _
      calc c * (1 + 2 * M ^ 2)
          ≤ (δ ^ 2 / (1 + 2 * M ^ 2)) * (1 + 2 * M ^ 2) :=
            mul_le_mul_of_nonneg_right hmin (by positivity)
        _ = δ ^ 2 := div_mul_cancel₀ _ (by positivity)
    have hc2 : c * (2 * (w.im - γ) ^ 2) ≤ (w.im - γ) ^ 2 := by
      have hmin : c ≤ 1 / 2 := min_le_right _ _
      nlinarith [sq_nonneg (w.im - γ)]
    have hsum : 1 + γ ^ 2 ≤ (1 + 2 * M ^ 2) + 2 * (w.im - γ) ^ 2 := by linarith
    calc c * (1 + γ ^ 2)
        ≤ c * ((1 + 2 * M ^ 2) + 2 * (w.im - γ) ^ 2) := mul_le_mul_of_nonneg_left hsum hcpos.le
      _ = c * (1 + 2 * M ^ 2) + c * (2 * (w.im - γ) ^ 2) := by ring
      _ ≤ δ ^ 2 + (w.im - γ) ^ 2 := add_le_add hc1 hc2
  have hden : c * (1 + γ ^ 2) ≤
      ‖w + (u : ℂ) - critPt γ‖ * ‖w + (u : ℂ) - critPt γ + (a : ℂ)‖ := hc_comp.trans hden1
  have hdiv : Real.exp ((1 / 2 - w.re - u) * Real.log x) * a /
      (‖w + (u : ℂ) - critPt γ‖ * ‖w + (u : ℂ) - critPt γ + (a : ℂ)‖) ≤
      (Real.exp (-u * Real.log x) * Real.exp (-δ * Real.log x)) * a / (c * (1 + γ ^ 2)) := by
    have hnum := mul_le_mul_of_nonneg_right hexp_le ha.le
    exact (div_le_div_of_nonneg_right hnum (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
  exact (mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)).trans_eq (by field_simp)

lemma differentiableOn_H_explicit (hZL : ZeroLineProp) {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hprim : χ.IsPrimitive) (hne : χ ≠ 1)
    {x a : ℝ} (hx : 4 ≤ x) (ha : 0 < a) :
    DifferentiableOn ℂ (H_explicit χ x a) {s : ℂ | 1 / 2 < s.re} := by
  intro s₀ hs₀
  have hre : 1 / 2 < s₀.re := hs₀
  let δ : ℝ := (s₀.re - 1 / 2) / 2
  let M : ℝ := |s₀.im| + 1
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hM : 0 < M := by dsimp [M]; positivity
  let U : Set ℂ := {s : ℂ | 1 / 2 + δ < s.re ∧ |s.im| < M}
  have hUopen : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hs₀U : s₀ ∈ U := ⟨by dsimp [δ]; linarith, by dsimp [M]; linarith⟩
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  -- Trivial zero sum is differentiable on U
  have htriv_sum : Summable (fun k : ℕ =>
      (a / (1 / 2 + δ) ^ 2 * Real.exp (-(1 / 2 + δ) * Real.log x)) *
        (Real.exp (-2 * Real.log x)) ^ k) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
  have hdiff_triv : DifferentiableOn ℂ
      (fun s => ∑' k : ℕ, explicitKernel x a (dirichletTrivialZero χ k) s) U := by
    refine differentiableOn_tsum_of_summable_norm htriv_sum (fun k s hs => ?_) hUopen (fun k s hs => ?_)
    · have hzs : (dirichletTrivialZero χ k).re < s.re :=
        (dirichletTrivialZero_re_le χ k).trans_lt (by linarith [hs.1, Nat.cast_nonneg (α := ℝ) k])
      exact (explicitKernel_differentiableAt ha hzs).differentiableWithinAt
    · have h := norm_explicitKernel_trivial_le χ hx ha hδ hs.1.le le_rfl k
      simpa using h
  -- Critical zero sum is differentiable on U
  let c : ℝ := min (δ ^ 2 / (1 + 2 * M ^ 2)) (1 / 2)
  have hcrit_sum : Summable (fun γ : ℝ =>
      (a * Real.exp (-δ * Real.log x) / c) * ((zeroMult χ γ : ℝ) / (1 + γ ^ 2))) :=
    (summable_zeroMult_div_one_add_sq hZL χ hprim hne).mul_left _
  have hdiff_crit : DifferentiableOn ℂ
      (fun s => ∑' γ : ℝ, (zeroMult χ γ : ℂ) * explicitKernel x a (critPt γ) s) U := by
    refine differentiableOn_tsum_of_summable_norm hcrit_sum (fun γ s hs => ?_) hUopen (fun γ s hs => ?_)
    · have hzs : (critPt γ).re < s.re := by simp [critPt]; linarith [hs.1]
      exact ((explicitKernel_differentiableAt ha hzs).const_mul _).differentiableWithinAt
    · have h := norm_explicitKernel_crit_le χ hx ha hδ hM hs.1.le hs.2.le le_rfl γ
      simpa [c] using h
  have hdiff_H : DifferentiableOn ℂ (H_explicit χ x a) U :=
    hdiff_triv.neg.sub hdiff_crit
  exact (hdiff_H.differentiableAt (hUopen.mem_nhds hs₀U)).differentiableWithinAt

private lemma norm_H_explicit_shift_bound (hZL : ZeroLineProp) {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hprim : χ.IsPrimitive) (hne : χ ≠ 1)
    {x a δ M : ℝ} (hx : 4 ≤ x) (ha : 0 < a) (hδ : 0 < δ) (hM : 0 < M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w : ℂ, 1 / 2 + δ ≤ w.re → |w.im| ≤ M → ∀ u : ℝ, 0 ≤ u →
      ‖H_explicit χ x a (w + (u : ℂ))‖ ≤ K * Real.exp (-u * Real.log x) := by
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  let c : ℝ := min (δ ^ 2 / (1 + 2 * M ^ 2)) (1 / 2)
  have hcpos : 0 < c := lt_min (by positivity) (by norm_num)
  let fT : ℕ → ℝ := fun k =>
    (a / (1 / 2 + δ) ^ 2 * Real.exp (-(1 / 2 + δ) * Real.log x)) * (Real.exp (-2 * Real.log x)) ^ k
  let fC : ℝ → ℝ := fun γ =>
    (a * Real.exp (-δ * Real.log x) / c) * ((zeroMult χ γ : ℝ) / (1 + γ ^ 2))
  have hsumT : Summable fT :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
  have hsumC : Summable fC :=
    (summable_zeroMult_div_one_add_sq hZL χ hprim hne).mul_left _
  let K : ℝ := (∑' k, fT k) + (∑' γ, fC γ)
  have hK0 : 0 ≤ K := add_nonneg (tsum_nonneg fun k => by dsimp [fT]; positivity)
    (tsum_nonneg fun γ => by dsimp [fC]; positivity)
  refine ⟨K, hK0, fun w hw hwim u hu => ?_⟩
  unfold H_explicit
  have hbT : ‖∑' k : ℕ, explicitKernel x a (dirichletTrivialZero χ k) (w + (u : ℂ))‖ ≤
      Real.exp (-u * Real.log x) * ∑' k, fT k := by
    have hbd : ∀ k : ℕ, ‖explicitKernel x a (dirichletTrivialZero χ k) (w + (u : ℂ))‖ ≤
        Real.exp (-u * Real.log x) * fT k :=
      fun k => norm_explicitKernel_trivial_le χ hx ha hδ hw hu k
    have hsN : Summable (fun k => ‖explicitKernel x a (dirichletTrivialZero χ k) (w + (u : ℂ))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd (hsumT.mul_left _)
    calc ‖∑' k : ℕ, explicitKernel x a (dirichletTrivialZero χ k) (w + (u : ℂ))‖
        ≤ ∑' k, ‖explicitKernel x a (dirichletTrivialZero χ k) (w + (u : ℂ))‖ :=
          norm_tsum_le_tsum_norm hsN
      _ ≤ ∑' k, Real.exp (-u * Real.log x) * fT k := hsN.tsum_le_tsum hbd (hsumT.mul_left _)
      _ = Real.exp (-u * Real.log x) * ∑' k, fT k := tsum_mul_left
  have hbC : ‖∑' γ : ℝ, (zeroMult χ γ : ℂ) * explicitKernel x a (critPt γ) (w + (u : ℂ))‖ ≤
      Real.exp (-u * Real.log x) * ∑' γ, fC γ := by
    have hbd : ∀ γ : ℝ, ‖(zeroMult χ γ : ℂ) * explicitKernel x a (critPt γ) (w + (u : ℂ))‖ ≤
        Real.exp (-u * Real.log x) * fC γ :=
      fun γ => norm_explicitKernel_crit_le χ hx ha hδ hM hw hwim hu γ
    have hsN : Summable (fun γ => ‖(zeroMult χ γ : ℂ) * explicitKernel x a (critPt γ) (w + (u : ℂ))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd (hsumC.mul_left _)
    calc ‖∑' γ : ℝ, (zeroMult χ γ : ℂ) * explicitKernel x a (critPt γ) (w + (u : ℂ))‖
        ≤ ∑' γ, ‖(zeroMult χ γ : ℂ) * explicitKernel x a (critPt γ) (w + (u : ℂ))‖ :=
          norm_tsum_le_tsum_norm hsN
      _ ≤ ∑' γ, Real.exp (-u * Real.log x) * fC γ := hsN.tsum_le_tsum hbd (hsumC.mul_left _)
      _ = Real.exp (-u * Real.log x) * ∑' γ, fC γ := tsum_mul_left
  calc ‖-(∑' k : ℕ, explicitKernel x a (dirichletTrivialZero χ k) (w + (u : ℂ))) -
          ∑' γ : ℝ, (zeroMult χ γ : ℂ) * explicitKernel x a (critPt γ) (w + (u : ℂ))‖
      ≤ ‖-(∑' k : ℕ, explicitKernel x a (dirichletTrivialZero χ k) (w + (u : ℂ)))‖ +
          ‖∑' γ : ℝ, (zeroMult χ γ : ℂ) * explicitKernel x a (critPt γ) (w + (u : ℂ))‖ :=
        norm_sub_le _ _
    _ = ‖∑' k : ℕ, explicitKernel x a (dirichletTrivialZero χ k) (w + (u : ℂ))‖ +
          ‖∑' γ : ℝ, (zeroMult χ γ : ℂ) * explicitKernel x a (critPt γ) (w + (u : ℂ))‖ := by
        rw [norm_neg]
    _ ≤ Real.exp (-u * Real.log x) * ∑' k, fT k + Real.exp (-u * Real.log x) * ∑' γ, fC γ := by
        exact add_le_add hbT hbC
    _ = K * Real.exp (-u * Real.log x) := by dsimp [K]; ring

/-! ### Holomorphicity of `F_Lambda` on `{1/2 < s.re}` via Cauchy derivative bound -/

lemma differentiableOn_F_Lambda (hZL : ZeroLineProp) {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hprim : χ.IsPrimitive) (hne : χ ≠ 1)
    {x a : ℝ} (hx : 4 ≤ x) (ha : 0 < a) :
    DifferentiableOn ℂ (F_Lambda χ x a) {s : ℂ | 1 / 2 < s.re} := by
  have hopen_half : IsOpen {s : ℂ | 1 / 2 < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hdiff_H : DifferentiableOn ℂ (H_explicit χ x a) {s : ℂ | 1 / 2 < s.re} :=
    differentiableOn_H_explicit hZL χ hprim hne hx ha
  have hdiff_H' : DifferentiableOn ℂ (deriv (H_explicit χ x a)) {s : ℂ | 1 / 2 < s.re} :=
    hdiff_H.deriv hopen_half
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  intro s₀ hs₀
  have hre : 1 / 2 < s₀.re := hs₀
  let r : ℝ := (s₀.re - 1 / 2) / 3
  have hr : 0 < r := by dsimp [r]; linarith
  let M : ℝ := |s₀.im| + 2 * r + 1
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨K, hK0, hK⟩ := norm_H_explicit_shift_bound hZL χ hprim hne hx ha hr hM
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℂ → ℝ → ℂ := fun w u => H_explicit χ x a (w + (u : ℂ))
  let F' : ℂ → ℝ → ℂ := fun w u => deriv (H_explicit χ x a) (w + (u : ℂ))
  let bnd : ℝ → ℝ := fun u => (K / r) * Real.exp (-Real.log x * u)
  have hball_mem : Metric.ball s₀ r ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ hr
  have hw_in_half : ∀ w ∈ Metric.ball s₀ r, ∀ u : ℝ, 0 ≤ u → 1 / 2 < (w + (u : ℂ)).re := by
    intro w hw u hu
    have hd : |w.re - s₀.re| < r := by
      have := Complex.abs_re_le_norm (w - s₀)
      rw [Complex.sub_re] at this
      have hdist : ‖w - s₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
      linarith
    have := (abs_lt.mp hd).1
    simp only [Complex.add_re, Complex.ofReal_re]
    dsimp [r] at *; linarith
  have hF_meas : ∀ᶠ w in 𝓝 s₀, AEStronglyMeasurable (F w) μ := by
    filter_upwards [hball_mem] with w hw
    have hcont : ContinuousOn (F w) (Set.Ioi (0 : ℝ)) := by
      refine hdiff_H.continuousOn.comp
        (continuous_const.add Complex.continuous_ofReal).continuousOn ?_
      intro u hu; exact hw_in_half w hw u (le_of_lt hu)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hF_int : Integrable (F s₀) μ := by
    have hcont : ContinuousOn (F s₀) (Set.Ioi (0 : ℝ)) := by
      refine hdiff_H.continuousOn.comp
        (continuous_const.add Complex.continuous_ofReal).continuousOn ?_
      intro u hu; exact hw_in_half s₀ (Metric.mem_ball_self hr) u (le_of_lt hu)
    have hdom : Integrable (fun u : ℝ => K * Real.exp (-Real.log x * u)) μ :=
      (integrableOn_exp_neg_mul_Ioi hlogx).const_mul K
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with u hu
    have h1 := hK s₀ (by dsimp [r]; linarith) (by dsimp [M]; linarith) u (le_of_lt hu)
    simpa [F, mul_comm] using h1
  have hF'_meas : AEStronglyMeasurable (F' s₀) μ := by
    have hcont : ContinuousOn (F' s₀) (Set.Ioi (0 : ℝ)) := by
      refine hdiff_H'.continuousOn.comp
        (continuous_const.add Complex.continuous_ofReal).continuousOn ?_
      intro u hu; exact hw_in_half s₀ (Metric.mem_ball_self hr) u (le_of_lt hu)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have h_bound : ∀ᵐ u ∂μ, ∀ w ∈ Metric.ball s₀ r, ‖F' w u‖ ≤ bnd u := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with u hu w hw
    have hu0 : 0 ≤ u := le_of_lt hu
    have hcl_sub : Metric.closedBall (w + (u : ℂ)) r ⊆ {z : ℂ | 1 / 2 < z.re} := by
      intro z hz
      have hdist1 : ‖z - (w + (u : ℂ))‖ ≤ r := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
      have hdist2 : ‖w - s₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
      have hre1 : |z.re - (w.re + u)| ≤ r := by
        have := Complex.abs_re_le_norm (z - (w + (u : ℂ)))
        simpa [Complex.sub_re, Complex.add_re, Complex.ofReal_re] using this.trans hdist1
      have hre2 : |w.re - s₀.re| < r := by
        have := Complex.abs_re_le_norm (w - s₀)
        simpa [Complex.sub_re] using lt_of_le_of_lt this hdist2
      have := (abs_le.mp hre1).1
      have := (abs_lt.mp hre2).1
      change 1 / 2 < z.re
      dsimp [r] at *; linarith
    have hd_cl : DiffContOnCl ℂ (H_explicit χ x a) (Metric.ball (w + (u : ℂ)) r) := by
      have hsub : closure (Metric.ball (w + (u : ℂ)) r) ⊆ {z : ℂ | 1 / 2 < z.re} :=
        (Metric.closure_ball_subset_closedBall).trans hcl_sub
      exact (hdiff_H.mono hsub).diffContOnCl
    have hsph : ∀ z ∈ Metric.sphere (w + (u : ℂ)) r,
        ‖H_explicit χ x a z‖ ≤ K * Real.exp (-u * Real.log x) := by
      intro z hz
      let z' : ℂ := z - (u : ℂ)
      have hz_eq : z = z' + (u : ℂ) := by dsimp [z']; ring
      have hdist_w : ‖z' - w‖ = r := by
        have h1 : ‖z - (w + (u : ℂ))‖ = r := by simpa [dist_eq_norm] using Metric.mem_sphere.mp hz
        rwa [show z - (w + (u : ℂ)) = z' - w by dsimp [z']; ring] at h1
      have hdist_s₀ : ‖z' - s₀‖ ≤ 2 * r := by
        have h2 : ‖w - s₀‖ ≤ r := (by simpa [dist_eq_norm] using Metric.mem_ball.mp hw : ‖w - s₀‖ < r).le
        have htri : ‖z' - s₀‖ ≤ ‖z' - w‖ + ‖w - s₀‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (z' - w) (w - s₀)
        linarith
      have hre' : 1 / 2 + r ≤ z'.re := by
        have h1 : |z'.re - s₀.re| ≤ 2 * r := by
          have := Complex.abs_re_le_norm (z' - s₀)
          simpa [Complex.sub_re] using this.trans hdist_s₀
        have := (abs_le.mp h1).1
        dsimp [r] at *; linarith
      have him' : |z'.im| ≤ M := by
        have h1 : |z'.im - s₀.im| ≤ 2 * r := by
          have := Complex.abs_im_le_norm (z' - s₀)
          simpa [Complex.sub_im] using this.trans hdist_s₀
        have h2 : |z'.im| ≤ |z'.im - s₀.im| + |s₀.im| := by
          simpa [sub_add_cancel] using abs_add_le (z'.im - s₀.im) s₀.im
        dsimp [M]; linarith
      rw [hz_eq]
      exact hK z' hre' him' u hu0
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hd_cl hsph
    refine hcauchy.trans_eq ?_
    dsimp only [bnd]; rw [mul_div_right_comm]; congr 2; ring
  have h_bnd_int : Integrable bnd μ :=
    (integrableOn_exp_neg_mul_Ioi hlogx).const_mul (K / r)
  have h_diff : ∀ᵐ u ∂μ, ∀ w ∈ Metric.ball s₀ r, HasDerivAt (fun z => F z u) (F' w u) w := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with u hu w hw
    have hmem : w + (u : ℂ) ∈ {z : ℂ | 1 / 2 < z.re} := hw_in_half w hw u (le_of_lt hu)
    have hd1 : HasDerivAt (H_explicit χ x a) (deriv (H_explicit χ x a) (w + (u : ℂ))) (w + (u : ℂ)) :=
      (hdiff_H.differentiableAt (hopen_half.mem_nhds hmem)).hasDerivAt
    have hd2 : HasDerivAt (fun z : ℂ => z + (u : ℂ)) 1 w := (hasDerivAt_id w).add_const (u : ℂ)
    have hcomp := hd1.comp w hd2
    rw [mul_one] at hcomp
    simpa [F, F', hasDerivAt_iff_tendsto_slope_zero] using hcomp
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hball_mem hF_meas hF_int hF'_meas h_bound h_bnd_int h_diff
  exact hres.2.differentiableAt.differentiableWithinAt

/-! ### Agreement with `LSeries (bLambda χ x a)` on `{1 < s.re}` -/

private lemma differentiableOn_LSeries_bLambda {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    {x a : ℝ} (hx : 4 ≤ x) (ha : 0 < a) :
    DifferentiableOn ℂ (LSeries (bLambda χ x a)) {s : ℂ | 1 < s.re} := by
  intro s₀ hs₀
  have hre : 1 < s₀.re := hs₀
  let σ₀ : ℝ := (s₀.re + 1) / 2
  have hσ₀_gt : 1 < σ₀ := by dsimp [σ₀]; linarith
  have hσ₀_lt : σ₀ < s₀.re := by dsimp [σ₀]; linarith
  let U : Set ℂ := {s : ℂ | σ₀ < s.re}
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hu : Summable (fun n : ℕ => (n : ℝ) ^ (-σ₀)) := by
    have h := Real.summable_one_div_nat_rpow.mpr hσ₀_gt
    refine h.congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [show σ₀ ≠ 0 by linarith, show -σ₀ ≠ 0 by linarith]
    · rw [Real.rpow_neg (Nat.cast_nonneg n), one_div]
  have hdiff : DifferentiableOn ℂ (LSeries (bLambda χ x a)) U := by
    refine differentiableOn_tsum_of_summable_norm hu (fun n s _ => ?_) hUopen (fun n s hs => ?_)
    · rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term]; exact differentiableWithinAt_const 0
      · have heq : (fun z : ℂ => LSeries.term (bLambda χ x a) z n) =
            fun z : ℂ => bLambda χ x a n / (n : ℂ) ^ z := by
          funext z; exact LSeries.term_of_ne_zero hn _ _
        rw [heq]
        refine DifferentiableAt.differentiableWithinAt ?_
        have hnz : (n : ℂ) ^ s ≠ 0 := by
          rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)]
          exact Complex.exp_ne_zero _
        exact (differentiableAt_const _).div
          (differentiableAt_id.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn))) hnz
    · rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term]; positivity
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos hnpos]
        have hb_le : ‖bLambda χ x a n‖ ≤ 1 := by
          by_cases hlt : x < (n : ℝ)
          · have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
            have hvm_le : ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) ≤ 1 :=
              (div_le_one hlogpos).mpr ArithmeticFunction.vonMangoldt_le_log
            have hvm_nn : 0 ≤ ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) :=
              div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlogpos.le
            have hfac_nn : 0 ≤ 1 - (x / (n : ℝ)) ^ a := by
              have hr : x / (n : ℝ) < 1 := (div_lt_one (by exact_mod_cast hnpos)).mpr hlt
              linarith [Real.rpow_le_one (by positivity) hr.le ha.le]
            have hfac_le : 1 - (x / (n : ℝ)) ^ a ≤ 1 := by
              linarith [Real.rpow_nonneg (show 0 ≤ x / (n : ℝ) by positivity) a]
            rw [bLambda, if_pos hlt, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg hvm_nn, Real.norm_of_nonneg hfac_nn]
            exact (mul_le_of_le_one_right (mul_nonneg hvm_nn (norm_nonneg _)) hfac_le).trans
              ((mul_le_of_le_one_right hvm_nn (norm_char_le_one χ n)).trans hvm_le)
          · rw [bLambda, if_neg hlt, norm_zero]; norm_num
        have hrpow : (n : ℝ) ^ σ₀ ≤ (n : ℝ) ^ s.re :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hnpos) (le_of_lt hs)
        calc ‖bLambda χ x a n‖ / (n : ℝ) ^ s.re
            ≤ 1 / (n : ℝ) ^ s.re := div_le_div_of_nonneg_right hb_le (by positivity)
          _ ≤ 1 / (n : ℝ) ^ σ₀ := div_le_div_of_nonneg_left zero_le_one (by positivity) hrpow
          _ = (n : ℝ) ^ (-σ₀) := by rw [Real.rpow_neg (Nat.cast_nonneg n), one_div]
  exact (hdiff.differentiableAt (hUopen.mem_nhds hσ₀_lt)).differentiableWithinAt

private lemma F_Lambda_eq_LSeries_bLambda_real (hZL : ZeroLineProp) {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hprim : χ.IsPrimitive) (hne : χ ≠ 1)
    {x a σ : ℝ} (hx : 4 ≤ x) (ha : 0 < a) (hσ : 3 < σ) :
    F_Lambda χ x a (σ : ℂ) = LSeries (bLambda χ x a) (σ : ℂ) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let f : ℕ → ℝ → ℂ := fun n u =>
    if x < (n : ℝ) then
      (χ (n : ZMod m) * (ArithmeticFunction.vonMangoldt n : ℂ)) *
        (((n : ℝ) ^ (-(σ + u)) * (1 - (x / (n : ℝ)) ^ a) : ℝ) : ℂ)
    else 0
  have hcongr : EqOn (fun u : ℝ => H_explicit χ x a ((σ : ℂ) + (u : ℂ)))
      (fun u : ℝ => ∑' n : ℕ, f n u) (Set.Ioi (0 : ℝ)) := by
    intro u hu
    dsimp only
    have hσu : 3 < σ + u := by linarith [Set.mem_Ioi.mp hu]
    have h1 := H_series_eq_H_explicit hZL χ hprim hne hx ha hσu
    rw [show (σ : ℂ) + (u : ℂ) = ((σ + u : ℝ) : ℂ) by push_cast; rfl, ← h1]
    rfl
  have hf_meas : ∀ n : ℕ, AEStronglyMeasurable (f n) μ := fun n => by
    by_cases hlt : x < (n : ℝ)
    · have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
      have hcont : Continuous (f n) := by
        have heq : f n = fun u => (χ (n : ZMod m) * (ArithmeticFunction.vonMangoldt n : ℂ)) *
            (((n : ℝ) ^ (-(σ + u)) * (1 - (x / (n : ℝ)) ^ a) : ℝ) : ℂ) := by
          funext u; simp [f, hlt]
        rw [heq]
        refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
        refine (Continuous.rpow continuous_const (by fun_prop) fun _ => Or.inl hnpos.ne').mul continuous_const
      exact hcont.aestronglyMeasurable
    · have heq : f n = fun _ => 0 := by funext u; simp [f, hlt]
      rw [heq]; exact aestronglyMeasurable_const
  have hf_lintegral : ∀ n : ℕ,
      ∫⁻ u, ‖f n u‖ₑ ∂μ ≤ ENNReal.ofReal (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) := fun n => by
    by_cases hlt : x < (n : ℝ)
    · have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
      have hlogn : 1 < Real.log (n : ℝ) := by
        have h1 : Real.exp 1 < 4 := by
          have := Real.exp_one_lt_d9; linarith
        have h2 : Real.exp 1 < (n : ℝ) := by linarith
        simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h2
      have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
      have hfac_nn : 0 ≤ 1 - (x / (n : ℝ)) ^ a := by
        have hr : x / (n : ℝ) < 1 := (div_lt_one hnpos).mpr hlt
        linarith [Real.rpow_le_one (by positivity) hr.le ha.le]
      have hfac_le : 1 - (x / (n : ℝ)) ^ a ≤ 1 := by
        linarith [Real.rpow_nonneg (show 0 ≤ x / (n : ℝ) by positivity) a]
      have hpt : ∀ u : ℝ, ‖f n u‖ ≤
          (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) * Real.exp (-Real.log (n : ℝ) * u) := fun u => by
        rw [show f n u = (χ (n : ZMod m) * (ArithmeticFunction.vonMangoldt n : ℂ)) *
            (((n : ℝ) ^ (-(σ + u)) * (1 - (x / (n : ℝ)) ^ a) : ℝ) : ℂ) by simp [f, hlt]]
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hnpos.le _) hfac_nn)]
        have hpow : (n : ℝ) ^ (-(σ + u)) = (n : ℝ) ^ (-σ) * Real.exp (-Real.log (n : ℝ) * u) := by
          rw [show -(σ + u) = (-σ) + (-u) by ring, Real.rpow_add hnpos]
          congr 1
          rw [Real.rpow_def_of_pos hnpos]
          congr 1; ring
        rw [hpow, Real.rpow_neg hnpos.le]
        have h1 : ‖χ (n : ZMod m)‖ * ArithmeticFunction.vonMangoldt n ≤ ArithmeticFunction.vonMangoldt n :=
          mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (norm_char_le_one χ n)
        have h3 : ‖χ (n : ZMod m)‖ * ArithmeticFunction.vonMangoldt n *
            (((n : ℝ) ^ σ)⁻¹ * Real.exp (-Real.log (n : ℝ) * u) * (1 - (x / (n : ℝ)) ^ a)) ≤
            ArithmeticFunction.vonMangoldt n * (((n : ℝ) ^ σ)⁻¹ * Real.exp (-Real.log (n : ℝ) * u)) :=
          mul_le_mul h1 (mul_le_of_le_one_right (by positivity) hfac_le) (by positivity)
            ArithmeticFunction.vonMangoldt_nonneg
        simpa [div_eq_mul_inv, mul_assoc] using h3
      have hint_dom : Integrable (fun u : ℝ =>
          (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) * Real.exp (-Real.log (n : ℝ) * u)) μ :=
        (integrableOn_exp_neg_mul_Ioi hlogn_pos).const_mul _
      calc ∫⁻ u, ‖f n u‖ₑ ∂μ
          ≤ ∫⁻ u, ENNReal.ofReal ((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) *
              Real.exp (-Real.log (n : ℝ) * u)) ∂μ :=
            lintegral_mono fun u => by
              rw [← ofReal_norm_eq_enorm]; exact ENNReal.ofReal_le_ofReal (hpt u)
        _ = ENNReal.ofReal (∫ u, (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) *
              Real.exp (-Real.log (n : ℝ) * u) ∂μ) :=
            (ofReal_integral_eq_lintegral_ofReal hint_dom (ae_of_all _ fun u => by positivity)).symm
        _ = ENNReal.ofReal ((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) * (1 / Real.log (n : ℝ))) := by
            rw [integral_const_mul, integral_exp_neg_mul_Ioi hlogn_pos]
        _ ≤ ENNReal.ofReal (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hinv : 1 / Real.log (n : ℝ) ≤ 1 := (div_le_one hlogn_pos).mpr hlogn.le
            exact mul_le_of_le_one_right (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)) hinv
    · have heq : f n = fun _ => 0 := by funext u; simp [f, hlt]
      rw [heq]; simp
  have hsum_top : (∑' n : ℕ, ∫⁻ u, ‖f n u‖ₑ ∂μ) ≠ ⊤ := by
    obtain ⟨hsum_vm, _⟩ := tsum_vonMangoldt_div_rpow_le (show 1 < σ by linarith)
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hf_lintegral)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)) hsum_vm]
    exact ENNReal.ofReal_ne_top
  have hterm_int : ∀ n : ℕ, ∫ u, f n u ∂μ = LSeries.term (bLambda χ x a) (σ : ℂ) n := fun n => by
    by_cases hlt : x < (n : ℝ)
    · have hnpos_r : (0 : ℝ) < (n : ℝ) := by linarith
      have hn0 : n ≠ 0 := by intro h; subst h; simp at hnpos_r
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
      have hrew : f n = fun u =>
          ((χ (n : ZMod m) * (ArithmeticFunction.vonMangoldt n : ℂ)) *
            (((n : ℝ) ^ (-σ) * (1 - (x / (n : ℝ)) ^ a) : ℝ) : ℂ)) *
            (Real.exp (-Real.log (n : ℝ) * u) : ℂ) := by
        funext u
        simp only [f, if_pos hlt]
        have hpow : (n : ℝ) ^ (-(σ + u)) = (n : ℝ) ^ (-σ) * Real.exp (-Real.log (n : ℝ) * u) := by
          rw [show -(σ + u) = (-σ) + (-u) by ring, Real.rpow_add hnpos_r]
          congr 1
          rw [Real.rpow_def_of_pos hnpos_r]
          congr 1; ring
        rw [hpow]
        push_cast; ring
      have hint_exp : ∫ u, (Real.exp (-Real.log (n : ℝ) * u) : ℂ) ∂μ = ((1 / Real.log (n : ℝ) : ℝ) : ℂ) := by
        have h := Complex.ofRealCLM.integral_comp_comm (integrableOn_exp_neg_mul_Ioi hlogn_pos)
        rw [integral_exp_neg_mul_Ioi hlogn_pos] at h
        exact h
      rw [hrew, integral_const_mul, hint_exp, LSeries.term_of_ne_zero hn0, bLambda, if_pos hlt]
      have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hnpos_r.le]
      rw [hcpow, Real.rpow_neg hnpos_r.le]
      have hnsig : (((n : ℝ) ^ σ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.rpow_pos_of_pos hnpos_r σ).ne'
      have hlogc : (Real.log (n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hlogn_pos.ne'
      push_cast
      field_simp [hnsig, hlogc]
    · have heq : f n = fun _ => 0 := by funext u; simp [f, hlt]
      rw [heq, integral_zero]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [LSeries.term]
      · rw [LSeries.term_of_ne_zero hn0, bLambda, if_neg hlt, zero_div]
  calc F_Lambda χ x a (σ : ℂ)
      = ∫ u in Set.Ioi (0 : ℝ), ∑' n : ℕ, f n u := setIntegral_congr_fun measurableSet_Ioi hcongr
    _ = ∑' n : ℕ, ∫ u, f n u ∂μ := MeasureTheory.integral_tsum hf_meas hsum_top
    _ = ∑' n : ℕ, LSeries.term (bLambda χ x a) (σ : ℂ) n := tsum_congr hterm_int
    _ = LSeries (bLambda χ x a) (σ : ℂ) := rfl

lemma F_Lambda_eq_LSeries_bLambda (hZL : ZeroLineProp) {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hprim : χ.IsPrimitive) (hne : χ ≠ 1)
    {x a : ℝ} (hx : 4 ≤ x) (ha : 0 < a) {s : ℂ} (hs : 1 < s.re) :
    F_Lambda χ x a s = LSeries (bLambda χ x a) s := by
  let U : Set ℂ := {z : ℂ | 1 < z.re}
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUconv : Convex ℝ U := by
    intro u hu v hv a b ha0 hb0 hab
    change 1 < (a • u + b • v).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hu' : 1 < u.re := hu
    have hv' : 1 < v.re := hv
    rcases ha0.eq_or_lt with rfl | ha' <;> nlinarith
  have hF_an : AnalyticOnNhd ℂ (F_Lambda χ x a) U :=
    ((differentiableOn_F_Lambda hZL χ hprim hne hx ha).mono fun z hz => by
      change 1 / 2 < z.re; linarith [show 1 < z.re from hz]).analyticOnNhd hUopen
  have hL_an : AnalyticOnNhd ℂ (LSeries (bLambda χ x a)) U :=
    (differentiableOn_LSeries_bLambda χ hx ha).analyticOnNhd hUopen
  have hfreq : ∃ᶠ z in 𝓝[≠] (4 : ℂ), F_Lambda χ x a z = LSeries (bLambda χ x a) z := by
    rw [Filter.frequently_iff]
    intro V hV
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hV
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := half_pos hε
    let z : ℂ := ((4 + δ : ℝ) : ℂ)
    refine ⟨z, hball ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hsub : z - (4 : ℂ) = (δ : ℂ) := by dsimp [z]; push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg hδ.le]
      dsimp [δ]; linarith
    · intro hz4
      have := congrArg Complex.re hz4
      simp [z] at this
      linarith
    · exact F_Lambda_eq_LSeries_bLambda_real hZL χ hprim hne hx ha (by linarith)
  exact hF_an.eqOn_of_preconnected_of_frequently_eq hL_an hUconv.isPreconnected
    (by change 1 < (4 : ℂ).re; norm_num) hfreq hs

lemma F_main_eq_LSeries_bPrime (hZL : ZeroLineProp) {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hprim : χ.IsPrimitive) (hne : χ ≠ 1)
    {x a : ℝ} (hx : 4 ≤ x) (ha : 0 < a) {s : ℂ} (hs : 1 < s.re) :
    F_main χ x a s = LSeries (bPrime χ x a) s := by
  unfold F_main
  rw [F_Lambda_eq_LSeries_bLambda hZL χ hprim hne hx ha hs,
    LSeries_bPrime_eq_bLambda_sub_primePowSeries χ hx ha hs]

/-! ### Explicit norm bound on `F_Lambda` and `F_main` at `s = σ + t * I` -/

private lemma norm_H_explicit_at_shift_le (hZL : ZeroLineProp) {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hprim : χ.IsPrimitive) (hne : χ ≠ 1)
    {x a σ t : ℝ} (hx : 4 ≤ x) (ha : 0 < a) (hσ1 : 1 / 2 < σ)
    (hs0 : 1 < 1 / 2 + Real.sqrt ((σ - 1 / 2) * (σ - 1 / 2 + a))) {u : ℝ} (hu : 0 ≤ u) :
    let d : ℝ := σ - 1 / 2
    let B : ℝ := Real.sqrt (d * (d + a))
    let s0 : ℝ := 1 / 2 + B
    let C : ℝ := a / (2 * B)
    let U : ℝ := 1 / (s0 - 1) + 2 * (s0 - 1) / (Real.exp 1 * s0)
    ‖H_explicit χ x a (((σ : ℂ) + (t : ℂ) * I) + (u : ℂ))‖ ≤
      Real.exp (-Real.log x * u) *
        (x ^ (-d) *
          (C * Real.log (m : ℝ) +
            C * (Real.log ((s0 + 1) / (2 * Real.pi)) + 1 / (3 * s0 ^ 2) + 2 * U) +
            C * Real.log (1 + |t| / (s0 + 1)) +
            x ^ (-1 / 2 : ℝ) * (a / (σ * (σ + a)) + Real.log (1 + a / σ) / 2))) := by
  intro d B s0 C U
  have hxpos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hd_pos : 0 < d := by dsimp [d]; linarith
  have hB_pos : 0 < B := Real.sqrt_pos.mpr (by positivity)
  have hB_sq : B ^ 2 = d * (d + a) := Real.sq_sqrt (by positivity)
  have hσ_pos : 0 < σ := by linarith
  have hm3 : 3 ≤ m := three_le_of_isPrimitive_ne_one hprim hne
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let s : ℂ := (σ : ℂ) + (t : ℂ) * I
  let su : ℂ := s + (u : ℂ)
  -- Part 1: Trivial zeros sum
  have htriv_bound : ‖∑' k : ℕ, explicitKernel x a (dirichletTrivialZero χ k) su‖ ≤
      Real.exp (-Real.log x * u) * (x ^ (-σ) * (a / (σ * (σ + a)) + Real.log (1 + a / σ) / 2)) := by
    have hterm_k : ∀ k : ℕ, ‖explicitKernel x a (dirichletTrivialZero χ k) su‖ ≤
        Real.exp (-Real.log x * u) * x ^ (-σ) *
          (a / ((σ + 2 * (k : ℝ)) * (σ + 2 * (k : ℝ) + a))) := fun k => by
      have htr : (dirichletTrivialZero χ k).re ≤ -(2 * (k : ℝ)) := dirichletTrivialZero_re_le χ k
      unfold explicitKernel
      rw [norm_div, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real,
        Real.norm_of_nonneg ha.le]
      have hexp_re : ((dirichletTrivialZero χ k - su) * (Real.log x : ℂ)).re =
          ((dirichletTrivialZero χ k).re - σ - u) * Real.log x := by
        simp only [su, s, Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]; ring
      rw [hexp_re]
      have hexp_le : Real.exp (((dirichletTrivialZero χ k).re - σ - u) * Real.log x) ≤
          Real.exp (-Real.log x * u) * x ^ (-σ) := by
        rw [Real.rpow_def_of_pos hxpos, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
      have hd1 : σ + 2 * (k : ℝ) ≤ ‖su - dirichletTrivialZero χ k‖ := by
        have hre : σ + 2 * (k : ℝ) ≤ (su - dirichletTrivialZero χ k).re := by
          simp [su, s]; linarith
        exact hre.trans (Complex.re_le_norm _)
      have hd2 : σ + 2 * (k : ℝ) + a ≤ ‖su - dirichletTrivialZero χ k + (a : ℂ)‖ := by
        have hre : σ + 2 * (k : ℝ) + a ≤ (su - dirichletTrivialZero χ k + (a : ℂ)).re := by
          simp [su, s]; linarith
        exact hre.trans (Complex.re_le_norm _)
      have hden : (σ + 2 * (k : ℝ)) * (σ + 2 * (k : ℝ) + a) ≤
          ‖su - dirichletTrivialZero χ k‖ * ‖su - dirichletTrivialZero χ k + (a : ℂ)‖ :=
        mul_le_mul hd1 hd2 (by positivity) (norm_nonneg _)
      have hdiv : Real.exp (((dirichletTrivialZero χ k).re - σ - u) * Real.log x) * a /
          (‖su - dirichletTrivialZero χ k‖ * ‖su - dirichletTrivialZero χ k + (a : ℂ)‖) ≤
          (Real.exp (-Real.log x * u) * x ^ (-σ)) * a /
            ((σ + 2 * (k : ℝ)) * (σ + 2 * (k : ℝ) + a)) := by
        have hnum := mul_le_mul_of_nonneg_right hexp_le ha.le
        exact (div_le_div_of_nonneg_right hnum (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
      exact hdiv.trans_eq (by ring)
    obtain ⟨htail_sum, htail_le⟩ := tsum_trivial_zero_tail_le hσ_pos ha
    have hdom_sum : Summable (fun k : ℕ =>
        Real.exp (-Real.log x * u) * x ^ (-σ) *
          (a / ((σ + 2 * (k : ℝ)) * (σ + 2 * (k : ℝ) + a)))) := by
      rw [← summable_nat_add_iff 1]
      exact htail_sum.mul_left _
    have hnorm_sum : Summable (fun k : ℕ => ‖explicitKernel x a (dirichletTrivialZero χ k) su‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_k hdom_sum
    calc ‖∑' k : ℕ, explicitKernel x a (dirichletTrivialZero χ k) su‖
        ≤ ∑' k : ℕ, ‖explicitKernel x a (dirichletTrivialZero χ k) su‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k : ℕ, Real.exp (-Real.log x * u) * x ^ (-σ) *
            (a / ((σ + 2 * (k : ℝ)) * (σ + 2 * (k : ℝ) + a))) :=
          hnorm_sum.tsum_le_tsum hterm_k hdom_sum
      _ = Real.exp (-Real.log x * u) * x ^ (-σ) * (a / (σ * (σ + a))) +
          ∑' k : ℕ, Real.exp (-Real.log x * u) * x ^ (-σ) *
            (a / ((σ + 2 * ((k + 1 : ℕ) : ℝ)) * (σ + 2 * ((k + 1 : ℕ) : ℝ) + a))) := by
          rw [hdom_sum.tsum_eq_zero_add]; simp
      _ = Real.exp (-Real.log x * u) * x ^ (-σ) * (a / (σ * (σ + a))) +
          Real.exp (-Real.log x * u) * x ^ (-σ) *
            ∑' k : ℕ, a / ((σ + 2 * ((k + 1 : ℕ) : ℝ)) * (σ + 2 * ((k + 1 : ℕ) : ℝ) + a)) := by
          rw [tsum_mul_left]
      _ ≤ Real.exp (-Real.log x * u) * x ^ (-σ) * (a / (σ * (σ + a))) +
          Real.exp (-Real.log x * u) * x ^ (-σ) * (Real.log (1 + a / σ) / 2) := by
          gcongr
      _ = Real.exp (-Real.log x * u) * (x ^ (-σ) * (a / (σ * (σ + a)) + Real.log (1 + a / σ) / 2)) := by
          ring
  -- Part 2: Critical zeros sum via AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity
  have hHad := Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity
    hZL m hm3 χ hprim B t hB_pos
  dsimp only at hHad
  have hZ_sum : Summable (fun γ : ℝ => (zeroMult χ γ : ℝ) * B / (B ^ 2 + (t - γ) ^ 2)) := by
    refine hHad.2.2.1.congr fun γ => ?_
    simp only [zeroMult, critPt, add_zero]
  have hZ_eq : (∑' γ : ℝ, (zeroMult χ γ : ℝ) * B / (B ^ 2 + (t - γ) ^ 2)) =
      (deriv χ.LFunction (((s0 : ℝ) : ℂ) + (t : ℂ) * I) /
          χ.LFunction (((s0 : ℝ) : ℂ) + (t : ℂ) * I)).re +
        Real.log ((m : ℝ) / Real.pi) / 2 +
        (deriv Complex.Gamma (((((s0 : ℝ) : ℂ) + (t : ℂ) * I) +
            (if χ (-1 : ZMod m) = 1 then (0 : ℂ) else 1)) / 2) /
          Complex.Gamma (((((s0 : ℝ) : ℂ) + (t : ℂ) * I) +
            (if χ (-1 : ZMod m) = 1 then (0 : ℂ) else 1)) / 2)).re / 2 := by
    have h1 := hHad.2.2.2
    have heq_s : ((1 / 2 + B : ℝ) : ℂ) + (t : ℂ) * I = ((s0 : ℝ) : ℂ) + (t : ℂ) * I := rfl
    rw [heq_s] at h1
    convert h1 using 1
    refine tsum_congr fun γ => ?_
    simp only [zeroMult, critPt, add_zero]
  have hcrit_term : ∀ γ : ℝ,
      ‖(zeroMult χ γ : ℂ) * explicitKernel x a (critPt γ) su‖ ≤
        (Real.exp (-Real.log x * u) * x ^ (-d) * (a / B)) *
          ((zeroMult χ γ : ℝ) * B / (B ^ 2 + (t - γ) ^ 2)) := fun γ => by
    rw [norm_mul, Complex.norm_natCast]
    unfold explicitKernel
    rw [norm_div, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real,
      Real.norm_of_nonneg ha.le]
    have hexp_re : ((critPt γ - su) * (Real.log x : ℂ)).re = (-d - u) * Real.log x := by
      simp only [critPt, su, s, d, Complex.mul_re, Complex.sub_re, Complex.add_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_zero, add_zero]; ring
    rw [hexp_re]
    have hexp_eq : Real.exp ((-d - u) * Real.log x) = Real.exp (-Real.log x * u) * x ^ (-d) := by
      rw [Real.rpow_def_of_pos hxpos, ← Real.exp_add]; congr 1; ring
    rw [hexp_eq]
    have hden_ge : B ^ 2 + (t - γ) ^ 2 ≤ ‖su - critPt γ‖ * ‖su - critPt γ + (a : ℂ)‖ := by
      have hsq1 : d ^ 2 + (t - γ) ^ 2 ≤ ‖su - critPt γ‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hre : (su - critPt γ).re = d + u := by simp [su, s, critPt, d]; ring
        have him : (su - critPt γ).im = t - γ := by simp [su, s, critPt]
        rw [hre, him]; nlinarith
      have hsq2 : (d + a) ^ 2 + (t - γ) ^ 2 ≤ ‖su - critPt γ + (a : ℂ)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hre : (su - critPt γ + (a : ℂ)).re = d + u + a := by simp [su, s, critPt, d]; ring
        have him : (su - critPt γ + (a : ℂ)).im = t - γ := by simp [su, s, critPt]
        rw [hre, him]; nlinarith
      have hsq_prod : (B ^ 2 + (t - γ) ^ 2) ^ 2 ≤
          (‖su - critPt γ‖ * ‖su - critPt γ + (a : ℂ)‖) ^ 2 := by
        have hmul := mul_le_mul hsq1 hsq2 (by positivity) (sq_nonneg _)
        have halg : (B ^ 2 + (t - γ) ^ 2) ^ 2 ≤ (d ^ 2 + (t - γ) ^ 2) * ((d + a) ^ 2 + (t - γ) ^ 2) := by
          rw [hB_sq]
          nlinarith [sq_nonneg (a * (t - γ))]
        calc (B ^ 2 + (t - γ) ^ 2) ^ 2
            ≤ (d ^ 2 + (t - γ) ^ 2) * ((d + a) ^ 2 + (t - γ) ^ 2) := halg
          _ ≤ ‖su - critPt γ‖ ^ 2 * ‖su - critPt γ + (a : ℂ)‖ ^ 2 := hmul
          _ = (‖su - critPt γ‖ * ‖su - critPt γ + (a : ℂ)‖) ^ 2 := (mul_pow _ _ 2).symm
      exact le_of_sq_le_sq hsq_prod (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hdiv : Real.exp (-Real.log x * u) * x ^ (-d) * a /
        (‖su - critPt γ‖ * ‖su - critPt γ + (a : ℂ)‖) ≤
        Real.exp (-Real.log x * u) * x ^ (-d) * a / (B ^ 2 + (t - γ) ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    refine (mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)).trans_eq ?_
    field_simp [hB_pos.ne']
  have hcrit_norm_sum : Summable (fun γ : ℝ =>
      ‖(zeroMult χ γ : ℂ) * explicitKernel x a (critPt γ) su‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hcrit_term (hZ_sum.mul_left _)
  have hL_bd : (deriv χ.LFunction (((s0 : ℝ) : ℂ) + (t : ℂ) * I) /
      χ.LFunction (((s0 : ℝ) : ℂ) + (t : ℂ) * I)).re ≤ U :=
    re_logDeriv_LFunction_le_U χ hs0 (t := t)
  have hdig_bd : (deriv Complex.Gamma (((((s0 : ℝ) : ℂ) + (t : ℂ) * I) +
          (if χ (-1 : ZMod m) = 1 then (0 : ℂ) else 1)) / 2) /
        Complex.Gamma (((((s0 : ℝ) : ℂ) + (t : ℂ) * I) +
          (if χ (-1 : ZMod m) = 1 then (0 : ℂ) else 1)) / 2)).re - Real.log Real.pi ≤
      Real.log ((s0 + 1) / (2 * Real.pi)) + 1 / (3 * s0 ^ 2) + Real.log (1 + |t| / (s0 + 1)) := by
    let aχ : ℝ := if χ (-1 : ZMod m) = 1 then 0 else 1
    have ha0 : 0 ≤ aχ := by dsimp [aχ]; split_ifs <;> norm_num
    have ha1 : aχ ≤ 1 := by dsimp [aχ]; split_ifs <;> norm_num
    have hz_eq : ((((s0 : ℝ) : ℂ) + (t : ℂ) * I) +
        (if χ (-1 : ZMod m) = 1 then (0 : ℂ) else 1)) / 2 =
        (((s0 + aχ) / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I := by
      dsimp only [aχ]; split_ifs <;> (push_cast; ring)
    rw [hz_eq]
    exact digamma_shift_bound hs0 ha0 ha1
  have h2Z : 2 * (∑' γ : ℝ, (zeroMult χ γ : ℝ) * B / (B ^ 2 + (t - γ) ^ 2)) ≤
      Real.log (m : ℝ) +
        (Real.log ((s0 + 1) / (2 * Real.pi)) + 1 / (3 * s0 ^ 2) + 2 * U) +
        Real.log (1 + |t| / (s0 + 1)) := by
    rw [hZ_eq, Real.log_div hmpos.ne' Real.pi_ne_zero]
    linarith only [hL_bd, hdig_bd]
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hcrit_bound : ‖∑' γ : ℝ, (zeroMult χ γ : ℂ) * explicitKernel x a (critPt γ) su‖ ≤
      Real.exp (-Real.log x * u) *
        (x ^ (-d) *
          (C * Real.log (m : ℝ) +
            C * (Real.log ((s0 + 1) / (2 * Real.pi)) + 1 / (3 * s0 ^ 2) + 2 * U) +
            C * Real.log (1 + |t| / (s0 + 1)))) := by
    calc ‖∑' γ : ℝ, (zeroMult χ γ : ℂ) * explicitKernel x a (critPt γ) su‖
        ≤ ∑' γ : ℝ, ‖(zeroMult χ γ : ℂ) * explicitKernel x a (critPt γ) su‖ :=
          norm_tsum_le_tsum_norm hcrit_norm_sum
      _ ≤ ∑' γ : ℝ, (Real.exp (-Real.log x * u) * x ^ (-d) * (a / B)) *
            ((zeroMult χ γ : ℝ) * B / (B ^ 2 + (t - γ) ^ 2)) :=
          hcrit_norm_sum.tsum_le_tsum hcrit_term (hZ_sum.mul_left _)
      _ = (Real.exp (-Real.log x * u) * x ^ (-d) * C) *
            (2 * ∑' γ : ℝ, (zeroMult χ γ : ℝ) * B / (B ^ 2 + (t - γ) ^ 2)) := by
          rw [tsum_mul_left]; dsimp [C]; ring
      _ ≤ (Real.exp (-Real.log x * u) * x ^ (-d) * C) *
            (Real.log (m : ℝ) +
              (Real.log ((s0 + 1) / (2 * Real.pi)) + 1 / (3 * s0 ^ 2) + 2 * U) +
              Real.log (1 + |t| / (s0 + 1))) :=
          mul_le_mul_of_nonneg_left h2Z (by positivity)
      _ = _ := by ring
  -- Combine trivial and critical bounds using x^(-σ) = x^(-d) * x^(-1/2)
  have hxσ : x ^ (-σ) = x ^ (-d) * x ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_add hxpos]; congr 1; dsimp [d]; ring
  unfold H_explicit
  calc ‖-(∑' k : ℕ, explicitKernel x a (dirichletTrivialZero χ k) su) -
          ∑' γ : ℝ, (zeroMult χ γ : ℂ) * explicitKernel x a (critPt γ) su‖
      ≤ ‖-(∑' k : ℕ, explicitKernel x a (dirichletTrivialZero χ k) su)‖ +
          ‖∑' γ : ℝ, (zeroMult χ γ : ℂ) * explicitKernel x a (critPt γ) su‖ :=
        norm_sub_le _ _
    _ = ‖∑' k : ℕ, explicitKernel x a (dirichletTrivialZero χ k) su‖ +
          ‖∑' γ : ℝ, (zeroMult χ γ : ℂ) * explicitKernel x a (critPt γ) su‖ := by
        rw [norm_neg]
    _ ≤ Real.exp (-Real.log x * u) * (x ^ (-σ) * (a / (σ * (σ + a)) + Real.log (1 + a / σ) / 2)) +
          Real.exp (-Real.log x * u) *
            (x ^ (-d) *
              (C * Real.log (m : ℝ) +
                C * (Real.log ((s0 + 1) / (2 * Real.pi)) + 1 / (3 * s0 ^ 2) + 2 * U) +
                C * Real.log (1 + |t| / (s0 + 1)))) := by
        exact add_le_add htriv_bound hcrit_bound
    _ = _ := by rw [hxσ]; ring

theorem norm_F_main_le (hZL : ZeroLineProp) {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hprim : χ.IsPrimitive) (hne : χ ≠ 1)
    {x a σ t : ℝ} (hx : 4 ≤ x) (ha : 0 < a) (hσ1 : 1 / 2 < σ)
    (hs0 : 1 < 1 / 2 + Real.sqrt ((σ - 1 / 2) * (σ - 1 / 2 + a))) :
    let d := σ - 1 / 2
    let B := Real.sqrt (d * (d + a))
    let s0 := 1 / 2 + B
    let C := a / (2 * B)
    let K : ℕ := ⌈Real.log x / Real.log 2⌉₊
    let U := 1 / (s0 - 1) + 2 * (s0 - 1) / (Real.exp 1 * s0)
    let E :=
      (∑ j ∈ Finset.Icc 2 K, Real.log 4 *
        (((j : ℝ) * σ) / ((j : ℝ) * σ - 1)) * x ^ (1 / (j : ℝ) - 1 / 2)) +
      x ^ (-1 / 2 : ℝ) *
        ((Real.log 2) / (1 - (2 : ℝ) ^ (-σ)) * (1 + 2 / ((K : ℝ) * σ - 1)) +
        a / (σ * (σ + a)) + Real.log (1 + a / σ) / 2)
    let D := C * (Real.log ((s0 + 1) / (2 * Real.pi)) + 1 / (3 * s0 ^ 2) + 2 * U) + E
    ‖F_main χ x a ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      x ^ (-d) / Real.log x * (C * Real.log (m : ℝ) + D + C * Real.log (1 + |t| / (s0 + 1))) := by
  intro d B s0 C K U E D
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  let s : ℂ := (σ : ℂ) + (t : ℂ) * I
  let M_H : ℝ := x ^ (-d) *
    (C * Real.log (m : ℝ) +
      C * (Real.log ((s0 + 1) / (2 * Real.pi)) + 1 / (3 * s0 ^ 2) + 2 * U) +
      C * Real.log (1 + |t| / (s0 + 1)) +
      x ^ (-1 / 2 : ℝ) * (a / (σ * (σ + a)) + Real.log (1 + a / σ) / 2))
  have hFL_bound : ‖F_Lambda χ x a s‖ ≤ M_H / Real.log x := by
    have hdiff_H := differentiableOn_H_explicit hZL χ hprim hne hx ha
    have hcont : ContinuousOn (fun u : ℝ => H_explicit χ x a (s + (u : ℂ))) (Set.Ioi (0 : ℝ)) := by
      refine hdiff_H.continuousOn.comp
        (continuous_const.add Complex.continuous_ofReal).continuousOn ?_
      intro u hu
      change 1 / 2 < (s + (u : ℂ)).re
      simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      linarith [Set.mem_Ioi.mp hu]
    have hdom_int : IntegrableOn (fun u : ℝ => Real.exp (-Real.log x * u) * M_H) (Set.Ioi (0 : ℝ)) :=
      (integrableOn_exp_neg_mul_Ioi hlogx).mul_const M_H
    have hH_int : IntegrableOn (fun u : ℝ => H_explicit χ x a (s + (u : ℂ))) (Set.Ioi (0 : ℝ)) := by
      refine hdom_int.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with u hu
      exact norm_H_explicit_at_shift_le hZL χ hprim hne hx ha hσ1 hs0 (le_of_lt hu)
    calc ‖F_Lambda χ x a s‖
        ≤ ∫ u in Set.Ioi (0 : ℝ), ‖H_explicit χ x a (s + (u : ℂ))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u in Set.Ioi (0 : ℝ), Real.exp (-Real.log x * u) * M_H := by
          refine integral_mono_ae hH_int.norm hdom_int ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          exact norm_H_explicit_at_shift_le hZL χ hprim hne hx ha hσ1 hs0 (le_of_lt hu)
      _ = (∫ u in Set.Ioi (0 : ℝ), Real.exp (-Real.log x * u)) * M_H :=
          integral_mul_const _ _
      _ = M_H / Real.log x := by
          rw [integral_exp_neg_mul_Ioi hlogx]; ring
  have hPP_bound := norm_primePowSeries_le χ (t := t) hx ha hσ1
  dsimp only at hPP_bound
  unfold F_main
  calc ‖F_Lambda χ x a s - primePowSeries χ x a s‖
      ≤ ‖F_Lambda χ x a s‖ + ‖primePowSeries χ x a s‖ := norm_sub_le _ _
    _ ≤ M_H / Real.log x +
        x ^ (-d) / Real.log x *
          ((∑ j ∈ Finset.Icc 2 K,
              Real.log 4 * (((j : ℝ) * σ) / ((j : ℝ) * σ - 1)) * x ^ (1 / (j : ℝ) - 1 / 2)) +
            x ^ (-1 / 2 : ℝ) *
              ((Real.log 2) / (1 - (2 : ℝ) ^ (-σ)) * (1 + 2 / ((K : ℝ) * σ - 1)))) := by
        exact add_le_add hFL_bound hPP_bound
    _ = x ^ (-d) / Real.log x * (C * Real.log (m : ℝ) + D + C * Real.log (1 + |t| / (s0 + 1))) := by
        dsimp only [M_H, D, E]; ring

end Conjectures.Goldbach.AlcSmoothedPrimeSeries
