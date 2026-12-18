import Mathlib
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Conjectures.PaperProblems.PrimitiveLLineSimpleGain.PrimeSum

noncomputable section

open Complex Real Filter MeasureTheory Set
open scoped Topology BigOperators Classical

namespace Conjectures.PaperProblems.PrimitiveLLineSimpleGain.QuarticMellin

/-! ### 1. Quartic-decay critical-line kernel psi and its exact L2 mass -/

/-- Critical-line weight psi(u) = 3 / ((1 + u^2)(4 + u^2)). -/
def psi (u : ℝ) : ℝ :=
  3 / ((1 + u ^ 2) * (4 + u ^ 2))

lemma psi_pos (u : ℝ) : 0 < psi u := by
  unfold psi; positivity

lemma psi_nonneg (u : ℝ) : 0 ≤ psi u := (psi_pos u).le

lemma psi_even (u : ℝ) : psi (-u) = psi u := by
  unfold psi; ring

lemma psi_continuous : Continuous psi := by
  unfold psi
  have hden : Continuous (fun u : ℝ => (1 + u ^ 2) * (4 + u ^ 2)) := by fun_prop
  refine continuous_const.div hden fun u => ?_
  have h1 : (0 : ℝ) < 1 + u ^ 2 := by nlinarith [sq_nonneg u]
  have h2 : (0 : ℝ) < 4 + u ^ 2 := by nlinarith [sq_nonneg u]
  exact (mul_pos h1 h2).ne'

lemma psi_le_three_div_fourth (u : ℝ) : psi u ≤ 3 / (1 + u ^ 2) ^ 2 := by
  unfold psi
  have h1 : 0 < (1 + u ^ 2) ^ 2 := by positivity
  have h2 : (1 + u ^ 2) ^ 2 ≤ (1 + u ^ 2) * (4 + u ^ 2) := by nlinarith [sq_nonneg u]
  exact div_le_div_of_nonneg_left (by norm_num) h1 h2

lemma psi_le_const_div_fourth (t y : ℝ) :
    psi (t - y) ≤ 48 * (2 + |t|) ^ 4 / (2 + |y|) ^ 4 := by
  have h1 : 2 + |y| ≤ (2 + |t|) * (1 + |t - y|) := by
    have htri : |y| ≤ |t| + |t - y| := by
      have h := abs_add_le t (y - t)
      have heq : t + (y - t) = y := by ring
      rw [heq, abs_sub_comm] at h
      exact h
    nlinarith [abs_nonneg t, abs_nonneg (t - y)]
  have h2 : (1 + |t - y|) ^ 2 ≤ 2 * (1 + (t - y) ^ 2) := by
    have hsq : |t - y| ^ 2 = (t - y) ^ 2 := sq_abs _
    have hnn : 0 ≤ (|t - y| - 1) ^ 2 := sq_nonneg _
    nlinarith
  have h4 : (2 + |y|) ^ 4 ≤ 16 * (2 + |t|) ^ 4 * (1 + (t - y) ^ 2) ^ 2 := by
    have hp1 : (2 + |y|) ^ 4 ≤ ((2 + |t|) * (1 + |t - y|)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) h1 4
    have hp2 : (1 + |t - y|) ^ 4 ≤ (2 * (1 + (t - y) ^ 2)) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h2 2
      linarith [show ((1 + |t - y|) ^ 2) ^ 2 = (1 + |t - y|) ^ 4 by ring]
    have h16 : (2 * (1 + (t - y) ^ 2)) ^ 2 = 4 * (1 + (t - y) ^ 2) ^ 2 := by ring
    have hmul : ((2 + |t|) * (1 + |t - y|)) ^ 4 = (2 + |t|) ^ 4 * (1 + |t - y|) ^ 4 := by ring
    have hstep : (2 + |t|) ^ 4 * (1 + |t - y|) ^ 4 ≤ (2 + |t|) ^ 4 * (4 * (1 + (t - y) ^ 2) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith [pow_nonneg (by positivity : 0 ≤ (2 + |t|)) 4, sq_nonneg (1 + (t - y) ^ 2)]
  refine (psi_le_three_div_fourth (t - y)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma arctan_le_self_of_nonneg {y : ℝ} (hy : 0 ≤ y) : Real.arctan y ≤ y := by
  let g : ℝ → ℝ := fun u => u - Real.arctan u
  have hd : ∀ t : ℝ, HasDerivAt g (1 - 1 / (1 + t ^ 2)) t := fun t =>
    (hasDerivAt_id' t).sub (Real.hasDerivAt_arctan t)
  have hnn : ∀ t : ℝ, 0 ≤ 1 - 1 / (1 + t ^ 2) := fun t => by
    have h1 : (1 : ℝ) ≤ 1 + t ^ 2 := by nlinarith
    have hinv : 1 / (1 + t ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr h1
    linarith
  have hmono := monotoneOn_of_deriv_nonneg (f := g) (convex_Icc 0 y)
    (continuous_id.sub Real.continuous_arctan).continuousOn
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    (fun t _ => by rw [(hd t).deriv]; exact hnn t)
  have h0y := hmono (Set.left_mem_Icc.mpr hy) (Set.right_mem_Icc.mpr hy) hy
  dsimp [g] at h0y
  rw [Real.arctan_zero, sub_zero] at h0y
  linarith

private def psiSqAntideriv (u : ℝ) : ℝ :=
  -(1 / 6 : ℝ) * Real.arctan u + (19 / 48 : ℝ) * Real.arctan (u / 2) +
    (1 / 2 : ℝ) * u / (1 + u ^ 2) + (1 / 8 : ℝ) * u / (4 + u ^ 2)

private lemma hasDerivAt_psiSqAntideriv (u : ℝ) :
    HasDerivAt psiSqAntideriv ((psi u) ^ 2) u := by
  have hd1 : HasDerivAt (fun x : ℝ => -(1 / 6 : ℝ) * Real.arctan x)
      (-(1 / 6 : ℝ) * (1 / (1 + u ^ 2))) u :=
    (Real.hasDerivAt_arctan u).const_mul _
  have hd2 : HasDerivAt (fun x : ℝ => (19 / 48 : ℝ) * Real.arctan (x / 2))
      ((19 / 48 : ℝ) * ((1 / (1 + (u / 2) ^ 2)) * (1 / 2 : ℝ))) u := by
    have hdiv : HasDerivAt (fun x : ℝ => x / 2) (1 / 2 : ℝ) u := by
      simpa only [one_div] using (hasDerivAt_id' u).div_const (2 : ℝ)
    exact ((Real.hasDerivAt_arctan (u / 2)).comp u hdiv).const_mul _
  have h1ne : 1 + u ^ 2 ≠ 0 := by positivity
  have h4ne : 4 + u ^ 2 ≠ 0 := by positivity
  have hd3 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x / (1 + x ^ 2))
      (((1 / 2 : ℝ) * (1 + u ^ 2) - (1 / 2 : ℝ) * u * (2 * u)) / (1 + u ^ 2) ^ 2) u := by
    have hnum : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x) (1 / 2 : ℝ) u := by
      simpa only [mul_one] using (hasDerivAt_id' u).const_mul (1 / 2 : ℝ)
    have hden : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * u) u := by
      have := (hasDerivAt_pow 2 u).const_add (1 : ℝ)
      simpa using this
    exact hnum.div hden h1ne
  have hd4 : HasDerivAt (fun x : ℝ => (1 / 8 : ℝ) * x / (4 + x ^ 2))
      (((1 / 8 : ℝ) * (4 + u ^ 2) - (1 / 8 : ℝ) * u * (2 * u)) / (4 + u ^ 2) ^ 2) u := by
    have hnum : HasDerivAt (fun x : ℝ => (1 / 8 : ℝ) * x) (1 / 8 : ℝ) u := by
      simpa only [mul_one] using (hasDerivAt_id' u).const_mul (1 / 8 : ℝ)
    have hden : HasDerivAt (fun x : ℝ => 4 + x ^ 2) (2 * u) u := by
      have := (hasDerivAt_pow 2 u).const_add (4 : ℝ)
      simpa using this
    exact hnum.div hden h4ne
  have hsum := ((hd1.add hd2).add hd3).add hd4
  convert hsum using 1
  · rfl
  · unfold psi
    have hhalf : 1 + (u / 2) ^ 2 ≠ 0 := by positivity
    field_simp [h1ne, h4ne, hhalf]
    ring

private lemma psiSqAntideriv_neg (u : ℝ) : psiSqAntideriv (-u) = -psiSqAntideriv u := by
  unfold psiSqAntideriv
  rw [Real.arctan_neg, neg_div, Real.arctan_neg]
  ring

/-- Exact L2 lower bound: integral_{-M}^{M} psi(u)^2 du >= 11*pi/48 - 2/M for M > 0. -/
theorem integral_psi_sq_ge {M : ℝ} (hM : 0 < M) :
    11 * Real.pi / 48 - 2 / M ≤ ∫ u in (-M)..M, (psi u) ^ 2 := by
  have hint : IntervalIntegrable (fun u : ℝ => (psi u) ^ 2) volume (-M) M :=
    (psi_continuous.pow 2).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hasDerivAt_psiSqAntideriv u) hint
  rw [hftc, psiSqAntideriv_neg, sub_neg_eq_add]
  have ha1 : Real.arctan M ≤ Real.pi / 2 := (Real.arctan_lt_pi_div_two M).le
  have ha2 : Real.pi / 2 - 2 / M ≤ Real.arctan (M / 2) := by
    have hpos : 0 < M / 2 := by positivity
    have hinv := Real.arctan_inv_of_pos hpos
    have hle := arctan_le_self_of_nonneg (inv_nonneg.mpr hpos.le)
    have heq : (M / 2)⁻¹ = 2 / M := by field_simp [hM.ne']
    linarith
  have hterm3 : 0 ≤ (1 / 2 : ℝ) * M / (1 + M ^ 2) := by positivity
  have hterm4 : 0 ≤ (1 / 8 : ℝ) * M / (4 + M ^ 2) := by positivity
  have hFM : 11 * Real.pi / 96 - 1 / M ≤ psiSqAntideriv M := by
    unfold psiSqAntideriv
    have hinvM : 0 ≤ 1 / M := by positivity
    linarith [show 19 / 48 * (2 / M) = 19 / 24 * (1 / M) by ring]
  have h2 : 11 * Real.pi / 48 - 2 / M = 2 * (11 * Real.pi / 96 - 1 / M) := by ring
  linarith

/-! ### 2. Complex quartic kernel and residue fractions -/

/-- Meromorphic quartic kernel K_t(s) = 3 / (((s - 1/2 - it)^2 - 1)((s - 1/2 - it)^2 - 4)). -/
def quarticKernel (t : ℝ) (s : ℂ) : ℂ :=
  3 / (((s - (1 / 2 : ℂ) - (t : ℂ) * I) ^ 2 - 1) * ((s - (1 / 2 : ℂ) - (t : ℂ) * I) ^ 2 - 4))

/-- Unshifted quartic kernel K0(z) = 3 / ((z^2 - 1)(z^2 - 4)). -/
def quarticBase (z : ℂ) : ℂ :=
  3 / ((z ^ 2 - 1) * (z ^ 2 - 4))

lemma quarticKernel_eq_base (t : ℝ) (s : ℂ) :
    quarticKernel t s = quarticBase (s - (1 / 2 : ℂ) - (t : ℂ) * I) := rfl

lemma quarticKernel_on_half (t γ : ℝ) :
    quarticKernel t ((1 / 2 : ℂ) + (γ : ℂ) * I) = (psi (t - γ) : ℂ) := by
  unfold quarticKernel psi
  have hz : ((1 / 2 : ℂ) + (γ : ℂ) * I - (1 / 2 : ℂ) - (t : ℂ) * I) ^ 2 =
      -(((t - γ) ^ 2 : ℝ) : ℂ) := by
    push_cast
    calc
      ((1 / 2 : ℂ) + (γ : ℂ) * I - (1 / 2 : ℂ) - (t : ℂ) * I) ^ 2
        = ((γ : ℂ) - (t : ℂ)) ^ 2 * I ^ 2 := by ring
      _ = -((t : ℂ) - (γ : ℂ)) ^ 2 := by rw [Complex.I_sq]; ring
  rw [hz]
  push_cast
  congr 1
  ring

lemma quarticBase_residue_fractions {z : ℂ} (h1 : z ≠ 1) (hm1 : z ≠ -1)
    (h2 : z ≠ 2) (hm2 : z ≠ -2) :
    quarticBase z =
      (1 / 4 : ℂ) * (z - 2)⁻¹ - (1 / 4 : ℂ) * (z + 2)⁻¹ -
      (1 / 2 : ℂ) * (z - 1)⁻¹ + (1 / 2 : ℂ) * (z + 1)⁻¹ := by
  unfold quarticBase
  have ha : z - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hb : z + 1 ≠ 0 := by intro h; exact hm1 (eq_neg_of_add_eq_zero_left h)
  have hc : z - 2 ≠ 0 := sub_ne_zero.mpr h2
  have hd : z + 2 ≠ 0 := by intro h; exact hm2 (eq_neg_of_add_eq_zero_left h)
  have h1sq : z ^ 2 - 1 = (z - 1) * (z + 1) := by ring
  have h2sq : z ^ 2 - 4 = (z - 2) * (z + 2) := by ring
  rw [h1sq, h2sq]
  field_simp [ha, hb, hc, hd]
  ring

lemma quarticBase_analyticAt {z : ℂ} (h1 : z ≠ 1) (hm1 : z ≠ -1)
    (h2 : z ≠ 2) (hm2 : z ≠ -2) : AnalyticAt ℂ quarticBase z := by
  let U : Set ℂ := {(1 : ℂ), (-1 : ℂ), (2 : ℂ), (-2 : ℂ)}ᶜ
  have hopen : IsOpen U := (Set.toFinite _).isClosed.isOpen_compl
  have hmem : z ∈ U := by
    simp only [U, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h1, hm1, h2, hm2⟩
  have hdiff : DifferentiableOn ℂ quarticBase U := fun w hw => by
    simp only [U, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
    have h1sq : w ^ 2 - 1 ≠ 0 := by
      rw [show w ^ 2 - 1 = (w - 1) * (w + 1) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr hw.1) (fun h => hw.2.1 (eq_neg_of_add_eq_zero_left h))
    have h2sq : w ^ 2 - 4 ≠ 0 := by
      rw [show w ^ 2 - 4 = (w - 2) * (w + 2) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr hw.2.2.1) (fun h => hw.2.2.2 (eq_neg_of_add_eq_zero_left h))
    have hd : DifferentiableAt ℂ quarticBase w := by
      unfold quarticBase
      exact (differentiableAt_const (3 : ℂ)).div
        (((differentiableAt_id.pow 2).sub (differentiableAt_const 1)).mul
          ((differentiableAt_id.pow 2).sub (differentiableAt_const 4)))
        (mul_ne_zero h1sq h2sq)
    exact hd.differentiableWithinAt
  exact hdiff.analyticAt (hopen.mem_nhds hmem)

lemma quarticKernel_analyticAt {t : ℝ} {s : ℂ}
    (h1 : s ≠ (3 / 2 : ℂ) + (t : ℂ) * I) (hm1 : s ≠ -(1 / 2 : ℂ) + (t : ℂ) * I)
    (h2 : s ≠ (5 / 2 : ℂ) + (t : ℂ) * I) (hm2 : s ≠ -(3 / 2 : ℂ) + (t : ℂ) * I) :
    AnalyticAt ℂ (quarticKernel t) s := by
  let U : Set ℂ := {(3 / 2 : ℂ) + (t : ℂ) * I, -(1 / 2 : ℂ) + (t : ℂ) * I,
    (5 / 2 : ℂ) + (t : ℂ) * I, -(3 / 2 : ℂ) + (t : ℂ) * I}ᶜ
  have hopen : IsOpen U := (Set.toFinite _).isClosed.isOpen_compl
  have hmem : s ∈ U := by
    simp only [U, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h1, hm1, h2, hm2⟩
  have hdiff : DifferentiableOn ℂ (quarticKernel t) U := fun w hw => by
    simp only [U, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
    have hb : DifferentiableAt ℂ quarticBase (w - (1 / 2 : ℂ) - (t : ℂ) * I) :=
      (quarticBase_analyticAt
        (fun h => hw.1 (by linear_combination h))
        (fun h => hw.2.1 (by linear_combination h))
        (fun h => hw.2.2.1 (by linear_combination h))
        (fun h => hw.2.2.2 (by linear_combination h))).differentiableAt
    have hsh : DifferentiableAt ℂ (fun z : ℂ => z - (1 / 2 : ℂ) - (t : ℂ) * I) w :=
      (differentiableAt_id.sub (differentiableAt_const _)).sub (differentiableAt_const _)
    exact (hb.comp w hsh).differentiableWithinAt
  exact hdiff.analyticAt (hopen.mem_nhds hmem)

lemma quarticBase_denom_factor (z : ℂ) :
    (z ^ 2 - 1) * (z ^ 2 - 4) = (z - 1) * (z + 1) * (z - 2) * (z + 2) := by ring

lemma norm_quarticBase_le_inv_im_pow4 {z : ℂ} (him : z.im ≠ 0) :
    ‖quarticBase z‖ ≤ 3 / |z.im| ^ 4 := by
  unfold quarticBase
  rw [quarticBase_denom_factor, norm_div, Complex.norm_ofNat, norm_mul, norm_mul, norm_mul]
  have ha : |z.im| ≤ ‖z - 1‖ := by simpa using Complex.abs_im_le_norm (z - 1)
  have hb : |z.im| ≤ ‖z + 1‖ := by simpa using Complex.abs_im_le_norm (z + 1)
  have hc : |z.im| ≤ ‖z - 2‖ := by simpa using Complex.abs_im_le_norm (z - 2)
  have hd : |z.im| ≤ ‖z + 2‖ := by simpa using Complex.abs_im_le_norm (z + 2)
  have himp : 0 < |z.im| := abs_pos.mpr him
  have hprod : |z.im| ^ 4 ≤ ‖z - 1‖ * ‖z + 1‖ * ‖z - 2‖ * ‖z + 2‖ := by
    have h1 := mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _)
    have h2 := mul_le_mul hc hd (abs_nonneg _) (norm_nonneg _)
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith [show |z.im| * |z.im| * (|z.im| * |z.im|) = |z.im| ^ 4 by ring]
  exact div_le_div_of_nonneg_left (by norm_num) (pow_pos himp 4) hprod

lemma norm_quarticBase_le_of_dist_re {z : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h1 : δ ≤ |z.re - 1|) (hm1 : δ ≤ |z.re + 1|)
    (h2 : δ ≤ |z.re - 2|) (hm2 : δ ≤ |z.re + 2|) :
    ‖quarticBase z‖ ≤ 3 / (δ ^ 2 + z.im ^ 2) ^ 2 := by
  unfold quarticBase
  rw [quarticBase_denom_factor, norm_div, Complex.norm_ofNat, norm_mul, norm_mul, norm_mul]
  have hsq : ∀ a : ℝ, δ ≤ |z.re - a| → Real.sqrt (δ ^ 2 + z.im ^ 2) ≤ ‖z - (a : ℂ)‖ := by
    intro a ha
    rw [Real.sqrt_le_iff]
    refine ⟨norm_nonneg _, ?_⟩
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
    have hre2 : δ ^ 2 ≤ (z.re - a) ^ 2 := by
      have := pow_le_pow_left₀ hδ.le ha 2
      rwa [sq_abs] at this
    nlinarith
  have ha : Real.sqrt (δ ^ 2 + z.im ^ 2) ≤ ‖z - 1‖ := by simpa using hsq 1 h1
  have hb : Real.sqrt (δ ^ 2 + z.im ^ 2) ≤ ‖z + 1‖ := by
    simpa [sub_neg_eq_add] using hsq (-1) (by simpa [sub_neg_eq_add] using hm1)
  have hc : Real.sqrt (δ ^ 2 + z.im ^ 2) ≤ ‖z - 2‖ := by simpa using hsq 2 h2
  have hd : Real.sqrt (δ ^ 2 + z.im ^ 2) ≤ ‖z + 2‖ := by
    simpa [sub_neg_eq_add] using hsq (-2) (by simpa [sub_neg_eq_add] using hm2)
  have hs0 : 0 ≤ Real.sqrt (δ ^ 2 + z.im ^ 2) := Real.sqrt_nonneg _
  have hprod : (δ ^ 2 + z.im ^ 2) ^ 2 ≤ ‖z - 1‖ * ‖z + 1‖ * ‖z - 2‖ * ‖z + 2‖ := by
    have p1 := mul_le_mul ha hb hs0 (norm_nonneg _)
    have p2 := mul_le_mul hc hd hs0 (norm_nonneg _)
    have p3 := mul_le_mul p1 p2 (by positivity) (by positivity)
    have hss : Real.sqrt (δ ^ 2 + z.im ^ 2) * Real.sqrt (δ ^ 2 + z.im ^ 2) = δ ^ 2 + z.im ^ 2 :=
      Real.mul_self_sqrt (by positivity)
    have hpow : (Real.sqrt (δ ^ 2 + z.im ^ 2) * Real.sqrt (δ ^ 2 + z.im ^ 2)) *
        (Real.sqrt (δ ^ 2 + z.im ^ 2) * Real.sqrt (δ ^ 2 + z.im ^ 2)) = (δ ^ 2 + z.im ^ 2) ^ 2 := by
      rw [hss]; ring
    linarith [show ‖z - 1‖ * ‖z + 1‖ * (‖z - 2‖ * ‖z + 2‖) = ‖z - 1‖ * ‖z + 1‖ * ‖z - 2‖ * ‖z + 2‖ by ring]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hprod

lemma norm_quarticBase_on_three_fourths (u : ℝ) :
    ‖quarticBase ((3 / 4 : ℂ) + (u : ℂ) * I)‖ ≤ 3 / ((1 / 4 : ℝ) ^ 2 + u ^ 2) ^ 2 := by
  have hre : ((3 / 4 : ℂ) + (u : ℂ) * I).re = 3 / 4 := by simp
  have him : ((3 / 4 : ℂ) + (u : ℂ) * I).im = u := by simp
  have hb := norm_quarticBase_le_of_dist_re (z := (3 / 4 : ℂ) + (u : ℂ) * I) (δ := 1 / 4)
    (by norm_num)
    (by rw [hre]; norm_num) (by rw [hre]; norm_num)
    (by rw [hre]; norm_num) (by rw [hre]; norm_num)
  rwa [him] at hb

lemma norm_quarticKernel_on_five_fourths (t u : ℝ) :
    ‖quarticKernel t (GoldbachR581.verticalPoint (5 / 4) u)‖ ≤
      3 / ((1 / 4 : ℝ) ^ 2 + (u - t) ^ 2) ^ 2 := by
  have heq : GoldbachR581.verticalPoint (5 / 4) u - (1 / 2 : ℂ) - (t : ℂ) * I =
      (3 / 4 : ℂ) + ((u - t : ℝ) : ℂ) * I := by
    unfold GoldbachR581.verticalPoint; push_cast; ring
  rw [quarticKernel_eq_base, heq]
  exact norm_quarticBase_on_three_fourths (u - t)

lemma norm_quarticKernel_on_left_line (t : ℝ) {m : ℕ} (hm : 2 ≤ m) (u : ℝ) :
    ‖quarticKernel t (GoldbachR581.verticalPoint (-((m : ℝ) + 1 / 2)) u)‖ ≤
      3 / (((m : ℝ) - 1) ^ 2 + (u - t) ^ 2) ^ 2 := by
  let z : ℂ := GoldbachR581.verticalPoint (-((m : ℝ) + 1 / 2)) u - (1 / 2 : ℂ) - (t : ℂ) * I
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hre : z.re = -((m : ℝ) + 1) := by
    dsimp [z, GoldbachR581.verticalPoint]; simp; ring
  have him : z.im = u - t := by
    dsimp [z, GoldbachR581.verticalPoint]; simp
  have hb := norm_quarticBase_le_of_dist_re (z := z) (δ := (m : ℝ) - 1)
    (by linarith)
    (by rw [hre, abs_of_nonpos (by linarith)]; linarith)
    (by rw [hre, abs_of_nonpos (by linarith)]; linarith)
    (by rw [hre, abs_of_nonpos (by linarith)]; linarith)
    (by rw [hre, abs_of_nonpos (by linarith)]; linarith)
  rw [quarticKernel_eq_base]; rwa [him] at hb

lemma norm_quarticKernel_in_strip (t : ℝ) {s : ℂ} (hs : s.re ∈ Set.Ioo (0 : ℝ) 1) :
    ‖quarticKernel t s‖ ≤ 192 * (2 + |t|) ^ 4 / (2 + |s.im|) ^ 4 := by
  let z : ℂ := s - (1 / 2 : ℂ) - (t : ℂ) * I
  have hzre : z.re = s.re - 1 / 2 := by dsimp [z]; simp
  have hzim : z.im = s.im - t := by dsimp [z]; simp
  have hb := norm_quarticBase_le_of_dist_re (z := z) (δ := 1 / 2)
    (by norm_num)
    (by rw [hzre, abs_of_nonpos (by linarith [hs.2])]; linarith [hs.2])
    (by rw [hzre, abs_of_nonneg (by linarith [hs.1])]; linarith [hs.1])
    (by rw [hzre, abs_of_nonpos (by linarith [hs.2])]; linarith [hs.2])
    (by rw [hzre, abs_of_nonneg (by linarith [hs.1])]; linarith [hs.1])
  rw [hzim] at hb
  have hstep : 3 / ((1 / 2 : ℝ) ^ 2 + (s.im - t) ^ 2) ^ 2 ≤ 192 * (2 + |t|) ^ 4 / (2 + |s.im|) ^ 4 := by
    have htri : 2 + |s.im| ≤ (2 + |t|) * (1 + |s.im - t|) := by
      have ha : |s.im| ≤ |t| + |s.im - t| := by
        have h := abs_add_le t (s.im - t)
        have heq : t + (s.im - t) = s.im := by ring
        rwa [heq] at h
      nlinarith [abs_nonneg t, abs_nonneg (s.im - t)]
    have hq : (1 + |s.im - t|) ^ 2 ≤ 8 * ((1 / 2 : ℝ) ^ 2 + (s.im - t) ^ 2) := by
      have hsq : |s.im - t| ^ 2 = (s.im - t) ^ 2 := sq_abs _
      nlinarith [sq_nonneg (|s.im - t| - 1 / 2)]
    have hp1 : (2 + |s.im|) ^ 4 ≤ ((2 + |t|) * (1 + |s.im - t|)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) htri 4
    have hp2 : (1 + |s.im - t|) ^ 4 ≤ 64 * ((1 / 2 : ℝ) ^ 2 + (s.im - t) ^ 2) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hq 2
      have ha : ((1 + |s.im - t|) ^ 2) ^ 2 = (1 + |s.im - t|) ^ 4 := by ring
      have hb' : (8 * ((1 / 2 : ℝ) ^ 2 + (s.im - t) ^ 2)) ^ 2 =
          64 * ((1 / 2 : ℝ) ^ 2 + (s.im - t) ^ 2) ^ 2 := by ring
      linarith
    have hmul : ((2 + |t|) * (1 + |s.im - t|)) ^ 4 = (2 + |t|) ^ 4 * (1 + |s.im - t|) ^ 4 := by ring
    have hstep' : (2 + |t|) ^ 4 * (1 + |s.im - t|) ^ 4 ≤
        (2 + |t|) ^ 4 * (64 * ((1 / 2 : ℝ) ^ 2 + (s.im - t) ^ 2) ^ 2) :=
      mul_le_mul_of_nonneg_left hp2 (pow_nonneg (by positivity) 4)
    have hp4 : (2 + |s.im|) ^ 4 ≤ 64 * (2 + |t|) ^ 4 * ((1 / 2 : ℝ) ^ 2 + (s.im - t) ^ 2) ^ 2 := by
      linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact hb.trans hstep

/-! ### 3. Principal parts and analyticity helpers -/

lemma analyticAt_cpow_const {y : ℝ} (hy : 0 < y) (w : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => (y : ℂ) ^ z) w := by
  have heq : (fun z : ℂ => (y : ℂ) ^ z) = fun z : ℂ => Complex.exp (Complex.log (y : ℂ) * z) := by
    ext z; exact Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hy.ne') z
  rw [heq]
  exact (analyticAt_const.mul analyticAt_id).cexp

lemma quarticBase_principal_part_neg_one :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h (-1) ∧
      quarticBase =ᶠ[𝓝[≠] (-1 : ℂ)] fun z => (1 / 2 : ℂ) * (z - (-1 : ℂ))⁻¹ + h z := by
  let h : ℂ → ℂ := fun z =>
    (1 / 4 : ℂ) * (z - 2)⁻¹ - (1 / 4 : ℂ) * (z + 2)⁻¹ - (1 / 2 : ℂ) * (z - 1)⁻¹
  have hh : AnalyticAt ℂ h (-1) := by
    have h1 : ((-1 : ℂ) - 2) ≠ 0 := by norm_num
    have h2 : ((-1 : ℂ) + 2) ≠ 0 := by norm_num
    have h3 : ((-1 : ℂ) - 1) ≠ 0 := by norm_num
    exact ((analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).inv h1)).sub
      (analyticAt_const.mul ((analyticAt_id.add analyticAt_const).inv h2))).sub
      (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).inv h3))
  refine ⟨h, hh, ?_⟩
  have hopen : IsOpen ({(1 : ℂ), (2 : ℂ), (-2 : ℂ)}ᶜ : Set ℂ) :=
    (Set.toFinite _).isClosed.isOpen_compl
  have hmem : (-1 : ℂ) ∈ ({(1 : ℂ), (2 : ℂ), (-2 : ℂ)}ᶜ : Set ℂ) := by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨?_, ?_, ?_⟩ <;> norm_num
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hmem), self_mem_nhdsWithin] with z hz hne
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
  rw [quarticBase_residue_fractions hz.1 hne hz.2.1 hz.2.2]
  dsimp [h]; rw [sub_neg_eq_add]; ring

lemma quarticBase_principal_part_neg_two :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h (-2) ∧
      quarticBase =ᶠ[𝓝[≠] (-2 : ℂ)] fun z => -(1 / 4 : ℂ) * (z - (-2 : ℂ))⁻¹ + h z := by
  let h : ℂ → ℂ := fun z =>
    (1 / 4 : ℂ) * (z - 2)⁻¹ - (1 / 2 : ℂ) * (z - 1)⁻¹ + (1 / 2 : ℂ) * (z + 1)⁻¹
  have hh : AnalyticAt ℂ h (-2) := by
    have h1 : ((-2 : ℂ) - 2) ≠ 0 := by norm_num
    have h2 : ((-2 : ℂ) - 1) ≠ 0 := by norm_num
    have h3 : ((-2 : ℂ) + 1) ≠ 0 := by norm_num
    exact ((analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).inv h1)).sub
      (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).inv h2))).add
      (analyticAt_const.mul ((analyticAt_id.add analyticAt_const).inv h3))
  refine ⟨h, hh, ?_⟩
  have hopen : IsOpen ({(1 : ℂ), (-1 : ℂ), (2 : ℂ)}ᶜ : Set ℂ) :=
    (Set.toFinite _).isClosed.isOpen_compl
  have hmem : (-2 : ℂ) ∈ ({(1 : ℂ), (-1 : ℂ), (2 : ℂ)}ᶜ : Set ℂ) := by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨?_, ?_, ?_⟩ <;> norm_num
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hmem), self_mem_nhdsWithin] with z hz hne
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
  rw [quarticBase_residue_fractions hz.1 hz.2.1 hz.2.2 hne]
  dsimp [h]; rw [sub_neg_eq_add]; ring

lemma quarticBase_principal_part_pos_one :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      quarticBase =ᶠ[𝓝[≠] (1 : ℂ)] fun z => -(1 / 2 : ℂ) * (z - (1 : ℂ))⁻¹ + h z := by
  let h : ℂ → ℂ := fun z =>
    (1 / 4 : ℂ) * (z - 2)⁻¹ - (1 / 4 : ℂ) * (z + 2)⁻¹ + (1 / 2 : ℂ) * (z + 1)⁻¹
  have hh : AnalyticAt ℂ h 1 := by
    have h1 : ((1 : ℂ) - 2) ≠ 0 := by norm_num
    have h2 : ((1 : ℂ) + 2) ≠ 0 := by norm_num
    have h3 : ((1 : ℂ) + 1) ≠ 0 := by norm_num
    exact ((analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).inv h1)).sub
      (analyticAt_const.mul ((analyticAt_id.add analyticAt_const).inv h2))).add
      (analyticAt_const.mul ((analyticAt_id.add analyticAt_const).inv h3))
  refine ⟨h, hh, ?_⟩
  have hopen : IsOpen ({(-1 : ℂ), (2 : ℂ), (-2 : ℂ)}ᶜ : Set ℂ) :=
    (Set.toFinite _).isClosed.isOpen_compl
  have hmem : (1 : ℂ) ∈ ({(-1 : ℂ), (2 : ℂ), (-2 : ℂ)}ᶜ : Set ℂ) := by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨?_, ?_, ?_⟩ <;> norm_num
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hmem), self_mem_nhdsWithin] with z hz hne
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
  rw [quarticBase_residue_fractions hne hz.1 hz.2.1 hz.2.2]
  dsimp [h]; ring

lemma quarticBase_principal_part_pos_two :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 2 ∧
      quarticBase =ᶠ[𝓝[≠] (2 : ℂ)] fun z => (1 / 4 : ℂ) * (z - (2 : ℂ))⁻¹ + h z := by
  let h : ℂ → ℂ := fun z =>
    -(1 / 4 : ℂ) * (z + 2)⁻¹ - (1 / 2 : ℂ) * (z - 1)⁻¹ + (1 / 2 : ℂ) * (z + 1)⁻¹
  have hh : AnalyticAt ℂ h 2 := by
    have h1 : ((2 : ℂ) + 2) ≠ 0 := by norm_num
    have h2 : ((2 : ℂ) - 1) ≠ 0 := by norm_num
    have h3 : ((2 : ℂ) + 1) ≠ 0 := by norm_num
    exact ((analyticAt_const.mul ((analyticAt_id.add analyticAt_const).inv h1)).sub
      (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).inv h2))).add
      (analyticAt_const.mul ((analyticAt_id.add analyticAt_const).inv h3))
  refine ⟨h, hh, ?_⟩
  have hopen : IsOpen ({(1 : ℂ), (-1 : ℂ), (-2 : ℂ)}ᶜ : Set ℂ) :=
    (Set.toFinite _).isClosed.isOpen_compl
  have hmem : (2 : ℂ) ∈ ({(1 : ℂ), (-1 : ℂ), (-2 : ℂ)}ᶜ : Set ℂ) := by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨?_, ?_, ?_⟩ <;> norm_num
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hmem), self_mem_nhdsWithin] with z hz hne
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
  rw [quarticBase_residue_fractions hz.1 hz.2.1 hne hz.2.2]
  dsimp [h]; ring

lemma mul_simple_pole_principal_part {g f : ℂ → ℂ} {w c : ℂ}
    (hg : AnalyticAt ℂ g w)
    (hf : ∃ h : ℂ → ℂ, AnalyticAt ℂ h w ∧ f =ᶠ[𝓝[≠] w] fun z => c * (z - w)⁻¹ + h z) :
    ∃ h' : ℂ → ℂ, AnalyticAt ℂ h' w ∧
      (fun z => g z * f z) =ᶠ[𝓝[≠] w] fun z => (g w * c) * (z - w)⁻¹ + h' z := by
  obtain ⟨h, hh, hfeq⟩ := hf
  have hdiff : AnalyticAt ℂ (fun z => g z - g w) w := hg.sub analyticAt_const
  have h1 : (1 : ℕ) ≤ analyticOrderAt (fun z => g z - g w) w :=
    Order.one_le_iff_ne_zero.mpr (hdiff.analyticOrderAt_ne_zero.mpr (sub_self _))
  obtain ⟨u, hu, hue⟩ := (natCast_le_analyticOrderAt hdiff).mp h1
  refine ⟨fun z => c * u z + g z * h z, (analyticAt_const.mul hu).add (hg.mul hh), ?_⟩
  filter_upwards [hfeq, hue.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hfz huz hzw
  have hne : z - w ≠ 0 := sub_ne_zero.mpr hzw
  have hgz : g z = g w + (z - w) * u z := by
    have : g z - g w = (z - w) * u z := by simpa only [pow_one, smul_eq_mul] using huz
    linear_combination this
  rw [hfz, mul_add]
  have hterm : g z * (c * (z - w)⁻¹) = (g w * c) * (z - w)⁻¹ + c * u z := by
    rw [hgz]; field_simp [hne]
  rw [hterm, add_assoc]

/-! ### 4. Exact Mellin inversion of quarticBase on Re(z) = 3/4 -/

lemma integrable_inv_sq_add_const_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : ℝ => ((c ^ 2 + u ^ 2) ^ 2)⁻¹) := by
  have hbase : Integrable (fun u : ℝ => (c ^ 2)⁻¹ * (1 + (u / c) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_div hc.ne').const_mul (c ^ 2)⁻¹
  refine (hbase.const_mul (c ^ 2)⁻¹).mono' ?_ ?_
  · have hden : Continuous (fun u : ℝ => (c ^ 2 + u ^ 2) ^ 2) := by fun_prop
    exact (hden.inv₀ (fun u => by positivity)).aestronglyMeasurable
  · filter_upwards with u
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : c ^ 2 * (1 + (u / c) ^ 2) = c ^ 2 + u ^ 2 := by field_simp [hc.ne']
    have h2 : (c ^ 2)⁻¹ * ((c ^ 2)⁻¹ * (1 + (u / c) ^ 2)⁻¹) = (c ^ 2 * (c ^ 2 + u ^ 2))⁻¹ := by
      rw [← h1]; field_simp [hc.ne']
    rw [h2]
    refine inv_anti₀ (by positivity) ?_
    nlinarith [sq_nonneg u, sq_nonneg c]

private lemma integrable_quarticBase_three_fourths (y : ℝ) (hy : 0 < y) :
    Integrable (fun u : ℝ => (y : ℂ) ^ ((3 / 4 : ℂ) + (u : ℂ) * I) *
      quarticBase ((3 / 4 : ℂ) + (u : ℂ) * I)) := by
  have hcont : Continuous (fun u : ℝ => (y : ℂ) ^ ((3 / 4 : ℂ) + (u : ℂ) * I) *
      quarticBase ((3 / 4 : ℂ) + (u : ℂ) * I)) := by
    refine Continuous.mul ?_ ?_
    · have hc : Continuous (fun u : ℝ => Complex.exp (Complex.log (y : ℂ) * ((3 / 4 : ℂ) + (u : ℂ) * I))) := by
        fun_prop
      exact hc.congr fun u => (Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hy.ne') _).symm
    · exact continuous_iff_continuousAt.mpr fun u => by
        have hana : AnalyticAt ℂ quarticBase ((3 / 4 : ℂ) + (u : ℂ) * I) :=
          quarticBase_analyticAt
            (fun h => by have := congrArg Complex.re h; simp at this; norm_num at this)
            (fun h => by have := congrArg Complex.re h; simp at this; norm_num at this)
            (fun h => by have := congrArg Complex.re h; simp at this; norm_num at this)
            (fun h => by have := congrArg Complex.re h; simp at this; norm_num at this)
        exact hana.continuousAt.comp (f := fun v : ℝ => (3 / 4 : ℂ) + (v : ℂ) * I)
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
  refine ((integrable_inv_sq_add_const_sq (c := 1 / 4) (by norm_num)).const_mul (3 * y ^ (3 / 4 : ℝ))).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards with u
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
  simp only [add_re, div_ofNat_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, Complex.re_ofNat]
  have hb := norm_quarticBase_on_three_fourths u
  have hmul := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hy.le (3 / 4 : ℝ))
  calc
    y ^ (3 / 4 : ℝ) * ‖quarticBase ((3 / 4 : ℂ) + (u : ℂ) * I)‖
      ≤ y ^ (3 / 4 : ℝ) * (3 / ((1 / 4 : ℝ) ^ 2 + u ^ 2) ^ 2) := hmul
    _ = 3 * y ^ (3 / 4 : ℝ) * (((1 / 4 : ℝ) ^ 2 + u ^ 2) ^ 2)⁻¹ := by ring

private lemma rect_quarticBase_left {y : ℝ} (hy : 0 < y) {n : ℕ} (hn : 3 ≤ n) :
    GoldbachR581.rectangleIntegral (fun z : ℂ => (y : ℂ) ^ z * quarticBase z)
      (-(n : ℝ)) (3 / 4) (-(n : ℝ)) (n : ℝ) =
      (↑(2 * Real.pi) : ℂ) * I *
        (((1 / 2 : ℝ) * y⁻¹ - (1 / 4 : ℝ) * (y ^ 2)⁻¹ : ℝ) : ℂ) := by
  let f : ℂ → ℂ := fun z => (y : ℂ) ^ z * quarticBase z
  let P : Finset ℂ := {(-1 : ℂ), (-2 : ℂ)}
  let res : ℂ → ℂ := fun w => if w = -1 then (1 / 2 : ℂ) * (y : ℂ) ^ (-1 : ℂ)
    else -(1 / 4 : ℂ) * (y : ℂ) ^ (-2 : ℂ)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hsum := GoldbachR581.rectangleIntegral_eq_sum_residues (f := f) (a := -(n : ℝ)) (b := 3 / 4)
    (c := -(n : ℝ)) (d := (n : ℝ)) (by linarith) (by linarith) P res
    (fun w hw => by
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> rw [Complex.mem_reProdIm] <;>
        simp only [Set.mem_Ioo, Complex.neg_re, Complex.one_re, Complex.re_ofNat,
          Complex.neg_im, Complex.one_im, Complex.im_ofNat, neg_zero] <;>
        exact ⟨⟨by linarith, by norm_num⟩, ⟨by linarith, by linarith⟩⟩)
    (fun z hz hnp => by
      rw [Complex.mem_reProdIm] at hz
      simp only [P, Finset.mem_insert, Finset.mem_singleton, not_or] at hnp
      exact (analyticAt_cpow_const hy z).mul (quarticBase_analyticAt
        (fun he => by have := congrArg Complex.re he; simp at this; linarith [hz.1.2])
        hnp.1
        (fun he => by have := congrArg Complex.re he; simp at this; linarith [hz.1.2])
        hnp.2))
    (fun w hw => by
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · obtain ⟨h', hh', heq'⟩ := mul_simple_pole_principal_part (analyticAt_cpow_const hy (-1))
          quarticBase_principal_part_neg_one
        refine ⟨h', hh', heq'.mono fun z hz => ?_⟩
        simp only [f, res, ite_true] at hz ⊢; rw [hz]; ring
      · have hne : (-2 : ℂ) ≠ -1 := by norm_num
        obtain ⟨h', hh', heq'⟩ := mul_simple_pole_principal_part (analyticAt_cpow_const hy (-2))
          quarticBase_principal_part_neg_two
        refine ⟨h', hh', heq'.mono fun z hz => ?_⟩
        simp only [f, res, hne, ite_false] at hz ⊢; rw [hz]; ring)
  rw [hsum]
  congr 1
  have hne : (-1 : ℂ) ≠ -2 := by norm_num
  rw [Finset.sum_pair hne]
  simp only [res, ite_true, hne.symm, ite_false]
  have h1 : (y : ℂ) ^ (-1 : ℂ) = ((y⁻¹ : ℝ) : ℂ) := by
    rw [Complex.cpow_neg_one, Complex.ofReal_inv]
  have h2 : (y : ℂ) ^ (-2 : ℂ) = (((y ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [show (-2 : ℂ) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast, zpow_neg,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, Complex.ofReal_inv, Complex.ofReal_pow]
  rw [h1, h2]; push_cast; ring

private lemma quarticBase_left_hor_tendsto {y : ℝ} (hy : 1 ≤ y) (s : ℕ → ℝ)
    (hs : ∀ n, 3 ≤ n → |s n| = (n : ℝ)) :
    Tendsto (fun n : ℕ => ∫ σ in (-(n : ℝ))..(3 / 4 : ℝ),
      (y : ℂ) ^ (GoldbachR581.verticalPoint σ (s n)) *
        quarticBase (GoldbachR581.verticalPoint σ (s n))) atTop (𝓝 0) := by
  have hy0 : 0 < y := by linarith
  have hlim : Tendsto (fun n : ℕ => (y ^ (3 / 4 : ℝ) * 3) * (2 / (n : ℝ) ^ 3)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (2 : ℝ) / (n : ℝ) ^ 3) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    simpa only [mul_zero] using h1.const_mul (y ^ (3 / 4 : ℝ) * 3)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : -(n : ℝ) ≤ 3 / 4 := by linarith
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(n : ℝ)) (b := 3 / 4)
    (C := y ^ (3 / 4 : ℝ) * (3 / (n : ℝ) ^ 4))
    (f := fun σ => (y : ℂ) ^ (GoldbachR581.verticalPoint σ (s n)) *
      quarticBase (GoldbachR581.verticalPoint σ (s n)))
    (fun σ hσ => by
      rw [Set.uIoc_of_le hle] at hσ
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0, GoldbachR581.verticalPoint_re]
      have hyσ : y ^ σ ≤ y ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy hσ.2
      have hk := norm_quarticBase_le_inv_im_pow4 (z := GoldbachR581.verticalPoint σ (s n))
        (by rw [GoldbachR581.verticalPoint_im]; intro h0; have := hs n hn; rw [h0, abs_zero] at this; linarith)
      rw [GoldbachR581.verticalPoint_im, hs n hn] at hk
      exact mul_le_mul hyσ hk (norm_nonneg _) (by positivity))
  refine hint.trans ?_
  rw [abs_of_nonneg (by linarith : 0 ≤ (3 / 4 : ℝ) - -(n : ℝ))]
  have hfrac : ((3 / 4 : ℝ) - -(n : ℝ)) / (n : ℝ) ^ 4 ≤ 2 / (n : ℝ) ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos (by linarith : (0 : ℝ) < n) 3]
  calc
    y ^ (3 / 4 : ℝ) * (3 / (n : ℝ) ^ 4) * (3 / 4 - -(n : ℝ))
      = (y ^ (3 / 4 : ℝ) * 3) * (((3 / 4 : ℝ) - -(n : ℝ)) / (n : ℝ) ^ 4) := by ring
    _ ≤ (y ^ (3 / 4 : ℝ) * 3) * (2 / (n : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hfrac (by positivity)

private lemma quarticBase_left_vert_tendsto {y : ℝ} (hy : 1 ≤ y) :
    Tendsto (fun n : ℕ => ∫ u in (-(n : ℝ))..(n : ℝ),
      (y : ℂ) ^ (GoldbachR581.verticalPoint (-(n : ℝ)) u) *
        quarticBase (GoldbachR581.verticalPoint (-(n : ℝ)) u)) atTop (𝓝 0) := by
  have hy0 : 0 < y := by linarith
  have hlim : Tendsto (fun n : ℕ => (192 : ℝ) / (n : ℝ) ^ 3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hsub_pos : 0 < (n : ℝ) - 2 := by linarith
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(n : ℝ)) (b := (n : ℝ))
    (C := 3 / ((n : ℝ) - 2) ^ 4)
    (f := fun u => (y : ℂ) ^ (GoldbachR581.verticalPoint (-(n : ℝ)) u) *
      quarticBase (GoldbachR581.verticalPoint (-(n : ℝ)) u))
    (fun u _ => by
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0, GoldbachR581.verticalPoint_re]
      have hy1 : y ^ (-(n : ℝ)) ≤ 1 := by
        simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hy (by linarith : -(n : ℝ) ≤ 0)
      have hk := norm_quarticBase_le_of_dist_re (z := GoldbachR581.verticalPoint (-(n : ℝ)) u)
        (δ := (n : ℝ) - 2) hsub_pos
        (by rw [GoldbachR581.verticalPoint_re, abs_of_nonpos (by linarith)]; linarith)
        (by rw [GoldbachR581.verticalPoint_re, abs_of_nonpos (by linarith)]; linarith)
        (by rw [GoldbachR581.verticalPoint_re, abs_of_nonpos (by linarith)]; linarith)
        (by rw [GoldbachR581.verticalPoint_re, abs_of_nonpos (by linarith)]; linarith)
      have hk' : 3 / (((n : ℝ) - 2) ^ 2 + (GoldbachR581.verticalPoint (-(n : ℝ)) u).im ^ 2) ^ 2 ≤
          3 / ((n : ℝ) - 2) ^ 4 := by
        refine div_le_div_of_nonneg_left (by norm_num) (pow_pos hsub_pos 4) ?_
        have h1 : ((n : ℝ) - 2) ^ 2 ≤ ((n : ℝ) - 2) ^ 2 + (GoldbachR581.verticalPoint (-(n : ℝ)) u).im ^ 2 :=
          le_add_of_nonneg_right (sq_nonneg _)
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        linarith [show (((n : ℝ) - 2) ^ 2) ^ 2 = ((n : ℝ) - 2) ^ 4 by ring]
      calc
        y ^ (-(n : ℝ)) * ‖quarticBase (GoldbachR581.verticalPoint (-(n : ℝ)) u)‖
          ≤ 1 * (3 / ((n : ℝ) - 2) ^ 4) := mul_le_mul hy1 (hk.trans hk') (norm_nonneg _) zero_le_one
        _ = 3 / ((n : ℝ) - 2) ^ 4 := one_mul _)
  refine hint.trans ?_
  rw [abs_of_nonneg (by linarith : 0 ≤ (n : ℝ) - -(n : ℝ))]
  have hp4 : ((n : ℝ) / 2) ^ 4 ≤ ((n : ℝ) - 2) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
  calc
    3 / ((n : ℝ) - 2) ^ 4 * ((n : ℝ) - -(n : ℝ))
      = 6 * (n : ℝ) / ((n : ℝ) - 2) ^ 4 := by ring
    _ ≤ 6 * (n : ℝ) / ((n : ℝ) / 2) ^ 4 := div_le_div_of_nonneg_left (by positivity) (by positivity) hp4
    _ = 96 / (n : ℝ) ^ 3 := by field_simp [show (n : ℝ) ≠ 0 by linarith]; ring
    _ ≤ 192 / (n : ℝ) ^ 3 := by gcongr; norm_num

private lemma mellin_quarticBase_ge_one {y : ℝ} (hy : 1 ≤ y) :
    (↑(2 * Real.pi) : ℂ)⁻¹ *
      ∫ u : ℝ, (y : ℂ) ^ ((3 / 4 : ℂ) + (u : ℂ) * I) *
        quarticBase ((3 / 4 : ℂ) + (u : ℂ) * I) =
      (((1 / 2 : ℝ) * y⁻¹ - (1 / 4 : ℝ) * (y ^ 2)⁻¹ : ℝ) : ℂ) := by
  have hy0 : 0 < y := by linarith
  let f : ℂ → ℂ := fun z => (y : ℂ) ^ z * quarticBase z
  have h1 := quarticBase_left_hor_tendsto hy (fun n => -(n : ℝ))
    (fun n _ => by rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg n)])
  have h2 := quarticBase_left_hor_tendsto hy (fun n => (n : ℝ))
    (fun n _ => abs_of_nonneg (Nat.cast_nonneg n))
  have hleft_tend := quarticBase_left_vert_tendsto hy
  have hvp : ∀ u : ℝ, GoldbachR581.verticalPoint (3 / 4) u = (3 / 4 : ℂ) + (u : ℂ) * I := fun u => by
    unfold GoldbachR581.verticalPoint; push_cast; rfl
  have hright_tend : Tendsto (fun n : ℕ => ∫ u in (-(n : ℝ))..(n : ℝ),
      f (GoldbachR581.verticalPoint (3 / 4) u)) atTop
      (𝓝 (∫ u : ℝ, f (GoldbachR581.verticalPoint (3 / 4) u))) := by
    have hint : Integrable (fun u : ℝ => f (GoldbachR581.verticalPoint (3 / 4) u)) := by
      simpa only [f, hvp] using integrable_quarticBase_three_fourths y hy0
    exact intervalIntegral_tendsto_integral hint
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
  have hrect_tend : Tendsto (fun n : ℕ => GoldbachR581.rectangleIntegral f (-(n : ℝ)) (3 / 4) (-(n : ℝ)) (n : ℝ))
      atTop (𝓝 (I * ∫ u : ℝ, f (GoldbachR581.verticalPoint (3 / 4) u))) := by
    simpa only [GoldbachR581.rectangleIntegral, zero_sub, sub_zero, zero_add, mul_zero] using
      (((h1.sub h2).add (hright_tend.const_mul I)).sub (hleft_tend.const_mul I))
  have hconst_tend : Tendsto (fun n : ℕ => GoldbachR581.rectangleIntegral f (-(n : ℝ)) (3 / 4) (-(n : ℝ)) (n : ℝ))
      atTop (𝓝 ((↑(2 * Real.pi) : ℂ) * I * (((1 / 2 : ℝ) * y⁻¹ - (1 / 4 : ℝ) * (y ^ 2)⁻¹ : ℝ) : ℂ))) :=
    tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop 3] with n hn; exact (rect_quarticBase_left hy0 hn).symm)
  have heq := tendsto_nhds_unique hrect_tend hconst_tend
  have hP : (↑(2 * Real.pi) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have heq' : (∫ u : ℝ, f (GoldbachR581.verticalPoint (3 / 4) u)) =
      (↑(2 * Real.pi) : ℂ) * (((1 / 2 : ℝ) * y⁻¹ - (1 / 4 : ℝ) * (y ^ 2)⁻¹ : ℝ) : ℂ) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination heq
  have hrew : (∫ u : ℝ, (y : ℂ) ^ ((3 / 4 : ℂ) + (u : ℂ) * I) * quarticBase ((3 / 4 : ℂ) + (u : ℂ) * I)) =
      ∫ u : ℝ, f (GoldbachR581.verticalPoint (3 / 4) u) :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => by dsimp only [f]; rw [hvp])
  rw [hrew, heq', ← mul_assoc, inv_mul_cancel₀ hP, one_mul]

private lemma rect_quarticBase_right {y : ℝ} (hy : 0 < y) {n : ℕ} (hn : 3 ≤ n) :
    GoldbachR581.rectangleIntegral (fun z : ℂ => (y : ℂ) ^ z * quarticBase z)
      (3 / 4) (n : ℝ) (-(n : ℝ)) (n : ℝ) =
      (↑(2 * Real.pi) : ℂ) * I *
        (-(((1 / 2 : ℝ) * y - (1 / 4 : ℝ) * y ^ 2 : ℝ) : ℂ)) := by
  let f : ℂ → ℂ := fun z => (y : ℂ) ^ z * quarticBase z
  let P : Finset ℂ := {(1 : ℂ), (2 : ℂ)}
  let res : ℂ → ℂ := fun w => if w = 1 then -(1 / 2 : ℂ) * (y : ℂ) ^ (1 : ℂ)
    else (1 / 4 : ℂ) * (y : ℂ) ^ (2 : ℂ)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hsum := GoldbachR581.rectangleIntegral_eq_sum_residues (f := f) (a := 3 / 4) (b := (n : ℝ))
    (c := -(n : ℝ)) (d := (n : ℝ)) (by linarith) (by linarith) P res
    (fun w hw => by
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> rw [Complex.mem_reProdIm] <;>
        simp only [Set.mem_Ioo, Complex.one_re, Complex.re_ofNat,
          Complex.one_im, Complex.im_ofNat] <;>
        exact ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
    (fun z hz hnp => by
      rw [Complex.mem_reProdIm] at hz
      simp only [P, Finset.mem_insert, Finset.mem_singleton, not_or] at hnp
      exact (analyticAt_cpow_const hy z).mul (quarticBase_analyticAt
        hnp.1
        (fun he => by have := congrArg Complex.re he; simp at this; linarith [hz.1.1])
        hnp.2
        (fun he => by have := congrArg Complex.re he; simp at this; linarith [hz.1.1])))
    (fun w hw => by
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · obtain ⟨h', hh', heq'⟩ := mul_simple_pole_principal_part (analyticAt_cpow_const hy 1)
          quarticBase_principal_part_pos_one
        refine ⟨h', hh', heq'.mono fun z hz => ?_⟩
        simp only [f, res, ite_true] at hz ⊢; rw [hz]; ring
      · have hne : (2 : ℂ) ≠ 1 := by norm_num
        obtain ⟨h', hh', heq'⟩ := mul_simple_pole_principal_part (analyticAt_cpow_const hy 2)
          quarticBase_principal_part_pos_two
        refine ⟨h', hh', heq'.mono fun z hz => ?_⟩
        simp only [f, res, hne, ite_false] at hz ⊢; rw [hz]; ring)
  rw [hsum]
  congr 1
  have hne : (1 : ℂ) ≠ 2 := by norm_num
  rw [Finset.sum_pair hne]
  simp only [res, ite_true, hne.symm, ite_false]
  rw [Complex.cpow_one, Complex.cpow_two]; push_cast; ring

private lemma quarticBase_right_hor_tendsto {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1)
    (s : ℕ → ℝ) (hs : ∀ n, 3 ≤ n → |s n| = (n : ℝ)) :
    Tendsto (fun n : ℕ => ∫ σ in (3 / 4 : ℝ)..(n : ℝ),
      (y : ℂ) ^ (GoldbachR581.verticalPoint σ (s n)) *
        quarticBase (GoldbachR581.verticalPoint σ (s n))) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => (3 : ℝ) / (n : ℝ) ^ 3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : (3 / 4 : ℝ) ≤ n := by linarith
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 3 / 4) (b := (n : ℝ))
    (C := 3 / (n : ℝ) ^ 4)
    (f := fun σ => (y : ℂ) ^ (GoldbachR581.verticalPoint σ (s n)) *
      quarticBase (GoldbachR581.verticalPoint σ (s n)))
    (fun σ hσ => by
      rw [Set.uIoc_of_le hle] at hσ
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0, GoldbachR581.verticalPoint_re]
      have hyσ : y ^ σ ≤ 1 := Real.rpow_le_one hy0.le hy1 (by linarith [hσ.1])
      have hk := norm_quarticBase_le_inv_im_pow4 (z := GoldbachR581.verticalPoint σ (s n))
        (by rw [GoldbachR581.verticalPoint_im]; intro h0; have := hs n hn; rw [h0, abs_zero] at this; linarith)
      rw [GoldbachR581.verticalPoint_im, hs n hn] at hk
      calc
        y ^ σ * ‖quarticBase (GoldbachR581.verticalPoint σ (s n))‖
          ≤ 1 * (3 / (n : ℝ) ^ 4) := mul_le_mul hyσ hk (norm_nonneg _) zero_le_one
        _ = 3 / (n : ℝ) ^ 4 := one_mul _)
  refine hint.trans ?_
  rw [abs_of_nonneg (by linarith : 0 ≤ (n : ℝ) - 3 / 4)]
  calc
    3 / (n : ℝ) ^ 4 * ((n : ℝ) - 3 / 4) ≤ 3 / (n : ℝ) ^ 4 * (n : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 3 / (n : ℝ) ^ 3 := by field_simp [show (n : ℝ) ≠ 0 by linarith]

private lemma quarticBase_right_vert_tendsto {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    Tendsto (fun n : ℕ => ∫ u in (-(n : ℝ))..(n : ℝ),
      (y : ℂ) ^ (GoldbachR581.verticalPoint (n : ℝ) u) *
        quarticBase (GoldbachR581.verticalPoint (n : ℝ) u)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => (192 : ℝ) / (n : ℝ) ^ 3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hsub_pos : 0 < (n : ℝ) - 2 := by linarith
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(n : ℝ)) (b := (n : ℝ))
    (C := 3 / ((n : ℝ) - 2) ^ 4)
    (f := fun u => (y : ℂ) ^ (GoldbachR581.verticalPoint (n : ℝ) u) *
      quarticBase (GoldbachR581.verticalPoint (n : ℝ) u))
    (fun u _ => by
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0, GoldbachR581.verticalPoint_re]
      have hy1' : y ^ (n : ℝ) ≤ 1 := Real.rpow_le_one hy0.le hy1 (by positivity)
      have hk := norm_quarticBase_le_of_dist_re (z := GoldbachR581.verticalPoint (n : ℝ) u)
        (δ := (n : ℝ) - 2) hsub_pos
        (by rw [GoldbachR581.verticalPoint_re, abs_of_nonneg (by linarith)]; linarith)
        (by rw [GoldbachR581.verticalPoint_re, abs_of_nonneg (by linarith)]; linarith)
        (by rw [GoldbachR581.verticalPoint_re]; exact le_abs_self _)
        (by rw [GoldbachR581.verticalPoint_re, abs_of_nonneg (by linarith)]; linarith)
      have hk' : 3 / (((n : ℝ) - 2) ^ 2 + (GoldbachR581.verticalPoint (n : ℝ) u).im ^ 2) ^ 2 ≤
          3 / ((n : ℝ) - 2) ^ 4 := by
        refine div_le_div_of_nonneg_left (by norm_num) (pow_pos hsub_pos 4) ?_
        have h1 : ((n : ℝ) - 2) ^ 2 ≤ ((n : ℝ) - 2) ^ 2 + (GoldbachR581.verticalPoint (n : ℝ) u).im ^ 2 :=
          le_add_of_nonneg_right (sq_nonneg _)
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        linarith [show (((n : ℝ) - 2) ^ 2) ^ 2 = ((n : ℝ) - 2) ^ 4 by ring]
      calc
        y ^ (n : ℝ) * ‖quarticBase (GoldbachR581.verticalPoint (n : ℝ) u)‖
          ≤ 1 * (3 / ((n : ℝ) - 2) ^ 4) := mul_le_mul hy1' (hk.trans hk') (norm_nonneg _) zero_le_one
        _ = 3 / ((n : ℝ) - 2) ^ 4 := one_mul _)
  refine hint.trans ?_
  rw [abs_of_nonneg (by linarith : 0 ≤ (n : ℝ) - -(n : ℝ))]
  have hp4 : ((n : ℝ) / 2) ^ 4 ≤ ((n : ℝ) - 2) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
  calc
    3 / ((n : ℝ) - 2) ^ 4 * ((n : ℝ) - -(n : ℝ))
      = 6 * (n : ℝ) / ((n : ℝ) - 2) ^ 4 := by ring
    _ ≤ 6 * (n : ℝ) / ((n : ℝ) / 2) ^ 4 := div_le_div_of_nonneg_left (by positivity) (by positivity) hp4
    _ = 96 / (n : ℝ) ^ 3 := by field_simp [show (n : ℝ) ≠ 0 by linarith]; ring
    _ ≤ 192 / (n : ℝ) ^ 3 := by gcongr; norm_num

private lemma mellin_quarticBase_le_one {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    (↑(2 * Real.pi) : ℂ)⁻¹ *
      ∫ u : ℝ, (y : ℂ) ^ ((3 / 4 : ℂ) + (u : ℂ) * I) *
        quarticBase ((3 / 4 : ℂ) + (u : ℂ) * I) =
      (((1 / 2 : ℝ) * y - (1 / 4 : ℝ) * y ^ 2 : ℝ) : ℂ) := by
  let f : ℂ → ℂ := fun z => (y : ℂ) ^ z * quarticBase z
  have h1 := quarticBase_right_hor_tendsto hy0 hy1 (fun n => -(n : ℝ))
    (fun n _ => by rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg n)])
  have h2 := quarticBase_right_hor_tendsto hy0 hy1 (fun n => (n : ℝ))
    (fun n _ => abs_of_nonneg (Nat.cast_nonneg n))
  have hright_tend := quarticBase_right_vert_tendsto hy0 hy1
  have hvp : ∀ u : ℝ, GoldbachR581.verticalPoint (3 / 4) u = (3 / 4 : ℂ) + (u : ℂ) * I := fun u => by
    unfold GoldbachR581.verticalPoint; push_cast; rfl
  have hleft_tend : Tendsto (fun n : ℕ => ∫ u in (-(n : ℝ))..(n : ℝ),
      f (GoldbachR581.verticalPoint (3 / 4) u)) atTop
      (𝓝 (∫ u : ℝ, f (GoldbachR581.verticalPoint (3 / 4) u))) := by
    have hint : Integrable (fun u : ℝ => f (GoldbachR581.verticalPoint (3 / 4) u)) := by
      simpa only [f, hvp] using integrable_quarticBase_three_fourths y hy0
    exact intervalIntegral_tendsto_integral hint
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
  have hrect_tend : Tendsto (fun n : ℕ => GoldbachR581.rectangleIntegral f (3 / 4) (n : ℝ) (-(n : ℝ)) (n : ℝ))
      atTop (𝓝 (-(I * ∫ u : ℝ, f (GoldbachR581.verticalPoint (3 / 4) u)))) := by
    simpa only [GoldbachR581.rectangleIntegral, zero_sub, sub_zero, zero_add, mul_zero] using
      (((h1.sub h2).add (hright_tend.const_mul I)).sub (hleft_tend.const_mul I))
  have hconst_tend : Tendsto (fun n : ℕ => GoldbachR581.rectangleIntegral f (3 / 4) (n : ℝ) (-(n : ℝ)) (n : ℝ))
      atTop (𝓝 ((↑(2 * Real.pi) : ℂ) * I * (-(((1 / 2 : ℝ) * y - (1 / 4 : ℝ) * y ^ 2 : ℝ) : ℂ)))) :=
    tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop 3] with n hn; exact (rect_quarticBase_right hy0 hn).symm)
  have heq := tendsto_nhds_unique hrect_tend hconst_tend
  have hP : (↑(2 * Real.pi) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have heq' : (∫ u : ℝ, f (GoldbachR581.verticalPoint (3 / 4) u)) =
      (↑(2 * Real.pi) : ℂ) * (((1 / 2 : ℝ) * y - (1 / 4 : ℝ) * y ^ 2 : ℝ) : ℂ) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination -heq
  have hrew : (∫ u : ℝ, (y : ℂ) ^ ((3 / 4 : ℂ) + (u : ℂ) * I) * quarticBase ((3 / 4 : ℂ) + (u : ℂ) * I)) =
      ∫ u : ℝ, f (GoldbachR581.verticalPoint (3 / 4) u) :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => by dsimp only [f]; rw [hvp])
  rw [hrew, heq', ← mul_assoc, inv_mul_cancel₀ hP, one_mul]

private lemma mellin_term_five_fourths {x : ℝ} (hx : 0 < x) (t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (↑(2 * Real.pi) : ℂ)⁻¹ *
      ∫ u : ℝ, (x : ℂ) ^ (GoldbachR581.verticalPoint (5 / 4) u - (1 / 2 : ℂ)) *
        (n : ℂ) ^ (-(GoldbachR581.verticalPoint (5 / 4) u)) *
        quarticKernel t (GoldbachR581.verticalPoint (5 / 4) u) =
      Complex.exp (((t * Real.log x : ℝ) : ℂ) * I) *
        (PrimeSum.dirWeight x n : ℂ) * ((n : ℂ) ^ (-(t : ℂ) * I)) := by
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hy0 : 0 < x / (n : ℝ) := div_pos hx hnp
  let y : ℝ := x / (n : ℝ)
  have hpt : ∀ u : ℝ,
      (x : ℂ) ^ (GoldbachR581.verticalPoint (5 / 4) (u + t) - (1 / 2 : ℂ)) *
        (n : ℂ) ^ (-(GoldbachR581.verticalPoint (5 / 4) (u + t))) *
        quarticKernel t (GoldbachR581.verticalPoint (5 / 4) (u + t)) =
      Complex.exp (((t * Real.log x : ℝ) : ℂ) * I) * ((n : ℂ) ^ (-(t : ℂ) * I)) *
        ((Real.sqrt n : ℝ) : ℂ)⁻¹ *
        ((y : ℂ) ^ ((3 / 4 : ℂ) + (u : ℂ) * I) * quarticBase ((3 / 4 : ℂ) + (u : ℂ) * I)) := by
    intro u
    have hk : quarticKernel t (GoldbachR581.verticalPoint (5 / 4) (u + t)) =
        quarticBase ((3 / 4 : ℂ) + (u : ℂ) * I) := by
      rw [quarticKernel_eq_base]; congr 1
      unfold GoldbachR581.verticalPoint; push_cast; ring
    rw [hk]
    have hxne : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    have hnne : (n : ℂ) ≠ 0 := ofReal_ne_zero.mpr hnp.ne'
    have hyne : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy0.ne'
    have hlogx : Complex.log (x : ℂ) = (Real.log x : ℂ) := (Complex.ofReal_log hx.le).symm
    have hlogn : Complex.log (n : ℂ) = (Real.log n : ℂ) := by
      simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log hnp.le).symm
    have hlogy : Complex.log (y : ℂ) = (Real.log x : ℂ) - (Real.log n : ℂ) := by
      have h1 : Complex.log (y : ℂ) = (Real.log y : ℂ) := (Complex.ofReal_log hy0.le).symm
      rw [h1, Real.log_div hx.ne' hnp.ne', Complex.ofReal_sub]
    have hsqrt : ((Real.sqrt n : ℝ) : ℂ)⁻¹ = Complex.exp ((-(1 / 2 : ℂ)) * (Real.log n : ℂ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hnp, Complex.ofReal_exp, ← Complex.exp_neg]
      congr 1; push_cast; ring
    rw [Complex.cpow_def_of_ne_zero hxne, Complex.cpow_def_of_ne_zero hnne,
      Complex.cpow_def_of_ne_zero hnne, Complex.cpow_def_of_ne_zero hyne,
      hlogx, hlogn, hlogy, hsqrt]
    unfold GoldbachR581.verticalPoint
    rw [← Complex.exp_add, ← mul_assoc (Complex.exp _ * _ * _),
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast; ring
  have hshift := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun u : ℝ => (x : ℂ) ^ (GoldbachR581.verticalPoint (5 / 4) u - (1 / 2 : ℂ)) *
      (n : ℂ) ^ (-(GoldbachR581.verticalPoint (5 / 4) u)) *
      quarticKernel t (GoldbachR581.verticalPoint (5 / 4) u)) t
  rw [← hshift]
  simp_rw [hpt]
  rw [integral_const_mul]
  have hrew : (↑(2 * Real.pi) : ℂ)⁻¹ *
      (Complex.exp (((t * Real.log x : ℝ) : ℂ) * I) * ((n : ℂ) ^ (-(t : ℂ) * I)) *
        ((Real.sqrt n : ℝ) : ℂ)⁻¹ *
        ∫ u : ℝ, (y : ℂ) ^ ((3 / 4 : ℂ) + (u : ℂ) * I) * quarticBase ((3 / 4 : ℂ) + (u : ℂ) * I)) =
      Complex.exp (((t * Real.log x : ℝ) : ℂ) * I) * ((n : ℂ) ^ (-(t : ℂ) * I)) *
        ((Real.sqrt n : ℝ) : ℂ)⁻¹ *
        ((↑(2 * Real.pi) : ℂ)⁻¹ *
          ∫ u : ℝ, (y : ℂ) ^ ((3 / 4 : ℂ) + (u : ℂ) * I) * quarticBase ((3 / 4 : ℂ) + (u : ℂ) * I)) := by ring
  rw [hrew]
  by_cases hle : (n : ℝ) ≤ x
  · have hyge : 1 ≤ y := (one_le_div hnp).mpr hle
    rw [mellin_quarticBase_ge_one hyge]
    unfold PrimeSum.dirWeight
    have hn0 : n ≠ 0 := by omega
    rw [ite_eq_right hn0, ite_eq_left hle]
    have hinv : y⁻¹ = (n : ℝ) / x := by dsimp [y]; rw [inv_div]
    have hinv2 : (y ^ 2)⁻¹ = ((n : ℝ) / x) ^ 2 := by rw [← inv_pow, hinv]
    rw [hinv, hinv2]; push_cast; ring
  · have hlt : x < (n : ℝ) := lt_of_not_ge hle
    have hyle : y ≤ 1 := (div_le_one hnp).mpr hlt.le
    rw [mellin_quarticBase_le_one hy0 hyle]
    unfold PrimeSum.dirWeight
    have hn0 : n ≠ 0 := by omega
    rw [ite_eq_right hn0, ite_eq_right hle]
    push_cast; ring

/-! ### 5. Right vertical line identity -> primeSum -/

/-- Prime-side Dirichlet series sum with quartic-decay weights. -/
def primeSum {N : ℕ} (χ : DirichletCharacter ℂ N) (x t : ℝ) : ℂ :=
  ∑' n : ℕ, χ (n : ZMod N) * (PrimeSum.dirCoeff x n : ℂ) * ((n : ℂ) ^ (-(t : ℂ) * I))

lemma integrable_right_line_kernel {x : ℝ} (hx : 0 < x) (t : ℝ) :
    Integrable (fun u : ℝ =>
      (x : ℂ) ^ (GoldbachR581.verticalPoint (5 / 4) u - (1 / 2 : ℂ)) *
        quarticKernel t (GoldbachR581.verticalPoint (5 / 4) u)) := by
  have hcont : Continuous (fun u : ℝ =>
      (x : ℂ) ^ (GoldbachR581.verticalPoint (5 / 4) u - (1 / 2 : ℂ)) *
        quarticKernel t (GoldbachR581.verticalPoint (5 / 4) u)) := by
    refine Continuous.mul ?_ ?_
    · have hc : Continuous (fun u : ℝ => Complex.exp (Complex.log (x : ℂ) *
          (GoldbachR581.verticalPoint (5 / 4) u - (1 / 2 : ℂ)))) := by
        unfold GoldbachR581.verticalPoint; fun_prop
      exact hc.congr fun u => (Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne') _).symm
    · exact continuous_iff_continuousAt.mpr fun u => by
        have hana := quarticKernel_analyticAt (t := t) (s := GoldbachR581.verticalPoint (5 / 4) u)
          (fun h => by have := congrArg Complex.re h; simp [GoldbachR581.verticalPoint] at this; norm_num at this)
          (fun h => by have := congrArg Complex.re h; simp [GoldbachR581.verticalPoint] at this; norm_num at this)
          (fun h => by have := congrArg Complex.re h; simp [GoldbachR581.verticalPoint] at this; norm_num at this)
          (fun h => by have := congrArg Complex.re h; simp [GoldbachR581.verticalPoint] at this; norm_num at this)
        exact hana.continuousAt.comp (f := GoldbachR581.verticalPoint (5 / 4))
          (by unfold GoldbachR581.verticalPoint; fun_prop :
            Continuous (GoldbachR581.verticalPoint (5 / 4))).continuousAt
  have hdom : Integrable (fun u : ℝ => (3 * x ^ (3 / 4 : ℝ)) * (((1 / 4 : ℝ) ^ 2 + (u - t) ^ 2) ^ 2)⁻¹) :=
    ((integrable_inv_sq_add_const_sq (c := 1 / 4) (by norm_num)).comp_sub_right t).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with u
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  have hre : (GoldbachR581.verticalPoint (5 / 4) u - (1 / 2 : ℂ)).re = 3 / 4 := by
    simp [GoldbachR581.verticalPoint]; norm_num
  rw [hre]
  have hk := norm_quarticKernel_on_five_fourths t u
  have hmul := mul_le_mul_of_nonneg_left hk (Real.rpow_nonneg hx.le (3 / 4 : ℝ))
  calc
    x ^ (3 / 4 : ℝ) * ‖quarticKernel t (GoldbachR581.verticalPoint (5 / 4) u)‖
      ≤ x ^ (3 / 4 : ℝ) * (3 / ((1 / 4 : ℝ) ^ 2 + (u - t) ^ 2) ^ 2) := hmul
    _ = 3 * x ^ (3 / 4 : ℝ) * (((1 / 4 : ℝ) ^ 2 + (u - t) ^ 2) ^ 2)⁻¹ := by ring

theorem right_line_eq_primeSum {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {x : ℝ} (hx : 0 < x) (t : ℝ) :
    (↑(2 * Real.pi) : ℂ)⁻¹ *
      ∫ u : ℝ, (-logDeriv χ.LFunction (GoldbachR581.verticalPoint (5 / 4) u)) *
        ((x : ℂ) ^ (GoldbachR581.verticalPoint (5 / 4) u - (1 / 2 : ℂ)) *
          quarticKernel t (GoldbachR581.verticalPoint (5 / 4) u)) =
      Complex.exp (((t * Real.log x : ℝ) : ℂ) * I) * primeSum χ x t := by
  let a : ℕ → ℂ := fun n => χ (n : ZMod N) * (ArithmeticFunction.vonMangoldt n : ℂ)
  let H : ℝ → ℂ := fun u => (x : ℂ) ^ (GoldbachR581.verticalPoint (5 / 4) u - (1 / 2 : ℂ)) *
    quarticKernel t (GoldbachR581.verticalPoint (5 / 4) u)
  let F : ℕ → ℝ → ℂ := fun n u => LSeries.term a (GoldbachR581.verticalPoint (5 / 4) u) n * H u
  have hH : Integrable H := integrable_right_line_kernel hx t
  have hnorm (n : ℕ) (u : ℝ) : ‖F n u‖ = ‖LSeries.term a ((5 / 4 : ℝ) : ℂ) n‖ * ‖H u‖ := by
    simp only [F, norm_mul, LSeries.norm_term_eq, GoldbachR581.verticalPoint_re, Complex.ofReal_re]
  have hF (n : ℕ) : Integrable (F n) := by
    refine (hH.norm.const_mul ‖LSeries.term a ((5 / 4 : ℝ) : ℂ) n‖).mono' ?_ ?_
    · refine (Continuous.aestronglyMeasurable ?_).mul hH.aestronglyMeasurable
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]; exact continuous_const
      · have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        have heq : (fun u : ℝ => LSeries.term a (GoldbachR581.verticalPoint (5 / 4) u) n) =
            fun u : ℝ => a n / Complex.exp (Complex.log (n : ℂ) * GoldbachR581.verticalPoint (5 / 4) u) := by
          ext u; rw [LSeries.term_of_ne_zero hn, Complex.cpow_def_of_ne_zero hne]
        rw [heq]
        refine continuous_const.div ?_ (fun u => Complex.exp_ne_zero _)
        unfold GoldbachR581.verticalPoint; fun_prop
    · exact Eventually.of_forall fun u => (hnorm n u).le
  have hDir : Summable fun n : ℕ => ‖LSeries.term a ((5 / 4 : ℝ) : ℂ) n‖ :=
    (show LSeriesSummable a ((5 / 4 : ℝ) : ℂ) from
      χ.LSeriesSummable_twist_vonMangoldt (by simp; norm_num)).norm
  have hS : Summable fun n : ℕ => ∫ u : ℝ, ‖F n u‖ := by
    simp_rw [hnorm, integral_const_mul]
    exact hDir.mul_right _
  have hneg : ∀ u : ℝ, -logDeriv χ.LFunction (GoldbachR581.verticalPoint (5 / 4) u) =
      LSeries a (GoldbachR581.verticalPoint (5 / 4) u) := by
    intro u
    have hz : 1 < (GoldbachR581.verticalPoint (5 / 4) u).re := by
      rw [GoldbachR581.verticalPoint_re]; norm_num
    rw [logDeriv_apply, χ.deriv_LFunction_eq_deriv_LSeries hz, χ.LFunction_eq_LSeries hz, ← neg_div]
    exact (χ.LSeries_twist_vonMangoldt_eq hz).symm
  have hrew : (fun u : ℝ => (-logDeriv χ.LFunction (GoldbachR581.verticalPoint (5 / 4) u)) * H u) =
      fun u : ℝ => ∑' n : ℕ, F n u := by
    ext u
    rw [hneg u, LSeries, ← tsum_mul_right]
  rw [show (∫ u : ℝ, (-logDeriv χ.LFunction (GoldbachR581.verticalPoint (5 / 4) u)) * H u) =
      ∫ u : ℝ, ∑' n : ℕ, F n u by rw [hrew]]
  rw [← integral_tsum_of_summable_integral_norm hF hS, ← tsum_mul_left]
  unfold primeSum
  rw [← tsum_mul_left]
  congr 1; ext n
  by_cases hn : n = 0
  · subst hn; simp [F, LSeries.term, PrimeSum.dirCoeff_zero]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hterm : ∀ u : ℝ, F n u = a n * ((x : ℂ) ^ (GoldbachR581.verticalPoint (5 / 4) u - (1 / 2 : ℂ)) *
        (n : ℂ) ^ (-(GoldbachR581.verticalPoint (5 / 4) u)) *
        quarticKernel t (GoldbachR581.verticalPoint (5 / 4) u)) := by
      intro u
      simp only [F, H, LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg]
      ring
    simp_rw [hterm]
    rw [integral_const_mul, ← mul_assoc, mul_comm (↑(2 * Real.pi) : ℂ)⁻¹, mul_assoc,
      mellin_term_five_fourths hx t hn1]
    dsimp [a]; unfold PrimeSum.dirCoeff; push_cast; ring

end Conjectures.PaperProblems.PrimitiveLLineSimpleGain.QuarticMellin
