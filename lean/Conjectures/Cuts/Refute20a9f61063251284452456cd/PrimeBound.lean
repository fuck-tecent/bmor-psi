import Conjectures.Cuts.Refute20a9f61063251284452456cd.PrimeDefs
import Conjectures.Cuts.Refute20a9f61063251284452456cd.PrimeData

/-! For the upper bound use the Euler products at the real and the twisted
arguments together. Their combined first order contribution is nonnegative
at every prime. This permits passing from the sharp cutoff to the full
products using just Mertens' first estimate. -/

noncomputable section
namespace Shift20
open Finset Filter Topology Real
open AnalyticNumberTheory.PrimeDistribution

private lemma primes_eq (n : ℕ) : Dir.primes n = n.primesLE := by
  ext p
  simp only [Dir.mem_primes, Nat.mem_primesLE, and_comm]

private lemma mertens_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 2 ≤ Z →
      |S Z 0 - log (log Z)| ≤ C ∧
      (∑ p ∈ Dir.primes ⌊Z⌋₊, log p / p) ≤ C * log Z := by
  have hM := mertensOneBound_pos
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨2 * mertensOneBound / log 2 + |meisselMertensConstant| + 1,
    by positivity, fun Z hZ => ?_⟩
  have hL := log_le_log (by norm_num) hZ
  constructor
  · simp only [S, primes_eq, zero_mul, cos_zero, one_div]
    have h := (abs_mertens_two_sub_le hZ).trans
      (div_le_div_of_nonneg_left (by positivity) h2 hL)
    rw [abs_le] at h ⊢
    constructor <;> linarith [neg_abs_le meisselMertensConstant, le_abs_self meisselMertensConstant]
  · rw [primes_eq]
    have h := (abs_le.mp (abs_mertens_one_sub_log_le (x := Z) (by linarith))).2
    have hc : 0 ≤ 2 * mertensOneBound / log 2 := by positivity
    have hm := mul_le_mul_of_nonneg_left hL hc
    rw [div_mul_cancel₀ _ h2.ne'] at hm
    nlinarith [mul_nonneg (abs_nonneg meisselMertensConstant) (h2.le.trans hL)]

private lemma near_lower {Z h : ℝ} (hh : |h| * log Z ≤ 1) {C : ℝ} (hc : 0 < C)
    (hm : (∑ p ∈ Dir.primes ⌊Z⌋₊, log p / p) ≤ C * log Z) :
    S Z 0 - C ≤ S Z h := by
  suffices S Z 0 - S Z h ≤ C by linarith
  calc
    _ ≤ |h| * (∑ p ∈ Dir.primes ⌊Z⌋₊, log p / p) := by
      rw [S, S, ← sum_sub_distrib, mul_sum]
      refine sum_le_sum fun p hp => ?_
      have hp' : (1:ℝ) ≤ p := by exact_mod_cast (Dir.mem_primes.mp hp).1.one_lt.le
      rw [zero_mul, cos_zero, ← sub_div, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hu := abs_cos_sub_cos_le 0 (h * log p)
      rw [cos_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg (log_nonneg hp')] at hu
      exact (le_abs_self _).trans hu
    _ ≤ |h| * (C * log Z) := mul_le_mul_of_nonneg_left hm (abs_nonneg h)
    _ ≤ C := by rw [mul_left_comm]; simpa using mul_le_mul_of_nonneg_left hh hc.le

private def sigma (Z h : ℝ) : ℂ := ↑(1 + 1 / log Z : ℝ) + h * Complex.I

private lemma sigma_re {Z : ℝ} (hZ : 2 ≤ Z) (h : ℝ) : 1 < (sigma Z h).re := by
  have hL := log_pos (show 1 < Z by linarith)
  simp [sigma, hL]

private def pterm (Z h : ℝ) (p : ℕ) : ℂ := (p : ℂ) ^ (-sigma Z h)
private def damp (Z : ℝ) (p : ℕ) : ℝ := exp (-log p / log Z) / p

private lemma pterm_exp {p : ℕ} (hp : p.Prime) (Z h : ℝ) :
    ‖pterm Z h p‖ = damp Z p ∧ (pterm Z h p).re = damp Z p * cos (h * log p) := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hp'' : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have he : exp (log p * -(1 + 1 / log Z)) = damp Z p := by
    rw [show log p * -(1 + 1 / log Z) = -log p / log Z + -(log p) by ring,
      exp_add, exp_neg (log p), exp_log hp', damp, div_eq_mul_inv _ (p:ℝ)]
  unfold pterm
  rw [Complex.cpow_def_of_ne_zero hp'', ← Complex.natCast_log, Complex.norm_exp, Complex.exp_re]
  simp only [sigma, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, zero_mul, mul_zero, add_zero, zero_add, mul_one, sub_zero]
  rw [he, mul_neg, cos_neg, mul_comm (log p) h]
  exact ⟨rfl,rfl⟩

private lemma damp_bounds {Z : ℝ} (hZ : 2 ≤ Z) {p : ℕ} (hp : p.Prime) :
    0 < damp Z p ∧ damp Z p ≤ 1 / p ∧
    1 / (p:ℝ) - damp Z p ≤ log p / p / log Z := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hL := log_pos (show 1 < Z by linarith)
  have hpL := log_pos hp'
  refine ⟨by unfold damp; positivity, ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpL.le) hL.le)) (by positivity)
  · unfold damp
    rw [← sub_div, div_right_comm (log p)]
    rw [neg_div]
    exact div_le_div_of_nonneg_right (by linarith [add_one_le_exp (-(log p / log Z))]) (by positivity)

private lemma pterm_ne {Z : ℝ} (hZ : 2 ≤ Z) {p : ℕ} (hp : p.Prime) (h : ℝ) :
    1 - pterm Z h p ≠ 0 := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hlt : ‖pterm Z h p‖ < 1 := by
    rw [(pterm_exp hp Z h).1]
    exact (damp_bounds hZ hp).2.1.trans_lt ((div_lt_one (by positivity)).mpr hp')
  intro hn
  rw [← sub_eq_zero.mp hn, norm_one] at hlt
  exact lt_irrefl _ hlt

private def lterm (Z h : ℝ) (p : ℕ) : ℝ := log ‖(1 - pterm Z h p)⁻¹‖

private lemma lterm_lower {Z : ℝ} (hZ : 2 ≤ Z) {p : ℕ} (hp : p.Prime) (h : ℝ) :
    damp Z p * cos (h * log p) ≤ lterm Z h p + 1 / (p:ℝ)^2 / 2 := by
  have hne := pterm_ne hZ hp h
  have hlog := log_le_sub_one_of_pos (pow_pos (norm_pos_iff.mpr hne) 2)
  rw [log_pow, Complex.sq_norm, Complex.normSq_sub] at hlog
  simp only [Nat.cast_ofNat, map_one, one_mul, Complex.conj_re, ← Complex.sq_norm,
    (pterm_exp hp Z h).1, (pterm_exp hp Z h).2] at hlog
  have h2 := pow_le_pow_left₀ (damp_bounds hZ hp).1.le (damp_bounds hZ hp).2.1 2
  rw [div_pow, one_pow] at h2
  rw [lterm, norm_inv, log_inv]
  linarith

private lemma lterm_pair {Z : ℝ} (hZ : 2 ≤ Z) {p : ℕ} (hp : p.Prime) (h : ℝ) :
    damp Z p * (1 + cos (h * log p)) ≤
       lterm Z 0 p + lterm Z h p + 1 / (p:ℝ)^2 := by
  have h0 := lterm_lower hZ hp 0
  rw [zero_mul, cos_zero, mul_one] at h0
  linarith [lterm_lower hZ hp h]

private lemma lterm_limit {Z : ℝ} (hZ : 2 ≤ Z) (h : ℝ) :
    Tendsto (fun N : ℕ => ∑ p ∈ N.primesBelow, lterm Z h p)
      atTop (𝓝 (log ‖riemannZeta (sigma Z h)‖)) := by
  have ht := (riemannZeta_eulerProduct (sigma_re hZ h)).norm.log
    (norm_ne_zero_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (sigma_re hZ h)))
  refine ht.congr fun N => ?_
  rw [norm_prod, Real.log_prod]
  · rfl
  · exact fun p hp => norm_ne_zero_iff.mpr (inv_ne_zero
      (pterm_ne hZ (Nat.mem_primesBelow.mp hp).2 h))

private def sqSum := ∑' n : ℕ, 1 / (n:ℝ)^2

private lemma damp_sum_bound {Z : ℝ} (hZ : 2 ≤ Z) (h : ℝ) :
    (∑ p ∈ Dir.primes ⌊Z⌋₊, damp Z p * (1 + cos (h * log p))) ≤
      log ‖riemannZeta (sigma Z 0)‖ + log ‖riemannZeta (sigma Z h)‖ + sqSum := by
  apply ge_of_tendsto (((lterm_limit hZ 0).add (lterm_limit hZ h)).add_const sqSum)
  filter_upwards [eventually_gt_atTop ⌊Z⌋₊] with N hN
  have hsub : Dir.primes ⌊Z⌋₊ ⊆ N.primesBelow := by
    intro p hp
    obtain ⟨hp',h⟩ := Dir.mem_primes.mp hp
    exact Nat.mem_primesBelow.mpr ⟨h.trans_lt hN, hp'⟩
  calc
    _ ≤ ∑ p ∈ N.primesBelow, damp Z p * (1 + cos (h * log p)) := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro p hp _
      exact mul_nonneg (damp_bounds hZ (Nat.mem_primesBelow.mp hp).2).1.le
        (by linarith [neg_one_le_cos (h * log p)])
    _ ≤ ∑ p ∈ N.primesBelow, (lterm Z 0 p + lterm Z h p + 1 / (p:ℝ)^2) :=
      sum_le_sum fun p hp => lterm_pair hZ (Nat.mem_primesBelow.mp hp).2 h
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib]
      exact add_le_add le_rfl (Summable.sum_le_tsum _
        (fun _ _ => by positivity) (Real.summable_one_div_nat_pow.mpr (by decide)))

private lemma euler_estimate {Z : ℝ} (hZ : 2 ≤ Z) (h : ℝ)
    {C : ℝ} (hm : (∑ p ∈ Dir.primes ⌊Z⌋₊, log p / p) ≤ C * log Z) :
    S Z 0 + S Z h ≤
      log ‖riemannZeta (sigma Z 0)‖ + log ‖riemannZeta (sigma Z h)‖ + sqSum + 2*C := by
  rw [S, S, ← sum_add_distrib]
  calc
    _ ≤ ∑ p ∈ Dir.primes ⌊Z⌋₊,
        (damp Z p * (1 + cos (h * log p)) + (2 / log Z) * (log p / p)) := by
      apply sum_le_sum
      intro p hp
      have hb := damp_bounds hZ (Dir.mem_primes.mp hp).1
      rw [zero_mul, cos_zero]
      have hc := mul_le_mul_of_nonneg_left (cos_le_one (h * log p)) (sub_nonneg.mpr hb.2.1)
      have hx := hb.2.2
      simp only [div_eq_mul_inv] at hx hc ⊢
      linarith only [hx,hc]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      have hpos := log_pos (show 1 < Z by linarith)
      refine add_le_add (damp_sum_bound hZ h) ?_
      calc
        _ ≤ 2 / log Z * (C * log Z) := mul_le_mul_of_nonneg_left hm (by positivity)
        _ = _ := by field_simp

private lemma zeta_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z : ℝ, 2 ≤ Z →
      log ‖riemannZeta (sigma Z 0)‖ ≤ log (log Z) + C ∧
      ∀ h : ℝ, 0 < |h| → |h| ≤ 14 →
        log ‖riemannZeta (sigma Z h)‖ ≤ log (1 + 1 / |h|) + C := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (1:ℂ) (1 / log 2 + 14)).exists_bound_of_continuousOn
    differentiable_riemannZeta₁.continuous.continuousOn
  let K := max 1 B
  have hK : 1 ≤ K := le_max_left _ _
  have hK' : 0 < K := zero_lt_one.trans_le hK
  refine ⟨log K, log_nonneg hK, fun Z hZ => ?_⟩
  have h2 := log_pos (show (1:ℝ) < 2 by norm_num)
  have hl := log_le_log (by norm_num) hZ
  have hL := h2.trans_le hl
  have hs (h : ℝ) : sigma Z h - 1 = ↑(1 / log Z : ℝ) + h * Complex.I := by
    simp only [sigma, Complex.ofReal_add, Complex.ofReal_one]
    ring
  have aux (h : ℝ) (hh : |h| ≤ 14) :
      log ‖riemannZeta (sigma Z h)‖ ≤ log (‖sigma Z h - 1‖⁻¹ * K) := by
    have hne : sigma Z h ≠ 1 := fun he => by
      have ht := sigma_re hZ h
      simp [he] at ht
    have hball : sigma Z h ∈ Metric.closedBall (1:ℂ) (1 / log 2 + 14) := by
      rw [Metric.mem_closedBall, dist_eq_norm, hs]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact one_div_le_one_div_of_le h2 hl
      · simpa [norm_mul] using hh
    apply log_le_log (norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (sigma_re hZ h)))
    rw [riemannZeta_eq_inv_sub_mul hne, norm_mul, norm_inv]
    exact mul_le_mul_of_nonneg_left ((hB _ hball).trans (le_max_right _ _)) (by positivity)
  constructor
  · have ht := aux 0 (by norm_num)
    rw [hs] at ht
    simpa [Real.log_mul hL.ne' hK'.ne', abs_of_pos hL] using ht
  · intro h hpos hh
    have him : |h| ≤ ‖sigma Z h - 1‖ := by
      simpa [sigma] using Complex.abs_im_le_norm (sigma Z h - 1)
    refine (aux h hh).trans ?_
    rw [← Real.log_mul (by positivity) hK'.ne']
    refine Real.log_le_log (by have := hpos.trans_le him; positivity) ?_
    refine mul_le_mul_of_nonneg_right ?_ hK'.le
    rw [← one_div]
    exact (one_div_le_one_div_of_le hpos him).trans (le_add_of_nonneg_left zero_le_one)

theorem prime_bound : PrimeControl := by
  obtain ⟨C,hC,hm⟩ := mertens_bounds
  obtain ⟨B,hB,hz⟩ := zeta_bound
  have hsq : 0 ≤ sqSum := by unfold sqSum; positivity
  refine ⟨3 * C + 2 * B + sqSum, by positivity, fun Z hZ => ?_⟩
  obtain ⟨ha,hb⟩ := hm Z hZ
  refine ⟨by linarith, fun h hh => ?_, fun h hpos hh => ?_⟩
  · linarith [(abs_le.mp ha).1, near_lower hh hC hb]
  · linarith [(abs_le.mp ha).1, euler_estimate hZ h hb, (hz Z hZ).1, (hz Z hZ).2 h hpos hh]

end Shift20
