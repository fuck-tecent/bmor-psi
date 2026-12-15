import Mathlib
import Conjectures.Goldbach.Shimura1975ZagierFirstCoefficient
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.Shimura1975ThetaIntegralReflection
import Conjectures.Goldbach.Shimura1975SymmetricSquareEulerIdentity
import Conjectures.Goldbach.Shimura1975ExceptionalPoleCancellation
import Conjectures.Goldbach.Shimura1975NonsquareDiscriminantSeries
import Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding

namespace Shim08

noncomputable def xi (s : ℂ) := 1 + s * (s-1) * completedRiemannZeta₀ s

theorem xi_growth : ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, ‖xi z‖ ≤ Real.exp (B * (1 + ‖z‖)^2) := by
  obtain ⟨C, hC, hΛ⟩ := Complex.completedRiemannZeta₀_order_one 1 one_pos
  refine ⟨1 + C, by positivity, fun z => ?_⟩
  let R := (1 + ‖z‖)^2
  have hR : 0 ≤ R := sq_nonneg _
  have hΛz : ‖completedRiemannZeta₀ z‖ ≤ Real.exp (C * R) := by
    simpa only [R, one_add_one_eq_two, Real.rpow_two] using hΛ z
  have hz : ‖z * (z - 1)‖ ≤ R := by
    rw [norm_mul, show R = (1 + ‖z‖) * (1 + ‖z‖) from sq _]
    exact mul_le_mul (le_add_of_nonneg_left zero_le_one)
      (Complex.norm_sub_one_le_one_add_norm z) (norm_nonneg _) (by positivity)
  calc
    ‖xi z‖ ≤ ‖(1 : ℂ)‖ + ‖z * (z - 1) * completedRiemannZeta₀ z‖ := norm_add_le _ _
    _ ≤ Real.exp (C * R) + R * Real.exp (C * R) := by
      rw [norm_one, norm_mul]
      exact add_le_add (Real.one_le_exp_iff.mpr (by positivity))
        (mul_le_mul hz hΛz (norm_nonneg _) hR)
    _ = (R + 1) * Real.exp (C * R) := by ring
    _ ≤ Real.exp R * Real.exp (C * R) :=
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp R) (Real.exp_pos _).le
    _ = Real.exp ((1 + C) * (1 + ‖z‖)^2) := by rw [← Real.exp_add, add_mul, one_mul]

theorem xi_symm (s : ℂ) : xi (1-s) = xi s := by
  rw [xi, xi, completedRiemannZeta₀_one_sub]
  ring

theorem xi_ne (s : ℂ) (hs : 1 ≤ s.re) : xi s ≠ 0 := by
  by_cases h1 : s = 1
  · simp [h1, xi]
  have h0 : s ≠ 0 := by
    intro h
    norm_num [h] at hs
  have hn := riemannZeta_ne_zero_of_one_le_re hs
  rw [riemannZeta_def_of_ne_zero h0] at hn
  have hΛ : completedRiemannZeta s ≠ 0 := fun h => hn (by rw [h, zero_div])
  have h : xi s = s * (s - 1) * completedRiemannZeta s := by
    rw [xi, completedRiemannZeta_eq]
    have : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    field_simp
    ring
  rw [h]
  exact mul_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1)) hΛ

end Shim08

namespace Shim08

open Filter

noncomputable def G (s : ℂ) :=
  Complex.Gammaℝ (s+1) * Complex.Gammaℝ (s+11) * Complex.Gammaℝ (s+12)

-- Apply a uniform exponential estimate to the factors of the Euler limit.
theorem factor_estimate (z : ℂ) :
    ‖1 + z‖ ≤ Real.exp (z.re + ‖z‖ ^ 2 / 2) := by
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [pow_two (Real.exp _), ← Real.exp_add]
  refine le_trans ?_ (Real.add_one_le_exp _)
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im]
  exact le_of_eq (by ring)

theorem recip_square_sum (n : ℕ) :
    ∑ j ∈ Finset.range n, ((↑(j+1) : ℝ)⁻¹)^2 ≤ 2 - 2 / (n+1 : ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    refine (add_le_add_left ih _).trans ?_
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem prod_estimate (z : ℂ) (n : ℕ) :
    (∏ j ∈ Finset.range n, ‖1 + z / (↑(j+1) : ℂ)‖) ≤
      Real.exp (z.re * harmonic n + ‖z‖^2) := by
  let q := fun j : ℕ => (↑(j+1) : ℝ)⁻¹
  have hq : ∑ j ∈ Finset.range n, q j = (harmonic n : ℝ) := by
    simp only [q, harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  have hs : ∑ j ∈ Finset.range n, (q j)^2 ≤ 2 :=
    (recip_square_sum n).trans (sub_le_self _ (by positivity))
  calc
    _ ≤ ∏ j ∈ Finset.range n, Real.exp (z.re * q j + ‖z‖^2 / 2 * (q j)^2) := by
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => ?_)
      refine (factor_estimate _).trans_eq ?_
      rw [Complex.div_natCast_re, norm_div, Complex.norm_natCast]
      unfold q
      simp only [div_eq_mul_inv, mul_pow]
      congr 1
      ring
    _ ≤ _ := by
      rw [← Real.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hq, Real.exp_le_exp]
      nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg ‖z‖)]

theorem seq_formula (z : ℂ) (n : ℕ) :
    (Complex.GammaSeq z n)⁻¹ =
      z * ((n : ℂ)^z)⁻¹ * ∏ j ∈ Finset.range n, (1 + z / (↑(j+1) : ℂ)) := by
  have he (j : ℕ) : 1 + z / (↑(j+1) : ℂ) =
      (z + (↑(j+1) : ℂ)) / (↑(j+1) : ℂ) := by
    have hj : (↑(j+1) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    rw [add_div, div_self hj, add_comm]
  simp_rw [he]
  rw [Complex.GammaSeq, inv_div, Finset.prod_range_succ', Nat.cast_zero, add_zero,
    Nat.factorial_eq_prod_range_add_one, Nat.cast_prod, Finset.prod_div_distrib]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem reciprocal_estimate (z : ℂ) :
    ‖(Complex.Gamma z)⁻¹‖ ≤ Real.exp ((1 + ‖z‖)^2) := by
  by_cases hg : Complex.Gamma z = 0
  · rw [hg, inv_zero, norm_zero]
    exact (Real.exp_pos _).le
  apply le_of_tendsto ((Complex.GammaSeq_tendsto_Gamma z).inv₀ hg).norm
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h₁ : 0 ≤ (harmonic n : ℝ) - Real.log n := by
    apply sub_nonneg.mpr
    refine le_trans (Real.log_le_log hn' ?_) (log_add_one_le_harmonic n)
    exact_mod_cast Nat.le_succ n
  have h₂ : (harmonic n : ℝ) - Real.log n ≤ 1 := by linarith [harmonic_le_one_add_log n]
  have hm := (mul_le_mul_of_nonneg_right (Complex.re_le_norm z) h₁).trans
    (mul_le_of_le_one_right (norm_nonneg z) h₂)
  change ‖(Complex.GammaSeq z n)⁻¹‖ ≤ _
  rw [seq_formula, norm_mul, norm_mul, norm_inv, Complex.norm_natCast_cpow_of_pos hn,
    Real.rpow_def_of_pos hn', ← Real.exp_neg, norm_prod]
  have hz : ‖z‖ ≤ Real.exp ‖z‖ := by linarith [Real.add_one_le_exp ‖z‖]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le)
    (prod_estimate z n) (by positivity) (by positivity)) ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith only [hm]

theorem gammaR_estimate (z : ℂ) :
    ‖(Complex.Gammaℝ z)⁻¹‖ ≤ Real.exp (4 * (1 + ‖z‖)^2) := by
  rw [Complex.Gammaℝ_def, mul_inv, norm_mul, norm_inv,
    Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, Real.rpow_def_of_pos Real.pi_pos,
    ← Real.exp_neg, Complex.div_ofNat_re, Complex.neg_re]
  refine le_trans (mul_le_mul_of_nonneg_left (reciprocal_estimate (z / 2))
    (Real.exp_pos _).le) ?_
  rw [← Real.exp_add, Real.exp_le_exp, norm_div, Complex.norm_two]
  have hp : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hp' : Real.log Real.pi ≤ 3 := by
    linarith [Real.log_le_sub_one_of_pos Real.pi_pos, Real.pi_le_four]
  have hb := (mul_le_mul_of_nonneg_left (Complex.re_le_norm z) hp).trans
    (mul_le_mul_of_nonneg_right hp' (norm_nonneg z))
  nlinarith only [hb, norm_nonneg z, sq_nonneg ‖z‖]

theorem G_inv_growth : ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ,
    ‖(G z)⁻¹‖ ≤ Real.exp (B * (1 + ‖z‖)^2) := by
  refine ⟨2028, by norm_num, ?_⟩
  intro z
  have h (a : ℂ) (ha : ‖a‖ ≤ 12) :
      ‖(Complex.Gammaℝ (z+a))⁻¹‖ ≤ Real.exp (4 * (13 * (1 + ‖z‖))^2) := by
    refine (gammaR_estimate _).trans (Real.exp_le_exp.mpr ?_)
    have hb : 1 + ‖z+a‖ ≤ 13 * (1 + ‖z‖) := by
      linarith [norm_add_le z a, norm_nonneg z]
    gcongr
  rw [G, mul_inv, mul_inv, norm_mul, norm_mul]
  refine (mul_le_mul (mul_le_mul (h 1 (by norm_num)) (h 11 (by norm_num))
    (norm_nonneg _) (Real.exp_pos _).le) (h 12 (by norm_num)) (norm_nonneg _)
    (by positivity)).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  exact le_of_eq (by ring)

end Shim08

namespace Shim08
open Set Filter Topology

noncomputable def strip := {s : ℂ | 0 < s.re ∧ s.re < 2}

theorem open_strip : IsOpen strip :=
  (isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re (continuous_const (y := (2 : ℝ))))

-- Extend the strip quotient using the two half planes where the divisor has no zeros.
theorem glue (R g V : ℂ → ℂ) (hR : Differentiable ℂ R) (hg : Differentiable ℂ g)
    (eR : ∀ s : ℂ, R (1-s) = R s) (eg : ∀ s : ℂ, g (1-s) = g s)
    (hn : ∀ s : ℂ, 1 ≤ s.re → g s ≠ 0)
    (hV : DifferentiableOn ℂ V strip) (he : ∀ s ∈ strip, R s = g s * V s) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ (∀ s, R s = g s * H s) ∧
      ∀ s : ℂ, H (1-s) = H s := by
  classical
  have outside (s : ℂ) (hs : s ∉ strip) : g s ≠ 0 := by
    by_cases e : 1 ≤ s.re
    · exact hn s e
    rw [← eg]
    apply hn
    simp only [Complex.sub_re, Complex.one_re]
    change ¬ (0 < s.re ∧ s.re < 2) at hs
    by_contra! h
    exact hs ⟨by linarith, by linarith⟩
  let H := fun s => if s ∈ strip then V s else R s / g s
  have eid (s : ℂ) : R s = g s * H s := by
    dsimp only [H]
    split
    · exact he s ‹_›
    · exact (mul_div_cancel₀ _ (outside s ‹_›)).symm
  have hd : Differentiable ℂ H := by
    intro s
    by_cases h : s ∈ strip
    · refine (hV.differentiableAt (open_strip.mem_nhds h)).congr_of_eventuallyEq ?_
      filter_upwards [open_strip.mem_nhds h] with t ht using ite_eq_left ht
    · refine ((hR s).div (hg s) (outside s h)).congr_of_eventuallyEq ?_
      filter_upwards [(hg s).continuousAt.eventually_ne (outside s h)] with t ht
      exact (eq_div_iff ht).mpr ((mul_comm _ _).trans (eid t).symm)
  refine ⟨H, hd, eid, ?_⟩
  have hl : Differentiable ℂ (fun s : ℂ => H (1-s)) :=
    hd.comp (differentiable_const 1 |>.sub differentiable_id)
  have heq : (fun s : ℂ => H (1-s)) =ᶠ[𝓝 2] H := by
    have hs : ∀ᶠ s : ℂ in 𝓝 2, 1 < s.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hs] with s hs
    apply mul_left_cancel₀ (hn s hs.le)
    exact (congrArg (fun t => t * H (1-s)) (eg s).symm).trans
      (((eid (1-s)).symm.trans (eR s)).trans (eid s))
  exact congrFun ((hl.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    (hd.differentiableOn.analyticOnNhd isOpen_univ) heq)

theorem combine (A B : ℂ → ℂ)
    (ha : ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℂ, ‖A z‖ ≤ Real.exp (c * (1 + ‖z‖)^2))
    (hb : ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℂ, ‖B z‖ ≤ Real.exp (c * (1 + ‖z‖)^2)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℂ, ‖A z‖ + ‖B z‖ ≤ Real.exp (c * (1 + ‖z‖)^2) := by
  obtain ⟨a, ha, ea⟩ := ha
  obtain ⟨b, hb, eb⟩ := hb
  refine ⟨1+a+b, by positivity, fun z => ?_⟩
  let r := (1 + ‖z‖)^2
  have hr : 1 ≤ r := by unfold r; nlinarith [norm_nonneg z]
  have hc : 2 ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
  have h1 : ‖A z‖ ≤ Real.exp ((a+b)*r) :=
    (ea z).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (by linarith)))
  have h2 : ‖B z‖ ≤ Real.exp ((a+b)*r) :=
    (eb z).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (by linarith)))
  change _ ≤ Real.exp ((1+a+b)*r)
  rw [show (1+a+b)*r = r + (a+b)*r by ring, Real.exp_add]
  linarith [mul_le_mul_of_nonneg_right hc (Real.exp_pos ((a+b)*r)).le]

end Shim08

namespace Shim08

open Metric Set Real MeromorphicOn InnerProductSpace

theorem safe_radius {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hfin : ∀ x, meromorphicOrderAt g x ≠ ⊤) {r : ℝ} (hr : 0 < r) :
    ∃ R : ℝ, 2*r < R ∧ R < 3*r ∧ ∀ w ∈ sphere (0 : ℂ) R, g w ≠ 0 := by
  let U := closedBall (0 : ℂ) (3*r)
  have hm : MeromorphicOn g U := fun x _ => (hg.analyticAt x).meromorphicAt
  have hs := (divisor g U).finiteSupport (isCompact_closedBall ..)
  obtain ⟨R, hR, hn⟩ := (Set.Ioo_infinite (show 2*r < 3*r by linarith)).exists_notMem_finite
    (hs.image (fun x => ‖x‖))
  refine ⟨R, hR.1, hR.2, ?_⟩
  intro w hw
  have hwR : ‖w‖ = R := mem_sphere_zero_iff_norm.mp hw
  have hwU : w ∈ U := mem_closedBall_zero_iff.mpr (hwR.le.trans hR.2.le)
  apply (hg.analyticAt w).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp
  have hd : divisor g U w = 0 := by
    by_contra h
    exact hn ⟨w, h, hwR⟩
  rw [hm.divisor_apply hwU, WithTop.untop₀_eq_zero] at hd
  exact hd.resolve_right (hfin w)

theorem same_boundary_norm {g G : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : Differentiable ℂ g) (hbd : ∀ w ∈ sphere (0 : ℂ) R, g w ≠ 0)
    (D : Complex.ECanonicalDecomp g G R) (w : ℂ) (hw : w ∈ sphere (0 : ℂ) R) :
    ‖G w‖ = ‖g w‖ := by
  have hw' := sphere_subset_closedBall hw
  have h₀ (x : ℂ) (hx : x ∈ sphere (0 : ℂ) R) : meromorphicOrderAt g x = 0 :=
    (hg.analyticAt x).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (hbd x hx)
  have h₁ : (∑ᶠ i : ℂ, (divisor g (ball 0 R) i : ℝ) *
      Real.log ‖Complex.canonicalFactor R i w‖) = 0 := by
    apply finsum_eq_zero_of_forall_eq_zero
    intro i
    by_cases hi : i ∈ ball (0 : ℂ) R
    · rw [Complex.norm_canonicalFactor_eval_circle_eq_one hi hw, log_one, mul_zero]
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hi, Int.cast_zero, zero_mul]
  have h₂ : (∑ᶠ i : ℂ, (divisor g (sphere 0 R) i : ℝ) * Real.log ‖w-i‖) = 0 := by
    have hm : MeromorphicOn g (sphere 0 R) := fun i _ => (hg.analyticAt i).meromorphicAt
    apply finsum_eq_zero_of_forall_eq_zero
    intro i
    by_cases hi : i ∈ sphere (0 : ℂ) R
    · simp [hm.divisor_apply hi, h₀ i hi]
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hi, Int.cast_zero, zero_mul]
  have hl : Real.log ‖G w‖ = Real.log ‖g w‖ := by
    rw [D.log_norm_eq hw' (h₀ w hw) hR, h₁, h₂, sub_zero, zero_add,
      (hg.analyticAt w).meromorphicTrailingCoeffAt_of_ne_zero (hbd w hw)]
  rw [← Real.exp_log (norm_pos_iff.mpr (D.ne_zero w hw')),
    ← Real.exp_log (norm_pos_iff.mpr (hbd w hw)), hl]

theorem half_harnack {u : ℂ → ℝ} {z : ℂ} {R : ℝ}
    (hu : HarmonicOnNhd u (closedBall 0 R)) (hpos : ∀ w ∈ sphere (0 : ℂ) R, 0 ≤ u w)
    (hz : 2*‖z‖ < R) : u z ≤ 3 * u 0 := by
  have hr : ‖z‖ < R := by linarith [norm_nonneg z]
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg _) hr
  have hb : z ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr hr
  have hn : z ∉ sphere (0 : ℂ) |R| := by
    rw [abs_of_pos hR, mem_sphere_zero_iff_norm]
    exact hr.ne
  have hc : ContinuousOn u (sphere (0 : ℂ) |R|) := by
    rw [abs_of_pos hR]
    exact hu.continuousOn.mono sphere_subset_closedBall
  have hK := Complex.continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere hn)
  have he : circleAverage u 0 R = u 0 :=
    InnerProductSpace.HarmonicOnNhd.circleAverage_eq (by rwa [abs_of_pos hR])
  calc
    u z = circleAverage ((Complex.re ∘ herglotzRieszKernel 0 z) • u) 0 R :=
      (hu.circleAverage_re_herglotzRieszKernel_smul hb).symm
    _ ≤ circleAverage ((3 : ℝ) • u) 0 R := by
      refine Real.circleAverage_mono (hK.smul hc).circleIntegrable'
        (continuousOn_const.smul hc).circleIntegrable' ?_
      intro w hw
      rw [abs_of_pos hR] at hw
      apply mul_le_mul_of_nonneg_right _ (hpos w hw)
      refine (re_herglotzRieszKernel_le hw hb).trans ?_
      rw [sub_zero, div_le_iff₀ (sub_pos.mpr hr)]
      linarith
    _ = 3 * u 0 := by rw [circleAverage_smul, he, smul_eq_mul]

theorem boundary_max {F : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ F (closedBall 0 R))
    (hb : ∀ w ∈ sphere (0 : ℂ) R, ‖F w‖ ≤ M) {z : ℂ} (hz : z ∈ closedBall 0 R) :
    ‖F z‖ ≤ M := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := closedBall (0 : ℂ) R) isBounded_closedBall ?_ ?_ (subset_closure hz)
  · apply DifferentiableOn.diffContOnCl
    rwa [isClosed_closedBall.closure_eq]
  · rwa [frontier_closedBall _ hR.ne']

-- Remove zeros from the denominator while retaining its boundary norm.
-- Harnack controls the remaining denominator on the smaller disk.
theorem quotient_disk {g h G : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hg : Differentiable ℂ g) (hh : Differentiable ℂ h) (hg0 : g 0 = 1)
    (hbd : ∀ w ∈ sphere (0 : ℂ) R, g w ≠ 0)
    (D : Complex.ECanonicalDecomp g G R)
    (bd : ∀ w ∈ sphere (0 : ℂ) R, ‖g w * h w‖ + ‖g w‖ ≤ Real.exp M)
    (z : ℂ) (hz : 2*‖z‖ < R) : ‖h z‖ ≤ Real.exp (3*M) := by
  have hd := D.analyticOnNhd.differentiableOn
  have eq := same_boundary_norm hR hg hbd D
  have h0 : (0 : ℂ) ∈ closedBall 0 R := mem_closedBall_self hR.le
  have h0G : 1 ≤ ‖G 0‖ := by
    have hb : ∀ w ∈ sphere (0 : ℂ) R, ‖(g / G) w‖ ≤ 1 := by
      intro w hw
      rw [Pi.div_apply, norm_div, eq w hw, div_self (norm_ne_zero_iff.mpr (hbd w hw))]
    have h₁ := boundary_max hR (hg.differentiableOn.div hd D.ne_zero) hb h0
    rwa [Pi.div_apply, norm_div, hg0, norm_one, div_le_iff₀ (norm_pos_iff.mpr (D.ne_zero 0 h0)),
      one_mul] at h₁
  have hz' : z ∈ closedBall (0 : ℂ) R :=
    mem_closedBall_zero_iff.mpr (by linarith [norm_nonneg z])
  have hprod : ‖G z * h z‖ ≤ Real.exp M := by
    apply boundary_max hR (hd.mul hh.differentiableOn) _ hz'
    intro w hw
    rw [Pi.mul_apply, norm_mul, eq w hw, ← norm_mul]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (bd w hw)
  let u := fun w => M - Real.log ‖G w‖
  have hu : HarmonicOnNhd u (closedBall 0 R) := fun w hw =>
    (harmonicAt_const M).sub ((D.analyticOnNhd w hw).harmonicAt_log_norm (D.ne_zero w hw))
  have hb : ∀ w ∈ sphere (0 : ℂ) R, 0 ≤ u w := by
    intro w hw
    apply sub_nonneg.mpr
    rw [eq w hw, Real.log_le_iff_le_exp (norm_pos_iff.mpr (hbd w hw))]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (bd w hw)
  have hu' := half_harnack hu hb hz
  by_cases hzero : h z = 0
  · rw [hzero, norm_zero]
    exact (Real.exp_pos _).le
  have hp := norm_pos_iff.mpr (D.ne_zero z hz')
  have hq := norm_pos_iff.mpr hzero
  rw [norm_mul, ← Real.log_le_iff_le_exp (mul_pos hp hq), Real.log_mul hp.ne' hq.ne'] at hprod
  rw [← Real.log_le_iff_le_exp hq]
  dsimp [u] at hu'
  linarith only [hprod, hu', Real.log_nonneg h0G]

theorem quot_growth (f g h : ℂ → ℂ) (_hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hh : Differentiable ℂ h) (hg0 : g 0 = 1) (he : ∀ z, f z = g z * h z)
    (bd : ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, ‖f z‖ + ‖g z‖ ≤ Real.exp (B * (1 + ‖z‖)^2)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, ‖h z‖ ≤ Real.exp (B * (1 + ‖z‖)^2) := by
  obtain ⟨B,hB,hbound⟩ := bd
  have hm : Meromorphic g := fun w => (hg.analyticAt w).meromorphicAt
  have hfin : ∀ w, meromorphicOrderAt g w ≠ ⊤ := by
    apply hm.exists_meromorphicOrderAt_ne_top_iff_forall.mp
    refine ⟨0, ?_⟩
    rw [(hg.analyticAt 0).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (by simp [hg0])]
    simp
  refine ⟨48 * B, by positivity, ?_⟩
  intro z
  obtain ⟨R,hz,hr,hbd⟩ := safe_radius hg hfin (show 0 < 1 + ‖z‖ by positivity)
  have hR : 0 < R := by linarith [norm_nonneg z]
  have hmR : MeromorphicOn g (closedBall 0 R) := fun w _ => hm w
  obtain ⟨G, D⟩ := hmR.exists_ecanonicalDecomp fun w => hfin w
  have hb : ∀ w ∈ sphere (0 : ℂ) R, ‖g w * h w‖ + ‖g w‖ ≤ Real.exp (B * (1 + R)^2) := by
    intro w hw
    simpa only [he w, mem_sphere_zero_iff_norm.mp hw] using hbound w
  refine (quotient_disk hR hg hh hg0 hbd D hb z (by linarith)).trans (Real.exp_le_exp.mpr ?_)
  calc
    _ ≤ 3 * (B * (4 * (1 + ‖z‖))^2) := by gcongr; linarith [norm_nonneg z]
    _ = _ := by ring

end Shim08

namespace Shim08
open ThetaReflection
open Conjectures.Goldbach.Shimura1975ExceptionalPoleCancellation_aux

theorem invG_diff : Differentiable ℂ (fun s => (G s)⁻¹) := by
  have ha (a : ℂ) : Differentiable ℂ (fun z => (Complex.Gammaℝ (z+a))⁻¹) :=
    Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const a)
  simp only [G, mul_inv]
  exact ((ha 1).mul (ha 11)).mul (ha 12)

theorem both_bounds (H : ℂ → ℂ)
    (hh : ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℂ, ‖H z‖ ≤ Real.exp (c * (1 + ‖z‖)^2)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℂ, ‖H z‖ + ‖H z * (G z)⁻¹‖ ≤ Real.exp (c * (1 + ‖z‖)^3) := by
  have hL : ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℂ,
      ‖H z * (G z)⁻¹‖ ≤ Real.exp (c * (1 + ‖z‖)^2) := by
    obtain ⟨a,ha,ea⟩ := hh
    obtain ⟨b,hb,eb⟩ := G_inv_growth
    refine ⟨a+b, by positivity, fun z => ?_⟩
    rw [norm_mul, add_mul, Real.exp_add]
    exact mul_le_mul (ea z) (eb z) (norm_nonneg _) (Real.exp_pos _).le
  obtain ⟨c,hc,ec⟩ := combine H (fun z => H z * (G z)⁻¹) hh hL
  refine ⟨c,hc,fun z => (ec z).trans (Real.exp_le_exp.mpr ?_)⟩
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg z)) (by decide : 2 ≤ 3)) hc

-- Compare the two expressions on the overlap, divide by xi, and reflect.
theorem assemble
    (rankin : ∀ s : ℂ, 1 < s.re → ∃ l : ℂ,
      HasProd (ShimuraSS.fac s) l ∧ R s = xi s * G s * l)
    (W : ℂ → ℂ) (hW : DifferentiableOn ℂ W strip)
    (cmp : ∀ s : ℂ, 1 < s.re → s.re < 2 → ∀ l : ℂ,
      HasProd (ShimuraSS.fac s) l → G s * l = W s * (Shim.U s + P s)) :
    ∃ L H : ℂ → ℂ, Differentiable ℂ L ∧ Differentiable ℂ H ∧
      (∀ s : ℂ, 1 < s.re → HasProd (ShimuraSS.fac s) (L s) ∧ H s = G s * L s) ∧
      (∀ s : ℂ, H (1-s) = H s) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, ‖H s‖ + ‖L s‖ ≤ Real.exp (B * (1 + ‖s‖)^3)) := by
  obtain ⟨_,hR,hr,hb⟩ := ThetaReflection.finish
  have hxi : Differentiable ℂ xi := by
    have hz := differentiable_completedZeta₀
    unfold xi
    fun_prop
  have hu : DifferentiableOn ℂ Shim.U strip :=
    fun _ hs => (Shim.diff_U hs.1 hs.2).differentiableWithinAt
  have hc : ∀ s : ℂ, 1 < s.re → s.re < 2 → R s = xi s * W s * (Shim.U s + P s) := by
    intro s hs ht
    obtain ⟨l,hl,h⟩ := rankin s hs
    rw [h, mul_assoc, cmp s hs ht l hl, mul_assoc]
  obtain ⟨V,hV,hv⟩ := Conjectures.Goldbach.Shimura1975ExceptionalPoleCancellation.2
    R W Shim.U hR.differentiableOn hW hu hc
  obtain ⟨H,hH,he,hsym⟩ := glue R xi V hR hxi hr xi_symm xi_ne hV hv
  have hh := quot_growth R xi H hR hxi hH (by simp [xi]) he (combine R xi hb xi_growth)
  refine ⟨fun s => H s * (G s)⁻¹, H, hH.mul invG_diff, hH, ?_, hsym, both_bounds H hh⟩
  intro s hs
  obtain ⟨l,hl,heq⟩ := rankin s hs
  have hG : G s ≠ 0 := by
    unfold G
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    all_goals apply Complex.Gammaℝ_ne_zero_of_re_pos; simp; linarith
  have h : H s = G s * l := by
    apply mul_left_cancel₀ (xi_ne s hs.le)
    rw [← he, heq, mul_assoc]
  have eq : H s * (G s)⁻¹ = l := by rw [h, mul_comm (G s), mul_assoc, mul_inv_cancel₀ hG, mul_one]
  dsimp only
  rw [eq]
  exact ⟨hl,h⟩

noncomputable def W (a s : ℂ) :=
  G s * (4 * (Real.pi : ℂ))^(s+11) / (a * Complex.Gamma (s+11))

theorem W_diff (a : ℂ) (ha : a ≠ 0) : DifferentiableOn ℂ (W a) strip := by
  intro s hs
  have hp := hs.1
  have hg : G s ≠ 0 := by
    unfold G
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    all_goals apply Complex.Gammaℝ_ne_zero_of_re_pos; simp; linarith
  have hG : DifferentiableAt ℂ G s := by
    have hd : DifferentiableAt ℂ (G⁻¹)⁻¹ s := (invG_diff s).inv (inv_ne_zero hg)
    rwa [inv_inv] at hd
  have hc : DifferentiableAt ℂ (fun z : ℂ => (4 * (Real.pi : ℂ))^(z+11)) s :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl (by exact mul_ne_zero (by norm_num) pi_ne))
  have hn : 0 < (s+11).re := by simp; linarith
  have hd : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z+11)) s :=
    (gaDiff (s := s+11) hn).comp s (by fun_prop)
  exact ((hG.mul hc).div (hd.const_mul a)
    (mul_ne_zero ha (Complex.Gamma_ne_zero_of_re_pos hn))).differentiableWithinAt

theorem compare_factor (a : ℂ) (ha : a ≠ 0) (s : ℂ) (hs : 1 < s.re)
    (l : ℂ) (h : Shim.U s + P s =
      a * Complex.Gamma (s+11) / (4 * (Real.pi : ℂ))^(s+11) * l) :
    G s * l = W a s * (Shim.U s + P s) := by
  have hp : (4 * (Real.pi : ℂ))^(s+11) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (by norm_num) pi_ne))
  have hn : Complex.Gamma (s+11) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  rw [W, h]
  field_simp

end Shim08

theorem Conjectures.Goldbach.Shimura1975EntireQuotientGrowth : (by
  classical
  exact
    let tau (n : ℕ) : ℤ :=
      (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1)
    let fac := fun (s : ℂ) (p : ℕ) =>
      if Nat.Prime p then
        let u := (p : ℂ) ^ (-s)
        ((1 - u) * (1 - ((tau p : ℂ)^2 / (p : ℂ)^11 - 2) * u + u^2))⁻¹
      else (1 : ℂ)
    let G := fun s : ℂ => Complex.Gammaℝ (s+1) * Complex.Gammaℝ (s+11) * Complex.Gammaℝ (s+12)
    ∃ L H : ℂ → ℂ, Differentiable ℂ L ∧ Differentiable ℂ H ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fac s) (L s) ∧ H s = G s * L s) ∧
      (∀ s : ℂ, H (1-s) = H s) ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, ‖H s‖ + ‖L s‖ ≤ Real.exp (B * (1 + ‖s‖)^3))) := by
  obtain ⟨a,ha,h⟩ := Conjectures.Goldbach.Shimura1975ZagierFirstCoefficient
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  apply Shim08.assemble (fun s hs => (Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding s hs).2) (Shim08.W a) (Shim08.W_diff a ha')
  intro s hs ht l hl
  obtain ⟨l',hl',hc⟩ := h s hs ht
  have hu : HasSum (Shim.original s) (Shim.U s) := by
    rw [Shim.orig_eq hs]
    exact Shim.has_W (zero_lt_one.trans hs) ht
  have he : l = l' := hl.unique hl'
  subst l'
  apply Shim08.compare_factor a ha' s hs l
  exact eq_sub_iff_add_eq.mp (hu.unique hc)
