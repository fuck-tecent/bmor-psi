import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Analysis.Calculus.MeanValue

open scoped BigOperators Topology Classical

namespace RefuteP043

/-! ### Part 1: Exponential Dirichlet kernel `expNeg` and elementary complex bounds -/

noncomputable def expNeg (M : ℕ) (s : ℂ) : ℂ :=
  Complex.exp (-(Real.log (M : ℝ) : ℂ) * s)

lemma expNeg_ofReal {M : ℕ} (hM : 1 ≤ M) (σ : ℝ) :
    expNeg M (σ : ℂ) = ((((M : ℝ) ^ ((-σ) : ℝ)) : ℝ) : ℂ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  unfold expNeg
  rw [Real.rpow_def_of_pos hMpos, Complex.ofReal_exp]
  congr 1; push_cast; ring

lemma norm_expNeg {M : ℕ} (hM : 1 ≤ M) (s : ℂ) :
    ‖expNeg M s‖ = ((M : ℝ) ^ ((-s.re) : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  unfold expNeg
  rw [Complex.norm_exp, Real.rpow_def_of_pos hMpos]
  congr 1
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
    Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
  ring

lemma expNeg_eq_cpow {M : ℕ} (hM : 1 ≤ M) (s : ℂ) :
    expNeg M s = ((M : ℂ)) ^ (-s) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  unfold expNeg
  rw [Complex.cpow_def_of_ne_zero hMne, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hMpos.le]
  congr 1; ring

lemma expNeg_pow {M k : ℕ} (s : ℂ) :
    expNeg (M ^ k) s = expNeg M ((k : ℂ) * s) := by
  unfold expNeg
  rw [Nat.cast_pow, Real.log_pow]
  congr 1; push_cast; ring

lemma hasDerivAt_expNeg (M : ℕ) (s : ℂ) :
    HasDerivAt (expNeg M) (-(Real.log (M : ℝ) : ℂ) * expNeg M s) s := by
  unfold expNeg
  have h1 : HasDerivAt (fun z : ℂ => -(Real.log (M : ℝ) : ℂ) * z) (-(Real.log (M : ℝ) : ℂ)) s := by
    simpa using (hasDerivAt_id s).const_mul (-(Real.log (M : ℝ) : ℂ))
  simpa [mul_comm] using h1.cexp

lemma differentiable_expNeg (M : ℕ) : Differentiable ℂ (expNeg M) :=
  fun s => (hasDerivAt_expNeg M s).differentiableAt

lemma iteratedDeriv_expNeg (M : ℕ) (k : ℕ) :
    iteratedDeriv k (expNeg M) = fun s => (-(Real.log (M : ℝ) : ℂ)) ^ k * expNeg M s := by
  induction k with
  | zero => ext s; simp
  | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      ext s
      have hd : HasDerivAt (fun z : ℂ => (-(Real.log (M : ℝ) : ℂ)) ^ k * expNeg M z)
          ((-(Real.log (M : ℝ) : ℂ)) ^ k * (-(Real.log (M : ℝ) : ℂ) * expNeg M s)) s :=
        (hasDerivAt_expNeg M s).const_mul _
      rw [hd.deriv, pow_succ]; ring

lemma norm_expNeg_sub_le {a : ℕ} (ha : 1 ≤ a) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖expNeg a s - expNeg (a + 1) s‖ ≤ ‖s‖ * ((a : ℝ) ^ ((-s.re - 1) : ℝ)) := by
  let f : ℝ → ℂ := fun t => Complex.exp (-(Real.log t : ℂ) * s)
  have hfa : f (a : ℝ) = expNeg a s := rfl
  have hfb : f ((a : ℝ) + 1) = expNeg (a + 1) s := by
    dsimp only [f, expNeg]; push_cast; rfl
  rw [← hfa, ← hfb, norm_sub_rev]
  have hd : ∀ t ∈ Set.Icc (a : ℝ) ((a : ℝ) + 1),
      HasDerivWithinAt f (-(s / (t : ℂ)) * f t) (Set.Icc (a : ℝ) ((a : ℝ) + 1)) t := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le (by exact_mod_cast ha) ht.1
    have hlog : HasDerivAt (fun u : ℝ => Real.log u) t⁻¹ t := Real.hasDerivAt_log htpos.ne'
    have hlogC : HasDerivAt (fun u : ℝ => (Real.log u : ℂ)) ((t⁻¹ : ℝ) : ℂ) t :=
      hlog.ofReal_comp
    have hmul : HasDerivAt (fun u : ℝ => -(Real.log u : ℂ) * s) (-((t⁻¹ : ℝ) : ℂ) * s) t :=
      (hlogC.neg).mul_const s
    have hexp : HasDerivAt f (f t * (-((t⁻¹ : ℝ) : ℂ) * s)) t := hmul.cexp
    have hEq : f t * (-((t⁻¹ : ℝ) : ℂ) * s) = -(s / (t : ℂ)) * f t := by
      rw [Complex.ofReal_inv, div_eq_mul_inv]; ring
    rw [hEq] at hexp
    exact hexp.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (a : ℝ) ((a : ℝ) + 1),
      ‖-(s / (t : ℂ)) * f t‖ ≤ ‖s‖ * ((a : ℝ) ^ ((-s.re - 1) : ℝ)) := by
    intro t ht
    have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have htpos : 0 < t := lt_of_lt_of_le hapos ht.1
    rw [norm_mul, norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg htpos.le]
    have hft : ‖f t‖ = (t ^ ((-s.re) : ℝ)) := by
      dsimp only [f]
      rw [Complex.norm_exp, Real.rpow_def_of_pos htpos]
      congr 1
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
        Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
      ring
    rw [hft, div_mul_eq_mul_div, mul_div_assoc]
    have hpow : (t ^ ((-s.re) : ℝ)) / t = (t ^ ((-s.re - 1) : ℝ)) := by
      rw [Real.rpow_sub htpos, Real.rpow_one]
    rw [hpow]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
    rw [show -s.re - 1 = -(s.re + 1) by ring, Real.rpow_neg htpos.le, Real.rpow_neg hapos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hapos _)
      (Real.rpow_le_rpow hapos.le ht.1 (by linarith))
  have hmv := (convex_Icc (a : ℝ) ((a : ℝ) + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hbound (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
  have hdist : ‖((a : ℝ) + 1) - (a : ℝ)‖ = 1 := by norm_num
  simpa [hdist] using hmv

lemma norm_expNeg_odd_sub_le {p m : ℕ} (hp : 3 ≤ p) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖(expNeg ((p + 1) ^ (2 * m + 1)) s - expNeg (p ^ (2 * m + 1)) s) / ((2 * m + 1 : ℕ) : ℂ)‖ ≤
      ‖s‖ * ((p : ℝ) ^ ((-(((2 * m + 1 : ℕ) : ℝ) * s.re) - 1) : ℝ)) := by
  have hp1 : 1 ≤ p := by omega
  have hpos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
  rw [expNeg_pow, expNeg_pow, norm_div, Complex.norm_natCast, norm_sub_rev]
  have hs' : 0 ≤ (((2 * m + 1 : ℕ) : ℂ) * s).re := by
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    exact mul_nonneg hpos.le hs
  have hbd := norm_expNeg_sub_le hp1 hs'
  have hnorm : ‖((2 * m + 1 : ℕ) : ℂ) * s‖ = ((2 * m + 1 : ℕ) : ℝ) * ‖s‖ := by
    rw [norm_mul, Complex.norm_natCast]
  have hre : (((2 * m + 1 : ℕ) : ℂ) * s).re = ((2 * m + 1 : ℕ) : ℝ) * s.re := by
    simp [Complex.mul_re]
  rw [hnorm, hre] at hbd
  rw [div_le_iff₀ hpos]
  linarith

/-! ### Part 2: Topology of half-plane minus `{1}` and nonvanishing of `riemannZeta` on `(0, 1)` -/

lemma isOpen_halfPlane_sdiff_one (a : ℝ) :
    IsOpen ({s : ℂ | a < s.re} \ {(1 : ℂ)}) :=
  (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton

lemma joinedIn_seg {U : Set ℂ} {x y : ℂ}
    (h : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → (1 - t) • x + t • y ∈ U) :
    JoinedIn U x y := by
  refine ⟨⟨⟨fun t => (1 - (t : ℝ)) • x + (t : ℝ) • y, by fun_prop⟩, ?_, ?_⟩, ?_⟩
  · simp
  · simp
  · intro t; exact h t t.2

lemma isPreconnected_halfPlane_sdiff_one {a : ℝ} (ha : a < 1) :
    IsPreconnected ({s : ℂ | a < s.re} \ {(1 : ℂ)}) := by
  set Ω : Set ℂ := {s : ℂ | a < s.re} \ {(1 : ℂ)}
  let base : ℂ := (2 : ℂ) + Complex.I
  have hbase : base ∈ Ω := by
    refine ⟨?_, ?_⟩
    · show a < base.re; simp [base]; linarith
    · intro h
      have := congrArg Complex.im h
      simp [base] at this
  have hjoin : ∀ z ∈ Ω, JoinedIn Ω z base := by
    intro z hz
    have hre : a < z.re := hz.1
    have hne : z ≠ 1 := hz.2
    by_cases him : z.im ≠ 0
    · -- Segment z → (2, z.im) → (2, 1)
      let mid : ℂ := (2 : ℂ) + (z.im : ℂ) * Complex.I
      have h1 : JoinedIn Ω z mid := joinedIn_seg fun t ht => by
        refine ⟨?_, ?_⟩
        · show a < ((1 - t) • z + t • mid).re
          simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, mid, Complex.re_ofNat, Complex.I_re, mul_zero, add_zero]
          by_cases ht0 : t = 0
          · subst ht0; linarith
          · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
            nlinarith [ht.1, ht.2, ha, hre]
        · intro h
          have hi := congrArg Complex.im h
          simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, mid, Complex.im_ofNat, Complex.I_im, mul_one,
            Complex.one_im] at hi
          apply him; linarith
      have h2 : JoinedIn Ω mid base := joinedIn_seg fun t ht => by
        refine ⟨?_, ?_⟩
        · show a < ((1 - t) • mid + t • base).re
          simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, mid, base, Complex.re_ofNat, Complex.I_re,
            mul_zero, add_zero]
          linarith
        · intro h
          have hr := congrArg Complex.re h
          simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, mid, base, Complex.re_ofNat, Complex.I_re,
            mul_zero, add_zero, Complex.one_re] at hr
          linarith
      exact h1.trans h2
    · push Not at him
      have hne_re : z.re ≠ 1 := by
        intro hr; apply hne
        apply Complex.ext <;> simp [hr, him]
      rcases lt_or_gt_of_ne hne_re with hlt | hgt
      · -- z.re < 1: go vertically z → (z.re, 1) → (2, 1)
        let mid : ℂ := (z.re : ℂ) + Complex.I
        have h1 : JoinedIn Ω z mid := joinedIn_seg fun t ht => by
          refine ⟨?_, ?_⟩
          · show a < ((1 - t) • z + t • mid).re
            simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, mid, Complex.I_re, add_zero]
            linarith
          · intro h
            have hr := congrArg Complex.re h
            simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, mid, Complex.I_re, add_zero, Complex.one_re] at hr
            linarith
        have h2 : JoinedIn Ω mid base := joinedIn_seg fun t ht => by
          refine ⟨?_, ?_⟩
          · show a < ((1 - t) • mid + t • base).re
            simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, mid, base, Complex.re_ofNat, Complex.I_re, add_zero]
            nlinarith [ht.1, ht.2]
          · intro h
            have hi := congrArg Complex.im h
            simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, add_zero, mid, base, Complex.im_ofNat, Complex.I_im,
              Complex.one_im] at hi
            linarith
        exact h1.trans h2
      · -- z.re > 1: go straight to base (re > 1 everywhere!)
        exact joinedIn_seg fun t ht => by
          refine ⟨?_, ?_⟩
          · show a < ((1 - t) • z + t • base).re
            simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, base, Complex.re_ofNat, Complex.I_re, add_zero]
            nlinarith [ht.1, ht.2]
          · intro h
            have hr := congrArg Complex.re h
            simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, base, Complex.re_ofNat, Complex.I_re, add_zero,
              Complex.one_re] at hr
            by_cases ht0 : t = 0
            · subst ht0; linarith
            · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
              nlinarith [ht.1, ht.2, hgt, hr]
  have hpc : IsPathConnected Ω := ⟨base, hbase, fun z hz => (hjoin z hz).symm⟩
  exact hpc.isConnected.isPreconnected

lemma riemannZeta_ne_zero_of_Ioo {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    riemannZeta (σ : ℂ) ≠ 0 := by
  let eta : ℂ → ℂ := fun s => ∑' k : ℕ, (expNeg (2 * k + 1) s - expNeg (2 * k + 2) s)
  have heta_diff : DifferentiableOn ℂ eta {s : ℂ | 0 < s.re} := by
    intro z hz
    have hre : 0 < z.re := hz
    set r : ℝ := z.re / 2
    have hr : 0 < r := by positivity
    have hsum_u : Summable (fun k : ℕ => (‖z‖ + r) * (((2 * k + 1 : ℕ) : ℝ) ^ ((-r - 1) : ℝ))) := by
      have hp : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (1 + r)) := by
        simpa [one_div] using Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + r)
      refine (hp.comp_injective (fun a b h => by dsimp only at h; omega : Function.Injective (fun k => 2 * k + 1))).mul_left (‖z‖ + r) |>.congr fun k => ?_
      dsimp only [Function.comp_apply]
      rw [one_div, ← Real.rpow_neg (by positivity)]
      congr 2; ring
    have hdiff_ball : DifferentiableOn ℂ eta (Metric.ball z r) := by
      refine Complex.differentiableOn_tsum_of_summable_norm hsum_u
        (fun k => ((differentiable_expNeg (2 * k + 1)).sub (differentiable_expNeg (2 * k + 2))).differentiableOn)
        Metric.isOpen_ball fun k w hw => ?_
      have hdist : ‖w - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hw_re : r ≤ w.re := by
        have := (abs_lt.mp (lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)) hdist)).1
        dsimp only [r] at this ⊢; linarith
      have hw_norm : ‖w‖ ≤ ‖z‖ + r := by
        have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa [sub_add_cancel] using norm_add_le (w - z) z
        linarith
      have hbd := norm_expNeg_sub_le (a := 2 * k + 1) (by omega) (by linarith)
      have hmon : (((2 * k + 1 : ℕ) : ℝ) ^ ((-w.re - 1) : ℝ)) ≤
          (((2 * k + 1 : ℕ) : ℝ) ^ ((-r - 1) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ 2 * k + 1)) (by linarith)
      exact hbd.trans (mul_le_mul hw_norm hmon (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity))
    exact (hdiff_ball.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).differentiableWithinAt
  -- Identity (1 - 2^(1 - s)) * riemannZeta s = eta s for real x > 1
  have hreal_eq : ∀ x : ℝ, 1 < x →
      (1 - Complex.exp ((1 - (x : ℂ)) * (Real.log 2 : ℂ))) * riemannZeta (x : ℂ) = eta (x : ℂ) := by
    intro x hx
    have hsum_all : Summable (fun n : ℕ => expNeg (n + 1) (x : ℂ)) := by
      have hp : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ x) := by
        have := Real.summable_nat_rpow_inv.mpr hx
        exact (this.comp_injective Nat.succ_injective).congr fun n => by simp [one_div]
      refine Summable.of_norm (hp.congr fun n => ?_)
      rw [norm_expNeg (by omega), Complex.ofReal_re, one_div, ← Real.rpow_neg (by positivity)]
    have hzeta : riemannZeta (x : ℂ) = ∑' n : ℕ, expNeg (n + 1) (x : ℂ) := by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hx)]
      congr 1; ext n
      rw [expNeg_eq_cpow (by omega), Complex.cpow_neg, one_div]
      push_cast; rfl
    have hsum_odd : Summable (fun k : ℕ => expNeg (2 * k + 1) (x : ℂ)) :=
      hsum_all.comp_injective (fun a b h => by dsimp only at h; omega : Function.Injective (fun k => 2 * k))
    have hsum_even : Summable (fun k : ℕ => expNeg (2 * k + 2) (x : ℂ)) :=
      hsum_all.comp_injective (fun a b h => by dsimp only at h; omega : Function.Injective (fun k => 2 * k + 1))
    have hsplit : (∑' n : ℕ, expNeg (n + 1) (x : ℂ)) =
        (∑' k : ℕ, expNeg (2 * k + 1) (x : ℂ)) + (∑' k : ℕ, expNeg (2 * k + 2) (x : ℂ)) := by
      rw [← hsum_odd.tsum_add hsum_even]
      symm
      have heq_part : ∀ N : ℕ,
          ∑ k ∈ Finset.range N, (expNeg (2 * k + 1) (x : ℂ) + expNeg (2 * k + 2) (x : ℂ)) =
          ∑ n ∈ Finset.range (2 * N), expNeg (n + 1) (x : ℂ) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
            rw [Finset.sum_range_succ, ih, show 2 * (N + 1) = 2 * N + 1 + 1 by omega,
              Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
      have ht1 : Filter.Tendsto (fun N => ∑ k ∈ Finset.range N, (expNeg (2 * k + 1) (x : ℂ) + expNeg (2 * k + 2) (x : ℂ)))
          Filter.atTop (nhds (∑' k : ℕ, (expNeg (2 * k + 1) (x : ℂ) + expNeg (2 * k + 2) (x : ℂ)))) :=
        (hsum_odd.add hsum_even).hasSum.tendsto_sum_nat
      have ht2 : Filter.Tendsto (fun N => ∑ n ∈ Finset.range (2 * N), expNeg (n + 1) (x : ℂ))
          Filter.atTop (nhds (∑' n : ℕ, expNeg (n + 1) (x : ℂ))) :=
        hsum_all.hasSum.tendsto_sum_nat.comp (Filter.tendsto_atTop_mono (fun n => by dsimp only [id]; omega) Filter.tendsto_id)
      have ht1' : Filter.Tendsto (fun N => ∑ n ∈ Finset.range (2 * N), expNeg (n + 1) (x : ℂ))
          Filter.atTop (nhds (∑' k : ℕ, (expNeg (2 * k + 1) (x : ℂ) + expNeg (2 * k + 2) (x : ℂ)))) := by
        simpa [heq_part] using ht1
      exact tendsto_nhds_unique ht1' ht2
    have heven : (∑' k : ℕ, expNeg (2 * k + 2) (x : ℂ)) =
        expNeg 2 (x : ℂ) * (∑' n : ℕ, expNeg (n + 1) (x : ℂ)) := by
      rw [← tsum_mul_left]
      congr 1; ext k
      rw [expNeg_ofReal (by omega), expNeg_ofReal (by omega), expNeg_ofReal (by omega),
        ← Complex.ofReal_mul, ← Real.mul_rpow (by norm_num) (by positivity)]
      congr 2; push_cast; ring
    have heta_eq : eta (x : ℂ) = (∑' k : ℕ, expNeg (2 * k + 1) (x : ℂ)) - (∑' k : ℕ, expNeg (2 * k + 2) (x : ℂ)) :=
      hsum_odd.tsum_sub hsum_even
    have hexp2 : Complex.exp ((1 - (x : ℂ)) * (Real.log 2 : ℂ)) = 2 * expNeg 2 (x : ℂ) := by
      unfold expNeg
      rw [show (1 - (x : ℂ)) * (Real.log 2 : ℂ) = (Real.log 2 : ℂ) + (-(Real.log (2 : ℝ) : ℂ) * (x : ℂ)) by
        ring, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
      push_cast; rfl
    have hodd : (∑' k : ℕ, expNeg (2 * k + 1) (x : ℂ)) =
        (∑' n : ℕ, expNeg (n + 1) (x : ℂ)) - expNeg 2 (x : ℂ) * (∑' n : ℕ, expNeg (n + 1) (x : ℂ)) := by
      rw [← heven, hsplit]; ring
    rw [hexp2, hzeta, heta_eq, hodd, heven]; ring
  -- Analytic continuation on {s | 0 < s.re} \ {1}
  set Ω : Set ℂ := {s : ℂ | 0 < s.re} \ {(1 : ℂ)}
  let lhs : ℂ → ℂ := fun s => (1 - Complex.exp ((1 - s) * (Real.log 2 : ℂ))) * riemannZeta s
  have hlhs_an : AnalyticOnNhd ℂ lhs Ω := by
    refine DifferentiableOn.analyticOnNhd ?_ (isOpen_halfPlane_sdiff_one 0)
    intro s hs
    have h1 : DifferentiableAt ℂ (fun z : ℂ => 1 - Complex.exp ((1 - z) * (Real.log 2 : ℂ))) s := by
      fun_prop
    exact (h1.mul (differentiableAt_riemannZeta hs.2)).differentiableWithinAt
  have heta_an : AnalyticOnNhd ℂ eta Ω :=
    (heta_diff.mono Set.sdiff_subset).analyticOnNhd (isOpen_halfPlane_sdiff_one 0)
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), lhs z = eta z := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    rcases hU with ⟨V, hVopen, h2V, hVU⟩
    rcases Metric.isOpen_iff.mp hVopen 2 h2V with ⟨ε, hε, hball⟩
    set t : ℝ := 2 + ε / 2
    refine ⟨(t : ℂ), hVU ⟨hball ?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, show (t : ℂ) - 2 = ((ε / 2 : ℝ) : ℂ) by dsimp only [t]; push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    · intro h
      have := congrArg Complex.re h
      simp [t] at this; linarith
    · exact hreal_eq t (by dsimp only [t]; linarith)
  have heq_all : Set.EqOn lhs eta Ω :=
    hlhs_an.eqOn_of_preconnected_of_frequently_eq heta_an (isPreconnected_halfPlane_sdiff_one zero_lt_one)
      ⟨by norm_num, by norm_num⟩ hfreq
  have hσ_mem : (σ : ℂ) ∈ Ω := ⟨by simpa using h0, fun h => by have := congrArg Complex.re h; simp at this; linarith⟩
  have hσ_eq := heq_all hσ_mem
  intro hzero
  have heta0 : eta (σ : ℂ) = 0 := by
    rw [← hσ_eq]; dsimp only [lhs]; rw [hzero, mul_zero]
  -- Show (eta σ).re ≥ 1 - 2^(-σ) > 0
  have hterm_re : ∀ k : ℕ, (expNeg (2 * k + 1) (σ : ℂ) - expNeg (2 * k + 2) (σ : ℂ)).re =
      (((2 * k + 1 : ℕ) : ℝ) ^ ((-σ) : ℝ)) - (((2 * k + 2 : ℕ) : ℝ) ^ ((-σ) : ℝ)) := by
    intro k
    rw [expNeg_ofReal (by omega), expNeg_ofReal (by omega), ← Complex.ofReal_sub, Complex.ofReal_re]
  have hterm_nn : ∀ k : ℕ, 0 ≤ (((2 * k + 1 : ℕ) : ℝ) ^ ((-σ) : ℝ)) - (((2 * k + 2 : ℕ) : ℝ) ^ ((-σ) : ℝ)) := by
    intro k
    have hle : (((2 * k + 2 : ℕ) : ℝ) ^ ((-σ) : ℝ)) ≤ (((2 * k + 1 : ℕ) : ℝ) ^ ((-σ) : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) σ)
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2)) h0.le)
    linarith
  have hsum_eta : Summable (fun k : ℕ => expNeg (2 * k + 1) (σ : ℂ) - expNeg (2 * k + 2) (σ : ℂ)) := by
    have hp : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (1 + σ)) := by
      simpa [one_div] using Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + σ)
    have hdom : Summable (fun k : ℕ => ‖(σ : ℂ)‖ * (((2 * k + 1 : ℕ) : ℝ) ^ ((-σ - 1) : ℝ))) := by
      refine (hp.comp_injective (fun a b h => by dsimp only at h; omega : Function.Injective (fun k => 2 * k + 1))).mul_left ‖(σ : ℂ)‖ |>.congr fun k => ?_
      dsimp only [Function.comp_apply]
      rw [one_div, ← Real.rpow_neg (by positivity)]
      congr 2; ring
    exact Summable.of_norm_bounded hdom fun k => by
      have hbd := norm_expNeg_sub_le (a := 2 * k + 1) (by omega) (s := (σ : ℂ)) (by rw [Complex.ofReal_re]; exact h0.le)
      rw [Complex.ofReal_re] at hbd
      exact hbd
  have hsum_re : Summable (fun k : ℕ => (expNeg (2 * k + 1) (σ : ℂ) - expNeg (2 * k + 2) (σ : ℂ)).re) :=
    Complex.reCLM.summable hsum_eta
  have hre_eq : (eta (σ : ℂ)).re = ∑' k : ℕ, (expNeg (2 * k + 1) (σ : ℂ) - expNeg (2 * k + 2) (σ : ℂ)).re :=
    Complex.reCLM.map_tsum hsum_eta
  have hge0 : (expNeg 1 (σ : ℂ) - expNeg 2 (σ : ℂ)).re ≤ (eta (σ : ℂ)).re := by
    rw [hre_eq]
    exact hsum_re.le_tsum 0 fun k _ => by rw [hterm_re]; exact hterm_nn k
  have hpos0 : 0 < (expNeg 1 (σ : ℂ) - expNeg 2 (σ : ℂ)).re := by
    have h0' := hterm_re 0
    simp only [mul_zero, zero_add] at h0'
    rw [h0', Nat.cast_one, Real.one_rpow, Nat.cast_ofNat, Real.rpow_neg (by norm_num)]
    have hgt1 : (1 : ℝ) < ((2 : ℝ) ^ (σ : ℝ)) := Real.one_lt_rpow (by norm_num) h0
    have hlt1 : (((2 : ℝ) ^ (σ : ℝ)))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
    linarith
  rw [heta0, Complex.zero_re] at hge0
  linarith

/-! ### Part 3: Dirichlet convolution and real Dirichlet series product -/

def dirMul (f g : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ Nat.divisors n, f k * g (n / k)

def dirMulR (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Nat.divisors n, f k * g (n / k)

lemma dirMul_zero (f g : ℕ → ℤ) : dirMul f g 0 = 0 := by
  unfold dirMul; simp

lemma dirMul_one (f g : ℕ → ℤ) : dirMul f g 1 = f 1 * g 1 := by
  unfold dirMul; simp

lemma dirMul_eq_of_unit {f g : ℕ → ℤ} {n : ℕ} (hn : 1 ≤ n)
    (hg1 : g 1 = 1) (hg0 : ∀ d : ℕ, 2 ≤ d → d ≤ n → g d = 0) :
    dirMul f g n = f n := by
  unfold dirMul
  rw [Finset.sum_eq_single n]
  · rw [Nat.div_self (by omega), hg1, mul_one]
  · intro k hk hne
    have hkdvd := (Nat.mem_divisors.mp hk).1
    have hkle : k ≤ n := Nat.le_of_dvd (by omega) hkdvd
    have hklt : k < n := lt_of_le_of_ne hkle hne
    have hq_ge2 : 2 ≤ n / k := by
      have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hkdvd (by omega)
      have hmul : k * (n / k) = n := Nat.mul_div_cancel' hkdvd
      by_contra hlt2; push Not at hlt2
      have : n / k ≤ 1 := by omega
      have : n ≤ k := by nlinarith
      omega
    rw [hg0 (n / k) hq_ge2 (Nat.div_le_self n k), mul_zero]
  · intro hnot; exact absurd (Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩) hnot

lemma tsum_dirMulR {f g : ℕ → ℝ} {σ : ℝ} (_hσ : 0 < σ)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hf : Summable (fun n : ℕ => |f n| * ((n : ℝ) ^ ((-σ) : ℝ))))
    (hg : Summable (fun n : ℕ => |g n| * ((n : ℝ) ^ ((-σ) : ℝ)))) :
    Summable (fun n : ℕ => |dirMulR f g n| * ((n : ℝ) ^ ((-σ) : ℝ))) ∧
    (∑' n : ℕ, dirMulR f g n * ((n : ℝ) ^ ((-σ) : ℝ))) =
      (∑' a : ℕ, f a * ((a : ℝ) ^ ((-σ) : ℝ))) * (∑' b : ℕ, g b * ((b : ℝ) ^ ((-σ) : ℝ))) := by
  let F : ℕ × ℕ → ℝ := fun p => (f p.1 * ((p.1 : ℝ) ^ ((-σ) : ℝ))) * (g p.2 * ((p.2 : ℝ) ^ ((-σ) : ℝ)))
  let FA : ℕ × ℕ → ℝ := fun p => (|f p.1| * ((p.1 : ℝ) ^ ((-σ) : ℝ))) * (|g p.2| * ((p.2 : ℝ) ^ ((-σ) : ℝ)))
  have hFA_sum : Summable FA := by
    rw [summable_prod_of_nonneg (fun p =>
      mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)))]
    refine ⟨fun a => by dsimp only [FA]; exact hg.mul_left _, ?_⟩
    dsimp only [FA]
    simp_rw [tsum_mul_left]
    exact hf.mul_right _
  have hF_sum : Summable F :=
    Summable.of_norm_bounded hFA_sum fun p => by
      dsimp only [F, FA]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  have hfiber_F : ∀ n : ℕ,
      (∑' p : {p : ℕ × ℕ // p.1 * p.2 = n}, F p.1) = dirMulR f g n * ((n : ℝ) ^ ((-σ) : ℝ)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · unfold dirMulR; simp only [Nat.divisors_zero, Finset.sum_empty, zero_mul]
      have h0 : (fun p : {p : ℕ × ℕ // p.1 * p.2 = 0} => F p.1) = fun _ => 0 := funext fun ⟨⟨a, b⟩, hab⟩ => by
        dsimp only [F]
        rcases mul_eq_zero.mp hab with rfl | rfl
        · simp [hf0]
        · simp [hg0]
      rw [h0, tsum_zero]
    · let e : {p : ℕ × ℕ // p.1 * p.2 = n} ≃ {k : ℕ // k ∈ n.divisors} :=
        { toFun := fun p => ⟨p.1.1, Nat.mem_divisors.mpr ⟨⟨p.1.2, p.2.symm⟩, hn.ne'⟩⟩
          invFun := fun k => ⟨(k.1, n / k.1), Nat.mul_div_cancel' (Nat.mem_divisors.mp k.2).1⟩
          left_inv := fun ⟨⟨a, b⟩, hab⟩ => by
            ext
            · rfl
            · dsimp only
              have ha : 0 < a := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hab; omega)
              rw [← hab, Nat.mul_div_cancel_left b ha]
          right_inv := fun ⟨k, hk⟩ => by ext; rfl }
      rw [← Equiv.tsum_eq e.symm, tsum_fintype, Finset.univ_eq_attach]
      unfold dirMulR
      rw [Finset.sum_mul, ← Finset.sum_attach n.divisors]
      refine Finset.sum_congr rfl fun ⟨k, hk⟩ _ => ?_
      dsimp only [e, Equiv.coe_fn_symm_mk, F]
      have hkdvd := (Nat.mem_divisors.mp hk).1
      have hmul : ((k : ℝ) * ((n / k : ℕ) : ℝ)) = (n : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hkdvd
      rw [show f k * ((k : ℝ) ^ ((-σ) : ℝ)) * (g (n / k) * (((n / k : ℕ) : ℝ) ^ ((-σ) : ℝ))) =
          (f k * g (n / k)) * (((k : ℝ) ^ ((-σ) : ℝ)) * (((n / k : ℕ) : ℝ) ^ ((-σ) : ℝ))) by ring,
        ← Real.mul_rpow (Nat.cast_nonneg k) (Nat.cast_nonneg (n / k)), hmul]
  have hfiber_FA : ∀ n : ℕ,
      (∑' p : {p : ℕ × ℕ // p.1 * p.2 = n}, FA p.1) =
        dirMulR (fun a => |f a|) (fun b => |g b|) n * ((n : ℝ) ^ ((-σ) : ℝ)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · unfold dirMulR; simp only [Nat.divisors_zero, Finset.sum_empty, zero_mul]
      have h0 : (fun p : {p : ℕ × ℕ // p.1 * p.2 = 0} => FA p.1) = fun _ => 0 := funext fun ⟨⟨a, b⟩, hab⟩ => by
        dsimp only [FA]
        rcases mul_eq_zero.mp hab with rfl | rfl
        · simp [hf0]
        · simp [hg0]
      rw [h0, tsum_zero]
    · let e : {p : ℕ × ℕ // p.1 * p.2 = n} ≃ {k : ℕ // k ∈ n.divisors} :=
        { toFun := fun p => ⟨p.1.1, Nat.mem_divisors.mpr ⟨⟨p.1.2, p.2.symm⟩, hn.ne'⟩⟩
          invFun := fun k => ⟨(k.1, n / k.1), Nat.mul_div_cancel' (Nat.mem_divisors.mp k.2).1⟩
          left_inv := fun ⟨⟨a, b⟩, hab⟩ => by
            ext
            · rfl
            · dsimp only
              have ha : 0 < a := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hab; omega)
              rw [← hab, Nat.mul_div_cancel_left b ha]
          right_inv := fun ⟨k, hk⟩ => by ext; rfl }
      rw [← Equiv.tsum_eq e.symm, tsum_fintype, Finset.univ_eq_attach]
      unfold dirMulR
      rw [Finset.sum_mul, ← Finset.sum_attach n.divisors]
      refine Finset.sum_congr rfl fun ⟨k, hk⟩ _ => ?_
      dsimp only [e, Equiv.coe_fn_symm_mk, FA]
      have hkdvd := (Nat.mem_divisors.mp hk).1
      have hmul : ((k : ℝ) * ((n / k : ℕ) : ℝ)) = (n : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hkdvd
      rw [show |f k| * ((k : ℝ) ^ ((-σ) : ℝ)) * (|g (n / k)| * (((n / k : ℕ) : ℝ) ^ ((-σ) : ℝ))) =
          (|f k| * |g (n / k)|) * (((k : ℝ) ^ ((-σ) : ℝ)) * (((n / k : ℕ) : ℝ) ^ ((-σ) : ℝ))) by ring,
        ← Real.mul_rpow (Nat.cast_nonneg k) (Nat.cast_nonneg (n / k)), hmul]
  let ef : (Σ n : ℕ, {p : ℕ × ℕ // p.1 * p.2 = n}) ≃ ℕ × ℕ :=
    Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ => p.1 * p.2)
  have hFA_sig : Summable (fun q : Σ n : ℕ, {p : ℕ × ℕ // p.1 * p.2 = n} => FA (ef q)) :=
    hFA_sum.comp_injective ef.injective
  have hF_sig : Summable (fun q : Σ n : ℕ, {p : ℕ × ℕ // p.1 * p.2 = n} => F (ef q)) :=
    hF_sum.comp_injective ef.injective
  have hsum_FA_fib : Summable (fun n : ℕ => dirMulR (fun a => |f a|) (fun b => |g b|) n * ((n : ℝ) ^ ((-σ) : ℝ))) := by
    have hhs := hFA_sig.hasSum.sigma (fun n => (hFA_sig.sigma_factor n).hasSum)
    exact hhs.summable.congr fun n => by simpa only [ef, Equiv.sigmaFiberEquiv_apply] using hfiber_FA n
  constructor
  · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hsum_FA_fib
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    unfold dirMulR
    calc |∑ k ∈ n.divisors, f k * g (n / k)|
        ≤ ∑ k ∈ n.divisors, |f k * g (n / k)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ n.divisors, |f k| * |g (n / k)| := Finset.sum_congr rfl fun k _ => abs_mul _ _
  · have hfib : (∑' p : ℕ × ℕ, F p) = ∑' n : ℕ, dirMulR f g n * ((n : ℝ) ^ ((-σ) : ℝ)) := by
      rw [← Equiv.tsum_eq ef, hF_sig.tsum_sigma' (fun n => hF_sig.sigma_factor n)]
      congr 1; ext n
      simpa only [ef, Equiv.sigmaFiberEquiv_apply] using hfiber_F n
    rw [← hfib]
    have hg_s : Summable (fun b : ℕ => g b * ((b : ℝ) ^ ((-σ) : ℝ))) :=
      Summable.of_norm (hg.congr fun b => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)])
    rw [hF_sum.tsum_prod' (fun a => by dsimp only [F]; exact hg_s.mul_left _)]
    dsimp only [F]
    simp_rw [tsum_mul_left]
    rw [tsum_mul_right]

/-! ### Part 4: Local factors and Euler product on real `σ > 1` -/

def localF1 (p m : ℕ) : ℤ :=
  if 1 ≤ m ∧ m = (p + 1) ^ (Nat.log (p + 1) m) then 1 else 0

def localF2 (p m : ℕ) : ℤ :=
  if 1 ≤ m ∧ m = p ^ (Nat.log p m) then (-1 : ℤ) ^ (Nat.log p m) else 0

def localH (p n : ℕ) : ℤ :=
  dirMul (localF1 p) (localF2 p) n

lemma localH_one {p : ℕ} : localH p 1 = 1 := by
  unfold localH dirMul localF1 localF2
  simp

lemma localH_eq_zero_of_lt {p m : ℕ} (_hp : 3 ≤ p) (hm2 : 2 ≤ m) (hmp : m < p) :
    localH p m = 0 := by
  unfold localH dirMul
  apply Finset.sum_eq_zero; intro k hk
  have hkdvd := (Nat.mem_divisors.mp hk).1
  have hkle : k ≤ m := Nat.le_of_dvd (by omega) hkdvd
  by_cases hk1 : k = 1
  · subst hk1
    rw [Nat.div_one]
    have hlog : Nat.log p m = 0 := Nat.log_eq_zero_iff.mpr (Or.inl hmp)
    have hf2 : localF2 p m = 0 := by
      unfold localF2; simp [hlog]; omega
    rw [hf2, mul_zero]
  · have hlog : Nat.log (p + 1) k = 0 := Nat.log_eq_zero_iff.mpr (Or.inl (by omega))
    have hf1 : localF1 p k = 0 := by
      unfold localF1; simp [hlog, hk1]
    rw [hf1, zero_mul]

lemma tsum_localF1 {p : ℕ} (hp : 3 ≤ p) {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun m : ℕ => |(localF1 p m : ℝ)| * ((m : ℝ) ^ ((-σ) : ℝ))) ∧
    (∑' m : ℕ, (localF1 p m : ℝ) * ((m : ℝ) ^ ((-σ) : ℝ))) =
      (1 - (((p + 1 : ℕ) : ℝ) ^ ((-σ) : ℝ)))⁻¹ := by
  let q : ℝ := (((p + 1 : ℕ) : ℝ) ^ ((-σ) : ℝ))
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by positivity) _
  have hq1 : q < 1 := by
    dsimp only [q]
    rw [Real.rpow_neg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < p + 1)) hσ)
  have hinj : Function.Injective (fun k : ℕ => (p + 1) ^ k) :=
    Nat.pow_right_injective (by omega : 2 ≤ p + 1)
  have hsupp : ∀ m : ℕ, (localF1 p m : ℝ) * ((m : ℝ) ^ ((-σ) : ℝ)) ≠ 0 →
      m ∈ Set.range (fun k : ℕ => (p + 1) ^ k) := by
    intro m hm
    unfold localF1 at hm
    split_ifs at hm with h
    · exact ⟨Nat.log (p + 1) m, h.2.symm⟩
    · simp at hm
  have hval : ∀ k : ℕ, (localF1 p ((p + 1) ^ k) : ℝ) * ((((p + 1) ^ k : ℕ) : ℝ) ^ ((-σ) : ℝ)) = q ^ k := by
    intro k
    have hlog : Nat.log (p + 1) ((p + 1) ^ k) = k := Nat.log_pow (by omega : 1 < p + 1) k
    have h1 : 1 ≤ (p + 1) ^ k := Nat.one_le_pow k (p + 1) (by omega)
    have hf1 : localF1 p ((p + 1) ^ k) = 1 := by unfold localF1; simp [hlog, h1]
    rw [hf1, Int.cast_one, one_mul, Nat.cast_pow]
    dsimp only [q]
    rw [← Real.rpow_natCast ((p + 1 : ℕ) : ℝ) k, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast ((((p + 1 : ℕ) : ℝ) ^ ((-σ) : ℝ))) k, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hsum_q : Summable (fun k : ℕ => q ^ k) := summable_geometric_of_lt_one hq0 hq1
  have hnn : ∀ m : ℕ, |(localF1 p m : ℝ)| = (localF1 p m : ℝ) := fun m => by
    unfold localF1; split_ifs <;> simp
  have hsum : Summable (fun m : ℕ => (localF1 p m : ℝ) * ((m : ℝ) ^ ((-σ) : ℝ))) := by
    rw [← Function.Injective.summable_iff hinj (fun m hm => by
      by_contra hne; exact hm (hsupp m hne))]
    exact hsum_q.congr fun k => (hval k).symm
  refine ⟨hsum.congr fun m => by rw [hnn], ?_⟩
  rw [← hinj.tsum_eq hsupp]
  simp_rw [hval]
  exact tsum_geometric_of_lt_one hq0 hq1

lemma tsum_localF2 {p : ℕ} (hp : 3 ≤ p) {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun m : ℕ => |(localF2 p m : ℝ)| * ((m : ℝ) ^ ((-σ) : ℝ))) ∧
    (∑' m : ℕ, |(localF2 p m : ℝ)| * ((m : ℝ) ^ ((-σ) : ℝ))) = (1 - ((p : ℝ) ^ ((-σ) : ℝ)))⁻¹ ∧
    (∑' m : ℕ, (localF2 p m : ℝ) * ((m : ℝ) ^ ((-σ) : ℝ))) = (1 + ((p : ℝ) ^ ((-σ) : ℝ)))⁻¹ := by
  let q : ℝ := ((p : ℝ) ^ ((-σ) : ℝ))
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by positivity) _
  have hq1 : q < 1 := by
    dsimp only [q]
    rw [Real.rpow_neg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < p)) hσ)
  have hinj : Function.Injective (fun k : ℕ => p ^ k) :=
    Nat.pow_right_injective (by omega : 2 ≤ p)
  have hsupp_abs : ∀ m : ℕ, |(localF2 p m : ℝ)| * ((m : ℝ) ^ ((-σ) : ℝ)) ≠ 0 →
      m ∈ Set.range (fun k : ℕ => p ^ k) := by
    intro m hm
    unfold localF2 at hm
    split_ifs at hm with h
    · exact ⟨Nat.log p m, h.2.symm⟩
    · simp at hm
  have hsupp : ∀ m : ℕ, (localF2 p m : ℝ) * ((m : ℝ) ^ ((-σ) : ℝ)) ≠ 0 →
      m ∈ Set.range (fun k : ℕ => p ^ k) := by
    intro m hm
    unfold localF2 at hm
    split_ifs at hm with h
    · exact ⟨Nat.log p m, h.2.symm⟩
    · simp at hm
  have hval_abs : ∀ k : ℕ, |(localF2 p (p ^ k) : ℝ)| * (((p ^ k : ℕ) : ℝ) ^ ((-σ) : ℝ)) = q ^ k := by
    intro k
    have hlog : Nat.log p (p ^ k) = k := Nat.log_pow (by omega : 1 < p) k
    have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
    have hf2 : localF2 p (p ^ k) = (-1 : ℤ) ^ k := by unfold localF2; simp [hlog, h1]
    rw [hf2, Int.cast_pow, Int.cast_neg, Int.cast_one, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      Nat.cast_pow]
    dsimp only [q]
    rw [← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (((p : ℝ) ^ ((-σ) : ℝ))) k, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hval : ∀ k : ℕ, (localF2 p (p ^ k) : ℝ) * (((p ^ k : ℕ) : ℝ) ^ ((-σ) : ℝ)) = (-q) ^ k := by
    intro k
    have hlog : Nat.log p (p ^ k) = k := Nat.log_pow (by omega : 1 < p) k
    have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
    have hf2 : localF2 p (p ^ k) = (-1 : ℤ) ^ k := by unfold localF2; simp [hlog, h1]
    rw [hf2, Int.cast_pow, Int.cast_neg, Int.cast_one, Nat.cast_pow]
    have hpow : (((p : ℝ) ^ k) ^ ((-σ) : ℝ)) = q ^ k := by
      dsimp only [q]
      rw [← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast (((p : ℝ) ^ ((-σ) : ℝ))) k, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [hpow, ← mul_pow]; ring
  have hsum_q : Summable (fun k : ℕ => q ^ k) := summable_geometric_of_lt_one hq0 hq1
  have hsum_abs : Summable (fun m : ℕ => |(localF2 p m : ℝ)| * ((m : ℝ) ^ ((-σ) : ℝ))) := by
    rw [← Function.Injective.summable_iff hinj (fun m hm => by
      by_contra hne; exact hm (hsupp_abs m hne))]
    exact hsum_q.congr fun k => (hval_abs k).symm
  refine ⟨hsum_abs, ?_, ?_⟩
  · rw [← hinj.tsum_eq hsupp_abs]
    simp_rw [hval_abs]
    exact tsum_geometric_of_lt_one hq0 hq1
  · rw [← hinj.tsum_eq hsupp]
    simp_rw [hval]
    have hnorm : ‖-q‖ < 1 := by rw [norm_neg, Real.norm_of_nonneg hq0]; exact hq1
    rw [tsum_geometric_of_norm_lt_one hnorm]
    ring

lemma tsum_localH {p : ℕ} (hp : 3 ≤ p) {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun n : ℕ => |(localH p n : ℝ)| * ((n : ℝ) ^ ((-σ) : ℝ))) ∧
    (∑' n : ℕ, |(localH p n : ℝ)| * ((n : ℝ) ^ ((-σ) : ℝ))) ≤
      (1 - ((p : ℝ) ^ ((-σ) : ℝ)))⁻¹ ^ 2 ∧
    (∑' n : ℕ, (localH p n : ℝ) * ((n : ℝ) ^ ((-σ) : ℝ))) =
      ((1 - (((p + 1 : ℕ) : ℝ) ^ ((-σ) : ℝ))) * (1 + ((p : ℝ) ^ ((-σ) : ℝ))))⁻¹ := by
  have h1 := tsum_localF1 hp hσ
  have h2 := tsum_localF2 hp hσ
  have hf10 : (localF1 p 0 : ℝ) = 0 := by unfold localF1; simp
  have hf20 : (localF2 p 0 : ℝ) = 0 := by unfold localF2; simp
  have hconv := tsum_dirMulR hσ hf10 hf20 h1.1 h2.1
  have hconv_abs := tsum_dirMulR (f := fun m => |(localF1 p m : ℝ)|) (g := fun m => |(localF2 p m : ℝ)|)
    hσ (by rw [hf10, abs_zero]) (by rw [hf20, abs_zero])
    (h1.1.congr fun m => by rw [abs_abs]) (h2.1.congr fun m => by rw [abs_abs])
  have hEq : ∀ n : ℕ, (localH p n : ℝ) = dirMulR (fun m => (localF1 p m : ℝ)) (fun m => (localF2 p m : ℝ)) n := by
    intro n; unfold localH dirMul dirMulR; push_cast; rfl
  simp_rw [hEq]
  refine ⟨hconv.1, ?_, ?_⟩
  · have hle : ∀ n : ℕ, |dirMulR (fun m => (localF1 p m : ℝ)) (fun m => (localF2 p m : ℝ)) n| * ((n : ℝ) ^ ((-σ) : ℝ)) ≤
        dirMulR (fun m => |(localF1 p m : ℝ)|) (fun m => |(localF2 p m : ℝ)|) n * ((n : ℝ) ^ ((-σ) : ℝ)) := by
      intro n
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      unfold dirMulR
      calc |∑ k ∈ n.divisors, (localF1 p k : ℝ) * (localF2 p (n / k) : ℝ)|
          ≤ ∑ k ∈ n.divisors, |(localF1 p k : ℝ) * (localF2 p (n / k) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ n.divisors, |(localF1 p k : ℝ)| * |(localF2 p (n / k) : ℝ)| := Finset.sum_congr rfl fun _ _ => abs_mul _ _
    have hsum_rhs : Summable (fun n : ℕ =>
        dirMulR (fun m => |(localF1 p m : ℝ)|) (fun m => |(localF2 p m : ℝ)|) n * ((n : ℝ) ^ ((-σ) : ℝ))) := by
      refine hconv_abs.1.congr fun n => ?_
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
    have htsum_le := hconv.1.tsum_le_tsum hle hsum_rhs
    refine htsum_le.trans ?_
    rw [hconv_abs.2]
    have h1eq : (∑' a : ℕ, |(localF1 p a : ℝ)| * ((a : ℝ) ^ ((-σ) : ℝ))) =
        (1 - (((p + 1 : ℕ) : ℝ) ^ ((-σ) : ℝ)))⁻¹ := by
      rw [← h1.2]; congr 1; ext a; unfold localF1; split_ifs <;> simp
    rw [h1eq, h2.2.1, sq]
    have hq1 : (((p + 1 : ℕ) : ℝ) ^ ((-σ) : ℝ)) ≤ ((p : ℝ) ^ ((-σ) : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) σ)
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : p ≤ p + 1)) hσ.le)
    have hp1 : ((p : ℝ) ^ ((-σ) : ℝ)) < 1 := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < p)) hσ)
    have hinv : (1 - (((p + 1 : ℕ) : ℝ) ^ ((-σ) : ℝ)))⁻¹ ≤ (1 - ((p : ℝ) ^ ((-σ) : ℝ)))⁻¹ :=
      inv_anti₀ (by linarith) (by linarith)
    exact mul_le_mul_of_nonneg_right hinv (by positivity)
  · rw [hconv.2, h1.2, h2.2.2, mul_inv_rev, mul_comm]


end RefuteP043
