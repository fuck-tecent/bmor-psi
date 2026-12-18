import Mathlib
import Main
import Conjectures.EmberEdisonNumberTheory.LixiangPrimeDistribution.AnalyticNumberTheory.PrimeDistribution.FullPerronContour
import Conjectures.EmberEdisonNumberTheory.LixiangPrimeDistribution.AnalyticNumberTheory.PrimeDistribution.SelbergLogDerivative
import Conjectures.EmberEdisonNumberTheory.LixiangZetaMoments.AnalyticNumberTheory.RiemannZeta.CenteredPartialFractions
import Conjectures.EmberEdisonNumberTheory.LixiangZetaMoments.AnalyticNumberTheory.RiemannZeta.CompletionLogDerivative
import Conjectures.EmberEdisonNumberTheory.LixiangZetaMoments.AnalyticNumberTheory.RiemannZeta.LocalPoissonExpansion
import Conjectures.EmberEdisonNumberTheory.LixiangZetaMoments.AnalyticNumberTheory.RiemannZeta.LogDerivativeLeft
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.MertensCore

section EDRight

open Complex

namespace EDam02

noncomputable def Fr (x : ℕ) (n : ℕ) (y : ℝ) : ℂ :=
  LSeries.term (fun m : ℕ => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ))
    (((2:ℝ):ℂ) + (y:ℂ) * Complex.I) n * (x:ℂ) ^ (((2:ℝ):ℂ) + (y:ℂ) * Complex.I)

noncomputable def bb (n : ℕ) : ℝ :=
  ‖LSeries.term (fun m : ℕ => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) 2 n‖

lemma bb_summable : Summable bb := by
  have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := 2) (by norm_num)
  exact summable_norm_iff.mpr h

lemma bb_nonneg (n : ℕ) : 0 ≤ bb n := norm_nonneg _

lemma bb_eq (n : ℕ) (hn : 0 < n) :
    bb n = ArithmeticFunction.vonMangoldt n / (n:ℝ)^2 := by
  unfold bb
  rw [LSeries.norm_term_eq, if_neg hn.ne']
  have h1 : ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ = ArithmeticFunction.vonMangoldt n := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  rw [h1]
  congr 1
  simp

lemma tsum_eq (x : ℕ) (y : ℝ) :
    -logDeriv riemannZeta (((2:ℝ):ℂ) + (y:ℂ) * Complex.I) *
        (x:ℂ) ^ (((2:ℝ):ℂ) + (y:ℂ) * Complex.I) = ∑' n, Fr x n y := by
  have hs : 1 < ((((2:ℝ):ℂ) + (y:ℂ) * Complex.I)).re := by simp
  have h := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  unfold Fr
  rw [tsum_mul_right, logDeriv_apply, ← neg_div, ← h]
  rfl

lemma Fr_eq (x n : ℕ) (hx : 0 < x) (hn : 0 < n) (y : ℝ) :
    Fr x n y = ((ArithmeticFunction.vonMangoldt n * ((x:ℝ)/n)^2 : ℝ) : ℂ) *
      Complex.exp (((y * (Real.log x - Real.log n) : ℝ) : ℂ) * Complex.I) := by
  unfold Fr
  rw [LSeries.term_of_ne_zero hn.ne']
  set s : ℂ := ((2:ℝ):ℂ) + (y:ℂ) * Complex.I with hsdef
  have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hxs : (x:ℂ) ^ s = Complex.exp ((Real.log x : ℂ) * s) := by
    rw [Complex.cpow_def_of_ne_zero hx', ← Complex.ofReal_natCast,
      ← Complex.ofReal_log (by positivity)]
  have hns : (n:ℂ) ^ s = Complex.exp ((Real.log n : ℂ) * s) := by
    rw [Complex.cpow_def_of_ne_zero hn', ← Complex.ofReal_natCast,
      ← Complex.ofReal_log (by positivity)]
  rw [hxs, hns]
  have hxr : (0:ℝ) < x := by exact_mod_cast hx
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have he : Real.exp (2 * (Real.log x - Real.log n)) = ((x:ℝ)/n)^2 := by
    rw [show 2 * (Real.log x - Real.log n) = (Real.log x - Real.log n) + (Real.log x - Real.log n)
      by ring, Real.exp_add, Real.exp_sub, Real.exp_log hxr, Real.exp_log hnr]
    ring
  have hsplit : (Real.log x : ℂ) * s - (Real.log n : ℂ) * s =
      ((2 * (Real.log x - Real.log n) : ℝ) : ℂ) +
        ((y * (Real.log x - Real.log n) : ℝ) : ℂ) * Complex.I := by
    rw [hsdef]
    push_cast
    ring
  calc ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) / Complex.exp ((Real.log n : ℂ) * s) *
        Complex.exp ((Real.log x : ℂ) * s)
      = ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          Complex.exp ((Real.log x : ℂ) * s - (Real.log n : ℂ) * s) := by
        rw [Complex.exp_sub]
        field_simp
    _ = _ := by
        rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp, he]
        push_cast
        ring

lemma Fr_zero (x : ℕ) (y : ℝ) : Fr x 0 y = 0 := by
  unfold Fr
  simp

lemma Fr_norm (x n : ℕ) (hx : 0 < x) (y : ℝ) : ‖Fr x n y‖ = bb n * (x:ℝ)^2 := by
  unfold Fr bb
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hx, LSeries.norm_term_eq, LSeries.norm_term_eq]
  simp

lemma Fr_cont (x n : ℕ) (hx : 0 < x) : Continuous (Fr x n) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    have : Fr x 0 = fun _ => 0 := funext (Fr_zero x)
    rw [this]
    exact continuous_const
  · have : Fr x n = fun y => ((ArithmeticFunction.vonMangoldt n * ((x:ℝ)/n)^2 : ℝ) : ℂ) *
        Complex.exp (((y * (Real.log x - Real.log n) : ℝ) : ℂ) * Complex.I) :=
      funext (Fr_eq x n hx h)
    rw [this]
    fun_prop

lemma log_gap (x n : ℕ) (hx : 2 ≤ x) (hn : 0 < n) (hne : n ≠ x) :
    1 / (2 * (x:ℝ)) ≤ |Real.log x - Real.log n| := by
  have hxr : (2:ℝ) ≤ x := by exact_mod_cast hx
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hn1 : (n:ℝ) + 1 ≤ x := by exact_mod_cast hlt
    have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < x / n by positivity)
    rw [Real.log_div (by positivity) (by positivity), inv_div] at h
    have h2 : 1 / (2 * (x:ℝ)) ≤ 1 - n / x := by
      rw [div_le_iff₀ (by positivity)]
      have : (1 - (n:ℝ) / x) * (2 * x) = 2 * (x - n) := by field_simp
      rw [this]
      linarith
    have hp : (0:ℝ) < 1 / (2 * x) := by positivity
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hn1 : (x:ℝ) + 1 ≤ n := by exact_mod_cast hgt
    have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < n / x by positivity)
    rw [Real.log_div (by positivity) (by positivity), inv_div] at h
    have h2 : 1 / (2 * (x:ℝ)) ≤ 1 - x / n := by
      by_cases hc : (n:ℝ) ≤ 2 * x
      · have : 1 - (x:ℝ) / n = (n - x) / n := by field_simp
        rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      · push Not at hc
        have : (x:ℝ) / n ≤ 1/2 := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        have : 1 / (2 * (x:ℝ)) ≤ 1/4 := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        linarith
    have hp : (0:ℝ) < 1 / (2 * x) := by positivity
    rw [abs_of_nonpos (by linarith)]
    linarith

lemma int_bound (x n : ℕ) (hx : 2 ≤ x) (hn : 0 < n) (hne : n ≠ x) (T1 T2 : ℝ) :
    ‖∫ y in T1..T2, Fr x n y‖ ≤ 4 * (x:ℝ)^3 * bb n := by
  have hx0 : 0 < x := by omega
  have hxr : (2:ℝ) ≤ x := by exact_mod_cast hx
  set c : ℝ := Real.log x - Real.log n with hc
  have hgap := log_gap x n hx hn hne
  have hc0 : c ≠ 0 := by
    intro h
    rw [← hc, h, abs_zero] at hgap
    have : (0:ℝ) < 1 / (2 * x) := by positivity
    linarith
  set K : ℂ := ((ArithmeticFunction.vonMangoldt n * ((x:ℝ)/n)^2 : ℝ) : ℂ) with hK
  have hfun : (fun y : ℝ => Fr x n y) = fun y : ℝ => K * Complex.exp (((c:ℂ) * Complex.I) * y) := by
    funext y
    rw [Fr_eq x n hx0 hn y]
    congr 2
    simp only [hc]
    push_cast
    ring
  have hci : (c:ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hc0) Complex.I_ne_zero
  rw [hfun, intervalIntegral.integral_const_mul, integral_exp_mul_complex hci]
  have hn1 : ∀ t : ℝ, ‖Complex.exp ((c:ℂ) * Complex.I * t)‖ = 1 := by
    intro t
    rw [show (c:ℂ) * Complex.I * t = ((c * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hnum : ‖Complex.exp ((c:ℂ) * Complex.I * T2) - Complex.exp ((c:ℂ) * Complex.I * T1)‖ ≤ 2 := by
    calc _ ≤ ‖Complex.exp ((c:ℂ) * Complex.I * T2)‖ + ‖Complex.exp ((c:ℂ) * Complex.I * T1)‖ :=
          norm_sub_le _ _
      _ = 2 := by rw [hn1, hn1]; norm_num
  have hden : ‖(c:ℂ) * Complex.I‖ = |c| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hKn : ‖K‖ = bb n * (x:ℝ)^2 := by
    rw [hK, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
      have := ArithmeticFunction.vonMangoldt_nonneg (n := n)
      positivity), bb_eq n hn]
    have : (0:ℝ) < n := by exact_mod_cast hn
    field_simp
  have hcpos : 0 < |c| := abs_pos.mpr hc0
  have hinv : 2 / |c| ≤ 4 * x := by
    rw [div_le_iff₀ hcpos]
    have := (div_le_iff₀ (by positivity : (0:ℝ) < 2 * x)).mp
      (show 1 / (2 * (x:ℝ)) ≤ |c| from hgap)
    nlinarith
  rw [norm_mul, norm_div, hden, hKn]
  have hb0 := bb_nonneg n
  calc bb n * (x:ℝ)^2 * (‖Complex.exp ((c:ℂ) * Complex.I * T2) -
        Complex.exp ((c:ℂ) * Complex.I * T1)‖ / |c|)
      ≤ bb n * (x:ℝ)^2 * (2 / |c|) := by
        gcongr
    _ ≤ bb n * (x:ℝ)^2 * (4 * x) := by gcongr
    _ = 4 * (x:ℝ)^3 * bb n := by ring

lemma int_diag (x : ℕ) (hx : 2 ≤ x) (T1 T2 : ℝ) :
    (∫ y in T1..T2, Fr x x y) = (((T2 - T1) * ArithmeticFunction.vonMangoldt x : ℝ) : ℂ) := by
  have hx0 : 0 < x := by omega
  have hfun : (fun y : ℝ => Fr x x y) =
      fun _ => ((ArithmeticFunction.vonMangoldt x : ℝ) : ℂ) := by
    funext y
    rw [Fr_eq x x hx0 hx0 y, sub_self, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      mul_one, div_self (by exact_mod_cast hx0.ne'), one_pow, mul_one]
  rw [hfun, intervalIntegral.integral_const]
  simp only [Complex.real_smul]
  push_cast
  ring

theorem right_edge_aux : ∃ C : ℝ, 0 < C ∧ ∀ (x : ℕ) (T1 T2 : ℝ), 2 ≤ x → T1 ≤ T2 →
    ‖(∫ y in T1..T2, -logDeriv riemannZeta (((2:ℝ):ℂ) + (y:ℂ) * Complex.I) *
        (x:ℂ) ^ (((2:ℝ):ℂ) + (y:ℂ) * Complex.I)) -
      (((T2 - T1) * ArithmeticFunction.vonMangoldt x : ℝ) : ℂ)‖ ≤ C * (x:ℝ) ^ 3 := by
  set S := ∑' n, bb n with hS
  have hS0 : 0 ≤ S := tsum_nonneg bb_nonneg
  refine ⟨4 * S + 1, by linarith, ?_⟩
  intro x T1 T2 hx hT
  have hx0 : 0 < x := by omega
  -- rewrite the integrand as a tsum
  have hcongr : (∫ y in T1..T2, -logDeriv riemannZeta (((2:ℝ):ℂ) + (y:ℂ) * Complex.I) *
        (x:ℂ) ^ (((2:ℝ):ℂ) + (y:ℂ) * Complex.I)) = ∫ y in T1..T2, ∑' n, Fr x n y := by
    congr 1
    funext y
    exact tsum_eq x y
  rw [hcongr]
  -- swap sum and integral
  have hswap : (∫ y in T1..T2, ∑' n, Fr x n y) = ∑' n, ∫ y in T1..T2, Fr x n y := by
    rw [intervalIntegral.integral_of_le hT]
    have hint : ∀ n, MeasureTheory.Integrable (Fr x n) (MeasureTheory.volume.restrict (Set.Ioc T1 T2)) := by
      intro n
      exact ((Fr_cont x n hx0).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hsum : Summable fun n => ∫ y in Set.Ioc T1 T2, ‖Fr x n y‖ := by
      have he : (fun n => ∫ y in Set.Ioc T1 T2, ‖Fr x n y‖) =
          fun n => (T2 - T1) * ((x:ℝ)^2 * bb n) := by
        funext n
        simp only [Fr_norm x n hx0]
        rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le hT, smul_eq_mul]
        ring
      rw [he]
      exact (bb_summable.mul_left _).mul_left _
    rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint hsum]
    refine tsum_congr fun n => ?_
    rw [intervalIntegral.integral_of_le hT]
  rw [hswap]
  set a : ℕ → ℂ := fun n => ∫ y in T1..T2, Fr x n y with ha
  have ha_sum : Summable a := by
    refine Summable.of_norm_bounded (g := fun n => (T2 - T1) * ((x:ℝ)^2 * bb n))
      ((bb_summable.mul_left _).mul_left _) ?_
    intro n
    simp only [ha]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := T1) (b := T2)
      (f := Fr x n) (C := bb n * (x:ℝ)^2) (fun y _ => (Fr_norm x n hx0 y).le)
    rw [abs_of_nonneg (by linarith)] at this
    linarith
  rw [ha_sum.tsum_eq_add_tsum_ite x]
  have hdiag : a x = (((T2 - T1) * ArithmeticFunction.vonMangoldt x : ℝ) : ℂ) := int_diag x hx T1 T2
  rw [hdiag, add_sub_cancel_left]
  have hbound : ∀ n, ‖(if n = x then 0 else a n)‖ ≤ 4 * (x:ℝ)^3 * bb n := by
    intro n
    split_ifs with h
    · rw [norm_zero]
      have := bb_nonneg n
      positivity
    · rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        simp only [ha, Fr_zero, intervalIntegral.integral_zero, norm_zero]
        have := bb_nonneg 0
        positivity
      · exact int_bound x n hx h0 h T1 T2
  have hhas : HasSum (fun n => 4 * (x:ℝ)^3 * bb n) (4 * (x:ℝ)^3 * S) :=
    bb_summable.hasSum.mul_left _
  calc ‖∑' n, (if n = x then 0 else a n)‖ ≤ 4 * (x:ℝ)^3 * S := tsum_of_norm_bounded hhas hbound
    _ ≤ (4 * S + 1) * (x:ℝ)^3 := by
        have : (0:ℝ) ≤ (x:ℝ)^3 := by positivity
        nlinarith

end EDam02

theorem EDam02.right_edge : ∃ C : ℝ, 0 < C ∧ ∀ (x : ℕ) (T1 T2 : ℝ), 2 ≤ x → T1 ≤ T2 →
    ‖(∫ y in T1..T2, -logDeriv riemannZeta (((2:ℝ):ℂ) + (y:ℂ) * Complex.I) *
        (x:ℂ) ^ (((2:ℝ):ℂ) + (y:ℂ) * Complex.I)) -
      (((T2 - T1) * ArithmeticFunction.vonMangoldt x : ℝ) : ℂ)‖ ≤ C * (x:ℝ) ^ 3 :=
  EDam02.right_edge_aux

end EDRight

section EDLandau

open Complex

namespace EDam02

theorem L_zeta_an {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ riemannZeta s := by
  have hd : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
    fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt
  exact (hd.analyticOnNhd isOpen_compl_singleton) s hs

theorem L_zeta_finite_order {s : ℂ} (hs : s ≠ 1) : analyticOrderAt riemannZeta s ≠ ⊤ := by
  have hd : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
    fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt
  have hconn := (isConnected_compl_singleton_of_one_lt_rank
    (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) (1 : ℂ)).isPreconnected
  apply (hd.analyticOnNhd isOpen_compl_singleton).analyticOrderAt_ne_top_of_isPreconnected
    hconn (x := (0 : ℂ)) (by simp) hs
  rw [(L_zeta_an zero_ne_one).analyticOrderAt_eq_zero.mpr (by rw [riemannZeta_zero]; norm_num)]
  simp

theorem L_pow_an {x : ℕ} (hx : 1 ≤ x) (s : ℂ) : AnalyticAt ℂ (fun z : ℂ => (x : ℂ) ^ z) s := by
  have hne : (x : ℂ) ≠ 0 := by
    have : (0 : ℝ) < x := by exact_mod_cast hx
    exact_mod_cast this.ne'
  exact (show Differentiable ℂ (fun z : ℂ => (x : ℂ) ^ z) from fun _ =>
    differentiableAt_id.const_cpow (Or.inl hne)).analyticAt s

theorem L_residue (x : ℕ) (hx : 2 ≤ x) (T1 T2 : ℝ) (h1 : 10 ≤ T1) (h12 : T1 < T2)
    (hT1 : ∀ σ : ℝ, -1 ≤ σ → σ ≤ 2 → riemannZeta ((σ:ℂ) + (T1:ℂ) * I) ≠ 0)
    (hT2 : ∀ σ : ℝ, -1 ≤ σ → σ ≤ 2 → riemannZeta ((σ:ℂ) + (T2:ℂ) * I) ≠ 0)
    (Z0 : Finset ℂ) (hZ0 : ∀ ρ : ℂ, ρ ∈ Z0 ↔
        (riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T1 < ρ.im ∧ ρ.im < T2)) :
    LixiangAnalyticNumberTheory.AnalyticTools.ComplexAnalysis.rectangleBoundary
      (fun s => -logDeriv riemannZeta s * (x:ℂ) ^ s) ⟨-1, T1⟩ ⟨2, T2⟩ =
      2 * Real.pi * I * ∑ ρ ∈ Z0, -((analyticOrderNatAt riemannZeta ρ : ℂ) * (x:ℂ) ^ ρ) := by
  have hx1 : 1 ≤ x := by omega
  apply LixiangAnalyticNumberTheory.AnalyticTools.ComplexAnalysis.rectangleBoundary_eq_sum_simpleResidues
    (by norm_num : (-1:ℝ) < 2) h12
  · intro p hp
    obtain ⟨_, h0, h1', h2, h3⟩ := (hZ0 p).mp hp
    exact ⟨⟨by linarith, by linarith⟩, h2, h3⟩
  · intro z hz hnot
    rw [Complex.mem_reProdIm] at hz
    obtain ⟨⟨hre1, hre2⟩, him1, him2⟩ := hz
    have hz1 : z ≠ 1 := by
      intro he
      rw [he] at him1
      simp at him1
      linarith
    have hzn : riemannZeta z ≠ 0 := by
      intro hzero
      by_cases hpos : 0 < z.re
      · have hlt : z.re < 1 := lt_of_not_ge (fun he => riemannZeta_ne_zero_of_one_le_re he hzero)
        rcases eq_or_lt_of_le him1 with he1 | hlt1
        · apply hT1 z.re hre1 hre2
          have hzz : z = (z.re:ℂ) + (T1:ℂ) * I := by
            apply Complex.ext <;> simp [he1]
          rw [← hzz]
          exact hzero
        rcases eq_or_lt_of_le him2 with he2 | hlt2
        · apply hT2 z.re hre1 hre2
          have hzz : z = (z.re:ℂ) + (T2:ℂ) * I := by
            apply Complex.ext <;> simp [he2]
          rw [← hzz]
          exact hzero
        exact hnot ((hZ0 z).mpr ⟨hzero, hpos, hlt, hlt1, hlt2⟩)
      · obtain ⟨n, hn⟩ :=
          (LixiangAnalyticNumberTheory.RiemannZeta.riemannZeta_eq_zero_iff_of_re_nonpos_bridge
            (le_of_not_gt hpos)).mp hzero
        have him0 : z.im = 0 := by rw [hn]; simp
        linarith
    have hlog : AnalyticAt ℂ (logDeriv riemannZeta) z :=
      (L_zeta_an hz1).deriv.div (L_zeta_an hz1) hzn
    exact (hlog.neg.mul (L_pow_an hx1 z)).differentiableAt
  · intro p hp
    obtain ⟨_, _, h1', _, _⟩ := (hZ0 p).mp hp
    have hp1 : p ≠ 1 := by
      intro he
      rw [he] at h1'
      simp at h1'
    have H := (LixiangAnalyticNumberTheory.AnalyticTools.ComplexAnalysis.hasSimplePrincipalPartAt_logDeriv
      (L_zeta_an hp1) (L_zeta_finite_order hp1)).mul_analytic ((L_pow_an hx1 p).neg)
    have hfun : (fun s => -logDeriv riemannZeta s * (x:ℂ) ^ s) =
        fun z => logDeriv riemannZeta z * -((x:ℂ) ^ z) := by
      funext z
      ring
    rw [hfun]
    convert H using 1
    simp only [Pi.neg_apply]
    ring

theorem L_log_ge_one {T : ℝ} (hT : 10 ≤ T) : 1 ≤ Real.log T := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

theorem landau_of_right (hR : ∃ C : ℝ, 0 < C ∧ ∀ (x : ℕ) (T1 T2 : ℝ), 2 ≤ x → T1 ≤ T2 →
    ‖(∫ y in T1..T2, -logDeriv riemannZeta (((2:ℝ):ℂ) + (y:ℂ) * Complex.I) *
        (x:ℂ) ^ (((2:ℝ):ℂ) + (y:ℂ) * Complex.I)) -
      (((T2 - T1) * ArithmeticFunction.vonMangoldt x : ℝ) : ℂ)‖ ≤ C * (x:ℝ) ^ 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℕ) (T1 T2 B : ℝ), 2 ≤ x → 10 ≤ T1 → T1 < T2 → 0 ≤ B →
    (∀ σ : ℝ, -1 ≤ σ → σ ≤ 2 → riemannZeta ((σ:ℂ) + (T1:ℂ) * Complex.I) ≠ 0 ∧
        ‖logDeriv riemannZeta ((σ:ℂ) + (T1:ℂ) * Complex.I)‖ ≤ B) →
    (∀ σ : ℝ, -1 ≤ σ → σ ≤ 2 → riemannZeta ((σ:ℂ) + (T2:ℂ) * Complex.I) ≠ 0 ∧
        ‖logDeriv riemannZeta ((σ:ℂ) + (T2:ℂ) * Complex.I)‖ ≤ B) →
    ∀ Z0 : Finset ℂ, (∀ ρ : ℂ, ρ ∈ Z0 ↔
        (riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T1 < ρ.im ∧ ρ.im < T2)) →
    ‖(∑ ρ ∈ Z0, (analyticOrderNatAt riemannZeta ρ : ℂ) * (x:ℂ) ^ ρ) +
        ((((T2 - T1) / (2 * Real.pi)) * ArithmeticFunction.vonMangoldt x : ℝ) : ℂ)‖ ≤
      C * ((x:ℝ) ^ 3 + (x:ℝ) ^ 2 * B + (T2 - T1) * Real.log T2 / x) := by
  obtain ⟨CR, hCR, HR⟩ := hR
  obtain ⟨Cl, hCl, HL⟩ := LixiangAnalyticNumberTheory.RiemannZeta.norm_logDeriv_zeta_left_edges
  refine ⟨CR + 6 + 10 + Cl, by positivity, ?_⟩
  intro x T1 T2 B hx h1 h12 hB hT1 hT2 Z0 hZ0
  have hx0 : 0 < x := by omega
  have hxr : (2:ℝ) ≤ x := by exact_mod_cast hx
  have hxpos : (0:ℝ) < x := by linarith
  have hres := L_residue x hx T1 T2 h1 h12 (fun σ a b => (hT1 σ a b).1)
    (fun σ a b => (hT2 σ a b).1) Z0 hZ0
  set f : ℂ → ℂ := fun s => -logDeriv riemannZeta s * (x:ℂ) ^ s with hf
  set H1 : ℂ := ∫ σ in (-1:ℝ)..2, f ((σ:ℂ) + (T1:ℂ) * I) with hH1
  set H2 : ℂ := ∫ σ in (-1:ℝ)..2, f ((σ:ℂ) + (T2:ℂ) * I) with hH2
  set Rt : ℂ := ∫ y in T1..T2, f (((2:ℝ):ℂ) + (y:ℂ) * I) with hRt
  set Lt : ℂ := ∫ y in T1..T2, f (((-1:ℝ):ℂ) + (y:ℂ) * I) with hLt
  have hRB : LixiangAnalyticNumberTheory.AnalyticTools.ComplexAnalysis.rectangleBoundary
      f ⟨-1, T1⟩ ⟨2, T2⟩ = H1 - H2 + I * Rt - I * Lt := rfl
  set Rx : ℂ := (((T2 - T1) * ArithmeticFunction.vonMangoldt x : ℝ) : ℂ) with hRx
  have hRbound : ‖Rt - Rx‖ ≤ CR * (x:ℝ) ^ 3 := HR x T1 T2 hx h12.le
  have hlogT2 : 1 ≤ Real.log T2 := L_log_ge_one (by linarith)
  -- left edge
  have hLbound : ‖Lt‖ ≤ (10 + Cl) * ((T2 - T1) * Real.log T2 / x) := by
    have H := intervalIntegral.norm_integral_le_of_norm_le_const (a := T1) (b := T2)
      (C := (10 + Cl) * Real.log T2 / x) (f := fun y : ℝ => f (((-1:ℝ):ℂ) + (y:ℂ) * I)) ?_
    · rw [abs_of_nonneg (by linarith)] at H
      calc ‖Lt‖ ≤ (10 + Cl) * Real.log T2 / x * (T2 - T1) := H
        _ = (10 + Cl) * ((T2 - T1) * Real.log T2 / x) := by ring
    · intro y hy
      rw [Set.uIoc_of_le h12.le] at hy
      obtain ⟨hy1, hy2⟩ := hy
      set s : ℂ := ((-1:ℝ):ℂ) + (y:ℂ) * I with hs
      have hsre : s.re = -1 := by simp [hs]
      have hsim : s.im = y := by simp [hs]
      have hsn : ‖s‖ ≤ 1 + T2 := by
        have h := Complex.norm_le_abs_re_add_abs_im s
        rw [hsre, hsim, abs_of_nonneg (by linarith : (0:ℝ) ≤ y)] at h
        norm_num at h
        linarith
      have hld : ‖logDeriv riemannZeta s‖ ≤ 5 * Real.log (‖s‖ + 3) + Cl := by
        apply HL
        · rw [hsre]; norm_num
        · left
          rw [hsim, abs_of_nonneg (by linarith : (0:ℝ) ≤ y)]
          linarith
      have hlog2 : Real.log (‖s‖ + 3) ≤ 2 * Real.log T2 := by
        have hpos : 0 < ‖s‖ + 3 := by positivity
        have h2 : ‖s‖ + 3 ≤ T2 * T2 := by nlinarith
        calc Real.log (‖s‖ + 3) ≤ Real.log (T2 * T2) := Real.log_le_log hpos h2
          _ = 2 * Real.log T2 := by
            rw [Real.log_mul (by linarith) (by linarith)]; ring
      have hpow : ‖(x:ℂ) ^ s‖ = 1 / x := by
        rw [norm_natCast_cpow_of_pos hx0, hsre, Real.rpow_neg_one]
        ring
      show ‖-logDeriv riemannZeta s * (x:ℂ) ^ s‖ ≤ (10 + Cl) * Real.log T2 / x
      rw [norm_mul, norm_neg, hpow]
      have hb : ‖logDeriv riemannZeta s‖ ≤ (10 + Cl) * Real.log T2 := by
        nlinarith
      calc ‖logDeriv riemannZeta s‖ * (1 / x) ≤ (10 + Cl) * Real.log T2 * (1 / x) :=
            mul_le_mul_of_nonneg_right hb (by positivity)
        _ = (10 + Cl) * Real.log T2 / x := by ring
  -- horizontal edges
  have hHor (T : ℝ) (hT : ∀ σ : ℝ, -1 ≤ σ → σ ≤ 2 → riemannZeta ((σ:ℂ) + (T:ℂ) * Complex.I) ≠ 0 ∧
        ‖logDeriv riemannZeta ((σ:ℂ) + (T:ℂ) * Complex.I)‖ ≤ B) :
      ‖∫ σ in (-1:ℝ)..2, f ((σ:ℂ) + (T:ℂ) * I)‖ ≤ 3 * ((x:ℝ) ^ 2 * B) := by
    have H := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1) (b := 2)
      (C := (x:ℝ) ^ 2 * B) (f := fun σ : ℝ => f ((σ:ℂ) + (T:ℂ) * I)) ?_
    · rw [show |(2:ℝ) - -1| = 3 by norm_num] at H
      linarith
    · intro σ hσ
      rw [Set.uIoc_of_le (by norm_num)] at hσ
      obtain ⟨hσ1, hσ2⟩ := hσ
      have hpow : ‖(x:ℂ) ^ ((σ:ℂ) + (T:ℂ) * I)‖ ≤ (x:ℝ) ^ 2 := by
        rw [norm_natCast_cpow_of_pos hx0]
        have hre : ((σ:ℂ) + (T:ℂ) * I).re = σ := by simp
        rw [hre]
        calc (x:ℝ) ^ σ ≤ (x:ℝ) ^ (2:ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) hσ2
          _ = (x:ℝ) ^ 2 := by norm_cast
      show ‖-logDeriv riemannZeta ((σ:ℂ) + (T:ℂ) * I) * (x:ℂ) ^ ((σ:ℂ) + (T:ℂ) * I)‖ ≤ (x:ℝ) ^ 2 * B
      rw [norm_mul, norm_neg]
      have hb := (hT σ (by linarith) hσ2).2
      calc ‖logDeriv riemannZeta ((σ:ℂ) + (T:ℂ) * I)‖ * ‖(x:ℂ) ^ ((σ:ℂ) + (T:ℂ) * I)‖
          ≤ B * (x:ℝ) ^ 2 := mul_le_mul hb hpow (norm_nonneg _) hB
        _ = (x:ℝ) ^ 2 * B := by ring
  have hH1b : ‖H1‖ ≤ 3 * ((x:ℝ) ^ 2 * B) := hHor T1 hT1
  have hH2b : ‖H2‖ ≤ 3 * ((x:ℝ) ^ 2 * B) := hHor T2 hT2
  -- algebra
  set S : ℂ := ∑ ρ ∈ Z0, (analyticOrderNatAt riemannZeta ρ : ℂ) * (x:ℂ) ^ ρ with hS
  set c : ℂ := ((((T2 - T1) / (2 * Real.pi)) * ArithmeticFunction.vonMangoldt x : ℝ) : ℂ) with hc
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcc : c * (2 * Real.pi * I) = I * Rx := by
    rw [hc, hRx]
    push_cast
    field_simp
  have hsum : (∑ ρ ∈ Z0, -((analyticOrderNatAt riemannZeta ρ : ℂ) * (x:ℂ) ^ ρ)) = -S := by
    rw [Finset.sum_neg_distrib]
  have e1 : H1 - H2 + I * Rt - I * Lt = 2 * Real.pi * I * (-S) := by
    rw [← hRB, ← hsum]
    exact hres
  have key : (S + c) * (2 * Real.pi * I) = -(H1 - H2 + I * (Rt - Rx) - I * Lt) := by
    linear_combination e1 + hcc
  have hnorm2 : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hE : ‖S + c‖ * (2 * Real.pi) ≤
      ‖H1‖ + ‖H2‖ + ‖Rt - Rx‖ + ‖Lt‖ := by
    rw [← hnorm2, ← norm_mul, key, norm_neg]
    calc ‖H1 - H2 + I * (Rt - Rx) - I * Lt‖ ≤ ‖H1 - H2 + I * (Rt - Rx)‖ + ‖I * Lt‖ := norm_sub_le _ _
      _ ≤ ‖H1 - H2‖ + ‖I * (Rt - Rx)‖ + ‖I * Lt‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖H1‖ + ‖H2‖ + ‖I * (Rt - Rx)‖ + ‖I * Lt‖ := by gcongr; exact norm_sub_le _ _
      _ = ‖H1‖ + ‖H2‖ + ‖Rt - Rx‖ + ‖Lt‖ := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul]
  have h2pi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hSc : ‖S + c‖ ≤ ‖S + c‖ * (2 * Real.pi) := le_mul_of_one_le_right (norm_nonneg _) h2pi
  have ha : 0 ≤ (x:ℝ) ^ 3 := by positivity
  have hb' : 0 ≤ (x:ℝ) ^ 2 * B := by positivity
  have hc' : 0 ≤ (T2 - T1) * Real.log T2 / x := by
    apply div_nonneg _ hxpos.le
    exact mul_nonneg (by linarith) (by linarith)
  calc ‖S + c‖ ≤ ‖H1‖ + ‖H2‖ + ‖Rt - Rx‖ + ‖Lt‖ := hSc.trans hE
    _ ≤ 3 * ((x:ℝ) ^ 2 * B) + 3 * ((x:ℝ) ^ 2 * B) + CR * (x:ℝ) ^ 3 +
        (10 + Cl) * ((T2 - T1) * Real.log T2 / x) := by linarith
    _ ≤ (CR + 6 + 10 + Cl) * ((x:ℝ) ^ 3 + (x:ℝ) ^ 2 * B + (T2 - T1) * Real.log T2 / x) := by
      nlinarith [mul_nonneg hCR.le hb', mul_nonneg hCR.le hc', mul_nonneg hCl.le ha,
        mul_nonneg hCl.le hb']

end EDam02

end EDLandau

section EDZeros

open Complex
open LixiangAnalyticNumberTheory.RiemannZeta LixiangAnalyticNumberTheory.PrimeDistribution

namespace EDam02

theorem Z_zeta_an {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ riemannZeta s :=
  (differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton) s hs

theorem Z_order_ne_top {ρ : ℂ} (hρ : ρ ≠ 1) : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
  have hconn := (isConnected_compl_singleton_of_one_lt_rank
    (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) (1 : ℂ)).isPreconnected
  apply (differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton).analyticOrderAt_ne_top_of_isPreconnected
    hconn (x := (0 : ℂ)) (by simp) hρ
  rw [(Z_zeta_an zero_ne_one).analyticOrderAt_eq_zero.mpr (by rw [riemannZeta_zero]; norm_num)]
  simp

theorem Z_order_pos {ρ : ℂ} (hρ : ρ ≠ 1) (hz : riemannZeta ρ = 0) :
    0 < analyticOrderNatAt riemannZeta ρ := by
  have htop := Z_order_ne_top hρ
  have hne0 : analyticOrderAt riemannZeta ρ ≠ 0 := by
    rw [Ne, (Z_zeta_an hρ).analyticOrderAt_eq_zero]
    simpa using hz
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
  rw [← hk] at hne0
  have hk0 : k ≠ 0 := by
    intro h
    apply hne0
    rw [h]
    rfl
  unfold analyticOrderNatAt
  rw [← hk, ENat.toNat_natCast]
  omega

theorem Z_zero_of_order_pos {ρ : ℂ} (hρ : ρ ≠ 1) (h : 0 < analyticOrderNatAt riemannZeta ρ) :
    riemannZeta ρ = 0 := by
  by_contra hz
  have h0 : analyticOrderAt riemannZeta ρ = 0 := (Z_zeta_an hρ).analyticOrderAt_eq_zero.mpr hz
  unfold analyticOrderNatAt at h
  rw [h0] at h
  simp at h

theorem Z_exists_index (Z : ZetaZeroEnumeration) {ρ : ℂ} (hz : riemannZeta ρ = 0)
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) : ∃ n, Z.zero n = ρ := by
  have hmem : ρ ∈ CriticalStripZeros := mem_criticalStripZeros.mpr ⟨hz, h0, h1⟩
  have hρ1 : ρ ≠ 1 := by
    intro h
    rw [h] at h1
    simp at h1
  have hpos := Z_order_pos hρ1 hz
  rw [← Z.count_fiber ρ hmem] at hpos
  obtain ⟨n, hn⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
  exact ⟨n, hn⟩

theorem Z_pm (hP : RiemannHypothesisProp) : ∃ B : ℝ, 0 < B ∧ ∀ (Z : ZetaZeroEnumeration) (T : ℝ), 2 ≤ T →
    Z.poissonMass (⟨2, T⟩ : ℂ) ≤ B * (Real.exp 4 + Real.log T) ∧
    ‖deriv riemannZeta (⟨2, T⟩ : ℂ) / riemannZeta (⟨2, T⟩ : ℂ)‖ ≤ B * (Real.exp 4 + Real.log T) := by
  obtain ⟨B, hB, HB⟩ := selberg_poissonMass_and_logDeriv_le hP
  refine ⟨B, hB, fun Z T hT => ?_⟩
  have habs : |(⟨2, T⟩ : ℂ).im| = T := abs_of_pos (by show (0:ℝ) < T; linarith)
  have H := HB Z (s := (⟨2, T⟩ : ℂ)) (u := 2) (by show (1:ℝ)/2 < 2; norm_num)
    (by show (2:ℝ) ≤ 2; norm_num) (by rw [habs]; exact hT) (by norm_num)
    (by show (2:ℝ) ≤ (2 - 1/2) * 2; norm_num)
  rw [habs] at H
  have he : Real.exp ((2:ℝ) + 2) = Real.exp 4 := by norm_num
  rw [he] at H
  have hL : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hq : Real.exp (-(((⟨2, T⟩ : ℂ).re - 1/2) * 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    show -((2 - 1/2) * 2 : ℝ) ≤ 0
    norm_num
  refine ⟨H.1, H.2.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hB.le
  have := mul_le_mul_of_nonneg_right hq hL
  linarith

theorem Z_one_le_log {a : ℝ} (ha : 10 ≤ a) : 1 ≤ Real.log a := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

theorem Z_card (hP : RiemannHypothesisProp) : ∃ K0 : ℝ, 0 < K0 ∧ ∀ (Z : ZetaZeroEnumeration) (a : ℝ),
    10 ≤ a → ((Z.ordinateWindow (a + 1/2) (3/4)).card : ℝ) ≤ K0 * Real.log a := by
  obtain ⟨B, hB, HB⟩ := Z_pm hP
  refine ⟨6 * B * (Real.exp 4 + 2), by positivity, fun Z a ha => ?_⟩
  have hc := Z.card_ordinateWindow_le_poissonMass hP (w := (⟨2, a + 1/2⟩ : ℂ))
    (by show (1:ℝ)/2 < 2; norm_num) (d := 3/4) (by show (3:ℝ)/4 ≤ 2 - 1/2; norm_num)
  have hpm := (HB Z (a + 1/2) (by linarith)).1
  have hL1 := Z_one_le_log ha
  have hlog2 : Real.log (a + 1/2) ≤ 2 * Real.log a := by
    rw [← Real.log_rpow (by linarith)]
    apply Real.log_le_log (by linarith)
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    nlinarith
  have hc' : ((Z.ordinateWindow (a + 1/2) (3/4)).card : ℝ) ≤ 4 * (2 - 1/2) * Z.poissonMass (⟨2, a + 1/2⟩ : ℂ) := hc
  have he4 : 0 ≤ Real.exp 4 := (Real.exp_pos _).le
  have h1 : B * (Real.exp 4 + Real.log (a + 1/2)) ≤ B * (Real.exp 4 + 2) * Real.log a := by
    have : Real.exp 4 + Real.log (a + 1/2) ≤ (Real.exp 4 + 2) * Real.log a := by nlinarith
    calc B * (Real.exp 4 + Real.log (a + 1/2)) ≤ B * ((Real.exp 4 + 2) * Real.log a) :=
          mul_le_mul_of_nonneg_left this hB.le
      _ = _ := by ring
  nlinarith

theorem hor (hRH : RiemannHypothesis) : ∃ K : ℝ, 0 < K ∧ ∀ (T η : ℝ), 10 ≤ T → 0 < η → η ≤ 1 →
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → η ≤ |ρ.im - T|) →
    ∀ σ : ℝ, -1 ≤ σ → σ ≤ 2 → riemannZeta ((σ:ℂ) + (T:ℂ) * Complex.I) ≠ 0 ∧
      ‖logDeriv riemannZeta ((σ:ℂ) + (T:ℂ) * Complex.I)‖ ≤ K * Real.log T / η := by
  have hP : RiemannHypothesisProp := riemannHypothesisProp_iff_mathlib.mpr hRH
  obtain ⟨Z, -⟩ := exists_centered_logDeriv_riemannZeta
  obtain ⟨B, hB, HB⟩ := Z_pm hP
  obtain ⟨C1, hC1, HC1⟩ := norm_logDeriv_xi_sub_zeta_le
  refine ⟨2 + 2 * C1 + 25 * B * (Real.exp 4 + 1), by positivity, ?_⟩
  intro T η hT hη hη1 hgap σ hσ1 hσ2
  set s : ℂ := (σ:ℂ) + (T:ℂ) * Complex.I with hs_def
  have hsre : s.re = σ := by simp [s]
  have hsim : s.im = T := by simp [s]
  have hL1 : 1 ≤ Real.log T := Z_one_le_log hT
  have hz : riemannZeta s ≠ 0 := by
    intro hz
    have htriv : ¬ ∃ n : ℕ, s = -2 * ((n:ℂ) + 1) := by
      rintro ⟨n, hn⟩
      have h := congrArg Complex.im hn
      rw [hsim] at h
      simp at h
      linarith
    obtain ⟨h0, h1⟩ := nontrivial_zero_re_mem_Ioo hz htriv
    have := hgap s hz h0 h1
    rw [hsim, sub_self, abs_zero] at this
    linarith
  refine ⟨hz, ?_⟩
  have hxi : xi s ≠ 0 := fun hx => hz (xi_eq_zero_iff.mp hx).1
  have hs0 : s ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    rw [hsim] at this
    simp at this
    linarith
  let w : ℂ := ⟨2, T⟩
  have hwre : w.re = 2 := rfl
  have hwim : w.im = T := rfl
  have hwin := Z.norm_logDeriv_xi_sub_window_le hP (s := s) (w := w) (by rw [hwre]; norm_num)
    (by rw [hsim, hwim]) (by rw [hsre, hwre, abs_le]; constructor <;> linarith) hs0 hxi
  have hcard := Z.card_ordinateWindow_le_poissonMass hP (w := w) (by rw [hwre]; norm_num)
    (d := (w.re - 1/2)/8) (by rw [hwre]; norm_num)
  rw [hwre] at hcard
  obtain ⟨hpm, hzw⟩ := HB Z T (by linarith)
  set P : ℝ := B * (Real.exp 4 + Real.log T) with hP_def
  have hP0 : 0 ≤ P := by positivity
  set W := Z.ordinateWindow w.im ((w.re - 1/2)/8) with hW
  have hterm : ∀ n, ‖1 / (s - Z.zero n)‖ ≤ 1 / η := by
    intro n
    obtain ⟨hz0, h0, h1⟩ := mem_criticalStripZeros.mp (Z.mem_strip n)
    have hg := hgap (Z.zero n) hz0 h0 h1
    have him : |(Z.zero n).im - T| ≤ ‖s - Z.zero n‖ := by
      have := Complex.abs_im_le_norm (s - Z.zero n)
      rw [Complex.sub_im, hsim, abs_sub_comm] at this
      exact this
    rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le hη (hg.trans him)
  have hsum : ‖∑ n ∈ W, 1 / (s - Z.zero n)‖ ≤ (W.card : ℝ) * (1 / η) := by
    calc ‖∑ n ∈ W, 1 / (s - Z.zero n)‖ ≤ ∑ n ∈ W, ‖1 / (s - Z.zero n)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ W, 1 / η := Finset.sum_le_sum fun n _ => hterm n
      _ = (W.card : ℝ) * (1 / η) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hW6 : (W.card : ℝ) ≤ 6 * P := by
    have : (W.card : ℝ) ≤ 4 * (2 - 1/2) * Z.poissonMass w := hcard
    nlinarith
  have hxiw : ‖deriv xi w / xi w‖ ≤ P + (Real.log T + C1) := by
    have hzw0 : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by rw [hwre]; norm_num)
    have H := HC1 (s := w) (by rw [hwre]; norm_num) (by rw [hwre]) (by rw [hwim, abs_of_pos (by linarith)]; linarith) hzw0
    rw [hwim, abs_of_pos (by linarith)] at H
    calc ‖deriv xi w / xi w‖
        = ‖deriv riemannZeta w / riemannZeta w +
            (deriv xi w / xi w - deriv riemannZeta w / riemannZeta w)‖ := by congr 1; ring
      _ ≤ ‖deriv riemannZeta w / riemannZeta w‖ +
            ‖deriv xi w / xi w - deriv riemannZeta w / riemannZeta w‖ := norm_add_le _ _
      _ ≤ P + (Real.log T + C1) := add_le_add hzw H
  have hxis : ‖deriv xi s / xi s‖ ≤ ‖deriv xi w / xi w‖ + (W.card : ℝ) * (1 / η) + 18 * P := by
    have h18 : 18 * Z.poissonMass w ≤ 18 * P := by linarith
    calc ‖deriv xi s / xi s‖
        = ‖deriv xi w / xi w + ∑ n ∈ W, 1 / (s - Z.zero n) +
            (deriv xi s / xi s - deriv xi w / xi w - ∑ n ∈ W, 1 / (s - Z.zero n))‖ := by
          congr 1; ring
      _ ≤ ‖deriv xi w / xi w + ∑ n ∈ W, 1 / (s - Z.zero n)‖ +
            ‖deriv xi s / xi s - deriv xi w / xi w - ∑ n ∈ W, 1 / (s - Z.zero n)‖ := norm_add_le _ _
      _ ≤ (‖deriv xi w / xi w‖ + ‖∑ n ∈ W, 1 / (s - Z.zero n)‖) + 18 * P := by
          apply add_le_add (norm_add_le _ _)
          exact hwin.trans h18
      _ ≤ ‖deriv xi w / xi w‖ + (W.card : ℝ) * (1 / η) + 18 * P := by linarith
  have hzs : ‖deriv riemannZeta s / riemannZeta s‖ ≤ ‖deriv xi s / xi s‖ + (Real.log T + C1) := by
    have H := HC1 (s := s) (by rw [hsre]; linarith) (by rw [hsre]; linarith)
      (by rw [hsim, abs_of_pos (by linarith)]; linarith) hz
    rw [hsim, abs_of_pos (by linarith)] at H
    calc ‖deriv riemannZeta s / riemannZeta s‖
        = ‖deriv xi s / xi s - (deriv xi s / xi s - deriv riemannZeta s / riemannZeta s)‖ := by
          congr 1; ring
      _ ≤ ‖deriv xi s / xi s‖ + ‖deriv xi s / xi s - deriv riemannZeta s / riemannZeta s‖ :=
          norm_sub_le _ _
      _ ≤ _ := by linarith
  rw [logDeriv_apply]
  set L := Real.log T
  set ι := 1 / η with hι
  have hι1 : 1 ≤ ι := by rw [hι, le_div_iff₀ hη]; linarith
  have hPL : P ≤ B * (Real.exp 4 + 1) * L := by
    rw [hP_def]
    have he4 : 0 ≤ Real.exp 4 := (Real.exp_pos _).le
    have : Real.exp 4 + L ≤ (Real.exp 4 + 1) * L := by nlinarith
    calc B * (Real.exp 4 + L) ≤ B * ((Real.exp 4 + 1) * L) := mul_le_mul_of_nonneg_left this hB.le
      _ = _ := by ring
  have hdiv : (2 + 2 * C1 + 25 * B * (Real.exp 4 + 1)) * L / η =
      (2 + 2 * C1 + 25 * B * (Real.exp 4 + 1)) * L * ι := by rw [hι]; ring
  rw [hdiv]
  have hWι : (W.card : ℝ) * ι ≤ 6 * P * ι := mul_le_mul_of_nonneg_right hW6 (by linarith)
  have hL0 : 0 ≤ L := by linarith
  have hBe : 0 ≤ B * (Real.exp 4 + 1) := by positivity
  -- total ≤ 2L + 2C1 + 19P + 6Pι
  have htot : ‖deriv riemannZeta s / riemannZeta s‖ ≤ 2 * L + 2 * C1 + 19 * P + 6 * P * ι := by
    linarith
  have hA : 2 * L + 2 * C1 ≤ (2 + 2 * C1) * L * ι := by
    have h1 : (2 + 2 * C1) * L ≤ (2 + 2 * C1) * L * ι :=
      le_mul_of_one_le_right (by positivity) hι1
    have h2 : 2 * L + 2 * C1 ≤ (2 + 2 * C1) * L := by nlinarith
    linarith
  have hB1 : 19 * P ≤ 19 * (B * (Real.exp 4 + 1) * L) * ι := by nlinarith
  have hB2 : 6 * P * ι ≤ 6 * (B * (Real.exp 4 + 1) * L) * ι := by nlinarith
  nlinarith

set_option maxHeartbeats 1000000 in
theorem good (hRH : RiemannHypothesis) : ∃ K : ℝ, 1 ≤ K ∧ ∀ a : ℝ, 10 ≤ a →
    ∃ T : ℝ, a ≤ T ∧ T ≤ a + 1 ∧
      ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 1 / (K * Real.log a) ≤ |ρ.im - T| := by
  have hP : RiemannHypothesisProp := riemannHypothesisProp_iff_mathlib.mpr hRH
  obtain ⟨Z, -⟩ := exists_centered_logDeriv_riemannZeta
  obtain ⟨K0, hK0, HK0⟩ := Z_card hP
  refine ⟨4 * K0 + 4, by linarith, fun a ha => ?_⟩
  classical
  set W := Z.ordinateWindow (a + 1/2) (3/4) with hW
  set M : ℕ := W.card + 1 with hM
  have hMr : (M : ℝ) = W.card + 1 := by rw [hM, Nat.cast_add, Nat.cast_one]
  have hMpos : (0 : ℝ) < M := by rw [hMr]; positivity
  let Tk : ℕ → ℝ := fun k => a + (2 * k + 1) / (2 * M)
  let bad : ℕ → Prop := fun k => ∃ n ∈ W, |(Z.zero n).im - Tk k| < 1 / (2 * M)
  let Bd := (Finset.range M).filter bad
  let f : ℕ → ℕ := fun k => if h : bad k then Classical.choose h else 0
  have hf : ∀ k, bad k → f k ∈ W ∧ |(Z.zero (f k)).im - Tk k| < 1 / (2 * M) := by
    intro k hk
    have hc := Classical.choose_spec hk
    have hfk : f k = Classical.choose hk := dite_eq_left hk
    rw [hfk]
    exact hc
  have hhalf : (1 : ℝ) / M = 1 / (2 * M) + 1 / (2 * M) := by
    field_simp
    ring1
  have hdist : ∀ k j : ℕ, |Tk k - Tk j| < 1 / M → k = j := by
    intro k j h
    have he : Tk k - Tk j = ((k : ℝ) - j) / M := by
      simp only [Tk]
      field_simp
      ring1
    rw [he, abs_div, abs_of_pos hMpos] at h
    have h' := (div_lt_div_iff_of_pos_right hMpos).mp h
    rw [abs_lt] at h'
    rcases lt_trichotomy k j with hkj | hkj | hkj
    · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast hkj
      linarith [h'.1]
    · exact hkj
    · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hkj
      linarith [h'.2]
  have hinj : Set.InjOn f (Bd : Set ℕ) := by
    intro k hk j hj hkj
    have hk' := (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2
    have hj' := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
    have h1 := (hf k hk').2
    have h2 := (hf j hj').2
    rw [hkj] at h1
    apply hdist
    rw [abs_lt] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hmaps : Set.MapsTo f (Bd : Set ℕ) (W : Set ℕ) := by
    intro k hk
    exact Finset.mem_coe.mpr (hf k (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2).1
  have hcardB : Bd.card ≤ W.card := Finset.card_le_card_of_injOn f hmaps hinj
  have hlt : Bd.card < (Finset.range M).card := by rw [Finset.card_range]; omega
  obtain ⟨k, hkM, hkB⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hnb : ¬ bad k := fun h => hkB (Finset.mem_filter.mpr ⟨hkM, h⟩)
  have hkM' : (k : ℝ) + 1 ≤ M := by exact_mod_cast (Finset.mem_range.mp hkM)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hTlo : 0 ≤ (2 * (k : ℝ) + 1) / (2 * M) := by positivity
  have hThi : (2 * (k : ℝ) + 1) / (2 * M) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hThi' : (2 * (k : ℝ) + 1) / (2 * M) ≤ 1 / 2 + 1 / 2 := by linarith
  refine ⟨Tk k, by simp only [Tk]; linarith, by simp only [Tk]; linarith, ?_⟩
  intro ρ hz h0 h1
  obtain ⟨n, rfl⟩ := Z_exists_index Z hz h0 h1
  have hL1 := Z_one_le_log ha
  have hNle : (W.card : ℝ) ≤ K0 * Real.log a := HK0 Z a ha
  have hgoal_le : 1 / ((4 * K0 + 4) * Real.log a) ≤ 1 / (4 * M) := by
    refine one_div_le_one_div_of_le ?_ ?_
    · positivity
    rw [hMr]
    linarith
  apply hgoal_le.trans
  by_cases hn : n ∈ W
  · have hnot : ¬ |(Z.zero n).im - Tk k| < 1 / (2 * M) := fun h => hnb ⟨n, hn, h⟩
    calc 1 / (4 * (M : ℝ)) ≤ 1 / (2 * M) := one_div_le_one_div_of_le (by positivity) (by linarith)
      _ ≤ _ := not_lt.mp hnot
  · have hfar : ¬ |(Z.zero n).im - (a + 1/2)| < 3/4 := fun h => hn (Z.mem_ordinateWindow.mpr h)
    replace hfar := not_lt.mp hfar
    have hM1 : (1 : ℝ) ≤ M := by rw [hMr]; linarith [Nat.cast_nonneg (α := ℝ) W.card]
    have h4 : 1 / (4 * (M : ℝ)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hTc : |Tk k - (a + 1/2)| ≤ 1/2 := by
      simp only [Tk]
      rw [abs_le]
      constructor <;> linarith
    have htri := abs_sub_abs_le_abs_sub ((Z.zero n).im - (a + 1/2)) (Tk k - (a + 1/2))
    have he : (Z.zero n).im - (a + 1/2) - (Tk k - (a + 1/2)) = (Z.zero n).im - Tk k := by ring
    rw [he] at htri
    linarith

theorem cnt (hRH : RiemannHypothesis) : ∃ K : ℝ, 0 < K ∧ ∀ a : ℝ, 10 ≤ a → ∀ S : Finset ℝ,
    (∀ y ∈ S, a ≤ y ∧ y ≤ a + 1 ∧ 0 < analyticOrderNatAt riemannZeta ((1/2:ℂ) + Complex.I * y)) →
    (∑ y ∈ S, (analyticOrderNatAt riemannZeta ((1/2:ℂ) + Complex.I * y) : ℝ)) ≤ K * Real.log a := by
  have hP : RiemannHypothesisProp := riemannHypothesisProp_iff_mathlib.mpr hRH
  obtain ⟨Z, -⟩ := exists_centered_logDeriv_riemannZeta
  obtain ⟨K0, hK0, HK0⟩ := Z_card hP
  refine ⟨K0, hK0, fun a ha S hS => ?_⟩
  classical
  set W := Z.ordinateWindow (a + 1/2) (3/4) with hW
  let F : ℝ → Finset ℕ := fun y => W.filter (fun n => Z.zero n = (1/2:ℂ) + Complex.I * y)
  have hre : ∀ y : ℝ, ((1/2:ℂ) + Complex.I * y).re = 1/2 := by intro y; simp
  have him : ∀ y : ℝ, ((1/2:ℂ) + Complex.I * y).im = y := by intro y; simp
  have hF : ∀ y ∈ S, (F y).card = analyticOrderNatAt riemannZeta ((1/2:ℂ) + Complex.I * y) := by
    intro y hy
    obtain ⟨hy1, hy2, hpos⟩ := hS y hy
    have hne1 : (1/2:ℂ) + Complex.I * y ≠ 1 := by
      intro h
      have h' := congrArg Complex.re h
      rw [hre] at h'
      norm_num at h'
    have hz := Z_zero_of_order_pos hne1 hpos
    have hmem : (1/2:ℂ) + Complex.I * y ∈ CriticalStripZeros :=
      mem_criticalStripZeros.mpr ⟨hz, by rw [hre]; norm_num, by rw [hre]; norm_num⟩
    rw [← Z.count_fiber _ hmem, ← Set.ncard_coe_finset]
    congr 1
    ext n
    simp only [F, Finset.mem_coe, Finset.mem_filter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨-, h⟩
      exact h
    · intro h
      refine ⟨Z.mem_ordinateWindow.mpr ?_, h⟩
      rw [h, him, abs_lt]
      constructor <;> linarith
  have hdisj : (S : Set ℝ).PairwiseDisjoint F := by
    intro y _ y' _ hne
    show Disjoint (F y) (F y')
    rw [Finset.disjoint_left]
    intro n hn hn'
    simp only [F, Finset.mem_filter] at hn hn'
    apply hne
    have h' := congrArg Complex.im (hn.2.symm.trans hn'.2)
    rwa [him, him] at h'
  have hsum : (∑ y ∈ S, (analyticOrderNatAt riemannZeta ((1/2:ℂ) + Complex.I * y) : ℝ)) =
      ((S.biUnion F).card : ℝ) := by
    rw [Finset.card_biUnion hdisj]
    push_cast
    apply Finset.sum_congr rfl
    intro y hy
    rw [hF y hy]
  have hsub : S.biUnion F ⊆ W := by
    intro n hn
    obtain ⟨y, -, hy⟩ := Finset.mem_biUnion.mp hn
    exact (Finset.mem_filter.mp hy).1
  rw [hsum]
  calc ((S.biUnion F).card : ℝ) ≤ W.card := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ K0 * Real.log a := HK0 Z a ha

end EDam02

end EDZeros

section EDFinal

open Complex

namespace EDam02

theorem mert : ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, 1 ≤ x →
    |(∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, Real.log (p:ℝ) / (p:ℝ)) - Real.log x| ≤ M := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ x : ℝ, 1 ≤ x →
      |CaiChenMertens.primeLogDivSum x - Real.log x| ≤ K :=
    ⟨_, fun x hx => CaiChenMertens.mertens_first hx⟩
  refine ⟨max K 1, by positivity, fun x hx => ?_⟩
  exact (hK x hx).trans (le_max_left _ _)

theorem F_zeta_diffOn : DifferentiableOn ℂ riemannZeta {1}ᶜ :=
  fun _ hz => (differentiableAt_riemannZeta hz).differentiableWithinAt

theorem F_zeta_an {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ riemannZeta s :=
  (F_zeta_diffOn.analyticOnNhd isOpen_compl_singleton) s hs

theorem F_zeta_finite_order {s : ℂ} (hs : s ≠ 1) : analyticOrderAt riemannZeta s ≠ ⊤ := by
  have hconn := (isConnected_compl_singleton_of_one_lt_rank
    (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) (1 : ℂ)).isPreconnected
  apply (F_zeta_diffOn.analyticOnNhd isOpen_compl_singleton).analyticOrderAt_ne_top_of_isPreconnected
    hconn (x := (0 : ℂ)) (by simp) hs
  rw [(F_zeta_an zero_ne_one).analyticOrderAt_eq_zero.mpr (by rw [riemannZeta_zero]; norm_num)]
  simp

theorem F_ord_pos_iff {s : ℂ} (hs : s ≠ 1) :
    0 < analyticOrderNatAt riemannZeta s ↔ riemannZeta s = 0 := by
  have hfin := F_zeta_finite_order hs
  have han := F_zeta_an hs
  constructor
  · intro h
    by_contra hne
    have h0 := han.analyticOrderAt_eq_zero.mpr hne
    unfold analyticOrderNatAt at h
    rw [h0] at h
    simp at h
  · intro h
    have h0 : analyticOrderAt riemannZeta s ≠ 0 := fun h' => (han.analyticOrderAt_eq_zero.mp h') h
    unfold analyticOrderNatAt
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfin
    rw [← hk] at h0 ⊢
    have hk0 : k ≠ 0 := fun he => h0 (by rw [he]; rfl)
    simpa using Nat.pos_of_ne_zero hk0

theorem F_norm_expI (r : ℝ) : ‖Complex.exp (I * (r:ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I r

theorem F_exp_split (a y t : ℝ) : Complex.exp (I * (a:ℂ) * ((y - t : ℝ) : ℂ)) =
    Complex.exp (I * ((-(a*t) : ℝ) : ℂ)) * Complex.exp (I * ((a*y : ℝ):ℂ)) := by
  rw [← Complex.exp_add]; congr 1
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg]; ring

theorem F_cpow_half (p : ℕ) (hp : 0 < p) (y : ℝ) :
    (p:ℂ) ^ ((1/2:ℂ) + Complex.I * (y:ℂ)) =
      (Real.sqrt p : ℂ) * Complex.exp (I * ((Real.log p * y : ℝ) : ℂ)) := by
  have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [Complex.cpow_add _ _ hp0]
  congr 1
  · rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg p), Complex.ofReal_natCast]
    congr 1
    simp
  · rw [Complex.cpow_def_of_ne_zero hp0, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log (Nat.cast_nonneg p)]
    congr 1
    simp only [Complex.ofReal_mul]; ring

theorem F_per_prime (Γ : Finset ℝ) (t T1 T2 : ℝ) (p : ℕ) (hp : 2 ≤ p) (E D : ℝ)
    (hL : ‖(∑ y ∈ Γ.filter (fun y => T1 < y ∧ y < T2),
        (analyticOrderNatAt riemannZeta ((1/2:ℂ) + Complex.I * y) : ℂ) * (p:ℂ) ^ ((1/2:ℂ) + Complex.I * (y:ℂ))) +
        ((((T2 - T1) / (2 * Real.pi)) * Real.log p : ℝ) : ℂ)‖ ≤ E)
    (hD : ∑ y ∈ Γ.filter (fun y => ¬ (T1 < y ∧ y < T2)),
        (analyticOrderNatAt riemannZeta ((1/2:ℂ) + Complex.I * y) : ℝ) ≤ D) :
    (((T2 - T1) / (2 * Real.pi)) * Real.log p - E) / Real.sqrt p - D ≤
      ‖∑ y ∈ Γ, (analyticOrderNatAt riemannZeta ((1/2:ℂ) + Complex.I * y) : ℂ) *
        Complex.exp (Complex.I * (Real.log p : ℝ) * ((y - t : ℝ) : ℂ))‖ := by
  set m : ℝ → ℂ := fun y => (analyticOrderNatAt riemannZeta ((1/2:ℂ) + Complex.I * y) : ℂ) with hm
  set e : ℝ → ℂ := fun y => Complex.exp (I * ((Real.log p * y : ℝ) : ℂ)) with he
  have hp0 : 0 < p := by omega
  have hsq : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by exact_mod_cast hp0)
  set G1 := ∑ y ∈ Γ.filter (fun y => T1 < y ∧ y < T2), m y * e y with hG1
  set G2 := ∑ y ∈ Γ.filter (fun y => ¬ (T1 < y ∧ y < T2)), m y * e y with hG2
  have hsum1 : (∑ y ∈ Γ.filter (fun y => T1 < y ∧ y < T2),
        (analyticOrderNatAt riemannZeta ((1/2:ℂ) + Complex.I * y) : ℂ) * (p:ℂ) ^ ((1/2:ℂ) + Complex.I * (y:ℂ))) =
      (Real.sqrt p : ℂ) * G1 := by
    rw [hG1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [F_cpow_half p hp0 y]
    simp only [hm, he]
    ring
  have hfull : (∑ y ∈ Γ, (analyticOrderNatAt riemannZeta ((1/2:ℂ) + Complex.I * y) : ℂ) *
        Complex.exp (Complex.I * (Real.log p : ℝ) * ((y - t : ℝ) : ℂ))) =
      Complex.exp (I * ((-(Real.log p * t) : ℝ) : ℂ)) * (G1 + G2) := by
    rw [hG1, hG2, Finset.sum_filter_add_sum_filter_not, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hm, he]
    rw [F_exp_split]
    ring
  have hG2b : ‖G2‖ ≤ D := by
    refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) hD)
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hm, he, norm_mul, F_norm_expI, mul_one, Complex.norm_natCast]
  have hG1b : ((T2 - T1) / (2 * Real.pi)) * Real.log p - E ≤ Real.sqrt p * ‖G1‖ := by
    rw [hsum1] at hL
    have h1 := norm_sub_norm_le (((((T2 - T1) / (2 * Real.pi)) * Real.log p : ℝ) : ℂ))
      (-((Real.sqrt p : ℂ) * G1))
    have h2 : ‖(((((T2 - T1) / (2 * Real.pi)) * Real.log p : ℝ) : ℂ)) - -((Real.sqrt p : ℂ) * G1)‖ ≤ E := by
      rw [sub_neg_eq_add, add_comm]; exact hL
    have h3 : ‖-((Real.sqrt p : ℂ) * G1)‖ = Real.sqrt p * ‖G1‖ := by
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq]
    have h4 : ((T2 - T1) / (2 * Real.pi)) * Real.log p ≤
        ‖(((((T2 - T1) / (2 * Real.pi)) * Real.log p : ℝ) : ℂ))‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
    linarith
  have hG1c : (((T2 - T1) / (2 * Real.pi)) * Real.log p - E) / Real.sqrt p ≤ ‖G1‖ := by
    rw [div_le_iff₀ hsq]; linarith
  rw [hfull, norm_mul, F_norm_expI, one_mul]
  have := norm_sub_norm_le G1 (-G2)
  rw [sub_neg_eq_add, norm_neg] at this
  linarith


theorem F_chooseN (a b X : ℝ) : ∃ N : ℕ, 3 ≤ N ∧ a ≤ (N:ℝ)^16 ∧ b ≤ (N:ℝ) ∧ X ≤ Real.log (N:ℝ) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈max (max a b) (Real.exp X)⌉₊ := ⟨_, rfl⟩
  have h1 : max (max a b) (Real.exp X) ≤ (m:ℝ) := by rw [hm]; exact Nat.le_ceil _
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hN : max (max a b) (Real.exp X) ≤ ((m + 3 : ℕ) : ℝ) := by push_cast; linarith
  have hN1 : (1:ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by push_cast; linarith
  refine ⟨m + 3, by omega, ?_, ?_, ?_⟩
  · have : ((m + 3 : ℕ) : ℝ) ≤ ((m + 3 : ℕ) : ℝ)^16 := le_self_pow₀ hN1 (by norm_num)
    have : a ≤ max (max a b) (Real.exp X) := le_trans (le_max_left _ _) (le_max_left _ _)
    linarith
  · have : b ≤ max (max a b) (Real.exp X) := le_trans (le_max_right _ _) (le_max_left _ _)
    linarith
  · have h2 : Real.exp X ≤ ((m + 3 : ℕ) : ℝ) := le_trans (le_max_right _ _) hN
    calc X = Real.log (Real.exp X) := (Real.log_exp X).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos X) h2

theorem F_log_ge_one {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  have he : Real.exp 1 ≤ x := by
    have := Real.exp_one_lt_d9
    linarith
  calc (1:ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) he

theorem F_cell (l : ℝ) (p q : ℕ) (hp : 1 ≤ p) (hpq : p < q) (hl : 2*Real.pi*((p:ℝ)+1) ≤ l) :
    Int.floor (Real.log (p:ℝ) / (2*Real.pi/l)) ≠ Int.floor (Real.log (q:ℝ) / (2*Real.pi/l)) := by
  have hpi := Real.pi_pos
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hl0 : 0 < l := by nlinarith
  have hc : 0 < 2*Real.pi/l := by positivity
  have hq1 : (p:ℝ) + 1 ≤ q := by exact_mod_cast hpq
  have hlog1 : 1/((p:ℝ)+1) ≤ Real.log ((p:ℝ)+1) - Real.log p := by
    have hx : 0 < ((p:ℝ)+1)/p := by positivity
    have h := Real.one_sub_inv_le_log_of_pos hx
    rw [Real.log_div (by positivity) (by positivity), inv_div] at h
    have e : 1 - (p:ℝ)/((p:ℝ)+1) = 1/((p:ℝ)+1) := by field_simp; ring
    linarith
  have hlog2 : Real.log ((p:ℝ)+1) ≤ Real.log q := Real.log_le_log (by positivity) hq1
  have hcell : 2*Real.pi/l ≤ 1/((p:ℝ)+1) := by
    rw [div_le_div_iff₀ hl0 (by positivity)]; linarith
  have hdiff : 1 ≤ Real.log q / (2*Real.pi/l) - Real.log p / (2*Real.pi/l) := by
    rw [← sub_div, le_div_iff₀ hc]; linarith
  intro hfl
  have h1 := Int.floor_le (Real.log p / (2*Real.pi/l))
  have h2 := Int.lt_floor_add_one (Real.log q / (2*Real.pi/l))
  rw [← hfl] at h2
  linarith

theorem F_mert_interval (M : ℝ) (hM : ∀ x : ℝ, 1 ≤ x →
    |(∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, Real.log (p:ℝ) / (p:ℝ)) - Real.log x| ≤ M)
    (N : ℕ) (hN : 1 ≤ N) :
    Real.log (N:ℝ) * (Real.log (N:ℝ) - 2*M) ≤
      ∑ p ∈ (Finset.Icc N (N^2)).filter Nat.Prime, Real.log (p:ℝ)^2 / (p:ℝ) := by
  have hf0 : ∀ p : ℕ, 0 ≤ Real.log (p:ℝ) / (p:ℝ) :=
    fun p => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hL0 : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg hN1
  have h1 := hM ((N^2 : ℕ) : ℝ) (by exact_mod_cast Nat.one_le_pow _ _ hN)
  rw [Nat.floor_natCast] at h1
  have hlog2 : Real.log ((N^2:ℕ):ℝ) = 2 * Real.log N := by
    push_cast; rw [Real.log_pow]; push_cast; ring
  rw [hlog2] at h1
  have h2 := hM (N:ℝ) hN1
  rw [Nat.floor_natCast] at h2
  have hA := (abs_le.mp h1).1
  have hB := (abs_le.mp h2).2
  have hsub : (Finset.range (N^2+1)).filter Nat.Prime ⊆
      (Finset.Icc N (N^2)).filter Nat.Prime ∪ (Finset.range (N+1)).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Icc] at hp ⊢
    by_cases h : N ≤ p
    · left; exact ⟨⟨h, by omega⟩, hp.2⟩
    · right; exact ⟨by omega, hp.2⟩
  have hU : ∑ p ∈ (Finset.range (N^2+1)).filter Nat.Prime, Real.log (p:ℝ) / (p:ℝ) ≤
      ∑ p ∈ (Finset.Icc N (N^2)).filter Nat.Prime, Real.log (p:ℝ) / (p:ℝ) +
      ∑ p ∈ (Finset.range (N+1)).filter Nat.Prime, Real.log (p:ℝ) / (p:ℝ) := by
    calc _ ≤ ∑ p ∈ ((Finset.Icc N (N^2)).filter Nat.Prime ∪ (Finset.range (N+1)).filter Nat.Prime),
          Real.log (p:ℝ) / (p:ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hf0 p)
      _ ≤ _ := by
          rw [← Finset.sum_union_inter]
          have : 0 ≤ ∑ p ∈ ((Finset.Icc N (N^2)).filter Nat.Prime ∩ (Finset.range (N+1)).filter Nat.Prime),
              Real.log (p:ℝ) / (p:ℝ) := Finset.sum_nonneg (fun p _ => hf0 p)
          linarith
  have hPf : Real.log N - 2*M ≤
      ∑ p ∈ (Finset.Icc N (N^2)).filter Nat.Prime, Real.log (p:ℝ) / (p:ℝ) := by linarith
  have hterm : ∀ p ∈ (Finset.Icc N (N^2)).filter Nat.Prime,
      Real.log N * (Real.log (p:ℝ) / (p:ℝ)) ≤ Real.log (p:ℝ)^2/(p:ℝ) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    have hlp : Real.log N ≤ Real.log p := Real.log_le_log (by positivity) (by exact_mod_cast hp.1.1)
    have e : Real.log (p:ℝ)^2/(p:ℝ) = Real.log p * (Real.log (p:ℝ) / (p:ℝ)) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hlp (hf0 p)
  calc Real.log N * (Real.log N - 2*M) ≤
        Real.log N * ∑ p ∈ (Finset.Icc N (N^2)).filter Nat.Prime, Real.log (p:ℝ) / (p:ℝ) :=
        mul_le_mul_of_nonneg_left hPf hL0
    _ = ∑ p ∈ (Finset.Icc N (N^2)).filter Nat.Prime, Real.log N * (Real.log (p:ℝ) / (p:ℝ)) :=
        Finset.mul_sum _ _ _
    _ ≤ _ := Finset.sum_le_sum hterm

theorem F_sq_lower (A E D s w : ℝ) (hs : 0 < s) (hA : 0 ≤ A) (hED : E + D*s ≤ A/2)
    (hw : (A - E)/s - D ≤ w) : A^2/(4*s^2) ≤ w^2 := by
  have h1 : A/(2*s) ≤ (A - E)/s - D := by
    have e : (A - E)/s - D = (A - E - D*s)/s := by field_simp
    rw [e, div_le_div_iff₀ (by positivity) hs]
    nlinarith [mul_nonneg (by linarith : 0 ≤ A - E - D*s - A/2) hs.le]
  have h2 : 0 ≤ A/(2*s) := by positivity
  have h3 : A/(2*s) ≤ w := le_trans h1 hw
  calc A^2/(4*s^2) = (A/(2*s))^2 := by field_simp; ring
    _ ≤ w^2 := pow_le_pow_left₀ h2 h3 2

theorem F_quad {J : ℕ} (w v : Fin J → ℂ) (hv : ∀ j, v j = starRingEnd ℂ (w j)) (R : ℝ)
    (h : ‖∑ j, v j * w j‖^2 ≤ R * ∑ j, ‖v j‖^2) :
    (∑ j, ‖w j‖^2)^2 ≤ R * ∑ j, ‖w j‖^2 := by
  have e1 : ∑ j, v j * w j = ((∑ j, ‖w j‖^2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hv j, Complex.conj_mul']
  have e2 : ∀ j, ‖v j‖ = ‖w j‖ := fun j => by rw [hv j, Complex.norm_conj]
  rw [e1, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun j _ => by positivity)] at h
  simpa only [e2] using h

theorem F_final (l L M C S R d : ℝ) (hl : 0 < l) (hL : 2*M + 1024*Real.pi*C + 1 ≤ L) (hL1 : 1 ≤ L)
    (hC : 0 < C) (hd : l/2 ≤ d) (hS : d^2/(16*Real.pi^2) * (L*(L - 2*M)) ≤ S)
    (hR : R ≤ 16*C*l^2*L/Real.pi) (hR0 : 0 ≤ R) (hSR : S^2 ≤ R*S) : False := by
  have hpi := Real.pi_pos
  have hLM : 0 < L - 2*M := by nlinarith
  have hd0 : 0 ≤ d := by linarith
  have hd2 : l^2/4 ≤ d^2 := by nlinarith
  have hLL : 0 ≤ L*(L - 2*M) := by positivity
  have hS1 : l^2/4/(16*Real.pi^2) * (L*(L-2*M)) ≤ S := by
    refine le_trans ?_ hS
    gcongr
  have key : R < S := by
    calc R ≤ 16*C*l^2*L/Real.pi := hR
      _ < l^2/4/(16*Real.pi^2) * (L*(L-2*M)) := by
          rw [div_lt_iff₀ hpi]
          have e : l^2/4/(16*Real.pi^2) * (L*(L-2*M)) * Real.pi =
              l^2 * L * (L - 2*M) / (64*Real.pi) := by field_simp; ring
          rw [e, lt_div_iff₀ (by positivity)]
          have h3 : 1024*Real.pi*C < L - 2*M := by linarith
          have h4 : 0 < l^2 * L := by positivity
          nlinarith [mul_lt_mul_of_pos_right h3 h4]
      _ ≤ S := hS1
  have hS0 : 0 < S := lt_of_le_of_lt hR0 key
  nlinarith [mul_lt_mul_of_pos_right key hS0]

theorem F_err (n L CL KH KG KC p d lT : ℝ) (hn : 3 ≤ n) (hL1 : 1 ≤ L) (hLn : L ≤ n)
    (hCL : 0 < CL) (hKH : 0 < KH) (hKG : 1 ≤ KG) (hKC : 0 < KC)
    (hp1 : n ≤ p) (hp2 : p ≤ n^2) (hd1 : n^8/2 ≤ d) (hd2 : d ≤ n^8) (hlT0 : 0 ≤ lT)
    (hlT : lT ≤ 17*L) (hlogp : L ≤ Real.log p)
    (hQ : 8 * Real.pi * (CL * (18 + 289*KH*KG) + 33*KC) ≤ n) :
    CL * (p^3 + p^2 * (KH*KG*(17*L)^2) + d * lT / p) + 33*KC*L * Real.sqrt p ≤
      d / (2 * Real.pi) * Real.log p / 2 := by
  have hpi := Real.pi_pos
  have hn0 : 0 < n := by linarith
  have hn1 : 1 ≤ n := by linarith
  have hp0 : 0 < p := by linarith
  have hL0 : 0 ≤ L := by linarith
  have e1 : p^3 ≤ n^7 * L := by
    calc p^3 ≤ (n^2)^3 := pow_le_pow_left₀ (by linarith) hp2 3
      _ = n^6 := by ring
      _ ≤ n^7 := pow_le_pow_right₀ hn1 (by norm_num)
      _ ≤ n^7 * L := le_mul_of_one_le_right (by positivity) hL1
  have e2 : p^2 * L^2 ≤ n^7 * L := by
    have hp2' : p^2 ≤ n^4 := by
      calc p^2 ≤ (n^2)^2 := pow_le_pow_left₀ (by linarith) hp2 2
        _ = n^4 := by ring
    have hL2 : L^2 ≤ n * L := by nlinarith
    calc p^2 * L^2 ≤ n^4 * (n * L) := mul_le_mul hp2' hL2 (by positivity) (by positivity)
      _ = n^5 * L := by ring
      _ ≤ n^7 * L := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn1 (by norm_num)) hL0
  have e3 : d * lT / p ≤ 17 * (n^7 * L) := by
    rw [div_le_iff₀ hp0]
    have h1 : d * lT ≤ n^8 * (17*L) := mul_le_mul hd2 hlT hlT0 (by positivity)
    have h2 : n^8 * (17*L) = 17 * (n^7 * L) * n := by ring
    have h3 : 17 * (n^7 * L) * n ≤ 17 * (n^7 * L) * p :=
      mul_le_mul_of_nonneg_left hp1 (by positivity)
    linarith
  have e4 : Real.sqrt p ≤ n^7 := by
    have hs1 : Real.sqrt p ≤ p := by
      rw [Real.sqrt_le_left]
      · nlinarith
      · linarith
    calc Real.sqrt p ≤ p := hs1
      _ ≤ n^2 := hp2
      _ ≤ n^7 := pow_le_pow_right₀ hn1 (by norm_num)
  have h2' : p^2 * (KH*KG*(17*L)^2) ≤ 289*KH*KG*(n^7*L) := by
    have e : p^2 * (KH*KG*(17*L)^2) = 289*KH*KG*(p^2*L^2) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left e2 (by positivity)
  have hsum : CL * (p^3 + p^2 * (KH*KG*(17*L)^2) + d * lT / p) + 33*KC*L * Real.sqrt p ≤
      (8 * Real.pi * (CL * (18 + 289*KH*KG) + 33*KC)) * (n^7 * L) / (8 * Real.pi) := by
    have h1 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add e1 h2') e3) hCL.le
    have h4 := mul_le_mul_of_nonneg_left e4 (show 0 ≤ 33*KC*L by positivity)
    have e : (8 * Real.pi * (CL * (18 + 289*KH*KG) + 33*KC)) * (n^7 * L) / (8 * Real.pi) =
        CL * (n^7 * L + 289*KH*KG*(n^7*L) + 17 * (n^7 * L)) + 33*KC*L * n^7 := by
      field_simp; ring
    rw [e]; linarith
  have hR : n^8 * L / (8*Real.pi) ≤ d / (2*Real.pi) * Real.log p / 2 := by
    have e : d / (2*Real.pi) * Real.log p / 2 = (d * Real.log p) / (4*Real.pi) := by
      field_simp; ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_le_mul hd1 hlogp hL0 (by linarith)
    nlinarith
  have hM : (8 * Real.pi * (CL * (18 + 289*KH*KG) + 33*KC)) * (n^7 * L) / (8 * Real.pi) ≤
      n^8 * L / (8*Real.pi) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc (8 * Real.pi * (CL * (18 + 289*KH*KG) + 33*KC)) * (n^7 * L) ≤ n * (n^7 * L) :=
          mul_le_mul_of_nonneg_right hQ (by positivity)
      _ = n^8 * L := by ring
  linarith

theorem F_line (KH KG a T Λ : ℝ) (hKH : 0 < KH) (hKG : 1 ≤ KG) (ha : 10 ≤ a) (hT : a ≤ T)
    (hΛT : Real.log T ≤ Λ)
    (hHor : ∀ (T η : ℝ), 10 ≤ T → 0 < η → η ≤ 1 →
      (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → η ≤ |ρ.im - T|) →
      ∀ σ : ℝ, -1 ≤ σ → σ ≤ 2 → riemannZeta ((σ:ℂ) + (T:ℂ) * Complex.I) ≠ 0 ∧
        ‖logDeriv riemannZeta ((σ:ℂ) + (T:ℂ) * Complex.I)‖ ≤ KH * Real.log T / η)
    (hg : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 1 / (KG * Real.log a) ≤ |ρ.im - T|) :
    ∀ σ : ℝ, -1 ≤ σ → σ ≤ 2 → riemannZeta ((σ:ℂ) + (T:ℂ) * Complex.I) ≠ 0 ∧
      ‖logDeriv riemannZeta ((σ:ℂ) + (T:ℂ) * Complex.I)‖ ≤ KH*KG*Λ^2 := by
  have hla : 1 ≤ Real.log a := F_log_ge_one (by linarith)
  have hlaT : Real.log a ≤ Real.log T := Real.log_le_log (by linarith) hT
  have hlT : 0 ≤ Real.log T := by linarith
  have hKl : 1 ≤ KG * Real.log a := by nlinarith
  have hη0 : 0 < 1 / (KG * Real.log a) := by positivity
  have hη1 : 1 / (KG * Real.log a) ≤ 1 := by rw [div_le_one (by positivity)]; exact hKl
  intro σ h1 h2
  obtain ⟨hne, hb⟩ := hHor T (1 / (KG * Real.log a)) (by linarith) hη0 hη1 hg σ h1 h2
  refine ⟨hne, le_trans hb ?_⟩
  rw [div_div_eq_mul_div, div_one]
  have hΛ0 : 0 ≤ Λ := by linarith
  calc KH * Real.log T * (KG * Real.log a) ≤ KH * Λ * (KG * Λ) := by
        gcongr
        linarith
    _ = KH*KG*Λ^2 := by ring

theorem F_Z0 (hRH : RiemannHypothesis) (Γ : Finset ℝ) (a b T1 T2 : ℝ) (h1 : a ≤ T1) (h2 : T2 ≤ b)
    (hΓ : ∀ y, y ∈ Γ ↔ y ∈ Set.Icc a b ∧
      0 < analyticOrderNatAt riemannZeta ((1/2:ℂ)+Complex.I*y)) :
    ∀ ρ : ℂ, ρ ∈ (Γ.filter (fun y => T1 < y ∧ y < T2)).image (fun y : ℝ => (1/2:ℂ) + Complex.I * y) ↔
      (riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T1 < ρ.im ∧ ρ.im < T2) := by
  intro ρ
  constructor
  · intro hρ
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hρ
    rw [Finset.mem_filter] at hy
    have ho := ((hΓ y).mp hy.1).2
    have hne : (1/2:ℂ) + Complex.I * y ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      norm_num at this
    have hz := (F_ord_pos_iff hne).mp ho
    refine ⟨hz, ?_, ?_, ?_, ?_⟩
    · simp
    · norm_num
    · simpa using hy.2.1
    · simpa using hy.2.2
  · rintro ⟨hz, hre0, hre1, him1, him2⟩
    have hne1 : ρ ≠ 1 := by
      rintro rfl
      simp at hre1
    have hre : ρ.re = 1/2 := by
      refine hRH ρ hz ?_ hne1
      rintro ⟨k, hk⟩
      have e : ρ.re = -2 * ((k:ℝ)+1) := by rw [hk]; simp
      have : (0:ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have heq : (1/2:ℂ) + Complex.I * (ρ.im:ℂ) = ρ := by
      apply Complex.ext
      · simp [hre]
      · simp
    apply Finset.mem_image.mpr
    refine ⟨ρ.im, ?_, heq⟩
    rw [Finset.mem_filter]
    refine ⟨(hΓ _).mpr ⟨⟨by linarith, by linarith⟩, ?_⟩, him1, him2⟩
    rw [heq]
    exact (F_ord_pos_iff hne1).mpr hz

theorem F_edge (KC : ℝ) (hCnt : ∀ a : ℝ, 10 ≤ a → ∀ S : Finset ℝ,
    (∀ y ∈ S, a ≤ y ∧ y ≤ a + 1 ∧ 0 < analyticOrderNatAt riemannZeta ((1/2:ℂ) + Complex.I * y)) →
    (∑ y ∈ S, (analyticOrderNatAt riemannZeta ((1/2:ℂ) + Complex.I * y) : ℝ)) ≤ KC * Real.log a)
    (Γ : Finset ℝ) (a b T1 T2 : ℝ) (ha : 10 ≤ a) (hb : 10 ≤ b - 1) (hT1 : T1 ≤ a + 1)
    (hT2 : b - 1 ≤ T2)
    (hΓ : ∀ y, y ∈ Γ ↔ y ∈ Set.Icc a b ∧
      0 < analyticOrderNatAt riemannZeta ((1/2:ℂ)+Complex.I*y)) :
    ∑ y ∈ Γ.filter (fun y => ¬ (T1 < y ∧ y < T2)),
      (analyticOrderNatAt riemannZeta ((1/2:ℂ) + Complex.I * y) : ℝ) ≤
      KC * Real.log a + KC * Real.log (b - 1) := by
  have h1 := hCnt a ha (Γ.filter (fun y => y ≤ T1)) (by
    intro y hy
    rw [Finset.mem_filter] at hy
    obtain ⟨⟨hy1, _⟩, hy3⟩ := (hΓ y).mp hy.1
    exact ⟨hy1, by linarith [hy.2], hy3⟩)
  have h2 := hCnt (b - 1) hb (Γ.filter (fun y => T2 ≤ y)) (by
    intro y hy
    rw [Finset.mem_filter] at hy
    obtain ⟨⟨_, hy2⟩, hy3⟩ := (hΓ y).mp hy.1
    exact ⟨by linarith [hy.2], by linarith, hy3⟩)
  refine le_trans ?_ (add_le_add h1 h2)
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro y _
  have hm : (0:ℝ) ≤ (analyticOrderNatAt riemannZeta ((1/2:ℂ) + Complex.I * y) : ℝ) := Nat.cast_nonneg _
  by_cases hA : T1 < y ∧ y < T2
  · rw [if_neg (not_not.mpr hA)]
    apply add_nonneg <;> split_ifs <;> linarith
  · rw [if_pos hA]
    by_cases hy1 : y ≤ T1
    · rw [if_pos hy1]
      have : (0:ℝ) ≤ (if T2 ≤ y then (analyticOrderNatAt riemannZeta ((1/2:ℂ) + Complex.I * y) : ℝ)
          else 0) := by split_ifs <;> linarith
      linarith
    · have hy2 : T2 ≤ y := by
        by_contra hc
        exact hA ⟨lt_of_not_ge hy1, lt_of_not_ge hc⟩
      rw [if_neg hy1, if_pos hy2]
      linarith


set_option maxHeartbeats 4000000 in
theorem refute_of (hRH : RiemannHypothesis)
    (hLan : ∃ C : ℝ, 0 < C ∧ ∀ (x : ℕ) (T1 T2 B : ℝ), 2 ≤ x → 10 ≤ T1 → T1 < T2 → 0 ≤ B →
    (∀ σ : ℝ, -1 ≤ σ → σ ≤ 2 → riemannZeta ((σ:ℂ) + (T1:ℂ) * Complex.I) ≠ 0 ∧
        ‖logDeriv riemannZeta ((σ:ℂ) + (T1:ℂ) * Complex.I)‖ ≤ B) →
    (∀ σ : ℝ, -1 ≤ σ → σ ≤ 2 → riemannZeta ((σ:ℂ) + (T2:ℂ) * Complex.I) ≠ 0 ∧
        ‖logDeriv riemannZeta ((σ:ℂ) + (T2:ℂ) * Complex.I)‖ ≤ B) →
    ∀ Z0 : Finset ℂ, (∀ ρ : ℂ, ρ ∈ Z0 ↔
        (riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T1 < ρ.im ∧ ρ.im < T2)) →
    ‖(∑ ρ ∈ Z0, (analyticOrderNatAt riemannZeta ρ : ℂ) * (x:ℂ) ^ ρ) +
        ((((T2 - T1) / (2 * Real.pi)) * ArithmeticFunction.vonMangoldt x : ℝ) : ℂ)‖ ≤
      C * ((x:ℝ) ^ 3 + (x:ℝ) ^ 2 * B + (T2 - T1) * Real.log T2 / x))
    (hHor : ∃ K : ℝ, 0 < K ∧ ∀ (T η : ℝ), 10 ≤ T → 0 < η → η ≤ 1 →
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → η ≤ |ρ.im - T|) →
    ∀ σ : ℝ, -1 ≤ σ → σ ≤ 2 → riemannZeta ((σ:ℂ) + (T:ℂ) * Complex.I) ≠ 0 ∧
      ‖logDeriv riemannZeta ((σ:ℂ) + (T:ℂ) * Complex.I)‖ ≤ K * Real.log T / η)
    (hGood : ∃ K : ℝ, 1 ≤ K ∧ ∀ a : ℝ, 10 ≤ a →
    ∃ T : ℝ, a ≤ T ∧ T ≤ a + 1 ∧
      ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 1 / (K * Real.log a) ≤ |ρ.im - T|)
    (hCnt : ∃ K : ℝ, 0 < K ∧ ∀ a : ℝ, 10 ≤ a → ∀ S : Finset ℝ,
    (∀ y ∈ S, a ≤ y ∧ y ≤ a + 1 ∧ 0 < analyticOrderNatAt riemannZeta ((1/2:ℂ) + Complex.I * y)) →
    (∑ y ∈ S, (analyticOrderNatAt riemannZeta ((1/2:ℂ) + Complex.I * y) : ℝ)) ≤ K * Real.log a)
    (hMert : ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, 1 ≤ x →
    |(∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, Real.log (p:ℝ) / (p:ℝ)) - Real.log x| ≤ M) :
    ¬ (open MeasureTheory in
open scoped Classical in
RiemannHypothesis →
∀ (A : ℝ), 1 ≤ A → ∀ (c : ℝ), 0 < c → ∃ (C t0 : ℝ), 0 < C ∧ 10 ≤ t0 ∧
  ∀ (t : ℝ), t0 ≤ t → ∀ (J : ℕ) (freq : Fin J → ℝ) (v : Fin J → ℂ),
    let l : ℝ := c * Real.sqrt t
    let K : ℕ := ⌊Real.sqrt (t / (2 * Real.pi))⌋₊
    let nI : ℝ := l * Real.log (t / (2 * Real.pi)) / (2 * Real.pi)
    let cell : ℝ := 2 * Real.pi / l
    ∃ Γ : Finset ℝ, (∀ y, y ∈ Γ ↔ y ∈ Set.Icc t (t+l) ∧
      0 < analyticOrderNatAt riemannZeta ((1/2:ℂ)+Complex.I*y)) ∧
    let W := fun L : ℝ => ∑ y ∈ Γ,
      (analyticOrderNatAt riemannZeta ((1/2:ℂ)+Complex.I*y) : ℂ) *
      Complex.exp (Complex.I * L * (y-t:ℝ))
    (∀ j : Fin J, Real.log 2 ≤ freq j ∧ freq j ≤ A * Real.log t) →
    (∀ j k : Fin J, j ≠ k → Int.floor (freq j / cell) ≠ Int.floor (freq k / cell)) →
    ‖∑ j : Fin J, v j * W (freq j)‖ ^ 2 ≤
      C * ((K + J : ℕ) : ℝ) * nI * ∑ j : Fin J, ‖v j‖ ^ 2) := by
  intro h
  obtain ⟨CL, hCL, hLan⟩ := hLan
  obtain ⟨KH, hKH, hHor⟩ := hHor
  obtain ⟨KG, hKG, hGood⟩ := hGood
  obtain ⟨KC, hKC, hCnt⟩ := hCnt
  obtain ⟨M, hM0, hMert⟩ := hMert
  obtain ⟨C, t0, hC, ht0, H⟩ := h hRH 1 le_rfl 1 one_pos
  obtain ⟨N, hN3, hNt0, hNQ, hNL⟩ := F_chooseN t0 (8 * Real.pi * (CL * (18 + 289*KH*KG) + 33*KC))
    (2*M + 1024*Real.pi*C + 1)
  have hpi := Real.pi_pos
  have hn3 : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN3
  have hn0 : (0:ℝ) < (N:ℝ) := by linarith
  have hn1 : (1:ℝ) ≤ (N:ℝ) := by linarith
  have hL1 : 1 ≤ Real.log (N:ℝ) := F_log_ge_one hn3
  have hLn : Real.log (N:ℝ) ≤ (N:ℝ) := (Real.log_le_sub_one_of_pos hn0).trans (by linarith)
  have hmertI := F_mert_interval M hMert N (by omega)
  set n : ℝ := (N:ℝ) with hn_def
  set L : ℝ := Real.log n with hL_def
  have hsq : Real.sqrt (n^16) = n^8 := by
    rw [show n^16 = (n^8)^2 by ring]; exact Real.sqrt_sq (by positivity)
  have hn8 : 6561 ≤ n^8 := by
    calc (6561:ℝ) = 3^8 := by norm_num
      _ ≤ n^8 := pow_le_pow_left₀ (by norm_num) hn3 8
  have hn6 : 729 ≤ n^6 := by
    calc (729:ℝ) = 3^6 := by norm_num
      _ ≤ n^6 := pow_le_pow_left₀ (by norm_num) hn3 6
  have hn816 : n^8 ≤ n^16 := pow_le_pow_right₀ hn1 (by norm_num)
  have hn216 : n^2 ≤ n^16 := pow_le_pow_right₀ hn1 (by norm_num)
  have hn28 : n^2 ≤ n^8 := pow_le_pow_right₀ hn1 (by norm_num)
  have h17 : n^16 + n^8 ≤ n^17 := by
    have e : n^17 = n * n^16 := by ring
    rw [e]; nlinarith
  have hlog16 : Real.log (n^16) = 16 * L := by rw [Real.log_pow]; push_cast; ring
  have hlog17 : ∀ x : ℝ, 0 < x → x ≤ n^16 + n^8 → Real.log x ≤ 17 * L := by
    intro x hx hxle
    calc Real.log x ≤ Real.log (n^17) := Real.log_le_log hx (le_trans hxle h17)
      _ = 17 * L := by rw [Real.log_pow]; push_cast; ring
  have htt0 : t0 ≤ n^16 := hNt0
  have h10 : (10:ℝ) ≤ n^16 := by linarith
  obtain ⟨Γ, hΓ0, -⟩ := H (n^16) htt0 0 (fun j => j.elim0) (fun j => j.elim0)
  have hΓ : ∀ y, y ∈ Γ ↔ y ∈ Set.Icc (n^16) (n^16 + n^8) ∧
      0 < analyticOrderNatAt riemannZeta ((1/2:ℂ)+Complex.I*y) := by
    intro y; rw [hΓ0 y, one_mul, hsq]
  obtain ⟨T1, hT1a, hT1b, hT1g⟩ := hGood (n^16) h10
  obtain ⟨T2, hT2a, hT2b, hT2g⟩ := hGood (n^16 + n^8 - 1) (by linarith)
  have hT1_10 : 10 ≤ T1 := by linarith
  have hT12 : T1 < T2 := by linarith
  have hlT1 : Real.log T1 ≤ 17 * L := hlog17 T1 (by linarith) (by linarith)
  have hlT2 : Real.log T2 ≤ 17 * L := hlog17 T2 (by linarith) (by linarith)
  have hlT2' : 0 ≤ Real.log T2 := Real.log_nonneg (by linarith)
  have hline1 := F_line KH KG (n^16) T1 (17*L) hKH hKG h10 hT1a hlT1 hHor hT1g
  have hline2 := F_line KH KG (n^16 + n^8 - 1) T2 (17*L) hKH hKG (by linarith) hT2a hlT2 hHor hT2g
  have hB0 : 0 ≤ KH*KG*(17*L)^2 := by positivity
  have hZ0 := F_Z0 hRH Γ (n^16) (n^16 + n^8) T1 T2 hT1a (by linarith) hΓ
  have hD0 := F_edge KC hCnt Γ (n^16) (n^16 + n^8) T1 T2 h10 (by linarith) hT1b (by linarith) hΓ
  have hD : ∑ y ∈ Γ.filter (fun y => ¬ (T1 < y ∧ y < T2)),
      (analyticOrderNatAt riemannZeta ((1/2:ℂ) + Complex.I * y) : ℝ) ≤ 33 * KC * L := by
    have h1 : Real.log (n^16 + n^8 - 1) ≤ 17 * L := hlog17 _ (by linarith) (by linarith)
    rw [hlog16] at hD0
    nlinarith
  have hd1 : n^8/2 ≤ T2 - T1 := by linarith
  have hd2 : T2 - T1 ≤ n^8 := by linarith
  set P : Finset ℕ := (Finset.Icc N (N^2)).filter Nat.Prime with hP
  have hPmem : ∀ p ∈ P, N ≤ p ∧ p ≤ N^2 ∧ p.Prime := by
    intro p hp
    rw [hP, Finset.mem_filter, Finset.mem_Icc] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2⟩
  have hper : ∀ p ∈ P, ((T2 - T1) / (2 * Real.pi) * Real.log p)^2 / (4 * (p:ℝ)) ≤
      ‖∑ y ∈ Γ, (analyticOrderNatAt riemannZeta ((1/2:ℂ) + Complex.I * y) : ℂ) *
        Complex.exp (Complex.I * (Real.log p : ℝ) * ((y - n^16 : ℝ) : ℂ))‖^2 := by
    intro p hp
    obtain ⟨hp1, hp2, hpp⟩ := hPmem p hp
    have hp2' : 2 ≤ p := hpp.two_le
    have hpr1 : n ≤ (p:ℝ) := by rw [hn_def]; exact_mod_cast hp1
    have hpr2 : (p:ℝ) ≤ n^2 := by rw [hn_def]; exact_mod_cast hp2
    have hpr0 : (0:ℝ) < p := by linarith
    have hlogp : L ≤ Real.log p := Real.log_le_log hn0 hpr1
    have hLp := hLan p T1 T2 (KH*KG*(17*L)^2) hp2' hT1_10 hT12 hB0 hline1 hline2 _ hZ0
    rw [ArithmeticFunction.vonMangoldt_apply_prime hpp, Finset.sum_image (by
      intro x _ y _ hxy
      have := congrArg Complex.im hxy
      simpa using this)] at hLp
    have hW := F_per_prime Γ (n^16) T1 T2 p hp2' _ _ hLp hD
    have hE := F_err n L CL KH KG KC p (T2 - T1) (Real.log T2) hn3 hL1 hLn hCL hKH hKG hKC hpr1 hpr2
      hd1 hd2 hlT2' hlT2 hlogp hNQ
    have hsq0 : 0 < Real.sqrt p := Real.sqrt_pos.mpr hpr0
    have hA : 0 ≤ (T2 - T1) / (2 * Real.pi) * Real.log p := by
      have := Real.log_natCast_nonneg p
      have : 0 ≤ T2 - T1 := by linarith
      positivity
    have key := F_sq_lower _ _ _ _ _ hsq0 hA hE hW
    rwa [Real.sq_sqrt hpr0.le] at key
  obtain ⟨pr, hpr⟩ : ∃ pr : Fin P.card → ℕ, ∀ j, pr j = ((P.equivFin.symm j : P) : ℕ) :=
    ⟨_, fun _ => rfl⟩
  have hprP : ∀ j, pr j ∈ P := fun j => by rw [hpr j]; exact (P.equivFin.symm j).2
  obtain ⟨freq, hfreq⟩ : ∃ freq : Fin P.card → ℝ, ∀ j, freq j = Real.log (pr j : ℝ) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin P.card → ℂ, ∀ j, v j = starRingEnd ℂ (∑ y ∈ Γ,
      (analyticOrderNatAt riemannZeta ((1/2:ℂ)+Complex.I*y) : ℂ) *
      Complex.exp (Complex.I * (freq j : ℂ) * ((y - n^16 : ℝ) : ℂ))) := ⟨_, fun _ => rfl⟩
  obtain ⟨Γ', hΓ', himp⟩ := H (n^16) htt0 P.card freq v
  have hΓeq : Γ' = Γ := Finset.ext fun y => (hΓ' y).trans (hΓ0 y).symm
  rw [hΓeq] at himp
  have hrange : ∀ j : Fin P.card, Real.log 2 ≤ freq j ∧ freq j ≤ 1 * Real.log (n^16) := by
    intro j
    obtain ⟨hp1, hp2, hpp⟩ := hPmem _ (hprP j)
    rw [hfreq j, one_mul]
    have hpr2 : ((pr j : ℕ) : ℝ) ≤ n^2 := by rw [hn_def]; exact_mod_cast hp2
    have h2 : (2:ℝ) ≤ ((pr j : ℕ) : ℝ) := by exact_mod_cast hpp.two_le
    exact ⟨Real.log_le_log (by norm_num) h2, Real.log_le_log (by linarith) (by linarith)⟩
  have hcellb : ∀ p ∈ P, 2 * Real.pi * ((p:ℝ) + 1) ≤ n^8 := by
    intro p hp
    obtain ⟨_, hp2, _⟩ := hPmem p hp
    have hpr2 : (p:ℝ) ≤ n^2 := by rw [hn_def]; exact_mod_cast hp2
    have hpi3 := Real.pi_lt_d2
    have e : n^8 = n^2 * n^6 := by ring
    have hn2 : 9 ≤ n^2 := by nlinarith
    rw [e]
    nlinarith
  have hcell : ∀ j k : Fin P.card, j ≠ k →
      Int.floor (freq j / (2 * Real.pi / (1 * Real.sqrt (n^16)))) ≠
        Int.floor (freq k / (2 * Real.pi / (1 * Real.sqrt (n^16)))) := by
    intro j k hjk
    rw [hfreq j, hfreq k, one_mul, hsq]
    have hne : pr j ≠ pr k := by
      intro hh
      apply hjk
      apply P.equivFin.symm.injective
      apply Subtype.ext
      rw [← hpr j, ← hpr k]
      exact hh
    have h1j : 1 ≤ pr j := (hPmem _ (hprP j)).2.2.one_lt.le
    have h1k : 1 ≤ pr k := (hPmem _ (hprP k)).2.2.one_lt.le
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact F_cell (n^8) (pr j) (pr k) h1j hlt (hcellb _ (hprP j))
    · exact (F_cell (n^8) (pr k) (pr j) h1k hlt (hcellb _ (hprP k))).symm
  have key := himp hrange hcell
  have hq := F_quad (fun j => ∑ y ∈ Γ,
      (analyticOrderNatAt riemannZeta ((1/2:ℂ)+Complex.I*y) : ℂ) *
      Complex.exp (Complex.I * (freq j : ℂ) * ((y - n^16 : ℝ) : ℂ))) v hv _ key
  have hsum1 : ∑ j : Fin P.card, ‖∑ y ∈ Γ,
      (analyticOrderNatAt riemannZeta ((1/2:ℂ)+Complex.I*y) : ℂ) *
      Complex.exp (Complex.I * (freq j : ℂ) * ((y - n^16 : ℝ) : ℂ))‖^2 =
      ∑ p ∈ P, ‖∑ y ∈ Γ, (analyticOrderNatAt riemannZeta ((1/2:ℂ) + Complex.I * y) : ℂ) *
        Complex.exp (Complex.I * (Real.log p : ℝ) * ((y - n^16 : ℝ) : ℂ))‖^2 := by
    rw [← Finset.sum_coe_sort P]
    exact Fintype.sum_equiv P.equivFin.symm _ _ (fun j => by rw [hfreq j, hpr j])
  have hS : (T2 - T1)^2/(16*Real.pi^2) * (L*(L - 2*M)) ≤ ∑ j : Fin P.card, ‖∑ y ∈ Γ,
      (analyticOrderNatAt riemannZeta ((1/2:ℂ)+Complex.I*y) : ℂ) *
      Complex.exp (Complex.I * (freq j : ℂ) * ((y - n^16 : ℝ) : ℂ))‖^2 := by
    rw [hsum1]
    calc (T2 - T1)^2/(16*Real.pi^2) * (L*(L - 2*M)) ≤
          (T2 - T1)^2/(16*Real.pi^2) * ∑ p ∈ P, Real.log (p:ℝ)^2 / (p:ℝ) :=
          mul_le_mul_of_nonneg_left hmertI (by positivity)
      _ = ∑ p ∈ P, ((T2 - T1) / (2 * Real.pi) * Real.log p)^2 / (4 * (p:ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          ring
      _ ≤ _ := Finset.sum_le_sum hper
  have hJ : P.card ≤ N^2 := by
    calc P.card ≤ (Finset.Icc N (N^2)).card := Finset.card_filter_le _ _
      _ = N^2 + 1 - N := Nat.card_Icc _ _
      _ ≤ N^2 := by omega
  have hJr : (P.card : ℝ) ≤ n^8 := by
    have : (P.card : ℝ) ≤ n^2 := by rw [hn_def]; exact_mod_cast hJ
    linarith
  have hKr : ((⌊Real.sqrt (n^16 / (2 * Real.pi))⌋₊ : ℕ) : ℝ) ≤ n^8 := by
    calc ((⌊Real.sqrt (n^16 / (2 * Real.pi))⌋₊ : ℕ) : ℝ) ≤ Real.sqrt (n^16 / (2 * Real.pi)) :=
          Nat.floor_le (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (n^16) := Real.sqrt_le_sqrt (div_le_self (by positivity) (by linarith [Real.pi_gt_three]))
      _ = n^8 := hsq
  have hlI1 : Real.log (n^16 / (2 * Real.pi)) ≤ 16 * L := by
    rw [← hlog16]
    exact Real.log_le_log (by positivity) (div_le_self (by positivity) (by linarith [Real.pi_gt_three]))
  have hlI0 : 0 ≤ Real.log (n^16 / (2 * Real.pi)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    have := Real.pi_lt_d2
    linarith
  have hR : C * ((⌊Real.sqrt (n^16 / (2 * Real.pi))⌋₊ + P.card : ℕ) : ℝ) *
      (1 * Real.sqrt (n^16) * Real.log (n^16 / (2 * Real.pi)) / (2 * Real.pi)) ≤
      16 * C * (n^8)^2 * L / Real.pi := by
    rw [one_mul, hsq, Nat.cast_add]
    have hKJ0 : 0 ≤ ((⌊Real.sqrt (n^16 / (2 * Real.pi))⌋₊ : ℕ) : ℝ) + (P.card : ℝ) := by positivity
    calc C * (((⌊Real.sqrt (n^16 / (2 * Real.pi))⌋₊ : ℕ) : ℝ) + (P.card : ℝ)) *
          (n^8 * Real.log (n^16 / (2 * Real.pi)) / (2 * Real.pi)) ≤
          C * (2 * n^8) * (n^8 * (16 * L) / (2 * Real.pi)) := by
          gcongr
          linarith
      _ = 16 * C * (n^8)^2 * L / Real.pi := by field_simp
  have hR0 : 0 ≤ C * ((⌊Real.sqrt (n^16 / (2 * Real.pi))⌋₊ + P.card : ℕ) : ℝ) *
      (1 * Real.sqrt (n^16) * Real.log (n^16 / (2 * Real.pi)) / (2 * Real.pi)) := by
    apply mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg _))
    apply div_nonneg (mul_nonneg (by positivity) hlI0) (by positivity)
  exact F_final (n^8) L M C _ _ (T2 - T1) (by positivity) hNL hL1 hC hd1 hS hR hR0 hq

end EDam02

end EDFinal

theorem Conjectures.Cuts.Refute0d59e0f2c17be19f8bb411f6 : ¬ (open MeasureTheory in
open scoped Classical in
RiemannHypothesis →
∀ (A : ℝ), 1 ≤ A → ∀ (c : ℝ), 0 < c → ∃ (C t0 : ℝ), 0 < C ∧ 10 ≤ t0 ∧
  ∀ (t : ℝ), t0 ≤ t → ∀ (J : ℕ) (freq : Fin J → ℝ) (v : Fin J → ℂ),
    let l : ℝ := c * Real.sqrt t
    let K : ℕ := ⌊Real.sqrt (t / (2 * Real.pi))⌋₊
    let nI : ℝ := l * Real.log (t / (2 * Real.pi)) / (2 * Real.pi)
    let cell : ℝ := 2 * Real.pi / l
    ∃ Γ : Finset ℝ, (∀ y, y ∈ Γ ↔ y ∈ Set.Icc t (t+l) ∧
      0 < analyticOrderNatAt riemannZeta ((1/2:ℂ)+Complex.I*y)) ∧
    let W := fun L : ℝ => ∑ y ∈ Γ,
      (analyticOrderNatAt riemannZeta ((1/2:ℂ)+Complex.I*y) : ℂ) *
      Complex.exp (Complex.I * L * (y-t:ℝ))
    (∀ j : Fin J, Real.log 2 ≤ freq j ∧ freq j ≤ A * Real.log t) →
    (∀ j k : Fin J, j ≠ k → Int.floor (freq j / cell) ≠ Int.floor (freq k / cell)) →
    ‖∑ j : Fin J, v j * W (freq j)‖ ^ 2 ≤
      C * ((K + J : ℕ) : ℝ) * nI * ∑ j : Fin J, ‖v j‖ ^ 2) := by
  exact EDam02.refute_of riemannHypothesis (EDam02.landau_of_right EDam02.right_edge)
    (EDam02.hor riemannHypothesis) (EDam02.good riemannHypothesis) (EDam02.cnt riemannHypothesis)
    EDam02.mert
