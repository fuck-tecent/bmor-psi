import Mathlib
import Conjectures.Goldbach.MontgomeryVaughan1974HilbertInequalityDirichletPolynomials

namespace MsSobAux

open MeasureTheory Set

theorem sobolev_unit (F : ℝ → ℂ) (a t0 : ℝ) (hF : ContDiff ℝ 1 F) (h1 : a ≤ t0)
    (h2 : t0 ≤ a + 1) :
    ‖F t0‖ ^ 2 ≤ 2 * ∫ t in a..(a + 1), (‖F t‖ ^ 2 + ‖deriv F t‖ ^ 2) := by
  have hFc : Continuous F := hF.continuous
  have hdc : Continuous (deriv F) := hF.continuous_deriv_one
  let g : ℝ → ℝ := fun t => ‖F t‖ ^ 2
  let g' : ℝ → ℝ := fun t => 2 * inner ℝ (F t) (deriv F t)
  let h : ℝ → ℝ := fun t => ‖F t‖ ^ 2 + ‖deriv F t‖ ^ 2
  have hgc : Continuous g := hFc.norm.pow 2
  have hg'c : Continuous g' := continuous_const.mul (hFc.inner hdc)
  have hhc : Continuous h := (hFc.norm.pow 2).add (hdc.norm.pow 2)
  have hgd : ∀ t, HasDerivAt g (g' t) t := fun t =>
    (hF.differentiable (by norm_num) t).hasDerivAt.norm_sq
  have hb : ∀ t, ‖g' t‖ ≤ h t := by
    intro t
    have h3 := abs_real_inner_le_norm (F t) (deriv F t)
    have h4 : 0 ≤ (‖F t‖ - ‖deriv F t‖) ^ 2 := sq_nonneg _
    show ‖2 * inner ℝ (F t) (deriv F t)‖ ≤ ‖F t‖ ^ 2 + ‖deriv F t‖ ^ 2
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hh0 : ∀ t, 0 ≤ h t := fun t => by positivity
  have hle : a ≤ a + 1 := by linarith
  have hJ : (∫ t in a..(a + 1), h t) = ∫ t in Ioc a (a + 1), h t :=
    intervalIntegral.integral_of_le hle
  have hpt : ∀ t ∈ Icc a (a + 1), g t0 ≤ g t + ∫ t in a..(a + 1), h t := by
    intro t ht
    have hEq : (∫ y in t..t0, g' y) = g t0 - g t :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hgd y)
        (hg'c.intervalIntegrable _ _)
    have hA : ‖∫ y in t..t0, g' y‖ ≤ ∫ y in Set.uIoc t t0, ‖g' y‖ :=
      intervalIntegral.norm_integral_le_integral_norm_uIoc
    have hsub : Set.uIoc t t0 ⊆ Ioc a (a + 1) := by
      intro z hz
      rw [Set.mem_uIoc] at hz
      rcases hz with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
      · exact ⟨by linarith [ht.1], by linarith⟩
      · exact ⟨by linarith, by linarith [ht.2]⟩
    have hB : (∫ y in Set.uIoc t t0, ‖g' y‖) ≤ ∫ y in Set.uIoc t t0, h y := by
      apply setIntegral_mono_on
      · exact (hg'c.norm.integrableOn_Ioc (a := a) (b := a + 1)).mono_set hsub
      · exact (hhc.integrableOn_Ioc (a := a) (b := a + 1)).mono_set hsub
      · exact measurableSet_uIoc
      · intro x _
        exact hb x
    have hC : (∫ y in Set.uIoc t t0, h y) ≤ ∫ y in Ioc a (a + 1), h y :=
      setIntegral_mono_set hhc.integrableOn_Ioc (Filter.Eventually.of_forall hh0)
        (Filter.Eventually.of_forall hsub)
    have hD : g t0 - g t ≤ ‖∫ y in t..t0, g' y‖ := by
      rw [hEq]
      exact le_abs_self _
    rw [hJ]
    linarith
  have hint : (∫ _t in a..(a + 1), g t0) ≤ ∫ t in a..(a + 1), (g t + ∫ t in a..(a + 1), h t) := by
    apply intervalIntegral.integral_mono_on hle
    · exact (continuous_const : Continuous fun _ : ℝ => g t0).intervalIntegrable a (a + 1)
    · exact (hgc.add continuous_const).intervalIntegrable a (a + 1)
    · exact hpt
  have hgh : (∫ t in a..(a + 1), g t) ≤ ∫ t in a..(a + 1), h t := by
    apply intervalIntegral.integral_mono_on hle
    · exact hgc.intervalIntegrable a (a + 1)
    · exact hhc.intervalIntegrable a (a + 1)
    · intro x _
      show ‖F x‖ ^ 2 ≤ ‖F x‖ ^ 2 + ‖deriv F x‖ ^ 2
      nlinarith [sq_nonneg ‖deriv F x‖]
  rw [intervalIntegral.integral_const,
    intervalIntegral.integral_add (hgc.intervalIntegrable a (a + 1))
      ((continuous_const : Continuous fun _ : ℝ => ∫ t in a..(a + 1), h t).intervalIntegrable
        a (a + 1)),
    intervalIntegral.integral_const] at hint
  simp only [add_sub_cancel_left, one_smul] at hint
  show g t0 ≤ 2 * ∫ t in a..(a + 1), h t
  linarith

/-- The Dirichlet polynomial `∑ c n * n^{it}`. -/
noncomputable def P (N : ℕ) (c : ℕ → ℂ) : ℝ → ℂ := fun t =>
  ∑ n ∈ Finset.Icc 1 N, c n * Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)

theorem P_apply (N : ℕ) (c : ℕ → ℂ) (t : ℝ) :
    P N c t =
      ∑ n ∈ Finset.Icc 1 N, c n * Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I) :=
  rfl

theorem P_contDiff (N : ℕ) (c : ℕ → ℂ) : ContDiff ℝ 1 (P N c) := by
  unfold P
  apply ContDiff.sum
  intro n _
  apply contDiff_const.mul
  apply Complex.contDiff_exp.comp
  apply (Complex.ofRealCLM.contDiff.comp
    (by fun_prop : ContDiff ℝ 1 (fun t : ℝ => t * Real.log (n : ℝ)))).mul
  exact contDiff_const

theorem P_hasDerivAt (N : ℕ) (c : ℕ → ℂ) (t : ℝ) :
    HasDerivAt (P N c)
      (P N (fun n => c n * ((Real.log (n : ℝ) : ℂ) * Complex.I)) t) t := by
  have key : HasDerivAt
      (fun t : ℝ => ∑ n ∈ Finset.Icc 1 N,
        c n * Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I))
      (∑ n ∈ Finset.Icc 1 N, c n * ((Real.log (n : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)) t := by
    apply HasDerivAt.fun_sum
    intro n _
    have h1 : HasDerivAt (fun t : ℝ => ((t * Real.log (n : ℝ) : ℝ) : ℂ))
        ((Real.log (n : ℝ) : ℝ) : ℂ) t := by
      have h0 := ((hasDerivAt_id t).mul_const (Real.log (n : ℝ))).ofReal_comp
      simpa using h0
    have h2 := ((h1.mul_const Complex.I).cexp).const_mul (c n)
    convert h2 using 1
    ring
  exact key

theorem P_deriv (N : ℕ) (c : ℕ → ℂ) :
    deriv (P N c) = P N (fun n => c n * ((Real.log (n : ℝ) : ℂ) * Complex.I)) :=
  funext fun t => (P_hasDerivAt N c t).deriv

/-- twisted coefficients -/
noncomputable def tw (c : ℕ → ℂ) (T0 : ℝ) : ℕ → ℂ := fun n =>
  c n * Complex.exp ((((T0 + 1) * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)

theorem tw_norm (c : ℕ → ℂ) (T0 : ℝ) (n : ℕ) : ‖tw c T0 n‖ = ‖c n‖ := by
  show ‖c n * Complex.exp ((((T0 + 1) * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)‖ = ‖c n‖
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem P_reflect (N : ℕ) (c : ℕ → ℂ) (T0 s : ℝ) :
    P N c (T0 + 1 - s) =
      ∑ n ∈ Finset.Icc 1 N, tw c T0 n * ((n : ℂ) ^ (-(s : ℂ) * Complex.I)) := by
  rw [P_apply]
  apply Finset.sum_congr rfl
  intro n hn
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  show c n * Complex.exp ((((T0 + 1 - s) * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I) =
    c n * Complex.exp ((((T0 + 1) * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I) *
      ((n : ℂ) ^ (-(s : ℂ) * Complex.I))
  rw [Complex.cpow_def_of_ne_zero hn0, mul_assoc, ← Complex.exp_add, ← Complex.natCast_log]
  congr 2
  push_cast
  ring

theorem mv_int (C : ℝ)
    (hMV : ∀ T : ℝ, 0 < T → ∀ N : ℕ, 1 ≤ N → ∀ a : ℕ → ℂ,
      |(∫ t in Icc (0 : ℝ) T,
          ‖∑ n ∈ Finset.Icc 1 N, a n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2) -
        T * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2| ≤
        C * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖a n‖ ^ 2)
    (hC : 0 < C) (N : ℕ) (hN : 1 ≤ N) (c : ℕ → ℂ) (T0 : ℝ) (hT0 : 0 ≤ T0) :
    (∫ t in (-T0)..(T0 + 1), ‖P N c t‖ ^ 2) ≤
      (2 * T0 + 1 + C * N) * ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 := by
  have hT : (0 : ℝ) < 2 * T0 + 1 := by linarith
  have hint : (∫ t in (-T0)..(T0 + 1), ‖P N c t‖ ^ 2) =
      ∫ s in (0 : ℝ)..(2 * T0 + 1), ‖P N c (T0 + 1 - s)‖ ^ 2 := by
    rw [intervalIntegral.integral_comp_sub_left (fun t => ‖P N c t‖ ^ 2) (T0 + 1)]
    have e1 : T0 + 1 - (2 * T0 + 1) = -T0 := by ring
    have e2 : T0 + 1 - 0 = T0 + 1 := by ring
    rw [e1, e2]
  have hmv := hMV (2 * T0 + 1) hT N hN (tw c T0)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le] at hmv
  have hmv2 := (abs_le.mp hmv).2
  have e3 : (∫ s in (0 : ℝ)..(2 * T0 + 1), ‖P N c (T0 + 1 - s)‖ ^ 2) =
      ∫ t in (0 : ℝ)..(2 * T0 + 1),
        ‖∑ n ∈ Finset.Icc 1 N, tw c T0 n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2 := by
    apply intervalIntegral.integral_congr
    intro s _
    show ‖P N c (T0 + 1 - s)‖ ^ 2 = _
    rw [P_reflect]
  have e4 : ∑ n ∈ Finset.Icc 1 N, ‖tw c T0 n‖ ^ 2 = ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 :=
    Finset.sum_congr rfl (fun n _ => by rw [tw_norm])
  have e5 : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖tw c T0 n‖ ^ 2 ≤
      (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    rw [tw_norm]
    have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    exact mul_le_mul_of_nonneg_right hnN (sq_nonneg _)
  have e6 := mul_le_mul_of_nonneg_left e5 hC.le
  rw [hint, e3]
  rw [e4] at hmv2
  linarith

theorem sum_window_le (h : ℝ → ℝ) (hc : Continuous h) (h0 : ∀ t, 0 ≤ h t) (T0 : ℝ)
    (S : Finset ℝ) (hS : ∀ x ∈ S, -T0 ≤ x ∧ x ≤ T0)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|) (hT0 : 0 ≤ T0) :
    ∑ x ∈ S, (∫ t in x..(x + 1), h t) ≤ ∫ t in (-T0)..(T0 + 1), h t := by
  have e1 : ∀ x ∈ S, (∫ t in x..(x + 1), h t) = ∫ t in Ioc x (x + 1), h t :=
    fun x _ => intervalIntegral.integral_of_le (by linarith)
  rw [Finset.sum_congr rfl e1, intervalIntegral.integral_of_le (by linarith : -T0 ≤ T0 + 1)]
  have hdisj : Set.Pairwise (↑S : Set ℝ) (Function.onFun Disjoint fun x : ℝ => Ioc x (x + 1)) := by
    intro x hx y hy hxy
    show Disjoint (Ioc x (x + 1)) (Ioc y (y + 1))
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have h3 := hsep x hx y hy hxy
    rcases le_abs.mp h3 with h4 | h4
    · linarith [hz1.1, hz1.2, hz2.1, hz2.2]
    · linarith [hz1.1, hz1.2, hz2.1, hz2.2]
  have hU : (∫ t in ⋃ x ∈ S, Ioc x (x + 1), h t) = ∑ x ∈ S, ∫ t in Ioc x (x + 1), h t :=
    integral_biUnion_finset S (fun x _ => measurableSet_Ioc) hdisj
      (fun x _ => hc.integrableOn_Ioc)
  rw [← hU]
  have hsub : (⋃ x ∈ S, Ioc x (x + 1)) ⊆ Ioc (-T0) (T0 + 1) := by
    intro z hz
    obtain ⟨x, hx, hz⟩ := Set.mem_iUnion₂.mp hz
    exact ⟨by linarith [(hS x hx).1, hz.1], by linarith [(hS x hx).2, hz.2]⟩
  exact setIntegral_mono_set hc.integrableOn_Ioc (Filter.Eventually.of_forall h0)
    (Filter.Eventually.of_forall hsub)

theorem main (C : ℝ)
    (hMV : ∀ T : ℝ, 0 < T → ∀ N : ℕ, 1 ≤ N → ∀ a : ℕ → ℂ,
      |(∫ t in Icc (0 : ℝ) T,
          ‖∑ n ∈ Finset.Icc 1 N, a n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2) -
        T * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2| ≤
        C * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖a n‖ ^ 2)
    (hC : 0 < C) (N : ℕ) (a : ℕ → ℂ) (T0 : ℝ) (S : Finset ℝ) (ts : ℝ → ℝ)
    (hN : 2 ≤ N) (hT0 : 0 ≤ T0)
    (hpts : ∀ x ∈ S, -T0 ≤ x ∧ x ≤ T0 ∧ x ≤ ts x ∧ ts x ≤ x + 1)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|) :
    ∑ x ∈ S, ‖P N a (ts x)‖ ^ 2 ≤
      (4 + 2 * C) * (T0 + 1 + (N : ℝ)) * (1 + (Real.log (N : ℝ)) ^ 2) *
        ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  have hderiv := P_deriv N a
  have hcd := P_contDiff N a
  have hcd' := P_contDiff N (fun n => a n * ((Real.log (n : ℝ) : ℂ) * Complex.I))
  have hhc : Continuous (fun t : ℝ => ‖P N a t‖ ^ 2 +
      ‖P N (fun n => a n * ((Real.log (n : ℝ) : ℂ) * Complex.I)) t‖ ^ 2) :=
    (hcd.continuous.norm.pow 2).add (hcd'.continuous.norm.pow 2)
  have hh0 : ∀ t : ℝ, 0 ≤ ‖P N a t‖ ^ 2 +
      ‖P N (fun n => a n * ((Real.log (n : ℝ) : ℂ) * Complex.I)) t‖ ^ 2 :=
    fun t => by positivity
  have step1 : ∀ x ∈ S, ‖P N a (ts x)‖ ^ 2 ≤ 2 * ∫ t in x..(x + 1), (‖P N a t‖ ^ 2 +
      ‖P N (fun n => a n * ((Real.log (n : ℝ) : ℂ) * Complex.I)) t‖ ^ 2) := by
    intro x hx
    have h3 := sobolev_unit (P N a) x (ts x) hcd (hpts x hx).2.2.1 (hpts x hx).2.2.2
    rw [hderiv] at h3
    exact h3
  have step2 := sum_window_le _ hhc hh0 T0 S (fun x hx => ⟨(hpts x hx).1, (hpts x hx).2.1⟩)
    hsep hT0
  have step3 : (∫ t in (-T0)..(T0 + 1), (‖P N a t‖ ^ 2 +
      ‖P N (fun n => a n * ((Real.log (n : ℝ) : ℂ) * Complex.I)) t‖ ^ 2)) =
      (∫ t in (-T0)..(T0 + 1), ‖P N a t‖ ^ 2) +
        ∫ t in (-T0)..(T0 + 1),
          ‖P N (fun n => a n * ((Real.log (n : ℝ) : ℂ) * Complex.I)) t‖ ^ 2 :=
    intervalIntegral.integral_add ((hcd.continuous.norm.pow 2).intervalIntegrable _ _)
      ((hcd'.continuous.norm.pow 2).intervalIntegrable _ _)
  have hN1 : 1 ≤ N := by omega
  have mA := mv_int C hMV hC N hN1 a T0 hT0
  have mB := mv_int C hMV hC N hN1 (fun n => a n * ((Real.log (n : ℝ) : ℂ) * Complex.I)) T0 hT0
  have hbn : ∑ n ∈ Finset.Icc 1 N, ‖a n * ((Real.log (n : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤
      (Real.log (N : ℝ)) ^ 2 * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
    have hl0 : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hl1 : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log hnpos (by exact_mod_cast hn2)
    have h5 : ‖a n * ((Real.log (n : ℝ) : ℂ) * Complex.I)‖ = Real.log (n : ℝ) * ‖a n‖ := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hl0, mul_comm]
    rw [h5, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl0 hl1 2) (sq_nonneg _)
  have hA0 : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := Finset.sum_nonneg (fun n _ => sq_nonneg _)
  have hCN : 0 ≤ C * (N : ℝ) := mul_nonneg hC.le (Nat.cast_nonneg N)
  have hCT : 0 ≤ C * T0 := mul_nonneg hC.le hT0
  have hK : 0 ≤ 2 * T0 + 1 + C * (N : ℝ) := by linarith
  have hNn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have h5 : 2 * (2 * T0 + 1 + C * (N : ℝ)) ≤ (4 + 2 * C) * (T0 + 1 + (N : ℝ)) := by
    nlinarith
  have h6 : 0 ≤ (1 + (Real.log (N : ℝ)) ^ 2) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
    mul_nonneg (by positivity) hA0
  have h7 := mul_le_mul_of_nonneg_right h5 h6
  have h8 := mul_le_mul_of_nonneg_left hbn hK
  have h9 : ∑ x ∈ S, ‖P N a (ts x)‖ ^ 2 ≤ ∑ x ∈ S, 2 * ∫ t in x..(x + 1), (‖P N a t‖ ^ 2 +
      ‖P N (fun n => a n * ((Real.log (n : ℝ) : ℂ) * Complex.I)) t‖ ^ 2) :=
    Finset.sum_le_sum step1
  rw [← Finset.mul_sum] at h9
  rw [step3] at step2
  calc ∑ x ∈ S, ‖P N a (ts x)‖ ^ 2
      ≤ 2 * (2 * T0 + 1 + C * (N : ℝ)) *
          ((1 + (Real.log (N : ℝ)) ^ 2) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) := by
        nlinarith
    _ ≤ (4 + 2 * C) * (T0 + 1 + (N : ℝ)) *
          ((1 + (Real.log (N : ℝ)) ^ 2) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) := h7
    _ = (4 + 2 * C) * (T0 + 1 + (N : ℝ)) * (1 + (Real.log (N : ℝ)) ^ 2) *
          ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by ring

end MsSobAux

theorem Conjectures.Goldbach.Ms03UnitSobolevAndSparseDirichletSupremum : (letI := Classical.propDecidable;
(∀ (F : ℝ → ℂ) (a t0 : ℝ),
  ContDiff ℝ 1 F → a ≤ t0 → t0 ≤ a + 1 →
  ‖F t0‖ ^ 2 ≤
    2 * intervalIntegral (fun t : ℝ => ‖F t‖ ^ 2 + ‖deriv F t‖ ^ 2)
      a (a + 1) MeasureTheory.volume) ∧
(∃ C_mv : ℝ, 0 < C_mv ∧
  ∀ (N : ℕ) (a : ℕ → ℂ) (T0 : ℝ) (T_pts : Finset ℝ) (t_star : ℝ → ℝ),
    2 ≤ N → 0 ≤ T0 →
    (∀ x ∈ T_pts, -T0 ≤ x ∧ x ≤ T0 ∧ x ≤ t_star x ∧ t_star x ≤ x + 1) →
    (∀ x ∈ T_pts, ∀ y ∈ T_pts, x ≠ y → 1 ≤ |x - y|) →
    let P_dir : ℝ → ℂ := fun t =>
      (Finset.Icc 1 N).sum (fun n =>
        a n * Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I))
    T_pts.sum (fun x => ‖P_dir (t_star x)‖ ^ 2) ≤
      C_mv * (T0 + 1 + (N : ℝ)) * (1 + (Real.log (N : ℝ)) ^ 2) *
        ((Finset.Icc 1 N).sum (fun n => ‖a n‖ ^ 2)))) := by
  refine ⟨fun F a t0 hF h1 h2 => MsSobAux.sobolev_unit F a t0 hF h1 h2, ?_⟩
  obtain ⟨C, hC, hMV⟩ :=
    Conjectures.Goldbach.MontgomeryVaughan1974HilbertInequalityDirichletPolynomials
  refine ⟨4 + 2 * C, by linarith, ?_⟩
  intro N a T0 T_pts t_star hN hT0 hpts hsep
  exact MsSobAux.main C hMV hC N a T0 T_pts t_star hN hT0 hpts hsep
