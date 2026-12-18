import Mathlib
open MeasureTheory
open scoped Classical
namespace Winding46
private lemma segment (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f) (a b : ℝ)
    (h : b < ‖f a‖ ∧ ∀ x ∈ Set.Icc a (a+1), ‖deriv f x‖ ≤ b) :
    ∀ x ∈ Set.Icc a (a+1), f x / f a ∈ Complex.slitPlane := by
  intro x hx
  have ha : a ∈ Set.Icc a (a+1) := ⟨le_rfl,by linarith⟩
  have hb : 0 ≤ b := (norm_nonneg _).trans (h.2 _ ha)
  have hn := hb.trans_lt h.1
  have he := (convex_Icc (𝕜 := ℝ) a (a+1)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => hf.differentiable one_ne_zero t) h.2 ha hx
  have hl : ‖1 - f x / f a‖ < 1 := by
    rw [show 1 - f x / f a = (f a - f x) / f a by rw [sub_div, div_self (norm_pos_iff.mp hn)], norm_div, div_lt_one hn, norm_sub_rev]
    exact he.trans_lt ((mul_le_of_le_one_right hb (by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hx.2])).trans_lt h.1)
  apply Complex.mem_slitPlane_iff.mpr
  have hr := (Complex.re_le_norm _).trans_lt hl
  rw [Complex.sub_re, Complex.one_re] at hr
  exact Or.inl (by linarith)

private lemma integrate (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f) (a : ℝ)
    (h : ∀ x ∈ Set.Icc a (a+1), f x / f a ∈ Complex.slitPlane) :
    IntervalIntegrable (fun t => deriv f t / f t) volume a (a+1) ∧
    (∫ t in a..(a+1), deriv f t / f t) = Complex.log (f (a+1) / f a) := by
  have hr : a ≤ a+1 := by linarith
  have hn (x : ℝ) (hx : x ∈ Set.Icc a (a+1)) : f x ≠ 0 :=
    fun e => (Complex.slitPlane_ne_zero (h x hx)) (by rw [e,zero_div])
  have ha := hn _ ⟨le_rfl,hr⟩
  have hi : IntervalIntegrable (fun t => deriv f t / f t) volume a (a+1) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hr]
    exact (hf.continuous_deriv le_rfl).continuousOn.div hf.continuous.continuousOn hn
  refine ⟨hi,?_⟩
  have hd (x : ℝ) (hx : x ∈ Set.uIcc a (a+1)) :
      HasDerivAt (fun t => Complex.log (f t/f a)) (deriv f x/f x) x := by
    rw [Set.uIcc_of_le hr] at hx
    convert (((hf.differentiable one_ne_zero x).hasDerivAt.div_const (f a)).clog_real (h x hx)) using 1
    rw [div_div_div_cancel_right₀ ha]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, div_self ha, Complex.log_one, sub_zero]

private lemma winding (f : ℝ → ℂ) (n : ℕ) (hfn : f 0 = f n)
    (hf : ∀ x ∈ Set.Icc (0:ℝ) n, f x ≠ 0) :
    ∃ k : ℤ, (∑ i : Fin n, Complex.log (f ((i.val:ℝ)+1) / f i.val)) =
      2*Real.pi*Complex.I*k := by
  let l := fun i : ℕ => Complex.log (f ((i:ℝ)+1) / f i)
  have hn (i : ℕ) (hi : i ≤ n) : f i ≠ 0 := hf i ⟨by positivity,by exact_mod_cast hi⟩
  have h (m : ℕ) (hm : m ≤ n) :
      Complex.exp (∑ i ∈ Finset.range m, l i) * f 0 = f m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Complex.exp_add, mul_right_comm, ih (by omega)]
      have hm0 := hn m (by omega)
      have hm1 := hn (m+1) hm
      rw [Nat.cast_add, Nat.cast_one] at hm1 ⊢
      dsimp [l]
      rw [Complex.exp_log (div_ne_zero hm1 hm0), mul_div_cancel₀ _ hm0]
  have he := h n le_rfl
  rw [← hfn] at he
  have h0 : f 0 ≠ 0 := hf _ ⟨le_rfl,by positivity⟩
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp (mul_right_cancel₀ h0 (he.trans (one_mul _).symm))
  refine ⟨k,?_⟩
  rw [← Fin.sum_univ_eq_sum_range] at hk
  exact hk.trans (mul_comm _ _)
 
end Winding46

theorem Conjectures.TriangleLogSaving.Am46 : (open MeasureTheory in
open scoped Classical in
∀ (n : ℕ) (f : ℝ → ℂ) (B : Fin n → ℝ), ContDiff ℝ 1 f → f 0 = f n →
(∀ i : Fin n, B i < ‖f i.val‖ ∧ ∀ x ∈ Set.Icc (i.val:ℝ) ((i.val:ℝ)+1),
 ‖deriv f x‖ ≤ B i) → 0 < n →
(∀ x ∈ Set.Icc (0:ℝ) n, f x ≠ 0) ∧
∃ k : ℤ, (∑ i : Fin n, Complex.arg (f ((i.val:ℝ)+1) / f i.val)) = 2*Real.pi*k ∧
 (∫ x in Set.Icc (0:ℝ) n, deriv f x / f x) = 2*Real.pi*Complex.I*k) := by
  intro n f B hf hend hder hn
  have hs (i : Fin n) := Winding46.segment f hf i.val (B i) (hder i)
  have ht (i : Fin n) := Winding46.integrate f hf i.val (hs i)
  have hne (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) n) : f x ≠ 0 := by
    obtain ⟨j,hj,hxj⟩ : ∃ j : ℕ, j < n ∧ x ∈ Set.Icc (j:ℝ) ((j:ℝ)+1) := by
      rcases hx.2.eq_or_lt with h|h
      · refine ⟨n-1,by omega,?_⟩
        have e : ((n-1:ℕ):ℝ)+1 = n := by exact_mod_cast Nat.sub_add_cancel hn
        exact ⟨by linarith, by linarith⟩
      exact ⟨⌊x⌋₊,(Nat.floor_lt hx.1).mpr h,Nat.floor_le hx.1,(Nat.lt_floor_add_one _).le⟩
    exact fun e => Complex.slitPlane_ne_zero (hs ⟨j,hj⟩ x hxj) (by rw [e,zero_div])
  obtain ⟨k,hk⟩ := Winding46.winding f n hend hne
  refine ⟨hne,k,?_,?_⟩
  · have e := congrArg Complex.im hk
    rw [Complex.im_sum] at e
    simp only [Complex.log_im] at e
    refine e.trans ?_
    simp [Complex.mul_im, Complex.mul_re]
  · rw [integral_Icc_eq_integral_Ioc, ←intervalIntegral.integral_of_le (Nat.cast_nonneg n)]
    have hi (i : ℕ) (h : i < n) :
        IntervalIntegrable (fun t => deriv f t/f t) volume i ((i+1:ℕ):ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact (ht ⟨i,h⟩).1
    have eq := intervalIntegral.sum_integral_adjacent_intervals
      (a:=fun i : ℕ => (i:ℝ)) (n:=n) hi
    rw [Nat.cast_zero, ← Fin.sum_univ_eq_sum_range] at eq
    rw [← eq, ← hk]
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.cast_add,Nat.cast_one]
    exact (ht i).2
