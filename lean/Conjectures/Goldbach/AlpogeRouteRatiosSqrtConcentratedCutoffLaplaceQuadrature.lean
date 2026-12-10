import Mathlib

open Set MeasureTheory intervalIntegral
open scoped Interval

private theorem midpoint_bound {f : ℝ → ℂ} {a b V : ℝ} {n : ℕ}
    (hab : a < b) (hn : 0 < n) (hV : 0 ≤ V) (hc : ContinuousOn f (Icc a b))
    (hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ‖f x - f y‖ ≤ V * |x-y|) :
    let d := (b-a)/(n : ℝ)
    ‖(∫ x in a..b, f x) - (d : ℂ) * ∑ k ∈ Finset.range n, f (a+((k:ℝ)+1/2)*d)‖
      ≤ V*(b-a)^2/(2*(n:ℝ)) := by
  dsimp only
  let d := (b-a)/(n:ℝ)
  let t := fun k : ℕ => a+(k:ℝ)*d
  let m := fun k : ℕ => a+((k:ℝ)+1/2)*d
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd : 0 < d := div_pos (sub_pos.mpr hab) hn'
  have hdn : (n:ℝ)*d = b-a := by dsimp [d]; field_simp
  have h0 : t 0 = a := by simp [t]
  have hend : t n = b := by dsimp [t]; linarith
  have ht (k : ℕ) : t (k+1) = t k+d := by simp [t, add_mul, add_assoc]
  have hm (k : ℕ) : m k = t k+d/2 := by dsimp [m,t]; ring
  have hl (k : ℕ) : a ≤ t k := by dsimp [t]; exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hd.le)
  have hu (k : ℕ) (hk : k ≤ n) : t k ≤ b := by
    rw [← hend]; exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hd.le) _
  have hstep (k : ℕ) : t k ≤ t (k+1) := by rw [ht]; linarith
  have hI (k : ℕ) (hk : k < n) : IntervalIntegrable f volume (t k) (t (k+1)) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (hstep k)]
    exact hc.mono (Icc_subset_Icc (hl k) (hu _ hk))
  have cell (k : ℕ) (hk : k < n) :
      ‖(∫ x in t k..t (k+1), f x) - (d:ℂ)*f (m k)‖ ≤ (V*(d/2))*d := by
    have hh : m k ∈ Icc (t k) (t (k+1)) := by rw [hm,ht]; constructor <;> linarith
    have incl := Icc_subset_Icc (hl k) (hu (k+1) hk)
    have H := intervalIntegral.norm_integral_le_of_norm_le_const (a := t k) (b := t (k+1))
      (f := fun x => f x - f (m k)) (C := V*(d/2)) (by
        intro x hx
        rw [uIoc_of_le (hstep k)] at hx
        have hx' : x ∈ Icc (t k) (t (k+1)) := ⟨hx.1.le,hx.2⟩
        refine (hlip x (incl hx') (m k) (incl hh)).trans (mul_le_mul_of_nonneg_left ?_ hV)
        rw [abs_le,hm]; have h1 := hx'.1; have h2 := hx'.2; rw [ht] at h2
        constructor <;> linarith)
    rw [intervalIntegral.integral_sub (hI k hk) intervalIntegrable_const,
      intervalIntegral.integral_const, ht, add_sub_cancel_left, abs_of_pos hd,
      Complex.real_smul] at H
    simpa only [ht] using H
  change ‖(∫ x in a..b, f x) - (d:ℂ)*∑ k ∈ Finset.range n, f (m k)‖ ≤ _
  have split := intervalIntegral.sum_integral_adjacent_intervals hI
  rw [h0,hend] at split
  rw [← split, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ Finset.range n, ‖(∫ x in t k..t (k+1), f x) - (d:ℂ)*f (m k)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range n, (V*(d/2))*d :=
      Finset.sum_le_sum fun k hk => cell k (Finset.mem_range.mp hk)
    _ = _ := by simp [d]; field_simp

private noncomputable def kernel (z r : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ)^z * Complex.exp (-r*(x:ℂ))

private theorem kernel_norm (z r : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖kernel z r x‖ = x^z.re * Real.exp (-r.re*x) := by
  simp [kernel, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_exp]

private theorem kernel_deriv (z r : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (kernel z r) ((z/(x:ℂ)-r)*kernel z r x) x := by
  have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hp : HasDerivAt (fun t : ℝ => (t:ℂ)^z) (z*((x:ℂ)^z/(x:ℂ))) x := by
    by_cases hz : z = 0
    · subst z; simpa using (hasDerivAt_const x (1:ℂ))
    · simpa only [Complex.cpow_sub _ _ hx', Complex.cpow_one] using
        hasDerivAt_ofReal_cpow_const hx.ne' hz
  have he := (((hasDerivAt_id' (x:ℂ)).const_mul (-r)).cexp).comp_ofReal
  convert hp.mul he using 1 <;> first | rfl | (simp [kernel]; ring)

private theorem kernel_slope {z r : ℂ} {a b x : ℝ} (ha : 0 < a)
    (hr : 0 < r.re) (hx : x ∈ Icc a b) :
    ‖deriv (kernel z r) x‖ ≤ (‖z‖/a+‖r‖)*max (a^z.re) (b^z.re)*Real.exp (-r.re*a) := by
  have hx' := ha.trans_le hx.1
  have hp : x^z.re ≤ max (a^z.re) (b^z.re) := by
    by_cases h : 0 ≤ z.re
    · exact (Real.rpow_le_rpow hx'.le hx.2 h).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos ha hx.1 (le_of_not_ge h)).trans (le_max_left _ _)
  have he : Real.exp (-r.re*x) ≤ Real.exp (-r.re*a) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx.1 (by linarith))
  rw [(kernel_deriv z r hx').deriv, norm_mul, kernel_norm z r hx', mul_assoc]
  apply mul_le_mul
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx']
    exact add_le_add (div_le_div_of_nonneg_left (norm_nonneg z) ha hx.1) le_rfl
  · exact mul_le_mul hp he (Real.exp_pos _).le (le_max_of_le_left (Real.rpow_nonneg ha.le _))
  · positivity
  · positivity

private theorem power_tail {B x p c : ℝ} (hB : 0 < B) (hx : B ≤ x)
    (hc : 0 < c) (hcond : 2*max 0 p ≤ c*B) :
    x^p*Real.exp (-c*x) ≤ (B^p*Real.exp (-c*B/2))*Real.exp ((-c/2)*x) := by
  have hx0 := hB.trans_le hx
  have hlog : 0 ≤ Real.log x - Real.log B := sub_nonneg.mpr (Real.log_le_log hB hx)
  have hh := Real.log_le_sub_one_of_pos (div_pos hx0 hB)
  rw [Real.log_div hx0.ne' hB.ne'] at hh
  have hmul := (le_div_iff₀ hB).mp (show Real.log x-Real.log B ≤ (x-B)/B by
    rw [sub_div,div_self hB.ne']; exact hh)
  have h1 : p ≤ c*B/2 := by linarith [le_max_right 0 p]
  have h2 := mul_le_mul_of_nonneg_right h1 hlog
  have h3 := mul_le_mul_of_nonneg_left hmul (le_of_lt hc)
  rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hB, ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith

private theorem kernel_tail {z r : ℂ} {B : ℝ} (hB : 0 < B) (hr : 0 < r.re)
    (hcond : 2*max 0 z.re ≤ r.re*B) :
    IntegrableOn (kernel z r) (Ioi B) ∧
    ‖∫ x in Ioi B, kernel z r x‖ ≤ (2/r.re)*B^z.re*Real.exp (-r.re*B) := by
  let C := B^z.re*Real.exp (-r.re*B/2)
  have hneg : -r.re/2 < 0 := by linarith
  have hg := (integrableOn_exp_mul_Ioi hneg B).const_mul C
  have hbound : ∀ᵐ x ∂volume.restrict (Ioi B), ‖kernel z r x‖ ≤ C*Real.exp ((-r.re/2)*x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [kernel_norm z r (hB.trans hx)]
    exact power_tail hB hx.le hr hcond
  have hc : ContinuousOn (kernel z r) (Ioi B) := fun x hx =>
    (kernel_deriv z r (hB.trans hx)).continuousAt.continuousWithinAt
  refine ⟨hg.mono' (hc.aestronglyMeasurable measurableSet_Ioi) hbound, ?_⟩
  refine (norm_integral_le_of_norm_le hg hbound).trans ?_
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi hneg]
  dsimp [C]
  have e : Real.exp (-r.re*B/2)*Real.exp ((-r.re/2)*B) = Real.exp (-r.re*B) := by
    rw [← Real.exp_add]; congr 1; ring
  have hr' : r.re ≠ 0 := hr.ne'
  apply le_of_eq
  calc
    _ = (2/r.re)*B^z.re*(Real.exp (-r.re*B/2)*Real.exp ((-r.re/2)*B)) := by
      field_simp
    _ = _ := by rw [e]

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedCutoffLaplaceQuadrature : (by
  classical
  exact
    let Q := fun (a : ℝ) (s rate : ℂ) =>
      ∫ x : ℝ in Set.Ioi a, (x : ℂ)^(s-1)*Complex.exp (-rate*(x : ℂ))
    ∀ (a B : ℝ) (s rate : ℂ) (n : ℕ),
      0 < a → a < B → 0 < rate.re → 0 < n →
      2*max 0 (s.re-1) ≤ rate.re*B →
      let Δ := (B-a)/(n : ℝ)
      let f := fun x : ℝ => (x : ℂ)^(s-1)*Complex.exp (-rate*(x : ℂ))
      let V := (‖s-1‖/a+‖rate‖)*max (a^(s.re-1)) (B^(s.re-1))*
        Real.exp (-rate.re*a)
      ‖Q a s rate-(Δ : ℂ)*∑ k ∈ Finset.range n, f (a+((k : ℝ)+1/2)*Δ)‖ ≤
        V*(B-a)^2/(2*(n : ℝ))+
          (2/rate.re)*B^(s.re-1)*Real.exp (-rate.re*B)) := by
  classical
  dsimp only
  intro a B s r n ha hB hr hn hcond
  let z := s-1
  have hz : z.re = s.re-1 := by simp [z]
  have hBp := ha.trans hB
  have hv : 0 ≤ (‖z‖/a+‖r‖)*max (a^z.re) (B^z.re)*Real.exp (-r.re*a) :=
    mul_nonneg (mul_nonneg (by positivity) (le_max_of_le_left (Real.rpow_nonneg ha.le _))) (Real.exp_pos _).le
  have hf : ∀ x ∈ Icc a B, DifferentiableAt ℝ (kernel z r) x :=
    fun x hx => (kernel_deriv z r (ha.trans_le hx.1)).differentiableAt
  have hc : ContinuousOn (kernel z r) (Icc a B) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hmid := midpoint_bound hB hn hv hc (fun x hx y hy => by
    simpa [Real.norm_eq_abs] using
      (convex_Icc a B).norm_image_sub_le_of_norm_deriv_le hf (fun u hu => kernel_slope ha hr hu) hy hx)
  have htail := kernel_tail (z := z) hBp hr (by rwa [hz])
  have hi : IntervalIntegrable (kernel z r) volume a B := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le hB.le] using hc
  have hsplit := intervalIntegral.integral_interval_add_Ioi' hi htail.1
  dsimp only at hmid ⊢
  change ‖(∫ x in Ioi a, kernel z r x) - _‖ ≤ _
  rw [← hsplit, add_sub_right_comm]
  exact (norm_add_le _ _).trans (add_le_add hmid (by simpa [hz] using htail.2))
