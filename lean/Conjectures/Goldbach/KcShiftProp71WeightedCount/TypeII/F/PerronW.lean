import Mathlib
import Conjectures.Goldbach.KcTargetCor28Bilinear.Perron

/-! Copied from KTb (KcTargetThm114SupShortIntervals/Sec10/Bilinear/PerronW.lean): the truncated Perron formula on `Re s = 0` for a finite sum with one
interval `(α x, β x)` per multiplier `x`, with weights.  Built on `KcCor28.perronKernel` and
`KcCor28.perron_truncated_indicator` (Conjectures/Goldbach/KcTargetCor28Bilinear/Perron.lean,
verified on main).  The kernel integral is bounded by `1 + log (max 1 (T ℓ))`, where
`ℓ ≥ log (β/α)`, i.e. `≪ log L` for `T = L^Z`, `ℓ ≤ 2 L`: on `|t| ≤ 1/ℓ` the kernels are
combined into one weight `h(x) = K_x(t) 2π/ℓ`, above `1/ℓ` they are split into the two weights
`α_x^(-it)` and `β_x^(-it)`. -/

namespace KcShiftTII.F

open Complex MeasureTheory Set KcCor28
open scoped Interval Real

/-- The integral of a continuous function with the two Perron-kernel bounds. -/
theorem norm_integral_le_of_kernel_bounds (f : ℝ → ℂ) (hf : Continuous f) (T ℓ B : ℝ)
    (hT : 0 < T) (hℓ : 0 < ℓ) (hB : 0 ≤ B)
    (h1 : ∀ t, |t| ≤ T → ‖f t‖ ≤ ℓ / (2 * π) * B)
    (h2 : ∀ t, |t| ≤ T → t ≠ 0 → ‖f t‖ ≤ B / (π * |t|)) :
    ‖∫ t in (-T)..T, f t‖ ≤ (1 + Real.log (max 1 (T * ℓ))) * B := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  set t0 := min T (1 / ℓ) with ht0def
  have ht0 : 0 < t0 := lt_min hT (by positivity)
  have ht0T : t0 ≤ T := min_le_left _ _
  have ht0ℓ : t0 ≤ 1 / ℓ := min_le_right _ _
  have hI : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b => hf.intervalIntegrable a b
  have hsplit : (∫ t in (-T)..T, f t) =
      (∫ t in (-T)..(-t0), f t) + (∫ t in (-t0)..t0, f t) + (∫ t in t0..T, f t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hI _ _) (hI _ _),
      intervalIntegral.integral_add_adjacent_intervals (hI _ _) (hI _ _)]
  -- the ratio `T / t0`
  have hratio : T / t0 = max 1 (T * ℓ) := by
    rcases le_total T (1 / ℓ) with h | h
    · have : t0 = T := min_eq_left h
      rw [this, div_self hT.ne']
      have : T * ℓ ≤ 1 := by have h' := (le_div_iff₀ hℓ).mp h; linarith
      rw [max_eq_left this]
    · have : t0 = 1 / ℓ := min_eq_right h
      rw [this, div_div_eq_mul_div, div_one]
      have : 1 ≤ T * ℓ := by have h' := (div_le_iff₀ hℓ).mp h; linarith
      rw [max_eq_right this]
  have hM : 1 ≤ T / t0 := by rw [hratio]; exact le_max_left _ _
  have hlogM : 0 ≤ Real.log (T / t0) := Real.log_nonneg hM
  -- middle
  have hmid : ‖∫ t in (-t0)..t0, f t‖ ≤ B / π := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -t0) (b := t0)
      (C := ℓ / (2 * π) * B) (f := f) (fun t ht => by
        apply h1
        rw [Set.uIoc_of_le (by linarith)] at ht
        rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
    refine this.trans ?_
    rw [show t0 - -t0 = 2 * t0 by ring, abs_of_pos (by linarith)]
    have : ℓ * t0 ≤ 1 := by have h := (le_div_iff₀ hℓ).mp ht0ℓ; linarith
    calc ℓ / (2 * π) * B * (2 * t0) = (ℓ * t0) * (B / π) := by ring
      _ ≤ 1 * (B / π) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = B / π := one_mul _
  -- right
  have hright : ‖∫ t in t0..T, f t‖ ≤ B / π * Real.log (T / t0) := by
    have hg : IntervalIntegrable (fun t : ℝ => B / π * t⁻¹) volume t0 T := by
      apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.inv₀ continuousOn_id
      intro x hx
      rw [Set.uIcc_of_le ht0T] at hx
      exact (lt_of_lt_of_le ht0 hx.1).ne'
    have := intervalIntegral.norm_integral_le_of_norm_le ht0T
      (Filter.Eventually.of_forall (fun t (ht : t ∈ Set.Ioc t0 T) => by
        have htp : 0 < t := lt_trans ht0 ht.1
        have := h2 t (by rw [abs_of_pos htp]; exact ht.2) htp.ne'
        rw [abs_of_pos htp] at this
        calc ‖f t‖ ≤ B / (π * t) := this
          _ = B / π * t⁻¹ := by field_simp)) hg
    refine this.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ht0 hT]
  -- left
  have hleft : ‖∫ t in (-T)..(-t0), f t‖ ≤ B / π * Real.log (T / t0) := by
    have hg : IntervalIntegrable (fun t : ℝ => -(B / π) * t⁻¹) volume (-T) (-t0) := by
      apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.inv₀ continuousOn_id
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      exact (lt_of_le_of_lt hx.2 (by linarith)).ne
    have := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -T ≤ -t0)
      (Filter.Eventually.of_forall (fun t (ht : t ∈ Set.Ioc (-T) (-t0)) => by
        have htn : t < 0 := lt_of_le_of_lt ht.2 (by linarith)
        have := h2 t (by rw [abs_of_neg htn]; linarith [ht.1]) htn.ne
        rw [abs_of_neg htn] at this
        calc ‖f t‖ ≤ B / (π * -t) := this
          _ = -(B / π) * t⁻¹ := by field_simp)) hg
    refine this.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul, integral_inv (by
      rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.2])]
    rw [show (-t0) / (-T) = (T / t0)⁻¹ by field_simp, Real.log_inv]
    ring
  rw [hsplit]
  calc ‖(∫ t in (-T)..(-t0), f t) + (∫ t in (-t0)..t0, f t) + (∫ t in t0..T, f t)‖
      ≤ ‖∫ t in (-T)..(-t0), f t‖ + ‖∫ t in (-t0)..t0, f t‖ + ‖∫ t in t0..T, f t‖ :=
        norm_add₃_le
    _ ≤ B / π * Real.log (T / t0) + B / π + B / π * Real.log (T / t0) := by
        linarith
    _ = B / π + (2 / π) * Real.log (T / t0) * B := by ring
    _ ≤ 1 * B + 1 * Real.log (T / t0) * B := by
        have h1' : B / π ≤ 1 * B := by
          rw [div_le_iff₀ hpi]; nlinarith
        have h2' : 2 / π ≤ 1 := by rw [div_le_one hpi]; linarith
        have h3' : (2 / π) * Real.log (T / t0) * B ≤ 1 * Real.log (T / t0) * B := by
          apply mul_le_mul_of_nonneg_right _ hB
          exact mul_le_mul_of_nonneg_right h2' hlogM
        linarith
    _ = (1 + Real.log (max 1 (T * ℓ))) * B := by rw [hratio]; ring

theorem continuous_natCpow (v : ℕ) (hv : 0 < v) :
    Continuous (fun t : ℝ => (v : ℂ) ^ (I * (t : ℂ))) :=
  (continuous_const.mul Complex.continuous_ofReal).const_cpow
    (Or.inl (by exact_mod_cast hv.ne'))

theorem norm_natCpow_It (v : ℕ) (hv : 0 < v) (t : ℝ) : ‖(v : ℂ) ^ (I * (t : ℂ))‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hv]
  simp

theorem norm_cexp_I (x : ℝ) : ‖cexp ((x : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I x

/-- `‖K(t)‖ ≤ 1/(π|t|)`. -/
theorem norm_perronKernel_le_inv_pi {α β t : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (ht : t ≠ 0) :
    ‖perronKernel α β t‖ ≤ 1 / (π * |t|) := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  rw [perronKernel_of_ne hα hβ ht, norm_div, norm_denom]
  have htp : 0 < |t| := abs_pos.mpr ht
  have hpi := Real.pi_pos
  have h1 := norm_sub_le (cexp ((-(Real.log α * t) : ℝ) * I)) (cexp ((-(Real.log β * t) : ℝ) * I))
  rw [norm_cexp_I, norm_cexp_I] at h1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hp : 0 ≤ π * |t| := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h1 hp]

/-- One term: the truncated Perron error is at most the minimum of the two bounds. -/
theorem perron_term_err {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hℓαβ : Real.log β - Real.log α ≤ ℓ) (v : ℕ) (hv : 0 < v) (hvα : (v : ℝ) ≠ α)
    (hvβ : (v : ℝ) ≠ β) (T : ℝ) (hT : 0 < T) :
    ‖(∫ t in (-T)..T, perronKernel α β t * (v : ℂ) ^ (I * (t : ℂ))) -
        (if α < v ∧ (v : ℝ) < β then (1 : ℂ) else 0)‖ ≤
      min (2 + Real.log (max 1 (T * ℓ)))
        (1 / (π * T * |Real.log (v / α)|) + 1 / (π * T * |Real.log (v / β)|)) := by
  have hvr : (0 : ℝ) < v := by exact_mod_cast hv
  apply le_min _ (perron_truncated_indicator hα hαβ hvr hvα hvβ hT)
  have hint := norm_integral_le_of_kernel_bounds
    (fun t => perronKernel α β t * (v : ℂ) ^ (I * (t : ℂ)))
    ((continuous_perronKernel hα hαβ).mul (continuous_natCpow v hv)) T ℓ 1 hT hℓ zero_le_one
    (fun t _ => by
      rw [norm_mul, norm_natCpow_It v hv, mul_one, mul_one]
      refine (norm_perronKernel_le_const hα hαβ t).trans ?_
      exact div_le_div_of_nonneg_right hℓαβ (by positivity))
    (fun t _ ht => by
      rw [norm_mul, norm_natCpow_It v hv, mul_one]
      exact norm_perronKernel_le_inv_pi hα hαβ ht)
  have hind : ‖(if α < v ∧ (v : ℝ) < β then (1 : ℂ) else 0)‖ ≤ 1 := by
    split_ifs <;> simp
  calc _ ≤ ‖∫ t in (-T)..T, perronKernel α β t * (v : ℂ) ^ (I * (t : ℂ))‖ +
        ‖(if α < v ∧ (v : ℝ) < β then (1 : ℂ) else 0)‖ := norm_sub_le _ _
    _ ≤ (1 + Real.log (max 1 (T * ℓ))) * 1 + 1 := add_le_add hint hind
    _ = 2 + Real.log (max 1 (T * ℓ)) := by ring

/-- The weighted multi-interval Perron formula. -/
theorem perron_weighted {ι : Type*} (s : Finset ι) (v : ι → ℕ) (a : ι → ℕ) (F : ι → ℂ)
    (α β : ℕ → ℝ) (hα : ∀ x, 0 < α x) (hαβ : ∀ x, α x ≤ β x)
    (ℓ : ℝ) (hℓ : 0 < ℓ) (hℓαβ : ∀ x, Real.log (β x) - Real.log (α x) ≤ ℓ)
    (hv : ∀ i ∈ s, 0 < v i) (hvα : ∀ i ∈ s, (v i : ℝ) ≠ α (a i))
    (hvβ : ∀ i ∈ s, (v i : ℝ) ≠ β (a i))
    (T B : ℝ) (hT : 0 < T)
    (hB : ∀ t : ℝ, |t| ≤ T → ∀ h : ℕ → ℂ, (∀ x, ‖h x‖ ≤ 1) →
      ‖∑ i ∈ s, h (a i) * F i * (v i : ℂ) ^ (I * (t : ℂ))‖ ≤ B) :
    ‖∑ i ∈ s, (if α (a i) < v i ∧ (v i : ℝ) < β (a i) then F i else 0)‖ ≤
      (1 + Real.log (max 1 (T * ℓ))) * B +
      ∑ i ∈ s, ‖F i‖ * min (2 + Real.log (max 1 (T * ℓ)))
        (1 / (π * T * |Real.log (v i / α (a i))|) + 1 / (π * T * |Real.log (v i / β (a i))|)) := by
  have hpi := Real.pi_pos
  have hB0 : 0 ≤ B := by
    have := hB 0 (by rw [abs_zero]; exact hT.le) (fun _ => 0) (fun _ => by simp)
    simpa using this
  set G : ℝ → ℂ := fun t => ∑ i ∈ s, F i * (perronKernel (α (a i)) (β (a i)) t *
    (v i : ℂ) ^ (I * (t : ℂ))) with hGdef
  have hcont : ∀ i ∈ s, Continuous (fun t : ℝ => perronKernel (α (a i)) (β (a i)) t *
      (v i : ℂ) ^ (I * (t : ℂ))) := fun i hi =>
    (continuous_perronKernel (hα _) (hαβ _)).mul (continuous_natCpow (v i) (hv i hi))
  have hGc : Continuous G := by
    rw [hGdef]
    exact continuous_finsetSum _ (fun i hi => continuous_const.mul (hcont i hi))
  -- decomposition
  set e : ι → ℂ := fun i => (∫ t in (-T)..T, perronKernel (α (a i)) (β (a i)) t *
      (v i : ℂ) ^ (I * (t : ℂ))) - (if α (a i) < v i ∧ (v i : ℝ) < β (a i) then (1 : ℂ) else 0)
    with hedef
  have hdec : ∑ i ∈ s, (if α (a i) < v i ∧ (v i : ℝ) < β (a i) then F i else 0) =
      (∫ t in (-T)..T, G t) - ∑ i ∈ s, F i * e i := by
    rw [hGdef]
    beta_reduce
    rw [intervalIntegral.integral_finsetSum (f := fun i (t : ℝ) => F i *
      (perronKernel (α (a i)) (β (a i)) t * (v i : ℂ) ^ (I * (t : ℂ))))
      (fun i hi => Continuous.intervalIntegrable (continuous_const.mul (hcont i hi)) _ _),
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_const_mul, hedef]
    beta_reduce
    by_cases hc : α (a i) < v i ∧ (v i : ℝ) < β (a i)
    · rw [if_pos hc, if_pos hc]; ring
    · rw [if_neg hc, if_neg hc]; ring
  rw [hdec]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · apply norm_integral_le_of_kernel_bounds G hGc T ℓ B hT hℓ hB0
    · intro t ht
      set h : ℕ → ℂ := fun x => perronKernel (α x) (β x) t * ((2 * π / ℓ : ℝ) : ℂ) with hhdef
      have hh : ∀ x, ‖h x‖ ≤ 1 := by
        intro x
        rw [hhdef, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have := (norm_perronKernel_le_const (hα x) (hαβ x) t).trans
          (div_le_div_of_nonneg_right (hℓαβ x) (by positivity) : _ ≤ ℓ / (2 * π))
        calc ‖perronKernel (α x) (β x) t‖ * (2 * π / ℓ) ≤ ℓ / (2 * π) * (2 * π / ℓ) :=
              mul_le_mul_of_nonneg_right this (by positivity)
          _ = 1 := by field_simp
      have hG : G t = ((ℓ / (2 * π) : ℝ) : ℂ) *
          ∑ i ∈ s, h (a i) * F i * (v i : ℂ) ^ (I * (t : ℂ)) := by
        rw [hGdef, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hhdef]
        have hℓc : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
        have hpic : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
        push_cast
        field_simp
      rw [hG, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (hB t ht h hh) (by positivity)
    · intro t ht ht0
      set h1 : ℕ → ℂ := fun x => cexp ((-(Real.log (α x) * t) : ℝ) * I) with hh1
      set h2 : ℕ → ℂ := fun x => cexp ((-(Real.log (β x) * t) : ℝ) * I) with hh2
      have hn1 : ∀ x, ‖h1 x‖ ≤ 1 := fun x => by rw [hh1, norm_cexp_I]
      have hn2 : ∀ x, ‖h2 x‖ ≤ 1 := fun x => by rw [hh2, norm_cexp_I]
      have hG : G t = ((∑ i ∈ s, h1 (a i) * F i * (v i : ℂ) ^ (I * (t : ℂ))) -
          ∑ i ∈ s, h2 (a i) * F i * (v i : ℂ) ^ (I * (t : ℂ))) /
            (2 * (π : ℂ) * I * (t : ℂ)) := by
        rw [hGdef, ← Finset.sum_sub_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        rw [perronKernel_of_ne (hα _) (lt_of_lt_of_le (hα _) (hαβ _)) ht0, hh1, hh2]
        ring
      rw [hG, norm_div, norm_denom]
      have hS := norm_sub_le (∑ i ∈ s, h1 (a i) * F i * (v i : ℂ) ^ (I * (t : ℂ)))
        (∑ i ∈ s, h2 (a i) * F i * (v i : ℂ) ^ (I * (t : ℂ)))
      have hb1 := hB t ht h1 hn1
      have hb2 := hB t ht h2 hn2
      have htp : 0 < |t| := abs_pos.mpr ht0
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hp : 0 ≤ π * |t| := by positivity
      nlinarith [mul_le_mul_of_nonneg_right (hS.trans (add_le_add hb1 hb2)) hp]
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i hi => ?_))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (perron_term_err (hα _) (hαβ _) ℓ hℓ (hℓαβ _) (v i)
      (hv i hi) (hvα i hi) (hvβ i hi) T hT) (norm_nonneg _)

end KcShiftTII.F
