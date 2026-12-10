import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.SixthMoment

/-! Positive triangular smoothing of the quadratic–quartic sixth moment in
Robert–Sargos, Part I, §3. The triangle is the distribution, with total
mass L², of the difference of two uniform interval measures. -/
namespace RivatSargos2001

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section

abbrev rsTriple := ℕ × ℕ × ℕ
abbrev rsCell := rsTriple × rsTriple

def rsCells (S : Finset ℕ) : Finset rsCell :=
  ((momentTriples S) ×ˢ (momentTriples S)).filter
    (fun v => triplePower 2 v.1 = triplePower 2 v.2)

def rsGap (v : rsCell) : ℤ := (triplePower 4 v.1 : ℤ) - triplePower 4 v.2

def rsWeight (a : ℕ → ℂ) (v : rsCell) : ℂ := tripleWeight a v.1 * conj (tripleWeight a v.2)

def rsProfile (S : Finset ℕ) (a : ℕ → ℂ) (y : ℝ) : ℝ :=
  ∫ x : ℝ in 0..1, ‖∑ n ∈ S, a n*typeIPhase ((n:ℝ)^2*x+(n:ℝ)^4*y)‖^6

def rsSmooth (F : ℝ → ℝ) (L t : ℝ) : ℝ :=
  ∫ x : ℝ in 0..L, ∫ y : ℝ in 0..L, F (t+x-y)

private theorem rs_phase_diff (u v : ℝ) :
    typeIPhase (u-v) = typeIPhase u * conj (typeIPhase v) := by
  unfold typeIPhase
  rw [← Complex.exp_conj,← Complex.exp_add]
  congr 1
  push_cast
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,map_ofNat]
  ring

private theorem rs_phase_sum (u v : ℝ) : typeIPhase (u+v) = typeIPhase u * typeIPhase v := by
  unfold typeIPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem rs_profile_expansion (S : Finset ℕ) (a : ℕ → ℂ) (y : ℝ) :
    (rsProfile S a y : ℂ) =
      ∑ v ∈ rsCells S, rsWeight a v * typeIPhase ((rsGap v:ℝ)*y) := by
  rw [rsProfile,quadratic_quartic_sixth]
  simp only [rsCells,sum_filter,sum_product]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  split_ifs
  · simp only [rsWeight,rsGap,Int.cast_sub,Int.cast_natCast,sub_mul,rs_phase_diff,map_mul]
    ring
  · rfl

theorem rs_profile_continuous (S : Finset ℕ) (a : ℕ → ℂ) : Continuous (rsProfile S a) := by
  have hf : (rsProfile S a) = fun y => (∑ v ∈ rsCells S, rsWeight a v * typeIPhase ((rsGap v:ℝ)*y)).re :=
    funext fun y => by rw [← rs_profile_expansion,Complex.ofReal_re]
  rw [hf]
  unfold typeIPhase
  fun_prop

theorem rs_profile_nonneg (S : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) : 0 ≤ rsProfile S a t :=
  intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => by positivity)

set_option maxHeartbeats 800000 in
theorem rs_smooth_expansion (S : Finset ℕ) (a : ℕ → ℂ) (L t : ℝ) :
    (rsSmooth (rsProfile S a) L t : ℂ) = ∑ v ∈ rsCells S,
      rsWeight a v * typeIPhase ((rsGap v:ℝ)*t) * ((‖quarticKernel L (rsGap v)‖^2:ℝ):ℂ) := by
  rw [rsSmooth,← intervalIntegral.integral_ofReal]
  simp_rw [← intervalIntegral.integral_ofReal,rs_profile_expansion]
  have inner (x : ℝ) :
      (∫ y : ℝ in 0..L, ∑ v ∈ rsCells S, rsWeight a v * typeIPhase ((rsGap v:ℝ)*(t+x-y))) =
      ∑ v ∈ rsCells S, rsWeight a v * (typeIPhase ((rsGap v:ℝ)*t)*
        typeIPhase ((rsGap v:ℝ)*x)) * conj (quarticKernel L (rsGap v)) := by
    rw [intervalIntegral.integral_finsetSum]
    · refine sum_congr rfl fun v _ => ?_
      simp_rw [mul_sub,mul_add,rs_phase_diff,rs_phase_sum,← mul_assoc,intervalIntegral.integral_const_mul,
        intervalIntegral.intervalIntegral_conj]
      rfl
    · intro v _
      apply Continuous.intervalIntegrable
      unfold typeIPhase
      fun_prop
  simp_rw [inner]
  rw [intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl fun v _ => ?_
    simp_rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul]
    change _ * (_ * quarticKernel L (rsGap v)) * conj (quarticKernel L (rsGap v)) = _
    rw [mul_assoc, mul_assoc]
    simp only [mul_assoc,Complex.mul_conj',Complex.ofReal_pow]
  · intro v _
    apply Continuous.intervalIntegrable
    unfold typeIPhase
    fun_prop

private theorem rs_weight_bound (S : Finset ℕ) (a : ℕ → ℂ) (ha : ∀ n ∈ S, ‖a n‖ ≤ 1)
    {v : rsCell} (hv : v ∈ rsCells S) : ‖rsWeight a v‖ ≤ 1 := by
  have ht {p : rsTriple} (hp : p ∈ momentTriples S) : ‖tripleWeight a p‖ ≤ 1 := by
    obtain ⟨h1,h2,h3⟩ := (by simpa [momentTriples] using hp : p.1 ∈ S ∧ p.2.1 ∈ S ∧ p.2.2 ∈ S)
    rw [tripleWeight,norm_mul,norm_mul]
    have h12 : ‖a p.1‖ * ‖a p.2.1‖ ≤ 1 := (mul_le_of_le_one_right (norm_nonneg _) (ha _ h2)).trans (ha _ h1)
    exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (ha _ h3)).trans h12
  obtain ⟨h1,h2⟩ := mem_product.mp (mem_filter.mp hv).1
  rw [rsWeight,norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) (ht h2)).trans (ht h1)

/-- The same-triple resonance coefficients of the triangularly smoothed
moment are all nonnegative. This removes arbitrary complex coefficients
and translations before any loss from maximizing over frequency prefixes. -/
theorem rs_smoothed_majorant (S : Finset ℕ) (a : ℕ → ℂ) (ha : ∀ n ∈ S, ‖a n‖ ≤ 1)
    (L t : ℝ) : rsSmooth (rsProfile S a) L t ≤ rsSmooth (rsProfile S (fun _ => 1)) L 0 := by
  have upper := rs_smooth_expansion S a L t
  have lower := rs_smooth_expansion S (fun _ => 1) L 0
  simp only [rsWeight,tripleWeight,mul_one,map_one,mul_zero,typeIPhase,Complex.ofReal_zero,
    zero_mul,mul_zero,Complex.exp_zero,one_mul] at lower
  have he : rsSmooth (rsProfile S (fun _ => 1)) L 0 = ∑ v ∈ rsCells S, ‖quarticKernel L (rsGap v)‖^2 := by
    exact_mod_cast lower
  rw [he]
  calc
    _ ≤ |rsSmooth (rsProfile S a) L t| := le_abs_self _
    _ = ‖(rsSmooth (rsProfile S a) L t:ℂ)‖ := by simp [Real.norm_eq_abs]
    _ = _ := congrArg norm upper
    _ ≤ _ := norm_sum_le _ _
    _ ≤ _ := by
      refine sum_le_sum fun v hv => ?_
      have hn : ‖typeIPhase ((rsGap v:ℝ)*t)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul,norm_mul,hn,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_left (sq_nonneg _) (rs_weight_bound S a ha hv)

end
end RivatSargos2001

/-! Unsmoothing the positive triangular frequency average on translated
intervals. All intervals have the same width as in the local moment problem. -/
namespace RivatSargos2001

open Finset MeasureTheory
noncomputable section

private theorem rs_inner_continuous {F : ℝ → ℝ} (hf : Continuous F) (t L : ℝ) :
    Continuous (fun x => ∫ y : ℝ in 0..L, F (t+x-y)) := by
  let G := fun b : ℝ => ∫ y : ℝ in 0..b, F y
  have hG : Continuous G := (intervalIntegral.differentiable_integral_of_continuous hf).continuous
  have h (x : ℝ) : (∫ y : ℝ in 0..L, F (t+x-y)) = G (t+x) - G (t+x-L) := by
    rw [intervalIntegral.integral_comp_sub_left,sub_zero]
    have hh := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hf.intervalIntegrable 0 (t+x-L))
      (hf.intervalIntegrable (t+x-L) (t+x))
    dsimp [G]; linarith
  simp_rw [h]
  exact (hG.comp (continuous_const.add continuous_id)).sub
    (hG.comp ((continuous_const.add continuous_id).sub continuous_const))

/-- A half-length unweighted window is controlled by the triangularly weighted
average at its left endpoint. -/
theorem rs_sharp_le_smooth {F : ℝ → ℝ} (hf : Continuous F) (hp : ∀ x, 0 ≤ F x) {L : ℝ}
    (hL : 0 < L) (t : ℝ) :
    (L/2)*(∫ y : ℝ in t..t+L/2, F y) ≤ rsSmooth F L t := by
  let H := fun x => ∫ y : ℝ in 0..L, F (t+x-y)
  have hc : Continuous H := rs_inner_continuous hf _ _
  have hi : ∀ x, 0 ≤ H x := fun x => intervalIntegral.integral_nonneg hL.le (fun y _ => hp (t+x-y))
  have hh (x : ℝ) (hx : x ∈ Set.Icc (L/2) L) : (∫ y : ℝ in t..t+L/2, F y) ≤ H x := by
    dsimp [H]
    rw [intervalIntegral.integral_comp_sub_left,sub_zero]
    exact intervalIntegral.integral_mono_interval (by linarith [hx.2]) (by linarith)
      (by linarith [hx.1]) (Filter.Eventually.of_forall hp) (hf.intervalIntegrable _ _)
  calc
    _ = ∫ _ : ℝ in L/2..L, (∫ y : ℝ in t..t+L/2, F y) := by
      rw [intervalIntegral.integral_const,smul_eq_mul]
      ring
    _ ≤ ∫ x : ℝ in L/2..L, H x := intervalIntegral.integral_mono_on (by linarith)
      intervalIntegrable_const (hc.intervalIntegrable _ _) hh
    _ ≤ ∫ x : ℝ in 0..L, H x := intervalIntegral.integral_mono_interval
      (by linarith) (by linarith) le_rfl (Filter.Eventually.of_forall hi) (hc.intervalIntegrable _ _)
    _ = _ := rfl

theorem rs_smooth_le_sharp {F : ℝ → ℝ} (hf : Continuous F) (hp : ∀ x, 0 ≤ F x) {L : ℝ}
    (hL : 0 < L) :
    rsSmooth F L 0 ≤ L*(∫ y : ℝ in -L..L, F y) := by
  let H := fun x => ∫ y : ℝ in 0..L, F (0+x-y)
  have hc : Continuous H := rs_inner_continuous hf _ _
  have hh (x : ℝ) (hx : x ∈ Set.Icc 0 L) : H x ≤ ∫ y : ℝ in -L..L, F y := by
    dsimp [H]
    rw [intervalIntegral.integral_comp_sub_left,sub_zero]
    exact intervalIntegral.integral_mono_interval (by linarith [hx.1]) (by linarith)
      (by linarith [hx.2]) (Filter.Eventually.of_forall hp) (hf.intervalIntegrable _ _)
  calc
    _ ≤ ∫ _ : ℝ in 0..L, (∫ y : ℝ in -L..L, F y) :=
      intervalIntegral.integral_mono_on hL.le (hc.intervalIntegrable _ _) intervalIntegrable_const hh
    _ = _ := by simp [smul_eq_mul]

/-- A fixed weight with modulus at most one costs at most 8 on a translated
sharp interval of width 2L. The reference is the unweighted sixth moment
on the centered interval of exactly the same width. -/
theorem rs_translated_fixed_sixth (S : Finset ℕ) (a : ℕ → ℂ) (ha : ∀ n ∈ S, ‖a n‖ ≤ 1)
    {L : ℝ} (hL : 0 < L) (t : ℝ) :
    (∫ y : ℝ in t..t+2*L, rsProfile S a y) ≤ 8*(∫ y : ℝ in -L..L, rsProfile S (fun _ => 1) y) := by
  let F := rsProfile S a
  let U := rsProfile S (fun _ => 1)
  have hf : Continuous F := rs_profile_continuous _ _
  have h (v : ℝ) : (∫ y : ℝ in v..v+L/2, F y) ≤ 2*(∫ y : ℝ in -L..L, U y) := by
    have hl := rs_sharp_le_smooth hf (rs_profile_nonneg _ _) hL v
    have hm := rs_smoothed_majorant S a ha L v
    have hu := rs_smooth_le_sharp (F := U) (rs_profile_continuous _ _) (rs_profile_nonneg _ _) hL
    have ht := hl.trans (hm.trans hu)
    apply (mul_le_mul_iff_right₀ hL).mp
    linarith only [ht]
  have h1 := h t
  have h2 := h (t+L/2)
  have h3 := h (t+L)
  have h4 := h (t+3*L/2)
  rw [show t+L/2+L/2=t+L by ring] at h2
  rw [show t+L+L/2=t+3*L/2 by ring] at h3
  rw [show t+3*L/2+L/2=t+2*L by ring] at h4
  change (∫ y : ℝ in t..t+2*L, F y) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable t (t+L))
      (hf.intervalIntegrable (t+L) (t+2*L)),
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable t (t+L/2))
      (hf.intervalIntegrable (t+L/2) (t+L)),
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (t+L) (t+3*L/2))
      (hf.intervalIntegrable (t+3*L/2) (t+2*L))]
  linarith only [h1,h2,h3,h4]

end
end RivatSargos2001
