import Conjectures.Erdos.P1057.Part010

section
namespace Bounty
open scoped Topology BigOperators
section
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_measure_vector_inner {X : Type*} [Fintype X]
    (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (f g : X → ℂ) :
    inner ℂ (finiteMeasureVector μ f) (finiteMeasureVector μ g) =
      ∑ x, (μ x : ℂ) * (starRingEnd ℂ) (f x) * g x := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro x _
  simp only [finite_measure_vector_apply, RCLike.inner_apply, map_mul,
    Complex.conj_ofReal]
  have hs : (Real.sqrt (μ x) : ℂ) * Real.sqrt (μ x) = (μ x : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hμ x)]
  calc
    _ = ((Real.sqrt (μ x) : ℂ) * Real.sqrt (μ x)) * (starRingEnd ℂ) (f x) * g x := by ring
    _ = _ := by rw [hs]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteMeasureFrameKernel {X I : Type*} [Fintype I]
    (ψ : I → X → ℂ) (x y : X) : ℂ :=
  ∑ i, ψ i x * (starRingEnd ℂ) (ψ i y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteMeasureFrameAction {X I : Type*} [Fintype X] [Fintype I]
    (μ : X → ℝ) (ψ : I → X → ℂ) (f : X → ℂ) (x : X) : ℂ :=
  ∑ y, (μ y : ℂ) * finiteMeasureFrameKernel ψ x y * f y
section
variable
  {X I : Type*}
  [sharedInstance1 : Fintype X]
  [sharedInstance2 : Fintype I]
  (μ : X → ℝ)
  (hμ : ∀ x, 0 ≤ μ x)
include X I sharedInstance1 sharedInstance2 μ hμ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_measure_frame_vector  (ψ : I → X → ℂ) (f : X → ℂ) :
    finiteMeasureVector μ (finiteMeasureFrameAction μ ψ f) =
      ∑ i, inner ℂ (finiteMeasureVector μ (ψ i)) (finiteMeasureVector μ f) •
        finiteMeasureVector μ (ψ i) := by
  apply PiLp.ext
  intro x
  simp only [finite_measure_vector_apply, finiteMeasureFrameAction,
    finiteMeasureFrameKernel, finite_measure_vector_inner μ hμ,
    WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_measure_frame_energy_le  (ψ : I → X → ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hdiag : ∀ i, (∑ x, μ x * ‖ψ i x‖ ^ 2) ≤ 1)
    (hoff : ∀ i j, i ≠ j →
      ‖∑ x, (μ x : ℂ) * (starRingEnd ℂ) (ψ i x) * ψ j x‖ ≤ ε) (f : X → ℂ) :
    (∑ x, μ x * ‖finiteMeasureFrameAction μ ψ f x‖ ^ 2) ≤
      (1 + (Fintype.card I - 1 : ℕ) * ε) ^ 2 * ∑ x, μ x * ‖f x‖ ^ 2 := by
  have h := finite_near_orthogonal_frame_sq (fun i => finiteMeasureVector μ (ψ i)) hε
    (fun i => by simpa only [finite_measure_vector_norm_sq μ hμ] using hdiag i)
    (fun i j hij => by simpa only [finite_measure_vector_inner μ hμ] using hoff i j hij)
    (finiteMeasureVector μ f)
  simpa only [← finite_measure_frame_vector μ hμ, finite_measure_vector_norm_sq μ hμ] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_probability_frame_energy_le  (hmass : ∑ x, μ x = 1)
    (ψ : I → X → ℂ) (hunit : ∀ i x, μ x ≠ 0 → ‖ψ i x‖ = 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hoff : ∀ i j, i ≠ j →
      ‖∑ x, (μ x : ℂ) * (starRingEnd ℂ) (ψ i x) * ψ j x‖ ≤ ε) (f : X → ℂ) :
    (∑ x, μ x * ‖finiteMeasureFrameAction μ ψ f x‖ ^ 2) ≤
      (1 + (Fintype.card I - 1 : ℕ) * ε) ^ 2 * ∑ x, μ x * ‖f x‖ ^ 2 := by
  apply finite_measure_frame_energy_le μ hμ ψ hε _ hoff f
  intro i
  calc
    _ = ∑ x, μ x := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : μ x = 0
      · simp [hx]
      · rw [hunit i x hx, one_pow, mul_one]
    _ ≤ 1 := hmass.le
end
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteCellMass {X D : Type*} [Fintype X] [DecidableEq D]
    (μ : X → ℝ) (cell : X → D) (d : D) : ℝ :=
  ∑ x, if cell x = d then μ x else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteCellLaw {X D : Type*} [Fintype X] [DecidableEq D]
    (μ : X → ℝ) (cell : X → D) (d : D) (x : X) : ℝ :=
  if cell x = d then μ x / finiteCellMass μ cell d else 0
section
variable
  {X D : Type*}
  [sharedInstance1 : Fintype X]
  [sharedInstance2 : DecidableEq D]
  (μ : X → ℝ)
include X D sharedInstance1 sharedInstance2 μ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_cell_mass_nonneg  (hμ : ∀ x, 0 ≤ μ x) (cell : X → D) (d : D) :
    0 ≤ finiteCellMass μ cell d := by
  apply Finset.sum_nonneg
  intro x _
  split_ifs
  · exact hμ x
  · exact le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_cell_law_nonneg  (hμ : ∀ x, 0 ≤ μ x) (cell : X → D) (d : D) (x : X) :
    0 ≤ finiteCellLaw μ cell d x := by
  unfold finiteCellLaw
  split_ifs
  · exact div_nonneg (hμ x) (finite_cell_mass_nonneg μ hμ cell d)
  · exact le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_cell_law_mass  (cell : X → D) (d : D) (hd : finiteCellMass μ cell d ≠ 0) :
    (∑ x, finiteCellLaw μ cell d x) = 1 := by
  calc
    _ = (∑ x, if cell x = d then μ x else 0) / finiteCellMass μ cell d := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x _
      unfold finiteCellLaw
      split_ifs <;> simp
    _ = 1 := div_self hd
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_cell_expectation_scale  (cell : X → D) (d : D) (hd : finiteCellMass μ cell d ≠ 0)
    (F : X → ℝ) :
    finiteCellMass μ cell d * (∑ x, finiteCellLaw μ cell d x * F x) =
      ∑ x, if cell x = d then μ x * F x else 0 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  unfold finiteCellLaw
  by_cases hx : cell x = d
  · simp only [if_pos hx]
    field_simp
  · simp only [if_neg hx, mul_zero, zero_mul]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteCellFrameAction {X D I : Type*} [Fintype X] [Fintype I]
    [DecidableEq D] (μ : X → ℝ) (cell : X → D) (kept : Finset D)
    (ψ : I → X → ℂ) (f : X → ℂ) (x : X) : ℂ :=
  if cell x ∈ kept then finiteMeasureFrameAction (finiteCellLaw μ cell (cell x)) ψ f x else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_cell_frame_energy_partition {X D I : Type*} [Fintype X] [Fintype I]
    [DecidableEq D] (μ : X → ℝ) (cell : X → D) (kept : Finset D)
    (ψ : I → X → ℂ) (f : X → ℂ) :
    (∑ x, μ x * ‖finiteCellFrameAction μ cell kept ψ f x‖ ^ 2) =
      ∑ d ∈ kept, ∑ x, if cell x = d then
        μ x * ‖finiteMeasureFrameAction (finiteCellLaw μ cell d) ψ f x‖ ^ 2 else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  unfold finiteCellFrameAction
  by_cases hx : cell x ∈ kept
  · rw [if_pos hx, Finset.sum_eq_single (cell x)]
    · simp
    · intro d _ hd
      simp [Ne.symm hd]
    · exact fun h => (h hx).elim
  · rw [if_neg hx]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro d hd
    have he : cell x ≠ d := by intro he; exact hx (he ▸ hd)
    simp [he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_cell_frame_energy_le {X D I : Type*} [Fintype X] [Fintype I]
    [DecidableEq D] (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (cell : X → D) (kept : Finset D)
    (hkept : ∀ d ∈ kept, 0 < finiteCellMass μ cell d)
    (ψ : I → X → ℂ) (hunit : ∀ i x, μ x ≠ 0 → ‖ψ i x‖ = 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hoff : ∀ d ∈ kept, ∀ i j, i ≠ j →
      ‖∑ x, (finiteCellLaw μ cell d x : ℂ) * (starRingEnd ℂ) (ψ i x) * ψ j x‖ ≤ ε)
    (f : X → ℂ) :
    (∑ x, μ x * ‖finiteCellFrameAction μ cell kept ψ f x‖ ^ 2) ≤
      (1 + (Fintype.card I - 1 : ℕ) * ε) ^ 2 * ∑ x, μ x * ‖f x‖ ^ 2 := by
  let B : ℝ := (1 + (Fintype.card I - 1 : ℕ) * ε) ^ 2
  have hB : 0 ≤ B := sq_nonneg _
  have hlocal (d : D) (hd : d ∈ kept) :
      (∑ x, if cell x = d then μ x * ‖finiteMeasureFrameAction (finiteCellLaw μ cell d) ψ f x‖ ^ 2 else 0) ≤
      B * ∑ x, if cell x = d then μ x * ‖f x‖ ^ 2 else 0 := by
    have hn : finiteCellMass μ cell d ≠ 0 := (hkept d hd).ne'
    have hc := finite_probability_frame_energy_le (finiteCellLaw μ cell d)
      (finite_cell_law_nonneg μ hμ cell d) (finite_cell_law_mass μ cell d hn) ψ
      (fun i x hx => hunit i x (by
        intro hz
        simp [finiteCellLaw, hz] at hx)) hε (hoff d hd) f
    have hm := mul_le_mul_of_nonneg_left hc (hkept d hd).le
    rw [finite_cell_expectation_scale μ cell d hn] at hm
    calc
      _ ≤ finiteCellMass μ cell d * (B * ∑ x, finiteCellLaw μ cell d x * ‖f x‖ ^ 2) := hm
      _ = B * (finiteCellMass μ cell d * ∑ x, finiteCellLaw μ cell d x * ‖f x‖ ^ 2) := by ring
      _ = _ := by rw [finite_cell_expectation_scale μ cell d hn]
  rw [finite_cell_frame_energy_partition]
  calc
    _ ≤ ∑ d ∈ kept, B * ∑ x, if cell x = d then μ x * ‖f x‖ ^ 2 else 0 :=
      Finset.sum_le_sum hlocal
    _ = B * ∑ x, ∑ d ∈ kept, if cell x = d then μ x * ‖f x‖ ^ 2 else 0 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ B * ∑ x, μ x * ‖f x‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hB
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : cell x ∈ kept
      · simp [Finset.sum_ite_eq, hx]
      · simp [Finset.sum_ite_eq, hx, mul_nonneg (hμ x) (sq_nonneg _)]
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteCellFrameKernel {X D I : Type*} [Fintype X] [Fintype I]
    [DecidableEq D] (μ : X → ℝ) (cell : X → D) (kept : Finset D)
    (ψ : I → X → ℂ) (x y : X) : ℂ :=
  if cell x = cell y ∧ cell x ∈ kept then
    ((1 / finiteCellMass μ cell (cell x) : ℝ) : ℂ) * finiteMeasureFrameKernel ψ x y else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_cell_kernel_action {X D I : Type*} [Fintype X] [Fintype I]
    [DecidableEq D] (μ : X → ℝ) (cell : X → D) (kept : Finset D)
    (ψ : I → X → ℂ) (f : X → ℂ) (x : X) :
    (∑ y, (μ y : ℂ) * finiteCellFrameKernel μ cell kept ψ x y * f y) =
      finiteCellFrameAction μ cell kept ψ f x := by
  unfold finiteCellFrameAction
  by_cases hx : cell x ∈ kept
  · rw [if_pos hx]
    unfold finiteMeasureFrameAction
    apply Finset.sum_congr rfl
    intro y _
    by_cases hxy : cell x = cell y
    · simp only [finiteCellFrameKernel, if_pos (And.intro hxy hx),
        finiteCellLaw, if_pos hxy.symm]
      push_cast
      ring
    · simp only [finiteCellFrameKernel, hxy, false_and, if_false,
        finiteCellLaw, if_neg (Ne.symm hxy), Complex.ofReal_zero, mul_zero, zero_mul]
  · rw [if_neg hx]
    apply Finset.sum_eq_zero
    intro y _
    simp [finiteCellFrameKernel, hx]
section
variable
  {X D I : Type*}
  [sharedInstance1 : Fintype X]
  [sharedInstance2 : Fintype I]
  [sharedInstance3 : DecidableEq D]
  (μ : X → ℝ)
  (hμ : ∀ x, 0 ≤ μ x)
  (cell : X → D)
  (kept : Finset D)
  (hkept : ∀ d ∈ kept, 0 < finiteCellMass μ cell d)
  (ψ : I → X → ℂ)
  (hunit : ∀ i x, μ x ≠ 0 → ‖ψ i x‖ = 1)
  {ε : ℝ}
  (hε : 0 ≤ ε)
include X D I sharedInstance1 sharedInstance2 sharedInstance3 μ hμ cell kept hkept ψ hunit ε hε
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_cell_kernel_energy_le
    (hoff : ∀ d ∈ kept, ∀ i j, i ≠ j →
      ‖∑ x, (finiteCellLaw μ cell d x : ℂ) * (starRingEnd ℂ) (ψ i x) * ψ j x‖ ≤ ε)
    (f : X → ℂ) :
    (∑ x, μ x * ‖∑ y, (μ y : ℂ) * finiteCellFrameKernel μ cell kept ψ x y * f y‖ ^ 2) ≤
      (1 + (Fintype.card I - 1 : ℕ) * ε) ^ 2 * ∑ x, μ x * ‖f x‖ ^ 2 := by
  simp only [finite_cell_kernel_action]
  exact finite_cell_frame_energy_le μ hμ cell kept hkept ψ hunit hε hoff f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_cell_kernel_energy_le_four  (hsmall : (Fintype.card I - 1 : ℕ) * ε ≤ 1)
    (hoff : ∀ d ∈ kept, ∀ i j, i ≠ j →
      ‖∑ x, (finiteCellLaw μ cell d x : ℂ) * (starRingEnd ℂ) (ψ i x) * ψ j x‖ ≤ ε)
    (f : X → ℂ) :
    (∑ x, μ x * ‖∑ y, (μ y : ℂ) * finiteCellFrameKernel μ cell kept ψ x y * f y‖ ^ 2) ≤
      4 * ∑ x, μ x * ‖f x‖ ^ 2 := by
  have hb : (1 + (Fintype.card I - 1 : ℕ) * ε) ^ 2 ≤ 4 := by
    have hnonneg : 0 ≤ (Fintype.card I - 1 : ℕ) * ε := by positivity
    nlinarith
  exact (finite_cell_kernel_energy_le μ hμ cell kept hkept ψ hunit hε hoff f).trans
    (mul_le_mul_of_nonneg_right hb (Finset.sum_nonneg (fun x _ => mul_nonneg (hμ x) (sq_nonneg _))))
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_measure_frame_kernel_norm_le {X I : Type*} [Fintype I]
    (ψ : I → X → ℂ) (hψ : ∀ i x, ‖ψ i x‖ ≤ 1) (x y : X) :
    ‖finiteMeasureFrameKernel ψ x y‖ ≤ Fintype.card I := by
  calc
    _ ≤ ∑ i, ‖ψ i x * (starRingEnd ℂ) (ψ i y)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : I, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_one₀ (hψ i x) (norm_nonneg _) (hψ i y)
    _ = _ := by simp
section
variable
  {X D I : Type*}
  [sharedInstance1 : Fintype X]
  [sharedInstance2 : Fintype I]
  [sharedInstance3 : DecidableEq D]
  (μ : X → ℝ)
include X D I sharedInstance1 sharedInstance2 sharedInstance3 μ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_cell_kernel_norm_le  (cell : X → D) (kept : Finset D)
    (ψ : I → X → ℂ) (hψ : ∀ i x, ‖ψ i x‖ ≤ 1)
    {ξ : ℝ} (hξ : 0 < ξ) (hkept : ∀ d ∈ kept, ξ ≤ finiteCellMass μ cell d) (x y : X) :
    ‖finiteCellFrameKernel μ cell kept ψ x y‖ ≤ (Fintype.card I : ℝ) / ξ := by
  unfold finiteCellFrameKernel
  split_ifs with h
  · have hpos := lt_of_lt_of_le hξ (hkept _ h.2)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hpos)]
    calc
      _ ≤ (1 / finiteCellMass μ cell (cell x)) * Fintype.card I :=
        mul_le_mul_of_nonneg_left (finite_measure_frame_kernel_norm_le ψ hψ x y) (by positivity)
      _ = (Fintype.card I : ℝ) / finiteCellMass μ cell (cell x) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hξ (hkept _ h.2)
  · simp only [norm_zero]
    positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_cell_kernel_conj  (cell : X → D) (kept : Finset D)
    (ψ : I → X → ℂ) (x y : X) :
    (starRingEnd ℂ) (finiteCellFrameKernel μ cell kept ψ x y) =
      finiteCellFrameKernel μ cell kept ψ y x := by
  by_cases h : cell x = cell y
  · unfold finiteCellFrameKernel
    rw [h]
    by_cases hy : cell y ∈ kept
    · simp only [eq_self, true_and, if_pos hy, map_mul, Complex.conj_ofReal]
      congr 1
      unfold finiteMeasureFrameKernel
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [map_mul, Complex.conj_conj]
      ring
    · simp only [eq_self, true_and, if_neg hy, map_zero]
  · simp only [finiteCellFrameKernel, h, Ne.symm h, false_and, if_false, map_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_cell_kernel_abs_row_le  (hμ : ∀ x, 0 ≤ μ x) (cell : X → D) (kept : Finset D)
    (hkept : ∀ d ∈ kept, 0 < finiteCellMass μ cell d)
    (ψ : I → X → ℂ) (hψ : ∀ i x, ‖ψ i x‖ ≤ 1) (x : X) :
    (∑ y, μ y * ‖finiteCellFrameKernel μ cell kept ψ x y‖) ≤ Fintype.card I := by
  by_cases hx : cell x ∈ kept
  · have hpos := hkept _ hx
    have he (y : X) : μ y * ‖finiteCellFrameKernel μ cell kept ψ x y‖ =
        finiteCellLaw μ cell (cell x) y * ‖finiteMeasureFrameKernel ψ x y‖ := by
      by_cases hxy : cell x = cell y
      · simp only [finiteCellFrameKernel, if_pos (And.intro hxy hx), finiteCellLaw,
          if_pos hxy.symm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (one_div_pos.mpr hpos)]
        ring
      · simp only [finiteCellFrameKernel, hxy, false_and, if_false, finiteCellLaw,
          if_neg (Ne.symm hxy), norm_zero, mul_zero, zero_mul]
    simp_rw [he]
    calc
      _ ≤ ∑ y, finiteCellLaw μ cell (cell x) y * (Fintype.card I : ℝ) :=
        Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left
          (finite_measure_frame_kernel_norm_le ψ hψ x y) (finite_cell_law_nonneg μ hμ cell _ y))
      _ = Fintype.card I := by
        rw [← Finset.sum_mul, finite_cell_law_mass μ cell _ hpos.ne', one_mul]
  · simp [finiteCellFrameKernel, hx]
end
end
section
open scoped BigOperators Classical
section
variable
  {X D I : Type*}
  [sharedInstance1 : Fintype X]
  [sharedInstance2 : DecidableEq D]
  (μ : X → ℝ)
  (cell : X → D)
  (d : D)
  (ψ : I → X → ℂ)
  (i j : I)
include X D I sharedInstance1 sharedInstance2 μ cell d ψ i j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_cell_gram_scale  :
    (∑ x, (finiteCellLaw μ cell d x : ℂ) * (starRingEnd ℂ) (ψ i x) * ψ j x) =
      ((1 / finiteCellMass μ cell d : ℝ) : ℂ) *
        ∑ x, if cell x = d then (μ x : ℂ) * (starRingEnd ℂ) (ψ i x) * ψ j x else 0 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : cell x = d
  · simp only [finiteCellLaw, if_pos hx]
    push_cast
    ring
  · simp only [finiteCellLaw, if_neg hx, Complex.ofReal_zero, zero_mul, mul_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_cell_gram_norm_le
    {δ ξ : ℝ} (hδ : 0 ≤ δ) (hξ : 0 < ξ) (hd : ξ ≤ finiteCellMass μ cell d)
    (hraw : ‖∑ x, if cell x = d then (μ x : ℂ) * (starRingEnd ℂ) (ψ i x) * ψ j x else 0‖ ≤ δ) :
    ‖∑ x, (finiteCellLaw μ cell d x : ℂ) * (starRingEnd ℂ) (ψ i x) * ψ j x‖ ≤ δ / ξ := by
  have hpos : 0 < finiteCellMass μ cell d := hξ.trans_le hd
  rw [finite_cell_gram_scale, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hpos)]
  calc
    _ ≤ (1 / finiteCellMass μ cell d) * δ := mul_le_mul_of_nonneg_left hraw (by positivity)
    _ = δ / finiteCellMass μ cell d := by ring
    _ ≤ δ / ξ := div_le_div_of_nonneg_left hδ hξ hd
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_cell_kernel_energy_of_raw_gram {X D I : Type*} [Fintype X] [Fintype I]
    [DecidableEq D] (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (cell : X → D) (kept : Finset D)
    {δ ξ : ℝ} (hδ : 0 ≤ δ) (hξ : 0 < ξ)
    (hkept : ∀ d ∈ kept, ξ ≤ finiteCellMass μ cell d)
    (ψ : I → X → ℂ) (hunit : ∀ i x, μ x ≠ 0 → ‖ψ i x‖ = 1)
    (hsmall : (Fintype.card I - 1 : ℕ) * (δ / ξ) ≤ 1)
    (hraw : ∀ d ∈ kept, ∀ i j, i ≠ j →
      ‖∑ x, if cell x = d then (μ x : ℂ) * (starRingEnd ℂ) (ψ i x) * ψ j x else 0‖ ≤ δ)
    (f : X → ℂ) :
    (∑ x, μ x * ‖∑ y, (μ y : ℂ) * finiteCellFrameKernel μ cell kept ψ x y * f y‖ ^ 2) ≤
      4 * ∑ x, μ x * ‖f x‖ ^ 2 := by
  apply finite_cell_kernel_energy_le_four μ hμ cell kept
    (fun d hd => hξ.trans_le (hkept d hd)) ψ hunit (div_nonneg hδ hξ.le) hsmall _ f
  intro d hd i j hij
  exact finite_cell_gram_norm_le μ cell d ψ i j hδ hξ (hkept d hd) (hraw d hd i j hij)
end
section
open Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tendsto_rpow_div_rpow {a b : ℝ} (hab : a < b) :
    Tendsto (fun y : ℝ => y ^ a / y ^ b) atTop (𝓝 0) := by
  refine (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  rw [neg_sub, Real.rpow_sub hy]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_mul_rpow_add_le_mul_rpow {a b c : ℝ}
    (hb : 0 < b) (hab : a < b) (hc : 0 < c) (D k : ℝ) :
    ∀ᶠ y : ℝ in atTop, D * y ^ a + k ≤ c * y ^ b := by
  have hlim : Tendsto (fun y : ℝ => (D * y ^ a + k) / y ^ b) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_div_rpow hab).const_mul D).add
      ((tendsto_rpow_atTop hb).const_div_atTop k)
    have heq : (fun y : ℝ => (D * y ^ a + k) / y ^ b) =
        (fun y : ℝ => D * (y ^ a / y ^ b) + k / y ^ b) := by
      funext y
      ring
    rw [heq]
    simpa only [mul_zero, zero_add] using h
  filter_upwards [hlim.eventually_le_const hc, eventually_gt_atTop (0 : ℝ)] with y hy hy0
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hy0 b)).mp hy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_fourier_sampling_gap {d r η K : ℝ}
    (hd : 0 ≤ d) (hr : 0 ≤ r) (hgap : 2 * d + 2 * r < η) :
    ∀ᶠ y : ℝ in atTop, ∀ R : ℝ, 0 < R → R ≤ K * y ^ r →
      y ^ d + Real.log 4 ≤ y ^ η / (200 * y ^ d * R ^ 2) := by
  have hη : 0 < η := by linarith
  have hlim := eventually_mul_rpow_add_le_mul_rpow hη hgap
    (show (0 : ℝ) < 1 by norm_num) (200 * (1 + Real.log 4) * K ^ 2) 0
  filter_upwards [hlim, eventually_ge_atTop (1 : ℝ)] with y hy hy1
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  have hyd : 1 ≤ y ^ d := Real.one_le_rpow hy1 hd
  have hyr : 0 < y ^ r := Real.rpow_pos_of_pos hy0 r
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hadd : y ^ d + Real.log 4 ≤ (1 + Real.log 4) * y ^ d := by
    nlinarith [mul_le_mul_of_nonneg_left hyd hlog]
  intro R hR hbound
  apply (le_div_iff₀ (by positivity : 0 < 200 * y ^ d * R ^ 2)).mpr
  calc
    (y ^ d + Real.log 4) * (200 * y ^ d * R ^ 2) ≤
        ((1 + Real.log 4) * y ^ d) * (200 * y ^ d * (K * y ^ r) ^ 2) := by
      gcongr
    _ = (200 * (1 + Real.log 4) * K ^ 2) * y ^ (2 * d + 2 * r) := by
      rw [Real.rpow_add hy0]
      have heqd : y ^ (2 * d) = (y ^ d) ^ (2 : ℕ) := by
        rw [mul_comm (2 : ℝ) d, Real.rpow_mul hy0.le]
        exact Real.rpow_natCast _ 2
      have heqr : y ^ (2 * r) = (y ^ r) ^ (2 : ℕ) := by
        rw [mul_comm (2 : ℝ) r, Real.rpow_mul hy0.le]
        exact Real.rpow_natCast _ 2
      rw [heqd, heqr]
      ring
    _ ≤ y ^ η := by simpa only [add_zero, one_mul] using hy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_chernoff_sampling_gap {d η ν : ℝ}
    (hη : 0 < η) (hdη : d < η) (hν : 0 < ν) :
    ∀ᶠ y : ℝ in atTop, y ^ d + Real.log 8 ≤ ν ^ 2 * y ^ η / 4 := by
  have hlim := eventually_mul_rpow_add_le_mul_rpow hη hdη
    (show 0 < ν ^ 2 / 4 by positivity) 1 (Real.log 8)
  filter_upwards [hlim] with y hy
  simpa only [one_mul, div_mul_eq_mul_div] using hy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_const_le_mul_rpow {η c : ℝ} (hη : 0 < η) (hc : 0 < c) (m : ℝ) :
    ∀ᶠ y : ℝ in atTop, m ≤ c * y ^ η := by
  filter_upwards [(tendsto_rpow_atTop hη).eventually_ge_atTop (m / c)] with y hy
  simpa only [mul_comm c] using (div_le_iff₀ hc).mp hy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_finite_sampling_feasible {d r η σ ν K : ℝ}
    (hd : 0 ≤ d) (hr : 0 ≤ r) (hgap : 2 * d + 2 * r < η)
    (hησ : η < 1 - σ) (hν0 : 0 < ν) (hν1 : ν < 1) :
    ∀ᶠ y : ℝ in atTop,
      (∀ R : ℝ, 0 < R → R ≤ K * y ^ r →
        y ^ d + Real.log 4 ≤ y ^ η / (200 * y ^ d * R ^ 2)) ∧
      y ^ d + Real.log 8 ≤ ν ^ 2 * y ^ η / 4 ∧
      4 * y ^ η ≤ y ^ (1 - σ) ∧
      2 ≤ (1 - ν) * y ^ η := by
  have hη : 0 < η := by linarith
  have hdη : d < η := by linarith
  have hσ : 0 < 1 - σ := lt_trans hη hησ
  have hsupply := eventually_mul_rpow_add_le_mul_rpow hσ hησ
    (show (0 : ℝ) < 1 by norm_num) 4 0
  filter_upwards [eventually_fourier_sampling_gap hd hr hgap (K := K),
    eventually_chernoff_sampling_gap hη hdη hν0, hsupply,
    eventually_const_le_mul_rpow hη (sub_pos.mpr hν1) 2] with y hF hC hS hm
  exact ⟨hF, hC, by simpa only [add_zero, one_mul] using hS, hm⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tendsto_rpow_div_rpow_log {d η : ℝ} (hdη : d < η) :
    Tendsto (fun y : ℝ => y ^ d / (y ^ η * Real.log y)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_div_rpow hdη).div_atTop Real.tendsto_log_atTop
  simpa only [div_div] using h
end
section
open Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem log_lower_of_bernoulli_count {C H ρ : ℝ} {k : ℕ}
    (hH : 0 < H) (hρ : 0 < ρ) (hcount : 1 / (2 * H) / ρ ^ k ≤ C) :
    (k : ℝ) * Real.log (1 / ρ) - Real.log (2 * H) ≤ Real.log C := by
  have hbase : 0 < 1 / (2 * H) := by positivity
  have hlog := Real.log_le_log (div_pos hbase (pow_pos hρ k)) hcount
  rw [Real.log_div hbase.ne' (pow_ne_zero k hρ.ne'),
    Real.log_div one_ne_zero (by positivity : 2 * H ≠ 0), Real.log_one,
    Real.log_pow] at hlog
  rw [Real.log_div one_ne_zero hρ.ne', Real.log_one]
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventual_power_lower_of_entropy_limits
    (C X H ρ t l : ℝ → ℝ) (k : ℝ → ℕ) {a κ d b : ℝ}
    (hpos : ∀ᶠ y in atTop, 0 < X y ∧ 0 < H y ∧ 0 < ρ y ∧ 0 < t y ∧ 0 < l y)
    (hcount : ∀ᶠ y in atTop, 1 / (2 * H y) / ρ y ^ k y ≤ C y)
    (hprob : ∀ᶠ y in atTop, a * l y ≤ Real.log (1 / ρ y))
    (hk : Tendsto (fun y => (k y : ℝ) / t y) atTop (𝓝 κ))
    (hgroup : Tendsto (fun y => Real.log (2 * H y) / (t y * l y)) atTop (𝓝 0))
    (hsize : Tendsto (fun y => Real.log (X y) / (t y * l y)) atTop (𝓝 d))
    (hmargin : b * d < κ * a) :
    ∀ᶠ y in atTop, X y ^ b ≤ C y := by
  have hentropy := ((hk.mul_const a).sub hgroup).sub (hsize.const_mul b)
  have hpositive : 0 < κ * a - 0 - b * d := by linarith
  have hev := hentropy.eventually_const_lt hpositive
  filter_upwards [hpos, hcount, hprob, hev] with y hy hCy hρy he
  obtain ⟨hX, hH, hρ, ht, hl⟩ := hy
  have hC : 0 < C y := lt_of_lt_of_le (by positivity) hCy
  have hlog := log_lower_of_bernoulli_count hH hρ hCy
  have hprob' := mul_le_mul_of_nonneg_left hρy (Nat.cast_nonneg (k y))
  have heq :
      ((k y : ℝ) * (a * l y) - Real.log (2 * H y) - b * Real.log (X y)) /
          (t y * l y) =
        (k y : ℝ) / t y * a - Real.log (2 * H y) / (t y * l y) -
          b * (Real.log (X y) / (t y * l y)) := by
    field_simp
  have hnum : 0 < (k y : ℝ) * (a * l y) - Real.log (2 * H y) - b * Real.log (X y) := by
    apply (div_pos_iff_of_pos_right (mul_pos ht hl)).mp
    rw [heq]
    exact he
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hX b) hC).mp
  rw [Real.log_rpow hX]
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tendsto_log_carmichaelSizeParameter_normalized (η ν : ℝ) :
    Tendsto (fun y => Real.log (carmichaelSizeParameter η ν y) /
      (y ^ η * Real.log y)) atTop (𝓝 (1 + ν)) := by
  have hlog : Tendsto (fun y : ℝ => Real.log 5 / Real.log y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hlim := (hlog.add_const 1).const_mul (1 + ν)
  simp only [zero_add, mul_one] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
  have hy0 : 0 < y := by linarith
  have hp : 0 < y ^ η := Real.rpow_pos_of_pos hy0 η
  have hl : 0 < Real.log y := Real.log_pos hy
  unfold carmichaelSizeParameter
  rw [Real.log_rpow (by positivity : 0 < 5 * y),
    Real.log_mul (by norm_num : (5 : ℝ) ≠ 0) hy0.ne']
  field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tendsto_floor_subset_size_ratio {η ν : ℝ} (hη : 0 < η) (hν : ν ≤ 1) :
    Tendsto (fun y : ℝ => (⌊(1 - ν) * y ^ η⌋₊ : ℝ) / y ^ η)
      atTop (𝓝 (1 - ν)) :=
  (tendsto_nat_floor_mul_div_atTop (sub_nonneg.mpr hν)).comp (tendsto_rpow_atTop hη)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem log_reciprocal_sampling_lower {y η σ n : ℝ} (hy : 0 < y)
    (hn : y ^ (1 - σ) ≤ n) :
    (1 - η - σ) * Real.log y ≤ Real.log (1 / (y ^ η / n)) := by
  have hnpos : 0 < n := lt_of_lt_of_le (Real.rpow_pos_of_pos hy _) hn
  have htpos : 0 < y ^ η := Real.rpow_pos_of_pos hy _
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hy _) hn
  rw [Real.log_rpow hy] at hlog
  rw [Real.log_div one_ne_zero (div_ne_zero htpos.ne' hnpos.ne'), Real.log_one,
    Real.log_div htpos.ne' hnpos.ne', Real.log_rpow hy]
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tendsto_log_two_mul_normalized {η : ℝ} (hη : 0 < η) (H : ℝ → ℝ)
    (hH : ∀ᶠ y in atTop, 0 < H y)
    (hgroup : Tendsto (fun y => Real.log (H y) / (y ^ η * Real.log y)) atTop (𝓝 0)) :
    Tendsto (fun y => Real.log (2 * H y) / (y ^ η * Real.log y)) atTop (𝓝 0) := by
  have hscale : Tendsto (fun y : ℝ => y ^ η * Real.log y) atTop atTop :=
    (tendsto_rpow_atTop hη).atTop_mul_atTop₀ Real.tendsto_log_atTop
  have hc : Tendsto (fun y : ℝ => Real.log 2 / (y ^ η * Real.log y)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hscale
  have hlim := hc.add hgroup
  simp only [add_zero] at hlim
  apply hlim.congr'
  filter_upwards [hH] with y hy
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hy.ne', add_div]
section
variable
  {η ν σ ε : ℝ}
  (hη : 0 < η)
  (hν0 : 0 ≤ ν)
  (hν1 : ν ≤ 1)
  (hmargin : 1 - ε < ((1 - ν) / (1 + ν)) * (1 - η - σ))
include η ν σ ε hη hν0 hν1 hmargin
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventual_carmichael_power_lower_of_entropy
    (n H : ℝ → ℝ) (hH : ∀ᶠ y in atTop, 0 < H y)
    (hn : ∀ᶠ y in atTop, y ^ (1 - σ) ≤ n y)
    (hgroup : Tendsto (fun y => Real.log (H y) / (y ^ η * Real.log y)) atTop (𝓝 0))
    (hcount : ∀ᶠ y in atTop,
      1 / (2 * H y) / (y ^ η / n y) ^ ⌊(1 - ν) * y ^ η⌋₊ ≤
        Erdos1057.carmichaelCounting (carmichaelSizeParameter η ν y)) :
    ∀ᶠ x in atTop, x ^ (1 - ε) ≤ Erdos1057.carmichaelCounting x := by
  apply eventually_of_carmichaelSizeParameter hη.le hν0
  have hpos : ∀ᶠ y : ℝ in atTop,
      0 < carmichaelSizeParameter η ν y ∧ 0 < H y ∧
      0 < y ^ η / n y ∧ 0 < y ^ η ∧ 0 < Real.log y := by
    filter_upwards [hH, hn, eventually_gt_atTop (1 : ℝ)] with y hHy hny hy
    have hy0 : 0 < y := by linarith
    have hnpos : 0 < n y := lt_of_lt_of_le (Real.rpow_pos_of_pos hy0 _) hny
    have htpos : 0 < y ^ η := Real.rpow_pos_of_pos hy0 _
    exact ⟨Real.rpow_pos_of_pos (by positivity) _, hHy, div_pos htpos hnpos,
      htpos, Real.log_pos hy⟩
  have hprob : ∀ᶠ y : ℝ in atTop,
      (1 - η - σ) * Real.log y ≤ Real.log (1 / (y ^ η / n y)) := by
    filter_upwards [hn, eventually_gt_atTop (0 : ℝ)] with y hny hy
    exact log_reciprocal_sampling_lower hy hny
  have hmargin' : (1 - ε) * (1 + ν) < (1 - ν) * (1 - η - σ) := by
    rw [div_mul_eq_mul_div] at hmargin
    exact (lt_div_iff₀ (by linarith : 0 < 1 + ν)).mp hmargin
  exact eventual_power_lower_of_entropy_limits
    (fun y => Erdos1057.carmichaelCounting (carmichaelSizeParameter η ν y))
    (carmichaelSizeParameter η ν) H (fun y => y ^ η / n y)
    (fun y => y ^ η) Real.log (fun y => ⌊(1 - ν) * y ^ η⌋₊)
    hpos hcount hprob (tendsto_floor_subset_size_ratio hη hν1)
    (tendsto_log_two_mul_normalized hη H hH hgroup)
    (tendsto_log_carmichaelSizeParameter_normalized η ν) hmargin'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventual_carmichael_power_lower_of_exp_entropy
    (n U : ℝ → ℝ) (hn : ∀ᶠ y in atTop, y ^ (1 - σ) ≤ n y)
    (hgroup : Tendsto (fun y => U y / (y ^ η * Real.log y)) atTop (𝓝 0))
    (hcount : ∀ᶠ y in atTop,
      Real.exp (-U y) / 2 * (n y / y ^ η) ^ ⌊(1 - ν) * y ^ η⌋₊ ≤
        Erdos1057.carmichaelCounting (carmichaelSizeParameter η ν y)) :
    ∀ᶠ x in atTop, x ^ (1 - ε) ≤ Erdos1057.carmichaelCounting x := by
  apply eventual_carmichael_power_lower_of_entropy hη hν0 hν1 hmargin n
    (fun y => Real.exp (U y)) (Eventually.of_forall (fun y => Real.exp_pos _)) hn
  · simpa only [Real.log_exp] using hgroup
  · filter_upwards [hcount] with y hy
    convert hy using 1
    rw [Real.exp_neg]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring_nf
    simp only [inv_inv]
    ring
end
end
section
end
section
end
section
end
section
open Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ambientPrimes (y : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊5 * y⌋₊).filter fun p => p.Prime ∧ 2 * y < (p : ℝ)
end
section
open Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_mul_rpow_log_five_mul_le_rpow (δ : ℝ) {σ : ℝ}
    (hσ : 0 < σ) (d : ℝ) :
    ∀ᶠ y : ℝ in atTop, d * y ^ δ * Real.log (5 * y) ≤ y ^ (δ + σ) := by
  filter_upwards [eventually_mul_rpow_log_add_le_rpow (a := 0) (b := σ)
    (c := 1) hσ hσ zero_lt_one d (d * Real.log 5), eventually_gt_atTop (0 : ℝ)]
    with y h hy
  have hlog : d * Real.log (5 * y) ≤ y ^ σ := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hy)]
    simp only [Real.rpow_zero, mul_one, one_mul] at h
    nlinarith
  calc
    d * y ^ δ * Real.log (5 * y) = y ^ δ * (d * Real.log (5 * y)) := by ring
    _ ≤ y ^ δ * y ^ σ := mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hy.le _)
    _ = y ^ (δ + σ) := (Real.rpow_add hy δ σ).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_log_natLog_le_rpow (δ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ y : ℝ in atTop, ∀ q : ℕ,
      Real.log (q : ℝ) ≤ y ^ δ * Real.log (5 * y) →
      Real.log (q : ℝ) ≤ y ^ (δ + σ) ∧
      (Nat.log 2 q : ℝ) ≤ y ^ (δ + σ) := by
  filter_upwards [eventually_mul_rpow_log_five_mul_le_rpow δ hσ 1,
    eventually_mul_rpow_log_five_mul_le_rpow δ hσ (1 / Real.log 2)] with y hreal hbase
  intro q hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨hlog.trans (by simpa only [one_mul] using hreal), ?_⟩
  calc
    (Nat.log 2 q : ℝ) ≤ Real.logb 2 (q : ℝ) := by
      simpa using Real.natLog_le_logb q 2
    _ = Real.log (q : ℝ) / Real.log 2 := rfl
    _ ≤ (y ^ δ * Real.log (5 * y)) / Real.log 2 :=
      div_le_div_of_nonneg_right hlog hlog2.le
    _ = (1 / Real.log 2) * y ^ δ * Real.log (5 * y) := by ring
    _ ≤ y ^ (δ + σ) := hbase
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem log_card_zmod_units_le {L : ℕ} (hL : 0 < L) :
    Real.log (Nat.card (ZMod L)ˣ : ℝ) ≤ Real.log (L : ℝ) := by
  let : NeZero L := ⟨ne_of_gt hL⟩
  apply Real.log_le_log
  · exact_mod_cast (Nat.card_pos (α := (ZMod L)ˣ))
  · exact_mod_cast card_zmod_units_le hL
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_unitGroup_log_natLog_le_rpow (δ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ y : ℝ in atTop, ∀ L : ℕ, 0 < L →
      Real.log (L : ℝ) ≤ y ^ δ * Real.log (5 * y) →
      Real.log (Nat.card (ZMod L)ˣ : ℝ) ≤ y ^ (δ + σ) ∧
      (Nat.log 2 (Nat.card (ZMod L)ˣ) : ℝ) ≤ y ^ (δ + σ) := by
  filter_upwards [eventually_log_natLog_le_rpow δ hσ] with y hy
  intro L hL hlog
  exact hy _ ((log_card_zmod_units_le hL).trans hlog)
end
section
open Filter
open scoped Topology
end
section
open Filter
end
section
open Filter Set
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carmichaelCounting_nonneg (x : ℝ) :
    0 ≤ Erdos1057.carmichaelCounting x := by
  unfold Erdos1057.carmichaelCounting
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carmichaelCounting_le {x : ℝ} (hx : 0 ≤ x) :
    Erdos1057.carmichaelCounting x ≤ x := by
  have hsub : {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x} ⊆
      Set.Icc 1 ⌊x⌋₊ := by
    intro n hn
    refine ⟨?_, (Nat.le_floor_iff hx).2 hn.2⟩
    have hn' := hn.1 1 (by omega) (Nat.coprime_one_right n)
    exact Nat.le_of_lt hn'.2.2
  have hcard := Set.ncard_le_ncard hsub (Set.finite_Icc 1 ⌊x⌋₊)
  simp only [Set.ncard_Icc_nat, Nat.add_sub_cancel] at hcard
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le hx)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem log_ratio_le_one {x : ℝ} (hx : 1 < x) :
    Real.log (Erdos1057.carmichaelCounting x) / Real.log x ≤ 1 := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  apply (div_le_iff₀ (Real.log_pos hx)).2
  rw [one_mul]
  by_cases hc : Erdos1057.carmichaelCounting x = 0
  · simpa [hc] using (Real.log_pos hx).le
  · exact Real.log_le_log
      (lt_of_le_of_ne (carmichaelCounting_nonneg x) (Ne.symm hc))
      (carmichaelCounting_le hx0.le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def NearLinearLowerBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    x ^ (1 - ε) ≤ Erdos1057.carmichaelCounting x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem counting_limit_of_lower_bound (h : NearLinearLowerBound) :
    Tendsto (fun x : ℝ => Real.log (Erdos1057.carmichaelCounting x) / Real.log x)
      atTop (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    have he : 0 < (1 - a) / 2 := by linarith
    filter_upwards [h ((1 - a) / 2) he, eventually_gt_atTop (1 : ℝ)] with x hl hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    have hr : 0 < x ^ (1 - (1 - a) / 2) := Real.rpow_pos_of_pos hx0 _
    have hlog := Real.log_le_log hr hl
    rw [Real.log_rpow hx0] at hlog
    have hratio : 1 - (1 - a) / 2 ≤
        Real.log (Erdos1057.carmichaelCounting x) / Real.log x :=
      (le_div_iff₀ (Real.log_pos hx)).2 hlog
    linarith
  · intro a ha
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact lt_of_le_of_lt (log_ratio_le_one hx) ha
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem target_of_lower_bound (h : NearLinearLowerBound) :
    (True ↔ Filter.Tendsto
  (fun x : ℝ => Real.log (Erdos1057.carmichaelCounting x) / Real.log x)
  Filter.atTop (nhds 1)) := by
  exact ⟨fun _ => counting_limit_of_lower_bound h, fun _ => True.intro⟩
end
section
open Filter
open scoped Topology
end
section
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_sum_Ioc_smul_le_of_antitone
    (f : ℕ → ℝ) (g : ℕ → ℂ) {m n : ℕ} (hmn : m < n) {B : ℝ}
    (hf : ∀ i ∈ Finset.Icc (m + 1) n, 0 ≤ f i)
    (hanti : AntitoneOn f (Set.Icc (m + 1) n))
    (hprefix : ∀ i ∈ Finset.Icc m n, ‖∑ j ∈ Finset.range (i + 1), g j‖ ≤ B) :
    ‖∑ i ∈ Finset.Ioc m n, f i • g i‖ ≤ 2 * f (m + 1) * B := by
  have hm1 : m + 1 ≤ n := by omega
  have hm1mem : m + 1 ∈ Finset.Icc (m + 1) n := Finset.mem_Icc.mpr ⟨le_rfl, hm1⟩
  have hnmem : n ∈ Finset.Icc (m + 1) n := Finset.mem_Icc.mpr ⟨hm1, le_rfl⟩
  have hsum : ∀ i ∈ Finset.Ioc m (n - 1),
      ‖(f (i + 1) - f i) • (∑ j ∈ Finset.range (i + 1), g j)‖ ≤
        (f i - f (i + 1)) * B := by
    intro i hi
    obtain ⟨hmi, hin⟩ := Finset.mem_Ioc.mp hi
    have hdiff : f (i + 1) ≤ f i := hanti ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hdiff), neg_sub]
    exact mul_le_mul_of_nonneg_left (hprefix i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      (sub_nonneg.mpr hdiff)
  have htel : (∑ i ∈ Finset.Ioc m (n - 1), (f i - f (i + 1))) = f (m + 1) - f n := by
    rw [← Finset.Ico_add_one_add_one_eq_Ioc, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    calc
      _ = -(∑ i ∈ Finset.Ico (m + 1) n, (f (i + 1) - f i)) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by rw [Finset.sum_Ico_sub f hm1]; ring
  rw [Finset.sum_Ioc_by_parts f g hmn]
  calc
    _ ≤ ‖f n • (∑ j ∈ Finset.range (n + 1), g j)‖ +
        ‖f (m + 1) • (∑ j ∈ Finset.range (m + 1), g j)‖ +
        ‖∑ i ∈ Finset.Ioc m (n - 1),
          (f (i + 1) - f i) • (∑ j ∈ Finset.range (i + 1), g j)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ f n * B + f (m + 1) * B +
        ∑ i ∈ Finset.Ioc m (n - 1), (f i - f (i + 1)) * B := by
      gcongr
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf n hnmem)]
        exact mul_le_mul_of_nonneg_left (hprefix n (Finset.mem_Icc.mpr ⟨hmn.le, le_rfl⟩))
          (hf n hnmem)
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf (m + 1) hm1mem)]
        exact mul_le_mul_of_nonneg_left (hprefix m (Finset.mem_Icc.mpr ⟨le_rfl, hmn.le⟩))
          (hf (m + 1) hm1mem)
      · exact (norm_sum_le _ _).trans (Finset.sum_le_sum hsum)
    _ = 2 * f (m + 1) * B := by rw [← Finset.sum_mul, htel]; ring
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def twistedPsi {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def twistedTheta {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (Real.log p : ℂ) * χ (p : ZMod q)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_twistedPsi_sub_twistedTheta_le {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) :
    ‖twistedPsi χ x - twistedTheta χ x‖ ≤ Chebyshev.psi x - Chebyshev.theta x := by
  classical
  have hid : twistedPsi χ x - twistedTheta χ x =
      ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬n.Prime),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) := by
    unfold twistedPsi twistedTheta
    simp only [Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hp : n.Prime
    · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [hp]
  rw [hid, Chebyshev.psi_sub_theta_eq_sum_not_prime]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro n hn
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_twistedPsi_sub_twistedTheta_le_sqrt {q : ℕ}
    (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 1 ≤ x) :
    ‖twistedPsi χ x - twistedTheta χ x‖ ≤ 2 * Real.sqrt x * Real.log x :=
  (norm_twistedPsi_sub_twistedTheta_le χ x).trans (Chebyshev.psi_sub_theta_le hx)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_twistedTheta_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x B : ℝ} (hx : 1 ≤ x) (hψ : ‖twistedPsi χ x‖ ≤ B) :
    ‖twistedTheta χ x‖ ≤ B + 2 * Real.sqrt x * Real.log x := by
  have he : twistedTheta χ x = twistedPsi χ x - (twistedPsi χ x - twistedTheta χ x) := by ring
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add hψ (norm_twistedPsi_sub_twistedTheta_le_sqrt χ hx))
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def primeLogTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  if n.Prime then (Real.log n : ℂ) * χ (n : ZMod q) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_primeLogTerm_range {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), primeLogTerm χ j) = twistedTheta χ n := by
  rw [twistedTheta, Finset.sum_filter]
  simp only [Nat.floor_natCast]
  rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le n)]
  simp only [primeLogTerm, Nat.not_prime_zero, ↓reduceIte, zero_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_prime_sum_Ioc_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    {m n : ℕ} (hm : 1 ≤ m) {B : ℝ} (hB : 0 ≤ B)
    (hprefix : ∀ k : ℕ, k ≤ n → ‖twistedTheta χ k‖ ≤ B) :
    ‖∑ p ∈ (Finset.Ioc m n).filter Nat.Prime, χ (p : ZMod q)‖ ≤ 4 * B := by
  classical
  by_cases hmn : m < n
  · have hlog : ∀ i : ℕ, m + 1 ≤ i → 0 < Real.log i := by
      intro i hi
      apply Real.log_pos
      exact_mod_cast (show 1 < i by omega)
    have hf : ∀ i ∈ Finset.Icc (m + 1) n, 0 ≤ 1 / Real.log i := by
      intro i hi
      exact (one_div_pos.mpr (hlog i (Finset.mem_Icc.mp hi).1)).le
    have hanti : AntitoneOn (fun i : ℕ => 1 / Real.log i) (Set.Icc (m + 1) n) := by
      intro i hi j hj hij
      exact one_div_le_one_div_of_le (hlog i hi.1)
        (Real.log_le_log (by exact_mod_cast (show 0 < i by have := hi.1; omega)) (by exact_mod_cast hij))
    have hab := norm_sum_Ioc_smul_le_of_antitone (fun i : ℕ => 1 / Real.log i)
      (primeLogTerm χ) hmn hf hanti (fun k hk => by
        rw [sum_primeLogTerm_range]
        exact hprefix k (Finset.mem_Icc.mp hk).2)
    have heq : (∑ i ∈ Finset.Ioc m n, (1 / Real.log i) • primeLogTerm χ i) =
        ∑ p ∈ (Finset.Ioc m n).filter Nat.Prime, χ (p : ZMod q) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hp : i.Prime
      · simp only [primeLogTerm, hp, ↓reduceIte]
        rw [← Complex.real_smul, smul_smul]
        simp [(hlog i (by have := (Finset.mem_Ioc.mp hi).1; omega)).ne']
      · simp [primeLogTerm, hp]
    rw [heq] at hab
    have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at hh ⊢
      exact hh
    have hln : (1 : ℝ) / 2 ≤ Real.log (m + 1 : ℕ) := hl2.trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ m + 1 by omega)))
    have hinv : 1 / Real.log (m + 1 : ℕ) ≤ 2 :=
      (div_le_iff₀ (hlog (m + 1) le_rfl)).mpr (by linarith)
    exact hab.trans (by nlinarith [mul_le_mul_of_nonneg_right hinv hB])
  · simp only [Finset.Ioc_eq_empty_of_le (by omega : n ≤ m), Finset.filter_empty,
      Finset.sum_empty, norm_zero]
    positivity
end
section
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primitive_prime_value_error {q p : ℕ} (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) (hp : p.Prime) :
    ‖χ (p : ZMod q) - χ.primitiveCharacter (p : ZMod χ.conductor)‖ ≤
      if p ∈ q.primeFactors then (1 : ℝ) else 0 := by
  classical
  by_cases hdiv : p ∣ q
  · have hc : ¬ IsCoprime (p : ℤ) q := by
      rw [Nat.isCoprime_iff_coprime, hp.coprime_iff_not_dvd]
      exact not_not.mpr hdiv
    have hz := (χ.apply_eq_zero_iff (p : ℤ)).mpr hc
    simp only [Int.cast_natCast] at hz
    rw [hz, zero_sub, norm_neg, if_pos (hp.mem_primeFactors hdiv hq.ne')]
    exact χ.primitiveCharacter.norm_le_one _
  · have he := χ.primitiveCharacter_apply_of_isCoprime
      (Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr hdiv))
    simp only [Int.cast_natCast] at he
    rw [he, sub_self, norm_zero]
    split_ifs <;> norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primeFactors_card_le_log_div_log_two {q : ℕ} (hq : 0 < q) :
    (q.primeFactors.card : ℝ) ≤ Real.log q / Real.log 2 := by
  have hpow : 2 ^ q.primeFactors.card ≤ q :=
    (Finset.pow_card_le_prod q.primeFactors (fun p => p) 2
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)).trans
        (Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q))
  have hpow' : (2 : ℝ) ^ q.primeFactors.card ≤ q := by exact_mod_cast hpow
  have hh := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) hpow'
  rw [Real.log_pow] at hh
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primeFactors_card_le_two_log {q : ℕ} (hq : 0 < q) :
    (q.primeFactors.card : ℝ) ≤ 2 * Real.log q := by
  have hcard := primeFactors_card_le_log_div_log_two hq
  have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh ⊢
    exact hh
  have hm := (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp hcard
  have hc : (0 : ℝ) ≤ q.primeFactors.card := by positivity
  nlinarith
end
section
end
section
open OAI.Ostmann
end
section
open Filter
open scoped Topology BigOperators
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def PowerPrimeReservoirAt (β δ σ y : ℝ) : Prop :=
  ∃ (L : ℕ) (S P : Finset ℕ) (g : ℕ → (ZMod L)ˣ),
    0 < L ∧ P ⊆ S ∧
    (∀ p ∈ S, p.Prime) ∧ (∀ p ∈ S, (p : ℝ) ≤ 5 * y) ∧
    (∀ p ∈ P, p - 1 ∣ L) ∧
    (∀ p ∈ P, (g p : ZMod L) = (p : ZMod L)) ∧
    y ^ (1 - σ) ≤ (P.card : ℝ) ∧
    Real.log (Nat.card ((ZMod L)ˣ) : ℝ) ≤ y ^ (δ + σ) ∧
    (Nat.log 2 (Nat.card ((ZMod L)ˣ)) : ℝ) ≤ y ^ (δ + σ) ∧
    ∀ ξ : (ZMod L)ˣ →* ℂ, ξ ≠ 1 →
      ‖∑ p ∈ S, ξ (g p)‖ ≤ y ^ (β + 2 * δ + σ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem asymptotic_density_parameters_at {β ε : ℝ} (hβ : β < 1) (hε : 0 < ε) :
    ∃ δ η ν σ : ℝ,
      0 < δ ∧ δ < 1 / 16 ∧ 0 < σ ∧ 0 < ν ∧ ν < 1 ∧
      2 * δ + 4 * σ < η ∧ η < 1 - σ ∧
      β + 2 * δ + 2 * σ < 1 ∧
      1 - ε < ((1 - ν) / (1 + ν)) * (1 - η - 2 * σ) := by
  let e : ℝ := min (min (ε / 16) ((1 - β) / 16)) (1 / 32)
  have he0 : 0 < e := lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
  have heε : e ≤ ε / 16 := (min_le_left _ _).trans (min_le_left _ _)
  have heβ : e ≤ (1 - β) / 16 := (min_le_left _ _).trans (min_le_right _ _)
  have he1 : e ≤ 1 / 32 := min_le_right _ _
  refine ⟨e / 8, e, e, e / 16, by linarith, by linarith,
    by linarith, he0, by linarith, by linarith, by linarith, by linarith, ?_⟩
  rw [div_mul_eq_mul_div]
  apply (lt_div_iff₀ (by linarith : 0 < 1 + e)).mpr
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_entropy_bound_of_power_reservoir_at {β δ η ν σ : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hν0 : 0 < ν) (hν1 : ν < 1)
    (hgap : 2 * δ + 4 * σ < η) (hησ : η < 1 - σ)
    (herror : β + 2 * δ + 2 * σ < 1)
    (hsupply : ∀ᶠ y in atTop, PowerPrimeReservoirAt β δ σ y) :
    ∀ᶠ y in atTop, ∃ n : ℕ,
      y ^ (1 - 2 * σ) ≤ (n : ℝ) ∧
      Real.exp (-y ^ (δ + σ)) / 2 * ((n : ℝ) / y ^ η) ^ ⌊(1 - ν) * y ^ η⌋₊ ≤
        Erdos1057.carmichaelCounting (carmichaelSizeParameter η ν y) := by
  have hη : 0 < η := by linarith
  have hpower : 0 < 1 - σ := by linarith
  have hsmall := eventually_mul_rpow_add_le_mul_rpow
    (a := β + 2 * δ + σ) (b := 1 - σ) hpower
    (by linarith) (by norm_num : (0 : ℝ) < 1) 64 0
  have hfeasible := eventually_finite_sampling_feasible
    (d := δ + σ) (r := σ) (η := η) (σ := σ) (ν := ν) (K := 325)
    (by linarith) hσ.le (by linarith) hησ hν0 hν1
  have htwopower := eventually_const_le_mul_rpow (η := σ) hσ
    (by norm_num : (0 : ℝ) < 1) 2
  filter_upwards [hsupply, hsmall, hfeasible, htwopower,
    eventually_ge_atTop (1 : ℝ)] with y hs hyA hyF hyσ hy1
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  obtain ⟨L, S, P, g, hLpos, hPS, hprime, hbound, hL, hcompat,
    hN, hlogU, hlogD, hamb⟩ := hs
  let : NeZero L := ⟨hLpos.ne'⟩
  have hNpos : 0 < (P.card : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hy0 _) hN
  have hNQ : (P.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card hPS
  have hQbound : (S.card : ℝ) ≤ 5 * y := prime_interval_card_le hy0.le hprime hbound
  have hA : 0 ≤ y ^ (β + 2 * δ + σ) := Real.rpow_nonneg hy0.le _
  have hAN : 64 * y ^ (β + 2 * δ + σ) ≤ P.card := by
    have hAy : 64 * y ^ (β + 2 * δ + σ) ≤ y ^ (1 - σ) := by
      simpa only [add_zero, one_mul] using hyA
    exact hAy.trans hN
  obtain ⟨R, hR, hRlarge, hRsmall, hRbound⟩ := fejer_length_parameters hNpos hNQ hA hAN
  have hRpow : (R : ℝ) ≤ 325 * y ^ σ := by
    calc
      (R : ℝ) ≤ 65 * (S.card : ℝ) / P.card := hRbound
      _ ≤ 65 * (5 * y) / P.card := by gcongr
      _ ≤ 65 * (5 * y) / y ^ (1 - σ) :=
        div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hy0 _) hN
      _ = 325 * (y / y ^ (1 - σ)) := by ring
      _ = 325 * y ^ σ := by
        congr 1
        calc
          y / y ^ (1 - σ) = y ^ (1 : ℝ) / y ^ (1 - σ) := by rw [Real.rpow_one]
          _ = y ^ ((1 : ℝ) - (1 - σ)) := (Real.rpow_sub hy0 1 (1 - σ)).symm
          _ = y ^ σ := by congr 1; ring
  have hD : 1 ≤ y ^ (δ + σ) := Real.one_le_rpow hy1 (by linarith)
  obtain ⟨n, hnlow, hnhigh, hncount⟩ := finite_carmichael_counting_bound
    S P hPS g (fun p hp => hprime p (hPS hp)) hL hcompat
    (by linarith : 1 ≤ 5 * y) (fun p hp => hbound p (hPS hp)) hD hlogD hlogU
    hR hRlarge hRsmall hamb
  have hnnew : y ^ (1 - 2 * σ) ≤ (n : ℝ) := by
    have htwo : 2 ≤ y ^ σ := by simpa only [one_mul] using hyσ
    have hmul := mul_le_mul_of_nonneg_left htwo
      (Real.rpow_nonneg hy0.le (1 - 2 * σ))
    have heq : y ^ (1 - 2 * σ) * y ^ σ = y ^ (1 - σ) := by
      rw [← Real.rpow_add hy0]
      congr 1
      ring
    rw [heq] at hmul
    linarith
  refine ⟨n, hnnew, ?_⟩
  obtain ⟨hfourier, htail, hsampling, hsize⟩ := hyF
  have ht : 0 < y ^ η := Real.rpow_pos_of_pos hy0 _
  have htn : 2 * y ^ η ≤ (n : ℝ) := by linarith
  have hk : (⌊(1 - ν) * y ^ η⌋₊ : ℝ) ≤ (1 - ν) * y ^ η :=
    Nat.floor_le (by positivity)
  exact hncount (y ^ η) ν ⌊(1 - ν) * y ^ η⌋₊ ht htn hν0.le hν1.le hsize hk
    (hfourier R (by exact_mod_cast hR) hRpow) htail
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem target_of_power_prime_reservoirs_at {β : ℝ} (hβ : β < 1)
    (hsupply : ∀ δ : ℝ, 0 < δ → δ < 1 / 16 → ∀ σ : ℝ, 0 < σ →
      ∀ᶠ y in atTop, PowerPrimeReservoirAt β δ σ y) :
    (True ↔ Filter.Tendsto
  (fun x : ℝ => Real.log (Erdos1057.carmichaelCounting x) / Real.log x)
  Filter.atTop (nhds 1)) := by
  classical
  apply target_of_lower_bound
  intro ε hε
  obtain ⟨δ, η, ν, σ, hδ, hδ16, hσ, hν0, hν1, hgap, hησ, herror, hmargin⟩ :=
    asymptotic_density_parameters_at hβ hε
  have hη : 0 < η := by linarith
  have hfinite := eventually_entropy_bound_of_power_reservoir_at hδ hσ hν0 hν1
    hgap hησ herror (hsupply δ hδ hδ16 σ hσ)
  let W : ℝ → ℕ → Prop := fun y n =>
    y ^ (1 - 2 * σ) ≤ (n : ℝ) ∧
      Real.exp (-y ^ (δ + σ)) / 2 * ((n : ℝ) / y ^ η) ^ ⌊(1 - ν) * y ^ η⌋₊ ≤
        Erdos1057.carmichaelCounting (carmichaelSizeParameter η ν y)
  have hW : ∀ᶠ y in atTop, ∃ n : ℕ, W y n := hfinite
  let n : ℝ → ℕ := fun y => Classical.epsilon (W y)
  have hn : ∀ᶠ y in atTop, W y (n y) :=
    hW.mono (fun y hy => Classical.epsilon_spec hy)
  apply eventual_carmichael_power_lower_of_exp_entropy (σ := 2 * σ)
    hη hν0.le hν1.le hmargin (fun y => (n y : ℝ)) (fun y => y ^ (δ + σ))
  · exact hn.mono (fun y hy => hy.1)
  · exact tendsto_rpow_div_rpow_log (by linarith)
  · exact hn.mono (fun y hy => hy.2)
end
section
open Complex Finset ArithmeticFunction
open scoped BigOperators
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def mangoldtTwist {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def smoothedTwistedPsi {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, mangoldtTwist χ n * ((1 - (n : ℝ) / x : ℝ) : ℂ)
open Complex Finset ArithmeticFunction
open scoped BigOperators
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma riesz_smoothed_scale {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : x ≠ 0) :
    (x : ℂ) * smoothedTwistedPsi χ x =
      ∑ n ∈ Icc 1 ⌊x⌋₊, mangoldtTwist χ n * ((x - (n : ℝ) : ℝ) : ℂ) := by
  rw [smoothedTwistedPsi, mul_sum]
  apply sum_congr rfl
  intro n hn
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  push_cast
  field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma riesz_smoothed_difference {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ}
    (hx : 0 < x) (m : ℕ) :
    (((x + m : ℝ) : ℂ) * smoothedTwistedPsi χ (x + m) -
      (x : ℂ) * smoothedTwistedPsi χ x) =
      (m : ℂ) * (∑ n ∈ Icc 1 ⌊x⌋₊, mangoldtTwist χ n) +
        ∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m),
          mangoldtTwist χ n * ((x + m - (n : ℝ) : ℝ) : ℂ) := by
  rw [riesz_smoothed_scale χ (by positivity), riesz_smoothed_scale χ hx.ne',
    Nat.floor_add_natCast hx.le]
  have hsplit (f : ℕ → ℂ) :
      (∑ n ∈ Icc 1 (⌊x⌋₊ + m), f n) =
      (∑ n ∈ Icc 1 ⌊x⌋₊, f n) + (∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m), f n) := by
    simpa only [Ico_add_one_right_eq_Icc] using
      (sum_Ico_consecutive f (by omega : 1 ≤ ⌊x⌋₊ + 1)
        (by omega : ⌊x⌋₊ + 1 ≤ (⌊x⌋₊ + m) + 1)).symm
  rw [hsplit]
  have hmain :
      (∑ n ∈ Icc 1 ⌊x⌋₊,
        mangoldtTwist χ n * ((x + m - (n : ℝ) : ℝ) : ℂ)) -
      (∑ n ∈ Icc 1 ⌊x⌋₊,
        mangoldtTwist χ n * ((x - (n : ℝ) : ℝ) : ℂ)) =
      (m : ℂ) * (∑ n ∈ Icc 1 ⌊x⌋₊, mangoldtTwist χ n) := by
    rw [← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro n hn
    push_cast
    ring
  linear_combination hmain
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma riesz_mangoldt_norm_le_log {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ‖mangoldtTwist χ n‖ ≤ Real.log (n : ℝ) := by
  unfold mangoldtTwist
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
  exact (mul_le_mul_of_nonneg_right (χ.norm_le_one _) vonMangoldt_nonneg).trans
    (by simpa using (vonMangoldt_le_log (n := n)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma riesz_smoothed_remainder {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ}
    (hx : 0 < x) (m : ℕ) :
    ‖∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m),
      mangoldtTwist χ n * ((x + m - (n : ℝ) : ℝ) : ℂ)‖ ≤
        (m : ℝ) ^ 2 * Real.log (x + m) := by
  have hy : 0 < x + (m : ℝ) := by positivity
  have hpoint (n : ℕ) (hn : n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m)) :
      ‖mangoldtTwist χ n * ((x + m - (n : ℝ) : ℝ) : ℂ)‖ ≤
        Real.log (x + m) * m := by
    obtain ⟨hnlo, hnhi⟩ := mem_Icc.mp hn
    have hn1 : 1 ≤ n := by omega
    have hnx : x < (n : ℝ) := (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hnlo)
    have hny : (n : ℝ) ≤ x + m := by
      have hb := Nat.floor_le hx.le
      have hc : (n : ℝ) ≤ (⌊x⌋₊ : ℝ) + m := by exact_mod_cast hnhi
      linarith
    have hwt : 0 ≤ x + m - (n : ℝ) := by linarith
    have hwtm : x + m - (n : ℝ) ≤ (m : ℝ) := by linarith
    have hlog : ‖mangoldtTwist χ n‖ ≤ Real.log (x + m) :=
      (riesz_mangoldt_norm_le_log χ n).trans
        (Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) hny)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwt]
    exact mul_le_mul hlog hwtm hwt (le_trans (norm_nonneg _) hlog)
  have hc : (Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m)).card = m := by
    rw [Nat.card_Icc]
    omega
  calc
    _ ≤ ∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m),
        ‖mangoldtTwist χ n * ((x + m - (n : ℝ) : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m), Real.log (x + m) * m :=
      sum_le_sum hpoint
    _ = _ := by rw [sum_const, hc, nsmul_eq_mul]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma riesz_twistedPsi_sum {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) :
    twistedPsi χ x = ∑ n ∈ Icc 1 ⌊x⌋₊, mangoldtTwist χ n := by
  have he : Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ := by
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  simp [twistedPsi, mangoldtTwist, he, mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem riesz_unsmoothing_bound {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ}
    (hx : 0 < x) {m : ℕ} (hm : 0 < m) :
    ‖twistedPsi χ x‖ ≤
      ((x + m) * ‖smoothedTwistedPsi χ (x + m)‖ +
        x * ‖smoothedTwistedPsi χ x‖ + (m : ℝ) ^ 2 * Real.log (x + m)) / m := by
  have hmp : 0 < (m : ℝ) := by exact_mod_cast hm
  have he := riesz_smoothed_difference χ hx m
  have halg : (m : ℂ) * (∑ n ∈ Icc 1 ⌊x⌋₊, mangoldtTwist χ n) =
      (((x + m : ℝ) : ℂ) * smoothedTwistedPsi χ (x + m) -
        (x : ℂ) * smoothedTwistedPsi χ x) -
      ∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m),
        mangoldtTwist χ n * ((x + m - (n : ℝ) : ℝ) : ℂ) := by
    linear_combination -he
  rw [riesz_twistedPsi_sum]
  apply (le_div_iff₀ hmp).mpr
  calc
    _ = ‖(m : ℂ) * (∑ n ∈ Icc 1 ⌊x⌋₊, mangoldtTwist χ n)‖ := by
      rw [norm_mul, Complex.norm_natCast]
      ring
    _ ≤ ‖((x + m : ℝ) : ℂ) * smoothedTwistedPsi χ (x + m) -
        (x : ℂ) * smoothedTwistedPsi χ x‖ +
      ‖∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m),
        mangoldtTwist χ n * ((x + m - (n : ℝ) : ℝ) : ℂ)‖ := by
      rw [halg]
      exact norm_sub_le _ _
    _ ≤ (‖((x + m : ℝ) : ℂ) * smoothedTwistedPsi χ (x + m)‖ +
        ‖(x : ℂ) * smoothedTwistedPsi χ x‖) + (m : ℝ) ^ 2 * Real.log (x + m) :=
      (add_le_add) (norm_sub_le _ _) (riesz_smoothed_remainder χ hx m)
    _ = _ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx,
        abs_of_pos (by positivity : 0 < x + (m : ℝ))]
end
section
open OAI.Ostmann Complex Set
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem character_riesz_bound_of_zero_free (hZ : PrimitiveZeroFreeHalfPlane) :
    ∃ D : ℝ, 0 < D ∧ ∀ (χ : PrimitiveComplexCharacter) (x : ℝ), 2 ≤ x →
      ‖characterRieszMean χ x‖ ≤ D * x ^ ((15 : ℝ) / 16) *
        (1 + Real.log (24 * (χ.modulus : ℝ) * (x ^ 2 + 2))) := by
  obtain ⟨K, C, hK, hC, hrect⟩ := characterRieszMean_rectangle_bound
  refine ⟨(K + 5 + 2 * C) * 9216, by positivity, ?_⟩
  intro χ x hx
  let L : ℝ := 1 + Real.log (24 * (χ.modulus : ℝ) * (x ^ 2 + 2))
  let M : ℝ := 9216 * L
  have hx0 : 0 < x := by linarith
  have hq : (1 : ℝ) ≤ χ.modulus := by exact_mod_cast χ.positive
  have hq0 : (0 : ℝ) < χ.modulus := by linarith
  have hx2 : 1 ≤ x ^ 2 := by nlinarith
  have hL : 1 ≤ L := by
    have hh : 1 ≤ 24 * (χ.modulus : ℝ) * (x ^ 2 + 2) := by nlinarith
    have hl := Real.log_nonneg hh
    dsimp [L]
    linarith
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hzre (z : ℂ) (hz : z ∈ uIcc (15 / 16 : ℝ) 2 ×ℂ uIcc (-x ^ 2) (x ^ 2)) :
      15 / 16 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ x ^ 2 := by
    have hz' : z.re ∈ Icc (15 / 16 : ℝ) 2 ∧ z.im ∈ Icc (-x ^ 2) (x ^ 2) := by
      simpa only [mem_reProdIm, uIcc_of_le (by norm_num : (15 / 16 : ℝ) ≤ 2),
        uIcc_of_le (by nlinarith : -x ^ 2 ≤ x ^ 2)] using hz
    exact ⟨hz'.1.1, hz'.1.2, abs_le.mpr hz'.2⟩
  have hne : ∀ z ∈ uIcc (15 / 16 : ℝ) 2 ×ℂ uIcc (-x ^ 2) (x ^ 2), χ.L z ≠ 0 := by
    intro z hz
    apply hZ χ z
    linarith [(hzre z hz).1]
  have hbound : ∀ z ∈ uIcc (15 / 16 : ℝ) 2 ×ℂ uIcc (-x ^ 2) (x ^ 2),
      ‖logDeriv χ.L z‖ ≤ M := by
    intro z hz
    obtain ⟨hzlo, hzhi, hzim⟩ := hzre z hz
    have hh := character_logDeriv_bound hZ χ (ε := 1 / 16) (by norm_num)
      (by norm_num) z (by linarith) hzhi
    norm_num only [one_div, inv_pow, Nat.cast_ofNat] at hh
    have hl : Real.log (24 * (χ.modulus : ℝ) * (|z.im| + 2)) ≤ L := by
      have hhlog : Real.log (24 * (χ.modulus : ℝ) * (|z.im| + 2)) ≤
          Real.log (24 * (χ.modulus : ℝ) * (x ^ 2 + 2)) := by
        apply Real.log_le_log (by positivity)
        gcongr
      dsimp [L]
      linarith
    dsimp [M]
    linarith
  have hraw := hrect χ x (15 / 16) 2 (x ^ 2) M (by linarith) (by norm_num)
    (by norm_num) (by norm_num) le_rfl (by positivity) (by linarith) hne hbound
  rw [Real.rpow_two] at hraw
  have hx24 : x ^ 2 ≤ (x ^ 2) ^ 2 := by nlinarith [sq_nonneg (x ^ 2 - 1)]
  have hquot : M * x ^ 2 / (x ^ 2) ^ 2 ≤ M := by
    apply (div_le_iff₀ (by positivity : 0 < (x ^ 2) ^ 2)).mpr
    exact mul_le_mul_of_nonneg_left hx24 (by linarith)
  have hquot0 : 0 ≤ M * x ^ 2 / (x ^ 2) ^ 2 := by positivity
  have herr : 2 * (M * x ^ 2 / (x ^ 2) ^ 2) * (2 - 15 / 16) ≤ 3 * M := by
    nlinarith
  have htail : 2 * (1 / (2 - 1) + C) * x ^ 2 / x ^ 2 = 2 * (1 + C) := by
    field_simp
    ring
  rw [htail] at hraw
  have hp : 1 ≤ x ^ ((15 : ℝ) / 16) := Real.one_le_rpow (by linarith) (by norm_num)
  have hscale : M ≤ M * x ^ ((15 : ℝ) / 16) := by nlinarith
  have hone : 1 ≤ M * x ^ ((15 : ℝ) / 16) := by nlinarith
  calc
    _ ≤ K * M * x ^ ((15 : ℝ) / 16) + 3 * M + 2 * (1 + C) := by linarith
    _ ≤ K * M * x ^ ((15 : ℝ) / 16) + 3 * (M * x ^ ((15 : ℝ) / 16)) +
        2 * (1 + C) * (M * x ^ ((15 : ℝ) / 16)) := by
      apply add_le_add
      · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hscale (show (0 : ℝ) ≤ 3 by norm_num))
      · simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hone (show 0 ≤ 2 * (1 + C) by positivity)
    _ = _ := by dsimp [M, L]; ring
end
section
open OAI.Ostmann Complex Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem smoothedTwistedPsi_eq_riesz (χ : PrimitiveComplexCharacter)
    {x : ℝ} (hx : 0 < x) : smoothedTwistedPsi χ.character x = characterRieszMean χ x := by
  classical
  have hs (n : ℕ) (hn : n ∉ Icc 1 ⌊x⌋₊) :
      characterMangoldtCoefficient χ n * rieszPrimeTest (n / x) = 0 := by
    by_cases hn0 : n = 0
    · subst n
      simp [characterMangoldtCoefficient]
    · have hlarge : ⌊x⌋₊ < n := by simp only [mem_Icc] at hn; omega
      have hnlarge : x < n := Nat.lt_of_floor_lt hlarge
      have hdiv : 1 < (n : ℝ) / x := (one_lt_div hx).mpr hnlarge
      simp [rieszPrimeTest, max_eq_right (by linarith : 1 - (n : ℝ) / x ≤ 0)]
  rw [characterRieszMean, tsum_eq_sum hs]
  unfold smoothedTwistedPsi
  apply sum_congr rfl
  intro n hn
  have hnle : (n : ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp (mem_Icc.mp hn).2
  have hdiv : (n : ℝ) / x ≤ 1 := (div_le_one hx).mpr hnle
  simp [mangoldtTwist, characterMangoldtCoefficient, rieszPrimeTest,
    max_eq_left (by linarith : 0 ≤ 1 - (n : ℝ) / x)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem riesz_conductor_log_bound {q x : ℝ} (hq : 1 ≤ q) (hx : 2 ≤ x) :
    1 + Real.log (24 * q * (x ^ 2 + 2)) ≤ 12 * Real.log (q * x) := by
  have hx0 : 0 < x := by linarith
  have hq0 : 0 < q := by linarith
  have hlq : 0 ≤ Real.log q := Real.log_nonneg hq
  have hlx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hl2 : 1 / 2 ≤ Real.log (2 : ℝ) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  have hl48 : Real.log (48 : ℝ) ≤ 6 * Real.log 2 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 48)
      (by norm_num : (48 : ℝ) ≤ 2 ^ 6)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have harg : 24 * q * (x ^ 2 + 2) ≤ 48 * q * x ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ q by linarith) (show 0 ≤ x ^ 2 - 2 by nlinarith)]
  have hlog := Real.log_le_log (show 0 < 24 * q * (x ^ 2 + 2) by positivity) harg
  rw [Real.log_mul (by positivity : 48 * q ≠ 0) (by positivity : x ^ 2 ≠ 0),
    Real.log_mul (by norm_num : (48 : ℝ) ≠ 0) hq0.ne', Real.log_pow] at hlog
  rw [Real.log_mul hq0.ne' hx0.ne']
  norm_num at hlog
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primitive_smoothed_estimate_of_zero_free (hZ : PrimitiveZeroFreeHalfPlane) :
    ∃ C : ℝ, 0 < C ∧ ∀ (χ : PrimitiveComplexCharacter) (x : ℝ), 2 ≤ x →
      ‖smoothedTwistedPsi χ.character x‖ ≤
        C * x ^ ((15 : ℝ) / 16) * Real.log ((χ.modulus : ℝ) * x) := by
  obtain ⟨D, hD, hbound⟩ := character_riesz_bound_of_zero_free hZ
  refine ⟨12 * D, by positivity, ?_⟩
  intro χ x hx
  rw [smoothedTwistedPsi_eq_riesz χ (by linarith)]
  have hl := riesz_conductor_log_bound (q := (χ.modulus : ℝ))
    (by exact_mod_cast χ.positive) hx
  calc
    _ ≤ D * x ^ ((15 : ℝ) / 16) * (1 + Real.log (24 * (χ.modulus : ℝ) * (x ^ 2 + 2))) :=
      hbound χ x hx
    _ ≤ D * x ^ ((15 : ℝ) / 16) * (12 * Real.log ((χ.modulus : ℝ) * x)) := by gcongr
    _ = _ := by ring
end
section
open OAI.Ostmann
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem log_three_scale_le {q x y : ℝ} (hq : 1 ≤ q) (hx : 2 ≤ x)
    (hy : 0 < y) (hyx : y ≤ 3 * x) :
    Real.log (q * y) ≤ 3 * Real.log (q * x) := by
  have hq0 : 0 < q := by linarith
  have hx0 : 0 < x := by linarith
  have hqx : 2 ≤ q * x := by nlinarith
  have hlog2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hqx
  have hlog3 : Real.log (3 : ℝ) ≤ 2 * Real.log 2 := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≤ 2 ^ 2)
    simpa only [Real.log_pow, Nat.cast_ofNat] using hh
  have hlog := Real.log_le_log (mul_pos hq0 hy) (mul_le_mul_of_nonneg_left hyx hq0.le)
  have he : q * (3 * x) = 3 * (q * x) := by ring
  rw [he, Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by positivity : q * x ≠ 0)] at hlog
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem power_three_scale_le {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hyx : y ≤ 3 * x) :
    y ^ ((15 : ℝ) / 16) ≤ 3 * x ^ ((15 : ℝ) / 16) := by
  have hthree : (3 : ℝ) ^ ((15 : ℝ) / 16) ≤ 3 := by
    calc
      _ ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := Real.rpow_one _
  calc
    _ ≤ (3 * x) ^ ((15 : ℝ) / 16) := Real.rpow_le_rpow hy hyx (by norm_num)
    _ = (3 : ℝ) ^ ((15 : ℝ) / 16) * x ^ ((15 : ℝ) / 16) := Real.mul_rpow (by norm_num) hx.le
    _ ≤ _ := mul_le_mul_of_nonneg_right hthree (Real.rpow_nonneg hx.le _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem twistedPsi_bound_of_smoothed {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hq : 0 < q) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ y : ℝ, 2 ≤ y → ‖smoothedTwistedPsi χ y‖ ≤
      C * y ^ ((15 : ℝ) / 16) * Real.log ((q : ℝ) * y))
    {x : ℝ} (hx : 2 ≤ x) :
    ‖twistedPsi χ x‖ ≤ (28 * C + 6) * x ^ ((31 : ℝ) / 32) * Real.log ((q : ℝ) * x) := by
  let p : ℝ := x ^ ((31 : ℝ) / 32)
  let m : ℕ := ⌈p⌉₊
  let L : ℝ := Real.log ((q : ℝ) * x)
  have hx0 : 0 < x := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hL : 0 ≤ L := Real.log_nonneg (by nlinarith)
  have hp1 : 1 ≤ p := Real.one_le_rpow (by linarith) (by norm_num)
  have hp0 : 0 < p := by linarith
  have hpx : p ≤ x := by
    calc
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = x := Real.rpow_one _
  have hmp : p ≤ (m : ℝ) := Nat.le_ceil p
  have hm2p : (m : ℝ) ≤ 2 * p := by
    have hh := Nat.ceil_lt_add_one hp0.le
    dsimp [m]
    linarith
  have hm : 0 < m := Nat.ceil_pos.mpr hp0
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
  have hym : x + (m : ℝ) ≤ 3 * x := by linarith
  have hy2 : 2 ≤ x + (m : ℝ) := by linarith
  have hpow := power_three_scale_le hx0 (by positivity : 0 ≤ x + (m : ℝ)) hym
  have hlog := log_three_scale_le hq1 hx (by positivity : 0 < x + (m : ℝ)) hym
  have hlog0 : 0 ≤ Real.log ((q : ℝ) * (x + (m : ℝ))) :=
    Real.log_nonneg (by nlinarith)
  have hsmy : ‖smoothedTwistedPsi χ (x + m)‖ ≤
      9 * C * x ^ ((15 : ℝ) / 16) * L := by
    calc
      _ ≤ C * (x + m) ^ ((15 : ℝ) / 16) * Real.log ((q : ℝ) * (x + m)) := hbound _ hy2
      _ ≤ C * (3 * x ^ ((15 : ℝ) / 16)) * (3 * L) := by gcongr
      _ = _ := by ring
  have hsmx : ‖smoothedTwistedPsi χ x‖ ≤ C * x ^ ((15 : ℝ) / 16) * L := hbound x hx
  have hp2 : x * x ^ ((15 : ℝ) / 16) = p ^ 2 := by
    dsimp [p]
    calc
      _ = x ^ (1 : ℝ) * x ^ ((15 : ℝ) / 16) := by rw [Real.rpow_one]
      _ = x ^ ((1 : ℝ) + 15 / 16) := (Real.rpow_add hx0 _ _).symm
      _ = x ^ (((31 : ℝ) / 32) * 2) := by congr 1; norm_num
      _ = _ := by rw [Real.rpow_mul hx0.le, Real.rpow_two]
  have hpair : (x + m) * ‖smoothedTwistedPsi χ (x + m)‖ + x * ‖smoothedTwistedPsi χ x‖ ≤
      28 * C * p ^ 2 * L := by
    calc
      _ ≤ (3 * x) * (9 * C * x ^ ((15 : ℝ) / 16) * L) +
          x * (C * x ^ ((15 : ℝ) / 16) * L) := by gcongr
      _ = 28 * C * (x * x ^ ((15 : ℝ) / 16)) * L := by ring
      _ = _ := by rw [hp2]
  have hlogy : Real.log (x + (m : ℝ)) ≤ 3 * L := by
    apply le_trans _ hlog
    apply Real.log_le_log (by positivity)
    nlinarith
  have hpp : p ^ 2 ≤ p * m := by nlinarith
  have hmp2 : (m : ℝ) ^ 2 ≤ 2 * p * m := by nlinarith
  calc
    _ ≤ ((x + m) * ‖smoothedTwistedPsi χ (x + m)‖ + x * ‖smoothedTwistedPsi χ x‖ +
        (m : ℝ) ^ 2 * Real.log (x + m)) / m := riesz_unsmoothing_bound χ hx0 hm
    _ ≤ (28 * C + 6) * p * L := by
      apply (div_le_iff₀ hm0).mpr
      calc
        _ ≤ 28 * C * p ^ 2 * L + (m : ℝ) ^ 2 * (3 * L) := by gcongr
        _ = 28 * C * p ^ 2 * L + 3 * (m : ℝ) ^ 2 * L := by ring
        _ ≤ 28 * C * (p * m) * L + 3 * (2 * p * m) * L := by gcongr
        _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primitive_twistedPsi_power_saving (hZ : PrimitiveZeroFreeHalfPlane) :
    ∃ C : ℝ, 0 < C ∧ ∀ (χ : PrimitiveComplexCharacter) (x : ℝ), 2 ≤ x →
      ‖twistedPsi χ.character x‖ ≤
        C * x ^ ((31 : ℝ) / 32) * Real.log ((χ.modulus : ℝ) * x) := by
  obtain ⟨D, hD, hbound⟩ := primitive_smoothed_estimate_of_zero_free hZ
  refine ⟨28 * D + 6, by positivity, ?_⟩
  intro χ x hx
  exact twistedPsi_bound_of_smoothed χ.character χ.positive hD (hbound χ) hx
end
section
open OAI.Ostmann
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def PrimitivePrimeCharacterEstimateWeak : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 2 ≤ y → ∀ q : ℕ, 0 < q →
    ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → χ.IsPrimitive →
      ‖∑ p ∈ ambientPrimes y, χ (p : ZMod q)‖ ≤
        C * y ^ ((31 : ℝ) / 32) * (Real.log (5 * (q : ℝ) * y)) ^ 2
end
section
open Finset Classical
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteWeightedEnergy {X : Type*} [Fintype X]
    (μ : X → ℝ) (f : X → ℂ) : ℝ := ∑ x, μ x * ‖f x‖ ^ 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteProductWeight {I : Type*} [Fintype I]
    {X : I → Type*} (μ : ∀ i, X i → ℝ) (x : ∀ i, X i) : ℝ := ∏ i, μ i (x i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteCoordinateLift {I : Type*} [DecidableEq I]
    {X : I → Type*} (i : I) (A : (X i → ℂ) → X i → ℂ)
    (f : (∀ j, X j) → ℂ) (x : ∀ j, X j) : ℂ :=
  let E := Equiv.piSplitAt i X
  A (fun y => f (E.symm (y, (E x).2))) (E x).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_product_weight_split {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} (μ : ∀ i, X i → ℝ) (i : I) (x : ∀ j, X j) :
    finiteProductWeight μ x = μ i (x i) * ∏ j : {j : I // j ≠ i}, μ j.val (x j.val) := by
  have h := Fintype.prod_subtype_mul_prod_subtype (fun j => j = i) (fun j => μ j (x j))
  have heq (j : {j : I // j = i}) : μ j.val (x j.val) = μ i (x i) := by
    rcases j with ⟨j, rfl⟩
    rfl
  simpa only [finiteProductWeight, Fintype.prod_unique, heq] using h.symm
section
variable
  {I : Type*}
  [sharedInstance1 : DecidableEq I]
  {X : I → Type*}
  (i : I)
include I sharedInstance1 X i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_lift_split  (A : (X i → ℂ) → X i → ℂ)
    (f : (∀ j, X j) → ℂ) (y : X i) (z : ∀ j : {j : I // j ≠ i}, X j.val) :
    finiteCoordinateLift i A f ((Equiv.piSplitAt i X).symm (y, z)) =
      A (fun y' => f ((Equiv.piSplitAt i X).symm (y', z))) y := by
  simp only [finiteCoordinateLift, Equiv.apply_symm_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_split_replace_eq_update  (x : ∀ j, X j) (y : X i) :
    (Equiv.piSplitAt i X).symm (y, (Equiv.piSplitAt i X x).2) = Function.update x i y := by
  funext j
  by_cases h : j = i
  · subst j
    simp [Equiv.piSplitAt]
  · simp [Equiv.piSplitAt, h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_lift_eq_update  (A : (X i → ℂ) → X i → ℂ)
    (f : (∀ j, X j) → ℂ) (x : ∀ j, X j) :
    finiteCoordinateLift i A f x = A (fun y => f (Function.update x i y)) (x i) := by
  unfold finiteCoordinateLift
  simp only [finite_split_replace_eq_update]
  rfl
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_product_energy_split {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, X i → ℝ)
    (i : I) (f : (∀ j, X j) → ℂ) :
    finiteWeightedEnergy (finiteProductWeight μ) f =
      ∑ z : (∀ j : {j : I // j ≠ i}, X j.val),
        (∏ j, μ j.val (z j)) *
          finiteWeightedEnergy (μ i) (fun y => f ((Equiv.piSplitAt i X).symm (y, z))) := by
  let E := Equiv.piSplitAt i X
  unfold finiteWeightedEnergy
  rw [← E.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro z hz
  rw [mul_sum]
  apply sum_congr rfl
  intro y hy
  rw [finite_product_weight_split μ i]
  have hE := E.apply_symm_apply (y, z)
  have hfirst : E.symm (y, z) i = y := congrArg Prod.fst hE
  have hrest : (fun j : {j : I // j ≠ i} => E.symm (y, z) j.val) = z :=
    congrArg Prod.snd hE
  have hprod : (∏ j : {j : I // j ≠ i}, μ j.val (E.symm (y, z) j.val)) =
      ∏ j, μ j.val (z j) := congrArg (fun q => ∏ j, μ j.val (q j)) hrest
  rw [hfirst, hprod]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_lift_energy_le {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, X i → ℝ)
    (hμ : ∀ i x, 0 ≤ μ i x) (i : I) (A : (X i → ℂ) → X i → ℂ) (C : ℝ)
    (hA : ∀ f, finiteWeightedEnergy (μ i) (A f) ≤ C * finiteWeightedEnergy (μ i) f)
    (f : (∀ j, X j) → ℂ) :
    finiteWeightedEnergy (finiteProductWeight μ) (finiteCoordinateLift i A f) ≤
      C * finiteWeightedEnergy (finiteProductWeight μ) f := by
  rw [finite_product_energy_split μ i, finite_product_energy_split μ i]
  simp_rw [finite_coordinate_lift_split]
  rw [mul_sum]
  apply sum_le_sum
  intro z hz
  calc
    _ ≤ (∏ j : {j : I // j ≠ i}, μ j.val (z j)) *
        (C * finiteWeightedEnergy (μ i) (fun y => f ((Equiv.piSplitAt i X).symm (y, z)))) :=
      mul_le_mul_of_nonneg_left (hA _) (prod_nonneg fun j _ => hμ _ _)
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteCoordinateCompose {I : Type*} [DecidableEq I]
    {X : I → Type*} (A : ∀ i, (X i → ℂ) → X i → ℂ) :
    List I → ((∀ i, X i) → ℂ) → ((∀ i, X i) → ℂ)
  | [], f => f
  | i :: is, f => finiteCoordinateLift i (A i) (finiteCoordinateCompose A is f)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_compose_energy_le {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, X i → ℝ)
    (hμ : ∀ i x, 0 ≤ μ i x) (A : ∀ i, (X i → ℂ) → X i → ℂ)
    (C : I → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hA : ∀ i f, finiteWeightedEnergy (μ i) (A i f) ≤ C i * finiteWeightedEnergy (μ i) f)
    (is : List I) (f : (∀ i, X i) → ℂ) :
    finiteWeightedEnergy (finiteProductWeight μ) (finiteCoordinateCompose A is f) ≤
      (is.map C).prod * finiteWeightedEnergy (finiteProductWeight μ) f := by
  induction is with
  | nil => simp [finiteCoordinateCompose]
  | cons i is ih =>
    calc
      _ ≤ C i * finiteWeightedEnergy (finiteProductWeight μ) (finiteCoordinateCompose A is f) :=
        finite_coordinate_lift_energy_le μ hμ i (A i) (C i) (hA i) _
      _ ≤ C i * ((is.map C).prod * finiteWeightedEnergy (finiteProductWeight μ) f) :=
        mul_le_mul_of_nonneg_left ih (hC i)
      _ = _ := by simp only [List.map_cons, List.prod_cons, mul_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteCoordinateFinsetAction {I : Type*} [DecidableEq I]
    {X : I → Type*} (A : ∀ i, (X i → ℂ) → X i → ℂ)
    (s : Finset I) (f : (∀ i, X i) → ℂ) : (∀ i, X i) → ℂ :=
  finiteCoordinateCompose A s.toList f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_finset_energy_le {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, X i → ℝ)
    (hμ : ∀ i x, 0 ≤ μ i x) (A : ∀ i, (X i → ℂ) → X i → ℂ)
    (C : I → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hA : ∀ i f, finiteWeightedEnergy (μ i) (A i f) ≤ C i * finiteWeightedEnergy (μ i) f)
    (s : Finset I) (f : (∀ i, X i) → ℂ) :
    finiteWeightedEnergy (finiteProductWeight μ) (finiteCoordinateFinsetAction A s f) ≤
      (∏ i ∈ s, C i) * finiteWeightedEnergy (finiteProductWeight μ) f := by
  simpa only [finiteCoordinateFinsetAction, prod_map_toList] using
    finite_coordinate_compose_energy_le μ hμ A C hC hA s.toList f
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthPermutationAverage_norm_sq_le {Z : Type*} {n : ℕ}
    (φ : (Fin n → Z) → ℂ) (q : Fin n → Z) :
    ‖birthPermutationAverage φ q‖ ^ 2 ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), ‖φ (fun j => q (σ j))‖ ^ 2 := by
  have hc : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by
    exact_mod_cast Fintype.card_pos
  have hsum := complex_row_weighted_cauchy (univ : Finset (Equiv.Perm (Fin n)))
    (fun _ => 1) (fun σ => φ (fun j => q (σ j))) (fun _ => 1) (by intros; norm_num)
  have hsum' : ‖∑ σ : Equiv.Perm (Fin n), φ (fun j => q (σ j))‖ ^ 2 ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
        ∑ σ : Equiv.Perm (Fin n), ‖φ (fun j => q (σ j))‖ ^ 2 := by
    simpa using hsum
  unfold birthPermutationAverage
  rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
  calc
    _ ≤ ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹) ^ 2 *
        ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
          ∑ σ : Equiv.Perm (Fin n), ‖φ (fun j => q (σ j))‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsum' (sq_nonneg _)
    _ = _ := by field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birth_permutation_weighted_energy_eq {Z : Type*} [Fintype Z] {n : ℕ}
    (W : (Fin n → Z) → ℝ) (φ : (Fin n → Z) → ℂ)
    (hW : ∀ q (σ : Equiv.Perm (Fin n)), W (fun j => q (σ j)) = W q)
    (σ : Equiv.Perm (Fin n)) :
    (∑ q : Fin n → Z, W q * ‖φ (fun j => q (σ j))‖ ^ 2) =
      ∑ q : Fin n → Z, W q * ‖φ q‖ ^ 2 := by
  have h := (birthAssignmentPermutation (α := Z) σ).sum_comp (fun q => W q * ‖φ q‖ ^ 2)
  simpa only [birthAssignmentPermutation, Equiv.coe_fn_mk, hW] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthPermutationAverage_energy_le {Z : Type*} [Fintype Z] {n : ℕ}
    (W : (Fin n → Z) → ℝ) (φ : (Fin n → Z) → ℂ)
    (hW0 : ∀ q, 0 ≤ W q)
    (hW : ∀ q (σ : Equiv.Perm (Fin n)), W (fun j => q (σ j)) = W q) :
    (∑ q : Fin n → Z, W q * ‖birthPermutationAverage φ q‖ ^ 2) ≤
      ∑ q : Fin n → Z, W q * ‖φ q‖ ^ 2 := by
  have hc : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  calc
    _ ≤ ∑ q : Fin n → Z, W q *
        ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin n), ‖φ (fun j => q (σ j))‖ ^ 2) :=
      sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (birthPermutationAverage_norm_sq_le φ q) (hW0 q)
    _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), ∑ q : Fin n → Z,
          W q * ‖φ (fun j => q (σ j))‖ ^ 2 := by
      rw [sum_comm]
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro q _
      apply sum_congr rfl
      intro σ _
      ring
    _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
        ∑ _σ : Equiv.Perm (Fin n), ∑ q : Fin n → Z, W q * ‖φ q‖ ^ 2 := by
      simp_rw [birth_permutation_weighted_energy_eq W φ hW]
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def boundedMemorySymmetrize {P Z : Type*} {t B : ℕ}
    (f : BoundedOrderedState P Z t B → ℂ)
    (s : BoundedOrderedState P Z t B) : ℂ :=
  birthPermutationAverage (fun q => f (s.1, ⟨s.2.1, q⟩)) s.2.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem boundedMemorySymmetrize_symmetric {P Z : Type*} {t B : ℕ}
    (f : BoundedOrderedState P Z t B → ℂ) :
    BoundedOrderedSymmetric (boundedMemorySymmetrize f) := by
  intro active N q τ
  exact birthPermutationAverage_invariant (fun q => f (active, ⟨N, q⟩)) q τ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem boundedMemorySymmetrize_eq_self {P Z : Type*} {t B : ℕ}
    (f : BoundedOrderedState P Z t B → ℂ) (hf : BoundedOrderedSymmetric f) :
    boundedMemorySymmetrize f = f := by
  funext s
  have hc : (Fintype.card (Equiv.Perm (Fin s.2.1.val)) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hs (σ : Equiv.Perm (Fin s.2.1.val)) :
      f (s.1, ⟨s.2.1, fun j => s.2.2 (σ j)⟩) = f s := hf s.1 s.2.1 s.2.2 σ
  unfold boundedMemorySymmetrize birthPermutationAverage
  simp_rw [hs]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
section
variable
  {P Z : Type*}
  [sharedInstance1 : Fintype P]
  [sharedInstance2 : Fintype Z]
  {t B : ℕ}
  (μ : P → ℝ)
  (ν : Z → ℝ)
  (hμ : ∀ p, 0 ≤ μ p)
  (hν : ∀ z, 0 ≤ ν z)
include P Z sharedInstance1 sharedInstance2 t B μ ν hμ hν
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem boundedMemorySymmetrize_energy_le
    (f : BoundedOrderedState P Z t B → ℂ) :
    (∑ s : BoundedOrderedState P Z t B,
      boundedOrderedStateWeight μ ν s * ‖boundedMemorySymmetrize f s‖ ^ 2) ≤
    ∑ s : BoundedOrderedState P Z t B, boundedOrderedStateWeight μ ν s * ‖f s‖ ^ 2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply sum_le_sum
  intro active _
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  apply sum_le_sum
  intro N _
  apply birthPermutationAverage_energy_le
    (fun q => boundedOrderedStateWeight μ ν (active, ⟨N, q⟩))
    (fun q => f (active, ⟨N, q⟩))
  · intro q
    exact boundedOrderedStateWeight_nonneg μ ν hμ hν _
  · intro q σ
    unfold boundedOrderedStateWeight boundedOrderedMemoryWeight
    rw [Equiv.prod_comp σ (fun j => ν (q j))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem boundedMemorySymmetrize_transfer_energy_le  {C : ℝ} (hC : 0 ≤ C)
    (T : (BoundedOrderedState P Z t B → ℂ) → BoundedOrderedState P Z t B → ℂ)
    (hT : ∀ g, BoundedOrderedSymmetric g →
      (∑ s : BoundedOrderedState P Z t B, boundedOrderedStateWeight μ ν s * ‖T g s‖ ^ 2) ≤
        C * ∑ s : BoundedOrderedState P Z t B, boundedOrderedStateWeight μ ν s * ‖g s‖ ^ 2)
    (f : BoundedOrderedState P Z t B → ℂ) :
    (∑ s : BoundedOrderedState P Z t B,
      boundedOrderedStateWeight μ ν s * ‖T (boundedMemorySymmetrize f) s‖ ^ 2) ≤
      C * ∑ s : BoundedOrderedState P Z t B, boundedOrderedStateWeight μ ν s * ‖f s‖ ^ 2 :=
  (hT _ (boundedMemorySymmetrize_symmetric f)).trans
    (mul_le_mul_of_nonneg_left (boundedMemorySymmetrize_energy_le μ ν hμ hν f) hC)
end
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev ProductBoundedOrderedState {G : Type*} (P Z : G → Type*)
    (t : G → ℕ) (B : ℕ) :=
  ∀ g, BoundedOrderedState (P g) (Z g) (t g) B
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def productMemoryWeight {G : Type*} [Fintype G]
    {P Z : G → Type*} {t : G → ℕ} {B : ℕ}
    (μ : ∀ g, P g → ℝ) (ν : ∀ g, Z g → ℝ)
    (x : ProductBoundedOrderedState P Z t B) : ℝ :=
  ∏ g, boundedOrderedStateWeight (μ g) (ν g) (x g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def productTotalMemory {G : Type*} [Fintype G]
    {P Z : G → Type*} {t : G → ℕ} {B : ℕ}
    (x : ProductBoundedOrderedState P Z t B) : ℕ :=
  ∑ g, (x g).2.1.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def productMemoryCutoff {G : Type*} [Fintype G]
    {P Z : G → Type*} {t : G → ℕ} {B : ℕ} {K : Type*} [Zero K]
    (f : ProductBoundedOrderedState P Z t B → K)
    (x : ProductBoundedOrderedState P Z t B) : K :=
  if productTotalMemory x ≤ B then f x else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem productMemoryWeight_nonneg {G : Type*} [Fintype G]
    {P Z : G → Type*} {t : G → ℕ} {B : ℕ}
    (μ : ∀ g, P g → ℝ) (ν : ∀ g, Z g → ℝ)
    (hμ : ∀ g p, 0 ≤ μ g p) (hν : ∀ g z, 0 ≤ ν g z)
    (x : ProductBoundedOrderedState P Z t B) : 0 ≤ productMemoryWeight μ ν x :=
  prod_nonneg fun g _ => boundedOrderedStateWeight_nonneg (μ g) (ν g) (hμ g) (hν g) (x g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem productMemoryCutoff_norm_le {G : Type*} [Fintype G]
    {P Z : G → Type*} {t : G → ℕ} {B : ℕ}
    (f : ProductBoundedOrderedState P Z t B → ℂ)
    (x : ProductBoundedOrderedState P Z t B) : ‖productMemoryCutoff f x‖ ≤ ‖f x‖ := by
  unfold productMemoryCutoff
  split_ifs
  · exact le_rfl
  · simpa only [norm_zero] using norm_nonneg (f x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem productMemoryCutoff_energy_le {G : Type*} [Fintype G] [DecidableEq G]
    {P Z : G → Type*} [∀ g, Fintype (P g)] [∀ g, Fintype (Z g)]
    {t : G → ℕ} {B : ℕ}
    (μ : ∀ g, P g → ℝ) (ν : ∀ g, Z g → ℝ)
    (hμ : ∀ g p, 0 ≤ μ g p) (hν : ∀ g z, 0 ≤ ν g z)
    (f : ProductBoundedOrderedState P Z t B → ℂ) :
    (∑ x : ProductBoundedOrderedState P Z t B,
      productMemoryWeight μ ν x * ‖productMemoryCutoff f x‖ ^ 2) ≤
      ∑ x : ProductBoundedOrderedState P Z t B, productMemoryWeight μ ν x * ‖f x‖ ^ 2 := by
  apply sum_le_sum
  intro x hx
  apply mul_le_mul_of_nonneg_left _ (productMemoryWeight_nonneg μ ν hμ hν x)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (productMemoryCutoff_norm_le f x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem productMemoryCutoff_idempotent {G : Type*} [Fintype G]
    {P Z : G → Type*} {t : G → ℕ} {B : ℕ} {K : Type*} [Zero K]
    (f : ProductBoundedOrderedState P Z t B → K) :
    productMemoryCutoff (productMemoryCutoff f) = productMemoryCutoff f := by
  funext x
  unfold productMemoryCutoff
  split_ifs <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def productMemoryPermuteAt {G : Type*} [DecidableEq G]
    {P Z : G → Type*} {t : G → ℕ} {B : ℕ}
    (x : ProductBoundedOrderedState P Z t B) (g : G)
    (τ : Equiv.Perm (Fin (x g).2.1.val)) : ProductBoundedOrderedState P Z t B :=
  Function.update x g ((x g).1, ⟨(x g).2.1, (x g).2.2 ∘ τ⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem productTotalMemory_permuteAt {G : Type*} [Fintype G] [DecidableEq G]
    {P Z : G → Type*} {t : G → ℕ} {B : ℕ}
    (x : ProductBoundedOrderedState P Z t B) (g : G)
    (τ : Equiv.Perm (Fin (x g).2.1.val)) :
    productTotalMemory (productMemoryPermuteAt x g τ) = productTotalMemory x := by
  apply sum_congr rfl
  intro h hh
  by_cases heq : h = g
  · subst h
    simp [productMemoryPermuteAt]
  · simp [productMemoryPermuteAt, heq]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ProductMemorySymmetric {G : Type*} [DecidableEq G]
    {P Z : G → Type*} {t : G → ℕ} {B : ℕ} {K : Type*}
    (f : ProductBoundedOrderedState P Z t B → K) : Prop :=
  ∀ x g τ, f (productMemoryPermuteAt x g τ) = f x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem productMemoryCutoff_symmetric {G : Type*} [Fintype G] [DecidableEq G]
    {P Z : G → Type*} {t : G → ℕ} {B : ℕ} {K : Type*} [Zero K]
    (f : ProductBoundedOrderedState P Z t B → K) (hf : ProductMemorySymmetric f) :
    ProductMemorySymmetric (productMemoryCutoff f) := by
  intro x g τ
  simp only [productMemoryCutoff, productTotalMemory_permuteAt, hf x g τ]
end
section
open Finset Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidatePHarmonicTerm (s L q : ℝ) (n : ℕ) : ℝ :=
  oneMarkedGroupTerm (candidatePIndices s L) (candidatePBand (s * L)) q
    (fun j => ∑ p ∈ candidatePBand (s * L) j, 1 / (p : ℝ)) n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateSmallPHarmonicMass (s L q X : ℝ) : ℝ :=
  ∑' n : Nat.factoredNumbers ((candidatePIndices s L).biUnion (candidatePBand (s * L))),
    if (n.val : ℝ) < X then candidatePHarmonicTerm s L q n.val else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_P_harmonic_summable {s L : ℝ} (hsL : 0 ≤ s * L) (q : ℝ) :
    Summable (fun n : Nat.factoredNumbers ((candidatePIndices s L).biUnion (candidatePBand (s * L))) =>
      candidatePHarmonicTerm s L q n.val) := by
  have hpair := pairwise_disjoint_dyadicPrimeBand (s := s * L) (lower := (3/2 : ℝ))
    (upper := (9/5 : ℝ)) hsL (by norm_num) (by norm_num)
  exact (one_marked_groups_summable_and_sum (candidatePIndices s L) (candidatePBand (s * L))
    (fun i _ j _ hij => hpair hij) (fun _ _ _ hp => (mem_filter.mp hp).2) q _).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_small_P_harmonic_summable {s L : ℝ} (hsL : 0 ≤ s * L) (q X : ℝ) :
    Summable (fun n : Nat.factoredNumbers ((candidatePIndices s L).biUnion (candidatePBand (s * L))) =>
      if (n.val : ℝ) < X then candidatePHarmonicTerm s L q n.val else 0) := by
  simpa only [Set.indicator, Set.mem_ofPred_eq] using!
    (candidate_P_harmonic_summable hsL q).indicator {n | (n.val : ℝ) < X}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_P_small_add_tail {s L : ℝ} (hsL : 0 ≤ s * L) (q X : ℝ) :
    candidateSmallPHarmonicMass s L q X + candidateMarkedSmoothTail s L q 1 X =
      candidateOneMarkedHarmonicMass s L q := by
  have hsmall := candidate_small_P_harmonic_summable hsL q X
  have hbig : Summable (fun n : Nat.factoredNumbers ((candidatePIndices s L).biUnion (candidatePBand (s * L))) =>
      if X ≤ (n.val : ℝ) then candidatePHarmonicTerm s L q n.val else 0) := by
    simpa only [Set.indicator, Set.mem_ofPred_eq] using!
      (candidate_P_harmonic_summable hsL q).indicator {n | X ≤ (n.val : ℝ)}
  change (∑' n : Nat.factoredNumbers ((candidatePIndices s L).biUnion (candidatePBand (s * L))),
    if (n.val : ℝ) < X then candidatePHarmonicTerm s L q n.val else 0) +
    (∑' n : Nat.factoredNumbers ((candidatePIndices s L).biUnion (candidatePBand (s * L))),
    if X ≤ (n.val : ℝ) then candidatePHarmonicTerm s L q n.val else 0) = _
  rw [← hsmall.tsum_add hbig]
  apply tsum_congr
  intro n
  by_cases hn : (n.val : ℝ) < X
  · simp only [hn, not_le.mpr hn, if_true, if_false, add_zero, candidatePHarmonicTerm]
  · simp only [hn, le_of_not_gt hn, if_true, if_false, zero_add, candidatePHarmonicTerm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_small_P_harmonic_nonneg (s L q X : ℝ) (hq : 0 ≤ q) :
    0 ≤ candidateSmallPHarmonicMass s L q X := by
  apply tsum_nonneg
  intro n
  split_ifs
  · apply div_nonneg
    · exact marked_divisor_weight_nonneg _ _ hq _ _
        (fun _ _ => sum_nonneg (fun _ _ => by positivity)) _
    · exact Nat.cast_nonneg _
  · exact le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_small_P_half_mass {s q κ : ℝ}
    (hs : 0 < s) (hq0 : 0 ≤ q) (hq1 : q < 1) (hκ : 0 < κ) :
    ∀ᶠ L : ℝ in atTop,
      candidateOneMarkedHarmonicMass s L q / 2 ≤
        candidateSmallPHarmonicMass s L q (Real.exp (κ * L)) := by
  filter_upwards [eventually_candidate_one_marked_mass_ge_one hs hq0 hq1.le,
    eventually_candidate_marked_smooth_tail_power_saving hs hq0 hq1 hκ 1 1,
    eventually_ge_atTop (2 : ℝ)] with L hmass htail hL
  have hL0 : 0 < L := by linarith
  have hpart := candidate_P_small_add_tail (mul_nonneg hs.le hL0.le) q (Real.exp (κ * L))
  have hhalf : L^(-(1 : ℝ)) ≤ 1/2 := by
    rw [Real.rpow_neg_one]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hL
  linarith
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_slot_tuple_harmonic_sum {I : Type*} [Fintype I] [DecidableEq I]
    (choices : I → Finset ℕ) :
    (∑ x : ∀ i, choices i, 1 / (orderedSlotProduct choices x : ℝ)) =
      ∏ i, ∑ p ∈ choices i, 1 / (p : ℝ) := by
  classical
  simp_rw [orderedSlotProduct, Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
  calc
    _ = ∏ i, ∑ p : choices i, (p.val : ℝ)⁻¹ :=
      (Fintype.prod_sum (fun i (p : choices i) => (p.val : ℝ)⁻¹)).symm
    _ = _ := prod_congr rfl (fun i _ => Finset.sum_coe_sort (choices i) (fun p => (p : ℝ)⁻¹))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_slot_harmonic_eq_tuple_sum {I : Type*} [Fintype I] [DecidableEq I]
    (choices : I → Finset ℕ) (normalization : ℝ) :
    (∑' n : ℕ, orderedSlotWeight choices normalization n / (n : ℝ)) =
      ∑ x : ∀ i, choices i, (1 / (orderedSlotProduct choices x : ℝ)) / normalization := by
  rw [ordered_slot_harmonic_sum, ← ordered_slot_tuple_harmonic_sum choices, sum_div]
end
section
open Finset Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidatePrefixRestChoices (c L eps : ℝ) (r jStar J : ℕ) (hr : 0 < r)
    (slot : {slot : (candidateQIndices c L) × Fin r // slot ≠ candidateFreeSlot c L r hr}) : Finset ℕ :=
  candidatePrefixChoices c L eps r jStar J slot.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidatePrefixRestHarmonicMass (c L eps : ℝ) (r jStar J : ℕ) (hr : 0 < r) : ℝ :=
  ∑' n : ℕ,
    orderedSlotWeight
      (candidatePrefixRestChoices c L eps r jStar J hr)
      ((r.factorial : ℝ)^(candidateQIndices c L).card) n / (n : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_free_slot_not_in_prefix (c L : ℝ) (r J : ℕ) (hr : 0 < r) :
    candidateFreeSlot c L r hr ∉ candidatePrefixSlots c L r J := by
  simp [candidateFreeSlot, candidatePrefixSlots]
section
variable
  (c L eps : ℝ)
  (r jStar J : ℕ)
  (hr : 0 < r)
include c L eps r jStar J hr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_prefix_free_choice
    (hJ : J < jStar) :
    candidatePrefixChoices c L eps r jStar J (candidateFreeSlot c L r hr) = candidateQBand (c * L) 0 := by
  rw [candidatePrefixChoices, restrictedSlotChoices,
    if_neg (candidate_free_slot_not_in_prefix c L r J hr)]
  have hnot : (0 : ℕ) ≠ jStar := by omega
  simp only [candidateQSlotChoices, candidateFreeSlot, hnot, false_and, if_false]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_prefix_mass_free_factor
    (hJ : J < jStar) :
    candidatePrefixHarmonicMass c L eps r jStar J =
      (∑ p ∈ candidateQBand (c * L) 0, 1 / (p : ℝ)) *
        candidatePrefixRestHarmonicMass c L eps r jStar J hr := by
  have h := ordered_slot_harmonic_split (candidatePrefixChoices c L eps r jStar J)
    (candidateFreeSlot c L r hr) ((r.factorial : ℝ)^(candidateQIndices c L).card)
  rw [candidate_prefix_free_choice c L eps r jStar J hr hJ] at h
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_prefix_rest_mass_nonneg  :
    0 ≤ candidatePrefixRestHarmonicMass c L eps r jStar J hr := by
  apply tsum_nonneg
  intro n
  exact div_nonneg (ordered_slot_weight_nonneg _ (by positivity) n) (Nat.cast_nonneg n)
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_prefix_rest_mass_fraction {c eps : ℝ} (hc : 0 < c)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1/10) (r J : ℕ) (hr : 0 < r) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ᶠ L : ℝ in atTop, ∀ jStar : ℕ, J < jStar →
      rho * candidateQHarmonicMass c L r jStar ≤
        candidatePrefixRestHarmonicMass c L eps r jStar J hr := by
  obtain ⟨rho, hrho, hmass⟩ := exists_candidate_prefix_harmonic_fraction hc heps0 heps1 r J
  obtain ⟨v, V, _, hV, hband⟩ := exists_candidateQBands_bounds hc
  refine ⟨rho / V, div_pos hrho hV, ?_⟩
  filter_upwards [hmass, hband] with L hm hb
  intro jStar hJ
  have hzero : 0 ∈ candidateQIndices c L := by simp [candidateQIndices]
  have hupper := (hb.2.2 0 hzero).2.2.2
  have h := hm jStar hJ
  rw [candidate_prefix_mass_free_factor c L eps r jStar J hr hJ] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right hupper
    (candidate_prefix_rest_mass_nonneg c L eps r jStar J hr))
  calc
    (rho / V) * candidateQHarmonicMass c L r jStar =
        (rho * candidateQHarmonicMass c L r jStar) / V := by ring
    _ ≤ _ := (div_le_iff₀ hV).mpr (by simpa only [mul_comm V] using h')
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem indexed_free_prime_mass_lower {T : Type*} [Fintype T]
    (S P : Finset ℕ) (W : ℕ → ℝ) (R : T → ℕ) (N X H : ℝ)
    (hN : 0 ≤ N) (hW : ∀ n ∈ S, 0 ≤ W n)
    (hcount : ∀ n ∈ S, ∀ t : T,
      (X / ((n * R t : ℕ) : ℝ)) * H ≤
        ((primeProductWindow P ((n * R t : ℕ) : ℝ) X).card : ℝ)) :
    X * H * (∑ n ∈ S, W n / (n : ℝ)) *
      (∑ t : T, (1 / (R t : ℝ)) / N) ≤
      ∑ n ∈ S, ∑ t : T,
        (W n / N) * ((primeProductWindow P ((n * R t : ℕ) : ℝ) X).card : ℝ) := by
  classical
  calc
    _ = ∑ n ∈ S, ∑ t : T,
        (W n / N) * ((X / ((n * R t : ℕ) : ℝ)) * H) := by
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro n hn
      apply sum_congr rfl
      intro t ht
      simp only [Nat.cast_mul, div_eq_mul_inv, mul_inv]
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro n hn
      apply sum_le_sum
      intro t ht
      exact mul_le_mul_of_nonneg_left (hcount n hn t) (div_nonneg (hW n hn) hN)
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primeProductWindow_card_eq_sum (P : Finset ℕ) (R X : ℝ) :
    ((primeProductWindow P R X).card : ℝ) =
      ∑ p : P, if X < (p.val : ℝ) * R ∧ (p.val : ℝ) * R ≤ 16 * X then (1 : ℝ) else 0 := by
  classical
  have hsum := sum_coe_sort P (fun p => if X < (p : ℝ) * R ∧ (p : ℝ) * R ≤ 16 * X then (1 : ℝ) else 0)
  rw [hsum]
  simp only [primeProductWindow, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_slot_weight_window_sum {I : Type*} [Fintype I] [DecidableEq I]
    (choices : I → Finset ℕ) (normalization : ℝ) (S : Finset ℕ) :
    (∑ n ∈ S, orderedSlotWeight choices normalization n) =
      ∑ x : ∀ i, choices i,
        if orderedSlotProduct choices x ∈ S then 1 / normalization else 0 := by
  classical
  simp only [orderedSlotWeight]
  rw [sum_comm]
  apply sum_congr
  · ext x
    simp
  · intro x _
    simp
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_slot_product_sum_mono {I : Type*} [Fintype I] [DecidableEq I]
    (A B : I → Finset ℕ) (hAB : ∀ i, A i ⊆ B i) (F : ℕ → ℝ)
    (hF : ∀ n, 0 ≤ F n) :
    (∑ x : ∀ i, A i, F (orderedSlotProduct A x)) ≤
      ∑ y : ∀ i, B i, F (orderedSlotProduct B y) := by
  classical
  let f : (∀ i, A i) → (∀ i, B i) := fun x i => ⟨(x i).val, hAB i (x i).property⟩
  have hf : Function.Injective f := by
    intro x y hxy
    funext i
    exact Subtype.ext (congrArg (fun z => (z i).val) hxy)
  calc
    _ = ∑ y ∈ univ.image f, F (orderedSlotProduct B y) := by
      rw [sum_image]
      · rfl
      · intro x hx y hy hxy
        exact hf hxy
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun y _ _ => hF (orderedSlotProduct B y))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_slot_weight_mono {I : Type*} [Fintype I]
    (A B : I → Finset ℕ) (hAB : ∀ i, A i ⊆ B i)
    {N : ℝ} (hN : 0 ≤ N) (n : ℕ) :
    orderedSlotWeight A N n ≤ orderedSlotWeight B N n := by
  classical
  exact ordered_slot_product_sum_mono A B hAB
    (fun k => if k = n then 1 / N else 0) (fun k => by split_ifs <;> positivity)
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_unshared_iff_physical {G : Type*} {J ell : ℕ}
    (C : G → Finset (Fin J)) (g : G) (s : PhysicalSlots J ell) :
    repeatedBigUnshared C g s ↔ s ∈ physicalUnsharedSlots (ell := ell) (C g) := by
  classical
  cases s <;> simp [repeatedBigUnshared, physicalUnsharedSlots, physicalSharedSlots]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_target_mass_physical {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (b : ∀ g, P g → ℝ)
    (C : G → Finset (Fin J)) (target : RepeatedBigLists P J ell) :
    repeatedBigTargetMass V b C target =
      ∏ g, ∏ s ∈ physicalUnsharedSlots (ell := ell) (C g),
        tiltedPhysicalBirthLaw V g (b g) (target g s) := by
  classical
  apply prod_congr rfl
  intro g hg
  exact (prod_subtype (physicalUnsharedSlots (ell := ell) (C g))
    (fun s => (repeated_big_unshared_iff_physical C g s).symm)
    (fun s => tiltedPhysicalBirthLaw V g (b g) (target g s))).symm
end
section
open Finset
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  {P : G → Finset ℕ}
  {J ell : ℕ}
  (b : (g : G) → P g → ℝ)
  (C : G → Finset (Fin J))
  (source target : (g : G) → PhysicalSlots J ell → P g)
  {T Pmin : ℝ}
  (hT : 0 ≤ T)
  (hPmin : 0 < Pmin)
  (hp : ∀ g (p : P g), Pmin ≤ (p.val : ℝ))
  (hb : ∀ g (p : P g), b g p = 1 - T / (p.val : ℝ))
  (hsmall : ((2 * ∑ g, (ell + (C g).card) : ℕ) : ℝ) * T / Pmin ≤ 1 / 2)
include G sharedInstance1 P J ell b C source target T Pmin hT hPmin hp hb hsmall
end
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cleanHybridResidueDirection {S G : Type*} {Ps : S → Finset ℕ}
    {Pb : G → Finset ℕ} {N : G → ℕ} (p : FixedOrderedMemoryLabels Pb N) :
    ℤ →+ (PhysicalResidues Ps × FixedOrderedResidues p) where
  toFun n := (physicalResiduesOfInt Ps n, fixedOrderedResidueDirection p n)
  map_zero' := by
    apply Prod.ext
    · funext q
      exact Int.cast_zero
    · exact map_zero _
  map_add' a b := by
    apply Prod.ext
    · funext q
      exact Int.cast_add a b
    · exact map_add _ a b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_hybrid_residue_translation {S G : Type*} {Ps : S → Finset ℕ}
    {Pb : G → Finset ℕ} {N : G → ℕ} (p : FixedOrderedMemoryLabels Pb N)
    (r : PhysicalResidues Ps × FixedOrderedResidues p) (n : ℤ) :
    r + cleanHybridResidueDirection p n =
      (physicalTranslateResidues r.1 n, fixedOrderedResidueTranslate p r.2 n) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanHybridCoreCoefficient {S G : Type*} [Fintype S] [Fintype G]
    {Ps : S → Finset ℕ} {Pb : G → Finset ℕ} {J ell : ℕ}
    (Vb : G → ℝ) (b : ∀ g, Pb g → ℝ) (C : G → Finset (Fin J)) (ζ θ : ℝ) (k : ℤ)
    (K : RepeatedBigLists Pb J ell → RepeatedBigLists Pb J ell → PhysicalAuxLabels Pb C → ℂ)
    (d : PhysicalSharedLists Ps J) (aux : PhysicalAuxLabels Pb C)
    (source target : RepeatedBigLists Pb J ell) : ℂ :=
  repeatedBigKernel Vb b C ζ K aux source target *
    physicalReturnPhase θ (cleanHybridStep k C source aux d) *
    physicalPhase ζ (physicalSharedProduct d)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanHybridCoreAction {S G : Type*} [Fintype S] [Fintype G]
    {Ps : S → Finset ℕ} {Pb : G → Finset ℕ} {J ell : ℕ} {N : G → ℕ}
    (Vb : G → ℝ) (b : ∀ g, Pb g → ℝ) (C : G → Finset (Fin J)) (ζ θ : ℝ) (k : ℤ)
    (p : FixedOrderedMemoryLabels Pb N)
    (K : RepeatedBigLists Pb J ell → RepeatedBigLists Pb J ell → PhysicalAuxLabels Pb C → ℂ)
    (d : PhysicalSharedLists Ps J)
    (f : RepeatedBigLists Pb J ell → (PhysicalResidues Ps × FixedOrderedResidues p) → ℂ)
    (source : RepeatedBigLists Pb J ell) (r : PhysicalResidues Ps × FixedOrderedResidues p) : ℂ :=
  ∑ aux, ∑ target, cleanHybridCoreCoefficient Vb b C ζ θ k K d aux source target *
    f target (physicalTranslateResidues r.1 (cleanHybridStep k C source aux d),
      fixedOrderedResidueTranslate p r.2 (cleanHybridStep k C source aux d))
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_weighted_sum_cauchy {X : Type*} (s : Finset X)
    (μ : X → ℝ) (hμ : ∀ x ∈ s, 0 ≤ μ x) (f : X → ℂ) :
    ‖∑ x ∈ s, (μ x : ℂ) * f x‖ ^ 2 ≤
      (∑ x ∈ s, μ x) * ∑ x ∈ s, μ x * ‖f x‖ ^ 2 := by
  have h := complex_row_weighted_cauchy s (fun x => (μ x : ℂ)) f (fun _ => 1)
    (fun _ _ => by norm_num)
  simp only [Complex.norm_real, Real.norm_eq_abs, mul_one, div_one] at h
  have ha : ∀ x ∈ s, |μ x| = μ x := fun x hx => abs_of_nonneg (hμ x hx)
  simpa only [Finset.sum_congr rfl ha,
    Finset.sum_congr rfl (fun x hx => congrArg (fun a => a * ‖f x‖ ^ 2) (ha x hx))] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_weighted_fiber_energy_le {X Y : Type*} [Fintype X]
    (values : Finset Y) (π : X → Y) (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (f : X → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hmass : ∀ y ∈ values, (∑ x ∈ Finset.univ.filter (fun x => π x = y), μ x) ≤ B) :
    (∑ y ∈ values, ‖∑ x ∈ Finset.univ.filter (fun x => π x = y), (μ x : ℂ) * f x‖ ^ 2) ≤
      B * ∑ x, μ x * ‖f x‖ ^ 2 := by
  have hc (y : Y) (hy : y ∈ values) :
      ‖∑ x ∈ Finset.univ.filter (fun x => π x = y), (μ x : ℂ) * f x‖ ^ 2 ≤
      B * ∑ x ∈ Finset.univ.filter (fun x => π x = y), μ x * ‖f x‖ ^ 2 := by
    exact (finite_weighted_sum_cauchy _ μ (fun x _ => hμ x) f).trans
      (mul_le_mul_of_nonneg_right (hmass y hy)
        (Finset.sum_nonneg (fun x _ => mul_nonneg (hμ x) (sq_nonneg _))))
  calc
    _ ≤ ∑ y ∈ values, B * ∑ x ∈ Finset.univ.filter (fun x => π x = y), μ x * ‖f x‖ ^ 2 :=
      Finset.sum_le_sum hc
    _ = B * ∑ x, ∑ y ∈ values, if π x = y then μ x * ‖f x‖ ^ 2 else 0 := by
      simp only [Finset.sum_filter]
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ B * ∑ x, μ x * ‖f x‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hB
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : π x ∈ values
      · simp [Finset.sum_ite_eq, hx]
      · simp [Finset.sum_ite_eq, hx, mul_nonneg (hμ x) (sq_nonneg _)]
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_reciprocal_prime_sum_Ioc_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    {m n : ℕ} (hm : 1 ≤ m) {B : ℝ} (hB : 0 ≤ B)
    (hprefix : ∀ k ∈ Finset.Icc m n, ‖twistedTheta χ k‖ ≤ B) :
    ‖∑ p ∈ (Finset.Ioc m n).filter Nat.Prime,
      (1 / (p : ℝ)) • χ (p : ZMod q)‖ ≤
      2 * (1 / ((m + 1 : ℕ) * Real.log (m + 1 : ℕ))) * B := by
  classical
  by_cases hmn : m < n
  · have hpos : ∀ i : ℕ, m + 1 ≤ i → 0 < (i : ℝ) := by
      intro i hi
      exact_mod_cast (show 0 < i by omega)
    have hlog : ∀ i : ℕ, m + 1 ≤ i → 0 < Real.log i := by
      intro i hi
      apply Real.log_pos
      exact_mod_cast (show 1 < i by omega)
    have hf : ∀ i ∈ Finset.Icc (m + 1) n, 0 ≤ 1 / ((i : ℝ) * Real.log i) := by
      intro i hi
      exact (one_div_pos.mpr (mul_pos (hpos i (Finset.mem_Icc.mp hi).1)
        (hlog i (Finset.mem_Icc.mp hi).1))).le
    have hanti : AntitoneOn (fun i : ℕ => 1 / ((i : ℝ) * Real.log i))
        (Set.Icc (m + 1) n) := by
      intro i hi j hj hij
      apply one_div_le_one_div_of_le (mul_pos (hpos i hi.1) (hlog i hi.1))
      apply mul_le_mul (by exact_mod_cast hij)
        (Real.log_le_log (hpos i hi.1) (by exact_mod_cast hij)) (hlog i hi.1).le
        (hpos j hj.1).le
    have hab := norm_sum_Ioc_smul_le_of_antitone
      (fun i : ℕ => 1 / ((i : ℝ) * Real.log i)) (primeLogTerm χ)
      hmn hf hanti (fun k hk => by
        rw [sum_primeLogTerm_range]
        exact hprefix k hk)
    have heq : (∑ i ∈ Finset.Ioc m n,
        (1 / ((i : ℝ) * Real.log i)) • primeLogTerm χ i) =
        ∑ p ∈ (Finset.Ioc m n).filter Nat.Prime,
          (1 / (p : ℝ)) • χ (p : ZMod q) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hp : i.Prime
      · simp only [primeLogTerm, hp, ↓reduceIte]
        rw [← Complex.real_smul, smul_smul]
        congr 1
        field_simp [(hlog i (by have := (Finset.mem_Ioc.mp hi).1; omega)).ne']
      · simp [primeLogTerm, hp]
    rwa [heq] at hab
  · simp only [Finset.Ioc_eq_empty_of_le (by omega : n ≤ m), Finset.filter_empty,
      Finset.sum_empty, norm_zero]
    have hlog : 0 ≤ Real.log (m + 1 : ℕ) := Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ m + 1 by omega))
    positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_reciprocal_prime_sum_real_Ioc_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x y B : ℝ} (hx : 2 ≤ x) (hB : 0 ≤ B)
    (hprefix : ∀ k ∈ Finset.Icc ⌊x⌋₊ ⌊y⌋₊, ‖twistedTheta χ k‖ ≤ B) :
    ‖∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime,
      (1 / (p : ℝ)) • χ (p : ZMod q)‖ ≤ 2 * (1 / (x * Real.log x)) * B := by
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hm : 1 ≤ ⌊x⌋₊ := by
    apply Nat.le_floor
    norm_num
    linarith
  have hmx : x ≤ (⌊x⌋₊ + 1 : ℕ) := by
    exact_mod_cast (Nat.lt_floor_add_one x).le
  have hlog : Real.log x ≤ Real.log (⌊x⌋₊ + 1 : ℕ) := Real.log_le_log hx0 hmx
  have hinv : 1 / ((⌊x⌋₊ + 1 : ℕ) * Real.log (⌊x⌋₊ + 1 : ℕ)) ≤
      1 / (x * Real.log x) := by
    apply one_div_le_one_div_of_le (mul_pos hx0 hlogx)
    exact mul_le_mul hmx hlog hlogx.le (hx0.le.trans hmx)
  exact (norm_reciprocal_prime_sum_Ioc_le χ hm hB hprefix).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (by norm_num)) hB)
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_sum_real_Ioc_le_of_dyadic_bound
    (f : ℕ → ℂ) (A : ℝ → ℝ) {K r : ℝ}
    (hK : 0 ≤ K) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hA : ∀ x : ℝ, 2 ≤ x → 0 ≤ A x)
    (hscale : ∀ x : ℝ, 2 ≤ x → A (2 * x) ≤ r * A x)
    (hlocal : ∀ x y : ℝ, 2 ≤ x → x ≤ y → y ≤ 2 * x →
      ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, f n‖ ≤ K * A x)
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, f n‖ ≤ (K / (1 - r)) * A x := by
  have hd : 0 < 1 - r := by linarith
  have hKd : 0 ≤ K / (1 - r) := div_nonneg hK hd.le
  have hKK : K ≤ K / (1 - r) := by
    apply (le_div_iff₀ hd).mpr
    nlinarith
  have hall : ∀ N : ℕ, ∀ a b : ℝ, 2 ≤ a → a ≤ b → b ≤ (2 : ℝ) ^ N * a →
      ‖∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f n‖ ≤ (K / (1 - r)) * A a := by
    intro N
    induction N with
    | zero =>
        intro a b ha hab hb
        have he : b = a := le_antisymm (by simpa using hb) hab
        subst b
        simpa [Finset.Ioc_self] using mul_nonneg hKd (hA a ha)
    | succ N ih =>
        intro a b ha hab hb
        by_cases hshort : b ≤ 2 * a
        · exact (hlocal a b ha hab hshort).trans
            (mul_le_mul_of_nonneg_right hKK (hA a ha))
        · have ha0 : 0 < a := by linarith
          have ha2 : 2 ≤ 2 * a := by linarith
          have h2b : 2 * a ≤ b := (lt_of_not_ge hshort).le
          have hb' : b ≤ (2 : ℝ) ^ N * (2 * a) := by
            calc
              b ≤ (2 : ℝ) ^ (N + 1) * a := hb
              _ = _ := by rw [pow_succ]; ring
          have hfirst := hlocal a (2 * a) ha (by linarith) le_rfl
          have hrest := ih (2 * a) b ha2 h2b hb'
          rw [← Finset.sum_Ioc_consecutive f
            (Nat.floor_le_floor (by linarith : a ≤ 2 * a)) (Nat.floor_le_floor h2b)]
          calc
            _ ≤ ‖∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊2 * a⌋₊, f n‖ +
                ‖∑ n ∈ Finset.Ioc ⌊2 * a⌋₊ ⌊b⌋₊, f n‖ := norm_add_le _ _
            _ ≤ K * A a + (K / (1 - r)) * A (2 * a) := add_le_add hfirst hrest
            _ ≤ K * A a + (K / (1 - r)) * (r * A a) :=
              (add_le_add_right) (mul_le_mul_of_nonneg_left (hscale a ha) hKd) _
            _ = (K / (1 - r)) * A a := by field_simp; ring
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (y / x) (by norm_num : (1 : ℝ) < 2)
  apply hall N x y hx hxy
  exact ((div_lt_iff₀ (by linarith : 0 < x)).mp hN).le
end
section
section
variable
  {q : ℕ}
  (hq : 0 < q)
  (χ : DirichletCharacter ℂ q)
  (S : Finset ℕ)
  (hS : ∀ p ∈ S, p.Prime)
include q hq χ S hS
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_weighted_prime_sum_sub_primitive_le
    (w : ℕ → ℝ) {W : ℝ} (hW : 0 ≤ W)
    (hw : ∀ p ∈ S, 0 ≤ w p) (hwW : ∀ p ∈ S, w p ≤ W) :
    ‖(∑ p ∈ S, w p • χ (p : ZMod q)) -
      ∑ p ∈ S, w p • χ.primitiveCharacter (p : ZMod χ.conductor)‖ ≤
      W * (q.primeFactors.card : ℝ) := by
  classical
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ S, ‖w p • χ (p : ZMod q) -
        w p • χ.primitiveCharacter (p : ZMod χ.conductor)‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ S, if p ∈ q.primeFactors then W else 0 := by
      apply Finset.sum_le_sum
      intro p hp
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw p hp)]
      have he := primitive_prime_value_error hq χ (hS p hp)
      by_cases hmem : p ∈ q.primeFactors
      · rw [if_pos hmem] at he ⊢
        exact (mul_le_mul_of_nonneg_left he (hw p hp)).trans (by simpa using hwW p hp)
      · rw [if_neg hmem] at he ⊢
        exact (mul_le_mul_of_nonneg_left he (hw p hp)).trans (by simp)
    _ = W * ((S.filter fun p => p ∈ q.primeFactors).card : ℝ) := by
      rw [← Finset.sum_filter]
      simp [mul_comm]
    _ ≤ W * (q.primeFactors.card : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hW
      exact_mod_cast (Finset.card_le_card (show
        (S.filter fun p => p ∈ q.primeFactors) ⊆ q.primeFactors from
          fun p hp => (Finset.mem_filter.mp hp).2))
end
end
end Bounty
end
