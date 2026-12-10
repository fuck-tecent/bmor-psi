import Mathlib

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C1.Banded.
Source SHA256 5152b0ea7416287d388b9ff20d9b61f0809ba1bb324e890277ce248dd26e3f17; Git blob 139d098c57d340ea97624baadac20dc94b4c0447.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-! H-C1, banded kernels.  At the shift the position box has radius `2^18 R H`, but the kernel
of a transition vanishes unless the determinant of the two relative vectors is `< 10 H`, so it
only links neighbouring cells of a partition of the box by the slope `w₂ / τ(w)`.  The operator
norm is then at most 3 times the largest norm on the union of two neighbouring cells, and the
lattice-box argument of ChowlaRelativeUnlinkedOperatorNorm runs on such a union with a box of
the target size, so that no power of `R` enters the norm of one step. -/

namespace KcShiftTII.C1

open Finset

/-- Bilinear operator-norm bound on a finite set, as `OpBound` of
ChowlaRelativeUnlinkedOperatorNorm. -/
def OpBound {ι : Type*} (S : Finset ι) (K : ι → ι → ℂ) (N : ℝ) : Prop :=
  ∀ x y : ι → ℂ, ‖∑ w ∈ S, ∑ w' ∈ S, star (x w) * y w' * K w w'‖ ≤
    N * Real.sqrt (∑ w ∈ S, ‖x w‖ ^ 2) * Real.sqrt (∑ w ∈ S, ‖y w‖ ^ 2)

section Banded

variable {ι : Type*}

/-- The mass of `x` on the cell `i`. -/
noncomputable def cellMass (S : Finset ι) (cell : ι → ℤ) (x : ι → ℂ) (i : ℤ) : ℝ :=
  Real.sqrt (∑ w ∈ S.filter (fun w => cell w = i), ‖x w‖ ^ 2)

theorem cellMass_nonneg (S : Finset ι) (cell : ι → ℤ) (x : ι → ℂ) (i : ℤ) :
    0 ≤ cellMass S cell x i := Real.sqrt_nonneg _

theorem cellMass_sq (S : Finset ι) (cell : ι → ℤ) (x : ι → ℂ) (i : ℤ) :
    cellMass S cell x i ^ 2 = ∑ w ∈ S.filter (fun w => cell w = i), ‖x w‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem cellMass_eq_zero (S : Finset ι) (cell : ι → ℤ) (x : ι → ℂ) {i : ℤ}
    (hi : i ∉ S.image cell) : cellMass S cell x i = 0 := by
  unfold cellMass
  have : S.filter (fun w => cell w = i) = ∅ := by
    ext w
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hw hc
    exact hi (Finset.mem_image.mpr ⟨w, hw, hc⟩)
  rw [this, Finset.sum_empty, Real.sqrt_zero]

theorem sum_cellMass_sq (S : Finset ι) (cell : ι → ℤ) (x : ι → ℂ) :
    ∑ i ∈ S.image cell, cellMass S cell x i ^ 2 = ∑ w ∈ S, ‖x w‖ ^ 2 := by
  simp only [cellMass_sq]
  exact Finset.sum_fiberwise_of_maps_to (fun w hw => Finset.mem_image_of_mem cell hw) _

/-- One block of a banded kernel. -/
theorem block_bound [DecidableEq ι] (S : Finset ι) (K : ι → ι → ℂ) (N : ℝ) (cell : ι → ℤ)
    (hloc : ∀ m : ℤ, OpBound (S.filter (fun w => cell w = m ∨ cell w = m + 1)) K N)
    (x y : ι → ℂ) (i j : ℤ) (hij : |i - j| ≤ 1) :
    ‖∑ w ∈ S.filter (fun w => cell w = i), ∑ w' ∈ S.filter (fun w => cell w = j),
        star (x w) * y w' * K w w'‖ ≤
      N * cellMass S cell x i * cellMass S cell y j := by
  set m := min i j with hm
  set U := S.filter (fun w => cell w = m ∨ cell w = m + 1) with hU
  have hi : i = m ∨ i = m + 1 := by
    rcases abs_le.mp hij with ⟨h1, h2⟩
    omega
  have hj : j = m ∨ j = m + 1 := by
    rcases abs_le.mp hij with ⟨h1, h2⟩
    omega
  have hUi : U.filter (fun w => cell w = i) = S.filter (fun w => cell w = i) := by
    rw [hU, Finset.filter_filter]
    apply Finset.filter_congr
    intro w _
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by omega, h⟩
  have hUj : U.filter (fun w => cell w = j) = S.filter (fun w => cell w = j) := by
    rw [hU, Finset.filter_filter]
    apply Finset.filter_congr
    intro w _
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by omega, h⟩
  have hop : OpBound U K N := hloc m
  clear_value U
  let x' : ι → ℂ := fun w => if cell w = i then x w else 0
  let y' : ι → ℂ := fun w => if cell w = j then y w else 0
  have h := hop x' y'
  have hlhs : ∑ w ∈ U, ∑ w' ∈ U, star (x' w) * y' w' * K w w' =
      ∑ w ∈ S.filter (fun w => cell w = i), ∑ w' ∈ S.filter (fun w => cell w = j),
        star (x w) * y w' * K w w' := by
    rw [← hUi, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : cell w = i
    · simp only [hw, ite_true, x']
      rw [← hUj, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro w' _
      by_cases hw' : cell w' = j
      · simp [y', hw']
      · simp [y', hw']
    · simp [x', hw]
  have hx : ∑ w ∈ U, ‖x' w‖ ^ 2 = ∑ w ∈ S.filter (fun w => cell w = i), ‖x w‖ ^ 2 := by
    rw [← hUi, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : cell w = i <;> simp [x', hw]
  have hy : ∑ w ∈ U, ‖y' w‖ ^ 2 = ∑ w ∈ S.filter (fun w => cell w = j), ‖y w‖ ^ 2 := by
    rw [← hUj, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : cell w = j <;> simp [y', hw]
  rw [hlhs, hx, hy] at h
  simpa only [cellMass, mul_assoc] using h

/-- Cauchy--Schwarz for the shifted cell masses. -/
theorem shift_cs (T : Finset ℤ) (a b : ℤ → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hb0 : ∀ i, i ∉ T → b i = 0) (δ : ℤ) :
    ∑ i ∈ T, a i * b (i + δ) ≤
      Real.sqrt (∑ i ∈ T, a i ^ 2) * Real.sqrt (∑ i ∈ T, b i ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq T a (fun i => b (i + δ))
  have hshift : ∑ i ∈ T, b (i + δ) ^ 2 ≤ ∑ i ∈ T, b i ^ 2 := by
    have e : ∑ i ∈ T, b (i + δ) ^ 2 = ∑ j ∈ T.image (fun i => i + δ), b j ^ 2 := by
      rw [Finset.sum_image]
      intro i _ j _ h
      simpa using h
    rw [e]
    calc ∑ j ∈ T.image (fun i => i + δ), b j ^ 2
        = ∑ j ∈ (T.image (fun i => i + δ)).filter (fun j => j ∈ T), b j ^ 2 := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : j ∈ T
          · simp [hj]
          · simp [hj, hb0 j hj]
      _ ≤ ∑ j ∈ T, b j ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro j hj; exact (Finset.mem_filter.mp hj).2
          · intro j _ _; exact sq_nonneg _
  have hsum : 0 ≤ ∑ i ∈ T, a i * b (i + δ) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (ha i) (hb _))
  rw [← Real.sqrt_mul (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  apply Real.le_sqrt_of_sq_le
  calc (∑ i ∈ T, a i * b (i + δ)) ^ 2
      ≤ (∑ i ∈ T, a i ^ 2) * ∑ i ∈ T, b (i + δ) ^ 2 := hcs
    _ ≤ (∑ i ∈ T, a i ^ 2) * ∑ i ∈ T, b i ^ 2 :=
        mul_le_mul_of_nonneg_left hshift (Finset.sum_nonneg (fun i _ => sq_nonneg _))

/-- A banded kernel: if `K w w' ≠ 0` forces `|cell w - cell w'| ≤ 1`, and the bound `N` holds on
the union of any two neighbouring cells, then `3 N` bounds the kernel on all of `S`. -/
theorem opBound_banded [DecidableEq ι] (S : Finset ι) (K : ι → ι → ℂ) (N : ℝ) (hN : 0 ≤ N) (cell : ι → ℤ)
    (hband : ∀ w ∈ S, ∀ w' ∈ S, K w w' ≠ 0 → |cell w - cell w'| ≤ 1)
    (hloc : ∀ m : ℤ, OpBound (S.filter (fun w => cell w = m ∨ cell w = m + 1)) K N) :
    OpBound S K (3 * N) := by
  intro x y
  set T := S.image cell with hT
  set f : ι → ι → ℂ := fun w w' => star (x w) * y w' * K w w' with hf
  set B : ℤ → ℤ → ℂ := fun i j =>
    ∑ w ∈ S.filter (fun w => cell w = i), ∑ w' ∈ S.filter (fun w => cell w = j), f w w' with hB
  have hmaps : ∀ w ∈ S, cell w ∈ T := fun w hw => Finset.mem_image_of_mem cell hw
  -- decomposition into blocks
  have hdec : ∑ w ∈ S, ∑ w' ∈ S, f w w' = ∑ i ∈ T, ∑ j ∈ T, B i j := by
    have h1 : ∀ w, ∑ w' ∈ S, f w w' =
        ∑ j ∈ T, ∑ w' ∈ S.filter (fun w' => cell w' = j), f w w' := fun w =>
      (Finset.sum_fiberwise_of_maps_to hmaps (f w)).symm
    simp_rw [h1]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  -- blocks far from the diagonal vanish
  have hfar : ∀ i j, 1 < |i - j| → B i j = 0 := by
    intro i j hij
    apply Finset.sum_eq_zero
    intro w hw
    apply Finset.sum_eq_zero
    intro w' hw'
    obtain ⟨hwS, hwi⟩ := Finset.mem_filter.mp hw
    obtain ⟨hw'S, hw'j⟩ := Finset.mem_filter.mp hw'
    by_contra hne
    have hK : K w w' ≠ 0 := by
      intro h0; apply hne; simp [hf, h0]
    have := hband w hwS w' hw'S hK
    rw [hwi, hw'j] at this
    linarith
  set a := cellMass S cell x with ha
  set b := cellMass S cell y with hb
  have hblock : ∀ i j, ‖B i j‖ ≤ if |i - j| ≤ 1 then N * a i * b j else 0 := by
    intro i j
    split_ifs with h
    · exact block_bound S K N cell hloc x y i j h
    · rw [hfar i j (lt_of_not_ge h), norm_zero]
  have hb0 : ∀ j, j ∉ T → b j = 0 := fun j hj => cellMass_eq_zero S cell y hj
  -- the three diagonals
  have hrow : ∀ i, ∑ j ∈ T, (if |i - j| ≤ 1 then N * a i * b j else 0) ≤
      N * a i * (b (i + -1) + b (i + 0) + b (i + 1)) := by
    intro i
    have hsub : T.filter (fun j => |i - j| ≤ 1) ⊆ {i + -1, i + 0, i + 1} := by
      intro j hj
      have h := (Finset.mem_filter.mp hj).2
      rcases abs_le.mp h with ⟨h1, h2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [← Finset.sum_filter]
    calc ∑ j ∈ T.filter (fun j => |i - j| ≤ 1), N * a i * b j
        ≤ ∑ j ∈ ({i + -1, i + 0, i + 1} : Finset ℤ), N * a i * b j := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro j _ _
          exact mul_nonneg (mul_nonneg hN (cellMass_nonneg _ _ _ _)) (cellMass_nonneg _ _ _ _)
      _ = N * a i * (b (i + -1) + b (i + 0) + b (i + 1)) := by
          rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
          ring
  have hcs := fun δ => shift_cs T a b (cellMass_nonneg S cell x) (cellMass_nonneg S cell y) hb0 δ
  have hxa : Real.sqrt (∑ i ∈ T, a i ^ 2) = Real.sqrt (∑ w ∈ S, ‖x w‖ ^ 2) := by
    rw [ha, sum_cellMass_sq]
  have hyb : Real.sqrt (∑ i ∈ T, b i ^ 2) = Real.sqrt (∑ w ∈ S, ‖y w‖ ^ 2) := by
    rw [hb, sum_cellMass_sq]
  calc ‖∑ w ∈ S, ∑ w' ∈ S, star (x w) * y w' * K w w'‖
      = ‖∑ i ∈ T, ∑ j ∈ T, B i j‖ := by rw [← hdec]
    _ ≤ ∑ i ∈ T, ∑ j ∈ T, ‖B i j‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => norm_sum_le _ _))
    _ ≤ ∑ i ∈ T, ∑ j ∈ T, (if |i - j| ≤ 1 then N * a i * b j else 0) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hblock i j))
    _ ≤ ∑ i ∈ T, N * a i * (b (i + -1) + b (i + 0) + b (i + 1)) :=
        Finset.sum_le_sum (fun i _ => hrow i)
    _ = N * (∑ i ∈ T, a i * b (i + -1) + ∑ i ∈ T, a i * b (i + 0) +
          ∑ i ∈ T, a i * b (i + 1)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ ≤ N * (3 * (Real.sqrt (∑ i ∈ T, a i ^ 2) * Real.sqrt (∑ i ∈ T, b i ^ 2))) := by
        apply mul_le_mul_of_nonneg_left _ hN
        linarith [hcs (-1), hcs 0, hcs 1]
    _ = 3 * N * Real.sqrt (∑ w ∈ S, ‖x w‖ ^ 2) * Real.sqrt (∑ w ∈ S, ‖y w‖ ^ 2) := by
        rw [hxa, hyb]; ring

end Banded

end KcShiftTII.C1

end SourcePart001

