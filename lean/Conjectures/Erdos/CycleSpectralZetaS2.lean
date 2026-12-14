import Mathlib

open Finset

private noncomputable def cycleQuadratic {m : ℕ} (j : ZMod m) : ℂ :=
  (j.val : ℂ) * ((m : ℂ) - j.val)

private noncomputable def cycleEigenvalue (m j : ℕ) : ℂ :=
  4 * Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (m : ℂ)) ^ 2

private theorem sum_zmod_values {m : ℕ} [NeZero m] (f : ℕ → ℂ) :
    (∑ j : ZMod m, f j.val) = ∑ j ∈ range m, f j := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact Fin.sum_univ_eq_sum_range f (n + 1)

private theorem cycle_quadratic_even {m : ℕ} [NeZero m] :
    (cycleQuadratic : ZMod m → ℂ).Even := by
  intro j
  by_cases hj : j = 0
  · simp [hj]
  · simp only [cycleQuadratic, ZMod.neg_val, ite_eq_right hj, Nat.cast_sub (ZMod.val_le j)]
    ring

-- The forward difference has the same formula at the last residue.
private theorem cycle_quadratic_forward {m : ℕ} [NeZero m] (hm : 2 ≤ m) (j : ZMod m) :
    cycleQuadratic (j + 1) - cycleQuadratic j = (m : ℂ) - 2 * (j.val : ℂ) - 1 := by
  have h1 : (1 : ZMod m).val = 1 := ZMod.val_one'' (by omega)
  by_cases h : j.val + 1 < m
  · have hval : (j + 1).val = j.val + 1 := by
      rw [ZMod.val_add, h1, Nat.mod_eq_of_lt h]
    simp only [cycleQuadratic, hval, Nat.cast_add, Nat.cast_one]
    ring
  · have hj : j.val + 1 = m := by have := ZMod.val_lt j; omega
    have hval : (j + 1).val = 0 := by rw [ZMod.val_add, h1, hj, Nat.mod_self]
    have hcast : (j.val : ℂ) + 1 = (m : ℂ) := by exact_mod_cast hj
    simp only [cycleQuadratic, hval, Nat.cast_zero, zero_mul]
    rw [← hcast]
    ring

private theorem cycle_quadratic_laplacian {m : ℕ} [NeZero m] (hm : 2 ≤ m) (j : ZMod m) :
    2 * cycleQuadratic j - cycleQuadratic (j + 1) - cycleQuadratic (j - 1) =
      2 - (if j = 0 then 2 * (m : ℂ) else 0) := by
  have h1 : (1 : ZMod m).val = 1 := ZMod.val_one'' (by omega)
  by_cases hj : j = 0
  · subst j
    have hone : (1 : ZMod m) ≠ 0 := fun h => by
      exact Nat.zero_ne_one (by simpa only [h, ZMod.val_zero] using h1)
    have hcast : ((0 - (1 : ZMod m)).val : ℂ) = (m : ℂ) - 1 := by
      rw [zero_sub, ZMod.neg_val, ite_eq_right hone, h1, Nat.cast_sub (by omega : 1 ≤ m),
        Nat.cast_one]
    rw [ite_eq_left (rfl : (0 : ZMod m) = 0)]
    simp only [cycleQuadratic, ZMod.val_zero, Nat.cast_zero, zero_mul, mul_zero,
      zero_add, h1, Nat.cast_one, hcast]
    ring
  · have hle : 1 ≤ j.val := ZMod.val_pos.mpr hj
    have hsub : ((j - 1).val : ℂ) = (j.val : ℂ) - 1 := by
      rw [ZMod.val_sub (by simpa only [h1] using hle), h1, Nat.cast_sub hle, Nat.cast_one]
    have hnext := cycle_quadratic_forward hm j
    have hprev := cycle_quadratic_forward hm (j - 1)
    rw [sub_add_cancel, hsub] at hprev
    rw [ite_eq_right hj, sub_zero]
    linear_combination hprev - hnext

private theorem dft_translate {m : ℕ} [NeZero m] (f : ZMod m → ℂ) (a k : ZMod m) :
    ZMod.dft (fun j => f (j + a)) k = ZMod.stdAddChar (a * k) * ZMod.dft f k := by
  simp only [ZMod.dft_apply, smul_eq_mul, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ (fun j => ?_)
  change _ = ZMod.stdAddChar (a * k) * (ZMod.stdAddChar (-((j + a) * k)) * f (j + a))
  rw [← mul_assoc, ← AddChar.map_add_eq_mul]
  rw [show a * k + -((j + a) * k) = -(j * k) by ring]

private theorem cycle_dft_laplacian {m : ℕ} [NeZero m] (hm : 2 ≤ m) (k : ZMod m)
    (hk : k ≠ 0) :
    (2 - ZMod.stdAddChar k - ZMod.stdAddChar (-k)) * ZMod.dft cycleQuadratic k =
      -2 * (m : ℂ) := by
  have hchar : ∑ j : ZMod m, ZMod.stdAddChar (-(j * k)) = 0 := by
    have hkneg : -k ≠ 0 := neg_ne_zero.mpr hk
    have hsum : ∑ j : ZMod m, ZMod.stdAddChar ((-k) * j) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m hkneg)
    simpa only [neg_mul, mul_comm k] using hsum
  let q : ZMod m → ℂ := cycleQuadratic
  calc
    _ = ZMod.dft (fun j => 2 * q j - q (j + 1) - q (j - 1)) k := by
      symm
      rw [show (fun j => 2 * q j - q (j + 1) - q (j - 1)) =
        ((fun j => (2 : ℂ) * q j) - (fun j => q (j + 1))) - (fun j => q (j + -1)) by
          funext j
          change 2 * q j - q (j + 1) - q (j - 1) = 2 * q j - q (j + 1) - q (j + -1)
          rw [sub_eq_add_neg j 1]]
      simp only [map_sub, Pi.sub_apply, ZMod.dft_const_mul, dft_translate, one_mul, neg_mul]
      change _ = (2 - ZMod.stdAddChar k - ZMod.stdAddChar (-k)) * ZMod.dft q k
      ring
    _ = ∑ j : ZMod m, ZMod.stdAddChar (-(j * k)) *
        (2 - (if j = 0 then 2 * (m : ℂ) else 0)) := by
      rw [ZMod.dft_apply]
      refine sum_congr rfl (fun j _ => ?_)
      rw [smul_eq_mul]
      exact congrArg (ZMod.stdAddChar (-(j * k)) * ·) (cycle_quadratic_laplacian hm j)
    _ = _ := by
      simp only [mul_sub, sum_sub_distrib, mul_ite, mul_zero, Fintype.sum_ite_eq', zero_mul,
        neg_zero, AddChar.map_zero_eq_one, one_mul]
      rw [← Finset.sum_mul, hchar, zero_mul, zero_sub, neg_mul]

private theorem cycle_character_laplacian {m : ℕ} [NeZero m] (j : ℕ) :
    2 - ZMod.stdAddChar (j : ZMod m) - ZMod.stdAddChar (-(j : ZMod m)) =
      cycleEigenvalue m j := by
  let x : ℂ := (Real.pi : ℂ) * (j : ℂ) / (m : ℂ)
  have hpos : ZMod.stdAddChar (j : ZMod m) = Complex.exp ((2 * x) * Complex.I) := by
    rw [← Int.cast_natCast, ZMod.stdAddChar_coe, Int.cast_natCast]
    congr 1
    dsimp [x]
    ring
  have hneg : ZMod.stdAddChar (-(j : ZMod m)) = Complex.exp (-(2 * x) * Complex.I) := by
    rw [← Int.cast_natCast, ← Int.cast_neg, ZMod.stdAddChar_coe, Int.cast_neg, Int.cast_natCast]
    congr 1
    dsimp [x]
    ring
  change _ = 4 * Complex.sin x ^ 2
  rw [hpos, hneg, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    Complex.cos_two_mul_eq_one_sub]
  ring

private theorem cycle_dft_mode_square {m : ℕ} [NeZero m] (hm : 2 ≤ m) {j : ℕ}
    (hj : j ∈ Ico 1 m) :
    ZMod.dft cycleQuadratic (j : ZMod m) ^ 2 =
      (4 * (m : ℂ) ^ 2) * (cycleEigenvalue m j ^ 2)⁻¹ := by
  obtain ⟨hj₁, hj₂⟩ := mem_Ico.mp hj
  have hk : (j : ZMod m) ≠ 0 := ZMod.val_pos.mp (by
    rw [ZMod.val_natCast_of_lt hj₂]
    exact hj₁)
  have h := cycle_dft_laplacian hm (j : ZMod m) hk
  rw [cycle_character_laplacian j] at h
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have heigen : cycleEigenvalue m j ≠ 0 := by
    intro he
    rw [he, zero_mul] at h
    exact mul_ne_zero (by norm_num : (-2 : ℂ) ≠ 0) hmC h.symm
  have hd : ZMod.dft cycleQuadratic (j : ZMod m) = -2 * (m : ℂ) / cycleEigenvalue m j :=
    (eq_div_iff heigen).mpr ((mul_comm _ _).trans h)
  rw [hd, div_pow, div_eq_mul_inv]
  ring

-- Fourier inversion gives the sum of squares for an even function.
private theorem dft_sum_square {m : ℕ} [NeZero m] (f : ZMod m → ℂ) (hf : f.Even) :
    (∑ k : ZMod m, ZMod.dft f k ^ 2) = (m : ℂ) * ∑ j : ZMod m, f j ^ 2 := by
  calc
    _ = ∑ k : ZMod m, ∑ j : ZMod m,
        (ZMod.stdAddChar (-(j * k)) * f j) * ZMod.dft f k := by
      refine sum_congr rfl (fun k _ => ?_)
      rw [← Finset.sum_mul, pow_two]
      exact congrArg (fun z : ℂ => z * ZMod.dft f k) (by simp only [ZMod.dft_apply, smul_eq_mul])
    _ = ∑ j : ZMod m, f j * ZMod.dft (ZMod.dft f) j := by
      rw [sum_comm]
      refine sum_congr rfl (fun j _ => ?_)
      rw [ZMod.dft_apply (ZMod.dft f) j, Finset.mul_sum]
      refine sum_congr rfl (fun k _ => ?_)
      rw [mul_comm j k, smul_eq_mul]
      ring
    _ = _ := by
      rw [ZMod.dft_dft, Finset.mul_sum]
      refine sum_congr rfl (fun j _ => ?_)
      simp only [hf j, smul_eq_mul]
      ring

private theorem cycle_quadratic_sum {m : ℕ} [NeZero m] :
    (∑ j : ZMod m, cycleQuadratic j) = (m : ℂ) * ((m : ℂ) ^ 2 - 1) / 6 := by
  let F (j : ℕ) : ℂ :=
    (j : ℂ) * ((j : ℂ) - 1) * (3 * (m : ℂ) - 2 * (j : ℂ) + 1) / 6
  calc
    _ = ∑ j ∈ range m, (j : ℂ) * ((m : ℂ) - (j : ℂ)) := sum_zmod_values _
    _ = ∑ j ∈ range m, (F (j + 1) - F j) := by
      refine sum_congr rfl (fun j _ => ?_)
      simp only [F, Nat.cast_add, Nat.cast_one]
      ring
    _ = _ := by rw [sum_range_sub]; simp only [F, Nat.cast_zero]; ring

private theorem cycle_quadratic_square_sum {m : ℕ} [NeZero m] :
    (∑ j : ZMod m, cycleQuadratic j ^ 2) = (m : ℂ) * ((m : ℂ) ^ 4 - 1) / 30 := by
  let F (j : ℕ) : ℂ :=
    (m : ℂ) ^ 2 * ((j : ℂ) * ((j : ℂ) - 1) * (2 * (j : ℂ) - 1) / 6) -
    2 * (m : ℂ) * ((j : ℂ) * ((j : ℂ) - 1) / 2) ^ 2 +
    (j : ℂ) * ((j : ℂ) - 1) * (2 * (j : ℂ) - 1) *
      (3 * (j : ℂ) ^ 2 - 3 * (j : ℂ) - 1) / 30
  calc
    _ = ∑ j ∈ range m, ((j : ℂ) * ((m : ℂ) - (j : ℂ))) ^ 2 := sum_zmod_values _
    _ = ∑ j ∈ range m, (F (j + 1) - F j) := by
      refine sum_congr rfl (fun j _ => ?_)
      simp only [F, Nat.cast_add, Nat.cast_one]
      ring
    _ = _ := by rw [sum_range_sub]; simp only [F, Nat.cast_zero]; ring

theorem Conjectures.Erdos.CycleSpectralZetaS2 : (∀ m : ℕ, 2 ≤ m → Finset.sum (Finset.Ico 1 m) (fun j => ((4 * (Real.sin (Real.pi * (j : ℝ) / (m : ℝ))) ^ 2) ^ 2)⁻¹) = (((m : ℝ) ^ 2 - 1) * ((m : ℝ) ^ 2 + 11) / 720)) := by
  intro m hm
  have : NeZero m := ⟨by omega⟩
  apply Complex.ofReal_injective
  push_cast [Complex.ofReal_sin]
  change (∑ j ∈ Ico 1 m, (cycleEigenvalue m j ^ 2)⁻¹) = _
  have hsplit :
      (∑ k : ZMod m, ZMod.dft cycleQuadratic k ^ 2) =
        ZMod.dft cycleQuadratic (0 : ZMod m) ^ 2 +
          ∑ j ∈ Ico 1 m, ZMod.dft cycleQuadratic (j : ZMod m) ^ 2 := by
    calc
      _ = ∑ k : ZMod m, ZMod.dft cycleQuadratic (k.val : ZMod m) ^ 2 := by
        simp only [ZMod.natCast_zmod_val]
      _ = ∑ j ∈ range m, ZMod.dft cycleQuadratic (j : ZMod m) ^ 2 :=
        sum_zmod_values (fun j => ZMod.dft cycleQuadratic (j : ZMod m) ^ 2)
      _ = _ := by
        rw [sum_range_eq_add_Ico _ (by omega : 1 ≤ m)]
        simp
  have htotal :
      (∑ k : ZMod m, ZMod.dft cycleQuadratic k ^ 2) =
        ((m : ℂ) * ((m : ℂ) ^ 2 - 1) / 6) ^ 2 +
          (4 * (m : ℂ) ^ 2) * ∑ j ∈ Ico 1 m, (cycleEigenvalue m j ^ 2)⁻¹ := by
    rw [hsplit, ZMod.dft_apply_zero, cycle_quadratic_sum, Finset.mul_sum]
    exact congrArg (fun z : ℂ => ((m : ℂ) * ((m : ℂ) ^ 2 - 1) / 6) ^ 2 + z)
      (sum_congr rfl (fun _ hj => cycle_dft_mode_square hm hj))
  have hparseval := dft_sum_square cycleQuadratic (cycle_quadratic_even (m := m))
  rw [cycle_quadratic_square_sum, htotal] at hparseval
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  apply mul_left_cancel₀ (a := 4 * (m : ℂ) ^ 2) (mul_ne_zero (by norm_num) (pow_ne_zero _ hmC))
  linear_combination hparseval
