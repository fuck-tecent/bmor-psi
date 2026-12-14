import Mathlib

-- Problem from Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang,
-- Hexagon 2612.01454v1, goldbach-19-8 a1e203b0, GridParseval.lean.
-- Independent proof using Mathlib.

theorem Conjectures.Goldbach.Hx1454Parseval_aux.grid : (by
  classical
  exact
    letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    let e := fun (t : AddCircle (1:ℝ)) (N k j : ℕ) => fourier (k:ℤ) (t + (((j:ℝ)/N:ℝ) : AddCircle (1:ℝ)))
    ∀ (N k l : ℕ) (t : AddCircle (1:ℝ)), 0 < N → k < N → l < N → (∑ j ∈ Finset.range N, e t N k j * (starRingEnd ℂ) (e t N l j)) = if k = l then (N:ℂ) else 0) := by
  classical
  intro e N k l t hN hk hl
  dsimp only [e]
  simp only [← fourier_neg, ← fourier_add]
  by_cases h : k = l
  · subst l
    simp only [add_neg_cancel, fourier_zero, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, ite_true]
  rw [ite_eq_right h]
  let z := Complex.exp (2 * Real.pi * Complex.I / N)
  have hz : IsPrimitiveRoot z N := Complex.isPrimitiveRoot_exp N hN.ne'
  let q := z ^ k / z ^ l
  have hq : q ≠ 1 := by
    intro he
    apply h
    exact hz.pow_inj hk hl ((div_eq_one_iff_eq (pow_ne_zero l (hz.ne_zero hN.ne'))).mp he)
  have hp : q ^ N = 1 := by
    dsimp [q]
    rw [div_pow, pow_right_comm z k N, pow_right_comm z l N, hz.pow_eq_one,
      one_pow, one_pow, div_one]
  let d : ℤ := (k : ℤ) + -(l : ℤ)
  have term (j : ℕ) :
      fourier d (t + (((j : ℝ) / N : ℝ) : AddCircle (1 : ℝ))) = fourier d t * q ^ j := by
    rw [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul,
      ← fourier_apply, ← fourier_apply, fourier_coe_apply]
    congr 1
    dsimp [q, z, d]
    rw [div_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_sub]
    push_cast
    congr 1
    ring
  dsimp only [d] at term
  simp_rw [term]
  rw [← Finset.mul_sum, geom_sum_eq hq, hp, sub_self, zero_div, mul_zero]

theorem Conjectures.Goldbach.Hx1454Parseval : (by
  classical
  exact
    letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    let e := fun (t : AddCircle (1:ℝ)) (N k j : ℕ) => fourier (k:ℤ) (t + (((j:ℝ)/N:ℝ) : AddCircle (1:ℝ)))
    ∀ (N : ℕ) (w : ℕ → ℂ) (t : AddCircle (1:ℝ)), 0 < N → (∑ j ∈ Finset.range N, ‖∑ k ∈ Finset.range N, w k * e t N k j‖ ^ 2) = (N:ℝ) * ∑ k ∈ Finset.range N, ‖w k‖ ^ 2) := by
  classical
  intro e N w t hN
  let x := fun k j => w k * e t N k j
  have inner (k l : ℕ) (hk : k ∈ Finset.range N) (hl : l ∈ Finset.range N) :
      (∑ j ∈ Finset.range N, x k j * (starRingEnd ℂ) (x l j)) =
        w k * (starRingEnd ℂ) (w l) * (if k = l then (N:ℂ) else 0) := by
    have grid : (∑ j ∈ Finset.range N, e t N k j * (starRingEnd ℂ) (e t N l j)) =
        if k = l then (N:ℂ) else 0 :=
      Conjectures.Goldbach.Hx1454Parseval_aux.grid N k l t hN
        (Finset.mem_range.mp hk) (Finset.mem_range.mp hl)
    rw [← grid, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [x]
    rw [map_mul]
    ring
  change (∑ j ∈ Finset.range N, ‖∑ k ∈ Finset.range N, x k j‖ ^ 2) = _
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.sq_norm, ← Complex.mul_conj, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem k hk]
  · rw [inner k k hk hk]
    simp only [ite_true, mul_comm]
  · intro l hl hne
    rw [inner l k hl hk, ite_eq_right hne, mul_zero]
