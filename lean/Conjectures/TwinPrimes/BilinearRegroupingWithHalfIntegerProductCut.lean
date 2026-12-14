import Mathlib

namespace TwGroup

private theorem group_one {n : ℕ} (u : Fin n → ℕ) (a : Fin n → ℝ) (g : ℕ → ℝ) :
    (∑ i, a i * g (u i)) =
      ∑ x ∈ Finset.univ.image u, (∑ i, if u i = x then a i else 0) * g x := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem (u i) (Finset.mem_image_of_mem u (Finset.mem_univ i))]
  · rw [ite_eq_left rfl]
  · intro x _ hx
    rw [ite_eq_right (Ne.symm hx), zero_mul]

theorem fiber {n m : ℕ} (u : Fin n → ℕ) (v : Fin m → ℕ)
    (a : Fin n → ℝ) (c : Fin m → ℝ) (g : ℕ → ℕ → ℝ) :
    (∑ i, ∑ j, a i * c j * g (u i) (v j)) =
      (∑ x ∈ Finset.univ.image u, ∑ y ∈ Finset.univ.image v,
        (∑ i, if u i = x then a i else 0) *
        (∑ j, if v j = y then c j else 0) * g x y) := by
  calc
    _ = ∑ i, a i * ∑ j, c j * g (u i) (v j) := by
      simp_rw [Finset.mul_sum, mul_assoc]
    _ = ∑ x ∈ Finset.univ.image u, (∑ i, if u i = x then a i else 0) *
          ∑ j, c j * g x (v j) :=
      group_one u a (fun x => ∑ j, c j * g x (v j))
    _ = _ := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [group_one v c (g x), Finset.mul_sum]
      simp_rw [mul_assoc]

end TwGroup

theorem Conjectures.TwinPrimes.BilinearRegroupingWithHalfIntegerProductCut : (by
  classical
  exact
    ∀ (n m b : ℕ) (u : Fin n → ℕ) (v : Fin m → ℕ) (a : Fin n → ℝ) (c : Fin m → ℝ)
        (g : ℕ → ℝ) (Y : ℝ) (P : Fin n → Fin m → Prop),
      0 < b → 0 ≤ Y → (∀ i, b ∣ u i) →
      let U := Finset.univ.image u
      let V := Finset.univ.image v
      let A := fun x => ∑ i, if u i = x then a i else 0
      let B := fun y => ∑ j, if v j = y then c j else 0
      let W := fun i j => a i * c j * g (u i * v j)
      let T := fun i j => Y < ((u i * v j / b : ℕ) : ℝ)
      (∑ i, ∑ j, if T i j ∧ P i j then W i j else 0) =
        (∑ x ∈ U, ∑ y ∈ V, if (⌊(b:ℝ)*Y⌋₊:ℝ) + 1/2 < (x:ℝ)*y then A x * B y * g (x*y) else 0) -
        (∑ i, ∑ j, if T i j ∧ ¬ P i j then W i j else 0)) := by
  classical
  intro n m b u v a c g Y P hb hY hdiv U V A B W T
  let H (x y : ℕ) := (⌊(b:ℝ)*Y⌋₊:ℝ) + 1/2 < (x:ℝ)*y
  have same (i : Fin n) (j : Fin m) : T i j ↔ H (u i) (v j) := by
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have hmul := Nat.mul_div_cancel' (dvd_mul_of_dvd_left (hdiv i) (v j))
    have hnon := mul_nonneg hb'.le hY
    unfold T H
    rw [← mul_lt_mul_iff_right₀ hb', ← Nat.cast_mul, hmul, ← Nat.cast_mul,
      ← Nat.floor_lt hnon]
    constructor
    · intro h
      have hl : (⌊(b:ℝ)*Y⌋₊:ℝ) + 1 ≤ ((u i * v j : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt h
      linarith
    · intro h
      exact Nat.cast_lt (α := ℝ) |>.mp (by linarith)
  let G (x y : ℕ) : ℝ := if H x y then g (x*y) else 0
  apply eq_sub_iff_add_eq.mpr
  calc
    _ = ∑ i, ∑ j, a i * c j * G (u i) (v j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : T i j <;> by_cases hp : P i j <;>
        simp [G, ← same, h, hp, W]
    _ = _ := by
      rw [TwGroup.fiber]
      simp only [G, H, A, B, U, V, mul_ite, mul_zero]
