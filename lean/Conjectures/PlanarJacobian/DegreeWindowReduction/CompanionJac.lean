import Conjectures.PlanarJacobian.LaurentWindowSubstitution

noncomputable section
namespace DegreeWindow
open LaurentAudit AddMonoidAlgebra
variable {k : Type*} [Field k]

private theorem dx_prod (A B : L k) : dx (A * B) = dx A * B + A * dx B := by
  have dz : dx (0 : L k) = 0 := by simp [dx]
  induction A using AddMonoidAlgebra.induction_linear with
  | zero => simp [dz]
  | add A C ihA ihC => rw [add_mul, dx_add, dx_add, add_mul, add_mul, ihA, ihC]; abel
  | single e a =>
    induction B using AddMonoidAlgebra.induction_linear with
    | zero => simp [dz]
    | add B C ihB ihC => rw [mul_add, dx_add, dx_add, mul_add, mul_add, ihB, ihC]; abel
    | single f b =>
      obtain ⟨x,i⟩ := e
      obtain ⟨y,j⟩ := f
      simp only [single_mul_single, dx_single, Prod.mk_add_mk, Int.cast_add,
        show x - 1 + y = x+y-1 by omega, show x + (y-1) = x+y-1 by omega, ← single_add]
      congr 1
      ring

private theorem dy_prod (A B : L k) : dy (A * B) = dy A * B + A * dy B := by
  have dz : dy (0 : L k) = 0 := by simp [dy]
  induction A using AddMonoidAlgebra.induction_linear with
  | zero => simp [dz]
  | add A C ihA ihC => rw [add_mul, dy_add, dy_add, add_mul, add_mul, ihA, ihC]; abel
  | single e a =>
    induction B using AddMonoidAlgebra.induction_linear with
    | zero => simp [dz]
    | add B C ihB ihC => rw [mul_add, dy_add, dy_add, mul_add, mul_add, ihB, ihC]; abel
    | single f b =>
      obtain ⟨x,i⟩ := e
      obtain ⟨y,j⟩ := f
      simp only [single_mul_single, dy_single, Prod.mk_add_mk, Nat.cast_add]
      cases i with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, single_zero, zero_add]
        congr 1
        ring
      | succ i =>
        cases j with
        | zero =>
          simp only [Nat.cast_zero, zero_mul, mul_zero, single_zero, add_zero]
          congr 1
          ring
        | succ j =>
          rw [show i.succ - 1 + j.succ = i.succ+j.succ-1 by omega,
            show i.succ + (j.succ-1) = i.succ+j.succ-1 by omega, ← single_add]
          congr 1
          ring

theorem jac_prod_right (P A B : L k) : jac P (A*B) = jac P A * B + A * jac P B := by
  simp only [jac, dx_prod, dy_prod]
  ring

private theorem jac_self (P : L k) : jac P P = 0 := by unfold jac; ring

private theorem jac_one_right (P : L k) : jac P 1 = 0 := by
  have h := jac_prod_right P 1 1
  rw [mul_one, mul_one, one_mul] at h
  exact (add_left_cancel (show jac P 1 + jac P 1 = jac P 1 + 0 by rwa [add_zero, eq_comm]))

private theorem jac_self_pow (P : L k) (m : ℕ) : jac P (P^m) = 0 := by
  induction m with
  | zero => rw [pow_zero, jac_one_right]
  | succ m ih => rw [pow_succ, jac_prod_right, ih, jac_self, zero_mul, mul_zero, add_zero]

theorem companion_initial_jac (P Q : L k) : jac P (P*Q) = P * jac P Q := by
  rw [jac_prod_right, jac_self, zero_mul, zero_add]

private theorem jac_pow (P A : L k) (n : ℕ) :
    jac P (A^(n+1)) = single (0,0) ((n+1 : ℕ) : k) * A^n * jac P A := by
  have one : single (0,0) (1 : k) = (1 : L k) := rfl
  induction n with
  | zero => rw [zero_add, pow_one, Nat.cast_one, one, pow_zero, one_mul, one_mul]
  | succ n ih =>
    rw [pow_succ A (n+1), jac_prod_right, ih, Nat.cast_add (n+1) 1, Nat.cast_one, single_add,
      one, pow_succ]
    ring

theorem companion_step_jac (P A : L k) (n m : ℕ) (c : k) :
    jac P (A^(n+1) - single (0,0) c * P^m) =
      single (0,0) ((n+1 : ℕ) : k) * A^n * jac P A := by
  have hs (B C : L k) : jac P (B - C) = jac P B - jac P C := by
    apply eq_sub_iff_add_eq.mpr
    conv => rhs; rw [← sub_add_cancel B C]
    simp only [jac, dx_add, dy_add]
    ring
  have hz : jac P (single (0,0) c) = 0 := by simp [jac, dx_single, dy_single]
  rw [hs, jac_prod_right, hz, jac_self_pow, zero_mul, mul_zero, add_zero, sub_zero, jac_pow]

end DegreeWindow
