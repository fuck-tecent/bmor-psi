import Mathlib

namespace LaurentAudit

abbrev L (k : Type*) [Field k] := AddMonoidAlgebra k (ℤ × ℕ)

variable {k : Type*} [Field k]

noncomputable def dx (F : L k) : L k := F.coeff.sum (fun e c =>
  AddMonoidAlgebra.single (e.1 - 1, e.2) ((e.1 : k) * c))

noncomputable def dy (F : L k) : L k := F.coeff.sum (fun e c =>
  AddMonoidAlgebra.single (e.1, e.2 - 1) ((e.2 : k) * c))

noncomputable def phi (F : L k) : L k := F.coeff.sum (fun e c =>
  AddMonoidAlgebra.single (-e.1 + 4 * (e.2 : ℤ), e.2) c)

noncomputable def jac (F G : L k) : L k := dx F * dy G - dy F * dx G

end LaurentAudit

namespace LaurentAudit

variable {k : Type*} [Field k]

theorem dx_add (F G : L k) : dx (F + G) = dx F + dx G := by
  unfold dx
  rw [AddMonoidAlgebra.coeff_add]
  apply Finsupp.sum_add_index'
  · simp
  · simp [mul_add, AddMonoidAlgebra.single_add]

theorem dy_add (F G : L k) : dy (F + G) = dy F + dy G := by
  unfold dy
  rw [AddMonoidAlgebra.coeff_add]
  apply Finsupp.sum_add_index'
  · simp
  · simp [mul_add, AddMonoidAlgebra.single_add]

theorem phi_add (F G : L k) : phi (F + G) = phi F + phi G := by
  unfold phi
  rw [AddMonoidAlgebra.coeff_add]
  apply Finsupp.sum_add_index'
  · simp
  · simp [AddMonoidAlgebra.single_add]

theorem dx_single (e : ℤ × ℕ) (c : k) :
    dx (AddMonoidAlgebra.single e c) = AddMonoidAlgebra.single (e.1 - 1, e.2) ((e.1 : k) * c) := by
  simp [dx]

theorem dy_single (e : ℤ × ℕ) (c : k) :
    dy (AddMonoidAlgebra.single e c) = AddMonoidAlgebra.single (e.1, e.2 - 1) ((e.2 : k) * c) := by
  simp [dy]

theorem phi_single (e : ℤ × ℕ) (c : k) :
    phi (AddMonoidAlgebra.single e c) = AddMonoidAlgebra.single (-e.1 + 4 * (e.2 : ℤ), e.2) c := by
  simp [phi]

end LaurentAudit

namespace LaurentAudit
variable {k : Type*} [Field k]

theorem phi_coeff (F : L k) (i : ℤ) (j : ℕ) :
    (phi F).coeff (4 * (j:ℤ) - i,j) = F.coeff (i,j) := by
  classical
  simp only [phi, Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_eq_single (i,j)]
  · simp [sub_eq_neg_add]
  · rintro ⟨u,v⟩ _ hne
    apply ite_eq_right
    intro h
    obtain ⟨eq,rfl⟩ := Prod.mk.inj h
    exact hne (Prod.ext (by dsimp at eq ⊢; omega) rfl)
  · intro h
    simp [Finsupp.notMem_support_iff.mp h]

theorem phi_twice (F : L k) : phi (phi F) = F := by
  apply AddMonoidAlgebra.coeff_injective
  ext ⟨i,j⟩
  have a := phi_coeff (phi F) (4*(j:ℤ)-i) j
  rw [show 4*(j:ℤ)-(4*(j:ℤ)-i)=i by ring] at a
  exact a.trans (phi_coeff F i j)

end LaurentAudit

namespace LaurentAudit

open AddMonoidAlgebra

theorem jac_two_terms {k : Type*} [Field k] (x y : ℤ) (i j : ℕ) (a b : k) :
    jac (single (x,i) a) (single (y,j) b) = single (x+y-1, i+j-1)
      (((x:k)*j - i*(y:k))*a*b) := by
  simp only [jac, dx_single, dy_single, single_mul_single, Prod.mk_add_mk,
    show x - 1 + y = x+y-1 by ring, show x + (y-1) = x+y-1 by ring]
  cases i with
  | zero =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [Nat.cast_zero, zero_mul, sub_zero, single_zero, Nat.zero_add,
        Nat.succ_sub_one]
      congr 1
      ring
  | succ i =>
    cases j with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, zero_mul, single_zero, zero_sub, Nat.add_zero,
        Nat.succ_sub_one, ← single_neg]
      congr 1
      ring
    | succ j =>
      rw [show i.succ + (j.succ - 1) = i.succ + j.succ - 1 by omega,
        show i.succ - 1 + j.succ = i.succ + j.succ - 1 by omega, ← single_sub]
      congr 1
      ring

theorem jac_single_pair {k : Type*} [Field k] [CharZero k] (e f : ℤ × ℕ) (a b : k) :
    jac (phi (single e a)) (phi (single f b)) =
      -(single (2,0) (1:k)) * phi (jac (single e a) (single f b)) := by
  obtain ⟨x,i⟩ := e
  obtain ⟨y,j⟩ := f
  rw [phi_single, phi_single, jac_two_terms, jac_two_terms, phi_single, neg_mul,
    single_mul_single, ← single_neg]
  simp only [Prod.mk_add_mk, Nat.zero_add, one_mul]
  by_cases h : i+j=0
  · obtain ⟨rfl,rfl⟩ : i=0 ∧ j=0 := by omega
    simp
  · congr 1
    · congr 1
      rw [Nat.cast_sub (show 1 ≤ i+j by omega)]
      push_cast
      ring
    · push_cast
      ring

end LaurentAudit

namespace LaurentAudit

variable {k : Type*} [Field k]

private theorem phi_zero : phi (0 : L k) = 0 := by simp [phi]
private theorem dx_zero : dx (0 : L k) = 0 := by simp [dx]
private theorem dy_zero : dy (0 : L k) = 0 := by simp [dy]

theorem extend_jac
    (hx : ∀ F G : L k, dx (F + G) = dx F + dx G)
    (hy : ∀ F G : L k, dy (F + G) = dy F + dy G)
    (hp : ∀ F G : L k, phi (F + G) = phi F + phi G)
    (hm : ∀ (e f : ℤ × ℕ) (a b : k),
      jac (phi (AddMonoidAlgebra.single e a)) (phi (AddMonoidAlgebra.single f b)) =
      -(AddMonoidAlgebra.single (2, 0) (1 : k)) *
        phi (jac (AddMonoidAlgebra.single e a) (AddMonoidAlgebra.single f b)))
    (F G : L k) :
    jac (phi F) (phi G) = -(AddMonoidAlgebra.single (2, 0) (1 : k)) * phi (jac F G) := by
  have left (A B C : L k) : jac (A+B) C = jac A C + jac B C := by
    simp only [jac, hx, hy, add_mul]
    abel
  have right (A B C : L k) : jac A (B+C) = jac A B + jac A C := by
    simp only [jac, hx, hy, mul_add]
    abel
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [jac, dx_zero, dy_zero, phi_zero]
  | add A B ihA ihB => rw [hp, left, left, hp, mul_add, ihA, ihB]
  | single e a =>
    induction G using AddMonoidAlgebra.induction_linear with
    | zero => simp [jac, dx_zero, dy_zero, phi_zero]
    | add A B ihA ihB => rw [hp, right, right, hp, mul_add, ihA, ihB]
    | single f b => exact hm e f a b

end LaurentAudit

open LaurentAudit in
theorem Conjectures.PlanarJacobian.LaurentWindowSubstitution : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k],
    let L := AddMonoidAlgebra k (ℤ × ℕ)
    let dx : L → L := fun F => (F.coeff).sum (fun e c =>
      AddMonoidAlgebra.single (e.1 - 1, e.2) ((e.1 : k) * c))
    let dy : L → L := fun F => (F.coeff).sum (fun e c =>
      AddMonoidAlgebra.single (e.1, e.2 - 1) ((e.2 : k) * c))
    let J : L → L → L := fun F G => dx F * dy G - dy F * dx G
    let φ : L → L := fun F => (F.coeff).sum (fun e c =>
      AddMonoidAlgebra.single (-e.1 + 4 * (e.2 : ℤ), e.2) c)
    (∀ (F : L) (i : ℤ) (j : ℕ),
      (φ F).coeff (4 * (j : ℤ) - i, j) = F.coeff (i, j)) ∧
    (∀ F : L, φ (φ F) = F) ∧
    (∀ F G : L, J (φ F) (φ G) =
      -(AddMonoidAlgebra.single (2, 0) (1 : k)) * φ (J F G))) := by
  intro k _ _
  exact ⟨phi_coeff, phi_twice, extend_jac dx_add dy_add phi_add jac_single_pair⟩
