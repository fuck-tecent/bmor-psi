import Conjectures.PlanarJacobian.DegreeWindowReduction.LeadingRow

noncomputable section
namespace DegreeWindow
open LaurentAudit AddMonoidAlgebra
variable {k : Type*} [Field k] {ρ σ d τ u : ℤ} {l : ℕ} {F G : L k}

/-- The determinant of the substitution x = t^l, y = t^(1-l) Y is l.
    This choice of the second coordinate keeps the Jacobian constant. -/
def ramifyIndex (l : ℕ) (e : ℤ × ℕ) : ℤ × ℕ :=
  ((l : ℤ) * e.1 + (1 - (l : ℤ)) * e.2, e.2)

def ramify (l : ℕ) (F : L k) : L k :=
  F.coeff.sum fun e c => single (ramifyIndex l e) c

theorem ramify_add (l : ℕ) (F G : L k) :
    ramify l (F+G) = ramify l F + ramify l G := by
  unfold ramify
  rw [AddMonoidAlgebra.coeff_add]
  apply Finsupp.sum_add_index'
  · simp
  · intro e a b
    exact single_add _ a b

theorem ramify_single (l : ℕ) (e : ℤ × ℕ) (c : k) :
    ramify l (single e c) = single (ramifyIndex l e) c := by
  unfold ramify
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  simp

theorem ramify_zero (l : ℕ) : ramify l (0 : L k) = 0 := by simp [ramify]

theorem ramify_constant (l : ℕ) (c : k) : ramify l (single (0,0) c) = single (0,0) c := by
  rw [ramify_single]
  simp [ramifyIndex]

private theorem ramify_two (l : ℕ) (e f : ℤ × ℕ) (a b : k) :
    jac (ramify l (single e a)) (ramify l (single f b)) =
      single (0,0) (l : k) * ramify l (jac (single e a) (single f b)) := by
  obtain ⟨x, i⟩ := e
  obtain ⟨y, j⟩ := f
  rw [ramify_single, ramify_single, jac_two_terms, jac_two_terms, ramify_single, single_mul_single]
  simp only [ramifyIndex, Prod.mk_add_mk, zero_add]
  by_cases hz : i+j = 0
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    simp
  · congr 1
    · congr 1
      rw [Nat.cast_sub (show 1 ≤ i+j by omega)]
      push_cast
      ring
    · push_cast
      ring

theorem ramify_jac (l : ℕ) (F G : L k) :
    jac (ramify l F) (ramify l G) = single (0,0) (l : k) * ramify l (jac F G) := by
  have left (A B H : L k) : jac (A+B) H = jac A H + jac B H := by
    simp only [jac, dx_add, dy_add, add_mul]
    abel
  have right (A B H : L k) : jac A (B+H) = jac A B + jac A H := by
    simp only [jac, dx_add, dy_add, mul_add]
    abel
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [jac, dx, dy, ramify_zero]
  | add A B ihA ihB =>
    rw [ramify_add, left, left, ramify_add, mul_add, ihA, ihB]
  | single e a =>
    induction G using AddMonoidAlgebra.induction_linear with
    | zero => simp [jac, dx, dy, ramify_zero]
    | add A B ihA ihB =>
      rw [ramify_add, right, right, ramify_add, mul_add, ihA, ihB]
    | single f b => exact ramify_two l e f a b

theorem ramify_unit [CharZero k] {c : k} (hl : 0 < l) (hc : c ≠ 0)
    (hj : jac F G = single (0,0) c) :
    jac (ramify l F) (ramify l G) = single (0,0) ((l : k)*c) ∧ (l : k)*c ≠ 0 := by
  refine ⟨?_, mul_ne_zero (Nat.cast_ne_zero.mpr hl.ne') hc⟩
  rw [ramify_jac, hj, ramify_constant, single_mul_single]
  simp

theorem ramify_weight (l : ℕ) (ρ σ : ℤ) (e : ℤ × ℕ) :
    wt ρ (l*σ + (l-1:ℤ)*ρ) (ramifyIndex l e) = (l : ℤ)*wt ρ σ e := by
  simp only [wt, ramifyIndex]
  ring

theorem topRow_ramify (hl : 0 < l) (ρ σ d : ℤ) (F : L k) :
    topRow ρ (l*σ + (l-1:ℤ)*ρ) (l*d) (ramify l F) = topRow ρ σ d F := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => rw [ramify_zero, topRow_zero, topRow_zero]
  | add A B ha hb => rw [ramify_add, topRow_add, ha, hb, topRow_add]
  | single e a =>
    rw [ramify_single, topRow_single, topRow_single, ramify_weight]
    simp only [mul_right_inj' (Nat.cast_ne_zero.mpr hl.ne' : (l : ℤ) ≠ 0), ramifyIndex]

theorem capped.ramified (h : capped ρ σ d F) (l : ℕ) :
    capped ρ (l*σ + (l-1:ℤ)*ρ) (l*d) (ramify l F) := by
  have sub (t : Finset (ℤ × ℕ)) (ht : t ⊆ F.coeff.support) :
      capped ρ (l*σ + (l-1:ℤ)*ρ) (l*d)
        (∑ e ∈ t, AddMonoidAlgebra.single (ramifyIndex l e) (F.coeff e)) := by
    induction t using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact capped.zero _ _ _
    | @insert e t he ih =>
      rw [Finset.sum_insert he]
      refine (capped.single _ ?_).add (ih (fun _ hx => ht (Finset.mem_insert_of_mem hx)))
      rw [ramify_weight]
      exact mul_le_mul_of_nonneg_left (h _ (ht (Finset.mem_insert_self _ _))) (by positivity)
  exact sub _ (Finset.Subset.refl F.coeff.support)

/-- When the slope denominator has been cleared, the same row is visible
    with first weight one and integral second weight. -/
theorem ramify_integer_row (hl : 0 < l) (hr : 0 < ρ)
    (hs : ρ*τ = l*σ + (l-1:ℤ)*ρ) (hw : ρ*u = (l : ℤ)*d)
    (cap : capped ρ σ d F) :
    capped 1 τ u (ramify l F) ∧
    topRow 1 τ u (ramify l F) = topRow ρ σ d F := by
  have h := cap.ramified l
  have eq := topRow_ramify hl ρ σ d F
  rw [← hs, ← hw] at h eq
  constructor
  · intro e he
    apply le_of_mul_le_mul_left _ hr
    rw [show ρ * wt 1 τ e = wt ρ (ρ*τ) e by unfold wt; ring]
    exact h e he
  · rw [← eq]
    unfold topRow
    apply Finsupp.sum_congr
    intro e he
    have test : wt ρ (ρ*τ) e = ρ*u ↔ wt 1 τ e = u := by
      rw [show wt ρ (ρ*τ) e = ρ * wt 1 τ e by unfold wt; ring]
      exact mul_right_inj' hr.ne'
    simp only [test]

end DegreeWindow
