import Conjectures.PlanarJacobian.DegreeWindowReduction.Adjacent

namespace DegreeWindow
open LaurentAudit Polynomial
variable {k : Type*} [Field k] [CharZero k] {d D j gap : ℕ} {u x α c : k} {R b : k[X]}

theorem reduced_denominator {i : ℕ} (hd : 0 < d) (h : d ∣ D*i) :
    d / Nat.gcd d D ∣ i := by
  have pos := Nat.gcd_pos_of_pos_left D hd
  apply (Nat.coprime_div_gcd_div_gcd pos).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left pos
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d D), ← Nat.mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right d D)]
  exact h

private theorem simple_power (hu : u ≠ 0) (hg : 0 < gap) :
    ((X : k[X])^gap - C (u^gap)).rootMultiplicity u = 1 := by
  let F := (X : k[X])^gap - C (u^gap)
  have root : F.IsRoot u := by simp [F, IsRoot]
  have deriv : ¬ F.derivative.IsRoot u := by
    unfold F
    rw [map_sub, derivative_C, sub_zero, derivative_X_pow]
    simp [IsRoot, hu, hg.ne']
  have nz : F ≠ 0 := by
    intro he
    apply deriv
    simp [he]
  have pos := (rootMultiplicity_pos nz).mpr root
  have hi : ¬ 1 < F.rootMultiplicity u := fun h =>
    deriv ((one_lt_rootMultiplicity_iff_isRoot nz).mp h).2
  change F.rootMultiplicity u = 1
  omega

theorem pullback_order (hr : R ≠ 0) (hu : u ≠ 0) (hg : 0 < gap) :
    (R.comp (X^gap)).rootMultiplicity u = R.rootMultiplicity (u^gap) := by
  obtain ⟨S, hS, hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd R hr (u^gap)
  have notRoot : ¬ (S.comp (X^gap)).IsRoot u := by
    rw [dvd_iff_isRoot] at hn
    simpa [IsRoot, eval_comp] using hn
  have nz : S.comp (X^gap) ≠ 0 := by
    intro he
    apply notRoot
    simp [he]
  have simple := simple_power hu hg
  have nzfac : (X : k[X])^gap - C (u^gap) ≠ 0 := by
    intro he
    rw [he, rootMultiplicity_zero] at simple
    contradiction
  have order (i : ℕ) : (((X : k[X])^gap - C (u^gap))^i).rootMultiplicity u = i := by
    induction i with
    | zero => simp [rootMultiplicity_eq_zero, IsRoot]
    | succ i ih =>
      rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero i nzfac) nzfac), ih, simple]
  conv_lhs => rw [hS, mul_comp, pow_comp, sub_comp, X_comp, C_comp]
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ nzfac) nz),
    order, rootMultiplicity_eq_zero notRoot, add_zero]

/-- An affine translation of the row and a nonzero constant factor do
    not affect the reduced denominator test on its underlying square. -/
theorem unshift_divisor (hc : c ≠ 0) (hr : R ≠ 0)
    (hb : b = C c * (R.comp (X+C α))^2)
    (hdiv : ∀ x, 2*d ∣ D*b.rootMultiplicity x) (u : k) :
    d ∣ D * R.rootMultiplicity u := by
  have h := hdiv (u-α)
  have he : (R.comp (X+C α)).rootMultiplicity (u-α) = R.rootMultiplicity u := by
    simpa using rootMultiplicity_comp_C_mul_X_add_C R 1 α (u-α) isUnit_one
  have nz : R.comp (X+C α) ≠ 0 := by
    rwa [Ne, comp_X_add_C_eq_zero_iff]
  rw [hb, rootMultiplicity_C_mul hc, pow_two, rootMultiplicity_mul (mul_ne_zero nz nz),
    he, ← two_mul, Nat.mul_left_comm D 2] at h
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h

/-- A nonzero root of the polynomial in the gap variable lifts with
    its multiplicity unchanged. Sum those multiplicities to count steps. -/
theorem gap_divisor [IsAlgClosed k] (hd : 0 < d) (hg : 0 < gap)
    (h0 : R.eval 0 ≠ 0)
    (hdiv : ∀ u, d ∣ D * (X^j * R.comp (X^gap)).rootMultiplicity u) :
    d / Nat.gcd d D ∣ R.natDegree := by
  classical
  have hr : R ≠ 0 := by intro he; simp [he] at h0
  have nz : R.comp (X^gap) ≠ 0 := by
    intro he
    have := congrArg (Polynomial.eval 0) he
    simp [eval_comp, zero_pow hg.ne', h0] at this
  rw [(IsAlgClosed.splits R).natDegree_eq_card_roots, ← Multiset.toFinset_sum_count_eq]
  apply Finset.dvd_sum
  intro x hx
  rw [count_roots]
  by_cases hx0 : x = 0
  · rw [hx0, rootMultiplicity_eq_zero (show ¬ R.IsRoot 0 from h0)]
    exact dvd_zero _
  obtain ⟨u, rfl⟩ := IsAlgClosed.exists_pow_nat_eq x hg
  have hu : u ≠ 0 := by intro he; simp [he, zero_pow hg.ne'] at hx0
  have hxpow : ¬ ((X : k[X])^j).IsRoot u := by simp [IsRoot, hu]
  have div := hdiv u
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) nz),
    rootMultiplicity_eq_zero hxpow, zero_add, pullback_order hr hu hg] at div
  exact reduced_denominator hd div

theorem Adjacent.steps [IsAlgClosed k] {P Q : L k} {ρ σ r s : ℤ} {p T : ℕ}
    {f : k[X]} {x y scale : k}
    (adj : Adjacent ρ σ r s P (2*d) p D T f b) (hc : c ≠ 0)
    (hj : jac P Q = AddMonoidAlgebra.single (0,0) c)
    (hx : f.IsRoot x) (hy : f.IsRoot y) (hxy : x ≠ y)
    (hg : 0 < gap) (hl : scale ≠ 0) (h0 : R.eval 0 ≠ 0)
    (hb : b = C scale * ((X^j * R.comp (X^gap)).comp (X+C α))^2) :
    d / Nat.gcd d D ∣ R.natDegree := by
  have hd : 0 < d := by have := adj.left; omega
  have nz : X^j * R.comp (X^gap) ≠ 0 := by
    intro he
    apply adj.prior.nz
    simp [hb, he]
  exact gap_divisor hd hg h0 (unshift_divisor hl nz hb (adj.root_divisor c hc hj hx hy hxy))

end DegreeWindow
