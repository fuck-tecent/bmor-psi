import Conjectures.PlanarJacobian.DegreeWindowReduction.Companion

namespace DegreeWindow
open LaurentAudit Polynomial AddMonoidAlgebra
variable {k : Type*} [Field k] [CharZero k]
variable {ρ σ r s : ℤ} {d e n D p v m T : ℕ} {f g z b h w : k[X]} {P A : L k}

private theorem rowMultiplicityPow (x : k) {u : k[X]} (hu : u ≠ 0) (j : ℕ) :
    (u^j).rootMultiplicity x = j * u.rootMultiplicity x := by
  induction j with
  | zero => simp [rootMultiplicity_eq_zero, IsRoot]
  | succ j ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hu) hu), ih, Nat.succ_mul]

theorem parallelRow.multiplicity (par : parallelRow d f n g)
    (hd : 0 < d) (hf : f ≠ 0) (hg : g ≠ 0) (x : k) :
    d * g.rootMultiplicity x = n * f.rootMultiplicity x := by
  obtain ⟨c, hc, eq⟩ := par.power_balance hd hf hg
  rw [← rowMultiplicityPow x hg, eq, rootMultiplicity_C_mul hc, rowMultiplicityPow x hf]

theorem row_ord_mem (hf : f ≠ 0) : f.rootMultiplicity 0 ∈ f.support := by
  rw [rootMultiplicity_eq_natTrailingDegree']
  exact natTrailingDegree_mem_support_of_ne_zero hf

private theorem RowAt.overlap (ha : RowAt ρ σ A n g) (hr : 0 < ρ)
    {j : ℕ} (hj : j ∈ g.support) (cap : capped r s m A) :
    ∃ i : ℤ, ρ*i + σ*j = n ∧ r*i + s*j ≤ m := by
  rw [← ha.row] at hj
  obtain ⟨i, hi⟩ := topRow_grid ρ σ n A j hj
  refine ⟨i, hi, cap (i,j) (Finsupp.mem_support_iff.mpr ?_)⟩
  rw [← topRow_coeff hr.ne' (show wt ρ σ (i,j) = n from hi)]
  exact mem_support_iff.mp hj

/-- Transfer degree information at a common ordinate. The numerator's
    maximal weight in the opposite direction can only increase. -/
theorem row_transfer (hr : 0 < ρ) (hr' : 0 < r)
    (hp : RowAt ρ σ P d f) (hp' : RowAt r s P p b)
    (ha : RowAt ρ σ A n g) (ha' : RowAt r s A m h)
    {j l : ℕ} (hj : j ∈ b.support) (hl : l ∈ g.support)
    (bal : d*l = n*j) : n*p ≤ m*d := by
  obtain ⟨i, hi, hi'⟩ := hp'.overlap hr' hj hp.cap
  obtain ⟨u, hu, hu'⟩ := ha.overlap hr hl ha'.cap
  have eq : (d : ℤ)*l = (n : ℤ)*j := by exact_mod_cast bal
  have le : (n : ℤ)*p ≤ (m : ℤ)*d := by
    apply le_of_mul_le_mul_left _ hr
    calc
      ρ * (n * (p : ℤ)) =
          (r*n) * (ρ*i + σ*j) + (ρ*s-r*σ) * (n*j : ℤ) := by rw [← hi]; ring
      _ ≤ (r*n) * (d : ℤ) + (ρ*s-r*σ) * (n*j : ℤ) := add_le_add_left (mul_le_mul_of_nonneg_left hi' (by positivity)) _
      _ = (ρ*d) * (r*u + s*l) := by rw [← eq]; linear_combination -(r*d) * hu
      _ ≤ (ρ*d) * (m : ℤ) := mul_le_mul_of_nonneg_left hu' (by positivity)
      _ = ρ * (m * (d : ℤ)) := by ring
  exact_mod_cast le

/-- At the prior face the Jacobian bound is strict even when the
    current face has already reached equality. -/
theorem prior_strict (hd : 0 < d) (hor : d*T < p*D) (bound : e+D ≤ n+d)
    (scale : v*d = e*p) (lo : n*p ≤ m*d) : v+T < m+p := by
  have aux := Nat.mul_le_mul_right p bound
  rw [Nat.add_mul, Nat.add_mul] at aux
  rw [Nat.mul_comm D p, Nat.mul_comm d p] at aux
  apply Nat.lt_of_mul_lt_mul_right (a := d)
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm T d]
  omega

theorem parallel_of_strict (hs : ρ+σ = (D : ℤ)) (hp : RowAt ρ σ P d f)
    (ha : RowAt ρ σ A n g) (hz : RowAt ρ σ (jac P A) e z)
    (strict : e+D < n+d) : parallelRow d f n g := by
  have high := topRow_jac hp.cap ha.cap
  rw [topRow_eq_zero_of_lt hz.cap (show (e : ℤ) < d+(n : ℤ)-(ρ+σ) by omega),
    mul_zero, hp.row, ha.row, Int.cast_natCast, Int.cast_natCast] at high
  exact high.symm

structure Adjacent (ρ σ r s : ℤ) (P : L k) (d p D T : ℕ) (f b : k[X]) : Prop where
  main : RowAt ρ σ P d f
  prior : RowAt r s P p b
  positive : 0 < ρ
  prior_positive : 0 < r
  left : 0 < d
  right : 0 < p
  total : ρ+σ = D
  prior_total : r+s = T
  joined : b.rootMultiplicity 0 = f.natDegree
  slope : d*T < p*D

/-- For adjacent faces the same numerator must be parallel at the
    preceding face. Two transfers through the common vertex give equality. -/
theorem Adjacent.transfer (adj : Adjacent ρ σ r s P d p D T f b)
    (ha : RowAt ρ σ A n g) (hz : RowAt ρ σ (jac P A) e z)
    (ha' : RowAt r s A m h) (hz' : RowAt r s (jac P A) v w)
    (scale : v*d = e*p) (bal : d * g.natDegree = f.natDegree * n) :
    parallelRow p b m h ∧ m*d = n*p := by
  have lo := row_transfer adj.positive adj.prior_positive adj.main adj.prior ha ha'
    (row_ord_mem adj.prior.nz) (natDegree_mem_support_of_ne_zero ha.nz)
    (by rw [adj.joined, bal, Nat.mul_comm])
  have bound : e+D ≤ n+d := by
    have := hz.le (adj.main.cap.jac ha.cap)
    have := adj.total
    omega
  have strict := prior_strict adj.left adj.slope bound scale lo
  have par := parallel_of_strict adj.prior_total adj.prior ha' hz' strict
  have hi := row_transfer adj.prior_positive adj.positive adj.prior adj.main ha' ha
    (natDegree_mem_support_of_ne_zero adj.main.nz) (row_ord_mem ha'.nz)
    (by rw [par.multiplicity adj.right adj.prior.nz ha'.nz 0, adj.joined])
  exact ⟨par, le_antisymm hi lo⟩

end DegreeWindow
