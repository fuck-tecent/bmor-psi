import Conjectures.PlanarJacobian.DegreeWindowReduction.Chains
import Conjectures.PlanarJacobian.DegreeWindowReduction.LeadingRow
import Mathlib.Tactic.LinearCombination

namespace DegreeWindow.Chain
open LaurentAudit Polynomial
variable {k : Type*} [Field k] [CharZero k] {P Q : L k} {c : k}
variable {s : State} {ρ σ v : ℤ}

private theorem stop_arithmetic {i : ℤ} {m : ℕ}
    (hb : 0 < s.b) (ha : s.a < s.b*s.ell) (hr : 0 < ρ)
    (hv : ρ*((s.a:ℤ)+(1-(s.ell:ℤ))*s.b)+σ*s.b=v) (hs : ρ+σ=5*v)
    (hm : m=2 ∨ m=3) (hi : ρ*i=m*v) : (s.b < s.b*s.ell-s.a ∧ Complete s) := by
  have line : (5*(s.b:ℤ)-1)*v = ρ*((s.b:ℤ)*s.ell-s.a) := by
    linear_combination hv - (s.b:ℤ)*hs
  have eq : (((5*s.b-1:ℕ):ℤ))*i = m*((s.b*s.ell-s.a : ℕ):ℤ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 5*s.b), Nat.cast_sub ha.le]
    push_cast
    apply mul_left_cancel₀ hr.ne'
    linear_combination (5*(s.b:ℤ)-1)*hi + (m:ℤ)*line
  have div : (5*s.b-1) ∣ m*(s.b*s.ell-s.a) := by
    have h : (((5*s.b-1:ℕ):ℤ)) ∣ (m:ℤ)*((s.b*s.ell-s.a : ℕ):ℤ) := ⟨i,eq.symm⟩
    exact_mod_cast h
  have pos : 0 < m*(s.b*s.ell-s.a) := Nat.mul_pos (by omega) (by omega)
  have lo := Nat.le_of_dvd pos div
  have bound : s.b < s.b*s.ell-s.a := by rcases hm with rfl | rfl <;> omega
  obtain ⟨n,hn⟩ := div
  exact ⟨bound,stop_of_equation hm bound hn.symm⟩

omit [CharZero k] in
private theorem row_zero_grid {d : ℤ} (nz : (topRow ρ σ d P).eval 0 ≠ 0) :
    ∃ i : ℤ, ρ*i=d := by
  rw [← coeff_zero_eq_eval_zero] at nz
  obtain ⟨i,hi⟩ := topRow_grid ρ σ d P 0 (mem_support_iff.mpr nz)
  exact ⟨i, by simpa using hi⟩

/-- At the terminal direction the leading bracket is a nonzero constant.
    At least one of the two rows therefore meets the horizontal axis.
    Its integral abscissa supplies the integer in the stopping equation. -/
theorem critical_stop (hb : 0 < s.b) (ha : s.a < s.b*s.ell) (hr : 0 < ρ)
    (hv : ρ*((s.a:ℤ)+(1-(s.ell:ℤ))*s.b)+σ*s.b=v) (hs : ρ+σ=5*v)
    (hp : capped ρ σ (2*v) P) (hq : capped ρ σ (3*v) Q)
    (hc : c ≠ 0) (hj : jac P Q = AddMonoidAlgebra.single (0,0) c) :
    (s.b < s.b*s.ell-s.a ∧ Complete s) := by
  by_cases p : (topRow ρ σ (2*v) P).eval 0 ≠ 0
  · obtain ⟨i,hi⟩ := row_zero_grid p
    exact stop_arithmetic hb ha hr hv hs (m := 2) (Or.inl rfl) (i := i) (by simpa using hi)
  by_cases q : (topRow ρ σ (3*v) Q).eval 0 ≠ 0
  · obtain ⟨i,hi⟩ := row_zero_grid q
    exact stop_arithmetic hb ha hr hv hs (m := 3) (Or.inr rfl) (i := i) (by simpa using hi)
  have eq := topRow_jac hp hq
  rw [show 2*v + 3*v - (ρ+σ) = 0 by omega, hj, topRow_single,
    ite_eq_left (show wt ρ σ (0,0) = 0 by simp [wt]), monomial_zero_left] at eq
  have h := congrArg (Polynomial.eval 0) eq
  have nz : (ρ:k) ≠ 0 := Int.cast_ne_zero.mpr hr.ne'
  simp [not_ne_iff.mp p, not_ne_iff.mp q, nz, hc] at h

end DegreeWindow.Chain
