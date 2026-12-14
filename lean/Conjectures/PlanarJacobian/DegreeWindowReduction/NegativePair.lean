import Conjectures.PlanarJacobian.DegreeWindowReduction.Companion

namespace DegreeWindow
open LaurentAudit Polynomial AddMonoidAlgebra
variable {k : Type*} [Field k] {ρ σ : ℤ} {d e n E : ℕ} {f g z : k[X]} {P A Q : L k}

/-- A negative value of ρ+σ is handled by recording the bracket weight
    minus E. Starting from a sufficiently high power keeps it nonnegative. -/
private def BelowPair (ρ σ : ℤ) (P : L k) (d : ℕ) (f : k[X]) (E n e : ℕ) : Prop :=
  d ≤ e ∧ descentPair ρ σ P d f n (e+E)

variable [CharZero k]

theorem below_numerator (hr : ρ ≠ 0) (hs : ρ+σ = -(E:ℤ))
    (hp : RowAt ρ σ P d f) (hde : d ≤ e) (hz : RowAt ρ σ (jac P A) (e+E) z) :
    ∃ n : ℕ, ∃ g : k[X], RowAt ρ σ A n g := by
  have ne : A ≠ 0 := by
    rintro rfl
    have zero : jac P 0 = 0 := by simp [jac, dx, dy]
    exact hz.nz (hz.row.symm.trans (by rw [zero, topRow_zero]))
  obtain ⟨i, cap, nz⟩ := exists_topRow σ hr ne
  have order := hz.le (hp.cap.jac cap)
  have nn : 0 ≤ i := by omega
  refine ⟨i.toNat, topRow ρ σ i A, ?_, ?_, nz⟩
  · rwa [Int.toNat_of_nonneg nn]
  · rw [Int.toNat_of_nonneg nn]

private theorem below_bound (hs : ρ+σ = -(E:ℤ)) (hp : RowAt ρ σ P d f)
    (h : BelowPair ρ σ P d f E n e) : e+0 ≤ n+d := by
  obtain ⟨_, _, _, _, _, ha, hz, _⟩ := h
  have := hz.le (hp.cap.jac ha.cap)
  omega

private theorem below_start (P Q : L k) (m : ℕ) :
    jac P (P^(m+1)*Q) = P^(m+1) * jac P Q := by
  induction m with
  | zero => simpa using companion_initial_jac P Q
  | succ m ih =>
    rw [pow_succ' P (m+1), mul_assoc, companion_initial_jac, ih, mul_assoc]

private theorem below_step (hr : ρ ≠ 0) (hs : ρ+σ = -(E:ℤ))
    (hd : 0 < d) (hp : RowAt ρ σ P d f)
    (pair : BelowPair ρ σ P d f E n e) (strict : e+0 < n+d) :
    ∃ u < d*n, BelowPair ρ σ P d f E u ((d-1)*n+e) := by
  obtain ⟨de, _, A, g, z, ha, hz, par⟩ := pair
  have aligned : parallelRow d f n g := by
    have high := topRow_jac hp.cap ha.cap
    rw [topRow_eq_zero_of_lt hz.cap (show ((e+E:ℕ):ℤ) < d+(n:ℤ)-(ρ+σ) by omega),
      mul_zero, hp.row, ha.row, Int.cast_natCast, Int.cast_natCast] at high
    exact high.symm
  obtain ⟨c, cap⟩ := cancel_row hr hd hp ha aligned
  let B := A^d - single (0,0) c * P^n
  have pos : (d:k) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have dz : RowAt ρ σ (jac P B) ((d-1)*n+e+E) (C (d:k) * g^(d-1) * z) := by
    have eq : jac P B = single (0,0) (d:k) * A^(d-1) * jac P A := by
      have cut := companion_step_jac P A (d-1) n c
      rw [Nat.sub_add_cancel hd] at cut
      exact cut
    rw [eq, Nat.add_assoc]
    exact ((ha.pow (d-1)).scale pos).mul hz
  have de' : d ≤ (d-1)*n+e := by omega
  obtain ⟨w, b, hb⟩ := below_numerator hr hs hp de' dz
  have small := hb.le cap
  refine ⟨w, by omega, de', by omega, B, b, _, hb, dz, ?_⟩
  rw [Nat.add_assoc]
  exact ((aligned.pow (d-1)).scale (d:k)).mul par

/-- Rational companion data for a nonpositive weight sum. Here e denotes
    the actual bracket weight, with the offset restored. -/
theorem below_critical (hr : ρ ≠ 0) (hs : ρ+σ = -(E:ℤ))
    (hd : 0 < d) (hp : RowAt ρ σ P d f)
    {c : k} (hc : c ≠ 0) (hj : jac P Q = single (0,0) c) :
    ∃ (n e : ℕ) (g z : k[X]), n+d+E=e ∧ g ≠ 0 ∧ z ≠ 0 ∧ parallelRow d f e z ∧
      C (d:k)*f*g.derivative - C (n:k)*f.derivative*g = C (ρ:k)*z := by
  let j := (E+1)*d-E
  have low := Nat.le_mul_of_pos_right E hd
  have hjd : d ≤ j := by unfold j; rw [Nat.succ_mul]; omega
  have eq : j+E = (E+1)*d := by unfold j; rw [Nat.succ_mul]; omega
  have hz : RowAt ρ σ (jac P (P^(E+1)*Q)) (j+E) (C c * f^(E+1)) := by
    rw [below_start, hj, mul_comm (P^(E+1)), eq]
    exact (hp.pow _).scale hc
  obtain ⟨m, b, ha⟩ := below_numerator hr hs hp hjd hz
  have init : BelowPair ρ σ P d f E m j := by
    refine ⟨hjd, by omega, _, b, _, ha, hz, ?_⟩
    rw [eq]
    have par : parallelRow d f d f := by unfold parallelRow; ring
    exact (par.pow (E+1)).scale c
  obtain ⟨n,e,⟨_,_,A,g,z,ag,az,par⟩,balance⟩ :=
    companion_minimum (D := 0) hd init (below_bound hs hp) (below_step hr hs hd hp)
  have top := topRow_jac hp.cap ag.cap
  rw [show (d:ℤ)+n-(ρ+σ) = ((e+E:ℕ):ℤ) by omega, az.row, hp.row, ag.row,
    Int.cast_natCast, Int.cast_natCast] at top
  exact ⟨n,e+E,g,z,by omega,ag.nz,az.nz,par,top.symm⟩

end DegreeWindow
