import Conjectures.PlanarJacobian.DegreeWindowReduction.Companion

namespace DegreeWindow
open LaurentAudit Polynomial AddMonoidAlgebra

variable {k : Type*} [Field k] [CharZero k]
variable {P A : L k} {f z t : k[X]} {d n e : ℕ} {c : k}

/-- In the diagonal grading, multiplication by y compensates for
the increase in weight from differentiating with respect to y. -/
theorem diagonal_source (hp : RowAt 1 (-1) P d f) (hc : c ≠ 0)
    (hd : f.derivative ≠ 0) :
    RowAt 1 (-1) (single (0,1) c * dy P) d (C c * X * f.derivative) := by
  have hx : capped 1 (-1) 1 (single (1,0) (1:k)) := capped.single _ (by decide)
  have hy : capped 1 (-1) (-1) (single (0,1) c) := capped.single _ (by decide)
  have he : jac (single (1,0) 1) P = dy P := by
    simp [jac, dx_single, dy_single, show single (0,0) (1:k) = (1 : L k) from rfl]
  have cx := hx.jac hp.cap
  have ex := topRow_jac hx hp.cap
  rw [he] at cx ex
  have eq : topRow 1 (-1) (1+(d:ℤ)-(1 + -1)) (dy P) = f.derivative := by
    simpa [topRow_single, wt, hp.row] using ex
  have cy : topRow 1 (-1) (-1) (single (0,1) c) = C c * X := by
    rw [topRow_single, if_pos (by decide), ← monomial_one_one_eq_X, C_mul_monomial, mul_one]
  have ar : -1 + (1+(d:ℤ)-(1 + -1)) = d := by omega
  refine ⟨?_, ?_, mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hc) X_ne_zero) hd⟩
  · simpa only [ar] using hy.mul cx
  · simpa only [ar, cy, eq] using topRow_mul hy cx

/-- At every cancellation step the same source t remains in the bracket,
and only its parallel multiplier z changes. -/
private def diagonalPair (P : L k) (d : ℕ) (f t : k[X]) (n e : ℕ) : Prop :=
  ∃ (m : ℕ) (A : L k) (g z : k[X]), e = m+d ∧
    RowAt 1 (-1) A n g ∧ RowAt 1 (-1) (jac P A) e (t*z) ∧ parallelRow d f m z

private theorem diagonal_bound (hp : RowAt 1 (-1) P d f)
    (h : diagonalPair P d f t n e) : e+0 ≤ n+d := by
  obtain ⟨_, _, _, _, _, ha, hz, _⟩ := h
  have := hz.le (hp.cap.jac ha.cap)
  omega

private theorem diagonal_lower (hd : 0 < d) (hp : RowAt 1 (-1) P d f)
    (h : diagonalPair P d f t n e) (strict : e+0 < n+d) :
    ∃ w < d*n, diagonalPair P d f t w ((d-1)*n+e) := by
  obtain ⟨m, A, g, z, he, ha, hz, par⟩ := h
  have aligned : parallelRow d f n g := by
    have high := topRow_jac hp.cap ha.cap
    rw [topRow_eq_zero_of_lt hz.cap (show (e:ℤ) < d+(n:ℤ)-(1 + -1) by omega),
      mul_zero, hp.row, ha.row, Int.cast_natCast, Int.cast_natCast] at high
    exact high.symm
  obtain ⟨c, cap⟩ := cancel_row (by decide) hd hp ha aligned
  let B := A^d - single (0,0) c * P^n
  have pos : (d : k) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have dz : RowAt 1 (-1) (jac P B) ((d-1)*n+e) (t*(C (d:k)*g^(d-1)*z)) := by
    have eq : jac P B = single (0,0) (d : k) * A^(d-1) * jac P A := by
      have cut := companion_step_jac P A (d-1) n c
      rw [Nat.sub_add_cancel hd] at cut
      exact cut
    rw [eq, show t*(C (d:k)*g^(d-1)*z) = C (d:k)*g^(d-1)*(t*z) by ring]
    exact ((ha.pow (d-1)).scale pos).mul hz
  have de : d ≤ (d-1)*n+e := by omega
  obtain ⟨w, b, hb⟩ := numerator_exists (D := 0) (by decide) (by decide) hp de dz
  have small := hb.le cap
  exact ⟨w, by omega, (d-1)*n+m, B, b, _, by omega, hb, dz,
    ((aligned.pow (d-1)).scale (d : k)).mul par⟩

theorem diagonal_descent (hd : 0 < d) (hp : RowAt 1 (-1) P d f)
    (ht : RowAt 1 (-1) (jac P A) d t) :
    ∃ (n : ℕ) (g z : k[X]), g ≠ 0 ∧ z ≠ 0 ∧ parallelRow d f n z ∧
      C (d:k) * f * g.derivative - C (n:k) * f.derivative * g = t*z := by
  obtain ⟨i, b, hb⟩ := numerator_exists (D := 0) (by decide) (by decide) hp (le_refl d) ht
  have init : diagonalPair P d f t i d :=
    ⟨0, A, b, 1, by omega, hb, by simpa using ht, by simp [parallelRow]⟩
  obtain ⟨u,v,⟨m,B,g,z,he,ha,hz,par⟩,crit⟩ :=
    companion_minimum (D := 0) hd init (diagonal_bound hp) (diagonal_lower hd hp)
  have eq := topRow_jac hp.cap ha.cap
  rw [show (d:ℤ)+u-(1 + -1) = v by omega, hz.row, hp.row, ha.row,
    Int.cast_natCast, Int.cast_natCast, Int.cast_one, map_one, one_mul] at eq
  have ne : z ≠ 0 := fun h => hz.nz (by rw [h,mul_zero])
  exact ⟨u, g, z, ha.nz, ne, (show m = u by omega) ▸ par, eq.symm⟩

end DegreeWindow
