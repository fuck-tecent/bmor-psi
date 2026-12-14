import Conjectures.PlanarJacobian.DegreeWindowReduction.FaceDirection

namespace DegreeWindow
open Polynomial

/-- The excess of the bracket bound over the actual weight decreases
    after cancelling a common power. The bound on the new numerator may
    grow, while its excess necessarily decreases. -/
theorem companion_minimum {d D n e : ℕ} {Good : ℕ → ℕ → Prop}
    (hd : 0 < d) (init : Good n e)
    (bound : ∀ {u v}, Good u v → v+D ≤ u+d)
    (lower : ∀ {u v}, Good u v → v+D < u+d →
      ∃ w < d*u, Good w ((d-1)*u+v)) :
    ∃ u v, Good u v ∧ u+d = v+D := by
  classical
  let occurs (r : ℕ) := ∃ u v, Good u v ∧ u+d = v+D+r
  have ex : ∃ r, occurs r := by
    have := bound init
    exact ⟨n+d-(e+D), n, e, init, by omega⟩
  obtain ⟨u, v, h, heq⟩ := Nat.find_spec ex
  refine ⟨u, v, h, ?_⟩
  by_contra ne
  obtain ⟨w, hw, hn⟩ := lower h (by omega)
  have hb := bound hn
  have ht : d*u = (d-1)*u+u := by
    simpa [Nat.add_mul] using congrArg (fun j : ℕ => j*u) (show d = d-1+1 by omega)
  have occurs' : occurs (w+d-((d-1)*u+v+D)) := ⟨w, _, hn, by omega⟩
  have := Nat.find_min' ex occurs'
  omega

variable {k : Type*} [Field k] [CharZero k]

/-- The homogeneous equation for a row of weight e against a row of weight d. -/
def parallelRow (d : ℕ) (f : k[X]) (e : ℕ) (g : k[X]) : Prop :=
  C (d : k) * f * g.derivative - C (e : k) * f.derivative * g = 0

variable {d e n D : ℕ} {f g z : k[X]}

theorem parallelRow.mul (hg : parallelRow d f n g) (hz : parallelRow d f e z) :
    parallelRow d f (n+e) (g*z) := by
  unfold parallelRow at *
  rw [derivative_mul, Nat.cast_add, map_add]
  linear_combination z * hg + g * hz

theorem parallelRow.scale (hg : parallelRow d f n g) (c : k) :
    parallelRow d f n (C c * g) := by
  unfold parallelRow at *
  rw [derivative_mul, derivative_C]
  linear_combination C c * hg

theorem parallelRow.pow (hg : parallelRow d f n g) (i : ℕ) :
    parallelRow d f (i*n) (g^i) := by
  induction i with
  | zero => simp [parallelRow]
  | succ i ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hg

theorem parallelRow.power_balance (hg : parallelRow d f n g)
    (hd : 0 < d) (hf : f ≠ 0) (hne : g ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ g^d = C c * f^n := by
  have eq := proportional_solution hd hf (pow_ne_zero d hne)
    (show d ∣ d*n from ⟨n, rfl⟩) (hg.pow d)
  rwa [Nat.mul_div_cancel_left n hd] at eq

private theorem row_power_derivative (p : k[X]) (i : ℕ) :
    p * (p^i).derivative = C (i : k) * p^i * p.derivative := by
  cases i with
  | zero => simp
  | succ i =>
    rw [derivative_pow_succ, pow_succ, Nat.cast_succ]
    ring

/-- A pole of the rational companion w/u would give a common root of
    its reduced numerator and denominator. -/
private theorem companion_log {u w : k[X]} {c : k} (hf : f ≠ 0) (hu : u ≠ 0)
    (eqn : C (d : k) * f * (w.derivative * u - u.derivative * w) -
      C (D : k) * f.derivative * w * u = C c * f * u^2) :
    u^d * f^D ∣ (u^d * f^D).derivative * w := by
  refine ⟨C (d : k) * w.derivative - C c * u, ?_⟩
  apply mul_left_cancel₀ (mul_ne_zero hf hu)
  rw [derivative_mul]
  linear_combination
    -(u^d * f^D) * eqn +
    (f * f^D * w) * row_power_derivative u d +
    (u * u^d * w) * row_power_derivative f D

private theorem companion_clear [IsAlgClosed k] {v : k[X]} {c : k}
    (hd : 0 < d) (hf : f ≠ 0) (hz : z ≠ 0)
    (eqn : C (d : k) * f * (v.derivative * z - z.derivative * v) -
      C (D : k) * f.derivative * v * z = C c * f * z^2) : z ∣ v := by
  classical
  let r := EuclideanDomain.gcd z v
  obtain ⟨u, zu⟩ : r ∣ z := EuclideanDomain.gcd_dvd_left z v
  obtain ⟨w, vw⟩ : r ∣ v := EuclideanDomain.gcd_dvd_right z v
  have hr : r ≠ 0 := by intro he; apply hz; rw [zu, he, zero_mul]
  have hu : u ≠ 0 := by intro he; apply hz; rw [zu, he, mul_zero]
  have cop : IsCoprime u w := by
    refine ⟨EuclideanDomain.gcdA z v, EuclideanDomain.gcdB z v, ?_⟩
    apply mul_left_cancel₀ hr
    have bez : r = r*u*EuclideanDomain.gcdA z v + r*w*EuclideanDomain.gcdB z v := by
      rw [← zu, ← vw]
      exact EuclideanDomain.gcd_eq_gcd_ab z v
    linear_combination -bez
  have red : C (d : k) * f * (w.derivative*u - u.derivative*w) -
      C (D : k) * f.derivative * w * u = C c * f * u^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hr)
    rw [zu, vw, derivative_mul, derivative_mul] at eqn
    linear_combination eqn
  have deg : u.degree = 0 := by
    by_contra hn
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root u hn
    have root : (u^d * f^D).IsRoot x := by
      simp [IsRoot, show u.eval x = 0 from hx, zero_pow hd.ne']
    have nz := mul_ne_zero (pow_ne_zero d hu) (pow_ne_zero D hf)
    have hw := isRoot_of_isRoot_of_dvd_derivative_mul nz (companion_log hf hu red) root
    obtain ⟨a, b, he⟩ := cop
    have bad := congrArg (Polynomial.eval x) he
    simp [show u.eval x = 0 from hx, show w.eval x = 0 from hw] at bad
  rw [zu, vw]
  exact mul_dvd_mul_left r (isUnit_iff_degree_eq_zero.mpr deg).dvd

/-- At the least excess, the companion is the polynomial f*g/z.
    This identity keeps the numerator and denominator for adjacent faces. -/
theorem companion_quotient [IsAlgClosed k] {c : k}
    (hd : 0 < d) (hf : f ≠ 0) (hz : z ≠ 0) (ht : n+d = e+D)
    (hpar : parallelRow d f e z)
    (eqn : C (d : k) * f * g.derivative - C (n : k) * f.derivative * g = C c * z) :
    ∃ w : k[X], f*g = z*w ∧
      C (d : k) * f * w.derivative - C (D : k) * f.derivative * w = C c * f := by
  have wt : C (n : k) + C (d : k) = C (e : k) + C (D : k) := by
    simpa only [Nat.cast_add, map_add] using congrArg (fun i : ℕ => C (i : k)) ht
  unfold parallelRow at hpar
  have rat : C (d : k) * f * ((f*g).derivative * z - z.derivative * (f*g)) -
      C (D : k) * f.derivative * (f*g) * z = C c * f * z^2 := by
    rw [derivative_mul]
    linear_combination (f*z) * eqn - (f*g) * hpar + (f*f.derivative*g*z) * wt
  obtain ⟨w, hw⟩ := companion_clear hd hf hz rat
  refine ⟨w, hw, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hz)
  rw [hw, derivative_mul] at rat
  linear_combination rat

end DegreeWindow
