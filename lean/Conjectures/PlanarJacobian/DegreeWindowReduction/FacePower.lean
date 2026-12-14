import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Int.GCD
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace DegreeWindow
open Polynomial

variable {k : Type*} [Field k] [CharZero k]
variable {h D : ℕ} {f g : k[X]} {c x y : k}

private theorem face_power_rule (p : k[X]) (n : ℕ) :
    p * (p ^ n).derivative = C (n : k) * p ^ n * p.derivative := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_pow_succ, pow_succ, Nat.cast_succ]
    ring

/-- Clearing the common divisor in the face equation produces a
    logarithmic derivative of u^(h+D) r^D, where f=r*u and g=r*v. -/
private theorem face_log_derivative {u v r : k[X]}
    (hu : u ≠ 0) (hr : r ≠ 0)
    (eqn : C (h : k) * u * r * v.derivative -
        C ((h + D : ℕ) : k) * u.derivative * r * v -
        C (D : k) * u * r.derivative * v = C c * u ^ 2 * r) :
    let p := u ^ (h + D) * r ^ D
    p ∣ p.derivative * v := by
  dsimp only
  refine ⟨C (h : k) * v.derivative - C c * u, ?_⟩
  apply mul_left_cancel₀ (mul_ne_zero hu hr)
  rw [derivative_mul]
  linear_combination
    -(u ^ (h + D) * r ^ D) * eqn +
    (r * r ^ D * v) * face_power_rule u (h + D) +
    (u * u ^ (h + D) * v) * face_power_rule r D

/-- A reduced denominator of g/f cannot have a root. -/
theorem face_denominator [IsAlgClosed k] (hh : 0 < h) (hf : f ≠ 0)
    (ode : C (h : k) * f * g.derivative - C ((h + D : ℕ) : k) * f.derivative * g =
      C c * f ^ 2) : f ∣ g := by
  classical
  let r := EuclideanDomain.gcd f g
  obtain ⟨u, fu⟩ : r ∣ f := EuclideanDomain.gcd_dvd_left f g
  obtain ⟨v, gv⟩ : r ∣ g := EuclideanDomain.gcd_dvd_right f g
  have hr : r ≠ 0 := by intro z; apply hf; rw [fu, z, zero_mul]
  have hu : u ≠ 0 := by intro z; apply hf; rw [fu, z, mul_zero]
  have cop : IsCoprime u v := by
    refine ⟨EuclideanDomain.gcdA f g, EuclideanDomain.gcdB f g, ?_⟩
    apply mul_left_cancel₀ hr
    have bez : r = r * u * EuclideanDomain.gcdA f g + r * v * EuclideanDomain.gcdB f g := by
      rw [← fu, ← gv]
      exact EuclideanDomain.gcd_eq_gcd_ab f g
    linear_combination -bez
  have red : C (h : k) * u * r * v.derivative -
      C ((h + D : ℕ) : k) * u.derivative * r * v -
      C (D : k) * u * r.derivative * v = C c * u ^ 2 * r := by
    apply mul_left_cancel₀ hr
    rw [fu, gv, derivative_mul, derivative_mul] at ode
    simp only [Nat.cast_add, map_add] at ode ⊢
    linear_combination ode
  have hd : u.degree = 0 := by
    by_contra hdeg
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root u hdeg
    have nz := mul_ne_zero (pow_ne_zero (h + D) hu) (pow_ne_zero D hr)
    have root : (u ^ (h + D) * r ^ D).IsRoot z := by
      simp [IsRoot, show u.eval z = 0 from hz, zero_pow (show h + D ≠ 0 by omega)]
    have hv := isRoot_of_isRoot_of_dvd_derivative_mul nz (face_log_derivative hu hr red) root
    obtain ⟨a, b, he⟩ := cop
    have bad := congrArg (Polynomial.eval z) he
    simp [show u.eval z = 0 from hz, show v.eval z = 0 from hv] at bad
  rw [fu, gv]
  exact mul_dvd_mul_left r (isUnit_iff_degree_eq_zero.mpr hd).dvd

/-- The companion q=g/f satisfies a first-order equation with the
    smaller weight D. -/
theorem face_companion [IsAlgClosed k] (hh : 0 < h) (hf : f ≠ 0)
    (ode : C (h : k) * f * g.derivative - C ((h + D : ℕ) : k) * f.derivative * g =
      C c * f ^ 2) :
    ∃ q : k[X], g = f * q ∧
      C (h : k) * f * q.derivative - C (D : k) * f.derivative * q = C c * f := by
  obtain ⟨q, hq⟩ := face_denominator hh hf ode
  refine ⟨q, hq, ?_⟩
  apply mul_left_cancel₀ hf
  rw [hq, derivative_mul, Nat.cast_add, map_add] at ode
  linear_combination ode

private theorem face_companion_degree {q : k[X]} (hf : f ≠ 0)
    (hdeg : f.natDegree = 7) (hD : 0 < D) (hc : c ≠ 0)
    (hx : f.IsRoot x) (hy : f.IsRoot y) (hxy : x ≠ y)
    (eqn : C (h : k) * f * q.derivative - C (D : k) * f.derivative * q = C c * f) :
    q ≠ 0 ∧ h * q.natDegree = 7 * D := by
  classical
  have hq : q ≠ 0 := by rintro rfl; simp [hf, hc] at eqn
  have hd : (D : k) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have dvd : f ∣ f.derivative * q := by
    refine ⟨C (D : k)⁻¹ * (C (h : k) * q.derivative - C c), ?_⟩
    have inv : C (D : k) * C (D : k)⁻¹ = (1 : k[X]) := by
      rw [← map_mul, mul_inv_cancel₀ hd, map_one]
    linear_combination -C (D : k)⁻¹ * eqn - (f.derivative * q) * inv
  have sub : ({x, y} : Finset k).val ⊆ q.roots := by
    intro z hz
    apply (mem_roots hq).mpr
    apply isRoot_of_isRoot_of_dvd_derivative_mul hf dvd
    simp only [Finset.mem_val, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have large : 2 ≤ q.natDegree := by
    simpa [hxy] using card_le_degree_of_subset_roots sub
  let n := f.natDegree + q.derivative.natDegree
  have shifted : f.derivative.natDegree + q.natDegree = n := by
    simp only [n, natDegree_derivative]
    omega
  have vanish : f.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by
    simp only [n, natDegree_derivative]
    omega)
  have term₁ : (f * q.derivative).coeff n = f.leadingCoeff * q.derivative.leadingCoeff :=
    coeff_mul_add_eq_of_natDegree_le le_rfl le_rfl
  have term₂ : (f.derivative * q).coeff n = f.derivative.leadingCoeff * q.leadingCoeff := by
    rw [← shifted, coeff_mul_add_eq_of_natDegree_le le_rfl le_rfl]
    rfl
  have top := congrArg (fun p : k[X] => p.coeff n) eqn
  simp only [mul_assoc, coeff_sub, coeff_C_mul, term₁, term₂, vanish, mul_zero,
    leadingCoeff_derivative, hdeg] at top
  refine ⟨hq, ?_⟩
  have balance : (h : k) * q.natDegree = ((7 : ℕ) : k) * D := by
    apply mul_right_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr hf) (leadingCoeff_ne_zero.mpr hq))
    linear_combination top
  exact_mod_cast balance

theorem face_power_balance [IsAlgClosed k] (hh : 0 < h) (hD : 0 < D) (hc : c ≠ 0)
    (hdeg : f.natDegree = 7) (hx : f.IsRoot x) (hy : f.IsRoot y) (hxy : x ≠ y)
    (ode : C (h : k) * f * g.derivative - C ((h + D : ℕ) : k) * f.derivative * g =
      C c * f ^ 2) :
    h ∣ 7 * D ∧ h * g.natDegree = 7 * (h + D) := by
  have hf : f ≠ 0 := by intro hz; simp [hz] at hdeg
  obtain ⟨q, hq, eqn⟩ := face_companion hh hf ode
  obtain ⟨nq, bal⟩ := face_companion_degree hf hdeg hD hc hx hy hxy eqn
  refine ⟨⟨q.natDegree, bal.symm⟩, ?_⟩
  rw [hq, natDegree_mul hf nq, hdeg, Nat.mul_add, bal]
  ring

/-- A signed lattice exponent of the companion numerator upgrades
    divisibility by the y-degree multiple to divisibility by D itself. -/
theorem face_power_primitive {ρ σ i : ℤ} {n : ℕ}
    (hr : ρ ≠ 0) (hf : ρ * 24 + σ * 7 = h) (hg : ρ * i + σ * n = (h : ℤ) + D)
    (hb : h * n = 7 * (h + D)) : h ∣ D := by
  have cast : (h : ℤ) * n = 7 * ((h : ℤ) + D) := by exact_mod_cast hb
  have eq : 7 * i = 24 * (n : ℤ) := by
    apply mul_left_cancel₀ hr
    linear_combination 7 * hg - (n : ℤ) * hf - cast
  obtain ⟨m, hm⟩ : 7 ∣ n := by omega
  rw [hm, show h * (7 * m) = 7 * (h * m) by ring] at hb
  exact (Nat.dvd_add_iff_right (dvd_refl h)).2 ⟨m, by omega⟩

/-- On a parallel edge the integral weight ratio gives precisely the
    divisibility used in the successor table. -/
theorem face_weight_divisor {a b ρ σ : ℤ} (hh : 0 < h)
    (ht : ρ * 24 + σ * 7 = h) (he : ρ * a + σ * b = h)
    (hs : ρ + σ = D) (hd : h ∣ D) :
    24 * b - 7 * a ∣ 17 * (Int.gcd (24 - a) (7 - b) : ℤ) := by
  have geom : (h : ℤ) * (17 + b - a) = (24 * b - 7 * a) * D := by
    rw [← ht, ← hs]
    linear_combination -17 * (he.trans ht.symm)
  obtain ⟨q, hq⟩ := hd
  have fac : 17 + b - a = (24 * b - 7 * a) * (q : ℤ) := by
    apply mul_left_cancel₀ (show (h : ℤ) ≠ 0 by exact_mod_cast hh.ne')
    rw [geom, hq, Nat.cast_mul]
    ring
  have dx : 24 * b - 7 * a ∣ 17 * (24 - a) := by
    refine ⟨24 * (q : ℤ) - 1, ?_⟩
    linear_combination 24 * fac
  have dy : 24 * b - 7 * a ∣ 17 * (7 - b) := by
    refine ⟨7 * (q : ℤ) - 1, ?_⟩
    linear_combination 7 * fac
  rw [Int.gcd_eq_gcd_ab, mul_add, ← mul_assoc, ← mul_assoc]
  exact dvd_add (dvd_mul_of_dvd_left dx _) (dvd_mul_of_dvd_left dy _)

/-- At a simple root the derivative of the companion equation
    excludes the diagonal weight h=D. -/
theorem face_weights_ne [IsAlgClosed k] (hh : 0 < h) (hc : c ≠ 0)
    (hf : f ≠ 0) (hx : f.IsRoot x) (hs : f.derivative.eval x ≠ 0)
    (ode : C (h : k) * f * g.derivative - C ((h + D : ℕ) : k) * f.derivative * g =
      C c * f ^ 2) : h ≠ D := by
  intro he
  subst D
  obtain ⟨q, _, eqn⟩ := face_companion hh hf ode
  have hd : (h : k) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  have hz : f.eval x = 0 := hx
  have hq : q.eval x = 0 := by
    simpa [hz, hd, hs] using congrArg (Polynomial.eval x) eqn
  have diff := congrArg (fun p : k[X] => p.derivative.eval x) eqn
  simp only [map_sub, derivative_mul, derivative_C, eval_sub, eval_mul, eval_add,
    eval_zero, eval_C, hz, hq, zero_mul, mul_zero, zero_add, add_zero, sub_self] at diff
  exact (mul_ne_zero hc hs) diff.symm

end DegreeWindow
