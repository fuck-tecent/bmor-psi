import Conjectures.PlanarJacobian.DegreeWindowReduction.LeadingRow
import Conjectures.PlanarJacobian.DegreeWindowReduction.RootFace

namespace DegreeWindow
open Polynomial LaurentAudit AddMonoidAlgebra
variable {k : Type*} [Field k] {F G : L k} {ρ σ d : ℤ} {h : ℕ}

theorem row_degree_at {x : ℤ} {y : ℕ}
    (hr : ρ < 0) (hi : 4 * ρ + σ < 0) (hw : wt ρ σ (x, y) = d)
    (upper : capped (-1) 4 (-x + 4 * (y : ℤ)) F) (top : F.coeff (x,y) ≠ 0) :
    (topRow ρ σ d F).natDegree = y := by
  have key : (topRow ρ σ d F).coeff y ≠ 0 := by rw [topRow_coeff hr.ne hw]; exact top
  apply le_antisymm _ (le_natDegree_of_ne_zero key)
  let p := topRow ρ σ d F
  have nz : p ≠ 0 := by
    intro zero
    change p.coeff y ≠ 0 at key
    simp [zero] at key
  have mem := natDegree_mem_support_of_ne_zero nz
  obtain ⟨i, eq⟩ := topRow_grid ρ σ d F _ mem
  have present : (i, p.natDegree) ∈ F.coeff.support := by
    apply Finsupp.mem_support_iff.mpr
    have he : wt ρ σ (i, p.natDegree) = d := eq
    rw [← topRow_coeff hr.ne he]
    exact mem_support_iff.mp mem
  have bound := upper _ present
  change -1 * i + 4 * (p.natDegree : ℤ) ≤ -x + 4 * (y : ℤ) at bound
  change ρ * x + σ * (y : ℤ) = d at hw
  change ρ * i + σ * (p.natDegree : ℤ) = d at eq
  change p.natDegree ≤ y
  by_contra bad
  have a := mul_nonpos_of_nonpos_of_nonneg hr.le
    (show 0 ≤ i - x - 4 * ((p.natDegree : ℤ) - y) by omega)
  have b := mul_neg_of_neg_of_pos hi (show (0 : ℤ) < (p.natDegree : ℤ) - y by omega)
  have z : ρ * (i - x - 4 * ((p.natDegree : ℤ) - y)) +
      (4 * ρ + σ) * ((p.natDegree : ℤ) - y) = 0 := by
    linear_combination eq - hw
  exact (add_neg_of_nonpos_of_neg a b).ne z

theorem row_commute [CharZero k] {c : k} (hh : 0 < h) (below : ρ + σ < 5 * (h : ℤ))
    (hp : capped ρ σ (2 * (h : ℤ)) F) (hq : capped ρ σ (3 * (h : ℤ)) G)
    (hj : jac F G = single (0, 0) c) :
    let P := topRow ρ σ (2 * (h : ℤ)) F
    let Q := topRow ρ σ (3 * (h : ℤ)) G
    2 * P * Q.derivative = 3 * P.derivative * Q := by
  have ne : wt ρ σ (0,0) ≠ 2 * (h : ℤ) + 3 * (h : ℤ) - (ρ + σ) := by
    simp only [wt, Nat.cast_zero, mul_zero, add_zero]
    omega
  have eq := topRow_jac hp hq
  rw [hj, topRow_single, ite_eq_right ne, mul_zero] at eq
  have cast₂ : C (((2 * (h : ℤ) : ℤ)) : k) = 2 * (h : k[X]) := by
    rw [Int.cast_mul, Int.cast_natCast, map_mul, C_eq_natCast]
    norm_num [C_ofNat]
  have cast₃ : C (((3 * (h : ℤ) : ℤ)) : k) = 3 * (h : k[X]) := by
    rw [Int.cast_mul, Int.cast_natCast, map_mul, C_eq_natCast]
    norm_num [C_ofNat]
  rw [cast₂, cast₃] at eq
  dsimp only
  apply mul_left_cancel₀ (show (h : k[X]) ≠ 0 from Nat.cast_ne_zero.mpr hh.ne')
  linear_combination -eq

private theorem touched {m : ℕ} (hr : ρ ≠ 0)
    (touch : ∃ e ∈ F.coeff.support, wt ρ σ e = d ∧ e.2 < m) :
    ∃ j ∈ (topRow ρ σ d F).support, j < m := by
  obtain ⟨⟨i,j⟩, h, hw, lt⟩ := touch
  refine ⟨j, mem_support_iff.mpr ?_, lt⟩
  rw [topRow_coeff hr hw]
  exact Finsupp.mem_support_iff.mp h

theorem leading_root [CharZero k] [IsAlgClosed k] {c : k}
    (lo : 0 < 7 * ρ + 2 * σ) (hi : 4 * ρ + σ < 0) (ht : ρ * 24 + σ * 7 = h)
    (hp : capped ρ σ (2 * (h : ℤ)) F) (hq : capped ρ σ (3 * (h : ℤ)) G)
    (up : capped (-1) 4 8 F) (uq : capped (-1) 4 12 G)
    (fp : F.coeff (48, 14) ≠ 0) (fq : G.coeff (72, 21) ≠ 0)
    (other : (∃ e ∈ F.coeff.support, wt ρ σ e = 2 * (h : ℤ) ∧ e.2 < 14) ∨
      (∃ e ∈ G.coeff.support, wt ρ σ e = 3 * (h : ℤ) ∧ e.2 < 21))
    (hj : jac F G = single (0, 0) c) :
    ∃ (f : k[X]) (a : k), f.natDegree = 7 ∧ a ≠ 0 ∧
      topRow ρ σ (2 * (h : ℤ)) F = C a * f ^ 2 ∧
      topRow ρ σ (3 * (h : ℤ)) G = C a * f ^ 3 ∧ f.rootMultiplicity 0 < 7 ∧
      ∀ j ∈ f.support, ∃ i : ℤ, ρ * i + σ * j = h := by
  have hr : ρ < 0 := by omega
  have hh : 0 < h := by omega
  have pe : wt ρ σ (48,14) = 2 * (h : ℤ) := by
    norm_num [wt]
    omega
  have qe : wt ρ σ (72,21) = 3 * (h : ℤ) := by
    norm_num [wt]
    omega
  have pd := row_degree_at hr hi pe (by norm_num; exact up) fp
  have qd := row_degree_at hr hi qe (by norm_num; exact uq) fq
  have comm := row_commute hh (by omega) hp hq hj
  refine common_face_grid pd qd comm ht (topRow_grid _ _ _ _) (topRow_grid _ _ _ _) ?_
  exact other.imp (touched hr.ne) (touched hr.ne)

/-- The companion for the square face provides the numerator 2 f W.
    Multiplication by f restores the signed leading exponent (24+i,7+deg W). -/
theorem early_companion_false [CharZero k] [IsAlgClosed k]
    {f P W : k[X]} {a : k} {i : ℤ} {D : ℕ}
    (lo : 0 < 7 * ρ + 2 * σ) (hi : 4 * ρ + σ < 0)
    (ht : ρ * 24 + σ * 7 = h) (hs : ρ + σ = D)
    (deg : f.natDegree = 7) (ha : a ≠ 0) (hp : P = C a * f ^ 2)
    (low : f.rootMultiplicity 0 < 7)
    (grid : ∀ j ∈ f.support, ∃ u : ℤ, ρ * u + σ * j = h)
    (ode : C ((2 * h : ℕ) : k) * P * W.derivative -
      C (D : k) * P.derivative * W = C (ρ : k) * P)
    (hw : ρ * i + σ * W.natDegree = (D : ℤ)) : False := by
  have hr : (ρ : k) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have nf : f ≠ 0 := by intro z; simp [z] at deg
  have np : P ≠ 0 := hp.symm ▸ mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero 2 nf)
  have nw : W ≠ 0 := by
    intro z
    rw [z, map_zero, mul_zero, mul_zero, sub_zero] at ode
    exact mul_ne_zero (C_ne_zero.mpr hr) np ode.symm
  let g := C (2 : k) * f * W
  have dg : g.natDegree = 7 + W.natDegree := by
    have two : (2 : k) ≠ 0 := by norm_num
    dsimp only [g]
    rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr two) nf) nw, natDegree_C_mul two, deg]
  have wg : ρ * (24 + i) + σ * g.natDegree = (h : ℤ) + D := by
    rw [dg]
    push_cast
    linear_combination ht + hw
  apply no_early_face lo hi ht hs deg low grid wg hr
  apply mul_left_cancel₀ (C_ne_zero.mpr ha)
  rw [hp] at ode
  simp only [g, derivative_mul, derivative_C, derivative_sq, Nat.cast_mul, Nat.cast_add,
    Nat.cast_ofNat, map_mul, map_add] at ode ⊢
  linear_combination ode

end DegreeWindow
