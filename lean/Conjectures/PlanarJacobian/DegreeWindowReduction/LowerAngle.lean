import Conjectures.PlanarJacobian.DegreeWindowReduction.SplitGap
import Conjectures.PlanarJacobian.DegreeWindowReduction.CutLattice

namespace DegreeWindow
open LaurentAudit Polynomial AddMonoidAlgebra
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
variable {P Q : L k} {c : k} {f : k[X]} {r s : ℤ} {p : ℕ}

private theorem odd_factor : ∀ j : Fin 20, 0 < j.val → (2*j.val+1) ∣ 40 → j.val = 2 := by
  decide +kernel

private theorem angle_arithmetic {m E : ℕ} (hr : 0 < r) (hs : r+s = -(E:ℤ))
    (hE : 0 < E) (line : 56*r+16*s = p) (dv : E*8 = p*m)
    (grid : ∃ i : ℤ, r*i = p) : s = -3*r := by
  obtain ⟨i,hi⟩ := grid
  have pos : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h,Nat.mul_zero] at dv; omega
  have balance : (2*(m:ℤ)+1)*i = 40 := by
    have eq := congrArg (fun n : ℕ => (n:ℤ)) dv
    push_cast at eq
    apply mul_left_cancel₀ hr.ne'
    linear_combination (2*(m:ℤ)+1)*hi - line + 16*hs - 2*eq
  have div : 2*m+1 ∣ 40 := by
    exact_mod_cast (show 2*(m:ℤ)+1 ∣ 40 from ⟨i,balance.symm⟩)
  have le := Nat.le_of_dvd (by decide : 0 < 40) div
  have two : m = 2 := odd_factor ⟨m,by omega⟩ pos div
  rw [two] at dv
  omega

/-- Two roots of a row opposite the (−1,4) face each have order eight.
Combining the pole condition with the exponent lattice forces slope three. -/
theorem split_angle (hc : c ≠ 0) (hj : jac P Q = single (0,0) c)
    (hr : 0 < r) (hs : r+s < 0) (hp : 0 < p) (line : 56*r+16*s = p)
    (row : RowAt r s P p f) (deg : f.natDegree = 16)
    (mult : ∀ z, 8 ∣ f.rootMultiplicity z)
    {x y : k} (hx : f.IsRoot x) (hy : f.IsRoot y) (ne : x ≠ y) :
    s = -3*r := by
  have ord (z : k) (hz : f.IsRoot z) : f.rootMultiplicity z = 8 := by
    have lo := (rootMultiplicity_pos row.nz).mpr hz
    have hi := root_lt_of_two row.nz hx hy ne z
    have := mult z
    omega
  let E := (-(r+s)).toNat
  have hE : r+s = -(E:ℤ) := by unfold E; omega
  obtain ⟨z,hz,m,dv⟩ := negative_resonance hr.ne' hE hp (by omega) row hc hj hx hy ne
  rw [ord z hz] at dv
  apply angle_arithmetic hr hE (by omega) line dv
  have mem := row_ord_mem row.nz
  rw [← row.row] at mem
  obtain ⟨i,hi⟩ := topRow_grid r s p P _ mem
  rw [row.row] at hi
  by_cases z0 : f.IsRoot 0
  · rw [ord _ z0] at hi
    refine ⟨2*i-56,?_⟩
    push_cast at hi
    linear_combination 2*hi - line
  rw [rootMultiplicity_eq_zero z0] at hi
  exact ⟨i,by simpa using hi⟩

theorem single_angle {b : ℕ} {x : ℤ} (row : RowAt r s P p f)
    (line : r*x+s*b=p) (deg : f.natDegree=b) (low : ∃ j ∈ f.support, j<b)
    (one : ¬ ∃ u v : k, f.IsRoot u ∧ f.IsRoot v ∧ u ≠ v) :
    ∃ n : ℤ, s = -n*r := by
  have key : b-1 ∈ f.support := mem_support_iff.mpr fun h =>
    one (two_roots_of_gap deg low h)
  rw [← row.row] at key
  obtain ⟨i,hi⟩ := topRow_grid r s p P _ key
  obtain ⟨j,_,lt⟩ := low
  rw [Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one] at hi
  exact ⟨x-i,by linear_combination line - hi⟩

end DegreeWindow
