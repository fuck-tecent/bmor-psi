import Conjectures.PlanarJacobian.DegreeWindowReduction.TotalFaceShift
import Conjectures.PlanarJacobian.DegreeWindowReduction.CenterRow
import Conjectures.PlanarJacobian.DegreeWindowReduction.RightSide

namespace DegreeWindow
open LaurentAudit Polynomial AddMonoidAlgebra
variable {k : Type*} [Field k] {β : k} {P A : L k}
variable {f g b z h : k[X]} {r s : ℤ} {p n v e m : ℕ}

/-- A possible intervening face at the chosen root of the split row. -/
structure SplitTest (P : L k) (f : k[X]) (β : k) (r s : ℤ) (p : ℕ) (b : k[X]) : Prop where
  ord : f.rootMultiplicity β = 8
  pos : 0 < r
  later : 3*r+s < 0
  weight : 0 < p
  line : 8*(4*r+s) = p
  row : RowAt r s (shiftMap 3 β P) p b
  deg : b.natDegree = 8

private theorem ramify_one (F : L k) : ramify 1 F = F := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => exact ramify_zero 1
  | add U V u v => rw [ramify_add,u,v]
  | single u a => rw [ramify_single]; simp [ramifyIndex]

theorem RowAt.shift_three (ha : RowAt 1 (-3) A n g) (β : k) :
    RowAt 1 (-3) (shiftMap 3 β A) n (g.comp (X+C β)) := by
  have h := ha.center (gap := 1) (u := n) (τ := -3) (by decide)
    (by decide) (by decide) (by simp) β
  rw [centerRow, ramify_one, show -(-3:ℤ) = 3 by decide] at h
  exact h

private theorem shifted_mult (g : k[X]) (β : k) :
    (g.comp (X+C β)).rootMultiplicity 0 = g.rootMultiplicity β := by
  simpa using rootMultiplicity_comp_C_mul_X_add_C g 1 β 0 isUnit_one

private theorem split_strict (test : SplitTest P f β r s p b)
    (le : e ≤ n + 10) (lo : n*p ≤ m*8) (scale : v*8 = e*p) :
    (v:ℤ) < (p:ℤ)+m-(r+s) := by
  have h := Nat.mul_le_mul_right p le
  rw [Nat.add_mul] at h
  have := test.line
  have := test.later
  omega

variable [CharZero k]

/-- The low exponent is preserved by the shift. In a steeper direction
    this vertex still gives a lower bound on the new numerator weight. -/
theorem SplitTest.transfer (test : SplitTest P f β r s p b)
    (hp : RowAt 1 (-3) P 8 f) (ha : RowAt 1 (-3) A n g)
    (hz : RowAt r s (shiftMap 3 β (jac P A)) v z)
    (ord : g.rootMultiplicity β = n) (le : e ≤ n+10) (scale : v*8 = e*p) :
    ∃ m : ℕ, ∃ h : k[X], RowAt r s (shiftMap 3 β A) m h ∧
      parallelRow p b m h ∧ m*8=n*p := by
  have ac := ha.shift_three β
  have pc := hp.shift_three β
  have go : (g.comp (X+C β)).rootMultiplicity 0 = n := (shifted_mult g β).trans ord
  have fo : (f.comp (X+C β)).rootMultiplicity 0 = 8 := (shifted_mult f β).trans test.ord
  have vert := (ac.low_endpoint (by decide) go (i := 4*(n:ℤ)) (by omega)).1
  have lo : ((0:ℕ):ℤ) ≤ wt r s (4*(n:ℤ),n) := by
    have pos : 0 < 4*r+s := by have := test.line; have := test.weight; omega
    rw [show wt r s (4*(n:ℤ),n) = (4*r+s)*n by unfold wt; ring]
    exact mul_nonneg pos.le (by positivity)
  obtain ⟨m,h,_,ha'⟩ := rowAt_of_vertex test.pos.ne' lo vert
  have bound := row_transfer (by decide) test.pos pc test.row ac ha'
    (natDegree_mem_support_of_ne_zero test.row.nz) (row_ord_mem ac.nz)
    (by rw [test.deg,go,Nat.mul_comm])
  have strict := split_strict test le bound scale
  rw [← shiftMap_jac] at hz
  have eq := topRow_jac test.row.cap ha'.cap
  rw [topRow_eq_zero_of_lt hz.cap strict, mul_zero, test.row.row, ha'.row,
    Int.cast_natCast, Int.cast_natCast] at eq
  have aligned : parallelRow p b m h := eq.symm
  have hi := row_transfer test.pos (by decide) test.row pc ha' ac (row_ord_mem pc.nz)
    (natDegree_mem_support_of_ne_zero ha'.nz)
    (by rw [fo, homogeneous_degree test.row.nz ha'.nz aligned, test.deg, Nat.mul_comm])
  exact ⟨m,h,ha',aligned,le_antisymm hi bound⟩

end DegreeWindow
