import Conjectures.PlanarJacobian.DegreeWindowReduction.NegativeRoot
import Conjectures.PlanarJacobian.DegreeWindowReduction.SplitForm

namespace DegreeWindow
open LaurentAudit Polynomial AddMonoidAlgebra
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
variable {P Q : L k} {c : k} {f : k[X]} {r s : ℤ} {p : ℕ}

/-- A prospective intervening face between the split row and the line x=4y.
Multiplicities force two fourth powers. The grid then forces slope 7/2,
which is incompatible with the pole order of a negative companion. -/
theorem split_forbidden (hc : c ≠ 0) (hj : jac P Q = single (0,0) c)
    (hr : 0 < r) (hs : 3*r+s < 0) (hp : 0 < p) (line : 8*(4*r+s) = p)
    (row : RowAt r s P p f) (deg : f.natDegree = 8)
    (low : ∃ j ∈ f.support, j < 8) (mult : ∀ z : k, 4 ∣ f.rootMultiplicity z) : False := by
  have grid : ∀ j ∈ f.support, ∃ i : ℤ, r*i + s*j = p := by
    rw [← row.row]
    exact topRow_grid _ _ _ _
  have gap : f.coeff 7 = 0 := by
    by_contra h
    obtain ⟨i,hi⟩ := grid _ (mem_support_iff.mpr h)
    have a : 28 < i := lt_of_mul_lt_mul_left (by omega : r*28 < r*i) hr.le
    have b : i < 29 := lt_of_mul_lt_mul_left (by omega : r*i < r*29) hr.le
    omega
  obtain ⟨x,y,hx,hy,ne⟩ := two_roots_of_gap deg low gap
  have ord (z : k) (hz : f.IsRoot z) : f.rootMultiplicity z = 4 := by
    have lo := (rootMultiplicity_pos row.nz).mpr hz
    have hi := root_lt_of_two row.nz hx hy ne z
    have := mult z
    omega
  have six := split_six row.nz deg gap (ord x hx).ge (ord y hy).ge ne
  obtain ⟨i,hi⟩ := grid _ (mem_support_iff.mpr six)
  have a : 24 < i := lt_of_mul_lt_mul_left (by omega : r*24 < r*i) hr.le
  have b : i < 26 := lt_of_mul_lt_mul_left (by omega : r*i < r*26) hr.le
  rw [show i = 25 by omega] at hi
  let E := (-(r+s)).toNat
  have hE : r+s = -(E:ℤ) := by unfold E; omega
  obtain ⟨z,hz,m,dv⟩ := negative_resonance hr.ne' hE hp (by omega) row hc hj hx hy ne
  rw [ord z hz] at dv
  have m1 : 2 < m := lt_of_mul_lt_mul_left (by omega : p*2 < p*m) hp.le
  have m2 : m < 3 := lt_of_mul_lt_mul_left (by omega : p*m < p*3) hp.le
  omega

end DegreeWindow
