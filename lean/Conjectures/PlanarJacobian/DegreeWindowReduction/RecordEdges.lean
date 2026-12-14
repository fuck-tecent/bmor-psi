import Conjectures.PlanarJacobian.DegreeWindowReduction.CutRecord
import Conjectures.PlanarJacobian.DegreeWindowReduction.RotateFace
import Conjectures.PlanarJacobian.DegreeWindowReduction.Initial8
import Conjectures.PlanarJacobian.DegreeWindowReduction.Edge9First

namespace DegreeWindow.Chain
open LaurentAudit Polynomial
variable {k : Type*} [Field k] {P Q : Plane k}

/-- The first step from (9,27) is vertical and leaves both polynomials unchanged. -/
theorem Record.site9 (r : Record (start 9 27) (embed P) (embed Q)) :
    Site (next (start 9 27) 0 3) (embed P) (embed Q) := by
  obtain ⟨dx,dy,g,_,_,_,step,_,site⟩ := r
  obtain ⟨hx,hy,hg⟩ := first_9_27 step
  change 9-dx = 9 at hx
  change 27-dy = 24 at hy
  have ex : dx = 0 := by omega
  have ey : dy = 3 := by omega
  subst dx
  subst dy
  exact site hg

variable [CharZero k]

private theorem translated_root {d q : ℕ} {a : k} {f : k[X]}
    (hd : 0 < d) (hq : 0 < q)
    (row : RowAt ((d:ℤ)*q) (-(q:ℤ)) (embed P) (2*(d*q)) (C a*f^2))
    (root : q=0 ∨ ∃ u : k, u ≠ 0 ∧ f.rootMultiplicity u = q) :
    (∀ e ∈ P.support, d*e 0 ≤ e 1+2*d) ∧
    ∃ x : k, x ≠ 0 ∧ 2*q ≤ (topRow (-1) d (2*(d:ℤ)) (rotated P)).rootMultiplicity x := by
  obtain ⟨u,hu,order⟩ := root.resolve_left hq.ne'
  obtain ⟨cap,mult⟩ := rotate_square hd hq row hu
  rw [order] at mult
  exact ⟨cap,u^d,pow_ne_zero _ hu,mult.ge⟩

theorem Record.upper8 (r : Record (start 8 28) (embed P) (embed Q)) :
    (∀ e ∈ P.support, 4*e 0 ≤ e 1+8) ∧
    ∃ x : k, x ≠ 0 ∧ 14 ≤ (topRow (-1) 4 8 (rotated P)).rootMultiplicity x := by
  obtain ⟨dx,dy,g,a,f,lat,step,root,_⟩ := r
  obtain ⟨hx,hy,hg⟩ := first_8_28 step
  change 8-dx = 1 at hx
  change 28-dy = 0 at hy
  have bound : dy ≤ 28 := lat.bound
  have ex : dx = 7 := by omega
  have ey : dy = 28 := by omega
  subst dx
  subst dy
  subst g
  exact translated_root (d := 4) (q := 7) (by decide) (by decide) lat.face.left root

theorem Record.upper9 (r : Record (start 9 27) (embed P) (embed Q))
    (h : Site (next (start 9 27) 0 3) (embed P) (embed Q) →
       Record (next (start 9 27) 0 3) (embed P) (embed Q)) :
    (∀ e ∈ P.support, 3*e 0 ≤ e 1+6) ∧
    ∃ x : k, x ≠ 0 ∧ 16 ≤ (topRow (-1) 3 6 (rotated P)).rootMultiplicity x := by
  obtain ⟨dx,dy,g,a,f,lat,step,root,_⟩ := h r.site9
  obtain ⟨hx,hy,hg⟩ := second_9_27 step
  change 9-dx = 1 at hx
  change 24-dy = 0 at hy
  have bound : dy ≤ 24 := lat.bound
  have ex : dx = 8 := by omega
  have ey : dy = 24 := by omega
  subst dx
  subst dy
  subst g
  exact translated_root (d := 3) (q := 8) (by decide) (by decide) lat.face.left root

theorem Record.edge8 (r : Record (start 8 28) (embed P) (embed Q))
    (lower : Paths (rotated P)) : Edge8 P :=
  ⟨r.upper8.1,r.upper8.2,lower⟩

theorem Record.edge9 (r : Record (start 9 27) (embed P) (embed Q))
    (h : Site (next (start 9 27) 0 3) (embed P) (embed Q) →
       Record (next (start 9 27) 0 3) (embed P) (embed Q))
    (lower : ∃ β : k, capped 1 (-3) 0 (shiftMap 2 β (rotated P))) : Edge9First P :=
  ⟨(r.upper9 h).1,(r.upper9 h).2,lower⟩

end DegreeWindow.Chain
