import Conjectures.PlanarJacobian.DegreeWindowReduction.ShiftedOpposite
import Conjectures.PlanarJacobian.DegreeWindowReduction.FirstTouch
import Conjectures.PlanarJacobian.DegreeWindowReduction.LowerAngle
import Conjectures.PlanarJacobian.DegreeWindowReduction.CutRecord
import Conjectures.PlanarJacobian.DegreeWindowReduction.ChainSiteSingle

namespace DegreeWindow.Chain
open LaurentAudit Polynomial
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
variable {P Q : Plane k} {r s n : ℤ} {β : k} {p : ℕ} {b : k[X]}

omit [CharZero k] in
private theorem Record.first9 (record : Record (start 9 27) (embed P) (embed Q)) :
    ∃ f : k[X], RowAt 1 0 (embed P) 18 f ∧ f.natDegree=54 ∧
      ∃ x y : k, f.IsRoot x ∧ f.IsRoot y ∧ x ≠ y := by
  obtain ⟨dx,dy,g,a,f,l,step,_⟩ := record
  obtain ⟨hx,hy,_⟩ := first_9_27 step
  change 9-dx = 9 at hx
  change 27-dy = 24 at hy
  have ex : dx = 0 := by omega
  have ey : dy = 3 := by omega
  subst dx
  subst dy
  have row : RowAt 1 0 (embed P) 18 (C a*f^2) :=
    reweight (by decide) (by decide) (by decide) (by decide) l.face.left
  have deg : (C a*f^2).natDegree = 54 := by
    rw [natDegree_C_mul l.face.scale, natDegree_pow, l.face.degree]
    rfl
  refine ⟨_,row,deg,?_⟩
  have op : (C a*f^2).rootMultiplicity 0 = 48 := direct_order l.face.scale l.face.root l.bottom 2
  by_contra one
  obtain ⟨α,hα⟩ := single_order row.nz deg one
  have ne : α ≠ 0 := by intro h; rw [h] at hα; omega
  exact one ⟨α,0,(rootMultiplicity_pos row.nz).mp (by omega),
    (rootMultiplicity_pos row.nz).mp (by omega),ne⟩

theorem Record.shifted9 (record : Record (start 9 27) (embed P) (embed Q))
    (hj : IsUnit (bracket P Q)) (hr : 0 < r) (hs : r+s ≤ 0)
    (hp : 0 < p) (line : r*54+s*18=p)
    (row : RowAt r s (shiftMap 2 β (rotated P)) p b) (deg : b.natDegree=18) (u : k) :
    18 ∣ b.rootMultiplicity u := by
  obtain ⟨f,hf,df,x,y,hx,hy,hxy⟩ := record.first9
  exact shifted_divisor hj hf df hx hy hxy hr hs hp line row deg u

private theorem Record.unique9 (record : Record (start 9 27) (embed P) (embed Q))
    (hj : IsUnit (bracket P Q)) (hr : 0 < r) (hs : r+s ≤ 0)
    (hp : 0 < p) (line : r*54+s*18=p)
    (row : RowAt r s (shiftMap 2 β (rotated P)) p b) (deg : b.natDegree=18) :
    ¬ ∃ x y : k, b.IsRoot x ∧ b.IsRoot y ∧ x ≠ y := by
  rintro ⟨x,y,hx,hy,hxy⟩
  have div := record.shifted9 hj hr hs hp line row deg x
  have lo := (rootMultiplicity_pos row.nz).mpr hx
  have hi := root_lt_of_two row.nz hx hy hxy x
  omega

private theorem Record.advance9 (record : Record (start 9 27) (embed P) (embed Q))
    (hj : IsUnit (bracket P Q)) (hn : 1 ≤ n) (ht : n ≤ 2)
    (corner : AtCorner (shiftMap 2 β (rotated P)) 54 18 n) :
    capped 1 (-(n+1)) (54-(n+1)*18) (shiftMap 2 β (rotated P)) := by
  rcases corner.touch (R := 1) (T := -(n+1)) (by decide) (by omega) with
    done | ⟨r,s,pos,late,angle,cap,deg,low⟩
  · simpa only [one_mul,neg_mul,sub_eq_add_neg,Nat.cast_ofNat] using done
  have max := mul_le_mul_of_nonneg_right (show n+1 ≤ 3 by omega) pos.le
  have min := mul_le_mul_of_nonneg_right hn pos.le
  rw [neg_mul,one_mul] at angle
  rw [one_mul] at min
  let p := (r*54+s*18).toNat
  have line : r*54+s*((18:ℕ):ℤ) = (p:ℤ) := by unfold p; omega
  rw [line] at cap deg low
  have row : RowAt r s (shiftMap 2 β (rotated P)) p
      (topRow r s p (shiftMap 2 β (rotated P))) :=
    ⟨cap,rfl,ne_zero_of_natDegree_gt (n := 0) (by omega)⟩
  have one := record.unique9 hj pos (by omega) (by omega) (by omega) row deg
  obtain ⟨m,eq⟩ := single_angle row line deg low one
  rw [eq,neg_mul] at late angle
  have l := lt_of_mul_lt_mul_right (show n*r < m*r by omega) pos.le
  have u := lt_of_mul_lt_mul_right (show m*r < (n+1)*r by omega) pos.le
  omega

omit [CharZero k] [IsAlgClosed k] in
private theorem shift_zero_two (F : L k) : shiftMap 2 0 F = F := by
  apply (shiftMap_spec 0 F).unique
  intro w
  obtain ⟨p,line,_⟩ := shiftMap_spec (N := 2) 0 F w
  exact ⟨p,line,by simpa using line⟩

/-- The two open slope intervals contain no possible supporting
direction. At slope two a single translation clears the entire row. -/
theorem Record.lower9 (record : Record (start 9 27) (embed P) (embed Q))
    (hj : IsUnit (bracket P Q)) (corner : AtCorner (rotated P) 54 18 1) :
    ∃ β : k, capped 1 (-3) 0 (shiftMap 2 β (rotated P)) := by
  have prior : AtCorner (shiftMap 2 0 (rotated P)) 54 18 1 := by
    rwa [shift_zero_two]
  have cap : capped 1 (-2) 18 (shiftMap 2 0 (rotated P)) :=
    record.advance9 hj (by decide) (by decide) prior
  have deg : (topRow 1 (-2) 18 (shiftMap 2 0 (rotated P))).natDegree = 18 :=
    cut_degree (x := 54) (b := 18) (r := 1) (t := -1) (ρ := 1) (σ := -2)
      (by decide) (by decide) prior.cap (Or.inl (by decide)) prior.nz
  have row : RowAt 1 (-2) (shiftMap 2 0 (rotated P)) 18
      (topRow 1 (-2) 18 (shiftMap 2 0 (rotated P))) :=
    ⟨cap,rfl,ne_zero_of_natDegree_gt (n := 0) (by omega)⟩
  have one := record.unique9 hj (by decide) (by decide) (by decide) (by decide) row deg
  obtain ⟨β,ord⟩ := single_order row.nz deg one
  have nextCorner := AtCorner.shift (x := 54) (n := 2) row (by decide) ord
  rw [shift_zero_two] at nextCorner
  exact ⟨β,record.advance9 hj (by decide) (by decide) nextCorner⟩

end DegreeWindow.Chain
