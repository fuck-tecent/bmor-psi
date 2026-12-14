import Conjectures.PlanarJacobian.DegreeWindowReduction.FirstTouch
import Conjectures.PlanarJacobian.DegreeWindowReduction.ChainSiteSingle
import Conjectures.PlanarJacobian.DegreeWindowReduction.RightCornerShift
import Conjectures.PlanarJacobian.DegreeWindowReduction.PositiveEdge
import Conjectures.PlanarJacobian.DegreeWindowReduction.TotalFaceMap

noncomputable section
namespace DegreeWindow
open LaurentAudit Polynomial AddMonoidAlgebra
variable {k : Type*} [Field k] {P Q : Plane k} {a b : ℕ}

private theorem swapped_box (p : Box P a b) : Box (MvPolynomial.bind₁ flipXY P) b a := by
  constructor
  · rw [flipXY_support]
    intro z hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨l,r⟩ := switchVar_coords u
    rw [l,r]
    exact (p.bound _ hu).symm
  · obtain ⟨e,he,x,y⟩ := p.corner
    rw [flipXY_support]
    have h := switchVar_coords e
    exact ⟨_,Finset.mem_image_of_mem _ he,h.1.trans y,h.2.trans x⟩

private def centerX (β : k) (P : Plane k) : Plane k :=
  MvPolynomial.bind₁ flipXY (MvPolynomial.bind₁ (translateY β) (MvPolynomial.bind₁ flipXY P))

private theorem centerX_rotated (β : k) (P : Plane k) :
    rotated (centerX β P) = shiftMap 0 β (rotated P) := by
  unfold rotated centerX
  rw [← flipXY_bind,flipXY_mutual.restore,← flipXY_bind]
  exact Shift.unique (translateY_shift β _) (shiftMap_spec β _)

private theorem centered_standard (s : Standard P Q a b) (β : k) :
    Standard (centerX β P) (centerX β Q) a b := by
  have t := translateY_mutual β
  have p := swapped_box ((swapped_box (show Box P (2*a) (2*b) from
    ⟨s.left,s.leftTop⟩)).translate β)
  have q := swapped_box ((swapped_box (show Box Q (3*a) (3*b) from
    ⟨s.right,s.rightTop⟩)).translate β)
  refine ⟨s.positive,s.order,unit_after_substitution flipXY_mutual.1
    (unit_after_substitution t.1 (unit_after_substitution flipXY_mutual.1 s.jacobian)),
    flipXY_mutual.bad (t.bad (flipXY_mutual.bad s.bad)),p.bound,q.bound,p.corner,q.corner,?_⟩
  intro e he hx
  have mem : ((e 1:ℤ),e 0) ∈ (rotated (centerX β P)).coeff.support := by
    rw [rotated_support]
    exact Finset.mem_image_of_mem (fun u : Exp => ((u 1:ℤ),u 0)) he
  rw [centerX_rotated] at mem
  obtain ⟨j,le,hit⟩ := (shiftMap_spec β (rotated P)).source mem
  rw [zero_mul,add_zero,rotated_support] at hit
  obtain ⟨u,hu,h⟩ := Finset.mem_image.mp hit
  change ((u 1:ℤ),u 0) = ((e 1:ℤ),j) at h
  rw [Prod.mk.injEq,Nat.cast_inj] at h
  have ub := (s.left _ hu).1
  have := s.vertical _ hu (by omega)
  omega

variable [CharZero k] [IsAlgClosed k]
variable {F G : L k} {r t : ℤ} {d D : ℕ} {f : k[X]} {c : k}

private theorem shallow_unique (hr : 0 < r) (ht : r+t = D) (pos : 0 < D)
    (hp : RowAt r t F d f) (bound : f.natDegree*D < d)
    (hc : c ≠ 0) (hj : jac F G = single (0,0) c) :
    ¬ ∃ x y : k, f.IsRoot x ∧ f.IsRoot y ∧ x ≠ y := by
  classical
  rintro ⟨x,y,hx,hy,ne⟩
  obtain ⟨w,ode,_⟩ := exists_companion hr.ne' ht (by omega : 0 < d)
    hp.cap (hp.row.symm ▸ hp.nz) c hc hj
  rw [hp.row] at ode
  obtain ⟨u,_,big⟩ := companion_large_root hp.nz pos (Int.cast_ne_zero.mpr hr.ne') hx hy ne ode
  have ord : f.rootMultiplicity u ≤ f.natDegree := by
    rw [← count_roots]
    exact (Multiset.count_le_card _ _).trans (card_roots' f)
  rw [Nat.mul_comm] at big
  exact bound.not_ge (le_trans big.le (Nat.mul_le_mul_right D ord))

/-- No intermediate edge can lie strictly between the vertical and
the first diagonal. The companion forces a single root, but the integer
lattice rules out its penultimate term. -/
private theorem cap_first (h : AtCorner F (2*b) (2*a) 0)
    (ha : 0 < a) (lt : a < b) (hc : c ≠ 0) (hj : jac F G = single (0,0) c) :
    capped 1 (-1) ((2:ℤ)*b-2*a) F := by
  rcases h.touch (R := 1) (T := -1) (by decide) (by decide) with
      done | ⟨r,t,hr,neg,ab,cap,deg,low⟩
  · simpa only [one_mul,neg_one_mul,Nat.cast_mul,Nat.cast_ofNat,sub_eq_add_neg] using done
  let D := (r+t).toNat
  let d := (r*(2*b)+t*((2*a:ℕ):ℤ)).toNat
  have sum : r+t = (D:ℤ) := by unfold D; omega
  have pos : 0 < D := by omega
  have diff := mul_pos hr (show (0:ℤ)<2*b-2*a by omega)
  have big : ((2*a:ℕ):ℤ)*D < r*(2*b)+t*((2*a:ℕ):ℤ) := by
    rw [← sum]
    push_cast
    linear_combination diff
  have wt : r*(2*b)+t*((2*a:ℕ):ℤ) = d := by
    unfold d
    rw [Int.toNat_of_nonneg (le_trans (by positivity) big.le)]
  rw [wt] at cap deg low big
  have row : RowAt r t F d (topRow r t d F) :=
    ⟨cap,rfl,ne_zero_of_natDegree_gt (by omega : 0 < (topRow r t d F).natDegree)⟩
  have one := shallow_unique hr sum pos row (by rw [deg]; exact_mod_cast big) hc hj
  have m : 2*a-1 ∈ (topRow r t d F).support :=
    mem_support_iff.mpr fun z => one (two_roots_of_gap deg low z)
  obtain ⟨i,hi⟩ := topRow_grid r t d F _ m
  rw [Nat.cast_sub (by omega : 1 ≤ 2*a),Nat.cast_one] at hi
  have key : r*(i-2*b) = t := by linear_combination hi - wt
  have l : -1 < i-2*b := lt_of_mul_lt_mul_left (by rw [key]; omega : r*(-1) < r*(i-2*b)) hr.le
  have u : i-2*b < 0 := lt_of_mul_lt_mul_left (by rw [key]; omega : r*(i-2*b) < r*0) hr.le
  omega

theorem Standard.zero_center (s : Standard P Q a b) :
    ∃ P' Q' : Plane k, Standard P' Q' a b ∧ AtCorner (rotated P') (2*b) (2*a) 0 ∧
      capped 1 (-1) ((2:ℤ)*b-2*a) (rotated P') := by
  have p := swapped_box (show Box P (2*a) (2*b) from ⟨s.left,s.leftTop⟩)
  obtain ⟨f,row,deg⟩ := p.column
  rw [flipXY_bind] at row
  obtain ⟨c,hc,hj⟩ := rotated_bracket s.jacobian
  have lt := s.order
  have one := shallow_unique (r := 1) (t := 0) (D := 1) (by decide) (by decide) (by decide) row
    (by rw [deg]; omega) hc hj
  obtain ⟨β,ord⟩ := Chain.single_order row.nz deg one
  have corner := AtCorner.shift (x := 2*b) (n := 0) row (by omega) ord
  have t := centered_standard s β
  have h : AtCorner (rotated (centerX β P)) (2*b) (2*a) 0 := by
    rw [centerX_rotated]
    exact corner
  obtain ⟨c',hc',hj'⟩ := rotated_bracket t.jacobian
  exact ⟨_,_,t,h,cap_first h s.positive lt hc' hj'⟩

end DegreeWindow
