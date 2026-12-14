import Conjectures.PlanarJacobian.DegreeWindowReduction.RightCornerRow
import Conjectures.PlanarJacobian.DegreeWindowReduction.LargeRoot
import Conjectures.PlanarJacobian.DegreeWindowReduction.OrbitJac
import Conjectures.PlanarJacobian.DegreeWindowReduction.RightCornerShift
import Conjectures.PlanarJacobian.DegreeWindowReduction.FirstPositive
import Conjectures.PlanarJacobian.DegreeWindowReduction.TotalFaceRow
import Conjectures.PlanarJacobian.DegreeWindowReduction.TotalFace
import Conjectures.PlanarJacobian.DegreeWindowReduction.PeakBox

namespace DegreeWindow
open LaurentAudit Polynomial
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

private theorem column_large_root {u : ℕ} {f w : k[X]} {c : k}
    (hu : 0 < u) (hf : f ≠ 0) (deg : u ≤ f.natDegree) (hc : c ≠ 0)
    (ode : C (u : k) * f * w.derivative - C ((1:ℕ) : k) * f.derivative * w = C c * f) :
    ∃ x : k, u < f.rootMultiplicity x := by
  classical
  have card := (IsAlgClosed.splits f).natDegree_eq_card_roots
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < f.roots.card by omega)
  have root := (mem_roots hf).mp hx
  by_cases other : ∃ y ∈ f.roots, x ≠ y
  · obtain ⟨y,hy,ne⟩ := other
    obtain ⟨z,_,big⟩ := companion_large_root (d := u) (D := 1) hf (by decide) hc
      root ((mem_roots hf).mp hy) ne ode
    exact ⟨z, by simpa using big⟩
  · have all : f.roots = Multiset.replicate f.roots.card x := by
      apply Multiset.eq_replicate_card.mpr
      intro y hy
      by_contra ne
      exact other ⟨y, hy, Ne.symm ne⟩
    have count : f.rootMultiplicity x = f.natDegree := by
      rw [← count_roots, all]
      simpa using card.symm
    have off := companion_nonresonance (d := u) (D := 1) hf (by decide) hc root ode
    exact ⟨x, by omega⟩

/-- A square corner is already excluded by the vertical companion:
    in the one-root case equality would violate nonresonance. -/
theorem Box.large_column_root {P Q : Plane k} {u v : ℕ}
    (p : Box P u v) (hu : 0 < u) (huv : u ≤ v) (hj : IsUnit (bracket P Q)) :
    u < v ∧ ∃ x : k, u < (topRow 1 0 u (embed P)).rootMultiplicity x := by
  classical
  obtain ⟨f,hf,deg⟩ := p.column
  obtain ⟨c,hc,hjac⟩ := jac_embed_unit hj
  have nz : topRow 1 0 u (embed P) ≠ 0 := hf.row.symm ▸ hf.nz
  obtain ⟨w, ode, _⟩ := exists_companion (d := u) (D := 1) (by decide) (by decide)
    hu hf.cap nz c hc hjac
  rw [hf.row] at ode ⊢
  obtain ⟨x,big⟩ := column_large_root hu hf.nz (by omega)
    (Int.cast_ne_zero.mpr (by decide : (1:ℤ) ≠ 0)) ode
  have bound : f.rootMultiplicity x ≤ f.natDegree := by
    rw [← count_roots]
    exact (Multiset.count_le_card _ _).trans (card_roots' f)
  exact ⟨by omega,x,big⟩

end DegreeWindow

namespace DegreeWindow
open MvPolynomial
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

/-- The degrees are measured in the original coordinates. The two boxes
    may have been obtained after any invertible change of variables. -/
theorem standard_of_boxes {P Q : Plane k} {u v w z : ℕ}
    (p : Box P u v) (q : Box Q w z) (hu : 0 < u) (huv : u ≤ v) (hw : 0 < w)
    (hj : IsUnit (bracket P Q)) (bad : ¬ invertiblePair P Q)
    {G F : Fin 2 → Plane k} (g : Mutual G F)
    (dp : (bind₁ F P).totalDegree = 72) (dq : (bind₁ F Q).totalDegree = 108) :
    ∃ H J a b, Mutual H J ∧ Standard (bind₁ H P) (bind₁ H Q) a b := by
  have par := p.parallel q hu hw hj
  obtain ⟨a,b,rfl,rfl,rfl,rfl⟩ :=
    p.scale q par F (g.inverse_positive 0) (g.inverse_positive 1) dp dq
  obtain ⟨order,x,large⟩ := p.large_column_root hu huv hj
  have s := translateY_mutual x
  have p' := p.translate x
  have q' := q.translate x
  exact ⟨_, _, a, b, s, by omega, by omega, unit_after_substitution s.1 hj,
    s.bad bad, p'.bound, q'.bound, p'.corner, q'.corner, translateY_vertical large⟩

end DegreeWindow

namespace DegreeWindow
open LaurentAudit Polynomial
variable {k : Type*} [Field k] {P Q : Plane k} {a b : ℕ}

theorem MinimalPair.second_positive (s : MinimalPair P Q) : 0 < Q.totalDegree := by
  apply Nat.pos_of_ne_zero
  intro hz
  have h := s.jacobian.ne_zero
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hz] at h
  simp at h

private theorem peak_of_total_order (h : 0 < Q.totalDegree)
    (same : (topRow 1 1 Q.totalDegree (embed Q)).rootMultiplicity 0 =
      (topRow 1 1 Q.totalDegree (embed Q)).natDegree) :
    ∃ u v, Peak Q u v ∧ v = (topRow 1 1 Q.totalDegree (embed Q)).natDegree := by
  let g := topRow 1 1 Q.totalDegree (embed Q)
  have value (e : Exp) (he : e ∈ Q.support) (ht : e 0 + e 1 = Q.totalDegree) :
      e 1 = g.natDegree := by
    have ne : g.coeff (e 1) ≠ 0 := by
      unfold g
      rw [totalRow_coeff (P := Q) (e := e) ht]
      exact MvPolynomial.mem_support_iff.mp he
    apply le_antisymm (le_natDegree_of_ne_zero ne)
    change g.rootMultiplicity 0 = g.natDegree at same
    rw [← same, rootMultiplicity_eq_natTrailingDegree']
    exact natTrailingDegree_le_of_mem_supp _ (mem_support_iff.mpr ne)
  obtain ⟨e,he,ht⟩ := totalRow_vertex h
  refine ⟨e 0, e 1, ⟨ht.symm, ⟨e,he,rfl,rfl⟩, ?_⟩, value e he ht⟩
  intro i hi hit
  have hv := (value i hi hit).trans (value e he ht).symm
  omega

variable [CharZero k]

/-- A homogeneous monomial at the first peak forces the leading row of
    the other polynomial to have the same degree and order at zero. -/
theorem MinimalPair.second_peak_ratio (s : MinimalPair P Q) (p : Peak P a b)
    (h : 1 < P.totalDegree) : ∃ u v, Peak Q u v ∧ a*v = b*u := by
  let f := topRow 1 1 P.totalDegree (embed P)
  let g := topRow 1 1 Q.totalDegree (embed Q)
  have hf : RowAt 1 1 (embed P) P.totalDegree f :=
    ⟨totalRow_cap P, rfl, totalRow_ne s.total_positive⟩
  have hg : RowAt 1 1 (embed Q) Q.totalDegree g :=
    ⟨totalRow_cap Q, rfl, totalRow_ne s.second_positive⟩
  obtain ⟨_,_,jac⟩ := s.embed_jacobian
  have pos := s.second_positive
  have par := parallel_above (by omega) hf hg jac
  have dir := homogeneous_degree hf.nz hg.nz par
  have ord := par.multiplicity s.total_positive hf.nz hg.nz 0
  have single (j : ℕ) (hj : j ∈ f.support) : j = b := by
    obtain ⟨e,he,y,top⟩ := totalRow_mem (P := P) hj
    exact y.symm.trans (p.sole e he top).2
  rw [single _ (natDegree_mem_support_of_ne_zero hf.nz)] at dir
  rw [single _ (row_ord_mem hf.nz), Nat.mul_comm Q.totalDegree b] at ord
  have same := Nat.eq_of_mul_eq_mul_left s.total_positive (ord.trans dir.symm)
  obtain ⟨u,v,q,eq⟩ := peak_of_total_order s.second_positive same
  change v = g.natDegree at eq
  rw [← eq, p.degree, q.degree, Nat.add_mul, Nat.mul_add] at dir
  exact ⟨u,v,q,Nat.add_right_cancel dir⟩

theorem MinimalPair.second_peak (s : MinimalPair P Q) (p : Peak P a b)
    (h : 1 < P.totalDegree) : ∃ u v, Peak Q u v := by
  obtain ⟨u,v,q,_⟩ := s.second_peak_ratio p h
  exact ⟨u,v,q⟩

end DegreeWindow

namespace DegreeWindow
open MvPolynomial
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

theorem minimal_standard {P Q : Plane k} {G F : Fin 2 → Plane k}
    (s : MinimalPair P Q) (g : Mutual G F)
    (dp : (bind₁ F P).totalDegree = 72) (dq : (bind₁ F Q).totalDegree = 108) :
    ∃ H J a b, Mutual H J ∧ Standard (bind₁ H P) (bind₁ H Q) a b := by
  obtain ⟨H,J,a,b,h,deg,_,t,ord,sum,sole,vertex⟩ := s.total_corner
  have peak : Peak (bind₁ H P) a b :=
    ⟨deg.trans sum.symm,vertex,by rw [deg]; exact sole⟩
  obtain ⟨p,ha,hb⟩ := peak.box t
  obtain ⟨u,v,other⟩ := t.second_peak peak (by rw [peak.degree]; omega)
  obtain ⟨q,hu,_⟩ := other.box t.swap
  obtain ⟨A,B,x,y,m,w⟩ := standard_of_boxes p q ha ord hu t.jacobian t.bad (h.comp g)
    (by rw [← bind₁_bind₁,h.symm.restore,dp]) (by rw [← bind₁_bind₁,h.symm.restore,dq])
  rw [bind₁_bind₁,bind₁_bind₁] at w
  exact ⟨_,_,x,y,m.comp h,w⟩

theorem rectangularize {U V : Plane k} (hu : U.totalDegree = 72)
    (hv : V.totalDegree = 108) {G F : Fin 2 → Plane k}
    (g : Mutual G F) (m : MinimalPair (bind₁ G U) (bind₁ G V)) :
    ∃ (H J : Fin 2 → Plane k) (a b : ℕ), Mutual H J ∧
      Standard (bind₁ H (bind₁ G U)) (bind₁ H (bind₁ G V)) a b :=
  minimal_standard m g (by rw [g.symm.restore,hu]) (by rw [g.symm.restore,hv])

theorem normalize {U V : Plane k} (hu : U.totalDegree = 72)
    (hv : V.totalDegree = 108) (hj : IsUnit (bracket U V)) (bad : ¬ invertiblePair U V) :
    ∃ (P Q : Plane k) (F : Fin 2 → Plane k) (a b : ℕ), Standard P Q a b ∧
      0 < (F 0).totalDegree ∧ 0 < (F 1).totalDegree ∧
      bind₁ F P = U ∧ bind₁ F Q = V := by
  obtain ⟨G,F,g,m,_⟩ := minimal_representative hj bad
  obtain ⟨H,J,a,b,h,s⟩ := rectangularize hu hv g m
  have t := h.comp g
  refine ⟨_,_,fun i => bind₁ F (J i),a,b,s,t.inverse_positive 0,t.inverse_positive 1,?_,?_⟩ <;>
    rw [← bind₁_bind₁,h.symm.restore,g.symm.restore]

end DegreeWindow
