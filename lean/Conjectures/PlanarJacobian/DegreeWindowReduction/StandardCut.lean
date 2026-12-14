import Conjectures.PlanarJacobian.DegreeWindowReduction.SiteRecursion
import Conjectures.PlanarJacobian.DegreeWindowReduction.RightCornerRow

namespace DegreeWindow
open Chain LaurentAudit Polynomial
variable {k : Type*} [Field k]
variable {P Q : Plane k} {a b : ℕ}

private theorem Standard.start_bounds (s : Standard P Q a b) :
    Cap (start a b) 1 0 (embed P) (embed Q) ∧
      HeightCap (start a b) (embed P) (embed Q) ∧
      Vertex (start a b) (embed P) (embed Q) := by
  obtain ⟨p,hp⟩ := box_iff_embed.mp (show Box P (2*a) (2*b) from ⟨s.left,s.leftTop⟩)
  obtain ⟨q,hq⟩ := box_iff_embed.mp (show Box Q (3*a) (3*b) from ⟨s.right,s.rightTop⟩)
  have v : (start a b).xcoord = a := by simp [State.xcoord,start]
  refine ⟨⟨?_,?_⟩,⟨fun e he => (p _ _ he).2,fun e he => (q _ _ he).2⟩,?_⟩
  · rintro ⟨i,j⟩ he
    simpa [wt,v] using (p i j he).1
  · rintro ⟨i,j⟩ he
    simpa [wt,v] using (q i j he).1
  · unfold Vertex
    rw [v]
    push_cast at hp hq
    exact ⟨hp,hq⟩

private theorem Standard.vertical_step {dx dy : ℕ} {u : k} {f : k[X]}
    (s : Standard P Q a b) (l : Lattice (start a b) (embed P) (embed Q) dx dy u f)
    (hz : dx=0) : a < b-dy := by
  subst dx
  have hp := l.face.left
  have ord : (C u*f^2).rootMultiplicity 0 = 2*(b-dy) :=
    direct_order l.face.scale l.face.root l.bottom 2
  have hw : (dy:ℤ)*(2*(a:ℤ)) + (((((start a b).ell:ℤ)-1)*dy-(0:ℕ)):ℤ)*
      ((2*(b-dy):ℕ):ℤ) = ((2*((start a b).a*dy-(start a b).b*0):ℕ):ℤ) := by
    simp [start]; ring
  have hit := (hp.low_endpoint l.face.positive.ne' ord hw).1
  have mem := Finsupp.mem_support_iff.mpr hit
  rw [support_embed_eq] at mem
  obtain ⟨e,he,eq⟩ := Finset.mem_image.mp mem
  change ((e 0:ℤ),e 1) = (2*(a:ℤ),2*(b-dy)) at eq
  rw [Prod.mk.injEq] at eq
  have := s.vertical e he (by omega)
  omega

variable [CharZero k] [IsAlgClosed k]

theorem Standard.record (s : Standard P Q a b) : Record (start a b) (embed P) (embed Q) := by
  obtain ⟨cap,high,top⟩ := s.start_bounds
  obtain ⟨c,hc,hj⟩ := jac_embed_unit (P := P) (Q := Q) s.jacobian
  have hb : 0 < (start a b).b := s.positive.trans s.order
  have ha : (start a b).a < (start a b).b*(start a b).ell := by simpa [start] using s.order
  rcases first_cut hb ha (by decide) cap hc hj with
    ⟨bad,_⟩ | ⟨ρ,σ,pos,ord,lt,bnd,hit⟩
  · simp [start] at bad
    omega
  obtain ⟨d,u,f,h⟩ := face_of_cut hb ha (by decide) cap top hj pos (Or.inr high) lt bnd hit
  obtain ⟨dx,dy,l,_⟩ := h.lattice (by simp [start] at ord ⊢; omega)
  have vert := s.vertical_step l
  have two : ∃ x y : k, f.IsRoot x ∧ f.IsRoot y ∧ x ≠ y := by
    by_contra one
    have div := single_root_gap (s := start a b) rfl rfl l.height l.bound l.face.root
      l.face.degree l.bottom l.face.grid one
    have le : dx < dy := by simpa [start] using l.total
    have eq : dx = 0 := by
      by_contra! ne
      exact le.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) div)
    have pos0 : 0 < f.rootMultiplicity 0 := by
      rw [l.bottom]
      exact s.positive.trans (vert eq)
    obtain ⟨α,full⟩ := single_order l.face.root l.face.degree one
    have nz : α ≠ 0 := by intro z; rw [z] at full; exact l.face.low.ne full
    exact one ⟨α,0,(rootMultiplicity_pos l.face.root).mp (by omega),
      (rootMultiplicity_pos l.face.root).mp pos0,nz⟩
  apply l.record (Or.inl rfl) (Or.inl rfl) (fun _ => vert) two hc hj
  intro t _ F G site
  exact site.resolve.1

theorem Standard.complete (s : Standard P Q a b) : Complete (start a b) :=
  s.record.complete

end DegreeWindow
