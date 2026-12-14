import Conjectures.PlanarJacobian.DegreeWindowReduction.CutLattice
import Conjectures.PlanarJacobian.DegreeWindowReduction.ChainStep

namespace DegreeWindow.Chain
open LaurentAudit Polynomial AddMonoidAlgebra
variable {k : Type*} [Field k] {s : State} {P Q : L k}
variable {dx dy : ℕ} {a c : k} {f : k[X]}

def Record (s : State) (P Q : L k) : Prop :=
  ∃ (dx dy g : ℕ) (a : k) (f : k[X]), Lattice s P Q dx dy a f ∧
    Step s (s.a-dx) (s.b-dy) g ∧ (g=0 ∨ ∃ u : k, u≠0 ∧ f.rootMultiplicity u=g) ∧
      (g=0 → Site (next s dx dy) P Q)

theorem Step.complete {x y g : ℕ} (h : Step s x y g) : Complete s := by
  cases h with
  | descend hc hx hy he ha rest => exact Complete.descend hc hx hy he ha rest
  | translate hc hx hy he ha hg hlt hlo hv rest =>
    exact Complete.translate hc hx hy he ha hg hlt hlo hv rest

theorem Record.complete (r : Record s P Q) : Complete s := by
  obtain ⟨_,_,_,_,_,_,step,_⟩ := r
  exact step.complete

theorem Lattice.total (h : Lattice s P Q dx dy a f) : dx < s.ell*dy := by
  have pos := h.face.total
  rw [sub_mul,one_mul] at pos
  exact_mod_cast (show (dx:ℤ) < (s.ell:ℤ)*dy by omega)

theorem Lattice.record [CharZero k] [IsAlgClosed k]
    (h : Lattice s P Q dx dy a f) (prev : s.steps=0 ∨ Site s P Q)
    (order : s.y=0 ∨ s.x*(s.ell*dy)<dx*s.y)
    (vert : s.ell=1 → dx=0 → s.a<s.b-dy)
    (two : ∃ x y : k, f.IsRoot x ∧ f.IsRoot y ∧ x ≠ y)
    (hc : c ≠ 0) (hj : jac P Q = single (0,0) c)
    (ih : ∀ t : State, t.b < s.b → ∀ F G : L k, Site t F G → Complete t) :
    Record s P Q := by
  obtain ⟨x,y,hx,hy,hne⟩ := two
  have hd := h.total
  obtain ⟨g,step,root,site⟩ := step_of_rows prev order vert
    rfl rfl rfl rfl h.height h.bound h.face.pos (by omega)
    h.face.left h.face.right h.face.degree h.bottom h.face.grid hx hy hne hc hj ih
  exact ⟨dx,dy,g,a,f,h,step,root,site⟩

end DegreeWindow.Chain
