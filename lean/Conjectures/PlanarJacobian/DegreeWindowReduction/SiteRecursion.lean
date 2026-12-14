import Conjectures.PlanarJacobian.DegreeWindowReduction.CutLattice
import Conjectures.PlanarJacobian.DegreeWindowReduction.ChainSiteSingle
import Conjectures.PlanarJacobian.DegreeWindowReduction.ChainGap
import Conjectures.PlanarJacobian.DegreeWindowReduction.CutRecord

namespace DegreeWindow.Chain
open LaurentAudit Polynomial
variable {k : Type*} [Field k] {s : State} {P Q F : L k} {r t : ℤ}
variable {dx dy : ℕ} {a : k} {f : k[X]}

private theorem strict_offsets {x : ℤ} {b : ℕ}
    (cap : capped r t (r*x+t*b) F)
    (low : ∀ e ∈ F.coeff.support, wt r t e = r*x+t*b → b ≤ e.2) :
    ∀ z ∈ offsets F x b, 0 < z.2 → r*z.1 < t*z.2 := by
  intro z hz pos
  refine lt_of_le_of_ne (cap_offsets.mp cap _ hz) ?_
  obtain ⟨⟨i,j⟩,hm,rfl⟩ := Finset.mem_image.mp hz
  intro eq
  change r*(i-x) = t*((b:ℤ)-j) at eq
  have le : b ≤ j := low (i,j) hm (by unfold wt; dsimp; linear_combination eq)
  change 0 < (b:ℤ)-j at pos
  omega

theorem clear_of_low (cap : Cap s r t P Q)
    (p : ∀ e ∈ P.coeff.support, wt r t e = 2*(r*s.xcoord+t*s.b) → 2*s.b ≤ e.2)
    (q : ∀ e ∈ Q.coeff.support, wt r t e = 3*(r*s.xcoord+t*s.b) → 3*s.b ≤ e.2) :
    Clear s r t P Q := by
  obtain ⟨hp,hq⟩ := cap
  rw [show 2*(r*s.xcoord+t*s.b) = r*(2*s.xcoord)+t*((2*s.b:ℕ):ℤ) by push_cast; ring] at hp p
  rw [show 3*(r*s.xcoord+t*s.b) = r*(3*s.xcoord)+t*((3*s.b:ℕ):ℤ) by push_cast; ring] at hq q
  intro z hz
  rcases Finset.mem_union.mp hz with h|h
  · exact strict_offsets hp p z h
  · exact strict_offsets hq q z h

theorem Site.initial_cut (site : Site s P Q) :
    ∃ r t : ℤ, 0 < r ∧ (r+t)*s.y=r*s.ell*((s.y:ℤ)-s.x) ∧
      Cap s r t P Q ∧ Clear s r t P Q := by
  obtain ⟨r,t,p,T,B,E,hr,_,_,hw,dir,hp,hq,op,oq,_⟩ := site.prior
  change r*s.xcoord+t*s.b=p at hw
  have ep : r*(2*s.xcoord)+t*((2*s.b:ℕ):ℤ)=((2*p:ℕ):ℤ) := by
    push_cast; linear_combination 2*hw
  have eq : r*(3*s.xcoord)+t*((3*s.b:ℕ):ℤ)=((3*p:ℕ):ℤ) := by
    push_cast; linear_combination 3*hw
  have cap : Cap s r t P Q := by
    unfold Cap
    rw [hw]
    constructor
    · simpa only [Nat.cast_mul,Nat.cast_ofNat] using hp.cap
    · simpa only [Nat.cast_mul,Nat.cast_ofNat] using hq.cap
  refine ⟨r,t,hr,dir,cap,clear_of_low cap ?_ ?_⟩
  · rw [hw]
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using (hp.low_endpoint hr.ne' op ep).2
  · rw [hw]
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using (hq.low_endpoint hr.ne' oq eq).2

variable [CharZero k] [IsAlgClosed k]

theorem Lattice.single_normal (h : Lattice s P Q dx dy a f)
    (one : ¬∃ x y : k, f.IsRoot x ∧ f.IsRoot y ∧ x ≠ y) :
    ∃ n : ℤ, 0 < n+1 ∧ ((s.ell:ℤ)-1)*dy-dx = dy*n := by
  obtain ⟨l,e⟩ := single_root_gap (s := s) rfl rfl h.height h.bound h.face.root
    h.face.degree h.bottom h.face.grid one
  let n := (s.ell:ℤ)-1-l
  have eq : ((s.ell:ℤ)-1)*dy-dx = dy*n := by rw [e,Nat.cast_mul]; unfold n; ring
  have pos := h.face.total
  rw [eq,← mul_one (dy:ℤ)] at pos
  refine ⟨n,?_,eq⟩
  apply pos_of_mul_pos_right (a := (dy:ℤ)) _ (by omega)
  rw [mul_add,mul_one]
  simpa only [mul_one,add_comm] using pos

theorem Lattice.single_clear (h : Lattice s P Q dx dy a f) {n : ℤ}
    (eq : ((s.ell:ℤ)-1)*dy-dx = dy*n)
    (one : ¬∃ x y : k, f.IsRoot x ∧ f.IsRoot y ∧ x ≠ y) :
    ∃ α : k, Cap s 1 n (shiftMap (-n) α P) (shiftMap (-n) α Q) ∧
      Clear s 1 n (shiftMap (-n) α P) (shiftMap (-n) α Q) := by
  obtain ⟨α,ord⟩ := single_order h.face.root h.face.degree one
  have p := single_shift (x := s.xcoord) h.face.positive eq
    (by push_cast; linear_combination 2*h.face.weight)
    h.face.left h.face.scale h.face.root h.face.degree ord
  have q := single_shift (x := s.xcoord) h.face.positive eq
    (by push_cast; linear_combination 3*h.face.weight)
    h.face.right h.face.scale h.face.root h.face.degree ord
  simp only [Nat.cast_ofNat] at p q
  rw [show (2:ℤ)*s.xcoord+n*(2*(s.b:ℤ)) = 2*(1*s.xcoord+n*s.b) by ring] at p
  rw [show (3:ℤ)*s.xcoord+n*(3*(s.b:ℤ)) = 3*(1*s.xcoord+n*s.b) by ring] at q
  exact ⟨α,⟨p.1,q.1⟩,clear_of_low ⟨p.1,q.1⟩ p.2 q.2⟩

end DegreeWindow.Chain

namespace DegreeWindow.Chain
open Polynomial LaurentAudit
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
variable {s : State} {P Q : L k} {r t : ℤ}

theorem Site.choice (site : Site s P Q) (hr : 0 < r)
    (cap : Cap s r t P Q) (clear : Clear s r t P Q) (angle : r+t ≤ r*s.ell) :
    (1 < s.ell ∧ Complete s) ∨ ∃ dx dy a f, Lattice s P Q dx dy a f ∧
      r*((s.ell:ℤ)*dy-dx) < (r+t)*dy := by
  obtain ⟨c,hc,hj⟩ := site.pair
  rcases first_cut site.height site.above hr cap hc hj with
    ⟨z,h⟩ | ⟨ρ,σ,hρ,_,lt,bnd,hit⟩
  · left
    refine ⟨?_,h⟩
    by_contra! he
    have h' := Nat.mul_le_mul_left s.b he
    omega
  have strict : r*σ < t*ρ := clear _ hit hρ
  obtain ⟨d,a,f,face⟩ := face_of_cut site.height site.above hr cap site.vertices hj hρ
    (Or.inl strict) lt bnd hit
  have le : ρ+σ ≤ ρ*s.ell := by
    apply le_of_mul_le_mul_left _ hr
    linear_combination strict.le + ρ*angle
  obtain ⟨dx,dy,l,eq⟩ := face.lattice le
  refine Or.inr ⟨dx,dy,a,f,l,?_⟩
  have yp : 0 < (dy:ℤ) := by exact_mod_cast l.height
  apply lt_of_mul_lt_mul_left _ hρ.le
  have h := mul_lt_mul_of_pos_left strict yp
  linear_combination h + r*eq

variable {dy dx B : ℕ}

structure Guide (s : State) (P Q : L k) (r t : ℤ) (B : ℕ) : Prop where
  site : Site s P Q
  positive : 0 < r
  cap : Cap s r t P Q
  clear : Clear s r t P Q
  direction : (r+t)*s.y ≤ r*s.ell*((s.y:ℤ)-s.x)
  fuel : r+t ≤ r*(B:ℤ)

theorem Guide.angle (h : Guide s P Q r t B) : r+t ≤ r*s.ell := by
  apply le_of_mul_le_mul_right _ (by exact_mod_cast h.site.slope : 0 < (s.y:ℤ))
  exact h.direction.trans (mul_le_mul_of_nonneg_left (by omega)
    (mul_nonneg h.positive.le (by omega)))

theorem Guide.decrease (h : Guide s P Q r t B)
    (hy : 0 < dy) (lt : r*((s.ell:ℤ)*dy-dx) < (r+t)*dy) :
    s.x*(s.ell*dy) < dx*s.y := by
  have ly := mul_lt_mul_of_pos_right lt (show 0 < (s.y:ℤ) by exact_mod_cast h.site.slope)
  have z := mul_le_mul_of_nonneg_right h.direction (show 0 ≤ (dy:ℤ) by omega)
  suffices (s.x:ℤ)*(s.ell*dy) < (dx:ℤ)*s.y by exact_mod_cast this
  apply lt_of_mul_lt_mul_left _ h.positive.le
  linear_combination ly + z

theorem Guide.single_decrease (h : Guide s P Q r t B) {n : ℤ}
    (hy : 0 < dy) (lt : r*((s.ell:ℤ)*dy-dx) < (r+t)*dy)
    (hn : ((s.ell:ℤ)-1)*dy-dx = dy*n) :
    (n+1)*s.y < s.ell*((s.y:ℤ)-s.x) ∧ n+1 < B := by
  have small : r*(n+1) < r+t := by
    apply lt_of_mul_lt_mul_right _ (by omega : 0 ≤ (dy:ℤ))
    linear_combination lt - r*hn
  have low := mul_lt_mul_of_pos_right small (show 0 < (s.y:ℤ) by exact_mod_cast h.site.slope)
  constructor
  · apply lt_of_mul_lt_mul_left _ h.positive.le
    linear_combination low + h.direction
  · exact lt_of_mul_lt_mul_left (small.trans_le h.fuel) h.positive.le

end DegreeWindow.Chain

namespace DegreeWindow.Chain
open LaurentAudit Polynomial
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
variable {s : State} {P Q : L k}

def Resolved (s : State) (P Q : L k) : Prop :=
  Complete s ∧ (s.ell=1 → Record s P Q)

/-- A translation at a single root leaves the height unchanged. The
positive integer controlling its normal decreases at each such step. -/
theorem guide_recursion
    (ih : ∀ t : State, t.b < s.b → ∀ F G : L k, Site t F G → Complete t)
    (B : ℕ) (P Q : L k) (r t : ℤ) (g : Guide s P Q r t B) : Resolved s P Q := by
  induction B using Nat.strong_induction_on generalizing P Q r t with
  | ind B rec =>
    rcases g.site.choice g.positive g.cap g.clear g.angle with done | ⟨dx,dy,a,f,l,lt⟩
    · exact ⟨done.2,fun e => False.elim ((ne_of_gt done.1) e)⟩
    have decrease := g.decrease l.height lt
    by_cases two : ∃ x y : k, f.IsRoot x ∧ f.IsRoot y ∧ x ≠ y
    · obtain ⟨c,hc,hj⟩ := g.site.pair
      have vert : s.ell=1 → dx=0 → s.a<s.b-dy := by
        intro _ eq
        rw [eq,zero_mul] at decrease
        omega
      have record := l.record (Or.inr g.site) (Or.inr decrease) vert two hc hj ih
      exact ⟨record.complete,fun _ => record⟩
    obtain ⟨n,pos,hn⟩ := l.single_normal two
    obtain ⟨low,small⟩ := g.single_decrease l.height lt hn
    obtain ⟨α,cap,clear⟩ := l.single_clear hn two
    have site := g.site.translate low α
    have fuel : 1+n ≤ 1*(((n+1).toNat:ℕ):ℤ) := by omega
    have dir : (1+n)*s.y ≤ 1*s.ell*((s.y:ℤ)-s.x) := by
      rw [add_comm, one_mul]
      exact low.le
    have nextGuide : Guide s (shiftMap (-n) α P) (shiftMap (-n) α Q) 1 n (n+1).toNat :=
      ⟨site,by decide,cap,clear,dir,fuel⟩
    have h := rec _ (by omega : (n+1).toNat < B) _ _ _ _ nextGuide
    refine ⟨h.1,?_⟩
    intro e
    rw [e,Nat.cast_one,one_mul] at low
    have hint := mul_le_mul_of_nonneg_right (show 1 ≤ n+1 by omega)
      (show 0 ≤ (s.y:ℤ) by omega)
    rw [one_mul] at hint
    omega

theorem Site.resolve (site : Site s P Q) : Resolved s P Q := by
  suffices ∀ b : ℕ, ∀ t : State, t.b=b → ∀ F G : L k, Site t F G → Resolved t F G by
    exact this _ _ rfl _ _ site
  intro b
  induction b using Nat.strong_induction_on with
  | ind b rec =>
    intro t eq F G h
    obtain ⟨r,u,hr,dir,cap,clear⟩ := h.initial_cut
    have fw : r+u ≤ r*t.ell := by
      apply le_of_mul_le_mul_right _ (by exact_mod_cast h.slope : 0 < (t.y:ℤ))
      rw [dir]
      exact mul_le_mul_of_nonneg_left (by omega) (mul_nonneg hr.le (by omega))
    apply guide_recursion _ t.ell F G r u ⟨h,hr,cap,clear,dir.le,fw⟩
    intro v hv X Y sv
    exact (rec v.b (by omega) v rfl X Y sv).1

end DegreeWindow.Chain
