import Conjectures.PlanarJacobian.DegreeWindowReduction.ChainSite
import Conjectures.PlanarJacobian.DegreeWindowReduction.ChainSiteIndex
import Conjectures.PlanarJacobian.DegreeWindowReduction.Chains
import Mathlib.Tactic.Ring
import Conjectures.PlanarJacobian.DegreeWindowReduction.ChainGap
import Conjectures.PlanarJacobian.DegreeWindowReduction.CornerDenominator

namespace DegreeWindow.Chain
open LaurentAudit Polynomial AddMonoidAlgebra
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
variable {s : State} {P Q : L k} {dx dy g : ℕ} {a c α : k} {f R : k[X]}

theorem site_next
    (hl : 0 < s.ell) (hy : 0 < dy) (yx : dx < s.ell*dy)
    (det : 0 < s.a*dy-s.b*dx)
    (hc : c ≠ 0) (hj : jac P Q = single (0,0) c)
    (ha : a ≠ 0) (nf : f ≠ 0)
    (p : RowAt (dy:ℤ) (((s.ell:ℤ)-1)*dy-dx) P (2*(s.a*dy-s.b*dx)) (C a*f^2))
    (q : RowAt (dy:ℤ) (((s.ell:ℤ)-1)*dy-dx) Q (3*(s.a*dy-s.b*dx)) (C a*f^3))
    (h0 : R.eval 0 ≠ 0) (len : R.natDegree = Nat.gcd dx dy)
    (shape : f = X^(s.b-dy)*R.comp (X^(dy/Nat.gcd dx dy)))
    (hx : dx < s.a) (hb : dy ≤ s.b)
    (bot : f.rootMultiplicity 0 = s.b-dy) (up : above s dx dy = true) :
    Site (next s dx dy) P Q := by
  have lt : s.a-dx < s.ell*(s.b-dy) := of_decide_eq_true up
  have pos : 0 < s.b-dy := by
    by_contra! bad
    rw [show s.b-dy = 0 by omega, Nat.mul_zero] at lt
    omega
  have hg : 0 < dy/Nat.gcd dx dy := by
    rw [Nat.gcd_comm]
    exact Nat.div_gcd_pos_of_pos_left dx hy
  have slope : (dy:ℤ) + (((s.ell:ℤ)-1)*dy-dx) = ((s.ell*dy-dx:ℕ):ℤ) := by
    rw [Nat.cast_sub yx.le, Nat.cast_mul]
    ring
  have eq : (dy:ℤ) * (((s.a-dx:ℕ):ℤ)+(1-(s.ell:ℤ))*((s.b-dy:ℕ):ℤ)) +
      (((s.ell:ℤ)-1)*dy-dx)*((s.b-dy:ℕ):ℤ) = ((s.a*dy-s.b*dx:ℕ):ℤ) := by
    rw [Nat.cast_sub hx.le, Nat.cast_sub hb, Nat.cast_sub (by omega : s.b*dx ≤ s.a*dy)]
    push_cast
    ring
  refine ⟨hl,pos,?_,Nat.mul_pos hl hy,⟨c,hc,hj⟩,?_⟩
  · exact lt.trans_eq (Nat.mul_comm _ _)
  refine ⟨dy,((s.ell:ℤ)-1)*dy-dx,s.a*dy-s.b*dx,s.ell*dy-dx,_,_,by omega,
    det,slope,eq,?_,p,q,direct_order ha nf bot 2,direct_order ha nf bot 3,
    StepOrder.direct ha hg h0 shape len⟩
  dsimp only [next]
  push_cast
  ring

end DegreeWindow.Chain

namespace DegreeWindow.Chain
open LaurentAudit Polynomial AddMonoidAlgebra
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
variable {s : State} {P Q : L k} {dx dy g : ℕ} {a c α : k} {f R : k[X]}

/-- Move a chosen root to zero after clearing the slope denominator. -/
theorem site_shift
    (hl : 0 < s.ell) (hy : 0 < dy) (yx : dx < s.ell*dy)
    (det : 0 < s.a*dy-s.b*dx)
    (hc : c ≠ 0) (hj : jac P Q = single (0,0) c)
    (ha : a ≠ 0) (nf : f ≠ 0)
    (p : RowAt (dy:ℤ) (((s.ell:ℤ)-1)*dy-dx) P (2*(s.a*dy-s.b*dx)) (C a*f^2))
    (q : RowAt (dy:ℤ) (((s.ell:ℤ)-1)*dy-dx) Q (3*(s.a*dy-s.b*dx)) (C a*f^3))
    (h0 : R.eval 0 ≠ 0) (len : R.natDegree = Nat.gcd dx dy)
    (shape : f = X^(s.b-dy)*R.comp (X^(dy/Nat.gcd dx dy)))
    (hg : 0 < g) (hb : g ≤ s.b) (ord : f.rootMultiplicity α = g)
    (hv : (shift s dx dy g).a < (shift s dx dy g).ell*g) :
    ∃ F G : L k, Site (shift s dx dy g) F G := by
  have hw := width_pos dx hy
  have hr : 0 < (dy:ℤ) := by omega
  let t := centerSlope s dx dy
  have p' := p.center_power hw hr (centerSlope_transform s dx dy)
    (centerWeight_mul s dx dy 2) α
  have q' := q.center_power hw hr (centerSlope_transform s dx dy)
    (centerWeight_mul s dx dy 3) α
  obtain ⟨eq,nz⟩ := centerRow_jac hw hc hj t α
  refine ⟨centerRow (width dx dy) t α P,centerRow (width dx dy) t α Q,
    Nat.mul_pos hl hw,hg,?_,Nat.mul_pos hl hy,⟨_,nz,eq⟩,?_⟩
  · exact hv.trans_eq (Nat.mul_comm _ _)
  refine ⟨1,t,centerWeight s dx dy,s.ell*width dx dy - offset dx dy,_,_,
    by decide,centerWeight_pos det,centerSlope_total yx,shift_weight det hb,shift_slope _ _ _ _,
    p',q',centered_order ha nf ord 2,centered_order ha nf ord 3,?_⟩
  exact StepOrder.center ha hw h0 shape len α

end DegreeWindow.Chain

namespace DegreeWindow.Chain
open LaurentAudit Polynomial
variable {s : State} {dx dy : ℕ} {r t : ℤ} {p T : ℕ}

private theorem prior_ratio_lt (side : s.a < s.b*s.ell) (slope : 0 < s.y)
    (yx : dx < s.ell*dy) (det : 0 < s.a*dy-s.b*dx)
    (order : s.x*(s.ell*dy) < dx*s.y) (hr : 0 < r)
    (sum : r+t=T) (point : r*((s.a:ℤ)+(1-(s.ell:ℤ))*s.b)+t*s.b=p)
    (dir : (r+t)*s.y=r*s.ell*((s.y:ℤ)-s.x)) :
    (2*(s.a*dy-s.b*dx))*T < (2*p)*(s.ell*dy-dx) := by
  let z := (s.b:ℤ)*s.ell-s.a
  have pos : 0 < z := sub_pos.mpr (by exact_mod_cast side)
  have h : (s.x:ℤ)*(s.ell*dy) < (dx:ℤ)*s.y := by exact_mod_cast order
  have cmp : r*((s.ell:ℤ)*dy-dx) < (dy:ℤ)*T := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (s.y:ℤ) by omega)
    rw [← sum]
    linear_combination r*h - (dy:ℤ)*dir
  have ep : (p:ℤ) = (T:ℤ)*s.b-r*z := by
    rw [← point, ← sum]
    unfold z
    ring
  have v : ((s.a*dy-s.b*dx : ℕ) : ℤ)*(T:ℤ) < (p:ℤ)*((s.ell*dy-dx : ℕ):ℤ) := by
    rw [Nat.cast_sub (by omega : s.b*dx ≤ s.a*dy), Nat.cast_sub yx.le, ep]
    push_cast
    have key := mul_lt_mul_of_pos_right cmp pos
    unfold z at key ⊢
    linear_combination key
  rw [Nat.mul_assoc, Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (by exact_mod_cast v) (by decide)

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {P Q : L k}
variable {a x y : k} {f : k[X]}

theorem Site.steps_of_rows (h : Site s P Q)
    (hy : 0 < dy) (yx : dx < s.ell*dy) (det : 0 < s.a*dy-s.b*dx)
    (order : s.x*(s.ell*dy) < dx*s.y) (ha : a ≠ 0)
    (p : RowAt (dy:ℤ) (((s.ell:ℤ)-1)*dy-dx) P (2*(s.a*dy-s.b*dx)) (C a*f^2))
    (deg : f.natDegree=s.b) (hx : f.IsRoot x) (hy' : f.IsRoot y) (hxy : x ≠ y) :
    (s.a*dy-s.b*dx) / Nat.gcd (s.a*dy-s.b*dx) (s.ell*dy-dx) ∣ s.steps := by
  obtain ⟨r,t,v,T,B,E,hr,hv,tot,point,dir,old,_,ord,_,step⟩ := h.prior
  obtain ⟨c,hc,hj⟩ := h.pair
  have adj : Adjacent (dy:ℤ) (((s.ell:ℤ)-1)*dy-dx) r t P
      (2*(s.a*dy-s.b*dx)) (2*v) (s.ell*dy-dx) T (C a*f^2) B := by
    refine ⟨p,old,by omega,hr,by omega,by omega,?_,tot,?_,
      prior_ratio_lt h.above h.slope yx det order hr tot point dir⟩
    · rw [Nat.cast_sub yx.le, Nat.cast_mul]
      ring
    · rw [ord, natDegree_C_mul ha, natDegree_pow, deg]
  exact adj.steps_of_order hc hj (by simp [IsRoot,show f.eval x = 0 from hx])
    (by simp [IsRoot,show f.eval y = 0 from hy']) hxy step

end DegreeWindow.Chain

namespace DegreeWindow.Chain
variable {s : State} {dx dy d D g : ℕ}

theorem horizontal_lt (yb : dy ≤ s.b) (hd : d = s.a*dy-s.b*dx)
    (pd : 0 < d) : dx < s.a := by
  by_contra! le
  have h := Nat.mul_le_mul le yb
  rw [Nat.mul_comm dx s.b] at h
  omega

/-- The difference between the lower ordinate and the threshold d/D
    records the side of the diagonal containing the lower endpoint. -/
theorem endpoint_balance (yb : dy ≤ s.b) (hd : d = s.a*dy-s.b*dx)
    (hD : D = s.ell*dy-dx) (pd : 0 < d) (pD : 0 < D) :
    (d:ℤ) - D*((s.b-dy:ℕ):ℤ) =
      dy * (((s.a-dx:ℕ):ℤ) - s.ell*((s.b-dy:ℕ):ℤ)) := by
  have hx := horizontal_lt yb hd pd
  rw [hd,hD,Nat.cast_sub (by omega : s.b*dx ≤ s.a*dy),
    Nat.cast_sub (by omega : dx ≤ s.ell*dy), Nat.cast_sub yb, Nat.cast_sub hx.le]
  push_cast
  ring

theorem edge_tests (hd : d = s.a*dy-s.b*dx) (hD : D = s.ell*dy-dx)
    (hy : 0 < dy) (yb : dy ≤ s.b) (pd : 0 < d) (pD : 0 < D)
    (order : s.y = 0 ∨ s.x*(s.ell*dy) < dx*s.y)
    (vert : s.ell = 1 → dx = 0 → s.a < s.b-dy)
    (large : 1 < d / Nat.gcd d D)
    (da : d / Nat.gcd d D ∣ s.a) (db : d / Nat.gcd d D ∣ s.b)
    (dn : d / Nat.gcd d D ∣ s.steps) (off : D*(s.b-dy) ≠ d) :
    dx < s.a ∧ canDescend s = true ∧ edge s dx dy = true ∧
      (above s dx dy = false → D*(s.b-dy) < d) := by
  have bal := endpoint_balance yb hd hD pd pD
  have ne : s.a-dx ≠ s.ell*(s.b-dy) := by
    intro eq
    rw [eq,Nat.cast_mul,sub_self,mul_zero] at bal
    exact off (by exact_mod_cast (sub_eq_zero.mp bal).symm)
  refine ⟨horizontal_lt yb hd pd, canDescend_of_divisor large da db dn, ?_, ?_⟩
  · have h₁ : dx < s.ell*dy := by omega
    have h₂ : s.ell ≠ 1 ∨ dx ≠ 0 ∨ s.a < s.b-dy := by
      by_cases he : s.ell=1
      · by_cases h : dx=0
        · exact Or.inr (Or.inr (vert he h))
        · exact Or.inr (Or.inl h)
      · exact Or.inl he
    simp only [edge, ← hd, ← hD, Bool.and_eq_true, Bool.or_eq_true,
      bne_iff_ne, beq_iff_eq, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨h₁,pd⟩,order⟩,ne⟩,or_assoc.mpr h₂⟩,large⟩,
      Nat.mod_eq_zero_of_dvd da⟩,Nat.mod_eq_zero_of_dvd db⟩,Nat.mod_eq_zero_of_dvd dn⟩
  · intro h
    have le : s.ell*(s.b-dy) ≤ s.a-dx := by simpa [above] using h
    have gt : s.ell*(s.b-dy) < s.a-dx := lt_of_le_of_ne le (Ne.symm ne)
    have gz : 0 < ((s.a-dx:ℕ):ℤ) - s.ell*((s.b-dy:ℕ):ℤ) :=
      sub_pos.mpr (by exact_mod_cast gt)
    have pos := bal.trans_gt (Int.mul_pos (by exact_mod_cast hy) gz)
    exact_mod_cast sub_pos.mp pos

end DegreeWindow.Chain

namespace DegreeWindow.Chain
open Polynomial LaurentAudit
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {P Q : L k}
variable {s : State} {ρ σ : ℤ} {dx dy d D : ℕ} {f : k[X]} {scale c x y : k}

theorem edge_weights (hr : ρ = (dy:ℤ)) (hs : σ = ((s.ell:ℤ)-1)*dy-dx)
    (hd : d = s.a*dy - s.b*dx) (hD : D = s.ell*dy-dx) (pd : 0 < d) (pD : 0 < D) :
    ρ+σ = (D:ℤ) ∧ ρ*((s.a:ℤ)+(1-(s.ell:ℤ))*s.b)+σ*s.b = (d:ℤ) := by
  have l : dx ≤ s.ell*dy := by omega
  have m : s.b*dx ≤ s.a*dy := by omega
  rw [hr,hs,hd,hD,Nat.cast_sub l,Nat.cast_sub m]
  push_cast
  constructor <;> ring

private theorem square_companion (hr : ρ ≠ 0) (sum : ρ+σ = (D:ℤ)) (pd : 0 < d)
    (hp : RowAt ρ σ P (2*d) (C scale * f^2))
    (hc : c ≠ 0) (hj : jac P Q = AddMonoidAlgebra.single (0,0) c) :
    f ≠ 0 ∧ ∃ w : k[X],
      C (d:k)*f*w.derivative - C (D:k)*f.derivative*w = C (ρ:k)*f := by
  have nz : topRow ρ σ ((2*d : ℕ) : ℤ) P ≠ 0 := by rw [hp.row]; exact hp.nz
  obtain ⟨W,eqn,_⟩ := exists_companion hr sum (by omega : 0 < 2*d) hp.cap nz c hc hj
  rw [hp.row] at eqn
  have pair := mul_ne_zero_iff.mp hp.nz
  have nf : f ≠ 0 := by intro h; simpa [h] using pair.2
  refine ⟨nf, C (2:k)*W, ?_⟩
  apply mul_left_cancel₀ (mul_ne_zero pair.1 nf)
  simp only [derivative_mul, derivative_C, derivative_sq, Nat.cast_mul, Nat.cast_ofNat,
    map_mul, C_ofNat, derivative_ofNat] at eqn ⊢
  linear_combination eqn

/-- The common row gives the reduced denominator, excludes an endpoint
    on the diagonal, and supplies a large nonzero root when the opposite
    endpoint has crossed the diagonal. -/
theorem edge_data (hr : ρ = (dy:ℤ)) (hs : σ = ((s.ell:ℤ)-1)*dy-dx)
    (hd : d = s.a*dy-s.b*dx) (hD : D = s.ell*dy-dx)
    (hy : 0 < dy) (yb : dy ≤ s.b) (pd : 0 < d) (pD : 0 < D)
    (hp : RowAt ρ σ P (2*d) (C scale * f^2)) (deg : f.natDegree = s.b)
    (bot : f.rootMultiplicity 0 = s.b-dy)
    (grid : ∀ j ∈ f.support, ∃ i : ℤ, ρ*i+σ*j=d)
    (hx : f.IsRoot x) (hy' : f.IsRoot y) (hxy : x ≠ y)
    (hc : c ≠ 0) (hj : jac P Q = AddMonoidAlgebra.single (0,0) c) :
    let q := d / Nat.gcd d D
    1 < q ∧ q ∣ s.a ∧ q ∣ s.b ∧ D*(s.b-dy) ≠ d ∧
    ∃ R : k[X], R.eval 0 ≠ 0 ∧ R.natDegree = Nat.gcd dx dy ∧
      f = X^(s.b-dy) * R.comp (X^(dy/Nat.gcd dx dy)) ∧
      (D*(s.b-dy) ≤ d → ∃ u : k, u ≠ 0 ∧ d < D*f.rootMultiplicity u ∧
        f.rootMultiplicity u ≤ Nat.gcd dx dy ∧ f.rootMultiplicity u < s.b) := by
  obtain ⟨sum,wt⟩ := edge_weights hr hs hd hD pd pD
  have nr : ρ ≠ 0 := by omega
  have nrc : (ρ:k) ≠ 0 := Int.cast_ne_zero.mpr nr
  obtain ⟨large,diva,divb⟩ := corner_denominator nr sum pd pD wt hp deg hc hj hx hy' hxy
  obtain ⟨nf,w,eqn⟩ := square_companion nr sum pd hp hc hj
  obtain ⟨R,h0,step,shape⟩ := gap_decomposition hr hs hy yb nf deg bot grid
  refine ⟨large,diva,divb,?_,R,h0,step,shape,?_⟩
  · rw [← bot]
    by_cases hz : f.rootMultiplicity 0 = 0
    · rw [hz,Nat.mul_zero]
      exact pd.ne
    exact (companion_nonresonance nf pD nrc ((rootMultiplicity_pos nf).mp
      (Nat.pos_of_ne_zero hz)) eqn).symm
  · intro lo
    rw [← bot] at lo
    have gp : 0 < dy/Nat.gcd dx dy := by
      rw [Nat.gcd_comm]
      exact Nat.div_gcd_pos_of_pos_left dx hy
    have root := translation_root nf pD nrc hx hy' hxy eqn lo gp shape
    rwa [step,deg] at root

end DegreeWindow.Chain

namespace DegreeWindow.Chain
open Polynomial LaurentAudit
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {P Q : L k}
variable {s : State} {ρ σ : ℤ} {dx dy d D g : ℕ} {f : k[X]} {scale c x y : k}

private theorem direct_step (hy : 0 < dy) (yb : dy ≤ s.b) (hx : dx < s.a)
    (can : canDescend s = true) (ok : edge s dx dy = true) (up : above s dx dy = true)
    (child : Complete (next s dx dy)) : Step s (s.a-dx) (s.b-dy) 0 := by
  cases dy with
  | zero => omega
  | succ j => exact Step.descend can hx (by omega) ok up child

private theorem translated_step (hy : 0 < dy) (yb : dy ≤ s.b) (hx : dx < s.a)
    (can : canDescend s = true) (ok : edge s dx dy = true) (up : above s dx dy = false)
    (hg : g ≤ Nat.gcd dx dy) (hlt : g < s.b) (hlo : s.b-dy < g)
    (hv : (shift s dx dy g).a < (shift s dx dy g).ell*g)
    (child : Complete (shift s dx dy g)) : Step s (s.a-dx) (s.b-dy) g := by
  cases dy with
  | zero => omega
  | succ j =>
    cases g with
    | zero => omega
    | succ n => exact Step.translate can hx (by omega) ok up (by omega) hlt hlo hv child

/-- One verified nontrivial edge. The induction hypothesis is used only
    at a smaller height, and the marked step retains the translating root. -/
theorem step_of_rows (prev : s.steps = 0 ∨ Site s P Q)
    (order : s.y = 0 ∨ s.x*(s.ell*dy) < dx*s.y)
    (vert : s.ell = 1 → dx = 0 → s.a < s.b-dy)
    (hr : ρ = (dy:ℤ)) (hs : σ = ((s.ell:ℤ)-1)*dy-dx)
    (hd : d = s.a*dy-s.b*dx) (hD : D = s.ell*dy-dx)
    (hy : 0 < dy) (yb : dy ≤ s.b) (pd : 0 < d) (pD : 0 < D)
    (hp : RowAt ρ σ P (2*d) (C scale * f^2)) (hq : RowAt ρ σ Q (3*d) (C scale * f^3))
    (deg : f.natDegree = s.b) (bot : f.rootMultiplicity 0 = s.b-dy)
    (grid : ∀ j ∈ f.support, ∃ i : ℤ, ρ*i+σ*j=d)
    (hx : f.IsRoot x) (hy' : f.IsRoot y) (hxy : x ≠ y)
    (hc : c ≠ 0) (hj : jac P Q = AddMonoidAlgebra.single (0,0) c)
    (ih : ∀ t : State, t.b < s.b → ∀ F G : L k, Site t F G → Complete t) :
    ∃ g, Step s (s.a-dx) (s.b-dy) g ∧ (g = 0 ∨ ∃ u : k, u ≠ 0 ∧ f.rootMultiplicity u = g) ∧
      (g = 0 → Site (next s dx dy) P Q) := by
  obtain ⟨large,da,db,off,R,h0,len,shape,root⟩ :=
    edge_data hr hs hd hD hy yb pd pD hp deg bot grid hx hy' hxy hc hj
  have nf : f ≠ 0 := by intro z; simp [z] at deg; omega
  have ha : scale ≠ 0 := by intro z; apply hp.nz; simp [z]
  have yx : dx < s.ell*dy := by omega
  have hl : 0 < s.ell := Nat.pos_of_ne_zero fun h => by rw [h,Nat.zero_mul] at yx; omega
  have dn : d / Nat.gcd d D ∣ s.steps := by
    rcases prev with init | site
    · rw [init]; exact dvd_zero _
    rw [hr,hs,hd] at hp
    rw [hd,hD]
    exact site.steps_of_rows hy yx (hd ▸ pd) (order.resolve_left site.slope.ne') ha hp deg hx hy' hxy
  obtain ⟨lt,can,ok,down⟩ := edge_tests hd hD hy yb pd pD order vert large da db dn off
  subst ρ
  subst σ
  subst d
  subst D
  cases up : above s dx dy with
  | true =>
    have site := site_next hl hy yx pd hc hj ha nf hp hq h0 len shape lt yb bot up
    have lower : (next s dx dy).b < s.b := by change s.b-dy < s.b; omega
    exact ⟨0,direct_step hy yb lt can ok up (ih _ lower P Q site),Or.inl rfl,fun _ => site⟩
  | false =>
    obtain ⟨u,nu,big,bound,low⟩ := root (down up).le
    have gt := Nat.lt_of_mul_lt_mul_left ((down up).trans big)
    have hv := shift_above pd low.le big
    obtain ⟨F,G,site⟩ := site_shift hl hy yx pd hc hj ha nf hp hq h0 len shape
      (Nat.zero_lt_of_lt gt) low.le (α := u) rfl hv
    have child := ih (shift s dx dy (f.rootMultiplicity u)) low F G site
    exact ⟨_,translated_step hy yb lt can ok up bound low gt hv child,Or.inr ⟨u,nu,rfl⟩,
      fun z => False.elim ((Nat.zero_lt_of_lt gt).ne' z)⟩

end DegreeWindow.Chain
