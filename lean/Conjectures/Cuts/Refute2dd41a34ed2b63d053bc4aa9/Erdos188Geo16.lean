import Conjectures.Cuts.Refute2dd41a34ed2b63d053bc4aa9.Erdos188Geo15

-- RadiusTower.lean
namespace Erdos188.Radius
open Mixed Mixed.Coordinates Repair.Sample.Smooth Repair.Sample

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {G I J : Type} {a b c s t ε : R}

namespace Construct
variable {Q K J : R→Prop} {x y z b : R}

def addRoot (K : R→Prop) (b x : R) :=
  ∃ a c:R,K a ∧ K c ∧ x=a+b*c

section Arithmetic
omit [LinearOrder R] [IsStrictOrderedRing R]

theorem add_in (B : Base K) (fx : K x) (b : R) : addRoot K b x :=
  ⟨x,0,fx,Orbit.fzero B,by grind⟩

theorem root_in (B : Base K) (b : R) : addRoot K b b :=
  ⟨0,1,Orbit.fzero B,Orbit.fone B,by grind⟩

/-- A denominator cannot vanish under the second embedding if it is
nonzero under the first one and the added square root is genuinely new. -/
theorem conjugate_ne (B : Base K) (outside : ¬K b) (a c : R)
    (fa : K a) (fc : K c) (ne : a+b*c≠0) : a-b*c≠0 := by
  intro e
  by_cases q : c=0
  · apply ne;grind
  · have w : a*c⁻¹=b := by rw [show a=b*c by grind];grind
    exact outside (w ▸ B.mul fa (B.inv fc q))

theorem addRoot_base (B : Base K) (sq : K (b*b)) (outside : ¬K b) :
    Base (addRoot K b) where
  nat n := add_in B (B.nat n) _
  add := by
    rintro _ _ ⟨a,c,fa,fc,rfl⟩ ⟨d,e,fd,fe,rfl⟩
    exact ⟨_,_,B.add fa fd,B.add fc fe,by grind⟩
  sub := by
    rintro _ _ ⟨a,c,fa,fc,rfl⟩ ⟨d,e,fd,fe,rfl⟩
    exact ⟨_,_,B.sub fa fd,B.sub fc fe,by grind⟩
  mul := by
    rintro _ _ ⟨a,c,fa,fc,rfl⟩ ⟨d,e,fd,fe,rfl⟩
    exact ⟨_,_,B.add (B.mul fa fd) (B.mul sq (B.mul fc fe)),
      B.add (B.mul fa fe) (B.mul fc fd),by grind⟩
  inv := by
    rintro _ ⟨a,c,fa,fc,rfl⟩ ne
    have t := conjugate_ne B outside a c fa fc ne
    let w := a*a-b*b*(c*c)
    have h : w≠0 := by
      intro k
      have p : (a+b*c)*(a-b*c)=0 := by unfold w at k;grind
      exact t ((Erdos188.OrderFacts.rule_of_mul_eq_zero p).resolve_left ne)
    have v : K (w⁻¹) := B.inv (B.sub (B.mul fa fa) (B.mul sq (B.mul fc fc))) h
    refine ⟨_,_,B.mul fa v,B.mul (Orbit.fneg B fc) v,?_⟩
    have e : (a+b*c)*(a*w⁻¹+b*(-c*w⁻¹))=1 := by
      rw [show (a+b*c)*(a*w⁻¹+b*(-c*w⁻¹))=w*w⁻¹ by unfold w;grind]
      exact Erdos188.OrderFacts.rule_mul_inv_cancel h
    have p := congrArg (fun x:R=>(a+b*c)⁻¹*x) e
    grind

inductive Tower (Q : R→Prop) : (R→Prop)→Prop where
  | first : Base Q → Tower Q Q
  | next {K : R→Prop} {b : R} : Tower Q K → K (b*b) → ¬K b → Tower Q (addRoot K b)

theorem Tower.base (t : Tower Q K) : Base K := by
  induction t with
  | first B => exact B
  | next _ sq o h => exact addRoot_base h sq o

theorem Tower.extends_base (t : Tower Q K) : ∀ {x},Q x→K x := by
  induction t with
  | first _ => exact fun h=>h
  | next u _ _ h => exact fun g=>add_in u.base (h g) _

theorem Tower.extend (t : Tower Q K) (u : Tower K J) : Tower Q J := by
  induction u with
  | first _ => exact t
  | next _ sq o h => exact .next h sq o

def FiniteOver (x : R) := ∀ K:R→Prop, Base K→∃ J,Tower K J ∧ J x

theorem FiniteOver.binary (a : FiniteOver x) (b : FiniteOver y)
    (p : ∀ L:R→Prop,Base L→L x→L y→L z) : FiniteOver z := by
  intro K B
  obtain ⟨J,t,u⟩ := a K B
  obtain ⟨M,h,v⟩ := b J t.base
  exact ⟨M,t.extend h,p _ h.base (h.extends_base u) v⟩

end Arithmetic

omit [IsStrictOrderedRing R] in
theorem finite_over (S : Root R) : ∀ x,field S x→FiniteOver x := by
  apply induction_field S FiniteOver
  · intro n K B; exact ⟨K,.first B,B.nat _⟩
  · intro x y a b;exact a.binary b (fun _ m=>m.add)
  · intro x y a b;exact a.binary b (fun _ m=>m.sub)
  · intro x y a b;exact a.binary b (fun _ m=>m.mul)
  · intro x a n K B
    obtain ⟨J,t,f⟩ := a K B
    exact ⟨J,t,t.base.inv f n⟩
  · intro x y a _ sq K B
    obtain ⟨J,t,f⟩ := a K B
    by_cases h : J y
    · exact ⟨J,t,h⟩
    · exact ⟨_,t.next (show J (y*y) by rw [sq];exact f) h,root_in t.base y⟩

omit [IsStrictOrderedRing R] in
theorem collect (S : Root R) (B : Base Q) (L : List R) (h : ∀x∈L,field S x) :
    ∃ J,Tower Q J ∧ ∀ x∈L,J x := by
  induction L with
  | nil => exact ⟨Q,.first B,by simp⟩
  | cons a L ih =>
    obtain ⟨J,t,g⟩ := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    obtain ⟨M,s,v⟩ := finite_over S a (h _ (by simp)) J t.base
    refine ⟨M,t.extend s,?_⟩
    intro x m
    rcases List.mem_cons.mp m with rfl|j
    · exact v
    · exact s.extends_base (g _ j)

end Construct
end Erdos188.Radius

-- RadiusNorm.lean
namespace Erdos188.Radius
open Mixed Mixed.Coordinates Repair.Sample.Smooth Repair.Sample

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {G I J : Type} {a b c s t ε : R}

namespace Construct

variable {Q K : R→Prop} {x y z u : R} {f g : R→R}
section Arithmetic
omit [LinearOrder R] [IsStrictOrderedRing R]

/-- Pointwise ring of polynomials, to avoid auxiliary graded algebra.
A nonzero value at a base-field point is the nontriviality witness. -/
inductive Poly (K : R→Prop) : (R→R)→Prop
  | C (a : R) : K a→Poly K (fun _=>a)
  | X : Poly K (fun x=>x)
  | add {f g : R→R} : Poly K f→Poly K g→Poly K (fun x=>f x+g x)
  | sub {f g : R→R} : Poly K f→Poly K g→Poly K (fun x=>f x-g x)
  | mul {f g : R→R} : Poly K f→Poly K g→Poly K (fun x=>f x*g x)

theorem Poly.at_base (p : Poly K f) (B : Base K) (t : K x) : K (f x) := by
  induction p with
  | C _ h => exact h
  | X => exact t
  | add _ _ a b => exact B.add a b
  | sub _ _ a b => exact B.sub a b
  | mul _ _ a b => exact B.mul a b

theorem Poly.expand (p : Poly (addRoot K u) f) (B : Base K) (sq : K (u*u)) :
    ∃ a b:R→R,Poly K a ∧ Poly K b ∧ ∀x,f x=a x+u*b x := by
  induction p with
  | C c h =>
    obtain ⟨a,b,v,w,e⟩ := h
    exact ⟨_,_,.C _ v,.C _ w,fun _=>e⟩
  | X => exact ⟨_,_,.X,.C 0 (Orbit.fzero B),fun _=>by grind⟩
  | add p q u v =>
    obtain ⟨a,b,c,d,e⟩ := u
    obtain ⟨m,n,r,s,t⟩ := v
    exact ⟨_,_,c.add r,d.add s,fun x=>by dsimp only;rw [e,t];grind⟩
  | sub p q u v =>
    obtain ⟨a,b,c,d,e⟩ := u
    obtain ⟨m,n,r,s,t⟩ := v
    exact ⟨_,_,c.sub r,d.sub s,fun x=>by dsimp only;rw [e,t];grind⟩
  | mul p q h v =>
    obtain ⟨a,b,c,d,e⟩ := h
    obtain ⟨m,n,r,s,t⟩ := v
    exact ⟨_,_,(c.mul r).add ((Poly.C _ sq).mul (d.mul s)),
      (c.mul s).add (d.mul r),fun x=>by dsimp only;rw [e,t];grind⟩

theorem Poly.norm (p : Poly (addRoot K u) f) (B : Base K)
    (sq : K (u*u)) (outside : ¬K u) (hy : K y) (hx : f x=0) (ny : f y≠0) :
    ∃ g:R→R,Poly K g ∧ g x=0 ∧ g y≠0 := by
  obtain ⟨a,b,c,d,e⟩ := p.expand B sq
  let g := fun z=>a z*a z-u*u*(b z*b z)
  have eq (z) : g z=f z*(a z-u*b z) := by unfold g;rw [e];grind
  have ne : a y+u*b y≠0 := fun h=>ny ((e y).trans h)
  have ca := conjugate_ne B outside (a y) (b y) (c.at_base B hy) (d.at_base B hy) ne
  refine ⟨g,(c.mul c).sub ((Poly.C _ sq).mul (d.mul d)),?_,?_⟩
  · rw [eq,hx];grind
  · rw [eq];intro h;exact ca ((Erdos188.OrderFacts.rule_of_mul_eq_zero h).resolve_left ny)

theorem Tower.descend (t : Tower Q K) (p : Poly K f) (hy : Q y)
    (hx : f x=0) (ny : f y≠0) : ∃ g:R→R,Poly Q g ∧ g x=0 ∧ g y≠0 := by
  induction t generalizing f with
  | first _ => exact ⟨f,p,hx,ny⟩
  | next t sq o ih =>
    obtain ⟨g,v,h,n⟩ := p.norm t.base sq o (t.extends_base hy) hx ny
    exact ih v h n

theorem relation (Q0 : Base Q) (hx : FiniteOver x) (hy : Q y) (n : y≠x) :
    ∃ g:R→R,Poly Q g ∧ g x=0 ∧ g y≠0 := by
  obtain ⟨K,t,f⟩ := hx Q Q0
  exact t.descend (Poly.X.sub (Poly.C _ f)) hy (by grind) (by grind)


def ev (x:R) (L:List R) : R := L.foldr (fun b s=>s*x+b) 0

theorem ev_cons (x a:R) (L:List R) : ev x (a::L)=ev x L*x+a := rfl

def Rep (K:R→Prop) (f:R→R) :=
  ∃ L:List R,(∀ i∈L,K i) ∧ ∀ x,ev x L=f x

theorem Rep.scale (B : Base K) (a : R) (h : K a) (p : Rep K f) :
    Rep K (fun x=>a*f x) := by
  obtain ⟨L,v,w⟩ := p
  refine ⟨L.map (fun b=>a*b),?_,?_⟩
  · intro b t;obtain ⟨c,m,rfl⟩ := List.mem_map.mp t
    exact B.mul h (v _ m)
  intro x
  dsimp only;rw [← w]
  clear w v
  induction L with
  | nil => change (0:R)=a*0;grind
  | cons b l ih => rw [List.map_cons,ev_cons,ih,ev_cons];grind

theorem Rep.both (B : Base K) (p : Rep K f) (q : Rep K g) :
    Rep K (fun x=>f x+g x) := by
  obtain ⟨L,a,b⟩ := p
  obtain ⟨T,c,d⟩ := q
  have aux (L T:List R) (a : ∀ i∈L,K i) (c : ∀ i∈T,K i) :
      Rep K (fun x=>ev x L+ev x T) := by
    induction L generalizing T with
    | nil => exact ⟨T,c,fun x=>by change ev x T=0+ev x T;grind⟩
    | cons u L ih =>
      cases T with
      | nil => exact ⟨_,a,fun x=>by change ev x (u::L)=ev x (u::L)+0;grind⟩
      | cons v T =>
        obtain ⟨W,k,l⟩ := ih T (fun i m=>a i (List.mem_cons_of_mem _ m))
          (fun i m=>c i (List.mem_cons_of_mem _ m))
        refine ⟨(u+v)::W,?_,?_⟩
        · intro i e;rcases List.mem_cons.mp e with rfl|z
          · exact B.add (a _ (by simp)) (c _ (by simp))
          · exact k _ z
        · intro x;simp only [ev_cons,l];grind
  obtain ⟨U,h,u⟩ := aux L T a c
  exact ⟨_,h,fun x=>by simp only [u,b,d]⟩

theorem Rep.shift (B : Base K) (p : Rep K f) : Rep K (fun x=>f x*x) := by
  obtain ⟨L,a,b⟩ := p
  refine ⟨0::L,?_,?_⟩
  · intro i e;rcases List.mem_cons.mp e with rfl|h
    · exact Orbit.fzero B
    · exact a _ h
  · intro x;rw [ev_cons,b];grind

theorem Rep.product (B : Base K) (p : Rep K f) (q : Rep K g) :
    Rep K (fun x=>f x*g x) := by
  obtain ⟨L,a,b⟩ := p
  have aux (L:List R) (a : ∀ i∈L,K i) : Rep K (fun x=>ev x L*g x) := by
    induction L with
    | nil =>
      refine ⟨[],by simp,fun x=>?_⟩
      change (0:R)=0*g x;grind
    | cons u L ih =>
      have s := ih (fun i m=>a _ (List.mem_cons_of_mem _ m))
      obtain ⟨W,k,l⟩ := (s.shift B).both B (q.scale B u (a _ (by simp)))
      exact ⟨W,k,fun x=>by simp only [l,ev_cons];grind⟩
  obtain ⟨U,h,u⟩ := aux L a
  exact ⟨_,h,fun x=>by simp only [u,b]⟩

theorem Poly.asList (B : Base K) (p : Poly K f) : Rep K f := by
  induction p with
  | C a h =>
    exact ⟨[a],by simp [h],fun x=>by change (0:R)*x+a=a;grind⟩
  | X =>
    have one : Rep K (fun _=>1) :=
      ⟨[1],by simp [Orbit.fone B],fun x=>by change (0:R)*x+1=1;grind⟩
    have t := one.shift B
    rwa [show (fun x:R=>(1:R)*x)=(fun x=>x) by funext x;grind] at t
  | add _ _ a b => exact a.both B b
  | @sub f g _ _ a b =>
    have t := a.both B (b.scale B (-1) (Orbit.fneg B (Orbit.fone B)))
    rwa [show (fun x=>f x+ -1*g x)=(fun x=>f x-g x) by funext x;grind] at t
  | mul _ _ a b => exact a.product B b

end Arithmetic

omit [IsStrictOrderedRing R] in
theorem scalar_relation (S : Root R) (B : Base Q) (hx : field S x) :
    ∃ (L:List R) (y:R),(∀a∈L,Q a) ∧
      L.foldr (fun b s=>s*x+b) 0=0 ∧ L.foldr (fun b s=>s*y+b) 0≠0 := by
  obtain ⟨y,q,ne⟩ : ∃ y:R,Q y ∧ y≠x := by
    by_cases h : 0=x
    · exact ⟨1,Orbit.fone B,by grind⟩
    · exact ⟨0,Orbit.fzero B,h⟩
  obtain ⟨g,p,a,b⟩ := relation B (finite_over S x hx) q ne
  obtain ⟨L,k,w⟩ := p.asList B
  exact ⟨L,y,k,(w _).trans a,fun z=>b ((w _).symm.trans z)⟩
end Construct
end Erdos188.Radius

-- RadiusHorner.lean
namespace Erdos188.Radius.IntHorner


variable {R : Type} [Field R]

/-- A scalar in the image of the integers (not integral over the integers). -/
def Integral (a : R) : Prop := ∃ m n : Nat, a = (m : R) - (n : R)

/-- A scalar in the image of the rational numbers, via an integral denominator. -/
def Frac (a : R) : Prop := ∃ p q : R, Integral p ∧ Integral q ∧ q ≠ 0 ∧ a*q=p

namespace Integral
theorem nat (n : Nat) : Integral (n : R) :=
  ⟨n, 0, by rw [Erdos188.OrderFacts.rule_natCast_zero]; grind⟩

theorem zero : Integral (0 : R) := by simpa only [Erdos188.OrderFacts.rule_natCast_zero] using nat 0 (R:=R)
theorem one : Integral (1 : R) := by simpa only [Erdos188.OrderFacts.rule_natCast_one] using nat 1 (R:=R)

theorem add {x y : R} (hx : Integral x) (hy : Integral y) : Integral (x+y) := by
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,d,rfl⟩ := hy
  refine ⟨a+c,b+d,?_⟩
  simp only [Erdos188.OrderFacts.rule_natCast_add]
  grind

theorem sub {x y : R} (hx : Integral x) (hy : Integral y) : Integral (x-y) := by
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,d,rfl⟩ := hy
  refine ⟨a+d,b+c,?_⟩
  simp only [Erdos188.OrderFacts.rule_natCast_add]
  grind

theorem mul {x y : R} (hx : Integral x) (hy : Integral y) : Integral (x*y) := by
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,d,rfl⟩ := hy
  refine ⟨a*c+b*d,a*d+b*c,?_⟩
  simp only [Erdos188.OrderFacts.rule_natCast_add,Erdos188.OrderFacts.rule_natCast_mul]
  grind

theorem frac {x : R} (hx : Integral x) : Frac x :=
  ⟨x,1,hx,one,Ne.symm Erdos188.OrderFacts.rule_zero_ne_one,Erdos188.OrderFacts.rule_mul_one x⟩
end Integral

private theorem prod_ne {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) : a*b ≠ 0 := by
  intro h
  have h' := congrArg (fun t => a⁻¹ * t) h
  rw [← Erdos188.OrderFacts.rule_mul_assoc,Erdos188.OrderFacts.rule_inv_mul_cancel ha,Erdos188.OrderFacts.rule_one_mul,Erdos188.OrderFacts.rule_mul_zero] at h'
  exact hb h'

namespace Frac
theorem nat (n : Nat) : Frac (n : R) := (Integral.nat n).frac

theorem add {x y : R} (hx : Frac x) (hy : Frac y) : Frac (x+y) := by
  obtain ⟨p,q,ip,iq,hq,e⟩ := hx
  obtain ⟨r,s,ir,is,hs,f⟩ := hy
  refine ⟨p*s+r*q,q*s,(ip.mul is).add (ir.mul iq),iq.mul is,prod_ne hq hs,?_⟩
  have e' := congrArg (fun t => t*s) e
  have f' := congrArg (fun t => t*q) f
  grind

theorem sub {x y : R} (hx : Frac x) (hy : Frac y) : Frac (x-y) := by
  obtain ⟨p,q,ip,iq,hq,e⟩ := hx
  obtain ⟨r,s,ir,is,hs,f⟩ := hy
  refine ⟨p*s-r*q,q*s,(ip.mul is).sub (ir.mul iq),iq.mul is,prod_ne hq hs,?_⟩
  have e' := congrArg (fun t => t*s) e
  have f' := congrArg (fun t => t*q) f
  grind

theorem mul {x y : R} (hx : Frac x) (hy : Frac y) : Frac (x*y) := by
  obtain ⟨p,q,ip,iq,hq,e⟩ := hx
  obtain ⟨r,s,ir,is,hs,f⟩ := hy
  refine ⟨p*r,q*s,ip.mul ir,iq.mul is,prod_ne hq hs,?_⟩
  rw [←e,←f]
  grind

theorem inv {x : R} (hx : Frac x) (nx : x ≠ 0) : Frac (x⁻¹) := by
  obtain ⟨p,q,ip,iq,hq,e⟩ := hx
  refine ⟨q,p,iq,ip,e ▸ prod_ne nx hq,?_⟩
  rw [←e,← Erdos188.OrderFacts.rule_mul_assoc,Erdos188.OrderFacts.rule_inv_mul_cancel nx,Erdos188.OrderFacts.rule_one_mul]

theorem base : Base (Frac (R := R)) where
  nat := nat
  add := add
  sub := sub
  mul := mul
  inv := inv
end Frac

private theorem fold_scale (x c : R) (L : List R) :
    (L.map (fun b => c*b)).foldr (fun b s => s*x+b) 0 =
      c * (L.foldr (fun b s => s*x+b) 0) := by
  induction L with
  | nil => simp only [List.map_nil,List.foldr_nil,Erdos188.OrderFacts.rule_mul_zero]
  | cons b L ih => simp only [List.map_cons,List.foldr_cons,ih]; grind

/-- Multiply all rational coefficients by a single nonzero integer. -/
theorem clear_denominators (L : List R) (f : ∀ a ∈ L, Frac a) :
    ∃ K : List R, (∀ a ∈ K, Integral a) ∧
      ∃ c : R, Integral c ∧ c ≠ 0 ∧ ∀ x : R,
        K.foldr (fun b s => s*x+b) 0 = c * L.foldr (fun b s => s*x+b) 0 := by
  induction L with
  | nil =>
    exact ⟨[],fun _ h => False.elim (List.not_mem_nil h),1,Integral.one,
      Ne.symm Erdos188.OrderFacts.rule_zero_ne_one,fun _ => (Erdos188.OrderFacts.rule_mul_zero 1).symm⟩
  | cons a L ih =>
    obtain ⟨K,hi,c,ic,hc,g⟩ := ih (fun b hb => f b (List.mem_cons_of_mem a hb))
    obtain ⟨p,q,ip,iq,hq,e⟩ := f a (List.mem_cons_self)
    refine ⟨c*p::K.map (fun b => q*b),?_,q*c,iq.mul ic,prod_ne hq hc,?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ic.mul ip
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
        exact iq.mul (hi j hj)
    · intro x
      simp only [List.foldr_cons,fold_scale,g]
      have e' := congrArg (fun t => c*t) e
      grind

/-- Delete only leading zero coefficients, preserving the low-degree zeros. -/
theorem witness_descending {P : R → Prop} {x y : R} (L : List R)
    (coeff : ∀ b ∈ L, P b)
    (root : L.foldl (fun s b => s*x+b) 0 = 0)
    (nonroot : L.foldl (fun s b => s*y+b) 0 ≠ 0) :
    ∃ (a : R) (T : List R), a ≠ 0 ∧ (∀ b ∈ a::T, P b) ∧
      T.foldl (fun s b => s*x+b) a = 0 := by
  induction L with
  | nil => exact False.elim (nonroot rfl)
  | cons a L ih =>
    simp only [List.foldl_cons, Erdos188.OrderFacts.rule_zero_mul, Erdos188.OrderFacts.rule_add_comm (0:R) a, Erdos188.OrderFacts.rule_add_zero] at root nonroot
    by_cases h : a = 0
    · subst a
      exact ih (fun b hb => coeff b (List.mem_cons_of_mem 0 hb)) root nonroot
    · exact ⟨a,L,h,coeff,root⟩

/-- An ascending list can be normalized by the same rule after reversing. -/
theorem witness_ascending {P : R → Prop} {x y : R} (L : List R)
    (coeff : ∀ b ∈ L, P b)
    (root : L.foldr (fun b s => s*x+b) 0 = 0)
    (nonroot : L.foldr (fun b s => s*y+b) 0 ≠ 0) :
    ∃ (a : R) (T : List R), a ≠ 0 ∧ (∀ b ∈ a::T, P b) ∧
      T.foldl (fun s b => s*x+b) a = 0 := by
  apply witness_descending (y := y) L.reverse
  · exact fun b hb => coeff b (List.mem_reverse.mp hb)
  · simpa only [List.foldl_reverse] using root
  · simpa only [List.foldl_reverse] using nonroot

/-- A rational-coefficient root, together with a nonroot, yields an integral Horner certificate. -/
theorem witness_of_frac_eval {x y : R} (L : List R)
    (coeff : ∀ b ∈ L, Frac b)
    (root : L.foldr (fun s t => t*x+s) 0 = 0)
    (nonroot : L.foldr (fun s t => t*y+s) 0 ≠ 0) :
    ∃ (a : R) (T : List R), a ≠ 0 ∧ (∀ b ∈ a::T, Integral b) ∧
      T.foldl (fun s b => s*x+b) a = 0 := by
  obtain ⟨K,hK,c,_,hc,h⟩ := clear_denominators L coeff
  apply witness_ascending (y := y) K hK
  · rw [h,root,Erdos188.OrderFacts.rule_mul_zero]
  · rw [h]
    exact prod_ne hc nonroot

end Erdos188.Radius.IntHorner

-- RadiusAlgebraic.lean
namespace Erdos188.Radius.Construct
open Mixed.Coordinates IntHorner

variable {R : Type} [Field R] [LinearOrder R]

/-- Every expression over the rationals using field operations and
nonnegative square roots has a nontrivial integral polynomial certificate. -/
theorem horner (S : Root R) (x : R) (h : field S x) :
    ∃ (a : R) (L : List R), a ≠ 0 ∧
      (∀ b ∈ a::L, ∃ m n : Nat, b = (m:R)-(n:R)) ∧
      L.foldl (fun s b => s*x+b) a = 0 := by
  obtain ⟨L,y,hL,hx,hy⟩ := scalar_relation S Frac.base h
  exact witness_of_frac_eval L hL hx hy

end Erdos188.Radius.Construct

-- RadiusDivide.lean
namespace Erdos188.Radius
open Mixed Mixed.Coordinates Repair.Sample

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

namespace Cayley
open Orbit Ultra
variable {F : R → Prop} {H : Pt R → Prop} {U : (Nat→Prop)→Prop}


structure Large (U : (Nat→Prop)→Prop) : Prop extends Prime U where
  late : ∀ k:Nat, U (fun n=>k≤n)

theorem large : ∃ U,Large U := by
  obtain ⟨u,t,v⟩ := cofinal Nat
  let w : (Nat→Prop)→Prop := fun p=>u (fun a=>p a.2)
  refine ⟨w,⟨⟨⟨t.all,?_,?_,?_⟩,?_⟩,?_⟩⟩
  · intro p h;obtain ⟨a,b⟩ := t.inhabited h;exact ⟨a.2,b⟩
  · exact fun {p q} h g=>t.upward h fun i e=>g i.2 e
  · exact fun {p q} h g=>t.both h g
  · exact fun p=>t.split (fun a=>p a.2)
  · exact fun k=>t.upward (v 0 k) (fun _ e=>e.2)

theorem Large.finite {I : Type} (u : Large U) (L : List I) (f : Nat→I→Prop)
    (h : U (fun n=>∃q∈L,f n q)) : ∃q∈L,U (fun n=>f n q) := by
  induction L with
  | nil => obtain ⟨_,_,t,_⟩ := u.inhabited h; cases t
  | cons q l ih =>
    rcases u.split (fun n=>f n q) with a|a
    · exact ⟨q,List.mem_cons_self,a⟩
    have e := ih (u.upward (u.both h a) (by
      rintro n ⟨⟨i,hi,t⟩,r⟩
      rcases List.mem_cons.mp hi with rfl|s
      · exact False.elim (r t)
      · exact ⟨i,s,t⟩))
    obtain ⟨i,j,k⟩ := e
    exact ⟨i,List.mem_cons_of_mem q j,k⟩

section Plain
omit [LinearOrder R] [IsStrictOrderedRing R]

def ZI (x : R) := ∃m n:Nat,x=(m:R)-(n:R)
variable {x y:R} {f g:Nat→R}
theorem ZI.nat (n:Nat) : ZI (n:R) := ⟨n,0,by rw [Erdos188.OrderFacts.rule_natCast_zero];grind⟩
theorem ZI.neg (h:ZI x) : ZI (-x) := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨b,a,by grind⟩
theorem ZI.add (h:ZI x) (k:ZI y) : ZI (x+y) := by
  obtain ⟨a,b,rfl⟩ := h;obtain ⟨c,d,rfl⟩ := k
  exact ⟨a+c,b+d,by rw [Erdos188.OrderFacts.rule_natCast_add,Erdos188.OrderFacts.rule_natCast_add];grind⟩
theorem ZI.mul (h:ZI x) (k:ZI y) : ZI (x*y) := by
  obtain ⟨a,b,rfl⟩ := h;obtain ⟨c,d,rfl⟩ := k
  exact ⟨a*c+b*d,a*d+b*c,by simp only [Erdos188.OrderFacts.rule_natCast_add,Erdos188.OrderFacts.rule_natCast_mul];grind⟩

/-- A polynomial sequence recorded only via its divided differences. -/
inductive Poly : (Nat→R) → Prop where
  | const (c:R) : Poly (fun _=>c)
  | step {f : Nat→R} (d : Nat→Nat→R)
      (recD : ∀ k,Poly (d k))
      (eqD : ∀ k n, f n-f k=((n:R)-(k:R))*d k n) : Poly f

theorem Poly.index : Poly (fun n:Nat=>(n:R)) :=
  .step (fun _ _=>1) (fun _=>.const _) (fun _ _=>by grind)
theorem Poly.split (h:Poly f) (k:Nat) :
    ∃d:Nat→R, Poly d ∧ ∀ n,f n-f k=((n:R)-(k:R))*d n := by
  cases h with
  | const c => exact ⟨fun _=>0,.const _,fun _=>by grind⟩
  | step d p e => exact ⟨d k,p k,e k⟩
theorem Poly.add_const (h:Poly f) (x:R) : Poly (fun n=>x+f n) := by
  cases h with
  | const c => exact .const _
  | step d p e => exact .step d p (fun k n=>by have := e k n;grind)
theorem Poly.scale (h:Poly f) (x:R) : Poly (fun n=>x*f n) := by
  induction h with
  | const c => exact .const _
  | step d p e ih =>
    exact .step (fun k n=>x*d k n) ih (fun k n=>by have := e k n;grind)
theorem Poly.add (h:Poly f) (l:Poly g) : Poly (fun n=>f n+g n) := by
  induction h generalizing g with
  | const c => exact l.add_const _
  | step d p e ih =>
    have h := fun k=>l.split k
    let b := fun k=>Classical.choose (h k)
    have a := fun k=>Classical.choose_spec (h k)
    exact .step (fun k n=>d k n+b k n) (fun k=>ih k (a k).1) (fun k n=>by
      have b1 : g n - g k = ((n:R)-(k:R))*b k n := (a k).2 n
      have := e k n
      grind only)
theorem Poly.neg (h:Poly f) : Poly (fun n=> -f n) := by
  have e : (fun n=> -f n)=(fun n=> (-1)*f n) := funext fun _=>by grind
  rw [e];exact h.scale _
theorem Poly.sub (h:Poly f) (l:Poly g) : Poly (fun n=>f n-g n) := by
  have e : (fun n=>f n-g n)=(fun n=>f n+ -g n) := funext fun _=>by grind
  rw [e]; exact h.add l.neg
theorem Poly.mul (h:Poly f) (l:Poly g) : Poly (fun n=>f n*g n) := by
  induction h with
  | const c => exact l.scale _
  | @step f d p e ih =>
    have h := fun k=>l.split k
    let b := fun k=>Classical.choose (h k)
    have a := fun k=>Classical.choose_spec (h k)
    exact .step (fun k n=>d k n*g n+f k*b k n)
      (fun k=>(ih k).add ((a k).1.scale _)) (fun k n=>by
        have b1 : g n - g k = ((n:R)-(k:R))*b k n := (a k).2 n
        have := e k n
        grind only)

end Plain

/-- The closure properties needed for the rational span. -/
structure RationalSpace (H : Pt R→Prop) : Prop where
  add : ∀{x y : Pt R},H x→H y→H (x.1+y.1,x.2+y.2)
  sub : ∀{x y : Pt R},H x→H y→H (x.1-y.1,x.2-y.2)
  mult : ∀{a : R} {x : Pt R},ZI a→H x→H (a*x.1,a*x.2)
  divide : ∀{a : R} {x : Pt R},ZI a→a≠0→H (a*x.1,a*x.2)→H x

variable {f g : Nat→R}

theorem RationalSpace.next (s : RationalSpace H) (u : Large U)
    (live : U (fun n=>H (f n,g n))) (k : Nat) (h : H (f k,g k))
    (x y : Nat→R) (xf : ∀n,f n-f k=((n:R)-(k:R))*x n)
    (yg : ∀n,g n-g k=((n:R)-(k:R))*y n) :
    U (fun n=>H (x n,y n)) := by
  apply u.upward (u.both live (u.late (k+1)))
  rintro n ⟨l,v⟩
  have t : ((k+1:Nat):R)≤(n:R) := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le _ _ v
  rw [Erdos188.OrderFacts.rule_natCast_succ] at t
  apply s.divide (a:= (n:R)-(k:R)) ⟨n,k,rfl⟩ (by grind)
  change H (((n:R)-(k:R))*x n,((n:R)-(k:R))*y n)
  rw [←xf,←yg]
  exact s.sub l h

section Plain
omit [LinearOrder R] [IsStrictOrderedRing R]

theorem RationalSpace.back (s : RationalSpace H) (k n:Nat) (h : H (f k,g k))
    (x y : Nat→R) (xf : ∀n,f n-f k=((n:R)-(k:R))*x n)
    (yg : ∀n,g n-g k=((n:R)-(k:R))*y n) (p : H (x n,y n)) : H (f n,g n) := by
  have m := s.mult (a:=(n:R)-(k:R)) ⟨n,k,rfl⟩ p
  have r := s.add h m
  dsimp only at r
  rw [←xf,←yg,show f k+(f n-f k)=f n by grind,show g k+(g n-g k)=g n by grind] at r
  exact r

end Plain

theorem RationalSpace.vertical (s : RationalSpace H) (u : Large U)
    (t : Poly g) (x:R) (h : U (fun n=>H (x,g n))) : ∀n,H (x,g n) := by
  induction t generalizing x with
  | const c =>
    obtain ⟨_,v⟩ := u.inhabited h;exact fun _=>v
  | step d p e ih =>
    obtain ⟨k,v⟩ := u.inhabited h
    have b : ∀n:Nat,x-x=((n:R)-(k:R))*0 := fun n=>by grind
    have l := ih k 0 (s.next (f:=fun _=>x) u h k v (fun _=>0) (d k) b (e k))
    exact fun n=>s.back (f:=fun _=>x) k n v (fun _=>0) (d k) b (e k) (l n)

/-- Interpolation, without any roots-of-polynomials or matrix library. -/
theorem RationalSpace.interp (s : RationalSpace H) (u : Large U)
    (p : Poly f) (t : Poly g) (h : U (fun n=>H (f n,g n))) : ∀n,H (f n,g n) := by
  induction p generalizing g with
  | const c => exact s.vertical u t c h
  | step d p e ih =>
    obtain ⟨k,v⟩ := u.inhabited h
    obtain ⟨y,py,yg⟩ := t.split k
    have l := ih k py (s.next u h k v (d k) y (e k) yg)
    exact fun n=>s.back k n v (d k) y (e k) yg (l n)


section Plain
omit [LinearOrder R] [IsStrictOrderedRing R]

def zeta (R:Type) [Field R] (n:Nat) : R := (n:R)*((n:R)-1)

theorem zeta_int (n:Nat) : ZI (zeta R n) := by
  apply (ZI.nat n).mul
  refine ⟨n,1,?_⟩
  rw [Erdos188.OrderFacts.rule_natCast_one]

theorem zeta_poly : Poly (zeta R) :=
  Poly.index.mul (Poly.index.sub (.const 1))

theorem zeta_end {n:Nat} (h:n=0 ∨ n=1) : zeta R n=0 := by
  rcases h with rfl|rfl <;> simp only [zeta,Erdos188.OrderFacts.rule_natCast_zero,Erdos188.OrderFacts.rule_natCast_one] <;> grind

/-- Clear all possible denominators 1 + α n(n−1) at once, retaining
a fixed nonzero integer at the two interpolation points. -/
theorem clear_aux (α a : R) (L:List R) (p:R) (t b:Nat→R)
    (iL : ∀x∈L, ZI x) (zero : L.foldl (fun x y=>x*α+y) p=0)
    (pt : Poly t) (pb : Poly b) (it : ∀n,ZI (t n))
    (ii : ∀n,ZI ((1+α*zeta R n)*b n+p*t n))
    (ee : ∀n,n=0∨n=1→(1+α*zeta R n)*b n+p*t n=a) :
    ∃B:Nat→R, Poly B ∧ (∀n,ZI ((1+α*zeta R n)*B n)) ∧ (∀n,n=0∨n=1→B n=a) := by
  induction L generalizing p t b with
  | nil =>
    change p=0 at zero
    refine ⟨b,pb,fun n=>?_,fun n h=>?_⟩
    · rw [show (1+α*zeta R n)*b n=(1+α*zeta R n)*b n+p*t n by grind]
      exact ii _
    · have u := ee n h
      rw [zeta_end h] at u
      grind only
  | cons c l ih =>
    let u := fun n=> -(zeta R n * t n)
    let d := fun n=> b n + p*t n
    have h : ∀n, (1+α*zeta R n)*d n+(p*α+c)*u n=
        (1+α*zeta R n)*b n+p*t n+u n*c := by
      intro n;dsimp [u,d];grind only
    have iu : ∀n,ZI (u n) := fun n=>((zeta_int n).mul (it n)).neg
    refine ih (p*α+c) u d (fun x e=>iL x (List.mem_cons_of_mem _ e)) zero
      (zeta_poly.mul pt).neg (pb.add (pt.scale p)) iu (fun n=>?_) (fun n k=>?_)
    · rw [h]
      exact (ii n).add ((iu n).mul (iL _ List.mem_cons_self))
    · rw [h,ee n k]
      dsimp [u]
      rw [zeta_end k];grind only

def IntegralRelation (F:R→Prop) : Prop := ∀ x:R,F x→
  ∃(a:R)(L:List R),a≠0 ∧ (∀b∈a::L,∃m n:Nat,b=(m:R)-(n:R)) ∧
    L.foldl (fun s b=>s*x+b) a=0

theorem clear {α:R} (h : IntegralRelation F) (f : F α) :
    ∃ (a:R) (B:Nat→R),a≠0 ∧ ZI a ∧ Poly B ∧
      (∀n,ZI ((1+α*zeta R n)*B n)) ∧ (∀n,n=0∨n=1→B n=a) := by
  obtain ⟨a,L,nz,hL,ev⟩ := h α f
  have za : ZI a := hL a List.mem_cons_self
  obtain ⟨B,b,i,e⟩ := clear_aux α a L a (fun _=>1) (fun _=>0)
    (fun _ m=>hL _ (List.mem_cons_of_mem _ m)) ev (.const _) (.const _)
    (fun _=>⟨1,0,by rw [Erdos188.OrderFacts.rule_natCast_one,Erdos188.OrderFacts.rule_natCast_zero];grind⟩)
    (fun n=>by rw [show (1+α*zeta R n)*0+a*1=a by grind];exact za)
    (fun n _=>by grind)
  exact ⟨a,B,nz,za,b,i,e⟩

end Plain

end Cayley
end Erdos188.Radius

-- RadiusCayley.lean
namespace Erdos188.Radius
open Mixed Mixed.Coordinates Repair.Sample

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

namespace Cayley
open Orbit Ultra
variable {F : R → Prop} {H : Pt R → Prop} {U : (Nat→Prop)→Prop}


def slope (w:Turn F) : R := (1-w.val.1)+(1-w.val.1)
def chord (w:Turn F) (n:Nat) : Pt R := (1+(n:R)*(w.val.1-1),(n:R)*w.val.2)
def numerator (w:Turn F) (n:Nat) := cm (chord w n) (chord w n)
def denom (w:Turn F) (n:Nat) := 1+slope w*zeta R n
def dil (a:R) (x:Pt R) : Pt R := (a*x.1,a*x.2)

section Plain
omit [LinearOrder R] [IsStrictOrderedRing R]

theorem f_slope (B:Base F) (w:Turn F) : F (slope w) :=
  B.add (B.sub (fone B) w.property.1.1) (B.sub (fone B) w.property.1.1)
theorem f_chord (B:Base F) (w:Turn F) (n:Nat) : D F (chord w n) :=
  ⟨B.add (fone B) (B.mul (B.nat n) (B.sub w.property.1.1 (fone B))),
   B.mul (B.nat n) w.property.1.2⟩
theorem norm_chord (w:Turn F) (n:Nat) : norm2 (chord w n)=denom w n := by
  have k := w.property.2
  dsimp only [norm2] at k
  dsimp [chord,denom,norm2,slope,zeta];grind only
theorem norm_dil (a:R) (x:Pt R) : norm2 (dil a x)=a^2*norm2 x := by
  dsimp [dil,norm2];grind
theorem dil_cm (a:R) (x y:Pt R) : cm x (dil a y) = dil a (cm x y) := by
  apply Prod.ext <;> dsimp [dil,cm] <;> grind
theorem dil_twice (a b:R) (x:Pt R) : dil a (dil b x)=dil (a*b) x := by
  apply Prod.ext <;> dsimp [dil] <;> grind

end Plain

theorem denom_pos (w:Turn F) (n:Nat) : 0<denom w n := by
  have h := w.property.2
  dsimp [norm2] at h
  have t := Erdos188.OrderFacts.rule_sq_nonneg (a:=w.val.1-1)
  have b := Erdos188.OrderFacts.rule_sq_nonneg (a:=w.val.2)
  have p : 0≤slope w := by unfold slope;grind
  have u : 0≤zeta R n := by
    by_cases q:n=0
    · rw [zeta_end (.inl q)]
    have e : ((1:Nat):R)≤(n:R) := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le _ _ (by omega)
    rw [Erdos188.OrderFacts.rule_natCast_one] at e
    exact Erdos188.OrderFacts.rule_mul_nonneg (by grind) (by grind)
  have := Erdos188.OrderFacts.rule_mul_nonneg p u
  unfold denom;grind

theorem nonzero_denom (w:Turn F) (n:Nat) : denom w n≠0 := by
  have := denom_pos w n; grind only

def arc (B:Base F) (w:Turn F) (n:Nat) : Turn F :=
  ⟨dil ((denom w n)⁻¹) (numerator w n),by
    let x : Plane F := ⟨chord w n,f_chord B w n⟩
    have nz : denom w n≠0 := nonzero_denom w n
    have a : F (denom w n) := by rw [←norm_chord];exact fnorm B x
    have d : D F (numerator w n) := (prod B x x).property
    refine ⟨⟨B.mul (B.inv a nz) d.1,B.mul (B.inv a nz) d.2⟩,?_⟩
    unfold numerator
    rw [norm_dil,cm_dist,norm_chord]
    have e := Erdos188.OrderFacts.rule_inv_mul_cancel nz
    grind only⟩

theorem arc_zero (B:Base F) (w:Turn F) : arc B w 0=unit B := by
  have e : denom w 0=1 := by unfold denom;rw [zeta_end (.inl rfl)];grind
  have j : chord w 0=(1,0) := by
    apply Prod.ext <;> dsimp [chord] <;> rw [Erdos188.OrderFacts.rule_natCast_zero] <;> grind
  apply Subtype.ext
  change dil _ (numerator w 0)=_
  unfold numerator;rw [e,j]
  apply Prod.ext <;> dsimp [dil,cm,unit] <;> grind

theorem arc_one (B:Base F) (w:Turn F) : arc B w 1=mulT B w w := by
  have e : denom w 1=1 := by unfold denom;rw [zeta_end (.inr rfl)];grind
  have j : chord w 1=w.val := by
    apply Prod.ext <;> dsimp [chord] <;> rw [Erdos188.OrderFacts.rule_natCast_one] <;> grind
  apply Subtype.ext
  change dil _ (numerator w 1)=_
  unfold numerator;rw [e,j]
  apply Prod.ext <;> dsimp [dil,mulT] <;> grind

theorem lift_arc (B:Base F) (u w:Turn F) (n:Nat) (a:R) :
    dil (denom w n*a) (mulT B u (arc B w n)).val =
    dil a (cm u.val (numerator w n)) := by
  change dil _ (cm _ (dil ((denom w n)⁻¹) _))=_
  rw [dil_cm,dil_twice]
  have h := Erdos188.OrderFacts.rule_mul_inv_cancel (nonzero_denom w n)
  rw [show denom w n*a*(denom w n)⁻¹=a by grind only]

section Plain
omit [LinearOrder R] [IsStrictOrderedRing R]

def Curve (f:Nat→Pt R) : Prop := Poly (fun n=>(f n).1) ∧ Poly (fun n=>(f n).2)

theorem Curve.cm_mul {f g:Nat→Pt R} (a:Curve f) (b:Curve g) :
    Curve (fun n=>cm (f n) (g n)) :=
  ⟨(a.1.mul b.1).sub (a.2.mul b.2),(a.1.mul b.2).add (a.2.mul b.1)⟩
theorem Curve.scale {f:Nat→Pt R} {b:Nat→R} (a:Curve f) (p:Poly b) :
    Curve (fun n=>dil (b n) (f n)) := ⟨p.mul a.1,p.mul a.2⟩

theorem curve_chord (w : Turn F) : Curve (chord w) :=
  ⟨(Poly.index.mul (.const _)).add_const _,Poly.index.mul (.const _)⟩

end Plain

theorem RationalSpace.arc_end (s : RationalSpace H) (ul:Large U)
    (B : Base F) (h : IntegralRelation F) (u w:Turn F)
    (live : U (fun n=>H (mulT B u (arc B w n)).val)) :
    H u.val ∧ H (mulT B u (mulT B w w)).val := by
  obtain ⟨a,b,nz,za,pb,zi,eb⟩ := clear h (f_slope B w)
  let d : Nat→Pt R := fun n=>dil (b n) (cm u.val (numerator w n))
  have c : Curve (fun _ : Nat=>u.val) := ⟨.const _,.const _⟩
  have t : Curve d := (c.cm_mul ((curve_chord w).cm_mul (curve_chord w))).scale pb
  have l : U (fun n=>H ((d n).1,(d n).2)) := by
    apply ul.upward live
    intro n r
    have z : H (dil (denom w n*b n) (mulT B u (arc B w n)).val) :=
      s.mult (zi n) r
    rw [lift_arc] at z
    exact z
  have q : ∀n,n=0∨n=1→H (mulT B u (arc B w n)).val := by
    intro n e
    apply s.divide za nz
    have z : H (d n) := s.interp ul t.1 t.2 l n
    have w1 : denom w n*b n=a := by
      unfold denom;rw [eb n e,zeta_end e];grind only
    unfold d at z
    rw [←lift_arc B,w1] at z
    exact z
  have l0 := q 0 (.inl rfl)
  have l1 := q 1 (.inr rfl)
  rw [arc_zero,Orbit.mul_comm,Orbit.mul_one] at l0
  rw [arc_one] at l1
  exact ⟨l0,l1⟩

/-- A finite union of rotates of rational subspaces covering the unit
circle also covers any prescribed finite list by a single rotate. -/
theorem RationalSpace.transport (s : RationalSpace H) (ul:Large U)
    (B : Base F) (sq:Roots F) (h : IntegralRelation F) (Q:List (Turn F))
    (cover : ∀u:Turn F,∃q∈Q,H (mulT B q u).val) (L:List (Turn F)) (u:Turn F) :
    ∃q∈Q,H (mulT B q u).val ∧ ∀t∈L,H (mulT B (mulT B q u) t).val := by
  induction L generalizing u with
  | nil =>
    obtain ⟨q,m,l⟩ := cover u;exact ⟨q,m,l,fun _ e=>by cases e⟩
  | cons v L ih =>
    obtain ⟨w,hw⟩ := root_turn B sq v
    let u' := fun n=>mulT B u (arc B w n)
    let f := fun n (q:Turn F)=>H (mulT B q (u' n)).val ∧
        ∀t∈L,H (mulT B (mulT B q (u' n)) t).val
    obtain ⟨q,m,live⟩ := ul.finite Q f (ul.upward ul.all (fun n _=>ih (u' n)))
    have d := s.arc_end ul B h (mulT B q u) w (ul.upward live (by
      intro n l
      rw [Orbit.mul_assoc];exact l.1))
    rw [hw] at d
    refine ⟨q,m,d.1,?_⟩
    intro t p
    rcases List.mem_cons.mp p with rfl|p
    · exact d.2
    apply (s.arc_end ul B h (mulT B (mulT B q u) t) w ?_).1
    apply ul.upward live
    intro n l
    rw [Orbit.mul_assoc,Orbit.mul_comm B t,←Orbit.mul_assoc,Orbit.mul_assoc B q u]
    exact l.2 t p

theorem RationalSpace.axes (s:RationalSpace H) (ul:Large U)
    (B : Base F) (sq:Roots F) (h : IntegralRelation F) (Q:List (Turn F))
    (cover : ∀u:Turn F,∃q∈Q,H (mulT B q u).val) :
    H (1,0) ∧ H (0,1) := by
  let i : Turn F := ⟨(0,1),⟨fzero B,fone B⟩,by dsimp [norm2];grind⟩
  let L := Q.map (mirror B) ++ Q.map (fun q=>mulT B (mirror B q) i)
  obtain ⟨q,m,_,r⟩ := s.transport ul B sq h Q cover L (unit B)
  have x := r (mirror B q) (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨q,m,rfl⟩)))
  have y := r (mulT B (mirror B q) i)
    (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨q,m,rfl⟩)))
  rw [Orbit.mul_comm B q (unit B),Orbit.mul_one,Orbit.mul_mirror] at x
  rw [Orbit.mul_comm B q (unit B),Orbit.mul_one,←Orbit.mul_assoc,Orbit.mul_mirror,
    Orbit.mul_one] at y
  exact ⟨x,y⟩

end Cayley
end Erdos188.Radius

-- RadiusBias.lean
namespace Erdos188.Radius
open Mixed Mixed.Coordinates Repair.Sample.Smooth Repair.Sample

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {G I J : Type} {a b c s t ε : R}

namespace Cayley
variable {F : R→Prop}

/-- A small prescribed horizontal projection and a uniformly large
negative projection for the quarter-turn, realized on the same orbit. -/
theorem bias (B : Base F) (sq : Orbit.Roots F) {r z:R} (fr:F r) (rp:0<r)
    (fz:F z) (zp:0≤z) (zr:z<r) (A:Nat) (ap:0<A) :
    ∃ v : Turn F,(A:R)*(2*r*(cm (1,0) v.val).1)=z ∧ 2*r*(cm (0,1) v.val).1 ≤ -r := by
  have ai := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le (R:=R) 1 A ap
  rw [Erdos188.OrderFacts.rule_natCast_one] at ai
  let c := (A:R)*(2*r)
  have cp : 0<c := Erdos188.OrderFacts.rule_mul_pos (by grind) (by grind)
  have c1 : 2*r≤c := by
    have := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_right ai (show 0≤2*r by grind)
    unfold c;grind
  have cf : F c := by
    have f2 : F 2 := by rw [show (2:R)=1+1 by grind];exact B.add (Orbit.fone B) (Orbit.fone B)
    exact B.mul (B.nat A) (B.mul f2 fr)
  let x := z*c⁻¹
  have fx : F x := B.mul fz (B.inv cf (by grind))
  have ex : c*x=z := by unfold x;grind
  have px : 0≤x := Erdos188.OrderFacts.rule_mul_nonneg zp (Std.le_of_lt (Erdos188.OrderFacts.rule_inv_pos_iff.mpr cp))
  have ux : x<1/2 := by
    apply Std.not_le.mp;intro b
    have := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left b (Std.le_of_lt cp)
    grind only
  have sx : x*x≤1/4 := by
    have := Erdos188.OrderFacts.rule_mul_pos (show 0<1/2-x by grind) (show 0<1/2+x by grind)
    grind
  obtain ⟨y,fy,yp,e⟩ := sq (1-x*x) (B.sub (Orbit.fone B) (B.mul fx fx)) (by grind)
  have hy : 1/2≤y := by
    apply Std.not_lt.mp;intro b
    have := Erdos188.OrderFacts.rule_mul_pos (show 0<1/2-y by grind) (show 0<1/2+y by grind)
    grind
  have m := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left hy (Std.le_of_lt rp)
  have u : norm2 (x,y)=1 := by dsimp [norm2];grind
  refine ⟨⟨(x,y),⟨fx,fy⟩,u⟩,?_⟩
  dsimp [cm]
  unfold c at ex
  grind only
end Cayley
end Erdos188.Radius

-- RadiusWords.lean
namespace Erdos188.Radius.Cayley
open Mixed Mixed.Coordinates Repair.Sample

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {F g : R → Prop} {x y z : R} {k l : Nat}

def Signed (F g : R → Prop) (x : R) :=
  F x ∧ ((0≤x ∧ g x) ∨ (x≤0 ∧ g (-x)))

def Word (F g : R → Prop) (k : Nat) (y : R) :=
  ∃ L : List R, L.length≤k ∧ total L id=y ∧ ∀ x∈L, Signed F g x

theorem Signed.neg (u : Signed F g x) (B : Base F) : Signed F g (-x) := by
  have f0 : F 0 := by simpa only [Erdos188.OrderFacts.rule_natCast_zero] using B.nat 0
  refine ⟨?_,?_⟩
  · have h := B.sub f0 u.1
    simpa only [show (0:R)-x= -x by grind] using h
  · rcases u.2 with ⟨h,hg⟩ | ⟨h,hg⟩
    · right
      exact ⟨by grind,by simpa only [show -(-x)=x by grind] using hg⟩
    · exact .inl ⟨by grind,hg⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem total_app (L T : List R) :
    total (L++T) id = total L id + total T id := by
  induction L with
  | nil => simp only [List.nil_append,total]; grind
  | cons a L ih => simp only [List.cons_append,total,id_eq,ih]; grind

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem total_neg (L : List R) :
    total (L.map (fun x => -x)) id = -total L id := by
  induction L with
  | nil => simp only [List.map_nil,total]; grind
  | cons a L ih => simp only [List.map_cons,total,id_eq,ih]; grind

namespace Word
omit [IsStrictOrderedRing R] in
theorem zero (F g : R → Prop) : Word F g 0 0 :=
  ⟨[],Nat.le_refl 0,rfl,fun _ h => (List.not_mem_nil h).elim⟩

omit [IsStrictOrderedRing R] in
theorem one (u : Signed F g x) : Word F g 1 x := by
  refine ⟨[x],by simp,?_ ,?_⟩
  · simp only [total,id_eq]; grind
  · intro j hj
    rcases List.mem_singleton.mp hj with rfl
    exact u

omit [IsStrictOrderedRing R] in
theorem le (u : Word F g k x) (h : k≤l) : Word F g l x := by
  obtain ⟨L,hL,r,s⟩ := u
  exact ⟨L,Nat.le_trans hL h,r,s⟩

omit [IsStrictOrderedRing R] in
theorem add (u : Word F g k x) (v : Word F g l y) : Word F g (k+l) (x+y) := by
  obtain ⟨L,hL,s,h⟩ := u
  obtain ⟨T,hT,t,i⟩ := v
  refine ⟨L++T,?_,?_ ,?_⟩
  · simpa only [List.length_append] using Nat.add_le_add hL hT
  · rw [total_app,s,t]
  · intro j hj
    rcases List.mem_append.mp hj with hj|hj
    · exact h j hj
    · exact i j hj

theorem neg (u : Word F g k x) (B : Base F) : Word F g k (-x) := by
  obtain ⟨L,hL,s,h⟩ := u
  refine ⟨L.map (fun j => -j),?_,?_ ,?_⟩
  · simpa only [List.length_map] using hL
  · rw [total_neg,s]
  · intro j hj
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
    exact (h b hb).neg B

omit [IsStrictOrderedRing R] in
theorem mult (u : Word F g k x) (a : Nat) : Word F g (a*k) ((a:R)*x) := by
  induction a with
  | zero => simpa only [Nat.zero_mul,Erdos188.OrderFacts.rule_natCast_zero,Erdos188.OrderFacts.rule_zero_mul] using zero F g
  | succ a ih =>
    simpa only [Nat.succ_mul, Erdos188.OrderFacts.rule_natCast_succ, Erdos188.OrderFacts.rule_right_distrib, Erdos188.OrderFacts.rule_one_mul]
      using ih.add u
end Word

private theorem Signed.magnitude (B : Base F) (h : Signed F g x) :
    ∃ a : R, 0≤a ∧ F a ∧ g a ∧ -a≤x ∧ x≤a := by
  rcases h.2 with ⟨hx,hg⟩ | ⟨hx,hg⟩
  · exact ⟨x,hx,h.1,hg,by grind,Std.le_refl _⟩
  · exact ⟨-x,by grind,(h.neg B).1,hg,by grind,by grind⟩

/-- Cap all word entries by the magnitude of one input (or zero for the empty word). -/
private theorem word_cap (B : Base F) (T : List R) (h : ∀ x∈T,Signed F g x) :
    ∃ p : R, 0≤p ∧ ((F p ∧ g p) ∨ p=0) ∧ ∀ x∈T,-p≤x ∧ x≤p := by
  induction T with
  | nil => exact ⟨0,Std.le_refl _,.inr rfl,fun _ h => (List.not_mem_nil h).elim⟩
  | cons a T ih =>
    obtain ⟨p,p0,pp,hp⟩ := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    obtain ⟨q,q0,fq,gq,ql,qu⟩ := (h a List.mem_cons_self).magnitude B
    by_cases hqp : q≤p
    · refine ⟨p,p0,pp,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact ⟨by grind,by grind⟩
      · exact hp b hb
    · refine ⟨q,q0,.inl ⟨fq,gq⟩,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨ql,qu⟩
      · have h' := hp b hb
        exact ⟨by grind,by grind⟩

private theorem lower_total (T : List R) (h : ∀ x∈T,-z≤x) :
    -(T.length:R)*z ≤ total T id := by
  induction T with
  | nil => simp only [List.length_nil,Erdos188.OrderFacts.rule_natCast_zero,total]; grind
  | cons a T ih =>
    have h₁ := h a List.mem_cons_self
    have h₂ := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    simp only [List.length_cons,Erdos188.OrderFacts.rule_natCast_succ,total,id_eq]
    grind

theorem join (B : Base F) (u : Word F g k z) (v : Word F g l y)
    (nz : 0≤z) (far : y < -(l:R)*z) :
    ∃ (p : R) (L : List R), F p ∧ z<p ∧ g p ∧ L.length≤k ∧ total L id=z ∧
      ∀ x∈L,F x ∧ -p≤x ∧ x≤p ∧ ((0≤x ∧ g x) ∨ (x≤0 ∧ g (-x))) := by
  obtain ⟨L,hL,eL,aL⟩ := u
  obtain ⟨T,hT,eT,aT⟩ := v
  obtain ⟨p,_,gp,cap⟩ := word_cap B (L++T) (fun x h =>
    (List.mem_append.mp h).elim (aL x) (aT x))
  have zp : z<p := by
    apply Classical.byContradiction
    intro nf
    have h : ∀ x∈T, -z≤x := by
      intro x hx
      have h' := (cap x (List.mem_append_right L hx)).1
      grind
    have ht := lower_total T h
    rw [eT] at ht
    have h' := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le (R:=R) T.length l hT
    have h'' := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_right h' nz
    grind
  have fp : F p ∧ g p := gp.resolve_right (by grind)
  refine ⟨p,L,fp.1,zp,fp.2,hL,eL,?_⟩
  intro x hx
  exact ⟨(aL x hx).1,(cap x (List.mem_append_left T hx)).1,
    (cap x (List.mem_append_left T hx)).2,(aL x hx).2⟩

end Erdos188.Radius.Cayley

-- RadiusNoEight.lean
namespace Erdos188.Radius
open Mixed Mixed.Coordinates Repair.Sample

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

namespace Cayley
open Orbit Ultra
variable {F : R → Prop} {H : Pt R → Prop} {U : (Nat→Prop)→Prop}


theorem scale_exists (n:Nat) :
    ∃A:Nat,0<A ∧ ∀k:Nat,k≤n→0<k→∃m≤A,A=k*m := by
  induction n with
  | zero => exact ⟨1,by decide,fun k h p=>by omega⟩
  | succ n ih =>
    obtain ⟨A,a,s⟩ := ih
    refine ⟨(n+1)*A,Nat.mul_pos (by omega) a,?_⟩
    intro k h p
    by_cases e:k=n+1
    · exact ⟨A,by rw [Nat.succ_mul];omega,by rw [e]⟩
    obtain ⟨m,l,g⟩ := s k (by omega) p
    exact ⟨(n+1)*m,Nat.mul_le_mul_left _ l,by rw [g,Nat.mul_left_comm]⟩

variable {g : R→Prop} {r : R} {V:Nat→Turn F}
def project (r:R) (V:Nat→Turn F) (n:Nat) (x:Pt R) := 2*r*(cm x (V n).val).1

section Plain
omit [LinearOrder R] [IsStrictOrderedRing R]

theorem project_scale (r:R) (V:Nat→Turn F) (n:Nat) (x:Pt R) (a:R) :
    project r V n (a*x.1,a*x.2)=a*project r V n x := by
  dsimp [project,cm];grind
theorem project_add (r:R) (V:Nat→Turn F) (n:Nat) (x y:Pt R) :
    project r V n (x.1+y.1,x.2+y.2)=project r V n x+project r V n y := by
  dsimp [project,cm];grind

theorem zi_split {a:R} (i:ZI a) (nz:a≠0) :
    ∃m:Nat,0<m ∧ (a=(m:R) ∨ a= -(m:R)) := by
  obtain ⟨b,c,h⟩ := i
  rcases Nat.lt_trichotomy b c with l|l|l
  · refine ⟨c-b,by omega,.inr ?_⟩
    have e : (c:R)=(b:R)+((c-b:Nat):R) := by rw [←Erdos188.OrderFacts.rule_natCast_add,show b+(c-b)=c by omega]
    grind only
  · subst c;grind only
  · refine ⟨b-c,by omega,.inl ?_⟩
    have e : (b:R)=(c:R)+((b-c:Nat):R) := by rw [←Erdos188.OrderFacts.rule_natCast_add,show c+(b-c)=b by omega]
    grind only
end Plain

/-- Reachability with an integer denominator and word length bounded
independently of the sample index on an ultrafilter-large set. -/
def Reach (F g:R→Prop) (U:(Nat→Prop)→Prop) (r:R) (V:Nat→Turn F) (x:Pt R) :=
  ∃a k:Nat, 0<a ∧ U (fun n=>Word F g k ((a:R)*project r V n x))

theorem reach_space (u:Large U) (B:Base F) (g:R→Prop) (r:R) (V:Nat→Turn F) :
    RationalSpace (Reach F g U r V) := by
  have sum {x y:Pt R} (hx:Reach F g U r V x) (hy:Reach F g U r V y) :
      Reach F g U r V (x.1+y.1,x.2+y.2) := by
    obtain ⟨a,k,p,h⟩ := hx
    obtain ⟨b,l,t,d⟩ := hy
    refine ⟨a*b,b*k+a*l,Nat.mul_pos p t,u.upward (u.both h d) ?_⟩
    rintro n ⟨e,f⟩
    have w := (e.mult b).add (f.mult a)
    rw [Erdos188.OrderFacts.rule_natCast_mul,project_add,
      show (a:R)*b*(project r V n x+project r V n y)=
        (b:R)*((a:R)*project r V n x)+(a:R)*((b:R)*project r V n y) by grind only]
    exact w
  have mult {a:R} {x:Pt R} (za:ZI a) (hx:Reach F g U r V x) :
      Reach F g U r V (a*x.1,a*x.2) := by
    obtain ⟨m,l,j⟩ := za
    obtain ⟨b,k,p,h⟩ := hx
    refine ⟨b,m*k+l*k,p,u.upward h ?_⟩
    intro n e
    have w := (e.mult m).add ((e.mult l).neg B)
    rw [project_scale,j,
      show (b:R)*(((m:R)-l)*project r V n x)=
        (m:R)*((b:R)*project r V n x)+ -((l:R)*((b:R)*project r V n x)) by grind only]
    exact w
  refine ⟨fun {_ _}=>sum,?_,fun {_ _}=>mult,?_⟩
  · intro x y hx hy
    have e : ZI (-1:R) := by rw [←Erdos188.OrderFacts.rule_natCast_one (α:=R)];exact (ZI.nat _).neg
    have t := sum hx (mult e hy)
    dsimp only at t
    rw [show x.1+(-1)*y.1=x.1-y.1 by grind only,show x.2+(-1)*y.2=x.2-y.2 by grind only] at t
    exact t
  · rintro a x z e ⟨b,k,p,h⟩
    obtain ⟨m,r0,q⟩ := zi_split z e
    refine ⟨b*m,k,Nat.mul_pos p r0,u.upward h ?_⟩
    intro n w
    rw [project_scale] at w
    rw [Erdos188.OrderFacts.rule_natCast_mul,show (b:R)*m*project r V n x=b*((m:R)*project r V n x) by grind only]
    rcases q with q|q
    · rw [q] at w;exact w
    · have l := w.neg B
      rw [q,show -((b:R)*((-(m:R))*project r V n x))=(b:R)*((m:R)*project r V n x) by grind only] at l
      exact l

theorem reach_cover (u:Large U) (B:Base F) (fr:F r) (V:Nat→Turn F)
    (Q:List (Turn F))
    (cover : ∀v:Turn F,∃q∈Q,∀x:R,F x→0≤x→x^2=(2*r*(cm q.val v.val).1)^2→g x)
    (w:Turn F) :
    ∃q∈Q,Reach F g U r V (mulT B q w).val := by
  let t := fun n (q:Turn F)=>Signed F g (project r V n (mulT B q w).val)
  have h : ∀n, ∃q∈Q,t n q := by
    intro n
    obtain ⟨q,m,e⟩ := cover (mulT B w (V n))
    change ∀x:R,F x→0≤x→x^2=(2*r*(mulT B q (mulT B w (V n))).val.1)^2→g x at e
    rw [←Orbit.mul_assoc] at e
    let y := project r V n (mulT B q w).val
    change ∀x:R,F x→0≤x→x^2=y^2→g x at e
    have f2 : F 2 := (show (1:R)+1=2 by grind only) ▸ B.add (fone B) (fone B)
    have fy : F y := B.mul (B.mul f2 fr) (mulT B (mulT B q w) (V n)).property.1.1
    refine ⟨q,m,fy,?_⟩
    rcases (show 0≤y ∨ y≤0 from Std.le_total) with p|p
    · exact .inl ⟨p,e y fy p rfl⟩
    · exact .inr ⟨p,e (-y) (fneg B fy) (by grind only) (by grind only)⟩
  obtain ⟨q,m,p⟩ := u.finite Q t (u.upward u.all (fun n _=>h n))
  refine ⟨q,m,1,1,by decide,u.upward p ?_⟩
  intro n e
  rw [Erdos188.OrderFacts.rule_natCast_one,Erdos188.OrderFacts.rule_one_mul]
  exact Word.one e

def Witness (F g:R→Prop) (M:Nat) (z:R) : Prop :=
  ∃ (p:R) (L:List R),F p ∧ z<p ∧ g p ∧ L.length≤M ∧ total L id=z ∧
    ∀ x∈L,F x ∧ -p≤x ∧ x≤p ∧ ((0≤x ∧ g x) ∨ (x≤0 ∧ g (-x)))

structure Failure (F g:R→Prop) (r:R) (n:Nat) (A:Nat) (z:R) (v:Turn F) : Prop where
  common : ∀k:Nat,k≤n→0<k→∃m≤A,A=k*m
  nonneg : 0≤z
  tiny : (n:R)*z<r
  hori : (A:R)*(2*r*(cm (1,0) v.val).1)=z
  vert : 2*r*(cm (0,1) v.val).1 ≤ -r
  bad : ¬Witness F g (n*A) z

theorem failures (B:Base F) (sq:Roots F) (fr:F r) (rp:0<r)
    (miss : ¬∃(M:Nat)(ρ:R),0<ρ ∧ ∀z:R,F z→0≤z→z<ρ→Witness F g M z) (n:Nat) :
    ∃(A:Nat)(z:R)(v:Turn F),Failure F g r n A z v := by
  obtain ⟨A,p,m⟩ := scale_exists n
  let c := (n:R)+1
  have nn : 0≤(n:R) := Erdos188.OrderFacts.rule_natCast_nonneg
  have cp : 0<c := by unfold c;grind only
  have ip := Erdos188.OrderFacts.rule_inv_pos_iff.mpr cp
  have e := Erdos188.OrderFacts.rule_mul_inv_cancel (show c≠0 by grind only)
  apply Classical.byContradiction
  intro no
  apply miss
  refine ⟨n*A,r*c⁻¹,Erdos188.OrderFacts.rule_mul_pos rp ip,?_⟩
  intro z f pz h
  have y := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_left h cp
  have q : c*z<r := by
    rw [show c*(r*c⁻¹)=r by grind only] at y;exact y
  have t := Erdos188.OrderFacts.rule_mul_nonneg nn pz
  dsimp [c] at q
  have zr : z<r := by grind only
  have nr : (n:R)*z<r := by grind only
  obtain ⟨v,x,y⟩ := bias B sq fr rp f pz zr A p
  exact Classical.byContradiction (fun b=>no ⟨A,z,v,m,pz,nr,x,y,b⟩)

theorem Failure.elim {A n a b k l:Nat} {z:R} {v:Turn F}
    (d:Failure F g r n A z v) (B:Base F) (rp:0<r)
    (pa:0<a) (pb:0<b) (an:a≤n) (kn:k≤n) (ln:l≤n)
    (hor:Word F g k ((a:R)*(2*r*(cm (1,0) v.val).1)))
    (ver:Word F g l ((b:R)*(2*r*(cm (0,1) v.val).1))) : False := by
  obtain ⟨m,t,e⟩ := d.common a an pa
  have w := hor.mult m
  rw [show (m:R)*((a:R)*(2*r*(cm (1,0) v.val).1))=z by
    have v1 := d.hori
    rw [e,Erdos188.OrderFacts.rule_natCast_mul] at v1
    grind only] at w
  have j : m*k≤n*A := by rw [Nat.mul_comm];exact Nat.mul_le_mul kn t
  apply d.bad
  apply Cayley.join B (w.le j) ver d.nonneg
  have nb := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le (R:=R) 1 b pb
  rw [Erdos188.OrderFacts.rule_natCast_one] at nb
  have cap := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left d.vert (show 0≤(b:R) by grind only)
  have m1 := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_right nb (Std.le_of_lt rp)
  have m2 := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_right
    (Erdos188.OrderFacts.rule_natCast_le_natCast_of_le (R:=R) _ _ ln) d.nonneg
  have m3 := d.tiny
  grind only

/-- Uniform length follows by applying the divided-difference argument
to the rational space of uniformly bounded signed words. -/
theorem span (B:Base F) (sq:Roots F) (alg:IntegralRelation F) : Span F := by
  intro Q r g fr rp cover
  change ∃(M:Nat)(ρ:R),0<ρ ∧ ∀z:R,F z→0≤z→z<ρ→Witness F g M z
  apply Classical.byContradiction
  intro miss
  have h := failures B sq fr rp miss
  let A := fun n=>Classical.choose (h n)
  have f : ∀n, ∃ z v, Failure F g r n (A n) z v := fun n=>Classical.choose_spec (h n)
  let z := fun n=>Classical.choose (f n)
  have d : ∀n, ∃ v, Failure F g r n (A n) (z n) v := fun n=>Classical.choose_spec (f n)
  let V := fun n=>Classical.choose (d n)
  have data : ∀n, Failure F g r n (A n) (z n) (V n) := fun n=>Classical.choose_spec (d n)
  obtain ⟨U,u⟩ := large
  obtain ⟨⟨a,k,pa,x⟩,⟨b,l,pb,y⟩⟩ :=
    (reach_space u B g r V).axes u B sq alg Q (reach_cover u B fr V Q cover)
  obtain ⟨n,⟨xn,yn⟩,bound⟩ := u.inhabited (u.both (u.both x y) (u.late (a+k+l)))
  exact (data n).elim B rp pa pb (by omega) (by omega) (by omega) xn yn

end Cayley

theorem constructible_span (S:Root R) : Span (Construct.field S) :=
  Cayley.span (Construct.base S) (Construct.roots S) (Construct.horner S)

/-- No full-plane coloring, with no regularity hypothesis, can forbid a red
unit pair while also hitting all unit-step progressions of length eight. -/
theorem no_eight {P:Type} (chart:Prelim.Chart P R) (complete:Complete R) :
    ¬Prelim.FrozenAtEight chart :=
  Orbit.refute_constructible chart complete constructible_span

end Erdos188.Radius
