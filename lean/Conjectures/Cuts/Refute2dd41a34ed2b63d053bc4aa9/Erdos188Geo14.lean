import Conjectures.Cuts.Refute2dd41a34ed2b63d053bc4aa9.Erdos188Geo13

/-!
Erdős 188: stationary correlation of an arbitrary countercoloring.
The mean is constructed from commuting translations and rotations,
and neither countable additivity nor measurable samples are used.
The only analytical assumption in Station.refute is Regularity base,
an off-diagonal statement about radial positive definite kernels.
-/

-- RadiusBase.lean (remaining abbreviations after P188TwoLimits)
namespace Erdos188.Radius
open Mixed.Coordinates
abbrev Plane {R : Type} (F : R→Prop) := {x : Pt R // D F x}
abbrev Turn {R : Type} [Field R] (F : R→Prop) := {x : Pt R // K F x}
end Erdos188.Radius

-- RadiusUltra.lean
namespace Erdos188.Radius
open Mixed Mixed.Coordinates Repair.Sample.Smooth Repair.Sample

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {G I J : Type} {a b c s t ε : R}


namespace Ultra

structure Proper (U : (I→Prop)→Prop) : Prop where
  all : U (fun _=>True)
  inhabited : ∀ {p}, U p→∃ i,p i
  upward : ∀ {p q},U p→(∀ i,p i→q i)→U q
  both : ∀ {p q},U p→U q→U (fun i=>p i ∧ q i)

structure Prime (U : (I→Prop)→Prop)  : Prop extends Proper U where
  split : ∀ p,U p ∨ U (fun i=>¬p i)

theorem extend {V : (I→Prop)→Prop} (h : Proper V) :
    ∃ U, Prime U ∧ ∀ p,V p→U p := by
  have chain : ∀ A : ((I→Prop)→Prop)→Prop,(∃ F,A F)→
      (∀ F,A F→Proper F)→
      (∀ F H,A F→A H→(∀ p,F p→H p)∨(∀ p,H p→F p))→
      Proper (fun p=>∃ F,A F∧F p) := by
    rintro A ⟨B,hB⟩ good compare
    refine ⟨⟨B,hB,(good _ hB).all⟩,?_,?_,?_⟩
    · rintro p ⟨F,f,k⟩;exact (good F f).inhabited k
    · rintro p q ⟨F,f,k⟩ j;exact ⟨F,f,(good F f).upward k j⟩
    · rintro p q ⟨F,f,k⟩ ⟨H,a,l⟩
      rcases compare _ _ f a with u|u
      · exact ⟨H,a,(good H a).both (u _ k) l⟩
      · exact ⟨F,f,(good F f).both k (u _ l)⟩
  obtain ⟨U,g,up,m⟩ := Repair.maximal Proper V h chain
  refine ⟨U,⟨g,?_⟩,up⟩
  intro p
  by_cases neg : U (fun i=>¬p i)
  · exact Or.inr neg
  let F : (I→Prop)→Prop := fun q=>U (fun i=>p i→q i)
  have z : Proper F := by
    refine ⟨g.upward g.all (fun _ _ _=>trivial),?_,?_,?_⟩
    · intro q k
      apply Classical.byContradiction
      intro no
      exact neg (g.upward k fun i l hp => no ⟨i,l hp⟩)
    · intro q r b d; exact g.upward b fun i l hp=>d i (l hp)
    · intro q r b d; exact g.upward (g.both b d) fun _ l hp=>⟨l.1 hp,l.2 hp⟩
  exact Or.inl (m F z (fun _ k=>g.upward k (fun _ l _=>l)) _ (g.upward g.all (fun _ _ h=>h)))

def Along (U : (I→Prop)→Prop) (f : I→R) (x : R) :=
  ∀ ε:R,0<ε → U (fun i=>Within ε x (f i))

variable {U : (I→Prop)→Prop} {f g : I→R}

theorem Prime.const (u : Prime U) (a : R) : Along U (fun _=>a) a :=
  fun ε p=>u.upward u.all (fun _ _=>by unfold Within;grind)

theorem Along.unique (u : Prime U) (k : Along U f a) (g : Along U f b) : a=b := by
  have aux {c d : R} (x : Along U f c) (y : Along U f d) : c≤d := by
    apply Std.not_lt.mp
    intro bad
    obtain ⟨i,l,r⟩ := u.inhabited (u.both (x ((c-d)/2) (by grind)) (y ((c-d)/2) (by grind)))
    unfold Within at l r;grind
  exact Std.le_antisymm (aux k g) (aux g k)

theorem Prime.along (u : Prime U) (complete : Complete R) (h : Bounded f) :
    ∃ a, Along U f a := by
  obtain ⟨B,b⟩ := h
  let P (t : R) := U (fun i=>t≤f i)
  have initial : P (-B) := u.upward u.all fun i _=>(b i).1
  have cap (t) (p : P t) : t≤B := by
    obtain ⟨i,w⟩ := u.inhabited p
    exact Std.le_trans w (b i).2
  obtain ⟨x,up,approx⟩ := complete P ⟨_,initial⟩ ⟨B,cap⟩
  refine ⟨x,?_⟩
  intro ε ep
  obtain ⟨y,l,t⟩ := approx (x-ε) (by grind)
  have no : ¬P (x+ε) := by intro p;have := up _ p;grind
  have right := (u.split (fun i=>x+ε≤f i)).resolve_left no
  exact u.upward (u.both l right) fun i v=>by
    have k : y≤f i := v.1
    have j : ¬ x+ε≤f i := v.2
    unfold Within;grind

theorem Along.mono (u : Prime U) (h : Along U f a) (k : Along U g b)
    (cmp : U (fun i=>f i≤g i)) : a≤b := by
  apply Std.not_lt.mp
  intro bad
  obtain ⟨i,⟨l,r⟩,s⟩ := u.inhabited (u.both (u.both (h ((a-b)/2) (by grind))
    (k ((a-b)/2) (by grind))) cmp)
  unfold Within at l r;grind

theorem Along.add (u : Prime U) (h : Along U f a) (k : Along U g b) :
    Along U (fun i=>f i+g i) (a+b) := by
  intro ε ep
  apply u.upward (u.both (h (ε/2) (by grind)) (k (ε/2) (by grind)))
  rintro i ⟨l,r⟩
  unfold Within at l r ⊢;grind

theorem Along.mul (u : Prime U) (h : Along U f a) (c : R) :
    Along U (fun i=>c*f i) (c*a) := by
  intro ε ep
  by_cases zp : c=0
  · subst c;exact u.upward u.all fun i _=>by unfold Within;grind
  have e : ∀ k:R,0<k→∃ d:R,0<d ∧ k*d=ε := by
    intro k p;exact ⟨k⁻¹*ε, Erdos188.OrderFacts.rule_mul_pos (Erdos188.OrderFacts.rule_inv_pos_iff.mpr p) ep,by grind⟩
  by_cases p : 0<c
  · obtain ⟨d,a1,b1⟩ := e c p
    apply u.upward (h d a1)
    intro i w
    have := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_left w.1 p
    have := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_left w.2 p
    unfold Within;grind
  · obtain ⟨d,a1,b1⟩ := e (-c) (by grind)
    apply u.upward (h d a1)
    intro i w
    have := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_left w.1 (show 0< -c by grind)
    have := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_left w.2 (show 0< -c by grind)
    unfold Within;grind


omit [IsStrictOrderedRing R] in
theorem Along.copy (k : Along U f a) (e : ∀ i,g i=f i) : Along U g a := by
  rw [show g=f by exact funext e]; exact k

theorem Prime.average (u : Prime U) (complete : Complete R) (A : I→Mean G R) :
    ∃ M : Mean G R,∀ f,Bounded f→Along U (fun i=>(A i).val f) (M.val f) := by
  have chooseV (f : G→R) : ∃ a:R, Bounded f→Along U (fun i=>(A i).val f) a := by
    by_cases p : Bounded f
    · obtain ⟨B,b⟩ := p
      have cap : Bounded (fun i=>(A i).val f) := by
        refine ⟨B,fun i=>?_⟩
        have k := (A i).mono _ _ (Bounded.const (-B)) ⟨B,b⟩ (fun x=>(b x).1)
        have h := (A i).mono _ _ ⟨B,b⟩ (Bounded.const B) (fun x=>(b x).2)
        rw [(A i).const] at h k
        exact ⟨k,h⟩
      obtain ⟨a,v⟩ := u.along complete cap
      exact ⟨a,fun _=>v⟩
    · exact ⟨0,fun h=>False.elim (p h)⟩
  let w (f) := Classical.choose (chooseV f)
  have v (f) (b : Bounded f) : Along U (fun i=>(A i).val f) (w f) :=
    Classical.choose_spec (chooseV f) b
  refine ⟨⟨w,?_,?_,?_,?_⟩,v⟩
  · intro c
    exact Along.unique u (v _ (Bounded.const c)) ((u.const c).copy (fun i=>(A i).const c))
  · intro f g b d
    exact Along.unique u (v _ (b.add d))
      ((Along.add u (v _ b) (v _ d)).copy (fun i=>(A i).add f g b d))
  · intro c f b
    exact Along.unique u (v _ (b.scale c))
      ((Along.mul u (v _ b) c).copy (fun i=>(A i).mul c f b))
  · intro f g b d p
    exact Along.mono u (v _ b) (v _ d) (u.upward u.all fun i _ => (A i).mono f g b d p)

abbrev Ix (I : Type) := List I × Nat

def tail (P : Ix I→Prop) := ∃ (L : List I) (n : Nat),
    ∀ a, (∀ i∈L,i∈a.1)→n≤a.2→P a

theorem cofinal (I : Type) :
    ∃ U : (Ix I→Prop)→Prop, Prime U ∧ ∀ i : I,∀ n:Nat,U (fun a=>i∈a.1 ∧ n≤a.2) := by
  have p : Proper (tail (I:=I)) := by
    refine ⟨⟨[],0,fun _ _ _=>trivial⟩,?_,?_,?_⟩
    · rintro P ⟨L,n,u⟩;exact ⟨(L,n),u _ (fun _ h=>h) (Nat.le_refl _)⟩
    · rintro P Q ⟨L,n,u⟩ g;exact ⟨L,n,fun a h k=>g _ (u a h k)⟩
    · rintro P Q ⟨L,n,u⟩ ⟨K,m,v⟩
      exact ⟨L++K,n+m,fun a h k=>⟨u a (fun i p=>h i (List.mem_append.mpr (.inl p))) (by omega),
        v a (fun i p=>h i (List.mem_append.mpr (.inr p))) (by omega)⟩⟩
  obtain ⟨U,v,l⟩ := extend p
  exact ⟨U,v,fun i n=>l _ ⟨[i],n,fun _ h k=>⟨h i (by simp),k⟩⟩⟩

end Ultra
end Erdos188.Radius

-- RadiusAmenable.lean
namespace Erdos188.Radius
open Mixed Mixed.Coordinates Repair.Sample.Smooth Repair.Sample

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {G I J : Type} {a b c s t ε : R}

namespace Rect

def steps : Nat → List Nat
  | 0 => [0]
  | n+1 => (n+1)::steps n

theorem size (n : Nat) : (steps n).length=n+1 := by
  induction n <;> simp [steps, *]
theorem nonempty (n : Nat) : steps n≠[] := by
  intro a
  have b := size n
  rw [a,List.length_nil] at b;omega

def next (t : G → G) (x : G) : Nat → G
  | 0 => x
  | n+1 => t (next t x n)

theorem pass (t u : G→G) (comm : ∀ x,t (u x)=u (t x)) (x : G) (n : Nat) :
    next t (u x) n = u (next t x n) := by
  induction n <;> simp [next, *]

def cube (T : I→G→G) (n : Nat) : List I→(G→R)→G→R
  | [],f,x => f x
  | i::L,f,x => avg (steps n) (fun k=>cube T n L f (next (T i) x k))

variable (T : I→G→G) (n : Nat) (L : List I)

theorem cube_const (x : G) (c : R) : cube T n L (fun _=>c) x=c := by
  induction L generalizing x with
  | nil => rfl
  | cons i L ih =>
    rw [cube]
    exact Std.le_antisymm (upp (nonempty n) (fun k _=>Std.le_of_eq (ih _)))
      (low (nonempty n) (fun k _=>Std.le_of_eq (ih _).symm))

theorem cube_mono (x : G) {f g : G→R} (p : ∀ y,f y≤g y) :
    cube T n L f x ≤ cube T n L g x := by
  induction L generalizing x with
  | nil => exact p x
  | cons i L ih =>
    rw [cube,cube,avg_le (nonempty n)]
    have m := total_mono (R:=R) (steps n) (fun k _=>ih (next (T i) x k))
    have d := avg_unscale (nonempty n) (fun k=>cube T n L g (next (T i) x k))
    apply Std.le_trans m
    grind only

def average (x : G) : Mean G R where
  val f := cube T n L f x
  const := cube_const T n L x
  add f g _ _ := by
    induction L generalizing x with
    | nil => rfl
    | cons i L ih => simp only [cube,ih,avg_add]
  mul c f _ := by
    induction L generalizing x with
    | nil => rfl
    | cons i L ih => simp only [cube,ih,avg_mul]
  mono _ _ _ _ p := cube_mono T n L x p

theorem cube_bounded (x : G) {f : G→R} (p : ∀ y,-a≤f y ∧ f y≤a) :
    -a≤cube T n L f x ∧ cube T n L f x≤a := by
  have e := cube_mono T n L x (f:=fun _ => -a) (g:=f) (fun y=>(p y).1)
  have d := cube_mono T n L x (f:=f) (g:=fun _ => a) (fun y=>(p y).2)
  rw [cube_const] at e d
  exact ⟨e,d⟩

section Ring
omit [LinearOrder R] [IsStrictOrderedRing R]
theorem transit (comm : ∀ i j x,T i (T j x)=T j (T i x)) (i : I) (f : G→R) (x : G) :
    cube T n L (fun y=>f (T i y)) x=cube T n L f (T i x) := by
  induction L generalizing x with
  | nil => rfl
  | cons j L ih =>
    rw [cube,cube]
    congr 1
    funext k
    rw [pass (T j) (T i) (comm j i),ih]

theorem telescope (f : Nat→R) (k : Nat) :
    total (steps k) (fun j=>f (j+1))-total (steps k) f=f (k+1)-f 0 := by
  induction k with
  | zero => simp only [steps,total];grind
  | succ k ih => rw [steps,total,total];grind
end Ring


omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem avg_diff (k : List I) (f g : I→R) :
    avg k (fun i=>f i-g i)=avg k f - avg k g := by
  rw [show (fun i=>f i-g i)=(fun i =>f i+(-1)*g i) by funext i;grind,avg_add,avg_mul]
  grind

theorem invariant (comm : ∀ i j x,T i (T j x)=T j (T i x)) (i : I) (hi : i∈L)
    (f : G→R) (bound : ∀ y,-a≤f y ∧ f y≤a) (x : G) :
    -2*a≤((n:R)+1)*(cube T n L (fun y=>f (T i y)) x - cube T n L f x) ∧
    ((n:R)+1)*(cube T n L (fun y=>f (T i y)) x - cube T n L f x)≤2*a := by
  induction L generalizing x with
  | nil => cases hi
  | cons j L ih =>
    rcases List.mem_cons.mp hi with e|e
    · subst j
      let seq := fun k=>cube T n L f (next (T i) x k)
      have shift : cube T n (i::L) (fun y=>f (T i y)) x=avg (steps n) (fun k=>seq (k+1)) := by
        rw [cube];congr 1;funext k;rw [transit T n L comm];rfl
      have telescope' : ((n:R)+1)*(cube T n (i::L) (fun y=>f (T i y)) x -
          cube T n (i::L) f x) = seq (n+1)-seq 0 := by
        rw [shift, ←telescope seq n]
        change ((n:R)+1)*(avg (steps n) (fun k=>seq (k+1))-avg (steps n) seq) = _
        rw [←avg_unscale (nonempty n) (fun k=>seq (k+1)),←avg_unscale (nonempty n) seq,
          size,Erdos188.OrderFacts.rule_natCast_succ]
        grind
      rw [telescope']
      have b (k) : -a≤seq k ∧ seq k≤a := cube_bounded T n L _ bound
      have := b (n+1);have := b 0
      grind only
    · have b k := ih e (next (T j) x k)
      rw [cube,cube, ←avg_diff, ←avg_mul]
      exact ⟨low (nonempty n) (fun k _=>(b k).1),upp (nonempty n) (fun k _=>(b k).2)⟩
end Rect

/-- Positive normalized means invariant under an arbitrary family of
pairwise commuting actions. No countability assumption on either type. -/
theorem amenable (complete : Complete R) {G I : Type} [Nonempty G] (act : I→G→G)
    (comm : ∀i j x, act i (act j x)=act j (act i x)) :
    ∃ M : Mean G R,∀i f,Bounded f→M.val (fun x=>f (act i x))=M.val f := by
  let x : G := Classical.choice inferInstance
  obtain ⟨U,u,co⟩ := Ultra.cofinal I
  let A (a : Ultra.Ix I) : Mean G R := Rect.average act a.2 a.1 x
  obtain ⟨M,approach⟩ := u.average complete A
  refine ⟨M,?_⟩
  intro i f hf
  let g := fun x=>f (act i x)
  obtain ⟨b,bd⟩ := hf
  have gbd : Bounded g := ⟨b,fun z=>bd (act i z)⟩
  apply Ultra.Along.unique u (approach g gbd)
  intro ε ep
  obtain ⟨l,h⟩ := arch complete ((4*b)*ε⁻¹)
  have k := (Erdos188.OrderFacts.rule_mul_inv_lt_iff_lt_mul _ _ ep).mp h
  apply u.upward (u.both (co i l) (approach f ⟨b,bd⟩ (ε/2) (by grind)))
  rintro a ⟨⟨iL,le⟩,close⟩
  have cmp := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le (R:=R) l a.2 le
  have p := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_right cmp (show 0≤ε by grind)
  have q : 0<(a.2:R)+1 := by have := Erdos188.OrderFacts.rule_natCast_nonneg (R:=R) (a:=a.2);grind
  have moved : -2*b≤((a.2:R)+1)*((A a).val g - (A a).val f) ∧
      ((a.2:R)+1)*((A a).val g - (A a).val f)≤2*b :=
    Rect.invariant act a.2 a.1 comm i iL f bd x
  have w : Within (ε/2) ((A a).val f) ((A a).val g) := by
    unfold Within
    constructor
    · apply Std.not_le.mp;intro bad
      have := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left bad (Std.le_of_lt q)
      grind only
    · apply Std.not_le.mp;intro bad
      have := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left bad (Std.le_of_lt q)
      grind only
  exact (close.step w).widen (by grind)

end Erdos188.Radius

-- RadiusCompact.lean
namespace Erdos188
namespace Radius
open Mixed Mixed.Coordinates
variable {X Y R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {A B C : (X→R) → Prop} {u v w : X→R}
    {s : Nat→X→R} {r a b : R}


def Mid (u v : X → R) : X → R := fun x => (u x + v x)/2

def Extreme (A : (X→R)→Prop) (u : X→R) :=
  A u ∧ ∀ v w, A v → A w → u=Mid v w → v=w

def Pointwise {S : Type} [Field S] [LT S] (s : Nat→X→S) (u : X→S) : Prop :=
  ∀ x, Lim (fun i => s i x) (u x)

def Compact (A : (X→R)→Prop) :=
  ∀ s : Nat→X→R, (∀ i, A (s i)) →
    ∃ σ, Later σ ∧ ∃ u, A u ∧ Pointwise (fun n => s (σ n)) u

def RelClosed (A B : (X→R)→Prop) :=
  ∀ s u, Pointwise s u → (∀ i, B (s i)) → A u → B u

structure Space (A : (X→R)→Prop) (code : Nat→X) : Prop where
  complete : Complete R
  nonempty : ∃ u,A u
  compact : Compact A
  onto : ∀ x,∃ i,code i=x

theorem lim_le {f : Nat→R} (h : Lim f a) (e : Tail fun n=>f n≤b) : a≤b := by
  apply Classical.byContradiction
  intro no
  obtain ⟨n,u,v⟩ := (e.both (h.above b (by grind))).pick
  grind

theorem lim_ge {f : Nat→R} (h : Lim f a) (e : Tail fun n=>b≤f n) : b≤a := by
  apply Classical.byContradiction
  intro no
  obtain ⟨n,u,v⟩ := (e.both (h.below b (by grind))).pick
  grind

theorem diag (complete : Complete R) (code : Nat→X)
    (onto : ∀ x,∃ i,code i=x) (h : ∀ i x, -1≤s i x ∧ s i x≤1) :
    ∃ σ, Later σ ∧ ∃ u, Pointwise (fun n => s (σ n)) u := by
  have pick (n : Nat) (f : Nat→Nat) :=
    subsequence complete (fun i => s (f i) (code n)) (fun i => h _ _)
  let t := fun n f => Classical.choose (pick n f)
  have l (n f) : Later (t n f) ∧
      ∃ x, Lim (fun i => s (f (t n f i)) (code n)) x :=
    Classical.choose_spec (pick n f)
  let row := fun n => Nat.rec (motive:=fun _ => Nat→Nat) (fun i => i)
    (fun j f i => f (t j f i)) n
  have step (n i) : row (n+1) i = row n (t n (row n) i) := rfl
  have up (n) : Later (row n) := by
    induction n with
    | zero => exact fun _ => Nat.le_refl _
    | succ n ih => exact ih.comp (l _ _).1
  have nest (n k : Nat) (b : n≤k) (i : Nat) : ∃ j, i≤j ∧ row k i=row n j := by
    induction b generalizing i with
    | refl => exact ⟨i,Nat.le_refl _,rfl⟩
    | @step k _ ih =>
      obtain ⟨j,e,g⟩ := ih (t k (row k) i)
      exact ⟨j,Nat.le_trans ((l _ _).1 _) e,g⟩
  let σ := fun i => row i i
  have conv (x : X) : ∃ a, Lim (fun i => s (σ i) x) a := by
    obtain ⟨n,rfl⟩ := onto x
    obtain ⟨a,z⟩ := (l n (row n)).2
    refine ⟨a,?_⟩
    intro ε e
    obtain ⟨k,y⟩ := z ε e
    refine ⟨n+k+1,?_⟩
    intro i u
    obtain ⟨j,r,g⟩ := nest (n+1) i (by omega) i
    dsimp only [σ]
    rw [g,step]
    exact y j (by omega)
  exact ⟨σ,fun i => up i i,fun x => Classical.choose (conv x),
    fun x => Classical.choose_spec (conv x)⟩

theorem space_of_closed (complete : Complete R) (code : Nat→X)
    (onto : ∀ x,∃ i,code i=x) (pos : ∃ u,A u) (bd : ∀ u,A u→∀ x,-1≤u x∧u x≤1)
    (closed : ∀ s u, Pointwise s u → (∀ i,A (s i)) → A u) : Space A code := by
  refine ⟨complete,pos,?_,onto⟩
  intro f m
  obtain ⟨σ,h,y,k⟩ := diag (s:=f) complete code onto (fun i => bd _ (m i))
  exact ⟨σ,h,y,closed _ y k (fun i => m _),k⟩

end Radius
end Erdos188

-- RadiusFace.lean
namespace Erdos188
namespace Radius
open Mixed Mixed.Coordinates
variable {X Y R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {A B C : (X→R) → Prop} {u v w : X→R}
    {s : Nat→X→R} {r a b : R}


/-- Finite-coordinate tests and their affine combinations. -/
structure Probe (X R : Type) [Field R] [LT R] where
  val : (X→R) → R
  seq : ∀ s u, Pointwise s u → Lim (fun i => val (s i)) (val u)
  affine : ∀ u v, val (Mid u v) = (val u + val v)/2

variable {code : Nat→X}

namespace Probe
omit [IsStrictOrderedRing R] in
def coord (x : X) : Probe X R :=
  ⟨fun u => u x,fun _ _ h => h x,fun _ _ => rfl⟩

def nil : Probe X R :=
  ⟨fun _ => 0,fun _ _ _ => Lim.const _,fun _ _ => by grind⟩

def plus (P Q : Probe X R) : Probe X R where
  val u := P.val u + Q.val u
  seq s u h := (P.seq s u h).add (Q.seq s u h)
  affine u v := by rw [P.affine,Q.affine];grind

def times (r : R) (P : Probe X R) : Probe X R where
  val u := r*P.val u
  seq s u h := (Lim.const r).mul (P.seq s u h)
  affine u v := by rw [P.affine];grind

def diff (x y : X) : Probe X R where
  val u := u x-u y
  seq s u h := (h x).sub (h y)
  affine u v := by unfold Mid;grind

theorem bound (P : Probe X R) (K : Space A code) : ∃ b,∀ u,A u→P.val u≤b := by
  apply Classical.byContradiction
  intro no
  have get (n : Nat) : ∃ u, A u ∧ (n:R)<P.val u := by
    apply Classical.byContradiction
    intro bad
    exact no ⟨(n:R),fun u h => Classical.byContradiction (fun k => bad ⟨u,h,by grind⟩)⟩
  let s := fun i => Classical.choose (get i)
  have a (i) : A (s i) ∧ (i:R)<P.val (s i) := Classical.choose_spec (get i)
  obtain ⟨σ,l,x,_,m⟩ := K.compact s (fun i => (a i).1)
  obtain ⟨n,h⟩ := arch K.complete (P.val x)
  obtain ⟨k,w⟩ := (P.seq _ _ m).below _ h
  have b := w (n+k) (by omega)
  have := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le (R:=R) n (σ (n+k))
    (Nat.le_trans (by omega) (l _))
  have := (a (σ (n+k))).2
  grind

theorem attained (P : Probe X R) (K : Space A code) : ∃ u,A u ∧ ∀ v,A v→P.val v≤P.val u := by
  obtain ⟨x,p⟩ := K.nonempty
  obtain ⟨b,q⟩ := P.bound K
  obtain ⟨r,j,h⟩ := K.complete (fun t => ∃ v,A v ∧ P.val v=t)
    ⟨P.val x,x,p,rfl⟩ ⟨b,fun _ ⟨v,m,e⟩ => e ▸ q v m⟩
  let t := basicScale K.complete
  have get (n : Nat) : ∃ u, A u ∧ r-t.val n < P.val u := by
    obtain ⟨_,⟨u,m,rfl⟩,k⟩ := h (r-t.val n) (by have := t.pos n;grind)
    exact ⟨u,m,k⟩
  let s := fun i => Classical.choose (get i)
  have a (i) : A (s i) ∧ r-t.val i < P.val (s i) := Classical.choose_spec (get i)
  obtain ⟨σ,l,y,d,m⟩ := K.compact s (fun i => (a i).1)
  refine ⟨y,d,?_⟩
  have k : r ≤ P.val y := by
    apply Classical.byContradiction
    intro bad
    have f := (P.seq _ _ m).add (t.null.subseq l)
    obtain ⟨i,e⟩ := (f.below r (by grind)).pick
    have := (a (σ i)).2
    grind
  exact fun v n => Std.le_trans (j _ ⟨v,n,rfl⟩) k

noncomputable def peak (P : Probe X R) (K : Space A code) :=
  P.val (Classical.choose (P.attained K))

theorem le_peak (P : Probe X R) (K : Space A code) (p : A u) : P.val u ≤ P.peak K :=
  (Classical.choose_spec (P.attained K)).2 _ p

theorem realizes (P : Probe X R) (K : Space A code) : ∃ u,A u ∧ P.val u = P.peak K :=
  ⟨_,(Classical.choose_spec (P.attained K)).1,rfl⟩

end Probe

structure Face (A : (X→R)→Prop) where
  test : (X→R) → Prop
  nonempty : ∃ u,test u
  inside : ∀ u,test u→A u
  closed : RelClosed A test
  split : ∀ v w,A v→A w→test (Mid v w)→test v ∧ test w

omit [IsStrictOrderedRing R] in
theorem Face.space (F : Face A) (K : Space A code) : Space F.test code := by
  refine ⟨K.complete,F.nonempty,?_,K.onto⟩
  intro s m
  obtain ⟨σ,h,u,z,l⟩ := K.compact s (fun i => F.inside _ (m i))
  exact ⟨σ,h,u,F.closed _ _ l (fun _ => m _) z,l⟩

noncomputable def Face.cut (F : Face A) (K : Space A code) (f : Probe X R) : Face A where
  test u := F.test u ∧ f.peak (F.space K) ≤ f.val u
  nonempty := by
    obtain ⟨y,m,e⟩ := f.realizes (F.space K)
    exact ⟨y,m,Std.le_of_eq e.symm⟩
  inside u h := F.inside u h.1
  closed s u l p h := ⟨F.closed s u l (fun i => (p i).1) h,
    lim_ge (f.seq _ _ l) ⟨0,fun i _ => (p i).2⟩⟩
  split v w a b h := by
    obtain ⟨x,y⟩ := F.split _ _ a b h.1
    have := f.le_peak (F.space K) x
    have := f.le_peak (F.space K) y
    have e := h.2
    rw [f.affine] at e
    exact ⟨⟨x,by grind⟩,⟨y,by grind⟩⟩


omit [IsStrictOrderedRing R] in
theorem RelClosed.tail (h : RelClosed A B) (m : Pointwise s u)
    (t : Tail fun i => B (s i)) (p : A u) : B u := by
  obtain ⟨n,k⟩ := t
  exact h (fun i => s (n+i)) u
    (fun x => (m x).subseq (σ:=fun i => n+i) (fun i => Nat.le_add_left _ _))
    (fun i => k _ (Nat.le_add_right _ _)) p

theorem Face.find (F : Face A) (K : Space A code) :
    ∃ u,F.test u ∧ Extreme A u := by
  let seq := fun i => Nat.rec (motive:=fun _ => Face A) F
    (fun n s => s.cut K (Probe.coord (code n))) i
  have cut (i x) (m : (seq (i+1)).test x) :
      (seq i).test x ∧ (Probe.coord (code i)).peak ((seq i).space K) ≤ x (code i) := m
  have nested (i n) (e : i≤n) (x) (h : (seq n).test x) : (seq i).test x := by
    induction e with
    | refl => exact h
    | @step k _ ih => exact ih (cut k x h).1
  let f := fun i => Classical.choose (seq i).nonempty
  have w (i) : (seq i).test (f i) := Classical.choose_spec (seq i).nonempty
  obtain ⟨σ,l,u,m,h⟩ := K.compact f (fun i => (seq i).inside _ (w i))
  have hit (i : Nat) : (seq i).test u :=
    (seq i).closed.tail h ⟨i,fun j k => nested i _ (Nat.le_trans k (l j)) _ (w _)⟩ m
  refine ⟨u,hit 0,m,?_⟩
  intro v w a b c
  subst u
  funext x
  obtain ⟨i,rfl⟩ := K.onto x
  obtain ⟨v',w'⟩ := (seq (i+1)).split v w a b (hit (i+1))
  obtain ⟨va,ve⟩ := cut i v v'
  obtain ⟨wa,we⟩ := cut i w w'
  have l : v (code i) ≤ (Probe.coord (code i)).peak ((seq i).space K) :=
    (Probe.coord (code i)).le_peak ((seq i).space K) va
  have r : w (code i) ≤ (Probe.coord (code i)).peak ((seq i).space K) :=
    (Probe.coord (code i)).le_peak ((seq i).space K) wa
  exact Std.le_antisymm (Std.le_trans l we) (Std.le_trans r ve)

end Radius
end Erdos188

-- RadiusSelection.lean
namespace Erdos188
namespace Radius
open Mixed Mixed.Coordinates
variable {X Y R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {A B C : (X→R) → Prop} {u v w : X→R}
    {s : Nat→X→R} {r a b : R}


variable {code : Nat→X}

def Margin (a : R) : Nat → R
  | 0 => a
  | n+1 => (Margin a n + a/2)/2

theorem margin_pos (p : 0<a) (n : Nat) : a/2 < Margin a n := by
  induction n with
  | zero => rw [Margin];grind
  | succ n h => rw [Margin];grind

theorem margin_step (p : 0<a) (n : Nat) : Margin a (n+1) < Margin a n := by
  have := margin_pos p n
  rw [Margin]
  grind

def acc (S P : Probe X R) := (S.times 2).plus P
def mix (P Q : Probe X R) := ((P.times 2).plus Q).times (1/3)

theorem acc_val (S P : Probe X R) (u : X→R) :
    (acc S P).val u=2*S.val u + P.val u := rfl

theorem mix_val (S P Q : Probe X R) (u : X→R) :
    3*(acc S (mix P Q)).val u=(acc (acc S P) Q).val u+2*S.val u := by
  dsimp [mix,acc,Probe.plus,Probe.times]
  grind

structure Challenge (A : (X→R)→Prop) (code : Nat→X) (f : Nat→Probe X R) (a : R) : Prop where
  K : Space A code
  range : ∀ i u,A u→ -2≤(f i).val u ∧ (f i).val u≤2
  pos : 0<a
  witness : ∃ u,A u ∧ ∀ i,a≤(f i).val u

variable {f : Nat→Probe X R} {g h : Probe X R} {i : Nat}

def Allowed (A : (X→R)→Prop) (f : Nat→Probe X R) (i : Nat) (g : Probe X R) :=
  ∀ u, A u → ∀ r s, (∀ j,i≤j → r≤(f j).val u ∧ (f j).val u≤s) →
    r≤g.val u ∧ g.val u≤s

omit [IsStrictOrderedRing R] in
theorem basic_allowed (A : (X→R)→Prop) (f : Nat→Probe X R) (i : Nat) :
    Allowed A f i (f i) := fun _ _ _ _ m => m _ (Nat.le_refl _)

theorem Allowed.mix_ok (m : Allowed A f i g) (n : Allowed A f (i+1) h) :
    Allowed A f i (mix g h) := by
  intro u p r s t
  have := m u p r s t
  have := n u p r s (fun j k => t j (by omega))
  dsimp [mix,Probe.plus,Probe.times]
  grind

namespace Challenge
variable (H : Challenge A code f a)
include H

omit [IsStrictOrderedRing R] in
theorem bounds (p : Allowed A f i g) (m : A u) : -2≤g.val u ∧ g.val u≤2 :=
  p u m _ _ (fun j _ => H.range j u m)

theorem select (i : Nat) (S : Probe X R) :
    ∃ g, Allowed A f i g ∧ ∀ h,Allowed A f i h →
      3*(acc S g).peak H.K ≤ 3*(acc S h).peak H.K + Margin a i - Margin a (i+1) := by
  let P := fun v => ∃ g,Allowed A f i g ∧ -(acc S g).peak H.K=v
  have upper : ∀ r : R, P r → r ≤ 2 - 2 * S.peak H.K := by
    rintro r ⟨g,m,rfl⟩
    obtain ⟨u,h,e⟩ := S.realizes H.K
    have k := (acc S g).le_peak H.K h
    rw [acc_val,e] at k
    have := H.bounds m h
    grind
  obtain ⟨b,u,l⟩ := H.K.complete P
    ⟨_,f i,basic_allowed _ _ _,rfl⟩ ⟨_,upper⟩
  obtain ⟨_,⟨g,m,rfl⟩,t⟩ := l (b-(Margin a i-Margin a (i+1))/3)
    (by have := margin_step H.pos i;grind)
  refine ⟨g,m,?_⟩
  intro h e
  have := u _ ⟨h,e,rfl⟩
  grind

noncomputable def track (i : Nat) : Probe X R :=
  Nat.rec (motive:=fun _ => Probe X R) Probe.nil
    (fun j S => acc S (Classical.choose (H.select j S))) i

noncomputable def test (i : Nat) : Probe X R :=
  Classical.choose (H.select i (H.track i))

noncomputable def top (i : Nat) := (H.track i).peak H.K

theorem test_ok (i : Nat) : Allowed A f i (H.test i) :=
  (Classical.choose_spec (H.select i (H.track i))).1

theorem step (i : Nat) : H.track (i+1)=acc (H.track i) (H.test i) := rfl

theorem linear (i : Nat) (u : X→R) :
    (H.track (i+1)).val u = 2*(H.track i).val u + (H.test i).val u := rfl

theorem growth (i : Nat) :
    2*H.top i + Margin a i ≤ H.top (i+1) := by
  induction i with
  | zero =>
    obtain ⟨u,m,z⟩ := H.witness
    have k := H.test_ok 0 u m a 2 (fun j _ => ⟨z j,(H.range j u m).2⟩)
    have b : (H.track 1).val u≤H.top 1 := (H.track 1).le_peak _ m
    rw [H.linear 0 u] at b
    obtain ⟨w,_,e⟩ := (H.track 0).realizes H.K
    have q : H.top 0=0 := e.symm
    have p : (H.track 0).val u=0 := rfl
    rw [Margin]
    grind
  | succ i ih =>
    let P := mix (H.test i) (H.test (i+1))
    have al := (H.test_ok i).mix_ok (H.test_ok (i+1))
    have opt : 3*H.top (i+1) ≤ 3*(acc (H.track i) P).peak H.K +
        Margin a i - Margin a (i+1) :=
      (Classical.choose_spec (H.select i (H.track i))).2 P al
    obtain ⟨v,m,e⟩ := (acc (H.track i) P).realizes H.K
    have q : 3*(acc (H.track i) P).val v =
        (H.track (i+2)).val v+2*(H.track i).val v :=
      mix_val _ _ _ _
    have j : (H.track i).val v ≤ H.top i := (H.track i).le_peak H.K m
    have d : (H.track (i+2)).val v ≤ H.top (i+2) := (H.track (i+2)).le_peak H.K m
    grind

end Challenge

end Radius
end Erdos188

-- RadiusBoundary.lean
namespace Erdos188
namespace Radius
open Mixed Mixed.Coordinates
variable {X Y R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {A B C : (X→R) → Prop} {u v w : X→R}
    {s : Nat→X→R} {r a b : R}


variable {code : Nat→X} {f : Nat→Probe X R}
namespace Challenge
variable (H : Challenge A code f a)
include H

noncomputable def gap (i : Nat) (u : X→R) := H.top i - (H.track i).val u

theorem pos_gap (i : Nat) (m : A u) : 0≤H.gap i u := by
  have k : (H.track i).val u≤H.top i := (H.track i).le_peak H.K m
  unfold gap
  grind

theorem growing (i : Nat) (u : X→R) :
    2*H.gap i u + a/2 - (H.test i).val u ≤ H.gap (i+1) u := by
  have := H.growth i
  have := margin_pos H.pos i
  unfold gap
  rw [H.linear i]
  grind

theorem pushes (i : Nat) (m : A u) : 2*H.gap i u-2 ≤ H.gap (i+1) u := by
  have := H.growing i u
  have := H.bounds (H.test_ok i) m
  have := H.pos
  grind

theorem back (i n : Nat) (m : A u) (e : i≤n) (h : H.gap n u ≤ 4) :
    H.gap i u ≤ 4 := by
  induction e with
  | refl => exact h
  | @step k _ ih =>
    have := H.pushes k m
    apply ih
    grind

theorem cap (m : A u) (e : ∀ n,H.gap n u≤8) (i : Nat) : H.gap i u ≤ 4 := by
  have := H.pushes i m
  have := H.pushes (i+1) m
  have := e (i+2)
  grind

def Near (u : X→R) := A u ∧ ∀ n,H.gap n u≤4

theorem kept (m : Pointwise s u) (h : ∀ n,Tail fun i => H.gap n (s i) ≤ 4)
    (p : A u) : H.Near u :=
  ⟨p,fun n => lim_le ((Lim.const (H.top n)).sub ((H.track n).seq s u m)) (h n)⟩

theorem nonempty : ∃ u,H.Near u := by
  let s := fun n => Classical.choose ((H.track n).realizes H.K)
  have real (n) : A (s n) ∧ (H.track n).val (s n) = H.top n :=
    Classical.choose_spec ((H.track n).realizes H.K)
  obtain ⟨σ,l,u,m,h⟩ := H.K.compact s (fun i => (real i).1)
  refine ⟨u,H.kept h ?_ m⟩
  intro n
  refine ⟨n,fun i e => H.back n (σ i) (real _).1 (Nat.le_trans e (l i)) ?_⟩
  unfold gap
  rw [(real _).2]
  grind

theorem splitting (p : A u) (q : A v) (h : H.Near (Mid u v)) : H.Near u ∧ H.Near v := by
  have b (i) : H.gap i u ≤ 8 ∧ H.gap i v ≤ 8 := by
    have k := h.2 i
    have := H.pos_gap i p
    have := H.pos_gap i q
    unfold gap at *
    rw [(H.track i).affine] at k
    grind
  exact ⟨⟨p,H.cap p (fun i => (b i).1)⟩,⟨q,H.cap q (fun i => (b i).2)⟩⟩

theorem extreme_near : ∃ u,H.Near u ∧ Extreme A u := by
  let F : Face A := {
    test := H.Near
    nonempty := H.nonempty
    inside := fun _ k => k.1
    closed := fun _ _ h e => H.kept h (fun i => ⟨0,fun n _ => (e n).2 i⟩)
    split := fun _ _ => H.splitting
  }
  exact F.find H.K

theorem reject (e : ∀ u, Extreme A u → Lim (fun i => (f i).val u) 0) : False := by
  obtain ⟨u,hu,hx⟩ := H.extreme_near
  have p := H.pos
  obtain ⟨n,z⟩ := (e u hx).below (a/4) (by grind)
  have upper (k : Nat) : (H.test (n+k)).val u ≤ a/4 :=
    (H.test_ok (n+k) u hu.1 (-2) (a/4) (fun j h =>
      ⟨(H.range _ _ hu.1).1,Std.le_of_lt (z _ (by omega))⟩)).2
  have accum (k : Nat) : (k:R)*a/4 ≤ H.gap (n+k) u := by
    induction k with
    | zero => rw [Erdos188.OrderFacts.rule_natCast_zero];have := H.pos_gap n hu.1;grind
    | succ k ih =>
      rw [Erdos188.OrderFacts.rule_natCast_succ, Nat.add_succ]
      have := H.growing (n+k) u
      have := H.pos_gap (n+k) hu.1
      have := upper k
      grind
  obtain ⟨k,l⟩ := arch H.K.complete (16/a)
  have := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_right l p
  have := accum k
  have := hu.2 (n+k)
  grind

end Challenge


/-- Countable-coordinate boundary principle, upper half. No integral
representation is used: finite affine selections and the compact face
of bounded rescaled deficits suffice. -/
theorem boundary_upper (k : Space A code)
    (bd : ∀ i u,A u→ -2≤(f i).val u ∧ (f i).val u≤2)
    (e : ∀ u,Extreme A u→Lim (fun i => (f i).val u) 0)
    (p : A u) (a : R) (pos : 0<a) :
    Tail fun i => (f i).val u < a := by
  apply Classical.byContradiction
  intro no
  have get (i : Nat) : ∃ j,i≤j ∧ a≤(f j).val u := by
    apply Classical.byContradiction
    intro fail
    exact no ⟨i,fun j t => Std.not_le.mp (fun h => fail ⟨j,t,h⟩)⟩
  let σ := fun i => Classical.choose (get i)
  have z (i) : i≤σ i ∧ a≤(f (σ i)).val u := Classical.choose_spec (get i)
  have H : Challenge A code (fun n => f (σ n)) a :=
    ⟨k,fun i => bd _,pos,⟨u,p,fun i => (z i).2⟩⟩
  exact H.reject (fun x m => (e x m).subseq (σ:=σ) (fun i => (z i).1))

theorem simons (k : Space A code)
    (bd : ∀ i u,A u→ -2≤(f i).val u ∧ (f i).val u≤2)
    (e : ∀ u,Extreme A u→Lim (fun i => (f i).val u) 0)
    (p : A u) : Lim (fun i => (f i).val u) 0 := by
  let g := fun i => (f i).times (-1)
  have b (i u) (m : A u) : -2 ≤ (g i).val u ∧ (g i).val u ≤ 2 := by
    have := bd i u m
    dsimp [g,Probe.times]
    grind
  have t (v) (m : Extreme A v) : Lim (fun i => (g i).val v) 0 := by
    have l := (Lim.const (-1:R)).mul (e v m)
    rw [show (-1:R)*0=0 by grind] at l
    exact l
  intro ε pos
  apply ((boundary_upper k bd e p ε pos).both (boundary_upper k b t p ε pos)).map
  intro i h
  dsimp [g,Probe.times] at *
  grind

theorem boundary_diff (k : Space A code)
    (bd : ∀ u,A u→∀ x,-1≤u x ∧ u x≤1) (x y : Nat→X)
    (e : ∀ u,Extreme A u→Lim (fun i => u (x i) - u (y i)) 0)
    (p : A u) : Lim (fun i => u (x i) - u (y i)) 0 := by
  refine simons (f:=fun i => Probe.diff (x i) (y i)) k ?_ e p
  intro i v m
  have := bd v m (x i)
  have := bd v m (y i)
  dsimp [Probe.diff]
  grind

end Radius
end Erdos188

-- RadiusGram.lean
namespace Erdos188
namespace Radius
open Mixed Mixed.Coordinates
variable {X Y R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {A B C : (X→R) → Prop} {u v w : X→R}
    {s : Nat→X→R} {r a b : R}
open Repair.Sample Repair.Sample.Smooth
variable {F : R→Prop} {G : Type}


def gram (K : X→X→R) (L T : List (R×X)) :=
  total L (fun i => total T (fun j => i.1*j.1*K i.2 j.2))

structure PSD (K : X→X→R) : Prop where
  sym : ∀ x y,K x y=K y x
  pos : ∀ L,0≤gram K L L

def delta (B : Base F) (x y : Plane F) : Plane F :=
  ⟨(x.val.1-y.val.1,x.val.2-y.val.2), B.sub x.property.1 y.property.1,
    B.sub x.property.2 y.property.2⟩

def origin (B : Base F) : Plane F :=
  ⟨(0,0),Erdos188.OrderFacts.rule_natCast_zero (α:=R) ▸ B.nat 0,
    Erdos188.OrderFacts.rule_natCast_zero (α:=R) ▸ B.nat 0⟩

structure Radial (B : Base F) (φ : Plane F→R) : Prop where
  norm : φ (origin B)=1
  radial : ∀ x y : Plane F,norm2 x.val=norm2 y.val → φ x=φ y
  pd : PSD (fun x y => φ (delta B x y))

def Regularity (B : Base F) :=
   ∀ φ, Radial B φ → ∃ c : R,∀ ε : R,0<ε → ∃ d : R,0<d ∧
      ∀ x : Plane F,(x≠origin B → norm2 x.val<d → c-ε<φ x ∧ φ x<c+ε) ∧
        (1-d<norm2 x.val → norm2 x.val<1+d →
          ∀ u : Plane F,norm2 u.val=1 → φ x<φ u+ε)

variable {κ η : X→X→R} {L T : List (R×X)}
section Ring
omit [LinearOrder R] [IsStrictOrderedRing R]

theorem tsum_add (L : List X) (f g : X→R) :
    total L (fun i => f i+g i) = total L f+total L g := by
  induction L <;> simp only [total, *] <;> grind

theorem tsum_mul (L : List X) (c : R) (f : X→R) :
    total L (fun i => c*f i) = c*total L f := by
  induction L <;> simp only [total, *] <;> grind

theorem tsum_mul' (L : List X) (f : X→R) (c : R) :
    total L (fun i => f i*c) = total L f*c := by
  induction L <;> simp only [total, *] <;> grind

theorem tsum_map (L : List X) (g : X→Y) (f : Y→R) :
    total (L.map g) f = total L (fun x => f (g x)) := by
  induction L <;> simp [total, *]

theorem tsum_app (L T : List X) (f : X→R) :
    total (L++T) f = total L f + total T f := by
  induction L <;> simp only [total,List.nil_append,List.cons_append, *] <;> grind

theorem tsum_swap (L : List X) (T : List Y) (f : X→Y→R) :
    total L (fun i => total T (f i)) = total T (fun j => total L (fun i => f i j)) := by
  induction L with
  | nil => simp only [total,collapse];grind
  | cons i L ih => simp only [total,ih,tsum_add]

theorem gram_lin (L T : List (R×X)) (κ η : X→X→R) (a b : R) :
    gram (fun x y => a*κ x y+b*η x y) L T = a*gram κ L T + b*gram η L T := by
  unfold gram
  rw [←tsum_mul,←tsum_mul,←tsum_add]
  congr 1;funext i
  rw [←tsum_mul,←tsum_mul,←tsum_add]
  congr 1;funext j
  grind

theorem gram_one (L T : List (R×X)) (f g : X→R) :
    gram (fun x y => f x*g y) L T =
      total L (fun i => i.1*f i.2)*total T (fun j => j.1*g j.2) := by
  unfold gram
  rw [←tsum_mul']
  congr 1;funext i
  rw [←tsum_mul]
  congr 1;funext j
  grind

end Ring

theorem PSD.rank_one (f : X→R) : PSD (fun x y => f x*f y) := by
  refine ⟨by intros;grind,?_⟩
  intro L
  rw [gram_one]
  have := Erdos188.OrderFacts.rule_sq_nonneg (a:=total L (fun i => i.1*f i.2))
  grind

theorem tsum_mean (M : Mean G R) (L : List X) (f : X→G→R)
    (bd : ∀ i,Bounded (f i)) :
    Bounded (fun g => total L (fun i => f i g)) ∧
    M.val (fun g => total L (fun i => f i g)) = total L (fun i => M.val (f i)) := by
  induction L with
  | nil => exact ⟨Bounded.const _,M.const _⟩
  | cons i L ih =>
    simp only [total]
    exact ⟨(bd i).add ih.1,by rw [M.add _ _ (bd i) ih.1,ih.2]⟩

theorem gram_mean (M : Mean G R) (L T : List (R×X)) (k : G→X→X→R)
    (bd : ∀ x y,Bounded (fun g => k g x y)) :
    Bounded (fun g => gram (k g) L T) ∧
    M.val (fun g => gram (k g) L T) = gram (fun x y => M.val (fun g => k g x y)) L T := by
  let h := fun (i j : R×X) (g : G) => i.1*j.1*k g i.2 j.2
  have s (i j) : Bounded (h i j) := (bd i.2 j.2).scale _
  have t (i) := tsum_mean M T (h i) (s i)
  have z := tsum_mean M L (fun i g => total T (fun j => h i j g)) (fun i => (t i).1)
  refine ⟨z.1,z.2.trans ?_⟩
  unfold gram
  congr 1;funext i
  rw [(t i).2]
  congr 1;funext j
  exact M.mul _ _ (bd i.2 j.2)

theorem PSD.of_mean (M : Mean G R) (k : G→X→X→R)
    (bd : ∀ x y,Bounded (fun g => k g x y)) (p : ∀ g,PSD (k g)) :
    PSD (fun x y => M.val (fun g => k g x y)) := by
  constructor
  · intro x y
    congr 1
    funext g
    exact (p g).sym x y
  · intro L
    obtain ⟨h,e⟩ := gram_mean M L L k bd
    rw [←e]
    have a := M.mono _ _ (Bounded.const 0) h (fun g => (p g).pos L)
    rwa [M.const] at a


theorem PSD.linear (p : PSD κ) (q : PSD η) (u : 0≤a) (v : 0≤b) :
    PSD (fun x y => a*κ x y+b*η x y) := by
  constructor
  · intro x y;rw [p.sym x y,q.sym x y]
  · intro L
    rw [gram_lin]
    have := Erdos188.OrderFacts.rule_mul_nonneg u (p.pos L)
    have := Erdos188.OrderFacts.rule_mul_nonneg v (q.pos L)
    grind

theorem PSD.add (p : PSD κ) (q : PSD η) : PSD (fun x y => κ x y+η x y) := by
  have h := p.linear q (show (0:R)≤1 by grind) (show (0:R)≤1 by grind)
  rwa [show (fun x y => (1:R)*κ x y+1*η x y) = (fun x y => κ x y+η x y)
    by funext x y;grind] at h

theorem PSD.scale (p : PSD κ) (nonneg : 0≤a) : PSD (fun x y => a*κ x y) := by
  have h := p.linear p nonneg (Std.le_refl 0)
  rwa [show (fun x y => a*κ x y+0*κ x y) = (fun x y => a*κ x y)
    by funext x y;grind] at h

theorem PSD.constant (nonneg : 0≤a) : PSD (fun _ _ : X => a) := by
  have h := (PSD.rank_one (fun _ : X => (1:R))).scale nonneg
  rwa [show (fun _ _ : X => a*(1*1)) = (fun _ _ : X => a) by funext x y;grind] at h

end Radius
end Erdos188

-- RadiusStation.lean
namespace Erdos188.Radius.Station
open Mixed Mixed.Coordinates Repair.Sample Repair.Sample.Smooth

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {x y z v w : Pt R} {B : Pt R → Prop}

variable {I J : Type}

def Invariant {S : Type} [Field S] [LE S] (act : I → J → J) (M : Mean J S) :=
  ∀ i f,Bounded f → M.val (fun x => f (act i x)) = M.val f

def Amenable (R : Type) [Field R] [LE R] :=
  ∀ {G I : Type} [Nonempty G] (act : I → G → G),
    (∀ i j x,act i (act j x)=act j (act i x)) →
    ∃ M : Mean G R, Invariant act M

def sectionMean (m : Mean J R) (f : I × J → R) (i : I) :=
  m.val (fun j=> f (i,j))

omit [IsStrictOrderedRing R] in
theorem bound_row {f : I × J → R} (h : Bounded f) (i : I) :
    Bounded (fun j=> f (i,j)) := by
  obtain ⟨r,g⟩ := h
  exact ⟨r,fun j=> g _⟩

theorem mean_row (m : Mean J R) {f : I × J → R} (h : Bounded f) :
    Bounded (sectionMean m f) := by
  obtain ⟨r,g⟩ := h
  refine ⟨r,?_⟩
  intro i
  have b := bound_row (f:=f) ⟨r,g⟩ i
  have u := m.mono (fun _=>-r) _ (Bounded.const _) b (fun j=>(g _).1)
  have v := m.mono _ (fun _=>r) b (Bounded.const _) (fun j=>(g _).2)
  rw [m.const] at u v
  exact ⟨u,v⟩

def prod (k : Mean I R) (m : Mean J R) : Mean (I×J) R where
  val f := k.val (sectionMean m f)
  const c := by
    rw [show sectionMean m (fun _ : I×J=>c)=(fun _=>c) by funext i;exact m.const c]
    exact k.const c
  add f g a b := by
    have e : sectionMean m (fun x=>f x+g x)=(fun i=>sectionMean m f i+sectionMean m g i) :=
      funext fun i=>m.add _ _ (bound_row a i) (bound_row b i)
    rw [e]
    exact k.add _ _ (mean_row m a) (mean_row m b)
  mul c f a := by
    have e : sectionMean m (fun x=>c*f x)=(fun i=>c*sectionMean m f i) :=
      funext fun i=>m.mul _ _ (bound_row a i)
    rw [e]
    exact k.mul _ _ (mean_row m a)
  mono f g a b u := k.mono _ _ (mean_row m a) (mean_row m b)
    (fun i=>m.mono _ _ (bound_row a i) (bound_row b i) (fun j=>u _))

abbrev Rot (R : Type) [Field R] := {v : Pt R // norm2 v=1}
abbrev Frame (R : Type) [Field R] := Rot R × Pt R
def origin (R : Type) [Field R] : Pt R := (0,0)
def east (R : Type) [Field R] : Pt R := (1,0)
def sub (x y : Pt R) : Pt R := (x.1-y.1,x.2-y.2)

section
omit [LinearOrder R] [IsStrictOrderedRing R]
theorem east_unit : norm2 (east R) = 1 := by dsimp [norm2,east];grind

theorem norm_mul (x y : Pt R) : norm2 (cm x y)=norm2 x * norm2 y := by
  dsimp [cm,norm2];grind

theorem norm_sub (x y : Pt R) : norm2 (sub y x)=sqd x y := by
  dsimp [norm2,sub,sqd];grind

def rotMul (a b : Rot R) : Rot R :=
  ⟨cm a.val b.val,by rw [norm_mul,a.property,b.property];grind⟩

theorem rot_comm : ∀ i j x : Rot R,rotMul i (rotMul j x)=rotMul j (rotMul i x) := by
  intro i j x
  apply Subtype.ext
  apply Prod.ext <;> dsimp [rotMul,cm] <;> grind

theorem trans_comm : ∀ i j x : Pt R,sh i (sh j x)=sh j (sh i x) := by
  intro i j x
  apply Prod.ext <;> dsimp [sh] <;> grind

def move (g : Frame R) (z : Pt R) := sh g.2 (cm g.1.val z)

theorem move_rotate (k : Rot R) (g : Frame R) (z : Pt R) :
    move (rotMul k g.1,g.2) z = move g (cm k.val z) := by
  apply Prod.ext <;> dsimp [move,sh,rotMul,cm] <;> grind

theorem move_translate (d : Pt R) (g : Frame R) (z : Pt R) :
    move (g.1,sh (cm g.1.val d) g.2) z = move g (sh d z) := by
  apply Prod.ext <;> dsimp [move,sh,cm] <;> grind

theorem move_window (g : Frame R) (x v : Pt R) (j : Nat) :
    move g (window x v j) = window (move g x) (cm g.1.val v) j := by
  apply Prod.ext <;> dsimp [move,sh,cm,window] <;> grind

theorem move_sqd (g : Frame R) (x y : Pt R) :
    sqd (move g x) (move g y) = sqd x y := by
  have e : sub (move g y) (move g x) = cm g.1.val (sub y x) := by
    apply Prod.ext <;> dsimp [move,sh,cm,sub] <;> grind
  rw [←norm_sub,e,norm_mul,g.1.property,norm_sub];grind
end

structure Averages (R : Type) [Field R] [LE R] where
  km : Mean (Rot R) R
  tm : Mean (Pt R) R
  rot : Invariant rotMul km
  shift : Invariant sh tm

omit [IsStrictOrderedRing R] in
theorem averages (am : Amenable R) : Nonempty (Averages R) := by
  obtain ⟨k,h⟩ := @am (Rot R) (Rot R) ⟨east R, east_unit⟩ (rotMul (R:=R)) rot_comm
  obtain ⟨m,g⟩ := @am (Pt R) (Pt R) ⟨origin R⟩ (sh (R:=R)) trans_comm
  exact ⟨k,m,h,g⟩

variable (μ : Averages R)

def both : Mean (Frame R) R := prod μ.km μ.tm

noncomputable def indicator (B : Pt R → Prop) (z : Pt R) : R := by
  classical
  exact if B z then 0 else 1

noncomputable def X (B : Pt R → Prop) (g : Frame R) (z : Pt R) : R :=
  indicator B (move g z)

noncomputable def corr (μ : Averages R) (B : Pt R → Prop) (x y : Pt R) : R :=
  cov (both μ) (X B) x y

theorem cap (B : Pt R → Prop) (g : Frame R) (z : Pt R) :
    0 ≤ X B g z ∧ X B g z ≤ 1 := by
  unfold X indicator; split <;> grind

theorem bd (B : Pt R → Prop) (x y : Pt R) :
    Bounded (fun g => X B g x * X B g y) := by
  refine ⟨1,fun g=>?_⟩
  have := unit_mul (cap B g x) (cap B g y)
  grind

theorem corr_range (B : Pt R → Prop) (x y : Pt R) : 0≤corr μ B x y ∧ corr μ B x y≤1 := by
  have a := (both μ).mono (fun _=>0) _ (Bounded.const _) (bd B x y)
      (fun g => (unit_mul (cap B g x) (cap B g y)).1)
  have b := (both μ).mono _ (fun _=>1) (bd B x y) (Bounded.const _)
      (fun g => (unit_mul (cap B g x) (cap B g y)).2)
  rw [(both μ).const] at a b
  exact ⟨a,b⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem hits (bad : Prelim.BadColor B) (g : Frame R) (x v : Pt R)
    (u : norm2 v=1) : ∃ j<8,X B g (window x v j)=1 := by
  apply Classical.byContradiction
  intro no
  apply bad.2 (move g x) (cm g.1.val v) (by rw [norm_mul,g.1.property,u];grind)
  intro j j8
  apply Classical.byContradiction
  intro n
  apply no
  refine ⟨j,j8,?_⟩
  unfold X indicator
  rw [move_window,ite_eq_right n]

theorem corr_unit (bad : Prelim.BadColor B) (h : sqd x y=1) : corr μ B x y=0 := by
  have aux : (fun g => X B g x * X B g y) = (fun _ => 0) := by
    funext g
    have u := move_sqd g x y
    have b : ¬(¬B (move g x) ∧ ¬B (move g y)) :=
      fun e => bad.1 _ _ e.1 e.2 (u.trans h)
    unfold X indicator
    split <;> split <;> grind
  unfold corr cov
  rw [aux,(both μ).const]

theorem corr_shift (B : Pt R → Prop) (d x y : Pt R) :
    corr μ B (sh d x) (sh d y)=corr μ B x y := by
  unfold corr cov both
  change μ.km.val _ = μ.km.val _
  apply congrArg μ.km.val
  funext u
  have step := μ.shift (cm u.val d) _ (bound_row (bd B x y) u)
  have eq (z q : Pt R) : X B (u,sh (cm u.val d) q) z = X B (u,q) (sh d z) :=
    congrArg (indicator B) (move_translate d (u,q) z)
  simp only [eq] at step
  exact step

theorem corr_turn (B : Pt R → Prop) (u : Rot R) (x y : Pt R) :
    corr μ B (cm u.val x) (cm u.val y)=corr μ B x y := by
  have step := μ.rot u _ (mean_row μ.tm (bd B x y))
  have eq (k : Rot R) (z q : Pt R) :
      X B (rotMul u k,q) z = X B (k,q) (cm u.val z) :=
    congrArg (indicator B) (move_rotate u (k,q) z)
  unfold sectionMean at step
  simp only [eq] at step
  exact step

theorem corr_delta (B : Pt R → Prop) (x y : Pt R) :
    corr μ B (sub x y) (origin R)=corr μ B x y := by
  have h := corr_shift μ B y (sub x y) (origin R)
  rw [show sh y (sub x y) = x by apply Prod.ext <;> dsimp [sh,sub] <;> grind,
      show sh y (origin R) = y by apply Prod.ext <;> dsimp [sh,origin] <;> grind] at h
  exact h.symm

theorem at_zero (x : Pt R) (h : norm2 x=0) : x=origin R := by
  have p : 0≤x.1^2 := Erdos188.OrderFacts.rule_sq_nonneg
  have q : 0≤x.2^2 := Erdos188.OrderFacts.rule_sq_nonneg
  unfold norm2 at h
  apply Prod.ext
  · dsimp [origin]
    apply Classical.byContradiction
    intro b
    have := Erdos188.OrderFacts.rule_sq_pos b
    grind
  · dsimp [origin]
    apply Classical.byContradiction
    intro b
    have := Erdos188.OrderFacts.rule_sq_pos b
    grind

theorem orbit (same : norm2 x=norm2 y) : ∃ u : Rot R,cm u.val x=y := by
  by_cases a : norm2 x=0
  · have hx := at_zero x a
    have hy := at_zero y (same.symm.trans a)
    refine ⟨⟨east R,east_unit⟩,?_⟩
    rw [hx,hy]
    apply Prod.ext <;> dsimp [cm,east,origin] <;> grind
  let d := norm2 x
  let z := cm y (x.1,-x.2)
  let u : Pt R := (z.1*d⁻¹,z.2*d⁻¹)
  have inv : d*d⁻¹=1 := by dsimp [d];grind
  have eq : cm z x=(y.1*d,y.2*d) := by
    apply Prod.ext <;> dsimp [cm,z,d,norm2] <;> grind
  have eq' : cm u x=y := by
    have e : cm u x=((cm z x).1*d⁻¹,(cm z x).2*d⁻¹) := by
      apply Prod.ext <;> dsimp [cm,u] <;> grind
    rw [e,eq]
    apply Prod.ext <;> dsimp <;> grind
  have n : norm2 u=1 := by
    have h := norm_mul u x
    rw [eq',←same] at h
    have w := congrArg (fun a => a * d⁻¹) h
    change d * d⁻¹ = norm2 u * d * d⁻¹ at w
    grind
  exact ⟨⟨u,n⟩,eq'⟩

theorem corr_radial (B : Pt R → Prop) (same : norm2 x=norm2 y) :
    corr μ B x (origin R)=corr μ B y (origin R) := by
  obtain ⟨u,e⟩ := orbit same
  have h := corr_turn μ B u x (origin R)
  rw [e,show cm u.val (origin R)=origin R by apply Prod.ext <;> dsimp [cm,origin] <;> grind] at h
  exact h.symm


variable {F : R→Prop} (base : Base F)

noncomputable def lift (μ : Averages R) (B : Pt R → Prop) :=
  1-corr μ B (origin R) (origin R)

noncomputable def radialFun (μ : Averages R) (B : Pt R → Prop) (x : Radius.Plane F) : R :=
  corr μ B x.val (origin R) + lift μ B

theorem at_delta (B : Pt R → Prop) (x y : Radius.Plane F) :
    radialFun μ B (delta base x y) = corr μ B x.val y.val + lift μ B := by
  exact congrArg (fun w => w + lift μ B) (corr_delta μ B x.val y.val)

theorem radial (B : Pt R → Prop) : Radial base (radialFun μ B) := by
  constructor
  · change corr μ B (origin R) (origin R)+lift μ B=1
    unfold lift;grind
  · intro x y eq
    exact congrArg (fun w=> w+lift μ B) (corr_radial μ B eq)
  · have h : PSD (fun x y : Radius.Plane F=>corr μ B x.val y.val) :=
      PSD.of_mean (X:=Radius.Plane F) (both μ) (fun g x y=>X B g x.val * X B g y.val)
        (fun x y=>bd B x.val y.val) (fun g=>PSD.rank_one (fun x : Radius.Plane F=> X B g x.val))
    have n : 0 ≤ lift μ B := by
      have := corr_range μ B (origin R) (origin R)
      unfold lift;grind
    have e : (fun x y=>radialFun μ B (delta base x y)) =
        (fun x y : Radius.Plane F=>corr μ B x.val y.val+lift μ B) :=
      funext fun x=>funext fun y=>at_delta μ base B x y
    rw [e]
    exact h.add (PSD.constant n)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem east_mem (base : Base F) : D F (east R) := by
  have n := base.nat 1
  have z := base.nat 0
  rw [Erdos188.OrderFacts.rule_natCast_one] at n
  rw [Erdos188.OrderFacts.rule_natCast_zero] at z
  exact ⟨n,z⟩

theorem rad_unit (bad : Prelim.BadColor B) (base : Base F) :
    radialFun μ B (⟨east R,east_mem base⟩:Radius.Plane F) = lift μ B := by
  change corr μ B (east R) (origin R) + _ = _
  rw [corr_unit μ bad (show sqd (east R) (origin R) = 1 by dsimp [sqd,east,origin];grind)]
  grind

theorem tiny (complete : Complete R) {d:R} (p : 0<d) :
    ∃ z : Radius.Plane F,z≠Radius.origin base ∧ norm2 z.val<d := by
  let h := basicScale complete
  obtain ⟨i,k⟩ := (h.null.square.below d (by grind)).pick
  have hn := base.nat (i+1)
  rw [Erdos188.OrderFacts.rule_natCast_succ] at hn
  have a := Erdos188.OrderFacts.rule_natCast_nonneg (R:=R) (a:=i)
  have f : F (h.val i) := base.inv hn (by grind)
  have e := base.nat 0
  rw [Erdos188.OrderFacts.rule_natCast_zero] at e
  refine ⟨⟨(h.val i,0),f,e⟩,?_,?_⟩
  · intro eq
    have z := congrArg (fun q : Radius.Plane F=>q.val.1) eq
    change h.val i=0 at z
    have := h.pos i
    grind
  · change (h.val i)^2 + 0^2 < d
    grind

def AtOrigin (base : Base F) (φ : Radius.Plane F → R) (c : R) :=
  ∀ ε : R,0<ε → ∃ d : R,0<d ∧ ∀ x : Radius.Plane F,
    x≠Radius.origin base → norm2 x.val<d → c-ε<φ x ∧ φ x<c+ε

theorem constant_range (complete : Complete R) {c : R} (a : AtOrigin base (radialFun μ B) c) :
    0 ≤ c - lift μ B ∧ c - lift μ B ≤ 1 := by
  have bound (ε : R) (ep : 0<ε) : -ε < c-lift μ B ∧ c-lift μ B<1+ε := by
    obtain ⟨d,p,s⟩ := a ε ep
    obtain ⟨z,u,t⟩ := tiny base complete p
    have k := s z u t
    have := corr_range μ B z.val (origin R)
    unfold radialFun at k
    grind
  constructor
  · apply Classical.byContradiction
    intro h
    have := bound (lift μ B - c) (by grind)
    grind
  · apply Classical.byContradiction
    intro h
    have := bound (c-lift μ B-1) (by grind)
    grind

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem del_dis (x y : Radius.Plane F) :
    norm2 (delta base x y).val = sqd x.val y.val := rfl

theorem del_nonzero (x y : Radius.Plane F) (ne : x.val ≠ y.val) :
    delta base x y ≠ Radius.origin base := by
  intro eq
  apply ne
  have k := congrArg Subtype.val eq
  change sub x.val y.val = origin R at k
  have a := congrArg Prod.fst k
  have b := congrArg Prod.snd k
  dsimp [sub,origin] at a b
  apply Prod.ext <;> grind

theorem law_of_regularity (complete : Complete R) (reg : Regularity base)
    (bad : Prelim.BadColor B) : ∃ c,Law (Radius.D F) (both μ) (X B) c := by
  obtain ⟨c,k⟩ := reg _ (radial μ base B)
  have a : AtOrigin base (radialFun μ B) c := by
    intro ε ep
    obtain ⟨d,h,b⟩ := k _ ep
    exact ⟨d,h,fun x=>(b x).1⟩
  refine ⟨c-lift μ B,cap B,fun g x v _ _ u=>hits bad g x v u,
    constant_range μ base complete a,?_⟩
  intro ε ep
  obtain ⟨d,h,b⟩ := k ε ep
  refine ⟨d,h,?_⟩
  intro x y ax ay
  let p : Radius.Plane F := ⟨x,ax⟩
  let q : Radius.Plane F := ⟨y,ay⟩
  have j := b (delta base p q)
  rw [del_dis,at_delta] at j
  change (x ≠ y → sqd x y < d → Within ε (c-lift μ B) (corr μ B x y)) ∧
    (Within d 1 (sqd x y) → corr μ B x y ≤ ε)
  constructor
  · intro ne s
    have l : c-ε < corr μ B x y+lift μ B ∧ corr μ B x y+lift μ B < c+ε :=
      j.1 (del_nonzero base p q ne) s
    unfold Within; grind
  · rintro ⟨l,u⟩
    have t : corr μ B x y+lift μ B < radialFun μ B (⟨east R,east_mem base⟩ : Radius.Plane F)+ε :=
      j.2 l u ⟨east R,east_mem base⟩ east_unit
    rw [rad_unit μ bad base] at t
    grind

theorem no_color (complete : Complete R) (reg : Regularity base)
    (bad : Prelim.BadColor B) : False := by
  obtain ⟨m⟩ := averages (R:=R) (fun act comm=>amenable complete act comm)
  obtain ⟨c,law⟩ := law_of_regularity m base complete reg bad
  obtain ⟨V,h,u⟩ := base_directions base complete
  exact Sweep.no_model complete (base_dense base complete) (additive_base base)
    (V:=V) h u (base_approximation base complete law)

theorem refute {P : Type} (chart : Prelim.Chart P R)
    (complete : Complete R) (reg : Regularity base) : ¬Prelim.FrozenAtEight chart := by
  intro f
  obtain ⟨b,h⟩ := Prelim.chart_of_frozen chart f
  exact no_color base complete reg h

end Erdos188.Radius.Station
