import Conjectures.Cuts.Refute2dd41a34ed2b63d053bc4aa9.Erdos188Geo09

-- ObstacleColors.lean
/-! Connectivity of affine zero-cycle complements as a local constancy
statement. This form will be used both for continuations through charts
and for choosing actual tagged chain representatives. -/
namespace Erdos188
namespace Obstacle

open Chain Charge GridGeometry Shrink
open Mixed Mixed.Coordinates Mixed.Link
open Mixed.Coordinates (Close)


variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {K H G : State R → Prop} {p q : State R}
variable {D B : P3 R → Prop} {x y z : P3 R} {r d : R} {s t : List (P3 R)}
  {k : Nat} {c u v : Chain (P3 R)}

open East

def Segment (D : P3 R → Prop) (x y : P3 R) :=
  ∀ a, 0 ≤ a → a ≤ 1 → D (blend a x y)

def Open3 (D : P3 R → Prop) :=
  ∀ x, D x → ∀ f, Lim3 f x → Tail (fun i => D (f i))

def Varies (D : P3 R → Prop) (c : P3 R → Bool) :=
  ∀ x, D x → ∀ f, Lim3 f x → (∀ n, D (f n)) → Tail (fun i => c (f i)=c x)

def ConstantOn (D : P3 R → Prop) (c : P3 R → Bool) :=
  ∀ x, D x → ∀ y, D y → c x = c y

def Connected (D : P3 R → Prop) :=
  ∀ c, Varies D c → ConstantOn D c

def Mid (D : P3 R → Prop) (K : State R → Prop) (x : P3 R) :=
  D x ∧ ¬K (rep x)

def Box (x : P3 R) (r : R) (y : P3 R) := InBox r (rep x) (rep y)
def OpenBox (x : P3 R) (r : R) (y : P3 R) := Coordinates.Close r (rep x) (rep y)

theorem interval_constant (complete : Complete R) {a b : R} (e : a ≤ b)
    (f : R → Bool)
    (localEq : ∀ x, a ≤ x → x ≤ b → ∀ u, Lim u x → (∀ n, a ≤ u n ∧ u n ≤ b) →
      Tail (fun i => f (u i)=f x)) : f a=f b := by
  let A := fun x => a ≤ x ∧ x ≤ b ∧ f a=f x
  obtain ⟨x,ub,approx⟩ := complete A ⟨a,by unfold A; grind⟩ ⟨b,fun _ h => h.2.1⟩
  have ax := ub a (by unfold A; grind)
  have xb : x ≤ b := by
    apply Classical.byContradiction
    intro n
    obtain ⟨y,z,t⟩ := approx b (by grind)
    exact Std.lt_irrefl (Std.lt_of_lt_of_le t z.2.1)
  let t := basicScale complete
  have choose i : ∃ y, A y ∧ x-t.val i < y :=
    approx _ (by have := t.pos i; grind)
  let u := fun i => Classical.choose (choose i)
  have h i : A (u i) ∧ x-t.val i < u i := Classical.choose_spec (choose i)
  have l : Lim u x := by
    intro ε ep
    apply (t.null.below _ ep).map
    intro i d
    have b := ub _ (h i).1
    have z := (h i).2
    grind
  obtain ⟨i,c⟩ := (localEq _ ax xb u l (fun j => ⟨(h j).1.1,(h j).1.2.1⟩)).pick
  have eq := (h i).1.2.2.trans c
  by_cases same : x=b
  · exact same ▸ eq
  have lt : 0 < b-x := by grind
  obtain ⟨n,k⟩ := t.null.below _ lt
  let v := fun j => x+t.val (n+j)
  have vlim : Lim v x := by
    have u := (Lim.const x).add (t.null.subseq (σ:=fun i => n+i) (fun i => Nat.le_add_left i n))
    exact (show x+0=x by grind) ▸ u
  have within (j) : a ≤ v j ∧ v j ≤ b := by
    have c := k (n+j) (by omega)
    have p := t.pos (n+j)
    unfold v
    grind
  obtain ⟨j,z⟩ := (localEq _ ax xb v vlim within).pick
  have m := ub _ ⟨(within j).1,(within j).2,eq.trans z.symm⟩
  have p := t.pos (n+j)
  unfold v at m
  grind

theorem segment_constant (complete : Complete R) {col : P3 R → Bool}
    (h : Varies D col) (l : Segment D x y) : col x=col y := by
  have loc (a : R) (m : 0 ≤ a) (n : a ≤ 1) (u : Nat → R) (lim : Lim u a)
      (inside : ∀ i, 0 ≤ u i ∧ u i ≤ 1) :
      Tail (fun i => col (blend (u i) x y)=col (blend a x y)) := by
    have j := (Lim.const 1).sub lim
    exact h _ (l _ m n) _ ⟨(lim.mul (Lim.const _)).add (j.mul (Lim.const _)),
      (lim.mul (Lim.const _)).add (j.mul (Lim.const _)),
      (lim.mul (Lim.const _)).add (j.mul (Lim.const _))⟩
      (fun i => l _ (inside i).1 (inside i).2)
  have e := interval_constant complete (by grind : (0:R) ≤ 1) (fun a => col (blend a x y)) loc
  have a : blend 0 x y=y := by
    unfold blend plus times
    apply Prod.ext
    · simp only; grind
    · apply Prod.ext <;> simp only <;> grind
  have b : blend 1 x y=x := by
    unfold blend plus times
    apply Prod.ext
    · simp only; grind
    · apply Prod.ext <;> simp only <;> grind
  rw [a,b] at e
  exact e.symm

theorem Convex.connected (complete : Complete R) (dc : Convex D) :
    Connected D := fun _ h _ m _ n => segment_constant complete h (dc _ m _ n)

omit [IsStrictOrderedRing R] in
theorem varies_on {col : P3 R → Bool} (h : Varies D col)
    (sub : ∀ x, B x → D x) : Varies B col :=
  fun _ m _ l u => h _ (sub _ m) _ l (fun i => sub _ (u i))


theorem rep_lim {f : Nat → P3 R} (l : Lim3 f x) :
    StateLim (fun n => rep (f n)) (rep x) := ⟨l.x,l.y,l.z,Lim.const _⟩

omit [IsStrictOrderedRing R] in
theorem xyz_lim {f : Nat → State R} (l : StateLim f p) :
    Lim3 (fun n => xyz (f n)) (xyz p) := ⟨l.x,l.y,l.v⟩

omit [IsStrictOrderedRing R] in
theorem Open3.both (a : Open3 D) (b : Open3 B) :
    Open3 (fun x => D x ∧ B x) := fun _ h _ l => (a _ h.1 _ l).both (b _ h.2 _ l)

theorem Open3.box (complete : Complete R) (o : Open3 D) (m : D x) :
    ∃ r, 0 < r ∧ ∀ y, Box x r y → D y := by
  have op : StateOpen (fun p => D (xyz p)) := fun p h f l => o _ h _ (xyz_lim l)
  obtain ⟨r,rp,sub⟩ := op.ball complete (p:=rep x) m
  refine ⟨r/2,by grind,?_⟩
  intro y z
  apply sub (rep y)
  unfold Box InBox Band at z
  unfold Coordinates.Close Within
  grind

theorem box_open (x : P3 R) (r : R) : Open3 (OpenBox x r) :=
  fun _ m _ l => close_open (rep x) r _ m _ (rep_lim l)

theorem box_self (x : P3 R) (rp : 0 < r) : OpenBox x r x := Coordinates.Close.self _ rp

theorem box_inside {y : P3 R} (m : OpenBox x r y) : Box x r y := m.box

theorem mid_open (o : Open3 D) (h : ClosedSet K) : Open3 (Mid D K) :=
  o.both (fun _ n _ l => Perfect.open_outside h _ n _ (rep_lim l))

def Ends (x y : P3 R) : Chain (P3 R) := (Chain.sum (gen [x]) (gen [y]))

omit [Field R] [LinearOrder R] [IsStrictOrderedRing R] in
theorem ends_cycle (x y : P3 R) : (Chain.Same (bd (Ends x y)) (zero)) := by
  intro f
  simp [Ends,bd,lin,faces,cone,eval]

theorem point_fixed (x : P3 R) : mean [x]=x := by
  unfold mean
  simp only [pointsum, List.length_cons, List.length_nil,plus,times,
    Erdos188.OrderFacts.rule_natCast_succ,Erdos188.OrderFacts.rule_natCast_zero]
  apply Prod.ext
  · simp only; grind
  · apply Prod.ext <;> simp only <;> grind

theorem point_sd (x : P3 R) : (Chain.Same (sd mean 1 (gen [x])) (gen [x])) := by
  rw [sd_one_succ,sd_zero,point_fixed]
  intro f
  simp [faces,cone,lin,eval]

theorem ends_fixed (x y : P3 R) (n : Nat) :
    (Chain.Same (refineN mean 1 n (Ends x y)) (Ends x y)) := by
  induction n with
  | zero => exact Same.refl _
  | succ n ih => exact (ih.lin_map _).trans ((point_sd x).add (point_sd y))

def LineFill (D : P3 R → Prop) (K : State R → Prop) (x y : P3 R) :=
  ∃ c, All (Safe D K 2) c ∧ (Chain.Same (bd c) (Ends x y))

theorem line_iff : LineFill D K x y ↔ Solution D 1 (Ends x y) K := by
  constructor
  · rintro ⟨c,h,e⟩
    exact ⟨0,c,h,e⟩
  · rintro ⟨n,c,h,e⟩
    exact ⟨c,h,e.trans (ends_fixed _ _ n)⟩

omit [IsStrictOrderedRing R] in
theorem LineFill.refl (D : P3 R → Prop) (K : State R → Prop) (x : P3 R) :
    LineFill D K x x := ⟨zero,trivial,(add_self _).symm⟩

omit [IsStrictOrderedRing R] in
theorem LineFill.step (a : LineFill D K x y) (b : LineFill D K y z) : LineFill D K x z := by
  obtain ⟨c,m,g⟩ := a
  obtain ⟨u,n,h⟩ := b
  refine ⟨(Chain.sum (c) (u)),⟨m,n⟩,(g.add h).trans ?_⟩
  intro f
  simp [Ends,eval]

omit [IsStrictOrderedRing R] in
theorem LineFill.sym (a : LineFill D K x y) : LineFill D K y x := by
  obtain ⟨c,m,g⟩ := a
  refine ⟨c,m,g.trans ?_⟩
  intro f
  simp [Ends,eval,Bool.xor_comm]


theorem line_near (complete : Complete R) (ck : ClosedSet K)
    (mx : Mid D K x) {f : Nat → P3 R} (l : Lim3 f x) (sub : ∀ n, D (f n)) :
    Tail (fun i => LineFill D K x (f i)) := by
  obtain ⟨r,rp,s⟩ := (Perfect.open_outside ck).ball complete mx.2
  have a : 0 < r/2 := by grind
  apply ((rep_lim l).near _ a).map
  intro i z
  refine ⟨gen [x,f i],?_,?_⟩
  · refine ⟨rfl,?_,InBox (r/2) (rep x),box_closed _ _,box_convex _ _,?_,?_⟩
    · simp [InList,mx.1,sub]
    · simp [InList,(Coordinates.Close.self (rep x) a).box,z.box]
    · intro p m
      apply s p
      unfold InBox Band at m
      unfold Coordinates.Close Within
      grind
  · intro h
    simp [bd,lin,faces,cone,eval,Ends,Bool.xor_comm]

noncomputable def reach_color (D : P3 R → Prop) (K : State R → Prop)
    (x y : P3 R) : Bool := by
  classical
  exact decide (LineFill D K x y)

omit [IsStrictOrderedRing R] in
theorem reach_iff : reach_color D K x y = true ↔ LineFill D K x y := by
  classical
  simp [reach_color]

theorem reached (complete : Complete R) (ck : ClosedSet K) (x : P3 R) :
    Varies (Mid D K) (reach_color D K x) := by
  intro y m f l sub
  apply (line_near complete ck m l (fun i => (sub i).1)).map
  intro i e
  apply Bool.eq_iff_iff.mpr
  rw [reach_iff,reach_iff]
  exact ⟨fun a => a.step e.sym,fun a => a.step e⟩

theorem line_of_connected (complete : Complete R) (ck : ClosedSet K)
    (conn : Connected (Mid D K)) (mx : Mid D K x) (my : Mid D K y) : LineFill D K x y :=
  reach_iff.mp ((conn _ (reached complete ck x) y my x mx).trans
    (reach_iff.mpr (LineFill.refl _ _ _)))

def colorTest (col : P3 R → Bool) : List (P3 R) → Bool
  | [x] => col x
  | _ => false

theorem LineFill.const (complete : Complete R) (dc : Convex D)
    {col : P3 R → Bool} (lc : Varies (Mid D K) col)
    (h : LineFill D K x y) : col x = col y := by
  obtain ⟨u,g,e⟩ := h
  have off (s) (m : Safe D K 2 s) : eval (colorTest col) (faces s) = false := by
    obtain ⟨l,i,B,_,b,j,d⟩ := m
    obtain ⟨v,w,rfl⟩ : ∃ v w, s = [v,w] := by
      cases s with
      | nil => simp at l
      | cons v s =>
        cases s with
        | nil => simp at l
        | cons w t =>
          have : t=[] := by simp at l; exact l
          exact ⟨v,w,by rw [this]⟩
    have k : col v=col w := by
      apply segment_constant complete lc
      intro a m n
      exact ⟨dc v (i _ (.head _)) w (i _ (.tail _ (.head _))) a m n,
        d _ (b v (j _ (.head _)) w (j _ (.tail _ (.head _))) a m n)⟩
    simp [faces,cone,lin,eval,colorTest,k]
  have z := g.annihilate _ off
  rw [←eval_lin] at z
  have a := e (colorTest col)
  unfold bd at a
  rw [z] at a
  simp [Ends,eval,colorTest] at a
  exact a

theorem delete_by_components (complete : Complete R) (dc : Convex D) (co : CompactSet K)
    (small : ∀ H, CompactSet H → Joined H → (∃ p, H p) →
      (∀ p, H p → K p) → Connected (Mid D H)) : Connected (Mid D K) := by
  intro col lc x mx y my
  apply LineFill.const complete dc lc
  apply line_iff.mpr
  refine reduce_to_connected (k:=1) (c:=Ends x y) complete dc mx.1 (by decide) ⟨rfl,rfl⟩
    ⟨?_,?_⟩ (ends_cycle x y) co ?_
  · intro a ha; have e := List.mem_singleton.mp ha; exact e.symm ▸ mx.1
  · intro a ha; have e := List.mem_singleton.mp ha; exact e.symm ▸ my.1
  intro H ch joined ne sub
  apply line_iff.mp
  exact line_of_connected complete ch.closed (small _ ch joined ne sub)
    ⟨mx.1,fun m => mx.2 (sub _ m)⟩ ⟨my.1,fun m => my.2 (sub _ m)⟩

end Obstacle
end Erdos188

-- ObstacleSlices.lean
/-! Every compact set with at most one point on each two-dimensional
slice of a box can be bypassed. The direction of slicing may vary
between different connected components of the same compact set. -/
namespace Erdos188
namespace Obstacle

open Chain Charge GridGeometry Shrink
open Mixed Mixed.Coordinates Mixed.Link
open Mixed.Coordinates (Close)


variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {K H G : State R → Prop} {p q : State R}
variable {D B : P3 R → Prop} {x y z : P3 R} {r d : R} {s t : List (P3 R)}
  {k : Nat} {c u v : Chain (P3 R)}

open East

variable {a b t u v : R} {j : Bool} {col : P3 R → Bool}
section
omit [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def put (j : Bool) (a b t : R) : P3 R := if j then (a,t,b) else (a,b,t)
def level (j : Bool) (x : P3 R) := if j then x.2.1 else x.2.2
def across (j : Bool) (x : P3 R) := if j then x.2.2 else x.2.1

theorem reconstruct (j : Bool) (x : P3 R) : put j x.1 (across j x) (level j x) = x := by
  cases j <;> rfl

theorem put_level (j : Bool) (a b t : R) : level j (put j a b t)=t := by
  cases j <;> rfl

theorem put_inj {a b a' b' t : R} (e : put j a b t=put j a' b' t) : a=a' ∧ b=b' := by
  cases j <;> simp [put] at e <;> exact e

end

omit [IsStrictOrderedRing R] in
theorem put_lim (j : Bool) {f g h : Nat → R} (l : Lim f a) (m : Lim g b) (n : Lim h t) :
    Lim3 (fun i => put j (f i) (g i) (h i)) (put j a b t) := by
  cases j
  · exact ⟨l,m,n⟩
  · exact ⟨l,n,m⟩

theorem put_box (rp : 0 < r) (j : Bool) (x : P3 R) (a b t : R) :
    Box x r (put j a b t) ↔ Band r x.1 a ∧ Band r (across j x) b ∧ Band r (level j x) t := by
  cases j <;> simp [Box,rep,InBox,Band,put,level,across] <;> grind

theorem band_constant (complete : Complete R) (f : R → Bool)
    (localEq : ∀ z, Band r t z → ∀ u, Lim u z → (∀ n, Band r t (u n)) →
      Tail (fun i => f (u i)=f z)) (ha : Band r t a) (hb : Band r t b) : f a=f b := by
  have low (z) (m : Band r t z) : f (t-r)=f z := by
    apply interval_constant complete m.1
    intro p h k s l ins
    exact localEq p ⟨h,Std.le_trans k m.2⟩ s l
      (fun n => ⟨(ins n).1,Std.le_trans (ins n).2 m.2⟩)
  exact (low _ ha).symm.trans (low _ hb)

omit [IsStrictOrderedRing R] in
theorem eventual_color {f : Nat → P3 R} (lc : Varies D col)
    (m : D x) (l : Lim3 f x) (sub : Tail (fun i => D (f i))) :
    Tail (fun i => col (f i)=col x) := by
  obtain ⟨n,h⟩ := sub
  let σ := fun i => n+i
  have late : Later σ := fun i => Nat.le_add_left _ _
  have t : Lim3 (fun i => f (σ i)) x := ⟨l.x.subseq late,l.y.subseq late,l.z.subseq late⟩
  obtain ⟨k,g⟩ := lc _ m _ t (fun i => h _ (Nat.le_add_right _ _))
  refine ⟨n+k,?_⟩
  intro i hi
  have eq := g (i-n) (by omega)
  change col (f (σ (i-n)))=col x at eq
  rw [show σ (i-n)=i by unfold σ;omega] at eq
  exact eq

def Slices (K : State R → Prop) (j : Bool) :=
  ∀ x y, K (rep x) → K (rep y) → level j x=level j y → x=y

def Row (K : State R → Prop) (j : Bool) (t a : R) :=
  ∀ b, ¬K (rep (put j a b t))

def Column (K : State R → Prop) (j : Bool) (t b : R) :=
  ∀ a, ¬K (rep (put j a b t))

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem no_cross (s : Slices K j) (m : ¬K (rep (put j a b t))) :
    Row K j t a ∨ Column K j t b := by
  by_cases h : ∀ v, ¬K (rep (put j a v t))
  · exact .inl h
  obtain ⟨v,n⟩ := Classical.not_forall.mp h
  have z := Classical.byContradiction n
  right
  intro u q
  have k := s _ _ z q (by rw [put_level,put_level])
  exact m ((put_inj k).2 ▸ z)

theorem skip (rp : 0 < r) (center a : R) : ∃ b, Band r center b ∧ b ≠ a := by
  by_cases e : a=center
  · exact ⟨center+r,by unfold Band; grind⟩
  · exact ⟨center,by unfold Band; grind⟩

theorem rail (s : Slices K j) (rp : 0 < r) (x : P3 R) (t : R) :
    ∃ a b, Band r x.1 a ∧ Band r (across j x) b ∧ Row K j t a ∧ Column K j t b := by
  by_cases h : ∃ a b, K (rep (put j a b t))
  · obtain ⟨a,b,q⟩ := h
    obtain ⟨u,m,n⟩ := skip rp x.1 a
    obtain ⟨v,l,z⟩ := skip rp (across j x) b
    exact ⟨u,v,m,l,fun _ k => n (put_inj (s _ _ k q (by rw [put_level,put_level]))).1,
      fun _ k => z (put_inj (s _ _ k q (by rw [put_level,put_level]))).2⟩
  exact ⟨x.1,across j x,by unfold Band;grind,by unfold Band;grind,
    fun _ k => h ⟨_,_,k⟩,fun _ k => h ⟨_,_,k⟩⟩


theorem row_color (complete : Complete R) (rp : 0 < r)
    (lc : Varies (Mid (Box x r) K) col) (ht : Band r (level j x) t)
    (ha : Band r x.1 a) (hb : Band r (across j x) b) (hv : Band r (across j x) v)
    (ok : Row K j t a) : col (put j a b t)=col (put j a v t) := by
  have m (y) (h : Band r (across j x) y) : Mid (Box x r) K (put j a y t) :=
    ⟨(put_box rp _ _ _ _ _).mpr ⟨ha,h,ht⟩,ok _⟩
  exact band_constant complete (fun z => col (put j a z t))
    (fun z e _ l sub => lc _ (m z e) _ (put_lim j (Lim.const _) l (Lim.const _))
      (fun i => m _ (sub i))) hb hv

theorem column_color (complete : Complete R) (rp : 0 < r)
    (lc : Varies (Mid (Box x r) K) col) (ht : Band r (level j x) t)
    (ha : Band r x.1 a) (hb : Band r (across j x) b) (hu : Band r x.1 u)
    (ok : Column K j t b) : col (put j a b t)=col (put j u b t) := by
  have m (y) (h : Band r x.1 y) : Mid (Box x r) K (put j y b t) :=
    ⟨(put_box rp _ _ _ _ _).mpr ⟨h,hb,ht⟩,ok _⟩
  exact band_constant complete (fun z => col (put j z b t))
    (fun z e _ l sub => lc _ (m z e) _ (put_lim j l (Lim.const _) (Lim.const _))
      (fun i => m _ (sub i))) ha hu

theorem slice_value (complete : Complete R) (rp : 0 < r)
    (s : Slices K j) (lc : Varies (Mid (Box x r) K) col) (t : R) :
    ∃ b : Bool, ∀ a v, Mid (Box x r) K (put j a v t) → col (put j a v t)=b := by
  obtain ⟨u,w,hu,hw,row,column⟩ := rail s rp x t
  refine ⟨col (put j u w t),?_⟩
  intro a v m
  obtain ⟨ha,hv,ht⟩ := (put_box rp _ _ _ _ _).mp m.1
  rcases no_cross s m.2 with y|y
  · exact (row_color complete rp lc ht ha hv hw y).trans
      (column_color complete rp lc ht ha hw hu column)
  · exact (column_color complete rp lc ht ha hv hu y).trans
      (row_color complete rp lc ht hu hv hw row)

theorem slice_connected (complete : Complete R) (rp : 0 < r)
    (ck : ClosedSet K) (s : Slices K j) (x : P3 R) : Connected (Mid (Box x r) K) := by
  intro col lc
  let g := fun t => Classical.choose (slice_value complete rp s lc t)
  have val (t a b : R) (k : Mid (Box x r) K (put j a b t)) :
      col (put j a b t) = g t := Classical.choose_spec (slice_value complete rp s lc t) _ _ k
  have stable (t : R) (ht : Band r (level j x) t) (f : Nat → R)
      (l : Lim f t) (sub : ∀ n, Band r (level j x) (f n)) :
      Tail (fun i => g (f i)=g t) := by
    obtain ⟨a,b,ha,hb,row,_⟩ := rail s rp x t
    have m : Mid (Box x r) K (put j a b t) :=
      ⟨(put_box rp _ _ _ _ _).mpr ⟨ha,hb,ht⟩,row _⟩
    have lim := put_lim j (Lim.const a) (Lim.const b) l
    have e : Tail (fun i => Mid (Box x r) K (put j a b (f i))) :=
      (Perfect.open_outside ck _ m.2 _ (rep_lim lim)).map
        (fun i n => ⟨(put_box rp _ _ _ _ _).mpr ⟨ha,hb,sub i⟩,n⟩)
    exact (e.both (eventual_color lc m lim e)).map
      (fun i p => (val _ _ _ p.1).symm.trans (p.2.trans (val _ _ _ m)))
  have read (y) (m : Mid (Box x r) K y) :
      col y = g (level j y) ∧ Band r (level j x) (level j y) := by
    have h : Mid (Box x r) K (put j y.1 (across j y) (level j y)) := by
      rw [reconstruct]
      exact m
    have eq := val _ _ _ h
    rw [reconstruct] at eq
    exact ⟨eq,((put_box rp _ _ _ _ _).mp h.1).2.2⟩
  intro y m z n
  exact (read y m).1.trans ((band_constant complete g stable
    (read y m).2 (read z n).2).trans (read z n).1.symm)

/-- Separate direction choices on uncountably many components are
allowed. No uniform monotonicity over the whole closed obstacle. -/
theorem box_connected (complete : Complete R) (rp : 0 < r) (co : CompactSet K)
    (each : ∀ H, CompactSet H → Joined H → (∃ p, H p) →
      (∀ p, H p → K p) → ∃ j, Slices H j) (x : P3 R) : Connected (Mid (Box x r) K) := by
  apply delete_by_components complete (box_convex _ _) co
  intro H h k m sub
  obtain ⟨j,u⟩ := each _ h k m sub
  exact slice_connected complete rp h.closed u x

end Obstacle
end Erdos188

-- ObstacleMask.lean
/-! Connectivity through finitely many closed, locally bypassable
obstacles. A patch may itself be closed. It only needs to contain an
open neighborhood. This allows closed chart boxes throughout. -/
namespace Erdos188
namespace Obstacle

open Chain Charge GridGeometry Shrink
open Mixed Mixed.Coordinates Mixed.Link
open Mixed.Coordinates (Close)


variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {K H G : State R → Prop} {p q : State R}
variable {D B : P3 R → Prop} {x y z : P3 R} {r d : R} {s t : List (P3 R)}
  {k : Nat} {c u v : Chain (P3 R)}

open East

def Dense (M : P3 R → Prop) :=
  ∀ D, Open3 D → (∃ x, D x) → ∃ y, D y ∧ M y

def InMask (D M : P3 R → Prop) (x : P3 R) := D x ∧ M x

def LocalPass (M : P3 R → Prop) :=
  ∀ D, Open3 D → ∀ x, D x → ∃ W B, Open3 W ∧ W x ∧ (∀ y, W y → B y) ∧
    (∀ y, B y → D y) ∧ Connected (InMask B M)

structure Mask (M : P3 R → Prop) : Prop where
  op : Open3 M
  dense : Dense M
  pass : ∀ D, Open3 D → Connected D → Connected (InMask D M)

variable {M N : P3 R → Prop} {col : P3 R → Bool}

theorem varies_neighborhood (complete : Complete R) (h : Varies D col)
    (m : D x) : ∃ W, Open3 W ∧ W x ∧ ∀ y, D y → W y → col y=col x := by
  let t := basicScale complete
  by_cases g : ∃ i, ∀ y, D y → OpenBox x (t.val i) y → col y=col x
  · obtain ⟨i,q⟩ := g
    exact ⟨_,box_open _ _,box_self _ (t.pos i),q⟩
  have pick (i : Nat) : ∃ y, D y ∧ OpenBox x (t.val i) y ∧ col y≠col x := by
    apply Classical.byContradiction
    intro n
    exact g ⟨i,fun y m k => Classical.byContradiction (fun bad => n ⟨y,m,k,bad⟩)⟩
  let f := fun i => Classical.choose (pick i)
  have s i : D (f i) ∧ OpenBox x (t.val i) (f i) ∧ col (f i)≠col x :=
    Classical.choose_spec (pick i)
  have l : StateLim (fun i => rep (f i)) (rep x) :=
    (state_const _).transfer t.null (fun i => (s i).2.1)
  obtain ⟨n,e⟩ := (h x m f (xyz_lim l) (fun i => (s i).1)).pick
  exact ((s n).2.2 e).elim

def Reads (D M : P3 R → Prop) (col : P3 R → Bool) (x : P3 R) (b : Bool) :=
  ∃ W, Open3 W ∧ W x ∧ (∀ y, W y → D y) ∧ (∀ y, W y → M y → col y=b)

omit [IsStrictOrderedRing R] in
theorem Reads.unique {a b : Bool} (d : Dense M) (r : Reads D M col x a)
    (s : Reads D M col x b) : a=b := by
  obtain ⟨U,o,h,_,f⟩ := r
  obtain ⟨V,i,k,_,g⟩ := s
  obtain ⟨y,⟨u,v⟩,m⟩ := d _ (o.both i) ⟨x,h,k⟩
  exact (f _ u m).symm.trans (g _ v m)

omit [IsStrictOrderedRing R] in
theorem Reads.exists (d : Dense M) (pass : LocalPass M)
    (o : Open3 D) (h : Varies (InMask D M) col) (m : D x) :
    ∃ b, Reads D M col x b := by
  obtain ⟨W,B,op,hx,w,sub,j⟩ := pass D o x m
  obtain ⟨y,e,n⟩ := d _ op ⟨x,hx⟩
  refine ⟨col y,W,op,hx,fun _ m => sub _ (w _ m),?_⟩
  intro z u v
  exact j col (varies_on h (fun _ m => ⟨sub _ m.1,m.2⟩)) z ⟨w z u,v⟩ y ⟨w y e,n⟩

omit [IsStrictOrderedRing R] in
theorem mask_of_local (o : Open3 M) (d : Dense M) (p : LocalPass M) : Mask M := by
  refine ⟨o,d,?_⟩
  intro D op conn col h
  classical
  let ext := fun x => if m : D x then Classical.choose (Reads.exists d p op h m) else false
  have ok (x) (m : D x) : Reads D M col x (ext x) := by
    unfold ext
    rw [dite_eq_left m]
    exact Classical.choose_spec (Reads.exists d p op h m)
  have lc : Varies D ext := by
    intro x m f l sub
    obtain ⟨W,j,k,s,u⟩ := ok x m
    apply (j x k _ l).map
    intro i e
    exact (ok _ (sub i)).unique d ⟨W,j,e,s,u⟩
  have agree (x) (m : InMask D M x) : col x=ext x := by
    obtain ⟨_,_,a,_,f⟩ := ok x m.1
    exact f _ a m.2
  intro x mx y my
  exact (agree _ mx).trans ((conn _ lc _ mx.1 _ my.1).trans (agree _ my).symm)

omit [IsStrictOrderedRing R] in
theorem Mask.both (a : Mask M) (b : Mask N) : Mask (fun x => M x ∧ N x) := by
  refine ⟨a.op.both b.op,?_,?_⟩
  · intro D o h
    obtain ⟨x,m,n⟩ := a.dense _ o h
    obtain ⟨y,⟨u,v⟩,z⟩ := b.dense _ (o.both a.op) ⟨x,m,n⟩
    exact ⟨y,u,v,z⟩
  · intro D o h
    have c := b.pass (InMask D M) (o.both a.op) (a.pass _ o h)
    have e : InMask D (fun x => M x ∧ N x)=InMask (InMask D M) N := by
      funext x
      exact propext (and_assoc.symm)
    rw [e]
    exact c

omit [IsStrictOrderedRing R] in
theorem Mask.total : Mask (fun _ : P3 R => True) := by
  refine ⟨fun _ _ _ _ => ⟨0,fun _ _ => trivial⟩,?_,?_⟩
  · rintro D _ ⟨x,m⟩; exact ⟨x,m,trivial⟩
  · intro D o h
    have e : InMask D (fun _ => True)=D := by funext x; exact propext (and_iff_left trivial)
    rw [e]
    exact h


section
omit [IsStrictOrderedRing R]

theorem Mask.finite (M : Nat → P3 R → Prop) (n : Nat) (a : ∀ i < n, Mask (M i)) :
    Mask (fun x => ∀ i < n, M i x) := by
  induction n with
  | zero =>
    have e : (fun x => ∀ i < 0, M i x) = (fun _ => True) := by funext; simp
    rw [e]
    exact Mask.total
  | succ n ih =>
    have e : (fun x => ∀ i < n+1, M i x) = (fun x => (∀ i < n, M i x) ∧ M n x) := by
      funext x
      apply propext
      constructor
      · exact fun h => ⟨fun _ m => h _ (by omega),h _ (by omega)⟩
      · rintro ⟨u,v⟩ i e
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ e) with l|k
        · exact u i l
        · exact k.symm ▸ v
    rw [e]
    exact (ih (fun i h => a i (by omega))).both (a n (by omega))

def Regular (f : P3 R → P3 R) := ∀ u x, Lim3 u x → Lim3 (fun i => f (u i)) (f x)

theorem Mask.pullback (m : Mask M) {f g : P3 R → P3 R} (cf : Regular f)
    (cg : Regular g) (fg : ∀ x, f (g x)=x) (gf : ∀ x, g (f x)=x) :
    Mask (fun x => M (f x)) := by
  refine ⟨fun x mx u l => m.op _ mx _ (cf _ _ l),?_,?_⟩
  · rintro D o ⟨x,h⟩
    have op : Open3 (fun x => D (g x)) := fun _ z _ l => o _ z _ (cg _ _ l)
    obtain ⟨y,d,z⟩ := m.dense _ op ⟨f x,by simp only [gf]; exact h⟩
    exact ⟨g y,d,by simp only [fg];exact z⟩
  · intro D o con col h
    have op : Open3 (fun x => D (g x)) := fun _ z _ l => o _ z _ (cg _ _ l)
    have c : Connected (fun x => D (g x)) := by
      intro b lb x mx y my
      have lc : Varies D (fun p => b (f p)) := by
        intro p mp u l s
        exact lb (f p) (by simp only [gf];exact mp) _ (cf _ _ l)
          (fun i => by simp only [gf]; exact s i)
      have e : b (f (g x))=b (f (g y)) := con _ lc _ mx _ my
      rw [fg,fg] at e
      exact e
    have lc : Varies (InMask (fun x => D (g x)) M) (fun x => col (g x)) := by
      intro p m u l z
      exact h (g p) ⟨m.1,by simp only [fg];exact m.2⟩ _ (cg _ _ l)
        (fun i => ⟨(z i).1,by simp only [fg]; exact (z i).2⟩)
    intro x mx y my
    have e : col (g (f x))=col (g (f y)) := m.pass _ op c _ lc (f x)
      ⟨by simp only [gf];exact mx.1,mx.2⟩ (f y) ⟨by simp only [gf];exact my.1,my.2⟩
    rw [gf,gf] at e
    exact e

end

end Obstacle
end Erdos188

-- ObstaclePair.lean
/-!
The contact of two consecutive physical marks. Use their midpoint,
the slope in the east chart, and a box small enough that the horizontal
component of the unit direction is larger than the box radius.
-/
namespace Erdos188
namespace Obstacle

open Chain Charge GridGeometry Shrink
open Mixed Mixed.Coordinates Mixed.Link
open Mixed.Coordinates (Close)


variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {K H G : State R → Prop} {p q : State R}
variable {D B : P3 R → Prop} {x y z : P3 R} {r d : R} {s t : List (P3 R)}
  {k : Nat} {c u v : Chain (P3 R)}

open East UnitPairSigns
variable {C O : Pt R → Prop}

def step (s : Root R) (x : P3 R) : Pt R := (encode s x).2

def place (s : Root R) (a : R) (p : State R) : Pt R :=
  move p.1 (step s (xyz p)) a

def minus (s : Root R) := place s (-(1/2))
def plusMark (s : Root R) := place s (1/2)

def contact (s : Root R) (C : Pt R → Prop) (p : State R) :=
  C (minus s p) ∧ C (plusMark s p)

theorem place_cont (s : Root R) (a : R) : Continuous (place s a) := by
  intro f p h
  have e := (xyz_lim h).encode_lim s
  exact ⟨h.x.add ((Lim.const a).mul e.v),h.y.add ((Lim.const a).mul e.w)⟩

theorem contact_closed (s : Root R) (cc : PointClosed C) : ClosedSet (contact s C) := by
  intro f p h k
  obtain ⟨a,b⟩ := place_cont s (-(1/2)) _ _ h
  obtain ⟨e,d⟩ := place_cont s (1/2) _ _ h
  exact ⟨cc (fun n => minus s (f n)) _ a b (fun i => (k i).1),
    cc (fun n => plusMark s (f n)) _ e d (fun i => (k i).2)⟩

theorem mid_unit (a u : Pt R) (h : norm2 u=1) :
    sqd (move a u (-(1/2))) (move a u (1/2))=1 := by
  unfold norm2 at h
  unfold sqd move
  grind

theorem short_unique {a b u : Pt R} (h : norm2 u=1)
    (l : sqd (move a u (-(1/2))) (move b u (1/2)) ≤ 1)
    (r : sqd (move b u (-(1/2))) (move a u (1/2)) ≤ 1) : a=b := by
  apply Classical.byContradiction
  intro n
  have ord := sqd_nonzero n
  have x := Erdos188.OrderFacts.rule_sq_nonneg (a:=a.1-b.1)
  have y := Erdos188.OrderFacts.rule_sq_nonneg (a:=a.2-b.2)
  unfold norm2 at h
  unfold sqd move at l r
  unfold sqd at ord
  grind

theorem long_direction {a b u w : Pt R} (h : norm2 u=1) (k : norm2 w=1)
    (e : a.2=b.2) (lt : a.1 < b.1) (near : b.1-a.1 < u.1+w.1)
    (g : 1 ≤ sqd (move b w (-(1/2))) (move a u (1/2))) : False := by
  have m := Erdos188.OrderFacts.rule_mul_pos (show 0 < b.1-a.1 by grind)
    (show 0 < u.1+w.1-(b.1-a.1) by grind)
  have x := Erdos188.OrderFacts.rule_sq_nonneg (a:=u.1-w.1)
  have y := Erdos188.OrderFacts.rule_sq_nonneg (a:=u.2-w.2)
  unfold norm2 at h k
  unfold sqd move at g
  rw [e] at g
  grind

theorem long_unique {a b u w : Pt R} (h : norm2 u=1) (k : norm2 w=1)
    (e : a.2=b.2) (d : b.1-a.1 < u.1+w.1) (i : a.1-b.1 < u.1+w.1)
    (l : 1 ≤ sqd (move a u (-(1/2))) (move b w (1/2)))
    (g : 1 ≤ sqd (move b w (-(1/2))) (move a u (1/2))) : a=b ∧ u=w := by
  have same : a=b := by
    have m := long_direction h k e
    have n := long_direction k h e.symm
    rcases Std.lt_trichotomy a.1 b.1 with f|f|f
    · exact (m f d g).elim
    · exact Prod.ext f e
    · exact (n f (by grind) l).elim
  subst b
  refine ⟨rfl,?_⟩
  apply Classical.byContradiction
  intro n
  have ord := sqd_nonzero n
  have x := Erdos188.OrderFacts.rule_sq_nonneg (a:=u.1-w.1)
  have y := Erdos188.OrderFacts.rule_sq_nonneg (a:=u.2-w.2)
  unfold norm2 at h k
  unfold sqd move at l
  unfold sqd at ord
  grind

theorem step_unique (s : Root R) (h : step s x=step s y) : x.2.2 = y.2.2 := by
  have a : x.2.2=(step s x).2*(step s x).1⁻¹ := congrArg (fun z => z.2.2) (project_encode s x).symm
  have b : y.2.2=(step s y).2*(step s y).1⁻¹ := congrArg (fun z => z.2.2) (project_encode s y).symm
  rw [h] at a
  exact a.trans b.symm

theorem pair_slices (s : Root R) (complete : Complete R)
    (env : UnitEnvelope C O) (x : P3 R) (r : R)
    (small : ∀ y, Box x r y → r < (step s y).1)
    (j : Joined H) (sub : ∀ p, H p → slice (contact s C) (rep x) r p) :
    ∃ i, Slices H i := by
  rcases weak complete env j j (minus s) (plusMark s) (place_cont _ _) (place_cont _ _)
    (fun _ h => (sub _ h).1.1) (fun _ h => (sub _ h).1.2) with short|long
  · refine ⟨false,?_⟩
    intro a b m n e
    change a.2.2=b.2.2 at e
    have h : step s a=step s b := by unfold step East.encode;rw [e]
    have u := short _ m _ n
    have v := short _ n _ m
    change sqd (move (rep a).1 (step s a) (-(1/2))) (move (rep b).1 (step s b) (1/2)) ≤ 1 at u
    change sqd (move (rep b).1 (step s b) (-(1/2))) (move (rep a).1 (step s a) (1/2)) ≤ 1 at v
    rw [←h] at u v
    have same := short_unique (unit s a).2 u v
    exact Prod.ext (congrArg (fun t : Pt R => t.1) same) (Prod.ext (congrArg (fun t : Pt R => t.2) same) e)
  · refine ⟨true,?_⟩
    intro a b m n e
    have i := (sub _ m).2
    have k := (sub _ n).2
    have ia := small a i
    have ib := small b k
    have d : (rep b).1.1-(rep a).1.1 < (step s a).1+(step s b).1 := by
      unfold InBox Band at i k; grind
    have d' : (rep a).1.1-(rep b).1.1 < (step s a).1+(step s b).1 := by
      unfold InBox Band at i k; grind
    obtain ⟨same,z⟩ := long_unique (a:=(rep a).1) (b:=(rep b).1)
      (u:=step s a) (w:=step s b) (unit s a).2 (unit s b).2 e d d' (long _ m _ n) (long _ n _ m)
    exact Prod.ext (congrArg (fun t : Pt R => t.1) same) (Prod.ext (congrArg (fun t : Pt R => t.2) same) (step_unique s z))


def away (s : Root R) (C : Pt R → Prop) (x : P3 R) := ¬ contact s C (rep x)

theorem pair_dense (s : Root R) (complete : Complete R)
    (env : UnitEnvelope C O) : Dense (away s C) := by
  rintro D op ⟨x,h⟩
  by_cases m : contact s C (rep x)
  · obtain ⟨r,rp,sub⟩ := op.box complete h
    obtain ⟨a,z,j⟩ := env.dense _ m.1 r rp
    let v := step s x
    let y : P3 R := (a.1+v.1/2,a.2+v.2/2,x.2.2)
    have fixed : step s y=v := rfl
    have e : minus s (rep y)=a := by
      change move (rep y).1 (step s y) (-(1/2))=a
      rw [fixed]
      unfold move y rep
      apply Prod.ext <;> simp only <;> grind
    have d : Box x r y := by
      change (rep x).1.1+(-(1/2))*v.1-r < a.1 ∧
        a.1 < (rep x).1.1+(-(1/2))*v.1+r ∧
        (rep x).1.2+(-(1/2))*v.2-r < a.2 ∧
        a.2 < (rep x).1.2+(-(1/2))*v.2+r at j
      unfold Box InBox Band y rep at *
      grind
    refine ⟨y,sub _ d,?_⟩
    intro b
    apply env.excludes _ _ b.2 z
    rw [←e,sqd_symm]
    exact mid_unit _ _ (unit s y).2
  · exact ⟨x,h,m⟩

theorem pair_mask (s : Root R) (complete : Complete R) (cc : PointClosed C)
    (env : UnitEnvelope C O) : Mask (away s C) := by
  have closed := contact_closed s cc
  apply mask_of_local (M:=away s C)
    (fun x m _ l => Perfect.open_outside closed _ m _ (rep_lim l))
    (pair_dense s complete env)
  intro D op x m
  let a := (step s x).1/2
  have ax : 0 < a ∧ a < (step s x).1 := by
    have h : 0 < (step s x).1 := (unit s x).1
    unfold a
    grind
  have above : Open3 (fun x => a < (step s x).1) :=
    fun _ h _ l => (l.encode_lim s).v.above a h
  obtain ⟨d,dp,sub⟩ := (op.both above).box complete ⟨m,ax.2⟩
  obtain ⟨r,rp,rd,ra⟩ : ∃ r, 0 < r ∧ r ≤ d ∧ r ≤ a := by
    by_cases z : d ≤ a
    · exact ⟨d,by grind⟩
    · exact ⟨a,by grind⟩
  have inc (y) (u : Box x r y) : D y ∧ a < (step s y).1 := by
    apply sub
    unfold Box InBox Band at u ⊢
    grind
  refine ⟨OpenBox x r,Box x r,box_open _ _,box_self _ rp,
    fun _ e => e.box,fun _ h => (inc _ h).1,?_⟩
  have co := slice_compact complete closed (rep x) r rp
  have small (y) (k : Box x r y) : r < (step s y).1 := Std.lt_of_le_of_lt ra (inc y k).2
  have j := box_connected complete rp co
    (fun _ _ join _ h => pair_slices s complete env x r small join h) x
  have e : InMask (Box x r) (away s C) =
      Mid (Box x r) (slice (contact s C) (rep x) r) := by
    funext y
    apply propext
    exact ⟨fun u => ⟨u.1,fun h => u.2 h.1⟩,fun u => ⟨u.1,fun h => u.2 ⟨h,u.1⟩⟩⟩
  rw [e]
  exact j


def shift (s : Root R) (a : R) (p : P3 R) :=
  (p.1+a*(step s p).1,p.2.1+a*(step s p).2,p.2.2)

omit [IsStrictOrderedRing R] in
theorem shift_shift (s : Root R) (a : R) (x : P3 R) :
    shift s (-a) (shift s a x)=x := by
  have h : step s (shift s a x)=step s x := rfl
  unfold shift at h ⊢
  simp only [h]
  apply Prod.ext
  · simp only; grind
  · apply Prod.ext <;> simp only; grind

theorem shift_regular (s : Root R) (a : R) : Regular (shift s a) := by
  intro f p h
  have e := h.encode_lim s
  exact ⟨h.x.add ((Lim.const a).mul e.v),h.y.add ((Lim.const a).mul e.w),h.z⟩

def Off (s : Root R) (C : Pt R → Prop) (x : P3 R) :=
  ∀ i<8, ¬(C (markAt (East.encode s x) i) ∧ C (markAt (East.encode s x) (i+1)))

theorem marks_eq (s : Root R) (i : Nat) (x : P3 R) :
    let m := rep (shift s ((i:R)+1/2) x)
    minus s m = markAt (East.encode s x) i ∧ plusMark s m = markAt (East.encode s x) (i+1) := by
  let m := rep (shift s ((i:R)+1/2) x)
  have h : step s (xyz m) = step s x := rfl
  change move m.1 (step s (xyz m)) (-(1/2)) = window (x.1,x.2.1) (step s x) i ∧
    move m.1 (step s (xyz m)) (1/2) = window (x.1,x.2.1) (step s x) (i+1)
  rw [h]
  simp only [move,window,m,rep,shift,Erdos188.OrderFacts.rule_natCast_succ,Prod.mk.injEq]
  grind

/-- All eight physical contacts are simultaneously excluded. -/
theorem off_mask (s : Root R) (complete : Complete R) (cc : PointClosed C)
    (env : UnitEnvelope C O) : Mask (Off s C) := by
  apply Mask.finite
    (M:=fun i x => ¬(C (markAt (East.encode s x) i) ∧ C (markAt (East.encode s x) (i+1))))
  intro i _
  let a := (i:R)+1/2
  have e : (fun x => ¬(C (markAt (East.encode s x) i) ∧ C (markAt (East.encode s x) (i+1))))
      = (fun x => away s C (shift s a x)) := by
    funext x
    unfold away contact a
    rw [(marks_eq s i x).1,(marks_eq s i x).2]
  rw [e]
  exact (pair_mask s complete cc env).pullback (shift_regular s a) (shift_regular s (-a))
    (by intro x;have h := shift_shift s (-a) x; rw [show - -a=a by grind] at h;exact h)
    (shift_shift s a)

end Obstacle
end Erdos188

-- ArcInterface.lean
/-!
Interface at the geometric heart of §3. Edges mean simultaneous marks
at real, off-contact configurations. Only a stationary temporal label
possibly needs two decorations. The sentinel 8 (or any value ≥8)
disables that decoration in the moving case.
-/
namespace Erdos188
namespace Arc
open Mixed Mixed.Coordinates East


variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def Next (i j : Nat) : Prop :=
  i+1=j ∨ j+1=i ∨ (i=0 ∧ j=7) ∨ (j=0 ∧ i=7)

def Clear (C : Pt R → Prop) (P : State R) :=
  norm2 P.2=1 ∧ ∀ i<8, ¬(C (markAt P i) ∧ C (markAt P (i+1)))

def Active (C : Pt R → Prop) (U : State R → Prop) (P : State R) (i : Nat) :=
  U P ∧ Clear C P ∧ i<8 ∧ Held C P i

def Overlap (lo hi : Nat → R) (i j : Nat) := lo i ≤ hi j ∧ lo j ≤ hi i

/-- Sign is only consulted at occurrences of pivot (physical 8 uses
temporal 0). The interval law applies only to the other temporal indices. -/
structure Plan (C : Pt R → Prop) (P : State R) where
  U : State R → Prop
  opened : StateOpen U
  here : U P
  pivot : Nat
  side : State R → Bool
  lo : Nat → R
  hi : Nat → R
  stable : ∀ p, Active C U p pivot → ∀ f, StateLim f p →
    Tail (fun n => Active C U (f n) pivot → side (f n)=side p)
  linked : ∀ p i j, i≠pivot → j≠pivot →
    Active C U p i → Active C U p j → Overlap lo hi i j
  split : ∀ p q i j, i≠pivot → j≠pivot → Active C U p i → Active C U q j →
    Next i j → ¬Overlap lo hi i j
  skip : ∀ p q i j, i≠pivot → j≠pivot →
    Active C U p pivot → Active C U q pivot → side p=side q →
    Active C U p i → Active C U q j → Overlap lo hi i j

/-- A genuine normalized-state continuum carrying a fixed physical
active set. Every active temporal label has an active temporal neighbor. -/
structure Piece (C : Pt R → Prop) (K : State R → Prop) : Prop where
  compact : CompactSet K
  joined : Joined K
  nontrivial : ∃ p q, K p ∧ K q ∧ p≠q
  unit : ∀ p, K p → norm2 p.2=1
  east : ∀ p, K p → 0 < p.2.1
  fixed : ∀ p q, K p → K q → ∀ i≤8, C (markAt p i) → C (markAt q i)
  neighbors : ∀ p, K p → ∀ i<8, Held C p i → ∃ j<8, Next i j ∧ Held C p j

def Geometric (C : Pt R → Prop) :=
  ∀ K, Piece C K → ∃ p, K p ∧ Nonempty (Plan C p)

end Arc
end Erdos188

-- ArcRays.lean
/-! From physical lower/upper ray comparisons to temporal intervals. -/
namespace Erdos188
namespace Arc
open Mixed Mixed.Coordinates East


variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def Ordered (lower upper : Nat → Nat → Prop) (rank : Nat → R) (i j : Nat) :=
  ∀ a, a≤8 → lower i a → ∀ b, b≤8 → upper j b → rank a ≤ rank b

structure RayPlan (C : Pt R → Prop) (P : State R) where
  U : State R → Prop
  opened : StateOpen U
  here : U P
  pivot : Nat
  side : State R → Bool
  lower : Nat → Nat → Prop
  upper : Nat → Nat → Prop
  rank : Nat → R
  stable : ∀ p, Active C U p pivot → ∀ f, StateLim f p →
    Tail (fun n => Active C U (f n) pivot → side (f n)=side p)
  linked : ∀ p i j, i≠pivot → j≠pivot →
    Active C U p i → Active C U p j → Ordered lower upper rank i j
  split : ∀ p q i j, i≠pivot → j≠pivot → Active C U p i → Active C U q j →
    Next i j → ¬Ordered lower upper rank i j ∨ ¬Ordered lower upper rank j i
  skip : ∀ p q i j, i≠pivot → j≠pivot →
    Active C U p pivot → Active C U q pivot → side p=side q →
    Active C U p i → Active C U q j → Ordered lower upper rank i j


def RayGeometry (C : Pt R → Prop) :=
  ∀ K, Piece C K → ∃ p, K p ∧ Nonempty (RayPlan C p)

end Arc
end Erdos188

-- ArcSecants.lean
/-! A derivative-free regularity chart for adjacent contact curves.
    Work in the coordinates of a unit reference vector e. -/
namespace Erdos188.Arc
open Mixed Mixed.Coordinates Mixed.Secants Mixed.Pivot Mixed.Fibers
open East UnitPairSigns

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C O : Pt R → Prop} {K H U B : State R → Prop}
variable {p q z x y : State R} {P Q : Nat → State R} {i j k m : Nat}
variable {e a b v w : Pt R} {s t r d : R}

def Edge (C : Pt R → Prop) (K : State R → Prop) (i : Nat) :=
  i<8 ∧ ∀ p,K p → C (markAt p i) ∧ C (markAt p (i+1))

def Used (C : Pt R → Prop) (K : State R → Prop) (i : Nat) :=
  ∃ j, Edge C K j ∧ (i=j ∨ i=j+1)

def gap (i : Nat) (p q : State R) := minus (markAt q i) (markAt p i)
def ht (e : Pt R) (i : Nat) (x : State R) := wedge e (markAt x i)
def ax (e : Pt R) (i : Nat) (x : State R) := dot e (markAt x i)
def rise (e : Pt R) (x : State R) := wedge e x.2
def run (e : Pt R) (x : State R) := dot e x.2

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem ht_gap (e : Pt R) (i : Nat) (p q : State R) :
    wedge e (gap i p q) = ht e i q - ht e i p := by
  dsimp [ht,gap,wedge,minus]; grind

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem ax_gap (e : Pt R) (i : Nat) (p q : State R) :
    dot e (gap i p q) = ax e i q - ax e i p := by
  dsimp [ax,gap,dot,minus]; grind

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem ht_eq (e : Pt R) (i : Nat) (x : State R) :
    ht e i x = wedge e x.1+(i:R)*rise e x := by
  dsimp [ht,rise,wedge,markAt,window]; grind

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem ax_eq (e : Pt R) (i : Nat) (x : State R) :
    ax e i x = dot e x.1+(i:R)*run e x := by
  dsimp [ax,run,dot,markAt,window]; grind

theorem ht_cont (e : Pt R) (i : Nat) : ScalarCont (ht e i) :=
  fun _ _ l => ((Lim.const e.1).mul (focus_lim l i).y).sub
    ((Lim.const e.2).mul (focus_lim l i).x)

theorem ax_cont (e : Pt R) (i : Nat) : ScalarCont (ax e i) :=
  fun _ _ l => ((Lim.const e.1).mul (focus_lim l i).x).add
    ((Lim.const e.2).mul (focus_lim l i).y)

theorem rise_cont (e : Pt R) : ScalarCont (rise e) :=
  fun _ _ l => ((Lim.const e.1).mul l.w).sub ((Lim.const e.2).mul l.v)

theorem run_cont (e : Pt R) : ScalarCont (run e) :=
  fun _ _ l => ((Lim.const e.1).mul l.v).add ((Lim.const e.2).mul l.w)

theorem mcont (i : Nat) : Continuous (fun x : State R => markAt x i) :=
  fun _ _ l => ⟨(focus_lim l i).x,(focus_lim l i).y⟩

def Short (K : State R → Prop) (i : Nat) :=
  ∀ x,K x → ∀ y,K y → sqd (markAt x i) (markAt y (i+1)) ≤ 1

def Long (K : State R → Prop) (i : Nat) :=
  ∀ x,K x → ∀ y,K y → 1 ≤ sqd (markAt x i) (markAt y (i+1))

theorem edge_sign (complete : Complete R) (env : UnitEnvelope C O)
    (h : Piece C K) (f : Edge C K i) : Short K i ∨ Long K i :=
  weak complete env h.joined h.joined _ _ (mcont i) (mcont (i+1))
    (fun _ m => (f.2 _ m).1) (fun _ m => (f.2 _ m).2)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem next_site (i : Nat) (p : State R) :
    site p i (Secants.horizontal R false)=markAt p (i+1) ∧
    site p (i+1) (Secants.horizontal R true)=markAt p i := by
  constructor <;> apply Prod.ext <;> dsimp [site,plus,markAt,window,spin,Secants.horizontal] <;>
    rw [Erdos188.OrderFacts.rule_natCast_succ] <;> grind

theorem paired (complete : Complete R) (env : UnitEnvelope C O)
    (h : Piece C K) (f : Used C K i) :
    ∃ t : Bool, ∀ x,K x → ∀ y,K y → Paired x y i (Secants.horizontal R t) := by
  obtain ⟨j,g,rfl|rfl⟩ := f
  · refine ⟨false,?_⟩
    intro x u y v
    dsimp [Paired]
    rw [(next_site _ _).1,(next_site _ _).1]
    exact (edge_sign complete env h g).elim (fun a => .inr ⟨a y v x u,a x u y v⟩)
      (fun a => .inl ⟨a y v x u,a x u y v⟩)
  · refine ⟨true,?_⟩
    intro x u y v
    dsimp [Paired]
    rw [(next_site _ _).2,(next_site _ _).2,sqd_symm,sqd_symm (markAt x (j+1))]
    exact (edge_sign complete env h g).elim (fun a => .inr ⟨a x u y v,a y v x u⟩)
      (fun a => .inl ⟨a x u y v,a y v x u⟩)

theorem tangent (complete : Complete R) (env : UnitEnvelope C O)
    (h : Piece C K) (f : Used C K i) (l : StateLim P p) (r : StateLim Q p)
    (up : ∀ n, K (P n)) (uq : ∀ n,K (Q n)) (ne : ∀ n,markAt (P n) i≠markAt (Q n) i) :
    ∃ σ, Later σ ∧ ∃ d : Scale R, ∃ a : Pt R, norm2 a=1 ∧ dot a p.2=0 ∧
      PointJet d (fun n => gap i (P (σ n)) (Q (σ n))) (0,0) a := by
  obtain ⟨t,c⟩ := paired complete env h f
  obtain ⟨σ,x,d,a,b,k⟩ := normalize_pair complete (focus_lim l i) (focus_lim r i)
    (fun n e => ne n (congrArg Prod.fst e))
  have z := focus_zero k (l.subseq x) (r.subseq x)
    (fun n => h.unit _ (up _)) (fun n => h.unit _ (uq _))
    (N:=Secants.horizontal R t) (by cases t <;> dsimp [norm2,Secants.horizontal] <;> grind)
    (fun n => c _ (up _) _ (uq _))
  have xb := jet_const_rate k.step.fst (by intro n; dsimp [focus,minus]; grind)
  have yb := jet_const_rate k.step.snd (by intro n; dsimp [focus,minus]; grind)
  have u := k.unit
  refine ⟨σ,x,d,a,?_,?_,k.base⟩
  · dsimp [norm2,sphere] at u ⊢; grind
  · cases t <;> dsimp [Secants.horizontal,spin,dot] at z ⊢ <;> grind



end Erdos188.Arc

-- ArcNarrow.lean
/-! Shrinking and transverse projection. -/
namespace Erdos188.Arc
open Mixed Mixed.Coordinates Mixed.Secants Mixed.Pivot Mixed.Fibers
open East UnitPairSigns

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C O : Pt R → Prop} {K H U B : State R → Prop}
variable {p q z x y : State R} {P Q : Nat → State R} {i j k m : Nat}
variable {e a b v w : Pt R} {s t r d : R}

theorem bump (complete : Complete R) (co : CompactSet K) (j : Joined K)
    (op : StateOpen U) (a : K p) (b : K q) (m : U p) (ne : p≠q) :
    ∃ H, CompactSet H ∧ Joined H ∧ (∀ x,H x → K x ∧ U x) ∧ H p ∧ ∃ z,H z ∧ z≠p := by
  have single : ClosedSet (fun z => z=q) := by
    intro f z l h
    have d : f=fun _=>q := funext h
    rw [d] at l
    exact l.unique (state_const q)
  obtain ⟨r,g,w⟩ := (intersect_open op (complement_open single)).ball complete (p:=p) ⟨m,ne⟩
  let A := slice K p (r/2)
  have t : 0<r/2 := by grind
  have small (x) (e : A x) : U x ∧ x ≠ q := by
    apply w
    have z := e.2
    unfold InBox Band at z
    unfold Close Within
    grind
  have cp := slice_compact complete co.closed p _ t
  have ap : A p := ⟨a,(Close.self _ t).box⟩
  refine ⟨ClassAt A p,ClassAt.compact cp,ClassAt.connected complete cp ap,
    fun x h => ⟨h.mem.1,(small x h.mem).1⟩,fun _ _ => .here ap,?_⟩
  apply Classical.byContradiction
  intro no
  have sub (x) (hx : ClassAt A p x) : Close (r/2) p x := by
    have e := Classical.byContradiction (p:=x=p) (fun k => no ⟨x,hx,k⟩)
    exact e.symm ▸ Close.self _ t
  obtain ⟨s,sp,c⟩ := reach_inside complete cp (close_open _ _) sub
  let F := Reach A p s
  have rel : RelativeOpen K F := by
    intro seq z l h u
    apply ((close_open _ _ z (c _ u) _ l).both (l.near s sp)).map
    intro i v
    exact u.hop ⟨h i,v.1.box⟩ v.2
  have cut : ClosedSet (fun x => K x ∧ ¬F x) := by
    intro seq z l h
    refine ⟨co.closed _ _ l (fun i => (h i).1),?_⟩
    intro m
    obtain ⟨i,d⟩ := (rel _ _ l (fun i => (h i).1) m).pick
    exact (h i).2 d
  have cl : ClosedSet F := Reach.closed cp.closed sp
  exact j _ _ (complement_open cut) (complement_open cl)
    (fun _ _ => by grind) (fun x hx h u => h ⟨hx,u⟩) _ _ a b
    (fun k => k.2 (.here ap)) (fun k => (small _ k.mem).2 rfl)

omit [IsStrictOrderedRing R] in
theorem Piece.restrict (h : Piece C K) (co : CompactSet H) (j : Joined H)
    (u : ∀ x,H x → K x) (a : H p) (b : H q) (ne : p≠q) : Piece C H :=
  ⟨co,j,⟨p,q,a,b,ne⟩,fun x v => h.unit x (u x v),fun x v => h.east x (u x v),
    fun x y g z => h.fixed x y (u x g) (u y z),fun x g => h.neighbors x (u x g)⟩

def Cone (e a : Pt R) := (dot e a)^2 < (wedge e a)^2

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem resolve (u : norm2 e=1) (a b : Pt R) :
    dot a b = dot e a*dot e b + wedge e a*wedge e b := by
  have z := congrArg (fun x => x*dot a b) u
  dsimp [norm2,dot,wedge] at z ⊢;grind

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem decomp (u : norm2 e=1) (a : Pt R) :
    norm2 a = (dot e a)^2+(wedge e a)^2 := by
  have v := resolve u a a
  dsimp [norm2,dot] at *;grind

theorem Cone.nz (a : Cone e v) : wedge e v ≠ 0 := by
  unfold Cone at a
  have := Erdos188.OrderFacts.rule_sq_nonneg (a:=dot e v)
  grind

theorem Cone.product (u : norm2 e=1) (f : Cone e a) (g : Cone e b) :
    0 < wedge e a * wedge e b * dot a b := by
  have ea := Erdos188.OrderFacts.rule_sq_nonneg (a:=dot e a)
  have eb := Erdos188.OrderFacts.rule_sq_nonneg (a:=dot e b)
  have xb := Erdos188.OrderFacts.rule_sq_pos (g.nz)
  unfold Cone at f g
  have t := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_right f xb
  have r := Erdos188.OrderFacts.rule_mul_nonneg ea (show 0 ≤ (wedge e b)^2-(dot e b)^2 by grind)
  have sq := Erdos188.OrderFacts.rule_sq_nonneg (a:=dot e a*dot e b + wedge e a*wedge e b)
  rw [resolve u]
  grind

theorem cone_tangent (d : Scale R) (Y : Nat → Pt R) (j : PointJet d Y (0,0) a)
    (unit : norm2 a=1) (u : norm2 e=1) (orth : dot a e=0) :
    Tail (fun n => Cone e (Y n)) := by
  have m : dot e a=0 := by unfold dot at *; grind
  have pos : 0 < (wedge e a)^2 - (dot e a)^2 := by
    have t := decomp u a
    rw [unit,m] at t
    rw [m]; grind
  have A := j.fst.rate
  have B := j.snd.rate
  have X := ((Lim.const e.1).mul A).add ((Lim.const e.2).mul B)
  have W := ((Lim.const e.1).mul B).sub ((Lim.const e.2).mul A)
  apply ((W.square.sub X.square).above 0 pos).map
  intro n h
  have h' : 0 < ((wedge e (Y n))^2 - (dot e (Y n))^2)*((d.val n)⁻¹)^2 := by
    dsimp [wedge,dot] at *
    grind
  apply Classical.byContradiction
  intro no
  have k := Erdos188.OrderFacts.rule_mul_nonneg
    (show 0 ≤ (dot e (Y n))^2-(wedge e (Y n))^2 by unfold Cone at no; grind)
    (Erdos188.OrderFacts.rule_sq_nonneg (a:=(d.val n)⁻¹))
  grind




def Control (K U : State R → Prop) (e : Pt R) (i : Nat) :=
  ∀ x y,K x → U x → K y → U y → markAt x i≠markAt y i → Cone e (gap i x y)

theorem cone_patch (complete : Complete R) (env : UnitEnvelope C O) (h : Piece C K)
    (a : K p) (i : Nat) :
    ∃ U,StateOpen U ∧ U p ∧ (Used C K i → Control K U p.2 i) := by
  by_cases u : Used C K i
  case neg => exact ⟨_,close_open p 1,Close.self _ (by grind),fun g => False.elim (u g)⟩
  let d := basicScale complete
  apply Classical.byContradiction
  intro bad
  let F := fun n (z : State R × State R) =>
    K z.1 ∧ Close (d.val n) p z.1 ∧ K z.2 ∧ Close (d.val n) p z.2 ∧
       markAt z.1 i ≠ markAt z.2 i ∧ ¬ Cone p.2 (gap i z.1 z.2)
  have find n : ∃ z, F n z := by
    apply Classical.byContradiction
    intro no
    exact bad ⟨_,close_open p (d.val n),Close.self _ (d.pos n),
      fun _ x y m n w z ne => Classical.byContradiction fun t => no ⟨(x,y),m,n,w,z,ne,t⟩⟩
  let P n := (Classical.choose (find n)).1
  let Q n := (Classical.choose (find n)).2
  have get n : F n (P n,Q n) := Classical.choose_spec (find n)
  have x := (state_const p).transfer (u:=P) d.null fun n => (get n).2.1
  have y := (state_const p).transfer (u:=Q) d.null fun n => (get n).2.2.2.1
  obtain ⟨σ,_,t,b,nw,orth,j⟩ := tangent complete env h u x y
    (fun n => (get n).1) (fun n => (get n).2.2.1) (fun n => (get n).2.2.2.2.1)
  obtain ⟨n,c⟩ := (cone_tangent t _ j nw (h.unit p a) orth).pick
  exact (get (σ n)).2.2.2.2.2 c

omit [IsStrictOrderedRing R] in
theorem finite_patch {A : Type} (l : List A) (F : A → (State R → Prop) → Prop)
    (smaller : ∀ a U V, F a U → (∀ x,V x→U x) → F a V)
    (localize : ∀ a,∃ U,StateOpen U ∧ U p ∧ F a U) :
    ∃ U,StateOpen U ∧ U p ∧ ∀ a∈l,F a U := by
  induction l with
  | nil => exact ⟨fun _ => True,fun _ _ _ _ => ⟨0,fun _ _ => trivial⟩,trivial,
      fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons a l ih =>
    obtain ⟨U,u,y,w⟩ := ih
    obtain ⟨V,v,z,g⟩ := localize a
    refine ⟨_,intersect_open u v,⟨y,z⟩,?_⟩
    intro b h
    rcases List.mem_cons.mp h with rfl|i
    · exact smaller _ _ _ g (fun _ s => s.2)
    · exact smaller _ _ _ (w _ i) (fun _ s => s.1)

structure Narrow (C : Pt R → Prop) (K : State R → Prop) (e : Pt R) : Prop
    extends Piece C K where
  ref : norm2 e=1
  ahead : ∀ x,K x → 0<run e x
  wide : ∀ x,K x → (rise e x)^2 < (run e x)^2
  lean : ∀ i,Used C K i → ∀ x y,K x → K y → markAt x i≠markAt y i → Cone e (gap i x y)

theorem narrow (complete : Complete R) (env : UnitEnvelope C O) (h : Piece C K) :
    ∃ H e,Narrow C H e ∧ ∀ x,H x→K x := by
  obtain ⟨p,q,a,b,n⟩ := h.nontrivial
  obtain ⟨V,v,u,d⟩ := finite_patch (p:=p) (List.range 9) (fun i U => Used C K i → Control K U p.2 i)
    (fun _ _ _ f sub g x y a b c d => f g x y a (sub x b) c (sub y d))
    (cone_patch complete env h a)
  let L := fun x => 0<run p.2 x ∧ (rise p.2 x)^2 < (run p.2 x)^2
  have lo : StateOpen L := by
    intro x t seq l
    have w := run_cont p.2 _ _ l
    have r := rise_cont p.2 _ _ l
    refine ((w.above _ t.1).both ((w.square.sub r.square).above 0 (by have := t.2; grind))).map ?_
    intro i v
    exact ⟨v.1,by have := v.2; grind⟩
  have g := h.unit p a
  have lp : L p := by dsimp [L,rise,run,dot,wedge,norm2] at *; grind
  obtain ⟨B,co,j,k,t,z,y,w⟩ := bump complete h.compact h.joined (intersect_open v lo) a b ⟨u,lp⟩ n
  have sub x m := (k x m).1
  refine ⟨B,p.2,⟨h.restrict co j sub t y (Ne.symm w),g,fun x m => (k x m).2.2.1,
    fun x m => (k x m).2.2.2,?_⟩,sub⟩
  rintro i ⟨a,⟨small,live⟩,eq⟩ x y m n ne
  have z := live p t
  have f : Edge C K a := ⟨small,fun x l =>
    ⟨h.fixed p x (sub p t) l a (by omega) z.1,h.fixed p x (sub p t) l (a+1) (by omega) z.2⟩⟩
  exact d i (List.mem_range.mpr (by omega)) ⟨a,f,eq⟩ x y (sub x m) (k x m).2.1
    (sub y n) (k y n).2.1 ne



end Erdos188.Arc

-- ArcFlow.lean
/-! No regularity is imposed on the carrier: a repeated height
    supplies a stationary subcontinuum, or all used heights embed it. -/
namespace Erdos188.Arc
open Mixed Mixed.Coordinates Mixed.Secants Mixed.Pivot Mixed.Fibers
open East UnitPairSigns

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C O : Pt R → Prop} {K H U B : State R → Prop}
variable {p q z x y : State R} {P Q : Nat → State R} {i j k m : Nat}
variable {e a b v w : Pt R} {s t r d : R}
variable {f g : State R → R}

theorem ivt (h : Joined K) (c : ScalarCont f) (a : K p) (b : K q)
    (l : f p < t) (r : t < f q) : ∃ x,K x ∧ f x=t := by
  have op : StateOpen (fun x => f x < t) := fun _ m _ y => (c _ _ y).below _ m
  have hi : StateOpen (fun x => t < f x) := fun _ m _ y => (c _ _ y).above _ m
  apply Classical.byContradiction
  intro no
  exact h _ _ op hi (fun x m => (Std.lt_trichotomy (f x) t).imp_right
    (fun v => v.resolve_left (fun e => no ⟨x,m,e⟩)))
    (fun _ _ x y => Std.lt_irrefl (Std.lt_trans x y)) _ _ a b l r

theorem Narrow.same (h : Narrow C K e) (u : Used C K i) (l : K x) (r : K y)
    (eq : ht e i x=ht e i y) : markAt x i=markAt y i := by
  apply Classical.byContradiction
  intro ne
  have v := (h.lean i u _ _ l r ne).nz
  rw [ht_gap,eq] at v
  grind

def Consistent (K : State R → Prop) (f g : State R → R) :=
  (∀ x y,K x → K y → 0 ≤ (f y-f x)*(g y-g x)) ∨
  (∀ x y,K x → K y → (f y-f x)*(g y-g x) ≤ 0)

omit [IsStrictOrderedRing R] in
theorem consistent_swap (h : Consistent K f g) : Consistent K g f := by
  exact h.imp (fun m x y a b => by rw [show (g y-g x)*(f y-f x)=(f y-f x)*(g y-g x) by grind]; exact m x y a b)
    (fun m x y a b => by rw [show (g y-g x)*(f y-f x)=(f y-f x)*(g y-g x) by grind]; exact m x y a b)

theorem consistency (complete : Complete R) (env : UnitEnvelope C O)
    (h : Narrow C K e) (u : Edge C K i) : Consistent K (ht e i) (ht e (i+1)) := by
  have rel (x y) (a : K x) (b : K y) :
      0 ≤ ((ht e i y-ht e i x)*(ht e (i+1) y-ht e (i+1) x)) *
        dot (gap i x y) (gap (i+1) x y) ∧
      ((ht e i y-ht e i x)*(ht e (i+1) y-ht e (i+1) x) = 0 ∨
       0 < ((ht e i y-ht e i x)*(ht e (i+1) y-ht e (i+1) x)) *
        dot (gap i x y) (gap (i+1) x y)) := by
    by_cases g : markAt x i=markAt y i
    · have eq : ht e i x=ht e i y := congrArg (wedge e) g
      rw [eq]; grind
    by_cases z : markAt x (i+1)=markAt y (i+1)
    · have eq : ht e (i+1) x=ht e (i+1) y := congrArg (wedge e) z
      rw [eq]; grind
    have a' := h.lean _ ⟨i,u,.inl rfl⟩ _ _ a b g
    have b' := h.lean _ ⟨i,u,.inr rfl⟩ _ _ a b z
    have k := Cone.product h.ref a' b'
    rw [ht_gap,ht_gap] at k
    exact ⟨Std.le_of_lt k,.inr k⟩
  have eq (x y) (a : K x) (b : K y) :
      2*dot (gap i x y) (gap (i+1) x y) =
        sqd (markAt x i) (markAt y (i+1)) + sqd (markAt y i) (markAt x (i+1)) -2 := by
    have u := mark_distance x (h.unit x a) i (i+1)
    have v := mark_distance y (h.unit y b) i (i+1)
    rw [Erdos188.OrderFacts.rule_natCast_succ] at u v
    dsimp [sqd,dot,gap,minus] at u v ⊢
    grind
  rcases edge_sign complete env h.toPiece u with s|s
  · right
    intro x y a b
    rcases (rel x y a b).2 with w|w
    · exact Std.le_of_eq w
    have z : dot (gap i x y) (gap (i+1) x y) ≤ 0 := by
      have := eq x y a b
      have m := s x a y b
      have n := s y b x a
      grind
    apply Classical.byContradiction
    intro no
    have k := Erdos188.OrderFacts.rule_mul_nonneg
      (show 0 ≤ (ht e i y-ht e i x)*(ht e (i+1) y-ht e (i+1) x) by grind)
      (show 0 ≤ -dot (gap i x y) (gap (i+1) x y) by grind)
    grind
  · left
    intro x y a b
    rcases (rel x y a b).2 with w|w
    · exact Std.le_of_eq w.symm
    have z : 0 ≤ dot (gap i x y) (gap (i+1) x y) := by
      have := eq x y a b
      have m := s x a y b
      have n := s y b x a
      grind
    apply Classical.byContradiction
    intro no
    have k := Erdos188.OrderFacts.rule_mul_nonneg
      (show 0 ≤ -((ht e i y-ht e i x)*(ht e (i+1) y-ht e (i+1) x)) by grind) z
    grind

theorem constant_between (h : Consistent K f g) (a : K x) (b : K y) (c : K z)
    (l : g x < g z) (r : g z < g y) (eq : f x=f y) : f z=f x := by
  have pos : 0 < g z-g x := by grind
  have neg : 0 < g y-g z := by grind
  rcases h with t|t
  · have v := t x z a c
    have w := t z y c b
    rcases Std.lt_trichotomy (f z) (f x) with k|k|k
    · have := Erdos188.OrderFacts.rule_mul_neg_of_neg_of_pos (show f z-f x < 0 by grind) pos
      grind
    · exact k
    · have := Erdos188.OrderFacts.rule_mul_neg_of_neg_of_pos (show f y-f z < 0 by grind) neg
      grind
  · have v := t x z a c
    have w := t z y c b
    rcases Std.lt_trichotomy (f z) (f x) with k|k|k
    · have := Erdos188.OrderFacts.rule_mul_pos (show 0 < f y-f z by grind) neg
      grind
    · exact k
    · have := Erdos188.OrderFacts.rule_mul_pos (show 0 < f z-f x by grind) pos
      grind

def Rest (C : Pt R → Prop) (K : State R → Prop) :=
  ∃ H i, Piece C H ∧ (∀ x,H x → K x) ∧ Used C H i ∧
    ∀ p q,H p → H q → markAt p i=markAt q i

theorem fixed_between (complete : Complete R) (h : Narrow C K e)
    (u : Used C K i) (rel : Consistent K (ht e i) (ht e j))
    (a : K x) (b : K y) (eq : ht e i x=ht e i y) (lt : ht e j x < ht e j y) :
    Rest C K := by
  let U := fun z => ht e j x < ht e j z ∧ ht e j z < ht e j y
  have op : StateOpen U := fun _ m _ l =>
    ((ht_cont _ _ _ _ l).above _ m.1).both ((ht_cont _ _ _ _ l).below _ m.2)
  let t := (ht e j x + ht e j y)/2
  obtain ⟨z,c,k⟩ := ivt h.joined (ht_cont e j) a b (t:=t) (by unfold t; grind) (by unfold t; grind)
  have m : U z := by unfold U; unfold t at k; grind
  have ne : z≠x := fun w => Std.lt_irrefl (show ht e j z<ht e j z by have := m.1;rw [w] at *; assumption)
  obtain ⟨H,co,g,f,p,q,l,d⟩ := bump complete h.compact h.joined op c a m ne
  have move y (m : H y) : markAt y i=markAt x i :=
    h.same u (f y m).1 a (constant_between rel a b (f y m).1 (f y m).2.1 (f y m).2.2 eq)
  have sub y (m : H y) := (f y m).1
  refine ⟨H,i,h.toPiece.restrict co g sub p l (Ne.symm d),sub,?_,
    fun p q a b => (move p a).trans (move q b).symm⟩
  obtain ⟨r,⟨w,v⟩,a⟩ := u
  exact ⟨r,⟨w,fun x m => v x (sub x m)⟩,a⟩

structure Flow (C : Pt R → Prop) (K : State R → Prop) (e : Pt R) : Prop extends Narrow C K e where
  strict : ∀ i,Used C K i → StrictOrder K (ht e i)

theorem rest_or_flow (complete : Complete R) (env : UnitEnvelope C O)
    (h : Narrow C K e) : Rest C K ∨ Flow C K e := by
  by_cases no : Rest C K
  · exact .inl no
  right
  refine ⟨h,?_⟩
  intro i u x y a b eq
  have trans (j) (v : Used C K j) (ne : i≠j) (rel : Consistent K (ht e i) (ht e j)) : x=y := by
    rcases Std.lt_trichotomy (ht e j x) (ht e j y) with l|l|l
    · exact False.elim (no (fixed_between complete h u rel a b eq l))
    · exact determined ne (h.same u a b eq) (h.same v a b l)
    · exact False.elim (no (fixed_between complete h u rel b a eq.symm l))
  obtain ⟨j,w,rfl|rfl⟩ := u
  · exact trans (i+1) ⟨i,w,.inr rfl⟩ (by omega) (consistency complete env h w)
  · exact trans j ⟨j,w,.inl rfl⟩ (by omega) (consistent_swap (consistency complete env h w))



end Erdos188.Arc

-- ArcOrdering.lean
/-! Elementary order facts on a compact connected carrier with a continuous
    injective real coordinate. The injectivity will come from the geometry. -/
namespace Erdos188.Arc
open Mixed Mixed.Coordinates Mixed.Secants Mixed.Pivot Mixed.Fibers
open East UnitPairSigns

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C O : Pt R → Prop} {K H U B : State R → Prop}
variable {p q z x y : State R} {P Q : Nat → State R} {i j k m : Nat}
variable {e a b v w : Pt R} {s t r d : R}
variable {f g : State R → R}

theorem crest (complete : Complete R) (co : CompactSet K)
    (c : ScalarCont f) (a : K p) : ∃ x,K x ∧ ∀ y,K y → f y ≤ f x := by
  obtain ⟨_,M,d⟩ := bounded_range complete co c
  obtain ⟨v,h,r⟩ := complete (fun t => ∃ x,K x ∧ f x=t) ⟨f p,p,a,rfl⟩
    ⟨M,by rintro _ ⟨x,k,rfl⟩;exact Std.le_of_lt (d x k).2⟩
  let z := basicScale complete
  have pick (n) : ∃ x,K x ∧ v-z.val n < f x := by
    obtain ⟨_,⟨x,b,rfl⟩,m⟩ := r (v-z.val n) (by have := z.pos n;grind)
    exact ⟨x,b,m⟩
  let P n := Classical.choose (pick n)
  have step n : K (P n) ∧ v-z.val n < f (P n) := Classical.choose_spec (pick n)
  obtain ⟨σ,m,x,k,w⟩ := co P (fun n => (step n).1)
  refine ⟨x,k,?_⟩
  intro y u
  have bound := h _ ⟨y,u,rfl⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨i,l,s⟩ := (((c _ _ w).below ((f x+v)/2) (by grind)).both
    ((z.null.subseq m).below ((v-f x)/2) (by grind))).pick
  have t := (step (σ i)).2
  grind

theorem negative_cont (cf : ScalarCont f) : ScalarCont (fun x => -f x) := by
  intro u p l
  have h := (Lim.const 0).sub (cf _ _ l)
  rw [show (0:R)-f p = -f p by grind] at h
  exact h.same (by intro i; grind)

theorem floor_of (complete : Complete R) (co : CompactSet K)
    (c : ScalarCont f) (a : K p) : ∃ x,K x ∧ ∀ y,K y → f x ≤ f y := by
  obtain ⟨x,m,h⟩ := crest complete co (negative_cont c) a
  exact ⟨x,m,fun y k => by have := h y k; grind⟩

theorem segment_compact (co : CompactSet K) (cf : ScalarCont f) (a b : R) :
    CompactSet (fun z => K z ∧ a≤f z ∧ f z≤b) := by
  apply co.subset _ (fun _ q => q.1)
  intro u x l m
  refine ⟨co.closed _ _ l (fun i => (m i).1),?_⟩
  rcases Std.lt_trichotomy (f x) a with k|k|k
  · obtain ⟨n,s⟩ := ((cf _ _ l).below _ k).pick
    exact False.elim (Std.lt_irrefl (Std.lt_of_lt_of_le s (m n).2.1))
  all_goals
    by_cases t : b<f x
    · obtain ⟨n,s⟩ := ((cf _ _ l).above _ t).pick
      exact False.elim (Std.lt_irrefl (Std.lt_of_lt_of_le s (m n).2.2))
    · grind

theorem cut_side (j : Joined K) (cf : ScalarCont f) (cg : ScalarCont g)
    (fi : StrictOrder K f) (gi : StrictOrder K g)
    (a : K x) (b : K y) (c : K z) (l : f x < f y) (m : f y < f z)
    (t : g x < g z) (w : g z < g y) : False := by
  let U := fun p => f p < f y ∧ g p < g z
  let V := fun p => f y < f p ∨ g z < g p
  have u : StateOpen U := fun _ h s v =>
    ((cf _ _ v).below _ h.1).both ((cg _ _ v).below _ h.2)
  have v : StateOpen V := by
    rintro p (h|h) s q
    · exact ((cf _ _ q).above _ h).map fun _ a => Or.inl a
    · exact ((cg _ _ q).above _ h).map fun _ a => Or.inr a
  refine j U V u v ?_ (fun _ _ h k => by unfold U at h; unfold V at k; grind)
    x y a b ⟨l,t⟩ (.inr w)
  intro p d
  rcases Std.lt_trichotomy (f p) (f y) with q|q|q
  · rcases Std.lt_trichotomy (g p) (g z) with r|r|r
    · exact .inl ⟨q,r⟩
    · have eq := gi _ _ d c r
      rw [eq] at q
      exact False.elim (Std.lt_irrefl (Std.lt_trans q m))
    · exact .inr (.inr r)
  · rw [fi _ _ d b q]; exact .inr (.inr w)
  · exact .inr (.inl q)

theorem neg_strict (fi : StrictOrder K f) : StrictOrder K (fun x => -f x) :=
  fun x y a b h => fi x y a b (by grind)

theorem rising3 (j : Joined K) (cf : ScalarCont f) (cg : ScalarCont g)
    (fi : StrictOrder K f) (gi : StrictOrder K g)
    (a : K x) (b : K y) (c : K z) (l : f x < f y) (m : f y < f z)
    (t : g x < g y) : g y<g z := by
  rcases Std.lt_trichotomy (g y) (g z) with k|k|k
  · exact k
  · have eq := gi _ _ b c k
    rw [eq] at m
    exact False.elim (Std.lt_irrefl m)
  rcases Std.lt_trichotomy (g x) (g z) with w|w|w
  · exact False.elim (cut_side j cf cg fi gi a b c l m w k)
  · have eq := gi _ _ a c w
    rw [eq] at l
    exact False.elim (Std.lt_irrefl (Std.lt_trans l m))
  · exact False.elim (cut_side j (negative_cont cf) cg (neg_strict fi) gi c b a
      (by grind) (by grind) w t)

def CoOrder (K : State R → Prop) (f g : State R → R) :=
  ∀ p q,K p → K q → f p < f q → g p < g q

theorem oriented_at_min (j : Joined K) (cf : ScalarCont f) (cg : ScalarCont g)
    (fi : StrictOrder K f) (gi : StrictOrder K g)
    (a : K x) (b : K y) (base : ∀ p,K p → f x ≤ f p)
    (l : f x < f y) (t : g x < g y) : CoOrder K f g := by
  have above p (u : K p) (lt : f x < f p) : g x<g p := by
    rcases Std.lt_trichotomy (f p) (f y) with k|k|k
    · rcases Std.lt_trichotomy (g x) (g p) with q|q|q
      · exact q
      · have eq := gi _ _ a u q
        rw [eq] at lt
        exact False.elim (Std.lt_irrefl lt)
      · have bad := rising3 j cf (negative_cont cg) fi (neg_strict gi) a u b lt k (by grind)
        grind
    · rw [fi _ _ u b k];exact t
    · exact Std.lt_trans t (rising3 j cf cg fi gi a b u l k t)
  intro p q u w m
  rcases Std.lt_trichotomy (f p) (f x) with h|h|h
  · exact False.elim (Std.lt_irrefl (Std.lt_of_lt_of_le h (base _ u)))
  · rw [fi _ _ u a h]
    exact above q w (by grind)
  · exact rising3 j cf cg fi gi a u w h m (above p u h)

theorem order_or_reverse (complete : Complete R) (co : CompactSet K) (j : Joined K)
    (cf : ScalarCont f) (cg : ScalarCont g) (fi : StrictOrder K f) (gi : StrictOrder K g)
    (a : K p) (b : K q) (ne : p ≠ q) : CoOrder K f g ∨ CoOrder K f (fun x=> -g x) := by
  obtain ⟨x,m,low⟩ := floor_of complete co cf a
  have high : ∃ y,K y ∧ f x<f y := by
    by_cases u : f x=f p
    · have z : f x ≠ f q := fun l => ne (fi _ _ a b (u.symm.trans l))
      exact ⟨q,b,by have := low q b;grind⟩
    · exact ⟨p,a,by have := low p a;grind⟩
  obtain ⟨y,n,l⟩ := high
  rcases Std.lt_trichotomy (g x) (g y) with t|t|t
  · exact .inl (oriented_at_min j cf cg fi gi m n low l t)
  · rw [gi _ _ m n t] at l
    exact False.elim (Std.lt_irrefl l)
  · exact .inr (oriented_at_min j cf (negative_cont cg) fi (neg_strict gi) m n low l (by grind))




theorem neg_prod (c : CoOrder K f (fun x=> -g x)) (fi : StrictOrder K f)
    (a : K p) (b : K q) (ne : p≠q) :
    (f q - f p)*(g q - g p) < 0 := by
  rcases Std.lt_trichotomy (f p) (f q) with h|h|h
  · have t := c _ _ a b h
    have y := Erdos188.OrderFacts.rule_mul_neg_of_neg_of_pos (show g q-g p<0 by grind)
      (show 0<f q-f p by grind)
    grind
  · exact False.elim (ne (fi _ _ a b h))
  · have t := c _ _ b a h
    exact Erdos188.OrderFacts.rule_mul_neg_of_neg_of_pos (by grind) (by grind)

theorem positive_product (c : CoOrder K f g) (fi : StrictOrder K f)
    (a : K p) (b : K q) (ne : p≠q) :
    0 < (f q - f p)*(g q - g p) := by
  have x : CoOrder K f (fun z => -(-g z)) :=
    fun _ _ m n k => by have := c _ _ m n k;grind
  have y := neg_prod x fi a b ne
  grind

theorem concordance (complete : Complete R) (co : CompactSet K) (j : Joined K)
    (cf : ScalarCont f) (cg : ScalarCont g) (fi : StrictOrder K f) (gi : StrictOrder K g)
    (a : K p) (b : K q) (c : K x) (d : K y) (ne : p≠q) (ne' : x≠y) :
    0 < ((f q - f p)*(g q - g p))*((f y-f x)*(g y-g x)) := by
  rcases order_or_reverse complete co j cf cg fi gi a b ne with k|k
  · exact Erdos188.OrderFacts.rule_mul_pos (positive_product k fi a b ne) (positive_product k fi c d ne')
  · have e := neg_prod k fi a b ne
    have w := neg_prod k fi c d ne'
    have m := Erdos188.OrderFacts.rule_mul_pos (show 0< -((f q-f p)*(g q-g p)) by grind)
      (show 0< -((f y-f x)*(g y-g x)) by grind)
    grind

theorem approach_left (complete : Complete R) (co : CompactSet K) (j : Joined K)
    (cf : ScalarCont f) (fi : StrictOrder K f)
    (a : K p) (b : K q) (lt : f p<f q) :
    ∃ Q,StateLim Q q ∧ ∀ i,K (Q i) ∧ f p<f (Q i) ∧ f (Q i)<f q := by
  let d := basicScale complete
  have pick n : ∃ x,K x ∧ f p<f x ∧ f x < f q ∧ f q-d.val n < f x := by
    have pos := d.pos n
    by_cases h : f p < f q-d.val n
    · obtain ⟨x,u,w⟩ := ivt j cf a b (t:=f q-d.val n/2) (by grind) (by grind)
      exact ⟨x,u,by grind⟩
    · obtain ⟨x,u,w⟩ := ivt j cf a b (t:=(f p+f q)/2) (by grind) (by grind)
      exact ⟨x,u,by grind⟩
  let P n := Classical.choose (pick n)
  have m n : K (P n) ∧ f p<f (P n) ∧ f (P n)<f q ∧ f q-d.val n < f (P n) :=
    Classical.choose_spec (pick n)
  obtain ⟨σ,r,x,k,l⟩ := co P (fun n => (m n).1)
  have lim : Lim (fun n => f (P (σ n))) (f q) := by
    intro ε e
    apply ((d.null.subseq r).below ε e).map
    intro n h
    have := (m (σ n)).2.2
    grind
  have eq := fi _ _ k b ((cf _ _ l).unique lim)
  subst x
  exact ⟨_,l,fun n=>⟨(m _).1,(m _).2.1,(m _).2.2.1⟩⟩

theorem between_approach (complete : Complete R) (co : CompactSet K) (j : Joined K)
    (cf : ScalarCont f) (fi : StrictOrder K f) (a : K p) (b : K q)
    (l : f p < f q) :
    ∃ Q,StateLim Q p ∧ ∀ i,K (Q i) ∧ f p<f (Q i) ∧ f (Q i)<f q := by
  obtain ⟨Q,u,t⟩ := approach_left complete co j (negative_cont cf) (neg_strict fi) b a (by grind)
  exact ⟨Q,u,fun n=>⟨(t n).1,by have := (t n).2;grind⟩⟩




end Erdos188.Arc

-- ArcGap.lean
/-! Strict crossing identity on a moving regular arc by an extremum argument.
There is no differentiability requirement on the parametrization. -/
namespace Erdos188.Arc
open Mixed Mixed.Coordinates Mixed.Secants Mixed.Pivot Mixed.Fibers
open East UnitPairSigns

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C O : Pt R → Prop} {K H U B : State R → Prop}
variable {p q z x y : State R} {P Q : Nat → State R} {i j k m : Nat}
variable {e a b v w : Pt R} {s t r d : R}

theorem geom_flip {u v w:R} (pos : 0<u*v) (neg : v*w<0) : u*w<0 := by
  have t := Erdos188.OrderFacts.rule_mul_neg_of_neg_of_pos neg pos
  by_cases h : u*w<0
  · exact h
  have z := Erdos188.OrderFacts.rule_mul_nonneg (show 0≤u*w by grind) (Erdos188.OrderFacts.rule_sq_nonneg (a:=v))
  grind

theorem Flow.orthogonal (h : Flow C K e) (m : K p) (n : norm2 a=1) (o : dot a p.2=0) :
    Cone e a := by
  have u := h.unit p m
  have l := h.wide p m
  have t : dot p.2 a=0 := by dsimp [dot] at o ⊢;grind
  have d := decomp u a
  have g : (wedge p.2 a)^2=1 := by grind
  have y : wedge e a = dot e p.2*wedge p.2 a + wedge e p.2*dot p.2 a := by
    have r := congrArg (fun x => x*wedge e a) u
    dsimp [norm2,dot,wedge] at r ⊢;grind
  have x : dot e a = -(wedge e p.2)*wedge p.2 a := by
    have b := resolve u e a
    have g : wedge p.2 e = - wedge e p.2 := by dsimp [wedge];grind
    grind
  have i : (dot e a)^2 = (rise e p)^2 := by
    rw [x,show (-(wedge e p.2)*wedge p.2 a)^2 = (rise e p)^2*(wedge p.2 a)^2 by
      unfold rise;grind,g];grind
  have j : (wedge e a)^2 = (run e p)^2 := by
    rw [y,t,show (dot e p.2*wedge p.2 a + wedge e p.2*0)^2 =
        (run e p)^2*(wedge p.2 a)^2 by unfold run;grind,g];grind
  unfold Cone
  rw [i,j];exact l

omit [IsStrictOrderedRing R] in
theorem Flow.distinct (h : Flow C K e) (u : Used C K i) (l : K p) (r : K q)
    (ne : p≠q) : markAt p i ≠ markAt q i := by
  intro eq
  exact ne (h.strict i u p q l r (congrArg (wedge e) eq))

theorem arc_ht_jet {d : Scale R} (e : Pt R) (s : R)
    (u : PointJet d (fun n => gap j p (Q n)) (0,0) a) :
    Jet d (fun n => s*(ht e j (Q n)-ht e j p)) 0 (s*wedge e a) := by
  apply jet_same (((Jet.const d s).mul (((Jet.const d e.1).mul u.snd).sub
    ((Jet.const d e.2).mul u.fst))).cast (by grind) (by dsimp [wedge];grind))
  intro n;rw [←ht_gap];rfl

theorem arc_sqd_jet {d : Scale R} (s : R)
    (u : PointJet d (fun n => gap j x (Q n)) (0,0) a)
    (z : dot a x.2=0) :
    Jet d (fun n => s*sqd (markAt (Q n) j) (markAt p i))
      (s*sqd (markAt x j) (markAt p i)) (2*s*dot (gap i p x) a) := by
  let v := minus (markAt x j) (markAt p i)
  have t : dot v a=dot (gap i p x) a := by
    have b : dot v a = dot (gap i p x) a + ((j:R)-(i:R))*dot a x.2 := by
      dsimp [v,gap,dot,markAt,window,minus];grind
    rw [b,z];grind
  have l := (u.fst.add (Jet.const d v.1)).square
  have r := (u.snd.add (Jet.const d v.2)).square
  apply jet_same (((Jet.const d s).mul (l.add r)).cast
      (by dsimp [v,minus,sqd];grind) (by rw [←t];dsimp[dot];grind))
  intro n
  dsimp [sqd,v,gap,minus];grind


theorem arc_ht_negative {d : Scale R} (e : Pt R) (n : Cone e a) (ns : s≠0)
    (u : PointJet d (fun n => gap j x (Q n)) (0,0) a)
    (lt : ∀ k,s*ht e j (Q k)<s*ht e j x) :
    s*wedge e a<0 := by
  rcases Std.lt_trichotomy (s*wedge e a) 0 with k|k|k
  · exact k
  · exact False.elim (n.nz ((Erdos188.OrderFacts.rule_of_mul_eq_zero k).resolve_left ns))
  · obtain ⟨i,m⟩ := ((arc_ht_jet e s u).pos k).pick
    have := lt i
    grind

theorem Flow.previous (h : Flow C K e) (complete : Complete R) (env : UnitEnvelope C O)
    (ui : Used C K i) (uj : Used C K j) (l : K p) (r : K q) (k : K x)
    (ne : p≠q) (s : R) (ns : s≠0)
    (hx : s*ht e j p < s*ht e j x) :
    ∃ z,K z ∧ s*ht e j p < s*ht e j z ∧ s*ht e j z < s*ht e j x ∧
    ((ht e i q-ht e i p)*(ht e j q-ht e j p))*sqd (markAt z j) (markAt p i) <
      ((ht e i q-ht e i p)*(ht e j q-ht e j p))*sqd (markAt x j) (markAt p i) := by
  let f : State R → R := fun t => s*ht e j t
  have cf : ScalarCont f := fun _ _ lim => (Lim.const s).mul (ht_cont e j _ _ lim)
  have fi : StrictOrder K f := by
    intro a b ka kb g
    have es : s*(ht e j a-ht e j b)=0 := by dsimp [f] at g;grind
    have et := (Erdos188.OrderFacts.rule_of_mul_eq_zero es).resolve_left ns
    exact h.strict j uj _ _ ka kb (by grind)
  obtain ⟨Q,lim,kq⟩ := approach_left complete h.compact h.joined cf fi l k hx
  obtain ⟨σ,_,d,a,ua,oa,jt⟩ := tangent complete env h.toPiece uj (state_const x) lim
    (fun _=>k) (fun n=>(kq n).1) (fun n=> h.distinct uj k (kq n).1
      (fun z=>Std.lt_irrefl (show f x<f x from z.symm ▸ (kq n).2.2)))
  let W := (ht e i q-ht e i p)*(ht e j q-ht e j p)
  let I := ht e i x-ht e i p
  let J := ht e j x-ht e j p
  let D := dot (gap i p x) a
  have np : p≠x := by intro eq;subst x;exact Std.lt_irrefl hx
  have n := h.orthogonal k ua oa
  have neg : s*wedge e a<0 := arc_ht_negative e n ns jt (fun n=>(kq (σ n)).2.2)
  have neg' : J * wedge e a < 0 := geom_flip (show 0<J*s by dsimp[J];grind) neg
  have z := Cone.product h.ref (h.lean i ui p x l k (h.distinct ui l k np)) n
  rw [ht_gap] at z
  have z' : (I*D)*J < 0 := geom_flip (v:=wedge e a) (by dsimp [I,D];grind) (by grind)
  have con : 0<W*(I*J) := concordance complete h.compact h.joined (ht_cont e i)
    (ht_cont e j) (h.strict i ui) (h.strict j uj) l r l k ne np
  have bad : W*D<0 := geom_flip con (by grind)
  have seq := arc_sqd_jet (i:=i) (p:=p) W jt oa
  obtain ⟨n,m⟩ := (seq.neg (by change 2*W*D<0;grind)).pick
  exact ⟨Q (σ n),(kq _).1,(kq _).2.1,(kq _).2.2,m⟩

theorem Flow.cross (h : Flow C K e) (complete : Complete R) (env : UnitEnvelope C O)
    (ui : Used C K i) (uj : Used C K j) (l : K p) (r : K q) (ne : p≠q) :
    0 < ((ht e i q-ht e i p)*(ht e j q-ht e j p))*
      (sqd (markAt q j) (markAt p i)-((j:R)-(i:R))^2) := by
  let s := ht e j q-ht e j p
  have ns : s≠0 := by
    intro g
    exact ne (h.strict j uj _ _ l r (by dsimp [s] at g;grind))
  let f : State R → R := fun z => s*ht e j z
  have lt : f p<f q := by
    have z := Erdos188.OrderFacts.rule_sq_pos ns
    dsimp [s,f] at *;grind
  let W := (ht e i q-ht e i p)*(ht e j q-ht e j p)
  let G : State R → R := fun z=>W*sqd (markAt z j) (markAt p i)
  have cf : ScalarCont f := fun _ _ lim => (Lim.const s).mul (ht_cont e j _ _ lim)
  have cg : ScalarCont G := fun _ _ lim => (Lim.const W).mul (moving_distance j (markAt p i) lim)
  obtain ⟨x,⟨k,a,b⟩,t⟩ := floor_of complete (segment_compact h.compact cf (f p) (f q)) cg
      (p:=p) ⟨l,by grind⟩
  have best : ∀ y,K y → f p < f y → f y ≤ f q → G x < G y := by
    intro y u v w
    obtain ⟨z,m,e,d,g⟩ := h.previous complete env ui uj l r u ne s ns v
    exact Std.lt_of_le_of_lt (t z ⟨m,Std.le_of_lt e,Std.le_trans (Std.le_of_lt d) w⟩) g
  have t' := best q r lt (by grind)
  have e' : f p=f x := by
    by_cases o : f p<f x
    · exact False.elim (Std.lt_irrefl (best x k o b))
    grind
  have eq : x=p := by
    have s' : s*(ht e j x-ht e j p)=0 := by dsimp [f] at e';grind
    have n := (Erdos188.OrderFacts.rule_of_mul_eq_zero s').resolve_left ns
    exact h.strict j uj _ _ k l (by grind)
  subst x
  unfold G at t'
  rw [mark_distance p (h.unit _ l)] at t'
  change 0 < W * _
  grind



end Erdos188.Arc

-- ArcRanked.lean
/-! Order the physical rays by a projective coordinate. The denominator
at every used site is nonzero. The rank remains valid at every pair of
distinct configurations of the arc. -/
namespace Erdos188.Arc
open Mixed Mixed.Coordinates Mixed.Secants Mixed.Pivot Mixed.Fibers
open East UnitPairSigns

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C O : Pt R → Prop} {K H U B : State R → Prop}
variable {p q z x y : State R} {P Q : Nat → State R} {i j k m : Nat}
variable {e a b v w : Pt R} {s t r d : R}

def changeY (e : Pt R) (p q : State R) (i : Nat) := ht e i q - ht e i p
def baseY (e : Pt R) (p q : State R) := wedge e q.1 - wedge e p.1
def stepY (e : Pt R) (p q : State R) := rise e q - rise e p
def indexR (e : Pt R) (p q : State R) (i : Nat) :=
  ((i:R)*baseY e p q - stepY e p q)*(changeY e p q i)⁻¹

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem changeY_decomp (e : Pt R) (p q : State R) (i : Nat) :
    changeY e p q i = baseY e p q + (i:R)*stepY e p q := by
  dsimp [changeY,baseY,stepY]
  rw [ht_eq,ht_eq];grind

theorem Flow.nonzero (h : Flow C K e) (u : Used C K i) (l : K p) (r : K q)
    (ne : p≠q) : changeY e p q i≠0 := by
  intro g
  exact ne (h.strict i u p q l r (by unfold changeY at g;grind))

theorem indexR_mul (u : changeY e p q i ≠0) :
    indexR e p q i * changeY e p q i = (i:R)*baseY e p q - stepY e p q := by
  have l := Erdos188.OrderFacts.rule_mul_inv_cancel u
  dsimp [indexR];grind

theorem indexR_sign (u : changeY e p q i ≠0) (v : changeY e p q j ≠0) (lt : i<j) :
    0 < (indexR e p q j-indexR e p q i)*(changeY e p q i * changeY e p q j) := by
  have a := indexR_mul u
  have b := indexR_mul v
  have x := changeY_decomp e p q i
  have y := changeY_decomp e p q j
  have eq : (indexR e p q j-indexR e p q i)*(changeY e p q i * changeY e p q j) =
      ((j:R)-(i:R))*((baseY e p q)^2 + (stepY e p q)^2) := by
    have d := congrArg (fun t => t*changeY e p q j) a
    have c := congrArg (fun t => t*changeY e p q i) b
    grind
  rw [eq]
  have cast := Erdos188.OrderFacts.rule_natCast_lt_natCast_of_lt (R:=R) _ _ lt
  refine Erdos188.OrderFacts.rule_mul_pos (by grind) ?_
  by_cases h : baseY e p q=0
  · have g : stepY e p q≠0 := by intro z;apply u;grind
    have := Erdos188.OrderFacts.rule_sq_pos g
    grind
  · have := Erdos188.OrderFacts.rule_sq_pos h
    have := Erdos188.OrderFacts.rule_sq_nonneg (a:=stepY e p q)
    grind

theorem geom_same {u v w:R} (pos : 0<u*v) (pos' : 0<v*w) : 0<u*w := by
  have g := geom_flip (w:= -w) pos (by grind)
  grind

structure Ranked (C : Pt R → Prop) (K : State R → Prop) (e : Pt R) (f : Nat→R) : Prop
    extends Flow C K e where
  cross_sign : ∀ i j,Used C K i→Used C K j→i<j→∀p q,K p→K q→p≠q→
    0 < (f j-f i)*(sqd (markAt q j) (markAt p i)-((j:R)-(i:R))^2)

theorem Flow.rank (h : Flow C K e) (complete : Complete R) (env : UnitEnvelope C O) :
    ∃f,Ranked C K e f := by
  obtain ⟨x,y,k,l,ne⟩ := h.nontrivial
  refine ⟨indexR e x y,h,?_⟩
  intro i j a b t p q u v w
  have z := indexR_sign (h.nonzero a k l ne) (h.nonzero b k l ne) t
  have m := concordance complete h.compact h.joined (ht_cont e i) (ht_cont e j)
    (h.strict i a) (h.strict j b) k l u v ne w
  exact geom_same (geom_same z m) (h.cross complete env a b u v w)

variable {f : Nat→R}

theorem Ranked.distinct (h : Ranked C K e f) (a : Used C K i) (b : Used C K j) (t : i<j) :
    f i≠f j := by
  obtain ⟨x,y,l,r,n⟩ := h.nontrivial
  have z := h.cross_sign i j a b t x y l r n
  intro eq
  rw [eq] at z; grind

theorem Ranked.long (h : Ranked C K e f) (a : Used C K i) (b : Used C K j) (t : i<j)
    (d : f i<f j) (l : K p) (r : K q) (n : p≠q) :
    ((j:R)-(i:R))^2<sqd (markAt q j) (markAt p i) := by
  rcases Erdos188.OrderFacts.rule_mul_pos_iff.mp (h.cross_sign i j a b t p q l r n) with g|g <;> grind

theorem Ranked.short (h : Ranked C K e f) (a : Used C K i) (b : Used C K j) (t : i<j)
    (d : f j<f i) (l : K p) (r : K q) (n : p≠q) :
    sqd (markAt q j) (markAt p i)<((j:R)-(i:R))^2 := by
  rcases Erdos188.OrderFacts.rule_mul_pos_iff.mp (h.cross_sign i j a b t p q l r n) with g|g <;> grind



end Erdos188.Arc

-- ArcStationary.lean
namespace Erdos188.Arc
open Mixed Mixed.Coordinates Mixed.Secants Mixed.Pivot Mixed.Fibers
open East UnitPairSigns

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C O : Pt R → Prop} {K H U B : State R → Prop}
variable {p q z x y : State R} {P Q : Nat → State R} {i j k m : Nat}
variable {e a b v w : Pt R} {s t r d : R}
namespace Stationary

theorem east_eq {v w : Pt R} (u : norm2 v=1) (z : norm2 w=1)
    (a : 0<v.1) (b : 0<w.1) (same : v.2=w.2) : v=w := by
  have e : (v.1+w.1)*(v.1-w.1)=0 := by unfold norm2 at *; grind
  have m := (Erdos188.OrderFacts.rule_of_mul_eq_zero e).resolve_left (show v.1+w.1≠0 by grind)
  exact Prod.ext (by grind) same

theorem y_value (h : Joined K) (a : K p) (b : K q) (l : p.2.2<t) (r : t<q.2.2) :
    ∃ z, K z ∧ z.2.2=t := by
  apply Classical.byContradiction
  intro no
  apply h (fun p => p.2.2<t) (fun p => t<p.2.2)
    (fun _ m _ lim => lim.w.below _ m) (fun _ m _ lim => lim.w.above _ m) _ _ p q a b l r
  · intro z k
    rcases Std.lt_trichotomy z.2.2 t with a|a|a
    · exact .inl a
    · exact (no ⟨z,k,a⟩).elim
    · exact .inr a
  · intro _ _ a b
    exact Std.lt_irrefl (Std.lt_trans a b)

structure Base (C : Pt R → Prop) (K : State R → Prop) (i : Nat) (x : State R) : Prop where
  piece : Piece C K
  used : Used C K i
  fixed : ∀ z, K z → markAt z i = markAt x i
  mem : K x
  inner : ∃ p q, K p ∧ K q ∧ p.2.2<x.2.2 ∧ x.2.2<q.2.2

theorem choose_base (h : Piece C K) (f : Used C K i)
    (fixed : ∀ p q,K p→K q→markAt p i=markAt q i) : ∃ x, Base C K i x := by
  obtain ⟨p,q,a,b,ne⟩ := h.nontrivial
  have d : p.2.2≠q.2.2 := by
    intro eq
    have t := east_eq (h.unit p a) (h.unit q b) (h.east p a) (h.east q b) eq
    have f := congrArg Prod.fst (fixed _ _ a b)
    have g := congrArg Prod.snd (fixed _ _ a b)
    dsimp [markAt,window] at f g
    exact ne (Prod.ext (Prod.ext (by grind) (by grind)) t)
  have pair : ∃ p q, K p ∧ K q ∧ p.2.2<q.2.2 := by
    rcases Std.lt_trichotomy p.2.2 q.2.2 with l|l|l
    · exact ⟨p,q,a,b,l⟩
    · exact (d l).elim
    · exact ⟨q,p,b,a,l⟩
  obtain ⟨p,q,mp,mq,g⟩ := pair
  let t := (p.2.2+q.2.2)*2⁻¹
  have l : p.2.2<t := by unfold t;grind
  have r : t<q.2.2 := by unfold t;grind
  obtain ⟨z,m,e⟩ := y_value h.joined mp mq l r
  exact ⟨z,h,f,fun y u => fixed _ _ u m,m,p,q,mp,mq,e.symm ▸ l,e.symm ▸ r⟩

omit [IsStrictOrderedRing R] in
theorem Base.unit (h : Base C K i x) : norm2 x.2=1 := h.piece.unit x h.mem

theorem Base.arc (h : Base C K i x) (V : Nat → Pt R)
    (l : Lim (fun n => (V n).1) x.2.1) (r : Lim (fun n => (V n).2) x.2.2) :
    Tail fun n => norm2 (V n)=1 → ∃ z, K z ∧ z.2=V n := by
  obtain ⟨p,q,mp,mq,a,b⟩ := h.inner
  apply ((l.above 0 (h.piece.east x h.mem)).both ((r.above _ a).both (r.below _ b))).map
  intro n w unit
  obtain ⟨z,m,e⟩ := y_value h.piece.joined mp mq w.2.1 w.2.2
  exact ⟨z,m,east_eq (h.piece.unit z m) unit (h.piece.east z m) w.1 e⟩

theorem Base.nonzero (h : Base C K i x) (l : StateLim P x) :
    Tail fun n => Clear C (P n) → markAt (P n) i≠markAt x i := by
  apply (h.arc (fun i => (P i).2) l.v l.w).map
  intro n a c eq
  obtain ⟨z,b,e⟩ := a c.1
  have he := eq.trans (h.fixed _ b).symm
  have u := congrArg Prod.fst he
  have v := congrArg Prod.snd he
  dsimp [markAt,window] at u v
  have id : P n=z := Prod.ext (Prod.ext (by grind) (by grind)) e.symm
  obtain ⟨j,f,_⟩ := h.used
  exact c.2 _ f.1 (id.symm ▸ f.2 z b)

def rad (R : Type) [Field R] (i j : Nat) : R := (j:R)-(i:R)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem shift (z : State R) (i j : Nat) :
    markAt z j = move (markAt z i) z.2 (rad R i j) := by
  apply Prod.ext <;> dsimp [markAt,window,move,rad] <;> grind

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem radius_succ (i j : Nat) : rad R i (j+1) = rad R i j+1 := by
  unfold rad; rw [Erdos188.OrderFacts.rule_natCast_succ];grind

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem along (a v : Pt R) (u : norm2 v=1) (d t : R) :
    sqd (move a v d) (move a v t) = (d-t)^2 := by
  have e : sqd (move a v d) (move a v t) = (d-t)^2 * norm2 v := by
    dsimp [sqd,move,norm2]; grind
  grind

theorem Base.radial (h : Base C K i x) (complete : Complete R) (g : j≠i) (l : StateLim P x) :
    Tail fun n => ∃ z t, K z ∧ 0<t ∧ rad R i j -1 < rad R i j*t ∧ rad R i j*t < rad R i j+1 ∧
      markAt (P n) j = move (markAt x i) z.2 (rad R i j*t) := by
  obtain ⟨s⟩ := root_exists complete
  let d := rad R i j
  let a := markAt x i
  let Y n := markAt (P n) j
  let U n : Pt R := (((Y n).1-a.1)*d⁻¹,((Y n).2-a.2)*d⁻¹)
  have inv := Erdos188.OrderFacts.rule_mul_inv_cancel (show d≠0 from cast_offset g)
  have e : markAt x j = move a x.2 d := shift x i j
  have ul : Lim (fun n => (U n).1) x.2.1 := by
    have q := (((mcont j P x l).1).sub (Lim.const a.1)).mul (Lim.const d⁻¹)
    rw [show ((markAt x j).1-a.1)*d⁻¹ = x.2.1 by rw [e]; dsimp [move]; grind] at q
    exact q
  have ur : Lim (fun n => (U n).2) x.2.2 := by
    have q := (((mcont j P x l).2).sub (Lim.const a.2)).mul (Lim.const d⁻¹)
    rw [show ((markAt x j).2-a.2)*d⁻¹ = x.2.2 by rw [e]; dsimp [move]; grind] at q
    exact q
  have n : Lim (fun i => norm2 (U i)) 1 := by
    have q : Lim (fun i => norm2 (U i)) (norm2 x.2) := ul.square.add ur.square
    rw [h.unit] at q; exact q
  let t k := s.root (norm2 (U k))
  let V k := ((U k).1*(t k)⁻¹,(U k).2*(t k)⁻¹)
  have tl : Lim t 1 := n.root s 1 (by grind) (by grind)
  have tr := tl.inv (by grind)
  have b : Lim (fun i => d*t i) d := by
    have q := (Lim.const d).mul tl
    rw [show d*1=d by grind] at q;exact q
  have vl : Lim (fun n => (V n).1) x.2.1 := by
    have q := ul.mul tr
    rw [show x.2.1 * (1:R)⁻¹ = x.2.1 by grind] at q; exact q
  have vr : Lim (fun n => (V n).2) x.2.2 := by
    have q := ur.mul tr
    rw [show x.2.2 * (1:R)⁻¹ = x.2.2 by grind] at q; exact q
  apply ((h.arc V vl vr).both ((n.above 0 (by grind)).both
    ((b.above (d-1) (by grind)).both (b.below (d+1) (by grind))))).map
  rintro i ⟨hit,pos,lo,hi⟩
  have ti : 0<t i := s.positive _ pos
  have ts : (t i)^2 = norm2 (U i) := s.square _ pos
  have tn := Erdos188.OrderFacts.rule_mul_inv_cancel (show t i ≠ 0 by grind)
  have un : norm2 (V i) = 1 := by
    have q : norm2 (V i) = norm2 (U i)*((t i)⁻¹)^2 := by dsimp [norm2,V];grind
    rw [q,←ts];grind
  obtain ⟨z,m,e⟩ := hit un
  refine ⟨z,t i,m,ti,lo,hi,?_⟩
  change Y i = move a z.2 (d*t i)
  rw [e]
  apply Prod.ext <;> dsimp [move,V,U] <;> grind

theorem pos_shift (ne : i≠j) (neq : i≠j+1) : 0 < rad R i j * rad R i (j+1) := by
  by_cases b : i<j
  · have lo := Erdos188.OrderFacts.rule_natCast_lt_natCast_of_lt (R:=R) _ _ b
    have hi := Erdos188.OrderFacts.rule_natCast_lt_natCast_of_lt (R:=R) _ _ (show i<j+1 by omega)
    exact Erdos188.OrderFacts.rule_mul_pos (by unfold rad;grind) (by unfold rad; grind)
  · have lo := Erdos188.OrderFacts.rule_natCast_lt_natCast_of_lt (R:=R) _ _ (show j<i by omega)
    have hi := Erdos188.OrderFacts.rule_natCast_lt_natCast_of_lt (R:=R) _ _ (show j+1<i by omega)
    have m := Erdos188.OrderFacts.rule_mul_pos (show 0<(i:R)-j by grind) (show 0<(i:R)-↑(j+1) by grind)
    unfold rad;grind

theorem Base.apart (h : Base C K i x) (my : K y) (mz : K z) (ne : y.2≠z.2)
    (g : i≠j) (k : i≠j+1) : 1 < sqd (markAt y j) (markAt z (j+1)) := by
  have uy := h.piece.unit y my
  have uz := h.piece.unit z mz
  have eq : sqd (markAt y j) (markAt z (j+1)) =
      1 + rad R i j * rad R i (j+1) * sqd y.2 z.2 := by
    rw [shift y i j,shift z i (j+1),h.fixed _ my,h.fixed _ mz,radius_succ]
    dsimp [sqd,move,norm2] at uy uz ⊢
    grind
  have pos : 0 < sqd y.2 z.2 := by
    have a := Erdos188.OrderFacts.rule_sq_nonneg (a:=y.2.1-z.2.1)
    have b := Erdos188.OrderFacts.rule_sq_nonneg (a:=y.2.2-z.2.2)
    have c := sqd_nonzero ne
    unfold sqd at c ⊢;grind
  have m := Erdos188.OrderFacts.rule_mul_pos (pos_shift g k) pos
  grind

theorem Base.far (h : Base C K i x) (complete : Complete R) (env : UnitEnvelope C O)
    (l : StateLim P x) (f : Edge C K j) (g : i≠j) (k : i≠j+1) :
    Tail fun n => (C (markAt (P n) j) → ∀ z,K z → 1≤sqd (markAt (P n) j) (markAt z (j+1))) ∧
                  (C (markAt (P n) (j+1)) → ∀ z,K z → 1≤sqd (markAt (P n) (j+1)) (markAt z j)) := by
  obtain ⟨y,_,m,_,a,_⟩ := h.inner
  have ne : y.2≠x.2 := fun q => Std.lt_irrefl (by rw [q] at a; exact a)
  have b := h.apart h.mem m (Ne.symm ne) g k
  have c := h.apart m h.mem ne g k
  rw [sqd_symm] at c
  have lhs := (moving_distance j (markAt y (j+1)) l).above 1 b
  have rhs := (moving_distance (j+1) (markAt y j) l).above 1 c
  apply (lhs.both rhs).map
  rintro n ⟨q,t⟩
  rw [sqd_symm] at q t
  constructor
  · intro cp z mz
    rw [sqd_symm]
    have no : ¬ sqd (markAt z (j+1)) (markAt (P n) j)<1 :=
      fun low => straddle complete env h.piece.joined (mcont (j+1))
        (fun p mp => (f.2 p mp).2) mz m cp low q
    grind
  · intro cp z mz
    rw [sqd_symm]
    have no : ¬ sqd (markAt z j) (markAt (P n) (j+1))<1 :=
      fun low => straddle complete env h.piece.joined (mcont j)
        (fun p mp => (f.2 p mp).1) mz m cp low t
    grind

def rank (R : Type) [Field R] (i j : Nat) := -(rad R i j)⁻¹
def width (x : State R) (i : Nat) (p : State R) := norm2 (gap i x p)
def speed (x : State R) (i : Nat) (p : State R) := 2 * dot (gap i x p) p.2

theorem width_pos (ne : markAt p i ≠ markAt x i) : 0<width x i p := by
  have n := sqd_nonzero ne
  have a := Erdos188.OrderFacts.rule_sq_nonneg (a:=(markAt p i).1-(markAt x i).1)
  have b := Erdos188.OrderFacts.rule_sq_nonneg (a:=(markAt p i).2-(markAt x i).2)
  dsimp [width,gap,norm2,sqd,minus] at n ⊢;grind

theorem relation (h : Base C K i x) (mz : K z) (u : norm2 p.2=1) (g : i≠j)
    (eq : markAt p j = move (markAt x i) z.2 (rad R i j*t)) :
    speed x i p - rank R i j*width x i p = (rad R i j*t-rad R i j)*(t+1) := by
  have s : sqd (markAt p j) (markAt x i) = (rad R i j*t)^2 := by
    rw [eq]
    have norm := h.piece.unit _ mz
    dsimp [sqd,move,norm2] at norm ⊢;grind
  have e : sqd (markAt p j) (markAt x i) =
      width x i p + rad R i j * speed x i p + (rad R i j)^2 := by
    rw [shift p i]
    dsimp [sqd,move,width,speed,gap,norm2,minus,dot] at u ⊢;grind
  have n := Erdos188.OrderFacts.rule_mul_inv_cancel (show rad R i j ≠ 0 from cast_offset (Ne.symm g))
  have a := congrArg (fun v => v*(rad R i j)⁻¹) (e.symm.trans s)
  dsimp [rank] at a ⊢;grind

theorem left_bound (h : Base C K i x) (mz : K z) (u : norm2 p.2=1) (g : i≠j)
    (pos : 0<t) (hi : rad R i j*t<rad R i j+1)
    (eq : markAt p j=move (markAt x i) z.2 (rad R i j*t))
    (far : 1≤sqd (markAt p j) (markAt z (j+1))) :
    speed x i p ≤ rank R i j * width x i p := by
  have rel := relation h mz u g eq
  rw [eq,shift z i (j+1),h.fixed z mz,radius_succ,along _ _ (h.piece.unit _ mz)] at far
  have less : rad R i j*t ≤ rad R i j := by
    apply Classical.byContradiction
    intro bad
    have lt := Erdos188.OrderFacts.rule_mul_pos (show 0 < rad R i j*t-rad R i j by grind)
      (show 0 < rad R i j+2-rad R i j*t by grind)
    grind
  have a := Erdos188.OrderFacts.rule_mul_nonneg (show 0≤rad R i j-rad R i j*t by grind)
    (show 0≤t+1 by grind)
  grind

theorem right_bound (h : Base C K i x) (mz : K z) (u : norm2 p.2=1) (g : i≠j+1)
    (pos : 0<t) (lo : rad R i (j+1)-1 < rad R i (j+1)*t)
    (eq : markAt p (j+1)=move (markAt x i) z.2 (rad R i (j+1)*t))
    (far : 1≤sqd (markAt p (j+1)) (markAt z j)) :
    rank R i (j+1) * width x i p ≤ speed x i p := by
  have rel := relation h mz u g eq
  rw [eq,shift z i j,h.fixed z mz,along _ _ (h.piece.unit _ mz)] at far
  rw [show rad R i j=rad R i (j+1)-1 by rw [radius_succ];grind] at far
  have more : rad R i (j+1) ≤ rad R i (j+1)*t := by
    apply Classical.byContradiction
    intro bad
    have lt := Erdos188.OrderFacts.rule_mul_pos (show 0 < rad R i (j+1)-rad R i (j+1)*t by grind)
      (show 0 < rad R i (j+1)*t+2-rad R i (j+1) by grind)
    grind
  have a := Erdos188.OrderFacts.rule_mul_nonneg (show 0≤rad R i (j+1)*t-rad R i (j+1) by grind)
    (show 0≤t+1 by grind)
  grind

def ValidRay (C : Pt R → Prop) (x : State R) (i j : Nat) (p : State R) :=
  (C (markAt p j) → speed x i p ≤ rank R i j * width x i p) ∧
  (C (markAt p (j+1)) → rank R i (j+1) * width x i p ≤ speed x i p)

theorem Base.ray (h : Base C K i x) (complete : Complete R) (env : UnitEnvelope C O)
    (l : StateLim P x) (f : Edge C K j) (g : i≠j) (k : i≠j+1) :
    Tail fun n => Clear C (P n) → ValidRay C x i j (P n) := by
  apply ((h.far complete env l f g k).both ((h.radial complete (Ne.symm g) l).both
    (h.radial complete (Ne.symm k) l))).map
  rintro n ⟨⟨a,b⟩,⟨z,t,m,u,_,hi,e⟩,⟨w,r,v,s,lo,_,d⟩⟩ c
  exact ⟨fun cp => left_bound h m c.1 g u hi e (a cp _ m),
          fun cp => right_bound h v c.1 k s lo d (b cp _ v)⟩

theorem rank_order (a : i≠j) (b : i≠j+1) : rank R i j < rank R i (j+1) := by
  have l := Erdos188.OrderFacts.rule_mul_inv_cancel (show rad R i j≠0 from cast_offset (Ne.symm a))
  have u := Erdos188.OrderFacts.rule_mul_inv_cancel (show rad R i (j+1)≠0 from cast_offset (Ne.symm b))
  have e : (rank R i (j+1)-rank R i j)*(rad R i j*rad R i (j+1))=1 := by
    have m := radius_succ (R:=R) i j
    dsimp [rank];grind
  apply Classical.byContradiction
  intro bad
  have q := Erdos188.OrderFacts.rule_mul_nonneg (show 0≤rank R i j-rank R i (j+1) by grind)
    (Std.le_of_lt (pos_shift (R:=R) a b))
  grind

theorem rank_range (ne : i≠j) : -1≤rank R i j ∧ rank R i j≤1 := by
  have d := Erdos188.OrderFacts.rule_mul_inv_cancel (show rad R i j≠0 from cast_offset (Ne.symm ne))
  have h : 1 ≤ rad R i j ∨ rad R i j ≤ -1 := by
    rcases Nat.lt_or_gt_of_ne ne with e|e
    · have t := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le (R:=R) _ _ e
      rw [Erdos188.OrderFacts.rule_natCast_succ] at t
      left; unfold rad;grind
    · have t := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le (R:=R) _ _ e
      rw [Erdos188.OrderFacts.rule_natCast_succ] at t
      right; unfold rad;grind
  have e : rank R i j * rad R i j = -1 := by unfold rank;grind
  constructor
  · apply Classical.byContradiction
    intro bad
    have u : 0< -1-rank R i j := by grind
    rcases h with h|h
    · have q := Erdos188.OrderFacts.rule_mul_pos u (show 0<rad R i j by grind)
      grind
    · have q := Erdos188.OrderFacts.rule_mul_neg_of_pos_of_neg u (show rad R i j<0 by grind)
      grind
  · apply Classical.byContradiction
    intro bad
    have u : 0<rank R i j - 1 := by grind
    rcases h with h|h
    · have q := Erdos188.OrderFacts.rule_mul_pos u (show 0<rad R i j by grind)
      grind
    · have q := Erdos188.OrderFacts.rule_mul_neg_of_pos_of_neg u (show rad R i j<0 by grind)
      grind

theorem orientation (uv : norm2 v=1) (uw : norm2 w=1) (x : 0<v.1) (y : 0<w.1)
    (z : v.2 < w.2) : 0 < wedge v w := by
  have u := Erdos188.OrderFacts.rule_sq_pos (show v.1+w.1≠0 by grind)
  have t := Erdos188.OrderFacts.rule_sq_nonneg (a:=v.2+w.2)
  have p : 0 < 1 + dot v w := by dsimp [norm2,dot] at uv uw ⊢; grind
  have e : wedge v w*(v.1+w.1)=(w.2-v.2)*(1+dot v w) := by
    dsimp [norm2,dot,wedge] at uv uw ⊢; grind
  have c := Erdos188.OrderFacts.rule_mul_pos (show 0 < w.2-v.2 by grind) p
  apply Classical.byContradiction
  intro bad
  have b := Erdos188.OrderFacts.rule_mul_nonneg (show 0 ≤ -wedge v w by grind) (show 0 ≤ v.1+w.1 by grind)
  grind

theorem tangent_sides (h : Base C K i x) (unit : norm2 a=1) (perp : dot a x.2=0) :
    ∃ y z, K y ∧ K z ∧ dot a y.2<0 ∧ 0<dot a z.2 := by
  obtain ⟨p,q,mp,mq,l,r⟩ := h.inner
  have pos := h.piece.east x h.mem
  have m := orientation (h.piece.unit _ mp) h.unit (h.piece.east _ mp) pos l
  have n := orientation h.unit (h.piece.unit _ mq) pos (h.piece.east _ mq) r
  have nz : a.2 ≠ 0 := by
    intro ha
    have hz : a.1*x.2.1=0 := by unfold dot at perp;grind
    have hn := (Erdos188.OrderFacts.rule_of_mul_eq_zero hz).resolve_right (show x.2.1≠0 by grind)
    dsimp [norm2] at unit;grind
  have ep : dot a p.2*x.2.1 = -(a.2*wedge p.2 x.2) := by
    dsimp [dot,wedge] at perp ⊢;grind
  have eq : dot a q.2*x.2.1 = a.2*wedge x.2 q.2 := by
    dsimp [dot,wedge] at perp ⊢;grind
  have high : ∀ t:R, 0<t*x.2.1 → 0<t := by
    intro t h;apply Classical.byContradiction;intro bad
    have u := Erdos188.OrderFacts.rule_mul_nonneg (show 0 ≤ -t by grind) (Std.le_of_lt pos)
    grind
  have low : ∀ t:R, t*x.2.1<0 → t<0 := by
    intro t h
    have u := high (-t) (by grind)
    grind
  rcases Std.lt_trichotomy a.2 0 with d|d|d
  · have e := Erdos188.OrderFacts.rule_mul_pos (show 0 < -a.2 by grind) m
    have f := Erdos188.OrderFacts.rule_mul_pos (show 0 < -a.2 by grind) n
    exact ⟨q,p,mq,mp,low _ (by grind),high _ (by grind)⟩
  · exact (nz d).elim
  · have e := Erdos188.OrderFacts.rule_mul_pos d m
    have f := Erdos188.OrderFacts.rule_mul_pos d n
    exact ⟨p,q,mp,mq,low _ (by grind),high _ (by grind)⟩

variable {scale : Scale R}

theorem tangent (l : StateLim P x) (j : PointJet scale (fun n => gap i x (P n)) (0,0) a)
    (bounds : ∀ n, -width x i (P n) ≤ speed x i (P n) ∧ speed x i (P n) ≤ width x i (P n)) :
    dot a x.2=0 := by
  have flat : Jet scale (fun n => width x i (P n)) 0 0 :=
    (j.fst.square.add j.snd.square).cast (by dsimp;grind) (by dsimp;grind)
  have fast : Jet scale (fun n => speed x i (P n)) 0 (2 * dot a x.2) := by
    constructor
    · have s := (Lim.const (2:R)).mul ((j.fst.lim.mul l.v).add (j.snd.lim.mul l.w))
      rw [show 2*((0:R)*x.2.1+0*x.2.2)=0 by grind] at s
      exact s
    · have s := (Lim.const (2:R)).mul ((j.fst.rate.mul l.v).add (j.snd.rate.mul l.w))
      apply s.same
      intro n;dsimp [speed,dot]; grind
  rcases Std.lt_trichotomy (dot a x.2) 0 with d|d|d
  · obtain ⟨n,z⟩ := ((fast.add flat).neg (by grind)).pick
    have b := (bounds n).1
    grind
  · exact d
  · obtain ⟨n,z⟩ := ((fast.sub flat).pos (by grind)).pick
    have b := (bounds n).2
    grind

omit [IsStrictOrderedRing R] in
theorem fixed_squared (h : Base C K i x) (m : K z) (k : Nat) (q : State R) :
    sqd (gap i x q) (move (0,0) z.2 (rad R i k)) =
      sqd (markAt z k) (markAt q i) := by
  rw [shift z i k,h.fixed _ m]
  dsimp [sqd,gap,minus,move];grind

theorem fixed_jet (h : Base C K i x) (m : K z) (u : (rad R i k)^2=1)
    (j : PointJet scale (fun n => gap i x (P n)) (0,0) a) :
    Jet scale (fun n => sqd (markAt z k) (markAt (P n) i)) 1 (-2*rad R i k*dot a z.2) := by
  have n := h.piece.unit _ m
  have e : sqd ((0,0) : Pt R) (move (0,0) z.2 (rad R i k))=1 := by
    dsimp [sqd,norm2,move] at n ⊢;grind
  have t : Jet scale (fun n => sqd (gap i x (P n)) (move (0,0) z.2 (rad R i k)))
      1 (-2*rad R i k*dot a z.2) :=
    (j.dist (move (0,0) z.2 (rad R i k))).cast e (by dsimp [move,dot];grind)
  rw [show (fun n => sqd (gap i x (P n)) (move (0,0) z.2 (rad R i k))) =
      (fun n => sqd (markAt z k) (markAt (P n) i)) from funext (fun n => fixed_squared h m k _)] at t
  exact t

theorem Base.escape (h : Base C K i x) (complete : Complete R) (env : UnitEnvelope C O)
    (l : StateLim P x) (j : PointJet scale (fun n => gap i x (P n)) (0,0) a)
    (unit : norm2 a=1) (hit : ∀n,C (markAt (P n) i))
    (bounds : ∀ n, -width x i (P n) ≤ speed x i (P n) ∧ speed x i (P n) ≤ width x i (P n)) :
    False := by
  obtain ⟨p,q,mp,mq,lp,rq⟩ := tangent_sides h unit (tangent l j bounds)
  obtain ⟨k,edge,eq⟩ := h.used
  rcases eq with rfl|rfl
  · have r : rad R i (i+1)=1 := by rw [radius_succ];unfold rad;grind
    have u : (rad R i (i+1))^2=1 := by grind
    obtain ⟨n,a,b⟩ := (((fixed_jet h mq u j).neg (by rw [r];grind)).both
      ((fixed_jet h mp u j).pos (by rw [r];grind))).pick
    exact straddle complete env h.piece.joined (mcont (i+1)) (fun _ hz => (edge.2 _ hz).2)
      mq mp (hit n) a b
  · have r : rad R (k+1) k= -1 := by unfold rad;rw [Erdos188.OrderFacts.rule_natCast_succ];grind
    have u : (rad R (k+1) k)^2=1 := by grind
    obtain ⟨n,a,b⟩ := (((fixed_jet h mp u j).neg (by rw [r];grind)).both
      ((fixed_jet h mq u j).pos (by rw [r];grind))).pick
    exact straddle complete env h.piece.joined (mcont k) (fun _ hz => (edge.2 _ hz).1)
      mp mq (hit n) a b

theorem Base.pivot (h : Base C K i x) (complete : Complete R) (env : UnitEnvelope C O)
    (l : StateLim P x) :
    Tail fun n => markAt (P n) i ≠ markAt x i → C (markAt (P n) i) →
      speed x i (P n)< -width x i (P n) ∨ width x i (P n)<speed x i (P n) := by
  apply tail_of_no_subseq
  intro σ inc bad
  have ne : ∀ n,focus i x≠focus i (P (σ n)) := by
    intro n e
    exact bad n (fun h => (h (congrArg Prod.fst e.symm)).elim)
  obtain ⟨τ,nt,t,a,b,j⟩ := normalize_pair complete (focus_lim (state_const x) i)
    (focus_lim (l.subseq inc) i) ne
  have e := jet_const_rate j.step.fst (by intro n; dsimp [minus,focus];grind)
  have f := jet_const_rate j.step.snd (by intro n; dsimp [minus,focus];grind)
  have un : norm2 a=1 := by have u := j.unit; dsimp [norm2,sphere] at u ⊢;grind
  have cp : ∀ n,C (markAt (P (σ (τ n))) i) := by
    intro n;apply Classical.byContradiction;intro no
    exact bad (τ n) (fun _ c => (no c).elim)
  apply h.escape complete env ((l.subseq inc).subseq nt) j.base un cp
  intro n
  have n1 : ¬ speed x i (P (σ (τ n))) < -width x i (P (σ (τ n))) :=
    fun r => bad (τ n) (fun _ _ => .inl r)
  have n2 : ¬ width x i (P (σ (τ n))) < speed x i (P (σ (τ n))) :=
    fun r => bad (τ n) (fun _ _ => .inr r)
  exact ⟨by grind,by grind⟩

structure Good (C : Pt R → Prop) (K : State R → Prop) (x : State R) (i : Nat) (p : State R) : Prop where
  retain : ∀j, j<9 → C (markAt p j) → C (markAt x j)
  positive : Clear C p → 0<width x i p
  sharp : Clear C p → C (markAt p i) →
    speed x i p< -width x i p ∨ width x i p<speed x i p
  rays : ∀j, j<8 → Clear C p → Edge C K j → i≠j → i≠j+1 → ValidRay C x i j p

theorem closed_mark (c : PointClosed C) (j : Nat) : ClosedSet (fun z => C (markAt z j)) :=
  fun _ _ l h => c _ _ (focus_lim l j).x (focus_lim l j).y h

theorem Base.valid (h : Base C K i x) (complete : Complete R) (env : UnitEnvelope C O)
    (cc : PointClosed C) (l : StateLim P x) : Tail fun n => Good C K x i (P n) := by
  have keep : Tail fun n => ∀j, j<9 → C (markAt (P n) j) → C (markAt x j) := by
    apply tail_all (P:=fun j n => C (markAt (P n) j) → C (markAt x j)) 9
    intro j _
    by_cases c : C (markAt x j)
    · exact ⟨0,fun _ _ _ => c⟩
    · exact (complement_open (closed_mark cc j) _ c _ l).map (fun _ a b => (a b).elim)
  have rays : Tail fun n => ∀j, j<8 → Clear C (P n) → Edge C K j → i≠j → i≠j+1 →
      ValidRay C x i j (P n) := by
    apply tail_all (P:=fun j n => Clear C (P n) → Edge C K j → i≠j → i≠j+1 →
      ValidRay C x i j (P n)) 8
    intro j _
    by_cases e : Edge C K j
    · by_cases a : i=j
      · exact ⟨0,fun _ _ _ _ d => (d a).elim⟩
      by_cases b : i=j+1
      · exact ⟨0,fun _ _ _ _ _ d => (d b).elim⟩
      exact (h.ray complete env l e a b).map (fun _ q v _ _ _ => q v)
    · exact ⟨0,fun _ _ _ d => (e d).elim⟩
  apply (keep.both ((h.nonzero l).both ((h.pivot complete env l).both rays))).map
  rintro n ⟨k,z,m,r⟩
  exact ⟨k,fun c => width_pos (z c),fun c => m (z c),r⟩

theorem Base.patch (h : Base C K i x) (complete : Complete R) (env : UnitEnvelope C O)
    (cc : PointClosed C) : ∃ U, StateOpen U ∧ U x ∧ ∀ p,U p → Good C K x i p := by
  let u := basicScale complete
  apply Classical.byContradiction
  intro no
  have point : ∀n,∃p,Close (u.val n) x p ∧ ¬Good C K x i p := by
    intro n
    apply Classical.byContradiction
    intro bad
    exact no ⟨_,close_open x (u.val n),Close.self x (u.pos n),
      fun z m => Classical.byContradiction (fun nn => bad ⟨z,m,nn⟩)⟩
  let P n := Classical.choose (point n)
  have l : StateLim P x := (state_const x).transfer u.null (fun n => (Classical.choose_spec (point n)).1)
  obtain ⟨n,v⟩ := (h.valid complete env cc l).pick
  exact (Classical.choose_spec (point n)).2 v

def tag (k : Nat) := if k=8 then 0 else k

def Lower (C : Pt R → Prop) (K : State R → Prop) (i l a : Nat) :=
  tag a=l ∧ ∃ j, a=j+1 ∧ Edge C K j ∧ i≠j ∧ i≠j+1

def Upper (C : Pt R → Prop) (K : State R → Prop) (i l a : Nat) :=
  tag a=l ∧ Edge C K a ∧ i≠a ∧ i≠a+1

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem active_tag (a : Active C U p (tag k)) : C (markAt p k) := by
  have h := a.2.2.2
  by_cases e : k=8
  · subst k
    exact h.2 rfl
  · simp [tag,e] at h
    exact h.1

omit [IsStrictOrderedRing R] in
theorem Good.bound_low (g : Good C K x i p) (a : Active C U p j)
    (l : Lower C K i j k) : rank R i k * width x i p ≤ speed x i p := by
  obtain ⟨rfl,m,rfl,f,h,d⟩ := l
  exact (g.rays m f.1 a.2.1 f h d).2 (active_tag a)

omit [IsStrictOrderedRing R] in
theorem Good.bound_high (g : Good C K x i p) (a : Active C U p j)
    (l : Upper C K i j k) : speed x i p ≤ rank R i k * width x i p := by
  obtain ⟨rfl,f,h,d⟩ := l
  exact (g.rays k f.1 a.2.1 f h d).1 (active_tag a)

theorem Good.link (g : Good C K x i p) (a : Active C U p j)
    (b : Active C U p m) : Ordered (Lower C K i) (Upper C K i) (rank R i) j m := by
  intro k _ l n _ u
  have low := g.bound_low a l
  have high := g.bound_high b u
  apply Classical.byContradiction
  intro bad
  have v := Erdos188.OrderFacts.rule_mul_pos (show 0 < rank R i k - rank R i n by grind) (g.positive a.2.1)
  grind

theorem separate (h : Base C K i x) (g : Good C K x i p) (gp : Good C K x i q)
    (a : Active C U p (tag j)) (b : Active C U q (tag (j+1)))
    (u : tag j ≠ tag i) (v : tag (j+1) ≠ tag i) (w : j<8) :
    ¬Ordered (Lower C K i) (Upper C K i) (rank R i) (tag (j+1)) (tag j) := by
  have f : Edge C K j := by
    refine ⟨w,fun z mz => ⟨?_,?_⟩⟩
    · exact h.piece.fixed _ _ h.mem mz _ (by omega) (g.retain j (by omega) (active_tag a))
    · exact h.piece.fixed _ _ h.mem mz _ (by omega) (gp.retain (j+1) (by omega) (active_tag b))
  have m : i≠j := fun e => u (congrArg tag e.symm)
  have n : i≠j+1 := fun e => v (congrArg tag e.symm)
  intro l
  exact Std.not_lt_of_ge (l (j+1) (by omega) ⟨rfl,j,rfl,f,m,n⟩ j (by omega) ⟨rfl,f,m,n⟩)
    (rank_order m n)

theorem adjacency (k : j<8) (l : m<8) (n : Next j m) :
    (∃a, a<8 ∧ tag a=j ∧ tag (a+1)=m) ∨ (∃a, a<8 ∧ tag a=m ∧ tag (a+1)=j) := by
  rcases n with u|u|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨j,k,by unfold tag;split<;>omega,by unfold tag;split<;>omega⟩
  · exact .inr ⟨m,l,by unfold tag;split<;>omega,by unfold tag;split<;>omega⟩
  · exact .inr ⟨7,by decide,rfl,rfl⟩
  · exact .inl ⟨7,by decide,rfl,rfl⟩

theorem speed_cont (x : State R) (i : Nat) : ScalarCont (speed x i) := by
  intro P p l
  have m := focus_lim l i
  exact (Lim.const 2).mul ((((m.x.sub (Lim.const (markAt x i).1)).mul l.v)).add
    ((m.y.sub (Lim.const (markAt x i).2)).mul l.w))

noncomputable def side (x : State R) (i : Nat) (p : State R) : Bool := by
  classical
  exact decide (0 < speed x i p)

theorem Good.side_sign (g : Good C K x i p) (a : Active C U p (tag i)) :
    (side x i p=false ∧ speed x i p < -width x i p) ∨
    (side x i p=true ∧ width x i p < speed x i p) := by
  have w := g.positive a.2.1
  rcases g.sharp a.2.1 (active_tag a) with u|u
  · left; exact ⟨by simp [side,show ¬0<speed x i p by grind],u⟩
  · right; exact ⟨by simp [side,show 0<speed x i p by grind],u⟩

theorem Good.stable (g : Good C K x i p) (a : Active C U p (tag i)) (l : StateLim P p) :
    Tail fun n => Active C U (P n) (tag i) → side x i (P n)=side x i p := by
  have e := speed_cont x i P p l
  have w := g.positive a.2.1
  rcases g.side_sign a with ⟨q,d⟩|⟨q,d⟩
  · apply (e.below 0 (by grind)).map
    intro n m _
    rw [q]
    simp [side,show ¬0<speed x i (P n) by grind]
  · apply (e.above 0 (by grind)).map
    intro n m _
    rw [q]
    simp [side,m]

theorem skip_order (g : Good C K x i p) (h : Good C K x i q)
    (a : Active C U p (tag i)) (b : Active C U q (tag i)) (same : side x i p=side x i q)
    (c : Active C U p j) (d : Active C U q m) :
    Ordered (Lower C K i) (Upper C K i) (rank R i) j m := by
  intro u _ l v _ r
  have lo := g.bound_low c l
  have hi := h.bound_high d r
  have un : i≠u := by
    obtain ⟨_,k,rfl,_,_,n⟩ := l
    exact n
  have l' := (rank_range (R:=R) un).1
  have h' := (rank_range (R:=R) r.2.2.1).2
  have pl := Erdos188.OrderFacts.rule_mul_nonneg (show 0≤rank R i u+1 by grind) (Std.le_of_lt (g.positive a.2.1))
  have ph := Erdos188.OrderFacts.rule_mul_nonneg (show 0≤1-rank R i v by grind) (Std.le_of_lt (h.positive b.2.1))
  rcases g.side_sign a with ⟨s,e⟩|⟨s,e⟩
  · grind
  rcases h.side_sign b with ⟨t,f⟩|⟨t,f⟩
  · exact (Bool.noConfusion (s.symm.trans (same.trans t)))
  · grind

end Stationary
open Stationary

/-- A stationary physical mark on an east-going continuum gives two stable
sides at its temporal index. Other active stations are ordered by their
signed reciprocal radii from the fixed physical mark. -/
theorem stationary (complete : Complete R) (env : UnitEnvelope C O)
    (cc : PointClosed C) (_inside : ∀ z,O z→C z) (h : Piece C K) (f : Used C K i)
    (fixed : ∀ p q,K p→K q→markAt p i=markAt q i) :
    ∃ p,K p ∧ Nonempty (RayPlan C p) := by
  obtain ⟨x,d⟩ := choose_base h f fixed
  obtain ⟨U,op,m,g⟩ := d.patch complete env cc
  refine ⟨x,d.mem,⟨⟨U,op,m,tag i,side x i,Lower C K i,Upper C K i,rank R i,?_,?_,?_,?_⟩⟩⟩
  · exact fun p a _ l => (g p a.1).stable a l
  · exact fun p _ _ _ _ a b => (g p a.1).link a b
  · intro p q j k u v a b n
    rcases adjacency a.2.2.1 b.2.2.1 n with ⟨l,w,rfl,rfl⟩|⟨l,w,rfl,rfl⟩
    · exact .inr (separate d (g p a.1) (g q b.1) a b u v w)
    · exact .inl (separate d (g q b.1) (g p a.1) b a v u w)
  · exact fun p q _ _ _ _ a b s c t => skip_order (g p a.1) (g q b.1) a b s c t


end Erdos188.Arc
