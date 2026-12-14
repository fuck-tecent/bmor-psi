import Conjectures.Cuts.Refute2dd41a34ed2b63d053bc4aa9.Erdos188Geo06



/-! Every mirror window above a nontrivial connected arm has an unanchored contact. -/
namespace Erdos188.Mixed.Anchor
open Coordinates Secants Fibers Pivot Link

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C O : Pt R → Prop} {p x : State R} {T : List Nat} {S : State R → Prop}
variable {r : R} {o j k : Nat} {e b : Bool} {u v : Patch S}

def slotAt (p : State R) (o : Nat) (r : R) (e : Bool) (j : Nat) :=
  site p (o+j) (normal r true e)

def Assigned (o j k : Nat) (right : Bool) := if right then k=o+j else k+1=o+j

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem slot_window (p : State R) (o : Nat) (r : R) (e : Bool) (j : Nat) :
    window (slotAt p o r e 0) p.2 j = slotAt p o r e j := by
  dsimp [slotAt,site,plus,markAt,window]
  rw [Erdos188.OrderFacts.rule_natCast_add]
  apply Prod.ext <;> dsimp <;> grind

theorem slot_eq (p : State R) (r : R) (e : Bool) (h : Assigned o j k b) :
    slotAt p o r e j = site p k (normal r b e) := by
  cases b
  · change k+1 = o+j at h
    unfold slotAt
    rw [← h]
    dsimp [site,plus,markAt,window,spin,normal]
    rw [Erdos188.OrderFacts.rule_natCast_succ]
    grind
  · change k = o+j at h
    rw [h]; rfl

omit [IsStrictOrderedRing R] in
theorem assigned_unique {i : Nat} (a : Assigned o j k b) (c : Assigned o i k b) : j=i := by
  cases b <;> simp [Assigned] at a c <;> omega

theorem inactive_open (cc : PointClosed C) (o : Nat) (r : R) (e : Bool) (j : Nat) :
    StateOpen (fun x => ¬C (slotAt x o r e j)) := by
  apply complement_open
  intro Q x lim hit
  have g := site_lim lim (o+j) (normal r true e)
  exact cc (fun n => slotAt (Q n) o r e j) _ g.1 g.2 hit

def Anchored (C : Pt R → Prop) (T : List Nat) (o : Nat) (r : R) (e : Bool) (x : State R) :=
  ∀ j, j<8 → C (slotAt x o r e j) → ∃ k b, k∈T ∧ Assigned o j k b

theorem anchored_open (cc : PointClosed C) (T : List Nat) (o : Nat) (r : R) (e : Bool) :
    StateOpen (Anchored C T o r e) := by
  intro x hx Q lim
  apply tail_all 8 (P:=fun j n => C (slotAt (Q n) o r e j) → ∃ k b, k∈T ∧ Assigned o j k b)
  intro j hj
  by_cases h : C (slotAt x o r e j)
  · exact ⟨0,fun _ _ _ => hx j hj h⟩
  · exact (inactive_open cc o r e j x h Q lim).map fun _ hi he => (hi he).elim

def Long (S : State R → Prop) (k : Nat) (z : Pt R) :=
  (∀ y, S y → 1 ≤ sqd (markAt y k) z) ∧ ∃ y, S y ∧ 1 < sqd (markAt y k) z

def Short (S : State R → Prop) (k : Nat) (z : Pt R) :=
  ∀ y, S y → sqd (markAt y k) z ≤ 1

def Resolved (C : Pt R → Prop) (T : List Nat) (o : Nat) (r : R) (e : Bool) (u : Patch S) (j : Nat) :=
  Uniform u (fun x => ¬C (slotAt x o r e j)) ∨
    ∃ k b, k∈T ∧ Assigned o j k b ∧ Uniform u (fun x => C (slotAt x o r e j)) ∧
      (Uniform u (fun x => Long S k (slotAt x o r e j)) ∨
       Uniform u (fun x => Short S k (slotAt x o r e j)))

omit [IsStrictOrderedRing R] in
theorem Resolved.mono (h : Resolved C T o r e u j) (sub : Refines v u) : Resolved C T o r e v j := by
  rcases h with h|⟨k,b,m,a,c,h⟩
  · exact .inl fun x sx vx => h x sx (sub x vx)
  · refine .inr ⟨k,b,m,a,fun x sx vx => c x sx (sub x vx),?_⟩
    exact h.imp (fun l x sx vx => l x sx (sub x vx)) (fun s x sx vx => s x sx (sub x vx))

omit [IsStrictOrderedRing R] in
theorem link (h : UnitArm C p T S) {x y : State R} (sx : S x) (sy : S y) :
    Linked (Carrier C T) x y :=
  ⟨S,h.connected,fun z sz => ⟨h.unit z sz,h.kept z sz⟩,sx,sy⟩

theorem refine_one (complete : Complete R) (env : UnitEnvelope C O) (cc : PointClosed C)
    (h : UnitArm C p T S) (ha : Uniform u (Anchored C T o r e)) (hj : j<8) :
    ∃ v, Refines v u ∧ Resolved C T o r e v j := by
  by_cases hit : Uniform u (fun x => C (slotAt x o r e j))
  · obtain ⟨k,b,m,a⟩ := ha u.center u.mem u.inc j hj (hit u.center u.mem u.inc)
    by_cases far : ∃ x, S x ∧ u.dom x ∧ ∃ y, S y ∧ 1 < sqd (markAt y k) (slotAt x o r e j)
    · obtain ⟨x,sx,ux,y,sy,fy⟩ := far
      let D := fun q => 1 < sqd (markAt y k) (slotAt q o r e j)
      have op : StateOpen D := fun q cq Q l =>
        (distance_site l (o+j) (normal r true e) (markAt y k)).above 1 cq
      let v : Patch S := ⟨_,intersect_open u.op op,x,sx,ux,fy⟩
      refine ⟨v,fun _ h => h.1,.inr ⟨k,b,m,a,fun q sq vq => hit q sq vq.1,.inl ?_⟩⟩
      intro q sq vq
      refine ⟨?_,y,sy,vq.2⟩
      intro z sz
      have ng : ¬sqd (markAt z k) (slotAt q o r e j) < 1 :=
        fun near => no_straddle_unit complete env (link h sz sy) m (hit q sq vq.1) (.inl ⟨near,vq.2⟩)
      grind
    · refine ⟨u,fun _ h => h,.inr ⟨k,b,m,a,hit,.inr ?_⟩⟩
      intro x sx ux y sy
      have ng : ¬1 < sqd (markAt y k) (slotAt x o r e j) := fun lt => far ⟨x,sx,ux,y,sy,lt⟩
      grind
  · unfold Uniform WithinZ at hit
    replace hit : ∃ x, S x ∧ u.dom x ∧ ¬C (slotAt x o r e j) := by
      apply Classical.byContradiction
      intro ne
      exact hit fun x sx ux => Classical.byContradiction fun nx => ne ⟨x,sx,ux,nx⟩
    obtain ⟨x,sx,ux,nx⟩ := hit
    exact ⟨⟨_,intersect_open u.op (inactive_open cc o r e j),x,sx,ux,nx⟩,
      fun _ h => h.1,.inl fun _ _ h => h.2⟩

theorem resolve (complete : Complete R) (env : UnitEnvelope C O) (cc : PointClosed C)
    (h : UnitArm C p T S) (ha : Anchored C T o r e p) (n : Nat) (le : n≤8) :
    ∃ u : Patch S, Uniform u (Anchored C T o r e) ∧ ∀ j, j<n → Resolved C T o r e u j := by
  induction n with
  | zero => exact ⟨⟨_,anchored_open cc T o r e,p,h.through,ha⟩,fun _ _ h => h, by omega⟩
  | succ n ih =>
    obtain ⟨u,hu,hj⟩ := ih (by omega)
    obtain ⟨v,sub,hv⟩ := refine_one complete env cc h hu (show n<8 by omega)
    refine ⟨v,fun x sx vx => hu x sx (sub x vx),?_⟩
    intro j lt
    by_cases e : j=n
    · exact e.symm ▸ hv
    · exact (hj j (by omega)).mono sub

theorem puncture (h : UnitArm C p T S) (u : Patch S) {d : R} (pos : 0<d) :
    ∃ y, S y ∧ u.dom y ∧ Close d u.center y ∧ u.center ≠ y := by
  have nd : ∃ z, S z ∧ z ≠ u.center := by
    by_cases eq : p = u.center
    · rw [← eq]; exact h.nontrivial
    · exact ⟨p,h.through,eq⟩
  obtain ⟨z,sz,nz⟩ := nd
  apply Classical.byContradiction
  intro none
  have out := complement_open (closed_list [u.center])
  exact h.connected _ _ (intersect_open u.op (close_open u.center d)) out
    (fun y _ => by
      by_cases hy : y=u.center
      · subst y; exact .inl ⟨u.inc,by unfold Close Within; grind⟩
      · exact .inr (by simpa using hy))
    (fun y sy h o => none ⟨y,sy,h.1,h.2,fun eq => o (by simp [eq])⟩)
    _ _ u.mem sz ⟨u.inc,by unfold Close Within; grind⟩ (by simpa using nz)

theorem jet_at (complete : Complete R) (h : UnitArm C p T S) (u : Patch S) :
    ∃ (Q : Nat → State R), ∃ t a d, PairJet t (fun _ => u.center) Q u.center a d ∧
      ∀ n, S (Q n) ∧ u.dom (Q n) := by
  let t := basicScale complete
  let y := fun i => Classical.choose (puncture h u (t.pos i))
  have hy := fun i => Classical.choose_spec (puncture h u (t.pos i))
  have li := (state_const u.center).transfer t.null (u:=y) (fun i => (hy i).2.2.1)
  obtain ⟨σ,_,s,a,d,hj⟩ := normalize_pair complete (state_const u.center) li (fun i => (hy i).2.2.2)
  exact ⟨fun n => y (σ n),s,a,d,hj,fun n => ⟨(hy (σ n)).1,(hy (σ n)).2.1⟩⟩

variable {t : Scale R} {a d : Pt R} {Q : Nat → State R}

structure Contact (C : Pt R → Prop) (T : List Nat) (o : Nat) (r : R) (e : Bool)
    (u : Patch S) (j k : Nat) (b : Bool) : Prop where
  mem : k∈T
  addr : Assigned o j k b
  hit : Uniform u (fun x => C (slotAt x o r e j))
  mode : Uniform u (fun x => Long S k (slotAt x o r e j)) ∨
       Uniform u (fun x => Short S k (slotAt x o r e j))

omit [IsStrictOrderedRing R] in
theorem Resolved.extract (res : Resolved C T o r e u j) (hit : C (slotAt u.center o r e j)) :
    ∃ k b, Contact C T o r e u j k b := by
  rcases res with h|⟨k,b,m,addr,c,h⟩
  · exact (h u.center u.mem u.inc hit).elim
  · exact ⟨k,b,m,addr,c,h⟩

theorem Contact.zero (h : UnitArm C p T S) (sq : r^2=3) (c : Contact C T o r e u j k b)
    (jet : PairJet t (fun _ => u.center) Q u.center a d) (mem : ∀ n, S (Q n) ∧ u.dom (Q n)) :
    dot (window a d k) (spin u.center.2 (normal r b e)) = 0 := by
  apply jet.annihilate k (fun _ => h.unit _ u.mem) (fun i => h.unit _ (mem i).1)
    (normal_data sq b e).1
  intro n
  unfold Paired
  rw [← slot_eq _ _ _ c.addr,← slot_eq _ _ _ c.addr]
  rcases c.mode with far|near
  · exact .inl ⟨(far _ u.mem u.inc).1 _ (mem n).1,
      (far _ (mem n).1 (mem n).2).1 _ u.mem⟩
  · exact .inr ⟨near _ u.mem u.inc _ (mem n).1,near _ (mem n).1 (mem n).2 _ u.mem⟩

theorem short_pair {N : Pt R} {q : State R} (ux : norm2 x.2 = 1) (uq : norm2 q.2 = 1)
    (w : norm2 N = 1) (s : sqd (markAt q k) (site x k N) ≤ 1)
    (s' : sqd (markAt x k) (site q k N) ≤ 1) :
    norm2 (minus (markAt q k) (markAt x k)) ≤ norm2 (minus q.2 x.2) := by
  have a := spin_norm ux w
  have b := spin_norm uq w
  have d : norm2 (minus (spin q.2 N) (spin x.2 N)) = norm2 (minus q.2 x.2) := by
    have ex : norm2 (minus (spin q.2 N) (spin x.2 N)) = norm2 (minus q.2 x.2) * norm2 N := by
      dsimp [norm2,minus,spin]; grind
    grind
  have nn : 0 ≤ norm2 (minus (site q k N) (site x k N)) := by
    let f := minus (site q k N) (site x k N)
    have n₁ := Erdos188.OrderFacts.rule_sq_nonneg (a:=f.1)
    have n₂ := Erdos188.OrderFacts.rule_sq_nonneg (a:=f.2)
    change 0 ≤ f.1^2+f.2^2
    grind
  dsimp [norm2,sqd,minus,site,plus] at a b d nn s s' ⊢
  grind

theorem jet_rate_sq {Y : Nat → Pt R} (j : PointJet t Y (0,0) a) :
    Lim (fun n => norm2 (Y n) * ((t.val n)⁻¹)^2) (norm2 a) := by
  apply (j.fst.rate.square.add j.snd.rate.square).same
  intro i; dsimp [norm2]; grind

theorem zero_vec (eq : norm2 d = 0) : d=(0,0) := by
  apply Classical.byContradiction
  intro ne
  exact sumSq_nonzero (x:=d.1) (y:=d.2) (fun x y => ne (Prod.ext x y)) eq

theorem flat_jet (h : UnitArm C p T S) (jet : PairJet t (fun _ => u.center) Q u.center a d)
    (mem : ∀ n, S (Q n) ∧ u.dom (Q n)) (flat : wedge u.center.2 d=0) :
    d=(0,0) ∧ norm2 a=1 := by
  have ort := jet.normal (fun _ => h.unit _ u.mem) (fun i => h.unit _ (mem i).1)
  have zd := zero_vec (dot_wedge d _ (h.unit _ u.mem) ort flat)
  have un := jet.unit
  rw [zd] at un
  dsimp [sphere] at un
  exact ⟨zd,by unfold norm2;grind⟩

theorem Contact.far (h : UnitArm C p T S) (sq : r^2=3) (c : Contact C T o r e u j k b)
    (jet : PairJet t (fun _ => u.center) Q u.center a d) (mem : ∀ n, S (Q n) ∧ u.dom (Q n))
    (flat : wedge u.center.2 d=0) : ∃ y, S y ∧ 1 < sqd (markAt y k) (slotAt u.center o r e j) := by
  rcases c.mode with yes|no
  · exact (yes _ u.mem u.inc).2
  obtain ⟨zd,ua⟩ := flat_jet h jet mem flat
  have ma : norm2 (window a d k) = 1 := by
    rw [zd]; dsimp [norm2,window] at *; grind
  have mb : norm2 d = 0 := by rw [zd]; dsimp [norm2]; grind
  have l := (jet_rate_sq (jet.mark k)).above (2⁻¹) (by grind)
  have rgt := (jet_rate_sq jet.step).below (2⁻¹) (by grind)
  obtain ⟨n,lt,gt⟩ := (l.both rgt).pick
  have sn := no _ u.mem u.inc _ (mem n).1
  have ns := no _ (mem n).1 (mem n).2 _ u.mem
  rw [slot_eq _ _ _ c.addr] at sn ns
  have m := short_pair (h.unit _ u.mem) (h.unit _ (mem n).1) (normal_data sq b e).1 sn ns
  have cmp := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_right m (Erdos188.OrderFacts.rule_sq_nonneg (a:=(t.val n)⁻¹))
  exact (Std.lt_irrefl (Std.lt_trans lt (Std.lt_of_le_of_lt cmp gt))).elim

theorem same_type {i m : Nat} {w : Bool} (h : UnitArm C p T S) (sq : r^2=3)
    (c : Contact C T o r e u j k b) (f : Contact C T o r e u i m w)
    (jet : PairJet t (fun _ => u.center) Q u.center a d) (mem : ∀ n, S (Q n) ∧ u.dom (Q n))
    (flat : wedge u.center.2 d=0) : b=w := by
  have ort := jet.normal (fun _ => h.unit _ u.mem) (fun i => h.unit _ (mem i).1)
  have z := c.zero h sq jet mem
  have z' := f.zero h sq jet mem
  rw [projection,ort,flat] at z z'
  have ua := (flat_jet h jet mem flat).2
  have diff : (normal r b e).2 = (normal r w e).2 := rfl
  rw [← diff] at z'
  by_cases bw : b=w
  · exact bw
  have da : dot a u.center.2 = 0 := by
    cases b <;> cases w <;> dsimp [normal] at z z' <;> grind
  have eq : (normal r b e).2 * wedge u.center.2 a = 0 := by grind
  have wa := (Erdos188.OrderFacts.rule_of_mul_eq_zero eq).resolve_left (normal_data sq b e).2
  have za := dot_wedge _ _ (h.unit _ u.mem) da wa
  grind

theorem same_slot {i m : Nat} (h : UnitArm C p T S) (sq : r^2=3)
    (c : Contact C T o r e u j k b) (f : Contact C T o r e u i m b)
    (jet : PairJet t (fun _ => u.center) Q u.center a d) (mem : ∀ n, S (Q n) ∧ u.dom (Q n))
    (turn : wedge u.center.2 d≠0) : j=i := by
  have ort := jet.normal (fun _ => h.unit _ u.mem) (fun i => h.unit _ (mem i).1)
  have z := c.zero h sq jet mem
  have z' := f.zero h sq jet mem
  rw [projection,ort] at z z'
  have eq : (normal r b e).2 * ((k:R) - (m:R)) * wedge u.center.2 d = 0 := by grind
  have off := (Erdos188.OrderFacts.rule_of_mul_eq_zero eq).resolve_right turn
  have km : k=m := Classical.byContradiction fun ne => offset_ne (normal_data sq b e).2 ne off
  subst m
  exact assigned_unique c.addr f.addr

theorem lim_outside (cc : PointClosed C) {z : Pt R} {Z : Nat → Pt R}
    (lim : Mask.Near Z z) (out : ¬ C z) : Tail fun i => ¬C (Z i) := by
  have cl : ClosedSet (fun x : State R => C x.1) :=
    fun P p h hp => cc (fun i => (P i).1) p.1 h.x h.y hp
  exact complement_open cl (z,z) out (fun i => (Z i,z)) ⟨lim.fst,lim.snd,Lim.const _,Lim.const _⟩

theorem no_escape (env : UnitEnvelope C O) (cc : PointClosed C)
    (h : UnitArm C p T S) (res : ∀ j, j<8 → Resolved C T o r e u j)
    {W : Nat → Pt R} (l : Mask.Near W (slotAt u.center o r e 0))
    (esc : ∀ j, j<8 → ∀ k b, Contact C T o r e u j k b →
      Tail fun i => ¬C (window (W i) u.center.2 j)) : False := by
  have none : Tail (fun i => ∀ j, j<8 → ¬C (window (W i) u.center.2 j)) := by
    apply tail_all 8 (P:=fun j i => ¬C (window (W i) u.center.2 j))
    intro j hj
    by_cases hit : C (slotAt u.center o r e j)
    · obtain ⟨k,b,c⟩ := (res j hj).extract hit
      exact esc j hj k b c
    · rw [← slot_window] at hit
      exact lim_outside cc ⟨l.fst.add (Lim.const _),l.snd.add (Lim.const _)⟩ hit
  obtain ⟨i,miss⟩ := none.pick
  obtain ⟨j,hj,cj⟩ := env.cover (W i) u.center.2 (h.unit _ u.mem)
  exact miss j hj cj

theorem slide_near (t : Scale R) (z dir : Pt R) :
    Mask.Near (fun n => move z dir (0-t.val n)) z := by
  constructor
  · have h := (Lim.const z.1).add (((Lim.const 0).sub t.null).mul (Lim.const dir.1))
    rw [show z.1 + (0-0)*dir.1 = z.1 by grind] at h
    exact h
  · have h := (Lim.const z.2).add (((Lim.const 0).sub t.null).mul (Lim.const dir.2))
    rw [show z.2 + (0-0)*dir.2 = z.2 by grind] at h
    exact h

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem slide_eq (p : State R) (o : Nat) (r : R) (e : Bool) (z : Pt R) (s : R) (j : Nat) :
    window (move (slotAt p o r e 0) z s) p.2 j = move (slotAt p o r e j) z s := by
  rw [← slot_window p o r e j]
  apply Prod.ext <;> dsimp [window,move] <;> grind

theorem slide_short {s : R} (y z : Pt R) (unit : norm2 z = 1) (pos : 0<s) (small : s<1) :
    sqd y (move (plus y z) z (0-s)) < 1 := by
  have eq : sqd y (move (plus y z) z (0-s)) = (1-s)^2 * norm2 z := by
    dsimp [sqd,move,plus,norm2]; grind
  have lt := Erdos188.OrderFacts.rule_mul_pos pos (show 0 < 2-s by grind)
  rw [eq,unit]
  grind

theorem flat_impossible (complete : Complete R) (env : UnitEnvelope C O) (cc : PointClosed C)
    (h : UnitArm C p T S) (sq : r^2=3) (res : ∀ j, j<8 → Resolved C T o r e u j)
    (jet : PairJet t (fun _ => u.center) Q u.center a d) (mem : ∀ n, S (Q n) ∧ u.dom (Q n))
    (flat : wedge u.center.2 d=0) : False := by
  obtain ⟨i,hi,ci⟩ := env.cover (slotAt u.center o r e 0) u.center.2 (h.unit _ u.mem)
  rw [slot_window] at ci
  obtain ⟨m,side,c⟩ := (res i hi).extract ci
  let dir := spin u.center.2 (normal r side e)
  have norm : norm2 dir = 1 := spin_norm (h.unit _ u.mem) (normal_data sq side e).1
  apply no_escape env cc h res (slide_near t _ dir)
  intro j _ k b f
  have eq := same_type h sq c f jet mem flat
  subst b
  obtain ⟨y,sy,far⟩ := f.far h sq jet mem flat
  rw [sqd_symm] at far
  have lf := ((slide_near t _ dir).dist (markAt y k)).above 1 far
  apply (lf.both (t.null.below 1 (by grind))).map
  intro n hn hit
  rw [slide_eq] at hit
  refine no_straddle_unit complete env (link h u.mem sy) f.mem hit (.inl ⟨?_,?_⟩)
  · rw [slot_eq _ _ _ f.addr]
    exact slide_short _ dir norm (t.pos n) hn.2
  · rw [sqd_symm]; exact hn.1

def base (p : State R) (o : Nat) (r : R) (e b : Bool) :=
  minus (slotAt p o r e 0) (spin p.2 (normal r b e))

theorem base_mark (p : State R) (r : R) (e : Bool) (h : Assigned o j k b) :
    move (markAt p k) p.2 (-(j:R)) = base p o r e b := by
  have eq := slot_eq p r e h
  rw [← slot_window] at eq
  have f := congrArg Prod.fst eq
  have s := congrArg Prod.snd eq
  dsimp [site,window,plus] at f s
  apply Prod.ext <;> dsimp [base,move,minus] <;> grind

theorem base_diff (p : State R) (o : Nat) (r : R) (e : Bool) :
    minus (base p o r e true) (base p o r e false) = p.2 := by
  apply Prod.ext <;> dsimp [base,minus,spin,normal] <;> grind

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem base_pin (p : State R) (o : Nat) (r : R) (e : Bool) :
    pinBase (base p o r e false) p.2 (sgn R e) r = slotAt p o r e 0 := by
  cases e <;> apply Prod.ext <;> dsimp [pinBase,correction,base,minus,spin,normal,sgn] <;> grind

theorem anchor_seq (env : UnitEnvelope C O) (h : UnitArm C p T S) (sq : r^2=3)
    (jet : PairJet t (fun _ => u.center) Q u.center a d) (mem : ∀ n, S (Q n) ∧ u.dom (Q n))
    (turn : wedge u.center.2 d≠0) (o : Nat) (e b : Bool) :
    ∃ B, Mask.Near B (base u.center o r e b) ∧
      ∀ j k, Contact C T o r e u j k b → ∀ n, O (window (B n) u.center.2 j) := by
  by_cases hhit : ∃ j k, Contact C T o r e u j k b
  · obtain ⟨j,k,c⟩ := hhit
    obtain ⟨A,oa,ja⟩ := open_approx t (env.dense _ (h.kept _ u.mem k c.mem))
    refine ⟨fun n => move (A n) u.center.2 (-(j:R)),?_,?_⟩
    · rw [← base_mark u.center r e c.addr]
      exact ⟨ja.fst.lim.add (Lim.const _),ja.snd.lim.add (Lim.const _)⟩
    · intro i m f n
      have e := same_slot h sq c f jet mem turn
      subst i
      have id : window (move (A n) u.center.2 (-(j:R))) u.center.2 j = A n := by
        apply Prod.ext <;> dsimp [window,move] <;> grind
      rw [id]; exact oa n
  · exact ⟨_,Mask.Near.const _,fun j k hit => (hhit ⟨j,k,hit⟩).elim⟩

theorem circle_unit (A B : Pt R) (e : Bool) {l : R}
    (hl : l^2 * norm2 (minus B A) = 4 - norm2 (minus B A)) :
    let W := pinBase A (minus B A) (sgn R e) l
    sqd W A=1 ∧ sqd W B=1 := by
  have h := circle_identity (2*(minus B A).1) (2*(minus B A).2) (sgn R e) l (sgn_sq e)
    (by unfold norm2 at hl; grind)
  dsimp [sqd,pinBase,minus,correction] at h ⊢
  grind

theorem pin_seq (complete : Complete R) (rp : 0<r) (sq : r^2=3) (ux : norm2 x.2 = 1)
    {A B : Nat → Pt R} (aa : Mask.Near A (base x o r e false))
    (bb : Mask.Near B (base x o r e true)) :
    ∃ W, Mask.Near W (slotAt x o r e 0) ∧
      Tail (fun i => sqd (W i) (A i)=1 ∧ sqd (W i) (B i)=1) := by
  obtain ⟨s⟩ := root_exists complete
  let D := fun n => minus (B n) (A n)
  have ld : Mask.Near D x.2 := by
    have q : Mask.Near D (minus (base x o r e true) (base x o r e false)) :=
      ⟨bb.fst.sub aa.fst,bb.snd.sub aa.snd⟩
    rw [base_diff] at q
    exact q
  let f := fun i => norm2 (D i)
  have lf : Lim f 1 := by
    have g : Lim f (norm2 x.2) := ld.fst.square.add ld.snd.square
    rw [ux] at g
    exact g
  let g := fun i => 4 * (f i)⁻¹ - 1
  have lg : Lim g 3 := by
    have h := ((Lim.const (4:R)).mul (lf.inv (by grind))).sub (Lim.const 1)
    rw [show (4:R) * (1:R)⁻¹ - 1 = 3 by grind] at h
    exact h
  let l := fun i => s.root (g i)
  have ll : Lim l r := lg.root s r rp sq
  let W := fun i => pinBase (A i) (D i) (sgn R e) (l i)
  refine ⟨W,?_,?_⟩
  · rw [← base_pin]
    have k := (Lim.const (sgn R e)).mul ll
    exact ⟨aa.fst.add ((ld.fst.sub (k.mul ld.snd)).mul (Lim.const _)),
      aa.snd.add ((ld.snd.add (k.mul ld.fst)).mul (Lim.const _))⟩
  · apply ((lg.above 0 (by grind)).both (lf.above 0 (by grind))).map
    intro i h
    apply circle_unit (A i) (B i) e (l:=l i)
    change (s.root (g i))^2 * f i = 4-f i
    rw [s.square _ h.1]
    have inv := Erdos188.OrderFacts.rule_mul_inv_cancel (show f i ≠ 0 by have hi := h.2; grind)
    unfold g; grind

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem sqd_window (x y z : Pt R) (j : Nat) :
    sqd (window x z j) (window y z j) = sqd x y := by
  dsimp [sqd,window]; grind

theorem turn_impossible (complete : Complete R) (env : UnitEnvelope C O) (cc : PointClosed C)
    (h : UnitArm C p T S) (rp : 0<r) (sq : r^2=3) (res : ∀ j, j<8 → Resolved C T o r e u j)
    (jet : PairJet t (fun _ => u.center) Q u.center a d) (mem : ∀ n, S (Q n) ∧ u.dom (Q n))
    (turn : wedge u.center.2 d≠0) : False := by
  obtain ⟨A,aa,oa⟩ := anchor_seq env h sq jet mem turn o e false
  obtain ⟨B,bb,ob⟩ := anchor_seq env h sq jet mem turn o e true
  obtain ⟨W,lw,hits⟩ := pin_seq complete rp sq (h.unit _ u.mem) aa bb
  apply no_escape env cc h res lw
  intro j _ k b c
  apply hits.map
  intro n hn hit
  cases b
  · exact env.excludes _ _ hit (oa _ _ c n) ((sqd_window _ _ _ _).trans hn.1)
  · exact env.excludes _ _ hit (ob _ _ c n) ((sqd_window _ _ _ _).trans hn.2)

theorem unanchored_raw (complete : Complete R) (env : UnitEnvelope C O) (cc : PointClosed C)
    (rp : 0<r) (sq : r^2=3) (h : UnitArm C p T S) (o : Nat) (e : Bool) :
    ∃ j, j<8 ∧ C (slotAt p o r e j) ∧ ∀ k b, Assigned o j k b → k∉T := by
  apply Classical.byContradiction
  intro none
  have ha : Anchored C T o r e p := by
    intro j hj hit
    apply Classical.byContradiction
    intro absent
    exact none ⟨j,hj,hit,fun k b a m => absent ⟨k,b,m,a⟩⟩
  obtain ⟨u,_,res⟩ := resolve complete env cc h ha 8 (Nat.le_refl _)
  obtain ⟨Q,t,a,d,jet,mem⟩ := jet_at complete h u
  by_cases flat : wedge u.center.2 d=0
  · exact flat_impossible complete env cc h sq res jet mem flat
  · exact turn_impossible complete env cc h rp sq res jet mem flat

theorem unanchored (complete : Complete R) (env : UnitEnvelope C O) (cc : PointClosed C)
    (rp : 0<r) (sq : r^2=3) (h : UnitArm C p T S) (o : Nat) (e : Bool) :
    ∃ j, j<8 ∧ C (site p (o+j) (normal r true e)) ∧ o+j∉T ∧ (o+j=0 ∨ o+j-1∉T) := by
  obtain ⟨j,hj,hit,free⟩ := unanchored_raw complete env cc rp sq h o e
  refine ⟨j,hj,hit,free _ true rfl,?_⟩
  by_cases z : o+j=0
  · exact .inl z
  · exact .inr (free _ false (by simp [Assigned]; omega))

theorem unanchored_pairs (complete : Complete R) (env : UnitEnvelope C O) (cc : PointClosed C)
    (rp : 0<r) (sq : r^2=3) (h : UnitArm C p T S) (o : Nat) (e : Bool) :
    ∃ j, j<4 ∧ 2*j+o∉T ∧ ∃ b, C (site p (2*j+o) (normal r b e)) := by
  obtain ⟨j,hj,hit,free⟩ := unanchored_raw complete env cc rp sq h o e
  have ex : ∃ b, Assigned o j (2*(j/2)+o) b := by
    by_cases even : HMod.hMod j 2=0
    · exact ⟨true,by simp [Assigned]; omega⟩
    · exact ⟨false,by simp [Assigned]; omega⟩
  obtain ⟨b,a⟩ := ex
  rw [slot_eq p r e a] at hit
  exact ⟨j/2,by omega,free _ b a,b,hit⟩



end Erdos188.Mixed.Anchor



/-! The pure one-normal obstruction, with no preassigned arm. -/
namespace Erdos188.Pure.Coordinates
def fullCode := Rule.all marks fun i => (hit false i).join (hit true i)

def shapeViolation :=
  ((((((noDualCode.meet fullCode).meet noAltCode).meet flatTests).meet tiltedTests).meet squareCode).meet
    orderedCode.neg)

theorem shape_table : shapeViolation.table = 0 := by decide +kernel

theorem shape_order {T : Mask} (no : ∀ i < 4, ¬Dual T i) (full : ∀ i<4, ∃ n,Has T n i)
    (hne : ∀ d < 4, ∀ n, ¬Alternates T n d)
    (hflat : FlatProbes T) (htilt : TiltProbes T) (ho : SquareFree T) :
    ∃ n, (Has T n 0 ∧ Has T n 1) ∧ (Has T (!n) 2 ∧ Has T (!n) 3) := by
  obtain ⟨x,hx,enc⟩ := encoding T
  apply Classical.byContradiction
  intro bad
  have ok : shapeViolation.holds x = false := by
    rw [←shapeViolation.sound x hx,shape_table,Nat.zero_testBit]
  have bound : shapeViolation.holds x = true := by
    unfold shapeViolation
    simp only [Rule.meet_iff]
    refine ⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
    · simp only [noDualCode,Rule.all_iff,in_marks,Rule.neg_iff,Rule.meet_iff]
      rintro i hi ⟨a,b⟩
      exact no i hi ⟨(hit_iff enc _ hi).mp a,(hit_iff enc _ hi).mp b⟩
    · simp only [fullCode,Rule.all_iff,in_marks,Rule.join_iff]
      intro i hi
      obtain ⟨n,hn⟩ := full i hi
      cases n
      · exact Or.inl ((hit_iff enc _ hi).mpr hn)
      · exact Or.inr ((hit_iff enc _ hi).mpr hn)
    · simp only [noAltCode,Rule.all_iff,in_marks,Rule.neg_iff,alt_iff enc,bmem]
      exact fun d hd n _ => hne d hd n
    · simp only [flatTests, Rule.all_iff, Rule.any_iff, Rule.join_iff, in_marks, bmem]
      intro n _ s _
      rcases hflat n s with ⟨j,hj,h⟩ | ⟨d,hd,h⟩
      · exact Or.inl ⟨j,hj,(enc n j s hj).mpr h⟩
      · exact Or.inr ⟨d,hd,fun j hj => (hit_iff enc _ (retained_lt hj)).mpr (h j hj)⟩
    · simp only [tiltedTests, Rule.all_iff, Rule.any_iff, in_marks, bmem, true_and]
      intro h _
      obtain ⟨n,hn⟩ := htilt h
      refine ⟨n, ?_⟩
      intro r hr
      obtain ⟨j,hj,hne,hv⟩ := hn r hr
      refine ⟨j,hj,?_⟩
      rw [ite_eq_right hne, enc _ _ _ hj]
      exact hv
    · simp only [squareCode, Rule.all_iff, Rule.any_iff, Rule.join_iff, Rule.neg_iff,
        Rule.meet_iff, in_marks, hit_iff enc _ (show 0 < 4 by decide),
        hit_iff enc _ (show 1 < 4 by decide), hit_iff enc _ (show 2 < 4 by decide),
        hit_iff enc _ (show 3 < 4 by decide)]
      intro n _ m _
      by_cases p : (Has T n 0 ∧ Has T (!n) 1) ∧ (Has T m 2 ∧ Has T (!m) 3)
      · obtain ⟨i,hi,hu,hv⟩ := ho n m p.1.1 p.1.2 p.2.1 p.2.2
        exact Or.inr ⟨i,hi,(hit_iff enc _ hi).mpr hu,(hit_iff enc _ hi).mpr hv⟩
      · exact Or.inl p
    · simp only [orderedCode,Rule.neg_iff,Rule.any_iff,Rule.meet_iff,bmem,true_and,
        hit_iff enc _ (show 0<4 by decide),hit_iff enc _ (show 1<4 by decide),
        hit_iff enc _ (show 2<4 by decide),hit_iff enc _ (show 3<4 by decide)]
      exact bad
  rw [ok] at bound
  contradiction





def commonViolation (n : Bool) :=
  ((((Rule.all marks fun i => (hit (!n) i).neg).meet (Rule.all marks fun i => hit n i)).meet tiltedTests).meet flatTests).meet
    ((alternatingRule n 1).join (alternatingRule n 3)).neg

theorem common_table (n : Bool) : (commonViolation n).table = 0 := by
  cases n <;> decide +kernel

theorem common_alts {T : Mask} {n : Bool} (fixed : ∀ i < 4, ¬Has T (!n) i) (full : ∀ i<4, Has T n i)
    (hflat : FlatProbes T) (htilt : TiltProbes T) :
    Alternates T n 1 ∨ Alternates T n 3 := by
  obtain ⟨x,hx,enc⟩ := encoding T
  apply Classical.byContradiction
  intro bad
  have ok : (commonViolation n).holds x = false := by
    rw [←(commonViolation n).sound x hx,common_table,Nat.zero_testBit]
  have bound : (commonViolation n).holds x = true := by
    unfold commonViolation
    simp only [Rule.meet_iff]
    refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
    · simp only [Rule.all_iff,in_marks,Rule.neg_iff]
      exact fun i hi h => fixed i hi ((hit_iff enc _ hi).mp h)
    · simp only [Rule.all_iff,in_marks]
      exact fun i hi => (hit_iff enc _ hi).mpr (full i hi)
    · simp only [tiltedTests, Rule.all_iff, Rule.any_iff, in_marks, bmem, true_and]
      intro h _
      obtain ⟨n,hn⟩ := htilt h
      refine ⟨n, ?_⟩
      intro r hr
      obtain ⟨j,hj,hne,hv⟩ := hn r hr
      refine ⟨j,hj,?_⟩
      rw [ite_eq_right hne, enc _ _ _ hj]
      exact hv
    · simp only [flatTests, Rule.all_iff, Rule.any_iff, Rule.join_iff, in_marks, bmem]
      intro n _ s _
      rcases hflat n s with ⟨j,hj,h⟩ | ⟨d,hd,h⟩
      · exact Or.inl ⟨j,hj,(enc n j s hj).mpr h⟩
      · exact Or.inr ⟨d,hd,fun j hj => (hit_iff enc _ (retained_lt hj)).mpr (h j hj)⟩
    · simp only [Rule.neg_iff,Rule.join_iff,alt_iff enc]
      exact bad
  rw [ok] at bound
  contradiction

end Erdos188.Pure.Coordinates

namespace Erdos188.Pure.Angular
open Erdos188.Mixed Erdos188.Mixed.Coordinates Erdos188.Mixed.Pivot Erdos188.Mixed.Link
open Erdos188.Mixed.Secants Erdos188.Mixed.Fibers Erdos188.Charge


variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {Z K D H S Y : State R → Prop} {C O : Pt R → Prop} {L : List (List Nat)} {p q : State R}
variable {U X : Type} {s : Scheme U X} {code : Nat → U} {μ : U → Bool}
open Erdos188.Incidence
open Erdos188.Pure.Coordinates (physicalMarks reindex reindex_arm odd datum filling Model
  reindex_mark normalized_model addr slot_base KeptArms pure_no_dual LocalEnvelope 
  shape_order common_alts late_early no_single_alt DenseMarks pinning square_free)
variable {i j c d o : Nat} {r : R} {e n : Bool} {k : Kind} {a : Root R}
variable {ν : (State R → Prop) → Bool}


variable {f : Nat → Bool}
def negatives (C O : Pt R → Prop) (o : Nat) (p : State R) :=
  filling (imageOf (centerAt o p) C) (imageOf (centerAt o p) O)

noncomputable def view (C O : Pt R → Prop) (o : Nat) (p : State R) (a : Root R) :=
  datum (imageOf (centerAt o p) C) (negatives C O o p) a

structure Lens (C O : Pt R → Prop) (o : Nat) (p : State R) (a : Root R)
    (f : Nat → Bool) : Prop where
  unit : norm2 p.2=1
  env : LocalEnvelope (imageOf (centerAt o p) C) (negatives C O o p)
  law : Cover (view C O o p a).frame
  seen : ∀ i<4, ∀ e n, Has (signMask (view C O o p a).frame e) n i ↔ n = f i
  single : ∀ i<4, ¬actualDual (view C O o p a).frame i

theorem Session.lens (ses : Session C k D Z ν) (complete : Complete R) (cc : PointClosed C)
    (env : UnitEnvelope C O) (inside : ∀ z,O z → C z) (m : Z p)
    (fixed : Pattern C (Link.parity k) (a.root 3) p f) :
    Lens C O (Link.parity k) p a f := by
  let o := Link.parity k
  let C' := imageOf (centerAt o p) C
  let O' := negatives C O o p
  have u := ses.units p m
  have E : LocalEnvelope C' O' :=
    normalized_model (P:=reindex o p) complete env (LastPair.closed_radius complete cc) inside u
  have law : Cover (datum C' O' a).frame := by
    refine ⟨fun i hi => ⟨?_,fun _ _ => Iff.rfl⟩, E.env.excludes,
      fun i _ => no_straddle complete E.env (odd i),?_⟩
    · have h := mark_coord (p:=reindex o p) u (odd i)
      rw [reindex_mark] at h
      exact ⟨_,ses.live i hi p m,h⟩
    · rintro _ ⟨e,W,⟨b,v,d,rfl⟩,rfl⟩
      obtain ⟨j,hj,z⟩ := E.env.cover b v d
      obtain ⟨n,i,hi,haddr⟩ := Coordinates.index_full e hj
      refine ⟨n,i,hi,?_⟩
      change C' (window b v (addr e n i))
      rwa [haddr]
  refine ⟨u,E,law,fun i hi e n => (has_sign law e n hi).trans
    ((frame_contact u o i C O' a e n).trans (fixed _ hi e n)),?_⟩
  intro i hi dual
  obtain ⟨⟨b,x⟩,e,y⟩ := (frame_dual u o i C O' a).mp dual
  have z := (fixed i hi b false).mp x
  have t := (fixed i hi e true).mp y
  exact Bool.false_ne_true (z.trans t.symm)

theorem Lens.probes (h : Lens C O o p a f) (complete : Complete R) :
    Pinning (view C O o p a).frame :=
  pinning (F:=view C O o p a)
    ⟨fun i hi => h.env.env.dense _ (h.law.base i hi).1,h.env.closed⟩ (basicScale complete)

theorem Lens.no_alt_arm (h : Lens C O (Link.parity k) p a f) (complete : Complete R)
    (hk : k≠.mixed) (hd : d<4) (arm : UnitArm C p (row k d) S)
    (alt : Alternates (signMask (view C O (Link.parity k) p a).frame true) n d) :
    False := by
  obtain ⟨_,tr⟩ := triple_normal hk hd arm
  exact no_single_alt complete h.env h.law hd tr h.single
    (slopes_from_pins h.law (h.probes complete)) alt

theorem Lens.some_alt (h : Lens C O o p a f) (complete : Complete R) :
    ∃ d<4, ∃ n, Alternates (signMask (view C O o p a).frame true) n d := by
  apply Classical.byContradiction
  intro no
  let F := view C O o p a
  have pin := h.probes complete
  have pair := shape_order (T:=signMask F.frame true) (fun i hi b =>
      h.single i hi ((dual_iff h.law hi).mp ⟨pool_has b.1,pool_has b.2⟩))
    (fun i hi => ⟨f i,(h.seen i hi _ _).mpr rfl⟩)
    (fun d hd n alt => no ⟨d,hd,n,alt⟩)
    (zeros_from_pins h.law pin true) (slopes_from_pins h.law pin true)
    (square_free complete h.env h.law true)
  have yep (e : Bool) : F.frame.C (F.frame.z e (!e) 0) := by
    apply late_early complete h.env h.law h.single
    have move (n i) (hi : i<4) (x : Has (signMask F.frame true) n i) :
        Has (signMask F.frame e) n i := (h.seen i hi e n).mpr ((h.seen i hi true n).mp x)
    obtain ⟨n,⟨x,y⟩,z,t⟩ := pair
    exact ⟨n,⟨move _ _ (by decide) x,move _ _ (by decide) y⟩,
      move _ _ (by decide) z,move _ _ (by decide) t⟩
  exact h.single 0 (by decide) ⟨⟨true,yep true⟩,false,yep false⟩

/-- A surviving scalar coefficient forces the corresponding arm *somewhere*
    in every open support patch, with no regularity assumed of the charge. -/
theorem patch_arm (complete : Complete R) (cc : PointClosed C) {T : List Nat}
    (dom : StateOpen D) (cl : ClosedIn D Z) (inside : ∀ x,Z x → D x)
    (on : ∀ x,Z x → Carrier C T x) (kill : KillsCuts D Z (Carrier C T) ν)
    (supp : ∀ x,Z x → SupportAt Z ν x) (u : Patch Z) :
    ∃ x S, Z x ∧ u.dom x ∧ UnitArm C x T S := by
  apply Classical.byContradiction
  intro bad
  have st : Stationary (Carrier C T) u.center := by
    intro B g bx l y by'
    apply Classical.byContradiction
    intro ne
    exact bad ⟨u.center,B,u.mem,u.inc,g,bx,⟨y,by',ne⟩,fun z w => (l z w).1,fun z w => (l z w).2⟩
  obtain ⟨p,q,x,_,ne,B,g,l,bp,bq⟩ :=
    linked_in_every_patch complete cl (carrier_closed cc _) on kill (supp _ u.mem) st
      (intersect_open dom u.op) ⟨inside _ u.mem,u.inc⟩ (fun _ h => h.1)
  exact bad ⟨p,B,x,(l p bp).1.2,g,bp,⟨q,bq,Ne.symm ne⟩,
    fun z w => (l z w).2.1,fun z w => (l z w).2.2⟩

omit [IsStrictOrderedRing R] in
theorem Lens.alt_fixed (h : Lens C O o p a f) (hd : d<4)
    (alt : Alternates (signMask (view C O o p a).frame true) n d) (hi : i<4)
    (ne : i≠d) : n=f i := by
  apply (h.seen i hi true n).mp
  obtain ⟨s,x,y,z⟩ := alt
  have eq : i=lft d ∨ i=mid d ∨ i=rgt d := by
    unfold lft mid rgt; split <;> split <;> split <;> omega
  rcases eq with rfl|rfl|rfl
  · exact ⟨s,x⟩
  · exact ⟨!s,y⟩
  · exact ⟨s,z⟩

theorem Session.same_type (ses : Session C k D Z ν) (complete : Complete R) (cc : PointClosed C)
    (env : UnitEnvelope C O) (inside : ∀ z,O z → C z) (u : Patch Z)
    (fixed : Uniform u (fun q => Pattern C (Link.parity k) (a.root 3) q f)) :
    ∃ n, ∀ i<4, n=f i := by
  have x := ses.lens (a:=a) complete cc env inside u.mem (fixed _ u.mem u.inc)
  obtain ⟨d,hd,n,al⟩ := x.some_alt complete
  obtain ⟨p,S,z,v,arm⟩ := patch_arm complete cc ses.dom ses.cl ses.inside
    (ses.on d hd) (ses.cuts d hd) ses.sup u
  have y := ses.lens (a:=a) complete cc env inside z (fixed _ z v)
  obtain ⟨j,hj,m,bl⟩ := y.some_alt complete
  have ne : d≠j := by
    rintro rfl
    exact y.no_alt_arm complete ses.pure hd arm bl
  obtain ⟨i,hi,b,_,c⟩ := Erdos188.Pure.omit_one d d j
  have eq := (x.alt_fixed hd al hi b).trans (y.alt_fixed hj bl hi (Ne.symm c)).symm
  refine ⟨n,fun t ht => ?_⟩
  by_cases e : t=d
  · subst t; exact eq.trans (y.alt_fixed hj bl ht ne)
  · exact x.alt_fixed hd al ht e

theorem Lens.one_or_three (h : Lens C O o p a (fun _ => n)) (complete : Complete R) :
    Alternates (signMask (view C O o p a).frame true) n 1 ∨
    Alternates (signMask (view C O o p a).frame true) n 3 := by
  have pin := h.probes complete
  apply common_alts _ (fun i hi => (h.seen i hi _ _).mpr rfl)
    (zeros_from_pins h.law pin true) (slopes_from_pins h.law pin true)
  intro i hi bad
  have a : (!n)=n := (h.seen i hi _ _).mp bad
  cases n <;> contradiction




end Erdos188.Pure.Angular



/-! Two distinct contact stations stabilized by physical fibers of
    the scalar coefficient.  Fixing either the mark or its mirror
    forces every nearby normalized secant to vanish. -/
namespace Erdos188.Pure.Angular
open Erdos188.Mixed Erdos188.Mixed.Coordinates Erdos188.Mixed.Pivot Erdos188.Mixed.Link
open Erdos188.Mixed.Secants Erdos188.Mixed.Fibers Erdos188.Charge


variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {Z K D H S Y : State R → Prop} {C O : Pt R → Prop} {L : List (List Nat)} {p q : State R}
variable {U X : Type} {s : Scheme U X} {code : Nat → U} {μ : U → Bool}
open Erdos188.Incidence
variable {i j c d o : Nat} {r : R} {e n : Bool} {k : Kind} {a : Root R}
variable {ν : (State R → Prop) → Bool}
variable {t : Scale R} {P Q : Nat → State R} {v w N M : Pt R}

theorem double_zero (s : PairJet t P Q p v w) (unit : norm2 p.2=1)
    (pu : ∀ n, norm2 (P n).2=1) (qu : ∀ n, norm2 (Q n).2=1)
    (nj : i≠j) (u : norm2 N=1) (nz : N.2≠0)
    (pair : ∀ z, Paired (P z) (Q z) i N)
    (side : ∀ z, Paired (P z) (Q z) j N) : norm2 w=0 := by
  have m := s.annihilate i pu qu u pair
  have k := s.annihilate j pu qu u side
  have z := s.normal pu qu
  rw [projection, z] at m k
  apply dot_wedge _ _ unit z
  have zero : (N.2*((i:R)-(j:R)))*wedge p.2 w=0 := by grind
  exact (Erdos188.OrderFacts.rule_of_mul_eq_zero zero).resolve_left (offset_ne nz nj)

theorem frozen_site (s : PairJet t P Q p v w) (zero : norm2 w=0)
    (fixed : ∀ z,site (P z) i M=site (Q z) i M) : False := by
  have x := (s.mark i).fst.add (((Jet.const t M.1).mul s.step.fst).sub
    ((Jet.const t M.2).mul s.step.snd))
  have y := (s.mark i).snd.add (((Jet.const t M.1).mul s.step.snd).add
    ((Jet.const t M.2).mul s.step.fst))
  have dx := jet_const_rate x (by
    intro k
    have h := congrArg Prod.fst (fixed k)
    dsimp [site,plus,spin,minus] at h ⊢
    grind)
  have dy := jet_const_rate y (by
    intro k
    have h := congrArg Prod.snd (fixed k)
    dsimp [site,plus,spin,minus] at h ⊢
    grind)
  have u := s.unit
  dsimp [window,norm2,sphere] at dx dy zero u
  have z : w.1=0 ∧ w.2=0 := by
    constructor
    · have h : w.1*w.1=0 := by grind
      exact (Erdos188.OrderFacts.rule_of_mul_eq_zero h).elim id id
    · have h : w.2*w.2=0 := by grind
      exact (Erdos188.OrderFacts.rule_of_mul_eq_zero h).elim id id
  grind

def Perfect (Y : State R → Prop) :=
  ∀ p,Y p → ∀ V,StateOpen V → V p → ∃ q,Y q ∧ V q ∧ q ≠ p

theorem unfreeze (complete : Complete R) (perfect : Perfect Y)
    (unit : ∀ p,Y p → norm2 p.2=1) (nj : i≠j) (u : norm2 N=1) (nz : N.2≠0)
    (b : Patch Y) (pair : PairedOn b ⟨i,N⟩) (side : PairedOn b ⟨j,N⟩) (m : Nat) (W : Pt R) :
    ∃ q,Y q ∧ b.dom q ∧ site b.center m W ≠ site q m W := by
  let t := basicScale complete
  have aux (d : Nat) := perfect _ b.mem _ (intersect_open b.op (close_open _ (t.val d)))
    ⟨b.inc,Close.self _ (t.pos d)⟩
  let Q d := Classical.choose (aux d)
  have mem (d) : Y (Q d) ∧ (b.dom (Q d) ∧ Close (t.val d) b.center (Q d)) ∧ Q d≠b.center :=
    Classical.choose_spec (aux d)
  have l := (state_const b.center).transfer (u:=Q) t.null fun d => (mem d).2.1.2
  obtain ⟨σ,_,k,x,y,h⟩ := normalize_pair complete (state_const b.center) l
    (fun d => Ne.symm (mem d).2.2)
  have z := double_zero h (unit _ b.mem) (fun _ => unit _ b.mem)
    (fun d => unit _ (mem (σ d)).1) nj u nz
    (fun d => pair _ _ b.mem b.inc (mem (σ d)).1 (mem (σ d)).2.1.1)
    (fun d => side _ _ b.mem b.inc (mem (σ d)).1 (mem (σ d)).2.1.1)
  apply Classical.byContradiction
  intro no
  exact frozen_site (i:=m) (M:=W) h z (fun d => Classical.byContradiction
    (fun eq => no ⟨_,(mem (σ d)).1,(mem (σ d)).2.1.1,eq⟩))


theorem site_eq_closed (j : Nat) (N a : Pt R) :
    ClosedSet (fun x => site x j N = a) := by
  intro g z l y
  have h := site_lim l j N
  exact Prod.ext (h.1.unique ((Lim.const a.1).same fun n => congrArg Prod.fst (y n)))
    (h.2.unique ((Lim.const a.2).same fun n => congrArg Prod.snd (y n)))

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem site_zero (p : State R) (j : Nat) : site p j (0,0) = markAt p j := by
  dsimp [site,plus,spin]
  exact Prod.ext (by grind) (by grind)

theorem cross_witness (complete : Complete R) (perfect : Perfect Y)
    (unit : ∀ p,Y p → norm2 p.2=1) (nj : i≠j) (u : norm2 N=1) (nz : N.2≠0)
    (b : Patch Y) (pair : PairedOn b ⟨i,N⟩) (side : PairedOn b ⟨j,N⟩) (m : Nat) (W : Pt R) :
    ∃ p q,Y p ∧ b.dom p ∧ Y q ∧ sqd (markAt q m) (site p m W) ≠ 1 := by
  have f := unfreeze complete perfect unit nj u nz b pair side m
  obtain ⟨q,k,_,ne⟩ := f (0,0)
  rw [site_zero,site_zero] at ne
  obtain ⟨y,z,a,c⟩ := f W
  apply Classical.byContradiction
  intro no
  have radii (p) (e : Y p) (d : b.dom p) :
      sqd (site p m W) (markAt b.center m) = 1 ∧ sqd (site p m W) (markAt q m) = 1 := by
    rw [sqd_symm, sqd_symm _ (markAt q m)]
    exact ⟨Classical.byContradiction (fun n => no ⟨p,_,e,d,b.mem,n⟩),
      Classical.byContradiction (fun n => no ⟨p,_,e,d,k,n⟩)⟩
  obtain ⟨A,_,v,r,s⟩ := patch_finite b [site b.center m W,site y m W]
    (fun A x => site x m W = A) (site_eq_closed m W) (by
      intro x d h
      rcases two_radii _ _ ne _ _ _ c (radii _ b.mem b.inc) (radii _ z a) (radii _ d h)
        with e|e
      · exact ⟨_,.head _,e⟩
      · exact ⟨_,.tail _ (.head _),e⟩)
  obtain ⟨w,g,t,l⟩ := unfreeze complete perfect unit nj u nz v
    (fun a b d e k t => pair a b d (r _ e) k (r _ t))
    (fun a b d e k t => side a b d (r _ e) k (r _ t)) m W
  exact l ((s _ v.mem v.inc).trans (s w g t).symm)




variable {f : Nat → Bool} {b : Bool}
open Erdos188.Pure.Coordinates (reindex odd reindex_mark)

theorem Lens.same_cell (h : Lens C O o p a f) (complete : Complete R)
    (env : UnitEnvelope C O) (same : SameAt O (slot o i) p q)
    (cq : C (markAt q (slot o i))) (hi : i<4) :
    (view C O o p a).frame.K i (centerAt o p (markAt q (slot o i))) := by
  have u : norm2 (reindex o p).2=1 := h.unit
  have eq := mark_coord (p:=reindex o p) u (odd i)
  rw [reindex_mark] at eq
  change centerAt o p (markAt p (slot o i)) = anchor R (odd i) at eq
  have m : imageOf (centerAt o p) C (centerAt o p (markAt q (slot o i))) := ⟨_,cq,rfl⟩
  refine ⟨m,?_⟩
  intro z oz
  have A := h.env.env.excludes _ _ m oz
  have B := h.env.env.excludes _ _ (h.law.base i hi).1 oz
  change sqd (anchor R (odd i)) z ≠ 4 at B
  obtain ⟨w,c,rfl⟩ := h.env.inside _ oz
  change sqd _ _ < 4 ↔ sqd (anchor R (odd i)) _ < 4
  rw [←eq] at B ⊢
  have x : sqd (centerAt o p (markAt q (slot o i))) (centerAt o p w) =
      4*sqd (markAt q (slot o i)) w := normal_dist u _ _
  have y : sqd (centerAt o p (markAt p (slot o i))) (centerAt o p w) =
      4*sqd (markAt p (slot o i)) w := normal_dist u _ _
  rw [x] at A
  rw [y] at B
  rw [x,y]
  constructor
  · intro lt
    apply Classical.byContradiction
    intro bad
    have rev : SameAt O (slot o i) q p := fun z a => (same z a).symm
    exact rev.avoids complete env c (by grind) (by grind)
  · intro lt
    apply Classical.byContradiction
    intro bad
    exact same.avoids complete env c (by grind) (by grind)

theorem Lens.signed (h : Lens C O o p a f) (complete : Complete R)
    (env : UnitEnvelope C O) (same : SameAt O (slot o i) p q)
    (cq : C (markAt q (slot o i))) (hi : i<4)
    (sig : signMask (view C O o p a).frame true n i b) :
    ¬ compareAt (sqd (markAt q (slot o i)) (site p (slot o i) (arrow (a.root 3) true n))) 1 (!b) := by
  have u : norm2 (reindex o p).2=1 := h.unit
  have y := sig.2 _ (h.same_cell complete env same cq hi)
  change ¬compareAt (sqd (Mixed.Coordinates.slot (a.root 3) true
    (Coordinates.addr true n i)) (centerAt o p (markAt q (slot o i)))) 4 (!(true == b)) at y
  rw [←frame_site h.unit, sqd_symm] at y
  unfold centerAt at y
  rw [normal_dist u] at y
  cases b <;> dsimp [compareAt] at * <;> grind



def UniformSign (C O : Pt R → Prop) (o : Nat) (a : Root R) (n : Bool)
    (i : Nat) (b : Bool) (p : State R) :=
  ∀ t, signMask (view C O o p a).frame true n i t → t=b

theorem sign_patch (complete : Complete R) (perfect : Perfect Y)
    (env : UnitEnvelope C O) (lens : ∀ p,Y p → Lens C O o p a (fun _ => n))
    (same : ∀ p q,Y p → Y q → SameAt O (slot o i) p q)
    (live : ∀ p,Y p → C (markAt p (slot o i))) (hi : i<4)
    (u : Patch Y) (pair : PairedOn u ⟨slot o 0, arrow (a.root 3) true n⟩)
    (side : PairedOn u ⟨slot o 2, arrow (a.root 3) true n⟩) :
    ∃ v : Patch Y, Refines v u ∧ ∃ b, Uniform v (UniformSign C O o a n i b) := by
  let N := arrow (a.root 3) true n
  have nat := normal_data (a.square 3 (by grind)) (true != n) true
  obtain ⟨p,q,k,d,y,ne⟩ := cross_witness complete perfect (fun x z => (lens x z).unit)
    (slot_ne o (show 0≠2 by decide)) nat.1 nat.2 u pair side (slot o i) N
  let d2 := fun x => sqd (markAt q (slot o i)) (site x (slot o i) N)
  rcases Std.lt_trichotomy (d2 p) 1 with g|g|g
  · have below : StateOpen (fun x => d2 x < 1) :=
      fun _ h _ l => (distance_site l _ N _).below _ h
    refine ⟨⟨_,intersect_open u.op below,p,k,d,g⟩,fun _ h => h.1,true,?_⟩
    intro x z b t e
    cases t
    · exact False.elim ((lens x z).signed complete env (same x q z y) (live q y) hi e b.2)
    · rfl
  · exact False.elim (ne g)
  · have above : StateOpen (fun x => 1 < d2 x) :=
      fun _ h _ l => (distance_site l _ N _).above _ h
    refine ⟨⟨_,intersect_open u.op above,p,k,d,g⟩,fun _ h => h.1,false,?_⟩
    intro x z b t e
    cases t
    · rfl
    · exact False.elim ((lens x z).signed complete env (same x q z y) (live q y) hi e b.2)




def twoRows (k : Kind) := [row k 1,row k 3]

theorem twoRows_keep (hk : k≠.mixed) (h : i=0 ∨ i=2) :
    Shared (twoRows k) (slot (Link.parity k) i) := by
  intro T m
  simp only [twoRows,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact row_mem hk (by decide) (by omega) (by omega)
  · exact row_mem hk (by decide) (by omega) (by omega)

theorem twoRows_perfect (hk : k≠.mixed) (complete : Complete R) (cc : PointClosed C)
    (lens : ∀ p,Y p → Lens C O (Link.parity k) p a (fun _ => n))
    (supp : Supported C (twoRows k) D Y ν) : Perfect Y := by
  intro p m
  apply supp.planes complete cc m
  intro arms
  have v := lens p m
  rcases v.one_or_three complete with e|e
  · obtain ⟨_,arm⟩ := arms _ (List.Mem.head _)
    exact v.no_alt_arm complete hk (by decide) arm e
  · obtain ⟨_,arm⟩ := arms _ (List.Mem.tail _ (List.Mem.head _))
    exact v.no_alt_arm complete hk (by decide) arm e

theorem twoRows_absurd (hk : k≠.mixed) (complete : Complete R) (cc : PointClosed C)
    (env : UnitEnvelope C O) (lens : ∀ p,Y p → Lens C O (Link.parity k) p a (fun _ => n))
    (supp : Supported C (twoRows k) D Y ν)
    (live : ∀ i<4, ∀ p,Y p → C (markAt p (slot (Link.parity k) i)))
    (same : ∀ i, i=0 ∨ i=2 → ∀ p q,Y p → Y q → SameAt O (slot (Link.parity k) i) p q) :
    False := by
  let o := Link.parity k
  let N := arrow (a.root 3) true n
  have v := twoRows_perfect hk complete cc lens supp
  obtain ⟨p,m⟩ := supp.live
  let u : Patch Y := ⟨D,supp.dom,p,m,supp.inside p m⟩
  have hit (i) (hi : i<4) (x) (y : Y x) : C (site x (slot o i) N) := by
    have h := lens x y
    have w := (h.seen i hi true n).mpr rfl
    exact (frame_contact h.unit o i C (negatives C O o x) a true n).mp
      ((has_sign h.law _ _ hi).mp w)
  have e := same 0 (.inl rfl)
  have w := same 2 (.inr rfl)
  obtain ⟨z,_,r⟩ := paired_patch complete env e u (fun _ h _ => hit 0 (by decide) _ h)
  obtain ⟨l,ref,t⟩ := paired_patch complete env w z (fun _ h _ => hit 2 (by decide) _ h)
  have g : PairedOn l ⟨slot o 0,N⟩ :=
    fun x y hx ux hy uy => r x y hx (ref x ux) hy (ref y uy)
  obtain ⟨s,b,h,x⟩ := sign_patch complete v env lens e (live 0 (by decide)) (by decide) l g t
  obtain ⟨j,c,d,y⟩ := sign_patch complete v env lens w (live 2 (by decide)) (by decide) s
    (fun p q i m n l => g p q i (b p m) n (b q l))
    (fun p q i m n l => t p q i (b p m) n (b q l))
  have get (T) (m : T∈twoRows k) :=
    patch_arm complete cc supp.dom (fun _ _ _ f k => supp.compact.closed _ _ f k) supp.inside
      (supp.on T m) (supp.kills T m) supp.support j
  by_cases eq : h=d
  · obtain ⟨q,_,m,u,w⟩ := get _ (.tail _ (.head _))
    have l := lens q m
    rcases l.one_or_three complete with alt|alt
    · obtain ⟨r,a,b',_⟩ := alt
      have p : r=h := x q m (c q u) _ a
      have k : (!r)=d := y q m u _ b'
      rw [←eq,←p] at k
      cases r <;> contradiction
    · exact l.no_alt_arm complete hk (by decide) w alt
  · obtain ⟨q,_,m,u,w⟩ := get _ (.head _)
    have l := lens q m
    rcases l.one_or_three complete with alt|alt
    · exact l.no_alt_arm complete hk (by decide) w alt
    · obtain ⟨r,a,_,b'⟩ := alt
      exact eq ((x q m (c q u) _ a).symm.trans (y q m u _ b'))




/-- §§5–6, with the complete geometric and topological inputs.
    No masks, affine velocities, pattern, perfectness or stationarity
    assumption is supplied. -/
theorem no_pure_session (b : Chart s R) (complete : Complete R) (sys : TestSpace s code)
    (cc : PointClosed C) (env : UnitEnvelope C O) (inside : ∀ x,O x → C x)
    (add : s.Additive μ) (ses : Session C k b.D (b.Z μ) (b.charge μ))
    (start : b.Z μ p) : False := by
  obtain ⟨a⟩ := root_exists complete
  have unc : Unanchored C (a.root 3) :=
    fun _ _ _ h => Anchor.unanchored_pairs complete env cc (a.positive 3 (by grind))
      (a.square 3 (by grind)) h
  obtain ⟨u,f,fixed⟩ := single_patch b complete sys cc env inside add a ses unc start
  obtain ⟨n,constant⟩ := ses.same_type (a:=a) complete cc env inside u fixed
  have rows (T) (h : T ∈ twoRows k) : ∃ d<4,T=row k d := by
    simp only [twoRows,List.mem_cons,List.not_mem_nil,or_false] at h
    exact h.elim (fun m => ⟨1,by decide,m⟩) (fun m => ⟨3,by decide,m⟩)
  obtain ⟨Y,D,ν,sup,sub,fib⟩ := support_in_patch b complete sys add env (L:=twoRows k)
    (fun T t => by obtain ⟨d,hd,rfl⟩ := rows T t; exact ses.on d hd)
    (fun T t => by obtain ⟨d,hd,rfl⟩ := rows T t; exact ses.cuts d hd)
    u.dom u.op u.mem u.inc
  apply twoRows_absurd (a:=a) (n:=n) ses.pure complete cc env _ sup
    (fun i hi _ m => ses.live i hi _ (sub _ m).1)
    (fun i h => fib _ (twoRows_keep ses.pure h) (ses.live i (by omega)))
  intro x hx
  obtain ⟨g,r⟩ := sub _ hx
  apply ses.lens complete cc env inside g
  intro i hi e m
  exact (fixed x g r i hi e m).trans (by rw [constant i hi])

theorem scalar_mixed (complete : Complete R) (sys : TestSpace s code)
    (env : UnitEnvelope C O) (cc : PointClosed C) (inside : ∀ z, O z → C z)
    {cut : Tag → U → Prop} (atlas : FullAtlas s C cut)
    (scalar : Bridge.Scalar s.Join cut k μ) : k = .mixed := by
  obtain ⟨b,read,⟨p,m⟩,_⟩ := perfect_patch complete sys env cc inside atlas scalar
  exact Classical.byContradiction fun ne => no_pure_session b complete sys cc env inside scalar.2.1
    (chart_session b complete sys cc ne read scalar) m

theorem mesh_mixed {W : Type} (complete : Complete R) (sys : TestSpace s code)
    (env : UnitEnvelope C O) (cc : PointClosed C) (inside : ∀ z, O z → C z)
    {cut : Tag → U → Prop} (atlas : FullAtlas s C cut) (M : Nat → Bridge.Mesh W U) (windows : List U)
    (valid : Eventually (fun n => (M n).Admissible))
    (top : Eventually (fun n => (M n).TopData windows))
    (partition : ∀ a b c, s.Join a b c → Eventually (fun n => (M n).AddOn a b c))
    (separated : ∀ t u, cut t u → Eventually (fun n => (M n).CutData u t)) :
    ∃ μ, Bridge.Scalar s.Join cut .mixed μ ∧ PerfectPatch s C cut .mixed μ := by
  obtain ⟨k,μ,h,y⟩ := mesh_perfect complete sys env cc inside atlas M windows
    valid top partition separated
  have q := scalar_mixed complete sys env cc inside atlas h
  subst k
  exact ⟨μ,h,y⟩





end Erdos188.Pure.Angular

-- EightMixedLocalize.lean
/-! Nested carrier shells and localization of finite atom families.
    A vacant annulus replaces the shortest escaping path argument. -/
namespace Erdos188.Mixed.Fibers
open Coordinates Pivot Link Secants Erdos188.Charge


variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {Z K D H S Y : State R → Prop} {C O : Pt R → Prop} {L : List (List Nat)} {p q : State R}
variable {U X : Type} {s : Scheme U X} {code : Nat → U} {μ : U → Bool}
variable {j : Nat} {o : Pt R}

variable {T : List Nat} {V : State R → Prop} {E : List (State R)} {W : Piece K}

def Guard (C : Pt R → Prop) (Z D K : State R → Prop) (T : List Nat) (H : State R → Prop) :=
  CompactOpenIn (Carrier C T) H ∧ (∀ p, H p → D p) ∧ (∀ p, Z p → H p → K p)

theorem Atoms.guard_even (h : Atoms C Z D L W E) (co : CompactOpenIn Z K)
    (on : ∀ x, K x → Carrier C T x) (m : T ∈ L)
    (g : Guard C Z D K T H) : parity E H = false := by
  have cl : ClosedSet (fun x => K x ∧ H x) := fun s p l t =>
    ⟨co.compact.closed _ _ l (fun n => (t n).1),g.1.compact.closed _ _ l (fun n => (t n).2)⟩
  have rel : RelativeOpen K (fun x => K x ∧ H x) := by
    intro s p l t x
    exact (g.1.rel _ _ l (fun n => on _ (t n)) x.2).map fun n e => ⟨t n,e⟩
  let B : Piece K := ⟨_,fun _ h => h.1,co.compact.subset cl (fun _ h => h.1),rel⟩
  have cut : Protected C Z D L B :=
    ⟨T,m,H,g.1,g.2.1,fun p z => ⟨And.right, fun k => ⟨g.2.2 p z k,k⟩⟩⟩
  exact (parity_congr (H:=H) (S:=B.val) (E:=E) (fun x e => ⟨fun a => ⟨h.inside _ e,a⟩,
    fun a => a.2⟩)).trans (h.cuts _ cut)

/-- A predicate on the finite set which is constant on each
    link-class must select an even number of atoms. -/
def Saturated (C : Pt R → Prop) (T : List Nat) (B : List (State R)) (P : State R → Prop) :=
  ∀ x y, x ∈ B → y ∈ B → Linked (Carrier C T) x y → (P x ↔ P y)

def EvenClasses (C : Pt R → Prop) (T : List Nat) (B : List (State R)) :=
  ∀ P, Saturated C T B P → parity B P = false

theorem Atoms.class_even (complete : Complete R)
    (h : Atoms C Z D L W E) (co : CompactOpenIn Z K)
    (on : ∀ x, K x → Carrier C T x) (m : T ∈ L)
    (g : Guard C Z D K T H) (gate : ∀ x ∈ E, V x ↔ H x) :
    EvenClasses C T (E.filter (member V)) := by
  let B := E.filter (member V)
  have spec x : x ∈ B ↔ x ∈ E ∧ V x := by simp [B,member_true]
  have inside x (h : x ∈ B) : H x := (gate x ((spec x).mp h).1).mp ((spec x).mp h).2
  intro P sat
  have compact (U : State R → Prop) : CompactSet (fun x => x ∈ B ∧ U x) := by
    apply g.1.compact.subset _ (fun _ h => inside _ h.1)
    have e : (fun x => x ∈ B ∧ U x) = (fun x => x ∈ B.filter (member U)) := by
      funext x; simp [member_true]
    rw [e]
    exact closed_list _
  have no x y (u : x ∈ B ∧ P x) (v : y ∈ B ∧ ¬P y) (l : Linked H x y) : False := by
    obtain ⟨A,a,b,c,d⟩ := l
    have e : Linked (Carrier C T) x y := ⟨A,a,fun _ h => g.1.inside _ (b _ h),c,d⟩
    exact v.2 ((sat x y u.1 v.1 e).mp u.2)
  obtain ⟨G,k,yes,not⟩ := compact_separation complete g.1.compact
    (compact P) (compact (fun x => ¬ P x)) (fun _ m => inside _ m.1) (fun _ m => inside _ m.1) no
  have guarded : Guard C Z D K T G :=
    ⟨g.1.trans k,fun x a => g.2.1 x (k.inside _ a),fun x z a => g.2.2 x z (k.inside _ a)⟩
  rw [parity_filter]
  refine (parity_congr (S:=G) ?_).trans (h.guard_even co on m guarded)
  intro x a
  constructor
  · exact fun b => yes x ⟨(spec x).mpr ⟨a,b.1⟩,b.2⟩
  · intro b
    have t := (gate x a).mpr (k.inside _ b)
    exact ⟨t,Classical.byContradiction fun w => not x ⟨(spec x).mpr ⟨a,t⟩,w⟩ b⟩

omit [IsStrictOrderedRing R] in
theorem EvenClasses.even (h : EvenClasses C T E) : E.length % 2 = 0 := by
  have a := h (fun _ => True) (fun _ _ _ _ _ => Iff.rfl)
  rw [parity_length] at a
  simp at a
  omega

omit [IsStrictOrderedRing R] in
theorem EvenClasses.partner (h : EvenClasses C T E) (n : E.Nodup) (x : State R) (m : x ∈ E) :
    ∃ y ∈ E, y ≠ x ∧ Linked (Carrier C T) x y := by
  apply Classical.byContradiction
  intro no
  have b := h (fun z => z=x) (by
    intro p q a b k
    constructor
    · rintro rfl
      exact Classical.byContradiction fun z => no ⟨q,b,z,k⟩
    · rintro rfl
      obtain ⟨A,h,w,u,v⟩ := k
      exact Classical.byContradiction fun z => no ⟨p,a,z,A,h,w,v,u⟩)
  rw [parity_one n m (fun _ _ => Iff.rfl)] at b
  contradiction

section Count
omit [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem filtered_monotone (E : List (State R)) (sub : ∀ x, H x → V x) :
    (E.filter (member H)).length ≤ (E.filter (member V)).length := by
  induction E with
  | nil => exact Nat.le_refl _
  | cons x E ih =>
    rw [List.filter_cons,List.filter_cons]
    have h := member_true (p:=x) (H:=H)
    have v := member_true (p:=x) (H:=V)
    have := sub x
    split <;> split <;> (try simp only [List.length_cons]) <;> grind

theorem filtered_drop (E : List (State R)) (sub : ∀ x, H x → V x)
    (w : ∃ x ∈ E, V x ∧ ¬H x) :
    (E.filter (member H)).length < (E.filter (member V)).length := by
  induction E with
  | nil => simp at w
  | cons x E ih =>
    rw [List.filter_cons,List.filter_cons]
    have h := member_true (p:=x) (H:=H)
    have v := member_true (p:=x) (H:=V)
    have := sub x
    obtain ⟨y,m,a,b⟩ := w
    rcases List.mem_cons.mp m with rfl|m
    · have k := filtered_monotone E sub
      split <;> split <;> (try simp only [List.length_cons]) <;> grind
    · have k := ih ⟨y,m,a,b⟩
      split <;> split <;> (try simp only [List.length_cons]) <;> grind

theorem vacant_shell (E : List (State R)) (len : E.length ≤ 16)
    (U : Nat → State R → Prop) (sub : ∀ n x, U (n+1) x → U n x) :
    ∃ n < 17, ∀ x ∈ E, U n x → U (n+1) x := by
  apply Classical.byContradiction
  intro no
  have drop n (h : n < 17) :
      (E.filter (member (U (n+1)))).length < (E.filter (member (U n))).length := by
    apply filtered_drop E (sub n)
    apply Classical.byContradiction
    intro empty
    exact no ⟨n,h,fun x w a => Classical.byContradiction fun b => empty ⟨x,w,a,b⟩⟩
  have bound (n) (h : n ≤ 17) : (E.filter (member (U n))).length + n ≤ 16 := by
    induction n with
    | zero => exact Nat.le_trans (List.length_filter_le _ _) len
    | succ n ih =>
      have a := drop n (by omega)
      have k := ih (by omega)
      omega
  have bad := bound 17 (Nat.le_refl _)
  omega
end Count

structure Layers (C : Pt R → Prop) (Z D K : State R → Prop) (L : List (List Nat))
    (p : State R) where
  U : Nat → State R → Prop
  op : ∀ n, StateOpen (U n)
  center : ∀ n, U n p
  below : ∀ n x, U (n+1) x → U n x
  localK : ∀ x, Z x → U 0 x → K x
  barriers : ∀ n, ∀ T ∈ L, ∃ H, Guard C Z D K T H ∧
    (∀ x, H x → U n x) ∧ (∀ x, Z x → U (n+1) x → H x)

omit [IsStrictOrderedRing R] in
theorem Layers.nested (u : Layers C Z D K L p) {a b : Nat} (h : a ≤ b)
    (x) (m : u.U b x) : u.U a x := by
  induction h with
  | refl => exact m
  | step _ ih => exact ih (u.below _ x m)

structure Family (C : Pt R → Prop) (K : State R → Prop) (L : List (List Nat))
    (E : List (State R)) : Prop where
  nodup : E.Nodup
  small : E.length ≤ 16
  inside : ∀ x ∈ E, K x
  live : ∃ x, x ∈ E
  fixed : ∀ j, Shared L j → ∀ x y, x ∈ E → y ∈ E → PointLink C (markAt x j) (markAt y j)
  classes : ∀ T ∈ L, EvenClasses C T E

theorem extract_family (complete : Complete R) (co : CompactOpenIn Z K)
    (u : Layers C Z D K L p) (atm : Atoms C Z D L W E)
    (on : ∀ T ∈ L, ∀ x, K x → Carrier C T x) (inward : ∀ x, W.val x → u.U 17 x) :
    ∃ B, Family C K L B := by
  obtain ⟨n,hn,empty⟩ := vacant_shell E atm.small u.U u.below
  let B := E.filter (member (u.U n))
  have sub : B.Sublist E := List.filter_sublist
  obtain ⟨x,m,w⟩ := atm.meet
  have hit : x ∈ B := List.mem_filter.mpr ⟨m,member_true.mpr
      (u.nested (Nat.le_of_lt hn) x (inward x w))⟩
  refine ⟨B,atm.nodup.sublist sub,Nat.le_trans sub.length_le atm.small,
    fun x h => atm.inside _ (sub.subset h),⟨x,hit⟩,
    fun j h x y a b => atm.fixed j h x y (sub.subset a) (sub.subset b),?_⟩
  intro T t
  obtain ⟨H,g,h,k⟩ := u.barriers n T t
  exact atm.class_even complete co (on T t) t g (fun x a => ⟨
    fun v => k x (co.inside _ (atm.inside x a)) (empty x a v),h x⟩)

def TrivialFor (C : Pt R → Prop) (L : List (List Nat)) (p : State R) :=
  ∀ T ∈ L, ∀ S, ¬UnitArm C p T S

theorem layer_step (complete : Complete R) (cc : PointClosed C)
    (m : Z p) (on : ∀ T ∈ L, ∀ x, Z x → Carrier C T x)
    (triv : TrivialFor C L p) (op : StateOpen V) (vp : V p) :
    ∃ G, StateOpen G ∧ G p ∧ (∀ x, G x → V x) ∧
    ∀ T ∈ L, ∃ H, CompactOpenIn (Carrier C T) H ∧ (∀ x, H x → V x) ∧
        ∀ x, Z x → G x → H x := by
  induction L with
  | nil => exact ⟨V,op,vp,fun _ h => h,by simp⟩
  | cons T L ih =>
    obtain ⟨G,g,h,k,sub⟩ := ih (fun _ t => on _ (.tail _ t)) (fun _ t => triv _ (.tail _ t))
    obtain ⟨H,a,b,d⟩ := tiny_cut complete (carrier_closed cc T) (on _ (.head _) _ m)
        (fun A j w c x u => Classical.byContradiction fun ne =>
         triv T (.head _) A ⟨j,w,⟨x,u,ne⟩,fun _ z => (c _ z).1,fun _ z => (c _ z).2⟩) op vp
    obtain ⟨r,pos,rel⟩ := a.rel.ball complete b
    refine ⟨_,intersect_open g (close_open p r),⟨h,Close.self _ pos⟩,fun x t => k x t.1,?_⟩
    intro M s
    rcases List.mem_cons.mp s with rfl|t
    · exact ⟨H,a,d,fun x z w => rel x (on _ (.head _) _ z) w.2⟩
    · obtain ⟨B,j,e,u⟩ := sub M t
      exact ⟨B,j,e,fun x z w => u x z w.1⟩

theorem layer_system (complete : Complete R) (cc : PointClosed C)
    (m : Z p) (on : ∀ T ∈ L, ∀ x, Z x → Carrier C T x)
    (triv : TrivialFor C L p) (op : StateOpen D) (dp : D p)
    (co : CompactOpenIn Z K) (pk : K p) : Nonempty (Layers C Z D K L p) := by
  obtain ⟨r,pos,rel⟩ := co.rel.ball complete pk
  let B := {V : State R → Prop // StateOpen V ∧ V p ∧ (∀ x, V x → D x) ∧
    (∀ x, Z x → V x → K x)}
  let A : B := ⟨_,intersect_open op (close_open p r),⟨dp,Close.self _ pos⟩,fun _ h => h.1,
                   fun x z h => rel x z h.2⟩
  have pick (b : B) : ∃ q : B, (∀ x, q.val x → b.val x) ∧
      ∀ T ∈ L, ∃ H, Guard C Z D K T H ∧ (∀ x, H x → b.val x) ∧
                      ∀ x, Z x → q.val x → H x := by
    obtain ⟨G,g,h,k,d⟩ := layer_step complete cc m on triv b.property.1 b.property.2.1
    have u := b.property.2.2.1
    have v := b.property.2.2.2
    refine ⟨⟨G,g,h,fun x a => u _ (k x a),fun x z a => v x z (k x a)⟩,k,?_⟩
    intro T t
    obtain ⟨H,a,c,e⟩ := d T t
    exact ⟨H,⟨a,fun x m => u x (c x m),fun x z m => v x z (c x m)⟩,c,e⟩
  let tile : Nat → B := Nat.rec A (fun _ b => Classical.choose (pick b))
  exact ⟨⟨fun n => (tile n).val, fun n => (tile n).property.1,fun n => (tile n).property.2.1,
    fun n => (Classical.choose_spec (pick (tile n))).1, A.property.2.2.2,
    fun n => (Classical.choose_spec (pick (tile n))).2⟩⟩

omit [IsStrictOrderedRing R] in
theorem deep_odd {a : (State R → Prop) → Bool} (u : Layers C Z D K L p)
    (sup : SupportAt Z a p) (co : CompactOpenIn Z K) :
    ∃ W : Piece K, a W.val = true ∧ ∀ x, W.val x → u.U 17 x := by
  obtain ⟨W,w,h,e⟩ := sup.2 _ (u.op 17) (u.center 17)
  have sub (x) (m : W x) : K x := u.localK x (w.inside _ m)
    (u.nested (Nat.zero_le 17) _ (h _ m))
  have rel : RelativeOpen K W := fun f x l k m =>
    w.rel f x l (fun n => co.inside _ (k n)) m
  exact ⟨⟨W,sub,w.compact,rel⟩,e,h⟩

theorem localize (c : Chart s R) (complete : Complete R) (sys : TestSpace s code)
    (cc : PointClosed C) (env : UnitEnvelope C O)
    (add : s.Additive μ) (on : ∀ T ∈ L, ∀ x, c.Z μ x → Carrier C T x)
    (cuts : ∀ T ∈ L, KillsCuts c.D (c.Z μ) (Carrier C T) (c.charge μ))
    (live : ∃ T, T ∈ L) (triv : TrivialFor C L p)
    (co : CompactOpenIn (c.Z μ) K) (pk : K p)
    {F G : Frame R} (f : LocalFrame C K L F) (g : LocalFrame C K L G)
    (ne : F.mark ≠ G.mark) : ∃ E, Family C K L E := by
  have z := co.inside p pk
  obtain ⟨u⟩ := layer_system complete cc z on triv c.dom z.1 co pk
  obtain ⟨W,odd,deep⟩ := deep_odd u (c.support z) co
  obtain ⟨ν,y,h⟩ := local_condition c complete sys co L W odd add cuts
  obtain ⟨T,t⟩ := live
  have a x (m : K x) := on T t _ (co.inside _ m)
  obtain ⟨E,atoms⟩ := conditioned_atoms complete env cc (base_inside (chart_basis c μ) co)
    h f g ne (fun x m => (a x m).1) (fun j k x m => (a x m).2 _ (k _ t))
  exact extract_family complete co u atoms (fun _ n _ b => on _ n _ (co.inside _ b)) deep

variable {cut : Incidence.Tag → U → Prop} {F G : Frame R}

structure Localized (C : Pt R → Prop) (K : State R → Prop) (L : List (List Nat))
    (F G : Frame R) (E : List (State R)) : Prop extends Family C K L E where
  even : E.length % 2 = 0
  partner : ∀ T ∈ L, ∀ x ∈ E, ∃ y ∈ E, y ≠ x ∧ Linked (Carrier C T) x y
  left : RigidOn (fun x => x ∈ E) F
  right : RigidOn (fun x => x ∈ E) G

/-- From a nonempty open patch with two fixed transverse choices
    to a small family. Components are real connected components;
    evenness holds on each separate link-class in every carrier. -/
theorem mixed_family (c : Chart s R) (complete : Complete R) (sys : TestSpace s code)
    (cc : PointClosed C) (env : UnitEnvelope C O)
    (recognize : c.Recognizes C cut) (scalar : Bridge.Scalar s.Join cut .mixed μ)
    (m : c.Z μ p) (op : StateOpen V) (vp : V p)
    (live : ∃ T, T ∈ L) (sub : ∀ T ∈ L, T ∈ marks)
    (fs : Shared L F.mark) (gs : Shared L G.mark) (ne : F.mark ≠ G.mark)
    (f : Contacts C (fun x => c.Z μ x ∧ V x) F)
    (g : Contacts C (fun x => c.Z μ x ∧ V x) G) :
    ∃ E, Localized C (fun x => c.Z μ x ∧ V x) L F G E := by
  obtain ⟨a,z,v,t⟩ := dense_trivial c complete sys env cc recognize scalar m op vp
  have unit := (mesh_nine c complete sys cc recognize scalar z).1
  obtain ⟨r,sr,w⟩ := two_normal_rigidity complete unit F
  obtain ⟨s,ss,y⟩ := two_normal_rigidity complete unit G
  obtain ⟨K,h,k⟩ := chart_basis c μ a z _
    (intersect_open op (intersect_open (close_open a r) (close_open a s)))
    ⟨v,Close.self _ sr,Close.self _ ss⟩
  obtain ⟨on,cuts⟩ := c.mixed_profiles complete sys cc recognize scalar
  obtain ⟨T,b⟩ := live
  have inside x (m : K.val x) := K.property.inside x m
  have patch x (m : K.val x) : c.Z μ x ∧ V x := ⟨inside x m,(k x m).1⟩
  have co x (m : K.val x) := (on _ (sub T b) x (inside x m)).2
  have fr : LocalFrame C K.val L F :=
    ⟨⟨fun _ m => f.h _ (patch _ m),fun _ m => f.n _ (patch _ m)⟩,fs,
      fun _ m => co _ m _ (fs T b),fun _ _ g h => w _ _ (k _ g).2.1 (k _ h).2.1⟩
  have gr : LocalFrame C K.val L G :=
    ⟨⟨fun _ m => g.h _ (patch _ m),fun _ m => g.n _ (patch _ m)⟩,gs,
      fun _ m => co _ m _ (gs T b),fun _ _ g h => y _ _ (k _ g).2.2 (k _ h).2.2⟩
  obtain ⟨E,d⟩ := localize c complete sys cc env scalar.2.1
    (fun _ e => on _ (sub _ e)) (fun _ e => cuts _ (sub _ e)) ⟨T,b⟩
    (fun _ e => t _ (sub _ e)) K.property h fr gr ne
  refine ⟨E,⟨d.nodup,d.small,fun _ m => patch _ (d.inside _ m),d.live,d.fixed,d.classes⟩,
    (d.classes _ b).even,fun _ e => (d.classes _ e).partner d.nodup,?_,?_⟩
  · exact fun x y i j => fr.rigid x y (d.inside x i) (d.inside y j)
  · exact fun x y i j => gr.rigid x y (d.inside x i) (d.inside y j)



end Erdos188.Mixed.Fibers

-- EightMixedWidth.lean
/-! A coarse two-projection bound rules out four distinct positions
    at both marks, uniformly for every integral gap at least five. -/
namespace Erdos188.Mixed.Width
open Coordinates Secants Fibers Pivot Link

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C O : Pt R → Prop} {K V : State R → Prop} {E : List (State R)}
variable {p x y : State R} {F G : Frame R} {a d N v : Pt R} {j k : Nat} {D : R}

def disp (x y : State R) (j : Nat) : Pt R := minus (markAt y j) (markAt x j)

def Flat (K : State R → Prop) (v : Pt R) (j : Nat) (N : Pt R) :=
  ∀ x y, K x → K y → norm2 x.2=1 → norm2 y.2=1 → Paired x y j N →
    10000 * (dot (disp x y j) (spin v N))^2 ≤ norm2 (disp x y j)

theorem flat_patch (complete : Complete R) (p : State R) (w : norm2 N=1) (j : Nat) :
    ∃ K, StateOpen K ∧ K p ∧ Flat K p.2 j N := by
  let d := basicScale complete
  apply Classical.byContradiction
  intro fail
  let Bad := fun n (x y : State R) =>
    Close (d.val n) p x ∧ Close (d.val n) p y ∧ norm2 x.2 = 1 ∧ norm2 y.2 = 1 ∧
    Paired x y j N ∧ ¬10000 * (dot (disp x y j) (spin p.2 N))^2 ≤ norm2 (disp x y j)
  have pick n : ∃ z : State R × State R, Bad n z.1 z.2 := by
    apply Classical.byContradiction
    intro no
    apply fail
    refine ⟨_,close_open p _,Close.self p (d.pos n),?_⟩
    intro x y a b c e m
    exact Classical.byContradiction fun h => no ⟨(x,y),a,b,c,e,m,h⟩
  let P n := (Classical.choose (pick n)).1
  let Q n := (Classical.choose (pick n)).2
  have data n : Bad n (P n) (Q n) := Classical.choose_spec (pick n)
  have l := (state_const p).transfer (u:=P) d.null fun n => (data n).1
  have r := (state_const p).transfer (u:=Q) d.null fun n => (data n).2.1
  have ne (n) : focus j (P n) ≠ focus j (Q n) := by
    intro he
    have eq : markAt (P n) j = markAt (Q n) j := congrArg Prod.fst he
    apply (data n).2.2.2.2.2
    unfold disp; rw [eq]
    dsimp [dot,norm2,minus]; grind
  obtain ⟨σ,hσ,t,a,b,h⟩ := normalize_pair complete (focus_lim l _) (focus_lim r _) ne
  have pu n := (data (σ n)).2.2.1
  have qu n := (data (σ n)).2.2.2.1
  have m := focus_zero h (l.subseq hσ) (r.subseq hσ) pu qu w (fun n => (data (σ n)).2.2.2.2.1)
  have e := jet_const_rate h.step.fst (by intro n; dsimp [minus,focus]; grind)
  have f := jet_const_rate h.step.snd (by intro n; dsimp [minus,focus]; grind)
  have n : norm2 a = 1 := by
    have u := h.unit
    unfold sphere at u
    unfold norm2; grind
  let X i := disp (P (σ i)) (Q (σ i)) j
  let W := spin p.2 N
  have u : Lim (fun i => norm2 (X i) * ((t.val i)⁻¹)^2) 1 :=
    n ▸ Anchor.jet_rate_sq h.base
  have e : Lim (fun i => (dot (X i) W) * (t.val i)⁻¹) (dot a W) := by
    apply ((h.base.fst.rate.mul (Lim.const W.1)).add (h.base.snd.rate.mul (Lim.const W.2))).same
    intro i; dsimp [X,disp,dot,minus,focus]; grind
  have w := (Lim.const (10000:R)).mul e.square
  have lgt := u.above (2⁻¹) (by grind)
  have llt := w.below (2⁻¹) (by unfold W; grind)
  obtain ⟨i,gt,lt⟩ := (lgt.both llt).pick
  have bad : ¬ 10000 * (dot (X i) W)^2 ≤ norm2 (X i) := (data (σ i)).2.2.2.2.2
  have q := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_right
    (show norm2 (X i) ≤ 10000 * (dot (X i) W)^2 by grind)
    (Erdos188.OrderFacts.rule_sq_nonneg (a:=(t.val i)⁻¹))
  grind

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem spin_dot (a b : Pt R) (u : norm2 v = 1) :
    dot (spin v a) (spin v b) = dot a b := by
  have h : dot (spin v a) (spin v b) = dot a b * norm2 v := by
    dsimp [dot,spin,norm2]; grind
  grind

theorem cauchy (d : Pt R) (w : norm2 N = 1) : (dot d N)^2 ≤ norm2 d := by
  have i : (dot d N)^2 + (wedge d N)^2 = norm2 d * norm2 N := by
    dsimp [dot,wedge,norm2]; grind
  have nn := Erdos188.OrderFacts.rule_sq_nonneg (a:=wedge d N)
  grind

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem resolution (a b d : Pt R) :
    (norm2 a*norm2 b-(dot a b)^2)*norm2 d =
    norm2 b*(dot d a)^2+norm2 a*(dot d b)^2-2*dot a b*dot d a*dot d b := by
  dsimp [dot,norm2]; grind

theorem two_projections (d a b : Pt R) (u : norm2 a = 1) (w : norm2 b = 1)
    (angle : 4*(dot a b)^2 = 1) :
    norm2 d ≤ 2*((dot d a)^2 + (dot d b)^2) := by
  have p := resolution a b d
  have s := Erdos188.OrderFacts.rule_sq_nonneg (a:=dot d a + 2*dot a b*dot d b)
  have q : 0 ≤ (dot d a)^2 + 4*dot a b*dot d a*dot d b+(dot d b)^2 := by
    have e : (dot d a + 2*dot a b*dot d b)^2 =
        (dot d a)^2 + 4*dot a b*dot d a*dot d b+(dot d b)^2 := by grind
    rw [e] at s; exact s
  have q' : 3*norm2 d = 4*((dot d a)^2 + (dot d b)^2-2*dot a b*dot d a*dot d b) := by grind
  grind

theorem triple_bound (a b c : R)
    (l : 10000*a^2 ≤ D) (m : 25*b^2 ≤ 4*D) (r : 10000*c^2 ≤ D) :
    100*(a+b+c)^2 ≤ 21*D := by
  have p := Erdos188.OrderFacts.rule_sq_nonneg (a:=a)
  have n := Erdos188.OrderFacts.rule_sq_nonneg (a:=b-4*(a+c))
  have k := Erdos188.OrderFacts.rule_sq_nonneg (a:=a-c)
  have e : 4*(a+b+c)^2 + (b-4*(a+c))^2 + 20*(a-c)^2 = 5*b^2+40*(a^2+c^2) := by grind
  grind

theorem add_sq (a b : Pt R) : norm2 (minus a b) ≤ 2*(norm2 a+norm2 b) := by
  have n := Erdos188.OrderFacts.rule_sq_nonneg (a:=a.1 + b.1)
  have m := Erdos188.OrderFacts.rule_sq_nonneg (a:=a.2 + b.2)
  dsimp [norm2,minus]; grind

theorem angular_bound (j k : Nat) (gap : j+5 ≤ k ∨ k+5 ≤ j)
    (a : norm2 (disp x y j) ≤ D) (b : norm2 (disp x y k) ≤ D) :
    25 * norm2 (minus y.2 x.2) ≤ 4*D := by
  have h := add_sq (disp x y k) (disp x y j)
  have e : norm2 (minus (disp x y k) (disp x y j)) =
      ((k:R)-(j:R))^2*norm2 (minus y.2 x.2) := by
    dsimp [norm2,minus,disp,markAt,window]; grind
  have d : (j:R)+5 ≤ (k:R) ∨ (k:R)+5 ≤ (j:R) := by
    rcases gap with l|l
    · left
      have m := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le (R:=R) _ _ l
      rw [Erdos188.OrderFacts.rule_natCast_add] at m; grind
    · right
      have m := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le (R:=R) _ _ l
      rw [Erdos188.OrderFacts.rule_natCast_add] at m; grind
  have g : 25 ≤ ((k:R)-(j:R))^2 := by
    rcases d with q|q
    · have w := Erdos188.OrderFacts.rule_mul_nonneg (show 0≤(k:R)-j-5 by grind) (show 0≤(k:R)-j+5 by grind)
      grind
    · have w := Erdos188.OrderFacts.rule_mul_nonneg (show 0≤(j:R)-k-5 by grind) (show 0≤(j:R)-k+5 by grind)
      grind
  have n : 0 ≤ norm2 (minus y.2 x.2) := by
    have n := Erdos188.OrderFacts.rule_sq_nonneg (a:=(minus y.2 x.2).1)
    have m := Erdos188.OrderFacts.rule_sq_nonneg (a:=(minus y.2 x.2).2)
    unfold norm2; grind
  have q := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_right g n
  grind

def Distinct (K : State R → Prop) (j : Nat) :=
  ∀ x y, K x → K y → markAt x j=markAt y j → x=y

theorem nodup_map {A B : Type} {l : List A} {f : A → B} (nd : l.Nodup)
    (inj : ∀ a b, a∈l → b∈l → f a=f b → a=b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨d,h⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h (fun _ _ x y => inj _ _ (.tail _ x) (.tail _ y))⟩
    intro g
    obtain ⟨b,hb,e⟩ := List.mem_map.mp g
    exact d ((inj _ _ (.tail _ hb) (.head _) e) ▸ hb)

theorem on_codes {A : Type} {l : List A} {f : A → Code} (nd : l.Nodup) (len : 4≤l.length)
    (inj : ∀ a b, a∈l → b∈l → f a=f b → a=b) (c : Code) : ∃ x∈l, f x=c := by
  by_cases m : c ∈ l.map f
  · exact List.mem_map.mp m
  · have n := List.nodup_cons.mpr ⟨m,nodup_map nd inj⟩
    have bound := n.length_le_of_subset (l₂:=codes) (fun {b} _ => code_mem b)
    simp [codes] at bound
    omega

theorem short_bound (complete : Complete R) (env : UnitEnvelope C O)
    (same : ∀ x y, K x → K y → SameAt O j x y)
    (sites : ∀ z, K z → C (site z j N)) (ux : norm2 x.2=1) (uy : norm2 y.2=1)
    (unit : norm2 N=1) (mx : K x) (my : K y)
    (sx : long K x j N = false) (sy : long K y j N = false) :
    norm2 (disp x y j) ≤ norm2 (minus y.2 x.2) := by
  have a := side_choice complete env same (sites x mx) my
  have b := side_choice complete env same (sites y my) mx
  rw [sx] at a
  rw [sy] at b
  exact Anchor.short_pair ux uy unit a b

theorem three_step (complete : Complete R) (env : UnitEnvelope C O)
    (unit : norm2 v=1) (units : ∀ x, K x → norm2 x.2=1)
    (same : ∀ x y, K x → K y → SameAt O j x y)
    {M : Pt R} (un : norm2 N=1) (um : norm2 M=1)
    (sites : ∀ z, K z → C (site z j N)) (other : ∀ z, K z → C (site z j M))
    (flat : Flat K v j N) (max : ∀ x y, K x → K y → norm2 (disp x y j) ≤ D)
    (ang : ∀ x y, K x → K y → 25 * norm2 (minus y.2 x.2) ≤ 4*D)
    (go : ∀ x, K x → ∃ y, K y ∧ long K x j N=long K y j N ∧ long K y j M=false)
    (mx : K x) (my : K y) : 100*(dot (disp x y j) (spin v N))^2 ≤ 21*D := by
  obtain ⟨z,mz,eq,s⟩ := go x mx
  obtain ⟨w,mw,eq',s'⟩ := go y my
  have l := flat x z mx mz (units _ mx) (units _ mz) (paired_choice complete env same sites mx mz eq)
  have r := flat w y mw my (units _ mw) (units _ my) (paired_choice complete env same sites mw my eq'.symm)
  have ab := short_bound complete env same other (units _ mz) (units _ mw) um mz mw s s'
  have proj := cauchy (disp z w j) (spin_norm unit un)
  have bound := ang z w mz mw
  have m : 25*(dot (disp z w j) (spin v N))^2 ≤ 4*D := by grind
  have e : dot (disp x y j) (spin v N) =
      dot (disp x z j) (spin v N)+dot (disp z w j) (spin v N)+dot (disp w y j) (spin v N) := by
    dsimp [disp,dot,minus]; grind
  rw [e]
  exact triple_bound _ _ _ (Std.le_trans l (max _ _ mx mz)) m (Std.le_trans r (max _ _ mw my))

structure Ready (C O : Pt R → Prop) (K : State R → Prop) (v : Pt R) (F : Frame R) : Prop
    extends Frozen C O K F where
  flatH : Flat K v F.mark F.H
  flatN : Flat K v F.mark F.N
  angle : 4*(dot F.H F.N)^2=1

theorem end_width (complete : Complete R) (env : UnitEnvelope C O) (unit : norm2 v=1)
    (f : Ready C O (fun x => x ∈ E) v F) (nd : E.Nodup) (len : 4≤E.length)
    (inj : Distinct (fun x => x∈E) F.mark)
    (max : ∀ x y, x∈E → y∈E → norm2 (disp x y F.mark) ≤ D)
    (ang : ∀ x y, x∈E → y∈E → 25 * norm2 (minus y.2 x.2) ≤ 4*D)
    (mx : x∈E) (my : y∈E) : 100*norm2 (disp x y F.mark) ≤ 84*D := by
  let K := fun x => x∈E
  have all := on_codes (f:=signPair K F) nd len (fun a b ma mb eq =>
    inj _ _ ma mb (f.same_mark complete env ma mb eq))
  have h := three_step complete env unit f.units f.same F.unitH F.unitN f.h f.n
    f.flatH max ang (fun x _ => by
      obtain ⟨z,mz,eq⟩ := all (long K x F.mark F.H,false)
      exact ⟨z,mz,(congrArg Prod.fst eq).symm,congrArg Prod.snd eq⟩) mx my
  have n := three_step complete env unit f.units f.same F.unitN F.unitH f.n f.h
    f.flatN max ang (fun x _ => by
      obtain ⟨z,mz,eq⟩ := all (false,long K x F.mark F.N)
      exact ⟨z,mz,(congrArg Prod.snd eq).symm,congrArg Prod.fst eq⟩) mx my
  have cmp := two_projections (disp x y F.mark) _ _ (spin_norm unit F.unitH) (spin_norm unit F.unitN)
    (by rw [spin_dot _ _ unit]; exact f.angle)
  grind

omit [Field R] [IsStrictOrderedRing R] in
theorem max_list {l : List R} (nonempty : ∃ x, x∈l) : ∃ D∈l, ∀ x∈l, x ≤ D := by
  induction l with
  | nil => simp at nonempty
  | cons a l ih =>
    by_cases h : ∃ x, x∈l
    · obtain ⟨D,m,b⟩ := ih h
      rcases Std.le_total (a:=D) (b:=a) with le|le
      · refine ⟨a,.head _,?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with e|m
        · exact e ▸ Std.le_refl _
        · exact Std.le_trans (b x m) le
      · refine ⟨D,.tail _ m,?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with e|m
        · exact e ▸ le
        · exact b x m
    · refine ⟨a,.head _,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with e|m
      · exact e ▸ Std.le_refl _
      · exact (h ⟨x,m⟩).elim

omit [Field R] [LinearOrder R] [IsStrictOrderedRing R] in
theorem two_vertices (nd : E.Nodup) (len : 2≤E.length) : ∃ x∈E, ∃ y∈E, x≠y := by
  obtain ⟨x,l,rfl⟩ := List.exists_cons_of_length_pos (show 0<E.length by omega)
  obtain ⟨y,l,rfl⟩ := List.exists_cons_of_length_pos (show 0<l.length by simp at len;omega)
  exact ⟨x,.head _,y,.tail _ (.head _),fun e => (List.nodup_cons.mp nd).1 (by simp [e])⟩

def spans (E : List (State R)) (j k : Nat) :=
  E.flatMap fun x => E.flatMap fun y => [norm2 (disp x y j),norm2 (disp x y k)]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem spans_iff :
    D∈spans E j k ↔ ∃ x∈E, ∃ y∈E, D=norm2 (disp x y j) ∨ D=norm2 (disp x y k) := by
  simp [spans]

theorem positive_span (ne : markAt x j ≠ markAt y j) : 0 < norm2 (disp x y j) := by
  have n := Erdos188.OrderFacts.rule_sq_nonneg (a:=(disp x y j).1)
  have m := Erdos188.OrderFacts.rule_sq_nonneg (a:=(disp x y j).2)
  have h : norm2 (disp x y j) ≠ 0 := sqd_nonzero (Ne.symm ne)
  unfold norm2 at h ⊢; grind

/-- No diameter sequence is needed: local flatness with a one percent
    tolerance gives a strict contraction of the attaining diameter. -/
theorem no_distinct (complete : Complete R) (env : UnitEnvelope C O) (unit : norm2 v=1)
    (f : Ready C O (fun x => x∈E) v F) (g : Ready C O (fun x => x∈E) v G)
    (gap : F.mark+5 ≤ G.mark ∨ G.mark+5 ≤ F.mark)
    (nd : E.Nodup) (len : 4≤E.length) (left : Distinct (fun x => x∈E) F.mark)
    (right : Distinct (fun x => x∈E) G.mark) : False := by
  obtain ⟨x,mx,y,my,ne⟩ := two_vertices nd (by omega)
  have pos := positive_span (show markAt x F.mark ≠ markAt y F.mark from
    fun e => ne (left _ _ mx my e))
  have m : norm2 (disp x y F.mark) ∈ spans E F.mark G.mark :=
    spans_iff.mpr ⟨x,mx,y,my,.inl rfl⟩
  obtain ⟨D,d,max⟩ := max_list ⟨_,m⟩
  have dp := Std.lt_of_lt_of_le pos (max _ m)
  have l (x y : State R) (a : x∈E) (b : y∈E) : norm2 (disp x y F.mark) ≤ D :=
    max _ (spans_iff.mpr ⟨x,a,y,b,.inl rfl⟩)
  have r (x y : State R) (a : x∈E) (b : y∈E) : norm2 (disp x y G.mark) ≤ D :=
    max _ (spans_iff.mpr ⟨x,a,y,b,.inr rfl⟩)
  have ang (x y : State R) (a : x∈E) (b : y∈E) :=
    angular_bound _ _ gap (l x y a b) (r x y a b)
  obtain ⟨z,mz,w,mw,dz⟩ := spans_iff.mp d
  have bad : 100*D ≤ 84*D := by
    rcases dz with h|h
    · have a := end_width complete env unit f nd len left l ang mz mw
      rwa [← h] at a
    · have a := end_width complete env unit g nd len right r ang mz mw
      rwa [← h] at a
  grind

def LocalControl (K : State R → Prop) (v : Pt R) (F : Frame R) :=
  Flat K v F.mark F.H ∧ Flat K v F.mark F.N

theorem control (complete : Complete R) (p : State R) (F : Frame R) :
    ∃ K, StateOpen K ∧ K p ∧ LocalControl K p.2 F := by
  obtain ⟨H,oh,mh,h⟩ := flat_patch complete p F.unitH F.mark
  obtain ⟨N,on,mn,n⟩ := flat_patch complete p F.unitN F.mark
  exact ⟨_,intersect_open oh on,⟨mh,mn⟩,fun x y a b => h x y a.1 b.1,
    fun x y a b => n x y a.2 b.2⟩

omit [IsStrictOrderedRing R] in
theorem LocalControl.ready (c : LocalControl V v F) (sub : ∀ x, K x → V x)
    (f : Frozen C O K F) (a : 4*(dot F.H F.N)^2 = 1) : Ready C O K v F :=
  ⟨f,fun x y m n => c.1 x y (sub _ m) (sub _ n),
     fun x y m n => c.2 x y (sub _ m) (sub _ n),a⟩



end Erdos188.Mixed.Width

-- EightMixedCount.lean
/-! Bounding the number of configurations and localizing the repeated-mark case. -/
namespace Erdos188.Mixed.Count
open Coordinates Secants Fibers Pivot Link Width

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C O : Pt R → Prop} {K V : State R → Prop} {E : List (State R)}
variable {p q x y z w : State R} {F G : Frame R} {a d N v : Pt R} {j k : Nat} {D : R}

def Repeat (K : State R → Prop) (j : Nat) (x y : State R) :=
  K x ∧ K y ∧ x≠y ∧ markAt x j=markAt y j

def Faces (K : State R → Prop) (v : Pt R) := ∀ x, K x → 0 < dot x.2 v

def Facing (v : Pt R) (x : State R) := 0 < dot x.2 v

theorem face_patch (v : Pt R) : StateOpen (Facing v) :=
  fun _ hit _ lim => ((lim.v.mul (Lim.const v.1)).add (lim.w.mul (Lim.const v.2))).above 0 hit

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem Repeat.symm (r : Repeat K j x y) : Repeat K j y x := ⟨r.2.1,r.1,Ne.symm r.2.2.1,r.2.2.2.symm⟩

theorem Repeat.tilt (r : Repeat K j x y) : x.2≠y.2 := by
  intro eq
  have a := congrArg Prod.fst r.2.2.2
  have b := congrArg Prod.snd r.2.2.2
  dsimp [markAt,window] at a b
  exact r.2.2.1 (Prod.ext (Prod.ext (by grind) (by grind)) eq)

theorem Repeat.other (r : Repeat K j x y) (ne : j≠k) : markAt x k ≠ markAt y k :=
  fun eq => r.2.2.1 (determined ne r.2.2.2 eq)

def Gap (j k : Nat) := j+5 ≤ k ∨ k+5 ≤ j

theorem Gap.symm (g : Gap j k) : Gap k j := Or.symm g
theorem Gap.ne (g : Gap j k) : j≠k := by unfold Gap at g; omega

theorem Gap.prod (g : Gap j k) (b : Bool) :
    0 < ((k:R)-(j:R))*((k:R)-(j:R)+(Secants.horizontal R b).1) := by
  rcases g with g|g
  · have m := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le (R:=R) _ _ g
    rw [Erdos188.OrderFacts.rule_natCast_add] at m
    exact Erdos188.OrderFacts.rule_mul_pos (by grind) (by cases b <;> dsimp [Secants.horizontal] <;> grind)
  · have m := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le (R:=R) _ _ g
    rw [Erdos188.OrderFacts.rule_natCast_add] at m
    have l := Erdos188.OrderFacts.rule_mul_pos (show 0 < (j:R)-k by grind)
      (show 0 < (j:R)-k-(Secants.horizontal R b).1 by cases b <;> dsimp [Secants.horizontal] <;> grind)
    grind

theorem Repeat.horizontal_long (r : Repeat K j x y) (ux : norm2 x.2=1) (uy : norm2 y.2=1)
    (gap : Gap j k) (b : Bool) : 1 < sqd (markAt y k) (site x k (Secants.horizontal R b)) := by
  let t := (k:R)-(j:R)
  have eq : markAt y k = move (markAt x k) (minus y.2 x.2) t := by
    have a := congrArg Prod.fst r.2.2.2
    have c := congrArg Prod.snd r.2.2.2
    dsimp [markAt,window] at a c
    apply Prod.ext <;> dsimp [markAt,window,move,minus,t] <;> grind
  have pos : 0<norm2 (minus y.2 x.2) := by
    have n := Erdos188.OrderFacts.rule_sq_nonneg (a:=y.2.1-x.2.1)
    have m := Erdos188.OrderFacts.rule_sq_nonneg (a:=y.2.2-x.2.2)
    have nz := sqd_nonzero (Ne.symm r.tilt)
    dsimp [sqd,norm2,minus] at nz ⊢
    grind
  have e : sqd (markAt y k) (site x k (Secants.horizontal R b)) =
      1 + t*(t+(Secants.horizontal R b).1) * norm2 (minus y.2 x.2) := by
    rw [eq]
    cases b <;> dsimp [sqd,site,plus,spin,Secants.horizontal,move,norm2,minus] at ux uy ⊢ <;> grind
  rw [e]
  have l := Erdos188.OrderFacts.rule_mul_pos (gap.prod (R:=R) b) pos
  unfold t; grind

theorem not_opposite (visible : Faces K v) (mx : K x) (my : K y) (ne : j≠k)
    (eq : minus (plus (markAt x k) (markAt y k)) (markAt x j) = markAt y j) : False := by
  have a := congrArg Prod.fst eq
  have b := congrArg Prod.snd eq
  dsimp [markAt,window,minus,plus] at a b
  have d : ((k:R)-(j:R))*(dot x.2 v+dot y.2 v)=0 := by
    dsimp [dot]; grind
  have bad := (Erdos188.OrderFacts.rule_of_mul_eq_zero d).resolve_left (cast_offset (Ne.symm ne))
  have ax := visible x mx
  have ay := visible y my
  grind

theorem no_rectangle (visible : Faces K v) (unit : ∀ x, K x → norm2 x.2=1)
    (p : Repeat K j x y) (q : Repeat K j z w) (ne : j≠k)
    (a : markAt x k = markAt z k) (b : markAt y k = markAt w k) : markAt x j = markAt z j := by
  apply Classical.byContradiction
  intro diff
  let A := markAt x k
  let B := markAt y k
  let u := ((j:R)-(k:R))^2
  let P := markAt x j
  let Q := markAt z j
  have ax : sqd P A = u := mark_distance x (unit _ p.1) j k
  have bx : sqd P B = u := by
    unfold P B; rw [p.2.2.2]; exact mark_distance y (unit _ p.2.1) j k
  have az : sqd Q A = u := by
    unfold Q A; rw [a]; exact mark_distance z (unit _ q.1) j k
  have bz : sqd Q B = u := by
    unfold Q B; rw [b,q.2.2.2]; exact mark_distance w (unit _ q.2.1) j k
  let Z := minus (plus A B) P
  have za : sqd Z A = u := by
    dsimp [Z,minus,plus,sqd] at bx ⊢; grind
  have zb : sqd Z B = u := by
    dsimp [Z,minus,plus,sqd] at ax ⊢; grind
  rcases two_radii A B (p.other ne) P Q Z diff ⟨ax,bx⟩ ⟨az,bz⟩ ⟨za,zb⟩ with e|e
  · apply not_opposite visible p.1 p.2.1 ne
    rw [←p.2.2.2]; exact e
  · apply not_opposite visible p.1 q.2.1 ne
    rw [←b,←q.2.2.2]; exact e

variable {b : Bool}

theorem Repeat.isLong (complete : Complete R) (env : UnitEnvelope C O)
    (f : Frozen C O K F) (horiz : F.H=Secants.horizontal R b)
    (r : Repeat K j x y) (gap : Gap j F.mark) : long K x F.mark F.H=true := by
  have side := side_choice complete env f.same (f.h x r.1) r.2.1
  have strict := r.horizontal_long (f.units _ r.1) (f.units _ r.2.1) gap b
  rw [← horiz] at strict
  cases eq : long K x F.mark F.H
  · rw [eq] at side
    exact (Std.lt_irrefl (Std.lt_of_lt_of_le strict side)).elim
  · rfl

theorem Repeat.separate (complete : Complete R) (env : UnitEnvelope C O)
    (f : Frozen C O K F) (horiz : F.H=Secants.horizontal R b) (r : Repeat K j x y)
    (gap : Gap j F.mark) : long K x F.mark F.N ≠ long K y F.mark F.N := by
  intro eq
  exact r.other gap.ne (f.same_mark complete env r.1 r.2.1
    (Prod.ext ((r.isLong complete env f horiz gap).trans
      (r.symm.isLong complete env f horiz gap).symm) eq))

theorem bool_hit {i j k : Bool} (ne : i≠j) : k=i ∨ k=j := by
  cases i <;> cases j <;> cases k <;> grind

theorem Repeat.same_pair (complete : Complete R) (env : UnitEnvelope C O)
    (f : Frozen C O K F) (horiz : F.H=Secants.horizontal R b) (gap : Gap j F.mark)
    (r : Repeat K j x y) (q : Repeat K j z w)
    (eq : long K x F.mark F.N=long K z F.mark F.N) :
    markAt x F.mark=markAt z F.mark :=
  f.same_mark complete env r.1 q.1
    (Prod.ext ((r.isLong complete env f horiz gap).trans (q.isLong complete env f horiz gap).symm) eq)

theorem Repeat.coincide (complete : Complete R) (env : UnitEnvelope C O)
    (f : Frozen C O K F) (horiz : F.H=Secants.horizontal R b) (gap : Gap j F.mark)
    (visible : Faces K v) (r : Repeat K j x y) (q : Repeat K j z w) :
    markAt x j=markAt z j := by
  have a := r.separate complete env f horiz gap
  have c := q.separate complete env f horiz gap
  rcases bool_hit (k:=long K z F.mark F.N) a with l|l
  · have m := (bool_hit (k:=long K w F.mark F.N) a).resolve_left (fun e => c (l.trans e.symm))
    exact no_rectangle visible f.units r q gap.ne
      (r.same_pair complete env f horiz gap q l.symm)
      (r.symm.same_pair complete env f horiz gap q.symm m.symm)
  · have m := (bool_hit (k:=long K w F.mark F.N) a).resolve_right (fun e => c (l.trans e.symm))
    rw [r.2.2.2]
    exact no_rectangle visible f.units r.symm q gap.ne
      (r.symm.same_pair complete env f horiz gap q l.symm)
      (r.same_pair complete env f horiz gap q.symm m.symm)

theorem Repeat.disjoint (complete : Complete R) (env : UnitEnvelope C O)
    (f : Frozen C O K F) (horiz : F.H=Secants.horizontal R b) (gap : Gap j F.mark)
    (visible : Faces K v) (r : Repeat K j x y) (q : Repeat K j z w) : x=z ∨ x=w := by
  rcases bool_hit (k:=long K x F.mark F.N) (q.separate complete env f horiz gap) with l|l
  · exact .inl (determined gap.ne (r.coincide complete env f horiz gap visible q)
      (r.same_pair complete env f horiz gap q l))
  · exact .inr (determined gap.ne (r.coincide complete env f horiz gap visible q.symm)
      (r.same_pair complete env f horiz gap q.symm l))

def UniquePart (E L : List (State R)) (j : Nat) :=
  L ⊆ E ∧ L.Nodup ∧ E.length ≤ L.length+1 ∧ Distinct (fun x => x∈L) j

theorem unique_part (complete : Complete R) (env : UnitEnvelope C O)
    (f : Frozen C O (fun x => x∈E) F) (horiz : F.H=Secants.horizontal R b) (gap : Gap j F.mark)
    (visible : Faces (fun x => x∈E) v) (nd : E.Nodup) : ∃ L, UniquePart E L j := by
  classical
  by_cases rep : ∃ x y, Repeat (fun x => x∈E) j x y
  · obtain ⟨x,y,r⟩ := rep
    refine ⟨E.erase x,List.erase_subset,nd.erase x,?_,?_⟩
    · rw [List.length_erase_of_mem r.1];omega
    · intro z w a c eq
      obtain ⟨ne,mz⟩ := nd.mem_erase_iff.mp a
      obtain ⟨nw,mw⟩ := nd.mem_erase_iff.mp c
      exact Classical.byContradiction fun neq =>
        (r.disjoint complete env f horiz gap visible
          (show Repeat (fun x => x∈E) j z w from ⟨mz,mw,neq,eq⟩)).elim (Ne.symm ne) (Ne.symm nw)
  · exact ⟨E,fun _ m => m,nd,by omega,fun x y m n eq =>
      Classical.byContradiction fun d => rep ⟨x,y,m,n,d,eq⟩⟩

variable {L : List (State R)}

theorem UniquePart.four (u : UniquePart E L F.mark) (complete : Complete R)
    (env : UnitEnvelope C O) (f : Frozen C O (fun x => x∈E) F) (even : E.length % 2 = 0) :
    E.length ≤ 4 := by
  obtain ⟨sub,nd,len,dist⟩ := u
  have a := nodup_map (f:=signPair (fun x => x∈E) F) nd
    (fun x y m n eq => dist _ _ m n (f.same_mark complete env (sub m) (sub n) eq))
  have l := a.length_le_of_subset (l₂:=codes) (fun {c} _ => code_mem c)
  simp [codes] at l
  omega

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem UniquePart.second (u : UniquePart E L j) (len : 4≤E.length) (x : State R) :
    ∃ z∈E, markAt x j≠markAt z j := by
  obtain ⟨sub,nd,b,d⟩ := u
  obtain ⟨y,my,z,mz,ne⟩ := two_vertices nd (by omega)
  by_cases a : markAt x j=markAt y j
  · exact ⟨z,sub mz,fun e => ne (d y z my mz (a.symm.trans e))⟩
  · exact ⟨y,sub my,a⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem repeated (fail : ¬Distinct K j) : ∃ x y, Repeat K j x y := by
  apply Classical.byContradiction
  intro none
  exact fail fun x y m n eq => Classical.byContradiction fun ne => none ⟨x,y,m,n,ne,eq⟩

/-- For interior marks use both horizontal contacts. -/
def Both (C O : Pt R → Prop) (K : State R → Prop) (F : Frame R) :=
  ∀ b, ∃ G : Frame R, G.mark=F.mark ∧ G.N=F.N ∧ G.H=Secants.horizontal R b ∧ Frozen C O K G

theorem two_short (x y : State R) (k : Nat) (ux : norm2 x.2 = 1)
    (h : ∀ b, sqd (markAt y k) (site x k (Secants.horizontal R b)) ≤ 1) :
    markAt x k=markAt y k := by
  have a := h true
  have b := h false
  apply Classical.byContradiction
  intro ne
  have pos := positive_span ne
  dsimp [disp,minus,norm2,sqd,site,plus,spin,Secants.horizontal] at a b ux pos
  grind

theorem Repeat.matches (complete : Complete R) (env : UnitEnvelope C O)
    (f : Frozen C O K F) (extra : Both C O K F) (gap : Gap j F.mark)
    (r : Repeat K j x y) (mz : K z) (m : long K z F.mark F.N=long K x F.mark F.N) :
    markAt z F.mark=markAt x F.mark := by
  apply Classical.byContradiction
  intro ne
  apply ne
  apply two_short z x F.mark (f.units _ mz)
  intro b
  obtain ⟨G,g,n,h,w⟩ := extra b
  have gg : Gap j G.mark := by rw [g]; exact gap
  have side := side_choice complete env w.same (w.h z mz) r.1
  cases hlong : long K z G.mark G.H
  · rw [hlong,g,h] at side
    exact side
  · have nm : long K z G.mark G.N=long K x G.mark G.N := by rw [g,n]; exact m
    have yes := w.same_mark complete env mz r.1
      (Prod.ext (hlong.trans (r.isLong complete env w h gg).symm) nm)
    rw [g] at yes
    exact (ne yes).elim

theorem interior_limit (complete : Complete R) (env : UnitEnvelope C O)
    (f : Frozen C O (fun x => x∈E) F) (extra : Both C O (fun x => x∈E) F)
    (gap : Gap j F.mark) (r : Repeat (fun x => x∈E) j x y)
    (u : UniquePart E L F.mark) (even : HMod.hMod E.length 2=0) : E.length ≤ 2 := by
  let N := fun z => long (fun x => x∈E) z F.mark F.N
  obtain ⟨sub,nd,len,d⟩ := u
  have a : (L.map N).Nodup := by
    apply nodup_map nd
    intro z w mz mw eq
    apply d z w mz mw
    have sep : N x ≠ N y := by
      intro e
      exact r.symm.other gap.ne (r.matches complete env f extra gap r.2.1 e.symm)
    rcases bool_hit (k:=N z) sep with e|e
    · exact (r.matches complete env f extra gap (sub mz) e).trans
        (r.matches complete env f extra gap (sub mw) (eq.symm.trans e)).symm
    · exact (r.symm.matches complete env f extra gap (sub mz) e).trans
        (r.symm.matches complete env f extra gap (sub mw) (eq.symm.trans e)).symm
  have l := a.length_le_of_subset (l₂:=[true,false]) (by intro c _;cases c <;> simp)
  simp at l
  omega

def Double (E : List (State R)) (j : Nat) :=
  ∃ x y, Repeat (fun x => x∈E) j x y ∧ ∃ z∈E, markAt x j ≠ markAt z j

theorem branches (complete : Complete R) (env : UnitEnvelope C O) (unit : norm2 v=1)
    (f : Ready C O (fun x => x∈E) v F) (g : Ready C O (fun x => x∈E) v G)
    {b b' : Bool} (h : F.H=Secants.horizontal R b) (h' : G.H=Secants.horizontal R b')
    (vis : Faces (fun x => x∈E) v) (gap : Gap F.mark G.mark)
    (nd : E.Nodup) (even : HMod.hMod E.length 2=0) (live : ∃ x, x∈E) :
    E.length=2 ∨ E.length=4 ∧ (Double E F.mark ∨ Double E G.mark) := by
  obtain ⟨L,a⟩ := unique_part complete env g.toFrozen h' gap vis nd
  obtain ⟨M,c⟩ := unique_part complete env f.toFrozen h gap.symm vis nd
  have max := a.four complete env f.toFrozen even
  have pos : 0<E.length := List.length_pos_iff.mpr (by rintro eq; simp [eq] at live)
  by_cases small : E.length=2
  · exact .inl small
  refine .inr ⟨by omega,?_⟩
  by_cases i : Distinct (fun x => x∈E) F.mark
  · have ne := no_distinct complete env unit f g gap nd (by omega) i
    obtain ⟨x,y,r⟩ := repeated ne
    exact .inr ⟨x,y,r,c.second (by omega) x⟩
  · obtain ⟨x,y,r⟩ := repeated i
    exact .inl ⟨x,y,r,a.second (by omega) x⟩

theorem interior (complete : Complete R) (env : UnitEnvelope C O) (unit : norm2 v=1)
    (f : Ready C O (fun x => x∈E) v F) (g : Ready C O (fun x => x∈E) v G)
    {b b' : Bool} (h : F.H=Secants.horizontal R b) (h' : G.H=Secants.horizontal R b')
    (vis : Faces (fun x => x∈E) v) (gap : Gap F.mark G.mark)
    (nd : E.Nodup) (even : HMod.hMod E.length 2=0) (live : ∃ x, x∈E)
    (l : Both C O (fun x => x∈E) F) (r : Both C O (fun x => x∈E) G) :
    E.length=2 := by
  rcases branches complete env unit f g h h' vis gap nd even live with yes|⟨len,q⟩
  · exact yes
  rcases q with ⟨x,y,p,_⟩|⟨x,y,p,_⟩
  · obtain ⟨M,c⟩ := unique_part complete env f.toFrozen h gap.symm vis nd
    have := interior_limit complete env g.toFrozen r gap p c even
    omega
  · obtain ⟨M,c⟩ := unique_part complete env g.toFrozen h' gap vis nd
    have := interior_limit complete env f.toFrozen l gap.symm p c even
    omega



end Erdos188.Mixed.Count

-- EightMixedFinalShapes.lean
/-! Input shapes for the final local obstruction. -/
namespace Erdos188.Mixed.Last
open Coordinates Secants Fibers Pivot Link Width

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def Hit (C : Pt R → Prop) (r : R) (p : State R) (j : Nat) :=
  ∃ b e, C (site p j (normal r b e))

def ConnectedMarks (C : Pt R → Prop) (p q : State R) (T : List Nat) :=
  ∀ j∈T, PointLink C (markAt p j) (markAt q j)

def CorePair (C : Pt R → Prop) (r : R) (p q : State R) :=
  (¬Hit C r p 0 ∨ ¬Hit C r p 8) ∧
  (ConnectedMarks C p q [1,3,4,6] ∨ ConnectedMarks C p q [2,4,5,7])

def EndTags : List (List Nat) := [[0,2,5,8],[0,3,5,8],[0,3,6,8]]

structure EndFamily (C : Pt R → Prop) (r : R) (E : List (State R)) : Prop where
  touched : ∀ x∈E, Hit C r x 0 ∧ Hit C r x 8
  common : ∀ x∈E, ∀ y∈E, ConnectedMarks C x y [0,8]
  partners : ∀ T∈EndTags, ∀ x∈E, ∃ y∈E, y ≠ x ∧ ConnectedMarks C x y T
  size : E.length=2 ∨ E.length=4 ∧ (Count.Double E 0 ∨ Count.Double E 8)

structure Forbidden (C : Pt R → Prop) (r : R) (V : State R → Prop) : Prop where
  core : ∀ x y, V x → V y → norm2 x.2=1 → norm2 y.2=1 → AllNine C x → AllNine C y →
    x≠y → CorePair C r x y → False
  ends : ∀ E, E.Nodup → (∀ x∈E, V x ∧ norm2 x.2=1 ∧ AllNine C x) → EndFamily C r E → False

def LocalExclusion (C : Pt R → Prop) :=
  ∀ r : R, 0<r → r^2=3 → ∀ p : State R, norm2 p.2=1 →
    ∃ V, StateOpen V ∧ V p ∧ Forbidden C r V

end Erdos188.Mixed.Last

-- P188MixedLink.lean
/-! From a nonzero mixed scalar to one of two local forbidden shapes.
    Only charge-sheet data are used.  The mirror mask is stabilized
    by finitely many open restrictions, not by generic smoothness. -/
namespace Erdos188.Mixed.Last
open Erdos188.Mixed Erdos188.Mixed.Coordinates Erdos188.Mixed.Pivot Erdos188.Mixed.Link
open Erdos188.Mixed.Secants Erdos188.Mixed.Fibers Erdos188.Charge


variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {Z K D H S Y : State R → Prop} {C O : Pt R → Prop} {L : List (List Nat)} {p q : State R}
variable {U X : Type} {s : Scheme U X} {code : Nat → U} {μ : U → Bool}
open Width Erdos188.Incidence
variable {j i k : Nat} {r : R} {e b : Bool} {T : List Nat} {V : State R → Prop}
variable {cut : Tag → U → Prop} {c : Chart s R} {F G : Frame R} {E : List (State R)}

omit [IsStrictOrderedRing R] in
theorem lock_finite {A : Type} (u : Patch Z) (l : List A) (F : A → State R → Prop)
    (closed : ∀ a, ClosedSet (F a)) :
    ∃ v : Patch Z, Refines v u ∧ ∀ x y, Z x → v.dom x → Z y → v.dom y →
      ∀ a ∈ l, F a x ↔ F a y := by
  induction l generalizing u with
  | nil => exact ⟨u,fun _ x => x,fun _ _ _ _ _ _ _ e => False.elim (by contradiction)⟩
  | cons a l ih =>
    have good : ∃ v : Patch Z, Refines v u ∧ ∀ x y, Z x → v.dom x → Z y → v.dom y →
        (F a x ↔ F a y) := by
      by_cases all : Uniform u (F a)
      · exact ⟨u,fun _ x => x,fun _ _ s t z w => iff_of_true (all _ s t) (all _ z w)⟩
      have no : ∃ p, Z p ∧ u.dom p ∧ ¬ F a p := by
        apply Classical.byContradiction
        intro fail
        exact all (fun x z b => Classical.byContradiction (fun n => fail ⟨x,z,b,n⟩))
      obtain ⟨p,m,d,n⟩ := no
      let v : Patch Z := ⟨_,intersect_open u.op (complement_open (closed a)),p,m,d,n⟩
      exact ⟨v,fun _ h => h.1,fun _ _ _ t _ w => iff_of_false t.2 w.2⟩
    obtain ⟨w,s,k⟩ := good
    obtain ⟨v,t,b⟩ := ih w
    refine ⟨v,fun _ x => s _ (t _ x),?_⟩
    intro x y i j m n z h
    rcases List.mem_cons.mp h with rfl|e
    · exact k x y i (t _ j) m (t _ n)
    · exact b x y i j m n z e




/-- A surviving scalar coefficient forces the corresponding arm *somewhere*
    in every open support patch, with no regularity assumed of the charge. -/
theorem patch_arm (complete : Complete R) (cc : PointClosed C) {T : List Nat}
    {ν : (State R → Prop) → Bool}
    (dom : StateOpen D) (cl : ClosedIn D Z) (inside : ∀ x,Z x → D x)
    (on : ∀ x,Z x → Carrier C T x) (kill : KillsCuts D Z (Carrier C T) ν)
    (supp : ∀ x,Z x → SupportAt Z ν x) (u : Patch Z) :
    ∃ x S, Z x ∧ u.dom x ∧ UnitArm C x T S := by
  apply Classical.byContradiction
  intro bad
  have st : Stationary (Carrier C T) u.center := by
    intro B g bx l y by'
    apply Classical.byContradiction
    intro ne
    exact bad ⟨u.center,B,u.mem,u.inc,g,bx,⟨y,by',ne⟩,fun z w => (l z w).1,fun z w => (l z w).2⟩
  obtain ⟨p,q,x,_,ne,B,g,l,bp,bq⟩ :=
    linked_in_every_patch complete cl (carrier_closed cc _) on kill (supp _ u.mem) st
      (intersect_open dom u.op) ⟨inside _ u.mem,u.inc⟩ (fun _ h => h.1)
  exact bad ⟨p,B,x,(l p bp).1.2,g,bp,⟨q,bq,Ne.symm ne⟩,
    fun z w => (l z w).2.1,fun z w => (l z w).2.2⟩

def Still (C : Pt R → Prop) (r : R) (u : Patch Z) :=
  ∀ x, Z x → u.dom x → ∀ j<9, ∀ b e,
    C (site x j (normal r b e)) ↔ C (site u.center j (normal r b e))

theorem stabilized (cc : PointClosed C) (r : R) (u : Patch Z) :
    ∃ v : Patch Z, Refines v u ∧ Still C r v := by
  obtain ⟨v,m,d⟩ := lock_finite u (mirrors r) (fun a x => C (site x a.j a.N))
    (fun a f x l y => cc _ _ (site_lim l a.j a.N).1 (site_lim l a.j a.N).2 y)
  exact ⟨v,m,fun x a b j h n e => d x v.center a b v.mem v.inc
    ⟨j,normal r n e⟩ (mirrors_iff.mpr ⟨h,n,e,rfl⟩)⟩

omit [IsStrictOrderedRing R] in
theorem Still.hit (u : Patch Z) (h : Still C r u) (i : Nat) (hi : i<9)
    (x) (a : Z x) (m : u.dom x) : Hit C r x i ↔ Hit C r u.center i :=
  exists_congr fun b => exists_congr fun e => h x a m i hi b e

structure Study (c : Chart s R) (C O : Pt R → Prop) (cut : Tag → U → Prop) (code : Nat → U)
    (μ : U → Bool) : Prop where
  complete : Complete R
  sys : TestSpace s code
  cc : PointClosed C
  env : UnitEnvelope C O
  read : c.Recognizes C cut
  scalar : Bridge.Scalar s.Join cut .mixed μ

theorem Study.data (g : Study c C O cut code μ) (z : c.Z μ p) :
    norm2 p.2=1 ∧ AllNine C p := mesh_nine c g.complete g.sys g.cc g.read g.scalar z

theorem Study.free (g : Study c C O cut code μ) (rp : 0<r) (sq : r^2=3)
    (u : Patch (c.Z μ)) (mask : Still C r u)
    (missing : ¬Hit C r u.center 0 ∨ ¬Hit C r u.center 8)
    (t : T ∈ marks) :
    ∃ k, 2 ≤ k ∧ k ≤ 7 ∧ k∉T ∧ k-1∉T ∧
      Hit C r u.center k ∧ Hit C r u.center (k-1) := by
  obtain ⟨on,cuts⟩ := c.mixed_profiles g.complete g.sys g.cc g.read g.scalar
  obtain ⟨x,S,hx,w,arm⟩ := patch_arm g.complete g.cc c.dom (c.closed_support μ)
    (fun _ h => h.1) (on T t) (cuts T t) (fun _ => c.support) u
  have aux (o : Nat) (ex : (o=0 ∧ ¬Hit C r u.center 0) ∨ (o=2 ∧ ¬Hit C r u.center 8)) :
      ∃ k, 2 ≤ k ∧ k ≤ 7 ∧ k∉T ∧ k-1∉T ∧
        Hit C r u.center k ∧ Hit C r u.center (k-1) := by
    obtain ⟨j,hj,y,f,d⟩ := Anchor.unanchored g.complete g.env g.cc rp sq arm o true
    have right (a : o+j < 9) : Hit C r u.center (o+j) :=
      ⟨true,true,(mask x hx w _ a true true).mp y⟩
    have left (a : 0 < o+j) (small : o+j ≤ 9) : Hit C r u.center (o+j-1) := by
      refine ⟨false,true,(mask x hx w _ (by omega) false true).mp ?_⟩
      rw [← Anchor.slot_eq (o:=o) (j:=j) x r true (by simp [Anchor.Assigned]; omega)]
      exact y
    have bounds : 2≤o+j ∧ o+j≤7 := by
      rcases ex with ⟨rfl,z⟩ | ⟨rfl,z⟩
      · have e : 0+j≠0 := fun h => z (h ▸ right (by omega))
        have g : 0+j-1≠0 := fun h => z (h ▸ left (by omega) (by omega))
        omega
      · have e : 2+j≠8 := fun h => z (h ▸ right (by omega))
        have g : 2+j-1≠8 := fun h => z (h ▸ left (by omega) (by omega))
        omega
    exact ⟨o+j,bounds.1,bounds.2,f,d.resolve_left (by omega),right (by omega),
      left (by omega) (by omega)⟩
  exact missing.elim (fun h => aux 0 (.inl ⟨rfl,h⟩)) (fun h => aux 2 (.inr ⟨rfl,h⟩))

theorem Study.core (g : Study c C O cut code μ) (rp : 0<r) (sq : r^2=3)
    (u : Patch (c.Z μ)) (mask : Still C r u)
    (missing : ¬Hit C r u.center 0 ∨ ¬Hit C r u.center 8) :
    (Hit C r u.center 1 ∧ Hit C r u.center 6) ∨
    (Hit C r u.center 2 ∧ Hit C r u.center 7) := by
  obtain ⟨a,b,d,i,j,_,v⟩ := g.free rp sq u mask missing (T:=[1,4,6]) (by decide)
  obtain ⟨f,h,k,m,n,w,_⟩ := g.free rp sq u mask missing (T:=[2,4,7]) (by decide)
  obtain ⟨t,o,p,q,g,r,s⟩ := g.free rp sq u mask missing (T:=[0,3,5,8]) (by decide)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at i j m n q g
  have x : a-1=2 := by omega
  have y : f=6 := by omega
  rw [x] at v
  rw [y] at w
  rcases (show t=2 ∨ t=7 by omega) with rfl|rfl
  · exact .inl ⟨s,w⟩
  · exact .inr ⟨v,r⟩



/-- Horizontal and slant choices, and rigidity for both horizontal
    choices on a common open neighborhood. -/
def jig (sq : r^2=3) (j : Nat) (h b e : Bool) : Frame R :=
  ⟨j,Secants.horizontal R h,normal r b e,by cases h <;> dsimp [Secants.horizontal,norm2] <;> grind,
    by cases h <;> dsimp [Secants.horizontal] <;> grind, rfl,
    (normal_data sq b e).1,(normal_data sq b e).2⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem horizontal_live (on : AllNine C p) (m : j<9)
    (l : b=true → 0<j) (h : b=false → j<8) :
    C (site p j (Secants.horizontal R b)) := by
  cases b
  · have c := h rfl
    have eq : site p j (Secants.horizontal R false) = markAt p (j+1) := by
      apply Prod.ext <;> dsimp [site,plus,markAt,window,spin,Secants.horizontal] <;>
        rw [Erdos188.OrderFacts.rule_natCast_succ] <;> grind
    rw [eq]
    exact on _ (by omega)
  · have c := l rfl
    have eq : site p j (Secants.horizontal R true) = markAt p (j-1) := by
      cases j with
      | zero => omega
      | succ j =>
        apply Prod.ext <;> dsimp [site,plus,markAt,window,spin,Secants.horizontal] <;>
          rw [Erdos188.OrderFacts.rule_natCast_succ] <;> grind
    rw [eq]
    exact on _ (by omega)

structure Guarded (C O : Pt R → Prop) (Z V : State R → Prop) (v : Pt R)
    (F : Frame R) : Prop where
  contact : Contacts C (fun x => Z x ∧ V x) F
  horiz : ∃ b, F.H=Secants.horizontal R b
  hold : ∀ K, (∀ x,K x → Z x ∧ V x) →
      (∀ x y,K x → K y → PointLink C (markAt x F.mark) (markAt y F.mark)) →
        Ready C O K v F ∧ (0<F.mark → F.mark<8 → Count.Both C O K F)

theorem Study.guard (g : Study c C O cut code μ) (sq : r^2=3)
    (u : Patch (c.Z μ)) (mask : Still C r u) (m : j<9)
    (hit : Hit C r u.center j) :
    ∃ F : Frame R, F.mark=j ∧ ∃ V, StateOpen V ∧ V u.center ∧
      Guarded C O (c.Z μ) V u.center.2 F := by
  obtain ⟨b,e,n⟩ := hit
  let h := decide (j=8)
  let F := jig sq j h b e
  let G := fun t => jig sq j t b e
  have y := (g.data u.mem).1
  obtain ⟨s,a,f⟩ := two_normal_rigidity g.complete y (G true)
  obtain ⟨t,z,w⟩ := two_normal_rigidity g.complete y (G false)
  obtain ⟨A,op,v,con⟩ := control g.complete u.center F
  let V := fun x => u.dom x ∧ A x ∧ Close s u.center x ∧ Close t u.center x
  have live (x) (k : c.Z μ x ∧ V x) : C (site x j (normal r b e)) :=
    (mask x k.1 k.2.1 j m b e).mpr n
  have low : h=true → 0<j := by simp [h]; omega
  have high : h=false → j<8 := by simp [h]; omega
  refine ⟨F,rfl,V,intersect_open u.op (intersect_open op
    (intersect_open (close_open _ _) (close_open _ _))),⟨u.inc,v,Close.self _ a,Close.self _ z⟩,
    ⟨fun x k => horizontal_live (g.data k.1).2 m low high,live⟩,⟨h,rfl⟩,?_⟩
  intro K sub same
  have both (d : Bool) (l : d=true → 0<j) (r : d=false → j<8) : Frozen C O K (G d) := by
    refine ⟨fun _ k => (g.data (sub _ k).1).1,
      fun _ k => horizontal_live (g.data (sub _ k).1).2 m l r,fun _ k => live _ (sub _ k),
      fun x y i j _ o => (same _ _ i j).side g.env o,?_⟩
    intro x y i j
    cases d
    · exact w x y (sub _ i).2.2.2.2 (sub _ j).2.2.2.2
    · exact f x y (sub _ i).2.2.2.1 (sub _ j).2.2.2.1
  have angle : 4*(dot F.H F.N)^2=1 := by
    change 4*(dot (Secants.horizontal R h) (normal r b e))^2=1
    generalize h=d
    cases d <;> cases b <;> dsimp [dot,normal,Secants.horizontal] <;> grind
  exact ⟨con.ready (fun _ k => (sub _ k).2.2.1) (both h low high) angle,
    fun i j d => ⟨G d,rfl,rfl,rfl,both d (fun _ => i) (fun _ => j)⟩⟩



structure Cluster (C : Pt R → Prop) (K : State R → Prop) (L : List (List Nat))
    (i j : Nat) (E : List (State R)) : Prop where
  family : Family C K L E
  partners : ∀ T∈L, ∀ x∈E, ∃ y∈E,y≠x ∧ ConnectedMarks C x y T
  alt : E.length=2 ∨ E.length=4 ∧ (Count.Double E i ∨ Count.Double E j)
  int : 0<i → i<8 → 0<j → j<8 → E.length=2

theorem Study.family (g : Study c C O cut code μ) (sq : r^2=3)
    (u : Patch (c.Z μ)) (mask : Still C r u)
    (ih : i<9) (jh : j<9)
    (fi : Hit C r u.center i) (fj : Hit C r u.center j) (gap : Count.Gap i j)
    (live : ∃ T,T ∈ L) (sub : ∀ T∈L,T∈marks) (left : Shared L i) (right : Shared L j) :
    ∃ E, Cluster C (fun x => c.Z μ x ∧ u.dom x) L i j E := by
  obtain ⟨F,f,A,a,b,h⟩ := g.guard sq u mask ih fi
  obtain ⟨G,z,B,d,e,w⟩ := g.guard sq u mask jh fj
  let v := u.center.2
  have norm : norm2 v=1 := (g.data u.mem).1
  let V := fun x => u.dom x ∧ Count.Facing v x ∧ A x ∧ B x
  have op : StateOpen V := intersect_open u.op (intersect_open (Count.face_patch _) (intersect_open a d))
  have m : V u.center := ⟨u.inc,by change 0<dot v v; dsimp [dot,norm2] at *; grind,b,e⟩
  have fm : Shared L F.mark := f.symm ▸ left
  have gm : Shared L G.mark := z.symm ▸ right
  have fg : Count.Gap F.mark G.mark := by rw [f,z]; exact gap
  have t : Contacts C (fun x => c.Z μ x ∧ V x) F :=
    ⟨fun x y => h.contact.h x ⟨y.1,y.2.2.2.1⟩,fun x y => h.contact.n x ⟨y.1,y.2.2.2.1⟩⟩
  have l : Contacts C (fun x => c.Z μ x ∧ V x) G :=
    ⟨fun x y => w.contact.h x ⟨y.1,y.2.2.2.2⟩,fun x y => w.contact.n x ⟨y.1,y.2.2.2.2⟩⟩
  obtain ⟨M,y⟩ := mixed_family c g.complete g.sys g.cc g.env g.read g.scalar
    u.mem op m live sub fm gm fg.ne t l
  have ma x k := y.inside x k
  let K := fun x => x∈M
  obtain ⟨R₁,R₂⟩ := h.hold K (fun x i => ⟨(ma x i).1,(ma x i).2.2.2.1⟩) (y.fixed _ fm)
  obtain ⟨S₁,S₂⟩ := w.hold K (fun x i => ⟨(ma x i).1,(ma x i).2.2.2.2⟩) (y.fixed _ gm)
  have face : Count.Faces K v := fun x i => (ma x i).2.2.1
  obtain ⟨_,hf⟩ := h.horiz
  obtain ⟨_,hg⟩ := w.horiz
  refine ⟨M,⟨y.nodup,y.small,fun x i => ⟨(ma x i).1,(ma x i).2.1⟩,y.live,y.fixed,y.classes⟩,?_,?_,?_⟩
  · intro T t x i
    obtain ⟨z,b,c,d⟩ := y.partner T t x i
    exact ⟨z,b,c,fun _ j => linked_focus d j⟩
  · rw [← f,← z]
    exact Count.branches g.complete g.env norm R₁ S₁ hf hg face fg y.nodup y.even y.live
  · intro li ri lj rj
    exact Count.interior g.complete g.env norm R₁ S₁ hf hg face fg y.nodup y.even y.live
      (R₂ (by rw [f]; exact li) (by rw [f]; exact ri))
      (S₂ (by rw [z]; exact lj) (by rw [z]; exact rj))




omit [IsStrictOrderedRing R] in
theorem Cluster.joined {A B : List Nat} (h : Cluster C K [A,B] i j E) (size : E.length=2) :
    ∃ x y, x∈E ∧ y∈E ∧ x≠y ∧ ConnectedMarks C x y A ∧ ConnectedMarks C x y B := by
  obtain ⟨x,m⟩ := h.family.live
  obtain ⟨y,d,b,k⟩ := h.partners A (.head _) x m
  obtain ⟨z,e,v,w⟩ := h.partners B (.tail _ (.head _)) x m
  have eq : y=z := by
    rcases E with _|⟨a,_|⟨b',l⟩⟩
    · contradiction
    · simp at size
    · have u : l=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at size; omega)
      subst l
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m d e
      grind
  exact ⟨x,y,m,d,Ne.symm b,k,eq.symm ▸ w⟩

theorem Study.eliminate (g : Study c C O cut code μ) (localize : LocalExclusion C)
    (p) (start : c.Z μ p) : False := by
  obtain ⟨s⟩ := root_exists g.complete
  let r := s.root 3
  have rp : 0<r := s.positive 3 (by grind)
  have sq : r^2=3 := s.square 3 (by grind)
  obtain ⟨V,op,m,ban⟩ := localize r rp sq p (g.data start).1
  obtain ⟨u,h,mask⟩ := stabilized g.cc r (show Patch (c.Z μ) from ⟨V,op,p,start,m⟩)
  let K := fun x => c.Z μ x ∧ u.dom x
  have data x (a : K x) : V x ∧ norm2 x.2=1 ∧ AllNine C x := ⟨h x a.2,g.data a.1⟩
  by_cases yes : Hit C r u.center 0 ∧ Hit C r u.center 8
  · obtain ⟨E,k⟩ := g.family (L:=EndTags) sq u mask (by decide) (by decide)
      yes.1 yes.2 (Or.inl (by decide)) ⟨_,.head _⟩
      (by intro T e; simp [EndTags] at e; rcases e with rfl|rfl|rfl <;> decide)
      (by intro T e; simp [EndTags] at e; rcases e with rfl|rfl|rfl <;> decide)
      (by intro T e; simp [EndTags] at e; rcases e with rfl|rfl|rfl <;> decide)
    have a x d : K x := k.family.inside x d
    apply ban.ends E k.family.nodup (fun x d => data x (a x d))
    refine ⟨?_,?_,k.partners,k.alt⟩
    · exact fun x d =>
        ⟨(mask.hit u 0 (by decide) x (a x d).1 (a x d).2).mpr yes.1,
         (mask.hit u 8 (by decide) x (a x d).1 (a x d).2).mpr yes.2⟩
    · intro x i y j b g
      exact k.family.fixed b (by
        intro T e
        simp [EndTags] at e
        rcases e with rfl|rfl|rfl <;> simp at g ⊢ <;> grind) x y i j
  have miss : ¬ Hit C r u.center 0 ∨ ¬ Hit C r u.center 8 := by
    by_cases f : Hit C r u.center 0
    · exact .inr fun n => yes ⟨f,n⟩
    · exact .inl f
  have bad (x y) (zx : K x) (zy : K y) (ne : x≠y)
      (joins : ConnectedMarks C x y [1,3,4,6] ∨ ConnectedMarks C x y [2,4,5,7]) :
      False := by
    obtain ⟨a,b,d⟩ := data x zx
    obtain ⟨v,w,t⟩ := data y zy
    apply ban.core x y a v b w d t ne
    exact ⟨miss.imp (mt (mask.hit u 0 (by decide) x zx.1 zx.2).mp)
      (mt (mask.hit u 8 (by decide) x zx.1 zx.2).mp),joins⟩
  rcases g.core rp sq u mask miss with ⟨b,d⟩|⟨b,d⟩
  · obtain ⟨E,k⟩ := g.family (L:=[[1,3,6],[1,4,6]]) sq u mask (by decide) (by decide)
      b d (Or.inl (by decide)) ⟨_,.head _⟩
      (by intro T e; simp at e; rcases e with rfl|rfl <;> decide)
      (by intro T e; simp at e; rcases e with rfl|rfl <;> decide)
      (by intro T e; simp at e; rcases e with rfl|rfl <;> decide)
    obtain ⟨x,y,i,j,n,a,f⟩ := k.joined (k.int (by decide) (by decide) (by decide) (by decide))
    apply bad _ _ (k.family.inside x i) (k.family.inside y j) n
    left
    intro l t
    simp at t
    rcases t with rfl|rfl|rfl|rfl <;> first | exact a _ (by decide) | exact f _ (by decide)
  · obtain ⟨E,k⟩ := g.family (L:=[[2,4,7],[2,5,7]]) sq u mask (by decide) (by decide)
      b d (Or.inl (by decide)) ⟨_,.head _⟩
      (by intro T e; simp at e; rcases e with rfl|rfl <;> decide)
      (by intro T e; simp at e; rcases e with rfl|rfl <;> decide)
      (by intro T e; simp at e; rcases e with rfl|rfl <;> decide)
    obtain ⟨x,y,i,j,n,a,f⟩ := k.joined (k.int (by decide) (by decide) (by decide) (by decide))
    apply bad _ _ (k.family.inside x i) (k.family.inside y j) n
    right
    intro l t
    simp at t
    rcases t with rfl|rfl|rfl|rfl <;> first | exact a _ (by decide) | exact f _ (by decide)

theorem no_mixed_sheet (c : Chart s R) (complete : Complete R) (sys : TestSpace s code)
    (env : UnitEnvelope C O) (cc : PointClosed C) (recognize : c.Recognizes C cut)
    (scalar : Bridge.Scalar s.Join cut .mixed μ) (localize : LocalExclusion C)
    (p) (start : c.Z μ p) : False :=
  Study.eliminate ⟨complete,sys,cc,env,recognize,scalar⟩ localize p start



end Erdos188.Mixed.Last
