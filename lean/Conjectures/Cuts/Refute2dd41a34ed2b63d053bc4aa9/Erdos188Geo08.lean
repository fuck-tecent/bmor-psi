import Conjectures.Cuts.Refute2dd41a34ed2b63d053bc4aa9.Erdos188Geo07

-- UnitPairSigns.lean
/-! Common weak distance sign on two connected projected sets.
No compactness, rectifiability or nontriviality assumptions are needed.
All inequalities are for genuine unit distances. -/
namespace Erdos188
namespace UnitPairSigns
open Mixed Mixed.Coordinates

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {A B : State R → Prop} {C O : Pt R → Prop}
  {p q x y a b : State R} {c : Pt R}

def Continuous (f : State R → Pt R) :=
  ∀ u p, StateLim u p → Lim (fun n => (f (u n)).1) (f p).1 ∧ Lim (fun n => (f (u n)).2) (f p).2

variable {f g : State R → Pt R}

theorem intermediate (j : Joined A) (cf : Continuous f) (c : Pt R) {t : R}
    (m : A p) (n : A q) (l : sqd (f p) c < t) (h : t < sqd (f q) c) :
    ∃ z, A z ∧ sqd (f z) c = t := by
  let L := fun z => sqd (f z) c < t
  let H := fun z => t < sqd (f z) c
  have lo : StateOpen L := by
    intro z e u k
    obtain ⟨a,b⟩ := cf u z k
    exact (point_continuity c (Y:=fun i => f (u i)) a b).below _ e
  have hi : StateOpen H := by
    intro z e u k
    obtain ⟨a,b⟩ := cf u z k
    exact (point_continuity c (Y:=fun i => f (u i)) a b).above _ e
  apply Classical.byContradiction
  intro no
  have cover (z) (u : A z) : L z ∨ H z := by
    have h : sqd (f z) c ≠ t := fun r => no ⟨z,u,r⟩
    unfold L H
    grind
  exact j L H lo hi cover (fun _ _ a b => Std.lt_irrefl (Std.lt_trans a b)) p q m n l h

theorem straddle (complete : Complete R) (env : UnitEnvelope C O)
    (j : Joined A) (cf : Continuous f) (ca : ∀ p, A p → C (f p))
    (m : A p) (n : A q) (cc : C c)
    (l : sqd (f p) c < 1) (h : 1 < sqd (f q) c) : False := by
  obtain ⟨Y,w,k⟩ := open_approx (basicScale complete) (env.dense _ cc)
  rw [sqd_symm] at l h
  obtain ⟨i,u,v⟩ := (((k.dist _).lim.below _ l).both ((k.dist _).lim.above _ h)).pick
  rw [sqd_symm] at u v
  obtain ⟨z,hz,e⟩ := intermediate j cf _ m n u v
  exact env.excludes _ _ (ca _ hz) (w i) e

theorem diameter (complete : Complete R) (env : UnitEnvelope C O)
    (j : Joined A) (cf : Continuous f) (ca : ∀ p, A p → C (f p))
    (m : A p) (n : A q) : sqd (f p) (f q) ≤ 1 := by
  apply Classical.byContradiction
  intro no
  apply straddle complete env j cf ca n m (ca q n) (by unfold sqd;grind)
  grind

theorem crossed (complete : Complete R) (env : UnitEnvelope C O)
    (j : Joined A) (k : Joined B) (cf : Continuous f) (cg : Continuous g)
    (ca : ∀ p, A p → C (f p)) (cb : ∀ q, B q → C (g q))
    (ax : A x) (ay : A y) (ba : B a) (bb : B b)
    (l : sqd (f x) (g a) < 1) (h : 1 < sqd (f y) (g b)) :
    sqd (f x) (g b) = 1 := by
  rcases Std.lt_trichotomy (sqd (f x) (g b)) 1 with r|r|r
  · exact (straddle complete env j cf ca ax ay (cb _ bb) r h).elim
  · exact r
  · rw [sqd_symm] at l r
    exact (straddle complete env k cg cb ba bb (ca _ ax) l r).elim

theorem impossible (complete : Complete R) (env : UnitEnvelope C O)
    (j : Joined A) (k : Joined B) (cf : Continuous f) (cg : Continuous g)
    (ca : ∀ p, A p → C (f p)) (cb : ∀ q, B q → C (g q))
    (ax : A x) (ay : A y) (ba : B a) (bb : B b)
    (l : sqd (f x) (g a) < 1) (h : 1 < sqd (f y) (g b)) : False := by
  have r : sqd (f y) (g a) = 1 := by
    rw [sqd_symm] at l h ⊢
    exact crossed complete env k j cg cf cb ca ba bb ax ay l h
  let t := (sqd (f x) (g a)+1)/2
  have lt : sqd (f x) (g a) < t := by unfold t; grind
  obtain ⟨z,az,e⟩ := intermediate j cf (g a) ax ay lt (by unfold t; grind)
  have low : sqd (f z) (g a) < 1 := by unfold t at e; grind
  have xz : f x ≠ f z := by intro eq; rw [eq,e] at lt; exact Std.lt_irrefl lt
  have cross (w) (bw : B w) (s : 1 < sqd (g w) (f y)) :
      sqd (g w) (f x)=1 ∧ sqd (g w) (f z)=1 := by
    rw [sqd_symm] at s
    rw [sqd_symm (g w) (f x),sqd_symm (g w) (f z)]
    exact ⟨crossed complete env j k cf cg ca cb ax ay ba bw l s,
      crossed complete env j k cf cg ca cb az ay ba bw low s⟩
  rw [sqd_symm] at h r
  obtain ⟨u,bu,d⟩ := intermediate k cg (f y) (t:=(1+sqd (g b) (f y))/2)
    ba bb (by grind) (by grind)
  obtain ⟨v,bv,i⟩ := intermediate k cg (f y) (t:=(1+sqd (g u) (f y))/2)
    ba bu (by grind) (by grind)
  have bu' : g b ≠ g u := by intro eq;rw [eq] at h d; grind
  have bv' : g b ≠ g v := by intro eq;rw [eq] at h d; grind
  have uv' : g u ≠ g v := by intro eq;rw [eq] at d i; grind
  exact circle_count 1 _ _ xz _ _ _ bu' bv' uv' (cross _ bb h)
    (cross _ bu (by grind)) (cross _ bv (by grind))

theorem weak (complete : Complete R) (env : UnitEnvelope C O)
    (j : Joined A) (k : Joined B) (f g : State R → Pt R)
    (cf : Continuous f) (cg : Continuous g)
    (ca : ∀ p, A p → C (f p)) (cb : ∀ q, B q → C (g q)) :
    (∀ p, A p → ∀ q, B q → sqd (f p) (g q) ≤ 1) ∨
    (∀ p, A p → ∀ q, B q → 1 ≤ sqd (f p) (g q)) := by
  by_cases short : ∃ x, A x ∧ ∃ a, B a ∧ sqd (f x) (g a) < 1
  · obtain ⟨x,ax,a,ba,l⟩ := short
    left
    intro y ay b bb
    have n := impossible complete env j k cf cg ca cb ax ay ba bb l
    grind
  right
  intro p m q n
  have h : ¬sqd (f p) (g q) < 1 := fun z => short ⟨p,m,q,n,z⟩
  grind

end UnitPairSigns
end Erdos188

-- EightMixedProbes.lean
namespace Erdos188.Mixed.Last
open Coordinates Secants Fibers Pivot Link Width

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C O : Pt R → Prop} {K V : State R → Prop} {T : List Nat}
variable {p q x y z w : State R} {a d N v : Pt R} {j k m n : Nat} {r : R} {b e s up : Bool}

/-- The Bool sign describes a vertical displacement, independently of
    the side of the progression. -/
def Shot (C : Pt R → Prop) (p : State R) (r : R) (j : Nat) (b e s : Bool) :=
  ∃ z, PointLink C (markAt p j) z ∧ onSide (sqd z (site p j (normal r b e))) 1 (e == s)

def Ray (C : Pt R → Prop) (p : State R) (r : R) (j : Nat) (s : Bool) :=
  ∀ b e, Shot C p r j b e s

def aim (i m : Nat) (up : Bool) := !(decide (i<m) == up)

def Clear (C : Pt R → Prop) (p : State R) (r : R) (i m : Nat) (b e up : Bool) :=
  i=m ∨ Shot C p r i b e (aim i m up)

def Evicted (C : Pt R → Prop) (p : State R) (r : R) (e up : Bool) (m n j : Nat) :=
  ¬ C (site p j (normal r false e)) ∨
    Clear C p r j m false e up ∨ Clear C p r (j+1) n true e up

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem anchor_eq (u : norm2 p.2=1) (j : Nat) :
    normalPoint p (markAt p j) = anchor R j := by
  rw [mark_normal,normal_start u]
  dsimp [markAt,window,start,anchor]
  apply Prod.ext <;> dsimp <;> grind

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem site_eq (u : norm2 p.2=1) (i : Nat) (N : Pt R) :
    normalPoint p (site p i N) = plus (anchor R i) (2*N.1,2*N.2) := by
  have a := anchor_eq u i
  have w : normalPoint p (site p i N) = plus (normalPoint p (markAt p i))
      (2*norm2 p.2*N.1,2*norm2 p.2*N.2) := by
    apply Prod.ext <;> dsimp [normalPoint,site,spin,plus,rotate,norm2] <;> grind
  rw [w,a,u]
  apply Prod.ext <;> dsimp [plus] <;> grind

def Incident (i j : Nat) (b : Bool) := if b then i=j+1 else i=j

theorem slot_normal (u : norm2 p.2=1) (r : R) (e : Bool) (h : Incident k j b) :
    normalPoint p (site p k (normal r b e)) = slot r e j := by
  rw [site_eq u]
  cases b
  · change k=j at h
    subst k
    cases e <;> apply Prod.ext <;> dsimp [plus,normal,slot,anchor] <;> grind
  · change k=j+1 at h
    subst k
    cases e <;> apply Prod.ext <;> dsimp [plus,normal,slot,anchor] <;>
      try rw [Erdos188.OrderFacts.rule_natCast_succ]
    all_goals grind

def mini (C O : Pt R → Prop) (p : State R) (s : Root R) : Scene R where
  C := imageOf (normalPoint p) C
  O := imageOf (normalPoint p) O
  K := fun j z => z=anchor R j
  track := fun _ j _ => anchor R j
  root := s

theorem mini_covered (complete : Complete R) (env : UnitEnvelope C O) (u : norm2 p.2=1)
    (full : AllNine C p) (s : Root R) : GeometricCover (mini C O p s) := by
  have cov := normal_envelope complete env u
  have all (i) (hi : i<9) : imageOf (normalPoint p) C (anchor R i) :=
    ⟨markAt p i,full i hi,anchor_eq u i⟩
  refine ⟨fun _ _ => rfl,?_,fun i hi => cov.dense _ (all i hi),cov.excludes,?_,cov.cover⟩
  · intro i hi z h
    change z=anchor R i at h
    rw [h]; exact all i hi
  · intro i _ z x y _ hx hy a b
    change x=anchor R i at hx
    change y=anchor R i at hy
    rw [hx] at a
    rw [hy] at b
    exact Std.lt_irrefl (Std.lt_trans a b)

theorem normalize_inside (u : norm2 p.2=1) {z : Pt R}
    (m : imageOf (normalPoint p) C z) : C (unnormal p z) := by
  obtain ⟨a,c,rfl⟩ := m
  have h : unnormal p (normalPoint p a) = a := by
    unfold unnormal normalPoint
    rw [decode_encode u]
    apply Prod.ext <;> dsimp <;> grind
  rw [h]; exact c

theorem outside_image (cc : PointClosed C) (u : norm2 p.2=1) {z : Pt R}
    {Y : Nat → Pt R} (l : Mask.Near Y (normalPoint p z)) (bad : ¬ C z) :
    Tail fun i => ¬ imageOf (normalPoint p) C (Y i) := by
  have q : Mask.Near (fun i => unnormal p (Y i)) (unnormal p (normalPoint p z)) :=
    ⟨(Lim.const _).add ((((Lim.const _).mul l.fst).sub ((Lim.const _).mul l.snd)).mul (Lim.const _)),
      (Lim.const _).add ((((Lim.const _).mul l.snd).add ((Lim.const _).mul l.fst)).mul (Lim.const _))⟩
  have a : unnormal p (normalPoint p z) = z := by
    unfold unnormal normalPoint
    rw [decode_encode u]
    apply Prod.ext <;> dsimp <;> grind
  rw [a] at q
  exact (Anchor.lim_outside cc q bad).map fun _ outside hit => outside (normalize_inside u hit)

theorem opposed (complete : Complete R) (env : UnitEnvelope C O)
    (u : norm2 p.2=1) (a z : Pt R) (link : PointLink C a z)
    {y : Pt R} {sg : Bool} (f : onSide (sqd y (normalPoint p a)) 4 sg)
    (g : onSide (sqd y (normalPoint p z)) 4 (!sg)) :
    ¬imageOf (normalPoint p) C y := by
  rintro ⟨w,hit,rfl⟩
  rw [sqd_symm,normal_dist u] at f g
  cases sg
  · apply link.symm.no_straddle complete env hit <;> dsimp [onSide] at f g <;> grind
  · apply link.no_straddle complete env hit <;> dsimp [onSide] at f g <;> grind

variable {Y : Nat → Pt R} {t : Scale R} {B : Pt R}

theorem shot_deletes (complete : Complete R) (env : UnitEnvelope C O) (u : norm2 p.2=1)
    (addr : Incident k j b) (shot : Shot C p r k b e (aim k m up))
    (motion : PointJet t Y (slot r e j) B)
    (first : Tail fun i => onSide (sqd (Y i) (anchor R k)) 4 (e == (decide (k<m) == up))) :
    Tail fun i => ¬imageOf (normalPoint p) C (Y i) := by
  obtain ⟨z,link,g⟩ := shot
  have next : onSide (sqd (slot r e j) (normalPoint p z)) 4 (!(e == (decide (k<m) == up))) := by
    rw [← slot_normal u _ _ addr,sqd_symm,normal_dist u]
    have eq : (!(e == (decide (k<m) == up))) = (e == aim k m up) := by
      unfold aim;cases e <;> cases up <;> cases decide (k<m) <;> rfl
    rw [eq]
    cases hs : e == aim k m up <;> rw [hs] at g <;> dsimp [onSide] at g ⊢ <;> grind
  apply (first.both (motion.near _ _ next)).map
  intro n h
  exact opposed complete env u _ z link (by rw [anchor_eq u]; exact h.1) h.2

theorem clear_deletes (complete : Complete R) (env : UnitEnvelope C O) (u : norm2 p.2=1)
    (addr : Incident k j b) (clear : Clear C p r k m b e up)
    (motion : PointJet t Y (slot r e j) B)
    (pin : k=m → Tail fun i => ∃ z, imageOf (normalPoint p) O z ∧ sqd (Y i) z=4)
    (first : k≠m → Tail fun i => onSide (sqd (Y i) (anchor R k)) 4 (e == (decide (k<m) == up))) :
    Tail fun i => ¬imageOf (normalPoint p) C (Y i) := by
  by_cases eq : k=m
  · apply (pin eq).map
    rintro i ⟨z,hz,h⟩ hit
    exact (normal_envelope complete env u).excludes _ _ hit hz h
  · exact shot_deletes complete env u addr (clear.resolve_left eq) motion (first eq)

theorem probe_impossible (complete : Complete R) (env : UnitEnvelope C O) (cc : PointClosed C)
    (u : norm2 p.2=1) (full : AllNine C p) (rp : 0<r) (sq : r^2=3) (o : Nat)
    (hm : m<9) (hn : n<9) (all : ∀ j, j<8 → Evicted C p r e up m n (o+j)) : False := by
  let t := basicScale complete
  obtain ⟨s⟩ := root_exists complete
  obtain ⟨W,win,motion,pins⟩ := make_test (mini_covered complete env u full s) t m hm n hn up e
  have rs : (mini C O p s).r = r := Mask.root_unique s rp sq
  rw [rs] at motion
  have out : Tail fun i => ∀ j, j<8 → ¬imageOf (normalPoint p) C (W i (o+j)) := by
    apply tail_all 8 (P:=fun j i => ¬imageOf (normalPoint p) C (W i (o+j)))
    intro j hj
    let l := o+j
    have mv := motion l
    rcases all j hj with outside|cl|cl
    · apply outside_image cc u _ outside
      rw [slot_normal u _ _ (show Incident l l false from rfl)]
      exact ⟨mv.fst.lim,mv.snd.lim⟩
    · exact clear_deletes complete env u (show Incident l l false from rfl) cl mv
        (fun a => pins l (.inl a)) (compare_root _ _ _ _ _ rp (left_rate _ _ _ _ _ _ sq mv))
    · exact clear_deletes complete env u (show Incident (l+1) l true from rfl) cl mv
        (fun a => pins l (.inr a)) (compare_root _ _ _ _ _ rp (right_rate _ _ _ _ _ _ sq mv))
  obtain ⟨i,⟨a,v,nv,w⟩,outside⟩ := (win.both out).pick
  obtain ⟨j,hj,hit⟩ := (normal_envelope complete env u).cover (window a v o) v nv
  apply outside j hj
  rw [w]
  have h : window a v (o+j)=window (window a v o) v j := by
    apply Prod.ext <;> dsimp [window] <;> rw [Erdos188.OrderFacts.rule_natCast_add] <;> grind
  rw [h]; exact hit

omit [IsStrictOrderedRing R] in
theorem Ray.clear (h : Ray C p r j s) (eq : aim j m up=s) :
    Clear C p r j m b e up := .inr (eq.symm ▸ h b e)

theorem rays_conflict (complete : Complete R) (env : UnitEnvelope C O)
    (hit : Hit C r p j) (yes : Ray C p r j true) (no : Ray C p r j false) : False := by
  obtain ⟨b,e,h⟩ := hit
  obtain ⟨a,la,ha⟩ := yes b e
  obtain ⟨w,lw,hw⟩ := no b e
  cases e
  · exact (lw.symm.trans la).no_straddle complete env h hw ha
  · exact (la.symm.trans lw).no_straddle complete env h ha hw

theorem rootRowA (complete : Complete R) (env : UnitEnvelope C O) (cc : PointClosed C)
    (u : norm2 p.2=1) (full : AllNine C p) (rp : 0<r) (sq : r^2=3)
    (extra : Shot C p r 0 false e s) (a : Ray C p r 2 s) (b : Ray C p r 3 s)
    (c : Ray C p r 5 s) : False := by
  apply probe_impossible complete env cc u full rp sq 0 (e:=e) (up:=!s) (m:=6) (n:=8)
    (by decide) (by decide)
  intro j hj
  have h : j=0∨j=1∨j=2∨j=3∨j=4∨j=5∨j=6∨j=7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [Nat.zero_add]
  · exact .inr (.inl (.inr (by cases s <;> exact extra)))
  · exact .inr (.inr (a.clear (by cases s <;> rfl)))
  · exact .inr (.inl (a.clear (by cases s <;> rfl)))
  · exact .inr (.inl (b.clear (by cases s <;> rfl)))
  · exact .inr (.inr (c.clear (by cases s <;> rfl)))
  · exact .inr (.inl (c.clear (by cases s <;> rfl)))
  · exact .inr (.inl (.inl rfl))
  · exact .inr (.inr (.inl rfl))

theorem rootRowF (complete : Complete R) (env : UnitEnvelope C O) (cc : PointClosed C)
    (u : norm2 p.2=1) (full : AllNine C p) (rp : 0<r) (sq : r^2=3)
    (a : Ray C p r 3 s) (b : Ray C p r 5 s) (c : Ray C p r 6 s) (d : Ray C p r 8 s) : False := by
  apply probe_impossible complete env cc u full rp sq 0 (e:=true) (up:=s) (m:=1) (n:=1)
    (by decide) (by decide)
  intro j hj
  have h : j=0∨j=1∨j=2∨j=3∨j=4∨j=5∨j=6∨j=7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [Nat.zero_add]
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inl (.inl rfl))
  · exact .inr (.inr (a.clear (by cases s <;> rfl)))
  · exact .inr (.inl (a.clear (by cases s <;> rfl)))
  · exact .inr (.inr (b.clear (by cases s <;> rfl)))
  · exact .inr (.inl (b.clear (by cases s <;> rfl)))
  · exact .inr (.inl (c.clear (by cases s <;> rfl)))
  · exact .inr (.inr (d.clear (by cases s <;> rfl)))

/-- Classifying a discrete affine row by the first nonnegative index;
    if every entry is negative use index 8 as a dummy root. -/
def AffineCuts (C : Pt R → Prop) (p : State R) (r : R) (T : List Nat) :=
  ∃ m, m<9 ∧ ∃ up, ∀ j∈T, j<9 → j=m ∨ Ray C p r j (aim j m up)

theorem sweep {C : Pt R → Prop} (f : Nat → R) (positive : Bool)
    (strict : ∀ i j, i<j → f i < f j)
    (lo : ∀ j∈T, f j<0 → Ray C p r j (!positive))
    (hi : ∀ j∈T, 0<f j → Ray C p r j positive) : AffineCuts C p r T := by
  have m (n : Nat) : ∃ i, i≤n ∧ (∀ j, j<i → f j<0) ∧ (i=n ∨ 0≤f i) := by
    induction n with
    | zero => exact ⟨0,by omega,by omega,.inl rfl⟩
    | succ n ih =>
      obtain ⟨i,l,g,q⟩ := ih
      by_cases t : 0≤f i
      · exact ⟨i,by omega,g,.inr t⟩
      · have e := q.resolve_right t
        refine ⟨n+1,by omega,?_,.inl rfl⟩
        intro j hj
        by_cases h : j=i
        · rw [h]; grind
        · exact g j (by omega)
  obtain ⟨i,l,g,q⟩ := m 8
  refine ⟨i,by omega,positive,?_⟩
  intro j mem hj
  rcases Nat.lt_trichotomy j i with h|h|h
  · right
    have eq : aim j i positive=(!positive) := by simp [aim,h]
    rw [eq]
    exact lo j mem (g j h)
  · exact .inl h
  · right
    have eq : aim j i positive=positive := by simp [aim,show ¬ j<i by omega]
    rw [eq]
    exact hi j mem (Std.lt_of_le_of_lt (q.resolve_left (by omega)) (strict i j h))

def Evidence (C : Pt R → Prop) (p : State R) (r : R) (T : List Nat) (B D : R) :=
  (B=0 → D=0 → False) ∧ ∀ j∈T,
    (0<B+(j:R)*D → Ray C p r j true) ∧ (B+(j:R)*D<0 → Ray C p r j false)

variable {B₀ D₀ : R}

theorem Evidence.cuts (h : Evidence C p r T B₀ D₀) : AffineCuts C p r T := by
  rcases Std.lt_trichotomy D₀ 0 with d|d|d
  · apply sweep (fun j => -(B₀+(j:R)*D₀)) false
    · intro i j hij
      have a := Erdos188.OrderFacts.rule_natCast_lt_natCast_of_lt (R:=R) _ _ hij
      have w := Erdos188.OrderFacts.rule_mul_neg_of_pos_of_neg (show 0 < (j:R)-i by grind) d
      grind
    · exact fun i m lt => (h.2 i m).1 (by grind)
    · exact fun i m lt => (h.2 i m).2 (by grind)
  · rcases Std.lt_trichotomy B₀ 0 with a|a|a
    · refine ⟨0,by decide,false,?_⟩
      intro j m _
      by_cases eq : j=0
      · exact .inl eq
      · right
        rw [show aim j 0 false=false by simp [aim]]
        exact (h.2 j m).2 (by grind)
    · exact (h.1 a d).elim
    · refine ⟨0,by decide,true,?_⟩
      intro j m _
      by_cases eq : j=0
      · exact .inl eq
      · right
        rw [show aim j 0 true=true by simp [aim]]
        exact (h.2 j m).1 (by grind)
  · apply sweep (fun j => B₀+(j:R)*D₀) true
    · intro i j hij
      have a := Erdos188.OrderFacts.rule_natCast_lt_natCast_of_lt (R:=R) _ _ hij
      have w := Erdos188.OrderFacts.rule_mul_pos (show 0 < (j:R)-i by grind) d
      grind
    · exact fun i m lt => (h.2 i m).2 lt
    · exact fun i m lt => (h.2 i m).1 lt

def CoverAt (C : Pt R → Prop) (p : State R) (r : R) (T : List Nat) (o : Nat) :=
  ∀ j, j<8 → ¬C (site p (o+j) (normal r false true)) ∨
    (o+j ∈ T ∧ o+j<9) ∨ (o+j+1 ∈ T ∧ o+j+1<9)

theorem Evidence.crash (h : Evidence C p r T B₀ D₀) (complete : Complete R)
    (env : UnitEnvelope C O) (cc : PointClosed C) (u : norm2 p.2=1)
    (full : AllNine C p) (rp : 0<r) (sq : r^2=3) {o : Nat}
    (cover : CoverAt C p r T o) : False := by
  obtain ⟨m,hm,up,ray⟩ := h.cuts
  apply probe_impossible complete env cc u full rp sq o hm hm (e:=true) (up:=up)
  intro j hj
  rcases cover j hj with no|⟨a,k⟩|⟨a,k⟩
  · exact .inl no
  · exact .inr (.inl ((ray _ a k).imp_right fun x => x _ _))
  · exact .inr (.inr ((ray _ a k).imp_right fun x => x _ _))

def CaseA : List Nat := [0,2,3,5,8]
def CaseF : List Nat := [0,3,5,6,8]
def CaseU : List Nat := [0,2,3,5,6,8]

def PairEvidence (C : Pt R → Prop) (x y : State R) (r : R) (T : List Nat) :=
  ∃ B D, Evidence C x r T B D ∧
    (0<B → Ray C y r 0 true) ∧ (B<0 → Ray C y r 0 false)

theorem interior_positive (h : B₀=0 → D₀=0 → False) (a : 0≤B₀)
    (b : 0≤B₀+8*D₀) (lo : 0<j) (hi : j<8) : 0<B₀+(j:R)*D₀ := by
  have l := Erdos188.OrderFacts.rule_natCast_lt_natCast_of_lt (R:=R) _ _ lo
  have g := Erdos188.OrderFacts.rule_natCast_lt_natCast_of_lt (R:=R) _ _ hi
  have pos : 0 < (j:R) := by grind
  have room : 0 < 8-(j:R) := by grind
  rcases Std.lt_trichotomy D₀ 0 with e|e|e
  · have m := Erdos188.OrderFacts.rule_mul_neg_of_pos_of_neg room e
    grind
  · have ne : B₀≠0 := fun z => h z e
    rw [show B₀+(j:R)*D₀=B₀ by grind]
    grind
  · have m := Erdos188.OrderFacts.rule_mul_pos pos e
    grind

theorem Evidence.interior (h : Evidence C p r T B₀ D₀) (m : 8∈T)
    (not8 : ¬ Ray C p r 8 (!s)) (not0 : ¬(if s then B₀<0 else 0<B₀))
    (j : Nat) (hj : j∈T) (lo : 0<j) (hi : j<8) : Ray C p r j s := by
  have e := h.2 8 m
  cases s
  · have a : ¬0<B₀ := not0
    have b : ¬0<B₀+(↑(8:Nat):R)*D₀ := fun q => not8 (e.1 q)
    have t := interior_positive (B₀ := -B₀) (D₀ := -D₀)
      (fun u w => h.1 (by grind) (by grind)) (by grind) (by grind) lo hi
    exact (h.2 j hj).2 (by grind)
  · have a : ¬B₀<0 := not0
    have b : ¬B₀+(↑(8:Nat):R)*D₀<0 := fun q => not8 (e.2 q)
    exact (h.2 j hj).1 (interior_positive h.1 (by grind) (by grind) lo hi)

theorem forced (complete : Complete R) (env : UnitEnvelope C O) (cc : PointClosed C)
    (u : norm2 p.2=1) (full : AllNine C p) (rp : 0<r) (sq : r^2=3) (touch : Hit C r p 8)
    (turn : Ray C p r 8 s) (extra : Shot C p r 0 false e s)
    (evidence : PairEvidence C p q r CaseA ∨ PairEvidence C p q r CaseF) :
    Ray C p r 0 (!s) ∧ Ray C q r 0 (!s) := by
  have not8 : ¬ Ray C p r 8 (!s) := by
    intro bad
    cases s
    · exact rays_conflict complete env touch bad turn
    · exact rays_conflict complete env touch turn bad
  have end0 (T : List Nat) (m : 0∈T) (B D : R) (h : Evidence C p r T B D)
      (pos : 0<B → Ray C q r 0 true) (neg : B<0 → Ray C q r 0 false)
      (f : if s then B<0 else 0<B) : Ray C p r 0 (!s) ∧ Ray C q r 0 (!s) := by
    cases s
    · change 0<B at f
      exact ⟨(h.2 _ m).1 (by grind),pos f⟩
    · change B<0 at f
      exact ⟨(h.2 _ m).2 (by grind),neg f⟩
  rcases evidence with ⟨B,D,h,pos,neg⟩|⟨B,D,h,pos,neg⟩
  · apply end0 _ (by decide : 0∈CaseA) B D h pos neg
    apply Classical.byContradiction
    intro no
    have g := h.interior (by decide) not8 no
    exact rootRowA complete env cc u full rp sq extra (g 2 (by decide) (by decide) (by decide))
      (g 3 (by decide) (by decide) (by decide)) (g 5 (by decide) (by decide) (by decide))
  · apply end0 _ (by decide : 0∈CaseF) B D h pos neg
    apply Classical.byContradiction
    intro no
    have g := h.interior (by decide) not8 no
    exact rootRowF complete env cc u full rp sq (g 3 (by decide) (by decide) (by decide))
      (g 5 (by decide) (by decide) (by decide)) (g 6 (by decide) (by decide) (by decide)) turn

theorem repeat_failure (complete : Complete R) (env : UnitEnvelope C O) (cc : PointClosed C)
    (u : norm2 p.2=1) (w : norm2 q.2=1) (a : AllNine C p) (b : AllNine C q)
    (rp : 0<r) (sq : r^2=3) (t : Hit C r p 8) (h : Hit C r q 8) (first : Hit C r p 0)
    (left : Ray C p r 8 s) (right : Ray C q r 8 (!s))
    (extra : Shot C p r 0 false e s)
    (l : PairEvidence C p q r CaseA ∨ PairEvidence C p q r CaseF)
    (g : PairEvidence C q p r CaseA ∨ PairEvidence C q p r CaseF) : False := by
  obtain ⟨neg,x⟩ := forced complete env cc u a rp sq t left extra l
  have y := (forced complete env cc w b rp sq h right (x false true) g).2
  cases s
  · exact rays_conflict complete env first neg y
  · exact rays_conflict complete env first y neg



end Erdos188.Mixed.Last

-- EightMixedVertical.lean
namespace Erdos188.Mixed.Last
open Coordinates Secants Fibers Pivot Link Width

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C O : Pt R → Prop} {K V : State R → Prop} {T : List Nat}
variable {p q x y z w : State R} {a d N v : Pt R} {j k m n : Nat} {r : R} {b e s up : Bool}

variable {P Q Z : Nat → State R} {t : Scale R}

theorem joined_adjacent (complete : Complete R) (env : UnitEnvelope C O)
    (a : PointLink C (markAt x j) (markAt y j))
    (b : PointLink C (markAt x (j+1)) (markAt y (j+1))) :
    Paired x y j (1,0) := by
  have plus (p : State R) : site p j (1,0) = markAt p (j+1) := by
    apply Prod.ext <;> dsimp [site,Secants.plus,spin,markAt,window] <;>
      rw [Erdos188.OrderFacts.rule_natCast_succ] <;> grind
  obtain ⟨A,m,c,x₁,y₁⟩ := a
  obtain ⟨B,n,d,x₂,y₂⟩ := b
  unfold Paired
  rw [plus,plus]
  rcases UnitPairSigns.weak complete env m n Prod.fst Prod.fst
      (fun _ _ l => ⟨l.x,l.y⟩) (fun _ _ l => ⟨l.x,l.y⟩)
      (fun z h => (c z h).1) (fun z h => (d z h).1) with u|u
  · exact .inr ⟨u _ y₁ _ x₂,u _ x₁ _ y₂⟩
  · exact .inl ⟨u _ y₁ _ x₂,u _ x₁ _ y₂⟩

theorem vertical (complete : Complete R) (env : UnitEnvelope C O)
    (jet : PairJet t P Q p a d) (l : ∀ i, norm2 (P i).2=1) (u : ∀ i, norm2 (Q i).2=1)
    (connected : ∀ i, ConnectedMarks C (P i) (Q i) T) (m : j∈T) (n : j+1∈T) :
    dot a p.2=0 := by
  have q := jet.annihilate j l u (N:=(1,0)) (by dsimp [norm2];grind)
    (fun i => joined_adjacent complete env (connected i _ m) (connected i _ n))
  rw [projection,jet.normal l u] at q
  dsimp at q;grind

theorem slope_nonzero (unit : norm2 p.2=1) (jet : PairJet t P Q p a d)
    (ha : dot a p.2=0) (hd : dot d p.2=0) : wedge p.2 a=0 → wedge p.2 d=0 → False := by
  intro z w
  have x := dot_wedge a _ unit ha z
  have y := dot_wedge d _ unit hd w
  have n := jet.unit
  unfold norm2 at x y
  unfold sphere at n; grind

theorem relocated_rate (l : StateLim Z p) (units : ∀ i, norm2 (Z i).2=1)
    (j : Nat) (eq : ∀ i, markAt (P i) j = markAt (Z i) j)
    (tr : PointJet t (fun i => minus (markAt (Q i) j) (markAt (P i) j)) (0,0) a)
    (u : norm2 N = 1) :
    Jet t (fun n => sqd (markAt (Q n) j) (site (Z n) j N)) 1 (-2*dot a (spin p.2 N)) := by
  have h := moving_unit (Y:=fun i => spin (Z i).2 N) (v:=spin p.2 N) tr
    (((Lim.const N.1).mul l.v).sub ((Lim.const N.2).mul l.w))
    (((Lim.const N.1).mul l.w).add ((Lim.const N.2).mul l.v))
    (fun n => spin_norm (units n) u)
  apply jet_same h
  intro n
  rw [eq]
  dsimp [minus,site,plus,sqd]
  grind

theorem relocated_shot (l : StateLim Z p) (units : ∀ i, norm2 (Z i).2=1)
    (j : Nat) (eq : ∀ i, markAt (P i) j = markAt (Z i) j)
    (tr : PointJet t (fun i => minus (markAt (Q i) j) (markAt (P i) j)) (0,0) a)
    (linked : ∀ i, PointLink C (markAt (P i) j) (markAt (Q i) j))
    (sq : r^2=3) (b e s : Bool)
    (rate : onSide (-2*dot a (spin p.2 (normal r b e))) 0 (e == s)) :
    Tail fun i => Shot C (Z i) r j b e s := by
  have h := relocated_rate l units j eq tr (normal_data sq b e).1
  have w : Tail fun i => onSide (sqd (markAt (Q i) j) (site (Z i) j (normal r b e))) 1 (e==s) := by
    cases t : e==s <;> rw [t] at rate
    · exact h.pos rate
    · exact h.neg rate
  exact w.map fun i wi => ⟨_,by rw [←eq]; exact linked i,wi⟩

theorem ray_tail (jet : PairJet t P Q p a d) (l : StateLim Z p) (units : ∀ i, norm2 (Z i).2=1)
    (j : Nat) (eq : ∀ i, markAt (P i) j = markAt (Z i) j)
    (linked : ∀ i, PointLink C (markAt (P i) j) (markAt (Q i) j))
    (ha : dot a p.2=0) (hd : dot d p.2=0) (rp : 0<r) (sq : r^2=3)
    (s : Bool) (sign : if s then 0<wedge p.2 a+(j:R)*wedge p.2 d else
        wedge p.2 a+(j:R)*wedge p.2 d<0) :
    Tail fun i => Ray C (Z i) r j s := by
  apply bool_tail (A:=fun b i => ∀ e, Shot C (Z i) r j b e s)
  intro b
  apply bool_tail (A:=fun e i => Shot C (Z i) r j b e s)
  intro e
  apply relocated_shot l units j eq (jet.mark j) linked sq b e s
  rw [projection,ha,hd]
  cases s
  · have m := Erdos188.OrderFacts.rule_mul_neg_of_pos_of_neg rp
      (show wedge p.2 a+(j:R)*wedge p.2 d<0 from sign)
    cases e <;> dsimp [normal,onSide] <;> grind
  · have m := Erdos188.OrderFacts.rule_mul_pos rp
      (show 0<wedge p.2 a+(j:R)*wedge p.2 d from sign)
    cases e <;> dsimp [normal,onSide] <;> grind

def holds (A : State R → State R → State R → Prop) (K : State R → Prop) :=
  ∀ p q z, K p → K q → K z → A p q z

theorem stable_three (complete : Complete R) (p : State R) (A : State R → State R → State R → Prop)
    (persistent : ∀ P Q Z, StateLim P p → StateLim Q p → StateLim Z p →
      (∀ i, ¬ A (P i) (Q i) (Z i)) → False) :
    ∃ K, StateOpen K ∧ K p ∧ holds A K := by
  apply Classical.byContradiction
  intro bad
  let t := basicScale complete
  have pick (i) : ∃ X : State R × State R × State R, Close (t.val i) p X.1 ∧
      Close (t.val i) p X.2.1 ∧ Close (t.val i) p X.2.2 ∧ ¬A X.1 X.2.1 X.2.2 := by
    apply Classical.byContradiction
    intro none
    exact bad ⟨_,close_open _ _,Close.self p (t.pos i),fun x y z a b c =>
      Classical.byContradiction fun ne => none ⟨(x,y,z),a,b,c,ne⟩⟩
  let X := fun i => Classical.choose (pick i)
  have good := fun i => Classical.choose_spec (pick i)
  exact persistent (fun i => (X i).1) (fun i => (X i).2.1) (fun i => (X i).2.2)
    ((state_const p).transfer t.null fun i => (good i).1)
    ((state_const p).transfer t.null fun i => (good i).2.1)
    ((state_const p).transfer t.null fun i => (good i).2.2.1)
    (fun i => (good i).2.2.2)

theorem finite_tail {A : Nat → Nat → Prop} (l : List Nat) (h : ∀ j∈l, Tail (A j)) :
    Tail (fun i => ∀ j∈l, A j i) := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons j T ih =>
    have q := ih (fun k m => h _ (.tail _ m))
    apply ((h j (.head _)).both q).map
    intro i a k m
    rcases List.mem_cons.mp m with rfl|n
    · exact a.1
    · exact a.2 _ n

def Row (C : Pt R → Prop) (r : R) (T : List Nat) (x y z : State R) :=
  norm2 x.2=1 → norm2 y.2=1 → norm2 z.2=1 → x≠y → ConnectedMarks C x y T →
    (z=x ∨ 0∈T ∧ markAt x 0=markAt z 0) → EvidenceOrPair C r T x z
where
  EvidenceOrPair (C : Pt R → Prop) (r : R) (T : List Nat) (x z : State R) :=
    ∃ B D, Evidence C x r T B D ∧ (0∈T →
      (0<B → Ray C z r 0 true) ∧ (B<0 → Ray C z r 0 false))

def VerticalOn (C : Pt R → Prop) (r : R) (T : List Nat) (K : State R → Prop) :=
  holds (Row C r T) K

theorem vertical_patch (complete : Complete R) (env : UnitEnvelope C O)
    (unit : norm2 p.2=1) (rp : 0<r) (sq : r^2=3) (m : j∈T) (n : j+1∈T) :
    ∃ K, StateOpen K ∧ K p ∧ VerticalOn C r T K := by
  apply stable_three complete p (Row C r T)
  intro X Y W lx ly lw fail
  have get (i) := fail i
  have data (i) : norm2 (X i).2=1 ∧ norm2 (Y i).2=1 ∧ norm2 (W i).2=1 ∧
      X i≠Y i ∧ ConnectedMarks C (X i) (Y i) T ∧ markAt (X i) 0=markAt (W i) 0 := by
    have h := get i
    unfold Row at h
    have q : W i=X i ∨ 0∈T ∧ markAt (X i) 0=markAt (W i) 0 :=
      Classical.byContradiction fun no => h fun _ _ _ _ _ t => (no t).elim
    exact ⟨Classical.byContradiction fun no => h fun a => (no a).elim,
      Classical.byContradiction fun no => h fun _ a => (no a).elim,
      Classical.byContradiction fun no => h fun _ _ a => (no a).elim,
      fun eq => h fun _ _ _ ne => (ne eq).elim,
      Classical.byContradiction fun no => h fun _ _ _ _ a => (no a).elim,
      q.elim (fun e => by rw [e]) And.right⟩
  obtain ⟨σ,hσ,t,a,d,jet⟩ := normalize_pair complete lx ly (fun i => (data i).2.2.2.1)
  let P := fun i => X (σ i)
  let Q := fun i => Y (σ i)
  let Z := fun i => W (σ i)
  have u i := (data (σ i)).1
  have w i := (data (σ i)).2.1
  have vz i := (data (σ i)).2.2.1
  have c i := (data (σ i)).2.2.2.2.1
  have eq i := (data (σ i)).2.2.2.2.2
  have ha := vertical complete env jet u w c m n
  have hd := jet.normal u w
  let B := wedge p.2 a
  let D := wedge p.2 d
  have rs (U : Nat → State R) (l : StateLim U p) (un : ∀ i, norm2 (U i).2=1)
      (k : Nat) (hk : k∈T) (equal : ∀ i, markAt (P i) k=markAt (U i) k) :
      Tail fun i => (0<B+(k:R)*D → Ray C (U i) r k true) ∧
                    (B+(k:R)*D<0 → Ray C (U i) r k false) := by
    have link i := c i k hk
    rcases Std.lt_trichotomy (B+(k:R)*D) 0 with h|h|h
    · exact (ray_tail jet l un k equal link ha hd rp sq false h).map
        fun _ a => ⟨fun ne => (Std.lt_irrefl (Std.lt_trans ne h)).elim,fun _ => a⟩
    · exact ⟨0,fun _ _ => ⟨fun lt => (Std.lt_irrefl (h ▸ lt : (0:R)<0)).elim,
        fun lt => (Std.lt_irrefl (h ▸ lt : (0:R)<0)).elim⟩⟩
    · exact (ray_tail jet l un k equal link ha hd rp sq true h).map
        fun _ a => ⟨fun _ => a,fun ne => (Std.lt_irrefl (Std.lt_trans ne h)).elim⟩
  have h := finite_tail
    (A:=fun k i => (0<B+(k:R)*D → Ray C (P i) r k true) ∧
                    (B+(k:R)*D<0 → Ray C (P i) r k false)) T
    (fun k hk => rs P jet.left u k hk (fun _ => rfl))
  have transfer : Tail fun i => 0∈T → (0<B → Ray C (Z i) r 0 true) ∧
      (B<0 → Ray C (Z i) r 0 false) := by
    by_cases mem : 0∈T
    · apply (rs Z (lw.subseq hσ) vz 0 mem eq).map
      intro i f _
      exact ⟨fun lt => f.1 (by grind),fun lt => f.2 (by grind)⟩
    · exact ⟨0,fun _ _ a => (mem a).elim⟩
  obtain ⟨i,hp,ht⟩ := (h.both transfer).pick
  exact fail (σ i) (fun _ _ _ _ _ _ => ⟨B,D,⟨slope_nonzero unit jet ha hd,hp⟩,ht⟩)

def Rotation (C : Pt R → Prop) (r : R) (x y : State R) :=
  norm2 x.2=1 → norm2 y.2=1 → x≠y → markAt x 0=markAt y 0 →
    PointLink C (markAt x 8) (markAt y 8) → ∃ s, Ray C x r 8 s ∧ Ray C y r 8 (!s)

theorem rotation_patch (complete : Complete R) (unit : norm2 p.2=1) (rp : 0<r) (sq : r^2=3) :
    ∃ K, StateOpen K ∧ K p ∧ ∀ x y, K x → K y → Rotation C r x y := by
  suffices h : ∃ K, StateOpen K ∧ K p ∧ holds (fun x y _ => Rotation C r x y) K by
    obtain ⟨K,op,m,h⟩ := h
    exact ⟨K,op,m,fun x y u w => h x y p u w m⟩
  apply stable_three complete p
  intro X Y _ lx ly _ none
  have data (i) : norm2 (X i).2=1 ∧ norm2 (Y i).2=1 ∧ X i≠Y i ∧
      markAt (X i) 0=markAt (Y i) 0 ∧ PointLink C (markAt (X i) 8) (markAt (Y i) 8) := by
    have h := none i
    exact ⟨Classical.byContradiction fun no => h fun a => (no a).elim,
      Classical.byContradiction fun no => h fun _ a => (no a).elim,
      fun eq => h fun _ _ ne => (ne eq).elim,
      Classical.byContradiction fun no => h fun _ _ _ a => (no a).elim,
      Classical.byContradiction fun no => h fun _ _ _ _ a => (no a).elim⟩
  obtain ⟨σ,_,t,a,d,jet⟩ := normalize_pair complete lx ly (fun i => (data i).2.2.1)
  have u i := (data (σ i)).1
  have w i := (data (σ i)).2.1
  have eq i := (data (σ i)).2.2.2.1
  have link i := (data (σ i)).2.2.2.2
  have za : a=(0,0) := by
    apply Prod.ext
    · apply jet_const_rate jet.base.fst
      intro i
      have m := congrArg Prod.fst (eq i)
      dsimp [markAt,window,minus] at m ⊢; grind
    · apply jet_const_rate jet.base.snd
      intro i
      have m := congrArg Prod.snd (eq i)
      dsimp [markAt,window,minus] at m ⊢; grind
  subst a
  have ha : dot ((0,0) : Pt R) p.2=0 := by dsimp [dot];grind
  have hd := jet.normal u w
  have ne : wedge p.2 d≠0 := slope_nonzero unit jet ha hd (by dsimp [wedge];grind)
  have choice : ∃ s : Bool, (if s then 0<wedge p.2 d else wedge p.2 d<0) := by
    rcases Std.lt_trichotomy (wedge p.2 d) 0 with h|h|h
    · exact ⟨false,h⟩
    · exact (ne h).elim
    · exact ⟨true,h⟩
  obtain ⟨s,sign⟩ := choice
  have a := ray_tail jet jet.left u 8 (fun _ => rfl) link ha hd rp sq s
    (by cases s <;> dsimp [wedge] at sign ⊢ <;> grind)
  have b := ray_tail jet.flip jet.right w 8 (fun _ => rfl) (fun n => (link n).symm)
    (by dsimp [dot];grind) (jet.flip.normal w u) rp sq (!s)
    (by cases s <;> dsimp [wedge] at sign ⊢ <;> grind)
  obtain ⟨i,yes⟩ := (a.both b).pick
  exact none (σ i) (fun _ _ _ _ _ => ⟨s,yes⟩)

def Extra (C : Pt R → Prop) (r : R) (x y z : State R) :=
  norm2 x.2=1 → norm2 y.2=1 → markAt x 0=markAt y 0 → markAt x 0≠markAt z 0 →
    PointLink C (markAt x 0) (markAt z 0) →
    ∃ e s, Shot C x r 0 false e s ∧ Shot C y r 0 false e s

theorem choose_extra (unit : norm2 p.2=1) (sq : r^2=3) (an : norm2 a=1) :
    ∃ e s : Bool, onSide (-2*dot a (spin p.2 (normal r false e))) 0 (e == s) := by
  have d : ∃ e, dot a (spin p.2 (normal r false e))≠0 := by
    apply Classical.byContradiction
    intro none
    have eq e : dot a (spin p.2 (normal r false e))=0 :=
      Classical.byContradiction fun ne => none ⟨e,ne⟩
    have sum := eq true
    have sub := eq false
    have u : dot a p.2 = 0 := by dsimp [spin,dot,normal] at sum sub ⊢;grind
    have h : r * wedge p.2 a = 0 := by dsimp [spin,dot,normal,wedge] at sum sub ⊢;grind
    have z := (Erdos188.OrderFacts.rule_of_mul_eq_zero h).resolve_left (show r≠0 by grind)
    have n := dot_wedge _ _ unit u z
    grind
  obtain ⟨e,h⟩ := d
  rcases Std.lt_trichotomy (dot a (spin p.2 (normal r false e))) 0 with g|g|g
  · exact ⟨e,!e,by cases e <;> dsimp [onSide] <;> grind⟩
  · exact (h g).elim
  · exact ⟨e,e,by cases e <;> dsimp [onSide] <;> grind⟩

theorem extra_patch (complete : Complete R) (unit : norm2 p.2=1) (sq : r^2=3) :
    ∃ K, StateOpen K ∧ K p ∧ holds (Extra C r) K := by
  apply stable_three complete p
  intro X Y W lx ly lw none
  have data i : norm2 (X i).2=1 ∧ norm2 (Y i).2=1 ∧ markAt (X i) 0=markAt (Y i) 0 ∧
      markAt (X i) 0≠markAt (W i) 0 ∧ PointLink C (markAt (X i) 0) (markAt (W i) 0) := by
    have h := none i
    exact ⟨Classical.byContradiction fun no => h fun a => (no a).elim,
      Classical.byContradiction fun no => h fun _ a => (no a).elim,
      Classical.byContradiction fun no => h fun _ _ a => (no a).elim,
      fun eq => h fun _ _ _ ne => (ne eq).elim,
      Classical.byContradiction fun no => h fun _ _ _ _ a => (no a).elim⟩
  have diff i : focus 0 (X i) ≠ focus 0 (W i) :=
    fun h => (data i).2.2.2.1 (congrArg Prod.fst h)
  obtain ⟨σ,hσ,t,a,d,h⟩ := normalize_pair complete (focus_lim lx _) (focus_lim lw _) diff
  have e := jet_const_rate h.step.fst (by intro n; dsimp [minus,focus]; grind)
  have f := jet_const_rate h.step.snd (by intro n; dsimp [minus,focus]; grind)
  have an : norm2 a = 1 := by
    have u := h.unit
    unfold sphere at u
    unfold norm2; grind
  obtain ⟨e,s,ray⟩ := choose_extra unit sq an
  have link n := (data (σ n)).2.2.2.2
  have left := relocated_shot (P:=fun n => X (σ n)) (Q:=fun n => W (σ n))
    (lx.subseq hσ) (fun n => (data (σ n)).1) 0 (fun _ => rfl) h.base link sq false e s ray
  have right := relocated_shot (P:=fun n => X (σ n)) (Q:=fun n => W (σ n))
    (ly.subseq hσ) (fun n => (data (σ n)).2.1) 0 (fun n => (data (σ n)).2.2.1)
    h.base link sq false e s ray
  obtain ⟨i,g⟩ := (left.both right).pick
  exact none (σ i) (fun _ _ _ _ _ => ⟨e,s,g⟩)




end Erdos188.Mixed.Last

-- EightMixedGraph.lean
/-! The small family obstruction, before reversal.  A partner edge at
    either A or F is available separately at each of four vertices. -/
namespace Erdos188.Mixed.Last
open Coordinates Secants Fibers Pivot Link Width

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C O : Pt R → Prop} {K V : State R → Prop} {T : List Nat} {E : List (State R)}
variable {p q x y z w : State R} {a d N v : Pt R} {j k m n : Nat} {r : R} {b e s up : Bool}

structure Usable (C : Pt R → Prop) (r : R) (K : State R → Prop) : Prop where
  first : VerticalOn C r [1,3,4,6] K
  second : VerticalOn C r [2,4,5,7] K
  union : VerticalOn C r CaseU K
  left : VerticalOn C r CaseA K
  right : VerticalOn C r CaseF K
  turns : ∀ x y, K x → K y → Rotation C r x y
  other : holds (Extra C r) K

theorem usable_patch (complete : Complete R) (env : UnitEnvelope C O) (unit : norm2 p.2=1)
    (rp : 0<r) (sq : r^2=3) :
    ∃ K, StateOpen K ∧ K p ∧ Usable C r K := by
  obtain ⟨P,u,a,f⟩ := vertical_patch complete env unit rp sq
    (by decide : 3∈[1,3,4,6]) (by decide)
  obtain ⟨Q,w,d,g⟩ := vertical_patch complete env unit rp sq
    (by decide : 4∈[2,4,5,7]) (by decide)
  obtain ⟨U,o,b,h⟩ := vertical_patch complete env unit rp sq
    (by decide : 2∈CaseU) (by decide)
  obtain ⟨L,j,c,i⟩ := vertical_patch complete env unit rp sq
    (by decide : 2∈CaseA) (by decide)
  obtain ⟨M,k,y,t⟩ := vertical_patch complete env unit rp sq
    (by decide : 5∈CaseF) (by decide)
  obtain ⟨A,s,v,link⟩ := rotation_patch (C:=C) complete unit rp sq
  obtain ⟨B,q,n,ex⟩ := extra_patch (C:=C) complete unit sq
  refine ⟨_,intersect_open (intersect_open (intersect_open u w) (intersect_open o j))
    (intersect_open k (intersect_open s q)),⟨⟨⟨a,d⟩,b,c⟩,y,v,n⟩,?_⟩
  exact ⟨fun x y z a b c => f x y z a.1.1.1 b.1.1.1 c.1.1.1,
         fun x y z a b c => g x y z a.1.1.2 b.1.1.2 c.1.1.2,
         fun x y z a b c => h x y z a.1.2.1 b.1.2.1 c.1.2.1,
         fun x y z a b c => i x y z a.1.2.2 b.1.2.2 c.1.2.2,
         fun x y z a b c => t x y z a.2.1 b.2.1 c.2.1,
         fun x y a b => link x y a.2.2.1 b.2.2.1,
         fun x y z a b c => ex x y z a.2.2.2 b.2.2.2 c.2.2.2⟩

theorem core_cover (missing : ¬Hit C r p 8) (tags : T=[1,3,4,6] ∨ T=[2,4,5,7]) :
    CoverAt C p r T 1 := by
  intro j hj
  by_cases wide : 1+j<7
  · right
    rcases tags with rfl|rfl <;> simp <;> omega
  left
  intro hit
  have h : 1+j=7 ∨ 1+j=8 := by omega
  apply missing
  rcases h with eq|eq
  · refine ⟨true,true,?_⟩
    have eql : site p 7 (normal r false true) = site p 8 (normal r true true) := by
      apply Prod.ext <;> dsimp [site,spin,plus,normal,markAt,window] <;> grind
    rw [←eql,←eq]; exact hit
  · exact ⟨false,true,by rw [←eq]; exact hit⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem union_cover : CoverAt C p r CaseU 0 := by
  intro j hj
  right
  simp [CaseU]
  omega

theorem crash (complete : Complete R) (env : UnitEnvelope C O) (cc : PointClosed C)
    (rp : 0<r) (sq : r^2=3)
    (v : VerticalOn C r T K) (mx : K x) (my : K y) (ux : norm2 x.2=1)
    (uy : norm2 y.2=1) (all : AllNine C x) (ne : x≠y) (conn : ConnectedMarks C x y T)
    {o : Nat} (cov : CoverAt C x r T o) : False := by
  obtain ⟨B,D,h,_⟩ := v x y x mx my mx ux uy ux ne conn (.inl rfl)
  exact h.crash complete env cc ux all rp sq cov

theorem Usable.no_core (u : Usable C r K) (complete : Complete R) (env : UnitEnvelope C O)
    (cc : PointClosed C) (rp : 0<r) (sq : r^2=3) (mx : K x) (my : K y) (ux : norm2 x.2=1)
    (uy : norm2 y.2=1) (all : AllNine C x) (ne : x≠y) (missing : ¬Hit C r x 8)
    (conn : ConnectedMarks C x y [1,3,4,6] ∨ ConnectedMarks C x y [2,4,5,7]) : False := by
  rcases conn with l|l
  · exact crash complete env cc rp sq u.first mx my ux uy all ne l (core_cover missing (.inl rfl))
  · exact crash complete env cc rp sq u.second mx my ux uy all ne l (core_cover missing (.inr rfl))

section Graph
omit [IsStrictOrderedRing R]

theorem ConnectedMarks.symm (h : ConnectedMarks C x y T) : ConnectedMarks C y x T :=
  fun _ m => (h _ m).symm

omit [Field R] [LinearOrder R] in
theorem only_two (len : E.length=2) (a : x∈E) (b : y∈E) (c : z∈E)
    (b' : y≠x) (c' : z≠x) : y=z := by
  apply Classical.byContradiction
  intro ne
  have d : [x,y,z].Nodup := by simp; grind
  have h := d.length_le_of_subset (l₂:=E) (by
    intro p hit; simp at hit; rcases hit with rfl|rfl|rfl <;> assumption)
  simp at h; omega

omit [Field R] [LinearOrder R] in
theorem last_copy {t : State R} (len : E.length=4)
    (a : x∈E) (b : y∈E) (c : z∈E) (d : w∈E) (e : t∈E)
    (b' : y≠x) (c' : z≠x) (d' : w≠x) (e' : t≠y)
    (ne : y≠z) (nw : y≠w) (nz : z≠w) : t=x ∨ t=z ∨ t=w := by
  apply Classical.byContradiction
  intro no
  have nodup : [x,y,z,w,t].Nodup := by simp; grind
  have h := nodup.length_le_of_subset (l₂:=E) (by
    intro p hit; simp at hit; rcases hit with rfl|rfl|rfl|rfl|rfl <;> assumption)
  simp at h; omega

theorem EndFamily.two (f : EndFamily C r E) (len : E.length=2) :
    ∃ x∈E, ∃ y∈E, x≠y ∧ ConnectedMarks C x y CaseU := by
  obtain ⟨x,l,rfl⟩ := List.exists_cons_of_length_pos (show 0<E.length by omega)
  obtain ⟨a,ma,da,wa⟩ := f.partners [0,2,5,8] (by decide) x (.head _)
  obtain ⟨c,mc,dc,wc⟩ := f.partners [0,3,6,8] (by decide) x (.head _)
  have h := only_two len (.head _) ma mc da dc
  subst c
  refine ⟨x,.head _,a,ma,Ne.symm da,?_⟩
  intro j t
  have h : j∈[0,2,5,8] ∨ j∈[0,3,6,8] := by simp [CaseU] at t; simp; omega
  exact h.elim (wa _) (wc _)

def Partner (C : Pt R → Prop) (E : List (State R)) (x : State R) :=
  ∃ y∈E, y≠x ∧ (ConnectedMarks C x y CaseA ∨ ConnectedMarks C x y CaseF)

theorem partnerA (a : y∈E) (ne : y≠x) (l : ConnectedMarks C x y [0,2,5,8])
    (extra : PointLink C (markAt x 3) (markAt y 3)) : Partner C E x := by
  refine ⟨y,a,ne,.inl ?_⟩
  intro j t
  by_cases e : j=3
  · exact e.symm ▸ extra
  · exact l _ (by simp [CaseA] at t; simp;omega)

theorem partnerF (a : y∈E) (ne : y≠x) (l : ConnectedMarks C x y [0,3,6,8])
    (extra : PointLink C (markAt x 5) (markAt y 5)) : Partner C E x := by
  refine ⟨y,a,ne,.inr ?_⟩
  intro j t
  by_cases e : j=5
  · exact e.symm ▸ extra
  · exact l _ (by simp [CaseF] at t; simp;omega)

/-- No matching choices: a second B-edge leaving a reaches the vertex
    x or one of its two other neighbours if the first three differ. -/
theorem EndFamily.four (f : EndFamily C r E) (len : E.length=4) (mx : x∈E) : Partner C E x := by
  obtain ⟨a,ma,da,wa⟩ := f.partners [0,2,5,8] (by decide) x mx
  obtain ⟨b,mb,db,wb⟩ := f.partners [0,3,5,8] (by decide) x mx
  obtain ⟨c,mc,dc,wc⟩ := f.partners [0,3,6,8] (by decide) x mx
  by_cases ab : a=b
  · subst b; exact partnerA ma da wa (wb 3 (by decide))
  by_cases ac : a=c
  · subst c; exact partnerA ma da wa (wc 3 (by decide))
  by_cases bc : b=c
  · subst b; exact partnerF mc dc wc (wb 5 (by decide))
  obtain ⟨t,mt,dt,wt⟩ := f.partners [0,3,5,8] (by decide) a ma
  have g := (wt 3 (by decide)).symm
  apply partnerA ma da wa
  rcases last_copy len mx ma mb mc mt da db dc dt ab ac bc with h|h|h
  · subst t; exact g
  · subst t; exact (wb 3 (by decide)).trans g
  · subst t; exact (wc 3 (by decide)).trans g

end Graph

def Sheet (C : Pt R → Prop) (K : State R → Prop) (E : List (State R)) :=
  ∀ x∈E, K x ∧ norm2 x.2=1 ∧ AllNine C x

omit [IsStrictOrderedRing R] in
theorem Usable.pair (u : Usable C r K) (f : EndFamily C r E)
    (a : Sheet C K E) (len : E.length=4) (mx : x∈E) (my : y∈E) (eq : markAt x 0=markAt y 0) :
    PairEvidence C x y r CaseA ∨ PairEvidence C x y r CaseF := by
  obtain ⟨z,mz,ne,conn⟩ := f.four len mx
  obtain ⟨kx,ux,_⟩ := a x mx
  obtain ⟨ky,uy,_⟩ := a y my
  obtain ⟨kz,uz,_⟩ := a z mz
  rcases conn with c|c
  · obtain ⟨B,D,m,n⟩ := u.left x z y kx kz ky ux uz uy (Ne.symm ne) c (.inr ⟨by decide,eq⟩)
    exact .inl ⟨B,D,m,n (by decide)⟩
  · obtain ⟨B,D,m,n⟩ := u.right x z y kx kz ky ux uz uy (Ne.symm ne) c (.inr ⟨by decide,eq⟩)
    exact .inr ⟨B,D,m,n (by decide)⟩

theorem Usable.no_double (u : Usable C r K) (complete : Complete R)
    (env : UnitEnvelope C O) (cc : PointClosed C) (rp : 0<r) (sq : r^2=3)
    (f : EndFamily C r E) (a : Sheet C K E) (len : E.length=4) (dup : Count.Double E 0) :
    False := by
  obtain ⟨x,y,⟨mx,my,ne,eq⟩,z,mz,distinct⟩ := dup
  obtain ⟨kx,ux,cx⟩ := a x mx
  obtain ⟨ky,uy,cy⟩ := a y my
  have hx := f.touched _ mx
  have hy := f.touched _ my
  have l := u.pair f a len mx my eq
  have m := u.pair f a len my mx eq.symm
  obtain ⟨s,tx,ty⟩ := u.turns x y kx ky ux uy ne eq (f.common _ mx _ my 8 (by decide))
  obtain ⟨e,t,ex,ey⟩ := u.other x y z kx ky (a _ mz).1 ux uy eq distinct
    (f.common _ mx _ mz 0 (by decide))
  by_cases st : s=t
  · subst t
    exact repeat_failure complete env cc ux uy cx cy rp sq hx.2 hy.2 hx.1 tx ty ex l m
  · have st' : t=(!s) := by cases t <;> cases s <;> grind
    subst t
    exact repeat_failure complete env cc uy ux cy cx rp sq hy.2 hx.2 hy.1 ty
      (by simpa using tx) ey m l

theorem Usable.two (u : Usable C r K) (complete : Complete R)
    (env : UnitEnvelope C O) (cc : PointClosed C) (rp : 0<r) (sq : r^2=3)
    (f : EndFamily C r E) (a : Sheet C K E) (len : E.length=2) : False := by
  obtain ⟨x,mx,y,my,ne,g⟩ := f.two len
  obtain ⟨kx,ux,cx⟩ := a x mx
  obtain ⟨ky,uy,_⟩ := a y my
  exact crash complete env cc rp sq u.union kx ky ux uy cx ne g union_cover




end Erdos188.Mixed.Last

-- EightMixedFinish.lean
/-! Reversing physical indices and closing the local proof. -/
namespace Erdos188.Mixed.Last
open Coordinates Secants Fibers Pivot Link Width

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C O : Pt R → Prop} {K V : State R → Prop} {T : List Nat} {E : List (State R)}
variable {p q x y z w : State R} {a d N v : Pt R} {j k m n : Nat} {r : R} {b e s up : Bool}

def back (p : State R) : State R := (markAt p 8,(-p.2.1,-p.2.2))

section Linear
omit [LinearOrder R] [IsStrictOrderedRing R]
theorem back_mark (p : State R) (j : Nat) (hj : j<9) :
    markAt (back p) j = markAt p (8-j) := by
  have h : ((8-j:Nat):R)+(j:R) = 8 := by
    rw [←Erdos188.OrderFacts.rule_natCast_add,show 8-j+j=8 by omega]; grind
  apply Prod.ext <;> dsimp [back,markAt,window] <;> grind

theorem back_back (p : State R) : back (back p) = p := by
  have e : markAt (back p) 8 = p.1 := by
    rw [back_mark p 8 (by decide)]
    apply Prod.ext <;> dsimp [markAt,window] <;> grind
  exact Prod.ext e (Prod.ext (by dsimp [back];grind) (by dsimp [back];grind))

theorem back_ne (ne : x≠y) : back x≠back y :=
  fun e => ne ((back_back x).symm.trans ((congrArg back e).trans (back_back y)))

theorem back_unit (unit : norm2 x.2=1) : norm2 (back x).2=1 := by
  dsimp [norm2,back] at unit ⊢;grind

theorem back_full (full : AllNine C x) : AllNine C (back x) := by
  intro i hi
  rw [back_mark x i hi];exact full _ (by omega)

theorem back_site (p : State R) (j : Nat) (hj : j<9) (r : R) (b e : Bool) :
    site (back p) j (normal r b e) = site p (8-j) (normal r (!b) (!e)) := by
  unfold site
  rw [back_mark p j hj]
  cases b <;> cases e <;> apply Prod.ext <;> dsimp [plus,spin,back,normal] <;> grind

theorem back_hit (hj : j<9) : Hit C r (back p) j ↔ Hit C r p (8-j) := by
  constructor
  · rintro ⟨b,e,h⟩
    rw [back_site _ _ hj] at h
    exact ⟨_,_,h⟩
  · rintro ⟨b,e,h⟩
    exact ⟨!b,!e,by rw [back_site _ _ hj]; simpa using h⟩
end Linear

theorem back_lim (P : Nat → State R) (l : StateLim P p) :
    StateLim (fun i => back (P i)) (back p) := by
  have f := focus_lim l 8
  exact ⟨f.x,f.y,(by
    have h := (Lim.const 0).sub l.v
    rw [show 0-p.2.1 = -p.2.1 by grind] at h
    exact h.same (fun i => by dsimp [back]; grind)),(by
    have h := (Lim.const 0).sub l.w
    rw [show 0-p.2.2 = -p.2.2 by grind] at h
    exact h.same (fun i => by dsimp [back]; grind))⟩

section Reverse
omit [IsStrictOrderedRing R]
theorem back_connected {U : List Nat} (h : ConnectedMarks C x y T)
    (sub : ∀ j∈U, j<9 ∧ 8-j ∈T) : ConnectedMarks C (back x) (back y) U := by
  intro j m
  rw [back_mark _ _ (sub j m).1,back_mark _ _ (sub j m).1]
  exact h _ (sub j m).2

theorem core_back (h : ConnectedMarks C x y [1,3,4,6] ∨ ConnectedMarks C x y [2,4,5,7]) :
    ConnectedMarks C (back x) (back y) [1,3,4,6] ∨ ConnectedMarks C (back x) (back y) [2,4,5,7] := by
  rcases h with g|g
  · exact .inr (back_connected g (by intro j a; simp at a; simp; omega))
  · exact .inl (back_connected g (by intro j a; simp at a; simp; omega))

theorem back_tag (u : T∈EndTags) :
    ∃ U∈EndTags, ∀ j∈T, j<9 ∧ 8-j∈U := by
  simp [EndTags] at u
  rcases u with rfl|rfl|rfl
  · exact ⟨[0,3,6,8],by decide,by intro j a; simp at a; simp;omega⟩
  · exact ⟨[0,3,5,8],by decide,by intro j a; simp at a; simp;omega⟩
  · exact ⟨[0,2,5,8],by decide,by intro j a; simp at a; simp;omega⟩

omit [LinearOrder R] in
theorem back_double (d : Count.Double E 8) : Count.Double (E.map back) 0 := by
  obtain ⟨x,y,⟨mx,my,ne,eq⟩,z,mz,dif⟩ := d
  have m a (h : a∈E) := List.mem_map.mpr ⟨a,h,(rfl : back a=back a)⟩
  refine ⟨back x,back y,⟨m _ mx,m _ my,back_ne ne,?_⟩,back z,m _ mz,?_⟩
  · rw [back_mark _ _ (by decide),back_mark _ _ (by decide)]; exact eq
  · rw [back_mark _ _ (by decide),back_mark _ _ (by decide)]; exact dif

theorem back_family (f : EndFamily C r E) (len : E.length=4) (dup : Count.Double E 8) :
    EndFamily C r (E.map back) := by
  constructor
  · intro x m
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp m
    exact ⟨(back_hit (by decide)).mpr (f.touched _ mp).2,(back_hit (by decide)).mpr (f.touched _ mp).1⟩
  · intro x m y n
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp m
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp n
    exact back_connected (f.common p mp q mq) (by intro j a;simp at a;simp;omega)
  · intro T t x m
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp m
    obtain ⟨U,w,sub⟩ := back_tag t
    obtain ⟨q,mq,ne,link⟩ := f.partners U w p mp
    exact ⟨back q,List.mem_map.mpr ⟨q,mq,rfl⟩,back_ne ne,back_connected link sub⟩
  · exact .inr ⟨by rw [List.length_map,len],.inl (back_double dup)⟩

end Reverse

theorem local_exclusion (complete : Complete R) (env : UnitEnvelope C O) (cc : PointClosed C) :
    LocalExclusion C := by
  intro r rp sq p m
  obtain ⟨U,u,a,g⟩ := usable_patch complete env m rp sq
  obtain ⟨V,v,b,h⟩ := usable_patch complete env (back_unit m) rp sq
  have op : StateOpen (fun x => V (back x)) := fun _ y _ l => v _ y _ (back_lim _ l)
  refine ⟨_,intersect_open u op,⟨a,b⟩,?_⟩
  constructor
  · rintro x y mx my ux uy cx cy ne ⟨miss,conn⟩
    rcases miss with e|e
    · have out : ¬ Hit C r (back x) 8 := fun w => e ((back_hit (by decide)).mp w)
      exact h.no_core complete env cc rp sq mx.2 my.2 (back_unit ux) (back_unit uy)
        (back_full cx) (back_ne ne) out (core_back conn)
    · exact g.no_core complete env cc rp sq mx.1 my.1 ux uy cx ne e conn
  · intro E _ data f
    have block : Sheet C U E := fun x m => ⟨(data x m).1.1,(data x m).2⟩
    rcases f.size with l|⟨l,d|d⟩
    · exact g.two complete env cc rp sq f block l
    · exact g.no_double complete env cc rp sq f block l d
    · have rev : Sheet C V (E.map back) := by
        intro x m
        obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
        exact ⟨(data _ mq).1.2,back_unit (data _ mq).2.1,back_full (data _ mq).2.2⟩
      exact h.no_double complete env cc rp sq (back_family f l d) rev
        (by rw [List.length_map,l]) (back_double d)


end Erdos188.Mixed.Last

-- EightMixedClosed.lean
namespace Erdos188.Mixed.Last
open Coordinates Secants Fibers Pivot Link Erdos188.Charge
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C O : Pt R → Prop} {U X : Type} {s : Scheme U X} {code : Nat → U} {μ : U → Bool}
variable {cut : Incidence.Tag → U → Prop}

theorem mixed_closed (c : Chart s R) (complete : Complete R) (sys : TestSpace s code)
    (env : UnitEnvelope C O) (cc : PointClosed C) (recognize : c.Recognizes C cut)
    (scalar : Bridge.Scalar s.Join cut .mixed μ) (p) (start : c.Z μ p) : False :=
  no_mixed_sheet c complete sys env cc recognize scalar (local_exclusion complete env cc) p start


end Erdos188.Mixed.Last

-- P188PathPerfect.lean
-- FiniteLabels.lean

/-!
Erdős 188: an explicit four-label replacement for the generic affine
test in §4.2. The test is a coboundary. It vanishes on lists omitting
a label by the adjacent-coboundary identity, not by enumeration.
Auxiliary labels below are unrelated to the red/blue coloring.

The actual three-coordinate geometry is given by the next part,
with scores multiplied by three to avoid division.
-/

namespace Erdos188
namespace Labels
open Chain Carrier Bridge Incidence Charge

variable {V U : Type}

def cob (f : List V → Bool) (s : List V) : Bool := eval f (faces s)

theorem cob_cob (f : List V → Bool) (s : List V) : cob (cob f) s = false := by
  unfold cob
  rw [← eval_faces,bd_faces]
  rfl

theorem cob_eq {s : List V} {f g : List V → Bool}
    (h : ∀ r, r.Sublist s → f r = g r) : cob f s = cob g s :=
  eval_congr ((face_control s).imp (fun r hr => h r hr.1))

theorem cob_zero {s : List V} {f : List V → Bool}
    (h : ∀ r, r.Sublist s → f r = false) : cob f s = false :=
  (face_control s).annihilate f (fun r hr => h r hr.1)

variable (c : V → Fin 4)

def tier (n : Nat) (f : List V → Bool) (s : List V) : Bool :=
  if s.all (fun v => decide (n ≤ (c v).val)) then cob f s else false

def Missing (i : Nat) (s : List V) : Prop := ∀ v ∈ s, (c v).val ≠ i

theorem tier_eq {n : Nat} {s : List V} (h : ∀ v ∈ s, n ≤ (c v).val) (f : List V → Bool) :
    tier c n f s = cob f s := by
  unfold tier
  apply ite_eq_left
  exact List.all_eq_true.mpr (fun v hv => decide_eq_true (h v hv))

theorem miss_adjacent {n : Nat} {s : List V} (h : Missing c n s) (f : List V → Bool) :
    tier c n (tier c (n+1) f) s = false := by
  unfold tier
  split
  next h' =>
    have ha (v : V) (hv : v ∈ s) : n+1 ≤ (c v).val :=
      Nat.lt_of_le_of_ne (of_decide_eq_true (List.all_eq_true.mp h' v hv)) (h v hv).symm
    apply Eq.trans _ (cob_cob f s)
    apply cob_eq
    intro r hr
    exact tier_eq c (fun v hv => ha v (hr.subset hv)) f
  next => rfl

theorem propagate {f : List V → Bool} {i : Nat}
    (h : ∀ s, Missing c i s → f s = false) (n : Nat) (s : List V) (hs : Missing c i s) :
    tier c n f s = false := by
  unfold tier
  split
  · exact cob_zero (fun r hr => h r (fun v hv => hs v (hr.subset hv)))
  · rfl

theorem last_tier (s : List V) (h : Missing c 3 s) :
    tier c 3 (fun _ => true) s = false := by
  cases s with
  | nil => rfl
  | cons v l =>
    have a := h v (.head _)
    have b := (c v).isLt
    have low : ¬3 ≤ (c v).val := by omega
    simp [tier,low]

def triTest := tier c 1 (tier c 2 (tier c 3 (fun _ => true)))
def test := cob (triTest c)

theorem missing_zero {s : List V} {i : Fin 4} (h : Missing c i.val s) :
    test c s = false := by
  have hz : tier c 0 (triTest c) s = test c s := tier_eq c (fun _ _ => Nat.zero_le _) _
  rw [← hz]
  unfold triTest
  have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
  rcases hi with h' | h' | h' | h' <;> rw [h'] at h
  · exact miss_adjacent c h _
  · exact propagate c (fun _ k => miss_adjacent c k _) 0 _ h
  · exact propagate c (propagate c (fun _ k => miss_adjacent c k _) 1) 0 _ h
  · exact propagate c (propagate c (propagate c (last_tier c) 2) 1) 0 _ h

theorem five (s : List V) : eval (test c) (faces s) = false := cob_cob (triTest c) s

theorem corners {a b d e : V} (ha : c a = 0) (hb : c b = 1)
    (hd : c d = 2) (he : c e = 3) : test c [a,b,d,e] = true := by
  simp only [test,triTest,tier,cob,faces,eval,eval_cone,List.all,ha,hb,hd,he]
  rfl


def Omit (s : List V) : Prop := ∃ i : Fin 4, Missing c i.val s

theorem all_zero {u : Chain V} (h : All (Omit c) u) : eval (test c) u = false := by
  apply h.annihilate
  rintro t ⟨i,hi⟩
  exact missing_zero c (i := i) hi

/-- In this presentation the interior faces of the subdivided
tetrahedron have already been canceled. -/
def outerHom (M : Mesh V U) :=
  lin (hom M.tip ident M.transfer 3) (refineN M.bary 3 M.rounds (bd M.D))

theorem outer_eq (M : Mesh V U) : Chain.Same M.secondHom (outerHom M) :=
  (bd_refine M.bary 3 M.rounds M.D).lin_map _

theorem point_test (M : Mesh V U)
    {a b d e : V} (heq : M.D = gen [a,b,d,e])
    (ha : c a = 0) (hb : c b = 1) (hd : c d = 2) (he : c e = 3)
    (shell : All (Omit c) M.firstHom) (shell' : All (Omit c) (outerHom M))
    (safe : ∀ s, M.safe s → Omit c s) :
    M.PointTest := by
  intro Z hz
  refine ⟨a,test c,?_,?_,all_zero c shell,?_,all_zero c (hz.imp safe)⟩
  · generalize Chain.sum (Chain.sum (Chain.sum M.D M.firstHom) M.secondHom) Z = u
    clear hz
    induction u with
    | zero => trivial
    | gen s => exact five c (a :: s)
    | sum u w hu hw => exact ⟨hu,hw⟩
  · rw [heq]
    exact corners c ha hb hd he
  · exact (outer_eq M _).trans (all_zero c shell')

end Labels
end Erdos188

-- FiniteCoordinates.lean

/-!
Four-label test on actual triples over a linearly ordered field.
The four linear scores are scaled by three, so no division, square
root, floor, continuity or Archimedean hypotheses enter the test.
-/

namespace Erdos188
namespace GridGeometry


open Chain Carrier Bridge Incidence Charge Labels

abbrev P3 (R : Type) := R × R × R

variable {R U : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def w (p : P3 R) (i : Fin 4) : R :=
  if i = 0 then -(p.1 + p.2.1 + p.2.2)
  else if i = 1 then 3*p.1 else if i = 2 then 3*p.2.1 else 3*p.2.2

def sq (p q : P3 R) := (p.1 - q.1)^2 + (p.2.1 - q.2.1)^2 + (p.2.2 - q.2.2)^2

def Far (p : P3 R) : Prop :=
  p.1 ≥ 19 ∨ p.1 ≤ -19 ∨ p.2.1 ≥ 19 ∨ p.2.1 ≤ -19 ∨ p.2.2 ≥ 19 ∨ p.2.2 ≤ -19

noncomputable def winner (p : P3 R) : Fin 4 := by
  classical
  exact if w p 0 ≥ w p 1 ∧ w p 0 ≥ w p 2 ∧ w p 0 ≥ w p 3 then 0
    else if w p 1 ≥ w p 2 ∧ w p 1 ≥ w p 3 then 1
    else if w p 2 ≥ w p 3 then 2 else 3

theorem four (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  have h : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  exact h i

theorem maximal (p : P3 R) (i : Fin 4) : w p i ≤ w p (winner p) := by
  classical
  rcases four i with rfl | rfl | rfl | rfl <;> unfold winner <;> split <;> grind

section
omit [LinearOrder R] [IsStrictOrderedRing R]
theorem w0 (p : P3 R) : w p 0 = -(p.1+p.2.1+p.2.2) := rfl
theorem w1 (p : P3 R) : w p 1 = 3*p.1 := rfl
theorem w2 (p : P3 R) : w p 2 = 3*p.2.1 := rfl
theorem w3 (p : P3 R) : w p 3 = 3*p.2.2 := rfl

theorem neutral (p : P3 R) : 3*w p 0 + w p 1 + w p 2 + w p 3 = 0 := by
  rw [w0,w1,w2,w3]
  grind
end

theorem winner_nonneg (p : P3 R) : 0 ≤ w p (winner p) := by
  have e := neutral p
  have a := maximal p 0
  have b := maximal p 1
  have c := maximal p 2
  have d := maximal p 3
  grind

def Line (t : List (P3 R)) : Prop :=
  ∃ x y : R, ∀ q ∈ t, q.1=x ∧ q.2.1=y

theorem line_omit {t : List (P3 R)} (h : Line t) : Omit winner t := by
  classical
  obtain ⟨x,y,eq⟩ := h
  by_cases hxy : y ≤ x
  · refine ⟨2,?_⟩
    intro q hq he
    have hw : winner q = 2 := Fin.ext he
    obtain ⟨a,b⟩ := eq q hq
    unfold winner at hw
    rw [w1,w2,a,b] at hw
    split at hw <;> grind
  · refine ⟨1,?_⟩
    intro q hq he
    have hw : winner q = 1 := Fin.ext he
    obtain ⟨a,b⟩ := eq q hq
    unfold winner at hw
    rw [w1,w2,a,b] at hw
    split at hw <;> grind


def firstCorner (n : R) : P3 R := (-2*n,-2*n,-2*n)
def xCorner (n : R) : P3 R := (10*n,-2*n,-2*n)
def yCorner (n : R) : P3 R := (-2*n,10*n,-2*n)
def zCorner (n : R) : P3 R := (-2*n,-2*n,10*n)

def tetra (n : R) : Chain (P3 R) := gen [firstCorner n, xCorner n, yCorner n, zCorner n]

theorem winning_corners (n : R) (hn : 40 < n) :
    winner (firstCorner n) = 0 ∧ winner (xCorner n) = 1 ∧
    winner (yCorner n) = 2 ∧ winner (zCorner n) = 3 := by
  classical
  unfold winner
  simp only [w0,w1,w2,w3,firstCorner,xCorner,yCorner,zCorner]
  refine ⟨?_,?_,?_,?_⟩ <;> grind

def InList {A : Type} (P : A → Prop) (t : List A) : Prop := ∀ p ∈ t, P p
def InWall (n : R) (i : Fin 4) := InList (fun p : P3 R => w p i = -6*n)
def Wall (n : R) (t : List (P3 R)) := ∃ i, InWall n i t

section
omit [LinearOrder R] [IsStrictOrderedRing R]

theorem wall_faces (n : R) : All (Wall n) (bd (tetra n)) := by
  change Wall n [xCorner n, yCorner n, zCorner n] ∧
    Wall n [firstCorner n,yCorner n,zCorner n] ∧
    Wall n [firstCorner n,xCorner n,zCorner n] ∧
    Wall n [firstCorner n,xCorner n,yCorner n] ∧ True
  refine ⟨⟨0,?_⟩,⟨1,?_⟩,⟨2,?_⟩,⟨3,?_⟩,trivial⟩
  all_goals
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl <;>
      simp only [w0,w1,w2,w3,firstCorner,xCorner,yCorner,zCorner] <;> grind

end

theorem neg_omit {t : List (P3 R)} (i : Fin 4)
    (h : InList (fun q => w q i < 0) t) : Omit winner t := by
  refine ⟨i,?_⟩
  intro q hq he
  have hw : winner q = i := Fin.ext he
  have ok := winner_nonneg q
  rw [hw] at ok
  have neg := h q hq
  grind




def plus (p q : P3 R) : P3 R := (p.1+q.1,p.2.1+q.2.1,p.2.2+q.2.2)

def times (r : R) (p : P3 R) : P3 R := (r*p.1,r*p.2.1,r*p.2.2)

def pointsum : List (P3 R) → P3 R
  | [] => (0,0,0)
  | p::t => plus p (pointsum t)

def mean (t : List (P3 R)) := times (t.length : R)⁻¹ (pointsum t)

section
omit [LinearOrder R] [IsStrictOrderedRing R]

theorem w_plus (p q : P3 R) (i : Fin 4) : w (plus p q) i = w p i + w q i := by
  rcases four i with rfl | rfl | rfl | rfl <;> simp only [w0,w1,w2,w3,plus] <;> grind

theorem w_times (r : R) (p : P3 R) (i : Fin 4) : w (times r p) i = r * w p i := by
  rcases four i with rfl | rfl | rfl | rfl <;> simp only [w0,w1,w2,w3,times] <;> grind

theorem sum_on_wall (n : R) (i : Fin 4) (t : List (P3 R)) (h : InWall n i t) :
    w (pointsum t) i = (t.length : R) * (-6*n) := by
  induction t with
  | nil =>
    rcases four i with rfl | rfl | rfl | rfl <;>
      simp only [pointsum,List.length_nil,w0,w1,w2,w3] <;> grind
  | cons a t ih =>
    have ht : InWall n i t := fun p hp => h p (.tail _ hp)
    rw [pointsum,w_plus,h a (.head _),ih ht,List.length_cons, Erdos188.OrderFacts.rule_natCast_succ]
    grind

end

theorem len_nonzero {A : Type} {t : List A} (h : t ≠ []) : (t.length : R) ≠ 0 := by
  cases t with
  | nil => exact False.elim (h rfl)
  | cons a l =>
    rw [List.length_cons,Erdos188.OrderFacts.rule_natCast_succ]
    have k := Erdos188.OrderFacts.rule_natCast_nonneg (R := R) (a := l.length)
    grind

theorem mean_on_wall (n : R) (i : Fin 4) (t : List (P3 R))
    (hne : t ≠ []) (h : InWall n i t) : w (mean t) i = -6*n := by
  rw [mean,w_times,sum_on_wall n i t h]
  have nz := len_nonzero (R := R) hne
  have eq := Erdos188.OrderFacts.rule_inv_mul_cancel nz
  grind

theorem subdiv_on_wall {n : R} {i : Fin 4} {k : Nat} {c : Chain (P3 R)}
    (h : All (fun t => t.length = k ∧ InWall n i t) c) (m : Nat) :
    All (fun t => t.length = k ∧ InWall n i t) (refineN mean k m c) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [refineN]
    apply ih.linear
    intro s hs
    apply (sd_flag mean s k hs.1).imp
    intro t ht
    refine ⟨ht.length.trans hs.1,?_⟩
    intro v hv
    obtain ⟨r,hr,hne,rfl⟩ := ht.vertex hv
    exact mean_on_wall n i r hne (fun p hp => hs.2 p (hr.subset hp))

theorem refined_walls (n : R) (m : Nat) :
    All (fun t => t.length = 3 ∧ Wall n t) (refineN mean 3 m (bd (tetra n))) := by
  have layer : Layer 3 (bd (tetra n)) :=
    Layer.boundary (show Layer 4 (tetra n) from rfl)
  have hs := All.both layer (wall_faces n)
  generalize bd (tetra n) = c at hs ⊢
  induction c with
  | zero => rw [refine_zero]; trivial
  | gen t =>
    obtain ⟨ht,i,hi⟩ := show t.length = 3 ∧ Wall n t from hs
    have small : All (fun r => r.length = 3 ∧ InWall n i r) (gen t) := ⟨ht,hi⟩
    exact (subdiv_on_wall small m).imp (fun s h => ⟨h.1,i,h.2⟩)
  | sum u v hu hv =>
    rw [refine_add]
    exact ⟨hu hs.1,hv hs.2⟩


def Tip (p : List (P3 R) → P3 R) : Prop := ∀ s, s ≠ [] → p s ∈ s

def Under (F : Nat → List (P3 R) → Chain (P3 R)) (i : Fin 4) (s : List (P3 R)) : Prop :=
  ∀ t, t.Sublist s → t ≠ [] → All (InList (fun q => w q i < 0)) (F t.length t)

theorem subdiv_under {n : R} (hn : 40 < n) (m : Nat)
    {s : List (P3 R)} {i : Fin 4} (h : InWall n i s) :
    Under (subdiv mean m) i s := by
  intro t ht _
  have sub : InWall n i t := fun p hp => h p (ht.subset hp)
  have ht' : All (fun r => r.length = t.length ∧ InWall n i r) (gen t) := ⟨rfl,sub⟩
  apply (subdiv_on_wall ht' m).imp
  intro r hr q hq
  have e := hr.2 q hq
  grind

theorem hom_inside {n : R} (hn : 40 < n) {tip : List (P3 R) → P3 R} (p : Tip tip)
    (F : Nat → List (P3 R) → Chain (P3 R)) {i : Fin 4} {k : Nat} {s : List (P3 R)}
    (h : InWall n i s) (len : s.length = k) (hF : Under F i s) :
    All (InList (fun q => w q i < 0)) (hom tip ident F k s) := by
  induction k generalizing s with
  | zero => trivial
  | succ k ih =>
    have ne : s ≠ [] := by intro e; simp [e] at len
    have neg (q : P3 R) (hq : q ∈ s) : w q i < 0 := by
      have e := h q hq
      grind
    have apex := neg _ (p s ne)
    have hs := hF s (List.Sublist.refl _) ne
    rw [len] at hs
    rw [hom]
    have sides : All (InList (fun q => w q i < 0)) (lin (hom tip ident F k) (faces s)) := by
      apply (face_control s).linear
      intro t ht
      have sub : InWall n i t := fun q hq => h q (ht.1.subset hq)
      exact ih sub (Nat.succ.inj (ht.2.symm.trans len))
        (fun r hr => hF r (hr.trans ht.1))
    apply All.cone (P := InList (fun q => w q i < 0)) _ _
    · intro t ht q hq
      rcases List.mem_cons.mp hq with eq | eq
      · exact eq ▸ apex
      · exact ht q eq
    · exact ⟨⟨neg,hs⟩,sides⟩

theorem first_omits {M : Mesh (P3 R) U} {n : R} (hn : 40 < n)
    (big : M.D = tetra n) (center : M.bary = mean) (tip : Tip M.tip) :
    All (Omit winner) M.firstHom := by
  unfold Mesh.firstHom
  rw [big,center]
  have layer : Layer 3 (bd (tetra n)) :=
    Layer.boundary (show Layer 4 (tetra n) from rfl)
  apply (All.both layer (wall_faces n)).linear
  rintro s ⟨len,i,hs⟩
  exact (hom_inside hn tip _ hs len (subdiv_under hn M.rounds hs)).imp
    (fun _ h => neg_omit i h)

end GridGeometry
end Erdos188

/-!
Finite disjoint grouping of the subdivided tetrahedron and the
pointwise transfer hypotheses sufficient for coarse-star cancellation.
-/
namespace Erdos188
namespace Grouping
open Chain Carrier Bridge Incidence Charge GridGeometry




variable {V U : Type}

def keep (p : List V → Bool) : Chain V → Chain V :=
  lin (fun t => if p t then gen t else zero)

theorem keep_all {d : Chain V} {P Q : List V → Prop} {p : List V → Bool}
    (h : All P d) (f : ∀ t, P t → p t = true → Q t) : All Q (keep p d) := by
  apply h.linear
  intro t ht
  cases e : p t with
  | true => exact f t ht e
  | false => trivial

theorem keep_split (p : List V → Bool) (d : Chain V) :
    (Chain.Same (((Chain.sum (keep p d) (keep (fun t => !p t) d)))) (d)) := by
  induction d with
  | zero => exact add_zero _
  | gen t =>
    intro f
    unfold keep
    cases h : p t <;> simp [lin,eval,h]
  | sum u v hu hv =>
    intro f
    change ((eval f (keep p u) ^^ eval f (keep p v)) ^^
      (eval f (keep (fun t => !p t) u) ^^ eval f (keep (fun t => !p t) v))) =
      (eval f u ^^ eval f v)
    rw [← hu f,← hv f]
    simp only [eval,Bool.xor_assoc]
    rw [Bool.xor_left_comm (eval f (keep p v))]

theorem keep_unaffected {p q : List V → Bool} {d : Chain V}
    (h : All (fun t => p t = true → q t = true → False) d) :
    keep p (keep (fun t => !q t) d) = keep p d := by
  induction d with
  | zero => rfl
  | gen t =>
    change p t = true → q t = true → False at h
    cases hp : p t <;> cases hq : q t <;>
      simp [keep,lin,hp,hq] at h ⊢
  | sum a b ha hb =>
    exact congrArg (fun z => (Chain.sum (z) (keep p (keep (fun t => !q t) b)))) (ha h.1) |>.trans
      (congrArg (fun z => (Chain.sum (keep p a) (z))) (hb h.2))

def Groups (d : Chain V) (ok : Chain V → Prop) : Prop :=
  ∃ l : List (Chain V), (Chain.Same (l.foldr Chain.sum zero) (d)) ∧ ∀ g ∈ l, ok g

theorem combine {ok : Chain V → Prop} {a b : Chain V}
    (ha : Groups a ok) (hb : Groups b ok) : Groups ((Chain.sum (a) (b))) ok := by
  obtain ⟨x,hx,ox⟩ := ha
  obtain ⟨y,hy,oy⟩ := hb
  refine ⟨x++y,?_,?_⟩
  · apply Same.trans _ (hx.add hy)
    clear hx hy ox oy
    induction x with
    | nil =>
      intro f
      exact (Bool.false_xor _).symm
    | cons v x ih =>
      intro f
      simp only [List.cons_append,List.foldr,eval]
      rw [ih f,eval,Bool.xor_assoc]
  · intro g hg
    exact (List.mem_append.mp hg).elim (ox g) (oy g)

theorem single {ok : Chain V → Prop} {d : Chain V}
    (h : ok d) : Groups d ok :=
  ⟨[d],add_zero _,by simpa using h⟩

theorem singles {ok : Chain V → Prop} {d : Chain V}
    (h : All (fun t => ok (gen t)) d) : Groups d ok := by
  induction d with
  | zero => exact ⟨[],.refl _,by simp⟩
  | gen t => exact single h
  | sum a b ha hb => exact combine (ha h.1) (hb h.2)

def Disjoint (sel : U → List V → Bool) (windows : List U) (t : List V) : Prop :=
  ∀ u ∈ windows, ∀ v ∈ windows, sel u t = true → sel v t = true → u = v

/-- Group all tetrahedra in one prescribed compact-open window together;
the residual tetrahedra remain singleton lists. Construction uses actual
ordered lists, so it also works for degenerate and repeated simplices. -/
theorem partition {d : Chain V} {ok : Chain V → Prop}
    (sel : U → List V → Bool) (windows : List U) (nd : windows.Nodup)
    (disj : All (Disjoint sel windows) d)
    (inside : ∀ u ∈ windows, ok (keep (sel u) d))
    (outside : All (fun t => (∀ u ∈ windows, sel u t = false) → ok (gen t)) d) :
    Groups d ok := by
  induction windows generalizing d with
  | nil => exact singles (outside.imp (fun _ h => h (by simp)))
  | cons u l ih =>
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp nd
    let re := keep (fun t => !sel u t) d
    have dr : All (Disjoint sel l) re := by
      apply keep_all disj
      intro t ht _ a ha b hb
      exact ht a (.tail _ ha) b (.tail _ hb)
    have ins (v : U) (h : v ∈ l) : ok (keep (sel v) re) := by
      have hv : All (fun t => sel v t = true → sel u t = true → False) d := by
        apply disj.imp
        intro t ht x y
        exact fresh ((ht v (.tail _ h) u (.head _) x y) ▸ h)
      unfold re
      rw [keep_unaffected hv]
      exact inside v (.tail _ h)
    have ext' : All (fun t => (∀ v ∈ l, sel v t = false) → ok (gen t)) re := by
      apply keep_all outside
      intro t ht h k
      apply ht
      intro v hv
      rcases List.mem_cons.mp hv with e | e
      · subst v
        simpa using h
      · exact k v e
    have g := combine (single (inside u (.head _))) (ih nodup dr ins ext')
    obtain ⟨xs,hx,ox⟩ := g
    exact ⟨xs,hx.trans (keep_split _ _),ox⟩


theorem mask_eq (M : Mesh V U) (d : Chain V) (u : U) :
    lin M.face (bd (keep (M.sel u) d)) = lin (M.part u) d := by
  induction d with
  | zero => rfl
  | gen t =>
    simp only [keep,lin,Mesh.part]
    cases M.sel u t <;> rfl
  | sum x y hx hy =>
    change ((Chain.sum (lin _ (bd (keep _ x))) (lin _ (bd (keep _ y))))) = _
    rw [hx,hy]
    rfl

variable {R : Type}
def key (p : P3 R) := (p.1,p.2.1)

def fix (z : R) (p : R × R) : P3 R := (p.1,p.2,z)

def apex (z : R) := lineTip key (fix z) (z,z,z)

theorem same_line {t : List (P3 R)} (h : Line t) (z : R) :
    Line (apex z t :: t) := by
  cases t with
  | nil => exact ⟨z,z,by simp [apex,lineTip]⟩
  | cons v t =>
    obtain ⟨x,y,all⟩ := h
    refine ⟨x,y,?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with he | he
    · subst q
      exact all v (.head _)
    · exact all q he

theorem inherited_apex (z : R) {t : List (P3 R)}
    (h : 2 ≤ t.length ∧ Line t) :
    All (fun r => apex z r = apex z t) (faces t) := by
  obtain ⟨n,x,y,eq⟩ := h
  apply vertical_face key (fix z) (z,z,z) t (x,y) n
  intro v hv
  exact Prod.ext (eq v hv).1 (eq v hv).2

def Transferred (M : Mesh V U) (f : List V) : Prop :=
  (Chain.Same (bd (M.transfer 3 f)) (lin (M.transfer 2) (faces f)))

def Glue (M : Mesh (P3 R) U) (line : List (P3 R) → Chain (P3 R))
    (lift : List Nat → Chain (P3 R)) (f : List (P3 R)) : Prop :=
  ((Chain.Same (M.transfer 3 f) (((Chain.sum (lin lift (M.face f)) (line f)))))) ∧
    All (fun t => 2 ≤ t.length ∧ Line t) (line f)

theorem star_from_faces {M : Mesh (P3 R) U} {d : Chain (P3 R)}
    (z : R) (line : List (P3 R) → Chain (P3 R)) (lift : List Nat → Chain (P3 R))
    (safe : ∀ t, Line t → M.safe t)
    (h : All (Glue M line lift) (bd d)) : M.Star d := by
  have on : All (fun t => 2 ≤ t.length ∧ Line t) (lin line (bd d)) :=
    h.linear (fun _ e => e.2)
  exact ⟨lift,line,apex z,h.imp (fun _ e => e.1),
    on.imp (fun _ e => inherited_apex z e),
    on.imp (fun _ e => safe _ (same_line e.2 z))⟩

theorem inside_group {M : Mesh (P3 R) U} {windows : List U}
    (z : R) (line : List (P3 R) → Chain (P3 R)) (lift : List Nat → Chain (P3 R))
    (safe : ∀ t, Line t → M.safe t) (u : U) (hu : u ∈ windows)
    (trans : All (fun t => All (Transferred M) (faces t)) M.grid)
    (tags : All (fun t => M.sel u t = true → All (Glue M line lift) (faces t)) M.grid) :
    M.Group windows (keep (M.sel u) M.grid) := by
  have h₁ : All (fun t => All (Transferred M) (faces t)) (keep (M.sel u) M.grid) :=
    keep_all trans (fun _ h _ => h)
  have h₂ : All (fun t => All (Glue M line lift) (faces t)) (keep (M.sel u) M.grid) :=
    keep_all tags (fun _ h e => h e)
  refine ⟨h₁.linear (fun _ h => h),.inr
    ⟨star_from_faces z line lift safe (h₂.linear (fun _ h => h)),.inr ⟨u,hu,?_⟩⟩⟩
  rw [mask_eq]
  exact .refl _



variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def TinyStar (M : Mesh (P3 R) U) (line : List (P3 R) → Chain (P3 R))
    (t : List (P3 R)) : Prop :=
  ∃ lift, All (Glue M line lift) (faces t)

end Grouping
end Erdos188

/-!
Compact-open cuts from actual geometric witnesses. A tetrahedron
with zero selected coordinate may have a star point not in the
corresponding carrier. We therefore use a small ambient thickening,
rather than evaluating the cut at an unsupported star point.
-/

namespace Erdos188
namespace Cuts

open Chain Carrier Bridge Incidence Charge GridGeometry Grouping

variable {R U : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def Thick (H : P3 R → Prop) (r : R) (p : P3 R) : Prop :=
  ∃ q, H q ∧ sq q p ≤ r

def Separated (S H : P3 R → Prop) (r : R) : Prop :=
  ∀ p q, H p → S q → ¬ H q → 4*r < sq p q

theorem sq_tri (p q z : P3 R) (r : R) (h : sq p z ≤ r) (k : sq q z ≤ r) :
    sq p q ≤ 4*r := by
  have a := Erdos188.OrderFacts.rule_sq_nonneg (a:= p.1 + q.1 - 2*z.1)
  have b := Erdos188.OrderFacts.rule_sq_nonneg (a:= p.2.1 + q.2.1 - 2*z.2.1)
  have c := Erdos188.OrderFacts.rule_sq_nonneg (a:= p.2.2 + q.2.2 - 2*z.2.2)
  unfold GridGeometry.sq at h k ⊢
  grind

theorem thick_iff {p q : P3 R} {S H : P3 R → Prop} {r : R}
    (sep : Separated S H r) (sq' : sq q p ≤ r) (hq : S q) :
    Thick H r p ↔ H q := by
  constructor
  · rintro ⟨y,hy,k⟩
    apply Classical.byContradiction
    intro bad
    have h := sep y q hy hq bad
    have u := sq_tri y q p r k sq'
    grind
  · exact fun h => ⟨q,h,sq'⟩

def Image (R : Type) := List (P3 R) → P3 R

def CarrierAt (act : P3 R → Nat → Prop) (t : Tag) (p : P3 R) : Prop :=
  ∀ v ∈ t.word, act p v

def High (act : P3 R → Nat → Prop) (p : P3 R) : Prop :=
  (act p 0 ∧ act p 2 ∧ act p 4 ∧ act p 6) ∨
  (act p 1 ∧ act p 3 ∧ act p 5 ∧ act p 7)

def UnionOn (A : U → P3 R → Prop) (a b c : U) : Prop :=
  (∀ p, A c p ↔ A a p ∨ A b p) ∧ (∀ p, A a p → ¬A b p)

end Cuts
end Erdos188

/-!
One fixed tetrahedron, with the slope of the right-hand semicircle
as third coordinate. No angular lift, growing domain or common splitting
hypothesis on a vertical correction is used.
-/

namespace Erdos188
namespace Fixed

open Chain Carrier Bridge Incidence Charge GridGeometry Grouping Labels
open Cuts (sq_tri Thick Separated thick_iff CarrierAt High UnionOn Image)




variable {R U : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def TransferNear (p q : P3 R) : Prop :=
  p.1-10 ≤ q.1 ∧ q.1≤p.1+10 ∧ p.2.1-10 ≤q.2.1 ∧ q.2.1≤p.2.1+10 ∧
  -5000 ≤ q.2.2 ∧ q.2.2 ≤ 5000 ∧
  (3 ≤ p.2.2 → q.2.2=5000) ∧ (p.2.2 ≤ -3 → q.2.2=-5000)

def OuterSide (p : P3 R) : Prop :=
  p.1 ≤ -1900 ∨ p.2.1 ≤ -1900 ∨ p.2.2 ≤ -1900 ∨ 5900 ≤ p.1+p.2.1+p.2.2

def Inside (p : P3 R) : Prop :=
  -2000 ≤ p.1 ∧ -2000 ≤ p.2.1 ∧ -2000 ≤ p.2.2 ∧ p.1+p.2.1+p.2.2 ≤ 6000

theorem upper (p q : P3 R) (h : TransferNear p q)
    (a : -2000 ≤ p.1) (b : -2000 ≤ p.2.1)
    (u : 5900 ≤ p.1+p.2.1+p.2.2) : w q 0 < 0 := by
  rw [w0]
  unfold TransferNear at h
  by_cases h' : 3 ≤ p.2.2 <;> grind

theorem side_wall {p q : P3 R} {i : Fin 4}
    (d : Inside p) (wall : w p i = -6*1000) (near : TransferNear p q) :
    w q i < 0 := by
  rcases four i with rfl | rfl | rfl | rfl
  · rw [w0] at wall
    exact upper p q near d.1 d.2.1 (by grind)
  · rw [w1] at wall ⊢
    unfold TransferNear at near
    grind
  · rw [w2] at wall ⊢
    unfold TransferNear at near
    grind
  · rw [w3] at wall ⊢
    unfold TransferNear at near
    grind

theorem outside_direction {p : P3 R} (h : OuterSide p) :
    ∃ i, w p i < 0 ∧ ∀ q, TransferNear p q → w q i < 0 := by
  by_cases hx : p.1 ≤ -1900
  · refine ⟨1, by rw [w1]; grind, ?_⟩
    intro q n
    rw [w1]
    unfold TransferNear at n
    grind
  by_cases hy : p.2.1 ≤ -1900
  · refine ⟨2, by rw [w2]; grind, ?_⟩
    intro q n
    rw [w2]
    unfold TransferNear at n
    grind
  by_cases hz : p.2.2 ≤ -1900
  · refine ⟨3, by rw [w3]; grind, ?_⟩
    intro q n
    rw [w3]
    unfold TransferNear at n
    grind
  unfold OuterSide at h
  have sum : 5900 ≤ p.1 + p.2.1 + p.2.2 := by grind
  exact ⟨0, by rw [w0]; grind, fun q n => upper p q n (by grind) (by grind) sum⟩

def Peripheral (t : List (P3 R)) : Prop :=
  ∃ p, OuterSide p ∧ InList (fun q => q=p ∨ TransferNear p q) t

theorem peripheral_omit {t : List (P3 R)} (h : Peripheral t) : Omit winner t := by
  obtain ⟨p,side,near⟩ := h
  obtain ⟨i,neg,far⟩ := outside_direction side
  apply neg_omit i
  intro q hq
  rcases near q hq with eq | close
  · exact eq.symm ▸ neg
  · exact far q close

def CloseSide (F : Nat → List (P3 R) → Chain (P3 R)) (s : List (P3 R)) : Prop :=
  ∀ t, t.Sublist s → t ≠ [] →
    All (InList (fun q => ∃ p ∈ t, Inside p ∧ TransferNear p q)) (F t.length t)

theorem second_omits {M : Mesh (P3 R) U}
    (big : M.D = tetra 1000) (center : M.bary = mean) (tip : Tip M.tip)
    (close : All (CloseSide M.transfer) (refineN M.bary 3 M.rounds (bd M.D))) :
    All (Omit winner) (outerHom M) := by
  unfold outerHom
  rw [big,center] at close ⊢
  apply ((refined_walls 1000 M.rounds).both close).linear
  rintro s ⟨⟨len,i,hs⟩,hc⟩
  have under : Under M.transfer i s := by
    intro t ht hne
    apply (hc t ht hne).imp
    intro r hr q hq
    obtain ⟨p,hp,d,n⟩ := hr q hq
    exact side_wall d (hs p (ht.subset hp)) n
  exact (hom_inside (by grind) tip _ hs len under).imp (fun _ h => neg_omit i h)

def OuterControl (M : Mesh (P3 R) U) : Prop :=
  M.D = tetra 1000 ∧ M.bary = mean ∧ Tip M.tip ∧
    All (CloseSide M.transfer) (refineN M.bary 3 M.rounds (bd M.D)) ∧
    ∀ t, M.safe t → Line t ∨ Peripheral t

theorem geometric_test (M : Mesh (P3 R) U) (h : OuterControl M) : M.PointTest := by
  obtain ⟨big,center,tip,close,safe⟩ := h
  have hn : (40:R) < 1000 := by grind
  obtain ⟨a,b,c,d⟩ := winning_corners 1000 hn
  exact point_test winner M big a b c d
    (first_omits hn big center tip) (second_omits big center tip close)
    (fun s hs => (safe s hs).elim line_omit peripheral_omit)

section
omit [IsStrictOrderedRing R]
def PeripheralPiece (M : Mesh (P3 R) U) (t : List (P3 R)) : Prop :=
  ∃ p, OuterSide p ∧ All (fun f => All (InList (TransferNear p))
    (M.transfer 3 f)) (faces t)

/-- Common-star labels are needed for one tetrahedron at a time when
its temporal cycle vanishes. Far-away nonzero cycles need no common
star with one another. -/
theorem outside_group {M : Mesh (P3 R) U} {windows : List U}
    (line : List (P3 R) → Chain (P3 R)) {t : List (P3 R)}
    (safe : ∀ t, Line t ∨ Peripheral t → M.safe t)
    (trans : All (Transferred M) (faces t)) (hs : TinyStar M line t)
    (far : ¬(Chain.Same (M.atom t) (zero)) → PeripheralPiece M t) :
    M.Group windows (gen t) := by
  refine ⟨trans,?_⟩
  by_cases h : (Chain.Same (M.atom t) (zero))
  · obtain ⟨lift,gl⟩ := hs
    exact .inr ⟨star_from_faces 0 line lift (fun r e => safe r (.inl e)) gl,.inl h⟩
  · obtain ⟨p,hp,close⟩ := far h
    refine .inl ⟨p,?_⟩
    apply close.linear
    intro f hf
    apply hf.imp
    intro r hr
    apply safe
    refine .inr ⟨p,hp,?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with he | he
    · exact .inl he
    · exact .inr (hr q he)

/-- Face-by-face hypotheses on one mesh. The only shared lifts are on
preselected compact-open stars, and the simultaneous lift on each
individual tetrahedron. Neither a grouped decomposition nor the
noncancellation of a component is required. -/
def LocalGroups (M : Mesh (P3 R) U) (windows : List U) : Prop :=
  windows.Nodup ∧ All (Disjoint M.sel windows) M.grid ∧
  (∀ t, Line t ∨ Peripheral t → M.safe t) ∧
  All (fun t => All (Transferred M) (faces t)) M.grid ∧
  ∃ line : List (P3 R) → Chain (P3 R),
    All (TinyStar M line) M.grid ∧
    (∀ u ∈ windows, ∃ lift, All (fun t =>
      M.sel u t = true → All (Glue M line lift) (faces t)) M.grid) ∧
    All (fun t => (∀ u ∈ windows, M.sel u t = false) →
      ¬(Chain.Same (M.atom t) (zero)) → PeripheralPiece M t) M.grid

theorem groups_from_local {M : Mesh (P3 R) U} {windows : List U}
    (h : LocalGroups M windows) : Groups M.grid (M.Group windows) := by
  obtain ⟨nd,dis,safe,tr,line,singleStar,shared,far⟩ := h
  apply partition M.sel windows nd dis
  · intro u hu
    obtain ⟨lift,ht⟩ := shared u hu
    exact inside_group 0 line lift (fun t e => safe t (.inl e)) u hu tr ht
  · apply ((tr.both singleStar).both far).imp
    rintro t ⟨⟨ht,hs⟩,hf⟩ no
    exact outside_group line safe ht hs (hf no)

end

def LocalGeometry (M : Mesh (P3 R) U) (windows : List U) : Prop :=
  All (Compatible ident M.transfer 3) (bd M.grid) ∧ OuterControl M ∧
    LocalGroups M windows

theorem local_to_top {M : Mesh (P3 R) U} {windows : List U}
    (h : LocalGeometry M windows) : M.TopData windows :=
  ⟨h.1,geometric_test M h.2.1,groups_from_local h.2.2⟩


def WallPoint (p : P3 R) := ∃ i, w p i = -6*1000

def Gap (H : P3 R → Prop) (r : R) : Prop :=
  ∀ p q, H p → WallPoint q → r < sq p q

/-- The three geometric requirements for a triangle coordinate. The
face witness is defined once per ordered face; star points may be
chosen independently for different tetrahedra. -/
def Witnesses (M : Mesh (P3 R) U) (u : U) (t : Tag) (S H : P3 R → Prop)
    (r : R) : Prop :=
  ∃ (star face : Image R), M.D = tetra 1000 ∧ M.bary = mean ∧
    All (fun d =>
      (coeff (M.atom d) t.word = true → S (star d) ∧
        (M.sel u d = true ↔ H (star d))) ∧
      All (fun f => coeff (M.face f) t.word = true →
        S (face f) ∧ sq (face f) (star d) ≤ r) (faces d)) M.grid ∧
    All (fun f => coeff (M.face f) t.word = true →
      ∃ p ∈ f, sq (face f) p ≤ r)
      (refineN mean 3 M.rounds (bd (tetra 1000)))

theorem geometric_cut (M : Mesh (P3 R) U) (u : U) (t : Tag) {S H : P3 R → Prop}
    {r : R} (pos : 0 ≤ r) (sep : Separated S H r) (bound : Gap H r)
    (data : Witnesses M u t S H r) : M.CutData u t := by
  classical
  obtain ⟨star,face,big,center,grid,outer⟩ := data
  let flag (f : List (P3 R)) := decide (H (face f)) && coeff (M.face f) t.word
  let shell := refineN mean 3 M.rounds (bd (tetra (1000:R)))
  refine ⟨flag,shell,?_,?_,?_⟩
  · unfold Mesh.grid
    rw [center,big]
    exact bd_refine _ _ _ _
  · apply ((refined_walls 1000 M.rounds).both outer).imp
    rintro f ⟨⟨_,i,hf⟩,near⟩
    unfold flag
    cases e : coeff (M.face f) t.word with
    | false => exact Bool.and_false _
    | true =>
      obtain ⟨p,hp,close⟩ := near e
      have miss : ¬ H (face f) := by
        intro hh
        have hh' := bound (face f) p hh ⟨i,hf p hp⟩
        grind
      simp [miss]
  · apply grid.imp
    rintro d ⟨active,faces'⟩
    refine ⟨decide (Thick H r (star d)),?_,?_⟩
    · apply faces'.imp
      intro f hf
      unfold flag
      cases e : coeff (M.face f) t.word with
      | false => simp
      | true =>
        obtain ⟨sf,near⟩ := hf e
        have eq := propext (thick_iff sep near sf)
        simp [eq]
    · intro h
      obtain ⟨sd,hsel⟩ := active h
      have near : GridGeometry.sq (star d) (star d) ≤ r := by unfold GridGeometry.sq; grind
      have eq := (thick_iff sep near sd).trans hsel.symm
      simp [propext eq]


/-- Compact-open traces: only agreement on the high locus inside
the carrier is needed. H and the test set may differ everywhere else. -/
def Cut (act : P3 R → Nat → Prop) (A : U → P3 R → Prop) (t : Tag) (u : U) : Prop :=
  ∃ (H : P3 R → Prop) (r : R), 0 < r ∧ Separated (CarrierAt act t) H r ∧ Gap H r ∧
    ∀ p, High act p → CarrierAt act t p → (A u p ↔ H p)

/-- Each ordered face has its own simultaneous geometric witness for
each occurring triangle. The star of a tetrahedron supports all the
individual vertices of its temporal cycle, without asserting that
different triangles have to be mutually compatible. -/
def Realized (M : Mesh (P3 R) U) (act : P3 R → Nat → Prop)
    (A : U → P3 R → Prop) (r : R) : Prop :=
  ∃ (star : Image R) (face : Tag → Image R),
    M.D = tetra 1000 ∧ M.bary = mean ∧
    All (fun d =>
      (∀ u, M.sel u d = true ↔ A u (star d)) ∧
      All (fun s => ∀ v ∈ s, act (star d) v) (M.atom d) ∧
      All (fun f => ∀ t : Tag, coeff (M.face f) t.word = true →
        CarrierAt act t (face t f) ∧ sq (face t f) (star d) ≤ r) (faces d)) M.grid ∧
    All (fun f => ∀ t : Tag, coeff (M.face f) t.word = true →
      ∃ p ∈ f, sq (face t f) p ≤ r)
      (refineN mean 3 M.rounds (bd (tetra 1000)))

section
omit [IsStrictOrderedRing R]
theorem selected_add {M : Mesh (P3 R) U} {act : P3 R → Nat → Prop}
    {A : U → P3 R → Prop} {r : R} (h : Realized M act A r)
    {a b c : U} (u : UnionOn A a b c) : M.AddOn a b c := by
  obtain ⟨star,_,_,_,grid,_⟩ := h
  apply grid.imp
  rintro d ⟨sel,_⟩
  have e : M.sel c d = true ↔ M.sel a d = true ∨ M.sel b d = true :=
    (sel c).trans ((u.1 _).trans (or_congr (sel a).symm (sel b).symm))
  have ne : M.sel a d = true → M.sel b d = true → False :=
    fun x y => u.2 _ ((sel a).mp x) ((sel b).mp y)
  cases ha : M.sel a d <;> cases hb : M.sel b d <;>
    cases hc : M.sel c d <;> simp [ha,hb,hc] at e ne ⊢

theorem realized_witnesses {M : Mesh (P3 R) U} {act : P3 R → Nat → Prop}
    {A : U → P3 R → Prop} {r : R} (h : Realized M act A r)
    (admissible : M.Admissible) {u : U} {t : Tag} {H : P3 R → Prop}
    (eq : ∀ p, High act p → CarrierAt act t p → (A u p ↔ H p)) :
    Witnesses M u t (CarrierAt act t) H r := by
  obtain ⟨star,face,big,center,grid,outer⟩ := h
  refine ⟨star,face t,big,center,?_ ,outer.imp (fun _ h' => h' t)⟩
  apply (grid.both admissible).imp
  rintro d ⟨⟨sel,tags,real⟩,good⟩
  refine ⟨?_,real.imp (fun _ e => e t)⟩
  intro ht
  have carrier : CarrierAt act t (star d) := detected tags ht
  have leg : All Legal (M.atom d) := good.linear (fun _ e => e.1)
  have cyc : Chain.Same (bd (M.atom d)) zero :=
    face_cycle M.path M.face (gen d) (good.imp (fun _ e => e.2))
  have nz : ¬Chain.Same (M.atom d) zero := by
    intro z
    have ef : coeff (M.atom d) t.word = false := z _
    rw [ht] at ef
    contradiction
  have high : High act (star d) := pure_or_mixed leg cyc nz (act (star d)) tags
  exact ⟨carrier,(sel u).trans (eq _ high carrier)⟩
end

def Refines (M : Nat → Mesh (P3 R) U) (act : P3 R → Nat → Prop)
    (A : U → P3 R → Prop) : Prop :=
  ∀ (r : R), 0 < r → Eventually (fun n => Realized (M n) act A r)

theorem refine_cut {M : Nat → Mesh (P3 R) U} {act : P3 R → Nat → Prop}
    {A : U → P3 R → Prop} (fine : Refines M act A)
    (valid : Eventually (fun n => (M n).Admissible))
    {u : U} {t : Tag} (cut : Cut act A t u) :
    Eventually (fun n => (M n).CutData u t) := by
  obtain ⟨H,r,pos,sep,bound,eq⟩ := cut
  apply (valid.and (fine r pos)).imp
  intro n h
  exact geometric_cut _ _ _ (by grind) sep bound (realized_witnesses h.2 h.1 eq)

/-- Main mesh-to-charge implication with cut and partition equations
now *proved* from simultaneous witnesses on each simplex, not assumed.
The resulting scalar charge kills all wall-separated compact-open
traces for every triangle of the same kind. -/
theorem fixed_mesh_to_charge (code : Nat → U) (onto : ∀ u, ∃ n, code n = u)
    (M : Nat → Mesh (P3 R) U) (windows : List U)
    (act : P3 R → Nat → Prop) (A : U → P3 R → Prop)
    (valid : Eventually (fun n => (M n).Admissible))
    (local' : Eventually (fun n => LocalGeometry (M n) windows))
    (fine : Refines M act A) :
    ∃ (k : Kind) (μ : U → Bool), Scalar (UnionOn A) (Cut act A) k μ := by
  apply mesh_to_charge code onto M windows _ _ valid
    (local'.imp (fun _ h => local_to_top h))
  · intro a b c h
    exact (fine 1 (by grind)).imp (fun _ r => selected_add r h)
  · exact fun _ _ h => refine_cut fine valid h


end Fixed
end Erdos188

/-!
Canonical tagged edge and triangle lifts for the single slope chart.
The coefficients are two-valued; all lists, including repeated vertices
and the vertical correction lists, retain their ordering.
-/

namespace Erdos188
namespace Lift
open Chain Carrier Bridge Incidence Charge GridGeometry Grouping




variable {A B V W R U : Type}

theorem lin_comp (g : List B → Chain W) (f : List A → Chain B) (c : Chain A) :
    lin g (lin f c) = lin (fun t => lin g (f t)) c := by
  induction c with
  | zero | gen => rfl
  | sum x y hx hy => rw [lin,lin,hx,hy]; rfl

theorem lin_pair (g h : List A → Chain W) (c : Chain A) :
    (Chain.Same (lin (fun t => (Chain.sum (g t) (h t))) c) (((Chain.sum (lin g c) (lin h c))))) := by
  induction c with
  | zero => exact (add_zero _).symm
  | gen => exact .refl _
  | sum x y hx hy =>
    intro f
    rw [lin,eval,hx f,hy f]
    simp only [lin,eval,Bool.xor_assoc]
    rw [Bool.xor_left_comm (eval f (lin h x))]

theorem lin_law {g : List A → Chain W} {h : List A → Chain W} {c : Chain A}
    (e : All (fun t => (Chain.Same (bd (g t)) (lin h (faces t)))) c) :
    (Chain.Same (bd (lin g c)) (lin h (bd c))) := by
  induction c with
  | zero => exact .refl _
  | gen => exact e
  | sum x y hx hy => exact (hx e.1).add (hy e.2)

theorem lin_law_plus {g h line : List A → Chain W} {c : Chain A}
    (e : All (fun t => (Chain.Same (bd (g t)) (((Chain.sum (lin h (faces t)) (line t)))))) c) :
    (Chain.Same (bd (lin g c)) (((Chain.sum (lin h (bd c)) (lin line c))))) := by
  unfold bd
  rw [lin_comp,lin_comp h]
  exact (lin_congr e).trans (lin_pair _ _ _)

theorem exchange {x p q : Chain W} (e : (Chain.Same (x) (((Chain.sum (p) (q)))))) :
    (Chain.Same (((Chain.sum (x) (q)))) (p)) := by
  intro f
  rw [eval,e f,eval,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

theorem center_cancel {x y p q : Chain W} (a : (Chain.Same (x) (p))) (b : (Chain.Same (y) (((Chain.sum (p) (q)))))) :
    (Chain.Same (((Chain.sum (x) (y)))) (q)) := by
  intro f
  rw [eval,a f,b f,eval,← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]

theorem residual {x y u p q : Chain W} (a : (Chain.Same (x) (((Chain.sum (u) (p)))))) (b : (Chain.Same (y) (((Chain.sum (u) (q)))))) :
    (Chain.Same (((Chain.sum (p) (q)))) (((Chain.sum (x) (y))))) := by
  intro f
  rw [eval,eval,a f,b f,eval,eval,Bool.xor_assoc,
    Bool.xor_left_comm (eval f p),← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]

def push (f : A → B) : Chain A → Chain B := lin (fun t => gen (t.map f))

theorem push_cone (f : A → B) (x : A) (c : Chain A) :
    push f (cone x c) = cone (f x) (push f c) := by
  induction c with
  | zero | gen => rfl
  | sum u v hu hv =>
    change (Chain.sum (push f (cone x u)) (push f (cone x v))) = _
    rw [hu,hv]
    rfl

theorem push_faces (f : A → B) (t : List A) :
    push f (faces t) = faces (t.map f) := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    change (Chain.sum (gen (t.map f)) (push f (cone x (faces t)))) = _
    rw [push_cone,ih]
    rfl

theorem push_bd (f : A → B) (c : Chain A) : bd (push f c) = push f (bd c) := by
  induction c with
  | zero => rfl
  | gen t => exact (push_faces f t).symm
  | sum u v hu hv =>
    change ((Chain.sum (bd (push f u)) (bd (push f v)))) = _
    rw [hu,hv]
    rfl

theorem len_one {s : List A} (h : s.length = 1) : ∃ x, s = [x] := by
  match s with
  | [] => contradiction
  | [x] => exact ⟨x,rfl⟩
  | x::y::t => simp at h

theorem len_two {s : List A} (h : s.length = 2) : ∃ x y, s = [x,y] := by
  match s with
  | [] | [_] => simp at h
  | [x,y] => exact ⟨x,y,rfl⟩
  | x::y::z::t => simp at h

theorem len_three {s : List A} (h : s.length = 3) : ∃ x y z, s = [x,y,z] := by
  match s with
  | [] | [_] | [_,_] => simp at h
  | [x,y,z] => exact ⟨x,y,z,rfl⟩
  | x::y::z::w::t => simp at h

theorem layer_faces {t : List A} {n : Nat} (len : t.length = n+1) :
    Layer n (faces t) :=
  Layer.boundary (c:=gen t) len

structure Raw (A V : Type) where
  label : V → A
  time : A → Nat
  path : List V → Chain A
  face : List V → Chain A

namespace Raw
variable (B : Raw A V)

def mark (s : List V) : Chain A := gen (s.map B.label)

def EdgeOK (s : List V) : Prop :=
  s.length = 2 ∧ Layer 2 (B.path s) ∧ (Chain.Same (bd (B.path s)) (lin B.mark (faces s)))

def FaceOK (s : List V) : Prop :=
  s.length = 3 ∧ All B.EdgeOK (faces s) ∧
    All (fun t => t.length = 3 ∧ Legal (t.map B.time)) (B.face s) ∧
    (Chain.Same (bd (B.face s)) (lin B.path (faces s)))

def temporalPath (s : List V) := push B.time (B.path s)
def temporalFace (s : List V) := push B.time (B.face s)

theorem temporal {s : List V} (h : B.FaceOK s) :
    All Legal (B.temporalFace s) ∧ (Chain.Same (bd (B.temporalFace s)) (lin B.temporalPath (faces s))) := by
  refine ⟨h.2.2.1.linear (fun _ e => e.2),?_⟩
  rw [temporalFace,push_bd]
  unfold temporalPath push
  rw [← lin_comp]
  exact h.2.2.2.lin_map _

end Raw


/-- Intrinsic height on a tagged edge and an auxiliary reference height
on a mesh list. The former is independent of all mesh choices. -/
structure Plan (A R : Type) where
  center : A → R × R
  height : A → A → R
  anchor : List (P3 R) → R

namespace Plan
variable (L : Plan A R)

def pos (z : R) (a : A) : P3 R := fix z (L.center a)
def placed (z : R) (s : List A) : Chain (P3 R) := gen (s.map (L.pos z))

def rail : List A → Chain (P3 R)
  | [a,b] => gen [L.pos (L.height a b) a,L.pos (L.height a b) b]
  | _ => zero

def spurs (z : R) : List A → Chain (P3 R)
  | [a,b] =>
    (Chain.sum (gen [L.pos z a,L.pos (L.height a b) a]) (gen [L.pos z b,L.pos (L.height a b) b]))
  | _ => zero

def segment (z : R) (s : List A) := (Chain.sum (L.rail s) (L.spurs z s))

theorem segment_bd (z : R) {s : List A} (n : s.length = 2) :
    (Chain.Same (bd (L.segment z s)) (lin (L.placed z) (faces s))) := by
  obtain ⟨a,b,rfl⟩ := len_two n
  intro f
  change (((f [_] ^^ (f [_] ^^ false)) ^^
    ((f [_] ^^ (f [_] ^^ false)) ^^ (f [_] ^^ (f [_] ^^ false))))) =
    (f [_] ^^ (f [_] ^^ false))
  simp only [Bool.xor_false]
  exact (show ∀ x y w z : Bool,
    ((x ^^ y) ^^ ((y ^^ w) ^^ (x ^^ z))) = (z ^^ w) by decide) _ _ _ _

def polygon (z : R) (s : List A) := lin (L.segment z) (faces s)

theorem polygon_closed (z : R) {s : List A} (n : s.length = 3) :
    (Chain.Same (bd (L.polygon z s)) (zero)) :=
  face_cycle (L.placed z) (L.segment z) (gen s)
    ((layer_faces n).imp (fun _ e => L.segment_bd z e))

def cap : List A → Chain (P3 R)
  | [a,b,c] => cone (L.pos (L.height a b) a) (L.polygon (L.height a b) [a,b,c])
  | _ => zero

def ribs : List A → Chain (P3 R)
  | [a,b,c] => lin (L.spurs (L.height a b)) (faces [a,b,c])
  | _ => zero

theorem cap_bd {s : List A} (n : s.length = 3) :
    (Chain.Same (bd (L.cap s)) (((Chain.sum (lin L.rail (faces s)) (L.ribs s))))) := by
  obtain ⟨a,b,c,rfl⟩ := len_three n
  rw [cap,ribs]
  exact (cone_fill _ (L.polygon_closed _ rfl)).trans (lin_pair _ _ _)

def Fine (t : List (P3 R)) : Prop := 2 ≤ t.length ∧ Line t

theorem same_vertical (z w : R) (a : A) : Fine [L.pos z a,L.pos w a] := by
  refine ⟨Nat.le_refl 2,(L.center a).1,(L.center a).2,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl <;> exact ⟨rfl,rfl⟩

theorem spurs_vertical (z : R) {s : List A} (n : s.length = 2) :
    All Fine (L.spurs z s) := by
  obtain ⟨a,b,rfl⟩ := len_two n
  exact ⟨L.same_vertical _ _ _,L.same_vertical _ _ _⟩

theorem ribs_vertical {s : List A} (n : s.length = 3) : All Fine (L.ribs s) := by
  obtain ⟨a,b,c,rfl⟩ := len_three n
  exact (layer_faces n).linear (fun _ h => L.spurs_vertical _ h)
end Plan


namespace Raw
variable (B : Raw A (P3 R)) (L : Plan A R)

def vertex (s : List (P3 R)) := L.placed (L.anchor s) (s.map B.label)

def link (z : R) : List (P3 R) → Chain (P3 R)
  | [p] => gen [L.pos (L.anchor [p]) (B.label p),L.pos z (B.label p)]
  | _ => zero

def pathTip (z : R) (s : List (P3 R)) := L.placed z (s.map B.label)

def edge (s : List (P3 R)) :=
  (Chain.sum (lin (L.segment (L.anchor s)) (B.path s)) (lin (B.link L (L.anchor s)) (faces s)))

def cords (s : List (P3 R)) :=
  (Chain.sum (lin (L.spurs (L.anchor s)) (B.path s)) (lin (B.link L (L.anchor s)) (faces s)))

theorem link_bd (z : R) {s : List (P3 R)} (n : s.length = 1) :
    (Chain.Same (bd (B.link L z s)) (((Chain.sum (B.pathTip L z s) (B.vertex L s))))) := by
  obtain ⟨p,rfl⟩ := len_one n
  intro f
  change (f [_] ^^ (f [_] ^^ false)) = (f [_] ^^ f [_])
  rw [Bool.xor_false]

theorem edge_bd {s : List (P3 R)} (h : B.EdgeOK s) :
    (Chain.Same (bd (B.edge L s)) (lin (B.vertex L) (faces s))) := by
  unfold edge
  rw [bd_add]
  apply center_cancel (p := lin (B.pathTip L (L.anchor s)) (faces s))
  · apply (lin_law (g:=L.segment _) (h:=L.placed _)
      (h.2.1.imp (fun _ e => L.segment_bd _ e))).trans
    have law := h.2.2.lin_map (L.placed (L.anchor s))
    rw [lin_comp] at law
    exact law
  · unfold bd
    rw [lin_comp]
    have eq := (layer_faces h.1).imp (fun _ e => B.link_bd L (L.anchor s) e)
    exact (lin_congr eq).trans (lin_pair _ _ _)

theorem edge_rail (s : List (P3 R)) :
    (Chain.Same (B.edge L s) (((Chain.sum (lin L.rail (B.path s)) (B.cords L s))))) := by
  unfold edge cords Plan.segment
  intro f
  rw [eval,lin_pair L.rail (L.spurs (L.anchor s)) (B.path s) f]
  simp only [eval,Bool.xor_assoc]

theorem link_vertical (z : R) {s : List (P3 R)} (n : s.length = 1) :
    All Plan.Fine (B.link L z s) := by
  obtain ⟨p,rfl⟩ := len_one n
  exact L.same_vertical _ _ _

theorem cords_vertical {s : List (P3 R)} (h : B.EdgeOK s) :
    All Plan.Fine (B.cords L s) :=
  ⟨h.2.1.linear (fun _ n => L.spurs_vertical _ n),
    (layer_faces h.1).linear (fun _ n => B.link_vertical L _ n)⟩

def lines (s : List (P3 R)) :=
  (Chain.sum (lin L.ribs (B.face s)) (lin (B.cords L) (faces s)))

theorem lines_vertical {s : List (P3 R)} (h : B.FaceOK s) :
    All Plan.Fine (B.lines L s) :=
  ⟨h.2.2.1.linear (fun _ n => L.ribs_vertical n.1),
    h.2.1.linear (fun _ e => B.cords_vertical L e)⟩

theorem lines_residual {s : List (P3 R)} (h : B.FaceOK s) :
    (Chain.Same (B.lines L s) (((Chain.sum (bd (lin L.cap (B.face s))) (lin (B.edge L) (faces s)))))) := by
  apply residual (u := lin L.rail (lin B.path (faces s)))
  · apply (lin_law_plus (g:=L.cap) (h:=L.rail) (line:=L.ribs)
      (h.2.2.1.imp (fun _ e => L.cap_bd e.1))).trans
    exact (h.2.2.2.lin_map _).add (.refl _)
  · exact (lin_congr ((face_control s).imp (fun t _ => B.edge_rail L t))).trans
      (lin_plus _ _ _ _)

theorem lines_closed {s : List (P3 R)} (h : B.FaceOK s) :
    (Chain.Same (bd (B.lines L s)) (zero)) := by
  apply (B.lines_residual L h).boundary.trans
  have term := face_cycle (B.vertex L) (B.edge L) (gen s)
    (h.2.1.imp (fun _ e => B.edge_bd L e))
  exact ((bd_bd _).add term).trans (add_zero _)

def correction (s : List (P3 R)) :=
  lin (tips (apex (L.anchor s))) (B.lines L s)

def triangle (s : List (P3 R)) := (Chain.sum (lin L.cap (B.face s)) (B.correction L s))

theorem correction_bd {s : List (P3 R)} (h : B.FaceOK s) :
    (Chain.Same (bd (B.correction L s)) (B.lines L s)) :=
  (tipped _ _ ((B.lines_vertical L h).imp (fun _ e => inherited_apex (L.anchor s) e))).trans
    (((Same.refl _).add ((B.lines_closed L h).lin_map _)).trans (add_zero _))

theorem correction_vertical {s : List (P3 R)} (h : B.FaceOK s) :
    All Plan.Fine (B.correction L s) := by
  apply (B.lines_vertical L h).linear
  intro t ht
  exact ⟨Nat.le_trans ht.1 (Nat.le_succ _),same_line ht.2 _⟩

theorem triangle_bd {s : List (P3 R)} (h : B.FaceOK s) :
    (Chain.Same (bd (B.triangle L s)) (lin (B.edge L) (faces s))) :=
  center_cancel (.refl _) ((B.correction_bd L h).trans (B.lines_residual L h))

end Raw


namespace Raw
variable (B : Raw A (P3 R)) (L : Plan A R)

def transfer : Nat → List (P3 R) → Chain (P3 R)
  | 1 => B.vertex L
  | 2 => B.edge L
  | 3 => B.triangle L
  | _ => gen

theorem vertex_compatible {s : List (P3 R)} (n : s.length = 1) :
    Compatible ident (B.transfer L) 1 s := by
  obtain ⟨p,rfl⟩ := len_one n
  exact ⟨.refl _,.refl _,.refl _,trivial⟩

theorem edge_compatible {s : List (P3 R)} (h : B.EdgeOK s) :
    Compatible ident (B.transfer L) 2 s := by
  have id : (Chain.Same (bd (gen s)) (lin gen (faces s))) := by rw [lin_gen]; exact .refl _
  exact ⟨id,B.edge_bd L h,
    (layer_faces h.1).imp (fun _ e => B.vertex_compatible L e)⟩

theorem triangle_compatible {s : List (P3 R)} (h : B.FaceOK s) :
    Compatible ident (B.transfer L) 3 s := by
  have id : (Chain.Same (bd (gen s)) (lin gen (faces s))) := by rw [lin_gen]; exact .refl _
  exact ⟨id,B.triangle_bd L h,h.2.1.imp (fun _ e => B.edge_compatible L e)⟩

def Agrees (a : Nat → A) (s : List (P3 R)) : Prop :=
  All (InList (fun t => a (B.time t) = t)) (B.face s)

def lift (L : Plan A R) (a : Nat → A) (s : List Nat) := L.cap (s.map a)

theorem agrees_map (a : Nat → A) {s : List A}
    (h : InList (fun t => a (B.time t) = t) s) :
    (s.map B.time).map a = s := by
  induction s with
  | nil => rfl
  | cons x t ih =>
    rw [List.map_cons,List.map_cons,h x (.head _),ih (fun y hy => h y (.tail _ hy))]

theorem shared {s : List (P3 R)} (a : Nat → A) (h : B.Agrees a s) :
    (Chain.Same (lin L.cap (B.face s)) (lin (lift L a) (B.temporalFace s))) := by
  unfold temporalFace push
  rw [lin_comp]
  apply lin_congr
  apply h.imp
  intro t ht
  change (Chain.Same (L.cap t) (L.cap ((t.map B.time).map a)))
  rw [B.agrees_map a ht]
  exact .refl _


variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def mesh (m : Nat) (tip : List (P3 R) → P3 R) (sel : U → List (P3 R) → Bool) :
    Mesh (P3 R) U where
  D := tetra 1000
  bary := mean
  rounds := m
  tip := tip
  path := B.temporalPath
  face := B.temporalFace
  transfer := B.transfer L
  sel := sel
  safe := fun s => Line s ∨ Fixed.Peripheral s

section
omit [IsStrictOrderedRing R]
variable {m : Nat} {tip : List (P3 R) → P3 R} {sel : U → List (P3 R) → Bool}

theorem mesh_glue {s : List (P3 R)} (a : Nat → A) (h : B.FaceOK s) (agree : B.Agrees a s) :
    Glue (B.mesh L m tip sel) (B.correction L) (lift L a) s :=
  ⟨(B.shared L a agree).add (.refl _),B.correction_vertical L h⟩

theorem mesh_admissible
    (h : All (fun d => All B.FaceOK (faces d)) (B.mesh L m tip sel).grid) :
    (B.mesh L m tip sel).Admissible :=
  h.imp (fun _ h' => h'.imp (fun _ e => B.temporal e))

theorem mesh_compatible
    (h : All (fun d => All B.FaceOK (faces d)) (B.mesh L m tip sel).grid) :
    All (Compatible ident (B.mesh L m tip sel).transfer 3) (bd (B.mesh L m tip sel).grid) :=
  h.linear (fun _ h' => h'.imp (fun _ e => B.triangle_compatible L e))

end
end Raw

end Lift
end Erdos188

/-!
Geometric control of the canonical transfer using a single slope map.
The frame contains the actual eastward unit vector and its slope,
so the proof uses only ordered-field calculations.
-/
namespace Erdos188
namespace Slope

open Chain Carrier Bridge Incidence Charge GridGeometry Grouping Lift
open Fixed (TransferNear)

variable {R A U : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]


def Height (p : P3 R) (z : R) :=
  -5000 ≤ z ∧ z ≤ 5000 ∧ (3 ≤ p.2.2 → z = 5000) ∧ (p.2.2 ≤ -3 → z = -5000)

def Disk (p : P3 R) (c : R × R) :=
  p.1 - 10 ≤ c.1 ∧ c.1 ≤ p.1 + 10 ∧ p.2.1 - 10 ≤ c.2 ∧ c.2 ≤ p.2.1 + 10

def Box (p q : P3 R) : Prop :=
  p.1-1 ≤ q.1 ∧ q.1≤p.1+1 ∧ p.2.1-1 ≤q.2.1 ∧ q.2.1≤p.2.1+1 ∧
    p.2.2-1 ≤ q.2.2 ∧ q.2.2 ≤ p.2.2+1

def Small (p q : P3 R) : Prop :=
  2*p.1-1 ≤ 2*q.1 ∧ 2*q.1≤2*p.1+1 ∧
  2*p.2.1-1 ≤ 2*q.2.1 ∧ 2*q.2.1≤2*p.2.1+1 ∧
  2*p.2.2-1 ≤ 2*q.2.2 ∧ 2*q.2.2 ≤ 2*p.2.2+1

theorem Small.self (p : P3 R) : Small p p := by unfold Small; grind

theorem Small.joint {p q r : P3 R} (h : Small r p) (k : Small r q) : Box p q := by
  unfold Small at h k
  unfold Box
  grind

noncomputable def level (t : R) := by
  classical
  exact if 0 ≤ t then (5000:R) else -5000

noncomputable def plan (c : A → R × R) : Plan A R where
  center := c
  height a b := level ((c b).2 - (c a).2)
  anchor s := match s with
    | [] => 0
    | p::_ => level p.2.2

theorem head_level (c : A → R × R) {p : P3 R} {t : List (P3 R)}
    (n : t ≠ []) (near : InList (Box p) t) : Height p ((plan c).anchor t) := by
  cases t with
  | nil => contradiction
  | cons q t =>
    have eq : (plan c).anchor (q::t) = level q.2.2 := rfl
    have h := near q (.head _)
    rw [eq]
    unfold Box at h
    unfold Height level
    split <;> grind

structure Frame (R : Type) [Field R] [LT R] where
  point : P3 R
  u : R
  v : R
  east : 0 < u
  unit : u^2 + v^2 = 1
  slope : v = point.2.2 * u

namespace Frame
variable (F : Frame R)

def Spot (time : A → Nat) (center : A → R × R) (a : A) : Prop :=
  time a ≤ 7 ∧
  -4 ≤ 5*((center a).1 - F.point.1 - (time a:R)*F.u) ∧
       5*((center a).1 - F.point.1 - (time a:R)*F.u) ≤ 4 ∧
  -4 ≤ 5*((center a).2 - F.point.2.1 - (time a:R)*F.v) ∧
       5*((center a).2 - F.point.2.1 - (time a:R)*F.v) ≤ 4

theorem bounds : -1 ≤ F.u ∧ F.u ≤ 1 ∧ -1 ≤ F.v ∧ F.v ≤ 1 := by
  have eq := F.unit
  have a := Erdos188.OrderFacts.rule_sq_nonneg (a:=F.u-1)
  have b := Erdos188.OrderFacts.rule_sq_nonneg (a:=F.u+1)
  have c := Erdos188.OrderFacts.rule_sq_nonneg (a:=F.v-1)
  have d := Erdos188.OrderFacts.rule_sq_nonneg (a:=F.v+1)
  have e := Erdos188.OrderFacts.rule_sq_nonneg (a:=F.u)
  have f := Erdos188.OrderFacts.rule_sq_nonneg (a:=F.v)
  grind

theorem tall {u v : R} (hu : 0 < u) (hv : 2*u ≤ v) (un : u^2 + v^2 = 1) :
    4 < 5*v := by
  have a := Erdos188.OrderFacts.rule_mul_nonneg (show 0 ≤ v - 2*u by grind)
    (show 0 ≤ v + 2*u by grind)
  apply Classical.byContradiction
  intro le
  have b := Erdos188.OrderFacts.rule_mul_nonneg (show 0 ≤ 4 - 5*v by grind)
    (show 0 ≤ 4 + 5*v by grind)
  grind

theorem north (hz : 2 ≤ F.point.2.2) : 4 < 5*F.v := by
  have hu := F.east
  have eq := F.slope
  have a := Erdos188.OrderFacts.rule_mul_nonneg (show 0 ≤ F.point.2.2-2 by grind)
    (show 0 ≤ F.u by grind)
  exact tall hu (by grind) F.unit

theorem south (hz : F.point.2.2 ≤ -2) : 5*F.v < -4 := by
  have hu := F.east
  have eq := F.slope
  have un := F.unit
  have a := Erdos188.OrderFacts.rule_mul_nonneg (show 0 ≤ -2-F.point.2.2 by grind)
    (show 0 ≤ F.u by grind)
  have t := tall (v := -F.v) hu (by grind) (by grind)
  grind

variable {time : A → Nat} {c : A → R × R} {a b : A} {p : P3 R}

theorem spot_disk (near : Box p F.point) (h : F.Spot time c a) : Disk p (c a) := by
  have n : time a ≤ 7 := h.1
  have n0 := Erdos188.OrderFacts.rule_natCast_nonneg (R:=R) (a:=time a)
  have n7 := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le (R:=R) _ _ n
  obtain ⟨l,u,m,v⟩ := F.bounds
  have x := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left l n0
  have x' := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left u n0
  have y := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left m n0
  have y' := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left v n0
  unfold Spot at h
  unfold Box at near
  unfold Disk
  grind

theorem height (near : Box p F.point) (ha : F.Spot time c a)
    (hb : F.Spot time c b) (gap : time a + 2 ≤ time b) :
    Height p ((plan c).height a b) := by
  have e := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le (R:=R) _ _ gap
  have d : 0 ≤ (time b:R) - (time a:R) - 2 := by grind
  have hi : 3 ≤ p.2.2 → 0 < (c b).2-(c a).2 := by
    intro z
    have n := F.north (by unfold Box at near; grind)
    have m := Erdos188.OrderFacts.rule_mul_nonneg d (show 0 ≤ F.v by grind)
    unfold Spot at ha hb
    grind
  have lo : p.2.2 ≤ -3 → (c b).2-(c a).2 < 0 := by
    intro z
    have n := F.south (by unfold Box at near; grind)
    have m := Erdos188.OrderFacts.rule_mul_nonneg d (show 0 ≤ -F.v by grind)
    unfold Spot at ha hb
    grind
  change Height p (level _)
  unfold Height level
  split <;> grind

end Frame

namespace Frame
variable (F : Frame R) {time : A → Nat} {c : A → R × R}
    {p : P3 R} {a b d : A}

def Pair (time : A → Nat) (c : A → R × R) (s : List A) : Prop :=
  ∃ a b, s=[a,b] ∧ F.Spot time c a ∧ F.Spot time c b ∧ time a + 2 ≤ time b

def Triple (time : A → Nat) (c : A → R × R) (s : List A) : Prop :=
  InList (F.Spot time c) s ∧ s.length=3 ∧ Legal (s.map time)

def On (p : P3 R) (w : Chain (P3 R)) := All (InList (TransferNear p)) w

theorem peg (near : Box p F.point) (h : F.Spot time c a) {z : R} (hz : Height p z) :
    TransferNear p ((plan c).pos z a) := by
  obtain ⟨x,y,u,v⟩ := F.spot_disk near h
  exact ⟨x,y,u,v,hz⟩

omit [IsStrictOrderedRing R] in
theorem twig {u v : P3 R} (hu : TransferNear p u) (hv : TransferNear p v) :
    On p (gen [u,v]) := by
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl <;> assumption

theorem parts (near : Box p F.point) {s : List A} (h : F.Pair time c s)
    {z : R} (hz : Height p z) :
    On p ((plan c).rail s) ∧ On p ((plan c).spurs z s) := by
  obtain ⟨a,b,rfl,ha,hb,gap⟩ := h
  have he := F.height near ha hb gap
  have x := F.peg near ha he
  have y := F.peg near hb he
  exact ⟨twig x y,twig (F.peg near ha hz) x,twig (F.peg near hb hz) y⟩

omit [IsStrictOrderedRing R] in
theorem triple_data {s : List A} (h : F.Triple time c s) :
    ∃ a b d, s=[a,b,d] ∧ F.Spot time c a ∧ F.Spot time c b ∧ F.Spot time c d ∧
      time a + 2 ≤ time b ∧ time b + 2 ≤ time d := by
  obtain ⟨all,len,i,j,k,e,hx,hy,_⟩ := h
  obtain ⟨a,b,d,rfl⟩ := len_three len
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at e
  refine ⟨a,b,d,rfl,all _ (.head _),all _ (.tail _ (.head _)),all _ (.tail _ (.tail _ (.head _))),?_⟩
  omega

omit [IsStrictOrderedRing R] in
theorem triple_pairs {s : List A} (h : F.Triple time c s) :
    All (F.Pair time c) (faces s) := by
  obtain ⟨a,b,d,rfl,ha,hb,hd,gap,gap'⟩ := F.triple_data h
  exact ⟨⟨b,d,rfl,hb,hd,gap'⟩,⟨a,d,rfl,ha,hd,by omega⟩,⟨a,b,rfl,ha,hb,gap⟩,trivial⟩

theorem polygon (near : Box p F.point) {s : List A} (h : F.Triple time c s) :
    On p ((plan c).cap s) ∧ On p ((plan c).ribs s) := by
  have pairs := F.triple_pairs h
  obtain ⟨a,b,d,rfl,ha,hb,hd,gap,gap'⟩ := F.triple_data h
  have ht := F.height near ha hb gap
  have h₁ : On p ((plan c).polygon ((plan c).height a b) [a,b,d]) :=
    pairs.linear (fun _ e => F.parts near e ht)
  have h₂ : On p ((plan c).ribs [a,b,d]) :=
    pairs.linear (fun _ e => (F.parts near e ht).2)
  rw [Plan.cap]
  refine ⟨All.cone h₁ _ ?_,h₂⟩
  intro t h' q hq
  rcases List.mem_cons.mp hq with eq | eq
  · exact eq.symm ▸ F.peg near ha ht
  · exact h' q eq

def Display (B : Raw A (P3 R)) (c : A → R × R) (d : List (P3 R)) : Prop :=
  InList (Small F.point) d ∧
  (∀ v ∈ d, F.Spot B.time c (B.label v)) ∧
  (∀ e, List.Sublist e d → e.length = 2 →
    All (F.Pair B.time c) (B.path e)) ∧
  (∀ f, List.Sublist f d → f.length = 3 →
    All (F.Triple B.time c) (B.face f))

variable {B : Raw A (P3 R)} {d' : List (P3 R)}

omit [IsStrictOrderedRing R] in
theorem Display.sub {F : Frame R} (show' : F.Display B c d')
    {t : List (P3 R)} (ht : t.Sublist d') : F.Display B c t :=
  ⟨fun _ e => show'.1 _ (ht.subset e),fun _ e => show'.2.1 _ (ht.subset e),
   fun _ h => show'.2.2.1 _ (h.trans ht),fun _ h => show'.2.2.2 _ (h.trans ht)⟩

theorem center_box (hp : Small F.point p) : Box p F.point :=
  hp.joint (Small.self _)

theorem anchor (hp : Small F.point p) (h : F.Display B c d') (n : d' ≠ []) :
    Height p ((plan c).anchor d') :=
  head_level c n (fun _ k => hp.joint (h.1 _ k))

theorem vertex (hp : Small F.point p) (h : F.Display B c d') (n : d'.length = 1) :
    On p (B.vertex (plan c) d') := by
  obtain ⟨q,rfl⟩ := len_one n
  have pos := F.peg (F.center_box hp) (h.2.1 q (.head _)) (F.anchor hp h (by simp))
  change InList (TransferNear p) [_]
  intro x hx
  rw [List.mem_singleton.mp hx]
  exact pos

theorem link (hp : Small F.point p) (h : F.Display B c d') (n : d'.length = 1)
    {z : R} (hz : Height p z) : On p (B.link (plan c) z d') := by
  obtain ⟨q,rfl⟩ := len_one n
  have peg {w : R} (h₀ : Height p w) := F.peg (F.center_box hp) (h.2.1 q (.head _)) h₀
  exact twig (peg (F.anchor hp h (by simp))) (peg hz)

theorem edge_cords (hp : Small F.point p) (h : F.Display B c d') (n : d'.length = 2) :
    On p (B.edge (plan c) d') ∧ On p (B.cords (plan c) d') := by
  have z := F.anchor hp h (by intro e; simp [e] at n)
  have short := F.center_box hp
  have pair := h.2.2.1 d' (.refl _) n
  have sublink : On p (lin (B.link (plan c) ((plan c).anchor d')) (faces d')) := by
    apply (face_control d').linear
    intro t ht
    exact F.link hp (h.sub ht.1) (by omega) z
  exact ⟨⟨pair.linear (fun _ e => F.parts short e z),sublink⟩,
    pair.linear (fun _ e => (F.parts short e z).2),sublink⟩

end Frame


namespace Frame
variable (F : Frame R) {c : A → R × R} {p : P3 R}
  {B : Raw A (P3 R)} {s : List (P3 R)}

omit [IsStrictOrderedRing R] in
theorem fix_height {z : R} (hz : Height p z) (n : s ≠ [])
    (h : InList (TransferNear p) s) : InList (TransferNear p) (apex z s::s) := by
  cases s with
  | nil => contradiction
  | cons q t =>
    intro x hx
    rcases List.mem_cons.mp hx with e|e
    · subst x
      obtain ⟨a,b,c,d,_⟩ := h q (.head _)
      exact ⟨a,b,c,d,hz⟩
    · exact h x e

theorem triangle (hp : Small F.point p) (h : F.Display B c s) (n : s.length = 3) :
    On p (B.triangle (plan c) s) := by
  have near := F.center_box hp
  have tri := h.2.2.2 s (.refl _) n
  have sides : All (fun e => e.length = 2 ∧ F.Display B c e) (faces s) :=
    (face_control s).imp (fun _ t => ⟨by omega,h.sub t.1⟩)
  have on' : On p (B.lines (plan c) s) := by
    refine ⟨tri.linear (fun _ t => (F.polygon near t).2),?_⟩
    exact sides.linear (fun _ e => (F.edge_cords hp e.2 e.1).2)
  have line : All Plan.Fine (B.lines (plan c) s) := by
    refine ⟨tri.linear (fun _ t => (plan c).ribs_vertical t.2.1),?_⟩
    apply sides.linear
    intro e he
    refine ⟨?_, (layer_faces he.1).linear (fun _ n' => B.link_vertical (plan c) _ n')⟩
    apply (he.2.2.2.1 e (.refl _) he.1).linear
    rintro t ⟨a,b,rfl,_⟩
    exact (plan c).spurs_vertical _ rfl
  refine ⟨tri.linear (fun _ t => (F.polygon near t).1),?_⟩
  apply (All.both on' line).linear
  intro t ht
  have ne : t ≠ [] := by
    have k := ht.2.1
    intro e
    simp [e] at k
  exact fix_height (F.anchor hp h (by intro e; simp [e] at n)) ne ht.1

end Frame


/- Actual occurrence of outer lists, not just their parity. -/
section
variable {V W : Type} {P : List V → Prop}

theorem strip_cone {v : V} {c : Chain V} (h : All P (bd (cone v c))) : All P c := by
  induction c with
  | zero => trivial
  | gen t => exact h.1
  | sum x y hx hy => exact ⟨hx h.1,hy h.2⟩

theorem bd_sd_sub {b : List V → V} {k : Nat} {c : Chain V}
    (h : All P (bd (sd b (k+1) c))) : All P (sd b k (bd c)) := by
  induction c with
  | zero => trivial
  | gen t =>
    rw [sd_one_succ] at h
    exact strip_cone h
  | sum x y hx hy => exact ⟨hx h.1,hy h.2⟩

theorem lin_all {f : List W → Chain V} {c : Chain W}
    (h : All P (lin f c)) : All (fun t => All P (f t)) c := by
  induction c with
  | zero => trivial
  | gen t => exact h
  | sum x y hx hy => exact ⟨hx h.1,hy h.2⟩

theorem shell {b : List V → V} {k m : Nat} {c : Chain V}
    (h : All P (bd (refineN b (k+1) m c))) : All P (refineN b k m (bd c)) := by
  induction m generalizing P with
  | zero => exact h
  | succ m ih =>
    rw [refineN] at h ⊢
    have small := lin_all (bd_sd_sub h)
    exact (ih small).linear (fun _ e => e)
end

namespace Frame
variable (F : Frame R) {c : A → R × R} {p : P3 R}
  {B : Raw A (P3 R)} {s : List (P3 R)}

theorem through (hp : Small F.point p) (h : F.Display B c s)
    (lo : s ≠ []) (hi : s.length ≤ 3) :
    On p (B.transfer (plan c) s.length s) := by
  have n : s.length ≠ 0 := fun e => lo (List.eq_nil_of_length_eq_zero e)
  have cases' : s.length = 1 ∨ s.length = 2 ∨ s.length = 3 := by omega
  rcases cases' with k|k|k <;> rw [k]
  · exact F.vertex hp h k
  · exact (F.edge_cords hp h k).1
  · exact F.triangle hp h k

theorem close_side (h : F.Display B c s) (n : s.length = 3) (d : InList Fixed.Inside s) :
    Fixed.CloseSide (B.transfer (plan c)) s := by
  intro t ht ne
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil t ne
  have le := ht.length_le
  have on' := F.through (p:=x) (h.1 _ (ht.subset hx)) (h.sub ht) ne (by omega)
  apply All.imp on'
  intro r hr q hq
  exact ⟨x,hx,d x (ht.subset hx),hr q hq⟩

theorem close_faces (h : F.Display B c s) (n : s.length = 4) :
    All (fun f => All (InList (TransferNear F.point))
      (B.transfer (plan c) 3 f)) (faces s) := by
  apply (face_control s).imp
  intro f hf
  exact F.triangle (Small.self _) (h.sub hf.1) (by omega)

end Frame

end Slope
end Erdos188
