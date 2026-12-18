import Conjectures.Cuts.Refute70885568e017a18fede9321f.Geometry
import Conjectures.Cuts.Refute70885568e017a18fede9321f.Grid

-- Projective perturbations, bending the diagonal, and joining copies.

noncomputable section
namespace Kup.UX
open Finset Filter Topology
open scoped Classical

structure Rise (k : ℕ) (P : Row) (F : Pt → Pt) : Prop extends Shape k P where
  time : ∀ v ∈ P.V, ∀ w ∈ P.V, v.1 < w.1 → (F v).1 < (F w).1

variable {k : ℕ} {P : Row} {F : Pt → Pt}
  {p q r : Pt} {V : Finset Pt} {E : Finset Chord}

theorem Rise.le (h : Rise k P F) (hp : p ∈ P.V) (hq : q ∈ P.V)
    (he : p.1 ≤ q.1) : (F p).1 ≤ (F q).1 := by
  rcases he.lt_or_eq with e|e
  · exact (h.time _ hp _ hq e).le
  · rw [h.chain.eq hp hq e]

theorem Rise.back (h : Rise k P F) (hp : p ∈ P.V) (hq : q ∈ P.V)
    (he : (F p).1 < (F q).1) : p.1 < q.1 :=
  lt_of_not_ge fun hs => he.not_ge (h.le hq hp hs)

theorem Rise.ge (h : Rise k P F) (hp : p ∈ P.V) (hq : q ∈ P.V)
    (he : (F p).1 ≤ (F q).1) : p.1 ≤ q.1 :=
  le_of_not_gt fun hs => he.not_gt (h.time _ hq _ hp hs)

theorem Rise.inj (h : Rise k P F) : Set.InjOn F (↑P.V : Set Pt) := by
  intro p hp q hq he
  exact h.chain.eq hp hq (le_antisymm (h.ge hp hq (by rw [he])) (h.ge hq hp (by rw [he])))

theorem Rise.ch (h : Rise k P F) : Chain (P.V.image F) := by
  intro p hp q hq he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
  exact congrArg F (h.chain.eq hx hy
    (le_antisymm (h.ge hx hy he.le) (h.ge hy hx he.ge)))

theorem Rise.next (h : Rise k P F) (hs : V ⊆ P.V)
    (hn : Next V p q) : Next (V.image F) (F p) (F q) := by
  refine ⟨mem_image_of_mem _ hn.lm,mem_image_of_mem _ hn.rm,
    h.time _ (hs hn.lm) _ (hs hn.rm) hn.lt,?_⟩
  intro x hx
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
  exact fun a b => hn.2.2.2 r hr (h.back (hs hn.lm) (hs hr) a) (h.back (hs hr) (hs hn.rm) b)

theorem Rise.unNext (h : Rise k P F) (hs : V ⊆ P.V)
    (hp : p ∈ V) (hq : q ∈ V) (hn : Next (V.image F) (F p) (F q)) : Next V p q :=
  ⟨hp,hq,h.back (hs hp) (hs hq) hn.lt,fun _ hr a b =>
    hn.2.2.2 _ (mem_image_of_mem _ hr) (h.time _ (hs hp) _ (hs hr) a)
      (h.time _ (hs hr) _ (hs hq) b)⟩

theorem Rise.nextJ (h : Rise k P F) (hn : Next (relabel F P).J p q) :
    ∃ x y, Next P.J x y ∧ F x = p ∧ F y = q := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hn.lm
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hn.rm
  exact ⟨x,y,h.unNext h.sub hx hy hn,rfl,rfl⟩

theorem Rise.cv (h : Rise k P F) (hp : p ∈ P.V) (hq : q ∈ P.V) :
    carries (relabel F P).V (F p) (F q) = (carries P.V p q).image F := by
  ext v
  constructor
  · intro hv
    obtain ⟨hr,ha,hb⟩ := mem_carries.mp hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    exact mem_image_of_mem _ (mem_carries.mpr ⟨hx,h.ge hp hx ha,h.ge hx hq hb⟩)
  intro hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨hr,ha,hb⟩ := mem_carries.mp hx
  exact mem_carries.mpr ⟨mem_image_of_mem _ hr,h.le hp hr ha,h.le hr hq hb⟩

theorem Rise.ce (h : Rise k P F) (hp : p ∈ P.V) (hq : q ∈ P.V) :
    inside (relabel F P).E (F p) (F q) = (inside P.E p q).image (pushChord F) := by
  ext e
  constructor
  · intro he
    obtain ⟨hr,ha,hb⟩ := mem_inside.mp he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    obtain ⟨ha',hb',_⟩ := h.edges _ hx
    exact mem_image_of_mem _ (mem_inside.mpr ⟨hx,h.ge hp ha' ha,h.ge hb' hq hb⟩)
  intro he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  obtain ⟨hr,ha,hb⟩ := mem_inside.mp hx
  obtain ⟨ha',hb',_⟩ := h.edges _ hr
  exact mem_inside.mpr ⟨mem_image_of_mem _ hr,h.le hp ha' ha,h.le hb' hq hb⟩

theorem Rise.treeMap (h : Rise k P F) {n : ℕ} (t : Tree n p q V E) (hs : V ⊆ P.V) :
    Tree n (F p) (F q) (V.image F) (E.image (pushChord F)) := by
  induction t with
  | leaf hl =>
    simp only [image_insert,image_singleton,pushChord]
    exact Tree.leaf (h.time _ (hs (mem_insert_self _ _)) _ (hs (by simp)) hl)
  | split a b ha hb =>
    rw [image_union,image_insert,image_union]
    exact Tree.split (ha (subset_union_left.trans hs)) (hb (subset_union_right.trans hs))

theorem Rise.shape (h : Rise k P F) : Shape k (relabel F P) := by
  refine ⟨h.ch,image_mono F h.sub,mem_image_of_mem _ h.first,mem_image_of_mem _ h.last,
    h.time _ h.toShape.fst _ h.toShape.snd h.toShape.lt,?_,?_,?_,?_⟩
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact ⟨h.le h.toShape.fst hx (h.bounds _ hx).1,h.le hx h.toShape.snd (h.bounds _ hx).2⟩
  · intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨a,b,c⟩ := h.edges _ hx
    exact ⟨mem_image_of_mem _ a,mem_image_of_mem _ b,h.time _ a _ b c⟩
  · intro p q hn
    obtain ⟨x,y,hxy,rfl,rfl⟩ := h.nextJ hn
    have hx := h.sub hxy.lm
    have hy := h.sub hxy.rm
    rw [h.cv hx hy,h.ce hx hy]
    exact h.treeMap (h.tree _ _ hxy) (filter_subset _ _)
  · intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨p,q,hn,hx'⟩ := h.housed _ hx
    refine ⟨F p,F q,h.next h.sub hn,?_⟩
    rw [h.ce (h.sub hn.lm) (h.sub hn.rm)]
    exact mem_image_of_mem _ hx'

end Kup.UX
end

noncomputable section
namespace Kup.UX
open Finset Filter Topology
open scoped Classical

variable {k : ℕ} {d : Bool} {P : Row} {F : Pt → Pt}
  {v p q r : Pt} {V : Finset Pt} {e f : Chord} {l m : Wire}

def Same (P : Row) (F : Pt → Pt) (l m : Wire) : Prop :=
  ∀ v ∈ P.V, (0 < gap m (F v) ↔ 0 < gap l v) ∧ (gap m (F v) < 0 ↔ gap l v < 0)

theorem Same.nn (h : Same P F l m) (hv : v ∈ P.V) :
    0 ≤ gap m (F v) ↔ 0 ≤ gap l v := not_lt.symm.trans ((not_congr (h v hv).2).trans not_lt)
theorem Same.np (h : Same P F l m) (hv : v ∈ P.V) :
    gap m (F v) ≤ 0 ↔ gap l v ≤ 0 := not_lt.symm.trans ((not_congr (h v hv).1).trans not_lt)
theorem Same.zero (h : Same P F l m) (hv : v ∈ P.V) :
    gap m (F v) = 0 ↔ gap l v = 0 := by
  simp only [le_antisymm_iff,h.nn hv,h.np hv]

theorem Same.eq (h : Same P F l m) (hr : Rise k P F)
    (he : e ∈ P.E) (hw : wire e = l) : wire (pushChord F e) = m := by
  subst l
  obtain ⟨a,b,c⟩ := hr.edges _ he
  exact link_eq (hr.time _ a _ b c) ((h.zero a).mpr (wire_left _)) ((h.zero b).mpr (wire_right c))

theorem Same.clear (h : Same P F l m) (hr : Rise k P F) (hs : V ⊆ P.V)
    (hp : p ∈ P.V) (hq : q ∈ P.V) (hc : Clear l p q V) : Clear m (F p) (F q) (V.image F) := by
  rcases hc with he|he
  · left
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact ⟨(h.nn (hs hv)).mpr (he _ hv).1,fun a b => (h _ (hs hv)).1.mpr
      ((he _ hv).2 (hr.back hp (hs hv) a) (hr.back (hs hv) hq b))⟩
  right
  intro x hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  exact ⟨(h.np (hs hv)).mpr (he _ hv).1,fun a b => (h _ (hs hv)).2.mpr
    ((he _ hv).2 (hr.back hp (hs hv) a) (hr.back (hs hv) hq b))⟩

theorem Same.track (h : Same P F l m) (hr : Rise k P F)
    (ht : Tracks P l) : Tracks (relabel F P) m := by
  intro p q hn
  obtain ⟨x,y,hxy,rfl,rfl⟩ := hr.nextJ hn
  have hx := hr.sub hxy.lm
  have hy := hr.sub hxy.rm
  rw [hr.cv hx hy,hr.ce hx hy]
  rcases ht _ _ hxy with he|hc
  · obtain ⟨e,he,hw⟩ := mem_image.mp he
    exact Or.inl (mem_image.mpr ⟨_,mem_image_of_mem _ he,h.eq hr (mem_inside.mp he).1 hw⟩)
  exact Or.inr (h.clear hr (filter_subset _ _) hx hy hc)

def Turns (d : Bool) (P : Row) (F : Pt → Pt) : Prop :=
  ∀ e ∈ P.E, ∀ f ∈ P.E, e.2 = f.1 →
    ((wire e).1 < (wire f).1 → (wire (pushChord F e)).1 < (wire (pushChord F f)).1) ∧
    (JoinDown true e f → JoinDown d (pushChord F e) (pushChord F f))

theorem Turns.corner (h : Turns d P F) (hr : Rise k P F) (hp : p ∈ P.J)
    (hc : Corner true P.E p) : Corner d (relabel F P).E (F p) := by
  have ht {R T : Chord → Chord → Prop}
      (hR : ∀ e ∈ P.E, ∀ f ∈ P.E, e.2 = f.1 → R e f → T (pushChord F e) (pushChord F f))
      (hT : ∀ e ∈ P.E, ∀ f ∈ P.E, e.2 = p → f.1 = p → R e f) :
      ∀ e ∈ (relabel F P).E, ∀ f ∈ (relabel F P).E, e.2 = F p → f.1 = F p → T e f := by
    intro u hu v hv
    obtain ⟨e,he,rfl⟩ := mem_image.mp hu
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hv
    intro h₁ h₂
    have a := hr.inj (hr.edges _ he).2.1 (hr.sub hp) h₁
    have b := hr.inj (hr.edges _ hf).1 (hr.sub hp) h₂
    exact hR e he f hf (a.trans b.symm) (hT e he f hf a b)
  rcases hc with hs|hs
  · exact Or.inl (ht (R := fun e f => (wire e).1 < (wire f).1)
      (T := fun e f => (wire e).1 < (wire f).1)
      (fun _ he _ hf a => (h _ he _ hf a).1) hs)
  exact Or.inr (ht (R := JoinDown true) (T := JoinDown d) (fun _ he _ hf a => (h _ he _ hf a).2) hs)

theorem Rise.step (h : Rise k P F) (hn : Next (carries P.V p q) v r) :
    (v,r) ∈ P.E := by
  apply h.toShape.neighbours
  have hv := mem_carries.mp hn.lm
  have hr := mem_carries.mp hn.rm
  refine ⟨hv.1,hr.1,hn.lt,fun x hx a b => hn.2.2.2 x ?_ a b⟩
  exact mem_carries.mpr ⟨hx,hv.2.1.trans a.le,b.le.trans hr.2.2⟩

theorem Turns.arc (h : Turns d P F) (hr : Rise k P F)
    (ha : Arc true (carries P.V p q)) : Arc d ((carries P.V p q).image F) := by
  let S := carries P.V p q
  have hs : S ⊆ P.V := filter_subset _ _
  have ht {R T : Pt → Pt → Pt → Prop}
      (hR : ∀ x y z, Next S x y → Next S y z → R x y z → T (F x) (F y) (F z))
      (hT : ∀ x y z, Next S x y → Next S y z → R x y z) :
      ∀ x y z, Next (S.image F) x y → Next (S.image F) y z → T x y z := by
    intro x y z a b
    obtain ⟨u,hu,rfl⟩ := mem_image.mp a.lm
    obtain ⟨v,hv,rfl⟩ := mem_image.mp a.rm
    obtain ⟨w,hw,rfl⟩ := mem_image.mp b.rm
    have h₁ := hr.unNext hs hu hv a
    have h₂ := hr.unNext hs hv hw b
    exact hR _ _ _ h₁ h₂ (hT _ _ _ h₁ h₂)
  rcases ha with ha|ha
  · exact Or.inl (ht (R := fun x y z => JoinDown true (x,y) (y,z))
      (T := fun x y z => JoinDown d (x,y) (y,z))
      (fun _ _ _ a b => (h _ (hr.step a) _ (hr.step b) rfl).2) ha)
  exact Or.inr (ht (R := fun x y z => sec x y < sec y z)
    (T := fun x y z => sec x y < sec y z)
    (fun _ _ _ a b => (h _ (hr.step a) _ (hr.step b) rfl).1) ha)

theorem Turns.built (h : Turns d P F) (hr : Rise k P F) (hb : Built true k P)
    (ht : ∀ l ∈ Wires d (relabel F P), Tracks (relabel F P) l) :
    Built d k (relabel F P) := by
  refine ⟨hr.shape,?_,?_,ht⟩
  · intro p q hn
    obtain ⟨x,y,hxy,rfl,rfl⟩ := hr.nextJ hn
    rw [hr.cv (hr.sub hxy.lm) (hr.sub hxy.rm)]
    exact h.arc hr (hb.arc _ _ hxy)
  intro p hp
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
  exact h.corner hr hv (hb.corner _ hv)

end Kup.UX
end

noncomputable section
namespace Kup.UX
open Finset Filter Topology
open scoped Classical

variable {k : ℕ} {α L δ B : ℝ} {P : Row} {F : Pt → Pt} {f : Wire → Wire}
  {e b : Chord} {v : Pt}

theorem axisWire (h : Flat e) (he : e.1.1 < e.2.1) : wire e = topLine := by
  apply link_eq he
  · simp [gap,atX,topLine,show e.1.2 = e.1.1 from h.1]
  · simp [gap,atX,topLine,show e.2.2 = e.2.1 from h.2]

theorem cmpFirst (ha : e.1.1 < e.2.1) (hb : b.1.1 < b.2.1) (he : e.2 = b.1) :
    ((wire e).1 < (wire b).1 ↔ gap (wire e) b.2 < 0) ∧
    ((wire b).1 < (wire e).1 ↔ 0 < gap (wire e) b.2) := by
  have h := gap_cmp (wire e) hb
  rw [← he,wire_right ha] at h
  rw [he] at h
  exact ⟨h.2.1.symm,h.1.symm⟩

theorem cmpLast (ha : e.1.1 < e.2.1) (_hb : b.1.1 < b.2.1) (he : e.2 = b.1) :
    ((wire e).1 < (wire b).1 ↔ gap (wire b) e.1 < 0) ∧
    ((wire b).1 < (wire e).1 ↔ 0 < gap (wire b) e.1) := by
  have h := gap_cmp (wire b) ha
  rw [he,wire_left] at h
  rw [← he] at h
  exact ⟨h.1.symm,h.2.1.symm⟩

theorem turns (h : Rise k P F) (hm : Moved P F f) : Turns true P F := by
  intro a ha b hb he
  obtain ⟨u,v,r⟩ := h.edges _ ha
  obtain ⟨x,y,t⟩ := h.edges _ hb
  have r' : (pushChord F a).1.1 < (pushChord F a).2.1 := h.time _ u _ v r
  have t' : (pushChord F b).1.1 < (pushChord F b).2.1 := h.time _ x _ y t
  have he' : (pushChord F a).2 = (pushChord F b).1 := congrArg F he
  by_cases h₁ : Soft true a
  · by_cases h₂ : Soft true b
    · constructor
      · rw [axisWire h₁.2 r,axisWire h₂.2 t]
        exact fun hh => (lt_irrefl _ hh).elim
      exact fun _ => Or.inr ⟨⟨rfl,hm.fixed _ u h₁.2.1,hm.fixed _ v h₁.2.2⟩,
        ⟨rfl,hm.fixed _ x h₂.2.1,hm.fixed _ y h₂.2.2⟩⟩
    have hs : Same P F (wire b) (f (wire b)) := hm.signs _ (Wires.edge hb h₂)
    have h' := cmpLast r' t' he'
    rw [hs.eq h hb rfl] at h'
    constructor
    · intro z
      rw [hs.eq h hb rfl]
      exact h'.1.mpr ((hs _ u).2.mpr ((cmpLast r t he).1.mp z))
    intro z
    left
    rw [hs.eq h hb rfl]
    exact h'.2.mpr ((hs _ u).1.mpr ((cmpLast r t he).2.mp
      (z.resolve_right fun z' => h₂ z'.2)))
  have hs : Same P F (wire a) (f (wire a)) := hm.signs _ (Wires.edge ha h₁)
  have h' := cmpFirst r' t' he'
  rw [hs.eq h ha rfl] at h'
  constructor
  · intro z
    rw [hs.eq h ha rfl]
    exact h'.1.mpr ((hs _ y).2.mpr ((cmpFirst r t he).1.mp z))
  intro z
  left
  rw [hs.eq h ha rfl]
  exact h'.2.mpr ((hs _ y).1.mpr ((cmpFirst r t he).2.mp
    (z.resolve_right fun z' => h₁ z'.1)))

theorem offEq (hs : Stage k α L P) (hm : Moved P F f) (hv : v ∈ P.V) :
    OnH (F v) ↔ OnH v := by
  refine ⟨fun h => ?_,hm.fixed _ hv⟩
  exact (hs.hemi _ hv).lt_or_eq.resolve_left (fun ht => (hm.below _ hv ht).ne h)

theorem softEq (hs : Stage k α L P) (hm : Moved P F f) (he : e ∈ P.E) :
    Soft true (pushChord F e) ↔ Soft true e := by
  have h := hs.built.edges _ he
  exact and_congr_right' (and_congr (offEq hs hm h.1) (offEq hs hm h.2.1))

theorem allWires (hs : Stage k α L P) (hm : Moved P F f) (h : Rise k P F) :
    Wires true (relabel F P) = (Wires true P).image f := by
  ext l
  constructor
  · intro hl
    obtain ⟨b,hb,hn,rfl⟩ := Wires.mem.mp hl
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    have hw := Wires.edge ha (mt (softEq hs hm ha).mpr hn)
    have ht : Same P F (wire a) (f (wire a)) := hm.signs _ hw
    exact mem_image.mpr ⟨_,hw,(ht.eq h ha rfl).symm⟩
  intro hl
  obtain ⟨m,hmem,rfl⟩ := mem_image.mp hl
  obtain ⟨a,ha,hn,rfl⟩ := Wires.mem.mp hmem
  have ht : Same P F (wire a) (f (wire a)) := hm.signs _ hmem
  exact Wires.mem.mpr ⟨_,mem_image_of_mem _ ha,mt (softEq hs hm ha).mp hn,ht.eq h ha rfl⟩

theorem src_eq (hs : Stage k α L P) (hm : Moved P F f) (h : Rise k P F) :
    (sources (relabel F P)).card = (sources P).card := by
  have he : sources (relabel F P) = (sources P).image F := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp',hv'⟩ := mem_filter.mp hp
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hp'
      have hv'': v.2 < v.1 := (hs.hemi _ (h.sub hv)).lt_or_eq.resolve_right
        (fun ht => hv'.ne (hm.fixed _ (h.sub hv) ht))
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hv,hv''⟩)
    intro hp
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_image_of_mem _ ha,hm.below _ (h.sub ha) hb⟩
  rw [he]
  apply card_image_of_injOn
  exact fun _ ha _ hb => h.inj (h.sub (mem_filter.mp ha).1) (h.sub (mem_filter.mp hb).1)

theorem def_le (hs : Stage k α L P) (hm : Moved P F f) :
    (deferE (relabel F P)).card ≤ (deferE P).card := by
  have h : deferE (relabel F P) ⊆ (deferE P).image (pushChord F) := by
    intro e he
    obtain ⟨ha,hb⟩ := mem_filter.mp he
    obtain ⟨b,hc,rfl⟩ := mem_image.mp ha
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hc,((softEq hs hm hc).mp ⟨rfl,hb⟩).2⟩)
  exact (card_le_card h).trans card_image_le

end Kup.UX
end

namespace Kup
open Finset UX
open scoped Classical

theorem moveStage {k : ℕ} {α L δ B : ℝ} {P : Row} {F : Pt → Pt} {f : Wire → Wire}
    (hs : Stage k α L P) (hm : Moved P F f)
    (hlo : ∀ l ∈ lowW α P, |(f l).1| < δ)
    (hhi : ∀ l ∈ highW L P, B < (f l).1) : Transported k δ B P F f := by
  have h : Rise k P F := ⟨hs.built.toShape,hm.order⟩
  have he := allWires hs hm h
  have ht (l) (hl : l ∈ Wires true P) : Same P F l (f l) := hm.signs _ hl
  have hb : Built true k (relabel F P) := by
    apply (turns h hm).built h hs.built
    rw [he]
    intro l hl
    obtain ⟨m,hm',rfl⟩ := mem_image.mp hl
    exact (ht m hm').track h (hs.built.track m hm')
  have ha := hs.built.toShape.fst
  have hc := hs.built.toShape.snd
  refine ⟨⟨hb,hm.fixed _ ha hs.start,hm.fixed _ hc hs.finish,?_,?_,?_⟩,he,
    src_eq hs hm h,def_le hs hm⟩
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    rcases (hs.hemi _ hx).lt_or_eq with hx'|hx'
    · exact (hm.below _ hx hx').le
    · exact (hm.fixed _ hx hx').le
  · intro p hp hfix l hl m hm'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    rw [he] at hl hm'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hl
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hm'
    intro a b
    exact congrArg f (hs.anchor x hx ((offEq hs hm hx).mp hfix) u hu v hv
      (((ht u hu).zero hx).mp a) (((ht v hv).zero hx).mp b))
  · rw [he]
    intro l hl
    obtain ⟨m,hmem,rfl⟩ := mem_image.mp hl
    have hs' := ht m hmem
    rcases hs.sides _ hmem with ⟨a,b,c⟩|⟨a,b,c⟩
    · exact Or.inl ⟨hlo m (mem_filter.mpr ⟨hmem,a⟩),(hs'.nn ha).mpr b,(hs'.np hc).mpr c⟩
    exact Or.inr ⟨hhi m (mem_filter.mpr ⟨hmem,a⟩),(hs'.np ha).mpr b,(hs'.nn hc).mpr c⟩

end Kup

noncomputable section
namespace Kup.UX
open Finset Filter Topology
open scoped Classical

def project (e : ℝ) (v : Pt) : Pt :=
  (v.1/(1+e*(v.2-v.1)), v.2/(1+e*(v.2-v.1)))

def direct (e : ℝ) (l : Wire) : Wire :=
  ((l.1+e*l.2)/(1+e*l.2), l.2/(1+e*l.2))

theorem pCont (v : Pt) : Tendsto (fun e => project e v) (𝓝 0) (𝓝 v) := by
  have hc : ContinuousAt (fun e => project e v) 0 := by
    unfold project
    fun_prop (disch := simp)
  simpa [project] using hc.tendsto

theorem dCont (l : Wire) : Tendsto (fun e => direct e l) (𝓝 0) (𝓝 l) := by
  have hc : ContinuousAt (fun e => direct e l) 0 := by
    unfold direct
    fun_prop (disch := simp)
  simpa [direct] using hc.tendsto

variable {ι : Type} {v p : Pt} {e α L : ℝ} {l m : Wire} {V : Finset Pt}
  {P : Row} {k : ℕ}

theorem gap_proj (hp : 0 < 1+e*(v.2-v.1)) (hl : 0 < 1+e*l.2) :
    gap (direct e l) (project e v) = gap l v / ((1+e*(v.2-v.1))*(1+e*l.2)) := by
  simp only [gap,atX,direct,project]
  field_simp
  ring

theorem direct_inj (hl : 0 < 1+e*l.2) (hm : 0 < 1+e*m.2) (he : 0 < e)
    (hn : l.1 ≠ 1) (h : l.1 = m.1) (hd : (direct e l).1 = (direct e m).1) : l = m := by
  change (l.1+e*l.2)/(1+e*l.2) = (m.1+e*m.2)/(1+e*m.2) at hd
  rw [div_eq_div_iff hl.ne' hm.ne',← h] at hd
  refine Prod.ext h (sub_eq_zero.mp (mul_left_cancel₀ (mul_ne_zero he.ne'
    (sub_ne_zero.mpr hn.symm)) ?_))
  linear_combination hd

theorem posDen (x : ℝ) : ∀ᶠ e in 𝓝 0, 0 < 1+e*x := by
  have h : ContinuousAt (fun e => 1+e*x) 0 := by fun_prop
  exact continuousAt_const.eventually_lt h (by simp)

theorem ordEvt (V : Finset Pt) {f : ℝ → Pt → Pt}
    (h : ∀ v ∈ V, Tendsto (fun e => f e v) (𝓝 0) (𝓝 v)) :
    ∀ᶠ e in 𝓝 0, ∀ v ∈ V, ∀ p ∈ V, v.1 < p.1 → (f e v).1 < (f e p).1 := by
  refine (eventually_all_finset V).2 fun v hv => (eventually_all_finset V).2 fun p hp => ?_
  by_cases h₀ : v.1 < p.1
  · exact ((h v hv).fst_nhds.eventually_lt (h p hp).fst_nhds h₀).mono fun _ he _ => he
  exact Eventually.of_forall fun _ h' => (h₀ h').elim

theorem projEvt (P : Row) : ∀ᶠ e in 𝓝 0, Moved P (project e) (direct e) := by
  have h₁ := ordEvt P.V (f := project) (fun v _ => pCont v)
  have h₂ : ∀ᶠ e in 𝓝 0, ∀ v ∈ P.V, 0 < 1+e*(v.2-v.1) :=
    (eventually_all_finset P.V).2 (fun _ _ => posDen _)
  have h₃ : ∀ᶠ e in 𝓝 0, ∀ l ∈ Wires true P, 0 < 1+e*l.2 :=
    (eventually_all_finset (Wires true P)).2 (fun _ _ => posDen _)
  filter_upwards [h₁,h₂,h₃] with e ht hv hl
  refine ⟨ht,fun p _ he => ?_,fun p hp he => ?_,?_⟩
  · simp [project,he]
  · exact div_lt_div_of_pos_right he (hv _ hp)
  · intro l h p h'
    have hd := mul_pos (hv p h') (hl l h)
    rw [gap_proj (hv p h') (hl l h)]
    exact ⟨div_pos_iff_of_pos_right hd,by rw [div_lt_iff₀ hd,zero_mul]⟩

theorem injEvt (hs : Stage k α L P) (hb : α < 1/2) (hL : 2 < L) :
    ∀ᶠ e in 𝓝 0, 0 < e → Set.InjOn (fun l => (direct e l).1) (↑(Wires true P) : Set Wire) := by
  let W := Wires true P
  have ht : ∀ᶠ e in 𝓝 0, ∀ l ∈ W, ∀ m ∈ W,
      0 < e → (direct e l).1 = (direct e m).1 → l = m := by
    refine (eventually_all_finset W).2 fun l hl => (eventually_all_finset W).2 fun m hm => ?_
    rcases lt_trichotomy l.1 m.1 with h|h|h
    · exact ((dCont l).fst_nhds.eventually_lt (dCont m).fst_nhds h).mono
        fun _ ht _ he => (ht.ne he).elim
    · have hn : l.1 ≠ 1 := by
        rcases hs.sides _ hl with ha|ha
        · linarith [(abs_lt.mp ha.1).2]
        · linarith [ha.1]
      exact ((posDen l.2).and (posDen m.2)).mono
        fun _ hp he => direct_inj hp.1 hp.2 he hn h
    exact ((dCont m).fst_nhds.eventually_lt (dCont l).fst_nhds h).mono
      fun _ ht _ he => (ht.ne' he).elim
  exact ht.mono fun _ h he _ hl _ hm => h _ hl _ hm he

theorem positive_choice {H : ℝ → Prop} (h : ∀ᶠ e in 𝓝 0, H e) : ∃ e, 0 < e ∧ H e := by
  have h' : ∀ᶠ e in 𝓝[>] (0:ℝ), H e := h.filter_mono nhdsWithin_le_nhds
  exact (eventually_mem_nhdsWithin.and h').exists

end Kup.UX
end

namespace Kup
open Finset Filter Topology UX
open scoped Classical

theorem genericStage {k : ℕ} {α L : ℝ} {P : Row} (hs : Stage k α L P)
    (_ha : 0 < α) (hb : α < 1/2) (hL : 2 < L) :
    ∃ Q, Stage k α L Q ∧ Set.InjOn Prod.fst (↑(lowW α Q) : Set Wire) ∧
      (sources Q).card = (sources P).card ∧ (deferE Q).card ≤ (deferE P).card ∧
      (Wires true Q).card ≤ (Wires true P).card := by
  have hlo : ∀ᶠ e in 𝓝 0, ∀ l ∈ lowW α P, |(direct e l).1| < α :=
    (eventually_all_finset _).2 fun l hl =>
      (dCont l).fst_nhds.abs.eventually_lt tendsto_const_nhds (mem_filter.mp hl).2
  have hhi : ∀ᶠ e in 𝓝 0, ∀ l ∈ highW L P, L < (direct e l).1 :=
    (eventually_all_finset _).2 fun l hl =>
      tendsto_const_nhds.eventually_lt (dCont l).fst_nhds (mem_filter.mp hl).2
  obtain ⟨e,he,hm,hi,hl,hh⟩ :=
    positive_choice ((projEvt P).and ((injEvt hs hb hL).and (hlo.and hhi)))
  have h := moveStage hs hm hl hh
  refine ⟨_,h.stage,?_,h.src,h.count,?_⟩
  · intro l hp m hq eq
    have hp' := (mem_filter.mp hp).1
    have hq' := (mem_filter.mp hq).1
    rw [h.wires] at hp' hq'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hq'
    exact congrArg (direct e) (hi he hx hy eq)
  · rw [h.wires]
    exact card_image_le

end Kup

noncomputable section
namespace Kup
open Finset
open scoped Classical

structure Mosaic (k q : ℕ) (w δ L : ℝ) (P Q : Row) (A B : Finset Pt) : Prop where
  stage : Stage k δ L Q
  compact : ∀ p ∈ Q.V, |p.1| < δ ∧ |p.2| < δ
  bendA : Bend A (-w-δ) (-w+δ)
  bendB : Bend B (3-δ) (3+δ)
  nearA : ∀ p ∈ A, |p.1-1| < δ ∧ |p.2| < δ
  nearB : ∀ p ∈ B, |p.1-2| < δ ∧ |p.2| < δ
  cardA : A.card ≤ q*(Wires true P).card
  cardB : B.card ≤ q*(Wires true P).card
  hitA : ∀ l ∈ lowW δ Q, ∃ p ∈ A, gap l p = 0
  hitB : ∀ l ∈ lowW δ Q, ∃ p ∈ B, gap l p = 0
  many : q^2*(sources P).card ≤ (sources Q).card
  count : (Wires true Q).card ≤ q^2*(Wires true P).card
  cost : (deferE Q).card ≤ q^2*((deferE P).card + weight k)

def MosaicSpec (k q : ℕ) (w δ L L' : ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ η < 1/2 ∧ ∀ P, Stage k η L' P → ∃ Q A B, Mosaic k q w δ L P Q A B

end Kup
end

noncomputable section
namespace Kup.UM
open Finset
open scoped Classical

variable {P Q G : Row} {k : ℕ} {δ L : ℝ} {l : Wire} {x : Pt}

lemma slope_lb (h : Stage k δ L P) (hd : 0 < δ) (hl : 2 < L)
    (x : Pt) (hx : x ∈ P.V) (y : Pt) (hy : y ∈ P.V) (ht : x.1 < y.1) :
    -δ < sec x y := by
  apply h.built.toShape.slope_lb _ hx hy ht
  intro e he
  by_cases hf : Soft true e
  · rw [hf.2.slope (h.built.edges _ he).2.2]; linarith
  rcases h.sides _ (Wires.edge he hf) with h₁|h₁
  · exact (abs_lt.mp h₁.1).1
  linarith [h₁.1]

lemma off_point (h : Stage k δ L P) (hm : l ∈ Wires true P) :
    ∃ x ∈ P.V, ¬OnH x ∧ gap l x = 0 := by
  obtain ⟨e,he,hn,rfl⟩ := Wires.mem.mp hm
  obtain ⟨h₁,h₂,ht⟩ := h.built.edges _ he
  by_cases hp : OnH e.1
  · exact ⟨_,h₂,fun hq => hn ⟨rfl,hp,hq⟩,wire_right ht⟩
  exact ⟨_,h₁,hp,wire_left e⟩

structure Separate (P Q : Row) : Prop where
  lt : P.b.1 < Q.a.1
  bound : ∀ p ∈ P.V, ¬OnH p → ∀ q ∈ Q.V, ¬OnH q → 1/2 < sec p q ∧ sec p q < 2

lemma far_left (h : Stage k δ L P) (hd : δ < 1/2) (hl : 2 < L)
    (hm : l ∈ Wires true P) (hx : OnH x) (ht : x.1 < P.a.1) :
    (l.1 < 1 ∧ 0 < gap l x) ∨ (1 < l.1 ∧ gap l x < 0) := by
  have he := hx.secant h.start ht
  rcases h.sides l hm with ⟨ha,hg,_⟩|⟨ha,hg,_⟩
  · have hs : l.1 < 1 := by linarith [(abs_lt.mp ha).2]
    exact Or.inl ⟨hs,hg.trans_lt (gap_down ht (hs.trans_eq he.symm))⟩
  have hs : 1 < l.1 := by linarith
  exact Or.inr ⟨hs,(gap_up ht (he.trans_lt hs)).trans_le hg⟩

lemma far_right (h : Stage k δ L P) (hd : δ < 1/2) (hl : 2 < L)
    (hm : l ∈ Wires true P) (hx : OnH x) (ht : P.b.1 < x.1) :
    (l.1 < 1 ∧ gap l x < 0) ∨ (1 < l.1 ∧ 0 < gap l x) := by
  have he := h.finish.secant hx ht
  rcases h.sides l hm with ⟨ha,_,hg⟩|⟨ha,_,hg⟩
  · have hs : l.1 < 1 := by linarith [(abs_lt.mp ha).2]
    exact Or.inl ⟨hs,(gap_down ht (hs.trans_eq he.symm)).trans_le hg⟩
  have hs : 1 < l.1 := by linarith
  exact Or.inr ⟨hs,hg.trans_lt (gap_up ht (he.trans_lt hs))⟩

lemma cross_to_right (h : Stage k δ L P) (g : Stage k δ L Q)
    (hd : δ < 1/2) (hl : 2 < L) (s : Separate P Q) (hm : l ∈ Wires true P) :
    (∀ y ∈ Q.V, gap l y < 0) ∨ (∀ y ∈ Q.V, 0 < gap l y) := by
  obtain ⟨x,hx,ho,he⟩ := off_point h hm
  rcases h.sides l hm with ⟨ha,_,_⟩|⟨ha,_,_⟩
  · left
    intro y hy
    have ht := s.lt.trans_le (g.built.bounds _ hy).1
    by_cases hv : OnH y
    · rcases far_right h hd hl hm hv ht with hh|hh
      · exact hh.2
      linarith [hh.1,(abs_lt.mp ha).2]
    exact (gap_down ((h.built.bounds _ hx).2.trans_lt ht)
      (show l.1 < sec x y by linarith [(abs_lt.mp ha).2,(s.bound x hx ho y hy hv).1])).trans_eq he
  right
  intro y hy
  have ht := s.lt.trans_le (g.built.bounds _ hy).1
  by_cases hv : OnH y
  · rcases far_right h hd hl hm hv ht with hh|hh
    · linarith [hh.1]
    exact hh.2
  exact he.symm.trans_lt (gap_up ((h.built.bounds _ hx).2.trans_lt ht)
    (show sec x y < l.1 by linarith [(s.bound x hx ho y hy hv).2]))

lemma cross_to_left (h : Stage k δ L P) (g : Stage k δ L Q)
    (hd : δ < 1/2) (hl : 2 < L) (s : Separate P Q) (hm : l ∈ Wires true Q) :
    (∀ x ∈ P.V, 0 < gap l x) ∨ (∀ x ∈ P.V, gap l x < 0) := by
  obtain ⟨y,hy,ho,he⟩ := off_point g hm
  rcases g.sides l hm with ⟨ha,_,_⟩|⟨ha,_,_⟩
  · left
    intro x hx
    have ht := (h.built.bounds _ hx).2.trans_lt s.lt
    by_cases hv : OnH x
    · rcases far_left g hd hl hm hv ht with hh|hh
      · exact hh.2
      linarith [hh.1,(abs_lt.mp ha).2]
    exact he.symm.trans_lt (gap_down (ht.trans_le (g.built.bounds _ hy).1)
      (show l.1 < sec x y by linarith [(abs_lt.mp ha).2,(s.bound x hx hv y hy ho).1]))
  right
  intro x hx
  have ht := (h.built.bounds _ hx).2.trans_lt s.lt
  by_cases hv : OnH x
  · rcases far_left g hd hl hm hv ht with hh|hh
    · linarith [hh.1]
    exact hh.2
  exact (gap_up (ht.trans_le (g.built.bounds _ hy).1)
    (show sec x y < l.1 by linarith [(s.bound x hx hv y hy ho).2])).trans_eq he

lemma through_right (h : Stage k δ L P) (g : Blank k G) (he : P.b = G.a)
    (hd : δ < 1/2) (hl : 2 < L) (hm : l ∈ Wires true P) : Tracks G l := by
  rcases h.sides l hm with ⟨ha,_,hg⟩|⟨ha,_,hg⟩
  · apply Tracks.under g.built.toShape
    intro y hy
    have hh (ht : G.a.1 < y.1) : gap l y < 0 := by
      rw [← he] at ht
      exact (gap_down ht (show l.1 < sec P.b y by
        rw [h.finish.secant (g.diag _ hy) ht]; linarith [(abs_lt.mp ha).2])).trans_le hg
    refine ⟨?_,fun ht _ => hh ht⟩
    rcases (g.built.bounds _ hy).1.eq_or_lt with eq|ht
    · rwa [g.built.chain.eq hy g.built.toShape.fst eq.symm,← he]
    exact (hh ht).le
  apply Tracks.over g.built.toShape
  intro y hy
  have hh (ht : G.a.1 < y.1) : 0 < gap l y := by
    rw [← he] at ht
    exact hg.trans_lt (gap_up ht (show sec P.b y < l.1 by
      rw [h.finish.secant (g.diag _ hy) ht]; linarith))
  refine ⟨?_,fun ht _ => hh ht⟩
  rcases (g.built.bounds _ hy).1.eq_or_lt with eq|ht
  · rwa [g.built.chain.eq hy g.built.toShape.fst eq.symm,← he]
  exact (hh ht).le

lemma through_left (h : Stage k δ L Q) (g : Blank k G) (he : G.b = Q.a)
    (hd : δ < 1/2) (hl : 2 < L) (hm : l ∈ Wires true Q) : Tracks G l := by
  rcases h.sides l hm with ⟨ha,hg,_⟩|⟨ha,hg,_⟩
  · apply Tracks.over g.built.toShape
    intro y hy
    have hh (ht : y.1 < G.b.1) : 0 < gap l y := by
      rw [he] at ht
      exact hg.trans_lt (gap_down ht (show l.1 < sec y Q.a by
        rw [(g.diag _ hy).secant h.start ht]; linarith [(abs_lt.mp ha).2]))
    refine ⟨?_,fun _ ht => hh ht⟩
    rcases (g.built.bounds _ hy).2.eq_or_lt with eq|ht
    · rwa [g.built.chain.eq hy g.built.toShape.snd eq,he]
    exact (hh ht).le
  apply Tracks.under g.built.toShape
  intro y hy
  have hh (ht : y.1 < G.b.1) : gap l y < 0 := by
    rw [he] at ht
    exact (gap_up ht (show sec y Q.a < l.1 by
      rw [(g.diag _ hy).secant h.start ht]; linarith)).trans_le hg
  refine ⟨?_,fun _ ht => hh ht⟩
  rcases (g.built.bounds _ hy).2.eq_or_lt with eq|ht
  · rwa [g.built.chain.eq hy g.built.toShape.snd eq,he]
  exact (hh ht).le

end Kup.UM
end

noncomputable section
namespace Kup.UM
open Finset
open scoped Classical

variable {P Q G : Row} {k : ℕ} {δ L : ℝ}

def stitch (P G Q : Row) := cat (cat P G) Q

lemma stitch_wires (P Q : Row) (g : Blank k G) :
    Wires true (stitch P G Q) = Wires true P ∪ Wires true Q := by
  have hn : Wires true G = ∅ := eq_empty_iff_forall_notMem.mpr fun _ h => g.none h
  rw [stitch,Wires.cat_eq,Wires.cat_eq,hn,union_empty]

lemma stitch_built (h : Stage k δ L P) (f : Stage k δ L Q)
    (hd : δ < 1/2) (hl : 2 < L) (s : Separate P Q)
    (g : Blank k G) (ha : P.b = G.a) (hb : G.b = Q.a) : Built true k (stitch P G Q) := by
  have hs : Seam true P G := by
    right
    intro e he t ht he' _
    have hz : OnH e.2 := he' ▸ h.finish
    obtain ⟨hp,_,hx⟩ := h.built.edges _ he
    rcases (h.hemi _ hp).eq_or_lt with eq|lt
    · exact Or.inr ⟨⟨rfl,eq,hz⟩,rfl,g.flat ht⟩
    · left
      rw [(g.flat ht).slope (g.built.edges _ ht).2.2]
      exact hz.after hx lt
  have hu := h.built.append g.built ha hs
    (fun _ hm => through_right h g ha hd hl hm) (fun _ hm => (g.none hm).elim)
  apply hu.append f.built hb
  · right
    intro e he t ht he' ht'
    have hg : e ∈ G.E := by
      rcases mem_union.mp he with he|he
      · have hb' : e.2 = G.b := he'
        have hz := (h.built.toShape.box he).2
        rw [hb',hb] at hz
        exact (s.lt.not_ge hz).elim
      exact he
    have hz : OnH t.1 := ht' ▸ f.start
    obtain ⟨_,hq,hx⟩ := f.built.edges _ ht
    rcases (f.hemi _ hq).eq_or_lt with eq|lt
    · exact Or.inr ⟨⟨rfl,g.flat hg⟩,rfl,hz,eq⟩
    · left
      rw [(g.flat hg).slope (g.built.edges _ hg).2.2]
      exact hz.before hx lt
  · intro l hm
    rw [Wires.cat_eq] at hm
    have hm' := (mem_union.mp hm).resolve_right (fun m => g.none m)
    rcases cross_to_right h f hd hl s hm' with hh|hh
    · exact Tracks.below f.built.toShape hh
    · exact Tracks.above f.built.toShape hh
  · intro l hm
    apply Tracks.append h.built.toShape g.built.toShape ha _ (through_left f g hb hd hl hm)
    rcases cross_to_left h f hd hl s hm with hh|hh
    · exact Tracks.above h.built.toShape hh
    · exact Tracks.below h.built.toShape hh

lemma stitch_anchor (h : Stage k δ L P) (f : Stage k δ L Q)
    (hd : δ < 1/2) (hl : 2 < L) (s : Separate P Q)
    (g : Blank k G) (ha : P.b = G.a) (hb : G.b = Q.a) : Anchored (stitch P G Q) := by
  intro x hx ho l hm m hn el em
  rw [stitch_wires P Q g] at hm hn
  have he₁ (z : Wire) (hz : z ∈ Wires true P) (he : gap z x = 0) : x ∈ P.V := by
    have ht : x.1 ≤ P.b.1 := by
      by_contra! ht
      rcases far_right h hd hl hz ho ht with hh|hh
      · exact hh.2.ne he
      · exact hh.2.ne' he
    rcases mem_union.mp hx with hx|hx
    · rcases mem_union.mp hx with hx|hx
      · exact hx
      rw [ha] at ht
      rw [g.built.chain.eq hx g.built.toShape.fst (le_antisymm ht (g.built.bounds _ hx).1),← ha]
      exact h.built.toShape.snd
    exact (s.lt.not_ge ((f.built.bounds _ hx).1.trans ht)).elim
  have he₂ (z : Wire) (hz : z ∈ Wires true Q) (he : gap z x = 0) : x ∈ Q.V := by
    have ht : Q.a.1 ≤ x.1 := by
      by_contra! ht
      rcases far_left f hd hl hz ho ht with hh|hh
      · exact hh.2.ne' he
      · exact hh.2.ne he
    rcases mem_union.mp hx with hx|hx
    · rcases mem_union.mp hx with hx|hx
      · exact (s.lt.not_ge (ht.trans (h.built.bounds _ hx).2)).elim
      rw [← hb] at ht
      rw [g.built.chain.eq hx g.built.toShape.snd (le_antisymm (g.built.bounds _ hx).2 ht),hb]
      exact f.built.toShape.fst
    exact hx
  have dn (hp : x ∈ P.V) (hq : x ∈ Q.V) : False :=
    s.lt.not_ge ((f.built.bounds _ hq).1.trans (h.built.bounds _ hp).2)
  rcases mem_union.mp hm with hm|hm <;> rcases mem_union.mp hn with hn|hn
  · exact h.anchor x (he₁ l hm el) ho l hm m hn el em
  · exact (dn (he₁ l hm el) (he₂ m hn em)).elim
  · exact (dn (he₁ m hn em) (he₂ l hm el)).elim
  · exact f.anchor x (he₂ l hm el) ho l hm m hn el em

lemma stitch_stage (h : Stage k δ L P) (f : Stage k δ L Q)
    (hd : δ < 1/2) (hl : 2 < L) (s : Separate P Q)
    (g : Blank k G) (ha : P.b = G.a) (hb : G.b = Q.a) : Stage k δ L (stitch P G Q) := by
  refine ⟨stitch_built h f hd hl s g ha hb,h.start,f.finish,?_,
    stitch_anchor h f hd hl s g ha hb,?_⟩
  · intro x hx
    rcases mem_union.mp hx with hx|hx
    · exact (mem_union.mp hx).elim (h.hemi x) (fun hm => (g.diag x hm).le)
    exact f.hemi x hx
  intro l hm
  rw [stitch_wires P Q g] at hm
  rcases mem_union.mp hm with hm|hm
  · have ht := far_right h hd hl hm f.finish (s.lt.trans f.built.lt)
    rcases h.sides l hm with ⟨h₁,h₂,_⟩|⟨h₁,h₂,_⟩
    · exact Or.inl ⟨h₁,h₂,(ht.resolve_right
        (fun ht => by linarith [ht.1,(abs_lt.mp h₁).2])).2.le⟩
    exact Or.inr ⟨h₁,h₂,(ht.resolve_left (fun ht => by linarith [ht.1])).2.le⟩
  · have ht := far_left f hd hl hm h.start (h.built.lt.trans s.lt)
    rcases f.sides l hm with ⟨h₁,_,h₂⟩|⟨h₁,_,h₂⟩
    · exact Or.inl ⟨h₁,(ht.resolve_right
        (fun ht => by linarith [ht.1,(abs_lt.mp h₁).2])).2.le,h₂⟩
    exact Or.inr ⟨h₁,(ht.resolve_left (fun ht => by linarith [ht.1])).2.le,h₂⟩

lemma stitch_sources (h : Stage k δ L P) (f : Stage k δ L Q) (s : Separate P Q)
    (G : Row) : (sources P).card + (sources Q).card ≤ (sources (stitch P G Q)).card := by
  have hd : Disjoint (sources P) (sources Q) := by
    apply disjoint_left.mpr
    intro p hp hq
    exact s.lt.not_ge ((f.built.bounds _ (f.built.sub (mem_filter.mp hq).1)).1.trans
      (h.built.bounds _ (h.built.sub (mem_filter.mp hp).1)).2)
  rw [← card_union_of_disjoint hd,stitch,sources.cat_eq,sources.cat_eq]
  apply card_le_card
  intro p hp
  exact mem_union.mpr ((mem_union.mp hp).imp_left (mem_union_left _))

end Kup.UM
end

noncomputable section
namespace Kup.UX
open Finset Filter Topology
open scoped Classical

def curve (e x : ℝ) : Pt := (x,x-e*(x+1)^2)
def rad (e m a : ℝ) := 1-4*(e/(1-m))*(a+1)
def rootAt (e m a : ℝ) := 2*(a+1)/(1+Real.sqrt (rad e m a))-1

variable {k : ℕ} {P : Row} {l m : Wire} {v p q : Pt} {e a t : ℝ}

theorem radLimit (m a : ℝ) : ∀ᶠ e in 𝓝 0, 0 ≤ rad e m a := by
  have hc : ContinuousAt (fun e => rad e m a) 0 := by
    unfold rad
    fun_prop
  exact (continuousAt_const.eventually_lt hc (show 0 < rad 0 m a by simp [rad])).mono
    fun _ h => h.le

theorem solve_rad (he : 0 ≤ 1-4*t*a) :
    let y := 2*a/(1+Real.sqrt (1-4*t*a))
    y-a = t*y^2 := by
  have hn := Real.sqrt_nonneg (1-4*t*a)
  have hs := Real.sq_sqrt he
  dsimp only
  have hp : 0 < 1+Real.sqrt (1-4*t*a) := by positivity
  generalize Real.sqrt (1-4*t*a) = x at *
  field_simp
  linear_combination -a*hs

theorem rootAt_gap (hu : OnH v) (hg : gap l v = 0)
    (hl : l.1 ≠ 1) (he : 0 ≤ rad e l.1 v.1) :
    gap l (curve e (rootAt e l.1 v.1)) = 0 := by
  have hy : rootAt e l.1 v.1-v.1 =
      (e/(1-l.1))*(rootAt e l.1 v.1+1)^2 := by
    unfold rootAt rad
    rw [sub_add_cancel]
    rw [sub_sub,add_comm (1:ℝ) v.1]
    exact solve_rad (a := v.1+1) (t := e/(1-l.1)) he
  have hy' := congrArg (fun x => x*(1-l.1)) hy
  rw [mul_right_comm,div_mul_cancel₀ _ (sub_ne_zero.mpr hl.symm)] at hy'
  unfold gap atX at hg
  rw [show v.2 = v.1 from hu] at hg
  simp only [curve,gap,atX]
  linear_combination hg-hy'

def bentPt (D : Finset Wire) (e : ℝ) (p : Pt) : Pt :=
  if OnH p then
    if h : ∃ l ∈ D, gap l p = 0 then curve e (rootAt e h.choose.1 p.1)
    else curve e p.1
  else p

theorem rigid (D : Finset Wire) (e : ℝ) (h : p.2 < p.1) : bentPt D e p = p :=
  ite_eq_right h.ne

theorem baseStill (D : Finset Wire) (e : ℝ) : bentPt D e (-1,-1) = (-1,-1) := by
  unfold bentPt
  rw [ite_eq_left (show OnH (-1,-1) from rfl)]
  split <;> simp [rootAt,curve]

theorem onCurve (D : Finset Wire) (e : ℝ) (h : OnH p) :
    (bentPt D e p).2 = (bentPt D e p).1-e*((bentPt D e p).1+1)^2 := by
  unfold bentPt
  rw [ite_eq_left h]
  split <;> rfl

theorem rootCont (a m : ℝ) : Tendsto (fun e => rootAt e m a) (𝓝 0) (𝓝 a) := by
  have hc : ContinuousAt (fun e => rootAt e m a) 0 := by
    unfold rootAt rad
    fun_prop (disch := positivity)
  have h₀ : rootAt 0 m a = a := by
    simp [rootAt,rad]
    ring
  simpa only [h₀] using hc.tendsto

theorem bendCont (D : Finset Wire) (p : Pt) :
    Tendsto (fun e => bentPt D e p) (𝓝 0) (𝓝 p) := by
  by_cases h : OnH p
  · have aux {x : ℝ → ℝ} (hx : Tendsto x (𝓝 0) (𝓝 p.1)) :
        Tendsto (fun e => curve e (x e)) (𝓝 0) (𝓝 p) := by
      have hu := hx.prodMk_nhds (hx.sub ((tendsto_id :
        Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).mul ((hx.add (tendsto_const_nhds (x := 1))).pow 2)))
      have he : p.2 = p.1 := h
      have ht : (p.1,p.1-0*(p.1+1)^2) = p := Prod.ext rfl (by simp [he])
      rw [ht] at hu
      exact hu
    simp only [bentPt,ite_eq_left h]
    by_cases h' : ∃ l ∈ D, gap l p = 0
    · simp only [dite_eq_left h']
      exact aux (rootCont _ _)
    simp only [dite_eq_right h']
    exact aux tendsto_const_nhds
  simp only [bentPt,ite_eq_right h]
  exact tendsto_const_nhds

theorem wireOff (hp : Shape k P) (hl : l ∈ Wires true P)
    (hv : OnH v) (hg : gap l v = 0) : l.1 ≠ 1 := by
  intro he
  have ht : l = topLine := by
    simp only [gap,atX,he,one_mul,show v.2 = v.1 from hv] at hg
    exact Prod.ext he (show l.2 = 0 by linarith)
  obtain ⟨b,hb,hn,rfl⟩ := Wires.mem.mp hl
  have ha := wire_left b
  have hc := wire_right (hp.edges _ hb).2.2
  rw [ht] at ha hc
  simp only [gap,atX,topLine,one_mul,add_zero,sub_eq_zero] at ha hc
  exact hn ⟨rfl,ha.symm,hc.symm⟩

theorem bendGap (hp : Shape k P) (ha : Anchored P) (hv : v ∈ P.V)
    (hl : l ∈ Wires true P) (hg : gap l v = 0) :
    ∀ᶠ e in 𝓝 0, gap l (bentPt (Wires true P) e v) = 0 := by
  by_cases h : OnH v
  · have a : ∃ m ∈ Wires true P, gap m v = 0 := ⟨l,hl,hg⟩
    have b := ha v hv h _ a.choose_spec.1 l hl a.choose_spec.2 hg
    filter_upwards [radLimit l.1 v.1] with e he
    simp only [bentPt,ite_eq_left h,dite_eq_left a,b]
    exact rootAt_gap h hg (wireOff hp hl h hg) he
  exact Eventually.of_forall fun _ => by simp [bentPt,h,hg]

theorem gapLimit {f : ℝ → Pt} {g : ℝ → Wire} (hf : Tendsto f (𝓝 0) (𝓝 v))
    (hg : Tendsto g (𝓝 0) (𝓝 l)) :
    Tendsto (fun e => gap (g e) (f e)) (𝓝 0) (𝓝 (gap l v)) :=
  ((hg.fst_nhds.mul hf.fst_nhds).add hg.snd_nhds).sub hf.snd_nhds

theorem bendSame (hp : Shape k P) (ha : Anchored P) :
    ∀ᶠ e in 𝓝 0, ∀ l ∈ Wires true P, Same P (bentPt (Wires true P) e) l l := by
  refine (eventually_all_finset _).2 fun l hl => ?_
  unfold Same
  refine (eventually_all_finset _).2 fun v hv => ?_
  have ht := gapLimit (bendCont (Wires true P) v) (tendsto_const_nhds (x := l))
  rcases lt_trichotomy 0 (gap l v) with h|h|h
  · exact (tendsto_const_nhds.eventually_lt ht h).mono
      fun _ hm => ⟨iff_of_true hm h,iff_of_false hm.not_gt h.not_gt⟩
  · filter_upwards [bendGap hp ha hv hl h.symm] with e he
    simp [he,← h]
  exact (ht.eventually_lt tendsto_const_nhds h).mono
    fun _ hm => ⟨iff_of_false hm.not_gt h.not_gt,iff_of_true hm h⟩

theorem secLimit {f g : ℝ → Pt} (hf : Tendsto f (𝓝 0) (𝓝 p))
    (hg : Tendsto g (𝓝 0) (𝓝 q)) (h : p.1 < q.1) :
    Tendsto (fun e => sec (f e) (g e)) (𝓝 0) (𝓝 (sec p q)) :=
  (hg.snd_nhds.sub hf.snd_nhds).div (hg.fst_nhds.sub hf.fst_nhds)
    (sub_pos.mpr h).ne'

theorem wireLimit (D : Finset Wire) {b : Chord} (h : b.1.1 < b.2.1) :
    Tendsto (fun e => wire (pushChord (bentPt D e) b)) (𝓝 0) (𝓝 (wire b)) := by
  have hf := bendCont D b.1
  have hg := bendCont D b.2
  have ht := secLimit hf hg h
  exact ht.prodMk_nhds (hf.snd_nhds.sub (ht.mul hf.fst_nhds))

theorem curveSlope (hp : p.2 = p.1-e*(p.1+1)^2)
    (hq : q.2 = q.1-e*(q.1+1)^2) (h : p.1 < q.1) :
    sec p q = 1-e*(p.1+q.1+2) := by
  unfold sec
  rw [div_eq_iff (sub_pos.mpr h).ne',hp,hq]
  ring

theorem curveAbove (hp : p.2 = p.1-e*(p.1+1)^2)
    (hq : q.2 = q.1-e*(q.1+1)^2) (hv : v.2 = v.1-e*(v.1+1)^2) (he : 0 < e)
    (h : p.1 < q.1) (hout : v.1 < p.1 ∨ q.1 < v.1) : 0 < gap (link p q) v := by
  have ht : gap (link p q) v = e*((v.1-p.1)*(v.1-q.1)) := by
    simp only [gap,link,thru,atX,hp,hv,curveSlope hp hq h]
    ring
  rw [ht]
  apply mul_pos he
  rcases hout with hl|hr
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr hl) (sub_neg.mpr (hl.trans h))
  · exact mul_pos (sub_pos.mpr (h.trans hr)) (sub_pos.mpr hr)

end Kup.UX
end

noncomputable section
namespace Kup.UX
open Finset Filter Topology
open scoped Classical

variable {k : ℕ} {P : Row} {D : Finset Wire} {e δ : ℝ} {a b : Chord}

theorem swapSoft (hr : Rise k P (bentPt D e)) (he : 0 < e)
    (ha : a ∈ P.E) (hb : b ∈ P.E) (hj : a.2 = b.1) (h₁ : Flat a) (h₂ : Flat b) :
    (wire (pushChord (bentPt D e) b)).1 < (wire (pushChord (bentPt D e) a)).1 := by
  let F := bentPt D e
  obtain ⟨x,y,hx⟩ := hr.edges _ ha
  obtain ⟨u,v,hu⟩ := hr.edges _ hb
  have h₃ := hr.time _ x _ y hx
  have h₄ := hr.time _ u _ v hu
  change sec (F b.1) (F b.2) < sec (F a.1) (F a.2)
  rw [curveSlope (onCurve _ _ h₂.1) (onCurve _ _ h₂.2) h₄,
    curveSlope (onCurve _ _ h₁.1) (onCurve _ _ h₁.2) h₃]
  rw [hj] at h₃ ⊢
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left (by linarith) he) _

theorem turnEvt (D : Finset Wire) (hp : Shape k P) :
    ∀ᶠ e in 𝓝 0, 0 < e → Turns false P (bentPt D e) := by
  have ht : ∀ᶠ e in 𝓝 0, ∀ a ∈ P.E, ∀ b ∈ P.E, (wire a).1 < (wire b).1 →
      (wire (pushChord (bentPt D e) a)).1 < (wire (pushChord (bentPt D e) b)).1 := by
    refine (eventually_all_finset _).2 fun a ha => (eventually_all_finset _).2 fun b hb => ?_
    by_cases h : (wire a).1 < (wire b).1
    · exact ((wireLimit D (hp.edges _ ha).2.2).fst_nhds.eventually_lt
        (wireLimit D (hp.edges _ hb).2.2).fst_nhds h).mono fun _ h' _ => h'
    exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [ht,ordEvt P.V (f := bentPt D) (fun v _ => bendCont D v)]
    with e h ho he a ha b hb hj
  refine ⟨h _ ha _ hb,fun hs => Or.inl ?_⟩
  rcases hs with hs|⟨h₁,h₂⟩
  · exact h _ hb _ ha hs
  exact swapSoft (P := P) (k := k) (D := D) ⟨hp,ho⟩ he ha hb hj h₁.2 h₂.2

theorem liftTrack (hr : Rise k P (bentPt D e)) (he : 0 < e)
    (ha : a ∈ P.E) (h₁ : Flat a) (hh : ∀ v ∈ P.V, v.2 ≤ v.1)
    (hs : ∀ v ∈ P.V, v.2 < v.1 → 0 < gap (wire (pushChord (bentPt D e) a)) (bentPt D e v)) :
    Tracks (relabel (bentPt D e) P) (wire (pushChord (bentPt D e) a)) := by
  apply hr.shape.traverse (mem_image_of_mem _ ha)
  intro p hp ho
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
  rcases (hh _ hv).lt_or_eq with h|h
  · exact hs _ hv h
  obtain ⟨x,y,hx⟩ := hr.edges _ ha
  exact curveAbove (onCurve _ _ h₁.1) (onCurve _ _ h₁.2) (onCurve _ _ h) he
    (hr.time _ x _ y hx) ho

theorem trackEvt (D : Finset Wire) (hp : Shape k P) (hh : ∀ v ∈ P.V, v.2 ≤ v.1) :
    ∀ᶠ e in 𝓝 0, 0 < e → ∀ a ∈ deferE P,
      Tracks (relabel (bentPt D e) P) (wire (pushChord (bentPt D e) a)) := by
  have ht : ∀ᶠ e in 𝓝 0, ∀ a ∈ deferE P, ∀ v ∈ P.V, v.2 < v.1 →
      0 < gap (wire (pushChord (bentPt D e) a)) (bentPt D e v) := by
    refine (eventually_all_finset _).2 fun a ha => (eventually_all_finset _).2 fun v hv => ?_
    by_cases h : v.2 < v.1
    · obtain ⟨hE,hF⟩ := mem_filter.mp ha
      have hs := (hp.edges _ hE).2.2
      have hm := gapLimit (bendCont D v) (wireLimit D hs)
      have hg : 0 < gap (wire a) v := by
        rw [axisWire hF hs]
        simpa [gap,topLine,atX] using sub_pos.mpr h
      exact (tendsto_const_nhds.eventually_lt hm hg).mono fun _ h' _ => h'
    exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [ht,ordEvt P.V (f := bentPt D) (fun v _ => bendCont D v)]
    with e h ho he a ha
  obtain ⟨hE,hF⟩ := mem_filter.mp ha
  exact liftTrack (P := P) (k := k) (D := D) ⟨hp,ho⟩ he hE hF hh (h _ ha)

theorem approxEvt (D : Finset Wire) (hp : Shape k P) (hd : 0 < δ) :
    ∀ᶠ e in 𝓝 0, ∀ a ∈ deferE P,
      |(wire (pushChord (bentPt D e) a)).1-1| < δ ∧
      |(wire (pushChord (bentPt D e) a)).2| < δ := by
  refine (eventually_all_finset _).2 fun a ha => ?_
  obtain ⟨hE,hF⟩ := mem_filter.mp ha
  have hs := (hp.edges _ hE).2.2
  have ht := wireLimit D hs
  rw [axisWire hF hs] at ht
  exact ((ht.fst_nhds.sub (tendsto_const_nhds (x := 1))).abs.eventually_lt tendsto_const_nhds
    (by simp [topLine,hd])).and (ht.snd_nhds.abs.eventually_lt tendsto_const_nhds
    (by simp [topLine,hd]))

theorem bendWires (hr : Rise k P (bentPt D e))
    (hs : ∀ l ∈ Wires true P, Same P (bentPt D e) l l) :
    Wires false (relabel (bentPt D e) P) =
      Wires true P ∪ (deferE P).image (fun a => wire (pushChord (bentPt D e) a)) := by
  rw [Wires.strict]
  ext l
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    by_cases hf : Flat a
    · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨ha,hf⟩))
    have hw := Wires.edge (d := true) ha (fun h' => hf h'.2)
    rw [(hs _ hw).eq hr ha rfl]
    exact mem_union_left _ hw
  intro h
  rcases mem_union.mp h with hl|hl
  · obtain ⟨a,ha,_,rfl⟩ := Wires.mem.mp hl
    exact mem_image.mpr ⟨_,mem_image_of_mem _ ha,(hs _ hl).eq hr ha rfl⟩
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hl
  exact mem_image_of_mem _ (mem_image_of_mem _ (mem_filter.mp ha).1)

theorem bendNear (P : Row) (D : Finset Wire) (hd : 0 < δ) :
    ∀ᶠ e in 𝓝 0, ∀ v ∈ P.V, |(bentPt D e v).1-v.1| < δ ∧ |(bentPt D e v).2-v.2| < δ := by
  refine (eventually_all_finset _).2 fun v hv => ?_
  have ht := bendCont D v
  exact ((ht.fst_nhds.sub tendsto_const_nhds).abs.eventually_lt tendsto_const_nhds
    (by simpa using hd : |v.1-v.1| < δ)).and
    ((ht.snd_nhds.sub tendsto_const_nhds).abs.eventually_lt tendsto_const_nhds
    (by simpa using hd : |v.2-v.2| < δ))

theorem bendSigns (P : Row) (D U : Finset Wire) :
    ∀ᶠ e in 𝓝 0, ∀ l ∈ U, ∀ v ∈ P.V,
      (0 < gap l v → 0 < gap l (bentPt D e v)) ∧
      (gap l v < 0 → gap l (bentPt D e v) < 0) := by
  refine (eventually_all_finset _).2 fun l _ => (eventually_all_finset _).2 fun v _ => ?_
  have ht := gapLimit (bendCont D v) (tendsto_const_nhds (x := l))
  refine Eventually.and ?_ ?_
  · by_cases h : 0 < gap l v
    · exact (tendsto_const_nhds.eventually_lt ht h).mono fun _ h' _ => h'
    exact Eventually.of_forall fun _ h' => (h h').elim
  by_cases h : gap l v < 0
  · exact (ht.eventually_lt tendsto_const_nhds h).mono fun _ h' _ => h'
  exact Eventually.of_forall fun _ h' => (h h').elim

end Kup.UX
end

namespace Kup
open Finset Filter Topology UX
open scoped Classical

theorem bendStage {k : ℕ} {P : Row} {δ : ℝ} (hp : Built true k P)
    (hh : ∀ v ∈ P.V, v.2 ≤ v.1) (ha : Anchored P) (hs : P.a = (-1,-1))
    (hd : 0 < δ) (U : Finset Wire) :
    ∃ F, Bent k P δ U F ∧
    (∀ x ∈ P.V, ∀ y ∈ P.V, x.1 < y.1 → (F x).1 < (F y).1) ∧
    (∀ l ∈ Wires false (relabel F P) \ Wires true P, 0 ≤ gap l P.a) := by
  let D := Wires true P
  have ht := hp.toShape
  have he := (ordEvt P.V (f := bentPt D) (fun v _ => bendCont D v)).and
    ((bendSame ht ha).and ((turnEvt D ht).and ((trackEvt D ht hh).and
    ((approxEvt D ht hd).and ((bendNear P D hd).and (bendSigns P D U))))))
  obtain ⟨e,hep,ho,hg,hj,htr,hx,hn,hsi⟩ := positive_choice he
  let F := bentPt D e
  have hr : Rise k P F := ⟨ht,ho⟩
  have hw := bendWires (D := D) (e := e) hr hg
  have hb : Built false k (relabel F P) := by
    apply (hj hep).built hr hp
    rw [hw]
    intro l hl
    rcases mem_union.mp hl with h|h
    · exact (hg _ h).track hr (hp.track _ h)
    obtain ⟨a,hE,rfl⟩ := mem_image.mp h
    exact htr hep a hE
  have hu : Wires false (relabel F P) \ Wires true P ⊆
      (deferE P).image (fun a => wire (pushChord F a)) := by
    intro l hl
    obtain ⟨hl,hnot⟩ := mem_sdiff.mp hl
    rw [hw] at hl
    exact (mem_union.mp hl).resolve_left hnot
  have hf : F P.a = P.a := by rw [hs];exact baseStill D e
  refine ⟨F,⟨hb,hf,fun _ _ h => rigid D e h,hn,hsi,?_,?_,
    (card_le_card hu).trans card_image_le⟩,ho,?_⟩
  · rw [hw]
    exact subset_union_left
  · intro l hl
    obtain ⟨a,hE,rfl⟩ := mem_image.mp (hu hl)
    exact hx a hE
  · intro l hl
    obtain ⟨a,hE,rfl⟩ := mem_image.mp (hu hl)
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hE
    obtain ⟨hx',hy',hlt⟩ := ht.edges _ h₁
    have hon : OnH P.a := by rw [hs];rfl
    rw [← hf]
    rcases (ht.box h₁).1.lt_or_eq with hk|hk
    · exact (curveAbove (onCurve D e h₂.1) (onCurve D e h₂.2)
        (onCurve D e hon) hep (ho _ hx' _ hy' hlt)
        (Or.inl (ho _ ht.fst _ hx' hk))).le
    rw [ht.chain.eq ht.fst hx' hk]
    exact (wire_left (pushChord F a)).ge

end Kup

noncomputable section
namespace Kup.UM
open Finset
open scoped Classical

variable {ι : Type} {R : ι → Row} {k S N D : ℕ} {δ L : ℝ} {T : Finset ι} {i : ι} {P : Row}

def Small (δ : ℝ) (P : Row) : Prop := ∀ p ∈ P.V, |p.1| < δ ∧ |p.2| < δ

structure Batch (k : ℕ) (δ L : ℝ) (R : ι → Row) (S N D : ℕ) : Prop where
  stage : ∀ i, Stage k δ L (R i)
  small : ∀ i, Small δ (R i)
  enough : ∀ i, S ≤ (sources (R i)).card
  wires : ∀ i, (Wires true (R i)).card ≤ N
  cost : ∀ i, (deferE (R i)).card ≤ D
  order : ∀ i j, i ≠ j → (R i).a.1 ≤ (R j).a.1 → Separate (R i) (R j)

structure Group (k : ℕ) (δ L : ℝ) (R : ι → Row) (S N D : ℕ) (T : Finset ι)
    (P : Row) : Prop where
  stage : Stage k δ L P
  small : Small δ P
  enough : T.card*S ≤ (sources P).card
  wires : (Wires true P).card ≤ T.card*N
  cost : (deferE P).card + weight k ≤ T.card*(D + weight k)
  first : ∃ i ∈ T, P.a = (R i).a
  loc : ∀ p ∈ P.V, ¬OnH p → ∃ i ∈ T, p ∈ (R i).V
  cover : ∀ l ∈ Wires true P, ∃ i ∈ T, l ∈ Wires true (R i)

lemma single (h : Batch k δ L R S N D) (i : ι) : Group k δ L R S N D {i} (R i) := by
  refine ⟨h.stage i,h.small i,?_,?_,?_,⟨i,mem_singleton_self _,rfl⟩,
    fun _ hp _ => ⟨i,mem_singleton_self _,hp⟩,fun _ hl => ⟨i,mem_singleton_self _,hl⟩⟩
  · simpa using h.enough i
  · simpa using h.wires i
  · simpa using Nat.add_le_add_right (h.cost i) (weight k)

lemma separate_group (h : Batch k δ L R S N D) (hp : Group k δ L R S N D T P)
    (hi : i ∉ T) (hm : ∀ j ∈ T, (R i).a.1 ≤ (R j).a.1) : Separate (R i) P := by
  have hs (j : ι) (hj : j ∈ T) := h.order i j (fun he => hi (he.symm ▸ hj)) (hm j hj)
  constructor
  · obtain ⟨j,hj,hp'⟩ := hp.first
    rw [hp']
    exact (hs j hj).lt
  intro x hx ho y hy hy'
  obtain ⟨j,hj,hz⟩ := hp.loc y hy hy'
  exact (hs j hj).bound x hx ho y hz hy'

lemma add_front (hk : 0 < k) (hd : δ < 1/2) (hl : 2 < L)
    (h : Batch k δ L R S N D) (hp : Group k δ L R S N D T P)
    (hi : i ∉ T) (hm : ∀ j ∈ T, (R i).a.1 ≤ (R j).a.1) :
    ∃ Q, Group k δ L R S N D (insert i T) Q := by
  have hs := separate_group h hp hi hm
  have hr := h.stage i
  obtain ⟨G,hg,ha,hb⟩ := blank hk hs.lt hr.finish hp.stage.start
  refine ⟨stitch (R i) G P,stitch_stage hr hp.stage hd hl hs hg ha.symm hb,?_,?_,?_,?_,
    ⟨i,mem_insert_self ..,rfl⟩,?_,?_⟩
  · intro p hq
    rcases mem_union.mp hq with hu|hu
    · rcases mem_union.mp hu with hu|hu
      · exact h.small i p hu
      obtain ⟨h₁,h₂⟩ := hg.built.bounds p hu
      rw [ha] at h₁
      rw [hb] at h₂
      have hs₁ := (abs_lt.mp (h.small i _ hr.built.toShape.snd).1).1
      have hs₂ := (abs_lt.mp (hp.small _ hp.stage.built.toShape.fst).1).2
      rw [show p.2 = p.1 from hg.diag _ hu]
      exact ⟨abs_lt.mpr ⟨hs₁.trans_le h₁,h₂.trans_lt hs₂⟩,
        abs_lt.mpr ⟨hs₁.trans_le h₁,h₂.trans_lt hs₂⟩⟩
    exact hp.small p hu
  · rw [card_insert_of_notMem hi,add_mul,one_mul, add_comm]
    exact (Nat.add_le_add (h.enough i) hp.enough).trans (stitch_sources hr hp.stage hs G)
  · rw [card_insert_of_notMem hi,add_mul,one_mul, add_comm,stitch_wires _ _ hg]
    exact (card_union_le _ _).trans (Nat.add_le_add (h.wires i) hp.wires)
  · rw [card_insert_of_notMem hi,add_mul,one_mul]
    have hc₁ := deferE.cat_le (R i) G
    have hc₂ := deferE.cat_le (cat (R i) G) P
    have hc₃ := deferE.count G
    rw [hg.size] at hc₃
    have hc₄ := hp.cost
    have hc₅ := h.cost i
    unfold stitch
    omega
  · intro p hq ho
    rcases mem_union.mp hq with hu|hu
    · rcases mem_union.mp hu with hu|hu
      · exact ⟨i,mem_insert_self ..,hu⟩
      exact (ho (hg.diag _ hu)).elim
    obtain ⟨j,hj,hz⟩ := hp.loc p hu ho
    exact ⟨j,mem_insert_of_mem hj,hz⟩
  · intro l hh
    rw [stitch_wires _ _ hg] at hh
    rcases mem_union.mp hh with hm|hm
    · exact ⟨i,mem_insert_self ..,hm⟩
    obtain ⟨j,hj,hz⟩ := hp.cover l hm
    exact ⟨j,mem_insert_of_mem hj,hz⟩

lemma combine (hk : 0 < k) (hd : δ < 1/2) (hl : 2 < L)
    (h : Batch k δ L R S N D) (hT : T.Nonempty) :
    ∃ P, Group k δ L R S N D T P := by
  suffices aux : ∀ n : ℕ, ∀ T : Finset ι, T.Nonempty → T.card ≤ n →
      ∃ P, Group k δ L R S N D T P from aux _ T hT le_rfl
  intro n
  induction n with
  | zero =>
    intro F hf hn
    exact (hf.card_pos.not_ge hn).elim
  | succ n ih =>
    intro F hf hn
    obtain ⟨i,hi,hmin⟩ := F.exists_min_image (fun i => (R i).a.1) hf
    by_cases ht : (F.erase i).Nonempty
    · obtain ⟨P,hp⟩ := ih (F.erase i) ht (by rw [card_erase_of_mem hi]; omega)
      have hm (j : ι) (hj : j ∈ F.erase i) := hmin j (mem_erase.mp hj).2
      simpa only [insert_erase hi] using add_front hk hd hl h hp (notMem_erase i F) hm
    · have he : F.erase i = ∅ := not_nonempty_iff_eq_empty.mp ht
      have eq := insert_erase hi
      rw [he] at eq
      rw [← eq]
      exact ⟨_,single h i⟩

end Kup.UM
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

namespace UM

variable {P : Row} {k q : ℕ} {η L L' w δ : ℝ}
variable {F : Cell q → Pt → Pt} {f : Cell q → Wire → Wire} {A B : Finset Pt}

lemma partition (hs : Stage k η L' P) : lowW η P ∪ highW L' P = Wires true P := by
  ext l
  simp only [mem_union,lowW,highW,mem_filter]
  exact ⟨fun h => h.elim And.left And.left,fun hl => (hs.sides l hl).imp
    (fun h => ⟨hl,h.1⟩) (fun h => ⟨hl,h.1⟩)⟩

lemma batch (hs : Stage k η L' P)
    (ha : ArrayGood q L w δ (lowW η P) (highW L' P) P.V F f A B) (he : δ ≤ 1/100) :
    Batch k δ L (fun i => relabel (F i) P) (sources P).card
      (Wires true P).card (deferE P).card := by
  have hmove (i : Cell q) : Moved P (F i) (f i) :=
    ⟨fun v hv u hu hx => (ha.within i v hv u hu hx).1,ha.fixed i,ha.below i,
      fun l hl => ha.signs i l (by rwa [partition hs])⟩
  have ht (i : Cell q) := moveStage hs (hmove i) (ha.low i) (ha.high i)
  refine ⟨fun i => (ht i).stage,?_,fun i => (ht i).src.ge,?_,fun i => (ht i).count,?_⟩
  · intro i p hp
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
    exact ha.near i v hv
  · intro i
    rw [(ht i).wires]; exact card_image_le
  · intro i j hn ht'
    constructor
    · rcases ha.apart i j hn with h|h
      · exact h _ hs.built.toShape.snd _ hs.built.toShape.fst
      exact ((h _ hs.built.toShape.fst _ hs.built.toShape.fst).not_ge ht').elim
    intro p hp _ z hz _
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    have hb := abs_lt.mp (ha.across i j hn x hx y hy)
    constructor <;> linarith

lemma hit (hs : Stage k η L' P)
    (ha : ArrayGood q L w δ (lowW η P) (highW L' P) P.V F f A B)
    (he : δ ≤ 1/100) (hl : 2 < L) (i : Cell q) (l : Wire)
    (hm : l ∈ Wires true (relabel (F i) P)) (hb : |l.1| < δ) :
    (∃ p ∈ A, gap l p = 0) ∧ (∃ p ∈ B, gap l p = 0) := by
  have hmove : Moved P (F i) (f i) :=
    ⟨fun v hv u hu hx => (ha.within i v hv u hu hx).1,ha.fixed i,ha.below i,
      fun l hl => ha.signs i l (by rwa [partition hs])⟩
  rw [(moveStage hs hmove (ha.low i) (ha.high i)).wires,← partition hs] at hm
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hm
  rcases mem_union.mp hz with hz|hz
  · exact ⟨ha.hitA i z hz,ha.hitB i z hz⟩
  linarith [ha.high i z hz,(abs_lt.mp hb).2]

lemma from_array (hk : 0 < k) (hq : 2 ≤ q) (he : δ ≤ 1/100) (hl : 2 < L)
    (hs : Stage k η L' P)
    (ha : ArrayGood q L w δ (lowW η P) (highW L' P) P.V F f A B) :
    ∃ Q, Mosaic k q w δ L P Q A B := by
  have hn : (univ : Finset (Cell q)).Nonempty :=
    ⟨(⟨0,by omega⟩,⟨0,by omega⟩),mem_univ _⟩
  have hcard : (univ : Finset (Cell q)).card = q^2 := by simp [Cell,pow_two]
  obtain ⟨Q,h⟩ := combine hk (by linarith : δ < 1/2) hl (batch hs ha he) hn
  have hlow := Nat.mul_le_mul_left q (show (lowW η P).card ≤ (Wires true P).card from
    card_filter_le _ _)
  have hhit (l : Wire) (hm : l ∈ lowW δ Q) :
      (∃ p ∈ A, gap l p = 0) ∧ (∃ p ∈ B, gap l p = 0) := by
    obtain ⟨hg,hb⟩ := mem_filter.mp hm
    obtain ⟨i,_,hi⟩ := h.cover l hg
    exact hit hs ha he hl i l hi hb
  refine ⟨Q,h.stage,h.small,ha.bendA,ha.bendB,ha.nearA,ha.nearB,
    ha.cardA.trans hlow,ha.cardB.trans hlow,fun l hm => (hhit l hm).1,
    fun l hm => (hhit l hm).2,?_,?_,?_⟩
  · rw [← hcard]; exact h.enough
  · rw [← hcard]; exact h.wires
  · rw [← hcard]
    exact (Nat.le_add_right _ _).trans h.cost

end UM

theorem mosaic {k q : ℕ} {w δ L L' : ℝ} (hk : 0 < k) (hq : 2 ≤ q) (hw : 0 < w)
    (hu : w ≤ 1) (hd : 0 < δ) (he : δ ≤ 1/100) (hl : 2 < L) (hr : L < L')
    (hl' : L' < 3) : MosaicSpec k q w δ L L' := by
  obtain ⟨η,hη,hb,harray⟩ := array hq hl hr hl' hw hu hd
  refine ⟨η,hη,hb,?_⟩
  intro P hp
  obtain ⟨R,hs,hi,hsrc,hcost,hcount⟩ := genericStage hp hη hb (hl.trans hr)
  obtain ⟨F,f,A,B,ha⟩ := harray (lowW η R) (highW L' R) R.V
    (fun _ hl => (mem_filter.mp hl).2) hi (fun _ hl => (mem_filter.mp hl).2)
    hs.built.chain hs.hemi (UM.slope_lb hs hη (hl.trans hr))
    (by rw [UM.partition hs]; exact hs.anchor)
  obtain ⟨Q,h⟩ := UM.from_array hk hq he hl hs ha
  refine ⟨Q,A,B,h.stage,h.compact,h.bendA,h.bendB,h.nearA,h.nearB,
    h.cardA.trans (Nat.mul_le_mul_left q hcount), h.cardB.trans (Nat.mul_le_mul_left q hcount),
    h.hitA,h.hitB,?_,h.count.trans (Nat.mul_le_mul_left _ hcount),
    h.cost.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hcost _))⟩
  rw [← hsrc]; exact h.many

end Kup
end
