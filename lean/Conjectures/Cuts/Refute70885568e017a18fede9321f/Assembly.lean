import Conjectures.Cuts.Refute70885568e017a18fede9321f.Geometry
import Conjectures.Cuts.Refute70885568e017a18fede9321f.Ranks
import Conjectures.Cuts.Refute70885568e017a18fede9321f.Transport
import Conjectures.Cuts.Refute70885568e017a18fede9321f.Arcs

-- The recursive step, including all crossings and the budget for its iteration.

noncomputable section
namespace Kup
open Finset
open scoped Classical

def startA : Pt := (-1,-1)
def common : ℝ := 3/2

def AllowedL (l : Wire) : Prop :=
  (l.1 ≤ 21/20 ∧ 0 ≤ gap l startA) ∨ (2 ≤ l.1 ∧ gap l startA < 0) ∨
  (l.1 = common ∧ 1 < l.2)

def AllowedR (v : Pt) (r : ℝ) (l : Wire) : Prop :=
  (l.1 ≤ common ∧ gap l v < 0) ∨ (2 ≤ l.1 ∧ 1/2 < gap l v) ∨
  (r < l.1 ∧ 0 ≤ gap l v)

structure LeftCap (k : ℕ) (U : Finset Wire) (V : Finset Pt) (E : Finset Chord) : Prop where
  panel : ∀ W : Finset Wire, U ⊆ W → (∀ l ∈ W, l ∉ U → AllowedL l) →
    Panel k (W.image (projL startA)) (0,-common) (1,startA.2) V E
  exact_lines : ∀ l, projL startA l ∈ E.image wire ↔ l ∈ U
  count : U.card ≤ weight k
  parallel : (U.filter (fun l => l.1 = common)).card = k
  slope : ∀ l ∈ U, (l.1 = common ∧ |l.2-1/2| < 1/10) ∨
    (|l.1-11/10| < 1/40 ∧ |l.2-1/10| < 1/20)
  above : ∀ l ∈ U, 0 ≤ gap l startA

structure RightCap (k : ℕ) (v : Pt) (r ε : ℝ) (U : Finset Wire)
    (V : Finset Pt) (E : Finset Chord) : Prop where
  panel : ∀ W : Finset Wire, U ⊆ W → (∀ l ∈ W, l ∉ U → AllowedR v r l) →
    Panel k (W.image (projR v)) (0,v.2) (1,common) V E
  exact_lines : ∀ l, projR v l ∈ E.image wire ↔ l ∈ U
  count : U.card ≤ weight k
  parallel : (U.filter (fun l => l.1 = common)).card = k
  slope : ∀ l ∈ U, (l.1 = common ∧ |l.2-3/2| < 1/10) ∨
    (l.1 < r ∧ |l.1-3| < ε ∧ |l.2+6| < ε)
  above : ∀ l ∈ U, 0 ≤ gap l v

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

structure Scale (w δ L : ℝ) : Prop where
  pos : 0 < w
  small : w ≤ 1
  tol : 0 < δ
  fine : δ < w/10000000
  steep : 2 < L
  margin : L+10*δ < 3

variable {P Q A C G : Row} {k : ℕ} {δ w L : ℝ} {u v p : Pt} {l : Wire}

theorem Scale.tiny (h : Scale w δ L) : δ < 1/10000000 := by linarith [h.small,h.fine]
theorem Scale.little (h : Scale w δ L) : δ < 1/2 := by linarith [h.tiny]

theorem Blank.stage (h : Blank k P) : Stage k δ L P :=
  ⟨h.built,h.diag _ h.built.fst,h.diag _ h.built.snd,fun _ hp => (h.diag _ hp).le,
    fun _ _ _ _ hl => (h.none hl).elim,fun _ hl => (h.none hl).elim⟩

theorem Blank.wires (h : Blank k P) : Wires true P = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ hl => h.none hl

structure Pad (k : ℕ) (δ L : ℝ) (Q : Row) (u : Pt) (P : Row) : Prop where
  stage : Stage k δ L P
  start : P.a = startA
  last : P.b = u
  keep : Q.J ⊆ P.J
  wires : Wires true P = Wires true Q
  region : ∀ p ∈ P.V, p ∈ Q.V ∨ OnH p
  cost : (deferE P).card ≤ (deferE Q).card + 4 * weight k

theorem pad_stage (h : Stage k δ L Q) (hk : 0 < k) (hd : δ < 1/2) (hl : 2 < L)
    (hu : OnH u) (ha : startA.1 < Q.a.1) (hb : Q.b.1 < u.1) :
    ∃ P, Pad k δ L Q u P := by
  have hs : OnH startA := rfl
  obtain ⟨x,hx,hx'⟩ := exists_between ha
  obtain ⟨y,hy,hy'⟩ := exists_between hb
  obtain ⟨A,hA,hA₁,hA₂⟩ := blank hk (v:=H x) hx hs rfl
  obtain ⟨G,hG,hG₁,hG₂⟩ := blank hk (u:=H x) hx' rfl h.start
  obtain ⟨F,hF,hF₁,hF₂⟩ := blank hk (v:=H y) hy h.finish rfl
  obtain ⟨C,hC,hC₁,hC₂⟩ := blank hk (u:=H y) hy' rfl hu
  let R := UM.stitch A G Q
  have hR : Stage k δ L R :=
    UM.stitch_stage hA.stage h hd hl
      ⟨by rw [hA₂];exact hx',fun _ hv hn => (hn (hA.diag _ hv)).elim⟩
      hG (hA₂.trans hG₁.symm) hG₂
  have hj : R.b = F.a := hF₁.symm
  have hp := UM.stitch_stage hR hC.stage hd hl
    ⟨by rw [hC₁];exact hy,fun _ _ _ _ hv hn => (hn (hC.diag _ hv)).elim⟩
    hF hj (hF₂.trans hC₁.symm)
  refine ⟨_,hp,hA₁,hC₂,fun _ hv => mem_union_left _ (mem_union_left _ (mem_union_right _ hv)),
    ?_,?_,?_⟩
  · rw [UM.stitch_wires _ _ hF,hC.wires,union_empty]
    dsimp [R]
    rw [UM.stitch_wires _ _ hG,hA.wires,empty_union]
  · intro v hv
    rcases mem_union.mp hv with hv|hv
    · rcases mem_union.mp hv with hv|hv
      · rcases mem_union.mp hv with hv|hv
        · exact Or.inr ((mem_union.mp hv).elim (hA.diag _) (hG.diag _))
        · exact Or.inl hv
      · exact Or.inr (hF.diag _ hv)
    exact Or.inr (hC.diag _ hv)
  · have h₁ := deferE.cat_le A G
    have h₂ := deferE.cat_le (cat A G) Q
    have h₃ := deferE.cat_le R F
    have h₄ := deferE.cat_le (cat R F) C
    change (deferE (cat (cat R F) C)).card ≤ _
    change (deferE R).card ≤ _ at h₂
    have h₅ := (deferE.count A).trans_eq hA.size
    have h₆ := (deferE.count C).trans_eq hC.size
    have h₇ := (deferE.count F).trans_eq hF.size
    have h₈ := (deferE.count G).trans_eq hG.size
    omega

theorem Scale.zero (h : Scale w δ L) (hx : |p.1| < δ) (hy : |p.2| < δ) :
    ZeroBox w p :=
  ⟨hx.trans (by linarith [h.fine,h.pos]),hy.trans (by linarith [h.fine,h.pos])⟩

theorem Stage.orig (h : Stage k δ L Q) (hb : ∀ v ∈ Q.V, |v.1| < δ ∧ |v.2| < δ)
    (hl : l ∈ Wires true Q) : CloseOrigin δ l := by
  obtain ⟨p,hp,he⟩ := h.built.toShape.locate hl
  exact ⟨p,(hb p hp).1,(hb p hp).2,he⟩

theorem Stage.sorted (h : Stage k δ L Q) (hs : Scale w δ L)
    (hb : ∀ v ∈ Q.V, |v.1| < δ ∧ |v.2| < δ) :
    SortedBox w (sources Q) := by
  have sub : sources Q ⊆ Q.V := fun _ hp => h.built.sub (mem_filter.mp hp).1
  refine ⟨h.built.chain.sub sub,fun _ hp => hs.zero (hb _ (sub hp)).1 (hb _ (sub hp)).2,?_⟩
  intro p hp q hq ht
  exact lt_trans (by linarith [hs.pos,hs.fine])
    (UM.slope_lb h hs.tol hs.steep p (sub hp) q (sub hq) ht)

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

variable {k : ℕ} {P Q C : Row} {w δ L : ℝ} {A : Finset Pt}
    {v x y : Pt} {l : Wire} {e : Chord}

abbrev RiseW (k : ℕ) (w δ : ℝ) (A : Finset Pt) (C : Row) :=
  Crest k 1 (1+2*δ) (-w) δ A ∅ C
abbrev ExitW (k : ℕ) (w δ : ℝ) (v : Pt) (P : Row) :=
  OutWing k (-w+2*δ) (-w+4*δ) v P

theorem west_crest (hk : 0 < k) (hs : Scale w δ L) (ha : Bend A (-w-δ) (-w+δ))
    (hb : ∀ p ∈ A, |p.1-1| < δ ∧ |p.2| < δ) : ∃ C, RiseW k w δ A C :=
  crest hk (by rw [abs_neg,abs_of_pos hs.pos];linarith [hs.small]) hs.tol (by linarith [hs.tiny])
    (by linarith [hs.tol]) (by linarith [hs.tiny]) ha hb (by simp)

theorem West.low (h : West w v) (hu : w ≤ 1) : v.2 < v.1 := by
  linarith [(abs_lt.mp h.1).1,(abs_lt.mp h.2).2]

theorem RiseW.near (h : RiseW k w δ A C) (hs : Scale w δ L) (hx : x ∈ C.V) :
    West w x := by
  have ht := h.row.bounds _ hx
  have h₀ := h.first
  have h₁ := h.last
  have h₂ := abs_lt.mp h.left
  have h₃ := hs.fine
  have h₄ := hs.pos
  have h₅ := hs.small
  refine ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,abs_lt.mpr ?_⟩
  rcases ht.1.eq_or_lt with hh|hh
  · rw [h.row.chain.eq hx h.row.fst hh.symm]
    constructor <;> linarith
  have hb := h.row.slope_lb (m:=-2) (fun e he => by
    linarith [(h.slope e he).1]) h.row.fst hx hh
  have hb' := h.row.slope_ub (m:=0) (fun e he => by
    linarith [(h.slope e he).2]) h.row.fst hx hh
  rw [lt_sec hh] at hb
  rw [sec_lt hh] at hb'
  constructor <;> linarith

theorem West.line (hv : West w v) (hs : Scale w δ L)
    (hl : -w-δ < l.1) (hr : l.1 < -w+4*δ) (he : gap l v = 0) : WestLine w l := by
  have hx := abs_lt.mp hv.1
  have hy := abs_lt.mp hv.2
  have h₁ := hs.fine
  have h₂ := hs.pos
  have h₃ := hs.small
  have hf : |l.1| < 2 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have hh := abs_lt.mp (show |l.1*(v.1-1)| < 2*(w/10000) by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hf.le (abs_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left hv.1 (by norm_num)))
  unfold gap atX at he
  exact ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,abs_lt.mpr ⟨by linarith,by linarith⟩⟩

theorem RiseW.line (h : RiseW k w δ A C) (hs : Scale w δ L) (he : e ∈ C.E) :
    WestLine w (wire e) := by
  have hm := h.slope _ he
  exact (h.near hs (h.row.edges _ he).1).line hs hm.1
    (by linarith [hm.2,hs.tol]) (wire_left _)

theorem RiseW.off (h : RiseW k w δ A C) (hs : Scale w δ L) (he : e ∈ C.E) :
    ¬ Flat e := fun hf => ((h.near hs (h.row.edges _ he).1).low hs.small).ne hf.1

theorem RiseW.arrive (h : RiseW k w δ A C) (he : e ∈ C.E) :
    0 ≤ gap (wire e) C.b := by
  rcases (h.row.box he).2.eq_or_lt with ht|ht
  · rw [h.row.chain.eq h.row.snd (h.row.edges _ he).2.1 ht.symm,wire_right (h.row.edges _ he).2.2]
  obtain ⟨hu,hv,he'⟩ := h.row.edges _ he
  exact (h.curve.outside hu hv he' h.row.snd (.inr ht)).le

theorem RiseW.leave (h : RiseW k w δ A C) (he : e ∈ C.E) :
    0 ≤ gap (wire e) C.a := by
  rcases (h.row.box he).1.eq_or_lt with ht|ht
  · rw [h.row.chain.eq h.row.fst (h.row.edges _ he).1 ht,wire_left]
  obtain ⟨hu,hv,he'⟩ := h.row.edges _ he
  exact (h.curve.outside hu hv he' h.row.fst (.inl ht)).le

theorem ExitW.line (h : ExitW k w δ v P) (hs : Scale w δ L) (hv : West w v)
    (hl : l ∈ Wires true P) : WestLine w l := by
  have hh := h.lines _ hl
  exact hv.line hs (by linarith [hs.tol,hh.2.1]) hh.2.2 hh.1

theorem depart_west (hk : 0 < k) (hs : Scale w δ L) (hv : West w v) :
    ∃ P, ExitW k w δ v P ∧ w/4 < P.a.1 := by
  obtain ⟨P,h,he⟩ := depart_full hk
    (show -w+2*δ < -w+4*δ by linarith [hs.tol])
    (by linarith [hs.pos,hs.fine]) (hv.low hs.small)
  refine ⟨P,h,?_⟩
  have hd : WestLine w (wire (P.a,P.b)) := ExitW.line h hs hv (h.exit he rfl)
  have hz : gap (wire (P.a,P.b)) P.a = 0 := wire_left (P.a,P.b)
  unfold gap atX at hz
  rw [show P.a.2 = P.a.1 from h.start] at hz
  have hm := (abs_lt.mp hd.1).1
  have hl := (abs_lt.mp hd.2).1
  have hneg : (wire (P.a,P.b)).1 < 0 := (hd.m hs.pos).2.trans (by linarith [hs.pos])
  by_contra! hle
  have h₁ := mul_le_mul_of_nonpos_left hle hneg.le
  have h₂ : -2 < (wire (P.a,P.b)).1 := by linarith [hs.small]
  have h₃ := mul_lt_mul_of_pos_right h₂ (show 0 < w/4 by linarith [hs.pos])
  linarith [hs.pos]

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

structure WestSide (k : ℕ) (w δ : ℝ) (A : Finset Pt) (Y : Row) : Prop where
  built : Built true k Y
  start : OnH Y.a
  time : w/4 < Y.a.1
  last : West w Y.b
  region : ∀ x ∈ Y.V, OnH x ∨ West w x
  anchor : Anchored Y
  lines : ∀ l ∈ Wires true Y, WestLine w l ∧ 0 ≤ gap l Y.a ∧ 0 ≤ gap l Y.b
  meet : ∀ l : Wire, |l.1| < δ → (∃ p ∈ A, gap l p = 0) → gap l Y.a < 0 →
    Tracks Y l ∧ 0 < gap l Y.b
  count : (Wires true Y).card ≤ (A.card+2)*weight k
  cost : (deferE Y).card ≤ weight k

variable {k : ℕ} {P Q C Y : Row} {w δ L : ℝ} {A : Finset Pt}
    {u v p : Pt} {l : Wire} {e : Chord}

theorem RiseW.less (h : RiseW k w δ A C) (hs : Scale w δ L) (g : ExitW k w δ C.a P)
    (he : e ∈ C.E) (f) (hf : f ∈ P.E) : (wire e).1 < (wire f).1 := by
  have h₁ := (h.slope _ he).2
  rcases g.built.toShape.complete hf with hr|hr
  · linarith [(g.lines _ hr).2.1,hs.tol]
  · linarith [hs.tiny,hs.pos]

theorem RiseW.together (h : RiseW k w δ A C) (hs : Scale w δ L) (g : ExitW k w δ C.a P) :
    Built true k (cat P C) := by
  refine g.built.append (h.row.upper h.curve) g.last
    (.inr fun _ he _ hf _ _ => .inl (h.less hs g hf _ he)) ?_ ?_
  · intro l hl
    exact h.row.right_over (g.lines _ hl).1.ge
      (fun f hf => (h.slope f hf).2.trans (by linarith [(g.lines _ hl).2.1,hs.tol]))
  · intro l hl
    obtain ⟨e,he,_,rfl⟩ := Wires.mem.mp hl
    exact g.built.toShape.left_over (by rw [g.last];exact h.leave he) (h.less hs g he)

theorem RiseW.cross (h : RiseW k w δ A C) (hs : Scale w δ L)
    (hsA : ∀ p ∈ A, |p.1-1| < δ ∧ |p.2| < δ)
    (g : ExitW k w δ C.a P) (hm : |l.1| < δ) (hl : ∃ p ∈ A, gap l p = 0)
    (ha : gap l P.a < 0) : Tracks (cat P C) l ∧ 0 < gap l C.b := by
  obtain ⟨p,hp,hz⟩ := hl
  have h₁ := abs_lt.mp (hsA _ hp).1
  have he : ∀ e ∈ C.E, (wire e).1 < l.1 := fun e he => by
    linarith [(h.slope e he).2,(abs_lt.mp hm).1,hs.pos,hs.fine]
  have hj := h.keep hp
  have hv := h.row.sub hj
  have hleft := h.row.gap_high he h.row.fst hv (by linarith [h.first,hs.tol])
  have hright := h.row.gap_high he hv h.row.snd (by linarith [h.last,hs.tol])
  refine ⟨Tracks.append g.built.toShape h.row g.last ?_ (h.row.rise hj hz he),hz.symm.trans_lt hright⟩
  apply Tracks.below g.built.toShape
  intro x hx
  rcases g.diag _ hx with rfl|hg
  · exact hleft.trans_eq hz
  rcases (g.built.bounds _ hx).1.eq_or_lt with h₀|h₀
  · rwa [g.built.chain.eq hx g.built.fst h₀.symm]
  have hh : l.1 < sec P.a x := by
    rw [g.start.secant hg h₀]
    linarith [(abs_lt.mp hm).2,hs.tiny]
  exact (gap_down h₀ hh).trans ha

theorem RiseW.side (h : RiseW k w δ A C) (hs : Scale w δ L)
    (hsA : ∀ p ∈ A, |p.1-1| < δ ∧ |p.2| < δ)
    (g : ExitW k w δ C.a P) (hx : w/4 < P.a.1) : WestSide k w δ A (cat P C) := by
  have hg := g.built.toShape
  have hv := h.near hs h.row.fst
  refine ⟨h.together hs g,g.start,hx,h.near hs h.row.snd,?_,?_,?_,
    fun _ hm hl ha => h.cross hs hsA g hm hl ha,?_,?_⟩
  · intro p hp
    rcases mem_union.mp hp with hp|hp
    · exact (g.diag _ hp).elim (fun hh => .inr (hh.symm ▸ hv)) Or.inl
    · exact .inr (h.near hs hp)
  · have hj : Anchored C := fun p hp hh => (((h.near hs hp).low hs.small).ne hh).elim
    apply g.anchor.cat hj
    · intro p hp hh l hl
      obtain ⟨e,he,_,rfl⟩ := Wires.mem.mp hl
      have ht : p.1 < P.b.1 := lt_of_le_of_ne (hg.bounds _ hp).2 (fun he' => g.low.ne (by
        rw [← g.last,← hg.chain.eq hp hg.snd he'];exact hh))
      have hl' := hg.gap_low (h.less hs g he) hp hg.snd ht
      rw [g.last] at hl'
      exact ((h.leave he).trans_lt hl').ne'
    · exact fun _ hp hh => (((h.near hs hp).low hs.small).ne hh).elim
  · rw [Wires.cat_eq]
    intro l hl
    rcases mem_union.mp hl with hl|hl
    · have he := g.lines _ hl
      have ht := h.row.gap_high (l:=l) (fun f hf =>
        (h.slope f hf).2.trans (by linarith [he.2.1,hs.tol])) h.row.fst h.row.snd h.row.lt
      exact ⟨g.line hs hv hl,g.gap_start (by linarith [hs.tiny,hs.pos]) hl,
        (he.1.symm.trans_lt ht).le⟩
    obtain ⟨e,he,_,rfl⟩ := Wires.mem.mp hl
    have ht := hg.gap_low (h.less hs g he) hg.fst hg.snd hg.lt
    rw [g.last] at ht
    exact ⟨h.line hs he,(h.leave he).trans ht.le,h.arrive he⟩
  · have hc := h.count
    rw [card_empty] at hc
    exact (Wires.cat_le true P C).trans ((Nat.add_le_add
      ((Wires.count _ _).trans_eq g.size) ((Wires.count _ _).trans hc)).trans_eq (by ring))
  · have hd : deferE C = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ hf => h.off hs (mem_filter.mp hf).1 (mem_filter.mp hf).2
    have h₁ := deferE.cat_le P C
    rw [hd,card_empty,Nat.add_zero] at h₁
    exact (h₁.trans (deferE.count P)).trans_eq g.size

theorem westSide (hk : 0 < k) (hs : Scale w δ L) (ha : Bend A (-w-δ) (-w+δ))
    (hb : ∀ p ∈ A, |p.1-1| < δ ∧ |p.2| < δ) : ∃ Y, WestSide k w δ A Y := by
  obtain ⟨C,h⟩ := west_crest hk hs ha hb
  obtain ⟨P,hg,hx⟩ := depart_west hk hs (h.near hs h.row.fst)
  exact ⟨_,h.side hs hb hg hx⟩

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

structure Front (d : Bool) (k : ℕ) (w δ L : ℝ) (S B : Finset Pt) (W X : Finset Wire) (F : Row) : Prop where
  built : Built d k F
  start : F.a = startA
  west : West w F.b
  region : ∀ p ∈ F.V, -(11/10) ≤ p.2 ∧ p.2 ≤ p.1+1/10
  keep : S ⊆ F.J
  off : ∀ p ∈ S, p.2 < p.1
  cross : ∀ p ∈ S, ∀ l : Wire, l.1 < -w/4 → gap l p = 0 →
    (∀ x ∈ F.V, x.1 < p.1 → 0 < gap l x) ∧ (∀ x ∈ F.V, p.1 < x.1 → gap l x < 0)
  westlines : ∀ l ∈ W, WestLine w l ∧ 0 ≤ gap l F.b ∧ 0 < gap l startA
  extra : ∀ l ∈ X, |l.1-1| < 1/100 ∧ |l.2| < 1/100 ∧ 0 ≤ gap l startA
  lines : ∀ l ∈ Wires d F, l ∈ W ∨ l ∈ X ∨
    (|l.1| < δ ∧ CloseOrigin δ l ∧ 0 < gap l startA ∧ 0 < gap l F.b ∧ ∃ p ∈ B, gap l p = 0) ∨
    (L < l.1 ∧ CloseOrigin δ l ∧ gap l startA < 0 ∧ 0 < gap l F.b)

def rightGroup (d : Bool) (w : ℝ) (R : Row) := (Wires d R).filter (EastLine w)
def sweep (F O R : Row) := cat (cat F O) R

structure SweepDone (d : Bool) (k : ℕ) (w L : ℝ) (X : Finset Wire) (F O R : Row) : Prop where
  built : Built d k (sweep F O R)
  outer : ∀ l ∈ Wires d (sweep F O R),
    (|l.1| < 3*w ∧ l.1 < 21/20 ∧ 0 < gap l startA ∧ gap l R.b < 0) ∨
    (L < l.1 ∧ gap l startA < 0 ∧ 0 ≤ gap l R.b ∧
      (1/2 < gap l R.b ∨ l ∈ Wires d R)) ∨
    (l ∈ X ∧ gap l R.b < 0)
  anchor : d = true → X = ∅ → Anchored F → Anchored R → Anchored (sweep F O R)

def SweepSpec : Prop :=
  ∀ {d : Bool} {k m : ℕ} {w δ L : ℝ} {S B : Finset Pt} {W X D U : Finset Wire} {F O R : Row},
    Scale w δ L → SortedBox w S → Front d k w δ L S B W X F →
    Ascent d k w δ L B U R → X ⊆ U → rightGroup d w R ⊆ D →
    Hollow k m w S W D F.b O → SweepDone d k w L X F O R

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

variable {k q : ℕ} {P Q I Y : Row} {w δ L : ℝ} {A B : Finset Pt}
    {u v p : Pt} {l : Wire} {e : Chord}

theorem at_diag (h : Shape k P) (g : Shape k Y) (he : P.b = Y.a) (ho : OnH Y.a)
    (hh : ∀ p ∈ P.V, p.2 ≤ p.1) (hg : ∀ p ∈ Y.V, p.2 ≤ p.1) : Seam true P Y := by
  right
  intro e h₁ f h₂ he' hf'
  have hx : OnH e.2 := (he'.trans he).symm ▸ ho
  have hy : OnH f.1 := hf'.symm ▸ ho
  obtain ⟨hp,-,ht⟩ := h.edges _ h₁
  obtain ⟨-,hq,ht'⟩ := g.edges _ h₂
  rcases (hh _ hp).eq_or_lt with h₃|h₃ <;> rcases (hg _ hq).eq_or_lt with h₄|h₄
  · exact .inr ⟨⟨rfl,h₃,hx⟩,rfl,hy,h₄⟩
  · exact .inl ((hy.before ht' h₄).trans_eq (OnH.secant h₃ hx ht).symm)
  · exact .inl ((hy.secant h₄ ht').trans_lt (hx.after ht h₃))
  · exact .inl ((hy.before ht' h₄).trans (hx.after ht h₃))

theorem WestSide.hemi (g : WestSide k w δ A Y) (hw : w ≤ 1) (p) (hp : p ∈ Y.V) :
    p.2 ≤ p.1 :=
  (g.region _ hp).elim (fun h => h.le) (fun h => (h.low hw).le)

theorem WestSide.slope (g : WestSide k w δ A Y) (hw : 0 < w) (he : e ∈ Y.E) :
    (wire e).1 ≤ 1 := by
  rcases g.built.toShape.complete he with hz|hz
  · linarith [((g.lines _ hz).1.m hw).2]
  exact hz.le

theorem WestSide.before (g : WestSide k w δ A Y) (hs : Scale w δ L)
    (h : Pad k δ L Q Y.a P) (hl : l ∈ Wires true Y) (p) (hp : p ∈ P.V)
    (ht : p.1 < P.b.1) : 0 < gap l p := by
  have hx := UM.slope_lb h.stage hs.tol hs.steep p hp _ h.stage.built.snd ht
  obtain ⟨hm,hg,-⟩ := g.lines _ hl
  rw [← h.last] at hg
  exact hg.trans_lt (gap_down ht (by linarith [(hm.m hs.pos).2,hs.fine,hs.pos]))

theorem Mosaic.end_lt (h : Mosaic k q w δ L I Q A B) (hs : Scale w δ L)
    (g : WestSide k w δ A Y) : Q.b.1 < Y.a.1 :=
  ((abs_lt.mp (h.compact _ h.stage.built.snd).1).2.trans
    (show δ < w/4 by linarith [hs.fine,hs.pos])).trans g.time

theorem Mosaic.start_lt (h : Mosaic k q w δ L I Q A B) (hs : Scale w δ L) :
    startA.1 < Q.a.1 :=
  lt_trans (show startA.1 < -δ by change -1 < -δ;linarith [hs.tiny])
    (abs_lt.mp (h.compact _ h.stage.built.fst).1).1

theorem Mosaic.pass (h : Mosaic k q w δ L I Q A B) (hs : Scale w δ L)
    (g : WestSide k w δ A Y) (hl : l ∈ Wires true Q) :
    Tracks Y l ∧ 0 < gap l Y.b := by
  have ht := UM.far_right h.stage hs.little hs.steep hl g.start (h.end_lt hs g)
  rcases ht with ⟨hm,hx⟩|⟨hm,hx⟩
  · have hl' : l ∈ lowW δ Q := by
      refine mem_filter.mpr ⟨hl,?_⟩
      rcases h.stage.sides _ hl with hh|hh
      · exact hh.1
      · linarith [hh.1,hs.steep]
    exact g.meet _ (mem_filter.mp hl').2 (h.hitA _ hl') hx
  · have hlt := fun e he => (g.slope hs.pos (e:=e) he).trans_lt hm
    exact ⟨g.built.toShape.right_over hx.le hlt,hx.trans
      (g.built.toShape.gap_high hlt g.built.fst g.built.snd g.built.lt)⟩

theorem Mosaic.join_west (h : Mosaic k q w δ L I Q A B) (hs : Scale w δ L)
    (g : WestSide k w δ A Y) (r : Pad k δ L Q Y.a P) :
    Built true k (cat P Y) ∧ Anchored (cat P Y) := by
  have a := r.stage.built
  have b := g.built
  constructor
  · refine a.append b r.last (at_diag a.toShape b.toShape r.last g.start r.stage.hemi
      (g.hemi hs.small)) ?_ ?_
    · rw [r.wires]
      exact fun _ hl => (h.pass hs g hl).1
    · intro l hl
      apply a.toShape.left_over (by rw [r.last];exact (g.lines _ hl).2.1)
      intro e he
      have ht := a.edges _ he
      have hh := UM.slope_lb r.stage hs.tol hs.steep _ ht.1 _ ht.2.1 ht.2.2
      change l.1 < sec e.1 e.2
      linarith [((g.lines _ hl).1.m hs.pos).2,hs.fine,hs.pos]
  · intro p hp ho l hl m hm hz hz'
    rw [Wires.cat_eq,r.wires] at hl hm
    have hi (x : Wire) (hx : x ∈ Wires true Q) (he : gap x p = 0) : p.1 < Y.a.1 := by
      by_contra! hge
      rcases UM.far_right h.stage hs.little hs.steep hx ho ((h.end_lt hs g).trans_le hge)
          with hh|hh
      · exact hh.2.ne he
      · exact hh.2.ne' he
    rcases lt_or_ge p.1 Y.a.1 with ht|ht
    · have h₁ := (mem_union.mp hp).resolve_right fun hy => ht.not_ge (b.bounds _ hy).1
      have h₂ := ht.trans_eq (congrArg Prod.fst r.last.symm)
      have h₃ (x : Wire) (hx : x ∈ Wires true Q ∪ Wires true Y) (he : gap x p = 0) :
          x ∈ Wires true P := by
        rw [r.wires]
        exact (mem_union.mp hx).resolve_right fun h' => (g.before hs r h' p h₁ h₂).ne' he
      exact r.stage.anchor _ h₁ ho _ (h₃ _ hl hz) _ (h₃ _ hm hz') hz hz'
    · have h₁ : p ∈ Y.V := by
        rcases mem_union.mp hp with hp|hp
        · rw [a.chain.eq hp a.snd ((a.bounds _ hp).2.antisymm
            ((congrArg Prod.fst r.last).trans_le ht)),r.last]
          exact b.fst
        exact hp
      exact g.anchor _ h₁ ho _ ((mem_union.mp hl).resolve_left (fun h' => ht.not_gt (hi _ h' hz)))
        _ ((mem_union.mp hm).resolve_left (fun h' => ht.not_gt (hi _ h' hz'))) hz hz'

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

def guide (w : ℝ) (p : Pt) := thru p (-w/4)
def Pierce (w : ℝ) (S : Finset Pt) (P : Row) : Prop :=
  ∀ p ∈ S, (∀ x ∈ P.V, x.1 < p.1 → 0 < gap (guide w p) x) ∧
    (∀ x ∈ P.V, p.1 < x.1 → gap (guide w p) x < 0)

variable {k q : ℕ} {P Q I F Y : Row} {w δ L : ℝ} {A B S : Finset Pt}
    {u v p : Pt} {l : Wire} {W X : Finset Wire}

theorem Pierce.strict (h : Pierce w S P) (p) (hp : p ∈ S)
    (l : Wire) (hl : l.1 < -w/4) (hg : gap l p = 0) :
    (∀ x ∈ P.V, x.1 < p.1 → 0 < gap l x) ∧ (∀ x ∈ P.V, p.1 < x.1 → gap l x < 0) := by
  have he : gap (guide w p) p = 0 := gap_zero _ _
  constructor
  · intro x hx ht
    have hz := (gap_cmp _ ht).2.1.mp (he.trans_lt ((h p hp).1 _ hx ht))
    exact hg.symm.trans_lt (gap_down ht (hl.trans hz))
  · intro x hx ht
    have hz := (gap_cmp _ ht).2.1.mp (((h p hp).2 _ hx ht).trans_eq he.symm)
    exact (gap_down ht (hl.trans hz)).trans_eq hg

theorem West.to_right (hv : West w v) (hp : ZeroBox w p) (hw : 0 < w) (hu : w ≤ 1) :
    p.1 < v.1 ∧ -w/4 < sec p v := by
  have hx : 1/2 < v.1-p.1 := by linarith [(abs_lt.mp hv.1).1,(abs_lt.mp hp.1).2]
  have ht : p.1 < v.1 := by linarith
  exact ⟨ht,(lt_sec ht).mpr (by linarith [(abs_lt.mp hv.2).1,(abs_lt.mp hp.2).2,mul_lt_mul_of_pos_left hx hw])⟩

theorem Mosaic.pierce (h : Mosaic k q w δ L I Q A B) (hs : Scale w δ L)
    (g : WestSide k w δ A Y) (r : Pad k δ L Q Y.a P) : Pierce w (sources Q) (cat P Y) := by
  intro p hp
  obtain ⟨hj,ho⟩ := mem_filter.mp hp
  have hm := r.stage.built.sub (r.keep hj)
  have hz := (h.stage.sorted hs h.compact).box p hp
  have hu : p.1 < Y.a.1 :=
    (h.stage.built.bounds p (h.stage.built.sub hj)).2.trans_lt (h.end_lt hs g)
  have he : gap (guide w p) p = 0 := gap_zero _ _
  have ht : -w/4 < -δ := by linarith [hs.pos,hs.fine]
  constructor
  · intro x hx hx'
    have hp' := (mem_union.mp hx).resolve_right fun hy =>
      hx'.not_ge (hu.le.trans (g.built.bounds _ hy).1)
    exact he.symm.trans_lt (gap_down hx'
      (ht.trans (UM.slope_lb r.stage hs.tol hs.steep _ hp' _ hm hx')))
  · intro x hx hx'
    apply LT.lt.trans_eq _ he
    apply gap_down hx'
    change -w/4 < sec p x
    rcases mem_union.mp hx with hp'|hp'
    · exact ht.trans (UM.slope_lb r.stage hs.tol hs.steep _ hm _ hp' hx')
    rcases g.region _ hp' with h'|h'
    · exact lt_trans (by linarith [hs.pos] : -w/4 < 1) (h'.after hx' ho)
    · exact (h'.to_right hz hs.pos hs.small).2

theorem Mosaic.minZ (h : Mosaic k q w δ L I Q A B) (hs : Scale w δ L)
    (g : WestSide k w δ A Y) (r : Pad k δ L Q Y.a P) :
    ∀ x ∈ (cat P Y).V, -1 ≤ x.2 ∧ x.2 ≤ x.1 := by
  intro x hx
  rcases mem_union.mp hx with hp|hp
  · refine ⟨?_,r.stage.hemi _ hp⟩
    rcases r.region _ hp with hm|hm
    · linarith [hs.tiny,(abs_lt.mp (h.compact _ hm).2).1]
    · have ht := (r.stage.built.bounds _ hp).1
      rw [r.start] at ht
      exact ht.trans_eq hm.symm
  refine ⟨?_,g.hemi hs.small _ hp⟩
  rcases g.region _ hp with hm|hm
  · exact (le_trans (by linarith [g.time,hs.pos] : -1 ≤ Y.a.1)
      (g.built.bounds _ hp).1).trans_eq hm.symm
  · linarith [(abs_lt.mp hm.2).1,hs.small]

structure Initial (k : ℕ) (w δ L : ℝ) (Q : Row) (A B : Finset Pt)
    (W : Finset Wire) (F : Row) : Prop where
  front : Front true k w δ L (sources Q) B W ∅ F
  anchors : Anchored F
  safe : Pierce w (sources Q) F
  hemi : ∀ x ∈ F.V, -1 ≤ x.2 ∧ x.2 ≤ x.1
  west : W.card ≤ (A.card+2)*weight k
  count : (Wires true F).card ≤ (Wires true Q).card + W.card
  cost : (deferE F).card ≤ (deferE Q).card + 5*weight k

theorem Mosaic.initial (h : Mosaic k q w δ L I Q A B) (hk : 0 < k) (hs : Scale w δ L) :
    ∃ W F, Initial k w δ L Q A B W F := by
  obtain ⟨Y,g⟩ := westSide hk hs h.bendA h.nearA
  obtain ⟨P,r⟩ := pad_stage h.stage hk hs.little hs.steep g.start (h.start_lt hs) (h.end_lt hs g)
  obtain ⟨hb,ha⟩ := h.join_west hs g r
  have hh := h.minZ hs g r
  have hp := h.pierce hs g r
  refine ⟨Wires true Y,cat P Y,⟨hb,r.start,g.last,?_,?_,?_,hp.strict,?_,by simp,?_⟩,ha,hp,hh,
    g.count,?_,?_⟩
  · intro x hx
    obtain ⟨h₁,h₂⟩ := hh _ hx
    constructor <;> linarith
  · exact fun _ hv => mem_union_left _ (r.keep (mem_filter.mp hv).1)
  · exact fun _ hv => (mem_filter.mp hv).2
  · intro l hl
    exact ⟨(g.lines _ hl).1,(g.lines _ hl).2.2,
      by rw [← r.start];exact g.before hs r hl P.a r.stage.built.fst r.stage.built.lt⟩
  · rw [Wires.cat_eq,r.wires]
    intro l hl
    rcases mem_union.mp hl with hl|hl
    · have hx := UM.far_left h.stage hs.little hs.steep hl (show OnH startA from rfl)
        (h.start_lt hs)
      have hg := (h.pass hs g hl).2
      have ho := h.stage.orig h.compact hl
      rcases h.stage.sides _ hl with h₁|h₁
      · have hz := hx.resolve_right fun h' => by linarith [(abs_lt.mp h₁.1).2,h'.1,hs.little]
        exact .inr (.inr (.inl ⟨h₁.1,ho,hz.2,hg,h.hitB _ (mem_filter.mpr ⟨hl,h₁.1⟩)⟩))
      · have hz := hx.resolve_left fun h' => by linarith [h₁.1,h'.1,hs.steep]
        exact .inr (.inr (.inr ⟨h₁.1,ho,hz.2,hg⟩))
    exact .inl hl
  · rw [← r.wires]
    exact Wires.cat_le _ _ _
  · exact (deferE.cat_le _ _).trans ((Nat.add_le_add r.cost g.cost).trans_eq (by ring))

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

def rail : Wire := (21/20,1/20)
def guards (S : Finset Pt) := insert rail (S.image (guide 1))

variable {k : ℕ} {P Q I F G : Row} {δ L : ℝ} {A B S : Finset Pt}
    {u v p : Pt} {l : Wire} {W X : Finset Wire} {f : Pt → Pt}

theorem Pierce.transport (h : Pierce 1 S F) (hb : Front true k 1 δ L S B W ∅ F)
    (hf : Bent k F (1/100) (guards S) f)
    (ho : ∀ x ∈ F.V, ∀ y ∈ F.V, x.1 < y.1 → (f x).1 < (f y).1) :
    Pierce 1 S (relabel f F) := by
  intro p hp
  have hv := hb.built.sub (hb.keep hp)
  have he := hf.rigid _ hv (hb.off _ hp)
  have hl : guide 1 p ∈ guards S := mem_insert_of_mem (mem_image_of_mem _ hp)
  constructor
  · intro x hx ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    refine (hf.signs _ hl _ hy).1 ((h p hp).1 _ hy ?_)
    rcases lt_trichotomy y.1 p.1 with hh|hh|hh
    · exact hh
    · rw [hb.built.chain.eq hy hv hh,he] at ht
      exact (lt_irrefl _ ht).elim
    · exact (ht.not_ge ((congrArg Prod.fst he.symm).trans_le (ho _ hv _ hy hh).le)).elim
  · intro x hx ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    refine (hf.signs _ hl _ hy).2 ((h p hp).2 _ hy ?_)
    rcases lt_trichotomy p.1 y.1 with hh|hh|hh
    · exact hh
    · rw [hb.built.chain.eq hy hv hh.symm,he] at ht
      exact (lt_irrefl _ ht).elim
    · exact (ht.not_ge ((ho _ hy _ hv hh).le.trans_eq (congrArg Prod.fst he))).elim

theorem Initial.fence (h : Initial k 1 δ L Q A B W F)
    (hf : Bent k F (1/100) (guards (sources Q)) f) :
    ∀ p ∈ (relabel f F).V, p.2 ≤ -1 + (21/20)*(p.1+1) := by
  intro p hp
  have hb := h.front
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  rcases (hb.built.bounds _ hx).1.eq_or_lt with ht|ht
  · rw [hb.built.chain.eq hx hb.built.fst ht.symm,hf.start,hb.start]
    norm_num [startA]
  rw [hb.start] at ht
  change -1 < x.1 at ht
  have hh : 0 < gap rail x := by
    unfold gap atX rail
    dsimp
    linarith [(h.hemi _ hx).2]
  have hr := (hf.signs rail (mem_insert_self _ _) _ hx).1 hh
  unfold gap atX rail at hr
  dsimp at hr
  linarith

theorem Initial.finished (h : Initial k 1 δ L Q A B W F) :
    ∃ G X, Front false k 1 δ L (sources Q) B W X G ∧
      X.card ≤ (deferE Q).card + 5*weight k ∧
      ∀ p ∈ G.V, p.2 ≤ -1 + (21/20)*(p.1+1) := by
  have b := h.front
  obtain ⟨f,hf,ho,hs⟩ := bendStage b.built (fun _ hx => (h.hemi _ hx).2) h.anchors
    b.start (show (0:ℝ) < 1/100 by norm_num) (guards (sources Q))
  have hr : (relabel f F).b = F.b := hf.rigid _ b.built.snd (b.west.low le_rfl)
  let X := Wires false (relabel f F) \ Wires true F
  refine ⟨relabel f F,X,⟨hf.built,hf.start.trans b.start,hr.symm ▸ b.west,?_,?_,b.off,
    (h.safe.transport b hf ho).strict,?_,?_,?_⟩,hf.count.trans h.cost,h.fence hf⟩
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    have h₁ := abs_lt.mp (hf.near _ hx).1
    have h₂ := abs_lt.mp (hf.near _ hx).2
    obtain ⟨h₃,h₄⟩ := h.hemi x hx
    constructor <;> linarith
  · intro p hp
    exact mem_image.mpr ⟨p,b.keep hp,hf.rigid p (b.built.sub (b.keep hp)) (b.off _ hp)⟩
  · rw [hr]
    exact b.westlines
  · intro l hl
    exact ⟨(hf.approx _ hl).1,(hf.approx _ hl).2,by rw [← b.start];exact hs _ hl⟩
  · rw [hr]
    intro l hl
    by_cases hm : l ∈ Wires true F
    · rcases b.lines _ hm with hh|hh|hh
      · exact .inl hh
      · exact (notMem_empty _ hh).elim
      · exact .inr (.inr hh)
    · exact .inr (.inl (mem_sdiff.mpr ⟨hl,hm⟩))

end Kup
end

noncomputable section
namespace Kup.UJ
open Finset Filter Topology
open scoped Classical

structure Scene (d : Bool) (k m : ℕ) (w δ L : ℝ) (S B : Finset Pt)
    (W X D U : Finset Wire) (F O R : Row) : Prop where
  sc : Scale w δ L
  sort : SortedBox w S
  front : Front d k w δ L S B W X F
  rise : Ascent d k w δ L B U R
  subX : X ⊆ U
  group : rightGroup d w R ⊆ D
  pit : Hollow k m w S W D F.b O

variable {d : Bool} {k m : ℕ} {w δ L : ℝ} {S B : Finset Pt} {W X D U : Finset Wire}
  {F O R : Row} {l : Wire} {p : Pt} {e : Chord}

namespace Scene
variable (h : Scene d k m w δ L S B W X D U F O R)
include h

theorem ab : F.b = O.a := h.pit.first.symm
theorem bc : O.b = R.a := h.pit.last.trans h.rise.start.symm

theorem westOff : F.b.2 < F.b.1 := by
  have ha := (abs_lt.mp h.front.west.1).1
  have hb := (abs_lt.mp h.front.west.2).2
  linarith [h.sc.small]

theorem endOff : R.a.2 < R.a.1 := by
  rw [h.rise.start]
  linarith [(K_z h.sc.pos h.sc.small).2,(K_time h.sc.pos h.sc.small).1,h.sc.pos]

theorem rTime (hp : p ∈ R.V) : 15/8 ≤ p.1 := by
  have ht := (h.rise.built.bounds _ hp).1
  rw [h.rise.start] at ht
  exact (K_time h.sc.pos h.sc.small).1.trans ht

theorem fTime (hp : p ∈ F.V) : p.1 < 11/10 := by
  have hx := (abs_lt.mp h.front.west.1).2
  linarith [(h.front.built.bounds _ hp).2,h.sc.small]

theorem firstBound (hl : l ∈ Wires d F) : -5*w/4 < l.1 := by
  rcases h.front.lines _ hl with a|a|a|a
  · exact ((h.front.westlines _ a).1.m h.sc.pos).1
  · linarith [(abs_lt.mp (h.front.extra _ a).1).1,h.sc.pos]
  · linarith [(abs_lt.mp a.1).1,h.sc.fine,h.sc.pos]
  · linarith [a.1,h.sc.steep,h.sc.pos]

theorem firstEdge (he : e ∈ F.E) : -5*w/4 < (wire e).1 := by
  by_cases hs : Soft d e
  · have hm := hs.2.slope (h.front.built.edges _ he).2.2
    linarith [h.sc.pos]
  exact h.firstBound (Wires.edge he hs)

theorem firstOrder : F.a.1 < F.b.1 := h.front.built.lt

theorem firstJoin : Seam d F O := by
  right
  exact fun _ a _ b _ he => Or.inl
    ((h.pit.entry _ b (he.trans h.pit.first)).trans (h.firstEdge a))

theorem lastJoin : Seam d (cat F O) R := by
  left
  intro e he f hf hend _
  rcases mem_union.mp he with h'|h'
  · have hv := (h.front.built.bounds _ (h.front.built.edges _ h').2.1).2
    rw [hend,show (cat F O).b = O.b from rfl,h.ab] at hv
    exact (h.pit.row.lt.not_ge hv).elim
  linarith [(h.pit.slopes h.sc.pos h').2,h.rise.slope f hf,h.sc.pos]

theorem lastScale (hl : l ∈ Wires d R) (hp : p ∈ F.V) : gap l p < 0 := by
  have ht := h.fTime hp
  have hv := (h.front.region _ hp).1
  rcases h.rise.guide l hl with a|⟨hm,hg⟩
  · obtain ⟨hx,hy⟩ := abs_lt.mp a.1
    have hz := (abs_lt.mp a.2).2
    have hs := a.m h.sc.small
    have hh := mul_lt_mul_of_pos_left ht (show 0 < l.1 by linarith)
    unfold gap atX
    linarith [h.sc.small]
  have hx := (K_time h.sc.pos h.sc.small).1
  have hz := (K_z h.sc.pos h.sc.small).2
  have h' := mul_lt_mul_of_pos_right hm (show 0 < (K w).1-p.1 by linarith)
  unfold gap atX at hg ⊢
  linarith [h.sc.pos]

theorem lastStart (hl : l ∈ Wires d R) : gap l startA < 0 := by
  rw [← h.front.start]
  exact h.lastScale hl h.front.built.toShape.fst

theorem lastCovers (hl : l ∈ Wires d R) : Tracks O l := by
  rcases h.rise.guide _ hl with a|⟨hm,hg⟩
  · exact h.pit.cover l (mem_union_right W (h.group (mem_filter.mpr ⟨hl,a⟩)))
  apply h.pit.row.left_under
  · rw [h.pit.last,hg]
  · intro f hf
    linarith [h.sc.pos,(h.pit.slopes h.sc.pos hf).2]

end Scene

end Kup.UJ
end

noncomputable section
namespace Kup.UJ
open Finset Filter Topology
open scoped Classical

variable {d : Bool} {k m : ℕ} {w δ L : ℝ} {S B : Finset Pt} {W X D U : Finset Wire}
  {F O R : Row} {l : Wire} {p : Pt} {e : Chord}

namespace Scene
variable (h : Scene d k m w δ L S B W X D U F O R)
include h

theorem midLeft (hl : l ∈ Wires d O) :
    Tracks F l ∧ 0 < gap l startA ∧
      ∀ p ∈ F.V, OnH p → gap l p ≠ 0 := by
  obtain ⟨e,he,_,rfl⟩ := Wires.mem.mp hl
  have hs := h.front.built.toShape
  rw [← h.front.start]
  rcases h.pit.edge e he with ⟨hv,_,hm⟩|⟨_,hm,p,hp,hg⟩
  · have hz : gap (wire e) F.b = 0 := hv ▸ wire_left e
    have hc (x) (hx : x ∈ F.E) := hm.trans (h.firstEdge hx)
    have ht (x) (hx : x ∈ F.V) (hle : x.1 < F.b.1) : 0 < gap (wire e) x :=
      hz.symm.trans_lt (hs.gap_low hc hx hs.snd hle)
    refine ⟨hs.left_over hz.ge hc,ht _ hs.fst hs.lt,?_⟩
    intro p hp ho
    rcases (hs.bounds p hp).2.lt_or_eq with h'|h'
    · exact (ht _ hp h').ne'
    exact (h.westOff.ne ((hs.chain.eq hp hs.snd h') ▸ ho)).elim
  obtain ⟨hx,hy⟩ := h.front.cross p hp _ hm hg
  have hh : F.a.1 < p.1 := by
    rw [h.front.start]
    change -1 < p.1
    linarith [(abs_lt.mp (h.sort.box p hp).1).1,h.sc.small]
  refine ⟨Tracks.fall (h.front.keep hp) hg hx hy hs,hx _ hs.fst hh,?_⟩
  intro x h' ho
  rcases lt_trichotomy x.1 p.1 with ha|ha|ha
  · exact (hx x h' ha).ne'
  · have heq := hs.chain.eq h' (hs.sub (h.front.keep hp)) ha
    exact ((h.front.off p hp).ne (heq ▸ ho)).elim
  exact (hy x h' ha).ne

theorem midSlope (hl : l ∈ Wires d O) : -3*w < l.1 ∧ l.1 < -w/4 := by
  obtain ⟨e,he,_,rfl⟩ := Wires.mem.mp hl
  exact h.pit.slopes h.sc.pos he

theorem midStart (hl : l ∈ Wires d O) : gap l R.a ≤ 0 := by
  obtain ⟨e,he,_,rfl⟩ := Wires.mem.mp hl
  rw [← h.bc]
  have hr := h.pit.row
  obtain ⟨ha,hb,hc⟩ := hr.edges _ he
  rcases (hr.box he).2.lt_or_eq with hx|hx
  · exact (h.pit.curve.outside ha hb hc hr.snd (Or.inr hx)).le
  rw [← hr.chain.eq hb hr.snd hx,wire_right hc]

theorem mild (hl : l.1 < 1) (hg : gap l R.a ≤ 0) :
    Tracks R l ∧ gap l R.b < 0 ∧
      ∀ v ∈ R.V, OnH v → gap l v ≠ 0 := by
  have hr := h.rise.built.toShape
  have hs (f) (hf : f ∈ R.E) := hl.trans_le (h.rise.slope _ hf)
  have hu (x) (hx : x ∈ R.V) (ht : R.a.1 < x.1) : gap l x < 0 :=
    (hr.gap_low hs hr.fst hx ht).trans_le hg
  refine ⟨hr.right_under hg hs,hu _ hr.snd hr.lt,?_⟩
  intro p hp ho
  rcases (hr.bounds p hp).1.lt_or_eq with hx|hx
  · exact (hu _ hp hx).ne
  have heq := hr.chain.eq hp hr.fst hx.symm
  exact (h.endOff.ne (heq ▸ ho)).elim

theorem midRight (hl : l ∈ Wires d O) :
    Tracks R l ∧ gap l R.b < 0 ∧
      ∀ v ∈ R.V, OnH v → gap l v ≠ 0 :=
  h.mild (by linarith [(h.midSlope hl).2,h.sc.pos]) (h.midStart hl)

theorem westRight (hl : l ∈ W) :
    Tracks R l ∧ gap l R.b < 0 ∧
      ∀ v ∈ R.V, OnH v → gap l v ≠ 0 := by
  have ha := (h.front.westlines l hl).1
  exact h.mild (by linarith [(ha.m h.sc.pos).2,h.sc.pos])
    (by rw [h.rise.start];exact (ha.atK h.sc.pos h.sc.small).le)

theorem Xstart (hl : l ∈ X) : 0 < gap l O.a := by
  rw [h.pit.first]
  have hx := (abs_lt.mp h.front.west.1).1
  have hz := (abs_lt.mp h.front.west.2).2
  have hm := (abs_lt.mp (h.front.extra l hl).1).1
  have hn := (abs_lt.mp (h.front.extra l hl).2.1).1
  have hh := mul_lt_mul_of_pos_right (show 9/10 < l.1 by linarith)
    (show 0 < F.b.1 by linarith [h.sc.small])
  unfold gap atX
  linarith [h.sc.small]

theorem Xmid (hl : l ∈ X) : Tracks O l := by
  apply h.pit.row.right_over (h.Xstart hl).le
  intro e he
  linarith [(h.pit.slopes h.sc.pos he).2,(abs_lt.mp (h.front.extra l hl).1).1,h.sc.pos]

end Scene

end Kup.UJ
end

noncomputable section
namespace Kup.UJ
open Finset Filter Topology
open scoped Classical

variable {d : Bool} {k m : ℕ} {w δ L : ℝ} {S B : Finset Pt} {W X D U : Finset Wire}
  {F O R : Row} {l : Wire} {p : Pt} {e : Chord}

namespace Scene
variable (h : Scene d k m w δ L S B W X D U F O R)
include h

theorem rightOfZero (hl : -δ < l.1) (hp : CloseOrigin δ l) : 0 < gap l (K w) := by
  obtain ⟨u,hx,hy,hg⟩ := hp
  obtain ⟨ha,hb⟩ := abs_lt.mp hx
  have hc := (abs_lt.mp hy).1
  obtain ⟨hd,he⟩ := K_time h.sc.pos h.sc.small
  have hf := (K_z h.sc.pos h.sc.small).2
  have h₁ := mul_lt_mul_of_pos_right hl (show 0 < (K w).1-u.1 by linarith [h.sc.tiny])
  have h₂ := mul_lt_mul_of_pos_left
    (show (K w).1-u.1 < 3 by linarith [h.sc.tiny]) h.sc.tol
  unfold gap atX at hg ⊢
  linarith [h.sc.fine,h.sc.pos]

theorem lowMiss (hl : |l.1| < δ) (hp : CloseOrigin δ l)
    (hv : p ∈ R.V) (hH : OnH p) : gap l p ≠ 0 := by
  obtain ⟨u,hx,hy,hg⟩ := hp
  obtain ⟨ha,hb⟩ := abs_lt.mp hx
  have hc := (abs_lt.mp hy).2
  have hd := h.rTime hv
  have he := mul_lt_mul_of_pos_right (show l.1 < 1/2 by linarith [(abs_lt.mp hl).2,h.sc.little])
    (show 0 < p.1-u.1 by linarith [h.sc.little])
  unfold gap atX at hg ⊢
  apply ne_of_lt
  linarith [show p.2 = p.1 from hH,h.sc.tiny]

theorem firstMid (hl : l ∈ Wires d F) : Tracks O l := by
  rcases h.front.lines _ hl with a|a|a|a
  · exact h.pit.cover _ (mem_union_left D a)
  · exact h.Xmid a
  · apply Lower.above h.pit.row h.pit.curve
    · rw [h.pit.first]
      exact a.2.2.2.1.le
    rw [h.pit.last]
    exact (h.rightOfZero (abs_lt.mp a.1).1 a.2.1).le
  apply Lower.above h.pit.row h.pit.curve
  · rw [h.pit.first]
    exact a.2.2.2.le
  rw [h.pit.last]
  exact (h.rightOfZero (by linarith [h.sc.tol,h.sc.steep,a.1]) a.2.1).le

theorem firstLast (hl : l ∈ Wires d F) : Tracks R l := by
  rcases h.front.lines _ hl with a|a|a|a
  · exact (h.westRight a).1
  · exact (h.rise.extra _ (h.subX a)).1
  · exact (h.rise.meet _ a.1 a.2.2.2.2).1
  exact Tracks.above h.rise.built.toShape (h.rise.high _ (h.sc.steep.trans a.1) a.2.1).1

theorem firstAvoid (hl : l ∈ Wires d F) (hx : X = ∅)
    (hp : p ∈ R.V) (ho : OnH p) : gap l p ≠ 0 := by
  rcases h.front.lines _ hl with a|a|a|a
  · exact (h.westRight a).2.2 p hp ho
  · simp [hx] at a
  · exact h.lowMiss a.1 a.2.1 hp ho
  exact ((h.rise.high _ (h.sc.steep.trans a.1) a.2.1).1 p hp).ne'

theorem midBuild : Built d k (cat F O) := by
  have ho : Built d k O := h.pit.row.lower h.pit.curve
  exact h.front.built.append ho h.ab h.firstJoin
    (fun _ hl => h.firstMid hl) (fun _ hl => (h.midLeft hl).1)

theorem total : Built d k (sweep F O R) := by
  apply h.midBuild.append h.rise.built h.bc h.lastJoin
  · intro l hl
    rw [Wires.cat_eq] at hl
    rcases mem_union.mp hl with a|a
    · exact h.firstLast a
    exact (h.midRight a).1
  intro l hl
  exact Tracks.append h.front.built.toShape h.pit.row h.ab
    (Tracks.below h.front.built.toShape fun _ hp => h.lastScale hl hp) (h.lastCovers hl)

theorem onlyOff (hp : p ∈ O.V) : p.2 < p.1 :=
  h.pit.below h.sc.pos h.sc.small h.front.west hp

theorem anchor (hd : d = true) (hx : X = ∅)
    (hf : Anchored F) (hr : Anchored R) : Anchored (sweep F O R) := by
  subst d
  have ha : Anchored O := fun _ hp ho => ((h.onlyOff hp).ne ho).elim
  have hb : Anchored (cat F O) := Anchored.cat hf ha
    (fun p hp ho _ hl => (h.midLeft hl).2.2 p hp ho)
    (fun _ hp ho => ((h.onlyOff hp).ne ho).elim)
  apply Anchored.cat hb hr
  · intro p hp ho l hl
    rcases mem_union.mp hp with a|a
    · exact (h.lastScale hl a).ne
    exact ((h.onlyOff a).ne ho).elim
  intro p hp ho l hl
  rw [Wires.cat_eq] at hl
  rcases mem_union.mp hl with a|a
  · exact h.firstAvoid a hx hp ho
  exact (h.midRight a).2.2 _ hp ho

end Scene

end Kup.UJ
end

noncomputable section
namespace Kup.UJ
open Finset Filter Topology
open scoped Classical

variable {d : Bool} {k m : ℕ} {w δ L : ℝ} {S B : Finset Pt} {W X D U : Finset Wire}
  {F O R : Row} {l : Wire} {p : Pt} {e : Chord}

namespace Scene
variable (h : Scene d k m w δ L S B W X D U F O R)
include h

theorem outer (hl : l ∈ Wires d (sweep F O R)) :
    (|l.1| < 3*w ∧ l.1 < 21/20 ∧ 0 < gap l startA ∧ gap l R.b < 0) ∨
    (L < l.1 ∧ gap l startA < 0 ∧ 0 ≤ gap l R.b ∧
      (1/2 < gap l R.b ∨ l ∈ Wires d R)) ∨
    (l ∈ X ∧ gap l R.b < 0) := by
  unfold sweep at hl
  rw [Wires.cat_eq,Wires.cat_eq] at hl
  have hw := h.sc.pos
  rcases mem_union.mp hl with hfo|hr
  · rcases mem_union.mp hfo with hf|ho
    · rcases h.front.lines _ hf with a|a|a|a
      · obtain ⟨hm,_,hs⟩ := h.front.westlines _ a
        obtain ⟨ha,hb⟩ := hm.m hw
        exact Or.inl ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,by linarith,hs,(h.westRight a).2.1⟩
      · exact Or.inr (Or.inr ⟨a,(h.rise.extra _ (h.subX a)).2⟩)
      · exact Or.inl ⟨a.1.trans (by linarith [h.sc.fine]),
          (abs_lt.mp a.1).2.trans (by linarith [h.sc.little]),a.2.2.1,
          (h.rise.meet _ a.1 a.2.2.2.2).2⟩
      · have hg := (h.rise.high _ (h.sc.steep.trans a.1) a.2.1).2
        exact Or.inr (Or.inl ⟨a.1,a.2.2.1,by linarith,Or.inl hg⟩)
    obtain ⟨ha,hb⟩ := h.midSlope ho
    exact Or.inl ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,by linarith,
      (h.midLeft ho).2.1,(h.midRight ho).2.1⟩
  exact Or.inr (Or.inl ⟨h.rise.fixed _ hr,h.lastStart hr,h.rise.top _ hr,Or.inr hr⟩)

end Scene

end Kup.UJ
end

namespace Kup

theorem finishSweep : SweepSpec := by
  intro d k m w δ L S B W X D U F O R sc sort front rise sx group pit
  have h : UJ.Scene d k m w δ L S B W X D U F O R :=
    ⟨sc,sort,front,rise,sx,group,pit⟩
  exact ⟨h.total,fun _ hl => h.outer hl,h.anchor⟩

end Kup

noncomputable section
namespace Kup
open Finset
open scoped Classical

def Reach (k m T B : ℕ) : Prop :=
  ∀ (α L : ℝ), 0 < α → α < 1/2 → 2 < L → L < 3 →
    ∃ P, Stage k α L P ∧ m ≤ (sources P).card ∧
      (Wires true P).card ≤ T ∧ (deferE P).card ≤ B

def Grow (k : ℕ) : Prop :=
  ∀ {m T B q M : ℕ}, Reach k m T B → 2 ≤ q →
    (2*q*T+10)*weight k ≤ M → (M+2)*weight k ≤ q^2*m →
    Reach k (q^2*m+M) (q^2*T+(2*q*T+M+10)*weight k)
      (q^2*(B+weight k)+10*weight k)

def Enough (k : ℕ) : Prop :=
  ∃ m T B q M : ℕ, Reach k m T B ∧ 2 ≤ q ∧
    (2*q*T+q^2*(B+weight k)+10*weight k+10)*weight k ≤ M ∧
    (M+2)*weight k ≤ q^2*m

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

namespace UN

variable {j m T B q M k i : ℕ}

lemma weight_pos (hk : 0 < k) : 0 < weight k := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [weight_succ]; omega

lemma choose_step (hj : 0 < j) (hm : 0 < m) (T : ℕ) :
    ∃ q M : ℕ, 2 ≤ q ∧ (2*q*T+10)*j ≤ M ∧ (M+2)*j ≤ q^2*m ∧ 2*j*M = q^2*m := by
  let t := (2*T+10)*j + 1
  let q := 2*j*t
  let M := q*t*m
  have ht : 1 ≤ t := by unfold t; omega
  have hq : 2 ≤ q := calc
    2 = 2*1*1 := by norm_num
    _ ≤ q := Nat.mul_le_mul (Nat.mul_le_mul_left _ hj) ht
  have hm' : q*t ≤ M := by
    simpa using Nat.mul_le_mul_left (q*t) hm
  have he : 2*j*M = q^2*m := by unfold M q; ring
  refine ⟨q,M,hq,?_,?_,he⟩
  · calc
      _ ≤ (2*q*T+10*q)*j := Nat.mul_le_mul_right j (by omega)
      _ = q*((2*T+10)*j) := by ring
      _ ≤ q*t := Nat.mul_le_mul_left q (by unfold t; omega)
      _ ≤ M := hm'
  · have hM : 2 ≤ M := hq.trans ((Nat.le_mul_of_pos_right _ ht).trans hm')
    rw [← he, show 2*j*M = (2*M)*j by ring]
    exact Nat.mul_le_mul_right _ (by omega)

lemma cost_step (hq : 2 ≤ q) (B j : ℕ) :
    q^2*(B+j)+10*j+20*j ≤ q^2*(B+20*j) := by
  have h : 2*j ≤ q^2*j := Nat.mul_le_mul_right _ (by nlinarith)
  linarith

lemma next_ratio (hj : 0 < j) (hq : 2 ≤ q) (he : 2*j*M = q^2*m)
    (h : (2*j+i)*(B+20*j) ≤ 2*j*m*(22*j)) :
    (2*j+(i+1))*(q^2*(B+j)+10*j+20*j) ≤ 2*j*(q^2*m+M)*(22*j) := by
  have hbase : B+20*j ≤ m*(22*j) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*j by positivity)
    calc
      _ ≤ (2*j+i)*(B+20*j) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := h.trans_eq (by ring)
  calc
    _ ≤ (2*j+(i+1))*(q^2*(B+20*j)) := Nat.mul_le_mul_left _ (cost_step hq B j)
    _ = q^2*((2*j+i)*(B+20*j)) + q^2*(B+20*j) := by ring
    _ ≤ q^2*(2*j*m*(22*j)) + q^2*(m*(22*j)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_left _ hbase)
    _ = 2*j*(q^2*m+M)*(22*j) := by
      rw [mul_add (2*j),he]; ring

lemma run (hk : 0 < k) (grow : Grow k) (i : ℕ) :
    ∃ m T B, Reach k m T B ∧ 0 < m ∧
      (2*weight k+i)*(B+20*weight k) ≤ 2*weight k*m*(22*weight k) := by
  induction i with
  | zero =>
    refine ⟨1,2*weight k,2*weight k,?_,by decide,?_⟩
    · exact fun _ _ ha _ hl _ => seed hk ha hl
    · exact le_of_eq (by ring)
  | succ i ih =>
    obtain ⟨m,T,B,h,hm,ht⟩ := ih
    have hj := weight_pos hk
    obtain ⟨q,M,hq,h₁,h₂,he⟩ := choose_step hj hm T
    have hq' : 0 < q := by omega
    exact ⟨_,_,_,grow h hq h₁ h₂,by positivity,next_ratio hj hq he ht⟩

lemma terminal (hj : 0 < j) (hm : j^2*(B+20*j) ≤ m) (T : ℕ) :
    ∃ q M : ℕ, 2 ≤ q ∧ (2*q*T+q^2*(B+j)+10*j+10)*j ≤ M ∧ (M+2)*j ≤ q^2*m := by
  let q := 2*T+10
  have hq : 2 ≤ q := by unfold q; omega
  have hu : 2*q*T+10 ≤ q^2 := by unfold q; nlinarith
  have hq' : 0 < q^2 := by nlinarith
  have hb : 10*j ≤ q^2*(10*j) := Nat.le_mul_of_pos_left _ hq'
  have hc : 2*j ≤ q^2*(2*j*j) := by
    have h₁ := Nat.le_mul_of_pos_left (2*j*j) hq'
    exact (Nat.le_mul_of_pos_right _ hj).trans h₁
  refine ⟨q,_,hq,le_rfl,?_⟩
  calc
    _ = (2*q*T+q^2*(B+j)+10*j+10)*j*j + 2*j := by ring
    _ ≤ (q^2*(B+12*j))*j*j + q^2*(2*j*j) := by
      refine Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)) hc
      have hh := Nat.le_mul_of_pos_right (q^2) hj
      linarith
    _ = q^2*(j^2*(B+12*j+2)) := by ring
    _ ≤ q^2*(j^2*(B+20*j)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ ≤ _ := Nat.mul_le_mul_left _ hm

end UN

theorem enough {k : ℕ} (hk : 0 < k) (grow : Grow k) : Enough k := by
  let j := weight k
  have hj : 0 < j := UN.weight_pos hk
  obtain ⟨m,T,B,h,_,h₁⟩ := UN.run hk grow ((2*j*(22*j))*j^2)
  have hm : j^2*(B+20*j) ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*j*(22*j) by positivity)
    calc
      _ = (2*j*(22*j)*j^2)*(B+20*j) := by ring
      _ ≤ (2*j+(2*j*(22*j))*j^2)*(B+20*j) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2*j*m*(22*j) := h₁
      _ = _ := by ring
  obtain ⟨q,M,hq,h₂,h₃⟩ := UN.terminal hj hm T
  exact ⟨m,T,B,q,M,h,hq,h₂,h₃⟩

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

-- Uniformity matters here: q and the budget are fixed before the input
-- drawing is chosen. The tolerance for that drawing comes from the array.
structure Round (k q m T b : ℕ) (w δ L : ℝ) (Q : Row) (A B : Finset Pt)
    (W : Finset Wire) (F : Row) : Prop where
  first : Initial k w δ L Q A B W F
  marks : SortedBox w (sources Q)
  bend : Bend B (3-δ) (3+δ)
  near : ∀ p ∈ B, |p.1-2| < δ ∧ |p.2| < δ
  many : q^2*m ≤ (sources Q).card
  next : B.card ≤ q*T
  small : W.card ≤ (q*T+2)*weight k
  wires : (Wires true Q).card ≤ q^2*T
  cost : (deferE Q).card ≤ q^2*(b+weight k)

variable {k q m n T b : ℕ} {w δ L α : ℝ} {Q F O R : Row} {A B : Finset Pt}
    {W D X : Finset Wire} {d : Bool}

theorem expand_round (hk : 0 < k) (hq : 2 ≤ q) (hs : Scale w δ L)
    (h : Reach k m T b) : ∃ Q A B W F, Round k q m T b w δ L Q A B W F := by
  let J := (3+L)/2
  have h₁ : L < J := by dsimp [J];linarith [hs.margin,hs.tol]
  have h₂ : J < 3 := by dsimp [J];linarith [hs.margin,hs.tol]
  obtain ⟨η,hη,hη',hm⟩ := mosaic hk hq hs.pos hs.small hs.tol
    (by linarith [hs.tiny]) hs.steep h₁ h₂
  obtain ⟨P,hP,hp,hT,hb⟩ := h η J hη hη' (hs.steep.trans h₁) h₂
  obtain ⟨Q,A,B,r⟩ := hm P hP
  obtain ⟨W,F,hf⟩ := r.initial hk hs
  refine ⟨Q,A,B,W,F,hf,r.stage.sorted hs r.compact,r.bendB,r.nearB,
    (Nat.mul_le_mul_left _ hp).trans r.many,r.cardB.trans (Nat.mul_le_mul_left _ hT),?_,
    r.count.trans (Nat.mul_le_mul_left _ hT),?_⟩
  · exact hf.west.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (r.cardA.trans (Nat.mul_le_mul_left _ hT)) _))
  exact r.cost.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hb _))

theorem rightGroup.size (d : Bool) (w : ℝ) (R : Row) :
    (rightGroup d w R).card ≤ R.E.card :=
  (card_filter_le _ _).trans (Wires.count d R)

theorem Front.make_lower (h : Front d k w δ L (sources Q) B W X F)
    (hk : 0 < k) (hs : Scale w δ L) (hQ : SortedBox w (sources Q))
    (hd : ∀ l ∈ D, EastLine w l) (hn : W.card + D.card ≤ n)
    (hm : (n+2)*weight k ≤ (sources Q).card) :
    ∃ O, Hollow k n w (sources Q) W D F.b O :=
  hollow hQ hs.pos hs.small hk h.west (fun _ hl =>
    ⟨(h.westlines _ hl).1,(h.westlines _ hl).2.1⟩) hd ((card_union_le W D).trans hn) hm

theorem Round.prep (h : Round k q m T b w δ L Q A B W F) (hs : Scale w δ L)
    (hk : 0 < k) (hn : (2*q*T+10)*weight k ≤ n)
    (hm : (n+2)*weight k ≤ q^2*m) :
    ∃ O R, Hollow k n w (sources Q) W (rightGroup true w R) F.b O ∧
      SweepDone true k w L ∅ F O R ∧ Ascent true k w δ L B ∅ R ∧ OnH R.b ∧
      (∀ p ∈ R.V, p.2 ≤ p.1) ∧ Anchored R ∧ (deferE R).card ≤ weight k := by
  obtain ⟨R,hR,hb,hr,ha,hc⟩ := ascent hk hs.pos hs.small hs.tol hs.fine hs.steep hs.margin
    h.bend h.near
  have ht := hR.size
  rw [card_empty, Nat.add_zero] at ht
  have hy : W.card + (rightGroup true w R).card ≤ n := by
    apply (Nat.add_le_add h.small ((rightGroup.size _ _ _).trans ht)).trans
    rw [← Nat.add_mul]
    exact (Nat.mul_le_mul_right _ (show q*T+2+(B.card+3) ≤ 2*q*T+10 by
      linarith [h.next])).trans hn
  obtain ⟨O,hO⟩ := h.first.front.make_lower hk hs h.marks (fun _ he => (mem_filter.mp he).2)
    hy (hm.trans h.many)
  have hd := finishSweep hs h.marks h.first.front hR (Subset.refl _) (Subset.refl _) hO
  exact ⟨O,R,hO,hd,hR,hb,hr,ha,hc⟩

theorem Round.collect (h : Round k q m T b w δ L Q A B W F) (hs : Scale w δ L)
    (ho : Hollow k n w (sources Q) W D F.b O) (R : Row) :
    q^2*m+n ≤ (sources (sweep F O R)).card := by
  have h₁ : sources Q ⊆ sources F := fun p hp =>
    mem_filter.mpr ⟨h.first.front.keep hp,(mem_filter.mp hp).2⟩
  have h₂ : Disjoint (sources Q) (sources O) := by
    apply disjoint_left.mpr
    intro p hp hp'
    have h₃ := (h.marks.box p hp).small hs.small
    have h₄ := (ho.row.bounds p (ho.row.sub (mem_filter.mp hp').1)).1
    rw [ho.first] at h₄
    linarith [(abs_lt.mp h.first.front.west.1).1,hs.small]
  have h₃ := ho.many_sources hs.pos hs.small h.first.front.west
  apply (Nat.add_le_add h.many (show n ≤ (sources O).card by omega)).trans
  rw [← card_union_of_disjoint h₂,sweep,sources.cat_eq,sources.cat_eq]
  exact card_le_card ((union_subset_union h₁ (Subset.refl _)).trans subset_union_left)

theorem Hollow.no_defer (h : Hollow k n w (sources Q) W D F.b O)
    (hs : Scale w δ L) (hv : West w F.b) : (deferE O).card = 0 := by
  apply card_eq_zero.mpr
  exact eq_empty_iff_forall_notMem.mpr fun f hf =>
    (h.below hs.pos hs.small hv (h.row.edges _ (mem_filter.mp hf).1).1).ne (mem_filter.mp hf).2.1

end Kup
end

noncomputable section
namespace Kup
open Finset
open scoped Classical

variable {k q m n T b : ℕ} {w δ L α : ℝ} {Q F O R : Row} {A B : Finset Pt}
    {W D X : Finset Wire}

theorem Round.wire_count (h : Round k q m T b w δ L Q A B W F)
    (ho : Hollow k n w (sources Q) W D F.b O) (hr : Ascent true k w δ L B ∅ R) :
    (Wires true (sweep F O R)).card ≤ q^2*T+(2*q*T+n+10)*weight k := by
  have h₁ := hr.size
  rw [card_empty,Nat.add_zero] at h₁
  have h₂ := h.first.count.trans (Nat.add_le_add h.wires h.small)
  have h₃ := (Wires.cat_le true F O).trans (Nat.add_le_add h₂ ((Wires.count _ _).trans ho.count))
  apply (Wires.cat_le true (cat F O) R).trans
  apply (Nat.add_le_add h₃ ((Wires.count _ _).trans h₁)).trans
  rw [Nat.add_assoc,Nat.add_assoc,← Nat.add_mul,← Nat.add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by linarith [h.next])) _

theorem Round.deferred (h : Round k q m T b w δ L Q A B W F) (hs : Scale w δ L)
    (ho : Hollow k n w (sources Q) W D F.b O) (hc : (deferE R).card ≤ weight k) :
    (deferE (sweep F O R)).card ≤ q^2*(b+weight k)+10*weight k := by
  have h₁ := h.first.cost
  have h₂ := h.cost
  have h₃ := ho.no_defer hs h.first.front.west
  have h₄ := deferE.cat_le F O
  have h₅ := deferE.cat_le (cat F O) R
  unfold sweep
  omega

theorem Round.stage (h : Round k q m T b w δ L Q A B W F) (hs : Scale w δ L)
    (ha : 3*w < α) (ho : Hollow k n w (sources Q) W D F.b O)
    (hd : SweepDone true k w L ∅ F O R)
    (hb : OnH R.b) (hr : ∀ p ∈ R.V, p.2 ≤ p.1) (hc : Anchored R) :
    Stage k α L (sweep F O R) := by
  have hf := h.first.front.start
  refine ⟨hd.built,show OnH F.a from by rw [hf];rfl,hb,?_,
    hd.anchor rfl rfl h.first.anchors hc,?_⟩
  · intro p hp
    rcases mem_union.mp hp with hp|hp
    · rcases mem_union.mp hp with hp|hp
      · exact (h.first.hemi _ hp).2
      exact (ho.below hs.pos hs.small h.first.front.west hp).le
    exact hr p hp
  · intro l hl
    change (|l.1| < α ∧ 0 ≤ gap l F.a ∧ gap l R.b ≤ 0) ∨
      (L < l.1 ∧ gap l F.a ≤ 0 ∧ 0 ≤ gap l R.b)
    rw [hf]
    rcases hd.outer _ hl with ⟨hm,-,hg,hg'⟩|⟨hm,hg,hg',-⟩|⟨hx,-⟩
    · exact .inl ⟨hm.trans ha,hg.le,hg'.le⟩
    · exact .inr ⟨hm,hg.le,hg'⟩
    · exact (notMem_empty _ hx).elim

theorem grow (hk : 0 < k) : Grow k := by
  intro m T b q n h hq hn hm α L ha ha' hl hl'
  let w := α/4
  have hw : 0 < w := by dsimp [w];linarith
  have hu : w ≤ 1 := by dsimp [w];linarith
  have ht : 3*w < α := by dsimp [w];linarith
  obtain ⟨δ,hδ,hδ'⟩ := exists_between
    (show 0 < min (w/10000000) ((3-L)/10) by rw [lt_min_iff];constructor <;> linarith)
  have hs : Scale w δ L :=
    ⟨hw,hu,hδ,(lt_min_iff.mp hδ').1,hl,by linarith [(lt_min_iff.mp hδ').2]⟩
  obtain ⟨Q,A,B,W,F,r⟩ := expand_round hk hq hs h
  obtain ⟨O,R,ho,hd,hR,hb,hr,hg,hc⟩ := r.prep hs hk hn hm
  exact ⟨_,r.stage hs ht ho hd hb hr hg,r.collect hs ho R,r.wire_count ho hR,r.deferred hs ho hc⟩

end Kup
end
