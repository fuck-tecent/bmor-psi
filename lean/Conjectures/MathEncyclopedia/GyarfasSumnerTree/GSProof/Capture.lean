import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Bipartite
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Shadow

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS
open SimpleGraph Shadow Sampling
open scoped Classical
noncomputable section

variable {p : BipHost} {j : Stage p} {a s : ℕ}

def Stage.reach (j : Stage p) (Q : Set p.V) :=
  {y | ∃ x ∈ Q, p.g.G.Adj x y ∧ Disjoint (j.J x) (j.J y)}

def BipHost.ends (p : BipHost) (P : p.Edges) : Set p.V :=
  {v | ∃ z ∈ P, z.1 = v ∨ z.2 = v}

theorem side_cost (p : BipHost) {P : p.Edges} (sub : P ⊆ p.all)
    (mass : p.limited a) (v : p.V) :
    p.μ P (p.g.G.neighborSet v) ≤ a+1 := by
  let L := fun y : p.V => if p.side y = p.side v ∨ p.g.G.Adj v y then
    ({()} : Finset Unit) else ∅
  refine (eta_le _ _ _).mpr ⟨Unit,L,?_,?_,?_⟩
  · intro y; unfold L; split <;> simp
  · intro u
    refine ⟨!p.side v,le_trans (p.mono _ ?_) ((mass (!p.side v) v).trans (Nat.le_succ a))⟩
    rintro y ⟨hy,hmem⟩
    refine ⟨hy,?_⟩
    by_contra hn
    have ne : p.side y ≠ p.side v := by rw [hy]; simp
    simp [L,hn,ne] at hmem
  · rintro ⟨x,y⟩ ⟨hz,ht⟩
    have e : p.g.G.Adj x y := sub hz
    change p.g.G.Adj v x ∨ p.g.G.Adj v y at ht
    apply Finset.not_disjoint_iff.mpr
    rcases ht with h|h
    · have he := boolMatch (p.split e) (p.split h.symm)
      exact ⟨(),by simp [L,h],by simp [L,he]⟩
    · have he := boolMatch (p.split e.symm) (p.split h.symm)
      exact ⟨(),by simp [L,he],by simp [L,h]⟩

theorem mu_far (p : BipHost) {P : p.Edges} (sub : P ⊆ p.all)
    (mass : p.limited a) (F : Set p.V) :
    p.μ P {x | ¬ Far p.g.G F x} ≤ F.ncard * ((a+1)+(a+1)) := by
  have hfin : F.Finite := Set.toFinite _
  induction F, hfin using Set.Finite.induction_on with
  | empty =>
    have e : {x | ¬ Far p.g.G ∅ x} = ∅ := by ext; simp [Far]
    rw [e,mu_empty]; omega
  | @insert v F hv h ih =>
    let X := {x | ¬ Far p.g.G F x}
    have cov : {x | ¬ Far p.g.G (insert v F) x} ⊆ X ∪ ({v} ∪ p.g.G.neighborSet v) := by
      intro x hx
      apply or_iff_not_imp_left.mpr
      intro hn
      by_contra hc
      apply hx
      rintro y (rfl|hy)
      · exact fun e => hc (e.imp Eq.symm id)
      · exact not_not.mp (show ¬ x ∈ X from hn) y hy
    rw [Set.ncard_insert_of_notMem hv,Nat.succ_mul]
    exact (mu_mono (Set.Subset.refl _) cov).trans ((mu_subadd _ _ _ _).trans
      (Nat.add_le_add ih ((mu_subadd _ _ _ _).trans
        (Nat.add_le_add (mu_point p sub mass v) (side_cost p sub mass v)))))

 
structure Bridge (j : Stage p) (d : Bool) (P : p.Edges) (q : Pair p.g.G) : Prop where
  sub : P ⊆ j.F
  source : ∀ x ∈ q.C, x ∈ j.ends ∧ p.side x ≠ d ∧ x ∉ p.ends P
  target : ∀ x ∈ q.D, p.side x = d
  val : ∀ Q Z, q.mu Q Z = p.μ P (Z ∩ j.reach Q)

def bridgeWorld (j : Stage p) (d : Bool) (mass : p.limited a) :
    World p.g.G ((a+1)+(a+1)) where
  ok q := ∃ P, Bridge j d P q
  trim := by
    rintro q ⟨P,h⟩ Q Z hQ hZ
    exact ⟨P,h.sub,fun x hx => h.source x (hQ hx),fun x hx => h.target x (hZ hx),h.val⟩
  point := by
    rintro q ⟨P,h⟩ x _
    rw [h.val]
    refine le_trans (mu_mono (Set.Subset.refl _) ?_) ((side_cost p (h.sub.trans j.sub)
      mass x).trans (Nat.le_add_right _ _))
    rintro y ⟨_,u,hu,e,_⟩
    change u = x at hu
    subst u; exact e
  cost := by
    rintro q ⟨P,h⟩ F
    rw [h.val]
    refine le_trans (mu_mono (Set.Subset.refl _) ?_)
      (mu_far p (h.sub.trans j.sub) mass F)
    exact fun _ hx => hx.1.2

def bridgePair (j : Stage p) (d : Bool) (P : p.Edges) (C D : Set p.V)
    (sc : ∀ x ∈ C, p.side x ≠ d) (sd : ∀ y ∈ D, p.side y = d) : Pair p.g.G where
  C := C
  D := D
  mu Q Z := p.μ P (Z ∩ j.reach Q)
  empty := by intro Z; simp [Stage.reach,mu_empty]
  empty' := by intro Q; simp [mu_empty]
  mono := by
    intro Q Q' Z Z' hQ hZ
    apply mu_mono (Set.Subset.refl _)
    rintro y ⟨hy,x,hx,e,dis⟩
    exact ⟨hZ hy,x,hQ hx,e,dis⟩
  sub := by
    intro Q A B
    rw [Set.union_inter_distrib_right]
    apply mu_subadd
  sub' := by
    intro A B Z
    have eq : j.reach (A ∪ B) = j.reach A ∪ j.reach B := by
      ext y; simp [Stage.reach,or_and_right,exists_or]
    rw [eq,Set.inter_union_distrib_left]
    apply mu_subadd
  sep := Set.disjoint_left.mpr fun x hx hy => sc x hx (sd x hy)
  indep := p.g.G.isIndepSet_iff.mpr fun x hx y hy _ e =>
    p.split e (boolMatch (sc x hx).symm (sc y hy).symm)

 
structure Seed (j : Stage p) (d : Bool) (P : p.Edges) where
  Q : p.Edges
  sub : Q ⊆ P
  C : Set p.V
  source : ∀ x ∈ C, x ∈ p.ends P ∧ p.side x ≠ d ∧ x ∉ p.ends Q
  covers : ∀ z ∈ Q, (z.1 ∈ targets p d (j.reach C) ∨ z.2 ∈ targets p d (j.reach C))

def StageEligible (j : Stage p) := ∀ z ∈ j.F, Disjoint (j.J z.1) (j.J z.2)

def SeedSupply (allowed : BipHost → Prop) :=
  ∀ d s m, ∃ n, ∀ p, allowed p → ∀ j : Stage p, j.ok s → StageEligible j →
    ∀ P ⊆ j.F, n < p.η P → ∃ b : Seed j d P, m < p.η b.Q

variable {d : Bool} {P : p.Edges}
def Seed.D (b : Seed j d P) :=
  p.ends b.Q ∩ targets p d (j.reach b.C)

def Seed.pair (b : Seed j d P) :=
  bridgePair j d b.Q b.C b.D (fun x hx => (b.source x hx).2.1) (fun _ hy => hy.2.1)

theorem seed_ok (b : Seed j d P) (sub : P ⊆ j.F) (mass : p.limited a) :
    (bridgeWorld j d mass).ok b.pair := by
  refine ⟨b.Q,b.sub.trans sub,?_,fun _ h => h.2.1,fun _ _ => rfl⟩
  intro x hx
  obtain ⟨⟨z,hz,he⟩,hd,hn⟩ := b.source x hx
  exact ⟨⟨z,sub hz,he⟩,hd,hn⟩

theorem seed_size (b : Seed j d P) : p.η b.Q ≤ b.pair.total := by
  apply eta_mono
  intro z hz
  refine ⟨hz,?_⟩
  rcases b.covers z hz with h|h
  · exact Or.inl ⟨⟨⟨z,hz,Or.inl rfl⟩,h⟩,h.2⟩
  · exact Or.inr ⟨⟨⟨z,hz,Or.inr rfl⟩,h⟩,h.2⟩

 

theorem bridge_second (mass : p.limited a)
    {b m n : ℕ}
    (supply : ∀ P ⊆ j.F, n < p.η P → ∃ seed : Seed j d P, m < p.η seed.Q)
    (q : Pair p.g.G) (hq : (bridgeWorld j d mass).ok q)
    (big : n + b * ((a+1)+(a+1)) < q.total) (F : Set p.V) (small : F.ncard ≤ b) :
    ∃ q', (bridgeWorld j d mass).ok q' ∧ m < q'.total ∧ q'.D ⊆ q.D ∧
        (∀ y ∈ q'.C, y ∉ q.C ∧ Far p.g.G F y) ∧
        ∀ Z ⊆ q'.D, q'.mu q'.C Z ≤ q.mu q.C Z := by
  obtain ⟨R,hr⟩ := hq
  let U := q.D ∩ j.reach q.C
  let bad := {x | ¬ Far p.g.G F x}
  let P := p.touch R U \ p.touch R bad
  have pr : P ⊆ R := fun _ h => h.1.1
  have le : q.total ≤ p.η P + b * ((a+1)+(a+1)) := by
    have sub : p.touch R U ⊆ P ∪ p.touch R bad :=
      fun _ h => or_iff_not_imp_right.mpr fun hn => ⟨h,hn⟩
    rw [Pair.total,hr.val]
    exact (eta_mono sub).trans ((eta_subadd p _ _).trans
      (Nat.add_le_add le_rfl ((mu_far p (hr.sub.trans j.sub) mass F).trans
      (Nat.mul_le_mul_right _ small))))
  obtain ⟨seed,hseed⟩ := supply P (pr.trans hr.sub) (by omega)
  have tgt : seed.D ⊆ U := by
    rintro x ⟨⟨z,hz,eq⟩,hd,_⟩
    have hz' := seed.sub hz
    have ne := p.split (show p.g.G.Adj z.1 z.2 from j.sub (hr.sub hz'.1.1))
    rcases eq with rfl|rfl <;> rcases hz'.1.2 with hl|hr'
    · exact hl
    · exact (ne (hd.trans (hr.target _ hr'.1).symm)).elim
    · exact (ne ((hr.target _ hl.1).trans hd.symm)).elim
    · exact hr'
  refine ⟨seed.pair,seed_ok _ (pr.trans hr.sub) mass,hseed.trans_le (seed_size _),
    fun _ h => (tgt h).1,?_,?_⟩
  · intro y hy
    obtain ⟨⟨z,hz,eq⟩,_⟩ := seed.source _ hy
    refine ⟨fun h => (hr.source y h).2.2 ⟨z,pr hz,eq⟩,?_⟩
    by_contra hn
    apply hz.2
    refine ⟨pr hz,?_⟩
    rcases eq with rfl|rfl
    · exact Or.inl hn
    · exact Or.inr hn
  · intro Z hZ
    rw [hr.val]
    exact mu_mono (seed.sub.trans pr) (fun _ hx => ⟨hx.1,(tgt (hZ hx.1)).2⟩)

variable {W : Type} {T : SimpleGraph W}
def selectionSystem (ht : SeedSupply (BipFamily T a)) (d : Bool) (s : ℕ)
    (g : ℕ → BipHost) (f : ∀ i, Stage (g i))
    (hg : ∀ i, BipFamily T a (g i)) (ok : ∀ i, (f i).ok s)
    (elig : ∀ i, StageEligible (f i)) (big : ∀ i, i < (g i).η (f i).F) :
    RecordSystem T ((a+1)+(a+1)) where
  I := ℕ
  g i := (g i).g
  free i := (hg i).1
  w i := bridgeWorld (f i) d (hg i).2
  large := by
    intro m
    obtain ⟨n,hn⟩ := ht d s m
    obtain ⟨b,hb⟩ := hn _ (hg n) _ (ok n) (elig n) _ (Set.Subset.refl _) (big n)
    exact ⟨n,b.pair,seed_ok _ (Set.Subset.refl _) (hg n).2,hb.trans_le (seed_size b)⟩
  second := by
    intro b m
    obtain ⟨n,hn⟩ := ht d s m
    exact ⟨n+b*((a+1)+(a+1)),fun i =>
      bridge_second (hg i).2 (hn _ (hg i) _ (ok i) (elig i))⟩

theorem bipClique (p : BipHost) : p.g.G.cliqueNum ≤ 2 := by
  have hc : p.g.G.Colorable 2 := by
    refine ⟨Coloring.mk (fun x => if p.side x then 1 else 0) ?_⟩
    intro x y e
    have h := p.split e
    cases hx : p.side x <;> cases hy : p.side y <;> simp_all
  exact Nat.cast_le.mp ((p.g.G.cliqueNum_le_chromaticNumber).trans hc.chromaticNumber_le)

 

structure ThinPiece (j : Stage p) (d : Bool) (P : p.Edges) (C D : Set p.V) (t : ℕ) where
  M : Set p.V
  Y : Set p.V
  sub : M ⊆ C
  st : Y ⊆ D
  cover : Y ⊆ j.reach M
  A : Type
  K : p.V → Finset A
  L : p.V → Finset A
  wK : ∀ x, (K x).card ≤ t
  wL : ∀ y, (L y).card ≤ t
  traceK : ∀ a, p.μ P (Y ∩ j.reach {x | x ∈ M ∧ a ∈ K x}) ≤ t
  traceL : ∀ a, p.μ P {y | y ∈ Y ∧ a ∈ L y} ≤ t
  hit : ∀ x ∈ M, ∀ y ∈ Y, p.g.G.Adj x y → ¬ Disjoint (K x) (L y)

variable {q : Pair p.g.G}

theorem captureOfThin {t : ℕ} (br : Bridge j d P q) (piece : ThinPiece j d P q.C q.D t) :
    ∃ c : Capture j d (t+t), c.P = p.touch P piece.Y := by
  have pick (x : p.V) : ∃ u, x ∈ piece.Y →
      u ∈ piece.M ∧ p.g.G.Adj u x ∧ Disjoint (j.J u) (j.J x) := by
    by_cases h : x ∈ piece.Y
    · obtain ⟨u,hu⟩ := piece.cover h
      exact ⟨u,fun _ => hu⟩
    exact ⟨x,fun hx => (h hx).elim⟩
  choose u hu using pick
  let I := fun x => if x ∈ piece.Y then piece.L x ∪ piece.K (u x) else ∅
  have wi (x) : (I x).card ≤ t+t := by
    unfold I; split
    · exact (Finset.card_union_le _ _).trans (Nat.add_le_add (piece.wL _) (piece.wK _))
    · simp
  let Q := p.touch P piece.Y
  have sub : Q ⊆ P := fun _ hz => hz.1
  have tr (b : piece.A) : p.μ Q {x | b ∈ I x} ≤ t+t := by
    refine le_trans (mu_mono sub ?_) ((mu_subadd p P _ _).trans
      (Nat.add_le_add (piece.traceL b) (piece.traceK b)))
    intro x hx
    by_cases h : x ∈ piece.Y
    · change b ∈ I x at hx
      rw [show I x = piece.L x ∪ piece.K (u x) by simp [I,h]] at hx
      rcases Finset.mem_union.mp hx with hb|hb
      · exact Or.inl ⟨h,hb⟩
      · exact Or.inr ⟨h,u x,⟨(hu x h).1,hb⟩,(hu x h).2⟩
    · simp [I,h] at hx
  have tgt (x) (hx : x ∈ p.ends Q) (hd : p.side x = d) : x ∈ piece.Y := by
    obtain ⟨z,hz,eq⟩ := hx
    have ne := p.split (show p.g.G.Adj z.1 z.2 from j.sub (br.sub hz.1))
    rcases eq with rfl|rfl <;> rcases hz.2 with h|h
    · exact h
    · exact (ne (hd.trans (br.target _ (piece.st h)).symm)).elim
    · exact (ne ((br.target _ (piece.st h)).trans hd.symm)).elim
    · exact h
  refine ⟨⟨Q,sub.trans br.sub,u,piece.A,I,wi,tr,?_⟩,rfl⟩
  intro x hx hd
  have h := tgt x hx hd
  have he := hu x h
  have src := br.source _ (piece.sub he.1)
  refine ⟨src.1,?_,he.2.1,he.2.2,?_⟩
  · rintro ⟨z,hz,eq⟩; exact src.2.2 ⟨z,sub hz,eq⟩
  · intro y hy yd dis e
    have ky := tgt y hy yd
    apply piece.hit _ he.1 y ky e
    rw [show I x = piece.L x ∪ piece.K (u x) by simp [I,h],
      show I y = piece.L y ∪ piece.K (u y) by simp [I,ky]] at dis
    exact dis.mono Finset.subset_union_right Finset.subset_union_left

 

def ThinSupply (allowed : BipHost → Prop) :=
  ∀ (s b : ℕ) (d : Bool) (g : ℕ → BipHost) (f : ∀ i, Stage (g i))
    (q : ∀ i, Pair (g i).g.G) (P : ∀ i, (g i).Edges),
    (∀ i, allowed (g i)) → (∀ i, (f i).ok s) →
    (∀ i, Bridge (f i) d (P i) (q i)) → (∀ i, i < (q i).total) →
    (∀ i x, x ∈ (q i).D → (q i).value x ≤ b) →
    ∃ t, ∀ m, ∃ i, ∃ h : ThinPiece (f i) d (P i) (q i).C (q i).D t, m < (g i).μ (P i) h.Y

theorem captureSelection [Finite W] (ht : T.IsTree) (net : EpsilonNet)
    (seed : SeedSupply (BipFamily T a)) (thin : ThinSupply (BipFamily T a)) :
    CaptureSelection (BipFamily T a) := by
  intro d s g f hg ok elig big
  let L := selectionSystem seed d s g f hg ok elig big
  obtain ⟨b,hb⟩ := lemma6 ht L 2 (fun i => bipClique (g i)) net
  have pick (m : ℕ) : ∃ i, ∃ q : Pair (g i).g.G, ∃ P : (g i).Edges,
      Bridge (f i) d P q ∧ m < q.total ∧ ∀ x ∈ q.D, q.value x ≤ b := by
    obtain ⟨i,q,⟨P,h⟩,hm,low⟩ := hb m
    exact ⟨i,q,P,h,hm,low⟩
  choose i q P br large low using pick
  obtain ⟨t,hh⟩ := thin s b d (fun m => g (i m)) (fun m => f (i m)) q P
    (fun m => hg _) (fun m => ok _) br large low
  refine ⟨t+t,?_⟩
  intro m
  obtain ⟨u,h,hm⟩ := hh m
  obtain ⟨c,eq⟩ := captureOfThin (br u) h
  exact ⟨i u,c,by rw [eq]; exact hm⟩

theorem theorem9_of_supply [Finite W] (ht : T.IsTree) (net : EpsilonNet)
    (seed : SeedSupply (BipFamily T a)) (thin : ThinSupply (BipFamily T a)) :
    BipartiteLists T a := theorem9_of_capture ht a (captureSelection ht net seed thin)

 


structure EdgeMarks (j : Stage p) (d : Bool) (P : p.Edges) (t : ℕ) where
  R : p.Edges
  sub : R ⊆ P
  M : Set p.V
  side : ∀ x ∈ M, x ∈ p.ends P ∧ p.side x ≠ d
  A : Type
  J : p.V → Finset A
  width : ∀ x, (J x).card ≤ t
  trace : ∀ a, p.μ R {x | p.side x = (!d) ∧ a ∈ J x} ≤ t
  meet : ∀ z ∈ p.touch R M, ¬ Disjoint (J z.1) (J z.2)
  residual : p.η (R \ (p.touch R M ∪ p.touch R (targets p d (j.reach M)))) ≤ t

 

def EdgeMarking (allowed : BipHost → Prop) :=
  ∀ (d : Bool) (s : ℕ) (g : ℕ → BipHost) (f : ∀ i, Stage (g i)) (P : ∀ i, (g i).Edges),
    (∀ i, allowed (g i)) → (∀ i, (f i).ok s) → (∀ i, StageEligible (f i)) →
    (∀ i, P i ⊆ (f i).F) → (∀ i, i < (g i).η (P i)) →
    ∃ t, ∀ m, ∃ i, ∃ h : EdgeMarks (f i) d (P i) t, m < (g i).η h.R

theorem mark28 {t : ℕ} {P : p.Edges} (sub : P ⊆ j.F) (h : EdgeMarks j d P t) :
    ∃ b : Seed j d P, p.η h.R ≤ p.η b.Q + t*t + t := by
  have cost : p.η (p.touch h.R h.M) ≤ t*t :=
    eta_composition (P := p.touch h.R h.M) (fun _ hz => hz.1) (h.sub.trans (sub.trans j.sub)) t h.J h.width
      (fun a => ⟨!d,h.trace a⟩) h.meet
  let T := p.touch h.R (targets p d (j.reach h.M))
  let Z := p.touch h.R h.M
  let Q := T \ Z
  let b : Seed j d P := {
    Q := Q
    sub := fun _ hz => h.sub hz.1.1
    C := h.M
    source := by
      intro x hx
      refine ⟨(h.side x hx).1,(h.side x hx).2,?_⟩
      rintro ⟨z,hz,eq⟩
      apply hz.2
      refine ⟨hz.1.1,?_⟩
      rcases eq with rfl|rfl
      · exact Or.inl hx
      · exact Or.inr hx
    covers := fun _ hz => hz.1.2 }
  refine ⟨b,?_⟩
  have cover : h.R ⊆ (Q ∪ Z) ∪ (h.R \ (Z ∪ T)) := by
    intro z hz
    by_cases hZ : z ∈ Z
    · exact Or.inl (.inr hZ)
    by_cases hT : z ∈ T
    · exact Or.inl (.inl ⟨hT,hZ⟩)
    exact Or.inr ⟨hz,fun h => h.elim hZ hT⟩
  exact (eta_mono cover).trans ((eta_subadd p _ _).trans
    (Nat.add_le_add ((eta_subadd p Q Z).trans (Nat.add_le_add le_rfl cost)) h.residual))

theorem seedOfMarking {allowed : BipHost → Prop} (mark : EdgeMarking allowed) :
    SeedSupply allowed := by
  intro d s m
  by_contra! failed
  choose g hg f ok elig P sub big no using failed
  obtain ⟨t,h⟩ := mark d s g f P hg ok elig sub big
  obtain ⟨i,h,he⟩ := h (m+t*t+t)
  obtain ⟨b,le⟩ := mark28 (sub i) h
  exact (no i b).not_gt (Nat.lt_of_add_lt_add_right
    (Nat.lt_of_add_lt_add_right (he.trans_le le)))

theorem theorem9_of_marking [Finite W] (ht : T.IsTree) (net : EpsilonNet)
    (mark : EdgeMarking (BipFamily T a)) (thin : ThinSupply (BipFamily T a)) :
    BipartiteLists T a := theorem9_of_supply ht net (seedOfMarking mark) thin

 


structure ShadowMarks (j : Stage p) (d : Bool) (P : p.Edges) (C D : Set p.V) (t : ℕ) where
  M : Set p.V
  Y : Set p.V
  sub : M ⊆ C
  st : Y ⊆ D
  cover : Y ⊆ j.reach M
  A : Type
  K : p.V → Finset A
  L : p.V → Finset A
  wK : ∀ x, (K x).card ≤ t
  wL : ∀ y, (L y).card ≤ t
  traceK : ∀ a, p.μ P (Y ∩ j.reach {x | x ∈ M ∧ a ∈ K x}) ≤ t
  traceL : ∀ a, p.μ P {y | y ∈ Y ∧ a ∈ L y} ≤ t
  old : ∀ x ∈ M, ∀ y ∈ Y, p.g.G.Adj x y → ¬ Disjoint (j.J x) (j.J y) →
    ¬ Disjoint (K x) (L y)
  B : p.V → Finset p.V
  count : ∀ y, (B y).card ≤ t
  valid : ∀ y ∈ Y, ∀ x ∈ B y, x ∈ M ∧ p.g.G.Adj x y ∧ Disjoint (j.J x) (j.J y)
  maximal : ∀ x ∈ M, ∀ y ∈ Y, p.g.G.Adj x y → Disjoint (j.J x) (j.J y) →
    ∃ z ∈ B y, ¬ Disjoint (K x) (K z)

theorem appendMatching {t : ℕ} {C D : Set p.V} (h : ShadowMarks j d P C D t) :
    ∃ b : ThinPiece j d P C D (t+t*t+t), b.Y = h.Y := by
  let U (y : p.V) : Finset h.A := (h.B y).biUnion h.K
  let I (y : p.V) : Finset h.A := h.L y ∪ U y
  have width (y) : (I y).card ≤ t+t*t+t := by
    have low : (U y).card ≤ t*t := by
      apply Finset.card_biUnion_le.trans
      apply (Finset.sum_le_card_nsmul _ _ _ (fun x _ => h.wK x)).trans
      exact Nat.mul_le_mul_right _ (h.count y)
    exact ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (h.wL y) low)).trans (Nat.le_add_right _ _)
  have tr (a : h.A) : p.μ P {y | y ∈ h.Y ∧ a ∈ I y} ≤ t+t*t+t := by
    have small : p.μ P {y | y ∈ h.Y ∧ a ∈ I y} ≤ t+t := by
      refine le_trans (mu_mono (Set.Subset.refl _) ?_) ((mu_subadd _ _ _ _).trans
        (Nat.add_le_add (h.traceL a) (h.traceK a)))
      rintro y ⟨hy,ha⟩
      rcases Finset.mem_union.mp ha with hm|hm
      · exact Or.inl ⟨hy,hm⟩
      obtain ⟨x,hx,hm⟩ := Finset.mem_biUnion.mp hm
      have he := h.valid y hy x hx
      exact Or.inr ⟨hy,x,⟨he.1,hm⟩,he.2⟩
    omega
  have hit : ∀ x ∈ h.M, ∀ y ∈ h.Y, p.g.G.Adj x y → ¬ Disjoint (h.K x) (I y) := by
    intro x hx y hy e dis
    by_cases el : Disjoint (j.J x) (j.J y)
    · obtain ⟨z,hz,hne⟩ := h.maximal x hx y hy e el
      exact hne (dis.mono_right (Finset.Subset.trans (Finset.subset_biUnion_of_mem h.K hz)
        Finset.subset_union_right))
    exact h.old x hx y hy e el (dis.mono_right Finset.subset_union_left)
  exact ⟨⟨h.M,h.Y,h.sub,h.st,h.cover,h.A,h.K,I,
    fun x => (h.wK x).trans (by omega),width,fun a => (h.traceK a).trans (by omega),tr,hit⟩,rfl⟩

def ShadowMarking (allowed : BipHost → Prop) :=
  ∀ (s b : ℕ) (d : Bool) (g : ℕ → BipHost) (f : ∀ i, Stage (g i))
    (q : ∀ i, Pair (g i).g.G) (P : ∀ i, (g i).Edges),
    (∀ i, allowed (g i)) → (∀ i, (f i).ok s) →
    (∀ i, Bridge (f i) d (P i) (q i)) → (∀ i, i < (q i).total) →
    (∀ i x, x ∈ (q i).D → (q i).value x ≤ b) →
    ∃ t, ∀ m, ∃ i, ∃ h : ShadowMarks (f i) d (P i) (q i).C (q i).D t, m < (g i).μ (P i) h.Y

theorem thinOfMarking {allowed : BipHost → Prop} (mark : ShadowMarking allowed) :
    ThinSupply allowed := by
  intro s b d g f q P hg ok br big low
  obtain ⟨t,h⟩ := mark s b d g f q P hg ok br big low
  refine ⟨t+t*t+t,?_⟩
  intro m
  obtain ⟨i,h,hm⟩ := h m
  obtain ⟨b,eq⟩ := appendMatching h
  exact ⟨i,b,by rw [eq]; exact hm⟩

 

theorem theorem9_remaining [Finite W] (ht : T.IsTree) (net : EpsilonNet)
    (mark : EdgeMarking (BipFamily T a)) (shadow : ShadowMarking (BipFamily T a)) :
    BipartiteLists T a := theorem9_of_marking ht net mark (thinOfMarking shadow)

end
end GS
