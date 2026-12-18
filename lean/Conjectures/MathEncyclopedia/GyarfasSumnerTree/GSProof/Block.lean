import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.VertexEnd
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Shadow

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS
namespace Layer
open SimpleGraph Shadow Sampling

variable {W A : Type} {T : SimpleGraph W} {F : Graph → Prop} {k : ℕ} {β : ℕ → ℕ}
  {g : Graph} {r m : ℕ}

def hit (G : SimpleGraph A) (C D : Set A) := {x | x ∈ D ∧ ∃ y ∈ C, G.Adj x y}

def col (p : Blocks g r) (i : Fin r) := {y | ∃ b, y = p.pos (b,i)}
def shadow (G : SimpleGraph A) (C X : Set A) (x : A) := hit G (C ∩ G.neighborSet x) X

structure Ready (L : g.V → Finset A) (m : ℕ) (U : Set g.V)
    (J : Finset (Fin r)) (b : ℕ) (p : Blocks g r) : Prop where
  bricks : ∃ S, Bricks p L m S ∧ ∀ i, S i ⊆ U
  rows : p.X ⊆ U
  cnt : ∀ D, p.ρ D = D.ncard
  touch : ∀ x ∈ p.X, (p.support x).Nonempty
  low : ∀ i ∈ J, ∀ x ∈ p.X, χ g.G (shadow g.G (col p i) p.X x) ≤ b

theorem extendReady {L : g.V → Finset A} {U U' : Set g.V}
    {J : Finset (Fin r)} {b b' : ℕ} {p : Blocks g r}
    (hp : Ready L m U J b p) (hu : U ⊆ U') (hb : b ≤ b') :
    Ready L m U' J b' p := by
  obtain ⟨S,br,inc⟩ := hp.bricks
  exact ⟨⟨S,br,fun i => (inc i).trans hu⟩,hp.rows.trans hu,hp.cnt,hp.touch,
    fun i hi x hx => (hp.low i hi x hx).trans hb⟩

 

theorem restrictReady {L : g.V → Finset A} {U : Set g.V} {p : Blocks g r}
    {J : Finset (Fin r)} {b : ℕ} (hp : Ready L m U J b p)
    (D : Set p.B) (Y : Set g.V) (sub : Y ⊆ p.X)
    {s : ℕ} (f : Fin s ↪ Fin r)
    (preserve : ∀ x ∈ Y, ∀ j ∈ D ∩ p.support x, ∃ i, g.G.Adj x (p.pos (j,f i)))
    (touch : ∀ x ∈ Y, ∃ j ∈ D, j ∈ p.support x) :
    ∃ q : Blocks g s, q.X = Y ∧ Ready L m U ∅ 0 q ∧
      ∀ i, col q i = {y | ∃ j ∈ D, y = p.pos (j,f i)} := by
  classical
  let := p.fin
  obtain ⟨S,br,inc⟩ := hp.bricks
  let pos : D × Fin s ↪ g.V :=
    ⟨fun z => p.pos (z.1.val,f z.2),fun _ _ e =>
      Prod.ext (Subtype.ext (congrArg Prod.fst (p.pos.injective e)))
        (f.injective (congrArg Prod.snd (p.pos.injective e)))⟩
  let q : Blocks g s :=
    ⟨Y,D,inferInstance,pos,fun _ he => p.outside _ (sub he),
      fun i x y => p.independent (f i) x y, Set.ncard,
      fun _ _ h => Set.ncard_le_ncard h, Set.ncard_union_le, fun _ => le_rfl⟩
  have bq : Bricks q L m (fun j => S j.val) :=
    ⟨fun j i => br.position _ _, fun j x hx => br.outside _ _ (sub hx),
      fun x hx j y hy e => preserve x hx _ ⟨j.property,br.marked x (sub hx) _ y hy e⟩,
      fun j l ne => br.apart j.val l.val (fun e => ne (Subtype.ext e)),fun j => br.opposite _⟩
  refine ⟨q,rfl,⟨⟨_,bq,fun j => inc j.val⟩,sub.trans hp.rows,fun _ => rfl,?_,by simp⟩,?_⟩
  · intro x hx
    obtain ⟨j,hj,hxj⟩ := touch x hx
    exact ⟨(⟨j,hj⟩ : D),preserve x hx _ ⟨hj,hxj⟩⟩
  · intro i
    ext y
    constructor
    · rintro ⟨j,rfl⟩; exact ⟨j.val,j.property,rfl⟩
    · rintro ⟨j,hj,rfl⟩; exact ⟨(⟨j,hj⟩ : D),rfl⟩

theorem smallPositions {L : g.V → Finset A} {U : Set g.V} {p : Blocks g r}
    {J : Finset (Fin r)} {b : ℕ} (hp : Ready L m U J b p)
    (i : Fin r) (D : Set p.B) :
    ∃ q : Blocks g (r-1), q.X = p.rows D \ p.rowsAt D i ∧ Ready L m U ∅ 0 q := by
  classical
  let H := Finset.univ.erase i
  let e := Fintype.equivFinOfCardEq (α := H) (n:=r-1) (by simp [H])
  let f := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let Y := p.rows D \ p.rowsAt D i
  have keep (x) (hx : x ∈ Y) (j) (hj : j ∈ D ∩ p.support x) :
      ∃ v, g.G.Adj x (p.pos (j,f v)) := by
    obtain ⟨v,hv⟩ := hj.2
    have hv' : v ∈ H := Finset.mem_erase.mpr ⟨fun he => hx.2 ⟨hx.1.1,j,hj.1,he ▸ hv⟩,
      Finset.mem_univ _⟩
    refine ⟨e ⟨v,hv'⟩,?_⟩
    change g.G.Adj x (p.pos (j,(e.symm (e ⟨v,hv'⟩)).val))
    rwa [e.symm_apply_apply]
  obtain ⟨q,eq,ok,_⟩ := restrictReady hp D Y (fun _ h => h.1.1) f keep (fun _ h => h.1.2)
  exact ⟨q,eq,ok⟩

structure Zone (g : ℕ → Graph) where
  i : ℕ
  U : Set (g i).V

namespace Zone
variable {g : ℕ → Graph}

instance : Preorder (Zone g) where
  le x y := ∃ e : x.i = y.i, ∀ v ∈ x.U, e ▸ v ∈ y.U
  le_refl x := ⟨rfl,fun _ h => h⟩
  le_trans := by
    rintro ⟨i,U⟩ ⟨j,Y⟩ ⟨k,Z⟩ ⟨e,h⟩ ⟨e',h'⟩
    dsimp at e e'
    subst j k
    exact ⟨rfl,fun v hv => h' _ (h _ hv)⟩

noncomputable def size (x : Zone g) := χ (g x.i).G x.U

theorem smaller (x : Zone g) (D : Set (g x.i).V) (hd : D ⊆ x.U) :
    (⟨x.i,D⟩ : Zone g) ≤ x := ⟨rfl,fun _ h => hd h⟩

variable {A : ℕ → Type} (L : ∀ i, (g i).V → Finset (A i)) (m : ℕ)

noncomputable def out (J : Finset (Fin r)) (x : Zone g) (b : ℕ) :=
  sSup {n : ℕ | ∃ p : Blocks (g x.i) r, Ready (L x.i) m x.U J b p ∧
    n = χ (g x.i).G p.X}

theorem exceeds {J : Finset (Fin r)} {x : Zone g} {n b : ℕ} :
    n < out L m J x b ↔ ∃ p : Blocks (g x.i) r, Ready (L x.i) m x.U J b p ∧
      n < χ (g x.i).G p.X := by
  unfold out
  constructor
  · intro h; by_contra! bad
    apply h.not_ge; apply csSup_le'; rintro _ ⟨p,hp,rfl⟩; exact bad p hp
  · rintro ⟨p,hp,h⟩
    apply lt_of_lt_of_le h
    refine le_csSup (s := {n : ℕ | ∃ p : Blocks (g x.i) r, Ready (L x.i) m x.U J b p ∧ n = χ (g x.i).G p.X}) ?_ ⟨p,hp,rfl⟩
    refine ⟨x.size,?_⟩
    rintro _ ⟨q,hq,rfl⟩; exact chi_mono _ hq.rows

theorem out_mono (J : Finset (Fin r)) {x y : Zone g} (h : x ≤ y) (b : ℕ) :
    out L m J x b ≤ out L m J y b := by
  rcases x with ⟨i,U⟩
  rcases y with ⟨j,Y⟩
  rcases h with ⟨e,he⟩
  change i = j at e
  subst j
  by_contra! bad
  obtain ⟨p,hp,gt⟩ := (exceeds L m).mp bad
  exact (lt_irrefl _ ((exceeds L m (x:=⟨i,Y⟩) (J:=J) (b:=b)).mpr ⟨p,extendReady hp (U' := Y) (fun _ h => he _ h) le_rfl,gt⟩))

def Attain (r : ℕ) : Prop :=
  ∃ S : Set (Zone g), LargeClosed size S ∧ Unavoidable size S (out L m (∅ : Finset (Fin r))) 0

theorem minimum {u : ℕ} (hu : Attain L m u) :
    ∃ r a : ℕ, 0 < r ∧ ∃ S : Set (Zone g), LargeClosed size S ∧
      Unavoidable size S (out L m (∅ : Finset (Fin r))) 0 ∧
      ∀ x ∈ S, out L m (∅ : Finset (Fin (r-1))) x 0 ≤ a := by
  classical
  have ex : ∃ r, Attain L m r := ⟨u,hu⟩
  let r := Nat.find ex
  obtain ⟨S,hs,un⟩ := (Nat.find_spec ex : Attain L m r)
  have hr : 0 < r := by
    obtain ⟨n,h⟩ := un 0
    obtain ⟨x,hx,hn⟩ := hs.1 n
    obtain ⟨p,hp,big⟩ := (exceeds L m).mp (h x hx hn)
    have hn : p.X.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
      intro e; rw [e,chi_zero] at big; exact Nat.lt_irrefl _ big)
    obtain ⟨y,hy⟩ := hn
    obtain ⟨b,i,_⟩ := hp.touch y hy
    exact lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have bad : ¬Unavoidable size S (out L m (∅ : Finset (Fin (r-1)))) 0 :=
    fun h => (Nat.find_min ex (show r-1 < r by omega)) ⟨S,hs,h⟩
  unfold Unavoidable at bad
  push Not at bad
  obtain ⟨a,ha⟩ := bad
  let R := {x ∈ S | out L m (∅ : Finset (Fin (r-1))) x 0 ≤ a}
  refine ⟨r,a,hr,R,⟨?_,?_⟩,?_,fun _ h => h.2⟩
  · intro n
    obtain ⟨x,hx,hg,hb⟩ := ha n
    exact ⟨x,⟨hx,hb⟩,hg⟩
  · intro x y hx he
    exact ⟨hs.2 hx.1 he,(out_mono L m _ he 0).trans hx.2⟩
  · intro m'
    obtain ⟨n,hn⟩ := un m'
    exact ⟨n,fun x hx => hn x hx.1⟩

theorem defect {S : Set (Zone g)} {a : ℕ}
    (less : ∀ x ∈ S, out L m (∅ : Finset (Fin (r-1))) x 0 ≤ a)
    {x : Zone g} (hx : x ∈ S) {p : Blocks (g x.i) r}
    {J : Finset (Fin r)} {b : ℕ} (hp : Ready (L x.i) m x.U J b p)
    (D : Set p.B) (i : Fin r) :
    χ (g x.i).G (p.rows D \ p.rowsAt D i) ≤ a := by
  obtain ⟨q,eq,ok⟩ := smallPositions hp i D
  rw [← eq]
  exact le_of_not_gt fun h => (less x hx).not_gt ((exceeds L m).mpr ⟨q,ok,h⟩)
end Zone

theorem costFar (a : Normal T k F β) (hg : F g) (E : Set g.V) :
    χ g.G {y | ¬ Far g.G E y} ≤ E.ncard * (β 1 + 1) := by
  classical
  let N := fun x => {y | g.G.Adj x y} ∪ {y | y = x}
  have ne (x) : χ g.G (N x) ≤ β 1 + 1 :=
    (chi_union _ _ _).trans (Nat.add_le_add ((chi_le _ _ _).mpr (localFromM a _ hg x))
      (nameTrace _ _))
  let := Fintype.ofFinite E
  have inc : {y | ¬ Far g.G E y} ⊆ {y | ∃ x ∈ E.toFinset, y ∈ N x} := by
    intro y hy
    by_contra hn
    apply hy
    intro x hx h
    exact hn ⟨x,Set.mem_toFinset.mpr hx,Or.symm (h.imp Eq.symm id)⟩
  exact (chi_mono _ inc).trans ((chi_cover _ _ N _ (fun x _ => ne x)).trans (by simp))

noncomputable def canon (p : Blocks g r) (i : Fin r) : Pair g.G where
  C := col p i
  D := p.X
  mu Q Z := χ g.G (hit g.G Q Z)
  empty Z := by simp [hit,chi_zero]
  empty' Q := by simp [hit,chi_zero]
  mono hq hz := by
    apply chi_mono
    rintro x ⟨hx,y,hy,e⟩
    exact ⟨hz hx,y,hq hy,e⟩
  sub Q A B := by
    refine le_trans (chi_mono _ (U := hit g.G Q A ∪ hit g.G Q B) ?_) (chi_union _ _ _)
    rintro x ⟨hx,h⟩
    exact hx.imp (fun h' => ⟨h',h⟩) (fun h' => ⟨h',h⟩)
  sub' A B Z := by
    refine le_trans (chi_mono _ (U := hit g.G A Z ∪ hit g.G B Z) ?_) (chi_union _ _ _)
    rintro x ⟨hx,y,hy,e⟩
    exact hy.imp (fun h => ⟨hx,y,h,e⟩) (fun h => ⟨hx,y,h,e⟩)
  sep := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨b,rfl⟩ h
    exact p.outside _ h
  indep := by
    apply g.G.isIndepSet_iff.mpr
    rintro _ ⟨b,rfl⟩ _ ⟨c,rfl⟩ _
    exact p.independent _ _ _

def ambient (a : Normal T k F β) (hg : F g) (L : g.V → Finset A)
    (m : ℕ) (U : Set g.V) (J : Finset (Fin r)) (b : ℕ) (i : Fin r) : World g.G (β 1 + 1) where
  ok q := ∃ p, Ready L m U J b p ∧ q.C ⊆ col p i ∧ q.D ⊆ p.X ∧
    ∀ Q Z, q.mu Q Z = χ g.G (hit g.G Q Z)
  trim := by
    rintro q ⟨p,hp,hc,hd,hm⟩ Q Z hq hz
    exact ⟨p,hp,hq.trans hc,hz.trans hd,hm⟩
  point := by
    rintro q ⟨p,hp,hc,hd,hm⟩ x _
    rw [hm]
    apply le_trans _ (Nat.le_succ _)
    apply le_trans _ ((chi_le _ _ _).mpr (localFromM a _ hg x))
    apply chi_mono
    rintro _ ⟨_,_,(rfl : _ = x),e⟩
    exact e.symm
  cost := by
    rintro q ⟨p,hp,hc,hd,hm⟩ E
    rw [hm]
    refine le_trans (chi_mono _ ?_) (costFar a hg E)
    exact fun _ h => h.1.2

theorem improveReady {L : g.V → Finset A} {U : Set g.V} {p : Blocks g r}
    {J : Finset (Fin r)} {b b' : ℕ} (hp : Ready L m U J b p)
    (q : Pair g.G) (i : Fin r) (hc : q.C ⊆ col p i) (hd : q.D ⊆ p.X)
    (hm : ∀ Q Z, q.mu Q Z = χ g.G (hit g.G Q Z))
    (low : ∀ x ∈ q.D, q.value x ≤ b') :
    ∃ z : Blocks g r, Ready L m U (insert i J) (max b' b) z ∧ q.total = χ g.G z.X := by
  classical
  let D := {j | p.pos (j,i) ∈ q.C}
  let Y := hit g.G q.C q.D
  have sub : Y ⊆ p.X := fun _ h => hd h.1
  have touch : ∀ x ∈ Y, ∃ j ∈ D, j ∈ p.support x := by
    rintro x ⟨_,y,hy,e⟩
    obtain ⟨j,rfl⟩ := hc hy
    exact ⟨j,hy,i,e⟩
  obtain ⟨z,ex,hz,ec⟩ := restrictReady hp D Y sub (Function.Embedding.refl (Fin r))
    (fun _ _ _ h => h.2) touch
  have sub' : z.X ⊆ q.D := by rw [ex]; exact fun _ h => h.1
  refine ⟨z,⟨hz.bricks,hz.rows,hz.cnt,hz.touch,?_⟩,?_⟩
  · intro j hj x hx
    rw [ec]
    rcases Finset.mem_insert.mp hj with rfl | h
    · have hlow := low x (sub' hx)
      unfold Pair.value at hlow
      rw [hm] at hlow
      apply le_trans _ (le_max_of_le_left hlow)
      apply chi_mono
      rintro _ ⟨hy,_,⟨⟨k,hk,rfl⟩,he⟩,ha⟩
      exact ⟨sub' hy,_,⟨hk,he⟩,ha⟩
    · apply le_trans _ (le_max_of_le_right (hp.low j h x (hd (sub' hx))))
      apply chi_mono
      rintro _ ⟨hy,_,⟨⟨k,_,rfl⟩,he⟩,ha⟩
      exact ⟨hd (sub' hy),_,⟨⟨k,rfl⟩,he⟩,ha⟩
  · unfold Pair.total; rw [hm,ex]

namespace Zone
variable {g : ℕ → Graph} {A : ℕ → Type} (L : ∀ i, (g i).V → Finset (A i)) (m : ℕ)
variable (a : Normal T k F β) (hg : ∀ i, F (g i))
    (lemma6 : ∀ a (S : Shadow.RecordSystem T a), (∀ i, (S.g i).G.cliqueNum ≤ k) → Shadow.Conclusion S)

theorem total {x : Zone g} {p : Blocks (g x.i) r} {J : Finset (Fin r)} {b c : ℕ}
    (hp : Ready (L x.i) m x.U J b p) (i : Fin r)
    (hd : χ (g x.i).G (p.rows Set.univ \ p.rowsAt Set.univ i) ≤ c) :
    χ (g x.i).G p.X ≤ (canon p i).total + c := by
  refine le_trans (chi_mono _ (U := hit (g x.i).G (col p i) p.X ∪
    (p.rows Set.univ \ p.rowsAt Set.univ i)) ?_)
    ((chi_union _ _ _).trans (Nat.add_le_add le_rfl hd))
  intro y hy
  apply or_iff_not_imp_left.mpr
  intro hn
  obtain ⟨j,hj⟩ := hp.touch _ hy
  refine ⟨⟨hy,j,trivial,hj⟩,?_⟩
  rintro ⟨_,l,_,e⟩
  exact hn ⟨hy,_,⟨l,rfl⟩,e⟩

include a hg lemma6 in
theorem supply {S : Set (Zone g)} (hs : LargeClosed size S)
    {J : Finset (Fin r)} {b c : ℕ} (un : Unavoidable size S (out L m J) b)
    (less : ∀ x ∈ S, out L m (∅ : Finset (Fin (r-1))) x 0 ≤ c)
    (i : Fin r) :
    ∃ w : ℕ, ∀ n, ∃ x ∈ S, n < out L m (insert i J) x w := by
  classical
  let w := fun x : S => ambient a (hg x.val.i) (L x.val.i) m x.val.U J b i
  have large : ∀ l, ∃ x : S, ∃ q, (w x).ok q ∧ l < q.total := by
    intro l
    obtain ⟨n,hn⟩ := un (l+c)
    obtain ⟨x,hx,gt⟩ := hs.1 n
    obtain ⟨p,hp,big⟩ := (exceeds L m).mp (hn x hx gt)
    have := total L m hp i (defect L m less hx hp Set.univ i)
    refine ⟨⟨x,hx⟩,canon p i,⟨p,hp,Set.Subset.refl _,Set.Subset.refl _,fun _ _ => rfl⟩,?_⟩
    omega
  have ex : ∃ R : Shadow.RecordSystem T (β 1+1), R.I = S ∧
      ((∀ i, (R.g i).G.cliqueNum ≤ k) ∧ (Shadow.Conclusion R →
        ∃ w : ℕ, ∀ n, ∃ x ∈ S, n < out L m (insert i J) x w)) := by
    refine ⟨⟨S,fun x => g x.val.i,fun _ => a.free _ (hg _),w,large,?_⟩,rfl,
      (fun x => a.clique _ (hg x.val.i)),?_⟩
    · intro t l
      obtain ⟨n,hn⟩ := un (l+c)
      refine ⟨n+t*(β 1+1),?_⟩
      rintro x q ⟨p,hp,hc,hd,hm⟩ big E he
      let G := (g x.val.i).G
      let Y := {y | y ∈ hit G q.C q.D ∧ Far G E y}
      have hY : Y ⊆ x.val.U := fun y hy => hp.rows (hd hy.1.1)
      have ylarge : n < χ G Y := by
        have inc : hit G q.C q.D ⊆ Y ∪ {y | ¬ Far G E y} :=
          fun y hy => (em (Far G E y)).imp_left (fun h => ⟨hy,h⟩)
        have cc := (costFar a (hg x.val.i) E).trans (Nat.mul_le_mul_right (β 1+1) he)
        have calc' : q.total ≤ χ G Y + t*(β 1+1) := by
          unfold Pair.total; rw [hm]
          exact (chi_mono _ inc).trans ((chi_union _ _ _).trans (Nat.add_le_add le_rfl cc))
        exact Nat.lt_of_add_lt_add_right (big.trans_le calc')
      let z : Zone g := ⟨x.val.i,Y⟩
      have hz : z ∈ S := hs.2 x.property (smaller _ _ hY)
      obtain ⟨q',hq,gt⟩ := (exceeds L m).mp (hn z hz ylarge)
      have hh := total L m hq i (defect L m less hz hq Set.univ i)
      refine ⟨canon q' i,⟨q',extendReady hq hY le_rfl,Set.Subset.refl _,Set.Subset.refl _,
        fun _ _ => rfl⟩,?_,(fun _ h => (hq.rows h).1.1),?_,?_⟩
      · exact Nat.lt_of_add_lt_add_right (gt.trans_le hh)
      · rintro y ⟨j,rfl⟩
        obtain ⟨B,br,inside⟩ := hq.bricks
        have mem : q'.pos (j,i) ∈ Y := inside j (br.position _ _)
        exact ⟨fun h => Set.disjoint_left.mp q.sep h mem.1.1,mem.2⟩
      · intro Z hz'
        rw [hm]
        apply chi_mono
        exact fun y hy => ⟨hy.1,(hq.rows (hz' hy.1)).1.2⟩
    · rintro ⟨v,hv⟩
      refine ⟨max v b,?_⟩
      intro l
      obtain ⟨x,q,⟨p,hp,hc,hd,hm⟩,gt,low⟩ := hv l
      obtain ⟨z,hz,eq⟩ := improveReady hp q i hc hd hm low
      exact ⟨x.val,x.property,(exceeds L m).mpr ⟨z,hz,gt.trans_eq eq⟩⟩
  obtain ⟨R,_,hr,final⟩ := ex
  exact final (lemma6 _ R hr)

include a hg lemma6 in
theorem impose (J : Finset (Fin r)) {S : Set (Zone g)} (hs : LargeClosed size S)
    {c : ℕ} (un : Unavoidable size S (out L m (∅ : Finset (Fin r))) 0)
    (less : ∀ x ∈ S, out L m (∅ : Finset (Fin (r-1))) x 0 ≤ c) :
    ∃ R ⊆ S, LargeClosed size R ∧ ∃ b, Unavoidable size R (out L m J) b := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨S,Set.Subset.refl _,hs,0,un⟩
  | @insert i J _ ih =>
    obtain ⟨R,sub,hr,b,hb⟩ := ih
    let sz := fun x : R => size x.val
    have lift (D : Set R) (hd : LargeClosed sz D) :
        LargeClosed size (Subtype.val '' D) := by
      constructor
      · intro n
        obtain ⟨x,hx,h⟩ := hd.1 n
        exact ⟨x.val,⟨x,hx,rfl⟩,h⟩
      · rintro _ y ⟨x,hx,rfl⟩ hy
        exact ⟨⟨y,hr.2 x.property hy⟩,hd.2 hx hy,rfl⟩
    let out' := fun x : R => out L m (insert i J) x.val
    have give (D : Set R) (hd : LargeClosed sz D) :
        ∃ w, ∀ n, ∃ x ∈ D, n < out' x w := by
      have sub' : Subtype.val '' D ⊆ R := Set.image_subset_iff.mpr fun x _ => x.property
      have hu : Unavoidable size (Subtype.val '' D) (out L m J) b := by
        intro l
        obtain ⟨n,hn⟩ := hb l
        exact ⟨n,fun x hx => hn x (sub' hx)⟩
      obtain ⟨w,hw⟩ := supply L m a hg lemma6 (lift D hd) hu
        (fun x hx => less x (sub (sub' hx))) i
      refine ⟨w,?_⟩
      intro n
      obtain ⟨_,⟨x,hx,rfl⟩,gt⟩ := hw n
      exact ⟨x,hx,gt⟩
    obtain ⟨D,hd,w,hw⟩ := selection sz out' (fun {x y} h => out_mono L m (insert i J) (x:=x.val) (y:=y.val) h)
      (fun n => by obtain ⟨x,hx,gt⟩ := hr.1 n; exact ⟨⟨x,hx⟩,gt⟩) give
    refine ⟨Subtype.val '' D,Set.image_subset_iff.mpr (fun x _ => sub x.property),
      lift _ hd,w,?_⟩
    intro l
    obtain ⟨n,hn⟩ := hw l
    refine ⟨n,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hn x hx

theorem regular {S : Set (Zone g)} {a : ℕ}
    (less : ∀ x ∈ S, out L m (∅ : Finset (Fin (r-1))) x 0 ≤ a)
    {x : Zone g} (hx : x ∈ S) {p : Blocks (g x.i) r}
    {b : ℕ} (hp : Ready (L x.i) m x.U Finset.univ b p) :
    p.Regular (r*(a+b)+a) (fun t => t+1) := by
  classical
  let := p.fin
  refine ⟨?_,fun D i => (defect L m less hx hp D i).trans (Nat.le_add_left _ _),?_⟩
  · intro y hy
    let D := fun i => {j | (g x.i).G.Adj y (p.pos (j,i))}
    have cost (i) : χ (g x.i).G (p.rows (D i)) ≤ a+b := by
      have inc : p.rows (D i) ⊆ (p.rows (D i) \ p.rowsAt (D i) i) ∪
          shadow (g x.i).G (col p i) p.X y := by
        intro z hz
        apply or_iff_not_imp_left.mpr
        intro hn
        obtain ⟨_,j,hj,he⟩ : z ∈ p.rowsAt (D i) i :=
          by_contra fun h => hn ⟨hz,h⟩
        exact ⟨hz.1,_,⟨⟨j,rfl⟩,hj⟩,he⟩
      exact (chi_mono _ inc).trans ((chi_union _ _ _).trans
        (Nat.add_le_add (defect L m less hx hp _ i) (hp.low i (Finset.mem_univ _) y hy)))
    have inc : p.rows (p.support y) ⊆ {z | ∃ i ∈ Finset.univ, z ∈ p.rows (D i)} := by
      rintro z ⟨hz,j,⟨i,hi⟩,hj⟩
      exact ⟨i,Finset.mem_univ _,hz,j,hi,hj⟩
    apply (chi_mono _ inc).trans
    apply (chi_cover _ _ _ (a+b) (fun i _ => cost i)).trans
    simp
  · intro t U ht
    rw [hp.cnt] at ht
    obtain ⟨D,hd,eq⟩ := Set.exists_subset_card_eq (s:=U) (show t+1 ≤ U.ncard from ht)
    exact ⟨D,hd,eq.le,by rw [hp.cnt,eq]; omega⟩
end Zone

 

def Packing (F : Graph → Prop) (h : ℕ) : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ t b m : ℕ, ∀ (g : ℕ → Graph) (A : ℕ → Type)
    (L : ∀ n, (g n).V → Finset (A n)), (∀ n, F (g n)) →
    (∀ n, n < χ (g n).G Set.univ) → (∀ n x, (L n x).card ≤ t) →
    (∀ n x, (L n x).Nonempty) → (∀ n a, χ (g n).G {x | a ∈ L n x} ≤ b) →
    (∀ n, ¬ Private (g n).G (L n) d (h+1)) →
    ∃ u : ℕ, Zone.Attain L m u

theorem fromPacking {h : ℕ} (a : Normal T k F β)
    (lemma6 : ∀ a (S : Shadow.RecordSystem T a), (∀ i, (S.g i).G.cliqueNum ≤ k) → Shadow.Conclusion S)
    (pack : Packing F h) : BlockSelection F h := by
  classical
  intro d hd t b m g A L hg big width ne tr bad
  obtain ⟨u,hu⟩ := pack d hd t b m g A L hg big width ne tr bad
  obtain ⟨r,c,hr,S,hs,un,less⟩ := Zone.minimum L m hu
  obtain ⟨R,sub,hl,w,hu⟩ := Zone.impose L m a hg lemma6 Finset.univ hs un less
  refine ⟨r,r*(c+w)+c,hr,?_⟩
  intro N
  obtain ⟨n,hn⟩ := hu N
  obtain ⟨x,hx,gt⟩ := hl.1 n
  obtain ⟨p,hp,large⟩ := (Zone.exceeds L m).mp (hn x hx gt)
  obtain ⟨D,br,_⟩ := hp.bricks
  exact ⟨x.i,p,Zone.regular L m less (sub hx) hp,hp.cnt,hp.touch,large,D,br⟩

def Single (g : Graph) (L : g.V → Finset A) (m : ℕ) (v : Fin r → g.V) : Prop :=
  Function.Injective v ∧
  ∀ y ∈ Set.range v, ∃ B : Finset g.V, 2*m ≤ B.card ∧
    (∀ z ∈ B, z ∈ Set.range v ∧ g.G.Adj y z) ∧
    ∀ z ∈ B, ∀ w ∈ B, z ≠ w → ¬ g.G.Adj z w ∧ Disjoint (L z) (L w)

theorem maximalPack {u n : ℕ} (hu : 0 < u) (L : g.V → Finset A) (m : ℕ)
    (U : Set g.V) (claim : ∀ Y ⊆ U, n < χ g.G Y →
      ∃ v : Fin u → g.V, Set.range v ⊆ Y ∧ Single g L m v) :
    ∃ p : Blocks g u, Ready L m U ∅ 0 p ∧ χ g.G U ≤ u + χ g.G p.X + n := by
  classical
  let apart := fun (v w : Fin u → g.V) =>
    ∀ i j, v i ≠ w j ∧ ¬ g.G.Adj (v i) (w j)
  let : Std.Symm apart := ⟨fun v w h i j => ⟨(h j i).1.symm,fun e => (h j i).2 e.symm⟩⟩
  let M := {H : Set (Fin u → g.V) | H.Pairwise apart ∧
    ∀ v ∈ H, Set.range v ⊆ U ∧ Single g L m v}
  obtain ⟨H,good,maximal⟩ := (Set.toFinite M).exists_maximal
    (show M.Nonempty from ⟨∅,by simp [M]⟩)
  let Z := {x | ∃ v ∈ H, ∃ i, v i = x}
  let X := {x | x ∈ U ∧ x ∉ Z ∧ ∃ y ∈ Z, g.G.Adj x y}
  let Y := {x | x ∈ U ∧ x ∉ Z ∧ ∀ y ∈ Z, ¬ g.G.Adj x y}
  have residual : χ g.G Y ≤ n := by
    by_contra! hc
    obtain ⟨v,inc,sv⟩ := claim Y (fun _ h => h.1) hc
    have ins : insert v H ∈ M := by
      refine ⟨Set.pairwise_insert_of_symm.mpr ⟨good.1,?_⟩,?_⟩
      · intro w hw _ i j
        have h := inc (Set.mem_range_self i)
        have z : w j ∈ Z := ⟨w,hw,j,rfl⟩
        exact ⟨fun e => h.2.1 (e.symm ▸ z),h.2.2 _ z⟩
      · rintro w (rfl|hw)
        · exact ⟨fun _ h => (inc h).1,sv⟩
        · exact good.2 _ hw
    have hv := maximal ins (show H ⊆ insert v H from Set.subset_insert _ _)
    exact (inc (Set.mem_range_self ⟨0,hu⟩)).2.1 ⟨v,hv (Set.mem_insert _ _),_,rfl⟩
  have cost : χ g.G Z ≤ u := by
    let P := fun i => {x | ∃ v ∈ H, v i = x}
    have one (i : Fin u) : χ g.G (P i) ≤ 1 := by
      refine (chi_le _ _ _).mpr ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,?_⟩
      rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩ e
      exact ((good.1 hv hw (fun a => e.ne (congrFun a i)) i i).2 e).elim
    have inc : Z ⊆ {x | ∃ i ∈ Finset.univ, x ∈ P i} := by
      rintro _ ⟨v,hv,i,rfl⟩
      exact ⟨i,Finset.mem_univ _,v,hv,rfl⟩
    exact (chi_mono _ inc).trans ((chi_cover _ _ P 1 (fun i _ => one i)).trans (by simp))
  let pos : H × Fin u ↪ g.V := by
    refine ⟨fun z => z.1.val z.2,?_⟩
    rintro ⟨⟨v,hv⟩,i⟩ ⟨⟨w,hw⟩,j⟩ (e : v i = w j)
    have eq : v = w := by_contra fun ne => (good.1 hv hw ne i j).1 e
    subst w
    exact Prod.ext rfl ((good.2 v hv).2.1 e)
  let p : Blocks g u :=
    ⟨X,H,inferInstance,pos,fun z hx => hx.2.1 ⟨_,z.1.property,z.2,rfl⟩,
      fun i a b e => (good.1 a.property b.property
        (fun h => e.ne (congrFun h i)) i i).2 e, Set.ncard,
      fun _ _ h => Set.ncard_le_ncard h,Set.ncard_union_le,fun _ => le_rfl⟩
  have br : Bricks p L m (fun j => Set.range j.val) := by
    refine ⟨fun j i => ⟨i,rfl⟩,?_,?_,?_,fun j => (good.2 _ j.property).2.2⟩
    · rintro j _ hx ⟨i,rfl⟩
      exact hx.2.1 ⟨_,j.property,i,rfl⟩
    · rintro x hx j _ ⟨i,rfl⟩ e; exact ⟨i,e⟩
    · rintro j l ne _ ⟨i,rfl⟩ _ ⟨k,rfl⟩
      exact good.1 j.property l.property (fun e => ne (Subtype.ext e)) i k
  refine ⟨p,⟨⟨_,br,fun j => (good.2 _ j.property).1⟩,fun _ h => h.1,
    fun _ => rfl,?_,by simp⟩,?_⟩
  · rintro x ⟨_,_,_,⟨v,hv,i,rfl⟩,he⟩
    exact ⟨(⟨v,hv⟩ : H),i,he⟩
  · have inc : U ⊆ (Z ∪ X) ∪ Y := by
      intro x hx
      by_cases hz : x ∈ Z
      · exact Or.inl (Or.inl hz)
      by_cases hn : ∃ y ∈ Z, g.G.Adj x y
      · exact Or.inl (Or.inr ⟨hx,hz,hn⟩)
      exact Or.inr ⟨hx,hz,fun y hy e => hn ⟨y,hy,e⟩⟩
    exact (chi_mono _ inc).trans ((chi_union _ _ _).trans (Nat.add_le_add
      ((chi_union _ _ _).trans (Nat.add_le_add cost le_rfl)) residual))

 


def Claim7 (F : Graph → Prop) (h : ℕ) : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ t b m : ℕ, ∃ u n : ℕ, 0 < u ∧
    ∀ g, F g → ∀ {A : Type} (L : g.V → Finset A), (∀ x, (L x).card ≤ t) →
    (∀ x, (L x).Nonempty) → (∀ a, χ g.G {x | a ∈ L x} ≤ b) →
    ¬ Private g.G L d (h+1) → ∀ Y : Set g.V, n < χ g.G Y →
      ∃ v : Fin u → g.V, Set.range v ⊆ Y ∧ Single g L m v

theorem packingOfClaim7 {h : ℕ} (cl : Claim7 F h) : Packing F h := by
  intro d hd t b m g A L hg big width ne tr bad
  obtain ⟨u,n,hu,claim⟩ := cl d hd t b m
  refine ⟨u,Set.univ,⟨fun i => ⟨⟨i,Set.univ⟩,trivial,big i⟩,fun _ _ _ _ => trivial⟩,?_⟩
  intro l
  refine ⟨u+l+n,?_⟩
  intro x _ hx
  obtain ⟨p,hp,cost⟩ := maximalPack (n:=n) hu (L x.i) m x.U
    (fun Y _ => claim _ (hg _) _ (width _) (ne _) (tr _) (bad x.i) Y)
  refine (Zone.exceeds L m).mpr ⟨p,hp,?_⟩
  unfold Zone.size at hx
  omega

theorem fromClaim7 {h : ℕ} (a : Normal T k F β)
    (lemma6 : ∀ a (S : Shadow.RecordSystem T a), (∀ i, (S.g i).G.cliqueNum ≤ k) → Shadow.Conclusion S)
    (cl : Claim7 F h) : BlockSelection F h :=
  fromPacking a lemma6 (packingOfClaim7 cl)

end Layer
end GS
