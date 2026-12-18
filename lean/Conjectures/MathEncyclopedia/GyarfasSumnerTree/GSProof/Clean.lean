import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Records
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Vertex

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS
namespace Records
open SimpleGraph Layer Shadow Sampling
open scoped Classical
noncomputable section

variable {g : Graph} {r d h k σ K n a b : ℕ} {p : Blocks g r}
  {W : Set p.B} {U Y Q : Set g.V} {C : Finset g.V} {w : ℕ → ℕ}
  {F : Graph → Prop} {Z : Type} {T : SimpleGraph Z} {β : ℕ → ℕ}

abbrev shoots (d h : ℕ) := EndPt d h × Fin d

def places (d h : ℕ) := Nat.card (Addr d h) + Nat.card (shoots d h)

def Need (d h n : ℕ) := Nat.card (shoots d h)*n + Nat.card (Addr d h)

def subcover (g : Graph) (Q Y : Set g.V) (sep : Disjoint Q Y)
    (ind : ∀ x ∈ Q, ∀ y ∈ Q, ¬ g.G.Adj x y) : Blocks g 1 :=
  ⟨Y,Q,inferInstance,
    ⟨fun z => z.1.val, fun _ _ e => Prod.ext (Subtype.ext e) (Subsingleton.elim _ _)⟩,
    fun z => Set.disjoint_left.mp sep z.1.property,
    fun _ x y => ind x x.property y y.property, Set.ncard,
    fun _ _ h => Set.ncard_le_ncard h, Set.ncard_union_le, fun _ => le_rfl⟩

theorem raiseTree (hr : 0 < r) (hn : places d (h+1) ≤ n)
    (adm : Admissible p (h+2) n K U C) (sub : U ⊆ p.X)
    (cq : Q ⊆ ↑C) (cy : Y ⊆ U)
    (sep : Disjoint Q Y) (ind : ∀ x ∈ Q, ∀ y ∈ Q, ¬ g.G.Adj x y)
    (res : (subcover g Q Y sep ind).Result d (h+1) (Need d (h+1) n)) :
    p.Result d (h+2) K := by
  let := Fintype.ofFinite (Addr d (h+1))
  let := Fintype.ofFinite (shoots d (h+1))
  let m := Fintype.card (shoots d (h+1))
  let e : shoots d (h+1) ≃ Fin m := Fintype.equivFin _
  let q := subcover g Q Y sep ind
  obtain ⟨i,f,inside,priv⟩ := res
  let A := Finset.univ.image f
  have mem : ↑A ⊆ U := by
    intro x hx
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
    rcases inside u with hu|⟨b,hb⟩
    · exact cy hu
    rw [hb]
    exact adm.sub (cq b.property)
  have card : A.card ≤ Nat.card (Addr d (h+1)) := by
    simpa [A,Nat.card_eq_fintype_card] using (Finset.card_image_le (f:=f) (s:=Finset.univ))
  have count : A.card + m ≤ n := by
    unfold places at hn
    rw [Nat.card_eq_fintype_card (α := shoots d (h+1))] at hn
    exact (Nat.add_le_add_right card _).trans hn
  let keep (x : EndPt d (h+1)) := q.kept (Set.range f ∩ q.X) (f x.val)
  let B (x : EndPt d (h+1)) := Subtype.val '' (keep x : Set Q)
  let := Fintype.ofFinite g.V
  let P (j : Fin m) := (B (e.symm j).1).toFinset \ A
  have inc (j) : P j ⊆ C := by
    intro y hy
    obtain ⟨z,_,rfl⟩ := Set.mem_toFinset.mp (Finset.mem_sdiff.mp hy).1
    exact cq z.property
  have big (j) : m*n < (P j).card := by
    have gt := (priv (e.symm j).1.val (e.symm j).1.property).2
    have eq : (B (e.symm j).1).toFinset.card = (keep (e.symm j).1).ncard := by
      have tmp : (B (e.symm j).1).ncard = (keep (e.symm j).1).ncard :=
        Set.ncard_image_of_injective _ Subtype.val_injective
      rw [← Set.ncard_eq_toFinset_card']; exact tmp
    have lower : Need d (h+1) n < (B (e.symm j).1).toFinset.card := by rw [eq]; exact gt
    unfold Need at lower
    rw [Nat.card_eq_fintype_card (α := shoots d (h+1))] at lower
    refine lt_of_lt_of_le ?_ (Finset.le_card_sdiff _ _)
    unfold m
    omega
  obtain ⟨y,hy,inj,avoid⟩ := adm.samplePrivate P inc A mem count big
  have atQ (j) : y j ∈ Q := by
      obtain ⟨z,_,eq⟩ := Set.mem_toFinset.mp (Finset.mem_sdiff.mp (hy j)).1
      exact eq ▸ z.property
  have outside (u) (z : shoots d (h+1)) : f u ≠ y (e z) :=
    fun eq => (Finset.mem_sdiff.mp (hy (e z))).2 (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,eq⟩)
  have attach (u) (z : shoots d (h+1)) : g.G.Adj (f u) (y (e z)) ↔ u = z.1.val := by
    obtain ⟨b,hb,eq⟩ := Set.mem_toFinset.mp (Finset.mem_sdiff.mp (hy (e z))).1
    rw [e.symm_apply_apply] at hb
    rw [← eq]
    constructor
    · intro edge
      rcases inside u with hu|⟨v,hv⟩
      · by_contra ne
        exact hb.2 _ ⟨⟨u,rfl⟩,hu⟩ (f.injective.ne ne) ⟨0,edge⟩
      rw [hv] at edge
      exact (ind _ v.property _ b.property edge).elim
    · rintro rfl
      obtain ⟨_,edge⟩ := hb.1
      exact edge
  obtain ⟨f',old,new⟩ := graft f (fun z => y (e z)) (inj.comp e.injective)
    outside attach (fun _ _ => ind _ (atQ _) _ (atQ _))
  have all (u) : f' u ∈ p.X := by
    apply sub
    rcases split u with ⟨x,rfl⟩|⟨z,rfl⟩
    · rw [old]
      exact mem (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)
    rw [new]
    exact adm.sub (inc _ (hy _))
  refine ⟨⟨0,hr⟩,f',fun u => Or.inl (all u),?_⟩
  intro u hu
  obtain ⟨z,hz⟩ := exact_depth (d:=d) (h:=h+1) ⟨u,hu⟩
  change u = child z at hz
  refine ⟨all u,?_⟩
  rw [hz,new]
  refine lt_of_lt_of_le (avoid (e z)) (p.mono ?_)
  rintro b ⟨hb,miss⟩
  refine ⟨hb,?_⟩
  rintro _ ⟨⟨v,rfl⟩,_⟩ ne mem'
  apply miss
  refine ⟨f' v,?_,mem'⟩
  rcases split v with ⟨x,rfl⟩|⟨t,rfl⟩
  · rw [old]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)
  rw [new] at ne ⊢
  exact Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨e t,Finset.mem_erase.mpr ⟨fun h => ne (congrArg y h),Finset.mem_univ _⟩,rfl⟩)


theorem regSub (sep : Disjoint Q Y) (ind : ∀ x ∈ Q, ∀ y ∈ Q, ¬ g.G.Adj x y)
    (cost : ∀ x ∈ Y, χ g.G (shadow g.G Q Y x) ≤ b) :
    (subcover g Q Y sep ind).Regular b (fun t => t+1) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    refine le_trans (chi_mono _ ?_) (cost x hx)
    rintro y ⟨hy,v,⟨_,hxv⟩,⟨_,hyv⟩⟩
    exact ⟨hy,v.val,⟨v.property,hxv⟩,hyv⟩
  · intro D i
    refine le_trans (chi_mono _ (U := ∅) ?_) ((chi_zero _).le.trans (Nat.zero_le _))
    rintro x ⟨⟨hx,v,hv,⟨_,e⟩⟩,hn⟩
    exact (hn ⟨hx,v,hv,e⟩).elim
  · intro t D gt
    obtain ⟨V,hv,sz⟩ := Set.exists_subset_card_eq (s:=D) (show t+1 ≤ D.ncard from gt)
    exact ⟨V,hv,sz.le,by change t < V.ncard; omega⟩

theorem finishClean (norm : Normal T k F β) (cover : Cover F (h+1))
    (hd : 2 ≤ d) (hr : 0 < r) (hn : places d (h+1) ≤ n) (b : ℕ) :
    ∃ l, ∀ g, F g → ∀ p : Blocks g r, ¬ p.Result d (h+2) K →
    ∀ U ⊆ p.X, ∀ C, Admissible p (h+2) n K U C →
    ∀ Q ⊆ (↑C : Set g.V), ∀ Y ⊆ U, Disjoint Q Y → l < χ g.G Y →
      (∀ x ∈ Y, ∃ v ∈ Q, g.G.Adj x v) →
      (∀ x ∈ Y, χ g.G (shadow g.G Q Y x) ≤ b) → False := by
  obtain ⟨l,tree⟩ := cover d hd 1 (by decide) b (Need d (h+1) n) (fun t => t+1)
  refine ⟨l+β l,?_⟩
  intro g hg p fail U sub C adm Q cq Y cy sep big touch low
  let V := {x | x ∈ Y ∧ l < (Q ∩ g.G.neighborSet x).ncard}
  have vsub : V ⊆ Y := fun _ h => h.1
  have high : l < χ g.G V := by
    have inc : Y ⊆ V ∪ {x | x ∉ Q ∧ 1 ≤ (Q ∩ g.G.neighborSet x).ncard ∧
        (Q ∩ g.G.neighborSet x).ncard ≤ l} := by
      intro x hx
      rcases lt_or_ge l (Q ∩ g.G.neighborSet x).ncard with lt|le
      · exact Or.inl ⟨hx,lt⟩
      obtain ⟨v,hv,e⟩ := touch _ hx
      exact Or.inr ⟨Set.disjoint_left.mp sep.symm hx,(Set.ncard_pos (Set.toFinite _)).mpr ⟨v,hv,e⟩,le⟩
    exact Nat.lt_of_add_lt_add_right (big.trans_le ((chi_mono _ inc).trans
      ((chi_union _ _ _).trans (Nat.add_le_add le_rfl (norm.sparse _ hg Q l)))))
  have ind : ∀ x ∈ Q, ∀ y ∈ Q, ¬ g.G.Adj x y :=
    fun _ hx _ hy => adm.ind (by omega) _ (cq hx) _ (cq hy)
  have sep' := sep.mono_right vsub
  apply fail
  apply raiseTree hr hn adm sub cq (vsub.trans cy) sep' ind
  refine tree g hg _ (regSub sep' ind ?_) high ?_
  · intro x hx
    refine le_trans (chi_mono _ ?_) (low _ (vsub hx))
    exact fun _ h => ⟨vsub h.1,h.2⟩
  intro x hx
  let q := subcover g Q V sep' ind
  apply lt_of_lt_of_le hx.2
  refine le_trans (Set.ncard_le_ncard (t := Subtype.val '' (q.support x : Set Q)) ?_)
    Set.ncard_image_le
  rintro y ⟨hy,e⟩
  exact ⟨⟨y,hy⟩,⟨0,e⟩,rfl⟩

def kPair (p : Blocks g r) (W : Set p.B) (adm : Admissible p (h+2) n K U C) :
    Pair g.G where
  C := C
  D := U ∩ near (h+2) g C
  mu Q D := p.κ W (hit g.G Q D)
  empty _ := Nat.eq_zero_of_le_zero ((p.kappa_rows _ _).trans (by simp [hit,chi_zero]))
  empty' _ := Nat.eq_zero_of_le_zero ((p.kappa_rows _ _).trans (by simp [hit,chi_zero]))
  mono hq hd := by
    refine p.kappa_mono (Set.Subset.refl _) ?_
    rintro x ⟨hx,y,hy,e⟩
    exact ⟨hd hx,y,hq hy,e⟩
  sub Q A B := by
    refine le_trans (p.kappa_mono (Set.Subset.refl _) ?_) (p.kappa_subadd_rows _ _ _)
    rintro x ⟨hx,e⟩
    exact hx.imp (fun h => ⟨h,e⟩) (fun h => ⟨h,e⟩)
  sub' A B D := by
    refine le_trans (p.kappa_mono (Set.Subset.refl _) ?_) (p.kappa_subadd_rows _ _ _)
    rintro x ⟨hx,y,hy,e⟩
    exact hy.imp (fun h => ⟨hx,y,h,e⟩) (fun h => ⟨hx,y,h,e⟩)
  sep := by
    apply Set.disjoint_left.mpr
    rintro x hx ⟨_,_,y,hy,e⟩
    exact adm.ind (by omega) _ hx _ hy e
  indep := g.G.isIndepSet_iff.mpr (fun _ hx _ hy _ => adm.ind (by omega) _ hx _ hy)

def cleanWorld (norm : Normal T k F β) (hg : F g) (p : Blocks g r)
    (W : Set p.B) (U : Set g.V) (h n K : ℕ) : World g.G (β 1+1) where
  ok q := ∃ V ⊆ U, ∃ C, Admissible p (h+2) n K V C ∧ q.C ⊆ ↑C ∧ q.D ⊆ V ∧
    ∀ Q D, q.mu Q D = p.κ W (hit g.G Q D)
  trim := by
    rintro q ⟨V,sv,C,adm,hc,hd,hm⟩ Q D hq hz
    exact ⟨V,sv,C,adm,hq.trans hc,hz.trans hd,hm⟩
  point := by
    rintro q ⟨V,sv,C,adm,hc,hd,hm⟩ x hx
    rw [hm]
    refine le_trans ((p.kappa_rows _ _).trans (chi_mono _ ?_))
      ((chi_le _ _ _).mpr (localFromM norm _ hg x) |>.trans (Nat.le_succ _))
    rintro y ⟨⟨_,_,rfl,e⟩,_⟩
    exact e.symm
  cost := by
    rintro q ⟨V,sv,C,adm,hc,hd,hm⟩ D
    rw [hm]
    refine le_trans ((p.kappa_rows _ _).trans (chi_mono _ ?_)) (costFar norm hg D)
    exact fun _ h => h.1.1.2

theorem makePair (norm : Normal T k F β) (hg : F g) (p : Blocks g r)
    (W : Set p.B) (U : Set g.V) (h n K l t : ℕ)
    (no : ∀ V ⊆ U, t < p.κ W V → ¬ Clean p (h+2) n K V l)
    (big : max t l < p.κ W U) :
    ∃ q, (cleanWorld norm hg p W U h n K).ok q ∧ l < q.total ∧ q.C ⊆ U ∧ q.D ⊆ U := by
  obtain ⟨V,sv,gt,high⟩ := (p.kappa_large _ _ _).mp big
  have bad := no V sv ((p.kappa_large _ _ _).mpr
    ⟨V,Set.Subset.refl _,(le_max_left _ _).trans_lt gt,
      fun x hx => (le_max_left _ _).trans_lt (high x hx)⟩)
  unfold Clean at bad
  push Not at bad
  obtain ⟨Y,sy,C,adm,rich⟩ := bad
  refine ⟨kPair p W adm,⟨Y,sy.trans sv,C,adm,Set.Subset.refl _,Set.inter_subset_left,
    fun _ _ => rfl⟩,?_,adm.sub.trans (sy.trans sv),fun _ hx => sv (sy hx.1)⟩
  apply (p.kappa_large _ _ _).mpr
  refine ⟨_,?_,rich,fun x hx => (le_max_right _ _).trans_lt (high x (sy hx.1))⟩
  rintro x ⟨hy,a,y,hy',e⟩
  exact ⟨⟨hy,a,y,hy',e⟩,y,hy',e⟩

 

theorem claim12 (norm : Normal T k F β)
    (lemma6 : ∀ a (R : Shadow.RecordSystem T a), (∀ i, (R.g i).G.cliqueNum ≤ k) → Shadow.Conclusion R)
    (s : FailedC F d (h+2) r σ K w) (hd : 2 ≤ d) (hr : 0 < r) (cover : Cover F (h+1))
    (hn : places d (h+1) ≤ n)
    (P : ∀ i, Set (s.p i).B → Set (s.g i).V → Prop)
    (closed : ∀ i W U, P i W U → ∀ V ⊆ U, P i W V)
    (large : ∀ j, ∃ i W U, U ⊆ (s.p i).X ∧ P i W U ∧ j < (s.p i).κ W U) :
    ∃ a, ∀ j, ∃ i W U, U ⊆ (s.p i).X ∧ P i W U ∧ j < (s.p i).κ W U ∧
      Clean (s.p i) (h+2) n K U a := by
  by_contra! bad
  choose t ht using bad
  let I := {x : Positions.Rep.Input s // x.U ⊆ (s.p x.i).X ∧ P x.i x.W x.U}
  let v := fun x : I => cleanWorld norm (s.member x.val.i) (s.p x.val.i) x.val.W x.val.U h n K
  have give : ∀ l, ∃ x : I, ∃ q, (v x).ok q ∧ l < q.total := by
    intro l
    obtain ⟨i,W,U,sub,hp,big⟩ := large (max (t l) l)
    obtain ⟨q,ok,gt,_⟩ := makePair norm (s.member i) (s.p i) W U h n K l (t l)
      (fun V sv => ht l i W V (sv.trans sub) (closed _ _ _ hp _ sv)) big
    exact ⟨⟨⟨i,W,U⟩,sub,hp⟩,q,ok,gt⟩
  have ex : ∃ R : Shadow.RecordSystem T (β 1+1), (∀ i, (R.g i).G.cliqueNum ≤ k) ∧
      ¬ Shadow.Conclusion R := by
    refine ⟨⟨I,fun x => s.g x.val.i,fun _ => norm.free _ (s.member _),v,give,?_⟩,
      fun _ => norm.clique _ (s.member _),?_⟩
    · intro b m
      refine ⟨max (t m) m + b*(β 1+1),?_⟩
      rintro x q ⟨V,sv,C,adm,hc,hd,hm⟩ big B hb
      let G := (s.g x.val.i).G
      let p := s.p x.val.i
      let W := x.val.W
      let Y := {y | y ∈ hit G q.C q.D ∧ Far G B y}
      have sy : Y ⊆ x.val.U := fun _ hy => sv (hd hy.1.1)
      have gt : max (t m) m < p.κ W Y := by
        let H := {y | ¬ Far G B y}
        have inc : hit G q.C q.D ⊆ Y ∪ H := fun y hy =>
          (em (Far G B y)).imp_left (fun h => ⟨hy,h⟩)
        have cost : p.κ W H ≤ b*(β 1+1) :=
          ((p.kappa_rows _ _).trans (chi_mono _ (Set.sep_subset _ _))).trans
            ((costFar norm (s.member x.val.i) B).trans (Nat.mul_le_mul_right _ hb))
        have bound : q.total ≤ p.κ W Y + b*(β 1+1) := by
          unfold Pair.total
          rw [hm]
          exact (p.kappa_mono (Set.Subset.refl W) inc).trans
            ((p.kappa_subadd_rows _ _ _).trans (Nat.add_le_add le_rfl cost))
        exact Nat.lt_of_add_lt_add_right (big.trans_le bound)
      obtain ⟨q',⟨V',sv',C',adm',hc',hd',hm'⟩,rich,sC,sD⟩ :=
        makePair norm (s.member x.val.i) p W Y h n K m (t m)
          (fun Z' sz => ht m x.val.i W Z' (sz.trans (sy.trans x.property.1))
            (closed _ _ _ x.property.2 _ (sz.trans sy))) gt
      refine ⟨q',⟨V',sv'.trans sy,C',adm',hc',hd',hm'⟩,rich,fun _ e => (sD e).1.1,?_,?_⟩
      · exact fun _ e => ⟨fun hy => Set.disjoint_left.mp q.sep hy (sC e).1.1,(sC e).2⟩
      intro D inc
      rw [hm,hm']
      exact p.kappa_mono (Set.Subset.refl _) (fun _ h => ⟨h.1,(sD (inc h.1)).1.2⟩)
    · rintro ⟨b,low⟩
      obtain ⟨l,finish⟩ := finishClean (K:=K) norm cover hd hr hn b
      obtain ⟨x,q,⟨V,sv,C,adm,hc,hd',hm⟩,rich,light⟩ := low (max l b)
      unfold Pair.total at rich
      rw [hm] at rich
      obtain ⟨Y,sy,gt,high⟩ := ((s.p x.val.i).kappa_large _ _ _).mp rich
      refine finish _ (s.member x.val.i) _ (s.fails _) V (sv.trans x.property.1) C adm q.C hc Y
        (fun _ hy => hd' (sy hy).1) (q.sep.mono_right (fun _ hy => (sy hy).1))
        ((le_max_left _ _).trans_lt gt) (fun _ hy => (sy hy).2) ?_
      intro y hy
      have bound := light y (sy hy).1
      unfold Pair.value at bound
      rw [hm] at bound
      refine le_trans (chi_mono _ ?_) (((s.p x.val.i).kappa_le _ _ _).mp bound)
      exact fun z hz => ⟨⟨(sy hz.1).1,hz.2⟩,(le_max_right _ _).trans_lt (high _ hz.1)⟩
  obtain ⟨R,cl,no⟩ := ex
  exact no (lemma6 _ R cl)
end
end Records
end GS
