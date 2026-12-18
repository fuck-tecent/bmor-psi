import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Overlap

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS.Overlap
open Records SimpleGraph
open scoped Classical
noncomputable section
variable {g : Graph} {r h n K B E σ k d u m c a z t l Q : ℕ} {p : Blocks g r}
    {U X : Set g.V} {W : Set p.B} {i : Fin r} {w : ℕ → ℕ} {F : Graph → Prop}
    {I : Type} [Fintype I] {S : I → Set p.B} {T : Finset g.V} {Z : Finset p.B}

 


structure Selected (p : Blocks g r) (h n K B u : ℕ) (i : Fin r)
    (T : Finset g.V) (Z : Finset p.B) (S : I → Set p.B) where
  row : Fin u → I → g.V
  block : I → p.B
  blocks : ∀ j, block j ∈ S j
  adj : ∀ k j, g.G.Adj (row k j) (p.pos (block j,i))
  inj : ∀ k j l v, row k j = row l v → k = l ∧ j = v
  avoid : ∀ k j, row k j ∉ T
  inside : ∀ k j, row k j ∈ p.X
  anti : 2 ≤ h → ∀ k j l v, ¬ g.G.Adj (row k j) (row l v)
  antitop : 2 ≤ h → ∀ k j y, y ∈ T → ¬ g.G.Adj (row k j) y
  miss : ∀ k j b, b ∈ Z → b ∉ p.support (row k j)
  priv : ∀ k j (A : Finset g.V), ↑A ⊆ (↑T : Set g.V) ∪ Set.range (Function.uncurry row) →
    A.card ≤ n → K < p.ρ (p.kept (↑A) (row k j))
  few : ∀ v k, (Finset.univ.filter fun j => block v ∈ p.support (row k j)).card ≤ B

def reserveCost (c a b : ℕ) := c*(2^(a+c)*b)
def badCost (c a z n B : ℕ) := a + z*B + c*B + 2^(a+c)*n

 
def budget (c B n b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | u+1, a, z => max (c * badCost c a z n B)
    (budget c B n b u (a+c) (z + reserveCost c a b))

def Supply (p : Blocks g r) (h n K B u : ℕ) (w : ℕ → ℕ)
    (q : Proxy p) (X : Set g.V) (W : Set p.B) (i : Fin r) : Prop :=
  ∀ {I : Type} [Fintype I] (c a z Q : ℕ), Fintype.card I ≤ c →
    budget c B n (w K) u a z ≤ Q →
    ∀ (T : Finset g.V) (Z : Finset p.B), T.card ≤ a → Z.card ≤ z → ↑T ⊆ X → ↑Z ⊆ W →
    ∀ S : I → Set p.B, (∀ j, S j ⊆ W) → (∀ j, Q < q.ν (S j)) →
      Nonempty (Selected p h n K B u i T Z S)

section Pick

 

theorem countMeet {α β : Type} (D : Finset α) (J : α → Finset β)
    (sep : Separated J D) (A : Finset β) :
    (D.filter fun x => ¬ Disjoint (J x) A).card ≤ A.card := by
  let R := D.filter fun x => ¬ Disjoint (J x) A
  by_cases ne : Nonempty β
  · let := ne
    have pick (x) (hx : x ∈ R) := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hx).2
    choose! f hf hg using pick
    apply Finset.card_le_card_of_injOn f (fun x hx => hg x hx)
    intro x hx y hy eq
    by_contra hne
    have dis := sep _ (Finset.mem_filter.mp hx).1 _ (Finset.mem_filter.mp hy).1 hne
    exact Finset.disjoint_left.mp dis (hf _ hx) (eq.symm ▸ hf _ hy)
  · have empty : R = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      exact ne ⟨(Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hx).2).choose⟩
    exact (show R.card ≤ A.card by simp [empty])

 

def testsFor (n : ℕ) (D : Finset g.V) :=
  D.powerset.filter (fun A => A.card ≤ n)

theorem testCount (D : Finset g.V) (bound : D.card ≤ a+c) :
    (testsFor n D).card ≤ 2^(a+c) := by
  apply (Finset.card_filter_le _ _).trans
  rw [Finset.card_powerset]
  exact Nat.pow_le_pow_right (by decide) bound

variable (R : Record p h n K B E U)

 

theorem sampleRows (D : I → Finset g.V)
    (sep : ∀ j, Separated R.R (D j)) (sub : ∀ j, D j ⊆ R.C)
    (top : ↑T ⊆ R.domain) (ready : ∀ b ∈ Z, b ∉ R.exceptional)
    (ci : Fintype.card I ≤ c) (ta : T.card ≤ a) (zz : Z.card ≤ z)
    (big : ∀ j, c * badCost c a z n B < (D j).card) :
    ∃ f : I → g.V, (∀ j, f j ∈ D j) ∧ Function.Injective f ∧
      (∀ j, f j ∉ T) ∧ (∀ j b, b ∈ Z → b ∉ p.support (f j)) ∧
      (∀ j v, j ≠ v → Disjoint (R.R (f j)) (R.R (f v))) ∧
      ∀ j (A : Finset g.V), A ⊆ T ∪ (Finset.univ.erase j).image f → A.card ≤ n →
        K < p.ρ (p.support (f j) \ seen p A) := by
  let X := ∀ j, ↥(D j)
  let val := fun (f : X) j => (f j).val
  let others := fun (j : I) f => (Finset.univ.erase j).image (val f)
  let hit := fun j L => (D j).filter fun y => ¬ Disjoint (R.R y) L
  let test := fun A => R.C.filter fun y => p.ρ (p.support y \ seen p A) ≤ K
  let excl := fun j (f : X) =>
    ((T ∪ Z.biUnion (fun b => hit j (R.I b))) ∪
      (others j f).biUnion (fun y => hit j (R.R y))) ∪
      (testsFor n (T ∪ others j f)).biUnion test
  let bad := fun j f => Finset.univ.filter fun y : D j => y.val ∈ excl j f
  have stable (j) (f : X) (v : D j) : bad j (Function.update f j v) = bad j f := by
    have eq : others j (Function.update f j v) = others j f := by
      apply Finset.image_congr
      intro l hl
      simp only [val,Function.update_of_ne (Finset.mem_erase.mp hl).1]
    simp only [bad,excl,eq]
  have few (j) (f : X) : (bad j f).card ≤ badCost c a z n B := by
    have oc : (others j f).card ≤ c :=
      Finset.card_image_le.trans ((Finset.card_le_univ _).trans ci)
    have tc : (T ∪ others j f).card ≤ a+c :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add ta oc)
    have low (A) (hA : A ∈ testsFor n (T ∪ others j f)) : (test A).card ≤ n := by
      obtain ⟨ha,le⟩ := Finset.mem_filter.mp hA
      refine R.adm.test A ?_ le
      intro x hx
      rcases Finset.mem_union.mp ((Finset.mem_powerset.mp ha) hx) with y|y
      · exact top y
      obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp y
      exact R.adm.sub (sub l (f l).property)
    refine le_trans (Finset.card_le_card_of_injOn (t := excl j f) Subtype.val
      (fun _ hx => (Finset.mem_filter.mp hx).2) Subtype.val_injective.injOn) ?_
    unfold excl badCost
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add
        ((Finset.card_union_le _ _).trans (Nat.add_le_add ta ?_)) ?_)) ?_)
    · exact (Finset.card_biUnion_le_card_mul _ _ B (fun b _ =>
        (countMeet (D j) R.R (sep j) _).trans (R.lengths.2 b))).trans
        (Nat.mul_le_mul_right B zz)
    · exact (Finset.card_biUnion_le_card_mul _ _ B (fun y _ =>
        (countMeet (D j) R.R (sep j) _).trans (R.lengths.1 y))).trans
        (Nat.mul_le_mul_right B oc)
    · exact (Finset.card_biUnion_le_card_mul _ _ n low).trans
        (Nat.mul_le_mul_right n (testCount _ tc))
  obtain ⟨f,hf⟩ := sample (fun i => ↥(D i)) bad stable few
    (fun i => by simpa using lt_of_le_of_lt (Nat.mul_le_mul_right _ ci) (big i))
  have no (j) : val f j ∉ excl j f :=
    fun h => hf j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have dis (j v) (ne : j ≠ v) : Disjoint (R.R (val f j)) (R.R (val f v)) := by
    by_contra hn
    apply no j
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨val f v,Finset.mem_image.mpr
      ⟨v,Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩,rfl⟩,
      Finset.mem_filter.mpr ⟨(f j).property,hn⟩⟩
  refine ⟨val f,fun j => (f j).property,?_,?_,?_,dis,?_⟩
  · intro j v eq
    by_contra ne
    exact Finset.disjoint_left.mp (dis j v ne) ((R.owns _ _).mpr rfl)
      ((R.owns _ _).mpr eq)
  · exact fun j h => no j (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ h)))
  · intro j b hb h
    apply no j
    have nn := R.meet _ (sub _ (f j).property) b h (ready b hb)
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_filter.mpr ⟨(f j).property,
        fun d => nn d.symm⟩⟩)))
  · intro j A s l
    by_contra! low
    exact no j (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨A,
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr s,l⟩,
      Finset.mem_filter.mpr ⟨sub j (f j).property,low⟩⟩))
end Pick

 
def Termination (s : FailedC F d h r σ K w) (n B m : ℕ) : Prop :=
  ∃ t, ∀ j (q : Proxy (s.p j)) (X : Set (s.g j).V) (W : Set (s.p j).B) (i : Fin r),
    X ⊆ (s.p j).X → Witness q (fun u => (u+1)^(r*m)*w u) →
    Supply (s.p j) h n K B m w q X W i →
    t < χ (s.g j).G X → (∀ x ∈ X, t < q.ν (W ∩ (s.p j).slice i x)) → False

 

theorem reserve {b : ℕ} (reg : p.Regular σ w) (f : I → g.V)
    (ci : Fintype.card I ≤ c) (ta : T.card ≤ a)
    (loss : ∀ j, p.ρ (p.support (f j) \ W) ≤ b)
    (test : ∀ j (A : Finset g.V), A ⊆ T ∪ (Finset.univ.erase j).image f → A.card ≤ n →
        K+b < p.ρ (p.support (f j) \ seen p A)) :
    ∃ H : Finset p.B, ↑H ⊆ W ∧ H.card ≤ reserveCost c a (w K) ∧
      ∀ j (A : Finset g.V), A ⊆ T ∪ (Finset.univ.erase j).image f → A.card ≤ n →
        K < p.ρ (↑H ∩ (p.support (f j) \ seen p A)) := by
  let := p.fin
  let D := fun j => T ∪ (Finset.univ.erase j).image f
  let L := fun j => testsFor n (D j)
  have ll (j) : (L j).card ≤ 2^(a+c) := testCount _
    ((Finset.card_union_le _ _).trans
      (Nat.add_le_add ta (Finset.card_image_le.trans ((Finset.card_le_univ _).trans ci))))
  have one (j) (A : Finset g.V) (ha : A ∈ L j) :
      ∃ V : Finset p.B, ↑V ⊆ W ∩ (p.support (f j) \ seen p A) ∧ V.card ≤ w K ∧ K < p.ρ ↑V := by
    obtain ⟨sub,le⟩ := Finset.mem_filter.mp ha
    have gt := test j A (Finset.mem_powerset.mp sub) le
    have high : K < p.ρ (W ∩ (p.support (f j) \ seen p A)) := by
      by_contra! low
      refine gt.not_ge ((p.mono ?_).trans ((p.subadd _ _).trans (Nat.add_le_add low (loss j))))
      intro u hu
      exact (em (u ∈ W)).imp (fun h => ⟨h,hu⟩) (fun h => ⟨hu.1,h⟩)
    obtain ⟨V,hv,card,good⟩ := reg.2.2 _ _ high
    refine ⟨(Set.toFinite V).toFinset,?_⟩
    rw [Set.Finite.coe_toFinset,← Set.ncard_eq_toFinset_card]
    exact ⟨hv,card,good⟩
  choose! V inside bound ok using one
  let H := Finset.univ.biUnion fun j => (L j).biUnion (V j)
  refine ⟨H,?_,?_,?_⟩
  · intro u hu
    obtain ⟨j,_,h⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨A,ha,hv⟩ := Finset.mem_biUnion.mp h
    exact (inside j A ha hv).1
  · refine (Finset.card_biUnion_le_card_mul _ _ (2^(a+c) * w K) ?_).trans
      (Nat.mul_le_mul_right _ (by simpa using ci))
    intro j _
    exact (Finset.card_biUnion_le_card_mul _ _ _ (bound j)).trans
      (Nat.mul_le_mul_right _ (ll j))
  · intro j A sub le
    have ha : A ∈ L j := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub,le⟩
    refine (ok j A ha).trans_le (p.mono ?_)
    intro u hu
    exact ⟨Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨A,ha,hu⟩⟩,
      (inside j A ha hu).2⟩

theorem fewLists {A : Type} (J : I → Finset A) (D : Finset A)
    (dis : ∀ j v, j ≠ v → Disjoint (J j) (J v)) {P : I → Prop}
    (hit : ∀ j, P j → ¬ Disjoint D (J j)) :
    (Finset.univ.filter P).card ≤ D.card :=
  (Finset.card_le_card (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j,
    show ¬ Disjoint (J j) D from fun e => hit j (Finset.mem_filter.mp hj).2 e.symm⟩)).trans
    (countMeet Finset.univ J (fun j _ v _ => dis j v) D)

 


theorem prepend {f : I → g.V} {H : Finset p.B}
    (tail : Selected p h n K B u i (T ∪ Finset.univ.image f) (Z ∪ H)
      (fun j => S j ∩ p.slice i (f j)))
    (inj : Function.Injective f)
    (sub : ∀ j, f j ∈ p.X) (avoid : ∀ j, f j ∉ T)
    (ind : 2 ≤ h → ∀ j v, ¬ g.G.Adj (f j) (f v))
    (anti : 2 ≤ h → ∀ j y, y ∈ T → ¬ g.G.Adj (f j) y)
    (miss : ∀ j b, b ∈ Z → b ∉ p.support (f j))
    (priv : ∀ j (A : Finset g.V), A ⊆ T ∪ (Finset.univ.erase j).image f → A.card ≤ n →
        K < p.ρ (↑H ∩ (p.support (f j) \ seen p A)))
    (few : ∀ v, (Finset.univ.filter fun j => tail.block v ∈ p.support (f j)).card ≤ B) :
    Nonempty (Selected p h n K B (u+1) i T Z S) := by
  let r : Fin (u+1) → I → g.V := Fin.cons f tail.row
  have zero (j) : r 0 j = f j := rfl
  have succ (k : Fin u) (j) : r k.succ j = tail.row k j := rfl
  have ft (j) : f j ∈ T ∪ Finset.univ.image f :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_univ _))
  have up (A : Finset g.V) (sub : ↑A ⊆ (↑T : Set g.V) ∪ Set.range (Function.uncurry r)) :
      ↑A ⊆ (↑(T ∪ Finset.univ.image f) : Set g.V) ∪ Set.range (Function.uncurry tail.row) := by
    intro y hy
    rcases sub hy with h|⟨⟨k,j⟩,rfl⟩
    · exact Or.inl (Finset.mem_union_left _ h)
    cases k using Fin.cases with
    | zero => exact Or.inl (ft _)
    | succ k => exact Or.inr ⟨(k,j),rfl⟩
  refine ⟨⟨r,tail.block,fun j => (tail.blocks j).1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact Fin.forall_fin_succ.mpr ⟨fun j => (tail.blocks j).2,tail.adj⟩
  · intro k j l v eq
    cases k using Fin.cases <;> cases l using Fin.cases
    · exact ⟨rfl,inj eq⟩
    · rename_i l
      exact (tail.avoid l v (by rw [← succ,← eq,zero]; exact ft j)).elim
    · rename_i k
      exact (tail.avoid k j (by rw [← succ,eq,zero]; exact ft v)).elim
    · rename_i k l
      obtain ⟨rfl,rfl⟩ := tail.inj k j l v eq
      exact ⟨rfl,rfl⟩
  · exact Fin.forall_fin_succ.mpr ⟨avoid,fun k j h => tail.avoid k j (Finset.mem_union_left _ h)⟩
  · exact Fin.forall_fin_succ.mpr ⟨sub,tail.inside⟩
  · intro hh k j l v
    cases k using Fin.cases <;> cases l using Fin.cases
    · exact ind hh j v
    · exact fun e => tail.antitop hh _ v _ (ft j) e.symm
    · exact tail.antitop hh _ j _ (ft v)
    · exact tail.anti hh _ j _ v
  · intro hh
    exact Fin.forall_fin_succ.mpr ⟨anti hh,
      fun k j y hy => tail.antitop hh k j y (Finset.mem_union_left _ hy)⟩
  · exact Fin.forall_fin_succ.mpr ⟨miss,
      fun k j b hb => tail.miss k j b (Finset.mem_union_left _ hb)⟩
  · intro k j A ha le
    cases k using Fin.cases with
    | succ k => exact tail.priv k j A (up A ha) le
    | zero =>
      let M := T ∪ (Finset.univ.erase j).image f
      refine (priv j (A ∩ M) Finset.inter_subset_right
        ((Finset.card_le_card Finset.inter_subset_left).trans le)).trans_le (p.mono ?_)
      rintro b ⟨hb,hb',hn⟩
      refine ⟨hb',?_⟩
      intro y hy ne
      rcases ha hy with ht|⟨⟨l,v⟩,rfl⟩
      · exact fun seen => hn ⟨y,Finset.mem_inter.mpr ⟨hy,Finset.mem_union_left _ ht⟩,seen⟩
      cases l using Fin.cases with
      | zero =>
        have vj : v ≠ j := fun e => ne (congrArg f e)
        exact fun seen => hn ⟨f v,Finset.mem_inter.mpr ⟨hy,Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨v,Finset.mem_erase.mpr ⟨vj,Finset.mem_univ _⟩,rfl⟩)⟩,seen⟩
      | succ l => exact tail.miss l v b (Finset.mem_union_right _ hb)
  · exact fun v => Fin.forall_fin_succ.mpr ⟨few v,tail.few v⟩


variable {q q' : Proxy p}

theorem supplyZero : Supply p h n K B 0 w q X W i := by
  intro I _ c a z Q ci budget T Z ta zz sub inside S mem high
  let := p.fin
  have ok (j) : (S j).Nonempty :=
    (Set.ncard_pos (Set.toFinite _)).mp ((Nat.zero_lt_of_lt (high j)).trans_le ((q.dom _).trans (p.card _)))
  choose b hb using ok
  exact ⟨⟨fun k => Fin.elim0 k,b,hb,fun k => Fin.elim0 k,fun k => Fin.elim0 k,
    fun k => Fin.elim0 k,fun k => Fin.elim0 k,fun _ k => Fin.elim0 k,
    fun _ k => Fin.elim0 k,fun k => Fin.elim0 k,fun k => Fin.elim0 k,
    fun _ k => Fin.elim0 k⟩⟩

theorem Supply.restrict (old : Supply p h n K B u w q X W i)
    {X' : Set g.V} {W' : Set p.B} (xs : X' ⊆ X) (ws : W' ⊆ W)
    (dom : ∀ S, q'.ν S ≤ q.ν S) : Supply p h n K B u w q' X' W' i := by
  intro I _ c a z Q ci budget T Z ta zz sub inside S mem high
  exact old c a z Q ci budget T Z ta zz (sub.trans xs) (inside.trans ws)
    S (fun j => (mem j).trans ws) (fun j => (high j).trans_le (dom _))

theorem Supply.step {b : ℕ} (old : Supply p h n K B u w q X W i)
    (reg : p.Regular σ w) (sub : X ⊆ p.X) (loss : ∀ x ∈ X, p.ρ (p.support x \ W) ≤ b)
    (R : Record p h n (K+b) B E U) (us : U ⊆ X) :
    Supply p h n K B (u+1) w (next q R.C R.R i) R.Y (W \ R.exceptional) i := by
  intro I _ c a z Q ci budget T Z ta zz top inside S mem high
  rw [Overlap.budget,max_le_iff] at budget
  have one (j) := (options q R.C R.R i _ Q).mp (high j)
  choose D big sep good using one
  have top' : ↑T ⊆ R.domain := top.trans R.rows
  have subC (j) : D j ⊆ R.C := fun _ hx => (good j _ hx).1
  obtain ⟨f,hf,inj,av,miss,dis,test⟩ := sampleRows R D sep subC top'
    (fun b hb => (inside hb).2) ci ta zz (fun j => lt_of_le_of_lt budget.1 (big j))
  have fc (j) : f j ∈ R.C := subC j (hf j)
  have fx (j) : f j ∈ X := us (R.sub (R.adm.sub (fc j)))
  obtain ⟨H,hw,card,priv⟩ := reserve reg f ci ta (fun j => loss _ (fx j)) test
  have ts : ↑(T ∪ Finset.univ.image f) ⊆ X := by
    intro x hx
    rcases Finset.mem_union.mp hx with ht|ht
    · exact us (R.sub (top' ht))
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
    exact fx j
  have zs : ↑(Z ∪ H) ⊆ W := by
    intro b hb
    exact (Finset.mem_union.mp hb).elim (fun a => (inside a).1) (fun a => hw a)
  obtain ⟨tail⟩ := old c (a+c) (z + reserveCost c a (w K)) Q ci budget.2
    (T ∪ Finset.univ.image f) (Z ∪ H)
    ((Finset.card_union_le _ _).trans (Nat.add_le_add ta
      (Finset.card_image_le.trans (by simpa using ci))))
    ((Finset.card_union_le _ _).trans (Nat.add_le_add zz card)) ts zs
    (fun j => S j ∩ p.slice i (f j)) (fun j _ h => (mem j h.1).1)
    (fun j => (good j _ (hf j)).2)
  refine prepend tail inj (fun j => sub (fx j)) av
    (fun hh j v => R.adm.ind hh _ (fc j) _ (fc v))
    (fun hh j y hy e => R.anti hh _ (top hy) _ (fc j) e.symm) miss priv ?_
  intro v
  have outside := (mem v (tail.blocks v).1).2
  exact (fewLists (fun j => R.R (f j)) (R.I (tail.block v)) dis
    (fun j h => R.meet _ (fc j) _ h outside)).trans (R.lengths.2 _)


def Ended (p : Blocks g r) (h n K B m t : ℕ) (w : ℕ → ℕ) :=
  ∀ (q : Proxy p) (X : Set g.V) (W : Set p.B) (i : Fin r),
    X ⊆ p.X → Witness q (fun u => (u+1)^(r*m)*w u) →
    Supply p h n K B m w q X W i →
    t < χ g.G X → (∀ x ∈ X, t < q.ν (W ∩ p.slice i x)) → False

 


theorem countChain (reg : p.Regular σ w) (stop : Ended p h n K B m t w)
    (ch : Chain p h n (K+r*m*E) B E (t+r*m*E) l q X)
    (len : l ≤ r*m+1) (large : t+r*m*E < χ g.G X) :
    X ⊆ p.X ∧ Witness q (fun u => (u+1)^l*w u) ∧
    ∃ (W : Set p.B) (N : Fin r → ℕ), (∑ i, N i) = l ∧
      (∀ x ∈ X, p.ρ (p.support x \ W) ≤ l*E) ∧
      ∀ i, N i ≤ m ∧ Supply p h n K B (N i) w q X W i := by
  induction ch with
  | start X sub =>
    refine ⟨sub,?_,Set.univ,fun _ => 0,by simp,?_,fun _ => ⟨Nat.zero_le _,supplyZero⟩⟩
    · intro u S gt
      simpa only [pow_zero,one_mul,base] using reg.2.2 u S gt
    · intro x _
      exact (p.card _).trans (by simp)
  | @step l q X prev U us R i big ih =>
    have ys := R.rows.trans R.sub
    have lu : t+r*m*E < χ g.G U := large.trans_le (chi_mono _ ys)
    have ll : l ≤ r*m := by omega
    obtain ⟨sub,hw,W,N,sum,loss,all⟩ := ih (by omega) (lu.trans_le (chi_mono _ us))
    have low (x) (hx : x ∈ X) : p.ρ (p.support x \ W) ≤ r*m*E :=
      (loss x hx).trans (Nat.mul_le_mul_right E ll)
    have strict : N i < m := by
      by_contra! hge
      have eq : N i = m := le_antisymm (all i).1 hge
      have wit : Witness q (fun u => (u+1)^(r*m)*w u) := by
        intro u S gt
        obtain ⟨A,sub,small,v⟩ := hw u S gt
        exact ⟨A,sub,small.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) ll)),v⟩
      have sp : Supply p h n K B m w q U W i := by
        rw [← eq]
        exact Supply.restrict (all i).2 us Set.Subset.rfl (fun _ => le_rfl)
      apply stop q U W i (us.trans sub) wit sp (lt_of_le_of_lt (Nat.le_add_right _ _) lu)
      intro x hx
      by_contra! small
      refine (big x hx).not_ge ((q.mono ?_).trans ((q.add _ _).trans
        (Nat.add_le_add small ((q.dom _).trans (low x (us hx))))))
      intro b hb
      exact (em (b ∈ W)).imp (fun h => ⟨h,hb⟩) (fun h => ⟨⟨i,hb⟩,h⟩)
    refine ⟨ys.trans (us.trans sub),?_,W \ R.exceptional,
      fun j => N j + if i = j then 1 else 0,?_,?_,?_⟩
    · have wh := supportWitness q R.C R.R i hw
      simpa only [pow_succ',Nat.mul_assoc] using wh
    · simp [Finset.sum_add_distrib,sum]
    · intro x hx
      rw [Nat.succ_mul]
      refine (p.mono ?_).trans ((p.subadd _ _).trans
        (Nat.add_le_add (loss x (us (ys hx))) (R.error x hx)))
      rintro b ⟨hb,no⟩
      exact (em (b ∈ W)).elim (fun h => Or.inr ⟨by by_contra hn; exact no ⟨h,hn⟩,hb⟩)
        (fun h => Or.inl ⟨hb,h⟩)
    · intro j
      by_cases e : i = j
      · subst j
        simp only
        exact ⟨strict,Supply.step (all i).2 reg sub low R us⟩
      · simp only [ite_eq_right e,Nat.add_zero]
        exact ⟨(all j).1,Supply.restrict (all j).2 (ys.trans us) Set.sdiff_subset
          (score_dom q R.C R.R i)⟩

theorem stops {s : FailedC F d h r σ K w} (term : Termination s n B m) (E : ℕ) :
    Stops s n (K+r*m*E) B E := by
  obtain ⟨t,ht⟩ := term
  refine ⟨r*m+1,t+r*m*E,?_⟩
  intro j q X ch Y sub _
  by_contra! gt
  have ended : Ended (s.p j) h n K B m t w := ht j
  obtain ⟨_,_,W,N,eq,_,all⟩ :=
    countChain (s.reg j) ended ch le_rfl (gt.trans_le (chi_mono _ sub))
  have le : ∑ i, N i ≤ r*m := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (all i).1))
  omega


 

theorem lowTerm {s : FailedC F (d+1) 1 r σ K w}
    (clique : ∀ i, (s.g i).G.cliqueNum ≤ k) (n B : ℕ)
    (enough : (k+d).choose k ≤ n) : Termination s n B ((k+d).choose k) := by
  let m := (k+d).choose k
  let t := budget 1 B n (w K) m 0 0
  refine ⟨t,?_⟩
  intro j q X W i _ _ supply large high
  have ne : X.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
    intro e
    rw [e,chi_zero] at large
    omega)
  obtain ⟨x,hx⟩ := ne
  obtain ⟨z⟩ := supply (I := Unit) 1 0 0 t (by simp) le_rfl ∅ ∅
    (by simp) (by simp) (by simp) (by simp) (fun _ => W)
    (fun _ => Set.Subset.rfl) (fun _ => (high _ hx).trans_le (q.mono Set.inter_subset_left))
  let f := fun l => z.row l ()
  let S := Finset.univ.image f
  have inj : Function.Injective f := fun l v e => (z.inj l () v () e).1
  have count : S.card = m := by simp [S,Finset.card_image_of_injective _ inj,m]
  rcases ramsey (s.g j).G S k d count.ge with ⟨A,_,hc⟩|⟨A,sub,size,ind⟩
  · exact ((clique_iff _ _).mp (clique j)) A hc
  let e : A ≃ Fin (d+1) := Fintype.equivFinOfCardEq (by simpa using size)
  have one (v : Fin (d+1)) : ∃ l, f l = (e.symm v).val := by
    obtain ⟨l,_,eq⟩ := Finset.mem_image.mp (sub (e.symm v).property)
    exact ⟨l,eq⟩
  choose row eq using one
  apply s.fails j
  refine inducedStar (z.block ()) i (fun v => f (row v)) ?_
    (fun _ => z.inside _ _) (fun _ => z.adj _ _) ?_ ?_
  · intro v u he
    dsimp only at he
    rw [eq,eq] at he
    exact e.symm.injective (Subtype.ext he)
  · intro v u adj
    rw [eq,eq] at adj
    exact (s.g j).G.isIndepSet_iff.mp ind (e.symm v).property (e.symm u).property adj.ne adj
  · intro v
    have st : (↑S : Set (s.g j).V) ⊆ ↑(∅ : Finset (s.g j).V) ∪
        Set.range (Function.uncurry z.row) := by
      intro y hy
      obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hy
      exact Or.inr ⟨(l,()),rfl⟩
    refine (z.priv (row v) () S st (count.trans_le enough)).trans_le ((s.p j).mono ?_)
    rintro b ⟨hb,hn⟩
    refine ⟨hb,?_⟩
    rintro _ ⟨u,rfl⟩ ne
    exact hn _ (Finset.mem_image_of_mem f (Finset.mem_univ (row u))) ne

theorem lowStops {s : FailedC F (d+1) 1 r σ K w}
    (clique : ∀ i, (s.g i).G.cliqueNum ≤ k) (n B : ℕ)
    (enough : (k+d).choose k ≤ n) : Stops s n K B 0 := by
  simpa only [Nat.mul_zero,Nat.add_zero] using stops (lowTerm clique n B (s := s) enough) 0

end
end GS.Overlap
