import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Book
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Erasures
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Overlap

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS.Designation
open SimpleGraph Positions Records Overlap
open scoped Classical
noncomputable section
variable {g : Graph} {r h d n K c u v m B E K' T σ t : ℕ} {w : ℕ → ℕ}
    {p : Blocks g r} {L : Finset (Fin r)} {W : Set p.B} {U D : Set g.V}
    {F : Graph → Prop}

namespace Book

def active (W : Set p.B) (L : Finset (Fin r)) (x : g.V) := W ∩ good p L x

variable (a : Book p L h n K c u v m W U)

def accepts (b : p.B) (x : g.V) := ∀ i, Disjoint (a.tag i b) (a.H i x)

def reserve (C : Finset g.V) :=
  {b | ∃ x ∈ C, b ∈ active (p:=p) W L x ∧ a.accepts b x}

def many (x : g.V) (e : ℕ) :=
  ∀ S : Finset a.A, S.card ≤ n*(m*u+v) →
    K + n*e < p.ρ {b | b ∈ active (p:=p) W L x ∧ Disjoint (a.J b) S}

 

theorem secondWitness (C : Finset g.V) (z : g.V) (hz : z ∈ C) (e : ℕ)
    (many : a.many z e) {s : ℕ} (le : s ≤ n) (Y : Fin s → g.V) (j : Fin s)
    (y : Y j = z)
    (early : ∀ i < j, ∃ l, ∃ b ∈ W, Y i = a.value l b)
    (late : ∀ i > j, p.ρ (a.reserve C ∩ p.support (Y i)) ≤ e) :
    Nonempty (SecondRecord p Y j K) := by
  subst z
  have one (i : Fin s) : ∃ R : Finset a.A, R.card ≤ v ∧
      (i < j → ∀ b ∈ W, b ∈ p.support (Y i) → ¬ Disjoint (a.J b) R) := by
    by_cases hi : i < j
    · obtain ⟨l,b,hb,eq⟩ := early i hi
      refine ⟨a.tag l b,(Finset.card_le_card (a.tagSub _ _ hb)).trans (a.width b),?_⟩
      intro _ b' hb' hy dis
      rw [eq] at hy
      exact a.record l b hb b' hb' hy dis.symm
    · exact ⟨∅,by simp,fun h => (hi h).elim⟩
  choose hits bound ht using one
  let avoid := Finset.univ.biUnion (fun l => a.H l (Y j))
  have sz : avoid.card ≤ m*u := by
    simpa using RoundData.sizeUnion Finset.univ _ u (fun l => a.narrow l (Y j))
  refine ⟨⟨a.A,a.J,hits,avoid,active (p:=p) W L (Y j),a.reserve C,e,m*u,v,n,
    j.isLt.le.trans le,sz.trans (Nat.le_mul_of_pos_left (m*u) ((Nat.zero_lt_of_lt j.isLt).trans_le le)),
    fun i _ => bound i,?_,?_,fun i hi b hb => ht i hi b hb.1,late,fun S hS => lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right e le) K) (many S hS)⟩⟩
  · rintro b ⟨_,i,_,adj⟩
    exact ⟨i,adj⟩
  · intro b hb dis
    exact ⟨Y j,hz,hb,fun i => dis.mono (a.tagSub i b hb.1)
      (Finset.subset_biUnion_of_mem (fun l => a.H l (Y j)) (Finset.mem_univ i))⟩

structure Step (R : Record p h n K' B E D) (T : ℕ) where
  domain : D ⊆ U
  V : Set p.B
  Y : Set g.V
  sub : V ⊆ W
  sy : Y ⊆ R.Y
  clean : ∀ b ∈ V, b ∉ R.exceptional
  z : p.B → g.V
  pos : p.B → Fin r
  sees : ∀ b ∈ V, z b ∈ R.C ∧ pos b ∈ L ∧ g.G.Adj (z b) (p.pos (b,pos b))
  H : g.V → Finset R.A
  width : ∀ y, (H y).card ≤ u
  overlap : ∀ b ∈ V, ∀ y ∈ Y, Disjoint (R.R (z b)) (H y) →
    a.q.ν (p.support (z b) ∩ p.support y) ≤ c
  traces : ∀ x, p.κ {b | b ∈ V ∧ x ∈ R.R (z b)} Y ≤ T
  first : Bool
  accepts : first = true → ∀ b ∈ V, a.accepts b (z b)
  penalty : ℕ
  many : first = false → ∀ b ∈ V, a.many (z b) penalty
  low : first = false → ∀ y ∈ Y, p.ρ (a.reserve R.C ∩ p.support y) ≤ penalty

namespace Step
variable {a} {R : Record p h n K' B E D} (s : Step a R T)

theorem rows : s.Y ⊆ U := s.sy.trans (R.rows.trans (R.sub.trans s.domain))

theorem des (b : p.B) (hb : b ∈ s.V) : s.z b ∈ U :=
  s.domain (R.sub (R.adm.sub (s.sees _ hb).1))

def value : Fin (m+1) → p.B → g.V := Fin.lastCases s.z a.value

def label (b : p.B) : Fin (m+1) → Fin r × Bool :=
  Fin.lastCases (s.pos b,s.first) (a.label b)

theorem future {i : Fin m} {y : g.V}
    (later : y ∈ s.Y ∨ ∃ j > i.castSucc, ∃ b' ∈ s.V, y = s.value j b') :
    y ∈ U ∨ ∃ j > i, ∃ b' ∈ W, y = a.value j b' := by
  rcases later with hy|⟨j,lt,b,hb,rfl⟩
  · exact Or.inl (s.rows hy)
  induction j using Fin.lastCases with
  | last => exact Or.inl (by simpa [value] using s.des b hb)
  | cast j => exact Or.inr ⟨j,Fin.castSucc_lt_castSucc_iff.mp lt,b,s.sub hb,by simp [value]⟩

theorem second :
    ∀ i, ∀ b ∈ s.V, (s.label b i).2 = false → ∀ t, t ≤ n → ∀ Y : Fin t → g.V, ∀ j : Fin t,
    Y j = s.value i b → (∀ j' < j, ∃ i' < i, ∃ b' ∈ s.V, Y j' = s.value i' b') →
    (∀ j' > j, Y j' ∈ s.Y ∨ ∃ i' > i, ∃ b' ∈ s.V, Y j' = s.value i' b') →
    Nonempty (SecondRecord p Y j K) := by
  intro i b hb hi t le Y j val past later
  induction i using Fin.lastCases with
  | last =>
    simp only [value,label,Fin.lastCases_last] at val hi
    refine a.secondWitness R.C _ (s.sees _ hb).1 _ (s.many hi _ hb) le Y j val ?_ ?_
    · intro l hl
      obtain ⟨i,lt,b',h',eq⟩ := past _ hl
      induction i using Fin.lastCases with
      | last => exact lt.false.elim
      | cast i => exact ⟨i,b',s.sub h',by simpa [value] using eq⟩
    · intro l hl
      apply s.low hi
      rcases later l hl with hy|⟨i,lt,_⟩
      · exact hy
      · exact ((Fin.le_last i).not_gt lt).elim
  | cast i =>
    simp only [value,label,Fin.lastCases_castSucc] at val hi
    refine a.second i b (s.sub hb) hi t le Y j val ?_ (fun l hl => s.future (later l hl))
    intro l hl
    obtain ⟨i',lt,b',h',eq⟩ := past _ hl
    induction i' using Fin.lastCases with
    | last => exact ((Fin.le_last i.castSucc).not_gt lt).elim
    | cast i' => exact ⟨i',Fin.castSucc_lt_castSucc_iff.mp lt,b',s.sub h',by simpa [value] using eq⟩


def J (b : p.B) : Finset (a.A ⊕ R.A) :=
  (a.J b).map Function.Embedding.inl ∪ (R.I b ∪ R.R (s.z b)).map Function.Embedding.inr

def tag : Fin (m+1) → p.B → Finset (a.A ⊕ R.A) :=
  Fin.lastCases (fun b => (R.R (s.z b)).map Function.Embedding.inr)
    (fun i b => (a.tag i b).map Function.Embedding.inl)
def except : Fin (m+1) → g.V → Finset (a.A ⊕ R.A) :=
  Fin.lastCases (fun y => (s.H y).map Function.Embedding.inr)
    (fun i y => (a.H i y).map Function.Embedding.inl)

theorem trace (x) : p.κ {b | b ∈ s.V ∧ x ∈ s.J b} s.Y ≤ v+B+B+T := by
  cases x with
  | inl x =>
    apply le_trans _ (show p.κ {b | b ∈ W ∧ x ∈ a.J b} U ≤ v+B+B+T from
      (a.traces _).trans (by omega))
    apply p.kappa_mono _ s.rows
    intro b hb
    exact ⟨s.sub hb.1,by simpa [J] using hb.2⟩
  | inr x =>
    let V₁ := {b | x ∈ R.I b}
    let V₂ := {b | b ∈ s.V ∧ x ∈ R.R (s.z b)}
    have inc : {b | b ∈ s.V ∧ Sum.inr x ∈ s.J b} ⊆ V₁ ∪ V₂ := by
      intro b hb
      have h : x ∈ R.I b ∨ x ∈ R.R (s.z b) := by simpa [J] using hb.2
      exact h.imp_right (fun he => ⟨hb.1,he⟩)
    have tr : p.κ V₁ s.Y ≤ B :=
      (p.kappa_mono (Set.Subset.refl _) (s.rows.trans a.sub)).trans (R.traces _)
    refine (p.kappa_mono inc (Set.Subset.refl _)).trans ((p.kappa_subadd _ _ _).trans
      ((Nat.add_le_add tr (s.traces _)).trans (by omega)))

theorem oldsub (b) : (a.J b).map Function.Embedding.inl ⊆ s.J b :=
  Finset.subset_union_left

theorem newsub (b) : (R.I b).map Function.Embedding.inr ⊆ s.J b :=
  (Finset.map_subset_map.mpr Finset.subset_union_left).trans Finset.subset_union_right

def append : Book p L h n K c u (v+B+B+T) (m+1) s.V s.Y where
  q := a.q
  big := fun x hx => a.big x (s.rows hx)
  sub := s.rows.trans a.sub
  A := a.A ⊕ R.A
  J := s.J
  width := by
    intro b
    unfold J
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_map,Finset.card_map]
    apply (Nat.add_le_add (a.width b) ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (R.lengths.2 _) (R.lengths.1 _)))).trans
    omega
  names := fun b => (a.names b).map.mono (s.oldsub b)
  traces := s.trace
  label := s.label
  uses := by
    intro b hb i
    induction i using Fin.lastCases with
    | last => simpa [label] using (s.sees _ hb).2.1
    | cast i => simpa [label] using a.uses _ (s.sub hb) i
  value := s.value
  rows := by
    intro i b hb
    induction i using Fin.lastCases with
    | last => simpa [value] using a.sub (s.des _ hb)
    | cast i => simpa [value] using a.rows i _ (s.sub hb)
  touch := by
    intro i b hb
    induction i using Fin.lastCases with
    | last => simpa [label,value] using (s.sees _ hb).2.2
    | cast i => simpa [label,value] using a.touch i _ (s.sub hb)
  mass := by
    intro i b hb
    induction i using Fin.lastCases with
    | last => simpa [value] using a.big _ (s.des _ hb)
    | cast i => simpa [value] using a.mass i _ (s.sub hb)
  anti := by
    intro hh i j b hb b' hb'
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp only
      [value,Fin.lastCases_last,Fin.lastCases_castSucc]
    · exact R.adm.ind hh _ (s.sees _ hb).1 _ (s.sees _ hb').1
    · exact fun e => a.avoids hh _ _ (s.sub hb') _ (s.des _ hb) e.symm
    · exact a.avoids hh _ _ (s.sub hb) _ (s.des _ hb')
    · exact a.anti hh _ _ _ (s.sub hb) _ (s.sub hb')
  avoids := by
    intro hh i b hb y hy
    induction i using Fin.lastCases with
    | last =>
      simp only [value,Fin.lastCases_last]
      exact fun e => R.anti hh _ (s.sy hy) _ (s.sees _ hb).1 e.symm
    | cast i => simpa [value] using a.avoids hh i _ (s.sub hb) _ (s.rows hy)
  tag := s.tag
  H := s.except
  narrow := by
    intro i y
    induction i using Fin.lastCases with
    | last => simpa [except] using s.width y
    | cast i => simpa [except] using a.narrow i y
  tagSub := by
    intro i b hb
    induction i using Fin.lastCases with
    | last =>
      simp only [tag,Fin.lastCases_last]
      exact (Finset.map_subset_map.mpr Finset.subset_union_right).trans Finset.subset_union_right
    | cast i =>
      simp only [tag,Fin.lastCases_castSucc]
      exact (Finset.map_subset_map.mpr (a.tagSub i b (s.sub hb))).trans (s.oldsub b)
  record := by
    intro i b hb b' hb' hy dis
    induction i using Fin.lastCases with
    | last =>
      simp only [value,tag,Fin.lastCases_last] at hy dis
      apply R.meet _ (s.sees _ hb).1 _ hy (s.clean _ hb')
      exact (Finset.disjoint_map _).mp (dis.mono_right (s.newsub _)).symm
    | cast i =>
      simp only [value,tag,Fin.lastCases_castSucc] at hy dis
      apply a.record _ _ (s.sub hb) _ (s.sub hb') hy
      exact (Finset.disjoint_map _).mp (dis.mono_right (s.oldsub _))
  overlap := by
    intro i b hb y hy dis
    induction i using Fin.lastCases with
    | last =>
      simp only [value,tag,except,Fin.lastCases_last,Finset.disjoint_map] at dis ⊢
      exact s.overlap _ hb _ (hy.resolve_right fun ⟨i,h,_⟩ => (Fin.le_last i).not_gt h) dis
    | cast i =>
      simp only [value,tag,except,Fin.lastCases_castSucc,Finset.disjoint_map] at dis ⊢
      exact a.overlap _ _ (s.sub hb) _ (s.future hy) dis
  same := by
    intro i j ij b hb kind
    induction i using Fin.lastCases with
    | last => exact ((Fin.le_last j).not_gt ij).elim
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [value,tag,except,label,Fin.lastCases_castSucc,Fin.lastCases_last,
          Finset.disjoint_map] at kind ⊢
        exact s.accepts kind b hb i
      | cast j =>
        simp only [value,tag,except,label,Fin.lastCases_castSucc,Finset.disjoint_map] at kind ⊢
        exact a.same i j (Fin.castSucc_lt_castSucc_iff.mp ij) b (s.sub hb) kind
  second := s.second
end Step
end Book

theorem shrinkRows {k b : ℕ} (size : k+b < p.κ W U)
    (loss : χ g.G (U \ D) ≤ b) : k < p.κ W D := by
  by_contra! no
  have inc : U ⊆ D ∪ (U \ D) := fun x hx => (em (x ∈ D)).imp_right (fun h => ⟨hx,h⟩)
  exact size.not_ge ((p.kappa_mono (Set.Subset.refl _) inc).trans
    ((p.kappa_subadd_rows _ _ _).trans (Nat.add_le_add no
      ((p.kappa_rows _ _).trans ((chi_mono _ (by exact fun _ hx => hx.1)).trans loss)))))

theorem shrinkBlocks {k b : ℕ} {S : Set p.B} (size : k+b < p.κ W U)
    (loss : p.κ S U ≤ b) : k < p.κ (W \ S) U := by
  by_contra! no
  have inc : W ⊆ (W \ S) ∪ S := fun x hx => (em (x ∈ S)).symm.imp_left (fun h => ⟨hx,h⟩)
  exact size.not_ge ((p.kappa_mono inc (Set.Subset.refl _)).trans
    ((p.kappa_subadd _ _ _).trans (Nat.add_le_add no loss)))

theorem kappaZero (p : Blocks g r) {S : Set p.B} {U : Set g.V} {b : ℕ}
    (h : ∀ x ∈ U, p.ρ (S ∩ p.support x) ≤ b) : p.κ S U ≤ b := by
  apply (p.kappa_le _ _ _).mpr
  have empty : {x | x ∈ U ∧ b < p.ρ (S ∩ p.support x)} = ∅ :=
    Set.eq_empty_of_forall_notMem (fun _ hx => hx.2.not_ge (h _ hx.1))
  simp [Blocks.small,empty,chi_zero]

namespace Book

 

theorem dichotomy (a : Book p L h n K c u v m W U) (R : Record p h n K' B E D)
    {Y : Set g.V} (sub : Y ⊆ R.Y)
    (k e : ℕ) (ek : k+E ≤ e)
    (big : k+E+e+e < p.κ (W ∩ touched p L R.C) Y) :
    ∃ (V : Set p.B) (Z : Set g.V) (first : Bool), V ⊆ W ∧ Z ⊆ Y ∧
      k < p.κ V Z ∧ (∀ b ∈ V, b ∉ R.exceptional) ∧
      (∀ b ∈ V, ∃ z ∈ R.C, b ∈ good p L z ∧ (first = true → a.accepts b z)) ∧
      (first = false → ∀ y ∈ Z, p.ρ (a.reserve R.C ∩ p.support y) ≤ e) := by
  let S := W ∩ touched p L R.C
  let A := a.reserve R.C
  have err := kappaZero p (S:=R.exceptional) (U:=Y) (b:=E)
    (fun x hx => R.error x (sub hx))
  by_cases small : p.κ A Y ≤ e
  · let Z := {y | y ∈ Y ∧ p.ρ (A ∩ p.support y) ≤ e}
    have loss : χ g.G (Y \ Z) ≤ e := by
      refine (chi_mono _ ?_).trans ((p.kappa_le A Y e).mp small)
      exact fun _ h => ⟨h.1,lt_of_not_ge fun le => h.2 ⟨h.1,le⟩⟩
    have rem : k+E+e < p.κ (S \ A) Y := shrinkBlocks big small
    have num := shrinkRows (D:=Z) rem loss
    have zy : Z ⊆ Y := fun _ h => h.1
    have bnd := (p.kappa_mono (Set.Subset.refl _) zy).trans err
    refine ⟨(S \ A) \ R.exceptional,Z,false,fun _ h => h.1.1.1,zy,
      shrinkBlocks num bnd,fun _ h => h.2,?_,fun _ _ hy => hy.2⟩
    intro b hb
    obtain ⟨z,hz,good⟩ := hb.1.1.2
    exact ⟨z,hz,good,by simp⟩
  · have large : k+E < p.κ A Y := ek.trans_lt (lt_of_not_ge small)
    refine ⟨A \ R.exceptional,Y,true,?_,Set.Subset.refl _,shrinkBlocks large err,
      fun _ h => h.2,?_,by simp⟩
    · rintro b ⟨⟨z,_,hb,_⟩,_⟩
      exact hb.1
    · rintro b ⟨⟨z,hz,hb,ok⟩,_⟩
      exact ⟨z,hz,hb.2,fun _ => ok⟩

theorem step (a : Book p L h n K c (c*B) v m W U) (R : Record p h n K' B E D)
    (ctl : ControlledOverlap a.q U h n K' B E c)
    (dom : D ⊆ U) (k e : ℕ) (ek : k+E ≤ e)
    (many : ∀ x ∈ D, a.many x e)
    (big : k+E+e+e+c < p.κ (W ∩ touched p L R.C) R.Y)
    (traces : ∀ x, p.κ {b | b ∈ W ∧ ∃ z ∈ R.C, b ∈ good p L z ∧ x ∈ R.R z} R.Y ≤ T) :
    ∃ s : Step a R T, k < p.κ s.V s.Y := by
  obtain ⟨Y,sub,cost,H,hw,over⟩ := ctl D dom R
  obtain ⟨V,Z,flag,vw,zy,num,clean,touch,low⟩ := a.dichotomy R sub k e ek
    (shrinkRows big cost)
  have ne : V.Nonempty := Set.nonempty_iff_ne_empty.mpr fun empty =>
    num.not_ge ((p.kappa_rows _ _).trans (by simp [empty,chi_zero]))
  obtain ⟨b,hb⟩ := ne
  obtain ⟨x,_,⟨i,_⟩,_⟩ := touch b hb
  have one (b : p.B) : ∃ z i, b ∈ V → z ∈ R.C ∧ i ∈ L ∧
      g.G.Adj z (p.pos (b,i)) ∧ (flag = true → a.accepts b z) := by
    by_cases h : b ∈ V
    · obtain ⟨z,hz,⟨i,hi,e⟩,acc⟩ := touch b h
      exact ⟨z,i,fun _ => ⟨hz,hi,e,acc⟩⟩
    · exact ⟨x,i,fun hv => (h hv).elim⟩
  choose z pos info using one
  have sy := zy.trans sub
  refine ⟨⟨dom,V,Z,vw,sy,clean,z,pos,?_,H,hw,?_,?_,flag,?_,e,?_,low⟩,num⟩
  · intro b hb
    obtain ⟨hz,hi,e,_⟩ := info b hb
    exact ⟨hz,hi,e⟩
  · exact fun b hb y hy => over _ (info _ hb).1 _ (zy hy)
  · intro x
    refine (p.kappa_mono ?_ sy).trans (traces x)
    intro b hb
    obtain ⟨hz,hi,e,_⟩ := info b hb.1
    exact ⟨vw hb.1,z b,hz,⟨pos b,hi,e⟩,hb.2⟩
  · exact fun hf b hb => (info _ hb).2.2.2 hf
  · exact fun _ b hb => many _ (R.sub (R.adm.sub (info _ hb).1))

 
def start (q : Proxy p) (sub : U ⊆ p.X)
    (big : ∀ x ∈ U, K+n*c < q.ν (p.support x)) : Book p L h n K c u 1 0 W U where
  q := q
  sub := sub
  big := big
  A := p.B
  J := fun b => {b}
  width := by simp
  names := by simp
  traces := by
    intro b
    apply kappaZero
    intro y _
    refine (p.card _).trans ?_
    have inc : {x | x ∈ W ∧ b ∈ ({x} : Finset p.B)} ∩ p.support y ⊆ {b} :=
      fun _ hx => (Finset.mem_singleton.mp hx.1.2).symm
    exact (Set.ncard_le_ncard inc).trans (by simp)
  label := fun _ => Fin.elim0
  uses := fun _ _ i => Fin.elim0 i
  value := Fin.elim0
  rows := fun i => Fin.elim0 i
  touch := fun i => Fin.elim0 i
  mass := fun i => Fin.elim0 i
  anti := fun _ i => Fin.elim0 i
  avoids := fun _ i => Fin.elim0 i
  tag := Fin.elim0
  H := Fin.elim0
  narrow := fun i => Fin.elim0 i
  tagSub := fun i => Fin.elim0 i
  record := fun i => Fin.elim0 i
  overlap := fun i => Fin.elim0 i
  same := fun i => Fin.elim0 i
  second := fun i => Fin.elim0 i

end Book

structure Work (s : FailedC F d h r σ K w) (L : Finset (Fin r))
    (H : ∀ i, Set (s.g i).V → Prop) (t n K' B E c v m : ℕ) where
  i : ℕ
  W : Set (s.p i).B
  U : Set (s.g i).V
  a : Book (s.p i) L h n K c (c*B) v m W U
  ls : TwoLists (s.p i) W U (lost (s.p i) L) t
  dom : ∀ Z ⊆ U, H i Z
  ctl : ControlledOverlap a.q U h n K' B (E+B*B) c

variable {s : FailedC F d h r σ K w} {H : ∀ i, Set (s.g i).V → Prop}

def Large (s : FailedC F d h r σ K w) (L : Finset (Fin r))
    (H : ∀ i, Set (s.g i).V → Prop) (t n K' B E c v m : ℕ) :=
  ∀ j, ∃ z : Work s L H t n K' B E c v m, j < (s.p z.i).κ z.W z.U

 

theorem prepare (esc : GoodEscape s L t) (prod : Production s L t n K' B E H)
    (large : Large s L H t n K' B E c v m) (j : ℕ) :
    ∃ z : Work s L H t n K' B E c v m, ∃ D ⊆ z.U, (∀ x ∈ D, z.a.many x j) ∧
      ∃ R : Record (s.p z.i) h n K' B E D,
        j < (s.p z.i).κ (z.W ∩ touched (s.p z.i) L R.C) R.Y := by
  let v' := v + n*(m*(c*B)+v)
  obtain ⟨M,hm⟩ := esc v' (K+n*j)
  obtain ⟨N,hn⟩ := prod j
  obtain ⟨z,big⟩ := large (N+M)
  let p := s.p z.i
  obtain ⟨U,sub,high,thick⟩ := (p.kappa_large _ _ _).mp big
  let D := {x | x ∈ U ∧ z.a.many x j}
  have du : D ⊆ U := fun _ h => h.1
  have trace (a) : p.κ {b | b ∈ z.W ∧ a ∈ z.a.J b} U ≤ v' :=
    (p.kappa_mono (Set.Subset.refl _) sub).trans
      ((z.a.traces a).trans (Nat.le_add_right _ _))
  have loss : χ (s.g z.i).G (U \ D) ≤ M := by
    refine (chi_mono _ ?_).trans
      (hm z.i z.W U (sub.trans z.a.sub)
        (Positions.restrictLists z.ls (Set.Subset.refl _) sub)
        (fun x hx => (Nat.le_add_left M N).trans_lt (thick x hx)) z.a.J
        (fun b => (z.a.width b).trans (Nat.le_add_right _ _)) trace)
    intro x hx
    have fail : ¬ z.a.many x j := fun h => hx.2 ⟨hx.1,h⟩
    unfold Book.many at fail
    push Not at fail
    obtain ⟨S,sz,low⟩ := fail
    exact ⟨hx.1,S,sz.trans (Nat.le_add_left _ _),low⟩
  have tall : N+M < p.κ z.W U :=
    (p.kappa_large _ _ _).mpr ⟨U,Set.Subset.refl _,high,thick⟩
  have num := shrinkRows tall loss
  have dz := du.trans sub
  exact ⟨z,D,dz,fun _ hx => hx.2,hn z.i z.W D (dz.trans z.a.sub)
    (Positions.restrictLists z.ls (Set.Subset.refl _) dz) (z.dom D dz) num⟩

 


theorem advance (esc : GoodEscape s L t) (prod : Production s L t n K' B E H)
    (large : Large s L H t n K' B E c v m) :
    ∃ v', Large s L H t n K' B E c v' (m+1) := by
  choose z D sub many R num using prepare esc prod large
  obtain ⟨T,erased⟩ := eraseSequence (fun j => s.g (z j).i)
    (fun j => s.p (z j).i) (fun j => (z j).W) D L
    (fun j => s.reg (z j).i) (fun j => (sub j).trans (z j).a.sub) R num
  refine ⟨v+B+B+T,?_⟩
  intro k
  let e := k + (E+B*B)
  obtain ⟨j,late,R',gt,tr⟩ := erased (k+(E+B*B)+e+e+c)
  have past (x) (hx : x ∈ D j) : (z j).a.many x e := by
    intro S hs
    exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left n (show e ≤ j by omega)) _)
      (many j x hx S hs)
  obtain ⟨d,sz⟩ := (z j).a.step R' (z j).ctl (sub j) k e le_rfl past gt tr
  exact ⟨⟨(z j).i,d.V,d.Y,d.append,Positions.restrictLists (z j).ls d.sub d.rows,
    fun Z hz => (z j).dom Z (hz.trans d.rows),
    fun Z hz => (z j).ctl Z (hz.trans d.rows)⟩,sz⟩

 
theorem designate (esc : GoodEscape s L t) (prod : Production s L t n K' B E H)
    (ready : ∀ b, ∃ i W U q, U ⊆ (s.p i).X ∧ TwoLists (s.p i) W U (lost (s.p i) L) t ∧
      (∀ Z ⊆ U, H i Z) ∧ ControlledOverlap q U h n K' B (E+B*B) c ∧
      (∀ x ∈ U, K+n*c < q.ν ((s.p i).support x)) ∧ b < (s.p i).κ W U)
    (m : ℕ) : Books s L t n c (c*B) m := by
  have seq (j : ℕ) : ∃ v, Large s L H t n K' B E c v j := by
    induction j with
    | zero =>
      refine ⟨1,?_⟩
      intro b
      obtain ⟨i,W,U,q,sub,ls,dom,ctl,big,num⟩ := ready b
      exact ⟨⟨i,W,U,Book.start q sub big,ls,dom,ctl⟩,num⟩
    | succ j ih =>
      obtain ⟨_,large⟩ := ih
      exact advance esc prod large
  obtain ⟨v,large⟩ := seq m
  refine ⟨v,?_⟩
  intro b
  obtain ⟨z,big⟩ := large b
  exact ⟨z.i,z.W,z.U,z.ls,big,⟨z.a⟩⟩

end
end GS.Designation
