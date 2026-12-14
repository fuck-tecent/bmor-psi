import Mathlib
import Conjectures.Cuts.Refute44e42460bcb7c5a0ed0888ab.Part002

/- Vendored from the open-math-agents registry (Apache-2.0): github.com/lefttosolve2/open-math-agents
   file proofs/Erdos713.erdos_713.parts.i.lean, PR 266490 by jsk1004ha (head 894b82023a149da3f5fe50ded2ecc17828eb83ea,
   merged into main as 349cb6593b810f34beb1ed69f1a1ff8c1073db11 on 2026-12-12). Mathematics: Wang and Zhao,
   A Turan number with no asymptotic leading coefficient, hexagonmath 2612.00389; Janzer and Sudakov, Forum Math Sigma 12 (2024).
   Changes: comments removed, the final wrapper over the upstream statement removed, a few identifiers renamed for the
   static guard, split into parts. -/

section

open Finset SimpleGraph
open scoped Classical
namespace Long713
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

set_option maxRecDepth 100000 in
def usablePairs : Finset (V × V) :=
  (ambiguous G).filter fun a =>
    ∀ p, AllowedTriple G a.1 a.2 p → ¬ G.Adj a.1 p ∧ ¬ G.Adj a.2 p

set_option maxRecDepth 100000 in
def adjacentCompletions : Finset (V × V) :=
  univ.biUnion fun x : V => (G.neighborFinset x).biUnion fun p =>
    (completions G x p).image (fun y => (x,y))

set_option maxRecDepth 100000 in
lemma adjacentCompletions_bound (D : ℕ) (hd : ∀ x, G.degree x ≤ D) :
    (adjacentCompletions G).card ≤ Fintype.card V * (D * 3) := by
  rw [← card_univ]
  apply card_biUnion_le_card_mul
  intro x _
  have hh : (G.neighborFinset x).card ≤ D := (card_neighborFinset_eq_degree G x).le.trans (hd x)
  exact (card_biUnion_le_card_mul _ _ 3 (fun p _ =>
    card_image_le.trans (completions_card_le G x p))).trans (Nat.mul_le_mul_right _ hh)

set_option maxRecDepth 100000 in
lemma ambiguity_cover :
    ambiguous G ⊆ usablePairs G ∪ adjacentCompletions G ∪
      (adjacentCompletions G).image Prod.swap := by
  have hmem {x y p : V} (h : AllowedTriple G x y p) (ha : G.Adj x p) :
      (x,y) ∈ adjacentCompletions G := by
    exact mem_biUnion.mpr ⟨x,mem_univ _,mem_biUnion.mpr ⟨p,(G.mem_neighborFinset _ _).mpr ha,
      mem_image.mpr ⟨y,mem_completions.mpr h.rev,rfl⟩⟩⟩
  rintro ⟨x,y⟩ h
  by_cases he : ∀ p, AllowedTriple G x y p → ¬ G.Adj x p ∧ ¬ G.Adj y p
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,he⟩))
  push Not at he
  obtain ⟨p,hp,ha⟩ := he
  by_cases hx : G.Adj x p
  · exact mem_union_left _ (mem_union_right _ (hmem hp hx))
  · exact mem_union_right _ (mem_image.mpr ⟨(y,x), hmem hp.symm (ha hx), rfl⟩)

set_option maxRecDepth 100000 in
lemma usablePairs_bound (D : ℕ) (hd : ∀ x, G.degree x ≤ D) :
    (ambiguous G).card ≤ (usablePairs G).card + 6 * Fintype.card V * D := by
  have h := (card_le_card (ambiguity_cover G)).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) card_image_le))
  have ht := adjacentCompletions_bound G D hd
  rw [show 6 * Fintype.card V * D = 6 * (Fintype.card V * D) by ring]
  rw [← mul_assoc] at ht
  omega

set_option maxRecDepth 100000 in
lemma completions_comm (x y : V) : completions G x y = completions G y x := by
  ext p
  simp only [mem_completions]
  exact ⟨AllowedTriple.symm,AllowedTriple.symm⟩

set_option maxRecDepth 100000 in
lemma usablePairs_swap (a : V × V) (ha : a ∈ usablePairs G) : a.swap ∈ usablePairs G := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,fun p hp => (h₂ p hp.symm).symm⟩
  change 1 < (completions G a.2 a.1).card
  rw [completions_comm]
  exact (mem_filter.mp h₁).2

set_option maxRecDepth 100000 in
def ambTwo (A : Finset V) : Finset V :=
  if h : 2 ≤ A.card then (le_card_iff_exists_subset_card.mp h).choose else ∅

omit [Fintype V] [DecidableEq V] in
set_option maxRecDepth 100000 in
lemma ambTwo_subset (A : Finset V) : ambTwo A ⊆ A := by
  unfold ambTwo
  split
  · next h => exact (le_card_iff_exists_subset_card.mp h).choose_spec.1
  · exact empty_subset _

omit [Fintype V] [DecidableEq V] in
set_option maxRecDepth 100000 in
lemma ambTwo_card {A : Finset V} (h : 2 ≤ A.card) : (ambTwo A).card = 2 := by
  rw [ambTwo,dif_pos h]
  exact (le_card_iff_exists_subset_card.mp h).choose_spec.2

set_option maxRecDepth 100000 in
def ambWitness (a : V × V) (p : V) : Finset V :=
  ambTwo (common G a.1 a.2 ∩ G.neighborFinset p)

set_option maxRecDepth 100000 in
lemma ambWitness_swap (a : V × V) (p : V) : ambWitness G a.swap p = ambWitness G a p := by
  simp only [ambWitness,Prod.fst_swap,Prod.snd_swap,common_comm G a.2 a.1]

set_option maxRecDepth 100000 in
lemma ambWitness_mem {a : V × V} {p w : V} (hw : w ∈ ambWitness G a p) :
    G.Adj a.1 w ∧ G.Adj p w ∧ G.Adj a.2 w := by
  obtain ⟨hu,hv⟩ := mem_inter.mp (ambTwo_subset _ hw)
  have hx := mem_common.mp hu
  exact ⟨hx.1,(G.mem_neighborFinset _ _).mp hv,hx.2⟩

set_option maxRecDepth 100000 in
lemma ambWitness_card {a : V × V} {p : V} (hp : AllowedTriple G a.1 a.2 p) :
    (ambWitness G a p).card = 2 := by
  obtain ⟨u,v,ho,_,hm⟩ := hp.witnesses
  apply ambTwo_card
  exact one_lt_card_iff.mpr ⟨u,v,mem_inter.mpr ⟨ho.left,(G.mem_neighborFinset _ _).mpr
    (mem_common.mp hm).1.symm⟩,mem_inter.mpr ⟨ho.right,(G.mem_neighborFinset _ _).mpr
    (mem_common.mp hm).2.symm⟩,ho.uv⟩

set_option maxRecDepth 100000 in
lemma ambWitness_side {a : V × V} {p : V} (hp : AllowedTriple G a.1 a.2 p)
    {D : Finset V} (hD : ambWitness G a p ⊆ D) : SeesSide G a.1 p a.2 D := by
  obtain ⟨u,v,hu,hv,hn⟩ := one_lt_card_iff.mp
    (show 1 < (ambWitness G a p).card by rw [ambWitness_card G hp]; decide)
  obtain ⟨h₁,h₂,h₃⟩ := ambWitness_mem G hu
  exact ⟨u,v,hn,hD hu,hD hv,h₁,h₂,h₃,ambWitness_mem G hv⟩

variable [Nonempty V]

set_option maxRecDepth 100000 in
def ambChoose (A : Finset V) : V × V :=
  if h : 1 < A.card then
    ((one_lt_card_iff.mp h).choose, (one_lt_card_iff.mp h).choose_spec.choose)
  else (Classical.arbitrary V, Classical.arbitrary V)

omit [Fintype V] [DecidableEq V] in
set_option maxRecDepth 100000 in
lemma ambChoose_spec {A : Finset V} (h : 1 < A.card) :
    (ambChoose A).1 ∈ A ∧ (ambChoose A).2 ∈ A ∧ (ambChoose A).1 ≠ (ambChoose A).2 := by
  rw [ambChoose,dif_pos h]
  exact (one_lt_card_iff.mp h).choose_spec.choose_spec

set_option maxRecDepth 100000 in
def ambOptions (a : V × V) : V × V := ambChoose (completions G a.1 a.2)

set_option maxRecDepth 100000 in
lemma ambOptions_swap (a : V × V) : ambOptions G a.swap = ambOptions G a := by
  simp only [ambOptions,Prod.fst_swap,Prod.snd_swap,completions_comm G a.2 a.1]

set_option maxRecDepth 100000 in
lemma ambOptions_spec {a : V × V} (ha : a ∈ usablePairs G) :
    AllowedTriple G a.1 a.2 (ambOptions G a).1 ∧
      AllowedTriple G a.1 a.2 (ambOptions G a).2 ∧ (ambOptions G a).1 ≠ (ambOptions G a).2 := by
  obtain ⟨hp,hz,hn⟩ := ambChoose_spec (mem_filter.mp (mem_filter.mp ha).1).2
  exact ⟨mem_completions.mp hp, mem_completions.mp hz, hn⟩

set_option maxRecDepth 100000 in
def ambExtra (a : V × V) : Finset V :=
  insert (ambOptions G a).2
    (ambWitness G a (ambOptions G a).1 ∪ ambWitness G a (ambOptions G a).2)

set_option maxRecDepth 100000 in
lemma ambExtra_mem {a : V × V} {c : V} (hc : c ∈ ambExtra G a) :
    c = (ambOptions G a).2 ∨ G.Adj a.1 c ∧ G.Adj a.2 c := by
  rcases mem_insert.mp hc with he | hu
  · exact Or.inl he
  · apply Or.inr
    rcases mem_union.mp hu with h | h <;> exact ⟨(ambWitness_mem G h).1,(ambWitness_mem G h).2.2⟩

set_option maxRecDepth 100000 in
def ambiguitySteps : StepFamily G (V × V) where
  S := usablePairs G
  x := Prod.fst
  y := Prod.snd
  p := fun a => (ambOptions G a).1
  D := ambExtra G
  E := fun a => ambWitness G a (ambOptions G a).1
  rev := Prod.swap
  flip := usablePairs_swap G
  inv := fun _ _ => rfl
  rx := fun _ _ => rfl
  ry := fun _ _ => rfl
  rp := fun a _ => congrArg Prod.fst (ambOptions_swap G a)
  rD := by
    intro a _
    simp only [ambExtra,ambOptions_swap,ambWitness_swap]
  rE := by
    intro a _
    rw [ambOptions_swap,ambWitness_swap]
  xe := fun _ ha => (ambOptions_spec G ha).1.first.ne
  xp := fun _ ha => (ambOptions_spec G ha).1.second.ne
  yp := fun _ ha => (ambOptions_spec G ha).1.third.ne
  xD := by
    intro a ha hc
    rcases ambExtra_mem G hc with he | h
    · exact (ambOptions_spec G ha).2.1.second.ne he
    · exact h.1.ne rfl
  yD := by
    intro a ha hc
    rcases ambExtra_mem G hc with he | h
    · exact (ambOptions_spec G ha).2.1.third.ne he
    · exact h.2.ne rfl
  pD := by
    intro a ha hc
    rcases ambExtra_mem G hc with he | h
    · exact (ambOptions_spec G ha).2.2 he
    · exact ((mem_filter.mp ha).2 _ (ambOptions_spec G ha).1).1 h.1
  sub := fun _ _ _ h => mem_insert_of_mem (mem_union_left _ h)
  sizeD := by
    intro a ha
    obtain ⟨hp,hz,_⟩ := ambOptions_spec G ha
    refine (card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) 1 |>.trans ?_)
    rw [ambWitness_card G hp, ambWitness_card G hz]
  sizeE := fun _ ha => (ambWitness_card G (ambOptions_spec G ha).1).le
  side := fun _ ha => ambWitness_side G (ambOptions_spec G ha).1 (Subset.refl _)
  spare := by
    intro a ha _ _
    obtain ⟨_,hz,hn⟩ := ambOptions_spec G ha
    exact ⟨_,Or.inl (mem_insert_self _ _),hn.symm,
      ambWitness_side G hz (fun _ h => mem_insert_of_mem (mem_union_right _ h))⟩

set_option maxRecDepth 100000 in
def ambFrom (x p : V) : Finset (V × V) :=
  (completions G x p).image fun y => (x,y)

omit [Nonempty V] in
set_option maxRecDepth 100000 in
lemma ambFrom_card (x p : V) : (ambFrom G x p).card ≤ 3 :=
  card_image_le.trans (completions_card_le G x p)

set_option maxRecDepth 100000 in
lemma ambFrom_mem {a : V × V} (ha : a ∈ usablePairs G) :
    a ∈ ambFrom G a.1 (ambOptions G a).1 :=
  mem_image.mpr ⟨a.2,mem_completions.mpr (ambOptions_spec G ha).1.rev,rfl⟩

set_option maxRecDepth 100000 in
lemma ambLabel_bound (p c : V) :
    ((ambiguitySteps G).S.filter fun a =>
        (ambiguitySteps G).p a = p ∧ c ∈ (ambiguitySteps G).small a).card ≤
      3 * G.degree c + 6 := by
  let T := (G.neighborFinset c).biUnion fun x => ambFrom G x p
  have hT : T.card ≤ G.degree c * 3 := by
    rw [← card_neighborFinset_eq_degree]
    exact card_biUnion_le_card_mul _ _ _ (fun x _ => ambFrom_card G x p)
  have hA := ambFrom_card G c p
  have hB : ((ambFrom G c p).image Prod.swap).card ≤ 3 := card_image_le.trans hA
  refine le_trans (b := (ambFrom G c p ∪ (ambFrom G c p).image Prod.swap ∪ T).card)
    (card_le_card ?_) ?_
  · intro a ha
    obtain ⟨hs,hp,hc⟩ := mem_filter.mp ha
    change (ambOptions G a).1 = p at hp
    have hfrom := ambFrom_mem G hs
    rw [hp] at hfrom
    change c ∈ insert a.1 (insert a.2 (ambWitness G a (ambOptions G a).1)) at hc
    simp only [mem_insert] at hc
    rcases hc with he | he | hw
    · subst c
      exact mem_union_left _ (mem_union_left _ hfrom)
    · subst c
      have hf := ambFrom_mem G (usablePairs_swap G a hs)
      rw [ambOptions_swap,hp] at hf
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨a.swap,hf,rfl⟩))
    · exact mem_union_right _ (mem_biUnion.mpr ⟨a.1,
        (G.mem_neighborFinset _ _).mpr (ambWitness_mem G hw).1.symm,hfrom⟩)
  · refine (card_union_le _ _).trans ((Nat.add_le_add (card_union_le _ _) hT).trans ?_)
    rw [mul_comm 3]
    omega

set_option maxRecDepth 100000 in
lemma ambSourceLabel_bound (x p : V) :
    ((ambiguitySteps G).S.filter fun a =>
        (ambiguitySteps G).x a = x ∧ (ambiguitySteps G).p a = p).card ≤ 3 := by
  refine le_trans (card_le_card ?_) (ambFrom_card G x p)
  intro a ha
  obtain ⟨hs,hx,hp⟩ := mem_filter.mp ha
  change a.1 = x at hx
  change (ambOptions G a).1 = p at hp
  rw [← hx,← hp]
  exact ambFrom_mem G hs

set_option maxRecDepth 100000 in
lemma ambSourceMark_bound (x c : V) :
    ((ambiguitySteps G).S.filter fun a =>
        (ambiguitySteps G).x a = x ∧ c ∈ (ambiguitySteps G).D a).card ≤ G.degree c + 3 := by
  let T := (G.neighborFinset c).image fun y => (x,y)
  have hT : T.card ≤ G.degree c := card_image_le.trans (card_neighborFinset_eq_degree G c).le
  refine le_trans (b := (T ∪ ambFrom G x c).card) (card_le_card ?_)
    ((card_union_le _ _).trans (Nat.add_le_add hT (ambFrom_card G x c)))
  intro a ha
  obtain ⟨hs,hx,hc⟩ := mem_filter.mp ha
  change a.1 = x at hx
  rcases ambExtra_mem G hc with he | hw
  · subst x c
    exact mem_union_right _ (mem_image.mpr ⟨a.2,
      mem_completions.mpr (ambOptions_spec G hs).2.1.rev,rfl⟩)
  · exact mem_union_left _ (mem_image.mpr ⟨a.2,(G.mem_neighborFinset _ _).mpr hw.2.symm,
      Prod.ext hx.symm rfl⟩)

set_option maxRecDepth 100000 in
lemma ambSourceNext_bound (x y : V) :
    ((ambiguitySteps G).S.filter fun a =>
        (ambiguitySteps G).x a = x ∧ (ambiguitySteps G).y a = y).card ≤ 1 := by
  refine le_trans (card_le_card ?_) (card_singleton (x,y)).le
  intro a ha
  obtain ⟨_,hx,hy⟩ := mem_filter.mp ha
  exact mem_singleton.mpr (Prod.ext hx hy)

set_option maxRecDepth 100000 in
lemma ambiguity_bounded_costs {D M B : ℕ} (hd : ∀ x, G.degree x ≤ D)
    (hm : 3 ≤ M) (hb : 3 * D + 6 ≤ B) : (ambiguitySteps G).BoundedCosts M B := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro p c
    exact (ambLabel_bound G p c).trans (by have := hd c; omega)
  · exact fun x p => (ambSourceLabel_bound G x p).trans hm
  · intro x c
    exact (ambSourceMark_bound G x c).trans (by have := hd c; omega)
  · exact fun x y => (ambSourceNext_bound G x y).trans (by omega)

omit [Nonempty V] in
set_option maxRecDepth 100000 in
theorem ambiguous_step_family_le (q : ℕ) (hq : 10^110 ≤ q)
    (hn : Fintype.card V ≤ q^201) (hd : ∀ x, G.degree x ≤ q^101)
    (hamb : q^399 ≤ (ambiguous G).card) :
    ∃ (I : Type) (L : StepFamily G I), q^398 ≤ L.S.card ∧ L.BoundedCosts (q^48) (q^130) := by
  have hq' : 1 ≤ q := by omega
  have hp : 0 < (ambiguous G).card := lt_of_lt_of_le (pow_pos hq' _) hamb
  obtain ⟨a,_⟩ := card_pos.mp hp
  let : Nonempty V := ⟨a.1⟩
  refine ⟨V × V,ambiguitySteps G,?_,?_⟩
  · change q^398 ≤ (usablePairs G).card
    have h₁ := usablePairs_bound G _ hd
    have h₂ : 6 * Fintype.card V * q^101 ≤ 6 * q^398 := by
      rw [mul_assoc]
      apply Nat.mul_le_mul_left
      exact (Nat.mul_le_mul_right _ hn).trans (by
        rw [← pow_add, show 201+101 = 302 from rfl]
        exact Nat.pow_le_pow_right hq' (by decide))
    have h₃ : 7 * q^398 ≤ q^399 := by
      rw [pow_succ' q 398]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  · apply ambiguity_bounded_costs G hd
    · exact le_trans (show 3 ≤ q by omega) (Nat.le_self_pow (by decide) q)
    · have h₄ : 9 * q^101 ≤ q^102 := by
        rw [pow_succ' q 101]
        exact Nat.mul_le_mul_right _ (by omega)
      have h₅ := Nat.pow_le_pow_right hq' (show 102 ≤ 130 by decide)
      have h₆ := Nat.one_le_pow 101 q hq'
      omega

omit [Nonempty V] in
set_option maxRecDepth 100000 in
theorem ambiguous_step_family (q : ℕ) (hq : 10^110 ≤ q)
    (hn : Fintype.card V = q^200) (hd : ∀ x, G.degree x ≤ q^101)
    (hamb : q^399 ≤ (ambiguous G).card) :
    ∃ (I : Type) (L : StepFamily G I), q^398 ≤ L.S.card ∧ L.BoundedCosts (q^48) (q^130) :=
  ambiguous_step_family_le G q hq
    (hn.le.trans (Nat.pow_le_pow_right (by omega) (by decide))) hd hamb

end
end Long713

end

section

open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace Long713
namespace PolygonLists

set_option maxRecDepth 100000 in
abbrev Token (V : Type) := ((V × V) × V) × V × V

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {m R : ℕ}
variable (L : PolygonLists G m R)

set_option maxRecDepth 100000 in
def tokens : Finset (Token V) :=
  (L.keys ×ˢ univ).filter fun a => a.2 ∈ (L.rows a.1).offDiag

set_option maxRecDepth 100000 in
lemma token_mem {a : Token V} :
    a ∈ L.tokens ↔ a.1 ∈ L.keys ∧ a.2.1 ∈ L.rows a.1 ∧ a.2.2 ∈ L.rows a.1 ∧ a.2.1 ≠ a.2.2 := by
  simp [tokens,mem_offDiag]

set_option maxRecDepth 100000 in
def tag (a : Token V) : Finset V := {a.1.1.1, a.1.1.2}

set_option maxRecDepth 100000 in
def rev (a : Token V) : Token V := (a.1,a.2.2,a.2.1)

set_option maxRecDepth 100000 in
lemma flip {a : Token V} (ha : a ∈ L.tokens) : rev a ∈ L.tokens := by
  obtain ⟨hk,hx,hy,hne⟩ := L.token_mem.mp ha
  exact L.token_mem.mpr ⟨hk,hy,hx,hne.symm⟩

set_option maxRecDepth 100000 in
lemma not_tag {a : Token V} {z : V} (hz : z ∈ common G a.1.1.1 a.1.1.2) :
    z ∉ tag a := by
  rw [tag,mem_insert,mem_singleton]
  exact not_or.mpr ⟨(mem_common.mp hz).1.ne.symm,(mem_common.mp hz).2.ne.symm⟩

set_option maxRecDepth 100000 in
lemma visible {a : Token V} (ha : a ∈ L.tokens) {p : V}
    (hp : p ∈ common G a.1.1.1 a.1.1.2) :
    SeesSide G a.2.1 p a.2.2 (tag a) := by
  obtain ⟨hk,hx,hy,_⟩ := L.token_mem.mp ha
  obtain ⟨hx₁,hx₂⟩ := mem_common.mp (L.point_mem _ hk _ hx)
  obtain ⟨hy₁,hy₂⟩ := mem_common.mp (L.point_mem _ hk _ hy)
  obtain ⟨hp₁,hp₂⟩ := mem_common.mp hp
  exact ⟨_,_,L.tag_ne _ hk,by simp [tag],by simp [tag],
    hx₁.symm,hp₁.symm,hy₁.symm,hx₂.symm,hp₂.symm,hy₂.symm⟩

set_option maxRecDepth 100000 in
def family (hr : 4098 < R) : StepFamily G (Token V) where
  S := L.tokens
  x a := a.2.1
  y a := a.2.2
  p a := a.1.2
  D := tag
  E := tag
  rev := rev
  flip := fun _ => L.flip
  inv := fun _ _ => rfl
  rx := fun _ _ => rfl
  ry := fun _ _ => rfl
  rp := fun _ _ => rfl
  rD := fun _ _ => rfl
  rE := fun _ _ => rfl
  xe := fun _ ha => (L.token_mem.mp ha).2.2.2
  xp := fun _ ha => L.point_ne _ (L.token_mem.mp ha).1 _ (L.token_mem.mp ha).2.1
  yp := fun _ ha => L.point_ne _ (L.token_mem.mp ha).1 _ (L.token_mem.mp ha).2.2.1
  xD := fun _ ha => not_tag (L.point_mem _ (L.token_mem.mp ha).1 _ (L.token_mem.mp ha).2.1)
  yD := fun _ ha => not_tag (L.point_mem _ (L.token_mem.mp ha).1 _ (L.token_mem.mp ha).2.2.1)
  pD := fun _ ha => not_tag (L.label_mem _ (L.token_mem.mp ha).1)
  sub := fun _ _ => Subset.rfl
  sizeD := fun a _ => (card_insert_le _ _).trans (by simp)
  sizeE := fun a _ => (card_insert_le _ _).trans (by simp)
  side := fun _ ha => L.visible ha (L.label_mem _ (L.token_mem.mp ha).1)
  spare := by
    intro a ha F hf
    have hk := (L.token_mem.mp ha).1
    have h₁ := card_insert_le a.2.2 F
    have h₂ := card_insert_le a.2.1 (insert a.2.2 F)
    obtain ⟨z,hz,hne⟩ := exists_mem_notMem_of_card_lt_card
      (show #(insert a.2.1 (insert a.2.2 F)) < (L.rows a.1).card from
        lt_of_lt_of_le (by omega) (L.size_min _ hk))
    exact ⟨z,Or.inr (fun h => hne (mem_insert_of_mem (mem_insert_of_mem h))),
      L.point_ne _ hk _ hz,L.visible ha (L.point_mem _ hk _ hz)⟩

set_option maxRecDepth 100000 in
lemma token_count (hr : 2 ≤ R) : L.mass * R ≤ L.tokens.card * 2 := by
  have h : L.tokens.card = ∑ k ∈ L.keys, (L.rows k).offDiag.card := by
    unfold tokens
    rw [card_eq_sum_ones,sum_filter,sum_product]
    apply sum_congr rfl
    intro k _
    change (∑ y : V × V, if y ∈ (L.rows k).offDiag then (1:ℕ) else 0) = _
    simp only [sum_boole,Nat.cast_id, filter_mem_eq_inter, univ_inter]
  rw [h,PolygonLists.mass,sum_mul,sum_mul]
  apply sum_le_sum
  intro k hk
  rw [offDiag_card,← Nat.mul_sub_one, mul_assoc]
  exact Nat.mul_le_mul_left _ (by have := L.size_min _ hk; omega)

set_option maxRecDepth 100000 in
lemma project_bound {I J : Type} [DecidableEq J] (S : Finset I) (T : Finset J) (f : I → J) (b : ℕ)
    (h : ∀ a ∈ S, f a ∈ T)
    (hb : ∀ j ∈ T, (S.filter fun a => f a = j).card ≤ b) :
    S.card ≤ T.card*b := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := T) h]
  simpa using sum_le_sum hb

set_option maxRecDepth 100000 in
lemma fixed_tag {S : Finset (Token V)} (x p : V)
    (h : ∀ a ∈ S, a ∈ L.tokens ∧ a.2.1 = x ∧ a.1.2 = p)
    (T : Finset (V × V)) (ht : ∀ a ∈ S, a.1.1 ∈ T) : S.card ≤ T.card * (2*R) := by
  refine project_bound S T (fun a => a.1.1) (2*R) ht ?_
  intro t _
  by_cases hkey : (t,p) ∈ L.keys
  · refine le_trans ?_ (L.size_max _ hkey).le
    apply card_le_card_of_injOn (fun a => a.2.2)
    · intro a ha
      obtain ⟨hs,he⟩ := mem_filter.mp ha
      obtain ⟨htok,_,hp⟩ := h a hs
      have he' : a.1 = (t,p) := Prod.ext he hp
      exact he' ▸ (L.token_mem.mp htok).2.2.1
    · intro a ha b hb he
      obtain ⟨hs₁,ht₁⟩ := mem_filter.mp ha
      obtain ⟨hs₂,ht₂⟩ := mem_filter.mp hb
      obtain ⟨_,hx₁,hp₁⟩ := h a hs₁
      obtain ⟨_,hx₂,hp₂⟩ := h b hs₂
      exact Prod.ext (Prod.ext (ht₁.trans ht₂.symm) (hp₁.trans hp₂.symm))
        (Prod.ext (hx₁.trans hx₂.symm) he)
  · have hz : (S.filter fun a => a.1.1 = t) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro a ha
      obtain ⟨hs,he⟩ := mem_filter.mp ha
      obtain ⟨htok,_,hp⟩ := h a hs
      have he' : a.1 = (t,p) := Prod.ext he hp
      exact hkey (he' ▸ (L.token_mem.mp htok).1)
    rw [hz,card_empty]
    exact Nat.zero_le _

set_option maxRecDepth 100000 in
lemma tag_info {a : Token V} (ha : a ∈ L.tokens) :
    a.1.1.1 ∈ common G a.2.1 a.1.2 ∧ a.1.1.2 ∈ common G a.2.1 a.1.2 ∧
    (common G a.2.1 a.1.2).card < 2*m := by
  obtain ⟨hk,hx,_⟩ := L.token_mem.mp ha
  obtain ⟨hx₁,hx₂⟩ := mem_common.mp (L.point_mem _ hk _ hx)
  obtain ⟨hp₁,hp₂⟩ := mem_common.mp (L.label_mem _ hk)
  exact ⟨mem_common.mpr ⟨hx₁.symm,hp₁.symm⟩,mem_common.mpr ⟨hx₂.symm,hp₂.symm⟩,
    L.codeg_lt _ hk _ hx⟩

set_option maxRecDepth 100000 in
lemma source_label (x p : V) :
    (L.tokens.filter fun a => a.2.1 = x ∧ a.1.2 = p).card ≤ 8*m^2*R := by
  let S := L.tokens.filter fun a => a.2.1 = x ∧ a.1.2 = p
  by_cases h : S.Nonempty
  · obtain ⟨a,ha⟩ := h
    obtain ⟨hm,hx,hp⟩ := mem_filter.mp ha
    have ht := (L.tag_info hm).2.2
    rw [hx,hp] at ht
    have t : ∀ b ∈ S, b.1.1 ∈ common G x p ×ˢ common G x p := by
      intro b hb
      obtain ⟨h₁,he,he'⟩ := mem_filter.mp hb
      rw [← he, ← he']
      exact mem_product.mpr ⟨(L.tag_info h₁).1,(L.tag_info h₁).2.1⟩
    refine (L.fixed_tag x p (fun _ hb => mem_filter.mp hb) _ t).trans ?_
    rw [card_product]
    calc
      _ ≤ 2*m*(2*m)*(2*R) := Nat.mul_le_mul_right _ (Nat.mul_le_mul ht.le ht.le)
      _ = _ := by ring
  · change S.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp h]

set_option maxRecDepth 100000 in
lemma mark_pair {S : Finset (Token V)} (x p c : V)
    (h : ∀ a ∈ S, a ∈ L.tokens ∧ a.2.1 = x ∧ a.1.2 = p ∧ c ∈ tag a) :
    S.card ≤ 8*m*R := by
  by_cases hs : S.Nonempty
  · obtain ⟨a,ha⟩ := hs
    obtain ⟨hm,hx,hp,_⟩ := h a ha
    have ht := (L.tag_info hm).2.2
    rw [hx,hp] at ht
    let A := ({c} : Finset V) ×ˢ common G x p
    let B := common G x p ×ˢ ({c} : Finset V)
    have t : ∀ b ∈ S, b.1.1 ∈ A ∪ B := by
      intro b hb
      obtain ⟨h₁,he,he',hc⟩ := h b hb
      unfold A B
      rw [← he, ← he']
      rcases (by simpa [tag] using hc : c = b.1.1.1 ∨ c = b.1.1.2) with rfl|rfl
      · exact mem_union_left _ (mem_product.mpr ⟨mem_singleton_self _, (L.tag_info h₁).2.1⟩)
      · exact mem_union_right _ (mem_product.mpr ⟨(L.tag_info h₁).1,mem_singleton_self _⟩)
    have hs' := L.fixed_tag x p (S := S) (fun b hb =>
      ⟨(h b hb).1,(h b hb).2.1,(h b hb).2.2.1⟩) _ t
    refine (hs'.trans (Nat.mul_le_mul_right _ (card_union_le _ _))).trans ?_
    simp only [A,B,card_product,card_singleton,mul_one,one_mul]
    calc
      _ ≤ (2*m+2*m)*(2*R) := Nat.mul_le_mul_right _ (Nat.add_le_add ht.le ht.le)
      _ = _ := by ring
  · simp [not_nonempty_iff_eq_empty.mp hs]

set_option maxRecDepth 100000 in
lemma mark_adj {a : Token V} (ha : a ∈ L.tokens) {c : V} (hc : c ∈ tag a) :
    a.2.1 ∈ G.neighborFinset c ∧ a.1.2 ∈ G.neighborFinset c := by
  have t : c ∈ common G a.2.1 a.1.2 := by
    rcases (by simpa [tag] using hc : c = a.1.1.1 ∨ c = a.1.1.2) with rfl|rfl
    · exact (L.tag_info ha).1
    · exact (L.tag_info ha).2.1
  exact ⟨(G.mem_neighborFinset _ _).mpr (mem_common.mp t).1.symm,
    (G.mem_neighborFinset _ _).mpr (mem_common.mp t).2.symm⟩

variable {q : ℕ}

set_option maxRecDepth 100000 in
lemma mark_source (hd : ∀ x, G.degree x ≤ q^101) (x c : V) :
    (L.tokens.filter fun a => a.2.1 = x ∧ c ∈ tag a).card ≤ 8*q^101*m*R := by
  calc
    _ ≤ (G.neighborFinset c).card*(8*m*R) := by
      apply project_bound _ _ (fun a => a.1.2)
      · intro a ha
        obtain ⟨h,_,hc⟩ := mem_filter.mp ha
        exact (L.mark_adj h hc).2
      · intro p _
        apply L.mark_pair x p c
        intro a ha
        obtain ⟨h,hp⟩ := mem_filter.mp ha
        obtain ⟨ha,hx,hc⟩ := mem_filter.mp h
        exact ⟨ha,hx,hp,hc⟩
    _ ≤ q^101*(8*m*R) := Nat.mul_le_mul_right _
      ((G.card_neighborFinset_eq_degree _).le.trans (hd _))
    _ = _ := by ring

set_option maxRecDepth 100000 in
lemma mark_label (hd : ∀ x, G.degree x ≤ q^101) (p c : V) :
    (L.tokens.filter fun a => a.1.2 = p ∧ c ∈ tag a).card ≤ 8*q^101*m*R := by
  calc
    _ ≤ (G.neighborFinset c).card*(8*m*R) := by
      apply project_bound _ _ (fun a => a.2.1)
      · intro a ha
        obtain ⟨h,_,hc⟩ := mem_filter.mp ha
        exact (L.mark_adj h hc).1
      · intro x _
        apply L.mark_pair x p c
        intro a ha
        obtain ⟨h,hx⟩ := mem_filter.mp ha
        obtain ⟨ha,hp,hc⟩ := mem_filter.mp h
        exact ⟨ha,hx,hp,hc⟩
    _ ≤ q^101*(8*m*R) := Nat.mul_le_mul_right _
      ((G.card_neighborFinset_eq_degree _).le.trans (hd _))
    _ = _ := by ring

set_option maxRecDepth 100000 in
lemma costs (hr : 4098 < R) (hd : ∀ x, G.degree x ≤ q^101) (hm : m ≤ q^101) :
    (L.family hr).Costs (8*m^2*R) (32*q^101*m*R) := by
  constructor
  · intro p c
    let X := L.tokens.filter fun a => a.2.1 = c ∧ a.1.2 = p
    let Y := L.tokens.filter fun a => a.2.2 = c ∧ a.1.2 = p
    let Z := L.tokens.filter fun a => a.1.2 = p ∧ c ∈ tag a
    have hy : Y.card ≤ X.card := by
      apply card_le_card_of_injOn rev
      · intro a ha
        obtain ⟨h,he,hp⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨L.flip h,he,hp⟩
      · exact fun _ _ _ _ he => congrArg rev he
    have hx : X.card ≤ 8*q^101*m*R :=
      (L.source_label c p).trans (by rw [sq,← mul_assoc]; gcongr)
    have hz : Z.card ≤ 8*q^101*m*R := L.mark_label hd p c
    have hu : (X ∪ Y ∪ Z).card ≤ 32*q^101*m*R := by
      have t := card_union_le X Y
      have t' := card_union_le (X ∪ Y) Z
      rw [show 32*q^101*m*R = 4*(8*q^101*m*R) by ring]
      omega
    refine le_trans (card_le_card ?_) hu
    intro a ha
    obtain ⟨h,hp,hc⟩ := mem_filter.mp ha
    change c ∈ insert a.2.1 (insert a.2.2 (tag a)) at hc
    rcases mem_insert.mp hc with e|e
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,e.symm,hp⟩))
    rcases mem_insert.mp e with e|e
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,e.symm,hp⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨h,hp,e⟩)
  · exact L.source_label
  · exact fun x c => (L.mark_source hd x c).trans (by gcongr; decide)

set_option maxRecDepth 100000 in
abbrev SArc (V : Type) := Token V × Token V

set_option maxRecDepth 100000 in
def support (a : Token V) : Finset V := insert a.2.1 (insert a.2.2 (tag a))

omit [Fintype V] in
set_option maxRecDepth 100000 in
lemma support_size (a : Token V) : (support a).card ≤ 4 := by
  have h₀ := card_insert_le a.1.1.1 ({a.1.1.2} : Finset V)
  rw [card_singleton] at h₀
  have ht : (tag a).card ≤ 1+1 := h₀
  have h₁ := card_insert_le a.2.2 (tag a)
  have h₂ := card_insert_le a.2.1 (insert a.2.2 (tag a))
  unfold support
  omega

set_option maxRecDepth 100000 in
def outgoing (hr : 4098 < R) (i : V × V) : Finset (SArc V) :=
  ((L.family hr).arcs.filter fun e => (L.family hr).src e = i)

set_option maxRecDepth 100000 in
lemma outgoing_mem {hr : 4098 < R} {i : V × V} {e : SArc V} :
    e ∈ L.outgoing hr i ↔
      (e.1 ∈ L.tokens ∧ e.2 ∈ L.tokens) ∧ e.1.1.2 = e.2.1.2 ∧
        Disjoint (support e.1) (support e.2) ∧ (e.1.2.1,e.2.2.1) = i := by
  rw [outgoing,mem_filter,StepFamily.arcs,mem_filter,mem_product]
  simp only [and_assoc]
  rfl

set_option maxRecDepth 100000 in
def altpicks (e : SArc V) : Finset V :=
  L.rows e.1.1 \ insert e.1.2.1 (support e.2)

set_option maxRecDepth 100000 in
lemma many_altpicks {hr : 4098 < R} {i : V × V} {e : SArc V}
    (he : e ∈ L.outgoing hr i) : R-5 ≤ (L.altpicks e).card := by
  have t := L.size_min _ (L.token_mem.mp (L.outgoing_mem.mp he).1.1).1
  have h₁ := support_size e.2
  have h₂ := card_insert_le e.1.2.1 (support e.2)
  unfold altpicks
  have h₃ := card_le_card (show L.rows e.1.1 ⊆
      (L.rows e.1.1 \ insert e.1.2.1 (support e.2)) ∪ insert e.1.2.1 (support e.2) from by
    intro x hx
    by_cases h : x ∈ insert e.1.2.1 (support e.2)
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩))
  have h₄ := h₃.trans (card_union_le _ _)
  omega

set_option maxRecDepth 100000 in
def replace (e : SArc V) (z : V) : SArc V := ((e.1.1,e.1.2.1,z),e.2)

set_option maxRecDepth 100000 in
lemma replace_mem {hr : 4098 < R} {i : V × V} {e : SArc V}
    (he : e ∈ L.outgoing hr i) {z : V} (hz : z ∈ L.altpicks e) :
    replace e z ∈ L.outgoing hr i := by
  obtain ⟨⟨ha,hb⟩,hp,hd,hsrc⟩ := L.outgoing_mem.mp he
  obtain ⟨hkey,hx,_,_⟩ := L.token_mem.mp ha
  obtain ⟨hz₁,hz₂⟩ := mem_sdiff.mp hz
  have hne : e.1.2.1 ≠ z := fun ht => hz₂ (mem_insert.mpr (Or.inl ht.symm))
  apply L.outgoing_mem.mpr
  refine ⟨⟨L.token_mem.mpr ⟨hkey,hx,hz₁,hne⟩,hb⟩,hp,?_,hsrc⟩
  apply Finset.disjoint_left.mpr
  intro x h₁ h₂
  change x ∈ insert e.1.2.1 (insert z (tag e.1)) at h₁
  rcases mem_insert.mp h₁ with h|h
  · exact Finset.disjoint_left.mp hd (mem_insert.mpr (.inl h)) h₂
  rcases mem_insert.mp h with rfl|h
  · exact hz₂ (mem_insert_of_mem h₂)
  exact Finset.disjoint_left.mp hd (mem_insert_of_mem (mem_insert_of_mem h)) h₂

set_option maxRecDepth 100000 in
def first (hr : 4098 < R) (i : V × V) (c : V) : Finset (SArc V) :=
  (L.outgoing hr i).filter fun e => e.1.2.2 = c

set_option maxRecDepth 100000 in
def second (hr : 4098 < R) (i : V × V) (c : V) : Finset (SArc V) :=
  (L.outgoing hr i).filter fun e => e.2.2.2 = c

set_option maxRecDepth 100000 in
lemma first_bound (hr : 4098 < R) (i : V × V) (c : V) :
    (R-5) * (L.first hr i c).card ≤ (L.outgoing hr i).card := by
  let F := L.first hr i c
  calc
    _ = ∑ _e ∈ F, (R-5) := by simp [F,mul_comm]
    _ ≤ ∑ e ∈ F, (L.altpicks e).card :=
      sum_le_sum fun _ he => L.many_altpicks (mem_filter.mp he).1
    _ = (F.sigma L.altpicks).card := (card_sigma _ _).symm
    _ ≤ _ := by
      apply card_le_card_of_injOn (fun p => replace p.1 p.2)
      · rintro ⟨e,z⟩ h
        obtain ⟨he,hz⟩ := mem_sigma.mp h
        exact L.replace_mem (mem_filter.mp he).1 hz
      · rintro ⟨e,z⟩ he ⟨e',z'⟩ he' h
        have a := (mem_filter.mp (mem_sigma.mp he).1).2
        have b := (mem_filter.mp (mem_sigma.mp he').1).2
        have eq : e = e' := by
          have h' := congrArg (fun w => replace w c) h
          change ((e.1.1,e.1.2.1,c),e.2) = ((e'.1.1,e'.1.2.1,c),e'.2) at h'
          exact (show e = ((e.1.1,e.1.2.1,c),e.2) from by rw [← a]).trans
            (h'.trans (show ((e'.1.1,e'.1.2.1,c),e'.2) = e' from by rw [← b]))
        have hz : z = z' := congrArg (fun w => w.1.2.2) h
        subst e' z'
        rfl

set_option maxRecDepth 100000 in
lemma swap_mem {hr : 4098 < R} {i : V × V} {e : SArc V}
    (he : e ∈ L.outgoing hr i) : e.swap ∈ L.outgoing hr i.swap := by
  obtain ⟨⟨ha,hb⟩,hp,hd,hsrc⟩ := L.outgoing_mem.mp he
  exact L.outgoing_mem.mpr ⟨⟨hb,ha⟩,hp.symm,hd.symm,congrArg Prod.swap hsrc⟩

set_option maxRecDepth 100000 in
lemma second_bound (hr : 4098 < R) (i : V × V) (c : V) :
    (R-5) * (L.second hr i c).card ≤ (L.outgoing hr i).card := by
  have h : (L.second hr i c).card ≤ (L.first hr i.swap c).card := by
    apply card_le_card_of_injOn Prod.swap
    · intro a ha
      obtain ⟨ht,hc⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨L.swap_mem ht,hc⟩
    exact fun _ _ _ _ he => congrArg Prod.swap he
  refine ((Nat.mul_le_mul_left _ h).trans (L.first_bound _ _ _)).trans ?_
  apply card_le_card_of_injOn Prod.swap
  · exact fun _ h => L.swap_mem h
  exact fun _ _ _ _ he => congrArg Prod.swap he

set_option maxRecDepth 100000 in
theorem light (hr : 4098 < R) (hb : 2*q^5 ≤ R-5) : (L.family hr).LightNext q := by
  intro c i
  let P := L.family hr
  let F := P.arcs.filter fun e => P.src e = i ∧ c ∈ StepFamily.state (P.dst e)
  have sub : F ⊆ L.first hr i c ∪ L.second hr i c := by
    intro e he
    obtain ⟨ha,hs,hc⟩ := mem_filter.mp he
    have h : e ∈ L.outgoing hr i := mem_filter.mpr ⟨ha,hs⟩
    change c ∈ ({e.1.2.2,e.2.2.2} : Finset V) at hc
    rw [mem_insert,mem_singleton] at hc
    rcases hc with e|e
    · exact mem_union_left _ (mem_filter.mpr ⟨h,e.symm⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h,e.symm⟩)
  change q^5 * F.card ≤ (L.outgoing hr i).card
  have t := Nat.mul_le_mul hb ((card_le_card sub).trans (card_union_le _ _))
  rw [mul_assoc,mul_add] at t
  have h₁ := L.first_bound hr i c
  have h₂ := L.second_bound hr i c
  omega

end PolygonLists

set_option maxRecDepth 100000 in
theorem list_step_family {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (q m R : ℕ) (hq : 10^110 ≤ q) (hd : ∀ x, G.degree x ≤ q^101)
    (hm : m ≤ q^101) (hr : q^6 ≤ R) (L : PolygonLists G m R) :
    ∃ P : StepFamily G (((V × V) × V) × V × V),
      L.mass * R ≤ P.S.card * 2 ∧
      P.Costs (8*m^2*R) (32*q^101*m*R) ∧ P.LightNext q := by
  have hr' : 4098 < R := by
    have := (Nat.le_self_pow (by decide : 6 ≠ 0) q).trans hr
    omega
  have h : 2*q^5 ≤ R-5 := by
    have ht := Nat.mul_le_mul_right (q^5) (show 3 ≤ q by omega)
    rw [← pow_succ',show 5+1=6 from rfl] at ht
    have := Nat.le_self_pow (by decide : 5 ≠ 0) q
    omega
  exact ⟨L.family hr',L.token_count (by omega),L.costs hr' hd hm,L.light hr' h⟩

end Long713

end
end

section

namespace Long713
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (m : ℕ)

set_option maxRecDepth 100000 in
abbrev QuadBlock (V : Type) := (V × V) × Finset V
set_option maxRecDepth 100000 in
abbrev QuadIndex (V : Type) := QuadBlock V × Equiv.Perm (Fin 4)

set_option maxRecDepth 100000 in
def quadBlocks : Finset (QuadBlock V) :=
  (lowQuadPairs G m ×ˢ univ).filter fun b => b.2 ∈ cleanQuads G m b.1.1 b.1.2

set_option maxRecDepth 100000 in
lemma mem_quadBlocks {b : QuadBlock V} : b ∈ quadBlocks G m ↔
    b.1 ∈ lowQuadPairs G m ∧ b.2 ∈ cleanQuads G m b.1.1 b.1.2 := by
  simp [quadBlocks]

set_option maxRecDepth 100000 in
lemma quadBlocks_card : (quadBlocks G m).card = cleanQuadMass G m := by
  rw [quadBlocks,cleanQuadMass,card_eq_sum_ones,sum_filter,sum_product]
  refine sum_congr rfl fun t _ => ?_
  simp

set_option maxRecDepth 100000 in
lemma quadBlocks_points {b : QuadBlock V} (hb : b ∈ quadBlocks G m) :
    b.2 ⊆ common G b.1.1 b.1.2 ∧ b.2.card = 4 :=
  mem_powersetCard.mp ((cleanQuads_spec G m _ _).four ((mem_quadBlocks G m).mp hb).2)

set_option maxRecDepth 100000 in
lemma quadBlocks_tag {b : QuadBlock V} (hb : b ∈ quadBlocks G m) :
    b.1.1 ≠ b.1.2 ∧ (common G b.1.1 b.1.2).card < m := by
  obtain ⟨ne,_,lt⟩ := (mem_filter.mp ((mem_quadBlocks G m).mp hb).1).2
  exact ⟨ne,lt⟩

set_option maxRecDepth 100000 in
def quadBlocksPair (x y : V) : Finset (QuadBlock V) :=
  (quadBlocks G m).filter fun b => x ∈ b.2 ∧ y ∈ b.2 ∧ x ≠ y

set_option maxRecDepth 100000 in
lemma quadBlocks_pair_bound (x y : V) :
    (quadBlocksPair G m x y).card ≤ m^2 := by
  let B := quadBlocksPair G m x y
  by_cases h : B.Nonempty
  · obtain ⟨b,hb⟩ := h
    obtain ⟨h₀,hx,hy,ne⟩ := mem_filter.mp hb
    have hxy : (common G x y).card < m :=
      cleanQuads_low G m ((mem_quadBlocks G m).mp h₀).2 hx hy ne
    let W := common G x y
    calc
      _ ≤ (W ×ˢ W).card := by
        apply card_le_card_of_injOn Prod.fst
        · intro a ha
          obtain ⟨ha,hx',hy',_⟩ := mem_filter.mp ha
          have sub := (quadBlocks_points G m ha).1
          exact mem_product.mpr ((quadOpposite_comm G a.1 (x,y)).mp ⟨sub hx',sub hy'⟩)
        · rintro ⟨t,Q⟩ ha ⟨t',Q'⟩ ha' he
          change t = t' at he
          subst t'
          obtain ⟨a,ax,ay,_⟩ := mem_filter.mp ha
          obtain ⟨a',ax',ay',_⟩ := mem_filter.mp ha'
          exact Prod.ext rfl ((cleanQuads_spec G m t.1 t.2).eq_of_mem
            ((mem_quadBlocks G m).mp a).2 ((mem_quadBlocks G m).mp a').2 ne ax ay ax' ay')
      _ ≤ m^2 := by rw [card_product,pow_two]; exact Nat.mul_le_mul hxy.le hxy.le
  · change B.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _

set_option maxRecDepth 100000 in
def quadBlocksWitness (x c : V) : Finset (QuadBlock V) :=
  (quadBlocks G m).filter fun b => x ∈ b.2 ∧ (c = b.1.1 ∨ c = b.1.2)

set_option maxRecDepth 100000 in
lemma quadBlocks_witness_bound (x c : V) :
    (quadBlocksWitness G m x c).card ≤ 2 * G.degree x * m := by
  let B := quadBlocksWitness G m x c
  let T := ({c} ×ˢ G.neighborFinset x) ∪ (G.neighborFinset x ×ˢ {c})
  have tags : T.card ≤ 2 * G.degree x := by
    refine le_trans (card_union_le _ _) ?_
    rw [card_product,card_product,card_singleton,one_mul,mul_one,
      card_neighborFinset_eq_degree,two_mul]
  have map : Set.MapsTo Prod.fst (B : Set (QuadBlock V)) (T : Set (V × V)) := by
    intro b hb
    obtain ⟨a,hx,hc⟩ := mem_filter.mp hb
    obtain ⟨hu,hv⟩ := mem_common.mp ((quadBlocks_points G m a).1 hx)
    rcases hc with h | h
    · exact mem_union_left _ (mem_product.mpr ⟨mem_singleton.mpr h.symm,
        (G.mem_neighborFinset _ _).mpr hv.symm⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨(G.mem_neighborFinset _ _).mpr hu.symm,
        mem_singleton.mpr h.symm⟩)
  have fiber (t : V × V) : (B.filter fun b => b.1 = t).card ≤ m := by
    by_cases low : (common G t.1 t.2).card < m
    · refine le_trans ?_ ((cleanQuads_spec G m t.1 t.2).through_point x |>.trans low.le)
      apply card_le_card_of_injOn Prod.snd
      · rintro ⟨t',Q⟩ h
        obtain ⟨h,e⟩ := mem_filter.mp h
        change t' = t at e
        subst t'
        obtain ⟨hb,hx,_⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨((mem_quadBlocks G m).mp hb).2,hx⟩
      · intro b hb b' hb' e
        exact Prod.ext ((mem_filter.mp hb).2.trans (mem_filter.mp hb').2.symm) e
    · have hempty : (B.filter fun b => b.1 = t) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro b hb
        obtain ⟨a,e⟩ := mem_filter.mp hb
        have h := (quadBlocks_tag G m (mem_filter.mp a).1).2
        rw [e] at h
        exact low h
      rw [hempty,card_empty]
      exact Nat.zero_le _
  calc
    _ = ∑ t ∈ T, (B.filter fun b => b.1 = t).card := card_eq_sum_card_fiberwise map
    _ ≤ ∑ _t ∈ T, m := sum_le_sum fun t _ => fiber t
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ tags

set_option maxRecDepth 100000 in
def quadSteps : Finset (QuadIndex V) := quadBlocks G m ×ˢ univ

set_option maxRecDepth 100000 in
lemma perm_four_card : (univ : Finset (Equiv.Perm (Fin 4))).card = 24 := by
  rw [card_univ,Fintype.card_perm,Fintype.card_fin]; rfl

set_option maxRecDepth 100000 in
lemma quadSteps_card : (quadSteps G m).card = cleanQuadMass G m * 24 := by
  rw [quadSteps,card_product,perm_four_card,quadBlocks_card]

set_option maxRecDepth 100000 in
lemma quadStep_block {a : QuadIndex V} (h : a ∈ quadSteps G m) :
    a.1 ∈ quadBlocks G m := (mem_product.mp h).1

set_option maxRecDepth 100000 in
def quadVertex (a : QuadIndex V) (i : Fin 4) : V :=
  if h : a.1.2.card = 4 then ((Finset.equivFinOfCardEq h).symm (a.2 i)).val
  else a.1.1.1

set_option maxRecDepth 100000 in
lemma quadVertex_mem {a : QuadIndex V} (h : a ∈ quadSteps G m) (i : Fin 4) :
    quadVertex a i ∈ a.1.2 := by
  have hc := (quadBlocks_points G m (quadStep_block G m h)).2
  rw [quadVertex,dif_pos hc]
  exact Subtype.property _

set_option maxRecDepth 100000 in
lemma quadVertex_inj {a : QuadIndex V} (h : a ∈ quadSteps G m) :
    Function.Injective (quadVertex a) := by
  have hc := (quadBlocks_points G m (quadStep_block G m h)).2
  intro i j e
  simp only [quadVertex,dif_pos hc] at e
  exact a.2.injective ((Finset.equivFinOfCardEq hc).symm.injective (Subtype.ext e))

set_option maxRecDepth 100000 in
def quadReverse (a : QuadIndex V) : QuadIndex V :=
  (a.1,(Equiv.swap (0 : Fin 4) 1).trans a.2)

omit [Fintype V] [DecidableEq V] in
set_option maxRecDepth 100000 in
lemma quadReverse_inv (a : QuadIndex V) : quadReverse (quadReverse a) = a := by
  refine Prod.ext ?_ ?_
  · rfl
  ext i
  simp [quadReverse]

omit [Fintype V] [DecidableEq V] in
set_option maxRecDepth 100000 in
lemma quadVertex_reverse (a : QuadIndex V) (i : Fin 4) :
    quadVertex (quadReverse a) i = quadVertex a (Equiv.swap 0 1 i) := rfl

set_option maxRecDepth 100000 in
def quadWitnesses (a : QuadIndex V) : Finset V := {a.1.1.1,a.1.1.2}
set_option maxRecDepth 100000 in
def quadMarks (a : QuadIndex V) : Finset V := insert (quadVertex a 3) (quadWitnesses a)

set_option maxRecDepth 100000 in
lemma quadVertex_adj {a : QuadIndex V} (h : a ∈ quadSteps G m) (i : Fin 4) :
    G.Adj (quadVertex a i) a.1.1.1 ∧ G.Adj (quadVertex a i) a.1.1.2 := by
  have sub := (quadBlocks_points G m (quadStep_block G m h)).1
  obtain ⟨u,v⟩ := mem_common.mp (sub (quadVertex_mem G m h i))
  exact ⟨u.symm,v.symm⟩

set_option maxRecDepth 100000 in
lemma quadVertex_avoids {a : QuadIndex V} (h : a ∈ quadSteps G m)
    {i : Fin 4} (hi : i ≠ 3) : quadVertex a i ∉ quadMarks a := by
  obtain ⟨u,v⟩ := quadVertex_adj G m h i
  simp [quadMarks,quadWitnesses,(quadVertex_inj G m h).ne hi,u.ne,v.ne]

set_option maxRecDepth 100000 in
lemma quadStep_side {a : QuadIndex V} (h : a ∈ quadSteps G m) (i : Fin 4)
    {D : Finset V} (sub : quadWitnesses a ⊆ D) :
    SeesSide G (quadVertex a 0) (quadVertex a i) (quadVertex a 1) D := by
  have ne := (quadBlocks_tag G m (quadStep_block G m h)).1
  obtain ⟨x,x'⟩ := quadVertex_adj G m h 0
  obtain ⟨p,p'⟩ := quadVertex_adj G m h i
  obtain ⟨y,y'⟩ := quadVertex_adj G m h 1
  exact ⟨_,_,ne,sub (by simp [quadWitnesses]),sub (by simp [quadWitnesses]),x,p,y,x',p',y'⟩

omit [Fintype V] in
set_option maxRecDepth 100000 in
lemma quadWitnesses_size (a : QuadIndex V) : (quadWitnesses a).card ≤ 2 := by
  exact (card_insert_le _ _).trans (by rw [card_singleton])

set_option maxRecDepth 100000 in
def quadFamily : StepFamily G (QuadIndex V) where
  S := quadSteps G m
  x a := quadVertex a 0
  y a := quadVertex a 1
  p a := quadVertex a 2
  D := quadMarks
  E := quadWitnesses
  rev := quadReverse
  flip a h := mem_product.mpr ⟨quadStep_block G m (a := a) h,mem_univ _⟩
  inv a _ := quadReverse_inv a
  rx a _ := by rw [quadVertex_reverse,Equiv.swap_apply_left]
  ry a _ := by rw [quadVertex_reverse,Equiv.swap_apply_right]
  rp a _ := by rw [quadVertex_reverse,Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  rD a _ := by
    unfold quadMarks
    rw [quadVertex_reverse,Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    rfl
  rE _ _ := rfl
  xe _ h := (quadVertex_inj G m h).ne (by decide)
  xp _ h := (quadVertex_inj G m h).ne (by decide)
  yp _ h := (quadVertex_inj G m h).ne (by decide)
  xD _ h := quadVertex_avoids G m h (by decide)
  yD _ h := quadVertex_avoids G m h (by decide)
  pD _ h := quadVertex_avoids G m h (by decide)
  sub _ _ := subset_insert _ _
  sizeD a _ := (card_insert_le _ _).trans (by have := quadWitnesses_size a; omega)
  sizeE a _ := quadWitnesses_size a
  side _ h := quadStep_side G m h 2 (Subset.rfl)
  spare a h _ _ := ⟨quadVertex a 3,Or.inl (mem_insert_self _ _),
    (quadVertex_inj G m h).ne (by decide),quadStep_side G m h 3 (subset_insert _ _)⟩

set_option maxRecDepth 100000 in
lemma quad_fixed_pair (i j : Fin 4) (ne : i ≠ j) (x y : V) :
    ((quadSteps G m).filter fun a => quadVertex a i = x ∧ quadVertex a j = y).card ≤
      m^2 * 24 := by
  have sub : ((quadSteps G m).filter fun a => quadVertex a i = x ∧ quadVertex a j = y) ⊆
      quadBlocksPair G m x y ×ˢ (univ : Finset (Equiv.Perm (Fin 4))) := by
    intro a ha
    obtain ⟨h,rfl,rfl⟩ := mem_filter.mp ha
    exact mem_product.mpr ⟨mem_filter.mpr ⟨quadStep_block G m h,quadVertex_mem G m h i,
      quadVertex_mem G m h j,(quadVertex_inj G m h).ne ne⟩,mem_univ _⟩
  refine (card_le_card sub).trans ?_
  rw [card_product,perm_four_card]
  exact Nat.mul_le_mul_right _ (quadBlocks_pair_bound G m x y)

set_option maxRecDepth 100000 in
lemma quad_fixed_other (A : Finset (QuadIndex V)) (x c : V)
    (hA : ∀ a ∈ A, a ∈ quadSteps G m ∧ x ∈ a.1.2 ∧
      ((c ∈ a.1.2 ∧ x ≠ c) ∨ c ∈ quadWitnesses a)) :
    A.card ≤ (m^2 + 2 * G.degree x * m) * 24 := by
  have sub : A ⊆ (quadBlocksPair G m x c ∪ quadBlocksWitness G m x c) ×ˢ
      (univ : Finset (Equiv.Perm (Fin 4))) := by
    intro a ha
    obtain ⟨h,hx,hc⟩ := hA a ha
    refine mem_product.mpr ⟨?_,mem_univ _⟩
    rcases hc with ⟨hc,ne⟩ | hw
    · exact mem_union_left _ (mem_filter.mpr ⟨quadStep_block G m h,hx,hc,ne⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨quadStep_block G m h,hx,
        by simpa only [quadWitnesses,mem_insert,mem_singleton] using hw⟩)
  refine (card_le_card sub).trans ?_
  rw [card_product,perm_four_card]
  exact Nat.mul_le_mul_right _ ((card_union_le _ _).trans
    (Nat.add_le_add (quadBlocks_pair_bound G m x c) (quadBlocks_witness_bound G m x c)))

set_option maxRecDepth 100000 in
theorem quad_costs (M B : ℕ) (hM : m^2 * 24 ≤ M) (hMB : M ≤ B)
    (hB : ∀ x, (m^2 + 2 * G.degree x * m) * 24 ≤ B) :
    (quadFamily G m).BoundedCosts M B := by
  constructor
  · constructor
    · intro p c
      refine le_trans (quad_fixed_other G m _ p c ?_) (hB p)
      intro a ha
      obtain ⟨h,hp,hc⟩ := mem_filter.mp ha
      change a ∈ quadSteps G m at h
      change quadVertex a 2 = p at hp
      change c ∈ insert (quadVertex a 0) (insert (quadVertex a 1) (quadWitnesses a)) at hc
      subst p
      refine ⟨h,quadVertex_mem G m h 2,?_⟩
      simp only [mem_insert] at hc
      rcases hc with rfl | rfl | hw
      · exact Or.inl ⟨quadVertex_mem G m h 0,(quadVertex_inj G m h).ne (by decide)⟩
      · exact Or.inl ⟨quadVertex_mem G m h 1,(quadVertex_inj G m h).ne (by decide)⟩
      · exact Or.inr hw
    · intro x p
      exact (quad_fixed_pair G m 0 2 (by decide) x p).trans hM
    · intro x c
      refine le_trans (quad_fixed_other G m _ x c ?_) (hB x)
      intro a ha
      obtain ⟨h,hx,hc⟩ := mem_filter.mp ha
      change a ∈ quadSteps G m at h
      change quadVertex a 0 = x at hx
      change c ∈ insert (quadVertex a 3) (quadWitnesses a) at hc
      subst x
      refine ⟨h,quadVertex_mem G m h 0,?_⟩
      rcases mem_insert.mp hc with rfl | hw
      · exact Or.inl ⟨quadVertex_mem G m h 3,(quadVertex_inj G m h).ne (by decide)⟩
      · exact Or.inr hw
  · intro x y
    exact (quad_fixed_pair G m 0 1 (by decide) x y).trans (hM.trans hMB)

set_option maxRecDepth 100000 in
theorem quad_step_family (q : ℕ) (hq : 10^110 ≤ q) (_hn : Fintype.card V = q^200)
    (hd : ∀ x, G.degree x ≤ q^101) (hc : q^398 ≤ cleanQuadMass G (q^24)) :
    ∃ (I : Type) (L : StepFamily G I), q^398 ≤ L.S.card ∧ L.BoundedCosts (q^49) (q^130) := by
  have large : 72 ≤ q := le_trans (by decide) hq
  have hp : 0 < q := by omega
  refine ⟨QuadIndex V,quadFamily G (q^24),?_,?_⟩
  · change q^398 ≤ (quadSteps G (q^24)).card
    rw [quadSteps_card]
    exact hc.trans (Nat.le_mul_of_pos_right _ (by decide))
  apply quad_costs
  · rw [← pow_mul]
    exact (Nat.mul_le_mul_left (q^48) (by omega : 24 ≤ q)).trans_eq (pow_succ q 48).symm
  · exact Nat.pow_le_pow_right hp (by decide)
  intro x
  calc
    _ ≤ (q^125 + 2 * q^101 * q^24) * 24 := by
      apply Nat.mul_le_mul_right
      apply Nat.add_le_add
      · rw [← pow_mul]
        exact Nat.pow_le_pow_right hp (by decide)
      · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hd x))
    _ = q^125 * 72 := by
      rw [mul_assoc 2,← pow_add,show 101+24=125 from rfl]
      omega
    _ ≤ q^125 * q := Nat.mul_le_mul_left _ large
    _ ≤ q^130 := by rw [← pow_succ]; exact Nat.pow_le_pow_right hp (by decide)

end
end Long713

end

section

namespace Long713

set_option maxRecDepth 100000 in
lemma step_power_margin {q c a b : ℕ} (hq : 0 < q) (hc : c ≤ q) (hab : a < b) :
    c * q^a ≤ q^b := by
  apply le_trans (Nat.mul_le_mul_right _ hc)
  rw [← pow_succ']
  exact Nat.pow_le_pow_right hq hab

set_option maxRecDepth 100000 in
theorem step_numbers_high (q m R t : ℕ) (hq : 10^110 ≤ q)
    (hm : q^23 ≤ m) (hu : m ≤ q^58) (hr : q^6 ≤ R) (ht : m*q^387*R ≤ t*2) :
    0 < t ∧ 14*q^200*(32*q^101*m*R) ≤ t ∧
      6*q^5*(q^200)^3*(8*m^2*R)*(32*q^101*m*R) ≤ t^2 := by
  have hp : 0 < q := by omega
  have hR : 0 < R := lt_of_lt_of_le (by positivity) hr
  have hM : 0 < m := lt_of_lt_of_le (by positivity) hm
  refine ⟨?_, ?_, ?_⟩
  · have : 0 < m*q^387*R := by positivity
    omega
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 by decide)
    calc
      _ = 896*q^301*(m*R) := by ring
      _ ≤ q^387*(m*R) :=
        Nat.mul_le_mul_right _ (step_power_margin hp (by omega) (by decide))
      _ = m*q^387*R := by ring
      _ ≤ _ := ht
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by decide)
    calc
      _ = (6144*q^706*m)*(m^2*R^2) := by ring
      _ ≤ (6144*q^706*q^58)*(m^2*R^2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)
      _ = 6144*q^764*(m^2*R^2) := by ring
      _ ≤ q^774*(m^2*R^2) :=
        Nat.mul_le_mul_right _ (step_power_margin hp (by omega) (by decide))
      _ = (m*q^387*R)^2 := by ring
      _ ≤ (t*2)^2 := Nat.pow_le_pow_left ht 2
      _ = _ := by ring

set_option maxRecDepth 100000 in
theorem step_numbers_cross (q R t : ℕ) (hq : 10^110 ≤ q)
    (hr : q^6 ≤ R) (ht : q^397*R ≤ t*2) :
    0 < t ∧ 14*q^200*(32*q^101*q^24*R) ≤ t ∧
      6*q^5*(q^200)^3*(8*(q^24)^2*R)*(32*q^101*q^24*R) ≤ t^2 := by
  have hp : 0 < q := by omega
  have hR : 0 < R := lt_of_lt_of_le (by positivity) hr
  refine ⟨?_, ?_, ?_⟩
  · have : 0 < q^397*R := by positivity
    omega
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 by decide)
    calc
      _ = 896*q^325*R := by ring
      _ ≤ q^397*R := Nat.mul_le_mul_right _ (step_power_margin hp (by omega) (by decide))
      _ ≤ _ := ht
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by decide)
    calc
      _ = 6144*q^778*R^2 := by ring
      _ ≤ q^794*R^2 := Nat.mul_le_mul_right _ (step_power_margin hp (by omega) (by decide))
      _ = (q^397*R)^2 := by ring
      _ ≤ (t*2)^2 := Nat.pow_le_pow_left ht 2
      _ = _ := by ring

set_option maxRecDepth 100000 in
theorem step_numbers_small (q t : ℕ) (hq : 10^110 ≤ q) (ht : q^398 ≤ t) :
    0 < t ∧ 14*q^200*q^130 ≤ t ∧ 6*q^5*(q^200)^3*q^49*q^130 ≤ t^2 := by
  have hp : 0 < q := by omega
  refine ⟨lt_of_lt_of_le (by positivity) ht, ?_, ?_⟩
  · calc
      _ = 14*q^330 := by ring
      _ ≤ q^398 := step_power_margin hp (by omega) (by decide)
      _ ≤ _ := ht
  · calc
      _ = 6*q^784 := by ring
      _ ≤ q^796 := step_power_margin hp (by omega) (by decide)
      _ = (q^398)^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left ht 2

end Long713

end
