import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Cover

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS
open SimpleGraph

section Match
variable {A B : Type} [Finite B] (J : B → Finset A)

def Separated (D : Finset B) : Prop :=
  ∀ b ∈ D, ∀ c ∈ D, b ≠ c → Disjoint (J b) (J c)

def Eligible (W : Set B) (D : Finset B) : Prop := ↑D ⊆ W ∧ Separated J D

omit [Finite B] in
theorem eligible_subset {W : Set B} {C D : Finset B} (hc : C ⊆ D)
    (h : Eligible J W D) : Eligible J W C :=
  ⟨fun _ hx => h.1 (hc hx),fun b hb c hc' => h.2 b (hc hb) c (hc hc')⟩

theorem maxEligible (W : Set B) :
    ∃ D, Eligible J W D ∧ ∀ C, Eligible J W C → C.card ≤ D.card := by
  classical
  let := Fintype.ofFinite B
  let S := Finset.univ.filter (Eligible J W)
  have ne : S.Nonempty := by
    refine ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    simp [Eligible,Separated]
  obtain ⟨D,hd,h⟩ := S.exists_max_image Finset.card ne
  exact ⟨D,(Finset.mem_filter.mp hd).2,fun C hc =>
    h C (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩)⟩

noncomputable def mat (W : Set B) : ℕ := (maxEligible J W).choose.card

theorem matWitness (W : Set B) : ∃ D, Eligible J W D ∧ D.card = mat J W :=
  ⟨_,(maxEligible J W).choose_spec.1,rfl⟩

theorem matBound {W : Set B} {D : Finset B} (h : Eligible J W D) :
    D.card ≤ mat J W := (maxEligible J W).choose_spec.2 D h

theorem matMono : Monotone (mat J) := by
  intro U W h
  obtain ⟨D,hd,e⟩ := matWitness J U
  rw [← e]
  exact matBound J ⟨hd.1.trans h,hd.2⟩

theorem matSub (U W : Set B) : mat J (U ∪ W) ≤ mat J U + mat J W := by
  classical
  obtain ⟨D,hd,e⟩ := matWitness J (U ∪ W)
  rw [← e,← D.card_filter_add_card_filter_not (fun b => b ∈ U)]
  apply Nat.add_le_add <;> apply matBound <;> constructor
  · exact fun _ h => (Finset.mem_filter.mp h).2
  · exact (eligible_subset J (Finset.filter_subset _ _) hd).2
  · intro b hb
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hb
    exact (hd.1 hm).resolve_left hn
  · exact (eligible_subset J (Finset.filter_subset _ _) hd).2

theorem matCard (U : Set B) : mat J U ≤ U.ncard := by
  obtain ⟨D,hd,e⟩ := matWitness J U
  rw [← e,← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard hd.1

theorem matShort (t : ℕ) (U : Set B) (h : t < mat J U) :
    ∃ D ⊆ U, Set.ncard D ≤ t+1 ∧ t < mat J D := by
  obtain ⟨D,hd,e⟩ := matWitness J U
  obtain ⟨C,hc,eq⟩ := Finset.exists_subset_card_eq (s := D)
    (show t+1 ≤ D.card by omega)
  have he := eligible_subset J hc hd
  exact ⟨↑C,he.1,by simp [eq],lt_of_lt_of_le (show t < C.card by omega)
    (matBound J ⟨Set.Subset.refl _,he.2⟩)⟩

end Match

variable {g : Graph} {r d h σ : ℕ} {p : Blocks g r} {A : Type}

namespace Blocks
variable (p : Blocks g r)
def slice (i : Fin r) (x : g.V) : Set p.B := {b | g.G.Adj x (p.pos (b,i))}

 

noncomputable def atPosition (U : Set g.V) (sub : U ⊆ p.X) (i : Fin r)
    (W : Set p.B) (J : p.B → Finset A) : Blocks g 1 := by
  classical
  letI := p.fin
  let emb : W × Fin 1 ↪ g.V := ⟨fun bi => p.pos (bi.1.val,i),by
    intro x y e
    exact Prod.ext (Subtype.ext (congrArg Prod.fst (p.pos.injective e)))
      (Subsingleton.elim _ _)⟩
  exact ⟨U,W,inferInstance,emb,fun z e => p.outside _ (sub e),
    fun _ a b => p.independent i a.val b.val,
    mat (fun b : W => J b), matMono _, matSub _, matCard _⟩

theorem posRegular {w : ℕ → ℕ} (reg : p.Regular σ w)
    (U : Set g.V) (sub : U ⊆ p.X) (i : Fin r) (W : Set p.B) (J : p.B → Finset A) :
    (p.atPosition U sub i W J).Regular σ (fun t => t+1) := by
  have := p.fin
  constructor
  · intro x hx
    refine le_trans (chi_mono _ ?_) (reg.1 x (sub hx))
    rintro y ⟨hy,b,⟨_,hx'⟩,⟨_,hy'⟩⟩
    exact ⟨sub hy,b.val,⟨i,hx'⟩,i,hy'⟩
  constructor
  · intro S j
    let q := p.atPosition U sub i W J
    have e : q.rows S \ q.rowsAt S j = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro y ⟨⟨hy,b,hb,_,hadj⟩,no⟩
      exact no ⟨hy,b,hb,hadj⟩
    rw [e,chi_zero]
    exact Nat.zero_le _
  · exact matShort (fun b : W => J b)
end Blocks

 

structure TopPools (p : Blocks g r) (U : Set g.V) (W : Set p.B) (i : Fin r)
    (J : p.B → Finset A) (d h M : ℕ) where
  tree : Full d h ↪g g.G
  top : Finset p.B
  inside : (top : Set p.B) ⊆ W
  small : top.card ≤ Nat.card (Addr d h)
  layout : ∀ u, tree u ∈ U ∨ ∃ b ∈ top, tree u = p.pos (b,i)
  leaves : ∀ u : Addr d h, u.val.length = h → tree u ∈ U
  choices : ∀ u : Addr d h, u.val.length = h → ∃ D : Finset p.B,
    M < D.card ∧ Separated J D ∧ ∀ b ∈ D, b ∈ W ∧ b ∉ top ∧
      ∀ y ∈ Set.range tree ∩ U, g.G.Adj y (p.pos (b,i)) ↔ y = tree u

namespace Blocks
variable (p : Blocks g r)

theorem sliceLarge (U : Set g.V) (sub : U ⊆ p.X) (W : Set p.B)
    (i : Fin r) (J : p.B → Finset A) (x : g.V) [Finite p.B] :
    mat J (W ∩ p.slice i x) ≤
      (p.atPosition U sub i W J).ρ ((p.atPosition U sub i W J).support x) := by
  classical
  obtain ⟨D,hd,e⟩ := matWitness J (W ∩ p.slice i x)
  let toW : D ↪ W := ⟨fun b => ⟨b.val,(hd.1 b.property).1⟩,
    fun _ _ e => Subtype.ext (congrArg (fun b : W => b.val) e)⟩
  have count : (Finset.univ.map toW).card = mat J (W ∩ p.slice i x) := by simp [e]
  rw [← count]
  apply matBound
  constructor
  · intro z hz
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hz
    exact ⟨0,(hd.1 b.property).2⟩
  · intro b hb c hc ne
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨c,_,rfl⟩ := Finset.mem_map.mp hc
    exact hd.2 _ b.property _ c.property fun eq => ne (congrArg toW (Subtype.ext eq))

theorem liftPools (U : Set g.V) (sub : U ⊆ p.X) (W : Set p.B)
    (i : Fin r) (J : p.B → Finset A) (M : ℕ)
    (res : (p.atPosition U sub i W J).Result d h (M + Nat.card (Addr d h))) :
    Nonempty (TopPools p U W i J d h M) := by
  classical
  let := p.fin
  let := Fintype.ofFinite (Addr d h)
  let := Fintype.ofFinite p.B
  obtain ⟨_,f,inside,private'⟩ := res
  let S := Finset.univ.filter (fun b : p.B => b ∈ W ∧ p.pos (b,i) ∈ Set.range f)
  have topCard : S.card ≤ Nat.card (Addr d h) := by
    have eq : (Finset.univ.image f).card = Nat.card (Addr d h) := by
      rw [Finset.card_image_of_injective _ f.injective,Finset.card_univ,Nat.card_eq_fintype_card]
    rw [← eq]
    apply Finset.card_le_card_of_injOn (fun b => p.pos (b,i))
    · intro b hb
      obtain ⟨x,hx⟩ := (Finset.mem_filter.mp hb).2.2
      exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,hx⟩
    · exact fun _ _ _ _ e => congrArg Prod.fst (p.pos.injective e)
  refine ⟨⟨f,S,fun _ hb => (Finset.mem_filter.mp hb).2.1,topCard,?_,
    fun u hu => (private' u hu).1,?_⟩⟩
  · intro u
    rcases inside u with hu | ⟨b,hb⟩
    · exact Or.inl hu
    · exact Or.inr ⟨b.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,b.property,u,hb⟩,hb⟩
  · intro u hu
    let q := p.atPosition U sub i W J
    let T : Set W := q.kept (Set.range f ∩ U) (f u)
    have high : M + Nat.card (Addr d h) < mat (fun b : W => J b) T := (private' u hu).2
    obtain ⟨D,hd,ed⟩ := matWitness (fun b : W => J b) T
    let B := D.map (Function.Embedding.subtype _)
    have count : B.card = D.card := Finset.card_map _
    have dis : Separated J B := by
      intro b hb c hc ne
      obtain ⟨b,mb,rfl⟩ := Finset.mem_map.mp hb
      obtain ⟨c,mc,rfl⟩ := Finset.mem_map.mp hc
      exact hd.2 b mb c mc fun e => ne (congrArg Subtype.val e)
    refine ⟨B \ S,?_,?_,?_⟩
    · have := Finset.le_card_sdiff S B
      omega
    · exact fun b hb c hc => dis b (Finset.mem_sdiff.mp hb).1 c (Finset.mem_sdiff.mp hc).1
    · intro b hb
      obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp hb
      obtain ⟨b,mb,rfl⟩ := Finset.mem_map.mp hb
      refine ⟨b.property,hn,?_⟩
      intro y hy
      have hkeep : b ∈ q.kept (Set.range f ∩ U) (f u) := hd.1 mb
      constructor
      · intro adj
        exact by_contra fun ne => hkeep.2 y hy ne ⟨0,adj⟩
      · rintro rfl
        obtain ⟨j,hj⟩ := hkeep.1
        exact hj

end Blocks

theorem topThreshold {F : Graph → Prop} (hd : 2 ≤ d) (c : Cover F h) (σ M : ℕ) :
    ∃ n, ∀ g, F g → ∀ (r : ℕ) (p : Blocks g r) [Finite p.B] (w : ℕ → ℕ),
      p.Regular σ w → ∀ U ⊆ p.X, ∀ (i : Fin r) (W : Set p.B) {A : Type} (J : p.B → Finset A),
        n < χ g.G U → (∀ x ∈ U, n < mat J (W ∩ p.slice i x)) →
        Nonempty (TopPools p U W i J d h M) := by
  obtain ⟨n,hn⟩ := c d hd 1 Nat.zero_lt_one σ (M + Nat.card (Addr d h)) (fun t => t+1)
  refine ⟨n,?_⟩
  intro g hg r p _ w reg U sub i W A J big quality
  apply p.liftPools U sub W i J M
  exact hn g hg _ (p.posRegular reg U sub i W J) big
    (fun x hx => lt_of_lt_of_le (quality x hx) (p.sliceLarge U sub W i J x))

 
theorem commonChoice {t q : ℕ} (hr : 0 < r) (ht : r*2*q ≤ t)
    (f : Fin t → Fin r × Bool) :
    ∃ z : Fin r × Bool, ∃ D : Finset (Fin t), q ≤ D.card ∧ ∀ j ∈ D, f j = z := by
  classical
  let L := fun z => Finset.univ.filter (fun i => f i = z)
  by_cases h : q = 0
  · exact ⟨(⟨0,hr⟩,false),∅,by simp [h],by simp⟩
  by_contra! bad
  have bound (z) : (L z).card ≤ q-1 := by
    by_contra! lt
    obtain ⟨i,hi,ne⟩ := bad z (L z) (by omega)
    exact ne (Finset.mem_filter.mp hi).2
  have exactCard : Finset.univ.biUnion L = Finset.univ := by
    ext i
    simp only [Finset.mem_biUnion,Finset.mem_univ,true_and]
    exact iff_true_intro ⟨f i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have le := RoundData.sizeUnion Finset.univ L _ bound
  rw [exactCard,Finset.card_univ,Finset.card_univ,Fintype.card_fin,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool] at le
  exact (Nat.mul_lt_mul_of_pos_left (show q-1 < q by omega)
    (show 0 < r*2 by omega)).not_ge (ht.trans le)

 

theorem kappaPartition {I : Type} [Fintype I] (p : Blocks g r)
    (W : Set p.B) (U : Set g.V) (label : p.B → I) (b : ℕ)
    (big : Fintype.card I*b < p.κ W U) :
    ∃ i : I, b < p.κ {z | z ∈ W ∧ label z = i} U := by
  classical
  by_contra! low
  let S := fun D : Finset I => {z | z ∈ W ∧ label z ∈ D}
  have bound (D : Finset I) : p.κ (S D) U ≤ D.card*b := by
    induction D using Finset.induction_on with
    | empty =>
      have e : S ∅ = ∅ := by ext; simp [S]
      rw [e]
      exact (p.kappa_rows _ _).trans (by simp [chi_zero])
    | @insert i D hi ih =>
      have inc : S (insert i D) ⊆ S D ∪ {z | z ∈ W ∧ label z = i} := by
        rintro z ⟨hz,hl⟩
        rcases Finset.mem_insert.mp hl with e|mem
        · exact Or.inr ⟨hz,e⟩
        · exact Or.inl ⟨hz,mem⟩
      rw [Finset.card_insert_of_notMem hi,Nat.succ_mul]
      exact (p.kappa_mono inc (Set.Subset.refl _)).trans
        ((p.kappa_subadd _ _ _).trans (Nat.add_le_add ih (low i)))
  have e : S Finset.univ = W := by ext; simp [S]
  have h := bound Finset.univ
  rw [e,Finset.card_univ] at h
  exact big.not_ge h

abbrev ChoiceLabel (r t : ℕ) := (Fin r × Bool) × Finset (Fin t)

theorem commonLarge {t q : ℕ} (hr : 0 < r) (ht : r*2*q ≤ t)
    (p : Blocks g r) (W : Set p.B) (U : Set g.V)
    (f : p.B → Fin t → Fin r × Bool) (b : ℕ)
    (big : Fintype.card (ChoiceLabel r t)*b < p.κ W U) :
    ∃ W' ⊆ W, b < p.κ W' U ∧
      ∃ z : Fin r × Bool, ∃ D : Finset (Fin t), q ≤ D.card ∧
        ∀ x ∈ W', ∀ j ∈ D, f x j = z := by
  classical
  choose z D large same using fun x => commonChoice hr ht (f x)
  obtain ⟨i,h⟩ := kappaPartition p W U (fun x => (z x,D x)) b big
  let W' := {x | x ∈ W ∧ (z x,D x) = i}
  have ne : W'.Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro e
    have h' : b < p.κ W' U := h
    rw [e] at h'
    exact h'.not_ge ((p.kappa_rows _ _).trans (by simp [chi_zero]))
  obtain ⟨x,hx⟩ := ne
  refine ⟨W',fun _ h => h.1,h,z x,D x,large x,?_⟩
  intro y hy j hj
  have eq : (z y,D y) = (z x,D x) := hy.2.trans hx.2.symm
  obtain ⟨hz,hd⟩ := Prod.mk.inj eq
  rw [← hz]
  exact same y j (hd.symm ▸ hj)

def Homogeneous {t : ℕ} (p : Blocks g r) (label : p.B → Fin t → Fin r × Bool)
    (W : Set p.B) (z : Fin r × Bool) (D : Finset (Fin t)) : Prop :=
  ∀ x ∈ W, ∀ j ∈ D, label x j = z

 


theorem matchingRows (p : Blocks g r) [Finite p.B]
    (J : p.B → Finset A) (U : Set g.V) (W : Set p.B) (i : Fin r) (n b : ℕ)
    (big : n+b < p.κ W U)
    (good : p.κ W {x | x ∈ U ∧ mat J (W ∩ p.slice i x) ≤ n} ≤ b) :
    ∃ Y ⊆ U, n < χ g.G Y ∧ ∀ x ∈ Y, n < mat J (W ∩ p.slice i x) := by
  let Y := {x | x ∈ U ∧ n < mat J (W ∩ p.slice i x)}
  let L := {x | x ∈ U ∧ mat J (W ∩ p.slice i x) ≤ n}
  have sub : U ⊆ Y ∪ L := fun x hx =>
    (lt_or_ge n (mat J (W ∩ p.slice i x))).imp (fun ht => ⟨hx,ht⟩) (fun ht => ⟨hx,ht⟩)
  refine ⟨Y,fun x hx => hx.1, ?_,fun x hx => hx.2⟩
  have low : p.κ W Y ≤ χ g.G Y :=
    (p.kappa_rows _ _).trans (chi_mono _ fun _ h => h.1)
  exact lt_of_not_ge fun h => big.not_ge
    ((p.kappa_mono (Set.Subset.refl _) sub).trans
      ((p.kappa_subadd_rows _ _ _).trans (Nat.add_le_add (low.trans h) good)))

 


theorem commonPools {F : Graph → Prop} (hd : 2 ≤ d) (c : Cover F h) (σ M : ℕ) :
    ∃ n, ∀ g, F g → ∀ (r : ℕ) (p : Blocks g r) [Finite p.B] (w : ℕ → ℕ),
      p.Regular σ w → ∀ U ⊆ p.X, ∀ (W : Set p.B) {A : Type} (J : p.B → Finset A)
      (t q b : ℕ) (label : p.B → Fin t → Fin r × Bool),
      0 < r → r*2*q ≤ t → Fintype.card (ChoiceLabel r t)*(n+b) < p.κ W U →
      (∀ W' ⊆ W, ∀ (z : Fin r × Bool) (D : Finset (Fin t)),
        q ≤ D.card → Homogeneous p label W' z D →
        p.κ W' {x | x ∈ U ∧ mat J (W' ∩ p.slice z.1 x) ≤ n} ≤ b) →
      ∃ W' ⊆ W, ∃ Y ⊆ U, ∃ (z : Fin r × Bool) (D : Finset (Fin t)),
        q ≤ D.card ∧ Homogeneous p label W' z D ∧
        Nonempty (TopPools p Y W' z.1 J d h M) := by
  obtain ⟨n,hn⟩ := topThreshold hd c σ M
  refine ⟨n,?_⟩
  intro g hg r p _ w reg U sub W A J t q b label hr ht big good
  obtain ⟨W',hw,large,z,D,hd',flat⟩ := commonLarge hr ht p W U label (n+b) big
  obtain ⟨Y,hy,by',quality⟩ := matchingRows p J U W' z.1 n b large (good W' hw z D hd' flat)
  exact ⟨W',hw,Y,hy,z,D,hd',flat,hn _ hg _ _ w reg Y (hy.trans sub) z.1 W' J by' quality⟩

 


theorem traceLoss (p : Blocks g r) [Finite p.B] (J : p.B → Finset A)
    (W : Set p.B) (U : Set g.V) (s e : ℕ)
    (width : ∀ b, (J b).card ≤ s) (ne : ∀ b ∈ W, (J b).Nonempty)
    (trace : ∀ a, p.κ {b | b ∈ W ∧ a ∈ J b} U ≤ e) :
    p.κ W U ≤ mat J W * s * e := by
  classical
  obtain ⟨D,hd,he⟩ := matWitness J W
  let S := D.biUnion J
  have hit (b) (hb : b ∈ W) : ¬ Disjoint (J b) S := by
    intro dis
    have nmem : b ∉ D := by
      intro mem
      obtain ⟨x,hx⟩ := ne b hb
      exact Finset.disjoint_left.mp dis hx (Finset.mem_biUnion.mpr ⟨b,mem,hx⟩)
    have valid : Eligible J W (insert b D) := by
      constructor
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl|hx
        · exact hb
        · exact hd.1 hx
      · intro i hi j hj ij
        rcases Finset.mem_insert.mp hi with rfl|mi <;>
          rcases Finset.mem_insert.mp hj with rfl|mj
        · exact (ij rfl).elim
        · exact dis.mono_right (Finset.subset_biUnion_of_mem J mj)
        · exact (dis.mono_right (Finset.subset_biUnion_of_mem J mi)).symm
        · exact hd.2 i mi j mj ij
    have bound := matBound J valid
    rw [Finset.card_insert_of_notMem nmem,he] at bound
    omega
  let V := fun T : Finset A => {b | b ∈ W ∧ ¬ Disjoint (J b) T}
  have bound (T : Finset A) : p.κ (V T) U ≤ T.card*e := by
    induction T using Finset.induction_on with
    | empty =>
      have ev : V ∅ = ∅ := by ext; simp [V]
      rw [ev]
      exact (p.kappa_rows _ _).trans (by simp [chi_zero])
    | @insert x T hn ih =>
      have inc : V (insert x T) ⊆ V T ∪ {b | b ∈ W ∧ x ∈ J b} := by
        rintro b ⟨hb,ht⟩
        obtain ⟨a,ha,ha'⟩ := Finset.not_disjoint_iff.mp ht
        rcases Finset.mem_insert.mp ha' with rfl|ha'
        · exact Or.inr ⟨hb,ha⟩
        · exact Or.inl ⟨hb,Finset.not_disjoint_iff.mpr ⟨a,ha,ha'⟩⟩
      rw [Finset.card_insert_of_notMem hn,Nat.succ_mul]
      exact (p.kappa_mono inc (Set.Subset.refl _)).trans
        ((p.kappa_subadd _ _ _).trans (Nat.add_le_add ih (trace x)))
  have inc : W ⊆ V S := fun b hb => ⟨hb,hit b hb⟩
  rw [← he]
  exact (p.kappa_mono inc (Set.Subset.refl _)).trans ((bound S).trans
    (Nat.mul_le_mul_right e (RoundData.sizeUnion D J s width)))

theorem commonStarPool {t q : ℕ} (hr : 0 < r) (ht : r*2*q ≤ t)
    (p : Blocks g r) [Finite p.B] (W : Set p.B) (U : Set g.V)
    (J : p.B → Finset A) (label : p.B → Fin t → Fin r × Bool) (s e M : ℕ)
    (width : ∀ b, (J b).card ≤ s) (ne : ∀ b ∈ W, (J b).Nonempty)
    (trace : ∀ a, p.κ {b | b ∈ W ∧ a ∈ J b} U ≤ e)
    (big : Fintype.card (ChoiceLabel r t)*(M*s*e) < p.κ W U) :
    ∃ P : Finset p.B, ↑P ⊆ W ∧ M < P.card ∧ Separated J P ∧
      ∃ z : Fin r × Bool, ∃ D : Finset (Fin t), q ≤ D.card ∧ Homogeneous p label P z D := by
  obtain ⟨W',sub,high,z,D,hd,flat⟩ := commonLarge hr ht p W U label _ big
  have trace' (a) : p.κ {b | b ∈ W' ∧ a ∈ J b} U ≤ e :=
    le_trans (p.kappa_mono (W' := {b | b ∈ W ∧ a ∈ J b}) (fun b hb => ⟨sub hb.1,hb.2⟩) (Set.Subset.refl _)) (trace a)
  obtain ⟨P,hP,eq⟩ := matWitness J W'
  refine ⟨P,hP.1.trans sub,?_,hP.2,z,D,hd,fun b hb => flat b (hP.1 hb)⟩
  rw [eq]
  exact lt_of_not_ge fun h => high.not_ge
    ((traceLoss p J W' U s e width (fun b hb => ne b (sub hb)) trace').trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)))

 





structure StarSurvivors {F : Graph → Prop} {σ K : ℕ} {w : ℕ → ℕ}
    (s : FailedC F (d+1) 1 r σ K w) (k : ℕ) where
  j : ℕ
  t : ℕ
  rounds : r*2*(k+d).choose k ≤ t
  W : Set (s.p j).B
  U : Set (s.g j).V
  A : Type
  J : (s.p j).B → Finset A
  label : (s.p j).B → Fin t → Fin r × Bool
  len : ℕ
  e : ℕ
  M : ℕ
  width : ∀ b, (J b).card ≤ len
  names : ∀ b ∈ W, (J b).Nonempty
  trace : ∀ a, (s.p j).κ {b | b ∈ W ∧ a ∈ J b} U ≤ e
  large : Fintype.card (ChoiceLabel r t)*(M*len*e) < (s.p j).κ W U
  assemble : ∀ P : Finset (s.p j).B, ↑P ⊆ W → M < P.card → Separated J P →
    ∀ (z : Fin r × Bool) (D : Finset (Fin t)), (k+d).choose k ≤ D.card →
    Homogeneous (s.p j) label P z D →
      ∃ a : RoundData (s.p j) ((k+d).choose k) 1 K,
        a.position = z.1 ∧ (∀ i, a.pool i = P) ∧ (∀ i, a.leaf i) ∧ a.Kinds

structure HighSurvivors {F : Graph → Prop} {σ K : ℕ} {w : ℕ → ℕ}
    (s : FailedC F d (h+2) r σ K w) (M n : ℕ) where
  j : ℕ
  t : ℕ
  rounds : r*2*d^(h+2) ≤ t
  W : Set (s.p j).B
  U : Set (s.g j).V
  sub : U ⊆ (s.p j).X
  A : Type
  J : (s.p j).B → Finset A
  label : (s.p j).B → Fin t → Fin r × Bool
  b : ℕ
  large : Fintype.card (ChoiceLabel r t)*(n+b) < (s.p j).κ W U
  good : letI := (s.p j).fin
         ∀ W' ⊆ W, ∀ (z : Fin r × Bool) (D : Finset (Fin t)), d^(h+2) ≤ D.card →
           Homogeneous (s.p j) label W' z D →
           (s.p j).κ W' {x | x ∈ U ∧ mat J (W' ∩ (s.p j).slice z.1 x) ≤ n} ≤ b
  assemble : ∀ W' ⊆ W, ∀ Y ⊆ U, ∀ (z : Fin r × Bool) (D : Finset (Fin t)),
    d^(h+2) ≤ D.card → Homogeneous (s.p j) label W' z D →
    ∀ top : TopPools (s.p j) Y W' z.1 J d h M,
      ∃ u m, ∃ a : RoundData (s.p j) u m K, a.position = z.1 ∧ a.top = top.top ∧
        a.Kinds ∧ Nonempty (a.Template d (h+2)) ∧
        ∀ l l', a.leaf l → ∀ b ∈ a.pool (a.owner l), ∀ c ∈ a.pool (a.owner l'),
          ¬ (s.g j).G.Adj (a.value l b) (a.value l' c)

structure RecordConstruction (F : Graph → Prop) (k : ℕ) : Prop where
  low : ∀ d : ℕ, 2 ≤ d+1 → ∀ r : ℕ, 0 < r → ∀ σ K w,
    ∀ s : FailedC F (d+1) 1 r σ K w, s.Escape → Vertex F 1 → Cover F 0 →
      Nonempty (StarSurvivors s k)
  high : ∀ h d : ℕ, 2 ≤ d → ∀ r : ℕ, 0 < r → ∀ σ K w,
    ∀ s : FailedC F d (h+2) r σ K w, s.Escape →
      Vertex F (h+2) → Vertex F h → Cover F (h+1) → Cover F h →
      ∃ M, ∀ n, Nonempty (HighSurvivors s M n)

theorem extractFromRecords {F : Graph → Prop} {k : ℕ}
    (recData : RecordConstruction F k) : ExtractRounds F k := by
  constructor
  · intro d hd r hr σ K w s esc v c
    obtain ⟨a⟩ := recData.low d hd r hr σ K w s esc v c
    let := (s.p a.j).fin
    obtain ⟨P,hp,big,sep,z,D,hD,flat⟩ := commonStarPool hr a.rounds (s.p a.j) a.W a.U
      a.J a.label a.len a.e a.M a.width a.names a.trace a.large
    obtain ⟨R,_,_,leaf,kinds⟩ := a.assemble P hp big sep z D hD flat
    exact ⟨a.j,_,le_rfl,R,leaf,kinds⟩
  · intro h d hd r hr σ K w s esc v v' c c'
    obtain ⟨M,req⟩ := recData.high h d hd r hr σ K w s esc v v' c c'
    obtain ⟨n,ready⟩ := commonPools hd c' σ M
    obtain ⟨a⟩ := req n
    let := (s.p a.j).fin
    obtain ⟨W',hw,Y,hy,z,D,hD,flat,⟨top⟩⟩ := ready _ (s.member a.j) r _ w
      (s.reg a.j) a.U a.sub a.W a.J _ _ _ a.label hr a.rounds a.large a.good
    obtain ⟨u,m,R,_,_,kind,template,del⟩ := a.assemble W' hw Y hy z D hD flat top
    exact ⟨a.j,u,m,R,kind,template,del⟩
end GS
