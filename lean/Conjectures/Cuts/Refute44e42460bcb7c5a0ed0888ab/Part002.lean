import Mathlib
import Conjectures.Cuts.Refute44e42460bcb7c5a0ed0888ab.Part001

/- Vendored from the open-math-agents registry (Apache-2.0): github.com/lefttosolve2/open-math-agents
   file proofs/Erdos713.erdos_713.parts.i.lean, PR 266490 by jsk1004ha (head 894b82023a149da3f5fe50ded2ecc17828eb83ea,
   merged into main as 349cb6593b810f34beb1ed69f1a1ff8c1073db11 on 2026-12-12). Mathematics: Wang and Zhao,
   A Turan number with no asymptotic leading coefficient, hexagonmath 2612.00389; Janzer and Sudakov, Forum Math Sigma 12 (2024).
   Changes: comments removed, the final wrapper over the upstream statement removed, a few identifiers renamed for the
   static guard, split into parts. -/

section

open SimpleGraph Finset
open scoped Classical
namespace Long713

variable {V : Type*} [DecidableEq V]

set_option maxRecDepth 100000 in
structure QuadPacking (W : Finset V) (F : Finset (Finset V)) : Prop where
  four : F ⊆ W.powersetCard 4
  unique_pair : ∀ Q ∈ F, ∀ Q' ∈ F, ∀ T : Finset V,
    T.card = 2 → T ⊆ Q → T ⊆ Q' → Q = Q'

set_option maxRecDepth 100000 in
theorem exists_quad_cover (W : Finset V) :
    ∃ F : Finset (Finset V), QuadPacking W F ∧
      ∀ Q ∈ W.powersetCard 4, ∃ Q' ∈ F, ∃ T ∈ Q'.powersetCard 2, T ⊆ Q := by
  let S := (W.powersetCard 4).powerset.filter (QuadPacking W)
  have h0 : ∅ ∈ S := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    ⟨empty_subset _,by simp⟩⟩
  obtain ⟨F,hF,hmax⟩ := exists_max_image S Finset.card ⟨∅,h0⟩
  have pack := (mem_filter.mp hF).2
  refine ⟨F,pack,?_⟩
  intro Q hQ
  by_cases yes : Q ∈ F
  · obtain ⟨T,sub,ct⟩ := exists_subset_card_eq (show 2 ≤ Q.card by
      rw [(mem_powersetCard.mp hQ).2]; decide)
    exact ⟨Q,yes,T,mem_powersetCard.mpr ⟨sub,ct⟩,sub⟩
  by_contra nhit
  have sub : insert Q F ⊆ W.powersetCard 4 := insert_subset hQ pack.four
  have larger : insert Q F ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr sub,sub,?_⟩
    intro A hA B hB T ct ha hb
    rcases mem_insert.mp hA with rfl | a <;> rcases mem_insert.mp hB with rfl | b
    · rfl
    · exact False.elim (nhit ⟨B,b,T,mem_powersetCard.mpr ⟨hb,ct⟩,ha⟩)
    · exact False.elim (nhit ⟨A,a,T,mem_powersetCard.mpr ⟨ha,ct⟩,hb⟩)
    · exact pack.unique_pair _ a _ b _ ct ha hb
  have h := hmax _ larger
  rw [card_insert_of_notMem yes] at h
  exact Nat.not_succ_le_self _ h

set_option maxRecDepth 100000 in
noncomputable def packedQuads (W : Finset V) : Finset (Finset V) :=
  (exists_quad_cover W).choose

set_option maxRecDepth 100000 in
theorem packedQuads_spec (W : Finset V) : QuadPacking W (packedQuads W) :=
  (exists_quad_cover W).choose_spec.1

set_option maxRecDepth 100000 in
theorem packedQuads_pair_count (W : Finset V) (hw : 4 ≤ W.card) :
    W.card.choose 2 ≤ (packedQuads W).card * 36 := by
  let F := packedQuads W
  let used := F.biUnion fun Q => Q.powersetCard 2
  let R := fun Q T : Finset V => T ⊆ Q
  have hit (Q) (hQ : Q ∈ W.powersetCard 4) : 1 ≤ (used.bipartiteAbove R Q).card := by
    obtain ⟨B,hB,T,hT,sub⟩ := (exists_quad_cover W).choose_spec.2 Q hQ
    exact card_pos.mpr ⟨T,(mem_bipartiteAbove R).mpr
      ⟨mem_biUnion.mpr ⟨B,hB,hT⟩,sub⟩⟩
  have cap (T) (hT : T ∈ used) :
      ((W.powersetCard 4).bipartiteBelow R T).card ≤ (W.card-2).choose (4-2) := by
    obtain ⟨B,hB,hT'⟩ := mem_biUnion.mp hT
    obtain ⟨sub,ct⟩ := mem_powersetCard.mp hT'
    have htw := sub.trans (mem_powersetCard.mp ((packedQuads_spec W).four hB)).1
    change ((W.powersetCard 4).filter (T ⊆ ·)).card ≤ _
    rw [card_filter_powersetCard_subset T W 4 htw (by omega),ct]
  have hc := card_mul_le_card_mul R hit cap
  rw [card_powersetCard,mul_one] at hc
  have hu : used.card ≤ F.card * 6 := by
    calc
      _ ≤ ∑ Q ∈ F, (Q.powersetCard 2).card := card_biUnion_le
      _ = ∑ _Q ∈ F, (6 : ℕ) := by
        refine sum_congr rfl fun Q hQ => ?_
        rw [card_powersetCard, (mem_powersetCard.mp ((packedQuads_spec W).four hQ)).2]
        decide
      _ = _ := by simp only [sum_const,smul_eq_mul]
  have hr : W.card.choose 2 ≤ used.card * Nat.choose 4 2 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (show 4-2 ≤ W.card-2 by omega))
    rw [← Nat.choose_mul (show 2 ≤ 4 by decide),mul_right_comm used.card]
    exact Nat.mul_le_mul_right _ hc
  calc
    _ ≤ _ := hr
    _ ≤ F.card * 6 * Nat.choose 4 2 := Nat.mul_le_mul_right _ hu
    _ = _ := by rw [mul_assoc]; rfl

set_option maxRecDepth 100000 in
theorem packedQuads_count (W : Finset V) (hw : 4 ≤ W.card) :
    W.card * (W.card - 1) ≤ 72 * (packedQuads W).card := by
  have hc := Nat.mul_le_mul_left (Nat.factorial 2) (packedQuads_pair_count W hw)
  rw [← Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_succ, Nat.descFactorial_one] at hc
  rw [mul_comm]
  have hf : Nat.factorial 2 = 2 := rfl
  rw [hf] at hc
  omega

set_option maxRecDepth 100000 in
lemma packedQuads_square (W : Finset V) (hw : 4 ≤ W.card) :
    W.card ^ 2 ≤ 96 * (packedQuads W).card := by
  have h := packedQuads_count W hw
  have hh := Nat.mul_le_mul_left W.card hw
  rw [Nat.mul_sub,Nat.mul_one] at h
  rw [pow_two]
  omega

set_option maxRecDepth 100000 in
lemma QuadPacking.eq_of_mem {W : Finset V} {F : Finset (Finset V)}
    (h : QuadPacking W F) {Q Q' : Finset V} (a : Q ∈ F) (b : Q' ∈ F)
    {x y : V} (ne : x ≠ y) (hx : x ∈ Q) (hy : y ∈ Q)
    (hx' : x ∈ Q') (hy' : y ∈ Q') : Q = Q' := by
  exact h.unique_pair Q a Q' b {x,y} (by simp [ne])
    (insert_subset hx (singleton_subset_iff.mpr hy))
    (insert_subset hx' (singleton_subset_iff.mpr hy'))

set_option maxRecDepth 100000 in
lemma QuadPacking.through_point {W : Finset V} {F : Finset (Finset V)}
    (h : QuadPacking W F) (x : V) :
    (F.filter fun Q => x ∈ Q).card ≤ W.card := by
  let R := fun (Q : Finset V) y => y ∈ Q ∧ y ≠ x
  apply card_le_card_of_forall_subsingleton R
  · intro Q hQ
    obtain ⟨sub,ct⟩ := mem_powersetCard.mp (h.four (mem_filter.mp hQ).1)
    obtain ⟨y,hy,hy'⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x} : Finset V).card < Q.card by rw [ct,card_singleton]; decide)
    exact ⟨y,sub hy,hy,fun e => hy' (mem_singleton.mpr e)⟩
  · intro y _ Q hQ Q' hQ'
    obtain ⟨a,h₁⟩ := mem_filter.mp hQ.1
    obtain ⟨b,h₂⟩ := mem_filter.mp hQ'.1
    obtain ⟨hy,ne⟩ := hQ.2
    exact h.eq_of_mem a b ne hy h₁ hQ'.2.1 h₂

variable [Fintype V] (G : SimpleGraph V) (m : ℕ)

set_option maxRecDepth 100000 in
noncomputable def highMomentPairs : Finset (V × V) :=
  univ.filter fun p => p.1 ≠ p.2 ∧ m ≤ momentCodegree G p.1 p.2

set_option maxRecDepth 100000 in
noncomputable def lowQuadPairs : Finset (V × V) :=
  univ.filter fun p => p.1 ≠ p.2 ∧
    4 ≤ momentCodegree G p.1 p.2 ∧ momentCodegree G p.1 p.2 < m

set_option maxRecDepth 100000 in
def quadClean (Q : Finset V) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → momentCodegree G x y < m

set_option maxRecDepth 100000 in
noncomputable def cleanQuads (u v : V) : Finset (Finset V) :=
  (packedQuads (G.neighborFinset u ∩ G.neighborFinset v)).filter (quadClean G m)

set_option maxRecDepth 100000 in
theorem cleanQuads_spec (u v : V) :
    QuadPacking (G.neighborFinset u ∩ G.neighborFinset v) (cleanQuads G m u v) := by
  have hp := packedQuads_spec (G.neighborFinset u ∩ G.neighborFinset v)
  exact ⟨(filter_subset _ _).trans hp.four,
    fun Q a Q' b => hp.unique_pair Q (mem_filter.mp a).1 Q' (mem_filter.mp b).1⟩

set_option maxRecDepth 100000 in
theorem cleanQuads_low {u v x y : V} {Q : Finset V} (hQ : Q ∈ cleanQuads G m u v)
    (hx : x ∈ Q) (hy : y ∈ Q) (ne : x ≠ y) : momentCodegree G x y < m :=
  (mem_filter.mp hQ).2 x hx y hy ne

set_option maxRecDepth 100000 in
def quadOpposite (t p : V × V) : Prop :=
  p.1 ∈ G.neighborFinset t.1 ∩ G.neighborFinset t.2 ∧
  p.2 ∈ G.neighborFinset t.1 ∩ G.neighborFinset t.2

set_option maxRecDepth 100000 in
lemma quadOpposite_comm (t p : V × V) : quadOpposite G t p ↔ quadOpposite G p t := by
  simp only [quadOpposite,mem_inter,mem_neighborFinset]
  exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨a.symm,c.symm⟩,b.symm,d.symm⟩,
    fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨a.symm,c.symm⟩,b.symm,d.symm⟩⟩

set_option maxRecDepth 100000 in
theorem discarded_quads_bound (t : V × V) :
    (packedQuads (G.neighborFinset t.1 ∩ G.neighborFinset t.2)).card ≤
      (cleanQuads G m t.1 t.2).card +
      ((highMomentPairs G m).bipartiteAbove (quadOpposite G) t).card := by
  let W := G.neighborFinset t.1 ∩ G.neighborFinset t.2
  let F := packedQuads W
  let R := fun (Q : Finset V) (p : V × V) => p.1 ∈ Q ∧ p.2 ∈ Q
  have hp := packedQuads_spec W
  change F.card ≤ (F.filter (quadClean G m)).card + _
  apply le_trans (card_filter_add_card_filter_not (s := F) (quadClean G m)).symm.le
  apply Nat.add_le_add_left
  apply card_le_card_of_forall_subsingleton R
  · intro Q hQ
    obtain ⟨a,hdirty⟩ := mem_filter.mp hQ
    have sub := (mem_powersetCard.mp (hp.four a)).1
    unfold quadClean at hdirty
    push Not at hdirty
    obtain ⟨x,hx,y,hy,ne,hm⟩ := hdirty
    exact ⟨(x,y),(mem_bipartiteAbove _).mpr
      ⟨mem_filter.mpr ⟨mem_univ _,ne,hm⟩,sub hx,sub hy⟩,hx,hy⟩
  · intro p hp'
    have ne := (mem_filter.mp ((mem_bipartiteAbove _).mp hp').1).2.1
    intro Q hQ Q' hQ'
    exact hp.eq_of_mem (mem_filter.mp hQ.1).1 (mem_filter.mp hQ'.1).1 ne
      hQ.2.1 hQ.2.2 hQ'.2.1 hQ'.2.2

set_option maxRecDepth 100000 in
noncomputable def lowInside (x y : V) : Finset (V × V) :=
  let W := G.neighborFinset x ∩ G.neighborFinset y
  (W ×ˢ W).filter fun q => q.1 ≠ q.2 ∧ momentCodegree G q.1 q.2 < m

set_option maxRecDepth 100000 in
theorem cleanQuads_total_bound :
    (∑ t ∈ lowQuadPairs G m, (momentCodegree G t.1 t.2)^2) ≤
    96 * ((∑ t ∈ lowQuadPairs G m, (cleanQuads G m t.1 t.2).card) +
      ∑ p ∈ highMomentPairs G m, (lowInside G m p.1 p.2).card) := by
  have col (p : V × V) : (lowQuadPairs G m).bipartiteBelow (quadOpposite G) p ⊆
      lowInside G m p.1 p.2 := by
    intro t ht
    obtain ⟨hl,h⟩ := (mem_bipartiteBelow _).mp ht
    obtain ⟨ne,_,hm⟩ := (mem_filter.mp hl).2
    exact mem_filter.mpr ⟨mem_product.mpr ((quadOpposite_comm G t p).mp h),ne,hm⟩
  calc
    _ ≤ ∑ t ∈ lowQuadPairs G m, 96 * ((cleanQuads G m t.1 t.2).card +
        ((highMomentPairs G m).bipartiteAbove (quadOpposite G) t).card) := by
      refine sum_le_sum fun t ht => ?_
      have hw := (mem_filter.mp ht).2.2.1
      exact (packedQuads_square (G.neighborFinset t.1 ∩ G.neighborFinset t.2) hw).trans
        (Nat.mul_le_mul_left _ (discarded_quads_bound G m t))
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left
        (sum_le_sum fun p _ => card_le_card (col p)) _)

end Long713

end

section

open SimpleGraph Finset
open scoped Classical
namespace Long713

noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

set_option maxRecDepth 100000 in
def common (x y : V) : Finset V :=
  G.neighborFinset x ∩ G.neighborFinset y

set_option maxRecDepth 100000 in
structure TriplePair (x y : V) : Prop where
  ne : x ≠ y
  card : (common G x y).card = 3

set_option maxRecDepth 100000 in
structure Opposite (x y u v : V) : Prop where
  xy : x ≠ y
  uv : u ≠ v
  left : u ∈ common G x y
  right : v ∈ common G x y

set_option maxRecDepth 100000 in
structure RegularPair (x y : V) : Prop where
  pair : TriplePair G x y
  opp : ∀ {u v}, Opposite G x y u v → TriplePair G u v

set_option maxRecDepth 100000 in
structure StrongPair (x y : V) : Prop where
  regular : RegularPair G x y
  opp : ∀ {u v}, Opposite G x y u v → RegularPair G u v

set_option maxRecDepth 100000 in
structure AllowedTriple (x y z : V) : Prop where
  first : TriplePair G x y
  second : TriplePair G x z
  third : TriplePair G y z
  witnesses : ∃ u v, Opposite G x y u v ∧ TriplePair G u v ∧ z ∈ common G u v

set_option maxRecDepth 100000 in
structure Genuine (x y z : V) : Prop where
  strong : StrongPair G x y
  allowed : AllowedTriple G x y z
  only : ∀ {w}, AllowedTriple G x y w → w = z

set_option maxRecDepth 100000 in
def completions (x y : V) : Finset V :=
  univ.filter (AllowedTriple G x y)

variable {G} {x y z w u v a b : V}

set_option maxRecDepth 100000 in
@[simp] lemma mem_common : u ∈ common G x y ↔ G.Adj x u ∧ G.Adj y u := by
  simp [common]

set_option maxRecDepth 100000 in
lemma common_comm (G : SimpleGraph V) (x y : V) : common G x y = common G y x :=
  inter_comm _ _

set_option maxRecDepth 100000 in
@[simp] lemma mem_completions : z ∈ completions G x y ↔ AllowedTriple G x y z := by
  simp [completions]

set_option maxRecDepth 100000 in
lemma TriplePair.symm (h : TriplePair G x y) : TriplePair G y x :=
  ⟨h.ne.symm, (congrArg Finset.card (common_comm G y x)).trans h.card⟩

set_option maxRecDepth 100000 in
lemma TriplePair.opposite_of_mem (h : TriplePair G x y) (hu : u ∈ common G x y) :
    ∃ v, Opposite G x y u v := by
  obtain ⟨v,hv,hvu⟩ := exists_mem_notMem_of_card_lt_card
    (show ({u} : Finset V).card < (common G x y).card by rw [h.card]; simp)
  exact ⟨v, h.ne, (fun e => hvu (mem_singleton.mpr e.symm)), hu, hv⟩

set_option maxRecDepth 100000 in
lemma TriplePair.exists_opposite (h : TriplePair G x y) : ∃ u v, Opposite G x y u v := by
  obtain ⟨u,v,hu,hv,hne⟩ := one_lt_card_iff.mp
    (show 1 < (common G x y).card by rw [h.card]; decide)
  exact ⟨u,v,h.ne,hne,hu,hv⟩

set_option maxRecDepth 100000 in
lemma Opposite.flip (h : Opposite G x y u v) : Opposite G y x u v := by
  exact ⟨h.xy.symm,h.uv, common_comm G x y ▸ h.left, common_comm G x y ▸ h.right⟩

set_option maxRecDepth 100000 in
lemma Opposite.symm (h : Opposite G x y u v) : Opposite G u v x y := by
  obtain ⟨hx,hy⟩ := mem_common.mp h.left
  obtain ⟨hx',hy'⟩ := mem_common.mp h.right
  exact ⟨h.uv,h.xy,mem_common.mpr ⟨hx.symm,hx'.symm⟩,
    mem_common.mpr ⟨hy.symm,hy'.symm⟩⟩

set_option maxRecDepth 100000 in
lemma RegularPair.symm (h : RegularPair G x y) : RegularPair G y x :=
  ⟨h.pair.symm, fun ho => h.opp ho.flip⟩

set_option maxRecDepth 100000 in
lemma StrongPair.symm (h : StrongPair G x y) : StrongPair G y x :=
  ⟨h.regular.symm, fun ho => h.opp ho.flip⟩

set_option maxRecDepth 100000 in
lemma StrongPair.transport (h : StrongPair G x y) (hab : a ≠ b)
    (he : common G a b = common G x y) : StrongPair G a b := by
  have ht {u v} (ho : Opposite G a b u v) : Opposite G x y u v :=
    ⟨h.regular.pair.ne, ho.uv, he ▸ ho.left, he ▸ ho.right⟩
  exact ⟨⟨⟨hab, (congrArg Finset.card he).trans h.regular.pair.card⟩,
    fun ho => h.regular.opp (ht ho)⟩, fun ho => h.opp (ht ho)⟩

set_option maxRecDepth 100000 in
lemma AllowedTriple.symm (h : AllowedTriple G x y z) : AllowedTriple G y x z := by
  obtain ⟨u,v,ho,hp,hz⟩ := h.witnesses
  exact ⟨h.first.symm, h.third, h.second, u, v, ho.flip, hp, hz⟩

set_option maxRecDepth 100000 in
lemma AllowedTriple.rev (h : AllowedTriple G x y z) : AllowedTriple G x z y := by
  obtain ⟨u,v,ho,hp,hz⟩ := h.witnesses
  have hu : Opposite G u v x z := ⟨ho.uv, h.second.ne, ho.symm.left, hz⟩
  exact ⟨h.second, h.first, h.third.symm, u,v,hu.symm,hp,ho.symm.right⟩

set_option maxRecDepth 100000 in
lemma Opposite.exact (ho : Opposite G x y u v) (hp : TriplePair G u v)
    (hxz : x ≠ z) (hyz : y ≠ z) (hz : z ∈ common G u v) :
    common G u v = {x,y,z} := by
  apply Eq.symm
  apply eq_of_subset_of_card_le
  · intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact ho.symm.left
    · exact ho.symm.right
    · exact hz
  · rw [hp.card]
    exact (card_eq_three.mpr ⟨x,y,z,ho.xy,hxz,hyz,rfl⟩).ge

set_option maxRecDepth 100000 in
lemma StrongPair.completion_at (h : StrongPair G x y) (ho : Opposite G x y u v) :
    ∃ z, AllowedTriple G x y z ∧ z ∈ common G u v := by
  have hr := h.opp ho
  obtain ⟨z,hz,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y} : Finset V).card < (common G u v).card by rw [hr.pair.card]; simp [ho.xy])
  have hxz : x ≠ z := fun e => hn (mem_insert.mpr (Or.inl e.symm))
  have hyz : y ≠ z := fun e => hn (mem_insert.mpr (Or.inr (mem_singleton.mpr e.symm)))
  exact ⟨z, ⟨h.regular.pair, hr.opp ⟨ho.uv,hxz,ho.symm.left,hz⟩,
    hr.opp ⟨ho.uv,hyz,ho.symm.right,hz⟩, u,v,ho,hr.pair,hz⟩, hz⟩

set_option maxRecDepth 100000 in
lemma StrongPair.completion (h : StrongPair G x y) : ∃ z, AllowedTriple G x y z := by
  obtain ⟨u,v,ho⟩ := h.regular.pair.exists_opposite
  obtain ⟨z,hz,_⟩ := h.completion_at ho
  exact ⟨z,hz⟩

set_option maxRecDepth 100000 in
lemma Genuine.xy (h : Genuine G x y z) : x ≠ y := h.allowed.first.ne
set_option maxRecDepth 100000 in
lemma Genuine.xz (h : Genuine G x y z) : x ≠ z := h.allowed.second.ne
set_option maxRecDepth 100000 in
lemma Genuine.yz (h : Genuine G x y z) : y ≠ z := h.allowed.third.ne

set_option maxRecDepth 100000 in
lemma Genuine.unique (h : Genuine G x y z) (h' : Genuine G x y w) : z = w :=
  h'.only h.allowed

set_option maxRecDepth 100000 in
lemma Genuine.symm (h : Genuine G x y z) : Genuine G y x z :=
  ⟨h.strong.symm, h.allowed.symm, fun hw => h.only hw.symm⟩

set_option maxRecDepth 100000 in
lemma Genuine.exact (h : Genuine G x y z) (ho : Opposite G x y u v) :
    common G u v = {x,y,z} := by
  obtain ⟨w,hw,hmem⟩ := h.strong.completion_at ho
  exact ho.exact (h.strong.regular.opp ho) h.xz h.yz (h.only hw ▸ hmem)

set_option maxRecDepth 100000 in
lemma Genuine.sees (h : Genuine G x y z) (hu : G.Adj x u) (hv : G.Adj y u) :
    G.Adj z u := by
  obtain ⟨v,ho⟩ := h.allowed.first.opposite_of_mem (mem_common.mpr ⟨hu,hv⟩)
  have hz : z ∈ common G u v := by rw [h.exact ho]; simp
  exact (mem_common.mp hz).1.symm

set_option maxRecDepth 100000 in
lemma Genuine.common_eq (h : Genuine G x y z) : common G x z = common G x y := by
  apply Eq.symm
  apply eq_of_subset_of_card_le
  · intro u hu
    obtain ⟨hx,hy⟩ := mem_common.mp hu
    exact mem_common.mpr ⟨hx,h.sees hx hy⟩
  · rw [h.allowed.first.card, h.allowed.second.card]

set_option maxRecDepth 100000 in
lemma Genuine.closure_pair (h : Genuine G x y z) (ho : Opposite G x y u v)
    (hu : G.Adj w u) (hv : G.Adj w v) : w = x ∨ w = y ∨ w = z := by
  have hw : w ∈ common G u v := mem_common.mpr ⟨hu.symm,hv.symm⟩
  simpa only [h.exact ho, mem_insert, mem_singleton] using hw

set_option maxRecDepth 100000 in
lemma Genuine.closure (h : Genuine G x y z) (hw : ∀ u, G.Adj x u → G.Adj y u → G.Adj w u) :
    w = x ∨ w = y ∨ w = z := by
  obtain ⟨u,v,ho⟩ := h.allowed.first.exists_opposite
  exact h.closure_pair ho ((mem_common.mp ho.left).elim (hw u))
    ((mem_common.mp ho.right).elim (hw v))

set_option maxRecDepth 100000 in
lemma Genuine.rev (h : Genuine G x y z) : Genuine G x z y := by
  refine ⟨h.strong.transport h.xz h.common_eq, h.allowed.rev, ?_⟩
  intro w hw
  obtain ⟨u,v,ho,_,hm⟩ := hw.witnesses
  have ho' : Opposite G x y u v :=
    ⟨h.xy, ho.uv, h.common_eq ▸ ho.left, h.common_eq ▸ ho.right⟩
  rcases h.closure_pair ho' (mem_common.mp hm).1.symm (mem_common.mp hm).2.symm with e | e | e
  · exact False.elim (hw.second.ne e.symm)
  · exact e
  · exact False.elim (hw.third.ne e.symm)

set_option maxRecDepth 100000 in
lemma Genuine.row_injective (h : Genuine G x y z) (h' : Genuine G x w z) : y = w :=
  h.rev.unique h'.rev

variable (G)

set_option maxRecDepth 100000 in
def steinerValue (x y : V) : V :=
  if h : ∃ z, Genuine G x y z then h.choose else y

set_option maxRecDepth 100000 in
lemma Genuine.value {G : SimpleGraph V} (h : Genuine G x y z) : steinerValue G x y = z := by
  have he := Exists.intro z h
  rw [steinerValue, dif_pos he]
  exact he.choose_spec.unique h

set_option maxRecDepth 100000 in
lemma steinerValue_involutive (x : V) : Function.Involutive (steinerValue G x) := by
  intro y
  by_cases he : ∃ z, Genuine G x y z
  · obtain ⟨z,hz⟩ := he
    rw [hz.value, hz.rev.value]
  · have hf : steinerValue G x y = y := dif_neg he
    rw [hf,hf]

set_option maxRecDepth 100000 in
def steinerRow (x : V) : Equiv.Perm V :=
  (steinerValue_involutive G x).toPerm (steinerValue G x)

set_option maxRecDepth 100000 in
lemma steinerRow_involutive (x : V) : Function.Involutive (steinerRow G x) :=
  steinerValue_involutive G x

set_option maxRecDepth 100000 in
lemma Genuine.row {G : SimpleGraph V} (h : Genuine G x y z) : steinerRow G x y = z :=
  h.value

set_option maxRecDepth 100000 in
lemma steinerRow_missing (h : ¬ ∃ z, Genuine G x y z) : steinerRow G x y = y :=
  dif_neg h

set_option maxRecDepth 100000 in
lemma AllowedTriple.selector {G : SimpleGraph V} (h : AllowedTriple G x y z) :
    ∃ U ∈ (common G x y).powersetCard 2,
      (∀ t ∈ U, G.Adj z t) ∧ ∀ a, a ≠ x → a ≠ y → (∀ t ∈ U, G.Adj a t) → a = z := by
  obtain ⟨u,v,ho,hp,hz⟩ := h.witnesses
  refine ⟨{u,v}, mem_powersetCard.mpr ⟨?_, card_eq_two.mpr ⟨u,v,ho.uv,rfl⟩⟩, ?_, ?_⟩
  · intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ho.left
    · exact ho.right
  · intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact (mem_common.mp hz).1.symm
    · exact (mem_common.mp hz).2.symm
  · intro a hax hay ha
    have hu : a ∈ common G u v :=
      mem_common.mpr ⟨(ha u (by simp)).symm,(ha v (by simp)).symm⟩
    rw [ho.exact hp h.second.ne h.third.ne hz] at hu
    simpa [hax,hay] using hu

set_option maxRecDepth 100000 in
lemma completions_card_le (x y : V) : (completions G x y).card ≤ 3 := by
  by_cases h : (completions G x y).Nonempty
  · obtain ⟨z,hz⟩ := h
    let S := completions G x y
    let T := (common G x y).powersetCard 2
    have sel (a : S) : ∃ U : T, (∀ t ∈ U.val, G.Adj a.val t) ∧
        ∀ b, b ≠ x → b ≠ y → (∀ t ∈ U.val, G.Adj b t) → b = a.val := by
      obtain ⟨U,hU,hsel⟩ := (mem_completions.mp a.property).selector
      exact ⟨⟨U,hU⟩,hsel⟩
    choose f hf using sel
    have hi : Function.Injective f := by
      intro a b e
      have ha := mem_completions.mp a.property
      apply Subtype.ext
      refine (hf b).2 _ ha.second.ne.symm ha.third.ne.symm ?_
      rw [← e]
      exact (hf a).1
    have hc : T.card = 3 := by
      rw [show T = _ from rfl, card_powersetCard, (mem_completions.mp hz).first.card]
      rfl
    exact (card_le_card_of_injective hi).trans hc.le
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]; decide

set_option maxRecDepth 100000 in
def distinctPairs (V : Type) [Fintype V] [DecidableEq V] : Finset (V × V) :=
  univ.filter fun p => p.1 ≠ p.2

set_option maxRecDepth 100000 in
@[simp] lemma mem_distinctPairs {p : V × V} : p ∈ distinctPairs V ↔ p.1 ≠ p.2 := by
  simp [distinctPairs]

set_option maxRecDepth 100000 in
def pairSize (p : V × V) := (common G p.1 p.2).card

set_option maxRecDepth 100000 in
def oppositePairs (p : V × V) : Finset (V × V) :=
  let W := common G p.1 p.2
  (W ×ˢ W).filter fun q => q.1 ≠ q.2

set_option maxRecDepth 100000 in
lemma oppositePairs_card (p : V × V) :
    (oppositePairs G p).card ≤ pairSize G p ^ 2 := by
  unfold oppositePairs pairSize
  exact (card_filter_le _ _).trans (by rw [card_product,sq])

set_option maxRecDepth 100000 in
lemma mem_oppositePairs {G : SimpleGraph V} {p q : V × V} (hp : p.1 ≠ p.2) :
    q ∈ oppositePairs G p ↔ Opposite G p.1 p.2 q.1 q.2 := by
  simp only [oppositePairs, mem_filter, mem_product]
  exact ⟨fun h => ⟨hp,h.2,h.1.1,h.1.2⟩, fun h => ⟨⟨h.left,h.right⟩,h.uv⟩⟩

set_option maxRecDepth 100000 in
def pairError : ℕ := ∑ p ∈ distinctPairs V, Nat.dist (pairSize G p) 3

set_option maxRecDepth 100000 in
def highMass (m : ℕ) : ℕ :=
  ∑ p ∈ distinctPairs V, if m ≤ pairSize G p then pairSize G p else 0

set_option maxRecDepth 100000 in
def lowOppositeMass (m : ℕ) : ℕ :=
  ∑ p ∈ distinctPairs V, if m ≤ pairSize G p then
    ((oppositePairs G p).filter fun q => pairSize G q < m).card else 0

set_option maxRecDepth 100000 in
def mediumMass (m : ℕ) : ℕ :=
  ∑ p ∈ distinctPairs V, if 4 ≤ pairSize G p ∧ pairSize G p < m then pairSize G p ^ 2 else 0

set_option maxRecDepth 100000 in
def irregular : Finset (V × V) :=
  (distinctPairs V).filter fun p => ¬ RegularPair G p.1 p.2

set_option maxRecDepth 100000 in
def nonstrong : Finset (V × V) :=
  (distinctPairs V).filter fun p => ¬ StrongPair G p.1 p.2

set_option maxRecDepth 100000 in
def ambiguous : Finset (V × V) :=
  univ.filter fun p => 1 < (completions G p.1 p.2).card

set_option maxRecDepth 100000 in
def holes : Finset (V × V) :=
  univ.filter fun p => ¬ ∃ z, Genuine G p.1 p.2 z

set_option maxRecDepth 100000 in
def spoiled (p : V × V) : Finset (V × V) :=
  if pairSize G p = 3 then ∅ else
    insert p ((oppositePairs G p).filter fun q => pairSize G q = 3)

set_option maxRecDepth 100000 in
lemma irregular_cover :
    irregular G ⊆ (distinctPairs V).biUnion (spoiled G) := by
  intro p hp
  obtain ⟨hd,hr⟩ := mem_filter.mp hp
  have hpne := mem_distinctPairs.mp hd
  apply mem_biUnion.mpr
  by_cases hc : pairSize G p = 3
  · have he : ∃ u v, Opposite G p.1 p.2 u v ∧ ¬ TriplePair G u v := by
      by_contra! he
      exact hr ⟨⟨hpne,hc⟩, fun ho => he _ _ ho⟩
    obtain ⟨u,v,ho,hb⟩ := he
    have hb' : pairSize G (u,v) ≠ 3 := fun e => hb ⟨ho.uv,e⟩
    refine ⟨(u,v), mem_distinctPairs.mpr ho.uv, ?_⟩
    rw [spoiled, if_neg hb']
    exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_oppositePairs ho.uv).mpr ho.symm,hc⟩)
  · exact ⟨p,hd,by rw [spoiled,if_neg hc]; exact mem_insert_self _ _⟩

set_option maxRecDepth 100000 in
lemma spoiled_bound (m : ℕ) (hm : 3 < m) (p : V × V) :
    (spoiled G p).card ≤ 5 * Nat.dist (pairSize G p) 3 +
      (if m ≤ pairSize G p then
        ((oppositePairs G p).filter fun q => pairSize G q < m).card else 0) +
      (if 4 ≤ pairSize G p ∧ pairSize G p < m then pairSize G p ^ 2 else 0) := by
  unfold spoiled
  by_cases hc : pairSize G p = 3
  · rw [if_pos hc, card_empty]; exact Nat.zero_le _
  rw [if_neg hc]
  refine (card_insert_le _ _).trans ?_
  have he : 1 ≤ Nat.dist (pairSize G p) 3 := by unfold Nat.dist; omega
  by_cases hl : m ≤ pairSize G p
  · rw [if_pos hl]
    have hsub : ((oppositePairs G p).filter fun q => pairSize G q = 3) ⊆
        ((oppositePairs G p).filter fun q => pairSize G q < m) := by
      intro q hq
      obtain ⟨h1,h2⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨h1,h2.symm ▸ hm⟩
    have := card_le_card hsub
    omega
  · have hb := (card_filter_le (oppositePairs G p) (fun q => pairSize G q = 3)).trans
      (oppositePairs_card G p)
    by_cases hh : 4 ≤ pairSize G p
    · rw [if_pos (And.intro hh (lt_of_not_ge hl))]
      omega
    · have := Nat.pow_le_pow_left (show pairSize G p ≤ 2 by omega) 2
      omega

set_option maxRecDepth 100000 in
theorem irregular_bound (m : ℕ) (hm : 3 < m) :
    (irregular G).card ≤ 5 * pairError G + lowOppositeMass G m + mediumMass G m := by
  refine (card_le_card (irregular_cover G)).trans (card_biUnion_le.trans ?_)
  unfold pairError lowOppositeMass mediumMass
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun p _ => spoiled_bound G m hm p

set_option maxRecDepth 100000 in
def affected (p : V × V) : Finset (V × V) :=
  insert p (if pairSize G p = 3 then oppositePairs G p else ∅)

set_option maxRecDepth 100000 in
lemma nonstrong_cover : nonstrong G ⊆ (irregular G).biUnion (affected G) := by
  intro p hp
  obtain ⟨hd,hs⟩ := mem_filter.mp hp
  apply mem_biUnion.mpr
  by_cases hr : RegularPair G p.1 p.2
  · have he : ∃ u v, Opposite G p.1 p.2 u v ∧ ¬ RegularPair G u v := by
      by_contra! he
      exact hs ⟨hr, fun ho => he _ _ ho⟩
    obtain ⟨u,v,ho,hb⟩ := he
    refine ⟨(u,v),mem_filter.mpr ⟨mem_distinctPairs.mpr ho.uv,hb⟩,?_⟩
    rw [affected, if_pos (show pairSize G (u,v) = 3 from (hr.opp ho).card)]
    exact mem_insert_of_mem ((mem_oppositePairs ho.uv).mpr ho.symm)
  · exact ⟨p,mem_filter.mpr ⟨hd,hr⟩,mem_insert_self _ _⟩

set_option maxRecDepth 100000 in
lemma nonstrong_le : (nonstrong G).card ≤ 10 * (irregular G).card := by
  refine (card_le_card (nonstrong_cover G)).trans (card_biUnion_le.trans ?_)
  have hb (p : V × V) : (affected G p).card ≤ 10 := by
    unfold affected
    refine (card_insert_le _ _).trans ?_
    by_cases hc : pairSize G p = 3
    · rw [if_pos hc]
      have := oppositePairs_card G p
      rw [hc] at this
      omega
    · rw [if_neg hc,card_empty]; decide
  calc
    _ ≤ ∑ _p ∈ irregular G, 10 := sum_le_sum fun p _ => hb p
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

set_option maxRecDepth 100000 in
lemma StrongPair.unique_of_card_le {G : SimpleGraph V} (h : StrongPair G x y)
    (hc : (completions G x y).card ≤ 1) : ∃ z, Genuine G x y z := by
  obtain ⟨z,hz⟩ := h.completion
  refine ⟨z,h,hz,?_⟩
  intro w hw
  exact card_le_one_iff.mp hc (mem_completions.mpr hw) (mem_completions.mpr hz)

set_option maxRecDepth 100000 in
lemma holes_cover :
    holes G ⊆ (univ.image (fun x : V => (x,x)) ∪ nonstrong G) ∪ ambiguous G := by
  intro p hp
  by_cases he : p.1 = p.2
  · exact mem_union_left _ (mem_union_left _
      (mem_image.mpr ⟨p.1, mem_univ _, Prod.ext rfl he⟩))
  by_cases hs : StrongPair G p.1 p.2
  · have hc : 1 < (completions G p.1 p.2).card :=
      lt_of_not_ge fun h => (mem_filter.mp hp).2 (hs.unique_of_card_le h)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hc⟩)
  · exact mem_union_left _ (mem_union_right _
      (mem_filter.mpr ⟨mem_distinctPairs.mpr he,hs⟩))

set_option maxRecDepth 100000 in
theorem holes_bound (m : ℕ) (hm : 3 < m) :
    (holes G).card ≤ Fintype.card V +
      10 * (5 * pairError G + lowOppositeMass G m + mediumMass G m) +
      (ambiguous G).card := by
  refine (card_le_card (holes_cover G)).trans ((card_union_le _ _).trans ?_)
  refine Nat.add_le_add_right ((card_union_le _ _).trans ?_) _
  exact Nat.add_le_add (card_image_le.trans (card_univ.le))
    ((nonstrong_le G).trans (Nat.mul_le_mul_left _ (irregular_bound G m hm)))

set_option maxRecDepth 100000 in
lemma pair_sum_split (f : V × V → ℕ) :
    ∑ p, f p = (∑ x, f (x,x)) + ∑ p ∈ distinctPairs V, f p := by
  have hd : (univ.filter fun p : V × V => p.1 = p.2) =
      univ.image (fun x : V => (x,x)) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_image, Prod.ext_iff]
    exact ⟨fun h => ⟨p.1,rfl,h⟩,fun ⟨_,hx,hy⟩ => hx.symm.trans hy⟩
  have hi : Function.Injective (fun x : V => (x,x)) := fun _ _ e => (Prod.mk.inj e).1
  rw [← sum_filter_add_sum_filter_not univ (fun p : V × V => p.1 = p.2) f,hd,
    sum_image hi.injOn]
  rfl

set_option maxRecDepth 100000 in
lemma common_diag (x : V) : (common G x x).card = G.degree x := by
  rw [common,inter_self,card_neighborFinset_eq_degree]

set_option maxRecDepth 100000 in
lemma excess_bound (m : ℕ) :
    (∑ p : V × V, ((common G p.1 p.2).card - 3)) ≤
      2 * G.edgeFinset.card + highMass G m + mediumMass G m := by
  rw [pair_sum_split,add_assoc,← G.sum_degrees_eq_twice_card_edges]
  apply Nat.add_le_add
  · exact sum_le_sum fun x _ => by rw [common_diag]; exact Nat.sub_le _ _
  · unfold highMass mediumMass
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro p _
    change pairSize G p - 3 ≤ _
    have hp := Nat.le_self_pow (show 2 ≠ 0 by decide) (pairSize G p)
    split_ifs <;> omega

set_option maxRecDepth 100000 in
lemma pairSize_sum :
    (∑ p : V × V, pairSize G p) = ∑ u : V, G.degree u ^ 2 := by
  have h (u : V) :
      (univ.filter fun p : V × V => u ∈ common G p.1 p.2) =
        G.neighborFinset u ×ˢ G.neighborFinset u := by
    ext p
    simp [SimpleGraph.adj_comm (u := u)]
  calc
    _ = ∑ p : V × V, ∑ u : V, if u ∈ common G p.1 p.2 then 1 else 0 := by
      refine sum_congr rfl fun p _ => ?_
      rw [← card_filter,filter_mem_eq_inter,univ_inter]; rfl
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [← card_filter,h,card_product,card_neighborFinset_eq_degree,sq]

omit [DecidableEq V] in
set_option maxRecDepth 100000 in
lemma degree_cauchy :
    (2 * G.edgeFinset.card) ^ 2 ≤ Fintype.card V * ∑ u : V, G.degree u ^ 2 := by
  simpa [G.sum_degrees_eq_twice_card_edges] using
    sum_mul_sq_le_sq_mul_sq (univ : Finset V) (fun _ => 1) (fun x => G.degree x)

set_option maxRecDepth 100000 in
lemma pairError_degree (m : ℕ) :
    pairError G + (∑ u : V, G.degree u ^ 2) ≤
      3 * Fintype.card V ^ 2 + 2 * (2 * G.edgeFinset.card + highMass G m + mediumMass G m) := by
  have hb : pairError G ≤ ∑ p : V × V, Nat.dist (pairSize G p) 3 :=
    sum_le_sum_of_subset (subset_univ _)
  rw [← pairSize_sum,show 3 * Fintype.card V ^ 2 =
    ∑ _p : V × V, 3 by rw [sum_const, card_univ, Fintype.card_prod, smul_eq_mul,sq,mul_comm]]
  refine (Nat.add_le_add_right hb _).trans ?_
  refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (excess_bound G m)) _)
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro p _
  unfold pairSize Nat.dist
  omega

set_option maxRecDepth 100000 in
theorem pairError_bound (m : ℕ) :
    Fintype.card V * pairError G + (2 * G.edgeFinset.card) ^ 2 ≤
      Fintype.card V *
        (3 * Fintype.card V ^ 2 + 2 * (2 * G.edgeFinset.card + highMass G m + mediumMass G m)) := by
  refine (Nat.add_le_add_left (degree_cauchy G) _).trans ?_
  rw [← mul_add]
  exact Nat.mul_le_mul_left _ (pairError_degree G m)

end
end Long713

end

section

open SimpleGraph Finset
open scoped Classical
namespace Long713

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

set_option maxRecDepth 100000 in
structure PolygonLists (m R : ℕ) where
  keys : Finset ((V × V) × V)
  rows : (V × V) × V → Finset V
  tag_ne : ∀ k ∈ keys, k.1.1 ≠ k.1.2
  label_mem : ∀ k ∈ keys, k.2 ∈ common G k.1.1 k.1.2
  point_mem : ∀ k ∈ keys, ∀ x ∈ rows k, x ∈ common G k.1.1 k.1.2
  point_ne : ∀ k ∈ keys, ∀ x ∈ rows k, x ≠ k.2
  codeg_lt : ∀ k ∈ keys, ∀ x ∈ rows k, (common G x k.2).card < 2 * m
  size_min : ∀ k ∈ keys, R ≤ (rows k).card
  size_max : ∀ k ∈ keys, (rows k).card < 2 * R

set_option maxRecDepth 100000 in
noncomputable def PolygonLists.mass {G : SimpleGraph V} {m R : ℕ}
    (L : PolygonLists G m R) : ℕ := ∑ k ∈ L.keys, (L.rows k).card

set_option maxRecDepth 100000 in
theorem dyadic_mass {ι : Type*} (I : Finset ι) (f : ι → ℕ) (q : ℕ)
    (hq : 0 < q) (hf : ∀ i ∈ I, f i < 2^q) :
    ∃ m : ℕ, 0 < m ∧ ∃ J ⊆ I, (∀ i ∈ J, m ≤ f i ∧ f i < 2*m) ∧
      (∑ i ∈ I, f i) ≤ q * ∑ i ∈ J, f i := by
  let S := I.filter fun i => 0 < f i
  let L (i : ι) := Nat.log 2 (f i)
  let B (j : ℕ) := S.filter fun i => L i = j
  let w (j : ℕ) := ∑ i ∈ B j, f i
  have hmap (i : ι) (hi : i ∈ S) : L i ∈ range q :=
    mem_range.mpr (Nat.log_lt_of_lt_pow' hq.ne' (hf _ (mem_filter.mp hi).1))
  obtain ⟨j,_,hmax⟩ := exists_max_image (range q) w ⟨0,mem_range.mpr hq⟩
  refine ⟨2^j,by positivity,B j,(filter_subset _ _).trans (filter_subset _ _),?_,?_⟩
  · intro i hi
    obtain ⟨hs,hl⟩ := mem_filter.mp hi
    rw [← hl,← pow_succ']
    exact ⟨Nat.pow_log_le_self 2 (mem_filter.mp hs).2.ne',
      Nat.lt_pow_succ_log_self (by decide) _⟩
  · calc
      _ = ∑ i ∈ S, f i := by
        symm
        refine sum_subset (filter_subset _ _) ?_
        intro i hi hn
        exact Nat.eq_zero_of_not_pos fun h => hn (mem_filter.mpr ⟨hi,h⟩)
      _ = ∑ k ∈ range q, w k := (sum_fiberwise_of_maps_to hmap f).symm
      _ ≤ ∑ _k ∈ range q, w j := sum_le_sum hmax
      _ = _ := by rw [sum_const,smul_eq_mul,card_range]

set_option maxRecDepth 100000 in
noncomputable def polygonKeys (T : Finset (V × V)) : Finset ((V × V) × V) :=
  (T ×ˢ univ).filter fun k => k.2 ∈ common G k.1.1 k.1.2

set_option maxRecDepth 100000 in
noncomputable def polygonRow (C : Finset (V × V)) (k : (V × V) × V) : Finset V :=
  (common G k.1.1 k.1.2).filter fun x => (x,k.2) ∈ C

set_option maxRecDepth 100000 in
theorem polygonKeys_card (T : Finset (V × V)) :
    (polygonKeys G T).card = ∑ t ∈ T, momentCodegree G t.1 t.2 := by
  rw [polygonKeys,card_eq_sum_ones,sum_filter,sum_product]
  refine sum_congr rfl fun t _ => ?_
  simp [momentCodegree,common]
  congr 1
  ext y
  simp

set_option maxRecDepth 100000 in
theorem polygonRow_mass (T C : Finset (V × V)) :
    (∑ k ∈ polygonKeys G T, (polygonRow G C k).card) =
      ∑ t ∈ T, (C.bipartiteAbove (quadOpposite G) t).card := by
  rw [polygonKeys,sum_filter,sum_product]
  refine sum_congr rfl fun t _ => ?_
  let W := common G t.1 t.2
  have eq : C.bipartiteAbove (quadOpposite G) t = (W ×ˢ W).filter (· ∈ C) := by
    ext p
    rw [mem_bipartiteAbove,mem_filter,mem_product,and_comm]
    rfl
  rw [eq,card_eq_sum_ones,sum_filter,sum_product,sum_comm]
  change (∑ p : V, if p ∈ W then (W.filter (fun x => (x,p) ∈ C)).card else 0) = _
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  refine sum_congr rfl fun p _ => ?_
  rw [card_eq_sum_ones,sum_filter]

set_option maxRecDepth 100000 in
theorem polygonRow_mass_all (C : Finset (V × V)) :
    (∑ k ∈ polygonKeys G (univ : Finset V).offDiag, (polygonRow G C k).card) =
      ∑ p ∈ C, momentCodegree G p.1 p.2 * (momentCodegree G p.1 p.2 - 1) := by
  rw [polygonRow_mass,sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
  refine sum_congr rfl fun p _ => ?_
  have eq : (univ : Finset V).offDiag.bipartiteBelow (quadOpposite G) p =
      (common G p.1 p.2).offDiag := by
    ext t
    rw [mem_bipartiteBelow,quadOpposite_comm,mem_offDiag,mem_offDiag]
    simp only [mem_univ,true_and,quadOpposite,common]
    exact ⟨fun ⟨ne,x,y⟩ => ⟨x,y,ne⟩, fun ⟨x,y,ne⟩ => ⟨ne,x,y⟩⟩
  rw [eq,offDiag_card,Nat.mul_sub,Nat.mul_one]
  rfl

set_option maxRecDepth 100000 in
noncomputable def lowMomentPairs (m : ℕ) : Finset (V × V) :=
  univ.filter fun p => p.1 ≠ p.2 ∧ momentCodegree G p.1 p.2 < m

set_option maxRecDepth 100000 in
theorem polygonRow_mass_cross (m : ℕ) :
    (∑ k ∈ polygonKeys G (highMomentPairs G m), (polygonRow G (lowMomentPairs G m) k).card) =
      ∑ p ∈ highMomentPairs G m, (lowInside G m p.1 p.2).card := by
  rw [polygonRow_mass]
  refine sum_congr rfl fun p _ => congrArg Finset.card ?_
  ext t
  simp only [lowMomentPairs,lowInside,mem_bipartiteAbove,mem_filter,mem_product,mem_univ,
    true_and,quadOpposite]
  exact and_comm

set_option maxRecDepth 100000 in
theorem select_polygon_lists (T C : Finset (V × V)) (q m : ℕ)
    (hq : 0 < q) (hn : Fintype.card V < 2^q)
    (ht : ∀ t ∈ T, t.1 ≠ t.2)
    (hc : ∀ p ∈ C, p.1 ≠ p.2 ∧ momentCodegree G p.1 p.2 < 2*m) :
    ∃ R : ℕ, ∃ L : PolygonLists G m R,
      (∑ k ∈ polygonKeys G T, (polygonRow G C k).card) ≤ q * L.mass ∧
      L.mass ≤ 2 * R * (polygonKeys G T).card := by
  let f (k : (V × V) × V) := (polygonRow G C k).card
  obtain ⟨R,_,K,sub,hr,mass⟩ := dyadic_mass (polygonKeys G T) f q hq
    (fun k _ => lt_of_le_of_lt (card_le_univ _) hn)
  let L : PolygonLists G m R := {
    keys := K
    rows := polygonRow G C
    tag_ne := fun k hk => ht _ (mem_product.mp (mem_filter.mp (sub hk)).1).1
    label_mem := fun k hk => (mem_filter.mp (sub hk)).2
    point_mem := fun _ _ _ hx => (mem_filter.mp hx).1
    point_ne := fun _ _ _ hx => (hc _ (mem_filter.mp hx).2).1
    codeg_lt := fun _ _ _ hx => (hc _ (mem_filter.mp hx).2).2
    size_min := fun k hk => (hr k hk).1
    size_max := fun k hk => (hr k hk).2 }
  refine ⟨R,L,mass,?_⟩
  calc
    _ ≤ ∑ _k ∈ K, 2 * R := sum_le_sum fun k hk => (hr k hk).2.le
    _ = 2 * R * K.card := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card sub)

set_option maxRecDepth 100000 in
noncomputable def highPairMass (m : ℕ) : ℕ :=
  ∑ p ∈ highMomentPairs G m, momentCodegree G p.1 p.2

set_option maxRecDepth 100000 in
noncomputable def crossPairMass (m : ℕ) : ℕ :=
  ∑ p ∈ highMomentPairs G m, (lowInside G m p.1 p.2).card

set_option maxRecDepth 100000 in
noncomputable def lowSquareMass (m : ℕ) : ℕ :=
  ∑ p ∈ lowQuadPairs G m, momentCodegree G p.1 p.2 ^ 2

set_option maxRecDepth 100000 in
noncomputable def cleanQuadMass (m : ℕ) : ℕ :=
  ∑ p ∈ lowQuadPairs G m, (cleanQuads G m p.1 p.2).card

set_option maxRecDepth 100000 in
def RichHighLists (q : ℕ) : Prop :=
  ∃ m R : ℕ, ∃ L : PolygonLists G m R, q^23 ≤ m ∧ m ≤ q^58 ∧
    q^6 ≤ R ∧ m * q^387 ≤ L.mass

set_option maxRecDepth 100000 in
def RichCrossLists (q : ℕ) : Prop :=
  ∃ R : ℕ, ∃ L : PolygonLists G (q^24) R, q^6 ≤ R ∧ q^397 ≤ L.mass

set_option maxRecDepth 100000 in
lemma polygonKeys_all_bound (q : ℕ) (hn : Fintype.card V ≤ q^201)
    (hd : ∀ x, G.degree x ≤ q^101) :
    (polygonKeys G (univ : Finset V).offDiag).card ≤ q^403 := by
  rw [polygonKeys_card]
  calc
    _ ≤ ∑ p : V × V, momentCodegree G p.1 p.2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    _ ≤ Fintype.card V * (q^101)^2 := by
      rw [Fintype.sum_prod_type]
      exact first_moment_bound G _ hd
    _ ≤ q^201 * (q^101)^2 := Nat.mul_le_mul_right _ hn
    _ = _ := by rw [← pow_mul,← pow_add]

set_option maxRecDepth 100000 in
lemma high_scale_bound (q m : ℕ) (hq : 0 < q) (hmc : momentConstant ≤ q)
    (hn : Fintype.card V ≤ q^201) (hd : ∀ x, G.degree x ≤ q^101)
    (hfree : H.Free G) (hm : 1793 ≤ m) (C : Finset (V × V))
    (hc : ∀ p ∈ C, m ≤ momentCodegree G p.1 p.2)
    (hw : q^389 ≤ ∑ p ∈ C, momentCodegree G p.1 p.2) : m ≤ q^58 := by
  have hsq : m^2 ≤ (q^58)^2 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hq 389)
    calc
      _ ≤ m^2 * (∑ p ∈ C, momentCodegree G p.1 p.2) := Nat.mul_le_mul_left _ hw
      _ ≤ _ := moment_class_bound G hfree _ m hd hm C hc
      _ ≤ q * q^201 * (q^101)^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hmc hn)
      _ = (q^58)^2 * q^389 := by rw [← pow_succ',← pow_mul,← pow_mul,← pow_add,← pow_add]
  by_contra! h
  exact (not_lt_of_ge hsq) (Nat.pow_lt_pow_left h (by decide))

set_option maxRecDepth 100000 in
theorem high_pair_lists (q : ℕ) (hq : 1793 ≤ q) (hmc : momentConstant ≤ q)
    (hn : Fintype.card V ≤ q^201) (hlog : Fintype.card V < 2^q)
    (hd : ∀ x, G.degree x ≤ q^101) (hfree : H.Free G)
    (he : q^390 ≤ highPairMass G (q^24)) : RichHighLists G q := by
  have hp : 0 < q := by omega
  have h₂ : 2 ≤ q := by omega
  let f := fun p : V × V => momentCodegree G p.1 p.2
  obtain ⟨m,_,C,sub,hc,hw⟩ := dyadic_mass (highMomentPairs G (q^24)) f q hp
    (fun p _ => lt_of_le_of_lt (card_le_univ (common G p.1 p.2)) hlog)
  have w : q^389 ≤ ∑ p ∈ C, f p := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [← pow_succ', show 389+1 = 390 from rfl]
    exact he.trans hw
  have hne : C.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at w
    exact (not_lt_of_ge w) (pow_pos hp _)
  obtain ⟨p,hpC⟩ := hne
  have leading : q^23 ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [← pow_succ']
    have hl : q^24 ≤ f p := (mem_filter.mp (sub hpC)).2.2
    exact hl.trans ((hc p hpC).2.le.trans (Nat.mul_le_mul_right _ h₂))
  have hm : 1793 ≤ m := hq.trans ((Nat.le_self_pow (by decide : 23 ≠ 0) q).trans leading)
  have cap := high_scale_bound G q m hp hmc hn hd hfree hm C (fun p a => (hc p a).1) w
  obtain ⟨R,L,ret,lim⟩ := select_polygon_lists G (univ : Finset V).offDiag C q m hp hlog
    (fun t ht => (mem_offDiag.mp ht).2.2)
    (fun p a => ⟨(mem_filter.mp (sub a)).2.1,(hc p a).2⟩)
  rw [polygonRow_mass_all] at ret
  have mass : m * q^387 ≤ L.mass := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hp hp)
    calc
      _ = m * q^389 := by rw [mul_comm (q*q),mul_assoc,← pow_two,← pow_add]
      _ ≤ m * (∑ p ∈ C, f p) := Nat.mul_le_mul_left _ w
      _ ≤ q * (∑ p ∈ C, f p * (f p - 1)) := by
        rw [mul_sum,mul_sum]
        refine sum_le_sum fun p a => ?_
        rw [mul_comm m,mul_left_comm q]
        have h := (hc p a).1
        exact Nat.mul_le_mul_left (f p)
          ((show m ≤ 2 * (f p - 1) by omega).trans (Nat.mul_le_mul_right _ h₂))
      _ ≤ q * (q * L.mass) := Nat.mul_le_mul_left _ ret
      _ = _ := (mul_assoc _ _ _).symm
  have size : q^6 ≤ R := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hp 404)
    calc
      _ = q^23 * q^387 := by rw [← pow_add,← pow_add]
      _ ≤ m * q^387 := Nat.mul_le_mul_right _ leading
      _ ≤ _ := mass
      _ ≤ _ := lim
      _ ≤ q * R * q^403 :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ h₂) (polygonKeys_all_bound G q hn hd)
      _ = R * q^404 := by rw [mul_comm q R,mul_assoc,← pow_succ']
  exact ⟨m,R,L,leading,cap,size,mass⟩

set_option maxRecDepth 100000 in
theorem cross_pair_lists (q : ℕ) (hq : 1793 ≤ q) (hlog : Fintype.card V < 2^q)
    (hh : highPairMass G (q^24) < q^390)
    (he : q^398 ≤ crossPairMass G (q^24)) : RichCrossLists G q := by
  have hp : 0 < q := by omega
  obtain ⟨R,L,ret,lim⟩ := select_polygon_lists G
      (highMomentPairs G (q^24)) (lowMomentPairs G (q^24)) q (q^24) hp hlog
      (fun t ht => (mem_filter.mp ht).2.1) (fun p a => by
        obtain ⟨ne,h⟩ := (mem_filter.mp a).2
        exact ⟨ne,lt_of_lt_of_le h (by omega)⟩)
  rw [polygonRow_mass_cross] at ret
  rw [polygonKeys_card] at lim
  have mass : q^397 ≤ L.mass := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [← pow_succ', show 397+1 = 398 from rfl]
    exact he.trans ret
  have size : q^6 ≤ R := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hp 391)
    calc
      _ = q^397 := by rw [← pow_add]
      _ ≤ _ := mass
      _ ≤ _ := lim
      _ ≤ q * R * q^390 := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hh.le
      _ = R * q^391 := by rw [mul_comm q R,mul_assoc,← pow_succ']
  exact ⟨R,L,size,mass⟩

set_option maxRecDepth 100000 in
theorem low_pair_quads (q : ℕ) (hq : 1793 ≤ q)
    (hx : crossPairMass G (q^24) < q^398)
    (he : q^399 ≤ lowSquareMass G (q^24)) :
    q^398 ≤ cleanQuadMass G (q^24) := by
  have hh : q^399 ≤ 96 * (cleanQuadMass G (q^24) + crossPairMass G (q^24)) :=
    he.trans (cleanQuads_total_bound G _)
  have bound := Nat.mul_le_mul_right (q^398) hq
  rw [← pow_succ', show 398+1 = 399 from rfl] at bound
  omega

set_option maxRecDepth 100000 in
theorem polygon_altpick (q : ℕ) (hq : 1793 ≤ q) (hmc : momentConstant ≤ q)
    (hn : Fintype.card V ≤ q^201) (hlog : Fintype.card V < 2^q)
    (hd : ∀ x, G.degree x ≤ q^101) (hfree : H.Free G)
    (he : q^390 ≤ highPairMass G (q^24) ∨ q^398 ≤ crossPairMass G (q^24) ∨
      q^399 ≤ lowSquareMass G (q^24)) :
    RichHighLists G q ∨ RichCrossLists G q ∨ q^398 ≤ cleanQuadMass G (q^24) := by
  by_cases hh : q^390 ≤ highPairMass G (q^24)
  · exact Or.inl (high_pair_lists G q hq hmc hn hlog hd hfree hh)
  right
  by_cases hx : q^398 ≤ crossPairMass G (q^24)
  · exact Or.inl (cross_pair_lists G q hq hlog (lt_of_not_ge hh) hx)
  exact Or.inr (low_pair_quads G q hq (lt_of_not_ge hx) ((he.resolve_left hh).resolve_left hx))

end Long713

end

section

open SimpleGraph Finset Filter Asymptotics
open scoped Classical
namespace Long713

set_option maxRecDepth 100000 in
lemma test_growth : ∀ᶠ q : ℕ in atTop, q^200 < 2^q := by
  have h := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 200 (by norm_num : (1:ℝ) < 2)
  have hp : ∀ᶠ q : ℕ in atTop, 0 < ‖(2:ℝ)^q‖ := by
    filter_upwards with q
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    positivity
  filter_upwards [h.eventuallyLT_norm_of_eventually_pos hp] with q hq
  change ‖(q:ℝ)^200‖ < ‖(2:ℝ)^q‖ at hq
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)] at hq
  exact_mod_cast hq

set_option maxRecDepth 100000 in
lemma test_degree_cap {C q : ℕ} (hq : 1 ≤ q) (hc : 2*C ≤ q) :
    C * (Nat.sqrt (q^200) + 1) ≤ q^101 := by
  have he : Nat.sqrt (q^200) = q^100 := by
    rw [show 200 = 100*2 by decide, pow_mul, Nat.sqrt_eq']
  rw [he]
  calc
    _ ≤ C * (2 * q^100) := Nat.mul_le_mul_left _ (by have := Nat.one_le_pow 100 q hq; omega)
    _ = (2*C) * q^100 := by ring
    _ ≤ q * q^100 := Nat.mul_le_mul_right _ hc
    _ = _ := (pow_succ' q 100).symm

set_option maxRecDepth 100000 in
lemma test_no_certificate (k : ℕ) : ¬ GroupCertificate ((3^k)^200) := by
  rw [← pow_mul, show k*200 = 2*(100*k) by omega]
  intro hc
  obtain ⟨j,hj⟩ := odd_order_of_certificate hc
  exact even_odd_separated (100*k) j hj

set_option maxRecDepth 100000 in
theorem test_order (h : Statement) :
    ∃ (q : ℕ) (G : SimpleGraph (Fin (q^200))), 10^110 ≤ q ∧ momentConstant ≤ q ∧
      q^200 < 2^q ∧ H.Free G ∧ (∀ v, G.degree v ≤ q^101) ∧
      (3*10^90-1)*(q^200)^3 ≤ 10^90*(∑ v,G.degree v)^2 ∧ ¬ GroupCertificate (q^200) := by
  obtain ⟨α,c,_,hc,ht⟩ := h 1793 H bipartite two_edges
  obtain ⟨C,_,he⟩ := trimmed_of_power_law hc ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  have hu : ∀ᶠ q : ℕ in atTop, 10^110 ≤ q ∧ momentConstant ≤ q ∧
      q^200 < 2^q ∧ 2*C ≤ q ∧ N ≤ q := by
    filter_upwards [eventually_ge_atTop (10^110 : ℕ),eventually_ge_atTop momentConstant,
      test_growth,eventually_ge_atTop (2*C),eventually_ge_atTop N] with q hq hm hg hd hn
    exact ⟨hq,hm,hg,hd,hn⟩
  have t := tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 3)
  obtain ⟨k,hq,hm,hg,hd,hn⟩ := (t.eventually hu).exists
  let q : ℕ := 3^k
  have hpos : 1 ≤ q := Nat.one_le_pow k 3 (by decide)
  obtain ⟨G,hfree,hdeg,hs⟩ := hN (q^200) (hn.trans (Nat.le_self_pow (by decide) q))
  exact ⟨q,G,hq,hm,hg,hfree,fun v => (hdeg v).trans (test_degree_cap hpos hd),
    hs,test_no_certificate k⟩

end Long713

end

section

namespace Long713
open Finset SimpleGraph
open scoped Classical

variable {V I : Type} [DecidableEq V] (G : SimpleGraph V)

set_option maxRecDepth 100000 in
def SeesSide (x p y : V) (D : Finset V) : Prop :=
  ∃ u v : V, u ≠ v ∧ u ∈ D ∧ v ∈ D ∧
    G.Adj x u ∧ G.Adj p u ∧ G.Adj y u ∧ G.Adj x v ∧ G.Adj p v ∧ G.Adj y v

set_option maxRecDepth 100000 in
structure StepFamily (I : Type) where
  S : Finset I
  x : I → V
  y : I → V
  p : I → V
  D : I → Finset V
  E : I → Finset V
  rev : I → I
  flip : ∀ a ∈ S, rev a ∈ S
  inv : ∀ a ∈ S, rev (rev a) = a
  rx : ∀ a ∈ S, x (rev a) = y a
  ry : ∀ a ∈ S, y (rev a) = x a
  rp : ∀ a ∈ S, p (rev a) = p a
  rD : ∀ a ∈ S, D (rev a) = D a
  rE : ∀ a ∈ S, E (rev a) = E a
  xe : ∀ a ∈ S, x a ≠ y a
  xp : ∀ a ∈ S, x a ≠ p a
  yp : ∀ a ∈ S, y a ≠ p a
  xD : ∀ a ∈ S, x a ∉ D a
  yD : ∀ a ∈ S, y a ∉ D a
  pD : ∀ a ∈ S, p a ∉ D a
  sub : ∀ a ∈ S, E a ⊆ D a
  sizeD : ∀ a ∈ S, (D a).card ≤ 5
  sizeE : ∀ a ∈ S, (E a).card ≤ 2
  side : ∀ a ∈ S, SeesSide G (x a) (p a) (y a) (E a)
  spare : ∀ a ∈ S, ∀ F : Finset V, F.card ≤ 4096 →
    ∃ z, (z ∈ D a ∨ z ∉ F) ∧ z ≠ p a ∧ SeesSide G (x a) z (y a) (D a)

namespace StepFamily
variable {G} (L : StepFamily G I)

set_option maxRecDepth 100000 in
def big (a : I) := insert (L.x a) (insert (L.y a) (L.D a))
set_option maxRecDepth 100000 in
def small (a : I) := insert (L.x a) (insert (L.y a) (L.E a))

set_option maxRecDepth 100000 in
structure Costs (M B : ℕ) : Prop where
  fixLabel : ∀ p c, (L.S.filter fun a => L.p a = p ∧ c ∈ L.small a).card ≤ B
  fixSourceLabel : ∀ x p, (L.S.filter fun a => L.x a = x ∧ L.p a = p).card ≤ M
  fixSourceMark : ∀ x c, (L.S.filter fun a => L.x a = x ∧ c ∈ L.D a).card ≤ B

set_option maxRecDepth 100000 in
structure BoundedCosts (M B : ℕ) : Prop extends L.Costs M B where
  fixSourceNext : ∀ x y, (L.S.filter fun a => L.x a = x ∧ L.y a = y).card ≤ B

set_option maxRecDepth 100000 in
def src (e : I × I) := (L.x e.1, L.x e.2)
set_option maxRecDepth 100000 in
def dst (e : I × I) := (L.y e.1, L.y e.2)
set_option maxRecDepth 100000 in
def flipPair (e : I × I) := (L.rev e.1, L.rev e.2)
set_option maxRecDepth 100000 in
def marks (e : I × I) := insert (L.p e.1) (L.D e.1 ∪ L.E e.2)
set_option maxRecDepth 100000 in
def state (i : V × V) : Finset V := {i.1, i.2}
set_option maxRecDepth 100000 in
noncomputable def arcs := (L.S ×ˢ L.S).filter fun e =>
  L.p e.1 = L.p e.2 ∧ Disjoint (L.big e.1) (L.small e.2)

set_option maxRecDepth 100000 in
def LightNext (q : ℕ) : Prop := ∀ c i,
  q^5 * (L.arcs.filter fun e => L.src e = i ∧ c ∈ state (L.dst e)).card ≤
  (L.arcs.filter fun e => L.src e = i).card

end StepFamily
end Long713

end
