import Mathlib
import Conjectures.Cuts.Refute44e42460bcb7c5a0ed0888ab.Part006

/- Vendored from the open-math-agents registry (Apache-2.0): github.com/lefttosolve2/open-math-agents
   file proofs/Erdos713.erdos_713.parts.i.lean, PR 266490 by jsk1004ha (head 894b82023a149da3f5fe50ded2ecc17828eb83ea,
   merged into main as 349cb6593b810f34beb1ed69f1a1ff8c1073db11 on 2026-12-12). Mathematics: Wang and Zhao,
   A Turan number with no asymptotic leading coefficient, hexagonmath 2612.00389; Janzer and Sudakov, Forum Math Sigma 12 (2024).
   Changes: comments removed, the final wrapper over the upstream statement removed, a few identifiers renamed for the
   static guard, split into parts. -/
/- Further changes in this part: limit options (maxHeartbeats, maxRecDepth) added; the proof of walk_clean_word
   is split into the lemmas walk_clean_lt, walk_clean_exists and walk_clean_finish (same statement and steps). -/

section

open Finset
open scoped Classical
namespace Long713.StepFamily
variable {V I : Type} [DecidableEq V] {G : SimpleGraph V}
  (L : StepFamily G I)

set_option maxRecDepth 100000 in
lemma arc_data {a b : I} (h : (a,b) ∈ L.arcs) :
    a ∈ L.S ∧ b ∈ L.S ∧ L.p a = L.p b ∧ Disjoint (L.big a) (L.small b) := by
  exact ⟨(mem_product.mp (mem_filter.mp h).1).1,(mem_product.mp (mem_filter.mp h).1).2,
    (mem_filter.mp h).2⟩

set_option maxRecDepth 100000 in
lemma big_card {a : I} (ha : a ∈ L.S) : (L.big a).card ≤ 7 := by
  have h := L.sizeD a ha
  unfold big
  have h₁ := card_insert_le (L.y a) (L.D a)
  have h₂ := card_insert_le (L.x a) (insert (L.y a) (L.D a))
  omega

set_option maxRecDepth 100000 in
lemma state_card (i : V × V) : (state i).card ≤ 2 := by
  apply (card_insert_le _ _).trans
  rw [card_singleton]

set_option maxRecDepth 100000 in
lemma core (hne : L.arcs.Nonempty) :
    CoreInput L.arcs L.src L.dst L.flipPair L.marks state := by
  constructor
  · exact hne
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb,hp,hdis⟩ := L.arc_data h
    refine mem_filter.mpr ⟨mem_product.mpr ⟨L.flip a ha,L.flip b hb⟩,?_,?_⟩
    · exact (L.rp _ ha).trans (hp.trans (L.rp _ hb).symm)
    · simp only [flipPair,big,small,L.rx a ha,L.ry a ha,L.rx b hb,L.ry b hb,L.rD a ha,L.rE b hb]
      rw [insert_comm (L.y a),insert_comm (L.y b)]
      exact hdis
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb,_⟩ := L.arc_data h
    simp only [flipPair,L.inv a ha,L.inv b hb]
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb,_⟩ := L.arc_data h
    simp only [src,dst,flipPair,L.rx a ha,L.rx b hb]
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb,_⟩ := L.arc_data h
    simp only [src,dst,flipPair,L.ry a ha,L.ry b hb]
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb,_⟩ := L.arc_data h
    simp only [marks,flipPair,L.rD a ha,L.rE b hb,L.rp a ha]
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb,_,hdis⟩ := L.arc_data h
    have h₁ : L.x a ≠ L.y b := fun e =>
      disjoint_left.mp hdis (show L.x a ∈ L.big a by simp [big]) (by rw [e];simp [small])
    have h₂ : L.x b ≠ L.y a := fun e =>
      disjoint_left.mp hdis (show L.x b ∈ L.big a by rw [e];simp [big]) (by simp [small])
    simp [state,src,dst,(L.xe a ha).symm,(L.xe b hb).symm,h₁.symm,h₂.symm]
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb,hp,hdis⟩ := L.arc_data h
    have h₁ : L.x a ∉ L.E b := fun hx => disjoint_left.mp hdis
        (show L.x a ∈ L.big a by simp [big]) (by simp [small,hx])
    have h₂ : L.y a ∉ L.E b := fun hx => disjoint_left.mp hdis
        (show L.y a ∈ L.big a by simp [big]) (by simp [small,hx])
    have h₃ : L.x b ∉ L.D a := fun hx => disjoint_left.mp hdis
        (show L.x b ∈ L.big a by simp [big,hx]) (by simp [small])
    have h₄ : L.y b ∉ L.D a := fun hx => disjoint_left.mp hdis
        (show L.y b ∈ L.big a by simp [big,hx]) (by simp [small])
    have h₅ : L.x b ∉ L.E b := fun hx => L.xD b hb (L.sub b hb hx)
    have h₆ : L.y b ∉ L.E b := fun hx => L.yD b hb (L.sub b hb hx)
    have h₇ : L.x b ≠ L.p a := hp.symm ▸ L.xp b hb
    have h₈ : L.y b ≠ L.p a := hp.symm ▸ L.yp b hb
    rw [disjoint_comm]
    simp [state,src,dst,marks,(L.xp a ha).symm,(L.yp a ha).symm,L.xD a ha,L.yD a ha,h₁,h₂,h₃,h₄,h₅,h₆,h₇.symm,h₈.symm]
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb,_⟩ := L.arc_data h
    apply (card_union_le _ _).trans
    refine Nat.add_le_add (show (L.marks (a,b)).card ≤ 8 from ?_) (show _ ≤ 4 from ?_)
    · exact (card_insert_le _ _).trans (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add (L.sizeD _ ha) (L.sizeE _ hb))) 1)
    · exact (card_union_le _ _).trans (Nat.add_le_add (state_card _) (state_card _))

variable [Fintype V]

set_option maxRecDepth 100000 in
lemma arc_mass {M B : ℕ} (hc : L.Costs M B) :
    L.S.card ^ 2 ≤ Fintype.card V * (L.arcs.card + L.S.card * (7 * B)) := by
  let f (p : V) := (L.S.filter fun a => L.p a = p).card
  have hf : ∑ p, f p = L.S.card := by
    simpa [f] using (card_eq_sum_card_fiberwise (s := L.S) (t := univ) (f := L.p)
      (fun a _ => mem_univ (L.p a))).symm
  have hs : L.S.card ^ 2 ≤ Fintype.card V * ∑ p, f p ^ 2 := by
    simpa only [card_univ,Nat.cast_id,hf] using
      (sq_sum_le_card_mul_sum_sq (s := univ) (f := f))
  let row := fun a => L.S.filter fun b => L.p a = L.p b ∧ Disjoint (L.big a) (L.small b)
  have hrow : ∑ a ∈ L.S, (row a).card = L.arcs.card := by
    unfold arcs
    rw [card_filter, sum_product]
    exact sum_congr rfl fun a _ => card_filter _ _
  have hpoint (a : I) (ha : a ∈ L.S) : f (L.p a) ≤ (row a).card + 7*B := by
    let T := fun v => L.S.filter fun b => L.p b = L.p a ∧ v ∈ L.small b
    have hc' : L.S.filter (fun b => L.p b = L.p a) ⊆ row a ∪ (L.big a).biUnion T := by
      intro b hb
      obtain ⟨hb,hp⟩ := mem_filter.mp hb
      by_cases h : Disjoint (L.big a) (L.small b)
      · exact mem_union_left _ (mem_filter.mpr ⟨hb,hp.symm,h⟩)
      · obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp h
        exact mem_union_right _ (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨hb,hp,hv'⟩⟩)
    refine (card_le_card hc').trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => B)
        (fun v _ => hc.fixLabel (L.p a) v)).trans ?_)
    rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (L.big_card ha)
  refine hs.trans (Nat.mul_le_mul_left _ ?_)
  calc
    _ = ∑ a ∈ L.S, f (L.p a) := by
      rw [← sum_fiberwise' L.S L.p f]
      apply sum_congr rfl
      intro p _
      rw [sum_const, smul_eq_mul,sq]
    _ ≤ ∑ a ∈ L.S, ((row a).card + 7*B) := sum_le_sum hpoint
    _ = _ := by rw [sum_add_distrib,hrow,sum_const,smul_eq_mul]

set_option maxRecDepth 100000 in
lemma arc_mass_lower {M B : ℕ} (hc : L.Costs M B)
    (h : 14 * Fintype.card V * B ≤ L.S.card) :
    L.S.card ^ 2 ≤ 2 * Fintype.card V * L.arcs.card := by
  have hs := L.arc_mass hc
  have h' := Nat.mul_le_mul_left L.S.card h
  rw [mul_add, mul_left_comm (Fintype.card V) L.S.card,
    mul_left_comm (Fintype.card V) 7, ← mul_assoc L.S.card 7, mul_comm L.S.card 7,
    mul_assoc 7 L.S.card] at hs
  rw [mul_assoc 14, mul_left_comm L.S.card 14, ← sq] at h'
  rw [mul_assoc]
  omega

end Long713.StepFamily

end

section

open Finset
open scoped Classical
namespace Long713.StepFamily

variable {V I : Type} [DecidableEq V] {G : SimpleGraph V} (L : StepFamily G I)

set_option maxRecDepth 100000 in
noncomputable def pinRows (A : Finset I) (v : V) (mk : I → I → I × I) : Finset (I × I) :=
  A.biUnion fun a => (L.S.filter fun b => L.x b = v ∧ L.p b = L.p a).image (mk a)

set_option maxRecDepth 100000 in
lemma pinRows_le {M B : ℕ} (hc : L.Costs M B) {A : Finset I} (hA : A.card ≤ B)
    (v : V) (mk : I → I → I × I) : (L.pinRows A v mk).card ≤ M * B := by
  rw [mul_comm]
  refine le_trans (b := A.card * M) ?_ (Nat.mul_le_mul_right _ hA)
  exact card_biUnion_le_card_mul _ _ _ fun a _ =>
    card_image_le.trans (hc.fixSourceLabel v (L.p a))

set_option maxRecDepth 100000 in
lemma pinRows_mem {A : Finset I} {v : V} (mk : I → I → I × I)
    {a b : I} (ha : a ∈ A) (hb : b ∈ L.S) (hx : L.x b = v) (hp : L.p a = L.p b) :
    mk a b ∈ L.pinRows A v mk :=
  mem_biUnion.mpr ⟨a,ha,mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,hx,hp.symm⟩,rfl⟩⟩

set_option maxRecDepth 100000 in
lemma mark_pin {M B : ℕ} (hc : L.Costs M B) (c : V) (i : V × V) :
    (L.arcs.filter fun e => L.src e = i ∧ c ∈ L.marks e).card ≤ 3*M*B := by
  let A := L.S.filter fun a => L.p a = c ∧ i.1 ∈ L.small a
  let P := L.S.filter fun a => L.x a = i.1 ∧ c ∈ L.D a
  let Q := L.S.filter fun b => L.x b = i.2 ∧ c ∈ L.D b
  let T := L.pinRows A i.2 Prod.mk ∪ L.pinRows P i.2 Prod.mk ∪
    L.pinRows Q i.1 (fun b a => (a,b))
  refine le_trans (b := T.card) (card_le_card ?_) ?_
  · rintro ⟨a,b⟩ he
    obtain ⟨hab,hs,hm⟩ := mem_filter.mp he
    obtain ⟨ha,hb,hp,_⟩ := L.arc_data hab
    have hx : L.x a = i.1 := congrArg Prod.fst hs
    have hy : L.x b = i.2 := congrArg Prod.snd hs
    change c ∈ insert (L.p a) (L.D a ∪ L.E b) at hm
    simp only [mem_insert, mem_union] at hm
    rcases hm with h | h | h
    · have hA : a ∈ A := mem_filter.mpr ⟨ha,h.symm,mem_insert.mpr (Or.inl hx.symm)⟩
      exact mem_union_left _ (mem_union_left _ (L.pinRows_mem Prod.mk hA hb hy hp))
    · have hP : a ∈ P := mem_filter.mpr ⟨ha,hx,h⟩
      exact mem_union_left _ (mem_union_right _ (L.pinRows_mem Prod.mk hP hb hy hp))
    · have hQ : b ∈ Q := mem_filter.mpr ⟨hb,hy,L.sub b hb h⟩
      exact mem_union_right _ (L.pinRows_mem (fun b a => (a,b)) hQ ha hx hp.symm)
  · unfold T
    refine (card_union_le _ _).trans ?_
    rw [show 3*M*B = M*B + M*B + M*B by ring]
    exact Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
      (L.pinRows_le hc (hc.fixLabel c i.1) _ _) (L.pinRows_le hc (hc.fixSourceMark i.1 c) _ _)))
      (L.pinRows_le hc (hc.fixSourceMark i.2 c) _ _)

set_option maxRecDepth 100000 in
lemma next_pin {M B : ℕ} (hc : L.BoundedCosts M B) (c : V) (i : V × V) :
    (L.arcs.filter fun e => L.src e = i ∧ c ∈ state (L.dst e)).card ≤ 3*M*B := by
  let P := L.S.filter fun a => L.x a = i.1 ∧ L.y a = c
  let Q := L.S.filter fun b => L.x b = i.2 ∧ L.y b = c
  let T := L.pinRows P i.2 Prod.mk ∪ L.pinRows Q i.1 (fun b a => (a,b))
  refine le_trans (b := T.card) (card_le_card ?_) ?_
  · rintro ⟨a,b⟩ he
    obtain ⟨hab,hs,hm⟩ := mem_filter.mp he
    obtain ⟨ha,hb,hp,_⟩ := L.arc_data hab
    have hx : L.x a = i.1 := congrArg Prod.fst hs
    have hy : L.x b = i.2 := congrArg Prod.snd hs
    change c ∈ ({L.y a,L.y b} : Finset V) at hm
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with h | h
    · have hP : a ∈ P := mem_filter.mpr ⟨ha,hx,h.symm⟩
      exact mem_union_left _ (L.pinRows_mem Prod.mk hP hb hy hp)
    · have hQ : b ∈ Q := mem_filter.mpr ⟨hb,hy,h.symm⟩
      exact mem_union_right _ (L.pinRows_mem (fun b a => (a,b)) hQ ha hx hp.symm)
  · unfold T
    refine (card_union_le _ _).trans ?_
    rw [show 3*M*B = M*B + M*B + M*B by ring]
    exact (Nat.add_le_add (L.pinRows_le hc.toCosts (hc.fixSourceNext i.1 c) _ _)
      (L.pinRows_le hc.toCosts (hc.fixSourceNext i.2 c) _ _)).trans (Nat.le_add_right _ _)

end Long713.StepFamily

end

section

namespace Long713
open Finset SimpleGraph
open scoped Classical

variable {V I : Type} [DecidableEq V] {G : SimpleGraph V}

omit [DecidableEq V] in
set_option maxRecDepth 100000 in
lemma sees_witness_pair {x p y : V} {F : Finset V} (h : SeesSide G x p y F) :
    ∃ u : Fin 2 → V, Function.Injective u ∧
      ∀ k, u k ∈ F ∧ G.Adj x (u k) ∧ G.Adj y (u k) ∧ G.Adj p (u k) := by
  obtain ⟨a,b,hab,ha,hb,xa,pa,ya,xb,pb,yb⟩ := h
  refine ⟨fun k => if k = 0 then a else b, ?_, ?_⟩
  · intro i j he
    change (if i = 0 then a else b) = (if j = 0 then a else b) at he
    split_ifs at he with h₁ h₂ h₃
    · exact h₁.trans h₂.symm
    · exact False.elim (hab he)
    · exact False.elim (hab he.symm)
    · omega
  · intro k
    by_cases hk : k = 0
    · simpa only [if_pos hk] using And.intro ha ⟨xa, ya, pa⟩
    · simpa only [if_neg hk] using And.intro hb ⟨xb, yb, pb⟩

namespace StepFamily
variable (L : StepFamily G I)

set_option maxRecDepth 100000 in
lemma walk_union_size (w : Fin 256 → I × I) (hw : ∀ i, w i ∈ L.arcs) :
    (univ.biUnion fun i => L.marks (w i) ∪ state (L.src (w i))).card ≤ 4096 := by
  apply le_trans Finset.card_biUnion_le
  have h (i : Fin 256) (_ : i ∈ univ) :
      (L.marks (w i) ∪ state (L.src (w i))).card ≤ 10 := by
    obtain ⟨ha, hb⟩ := mem_product.mp (mem_filter.mp (hw i)).1
    have hm : (L.marks (w i)).card ≤ 8 := by
      unfold marks
      apply le_trans (card_insert_le _ _)
      have hu := card_union_le (L.D (w i).1) (L.E (w i).2)
      have hD := L.sizeD _ ha
      have hE := L.sizeE _ hb
      omega
    have hs : (state (L.src (w i))).card ≤ 2 := by
      unfold state
      exact (card_insert_le _ _).trans (by simp)
    exact (card_union_le _ _).trans (by omega)
  apply le_trans (Finset.sum_le_card_nsmul _ _ _ h)
  norm_num

set_option maxRecDepth 100000 in
theorem contains (w : Fin 256 → I × I) (hw : ∀ i, w i ∈ L.arcs)
    (close : ∀ i, L.dst (w i) = L.src (w (i+1)))
    (ec : ∀ i j, i ≠ j → Disjoint (L.marks (w i)) (L.marks (w j)))
    (sc : ∀ i j, i ≠ j → Disjoint (state (L.src (w i))) (state (L.src (w j))))
    (cross : ∀ i j, Disjoint (L.marks (w i)) (state (L.src (w j)))) :
    ¬ H.Free G := by
  have mem (i : Fin 256) := mem_product.mp (mem_filter.mp (hw i)).1
  have eqp (i : Fin 256) := (mem_filter.mp (hw i)).2.1
  have apart (i : Fin 256) := Finset.disjoint_left.mp (mem_filter.mp (hw i)).2.2
  let F := univ.biUnion fun i => L.marks (w i) ∪ state (L.src (w i))
  have inF (i : Fin 256) {v : V} (h : v ∈ L.marks (w i)) : v ∈ F :=
    mem_biUnion.mpr ⟨i, mem_univ _, mem_union_left _ h⟩
  have inS (i : Fin 256) {v : V} (h : v ∈ state (L.src (w i))) : v ∈ F :=
    mem_biUnion.mpr ⟨i, mem_univ _, mem_union_right _ h⟩
  obtain ⟨z, hz, hn, hzside⟩ := L.spare (w 255).1 (mem 255).1 F (L.walk_union_size w hw)
  let a (j : Fin 2) (i : Fin 256) := if j = 0 then (w i).1 else (w i).2
  let x (j : Fin 2) (i : Fin 256) := L.x (a j i)
  let p (j : Fin 2) (i : Fin 256) := if j = 0 ∧ i = 255 then z else L.p (a j i)
  let U (j : Fin 2) (i : Fin 256) := if j = 0 then L.D (w i).1 else L.E (w i).2
  have sides (j : Fin 2) (i : Fin 256) :
      SeesSide G (x j i) (p j i) (x j (i+1)) (U j i) := by
    have ⟨hx, hy⟩ := Prod.mk.inj (close i)
    by_cases hj : j = 0
    · subst j
      simp only [x, p, a, U, if_true, true_and, ← hx]
      by_cases hi : i = 255
      · subst i; exact hzside
      · rw [if_neg hi]
        obtain ⟨u,v,h,h₁,h₂,hadj⟩ := L.side _ (mem i).1
        exact ⟨u,v,h,L.sub _ (mem i).1 h₁,L.sub _ (mem i).1 h₂,hadj⟩
    · simp only [x, p, a, U, hj, if_false, false_and, ← hy]
      exact L.side _ (mem i).2
  choose u hu using fun j i => sees_witness_pair (sides j i)
  have um (j i k) := ((hu j i).2 k).1
  have adj (j i k) := ((hu j i).2 k).2
  have sep (i : Fin 256) {v : V} (hD : v ∈ L.D (w i).1) (hE : v ∈ L.E (w i).2) :
      False := apart i (mem_insert_of_mem (mem_insert_of_mem hD))
        (mem_insert_of_mem (mem_insert_of_mem hE))
  have zm : z ∉ L.E (w 255).2 := by
    intro he
    rcases hz with hd | hf
    · exact sep 255 hd he
    · exact hf (inF 255 (mem_insert_of_mem (mem_union_right _ he)))
  have xi (i : Fin 256) : Function.Injective (fun j => x j i) := by
    have h : L.x (w i).1 ≠ L.x (w i).2 := by
      intro he
      apply apart i (mem_insert_self _ _)
      rw [he]
      exact mem_insert_self _ _
    intro j j' he
    simp only [x, a] at he
    split_ifs at he <;> first | omega | exact False.elim (h he) | exact False.elim (h he.symm)
  have ui (i : Fin 256) :
      Function.Injective (fun t : Fin 2 × Fin 2 => u t.1 i t.2) := by
    rintro ⟨j,k⟩ ⟨j',k'⟩ he
    change u j i k = u j' i k' at he
    by_cases hj : j = j'
    · subst j'
      exact Prod.ext rfl ((hu j i).1 he)
    have h₁ := um j i k
    have h₂ := um j' i k'
    rw [he] at h₁
    unfold U at h₁ h₂
    by_cases h : j = 0
    · rw [if_pos h] at h₁
      rw [if_neg (show j' ≠ 0 by omega)] at h₂
      exact False.elim (sep i h₁ h₂)
    · rw [if_neg h] at h₁
      rw [if_pos (show j' = 0 by omega)] at h₂
      exact False.elim (sep i h₂ h₁)
  have pu (i : Fin 256) (j j' : Fin 2) (k : Fin 2) : p j i ≠ u j' i k := by
    by_cases he : p j i = p j' i
    · rw [he]
      exact (adj j' i k).2.2.ne
    have hu' := um j' i k
    by_cases hj' : j' = 0
    · subst j'
      have hj : j ≠ 0 := fun e => he (by rw [e])
      simp only [p, a, hj, false_and, if_false, ← eqp]
      exact fun e => L.pD _ (mem i).1 (e.symm ▸ hu')
    · simp only [p, a, U, hj', if_false, false_and] at hu' he
      by_cases hj : j = 0
      · subst j
        by_cases hi : i = 255
        · subst i
          intro e
          change z = u j' 255 k at e
          exact zm (e.symm ▸ hu')
        · simp [hi, eqp] at he
      · simp [hj] at he
  have shared (i : Fin 256) : p 0 i = p 1 i ↔ i.val < 255 := by
    by_cases hi : i = 255
    · subst i
      simp [p, a, ← eqp, hn]
    · have hl : i.val < 255 := by omega
      simp [p, a, hi, eqp, hl]
  let em (v : V) (i : Fin 256) := v ∈ L.marks (w i) ∨ (i = 255 ∧ v = z ∧ z ∉ F)
  let sm (v : V) (i : Fin 256) := v ∈ state (L.src (w i))
  have clean (i j : Fin 256) (h : i ≠ j) (v : V) (hi : em v i) (hj : em v j) : False := by
    rcases hi with hi | ⟨rfl,rfl,hf⟩ <;> rcases hj with hj | ⟨rfl,he,hf'⟩
    · exact Finset.disjoint_left.mp (ec i j h) hi hj
    · exact hf' (he ▸ inF i hi)
    · exact hf (inF j hj)
    · exact h rfl
  have disj (v : V) (i j : Fin 256) (hi : em v i) (hj : sm v j) : False := by
    rcases hi with hi | ⟨rfl,rfl,hf⟩
    · exact Finset.disjoint_left.mp (cross i j) hi hj
    · exact hf (inS j hj)
  have xm (j : Fin 2) (i : Fin 256) : sm (x j i) i := by
    unfold sm x a
    split <;> simp [state, src]
  have pm (j : Fin 2) (i : Fin 256) : em (p j i) i := by
    unfold p
    split
    · next h =>
      obtain ⟨rfl,rfl⟩ := h
      rcases hz with hd | hf
      · exact Or.inl (mem_insert_of_mem (mem_union_left _ hd))
      · exact Or.inr ⟨rfl,rfl,hf⟩
    · left
      unfold a
      split <;> simp [marks, eqp]
  have wm (j : Fin 2) (i : Fin 256) (k : Fin 2) : em (u j i k) i := by
    left
    apply mem_insert_of_mem
    have h := um j i k
    unfold U at h
    split at h
    · exact mem_union_left _ h
    · exact mem_union_right _ h
  have ri := ringInjective_of_marks x p u (fun i => i) em sm clean
    (fun i j h v hv => Finset.disjoint_left.mp (sc i j h) hv) disj xm pm wm xi ui pu shared
  intro h
  exact h (rings_copy G x p u ri adj)

end StepFamily
end Long713

end

section

open Matrix Finset
namespace Long713

set_option maxRecDepth 100000 in
lemma walk_convex_max (f : ℕ → ℝ) (n : ℕ) (hf : f 0 ≤ f n)
    (h : ∀ i : ℕ, 2 * f (i+1) ≤ f i + f (i+2)) :
    ∀ j ≤ n, f j ≤ f n := by
  have left (a : ℕ) (ha : a < n) (hm : ∀ j ≤ n, f j ≤ f a) : f a ≤ f 0 := by
    induction a with
    | zero => exact le_rfl
    | succ a ih =>
      have ht : f (a+1) ≤ f a := by linarith [h a, hm (a+2) (by omega)]
      exact ht.trans (ih (by omega) (fun j hj => (hm j hj).trans ht))
  obtain ⟨a, ha, hm⟩ := exists_max_image (range (n+1)) f
    ⟨0, mem_range.mpr (by omega)⟩
  have hm' (i : ℕ) (hi : i ≤ n) := hm i (mem_range.mpr (by omega))
  have hn := mem_range.mp ha
  intro j hj
  apply le_trans (hm' j hj)
  rcases lt_or_eq_of_le (show a ≤ n by omega) with hl | rfl
  · exact (left a hl hm').trans hf
  · exact le_rfl

variable {ι : Type*} [Fintype ι]

set_option maxRecDepth 100000 in
lemma walk_trace_lower [Nonempty ι] (M : Matrix ι ι ℝ) (h : ι → ℝ)
    (hp : ∀ i, 0 < h i) (hf : M *ᵥ h = h) : 1 ≤ trace (M * Mᵀ) := by
  have hs : 0 < ∑ i, h i ^ 2 := Finset.sum_pos
    (fun i _ => pow_pos (hp i) _) univ_nonempty
  apply (mul_le_mul_iff_left₀ hs).mp
  rw [one_mul]
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have he : (∑ j, M i j * h j) = h i := congrFun hf i
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (M i) h
  rw [he] at hcs
  simpa only [sq, Finset.sum_mul] using hcs

variable [DecidableEq ι]

set_option maxRecDepth 100000 in
lemma walk_power_fixes (A : Matrix ι ι ℝ) (h : ι → ℝ) (hf : A *ᵥ h = h) (n : ℕ) :
    A^n *ᵥ h = h := by
  induction n with
  | zero => rw [pow_zero, one_mulVec]
  | succ n ih => rw [pow_succ, ← mulVec_mulVec, hf, ih]

set_option maxRecDepth 100000 in
lemma walk_even_trace_lower [Nonempty ι] (A : Matrix ι ι ℝ) (h : ι → ℝ)
    (hp : ∀ i, 0 < h i) (hf : A *ᵥ h = h) (hA : Aᵀ = A) (n : ℕ) :
    1 ≤ trace (A^(n+n)) := by
  have ht := walk_trace_lower (A^n) h hp (walk_power_fixes A h hf n)
  rwa [transpose_pow, hA, ← pow_add] at ht

set_option maxRecDepth 100000 in
lemma walk_trace_convex (A : Matrix ι ι ℝ) (hA : Aᵀ = A) (z : ℝ) (hz : 0 ≤ z)
    (i : ℕ) :
    2 * (z^(i+1) * trace (A^((i+1)+(i+1)))) ≤
      z^i * trace (A^(i+i)) + z^(i+2) * trace (A^((i+2)+(i+2))) := by
  have hd := frobenius_nonneg (A^i - z • A^(i+2))
  simp only [transpose_sub, transpose_smul, transpose_pow, hA, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, trace_sub, trace_smul,
    smul_eq_mul, ← pow_add] at hd
  rw [show i + (i+2) = i+1+(i+1) by omega,
      show i+2+i = i+1+(i+1) by omega] at hd
  have ht := mul_nonneg (pow_nonneg hz i) hd
  rw [pow_succ z (i+1), pow_succ z i]
  linarith only [ht]

set_option maxRecDepth 100000 in
theorem walk_trace_growth [Nonempty ι] (A : Matrix ι ι ℝ) (h : ι → ℝ)
    (hp : ∀ i, 0 < h i) (hf : A *ᵥ h = h) (hA : Aᵀ = A)
    (n : ℕ) (z : ℝ) (hz : 0 < z) (hN : (Fintype.card ι : ℝ) ≤ z^(n+1)) :
    trace (A^(n+n)) ≤ z * trace (A^((n+1)+(n+1))) := by
  let f (i : ℕ) := z^i * trace (A^(i+i))
  have h0 : f 0 ≤ f (n+1) := by
    simp only [f, Nat.zero_add, pow_zero, one_mul, trace_one]
    exact hN.trans (le_mul_of_one_le_right (pow_nonneg hz.le _)
      (walk_even_trace_lower A h hp hf hA (n+1)))
  have ht := walk_convex_max f (n+1) h0 (walk_trace_convex A hA z hz.le) n (by omega)
  unfold f at ht
  rw [pow_succ z n, mul_assoc] at ht
  exact (mul_le_mul_iff_right₀ (pow_pos hz n)).mp ht

end Long713

namespace Long713
open Matrix Finset

variable {ι : Type*} [Fintype ι]

set_option maxRecDepth 100000 in
lemma walk_quadratic_bound (R : Matrix ι ι ℝ) (h x : ι → ℝ) (c : ℝ)
    (hp : ∀ i, 0 < h i) (hR : Rᵀ = R) (hr : ∀ i j, 0 ≤ R i j)
    (hd : R *ᵥ h ≤ c • h) :
    (∑ i, ∑ j, x i * (R i j * x j)) ≤ c * ∑ i, x i ^ 2 := by
  let D (i j : ι) := x i ^ 2 / h i * (R i j * h j)
  have hD : (∑ i, ∑ j, D i j) ≤ c * ∑ i, x i ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    unfold D
    rw [← Finset.mul_sum]
    calc
      _ = x i ^ 2 / h i * (R *ᵥ h) i := rfl
      _ ≤ x i ^ 2 / h i * (c * h i) :=
        mul_le_mul_of_nonneg_left (hd i) (div_nonneg (sq_nonneg _) (hp i).le)
      _ = _ := by
        rw [mul_comm c (h i), ← mul_assoc, div_mul_cancel₀ _ (hp i).ne', mul_comm]
  have pair (i j : ι) : 2 * (x i * (R i j * x j)) ≤ D i j + D j i := by
    have he : R j i = R i j := congrArg (fun M => M i j) hR
    unfold D
    rw [he]
    field_simp [hp i, hp j]
    linarith only [mul_nonneg (hr i j) (sq_nonneg (x i * h j - x j * h i))]
  have ht : 2 * (∑ i, ∑ j, x i * (R i j * x j)) ≤
      ∑ i, ∑ j, (D i j + D j i) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => pair i j
  simp only [Finset.sum_add_distrib] at ht
  rw [Finset.sum_comm (f := fun i j => D j i)] at ht
  linarith only [hD, ht]

set_option maxRecDepth 100000 in
lemma walk_trace_domination (R M : Matrix ι ι ℝ) (h : ι → ℝ) (c : ℝ)
    (hp : ∀ i, 0 < h i) (hR : Rᵀ = R) (hr : ∀ i j, 0 ≤ R i j)
    (hd : R *ᵥ h ≤ c • h) :
    trace (R * (M * Mᵀ)) ≤ c * trace (M * Mᵀ) := by
  rw [trace_mul_cycle', trace_mul_comm M Mᵀ]
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simpa only [sq, Finset.mul_sum] using
    walk_quadratic_bound R h (fun j => M j i) c hp hR hr hd

set_option maxRecDepth 100000 in
lemma walk_vec_mono (M : Matrix ι ι ℝ) (hM : ∀ i j, 0 ≤ M i j)
    {x y : ι → ℝ} (hxy : x ≤ y) : M *ᵥ x ≤ M *ᵥ y := by
  intro i
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxy j) (hM i j)

set_option maxRecDepth 100000 in
lemma walk_mul_nonneg (U V : Matrix ι ι ℝ) (hU : ∀ i j, 0 ≤ U i j)
    (hV : ∀ i j, 0 ≤ V i j) : ∀ i j, 0 ≤ (U * V) i j := by
  intro i j
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hU i k) (hV k j)

variable {C : Type*} [Fintype C]

set_option maxRecDepth 100000 in
lemma walk_summed_rows (U V : C → Matrix ι ι ℝ) (h : ι → ℝ) (k q : ℝ)
    (hU : ∀ c i j, 0 ≤ U c i j) (hq : 0 ≤ q)
    (hV : ∀ c, V c *ᵥ h ≤ q • h) (hk : (∑ c, U c *ᵥ h) ≤ k • h) :
    (∑ c, U c * V c) *ᵥ h ≤ (k*q) • h := by
  rw [Matrix.sum_mulVec]
  intro i
  rw [Finset.sum_apply]
  calc
    _ ≤ ∑ c, q * (U c *ᵥ h) i := by
      apply Finset.sum_le_sum
      intro c _
      rw [← mulVec_mulVec]
      have ht := walk_vec_mono (U c) (hU c) (hV c)
      rw [mulVec_smul] at ht
      exact ht i
    _ = q * (∑ c, U c *ᵥ h) i := by rw [Finset.sum_apply, Finset.mul_sum]
    _ ≤ q * (k * h i) := mul_le_mul_of_nonneg_left (hk i) hq
    _ = _ := by simp only [Pi.smul_apply, smul_eq_mul]; ring

variable [DecidableEq ι]

set_option maxRecDepth 100000 in
lemma walk_sum_trace_bound (A : Matrix ι ι ℝ) (R : C → Matrix ι ι ℝ)
    (h : ι → ℝ) (b : ℝ) (n : ℕ) (hp : ∀ i, 0 < h i) (hA : Aᵀ = A)
    (hR : ∀ c, (R c)ᵀ = R c) (hr : ∀ c i j, 0 ≤ R c i j)
    (hd : (∑ c, R c) *ᵥ h ≤ b • h) :
    (∑ c, trace (R c * A^(n+n))) ≤ b * trace (A^(n+n)) := by
  have symm : (∑ c, R c)ᵀ = ∑ c, R c := by simp only [transpose_sum, hR]
  have pos (i j : ι) : 0 ≤ (∑ c, R c) i j := by
    rw [Matrix.sum_apply]
    exact Finset.sum_nonneg fun c _ => hr c i j
  have ht := walk_trace_domination (∑ c, R c) (A^n) h b hp symm pos hd
  rwa [transpose_pow, hA, ← pow_add, Matrix.sum_mul, trace_sum] at ht

end Long713

namespace Long713
open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {C D : Type*} [Fintype C] [Fintype D]

set_option maxRecDepth 100000 in
lemma walk_pow_nonneg (A : Matrix ι ι ℝ) (ha : ∀ i j, 0 ≤ A i j) (b : ℕ) :
    ∀ i j, 0 ≤ (A^b) i j := by
  induction b with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split <;> simp
  | succ b ih => rw [pow_succ]; exact walk_mul_nonneg _ _ ih ha

set_option maxRecDepth 100000 in
lemma walk_symbol_bound (A : Matrix ι ι ℝ) (X : C → Matrix ι ι ℝ)
    (h : ι → ℝ) (k q : ℝ) (b j : ℕ)
    (hp : ∀ i, 0 < h i) (hA : Aᵀ = A) (ha : ∀ i j, 0 ≤ A i j)
    (hX : ∀ c, (X c)ᵀ = X c) (hx : ∀ c i j, 0 ≤ X c i j)
    (hq : 0 ≤ q) (hv : ∀ c, A^b *ᵥ (X c *ᵥ h) ≤ q • h)
    (hk : (∑ c, X c *ᵥ h) ≤ k • h)
    (hb : Even b) (hl : b ≤ j) (hr : j ≤ 254) :
    (∑ c, trace (X c * A^j * X c * A^(254+b-j))) ≤ (k*q) * trace (A^254) := by
  let R (c : C) := X c * (A^b * X c)
  have symm (c : C) : (R c)ᵀ = R c := by
    simp only [R, transpose_mul, transpose_pow, hA, hX, Matrix.mul_assoc]
  have pos (c : C) : ∀ i j, 0 ≤ R c i j :=
    walk_mul_nonneg _ _ (hx c) (walk_mul_nonneg _ _ (walk_pow_nonneg A ha b) (hx c))
  have rows : (∑ c, R c) *ᵥ h ≤ (k*q) • h := by
    apply walk_summed_rows X (fun c => A^b * X c) h k q hx hq _ hk
    intro c
    rw [← mulVec_mulVec]
    exact hv c
  apply le_trans _ (walk_sum_trace_bound A R h (k*q) 127 hp hA symm pos rows)
  apply Finset.sum_le_sum
  intro c _
  have ht := trace_interpolation A (X c) hA (hX c)
    (show Even (254+b) from (show Even (254:ℕ) from ⟨127,rfl⟩).add hb)
    hb hl (by omega)
  rw [Nat.add_sub_cancel] at ht
  unfold R
  rw [← Matrix.mul_assoc (X c) (A^b)]
  exact ht

set_option maxRecDepth 100000 in
noncomputable def edgeMass (A : Matrix ι ι ℝ) (B : C → Matrix ι ι ℝ) (j : ℕ) : ℝ :=
  ∑ c, trace (B c * A^(j-1) * B c * A^(256-j-1))

set_option maxRecDepth 100000 in
noncomputable def stateMass (A : Matrix ι ι ℝ) (P : D → Matrix ι ι ℝ) (j : ℕ) : ℝ :=
  ∑ c, trace (P c * A^j * P c * A^(256-j))

set_option maxRecDepth 100000 in
noncomputable def collisionMass (A : Matrix ι ι ℝ) (B : C → Matrix ι ι ℝ)
    (P : D → Matrix ι ι ℝ) : ℝ :=
  256 * ((∑ j ∈ Icc 1 255, edgeMass A B j) + (∑ j ∈ Icc 2 254, stateMass A P j))

set_option maxRecDepth 100000 in
structure WalkCore (A : Matrix ι ι ℝ) (B : C → Matrix ι ι ℝ)
    (P : D → Matrix ι ι ℝ) (h : ι → ℝ) (k q : ℝ) : Prop where
  positive : ∀ i, 0 < h i
  fixes : A *ᵥ h = h
  symmA : Aᵀ = A
  nonnegA : ∀ i j, 0 ≤ A i j
  symmB : ∀ c, (B c)ᵀ = B c
  nonnegB : ∀ c i j, 0 ≤ B c i j
  symmP : ∀ c, (P c)ᵀ = P c
  nonnegP : ∀ c i j, 0 ≤ P c i j
  k0 : 0 ≤ k
  q0 : 0 ≤ q
  edgeRow : ∀ c, B c *ᵥ h ≤ q • h
  stateRow : ∀ c, A *ᵥ (P c *ᵥ h) ≤ q • h
  edgeTotal : (∑ c, B c *ᵥ h) ≤ k • h
  stateTotal : (∑ c, P c *ᵥ h) ≤ k • h

variable {A : Matrix ι ι ℝ} {B : C → Matrix ι ι ℝ} {P : D → Matrix ι ι ℝ}
variable {h : ι → ℝ} {k q : ℝ}

set_option maxRecDepth 100000 in
lemma walk_edge_bound (w : WalkCore A B P h k q) {j : ℕ} (hj : j ∈ Icc 1 255) :
    edgeMass A B j ≤ (k*q) * trace (A^254) := by
  obtain ⟨hl, hr⟩ := mem_Icc.mp hj
  have hv (c : C) : A^0 *ᵥ (B c *ᵥ h) ≤ q • h := by
    rw [pow_zero, one_mulVec]
    exact w.edgeRow c
  unfold edgeMass
  rw [show 256-j-1 = 254+0-(j-1) by omega]
  exact walk_symbol_bound A B h k q 0 (j-1) w.positive w.symmA w.nonnegA
    w.symmB w.nonnegB w.q0 hv w.edgeTotal ⟨0,rfl⟩ (by omega) (by omega)

set_option maxRecDepth 100000 in
lemma walk_state_bound (w : WalkCore A B P h k q) {j : ℕ} (hj : j ∈ Icc 2 254) :
    stateMass A P j ≤ (k*q) * trace (A^254) := by
  obtain ⟨hl, hr⟩ := mem_Icc.mp hj
  have hv (c : D) : A^2 *ᵥ (P c *ᵥ h) ≤ q • h := by
    rw [sq, ← mulVec_mulVec]
    have ht := walk_vec_mono A w.nonnegA (w.stateRow c)
    rwa [mulVec_smul, w.fixes] at ht
  exact walk_symbol_bound A P h k q 2 j w.positive w.symmA w.nonnegA
    w.symmP w.nonnegP w.q0 hv w.stateTotal ⟨1,rfl⟩ hl hr

set_option maxRecDepth 100000 in
lemma walk_collision_bound (w : WalkCore A B P h k q) :
    collisionMass A B P ≤ 130048 * (k*q) * trace (A^254) := by
  have he := Finset.sum_le_card_nsmul (Icc 1 255) (edgeMass A B) _
    (fun _ hj => walk_edge_bound w hj)
  have hs := Finset.sum_le_card_nsmul (Icc 2 254) (stateMass A P) _
    (fun _ hj => walk_state_bound w hj)
  rw [Nat.card_Icc, nsmul_eq_mul] at he hs
  norm_num at he hs
  unfold collisionMass
  linarith only [he, hs]

set_option maxRecDepth 100000 in
theorem walk_collision_lt_trace [Nonempty ι] (w : WalkCore A B P h k q)
    (z : ℝ) (hz : 0 < z) (hN : (Fintype.card ι : ℝ) ≤ z^128)
    (small : 130048 * (k*q) * z < 1) :
    collisionMass A B P < trace (A^256) := by
  have ht : 1 ≤ trace (A^256) :=
    walk_even_trace_lower A h w.positive w.fixes w.symmA 128
  have hg : trace (A^254) ≤ z * trace (A^256) :=
    walk_trace_growth A h w.positive w.fixes w.symmA 127 z hz hN
  calc
    _ ≤ 130048 * (k*q) * trace (A^254) := walk_collision_bound w
    _ ≤ 130048 * (k*q) * (z * trace (A^256)) :=
      mul_le_mul_of_nonneg_left hg (mul_nonneg (by norm_num) (mul_nonneg w.k0 w.q0))
    _ = 130048 * (k*q) * z * trace (A^256) := (mul_assoc _ _ _).symm
    _ < _ := mul_lt_of_lt_one_left (lt_of_lt_of_le zero_lt_one ht) small

end Long713

namespace Long713
open Matrix Finset

variable {ι : Type*} [Fintype ι]
variable {C D : Type*} [Fintype C] [Fintype D]

set_option maxRecDepth 100000 in
structure WalkIncidence (M : Matrix ι ι ℝ) (E : C → Matrix ι ι ℝ)
    (v : D → ι → ℝ) (k q : ℝ) : Prop where
  degree : ∀ i, 0 < ∑ j, M i j
  symmM : Mᵀ = M
  nonnegM : ∀ i j, 0 ≤ M i j
  symmE : ∀ c, (E c)ᵀ = E c
  nonnegE : ∀ c i j, 0 ≤ E c i j
  nonnegV : ∀ c i, 0 ≤ v c i
  k0 : 0 ≤ k
  q0 : 0 ≤ q
  edgeRow : ∀ c i, (∑ j, E c i j) ≤ q * ∑ j, M i j
  stateRow : ∀ c i, (∑ j, M i j * v c j) ≤ q * ∑ j, M i j
  edgeTotal : ∀ i j, (∑ c, E c i j) ≤ k * M i j
  stateTotal : ∀ i, (∑ c, v c i) ≤ k

set_option maxRecDepth 100000 in
noncomputable def degreeRoot (M : Matrix ι ι ℝ) (i : ι) := Real.sqrt (∑ j, M i j)

set_option maxRecDepth 100000 in
noncomputable def walkNormalize (h : ι → ℝ) (N : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => N i j / (h i * h j)

omit [Fintype ι] in
set_option maxRecDepth 100000 in
lemma walk_normal_symm (h : ι → ℝ) (N : Matrix ι ι ℝ) (hs : Nᵀ = N) :
    (walkNormalize h N)ᵀ = walkNormalize h N := by
  ext i j
  have he : N j i = N i j := congrArg (fun K => K i j) hs
  simp only [walkNormalize, transpose_apply, of_apply, he, mul_comm]

set_option maxRecDepth 100000 in
lemma walk_normal_vec (h : ι → ℝ) (N : Matrix ι ι ℝ) (v : ι → ℝ) (hp : ∀ i, 0 < h i)
    (i : ι) : (walkNormalize h N *ᵥ (fun j => v j * h j)) i =
      (∑ j, N i j * v j) / h i := by
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [walkNormalize, of_apply]
  field_simp [(hp i).ne', (hp j).ne']

set_option maxRecDepth 100000 in
lemma walk_normal_row (h : ι → ℝ) (N : Matrix ι ι ℝ) (hp : ∀ i, 0 < h i)
    (i : ι) : (walkNormalize h N *ᵥ h) i = (∑ j, N i j) / h i := by
  simpa using walk_normal_vec h N (fun _ => 1) hp i

variable [DecidableEq ι]

set_option maxRecDepth 100000 in
lemma walk_diag_vec (v h : ι → ℝ) : diagonal v *ᵥ h = (fun i => v i * h i) := by
  ext i
  simp [mulVec, dotProduct, diagonal_apply]

set_option maxRecDepth 100000 in
theorem walk_normal_core {M : Matrix ι ι ℝ} {E : C → Matrix ι ι ℝ}
    {v : D → ι → ℝ} {k q : ℝ} (w : WalkIncidence M E v k q) :
    WalkCore (walkNormalize (degreeRoot M) M) (fun c => walkNormalize (degreeRoot M) (E c))
      (fun c => diagonal (v c)) (degreeRoot M) k q := by
  let h := degreeRoot M
  have hp (i : ι) : 0 < h i := Real.sqrt_pos.mpr (w.degree i)
  have hs (i : ι) : h i * h i = ∑ j, M i j := Real.mul_self_sqrt (w.degree i).le
  have scale (i : ι) (a : ℝ) : a * (∑ j, M i j) / h i = a * h i := by
    rw [← hs, ← mul_assoc, mul_div_cancel_right₀ _ (hp i).ne']
  refine ⟨hp, ?_, walk_normal_symm h M w.symmM, ?_, fun c => walk_normal_symm h (E c)
    (w.symmE c), ?_, fun c => diagonal_transpose _, ?_, w.k0, w.q0, ?_, ?_, ?_, ?_⟩
  · ext i
    rw [walk_normal_row h M hp, ← hs, mul_div_cancel_right₀ _ (hp i).ne']
  · exact fun i j => div_nonneg (w.nonnegM i j) (mul_pos (hp i) (hp j)).le
  · exact fun c i j => div_nonneg (w.nonnegE c i j) (mul_pos (hp i) (hp j)).le
  · intro c i j
    rw [diagonal_apply]
    split
    · exact w.nonnegV c i
    · exact le_rfl
  · intro c i
    rw [walk_normal_row h (E c) hp]
    exact (div_le_div_of_nonneg_right (w.edgeRow c i) (hp i).le).trans_eq (scale i q)
  · intro c i
    rw [walk_diag_vec, walk_normal_vec h M _ hp]
    exact (div_le_div_of_nonneg_right (w.stateRow c i) (hp i).le).trans_eq (scale i q)
  · intro i
    rw [Finset.sum_apply]
    simp only [walk_normal_row (degreeRoot M) _ hp, div_eq_mul_inv, ← Finset.sum_mul]
    rw [Finset.sum_comm]
    have hu : (∑ j, ∑ c, E c i j) ≤ k * ∑ j, M i j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => w.edgeTotal i j
    exact (div_le_div_of_nonneg_right hu (hp i).le).trans_eq (scale i k)
  · intro i
    rw [Finset.sum_apply]
    simp only [walk_diag_vec, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (w.stateTotal i) (hp i).le

open Filter

set_option maxRecDepth 100000 in
lemma walk_parameters_eventually (k g : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < (n:ℝ) ^ ((1:ℝ)/64) ∧
      (n:ℝ)^2 ≤ ((n:ℝ)^((1:ℝ)/64))^128 ∧
      130048 * (k * (g * (n:ℝ)^(-(1:ℝ)/50))) * ((n:ℝ)^((1:ℝ)/64)) < 1 := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(-(7/1600:ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (show (0:ℝ) < 7/1600 by norm_num)).comp
      tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => (130048*k*g) * (n:ℝ)^(-(7/1600:ℝ))) atTop
      (nhds 0) := by simpa using ht.const_mul (130048*k*g)
  filter_upwards [eventually_gt_atTop 0, hu.eventually (gt_mem_nhds zero_lt_one)] with n hn he
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  refine ⟨Real.rpow_pos_of_pos hp _, ?_, ?_⟩
  · rw [← Real.rpow_mul_natCast hp.le, show (1:ℝ)/64 * ↑(128:ℕ) = ↑(2:ℕ) by norm_num,
      Real.rpow_natCast]
  · rw [show -(7/1600:ℝ) = -(1:ℝ)/50 + 1/64 by norm_num, Real.rpow_add hp] at he
    linarith only [he]

end Long713

end

section

namespace Long713
open Matrix Finset
open scoped Classical

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι]

set_option maxRecDepth 100000 in
noncomputable def wordMass {n : ℕ} (F : Fin n → σ → Matrix ι ι ℝ)
    (w : Fin n → σ) : ℝ :=
  trace (List.ofFn fun t => F t (w t)).prod

set_option maxRecDepth 100000 in
lemma word_prod_nonneg (l : List (Matrix ι ι ℝ)) (h : ∀ X ∈ l, ∀ i j, 0 ≤ X i j) :
    ∀ i j, 0 ≤ l.prod i j := by
  induction l with
  | nil =>
    intro i j
    rw [List.prod_nil, Matrix.one_apply]
    split <;> simp
  | cons a l ih =>
    rw [List.prod_cons]
    exact walk_mul_nonneg _ _ (h a (List.mem_cons_self ..))
      (ih (fun X hX => h X (List.mem_cons_of_mem _ hX)))

set_option maxRecDepth 100000 in
lemma word_nonneg {n : ℕ} (F : Fin n → σ → Matrix ι ι ℝ)
    (hF : ∀ t s i j, 0 ≤ F t s i j) (w : Fin n → σ) : 0 ≤ wordMass F w := by
  unfold wordMass trace
  apply Finset.sum_nonneg
  intro i _
  apply word_prod_nonneg
  intro X hX
  obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hX
  exact hF t (w t)

variable [Fintype σ]

set_option maxRecDepth 100000 in
lemma word_expand {n : ℕ} (F : Fin n → σ → Matrix ι ι ℝ) :
    (∑ w : Fin n → σ, (List.ofFn fun t => F t (w t)).prod) =
      (List.ofFn fun t => ∑ s, F t s).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => σ)),
      Fintype.sum_prod_type]
    simp only [List.ofFn_succ, List.prod_cons, Fin.consEquiv_apply,
      Fin.cons_zero, Fin.cons_succ]
    rw [Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [← Matrix.mul_sum, ih (fun i => F i.succ)]

set_option maxRecDepth 100000 in
lemma word_trace_expand {n : ℕ} (F : Fin n → σ → Matrix ι ι ℝ) :
    (∑ w, wordMass F w) = trace (List.ofFn fun t => ∑ s, F t s).prod := by
  unfold wordMass
  rw [← trace_sum, word_expand]

set_option maxRecDepth 100000 in
lemma word_total (n : ℕ) (X : σ → Matrix ι ι ℝ) :
    (∑ w : Fin n → σ, wordMass (fun _ => X) w) = trace ((∑ s, X s)^n) := by
  rw [word_trace_expand, List.ofFn_const, List.prod_replicate]

set_option maxRecDepth 100000 in
lemma word_marked_product (A B : Matrix ι ι ℝ) (a d n : ℕ)
    (hd : 1 ≤ d) (hn : a+d < n) :
    trace (List.ofFn fun t : Fin n =>
      if t.val = a ∨ t.val = a+d then B else A).prod =
      trace (B * A^(d-1) * B * A^(n-d-1)) := by
  let u := d-1
  let v := n-(a+d)-1
  have h₁ : d = u+1 := by unfold u; omega
  have h₂ : n = a+(u+v.succ).succ := by unfold u v; omega
  let F (i : ℕ) := if i = a ∨ i = a+d then B else A
  have hp :
      (List.ofFn fun t : Fin (a+(u+v.succ).succ) => F t.val).prod =
        A^a * (B * (A^u * (B * A^v))) := by
    rw [List.ofFn_add, List.prod_append]
    have hpre (t : Fin a) : F t.val = A := by
      unfold F
      rw [if_neg (by omega)]
    simp only [Fin.val_castLE, hpre, List.ofFn_const, List.prod_replicate,
      Fin.val_natAdd]
    rw [List.ofFn_succ, List.prod_cons]
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
    have ha : F a = B := by simp [F]
    rw [ha, List.ofFn_add, List.prod_append]
    have hmid (t : Fin u) : F (a + (t.val + 1)) = A := by
      unfold F
      rw [if_neg (by omega)]
    simp only [Fin.val_castLE, hmid, List.ofFn_const, List.prod_replicate,
      Fin.val_natAdd]
    rw [List.ofFn_succ, List.prod_cons]
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
    have hb : F (a + (u + 1)) = B := by simp [F, h₁]
    have hpost (t : Fin v) : F (a + (u + (t.val + 1) + 1)) = A := by
      unfold F
      rw [if_neg (by omega)]
    rw [hb]
    simp only [hpost, List.ofFn_const, List.prod_replicate]
  change trace (List.ofFn fun t : Fin n => F t.val).prod = _
  rw [h₂, hp, trace_mul_comm (A^a), show a+(u+v.succ).succ-d-1 = v+a by omega,
    pow_add]
  simp only [Matrix.mul_assoc, u]

end Long713

namespace Long713
open Matrix Finset
open scoped Classical

variable {ι σ C : Type*} [Fintype ι] [DecidableEq ι]
variable {n : ℕ}

set_option maxRecDepth 100000 in
noncomputable def wordMark (X : σ → Matrix ι ι ℝ) (R : σ → Prop)
    (a d : ℕ) (t : Fin n) (s : σ) : Matrix ι ι ℝ :=
  if t.val = a ∨ t.val = a+d then (if R s then X s else 0) else X s

set_option maxRecDepth 100000 in
noncomputable def wordCost [Fintype C] (X : σ → Matrix ι ι ℝ)
    (R : C → σ → Prop) (w : Fin n → σ) : ℝ :=
  ∑ i : Fin n, ∑ d ∈ Icc 1 (n-1), ∑ c, wordMass (wordMark X (R c) (min i.val (n-1-d)) d) w

set_option maxRecDepth 100000 in
lemma word_mark_nonneg {X : σ → Matrix ι ι ℝ} (hX : ∀ s i j, 0 ≤ X s i j)
    (R : σ → Prop) (a d : ℕ) (w : Fin n → σ) :
    0 ≤ wordMass (wordMark X R a d) w := by
  apply word_nonneg
  intro t s i j
  unfold wordMark
  split_ifs <;> first | exact hX s i j | exact le_rfl

variable [Fintype C]

set_option maxRecDepth 100000 in
lemma word_cost_nonneg {X : σ → Matrix ι ι ℝ} (hX : ∀ s i j, 0 ≤ X s i j)
    (R : C → σ → Prop) (w : Fin n → σ) : 0 ≤ wordCost X R w :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => word_mark_nonneg hX _ _ _ w

set_option maxRecDepth 100000 in
lemma word_cost_clean {X : σ → Matrix ι ι ℝ} (hX : ∀ s i j, 0 ≤ X s i j)
    (R : C → σ → Prop) (w : Fin n → σ)
    (ht : wordCost X R w < wordMass (fun _ => X) w) :
    ∀ i j : Fin n, i ≠ j → ∀ c, R c (w i) → ¬ R c (w j) := by
  have aux (i j : Fin n) (hij : i.val < j.val) (c : C) (hi : R c (w i)) (hj : R c (w j)) :
      False := by
    let d := j.val - i.val
    have hd : d ∈ Icc 1 (n-1) := mem_Icc.mpr ⟨by unfold d; omega, by unfold d; omega⟩
    have he : min i.val (n-1-d) = i.val := min_eq_left (by unfold d; omega)
    have hw (t : Fin n) : wordMark X (R c) (min i.val (n-1-d)) d t (w t) = X (w t) := by
      rw [he]
      unfold wordMark
      split
      · next h =>
        rcases h with h | h
        · rw [Fin.ext h, if_pos hi]
        · rw [show t = j by apply Fin.ext; unfold d at h; omega, if_pos hj]
      · rfl
    have hm : wordMass (wordMark X (R c) (min i.val (n-1-d)) d) w =
        wordMass (fun _ => X) w := by simp only [wordMass, hw]
    apply (not_lt_of_ge _ ht)
    unfold wordCost
    apply le_trans _ (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => word_mark_nonneg hX _ _ _ w) (mem_univ i))
    apply le_trans _ (Finset.single_le_sum (fun _ _ =>
      Finset.sum_nonneg fun _ _ => word_mark_nonneg hX _ _ _ w) hd)
    apply le_trans _ (Finset.single_le_sum (fun _ _ => word_mark_nonneg hX _ _ _ w) (mem_univ c))
    exact hm.ge
  intro i j hij c hi hj
  rcases lt_or_gt_of_ne hij with ht | ht
  · exact aux i j ht c hi hj
  · exact aux j i ht c hj hi

variable [Fintype σ]

set_option maxRecDepth 100000 in
lemma word_mark_total (X : σ → Matrix ι ι ℝ) (R : σ → Prop)
    (A B : Matrix ι ι ℝ) (hA : ∑ s, X s = A) (hB : ∑ s, (if R s then X s else 0) = B)
    (a d n : ℕ) (hd : 1 ≤ d) (hn : a+d < n) :
    (∑ w : Fin n → σ, wordMass (wordMark X R a d) w) =
      trace (B * A^(d-1) * B * A^(n-d-1)) := by
  have he (t : Fin n) : (∑ s, wordMark X R a d t s) =
      if t.val = a ∨ t.val = a+d then B else A := by
    by_cases h : t.val = a ∨ t.val = a+d
    · simpa only [wordMark, if_pos h] using hB
    · simpa only [wordMark, if_neg h] using hA
  rw [word_trace_expand]
  simp only [he]
  exact word_marked_product A B a d n hd hn

set_option maxRecDepth 100000 in
lemma word_cost_total (X : σ → Matrix ι ι ℝ) (R : C → σ → Prop)
    (A : Matrix ι ι ℝ) (B : C → Matrix ι ι ℝ) (hA : ∑ s, X s = A)
    (hB : ∀ c, ∑ s, (if R c s then X s else 0) = B c) :
    (∑ w : Fin 256 → σ, wordCost X R w) = 256 * ∑ d ∈ Icc 1 255, edgeMass A B d := by
  unfold wordCost
  rw [Finset.sum_comm]
  have he (i : Fin 256) :
      (∑ w : Fin 256 → σ, ∑ d ∈ Icc 1 (256-1), ∑ c,
        wordMass (wordMark X (R c) (min i.val (256-1-d)) d) w) =
          ∑ d ∈ Icc 1 255, edgeMass A B d := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    obtain ⟨hl, hr⟩ := mem_Icc.mp hd
    exact word_mark_total X (R c) A (B c) hA (hB c) _ d 256 hl (by omega)
  simp only [he, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

end Long713

namespace Long713
open Matrix Finset
open scoped Classical

variable {ι σ C D : Type*} [Fintype ι] [DecidableEq ι]
variable [Fintype C] [Fintype D]

set_option maxRecDepth 100000 in
lemma word_state_offsets (A : Matrix ι ι ℝ) (P : D → Matrix ι ι ℝ)
    (hadj : ∀ c, P c * A * P c = 0) :
    (∑ d ∈ Icc 1 255, edgeMass A (fun c => P c * A) d) =
      ∑ d ∈ Icc 2 254, stateMass A P d := by
  have he (d : ℕ) (hd : d ∈ Icc 1 255) : edgeMass A (fun c => P c * A) d =
      stateMass A P d := by
    obtain ⟨hl, hr⟩ := mem_Icc.mp hd
    apply Finset.sum_congr rfl
    intro c _
    rw [Matrix.mul_assoc (P c) A, Matrix.mul_assoc _ (P c * A), Matrix.mul_assoc (P c) A,
      ← pow_succ', ← pow_succ', show d-1+1 = d by omega,
      show 256-d-1+1 = 256-d by omega]
    simp only [Matrix.mul_assoc]
  have h1 : stateMass A P 1 = 0 := by
    unfold stateMass
    simp only [pow_one, hadj, zero_mul, trace_zero, Finset.sum_const_zero]
  have h255 : stateMass A P 255 = 0 := by
    apply Finset.sum_eq_zero
    intro c _
    rw [show (256:ℕ)-255 = 1 by decide, pow_one, Matrix.mul_assoc _ (P c) A,
      trace_mul_comm (P c * A^255), ← Matrix.mul_assoc (P c * A), hadj, zero_mul, trace_zero]
  have hi : Icc (1:ℕ) 255 = insert 1 (insert 255 (Icc 2 254)) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  rw [Finset.sum_congr rfl he, hi, Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), h1, h255, zero_add, zero_add]

variable [Fintype σ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem walk_clean_lt [Nonempty ι] {A : Matrix ι ι ℝ} {B : C → Matrix ι ι ℝ}
    {P : D → Matrix ι ι ℝ} {h : ι → ℝ} {k q : ℝ}
    (core : WalkCore A B P h k q) (z : ℝ) (hz : 0 < z)
    (hN : (Fintype.card ι : ℝ) ≤ z^128) (small : 130048 * (k*q) * z < 1)
    (X : σ → Matrix ι ι ℝ) (edgeMark : C → σ → Prop) (stateMark : D → σ → Prop)
    (hA : ∑ s, X s = A)
    (hB : ∀ c, ∑ s, (if edgeMark c s then X s else 0) = B c)
    (hP : ∀ c, ∑ s, (if stateMark c s then X s else 0) = P c * A)
    (hadj : ∀ c, P c * A * P c = 0) :
    (∑ w : Fin 256 → σ, (wordCost X edgeMark w + wordCost X stateMark w)) <
      ∑ w : Fin 256 → σ, wordMass (fun _ => X) w := by
  rw [Finset.sum_add_distrib, word_cost_total X edgeMark A B hA hB,
    word_cost_total X stateMark A (fun c => P c * A) hA hP, word_state_offsets A P hadj,
    ← mul_add, word_total, hA]
  exact walk_collision_lt_trace core z hz hN small

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem walk_clean_exists [Nonempty ι] {A : Matrix ι ι ℝ} {B : C → Matrix ι ι ℝ}
    {P : D → Matrix ι ι ℝ} {h : ι → ℝ} {k q : ℝ}
    (core : WalkCore A B P h k q) (z : ℝ) (hz : 0 < z)
    (hN : (Fintype.card ι : ℝ) ≤ z^128) (small : 130048 * (k*q) * z < 1)
    (X : σ → Matrix ι ι ℝ) (edgeMark : C → σ → Prop) (stateMark : D → σ → Prop)
    (hA : ∑ s, X s = A)
    (hB : ∀ c, ∑ s, (if edgeMark c s then X s else 0) = B c)
    (hP : ∀ c, ∑ s, (if stateMark c s then X s else 0) = P c * A)
    (hadj : ∀ c, P c * A * P c = 0) :
    ∃ w : Fin 256 → σ, wordCost X edgeMark w + wordCost X stateMark w <
      wordMass (fun _ => X) w := by
  by_contra! hcon
  exact not_lt_of_ge (Finset.sum_le_sum fun w _ => hcon w)
    (walk_clean_lt core z hz hN small X edgeMark stateMark hA hB hP hadj)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem walk_clean_finish (X : σ → Matrix ι ι ℝ) (hX : ∀ s i j, 0 ≤ X s i j)
    (edgeMark : C → σ → Prop) (stateMark : D → σ → Prop) (w : Fin 256 → σ) :
    wordCost X edgeMark w + wordCost X stateMark w < wordMass (fun _ => X) w →
    0 < wordMass (fun _ => X) w ∧
      (∀ i j : Fin 256, i ≠ j → ∀ c, edgeMark c (w i) → ¬ edgeMark c (w j)) ∧
      (∀ i j : Fin 256, i ≠ j → ∀ c, stateMark c (w i) → ¬ stateMark c (w j)) := by
  intro
  exact ⟨(add_nonneg (word_cost_nonneg hX edgeMark w) (word_cost_nonneg hX stateMark w)).trans_lt ‹_›,
    word_cost_clean hX edgeMark w
      ((le_add_of_nonneg_right (word_cost_nonneg hX stateMark w)).trans_lt ‹_›),
    word_cost_clean hX stateMark w
      ((le_add_of_nonneg_left (word_cost_nonneg hX edgeMark w)).trans_lt ‹_›)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem walk_clean_word [Nonempty ι] {A : Matrix ι ι ℝ} {B : C → Matrix ι ι ℝ}
    {P : D → Matrix ι ι ℝ} {h : ι → ℝ} {k q : ℝ}
    (core : WalkCore A B P h k q) (z : ℝ) (hz : 0 < z)
    (hN : (Fintype.card ι : ℝ) ≤ z^128) (small : 130048 * (k*q) * z < 1)
    (X : σ → Matrix ι ι ℝ) (edgeMark : C → σ → Prop) (stateMark : D → σ → Prop)
    (hX : ∀ s i j, 0 ≤ X s i j) (hA : ∑ s, X s = A)
    (hB : ∀ c, ∑ s, (if edgeMark c s then X s else 0) = B c)
    (hP : ∀ c, ∑ s, (if stateMark c s then X s else 0) = P c * A)
    (hadj : ∀ c, P c * A * P c = 0) :
    ∃ w : Fin 256 → σ, 0 < wordMass (fun _ => X) w ∧
      (∀ i j : Fin 256, i ≠ j → ∀ c, edgeMark c (w i) → ¬ edgeMark c (w j)) ∧
      (∀ i j : Fin 256, i ≠ j → ∀ c, stateMark c (w i) → ¬ stateMark c (w j)) :=
  (walk_clean_exists core z hz hN small X edgeMark stateMark hA hB hP hadj).imp
    (walk_clean_finish X hX edgeMark stateMark)

end Long713

namespace Long713
open Matrix Finset
open scoped Classical

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma word_adjacent_ne_zero {n : ℕ} (F : Fin n → Matrix ι ι ℝ)
    (ht : 0 < trace (List.ofFn F).prod)
    (i j : Fin n) (hij : j.val = i.val+1) : F i * F j ≠ 0 := by
  let a := i.val
  let b := n-j.val-1
  have hn : n = a+b.succ.succ := by unfold a b; omega
  have hi : i.val = a := rfl
  clear_value a b
  subst n
  intro he
  rw [List.ofFn_add, List.prod_append, List.ofFn_succ, List.prod_cons,
    List.ofFn_succ, List.prod_cons, ← Matrix.mul_assoc (F _) (F _)] at ht
  have h₁ : Fin.natAdd a (0 : Fin b.succ.succ) = i := by
    apply Fin.ext
    simp only [Fin.val_natAdd, Fin.val_zero]
    omega
  have h₂ : Fin.natAdd a (0 : Fin b.succ).succ = j := by
    apply Fin.ext
    simp only [Fin.val_natAdd, Fin.val_succ, Fin.val_zero]
    omega
  rw [h₁, h₂, he, zero_mul, mul_zero, trace_zero] at ht
  exact lt_irrefl _ ht

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma word_wrap_ne_zero (n : ℕ) (F : Fin n.succ.succ → Matrix ι ι ℝ)
    (ht : 0 < trace (List.ofFn F).prod) : F (Fin.last n.succ) * F 0 ≠ 0 := by
  intro he
  rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ' _, List.concat_eq_append,
    List.prod_append, List.prod_singleton, ← Matrix.mul_assoc, trace_mul_cycle] at ht
  change F (Fin.last n).succ * F 0 = 0 at he
  rw [he, zero_mul, trace_zero] at ht
  exact lt_irrefl _ ht

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma word_successor_ne_zero (F : Fin 256 → Matrix ι ι ℝ)
    (ht : 0 < trace (List.ofFn F).prod) (i : Fin 256) : F i * F (i+1) ≠ 0 := by
  by_cases hi : i.val = 255
  · rw [show i = Fin.last 255 from Fin.ext hi, show Fin.last 255 + (1:Fin 256) = 0 by decide]
    exact word_wrap_ne_zero 254 F ht
  · apply word_adjacent_ne_zero F ht
    rw [Fin.val_add, show (1:Fin 256).val = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def arcUnit (src dst : σ → ι) (s : σ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if src s = i ∧ dst s = j then 1 else 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma arc_walk_compatible (src dst : σ → ι) (h : ι → ℝ) (w : Fin 256 → σ)
    (ht : 0 < wordMass (fun _ s => walkNormalize h (arcUnit src dst s)) w) :
    ∀ i : Fin 256, dst (w i) = src (w (i+1)) := by
  intro i
  by_contra hne
  apply word_successor_ne_zero (fun t => walkNormalize h (arcUnit src dst (w t))) ht i
  ext a b
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h₁ : dst (w i) = j
  · have h₂ : src (w (i+1)) ≠ j := fun e => hne (h₁.trans e.symm)
    simp [walkNormalize, arcUnit, h₂]
  · simp [walkNormalize, arcUnit, h₁]

end Long713

end
