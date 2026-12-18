import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Sampling

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS
namespace Shadow
open SimpleGraph Sampling
variable {W V : Type} {T : SimpleGraph W} {G : SimpleGraph V}

inductive Plan (T : SimpleGraph W) : W → Set W → Prop
| point (x : W) : Plan T x {x}
| join {x y : W} {S U : Set W} (left : Plan T x S) (right : Plan T y U)
    (dis : Disjoint S U)
    (cross : ∀ u ∈ S, ∀ v ∈ U, T.Adj u v ↔ u = x ∧ v = y) :
    Plan T x (S ∪ U)

theorem root_mem {x : W} {S : Set W} (t : Plan T x S) : x ∈ S := by
  induction t with
  | point => exact rfl
  | join _ _ _ _ a _ => exact Or.inl a

theorem cut {x y : W} (ht : T.IsAcyclic) (h : T.Adj x y) :
    ∃ A : Set W, x ∈ A ∧ y ∉ A ∧ ∀ u ∈ A, ∀ v ∉ A, T.Adj u v ↔ u = x ∧ v = y := by
  let H := T.deleteEdges {s(x,y)}
  let A := {z | H.Reachable x z}
  have ax : x ∈ A := Reachable.rfl
  have ay : y ∉ A := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht h)
  refine ⟨A,ax,ay,?_⟩
  intro u hu v hv
  constructor
  · intro e
    have eq : s(u,v) = s(x,y) := by
      by_contra ne
      exact hv ((show H.Reachable x u from hu).trans
        (show H.Adj u v from deleteEdges_adj.mpr ⟨e,ne⟩).reachable)
    rcases Sym2.eq_iff.mp eq with a | a
    · exact a
    · exact (ay (a.1 ▸ hu)).elim
  · rintro ⟨rfl,rfl⟩
    exact h

theorem component [Finite W] (ht : T.IsAcyclic) (S : Set W) (x : W) (hx : x ∈ S) :
    ∃ A ⊆ S, Plan T x A ∧ ∀ u ∈ A, ∀ v ∈ S, T.Adj u v → v ∈ A := by
  classical
  by_cases a : ∃ y ∈ S, T.Adj x y
  · obtain ⟨y,hy,h⟩ := a
    obtain ⟨C,cx,cy,cc⟩ := cut ht h
    have sa : (S ∩ C).ncard < S.ncard := Set.ncard_lt_ncard
      ⟨Set.inter_subset_left, fun e => cy (e hy).2⟩
    have sb : (S \ C).ncard < S.ncard := Set.ncard_lt_ncard
      ⟨Set.sdiff_subset, fun e => (e hx).2 cx⟩
    obtain ⟨A,ha,pa,ea⟩ := component ht (S ∩ C) x ⟨hx,cx⟩
    obtain ⟨B,hb,pb,eb⟩ := component ht (S \ C) y ⟨hy,cy⟩
    refine ⟨A ∪ B,Set.union_subset (ha.trans Set.inter_subset_left)
      (hb.trans Set.sdiff_subset),Plan.join pa pb
      (Set.disjoint_left.mpr fun u ua ub => (hb ub).2 (ha ua).2)
      (fun u hu v hv => cc u (ha hu).2 v (hb hv).2),?_⟩
    rintro u (hu|hu) v hv e
    · by_cases cv : v ∈ C
      · exact Or.inl (ea u hu v ⟨hv,cv⟩ e)
      · exact Or.inr (((cc u (ha hu).2 v cv).mp e).2.symm ▸ root_mem pb)
    · by_cases cv : v ∈ C
      · exact Or.inl (((cc v cv u (hb hu).2).mp e.symm).1.symm ▸ root_mem pa)
      · exact Or.inr (eb u hu v ⟨hv,cv⟩ e)
  · refine ⟨{x}, Set.singleton_subset_iff.mpr hx, .point x, ?_⟩
    rintro u (rfl : u = x) v hv e
    exact (a ⟨v,hv,e⟩).elim
termination_by S.ncard

theorem plan_all [Finite W] (ht : T.IsTree) (x : W) : Plan T x Set.univ := by
  obtain ⟨A,_,p,cl⟩ := component ht.isAcyclic Set.univ x trivial
  have aux {u v : W} (w : T.Walk u v) (hu : u ∈ A) : v ∈ A := by
    induction w with
    | nil => exact hu
    | cons h _ ih => exact ih (cl _ hu _ trivial h)
  have eq : A = Set.univ := Set.eq_univ_of_forall fun y =>
    (ht.connected x y).elim fun w => aux w (root_mem p)
  exact eq ▸ p

structure CopyOn (T : SimpleGraph W) (G : SimpleGraph V) (S : Set W) (f : W → V) : Prop where
  inj : Set.InjOn f S
  adj : ∀ u ∈ S, ∀ v ∈ S, G.Adj (f u) (f v) ↔ T.Adj u v

def Far (G : SimpleGraph V) (E : Set V) (x : V) := ∀ y ∈ E, ¬ Near G y x

theorem glue {S U : Set W} {x y : W} {f g : W → V}
    (ha : CopyOn T G S f) (hb : CopyOn T G U g)
    (dis : Disjoint S U) (cross : ∀ u ∈ S, ∀ v ∈ U, T.Adj u v ↔ u = x ∧ v = y)
    (edge : G.Adj (f x) (g y))
    (miss : ∀ u ∈ S, ∀ v ∈ U, u ≠ x ∨ v ≠ y → ¬ Near G (f u) (g v)) :
    ∃ j, CopyOn T G (S ∪ U) j ∧ Set.EqOn j f S ∧ Set.EqOn j g U := by
  classical
  let j := fun u => if u ∈ S then f u else g u
  have a : Set.EqOn j f S := fun _ hu => ite_eq_left hu
  have b : Set.EqOn j g U := fun _ hu => ite_eq_right (Set.disjoint_right.mp dis hu)
  have c (u) (hu : u ∈ S) (v) (hv : v ∈ U) :
      j u ≠ j v ∧ (G.Adj (j u) (j v) ↔ T.Adj u v) := by
    rw [a hu,b hv,cross u hu v hv]
    by_cases h : u = x ∧ v = y
    · obtain ⟨rfl,rfl⟩ := h
      exact ⟨edge.ne,iff_of_true edge ⟨rfl,rfl⟩⟩
    have m := miss u hu v hv (by tauto)
    exact ⟨fun e => m (Or.inl e),iff_of_false (fun e => m (Or.inr e)) h⟩
  refine ⟨j,⟨?_,?_⟩,a,b⟩
  · rintro u (hu|hu) v (hv|hv) e
    · rw [a hu,a hv] at e; exact ha.inj hu hv e
    · exact ((c u hu v hv).1 e).elim
    · exact ((c v hv u hu).1 e.symm).elim
    · rw [b hu,b hv] at e; exact hb.inj hu hv e
  · rintro u (hu|hu) v (hv|hv)
    · rw [a hu,a hv]; exact ha.adj u hu v hv
    · exact (c u hu v hv).2
    · rw [G.adj_comm,T.adj_comm]; exact (c v hv u hu).2
    · rw [b hu,b hv]; exact hb.adj u hu v hv

theorem singletonCopy (T : SimpleGraph W) (G : SimpleGraph V) (x : W) (p : V) :
    CopyOn T G {x} (fun _ => p) := by
  constructor
  · exact fun _ h _ h' _ => (show _ = x from h).trans (show _ = x from h').symm
  · rintro _ (rfl : _ = x) _ (rfl : _ = _); simp

 

theorem assemble [Finite W] [Finite V] {y : W} {U : Set W} (t : Plan T y U)
    (q : V) (good : V → Prop) (E : Set V) (N : ℕ) (room : E.ncard + U.ncard ≤ N)
    (put : ∀ z B, Plan T z B → B.ncard < U.ncard →
      ∀ D : Set V, D.ncard ≤ N → (∀ v ∈ D, good v) →
      ∃ g, CopyOn T G B g ∧ G.Adj q (g z) ∧
        (∀ v ∈ B, good (g v) ∧ Far G D (g v)) ∧
        ∀ v ∈ B, v ≠ z → ¬ Near G q (g v))
    (ge : ∀ v ∈ E, good v) :
    ∃ f, CopyOn T G U f ∧ f y = q ∧ ∀ v ∈ U, v ≠ y → good (f v) ∧ Far G E (f v) := by
  classical
  induction t with
  | point y => exact ⟨_,singletonCopy T G y q,rfl,fun _ h ne => (ne h).elim⟩
  | @join y z A B ta tb dis cross ih _ =>
    have ca := Set.ncard_lt_ncard (show A ⊂ A ∪ B from
      ⟨Set.subset_union_left,fun he => Set.disjoint_left.mp dis
        (he (Or.inr (root_mem tb))) (root_mem tb)⟩)
    have cb := Set.ncard_lt_ncard (show B ⊂ A ∪ B from
      ⟨Set.subset_union_right,fun he => Set.disjoint_left.mp dis
        (root_mem ta) (he (Or.inl (root_mem ta)))⟩)
    obtain ⟨f,hf,eq,hg⟩ := ih (by omega) (fun z B t h => put z B t (h.trans ca))
    let D := E ∪ f '' (A \ {y})
    have dn : D.ncard ≤ N := by
      have hd : (f '' (A \ {y})).ncard ≤ A.ncard :=
        (Set.ncard_image_le (s := A \ {y}) (f := f)).trans (Set.ncard_le_ncard Set.sdiff_subset)
      exact (Set.ncard_union_le _ _).trans (by omega)
    have gd : ∀ v ∈ D, good v := by
      rintro v (h|⟨u,hu,rfl⟩)
      · exact ge v h
      · exact (hg u hu.1 hu.2).1
    obtain ⟨g,hg',edge,safe,away⟩ := put z B tb cb D dn gd
    have miss : ∀ u ∈ A, ∀ v ∈ B, u ≠ y ∨ v ≠ z → ¬ Near G (f u) (g v) := by
      intro u hu v hv h
      by_cases he : u = y
      · rw [he,eq]; exact away v hv (h.resolve_left (not_not.mpr he))
      exact (safe v hv).2 _ (Or.inr ⟨u,⟨hu,he⟩,rfl⟩)
    obtain ⟨j,hj,ja,jb⟩ := glue hf hg' dis cross (by rw [eq]; exact edge) miss
    refine ⟨j,hj,(ja (root_mem ta)).trans eq,?_⟩
    rintro v (hv|hv) ne
    · rw [ja hv]; exact hg v hv ne
    · rw [jb hv]; exact ⟨(safe v hv).1,fun a ha => (safe v hv).2 a (Or.inl ha)⟩

 
structure Pair (G : SimpleGraph V) where
  C : Set V
  D : Set V
  mu : Set V → Set V → ℕ
  empty : ∀ Z, mu ∅ Z = 0
  empty' : ∀ Q, mu Q ∅ = 0
  mono : ∀ {Q Q' Z Z'}, Q ⊆ Q' → Z ⊆ Z' → mu Q Z ≤ mu Q' Z'
  sub : ∀ Q A B, mu Q (A ∪ B) ≤ mu Q A + mu Q B
  sub' : ∀ A B Z, mu (A ∪ B) Z ≤ mu A Z + mu B Z
  sep : Disjoint C D
  indep : G.IsIndepSet C

def Pair.trim (p : Pair G) (Q Z : Set V) (hq : Q ⊆ p.C) (hz : Z ⊆ p.D) : Pair G :=
  { p with
    C := Q
    D := Z
    sep := p.sep.mono hq hz
    indep := G.isIndepSet_iff.mpr ((G.isIndepSet_iff.mp p.indep).mono hq) }

def Pair.total (p : Pair G) := p.mu p.C p.D
def Pair.atRow (p : Pair G) (x : V) := p.C ∩ G.neighborSet x
def Pair.value (p : Pair G) (x : V) := p.mu (p.atRow x) p.D

 

structure World (G : SimpleGraph V) (a : ℕ) where
  ok : Pair G → Prop
  trim : ∀ p, ok p → ∀ Q Z hq hz, ok (p.trim Q Z hq hz)
  point : ∀ p, ok p → ∀ x ∈ p.C, p.mu {x} p.D ≤ a
  cost : ∀ p, ok p → ∀ F : Set V, p.mu p.C {y | y ∈ p.D ∧ ¬ Far G F y} ≤ F.ncard * a

structure RecordSystem (T : SimpleGraph W) (a : ℕ) where
  I : Type
  g : I → Graph
  free : ∀ i, ¬ T ⊴ (g i).G
  w : ∀ i, World (g i).G a
  large : ∀ m, ∃ i p, (w i).ok p ∧ m < p.total
  second : ∀ b m : ℕ, ∃ n : ℕ, ∀ i p, (w i).ok p → n < p.total →
    ∀ F : Set (g i).V, F.ncard ≤ b →
      ∃ q, (w i).ok q ∧ m < q.total ∧ q.D ⊆ p.D ∧
        (∀ y ∈ q.C, y ∉ p.C ∧ Far (g i).G F y) ∧
        (∀ Z ⊆ q.D, q.mu q.C Z ≤ p.mu p.C Z)

variable {a : ℕ}
def Conclusion (L : RecordSystem T a) : Prop :=
  ∃ b, ∀ m, ∃ i p, (L.w i).ok p ∧ m < p.total ∧ ∀ x ∈ p.D, p.value x ≤ b

theorem light (L : RecordSystem T a) (bad : ¬ Conclusion L) (b : ℕ) :
    ∃ m, ∀ i p, (L.w i).ok p →
      p.mu p.C {x | x ∈ p.D ∧ p.value x ≤ b} ≤ m := by
  classical
  unfold Conclusion at bad
  push Not at bad
  obtain ⟨m,hm⟩ := bad b
  refine ⟨m,?_⟩
  intro i p hp
  let Z := {x | x ∈ p.D ∧ p.value x ≤ b}
  have hz : Z ⊆ p.D := fun _ h => h.1
  by_contra! h
  obtain ⟨x,hx,e⟩ := hm i _ ((L.w i).trim p hp p.C Z (Set.Subset.refl _) hz) h
  exact e.not_ge ((p.mono (Set.Subset.refl _) hz).trans hx.2)

 

theorem doubleRows (L : RecordSystem T a) (bad : ¬ Conclusion L) (b m : ℕ) :
    ∃ n, ∀ i p, (L.w i).ok p → n < p.total → ∀ F : Set (L.g i).V, F.ncard ≤ b →
      ∃ x P Q, (L.w i).ok P ∧ (L.w i).ok Q ∧ m < P.total ∧ m < Q.total ∧
        Far (L.g i).G F x ∧ P.C ⊆ p.C ∧
        (∀ u ∈ P.C, (L.g i).G.Adj x u) ∧
        (∀ v ∈ Q.C, (L.g i).G.Adj x v ∧ v ∉ p.C ∧ Far (L.g i).G F v) := by
  classical
  obtain ⟨t,ht⟩ := light L bad m
  obtain ⟨n,hn⟩ := L.second b (t+t+b*a)
  refine ⟨n,?_⟩
  intro i p hp size F hf
  obtain ⟨q,hq,large,sub,sep,dom⟩ := hn i p hp size F hf
  have ex : ∃ x ∈ q.D, Far (L.g i).G F x ∧ m < p.value x ∧ m < q.value x := by
    let A := {x | x ∈ q.D ∧ p.value x ≤ m}
    let B := {x | x ∈ q.D ∧ q.value x ≤ m}
    let R := {x | x ∈ q.D ∧ ¬ Far (L.g i).G F x}
    have ca : q.mu q.C A ≤ t := (dom A fun _ h => h.1).trans
      ((p.mono (Set.Subset.refl _) (show A ⊆ {x | x ∈ p.D ∧ p.value x ≤ m} from
        fun _ h => ⟨sub h.1,h.2⟩)).trans (ht i p hp))
    have cb : q.mu q.C B ≤ t := ht i q hq
    have cr : q.mu q.C R ≤ b*a := ((L.w i).cost q hq F).trans (Nat.mul_le_mul_right _ hf)
    by_contra! no
    have cover : q.D ⊆ (A ∪ B) ∪ R := by
      intro x hx
      by_cases h : Far (L.g i).G F x
      · by_cases h' : m < p.value x
        · exact Or.inl (Or.inr ⟨hx,no x hx h h'⟩)
        · exact Or.inl (Or.inl ⟨hx,le_of_not_gt h'⟩)
      · exact Or.inr ⟨hx,h⟩
    exact large.not_ge ((q.mono (Set.Subset.refl _) cover).trans ((q.sub _ _ _).trans
      (Nat.add_le_add ((q.sub _ _ _).trans (Nat.add_le_add ca cb)) cr)))
  obtain ⟨x,_,xf,xp,xq⟩ := ex
  exact ⟨x,_,_,(L.w i).trim p hp (p.atRow x) p.D Set.inter_subset_left (Set.Subset.refl _),
    (L.w i).trim q hq (q.atRow x) q.D Set.inter_subset_left (Set.Subset.refl _),
    xp,xq,xf,Set.inter_subset_left,fun _ h => h.2,fun v h => ⟨h.2,sep v h.1⟩⟩

 
def Samples [Finite W] (L : RecordSystem T a) (l : ℕ) : Prop :=
  ∀ i p, (L.w i).ok p → 0 < p.total →
    ∀ C : Finset (L.g i).V, ↑C = p.C →
    Sampler (L.g i).G C (fun S => p.mu S p.D) (Nat.card W) (4*(Nat.card W+1)) l

theorem near_symm {x y : V} (h : Near G x y) : Near G y x := h.imp Eq.symm Adj.symm

theorem mass_sub (C : Finset V) (π : V → ℕ) {S U : Set V} (sub : S ⊆ U) :
    mass C π S ≤ mass C π U := by
  classical
  apply Finset.sum_le_sum_of_subset
  intro x hx
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,sub (Finset.mem_filter.mp hx).2⟩

theorem mass_union (C : Finset V) (π : V → ℕ) (S U : Set V) :
    mass C π (S ∪ U) ≤ mass C π S + mass C π U := by
  classical
  unfold mass
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  split_ifs <;> simp_all

theorem mass_avoid [Finite V] (G : SimpleGraph V) (C : Finset V) (π : V → ℕ)
    (n : ℕ) (E : Set V)
    (thin : ∀ x ∈ E, n * mass C π {v | Near G x v} < mass C π Set.univ) :
    n * mass C π {v | ¬ Far G E v} ≤ E.ncard * mass C π Set.univ := by
  classical
  have hfin := Set.toFinite E
  induction E, hfin using Set.Finite.induction_on with
  | empty => simp [Far,mass]
  | @insert x E hx _ ih =>
    rw [Set.ncard_insert_of_notMem hx, Nat.succ_mul]
    have su : {v | ¬ Far G (insert x E) v} ⊆ {v | ¬ Far G E v} ∪ {v | Near G x v} := by
      intro v h
      exact or_iff_not_imp_right.mpr fun hn he => h (by
        rintro y (rfl | hy)
        · exact hn
        · exact he y hy)
    refine (Nat.mul_le_mul_left _ ((mass_sub _ _ su).trans (mass_union _ _ _ _))).trans ?_
    rw [Nat.mul_add]
    exact Nat.add_le_add (ih fun y hy => thin y (Or.inr hy)) (thin x (Or.inl rfl)).le

 


theorem robust [Finite W] (L : RecordSystem T a) {l : ℕ} (sam : Samples L l)
    (i : L.I) (p : Pair (L.g i).G) (hp : (L.w i).ok p)
    (m : ℕ) (big : (2*l)*(m+a) < p.total) :
    ∃ D : Set (L.g i).V, D.ncard ≤ l ∧
      ∃ good : (L.g i).V → Prop, (∀ v ∈ p.C, good v) ∧
        (∀ v, Far (L.g i).G D v → good v) ∧
        ∀ u, ∃ side : Prop, ∀ E : Set (L.g i).V, E.ncard ≤ Nat.card W →
          (∀ v ∈ E, good v) → ∃ A ⊆ p.C, m < p.mu A p.D ∧
            ∀ v ∈ A, Far (L.g i).G E v ∧ (Near (L.g i).G u v ↔ side) := by
  classical
  let G := (L.g i).G
  let C := (Set.toFinite p.C).toFinset
  have ec : (C : Set (L.g i).V) = p.C := Set.Finite.coe_toFinset _
  obtain ⟨π,pos,high,D,hd,cover⟩ := sam i p hp (Nat.zero_lt_of_lt big) C ec
  rw [ec] at high
  let N := Nat.card W
  let n := 4*(N+1)
  let M := mass C π Set.univ
  let good := fun v => n * mass C π {x | Near G v x} < M
  refine ⟨D,by simpa using hd,good,?_,?_,?_⟩
  · intro v hv
    by_contra hn
    have hh := high {v} ∅ (by simp)
    have eq : region G {v} ∅ = {x | Near G v x} := by ext; simp [region]
    rw [eq] at hh
    have sub : p.C ∩ {x | Near G v x} ⊆ {v} := by
      rintro y ⟨hy,h⟩
      exact (near_indep (G := G) (C := C) (by rw [ec];exact p.indep)
        (by exact_mod_cast (show v ∈ (C : Set _) by rw [ec]; exact hv))
        (by exact_mod_cast (show y ∈ (C : Set _) by rw [ec]; exact hy)) h).symm
    have le := (p.mono sub (Set.Subset.refl p.D)).trans ((L.w i).point p hp v hv)
    exact big.not_ge ((hh (le_of_not_gt hn)).le.trans
      (Nat.mul_le_mul_left _ (le.trans (Nat.le_add_left _ _))))
  · intro v hv
    by_contra hn
    obtain ⟨x,hx,h⟩ := cover v (le_of_not_gt hn)
    exact hv x hx (near_symm h)
  · intro u
    have part : ∃ s : Prop, M ≤ 2 * mass C π {v | Near G u v ↔ s} := by
      have sub : (Set.univ : Set (L.g i).V) ⊆
          {v | Near G u v ↔ True} ∪ {v | Near G u v ↔ False} := by
        intro v _; simp; tauto
      have le : M ≤ _ := (mass_sub C π sub).trans (mass_union _ _ _ _)
      by_cases h : M ≤ 2 * mass C π {v | Near G u v ↔ True}
      · exact ⟨True,h⟩
      exact ⟨False,by omega⟩
    obtain ⟨s,hs⟩ := part
    refine ⟨s,?_⟩
    intro E he hg
    let R := {v | Far G E v ∧ (Near G u v ↔ s)}
    have heavy : M ≤ n * mass C π R := by
      have sub : {v | Near G u v ↔ s} ⊆ R ∪ {v | ¬ Far G E v} :=
        fun v hv => or_iff_not_imp_right.mpr fun h => ⟨not_not.mp h,hv⟩
      have le := Nat.mul_le_mul_left n ((mass_sub C π sub).trans (mass_union _ _ _ _))
      rw [Nat.mul_add] at le
      have err : n * mass C π {v | ¬ Far G E v} ≤ N*M :=
        (mass_avoid G C π n E hg).trans (Nat.mul_le_mul_right _ he)
      have mul := Nat.mul_le_mul_left n hs
      rw [← Nat.mul_assoc n 2, Nat.mul_comm n 2, Nat.mul_assoc 2 n] at mul
      have eq : n*M = 4*(N*M+M) := by unfold n; rw [Nat.mul_assoc 4, Nat.succ_mul N]
      omega
    have rep : ∃ P Q : Finset (L.g i).V, P.card + Q.card ≤ N+1 ∧ region G P Q = R := by
      let A := (Set.toFinite E).toFinset
      have ca : A.card ≤ N := by simpa [A,Set.ncard_eq_toFinset_card E (Set.toFinite E)] using he
      by_cases h : s
      · exact ⟨{u},A,by simp; omega,by ext; simp [region,R,Far,A,h,and_comm]⟩
      refine ⟨∅,insert u A,by simp; exact (Finset.card_insert_le _ _).trans (by omega),?_⟩
      ext; simp [region,R,Far,A,h,and_comm]
    obtain ⟨P,Q,hcard,eq⟩ := rep
    have bound := high P Q hcard
    rw [eq] at bound
    refine ⟨p.C ∩ R,Set.inter_subset_left,?_,fun _ h => h.2⟩
    exact lt_of_not_ge fun h => big.not_ge ((bound heavy).le.trans
      (Nat.mul_le_mul_left _ (h.trans (Nat.le_add_right _ _))))

 
def Force (L : RecordSystem T a) (n b m : ℕ) : Prop :=
  ∀ x S, Plan T x S → S.ncard ≤ n → ∀ i p, (L.w i).ok p → m < p.total →
    ∀ F : Set (L.g i).V, F.ncard ≤ b → ∃ f, CopyOn T (L.g i).G S f ∧ f x ∈ p.C ∧
      ∀ v ∈ S, v ≠ x → Far (L.g i).G F (f v)

theorem force [Finite W] (L : RecordSystem T a) (bad : ¬ Conclusion L)
    {l : ℕ} (sam : Samples L l) (n b : ℕ) : ∃ m, Force L n b m := by
  classical
  induction n generalizing b with
  | zero =>
    refine ⟨0,?_⟩
    intro x S tree size
    exact (((Set.ncard_pos (Set.toFinite _)).mpr ⟨x,root_mem tree⟩).not_ge size).elim
  | succ n ih =>
    let N := Nat.card W
    obtain ⟨m,hm⟩ := ih (b+l+1+N+1)
    obtain ⟨t,ht⟩ := doubleRows L bad b (max m (2*l*(m+a)))
    refine ⟨t,?_⟩
    intro x S tree size i p hp total F hf
    cases tree with
    | point x =>
      have ne : p.C.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
        intro he
        unfold Pair.total at total
        rw [he,p.empty] at total
        omega)
      obtain ⟨u,hu⟩ := ne
      exact ⟨_,singletonCopy T _ x u,hu,fun v hv h => (h hv).elim⟩
    | @join x y A B ta tb dis cross =>
      have sz := Set.ncard_union_eq dis
      have na : 0 < A.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x,root_mem ta⟩
      have nb : 0 < B.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨y,root_mem tb⟩
      have bound : (A ∪ B).ncard ≤ N := Set.ncard_le_card _
      obtain ⟨q,P,Q,okP,okQ,sp,sq,qf,sub,ap,aq⟩ := ht i p hp total F hf
      obtain ⟨D,hd,good,gq,gd,split⟩ := robust L sam i Q okQ m
        (lt_of_le_of_lt (le_max_right _ _) sq)
      let G := (L.g i).G
      let U := insert q (F ∪ D)
      have cu : U.ncard ≤ b+l+1 := (Set.ncard_insert_le _ _).trans
        (Nat.add_le_add_right ((Set.ncard_union_le _ _).trans (Nat.add_le_add hf hd)) _)
      obtain ⟨f,cf,fx,away⟩ := hm x A ta (by omega) i P okP
        (lt_of_le_of_lt (le_max_left _ _) sp) U (by omega)
      let E := f '' (A \ {x})
      have ce : E.ncard ≤ A.ncard := (Set.ncard_image_le (s := A \ {x}) (f := f)).trans
        (Set.ncard_le_ncard Set.sdiff_subset)
      have farE : ∀ v ∈ E, Far G U v := by
        rintro v ⟨u,hu,rfl⟩
        exact away u hu.1 hu.2
      have safeE : ∀ v ∈ E, good v :=
        fun v hv => gd v fun w hw => farE v hv w (Or.inr (Or.inr hw))
      obtain ⟨side,rich⟩ := split (f x)
      have pick (z : W) (R : Set W) (tr : Plan T z R) (cr : R.ncard ≤ n)
          (J : Set (L.g i).V) (cj : J.ncard ≤ N) (gj : ∀ v ∈ J, good v) :
          ∃ g, CopyOn T G R g ∧ G.Adj q (g z) ∧ (G.Adj (f x) (g z) ↔ side) ∧
            f x ≠ g z ∧
            (∀ v ∈ R, good (g v) ∧ Far G F (g v) ∧ Far G J (g v)) ∧
            ∀ v ∈ R, v ≠ z → ¬ Near G q (g v) ∧ ¬ Near G (f x) (g v) := by
        obtain ⟨H,hs,hbig,hr⟩ := rich J cj gj
        let Z := insert (f x) (U ∪ J)
        have cz : Z.ncard ≤ b+l+1+N+1 := (Set.ncard_insert_le _ _).trans
          (Nat.add_le_add_right ((Set.ncard_union_le _ _).trans (Nat.add_le_add cu cj)) _)
        obtain ⟨g,cg,hz,hg⟩ := hm z R tr cr i _
          ((L.w i).trim Q okQ H Q.D hs (Set.Subset.refl _)) hbig Z cz
        have mz := aq _ (hs hz)
        have ne : f x ≠ g z := fun e => mz.2.1 (e ▸ sub fx)
        have test := (hr _ hz).2
        refine ⟨g,cg,mz.1,⟨fun e => test.mp (Or.inr e),
          fun h => (test.mpr h).resolve_left ne⟩,ne,?_,?_⟩
        · intro v hv
          by_cases e : v = z
          · subst v; exact ⟨gq _ (hs hz),mz.2.2,(hr _ hz).1⟩
          have saf := hg v hv e
          exact ⟨gd _ (fun u hu => saf u (Or.inr (Or.inl (Or.inr (Or.inr hu))))),
            fun u hu => saf u (Or.inr (Or.inl (Or.inr (Or.inl hu)))),
            fun u hu => saf u (Or.inr (Or.inr hu))⟩
        · intro v hv ne'
          exact ⟨hg v hv ne' q (Or.inr (Or.inl (Or.inl rfl))),
            hg v hv ne' (f x) (Or.inl rfl)⟩
      have graft : ∃ g, CopyOn T G B g ∧ G.Adj (f x) (g y) ∧
          (∀ v ∈ B, Far G F (g v) ∧ Far G E (g v)) ∧
          ∀ v ∈ B, v ≠ y → ¬ Near G (f x) (g v) := by
        by_cases hs : side
        · obtain ⟨g,cg,_,test,_,hg,extra⟩ := pick y B tb (by omega) E (by omega) safeE
          exact ⟨g,cg,test.mpr hs,fun v hv => (hg v hv).2,fun v hv ne => (extra v hv ne).2⟩
        · let ok := fun v => good v ∧ Far G F v ∧ ¬ Near G (f x) v
          have make : ∀ z R, Plan T z R → R.ncard < B.ncard →
              ∀ J : Set (L.g i).V, J.ncard ≤ N → (∀ v ∈ J, ok v ∨ v ∈ E) →
              ∃ g, CopyOn T G R g ∧ G.Adj q (g z) ∧
              (∀ v ∈ R, (ok (g v) ∨ g v ∈ E) ∧ Far G J (g v)) ∧
              ∀ v ∈ R, v ≠ z → ¬ Near G q (g v) := by
            intro z R tr cr J cj gj
            obtain ⟨g,cg,e,test,ne,hg,extra⟩ := pick z R tr (by omega) J cj
              (fun v hv => (gj v hv).elim And.left (safeE v))
            refine ⟨g,cg,e,?_,fun v hv nv => (extra v hv nv).1⟩
            intro v hv
            obtain ⟨gv,fv,jv⟩ := hg v hv
            refine ⟨Or.inl ⟨gv,fv,?_⟩,jv⟩
            by_cases eq : v = z
            · subst v; exact fun e => hs (test.mp (e.resolve_left ne))
            exact (extra v hv eq).2
          obtain ⟨g,cg,gy,hg⟩ := assemble tb q (fun v => ok v ∨ v ∈ E) E N
            (by omega) make (fun _ h => Or.inr h)
          have clean (v) (hv : v ∈ B) (nv : v ≠ y) : ok (g v) :=
            (hg v hv nv).1.resolve_right fun he => (hg v hv nv).2 _ he (Or.inl rfl)
          refine ⟨g,cg,by rw [gy]; exact (ap _ fx).symm,?_,fun v hv nv => (clean v hv nv).2.2⟩
          intro v hv
          by_cases eq : v = y
          · rw [eq,gy]
            exact ⟨qf,fun u hu h => farE u hu q (Or.inl rfl) (near_symm h)⟩
          exact ⟨(clean v hv eq).2.1,(hg v hv eq).2⟩
      obtain ⟨g,cg,edge,safe,extra⟩ := graft
      have miss : ∀ u ∈ A, ∀ v ∈ B, u ≠ x ∨ v ≠ y → ¬ Near G (f u) (g v) := by
        intro u hu v hv h
        by_cases e : u = x
        · rw [e]; exact extra v hv (h.resolve_left (not_not.mpr e))
        exact (safe v hv).2 _ ⟨u,⟨hu,e⟩,rfl⟩
      obtain ⟨j,cj,ja,jb⟩ := glue cf cg dis cross edge miss
      refine ⟨j,cj,by rw [ja (root_mem ta)]; exact sub fx,?_⟩
      rintro v (hv|hv) ne
      · rw [ja hv]; exact fun w hw => away v hv ne w (Or.inr (Or.inl hw))
      · rw [jb hv]; exact (safe v hv).1

 
theorem lemma6 [Finite W] (ht : T.IsTree) (L : RecordSystem T a) (k : ℕ)
    (clique : ∀ i, (L.g i).G.cliqueNum ≤ k) (net : EpsilonNet) : Conclusion L := by
  classical
  let := Fintype.ofFinite W
  obtain ⟨l,_,hs⟩ := lemma19 ht k (4*(Nat.card W+1)) (by omega) net
  have sam : Samples L l := by
    intro i p hp pos C eq
    have result := hs (L.g i).G (L.free i) (clique i) C (fun S => p.mu S p.D)
      (p.empty _) (fun _ _ h => p.mono h (Set.Subset.refl _)) (fun _ _ => p.sub' _ _ _)
      (by rw [eq]; exact pos)
    rw [Nat.card_eq_fintype_card] at result ⊢
    exact result
  by_contra bad
  obtain ⟨m,hm⟩ := force L bad sam (Nat.card W) 0
  obtain ⟨i,p,hp,large⟩ := L.large m
  obtain ⟨x⟩ := ht.connected.nonempty
  obtain ⟨f,hf,_,_⟩ := hm x _ (plan_all ht x) (Set.ncard_le_card _) i p hp large ∅ (by simp)
  exact L.free i ⟨⟨⟨f,fun _ _ e => hf.inj trivial trivial e⟩,fun {u v} => hf.adj u trivial v trivial⟩⟩
end Shadow
end GS
