import Mathlib.Logic.Equiv.Fintype
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part021ThetaNorm
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part029Subfamily
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part056Square
import Conjectures.Goldbach.OaiDec12B19Schanuel.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Circuit.Trace
section

/-!
Lemmas used by the Circuit tactic.
-/

section
namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit

namespace Checks
universe u v
variable {R : Type u} [GateSystem R] {A B C D E F : R}
section States
variable {X : R → Type v} [Wires X]

/-! ## Tracing structural gates on pure inputs -/

theorem ev_id (x : X A) : run idG x = x := run_id x

theorem ev_seq {g : (GateSystem.Gate A B)} {h : (GateSystem.Gate B C)} {x : X A} {y : X B} {z : X C}
    (i : run g x = y) (j : run h y = z) : run ((GateSystem.seq g h)) x = z := by
  rw [run_seq, i, j]

theorem ev_par {g : (GateSystem.Gate A C)} {h : (GateSystem.Gate B D)} {x : X A} {y : X B} {z : X C} {w : X D}
    (i : run g x = z) (j : run h y = w) :
    run ((GateSystem.par g h)) ((Wiring.pack x y)) = (Wiring.pack z w) := by rw [run_par, i, j]

theorem ev_inv {g : (GateSystem.Gate A B)} {x : X A} {y : X B} (i : run g x = y) :
    run (invG g) y = x := by rw [← i, run_inv]

theorem ev_uninv {g : (GateSystem.Gate A B)} {x : X A} {y : X B} (i : run (invG g) y = x) :
    run g x = y := by rw [← i, run_inv']

theorem ev_compile {g : (GateSystem.Gate A B)} {x : X A} {y : X B}
    (h : (GateSystem.Gate B C)) (i : run g x = y) :
    run ((GateSystem.seq g h)) x = run h y := by rw [run_seq, i]

/-! ## Extending from pure inputs -/

variable (T : Token X)

def Hard {A B} (f : X A → X B) :=
  ∀ ⦃C⦄ ⦃h : X C → X A⦄, T.ctx h → T.ctx (fun x => f (h x))

/-- A sample type sufficiently rich for testing on a register. -/
def Rich {S : Type v} (e : S → X A) :=
  ∀ ⦃B⦄ ⦃f g : X A → X B⦄, Hard T f → Hard T g →
    (∀ s, f (e s) = g (e s)) → ∀ x, f x = g x

theorem richLeaf (A) : Rich T (fun x : X A => x) :=
  fun _ _ _ _ _ h => h

theorem richVac : Rich T (fun _ : PUnit => vac) :=
  fun _ _ _ hf hg h => T.by_vac (hf (T.self _)) (hg (T.self _)) (h .unit)

theorem richPair {S L : Type v} {e : S → X A} {d : L → X B}
    (i : Rich T e) (j : Rich T d) :
    Rich T (fun x : S × L => (Wiring.pack (e x.1) (d x.2))) := by
  intro _ f g hf hg h
  apply T.by_pair (hf (T.self _)) (hg (T.self _))
  intro a b
  refine i (f := fun a => f ((Wiring.pack a b))) (g := fun a => g ((Wiring.pack a b)))
    (fun _ _ r => hf (T.pack_left b r))
    (fun _ _ r => hg (T.pack_left b r)) ?_ a
  intro s
  exact j (f := fun b => f ((Wiring.pack (e s) b))) (g := fun b => g ((Wiring.pack (e s) b)))
    (fun _ _ r => hf (T.pack_right (e s) r))
    (fun _ _ r => hg (T.pack_right (e s) r))
    (fun t => h (s,t)) b

theorem richRun {S : Type v} {e : S → X A} (g h : (GateSystem.Gate A B)) (i : Rich T e)
    (j : ∀ s, run g (e s) = run h (e s)) :
    ∀ x : X A, run g x = run h x :=
  i (fun _ _ r => T.run_ctx g r) (fun _ _ r => T.run_ctx h r) j

end States

/-! ## Sliding gates along the path -/

theorem seqcongr {g g' : (GateSystem.Gate A B)} {h h' : (GateSystem.Gate B C)}
    (i : g = g') (j : h = h') : (GateSystem.seq g h) = (GateSystem.seq g' h') := i ▸ j ▸ rfl

theorem parcongr {g g' : (GateSystem.Gate A B)} {h h' : (GateSystem.Gate C D)}
    (i : g = g') (j : h = h') : (GateSystem.par g h) = (GateSystem.par g' h') := i ▸ j ▸ rfl

theorem invcongr {g g' : (GateSystem.Gate A B)}
    (i : g = g') : invG g = invG g' := i ▸ rfl

variable [Coherent R] {G : R}

theorem slide (g : (GateSystem.Gate A B)) (f : (GateSystem.Gate C D)) :
    (GateSystem.seq (GateSystem.par g idG) (GateSystem.par idG f)) = (GateSystem.seq (GateSystem.par idG f) (GateSystem.par g idG)) := by
  simp [par_seq_par]

theorem eclipse (g : (GateSystem.Gate A B)) (f : (GateSystem.Gate C D)) (h : (GateSystem.Gate B A)) (ih : h = invG g) :
    (GateSystem.seq (((GateSystem.seq (GateSystem.par g idG) (GateSystem.par idG f)))) (GateSystem.par h idG)) = (GateSystem.par idG f) := by
  simp [par_seq_par, ih]

noncomputable abbrev hop : (GateSystem.Gate (((GateSystem.pair A (GateSystem.pair B C)))) (((GateSystem.pair B (GateSystem.pair A C))))) :=
  (GateSystem.seq (invG assocG) (GateSystem.seq (GateSystem.par swapG idG) assocG))

theorem cross (g : (GateSystem.Gate A B)) (h : (GateSystem.Gate C D)) (f : (GateSystem.Gate E (((GateSystem.pair C G))))) (j : (GateSystem.Gate (((GateSystem.pair B G))) F)) :
    (GateSystem.seq (((GateSystem.seq (GateSystem.par g idG) (((GateSystem.seq (GateSystem.par idG f) (GateSystem.seq hop (GateSystem.par idG j)))))))) (GateSystem.par h idG)) =
      (GateSystem.seq (((GateSystem.seq (((GateSystem.seq (((GateSystem.seq (((GateSystem.seq (GateSystem.par idG f) hop))) (GateSystem.par h idG)))) hop))) (GateSystem.par g idG)))) (((GateSystem.seq hop (GateSystem.par idG j))))) := by
  apply cancel_seq_left ((GateSystem.par idG (invG f)))
  apply Coherent.ext
  intro X _ t
  refine richRun t _ _ (richPair t (richLeaf t A)
    (richPair t (richLeaf t C) (richLeaf t G))) ?_
  intro
  simp [run_seq, hop]

theorem sewseq (k : (GateSystem.Gate D (((GateSystem.pair A E))))) (g : (GateSystem.Gate A B)) (h : (GateSystem.Gate B C))
    (j : (GateSystem.Gate D (((GateSystem.pair B E))))) (z : (GateSystem.Gate D (((GateSystem.pair C E)))))
    (p : (GateSystem.seq k (GateSystem.par g idG)) = j)
    (q : (GateSystem.seq j (GateSystem.par h idG)) = z) :
    (GateSystem.seq k (GateSystem.par (((GateSystem.seq g h))) idG)) = z := by
  rw [← q, ← p, seq_assoc, par_seq_par, id_seq]

theorem sewpar (k : (GateSystem.Gate E (((GateSystem.pair (((GateSystem.pair A C))) F))))) (g : (GateSystem.Gate A B)) (h : (GateSystem.Gate C D))
    (p0 : (GateSystem.Gate E (((GateSystem.pair A (GateSystem.pair C F)))))) (p1 : (GateSystem.Gate E (((GateSystem.pair B (GateSystem.pair C F))))))
    (p2 : (GateSystem.Gate E (((GateSystem.pair C (GateSystem.pair B F)))))) (p3 : (GateSystem.Gate E (((GateSystem.pair D (GateSystem.pair B F))))))
    (z : (GateSystem.Gate E (((GateSystem.pair (((GateSystem.pair B D))) F)))))
    (a : (GateSystem.seq k assocG) = p0)
    (b : (GateSystem.seq p0 (GateSystem.par g idG)) = p1)
    (c : (GateSystem.seq p1 hop) = p2)
    (d : (GateSystem.seq p2 (GateSystem.par h idG)) = p3)
    (e : (GateSystem.seq p3 (((GateSystem.seq (invG assocG) (GateSystem.par swapG idG))))) = z) :
    (GateSystem.seq k (GateSystem.par (((GateSystem.par g h))) idG)) = z := by
  rw [← e, ← d, ← c, ← b, ← a]
  simp only [seq_assoc]
  apply seqcongr rfl
  apply Coherent.ext
  intro X _ t
  refine richRun t _ _ (richPair t
    (richPair t (richLeaf t A) (richLeaf t C))
    (richLeaf t F)) ?_
  intro
  simp [run_seq]

theorem sewn (g : (GateSystem.Gate A B))
    (p : (GateSystem.Gate A (((GateSystem.pair B unitR))))) (z : (GateSystem.Gate A B))
    (a : (GateSystem.seq (invG rightG) (GateSystem.par g idG)) = p)
    (b : (GateSystem.seq p rightG) = z) : g = z := by
  rw [← b, ← a]
  exact Coherent.ext fun _ _ _ _ => by simp [run_seq]

/- Compare path P(g,a) and Q(g,b) recursively, returning phase u on input.
Given desired permutation d on output, bridge c: a;d = (id⊗v);b.
Then recurse asking output permutation id⊗v.
Construct c via finding v from trace of a;d;b^-1 and permEquality witness.
(Snoc path brackets ((P ⨟ atom) ⨟ perm).) -/
variable {H I : R}

theorem compare (p : (GateSystem.Gate E (((GateSystem.pair A C))))) (q : (GateSystem.Gate F (((GateSystem.pair A D)))))
    (g : (GateSystem.Gate A B))
    (a : (GateSystem.Gate (((GateSystem.pair B C))) G)) (b : (GateSystem.Gate (((GateSystem.pair B D))) H))
    (u : (GateSystem.Gate E F)) (v : (GateSystem.Gate C D)) (d : (GateSystem.Gate G H))
    (c : (GateSystem.seq a d) = (GateSystem.seq (GateSystem.par idG v) b)) (r : (GateSystem.seq p (GateSystem.par idG v)) = (GateSystem.seq u q)) :
    (GateSystem.seq (((GateSystem.seq (((GateSystem.seq p (GateSystem.par g idG)))) a))) d) = (GateSystem.seq u (((GateSystem.seq (((GateSystem.seq q (GateSystem.par g idG)))) b)))) := by
  rw [seq_assoc, seq_assoc, c, ← seq_assoc ((GateSystem.par g idG)), slide]
  rw [seq_assoc, ← seq_assoc p, r]
  simp only [seq_assoc]

theorem cancelStep (p : (GateSystem.Gate E (((GateSystem.pair A C)))))
    (g : (GateSystem.Gate A B))
    (mid : (GateSystem.Gate (((GateSystem.pair B C))) (((GateSystem.pair B D)))))
    (h : (GateSystem.Gate B A)) (out : (GateSystem.Gate (((GateSystem.pair A D))) F))
    (f : (GateSystem.Gate C D))
    (q : (GateSystem.Gate E F))
    (ih : h = invG g)
    (im : mid = (GateSystem.par idG f))
    (iq : (GateSystem.seq p (((GateSystem.seq (GateSystem.par idG f) out)))) = q) :
    ((GateSystem.seq (((GateSystem.seq (((GateSystem.seq (((GateSystem.seq p (GateSystem.par g idG)))) mid))) (GateSystem.par h idG)))) out)) = q := by
  rw [im, seq_assoc p, seq_assoc p, eclipse _ _ _ ih, seq_assoc p, iq]

theorem swapStep (p : (GateSystem.Gate H (((GateSystem.pair A E)))))
    (g : (GateSystem.Gate A B))
    (mid : (GateSystem.Gate (((GateSystem.pair B E))) (((GateSystem.pair C F)))))
    (h : (GateSystem.Gate C D)) (out : (GateSystem.Gate (((GateSystem.pair D F))) I))
    (f : (GateSystem.Gate E (((GateSystem.pair C G))))) (j : (GateSystem.Gate (((GateSystem.pair B G))) F))
    (q : (GateSystem.Gate H (((GateSystem.pair C (GateSystem.pair A G))))))
    (im : mid = (GateSystem.seq (GateSystem.par idG f) (GateSystem.seq hop (GateSystem.par idG j))))
    (iq : (GateSystem.seq p (((GateSystem.seq (GateSystem.par idG f) hop)))) = q) :
    ((GateSystem.seq (((GateSystem.seq (((GateSystem.seq (((GateSystem.seq p (GateSystem.par g idG)))) mid))) (GateSystem.par h idG)))) out)) =
    ((GateSystem.seq (((GateSystem.seq (((GateSystem.seq (((GateSystem.seq q (GateSystem.par h idG)))) hop))) (GateSystem.par g idG)))) (((GateSystem.seq hop (GateSystem.seq (GateSystem.par idG j) out)))))) := by
  rw [im, seq_assoc p, seq_assoc p, cross g h f j, ← iq]
  simp only [seq_assoc]

theorem abraid (g : (GateSystem.Gate A C)) (h : (GateSystem.Gate B C)) (u : (GateSystem.Gate A B))
    (i : (GateSystem.seq g idG) = (GateSystem.seq u h)) : g = (GateSystem.seq u h) := by rw [← i, seq_id]

theorem finished_gate (g h : (GateSystem.Gate A B)) (u : (GateSystem.Gate A A))
    (i : g = (GateSystem.seq u h)) (j : u = idG) : g = h := by rw [i, j, id_seq]

omit [Coherent R] in
theorem finished_state {X : R → Type v} [Wires X]
    (g : (GateSystem.Gate A C)) (h : (GateSystem.Gate B C)) (u : (GateSystem.Gate A B))
    (x : X A) (y : X B) (z w : X C)
    (p : run g x = z) (q : run h y = w)
    (i : g = (GateSystem.seq u h)) (j : run u x = y) : z = w := by
  rw [← p, ← q, i, run_seq, j]

omit [Coherent R] in
theorem ev_via {X : R → Type v} [Wires X] (g h : (GateSystem.Gate A B)) (x : X A) (y : X B)
    (i : g = h) (j : run h x = y) : run g x = y := by rw [i, j]

end Checks

end OAI.NumberTheory.Transcendence.Schanuel.Circuit

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Circuit.Syntax
section

end

-- OAI.NumberTheory.Transcendence.Schanuel.Circuit.Path
section

end

-- OAI.NumberTheory.Transcendence.Schanuel.Compression.Packing
section

/-!
# Balanced coding: packing

We call a chart `X ≃ K × C` a cut. It partitions X into K cells of size |C|.
Labels can be moved among nonmonochromatic cells to make more cells
monochromatic: when no further progress is possible, each color occurs
< |C| times outside the monochromatic cells. This packing lemma serves
both to construct balanced compressions and to correct near-refinements of
balanced partitions to exact refinements.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Compression

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open scoped Alphabet

structure Cut (X : Type) where
  K : Type
  C : Type
  [key_ok : Alphabet K]
  [cell_ok : Alphabet C]
  chart : X ≃ (K × C)

instance fieldsch19322p0 : OAI.schProjectionType (@Cut.key_ok) := @Cut.key_ok
instance fieldsch19322p1 : OAI.schProjectionType (@Cut.cell_ok) := @Cut.cell_ok

namespace Cut

variable {X Y Z A B : Type}

def key (P : Cut X) (x : X) : P.K :=
  (P.chart x).1

def rest (P : Cut X) (x : X) : P.C :=
  (P.chart x).2

def join (P : Cut X) (k : P.K) (c : P.C) : X :=
  P.chart.symm (k,c)

variable (P : Cut X)

@[simp] lemma key_join (k : P.K) (c : P.C) : P.key (P.join k c) = k := by
  simp [key, join]

@[simp] lemma rest_join (k : P.K) (c : P.C) : P.rest (P.join k c) = c := by
  simp [rest, join]

@[simp] lemma join_both (x : X) : P.join (P.key x) (P.rest x) = x :=
  P.chart.symm_apply_apply _

lemma card : Nat.card X = Nat.card P.K * Nat.card P.C :=
  (Nat.card_congr P.chart).trans (Nat.card_prod _ _)

lemma width_eq : width X = width P.K + width P.C :=
  (width_congr P.chart).trans (width_prod _ _)

lemma width_key_le : width P.K ≤ width X := by
  rw [P.width_eq]
  exact le_add_of_nonneg_right (width_nonneg _)

lemma key_shannon [Alphabet X] : shannon P.key = width P.K :=
  (shannon_equiv P.chart Prod.fst).trans (shannon_fst ..)

/-- Relabel wires by pulling the cut back along an equivalence. -/
def pre (e : Y ≃ X) : Cut Y where
  K := P.K
  C := P.C
  chart := e.trans P.chart

def prod (Q : Cut Y) : Cut (X × Y) where
  K := P.K × Q.K
  C := P.C × Q.C
  chart := (P.chart.prodCongr Q.chart).trans (Equiv.prodProdProdComm ..)

def all (X : Type) [Alphabet X] : Cut X where
  K := X
  C := Unit
  chart := (Equiv.prodPUnit X).symm

def none (X : Type) [Alphabet X] : Cut X where
  K := Unit
  C := X
  chart := (Equiv.punitProd X).symm

/-- The whole cell has color a. -/
def Solid (f : X → A) (k : P.K) (a : A) : Prop :=
  ∀ c, f (P.join k c) = a

def Pure (f : X → A) (k : P.K) : Prop :=
  ∃ a, P.Solid f k a

def bad (f : X → A) (x : X) : Prop :=
  ¬ P.Pure f (P.key x)

lemma pure_iff (f : X → A) (x : X) :
    P.Pure f (P.key x) ↔ ∀ y, P.key y = P.key x → f y = f x := by
  constructor
  · rintro ⟨a,h⟩ y e
    rw [← P.join_both y, ← P.join_both x, e]
    simpa only [P.key_join] using (h (P.rest y)).trans (h (P.rest x)).symm
  · intro h
    exact ⟨_, fun c => h _ (P.key_join _ _)⟩

lemma solid_iff (f : X → A) (x : X) (a : A) :
    P.Solid f (P.key x) a ↔ f x = a ∧ P.Pure f (P.key x) := by
  constructor
  · intro h
    exact ⟨by simpa using h (P.rest x), a, h⟩
  · rintro ⟨rfl,h⟩ c
    exact (P.pure_iff ..).mp h _ (P.key_join _ _)

lemma card_selected (p : P.K → Prop) :
    Nat.card {x // p (P.key x)} = Nat.card (Subtype p) * Nat.card P.C :=
  (Nat.card_congr
    ((P.chart.subtypeEquiv (q := fun t => p t.1) (fun _ => .rfl)).trans
      Equiv.prodSubtypeFstEquivSubtypeProd)).trans (Nat.card_prod _ _)

lemma card_key (k : P.K) :
    Nat.card {x // P.key x = k} = Nat.card P.C := by
  rw [P.card_selected (· = k)]
  change Nat.card {j // j = k} * _ = _
  rw [Nat.card_unique, one_mul]

variable [Alphabet X]

lemma color_mass (f : X → A) (a : A) :
    Nat.card {x // f x = a} =
      Nat.card {k // P.Solid f k a} * Nat.card P.C +
      Nat.card {x // f x = a ∧ P.bad f x} := by
  classical
  rw [← P.card_selected (fun k => P.Solid f k a),
      ← Nat.card_sum]
  apply Nat.card_congr
  refine (Equiv.sumCompl (fun x : {x // f x = a} => P.Pure f (P.key x.val))).symm.trans
    (Equiv.sumCongr ?_ (Equiv.subtypeSubtypeEquivSubtypeInter _ (P.bad f)))
  exact (Equiv.subtypeSubtypeEquivSubtypeInter (fun x => f x = a)
    (fun x => P.Pure f (P.key x))).trans
    ((Equiv.refl X).subtypeEquiv fun x => (P.solid_iff f x a).symm)

def Packed (f : X → A) : Prop :=
  ∀ a, Nat.card {x // f x = a ∧ P.bad f x} < Nat.card P.C

/-- Permutations allowed in the greedy improvement. -/
def Moves (f : X → A) : Set (Equiv.Perm X) :=
  {σ | ∀ x, P.Pure f (P.key x) → σ x = x}

omit [Alphabet X] in
lemma pure_moves {f : X → A} {σ : Equiv.Perm X} (hσ : σ ∈ P.Moves f)
    {k : P.K} (hk : P.Pure f k) :
    P.Pure (f ∘ σ) k := by
  obtain ⟨a,ha⟩ := hk
  refine ⟨a, fun c => ?_⟩
  rw [Function.comp_apply, hσ _ (by rw [P.key_join]; exact ⟨_, ha⟩)]
  exact ha c

open Function

private lemma improve (f : X → A) (h : ¬ P.Packed f) :
    ∃ σ ∈ P.Moves f, ∃ k, ¬ P.Pure f k ∧ P.Pure (f ∘ σ) k := by
  unfold Packed at h
  obtain ⟨a,ha⟩ := not_forall.mp h
  replace ha := le_of_not_gt ha
  let := Fintype.ofFinite P.C
  let := Fintype.ofFinite {x // f x = a ∧ P.bad f x}
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at ha
  obtain ⟨t⟩ := Embedding.nonempty_of_card_le ha
  obtain ⟨k,hk⟩ : ∃ k, ¬ P.Pure f k := ⟨_, (t (Classical.ofNonempty)).property.2⟩
  -- Move the k-cell into color a while fixing all pure cells.
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair
    (α := P.C ⊕ {x // P.Pure f (P.key x)})
    (Sum.elim (P.join k) Subtype.val)
    (Sum.elim (Subtype.val ∘ t) Subtype.val)
    (Sum.elim_injective.mpr ⟨fun x y e => by simpa using congrArg P.rest e,
     Subtype.val_injective, fun c x e => hk <| by
       rw [← P.key_join k c, e]; exact x.property⟩)
    (Sum.elim_injective.mpr ⟨Subtype.val_injective.comp t.injective, Subtype.val_injective,
      fun c x e => (t c).property.2 <| by rw [show (t c).val = x.val from e]; exact x.property⟩)
  refine ⟨σ, fun x h => hσ (.inr ⟨x, h⟩), k, hk, a, fun c => ?_⟩
  rw [Function.comp_apply, show σ (P.join k c) = (t c).val from hσ (.inl c)]
  exact (t c).property.1

lemma pack (f : X → A) :
    ∃ σ ∈ P.Moves f, P.Packed (f ∘ σ) := by
  obtain ⟨σ,hσ,m⟩ := Set.Finite.exists_maximalFor
    (fun σ : Equiv.Perm X => {k | P.Pure (f ∘ σ) k})
    (P.Moves f) (Set.toFinite _) ⟨Equiv.refl X, fun _ _ => rfl⟩
  refine ⟨σ,hσ,?_⟩
  by_contra h
  obtain ⟨τ,hτ,k,hk,p⟩ := P.improve _ h
  have hστ : τ.trans σ ∈ P.Moves f := by
    intro x hx
    rw [Equiv.trans_apply, hτ _ (P.pure_moves hσ hx), hσ x hx]
  exact hk (m hστ (fun _ h => P.pure_moves hτ h) p)

/-- If Q is coarser in size, and each P-cell (except a small fraction) lies
in one Q-cell, a small permutation aligns the partitions exactly. -/
lemma align (Q : Cut X) (d : Nat.card P.C ∣ Nat.card Q.C) :
    ∃ σ ∈ P.Moves Q.key, Refines P.key (Q.key ∘ σ) := by
  obtain ⟨σ,hσ,h⟩ := P.pack Q.key
  refine ⟨σ,hσ,?_⟩
  intro x y e
  by_contra fail
  let f := Q.key ∘ σ
  have hx : P.bad f x := fun u => fail ((P.pure_iff ..).mp u _ e.symm).symm
  have m := P.color_mass f (f x)
  rw [Nat.card_congr
      (σ.subtypeEquiv (p := fun z => f z = f x) (q := fun z => Q.key z = f x) (fun _ => .rfl)),
      Q.card_key] at m
  rw [m, ← Nat.dvd_add_iff_right (dvd_mul_left _ _)] at d
  have : Nonempty {z // f z = f x ∧ P.bad f z} := ⟨x, rfl, hx⟩
  exact (Nat.le_of_dvd (Nat.card_pos) d).not_gt (h (f x))

omit [Alphabet X] in
lemma bad_pre_symm_iff (σ : Equiv.Perm X) (f : X → A) (x : X) :
    (P.pre σ.symm).bad f (σ x) ↔ P.bad (f ∘ σ) x := by
  change (¬ P.Pure (f ∘ σ) (P.key (σ.symm (σ x)))) ↔ _
  rw [σ.symm_apply_apply]
  rfl

lemma pack_cut (f : X → A) :
    ∃ Q : Cut X, width Q.K = width P.K ∧ Q.Packed f := by
  obtain ⟨σ,_,h⟩ := P.pack f
  refine ⟨P.pre σ.symm, rfl, fun a => ?_⟩
  have e := σ.subtypeEquiv
    (p := fun x => (f ∘ σ) x = a ∧ P.bad (f ∘ σ) x)
    (q := fun x => f x = a ∧ (P.pre σ.symm).bad f x)
    (fun x => and_congr .rfl (P.bad_pre_symm_iff σ f x).symm)
  rw [← Nat.card_congr e]
  exact h a

def error (f : X → A) : ℝ :=
  (unif X).prob (P.bad f)

lemma error_nonneg (f : X → A) : 0 ≤ P.error f :=
  Law.prob_nonneg _ _

lemma error_le_one (f : X → A) : P.error f ≤ 1 :=
  Law.prob_le_one _ _

end Cut

variable {X A : Type} [Alphabet X]

/-- Information content of a statistic. -/
def info (f : X → A) (x : X) : ℝ :=
  -Real.log (((unif X).map f).weight (f x))

lemma avg_info (f : X → A) : (unif X).avg (info f) = shannon f :=
  (Law.H_eq_avg _ _).symm

/-- Mean absolute deviation (about a specified center). -/
def loss (f : X → A) (r : ℝ) : ℝ :=
  (unif X).avg (fun x => |info f x - r|)

lemma loss_nonneg (f : X → A) (r : ℝ) : 0 ≤ loss f r :=
  Law.avg_nonneg _ (fun _ _ => abs_nonneg _)

private lemma cost {p w L : ℝ} (r : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hw : 0 < w) (hL : 0 < L) (h : w * p ≤ L⁻¹) :
    p * (Real.log L - r) ≤ |-Real.log w - r| + 1 := by
  have hn : p * (Real.log L + Real.log w) ≤ 1 := by
    rw [← Real.log_mul hL.ne' hw.ne']
    calc
      _ ≤ p * (L*w) := by
        gcongr
        linarith only [Real.log_le_sub_one_of_pos (mul_pos hL hw)]
      _ = w*p * L := by ring
      _ ≤ 1 := by rwa [← le_div_iff₀ hL, one_div]
  have ht : p * (-Real.log w - r) ≤ |-Real.log w - r| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hp).trans (mul_le_of_le_one_left (abs_nonneg _) hp')
  linarith only [hn, ht]

/-- A packed partition at rate exceeding r has small error if information is
well concentrated about r (relative to that rate gap). -/
lemma Cut.error_mul_le (P : Cut X) (f : X → A) (h : P.Packed f) (r : ℝ) :
    P.error f * (width P.K - r) ≤ loss f r + 1 := by
  let μ := unif X
  have d : P.error f = μ.avg (fun x => (μ.cond f (f x)).prob (P.bad f)) := by
    rw [← μ.avg_map f (fun a => (μ.cond f a).prob (P.bad f)), ← Law.prob_bind,
      μ.bind_cond f]
    rfl
  rw [d, ← Law.avg_mul_const, ← μ.avg_const (1 : ℝ)]
  unfold loss
  rw [← Law.avg_add]
  refine Law.avg_mono _ (fun x hx => cost _ (Law.prob_nonneg _ _) (Law.prob_le_one _ _)
    (Law.map_pos _ _ hx) (by exact_mod_cast Alphabet.card_pos _) ?_)
  let a := f x
  change (μ.map f).weight a * (μ.cond f a).prob (P.bad f) ≤ _
  have hcond : (μ.cond f a).prob (P.bad f) =
      ((μ.cond f a).map (P.bad f)).weight True := by
    simp only [Law.weight_map, eq_iff_iff, iff_true]
  rw [hcond, ← μ.weight_pair, Law.weight_map]

  rw [show (fun t => (Law.pair (P.bad f) f) t = (True, a)) =
        (fun t => f t = a ∧ P.bad f t) by funext t; simp [and_comm]]
  rw [prob_unif, div_le_iff₀ (by exact_mod_cast Alphabet.card_pos X),
    P.card, Nat.cast_mul, inv_mul_cancel_left₀ (by exact_mod_cast (Alphabet.card_pos P.K).ne')]
  exact_mod_cast (h a).le

lemma cut_near (r : ℝ) (hr : 0 ≤ r) (hx : r ≤ width X) :
    ∃ P : Cut X, r ≤ width P.K ∧ width P.K ≤ r + 1 := by
  obtain ⟨n,h⟩ := Alphabet.card (X := X)
  rw [width, h, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hx
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  let k := ⌈r / Real.log 2⌉₊
  have hk : k ≤ n := Nat.ceil_le.mpr ((div_le_iff₀ h2).mpr hx)
  have s : Nat.card X = Nat.card (Fin (2^k) × Fin (2^(n-k))) := by
    rw [h, Nat.card_prod, Nat.card_fin, Nat.card_fin, ← pow_add, Nat.add_sub_of_le hk]
  obtain ⟨e⟩ := Finite.card_eq.mp s
  refine ⟨{K := _, C := _, chart := e}, ?_⟩
  change r ≤ width (Fin (2^k)) ∧ width (Fin (2^k)) ≤ r+1
  rw [width, Nat.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  refine ⟨(div_le_iff₀ h2).mp (Nat.le_ceil _), ?_⟩
  have g : (k:ℝ) - 1 ≤ r / Real.log 2 :=
    sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one (div_nonneg hr h2.le)).le
  linarith only [(le_div_iff₀ h2).mp g, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

lemma compress_gap (f : X → A) (r : ℝ) (hr : 0 ≤ r) (hx : r ≤ width X) (δ : ℝ) (hd : 0 ≤ δ) :
    ∃ P : Cut X, r ≤ width P.K ∧ width P.K ≤ r + δ + 1 ∧
      P.error f * δ ≤ loss f r + 1 := by
  rcases le_total (r+δ) (width X) with h|h
  · obtain ⟨Q,w1,w2⟩ := cut_near (r+δ) (add_nonneg hr hd) h
    obtain ⟨P,e,p⟩ := Q.pack_cut f
    rw [← e] at w1 w2
    refine ⟨P, (le_add_of_nonneg_right hd).trans w1, w2, ?_⟩
    exact (mul_le_mul_of_nonneg_left (by linarith only [w1]) (P.error_nonneg _)).trans
      (P.error_mul_le f p r)
  · refine ⟨Cut.all X, hx, h.trans (by linarith), ?_⟩
    have z : (Cut.all X).error f = 0 := by
      have g (x : X) : ¬ (Cut.all X).bad f x := by
        refine not_not.mpr (((Cut.all X).pure_iff f x).mpr ?_)
        exact fun _ e => congrArg f e
      classical
      rw [Cut.error, Law.prob_eq]
      simp [g]
    rw [z, zero_mul]
    linarith only [loss_nonneg f r]

lemma compress (f : X → A) (r : ℝ) (hr : 0 ≤ r) (hx : r ≤ width X) (b : ℕ) :
    ∃ P : Cut X, r ≤ width P.K ∧
      (b ≠ 0 → P.error f ≤ Real.sqrt ((loss f r+1) / b)) ∧
      width P.K / b ≤ r / b + Real.sqrt ((loss f r+1) / b) + 1/b := by
  let e := Real.sqrt ((loss f r+1) / b)
  have he := Real.sqrt_nonneg ((loss f r+1) / b)
  obtain ⟨P,w1,w2,g⟩ := compress_gap f r hr hx (e*b) (mul_nonneg he (Nat.cast_nonneg b))
  refine ⟨P,w1,?_⟩
  by_cases h : b = 0
  · simp [h]
  have hp : 0 < (b : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have hq : 0 < (loss f r+1) / b := div_pos (by linarith only [loss_nonneg f r]) hp
  have s : e^2 = (loss f r+1) / b := Real.sq_sqrt hq.le
  refine ⟨fun _ => ?_, ?_⟩
  · apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hq)
    rw [← pow_two, s, le_div_iff₀ hp, mul_assoc]; exact g
  · refine (div_le_div_of_nonneg_right w2 hp.le).trans_eq ?_
    rw [add_div, add_div, mul_div_cancel_right₀ _ hp.ne']

/-! ## Compatible cuts -/

variable {B : Type}

lemma info_mono {f : X → A} {g : X → B} (h : Refines f g) (x : X) :
    info g x ≤ info f x := by
  apply neg_le_neg
  apply Real.log_le_log (Law.map_pos _ _ (mem_supp_unif x))
  rw [Law.weight_map, Law.weight_map]
  exact Law.prob_mono _ (fun _ _ he => h he)

namespace Cut

variable (P Q : Cut X)

lemma info_key (x : X) : info P.key x = width P.K := by
  change -Real.log _ = Real.log _
  have u : (unif X).map P.key = unif P.K := by
    change (unif X).map (fun x => (P.chart x).1) = _
    rw [← Law.map_map _ P.chart Prod.fst, map_unif, unif_prod, Law.map_fst_prod]
  rw [u, weight_unif, Real.log_inv, neg_neg]

lemma error_mono {f : X → A} {g : X → B} (h : Refines f g) :
    P.error g ≤ P.error f := by
  refine Law.prob_mono _ (fun x _ hg hf => hg ?_)
  rw [P.pure_iff] at hf ⊢
  exact fun y he => h (hf y he)

lemma CE_le_error (f : X → A) :
    (unif X).CE f P.key ≤ P.error f * width X := by
  classical
  rw [Law.CE_eq_avg', error, Law.prob_eq, ← Law.avg_mul_const]
  refine Law.avg_mono _ (fun x hx => ?_)

  split
  · rw [one_mul]
    let := Fintype.ofFinite X
    rw [width, Nat.card_eq_fintype_card]
    refine (Law.H_le_ent _ _).trans ?_
    rw [← Law.H_id]
    exact Law.H_le_log_fintype _ _
  · rename_i hx'
    have h := (P.pure_iff f x).mp (not_not.mp hx')
    rw [zero_mul, Law.H_congr (W := fun _ => f x) (fun y hy =>
      h y ((Law.mem_supp_cond (Law.mem_map _ _ hx)).mp hy).2),
      Law.H_const]

/-- Concentration suffices for a common balanced refinement: the joint
statistic of keys has information at least the larger key-width, and if
one refines the other up to o(rate), the mean deviation is small. -/
lemma loss_joint {f : X → A} {g : X → B} (h : Refines f g) :
    loss (Law.pair P.key Q.key) (max (width P.K) (width Q.K)) ≤
      P.error f * width X + Q.error g * width X + (width Q.K - shannon g) := by
  let r := max (width P.K) (width Q.K)
  let μ := unif X
  let S := Law.pair P.key Q.key
  have L : loss S r = shannon S - r := by
    rw [← avg_info]
    calc
      _ = μ.avg (fun x => info S x - r) := μ.avg_congr fun x _ =>
        abs_of_nonneg <| sub_nonneg.mpr <| max_le
          (by rw [← P.info_key x]; exact info_mono .fst x)
          (by rw [← Q.info_key x]; exact info_mono .snd x)
      _ = _ := by rw [Law.avg_sub, Law.avg_const]
  rw [L]
  have a := μ.CE_triangle Q.key g P.key
  have b : μ.CE g P.key ≤ P.error f * width X :=
    (Law.CE_mono h.reads).trans (P.CE_le_error _)
  have c := Q.CE_le_error g
  have d := μ.H_pair_comm g Q.key
  rw [μ.H_pair, μ.H_pair] at d
  unfold shannon
  rw [Law.H_pair_comm, Law.H_pair]
  have p : μ.H P.key ≤ r := P.key_shannon.le.trans (le_max_left ..)
  have q : μ.H Q.key = width Q.K := Q.key_shannon
  linarith only [a,b,c,d,p,q]

variable {Y : Type} [Alphabet Y]

lemma error_pre (e : Y ≃ X) (f : X → A) :
    (P.pre e).error (f ∘ e) = P.error f := by
  rw [error, error, ← map_unif e, Law.prob_map]
  congr 1
  ext y
  rw [bad,bad, (P.pre e).pure_iff, P.pure_iff, e.forall_congr_right.symm]
  rfl

lemma error_prod (R : Cut Y) (f : X → A) (g : Y → B) :
    (P.prod R).error (Prod.map f g) ≤ P.error f + R.error g := by
  let D : Bool → X × Y → Prop
    | false => fun x => P.bad f x.1
    | true => fun x => R.bad g x.2
  refine (Law.union_bound _ Finset.univ D ?_).trans ?_
  · rintro ⟨x,y⟩ _ h
    by_cases hx : P.bad f x
    · exact ⟨false, Finset.mem_univ _, hx⟩
    refine ⟨true, Finset.mem_univ _, fun hy => h ?_⟩
    obtain ⟨a,ha⟩ := not_not.mp hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨(a,b), fun c => Prod.ext (ha _) (hb _)⟩
  · unfold error
    rw [Fintype.sum_bool]
    dsimp [D]
    rw [← Law.prob_map, ← Law.prob_map _ Prod.fst, unif_prod,
       Law.map_fst_prod, Law.map_snd_prod, add_comm]

lemma error_zero {f : X → A} (h : Refines P.key f) :
    P.error f = 0 := by
  have hf (x : X) : ¬ P.bad f x :=
    not_not.mpr ((P.pure_iff ..).mpr fun _ e => h e)
  classical
  rw [error, Law.prob_eq]
  simp [hf]

omit [Alphabet X] in
lemma card_cell_dvd (h : width Q.K ≤ width P.K) :
    Nat.card P.C ∣ Nat.card Q.C := by
  have hw : width P.C ≤ width Q.C := by
    linarith only [P.width_eq, Q.width_eq, h]
  obtain ⟨i,hi⟩ := Alphabet.card (X := P.C)
  obtain ⟨j,hj⟩ := Alphabet.card (X := Q.C)
  rw [width,width,hi,hj,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Real.log_pow] at hw
  have hit := (mul_le_mul_iff_of_pos_right (Real.log_pos (by norm_num : (1:ℝ)<2))).mp hw
  rw [hi,hj]
  exact pow_dvd_pow _ (by exact_mod_cast hit)

/-- Quantitative small movement formulation. -/
lemma align_small (h : width Q.K ≤ width P.K) :
    ∃ σ : Equiv.Perm X,
      Refines P.key (Q.key ∘ σ) ∧
      (unif X).prob (fun x => σ x ≠ x) ≤ P.error Q.key := by
  obtain ⟨σ,m,r⟩ := P.align Q (P.card_cell_dvd Q h)
  exact ⟨σ, r, Law.prob_mono _ (fun x _ hx pure => hx (m x pure))⟩

/-- Nested balanced partitions are simultaneous product coordinates. -/
lemma split (h : Refines P.key Q.key) :
    ∃ (D : Type) (e : P.K ≃ Q.K × D), Alphabet D ∧
      ∀ x, (e (P.key x)).1 = Q.key x := by
  obtain ⟨f,hf⟩ := h.factors
  have c (j : Q.K) :
      Nat.card Q.C = Nat.card {k // f k = j} * Nat.card P.C := by
    rw [← Q.card_key j, hf]
    exact P.card_selected (fun k => f k = j)
  let D := {k // f k = Classical.ofNonempty}
  have hD : Nat.card D ∣ Nat.card Q.C := ⟨_, c _⟩
  have ef (j : Q.K) : Nonempty ({k // f k = j} ≃ D) := by
    apply Finite.card_eq.mp
    exact Nat.eq_of_mul_eq_mul_right (Alphabet.card_pos P.C)
      ((c _).symm.trans (c _))
  let e := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight (fun j => Classical.choice (ef j))).trans
      (Equiv.sigmaEquivProd _ _))
  exact ⟨D,e,Alphabet.of_dvd hD, fun x => (congrFun hf x).symm⟩

end Cut

end OAI.NumberTheory.Transcendence.Schanuel.Compression

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic
section

end

-- OAI.NumberTheory.Transcendence.Schanuel.Compression.BlockCode
section

/-!
# Balanced coding: blocks

Finite versions are in Pack. We now apply them to word blocks, indexed by n,
inflating X to X^n and a statistic f on X to its letterwise version on X^n.
A good code (`Code`) is a balanced partition whose rate tends to Shannon
and whose error tends to zero: outside a vanishing fraction of the cells,
the word of statistics is constant within the cell.

We prove existence (LLN); products of good codes are good; and compatibility
of any two good codes of nested statistics, via a third common refinement of
the same asymptotic rate as the finer, modulo relabelings moving a vanishing
fraction.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Compression

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open Filter
open scoped Alphabet Topology

variable {X Y A B : Type} [Alphabet X]

abbrev Word (X : Type) (n : ℕ) := Fin n → X

def words (f : X → A) (n : ℕ) : Word X n → Word A n := fun x => f ∘ x

omit [Alphabet X] in
lemma words_mono {f : X → A} {g : X → B} (h : Refines f g) (n : ℕ) :
    Refines (words f n) (words g n) :=
  fun _ _ e => funext fun i => h (congrFun e i)

lemma width_word (X : Type) (n : ℕ) :
    width (Word X n) = n * width X := by
  rw [width, Nat.card_fun, Nat.card_fin, Nat.cast_pow, Real.log_pow]
  rfl

lemma unif_word (X : Type) [Alphabet X] (n : ℕ) :
    unif (Word X n) = (unif X).iid n :=
  Law.ext fun x => by simp [Word, Nat.card_fun]

lemma map_words (f : X → A) (n : ℕ) :
    (unif (Word X n)).map (words f n) = ((unif X).map f).iid n := by
  rw [unif_word, Law.iid_map]
  rfl

lemma shannon_words (f : X → A) (n : ℕ) :
    shannon (words f n) = n * shannon f := by
  rw [shannon, Law.H, map_words, Law.ent_iid]
  rfl

lemma info_words (f : X → A) (n : ℕ) (x : Word X n) :
    info (words f n) x = ∑ i, info f (x i) := by
  rw [info, map_words, Law.weight_iid, Real.log_prod, ← Finset.sum_neg_distrib]
  · rfl
  · exact fun i _ => (Law.map_pos _ _ (mem_supp_unif (x i))).ne'

lemma iid_second (μ : Law A) (φ : A → ℝ) (h : μ.avg φ = 0) (n : ℕ) :
    (μ.iid n).avg (fun x => (∑ i, φ (x i))^2) = n * μ.avg (fun a => (φ a)^2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Law.avg_iid_succ]
    simp_rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_sq, Law.avg_add,
      Law.avg_const, Law.avg_const_mul]
    rw [ih, Law.avg_mul_const, Law.avg_const_mul, h]
    push_cast
    ring

lemma loss_words_sq (f : X → A) (n : ℕ) :
    (loss (words f n) (n * shannon f))^2 ≤
      n * (unif X).avg (fun a => (info f a - shannon f)^2) := by
  have := iid_second (unif X) (fun a => info f a - shannon f)
    (by rw [Law.avg_sub, Law.avg_const, avg_info, sub_self]) n
  refine (Law.sq_avg_le _ _).trans_eq ?_
  rw [← this, unif_word]
  simp [info_words, Finset.sum_sub_distrib]

lemma loss_words (f : X → A) :
    Tendsto (fun n => loss (words f n) (n * shannon f) / n) atTop (𝓝 0) := by
  let c := (unif X).avg (fun a => (info f a - shannon f)^2)
  have h := (tendsto_const_div_atTop_nhds_zero_nat c).sqrt
  rw [Real.sqrt_zero] at h
  refine squeeze_zero (fun n => div_nonneg (loss_nonneg _ _) (Nat.cast_nonneg n)) ?_ h
  intro n
  apply Real.le_sqrt_of_sq_le
  rw [div_pow]

  refine (div_le_div_of_nonneg_right (loss_words_sq f n) (sq_nonneg _)).trans_eq ?_
  change (n : ℝ) * c / _ = _
  by_cases h : (n : ℝ) = 0
  · simp [h]
  · rw [pow_two, mul_div_mul_left _ _ h]

lemma tendsto_slope (a : ℝ) : Tendsto (fun n : ℕ => n * a / (n : ℝ)) atTop (𝓝 a) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne')]

/-! ## Codes -/

def wordCongr (e : Y ≃ X) (n : ℕ) : Word Y n ≃ Word X n :=
  (Equiv.refl _).arrowCongr e

def wordProd (X Y : Type) (n : ℕ) : Word (X × Y) n ≃ Word X n × Word Y n :=
  Equiv.arrowProdEquivProdArrow _ _ _

/-- Scale specification: a blocklength tending to infinity. -/
structure Scale (ι : Type) where
  base : Filter ι
  length : ι → ℕ
  large : Tendsto length base atTop

variable {ι : Type} (S : Scale ι)

lemma Scale.slope (a : ℝ) :
    Tendsto (fun i => S.length i * a / S.length i) S.base (𝓝 a) :=
  (tendsto_slope _).comp S.large

abbrev Cuts (S : Scale ι) (X : Type) := ∀ i, Cut (Word X (S.length i))

variable {S}

def Rate (P : Cuts S X) (r : ℝ) : Prop :=
  Tendsto (fun i => width (P i).K / S.length i) S.base (𝓝 r)

structure Code (P : Cuts S X) (f : X → A) : Prop where
  rate : Rate P (shannon f)
  error : Tendsto (fun i => (P i).error (words f (S.length i))) S.base (𝓝 0)

private lemma compress_words {Ω : ι → Type} (f : ∀ i, Word X (S.length i) → Ω i)
    (r : ι → ℝ) (s : ℝ)
    (hr : ∀ i, 0 ≤ r i)
    (hx : ∀ i, r i ≤ width (Word X (S.length i)))
    (hl : Tendsto (fun i => loss (f i) (r i) / S.length i) S.base (𝓝 0))
    (hs : Tendsto (fun i => r i / S.length i) S.base (𝓝 s)) :
    ∃ P : Cuts S X, Rate P s ∧
      Tendsto (fun i => (P i).error (f i)) S.base (𝓝 0) ∧
      ∀ i, r i ≤ width (P i).K := by
  choose P low err high using fun i => compress (f i) (r i) (hr i) (hx i) (S.length i)
  have one : Tendsto (fun i => (1:ℝ) / S.length i) S.base (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp S.large
  have root := (hl.add one).sqrt
  simp_rw [← add_div, add_zero, Real.sqrt_zero] at root
  refine ⟨P, ?_, ?_, low⟩
  · have bound := (hs.add root).add one
    rw [add_zero, add_zero] at bound
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hs bound
      (fun i => div_le_div_of_nonneg_right (low i) (Nat.cast_nonneg _)) high
  · exact squeeze_zero'
      (.of_forall fun _ => Cut.error_nonneg _ _)
      ((S.large.eventually (eventually_gt_atTop (0:ℕ))).mono fun i h => err i h.ne')
      root

lemma exists_code (S : Scale ι) (f : X → A) : ∃ P : Cuts S X, Code P f := by
  obtain ⟨P,h,e,-⟩ := compress_words
    (fun i => words f (S.length i)) (fun i => S.length i * shannon f) (shannon f)
    (fun i => mul_nonneg (Nat.cast_nonneg (S.length i)) (shannon_nonneg _))
    (fun i => by
      rw [width_word]
      exact mul_le_mul_of_nonneg_left (shannon_le_width _) (Nat.cast_nonneg (S.length i)))
    ((loss_words f).comp S.large) (S.slope _)
  exact ⟨P,h,e⟩

/-- Like `Refines`, first (P) refines
second (Q), up to moving a vanishing fraction of inputs. -/
def Nested (P Q : Cuts S X) : Prop :=
  ∃ σ : ∀ i, Equiv.Perm (Word X (S.length i)),
    (∀ i, Refines (P i).key ((Q i).key ∘ σ i)) ∧
    Tendsto (fun i => (unif (Word X (S.length i))).prob (fun x => σ i x ≠ x)) S.base (𝓝 0)

lemma nested_of_error {P Q : Cuts S X}
    (h : Tendsto (fun i => (P i).error (Q i).key) S.base (𝓝 0))
    (hsize : ∀ i, width (Q i).K ≤ width (P i).K) :
    Nested P Q := by
  choose σ hσ small using fun i => (P i).align_small (Q i) (hsize i)
  exact ⟨σ, hσ, squeeze_zero (fun _ => Law.prob_nonneg _ _) small h⟩

variable {P Q : Cuts S X} {f : X → A} {g : X → B}

lemma Code.error_cost (p : Code P f) :
    Tendsto (fun i => (P i).error (words f (S.length i)) * width (Word X (S.length i)) /
      S.length i) S.base (𝓝 0) := by
  simpa only [width_word, mul_div_assoc, zero_mul] using p.error.mul (S.slope (width X))

lemma compatible (p : Code P f) (q : Code Q g) (h : Refines f g) :
    ∃ D, Rate D (shannon f) ∧ Nested D P ∧ Nested D Q := by
  let z := fun i => Law.pair (P i).key (Q i).key
  let r := fun i => max (width (P i).K) (width (Q i).K)
  have hl : Tendsto (fun i => loss (z i) (r i) / S.length i) S.base (𝓝 0) := by
    have l := (p.error_cost.add q.error_cost).add
      (Filter.Tendsto.sub q.rate (S.slope (shannon g)))
    rw [add_zero, sub_self, add_zero] at l
    refine squeeze_zero (fun i => div_nonneg (loss_nonneg _ _) (Nat.cast_nonneg (S.length i))) ?_ l

    intro i
    rw [← shannon_words, ← sub_div, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right ((P i).loss_joint (Q i) (words_mono h (S.length i)))
      (Nat.cast_nonneg (S.length i))
  have hs := Tendsto.max p.rate q.rate
  simp_rw [max_div_div_right (Nat.cast_nonneg _), max_eq_left (shannon_mono h)] at hs
  obtain ⟨D,rate,err,size⟩ := compress_words z r (shannon f)
    (fun i => le_max_of_le_left (width_nonneg _))
    (fun i => max_le (P i).width_key_le (Q i).width_key_le)
    hl hs
  refine ⟨D,rate,?_,?_⟩
  · refine nested_of_error ?_ (fun i => le_trans (le_max_left ..) (size i))
    exact squeeze_zero (fun _ => Cut.error_nonneg _ _) (fun i => (D i).error_mono .fst) err
  · refine nested_of_error ?_ (fun i => le_trans (le_max_right ..) (size i))
    exact squeeze_zero (fun _ => Cut.error_nonneg _ _) (fun i => (D i).error_mono .snd) err

/-! ## Code operations -/

lemma Code.congr (p : Code P f) (h : Refines f g) (e : shannon f = shannon g) :
    Code P g :=
  ⟨e ▸ p.rate, squeeze_zero
    (fun _ => Cut.error_nonneg _ _) (fun i => (P i).error_mono (words_mono h (S.length i))) p.error⟩

lemma code_id (S : Scale ι) (X : Type) [Alphabet X] :
    Code (S := S) (fun _ => Cut.all _) (id : X → X) where
  rate := by
    unfold Rate
    simpa only [Cut.all, width_word, shannon_id] using S.slope (width X)
  error :=
    tendsto_const_nhds.congr fun _ => ((Cut.all _).error_zero .id).symm

lemma code_const (S : Scale ι) (X : Type) [Alphabet X] (a : A) :
    Code (S := S) (fun _ => Cut.none _) (fun _ : X => a) where
  rate := by
    unfold Rate
    simp only [Cut.none, width_subsingleton Unit, zero_div, shannon_const]
    exact tendsto_const_nhds
  error := by
    refine tendsto_const_nhds.congr fun _ => (Cut.error_zero _ ?_).symm
    exact Refines.const

def Cuts.pre (P : Cuts S X) (e : Y ≃ X) : Cuts S Y :=
  fun i => (P i).pre (wordCongr e (S.length i))

def Cuts.prod (P : Cuts S X) (R : Cuts S Y) : Cuts S (X × Y) :=
  fun i => ((P i).prod (R i)).pre (wordProd X Y (S.length i))

variable [Alphabet Y]

lemma Code.pre (p : Code P f) (e : Y ≃ X) :
    Code (P.pre e) (f ∘ e) where
  rate := by
    rw [Function.comp_def, shannon_equiv]
    exact p.rate
  error := p.error.congr fun i => ((P i).error_pre (wordCongr e (S.length i)) _).symm

lemma Code.prod (p : Code P f) {R : Cuts S Y} {b : Y → B} (q : Code R b) :
    Code (P.prod R) (Prod.map f b) where
  rate := by
    rw [shannon_prod]
    refine (Tendsto.add p.rate q.rate).congr fun i => ?_
    rw [← add_div, ← width_prod]
    rfl
  error := by
    have h := p.error.add q.error
    rw [add_zero] at h
    refine squeeze_zero (fun _ => Cut.error_nonneg _ _) ?_ h
    intro i
    let z := Prod.map (words f (S.length i)) (words b (S.length i))
    refine le_trans ?_ ((((P i).prod (R i)).error_pre (wordProd X Y (S.length i)) z).le.trans
      ((P i).error_prod ..))
    exact (P.prod R i).error_mono (fun _ _ e => congrArg (wordProd A B (S.length i)).symm e)

def Cuts.renamed (P : Cuts S X) (σ : ∀ i, Equiv.Perm (Word X (S.length i))) : Cuts S X :=
  fun i => (P i).pre (σ i).symm

lemma Code.renamed (p : Code P f) (σ : ∀ i, Equiv.Perm (Word X (S.length i)))
    (h : ∀ i, Refines (words f (S.length i)) (words f (S.length i) ∘ σ i)) :
    Code (P.renamed σ) f where
  rate := p.rate
  error := by
    refine squeeze_zero (fun _ => Cut.error_nonneg _ _) ?_ p.error
    intro i
    refine le_trans ?_ ((P i).error_pre (σ i).symm _).le
    refine Cut.error_mono _ (fun _ _ e => ?_)
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h i e

/-! ## Auxiliary: changes of cold coordinates -/

lemma fiberwise {C : Type} (e : (A × B) ≃ (A × C)) (h : ∀ x, (e x).1 = x.1) :
    ∃ f, e = Equiv.prodCongrRight f := by
  have h' (y) : (e.symm y).1 = y.1 := by rw [← h, e.apply_symm_apply]
  let f (a : A) : B ≃ C := {
    toFun b := (e (a,b)).2
    invFun c := (e.symm (a,c)).2
    left_inv b := by
      dsimp
      rw [show (a,(e (a,b)).2) = e (a,b) from Prod.ext (h (a,b)).symm rfl]
      simp
    right_inv c := by
      dsimp
      rw [show (a,(e.symm (a,c)).2) = e.symm (a,c) from Prod.ext (h' (a,c)).symm rfl]
      simp
  }
  exact ⟨f, Equiv.ext fun x => Prod.ext (h x) rfl⟩

lemma byKey_tail {C : Type} [Nonempty A] (e : (A × B) ≃ (A × C))
    (h : ∀ x, (e x).1 = x.1) :
    ∃ f d, e = (byKey f).trans ((Equiv.refl A).prodCongr d) := by
  obtain ⟨g,rfl⟩ := fiberwise e h
  let d := g Classical.ofNonempty
  refine ⟨fun a => (g a).trans d.symm, d, ?_⟩
  ext <;> simp

end OAI.NumberTheory.Transcendence.Schanuel.Compression

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Compression.Readout
section

/-!
# Readout assembly: heating coordinates of a cut

A cut is first made by packing, and then read using heat (GHZ). Exact
nested cuts give simultaneous product coordinates, so we can compute
distances without any error; and nesting up to a permutation of vanishing
support fraction suffices, since such a permutation acts trivially. For
readings of refined statistics, we use a third common cut to get nesting.
This implies uniqueness; equivariance and products follow from how the
cut codes transform.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel
namespace Compression
namespace Heat

open Filter Topology Presentation Circuit
open scoped Alphabet

variable {ι : Type} {w : ThermalScale ι}

def post (w : ThermalScale ι) (Y : ι → Type) [∀ i, Alphabet (Y i)] : ThermalReg w :=
  letI : ∀ i, Fintype (Y i) := fun _ => Fintype.ofFinite _
  letI : ∀ i, DecidableEq (Y i) := fun _ => Classical.typeDecidableEq _
  ThermalReg.mkOf w Y

lemma dyadic (w : ThermalScale ι) (Y : ι → Type) [∀ i, Alphabet (Y i)] :
    (post w Y).Dyadic := by
  intro i
  rw [← Nat.card_eq_fintype_card]
  exact Alphabet.card (X := Y i)

variable (B : Pattern w)

def scale : Scale ι where
  base := w.U
  length i := 2 ^ B.bits i
  large := (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).comp B.tendsto_bits

structure Calibration (X : ThermalReg w) (r : ℝ) : Prop where
  dyadic : X.Dyadic
  rate : X.HasRate (2 / (B.k ^ 2 * Real.log B.k) * r)

lemma cal_block (X : Type) [Alphabet X] : Calibration B (B.block X) (width X) :=
  ⟨B.dyadic_block _, B.hasRate_block _⟩

variable {B}

lemma Calibration.warm {X : ThermalReg w} {r : ℝ} (h : Calibration B X r) : X.Warm := h.rate.warm h.dyadic

lemma Calibration.tail {T K : ThermalReg w} {r k : ℝ} (t : Calibration B T r) (s : Calibration B K k)
    {Y : ι → Type} [∀ i, Alphabet (Y i)] (e : ∀ i, T i ≃ K i × Y i) :
    Calibration B (post w Y) (r - k) := by
  refine ⟨Heat.dyadic w Y, ?_⟩
  have h := t.rate.equiv (Y := (GateSystem.pair K (post w Y))) e
  rw [mul_sub]
  refine (Tendsto.sub h s.rate).congr fun i => ?_
  rw [show ((GateSystem.pair K (post w Y))).dim i = _ from Frame.dim_prod K.toFrame (post w Y).toFrame i,
    Real.log_mul (K.dim_pos i).ne' ((post w Y).dim_pos i).ne']
  ring

variable (E : ThermalSystem w)

def heat (B : Pattern w) (X : ThermalReg w) (b t : ℝ) : E X :=
  E.ghz X (B.k * b) (B.k * t)

variable {b l t l' t' : ℝ}

lemma heat_merge (B : Pattern w) {T X Y : ThermalReg w} (hx : X.Warm) (hy : Y.Warm)
    (e : ∀ i, X i × Y i ≃ T i) (ht : b ≤ t) :
    heat E B T b t = run (MatrixIso.perm e) ((Wiring.pack (heat E B X b t) (heat E B Y b t))) := by
  unfold heat
  rw [E.pack_ghz hx hy (B.kmul ht), E.run_ghz _ (hx.pair hy) (B.kmul ht)]

lemma dist_heat_sq {X : ThermalReg w} {r : ℝ} (c : Calibration B X r) (ht : b ≤ t) (ht' : b ≤ t') :
    dist (heat E B X b t) (heat E B X b t') ^ 2 * Real.log B.k =
      (t - t') ^ 2 * r := by
  unfold heat
  rw [E.dist_ghz_sq c.warm (B.kmul ht) (B.kmul ht'), c.rate.rate]
  have := B.pos
  have := B.log_pos
  field_simp
  ring

/-- A relabeling that preserves the hotter key is free; here with
heterogeneous tails. -/
lemma heat_change (B : Pattern w) {K Y Z : ThermalReg w} (hk : K.Warm) (hy : Y.Warm)
    (e : ∀ i, K i × Y i ≃ K i × Z i)
    (he : ∀ i p, (e i p).1 = p.1)
    (hl : b ≤ l) (ht : l ≤ t) :
    run (MatrixIso.perm e) ((Wiring.pack (heat E B K b t) (heat E B Y b l))) =
      (Wiring.pack (heat E B K b t) (heat E B Z b l)) := by
  choose f d split using fun i => byKey_tail (e i) (he i)
  have gate : (MatrixIso.perm e : (GateSystem.Gate (GateSystem.pair K Y) (GateSystem.pair K Z))) =
      ((GateSystem.seq ((MatrixIso.perm (fun i => byKey (f i)) : (GateSystem.Gate (GateSystem.pair K Y) (GateSystem.pair K Y))))
      (((GateSystem.par idG (MatrixIso.perm d))))) : (GateSystem.Gate (GateSystem.pair K Y) (GateSystem.pair K Z))) := by
    refine MatrixIso.PermTrace.finish (MatrixIso.PermTrace.leaf _ _ _) (MatrixIso.PermTrace.stepSeq
        (MatrixIso.PermTrace.leaf _ _ _) (MatrixIso.PermTrace.stepPar MatrixIso.perm_idG
        (MatrixIso.PermTrace.leaf _ _ _))) ?_
    intro i x
    exact DFunLike.congr_fun (split i) x
  unfold heat
  rw [gate, run_seq, E.ghz_ctrl _ (fun _ _ => rfl) hk hy le_rfl (B.kmul hl) (B.kmul ht),
    run_par, run_id, E.run_ghz _ hy (B.kmul hl)]

/-! ## Reading a cut -/

variable {X Y : Type} {p q : ℝ}

def Key (P : Cuts (scale B) X) : ThermalReg w :=
  post w fun i => (P i).K

def Tail (P : Cuts (scale B) X) : ThermalReg w :=
  post w fun i => (P i).C

variable [Alphabet X] [Alphabet Y] {P Q : Cuts (scale B) X}

def out (P : Cuts (scale B) X) (i : ι) : Key P i × Tail P i ≃ B.block X i :=
  (P i).chart.symm

omit [Alphabet X] in
lemma key_cal (r : Rate P p) : Calibration B (Key P) p := by
  refine ⟨dyadic w _, ?_⟩
  refine (B.law.mul r).congr fun i => ?_
  rw [Frame.dim, ← Nat.card_eq_fintype_card]
  change _ * (width (Key P i) / (↑(2 ^ B.bits i : ℕ) : ℝ)) = _ * width (Key P i)
  rw [Nat.cast_pow, Nat.cast_ofNat, mul_assoc, mul_div_cancel₀ _ (by positivity)]

lemma tail_cal (r : Rate P p) : Calibration B (Tail P) (width X - p) :=
  (cal_block B X).tail (key_cal r) (fun i => (P i).chart)

def sample (P : Cuts (scale B) X) (b l t : ℝ) : E (B.block X) :=
  run (MatrixIso.perm (out P)) ((Wiring.pack (heat E B (Key P) b t) (heat E B (Tail P) b l)))

lemma sample_diag (r : Rate P p) (ht : b ≤ t) :
    sample E P b t t = B.ghz E X b t :=
  (heat_merge E B (key_cal r).warm (tail_cal r).warm (out P) ht).symm

/-- Compute through any alternate chart that preserves the key. -/
lemma sample_via (r : Rate P p) {Z : ThermalReg w} (hz : Z.Warm)
    (e : ∀ i, Key P i × Z i ≃ B.block X i) (he : ∀ i a, (P i).key (e i a) = a.1)
    (hl : b ≤ l) (ht : l ≤ t) :
    sample E P b l t = run (MatrixIso.perm e) ((Wiring.pack (heat E B (Key P) b t) (heat E B Z b l))) := by
  let g (i) := (e i).trans (out P i).symm
  rw [sample, ← heat_change E B (key_cal r).warm hz (Z := Tail P) g he hl ht, ← run_seq]
  apply congrArg (fun gate => run gate _)
  refine MatrixIso.PermTrace.finish (MatrixIso.PermTrace.stepSeq (MatrixIso.PermTrace.leaf _ _ _)
      (MatrixIso.PermTrace.leaf _ _ _)) (MatrixIso.PermTrace.leaf _ _ _) ?_
  intro i a
  exact (out P i).apply_symm_apply (e i a)

lemma sample_run (P : Cuts (scale B) X) (e : ∀ i, B.block X i ≃ B.block Y i)
    (b l t : ℝ) :
    run (MatrixIso.perm e) (sample E P b l t) =
      sample E (fun i => (P i).pre (e i).symm) b l t := by
  rw [sample, ← run_seq, MatrixIso.perm_seq, sample]
  rfl

lemma sample_prod {R : Cuts (scale B) Y}
    (r : Rate P p) (s : Rate R q) (hl : b ≤ l) (ht : l ≤ t) :
    sample E (P.prod R) b l t = run (B.zip X Y) ((Wiring.pack (sample E P b l t) (sample E R b l t))) := by
  -- The label types agree definitionally (posts need not).
  let k (i) : Key P i × Key R i ≃ Key (P.prod R) i := Equiv.refl _
  let c (i) : Tail P i × Tail R i ≃ Tail (P.prod R) i := Equiv.refl _
  unfold sample
  rw [heat_merge E B (key_cal r).warm (key_cal s).warm (T := Key (P.prod R)) k (hl.trans ht),
    heat_merge E B (tail_cal r).warm (tail_cal s).warm (T := Tail (P.prod R)) c hl]
  change _ = _
  refine Checks.finished_state _ _ _ _ _ _ _ (Checks.ev_compile _ (Checks.ev_par rfl rfl))
      (Checks.ev_compile _ (Checks.ev_par rfl rfl)) ?_ (Checks.ev_seq (Checks.ev_seq (run_assoc _ _ _)
      (Checks.ev_par (run_id _) (Checks.ev_seq (Checks.ev_inv (run_assoc _ _ _)) (Checks.ev_seq (Checks.ev_par
      (run_swap _ _) (run_id _)) (run_assoc _ _ _))))) (Checks.ev_inv (run_assoc _ _ _)))
  refine MatrixIso.PermTrace.finish (MatrixIso.PermTrace.stepSeq (MatrixIso.PermTrace.stepPar
      (MatrixIso.PermTrace.leaf _ _ _) (MatrixIso.PermTrace.leaf _ _ _)) (MatrixIso.PermTrace.leaf _ _ _))
      (MatrixIso.PermTrace.stepSeq (MatrixIso.PermTrace.stepSeq (MatrixIso.PermTrace.stepSeq
      MatrixIso.perm_assocG (MatrixIso.PermTrace.stepPar MatrixIso.perm_idG (MatrixIso.PermTrace.stepSeq
      (MatrixIso.PermTrace.stepInv MatrixIso.perm_assocG) (MatrixIso.PermTrace.stepSeq
      (MatrixIso.PermTrace.stepPar MatrixIso.perm_swapG MatrixIso.perm_idG) MatrixIso.perm_assocG))))
      (MatrixIso.PermTrace.stepInv MatrixIso.perm_assocG)) (MatrixIso.PermTrace.stepSeq
      (MatrixIso.PermTrace.stepPar (MatrixIso.PermTrace.leaf _ _ _) (MatrixIso.PermTrace.leaf _ _ _))
      (MatrixIso.PermTrace.leaf _ _ _))) ?_
  intros
  rfl

/-! ## Nested cuts -/

lemma dist_sample_exact (r : Rate P p) (s : Rate Q q)
    (h : ∀ i, Refines (P i).key (Q i).key)
    (hl : b ≤ l) (ht : l ≤ t) (hl' : b ≤ l') (ht' : l' ≤ t') :
    dist (sample E P b l t) (sample E Q b l' t') ^ 2 * Real.log B.k =
      (t - t') ^ 2 * q + (t - l') ^ 2 * (p - q) + (l - l') ^ 2 * (width X - p) := by
  choose D split alpha relates using fun i => (P i).split (Q i) (h i)
  let M := post w D
  have cm : Calibration B M (p - q) := (key_cal r).tail (key_cal s) split
  -- Shared chart, three registers:
  -- Q-key / rest of P-key / rest of P.
  let e (i) : Key Q i × (M i × Tail P i) ≃ B.block X i :=
    (Equiv.prodAssoc ..).symm.trans (((split i).symm.prodCongr (Equiv.refl _)).trans (out P i))
  have he (i) (a) : (Q i).key (e i a) = a.1 := by
    rw [← relates i (e i a)]
    exact congrArg Prod.fst ((congrArg (split i)
      ((P i).key_join ((split i).symm (a.1, a.2.1)) a.2.2)).trans
        ((split i).apply_symm_apply _))

  let gate : (GateSystem.Gate (GateSystem.pair (Key Q) (((GateSystem.pair M (Tail P))))) (B.block X)) := MatrixIso.perm e
  have fst : sample E P b l t = run gate
      ((Wiring.pack (heat E B (Key Q) b t) (((Wiring.pack (heat E B M b t) (heat E B (Tail P) b l)))))) := by
    unfold gate
    rw [sample, heat_merge E B (key_cal s).warm cm.warm
      (T := Key P) (fun i => (split i).symm) (hl.trans ht)]
    refine Checks.finished_state _ _ _ _ _ _ _ (Checks.ev_compile _ (Checks.ev_par rfl (run_id _))) rfl ?_ (run_assoc _ _ _)
    refine MatrixIso.PermTrace.finish (MatrixIso.PermTrace.stepSeq (MatrixIso.PermTrace.stepPar
        (MatrixIso.PermTrace.leaf _ _ _) MatrixIso.perm_idG) (MatrixIso.PermTrace.leaf _ _ _))
        (MatrixIso.PermTrace.stepSeq MatrixIso.perm_assocG (MatrixIso.PermTrace.leaf _ _ _)) ?_
    intros
    rfl
  have snd : sample E Q b l' t' = run gate
      ((Wiring.pack (heat E B (Key Q) b t') (((Wiring.pack (heat E B M b l') (heat E B (Tail P) b l')))))) := by
    unfold heat
    rw [E.pack_ghz cm.warm (tail_cal r).warm (B.kmul hl')]
    exact sample_via E s (cm.warm.pair (tail_cal r).warm) e he hl' ht'
  rw [fst, snd, dist_run, sq_pack, sq_pack, add_mul, add_mul,
      dist_heat_sq E (key_cal s) (hl.trans ht) (hl'.trans ht'),
      dist_heat_sq E cm (hl.trans ht) hl', dist_heat_sq E (tail_cal r) hl hl', add_assoc]

lemma dist_sample (r : Rate P p) (s : Rate Q q) (h : Nested P Q)
    (hl : b ≤ l) (ht : l ≤ t) (hl' : b ≤ l') (ht' : l' ≤ t') :
    dist (sample E P b l t) (sample E Q b l' t') ^ 2 * Real.log B.k =
      (t - t') ^ 2 * q + (t - l') ^ 2 * (p - q) + (l - l') ^ 2 * (width X - p) := by
  obtain ⟨σ, refines, small⟩ := h
  let e (i) : B.block X i ≃ B.block X i := σ i
  let Q' : Cuts (scale B) X := fun i => (Q i).pre (e i)
  have cheap (x : E (B.block X)) : run (MatrixIso.perm e) x = x := by
    refine E.perm_small e ?_ x
    refine small.congr fun i => ?_
    rw [prob_unif, Frame.dim, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    rfl
  have cheap' (x : E (B.block X)) : run (MatrixIso.perm (fun i => (e i).symm)) x = x := by
    calc
      _ = run (invG (MatrixIso.perm e)) (run (MatrixIso.perm e) x) := by rw [cheap, MatrixIso.perm_invG]
      _ = x := run_inv ..
  have same : sample E Q b l' t' = sample E Q' b l' t' :=
    (cheap' _).symm.trans (sample_run E Q _ ..)
  rw [same]
  exact dist_sample_exact E r s refines hl ht hl' ht'

lemma sample_eq (r : Rate P p) (s : Rate Q p) (h : Nested P Q)
    (hl : b ≤ l) (ht : l ≤ t) :
    sample E P b l t = sample E Q b l t := by
  simpa [B.log_pos.ne'] using dist_sample E r s h hl ht hl ht

variable {A C : Type} {f : X → A} {g : X → C}

lemma dist_code (u : Code P f) (v : Code Q g) (h : Refines f g)
    (hl : b ≤ l) (ht : l ≤ t) (hl' : b ≤ l') (ht' : l' ≤ t') :
    dist (sample E P b l t) (sample E Q b l' t') ^ 2 * Real.log B.k =
      (t - t') ^ 2 * shannon g + (t - l') ^ 2 * (shannon f - shannon g) +
      (l - l') ^ 2 * (width X - shannon f) := by
  obtain ⟨D, r, s, k⟩ := compatible u v h
  rw [← sample_eq E r u.rate s hl ht]
  exact dist_sample E r v.rate k hl ht hl' ht'

/-! ## Canonical reading -/

def book (B : Pattern w) (f : X → A) : Cuts (scale B) X :=
  (exists_code (scale B) f).choose

lemma code_book (B : Pattern w) (f : X → A) : Code (book B f) f :=
  (exists_code (scale B) f).choose_spec

lemma canonical (u : Code P f) (hl : b ≤ l) (ht : l ≤ t) :
    sample E P b l t = sample E (book B f) b l t := by
  simpa [B.log_pos.ne'] using dist_code E u (code_book B f) (.refl f) hl ht hl ht

def readout (B : Pattern w) : Readout E B where
  read f := sample E (book B f)
  dist_read_read_sq h := dist_code E (code_book B _) (code_book B _) h
  read_diag f := sample_diag E (code_book B f).rate
  read_pair f g := fun hl ht =>
    (canonical E ((code_book B f).prod (code_book B g)) hl ht).symm.trans
      (sample_prod E (code_book B f).rate (code_book B g).rate hl ht)
  run_read e f := fun hl ht =>
    (sample_run E (book B f) (B.embedEquiv e) ..).trans
      (canonical E ((code_book B f).pre e.symm) hl ht)
  invariant f e he := fun hl ht =>
    (sample_run E (book B f) e ..).trans
      (canonical E ((code_book B f).renamed e (fun i x y h =>
        funext (he i x y (congrFun h)))) hl ht)

end Heat
end Compression

theorem ReadoutLaw.of_estimates : ReadoutLaw :=
  fun E B => ⟨Compression.Heat.readout E B⟩

end OAI.NumberTheory.Transcendence.Schanuel

end
end
