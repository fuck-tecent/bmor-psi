import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Limit

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS.Batch
open SimpleGraph Limit

structure Ctx where
  g : ℕ → Graph
  R : ∀ n, (g n).V → (g n).V → Prop
  sub : ∀ n x y, R n x y → (g n).G.Adj x y

abbrev Rows (c : Ctx) := O18Rows c.g
abbrev Rich (c : Ctx) (Y : Rows c) := O18Rich (g := c.g) Y
variable (c : Ctx)

def Valid (m : ℕ) (A : ℕ → Rows c) (b : ℕ → ℕ) (Y : Rows c) :=
  ∀ i, i < m → ∀ n x, (x ∈ Y n ∨ ∃ j, i < j ∧ j < m ∧ x ∈ A j n) →
    x ∉ A i n ∧ 1 ≤ {y | y ∈ A i n ∧ c.R n x y}.ncard ∧
      {y | y ∈ A i n ∧ c.R n x y}.ncard ≤ b i

noncomputable def pick (S : Rows c) (n : ℕ) (x : (c.g n).V) : (c.g n).V := by
  classical
  exact if h : ∃ y ∈ S n, c.R n x y then h.choose else x

noncomputable def eval (A : ℕ → Rows c) (n : ℕ) : List ℕ → (c.g n).V → (c.g n).V
  | [], x => x
  | i::P, x => pick c (A i) n (eval A n P x)

 
def Force (h m : ℕ) (A : ℕ → Rows c) (Y : Rows c) :=
  ∀ (i : ℕ → ℕ) (P : ℕ → List ℕ),
    (∀ l, l < h → i l < i (l+1)) →
    (∀ l, l ≤ h → Fits (i l :: P l) m) →
    (∀ n, ∀ x ∈ Y n, ∀ l r, l < r → r ≤ h →
      (c.R n (eval c A n (i r :: P r) x) (eval c A n (i l :: P l) x) ↔ r = l+1)) →
    ∃ l, l < h ∧ ∀ j, i l < j → j < i (l+1) → ∀ W, Fits (j::W) m →
      ∀ n, ∀ x ∈ Y n, ∀ y ∈ Y n,
        c.R n (eval c A n (j::W) x) (eval c A n (i l :: P l) x) →
        eval c A n (j :: i (l+1) :: P (l+1)) x = eval c A n (j::W) y →
        eval c A n (j::W) x = eval c A n (j::W) y

def Unique (m : ℕ) (A : ℕ → Rows c) (Y : Rows c) :=
  ∀ i j P Q, i < j → Fits (i::P) m → Fits (j::Q) m → ∀ n, ∀ x ∈ Y n, ∀ y ∈ Y n,
    c.R n (eval c A n (j::Q) x) (eval c A n (i::P) x) →
    c.R n (eval c A n (j::Q) y) (eval c A n (i::P) y) →
    eval c A n (j::Q) x = eval c A n (j::Q) y →
    eval c A n (i::P) x = eval c A n (i::P) y

def Stable (m : ℕ) (A : ℕ → Rows c) (Y : Rows c) :=
  ∀ P Q, Fits P m → Fits Q m → ∀ n, ∀ x ∈ Y n, ∀ n', ∀ y ∈ Y n',
    (c.R n (eval c A n P x) (eval c A n Q x) ↔ c.R n' (eval c A n' P y) (eval c A n' Q y))

def Partition (h : ℕ) := ∀ m A b Y, Valid c m A b Y → Rich c Y → Unique c m A Y → Stable c m A Y →
  ∃ Z ≤ Y, Rich c Z ∧ Force c h m A Z


variable {c} {m n : ℕ} {A : ℕ → Rows c} {Y : Rows c} {b : ℕ → ℕ}

theorem lands (valid : Valid c m A b Y) {i : ℕ} {P : List ℕ}
    (fit : Fits (i::P) m) {x : (c.g n).V} (hx : x ∈ Y n) :
    eval c A n (i::P) x ∈ A i n ∧ c.R n (eval c A n P x) (eval c A n (i::P) x) := by
  classical
  induction P generalizing i with
  | nil =>
    have h := (valid i (fit.2 i List.mem_cons_self) n x (Or.inl hx)).2.1
    obtain ⟨y,hy⟩ := (Set.ncard_pos (Set.toFinite _)).mp h
    have ex : ∃ z ∈ A i n, c.R n x z := ⟨y,hy⟩
    change pick c (A i) n x ∈ A i n ∧ c.R n x (pick c (A i) n x)
    rw [pick,dite_eq_left ex]
    exact ex.choose_spec
  | cons j Q ih =>
    have ij := (List.pairwise_cons.mp fit.1).1 j List.mem_cons_self
    have fit' : Fits (j::Q) m :=
      ⟨(List.pairwise_cons.mp fit.1).2,fun t ht => fit.2 t (List.mem_cons_of_mem i ht)⟩
    have h := (valid i (fit.2 i List.mem_cons_self) n _
      (Or.inr ⟨j,ij,fit'.2 _ List.mem_cons_self,(ih fit').1⟩)).2.1
    obtain ⟨y,hy⟩ := (Set.ncard_pos (Set.toFinite _)).mp h
    have ex : ∃ z ∈ A i n, c.R n (eval c A n (j::Q) x) z := ⟨y,hy⟩
    rw [eval,pick,dite_eq_left ex]
    exact ex.choose_spec

abbrev Word (m : ℕ) := {P : List ℕ // Fits P m}

instance wordFinite (m : ℕ) : Finite (Word m) := by
  let map := fun P : Word m => (⟨P.val.toFinset,show P.val.toFinset ⊆ Finset.range m from
    fun _ hx => Finset.mem_range.mpr (P.property.2 _ (List.mem_toFinset.mp hx))⟩ :
      {S : Finset ℕ // S ⊆ Finset.range m})
  have : Finite {S : Finset ℕ // S ⊆ Finset.range m} := by
    exact Finite.of_injective (fun (S : {S : Finset ℕ // S ⊆ Finset.range m}) =>
      (⟨S.val, Finset.mem_powerset.mpr S.property⟩ : (Finset.range m).powerset)) (fun _ _ e => Subtype.ext (Subtype.mk.inj e))
  apply Finite.of_injective map
  intro x y e
  have eq : x.val.toFinset = y.val.toFinset := congrArg Subtype.val e
  apply Subtype.ext
  exact List.SortedLT.eq_of_mem_iff (List.sortedLT_iff_pairwise.mpr x.property.1)
    (List.sortedLT_iff_pairwise.mpr y.property.1)
    (fun _ => by rw [← List.mem_toFinset,eq,List.mem_toFinset])


def ordinary (g : ℕ → Graph) : Ctx :=
  ⟨g,fun n => (g n).G.Adj,fun _ _ _ => id⟩

def arrow {W : Type} {T : SimpleGraph W} {k : ℕ} (e : Bool) (f : ℕ → Frame T k) : Ctx :=
  ⟨A18Base f,fun n => (f n).dir e,fun n _ _ r => ((f n).adj_iff_dir e _ _).mpr (Or.inl r)⟩

structure Tower (c : Ctx) (h : ℕ) where
  X : ℕ → Rows c
  A : ℕ → Rows c
  b : ℕ → ℕ
  nesting : Antitone X
  inside : ∀ i, A i ≤ X i
  valid : ∀ m, Valid c m A b (X m)
  stable : ∀ m, Stable c m A (X m)
  force : ∀ m, Force c h m A (X m)
  r : ℕ → ℕ
  x : ∀ m, (c.g (r m)).V
  mem : ∀ m, x m ∈ X m (r m)

variable {h : ℕ} (t : Tower c h)

noncomputable abbrev Tower.v (m : ℕ) (P : List ℕ) := eval c t.A (t.r m) P (t.x m)

def Tower.FinalForce :=
  ∀ (i : ℕ → ℕ) (P : ℕ → List ℕ) (W : ℕ → ℕ → List ℕ),
    (∀ l, l < h → i l < i (l+1)) →
    (∀ l, O18Inc (i l :: P l)) → (∀ l j, O18Inc (j :: W l j)) →
    (∃ N, ∀ n ≥ N, ∀ l m, l < m → m ≤ h →
      (c.R (t.r n) (t.v n (i m :: P m)) (t.v n (i l :: P l)) ↔ m = l+1)) →
    ∃ l, l < h ∧ ∀ j, i l < j → j < i (l+1) →
      (∃ N, ∀ n ≥ N, c.R (t.r n) (t.v n (j :: W l j)) (t.v n (i l :: P l))) →
      ∃ m, ∀ e, m ≤ e → ∀ n, e < n →
        t.v n (j :: i (l+1) :: P (l+1)) = t.v n ((j :: W l j) ++ [e]) →
        t.v n (j :: W l j) = t.v n ((j :: W l j) ++ [e])

theorem eval_append (A : ℕ → Rows c) (n : ℕ) (P : List ℕ) (e : ℕ) (x : (c.g n).V) :
    eval c A n (P ++ [e]) x = eval c A n P (pick c (A e) n x) := by
  induction P with
  | nil => rfl
  | cons i P ih => simp only [List.cons_append,eval,ih]

end GS.Batch
