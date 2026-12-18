import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Unwanted
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.AlphabetTree

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS
open SimpleGraph

variable {W : Type} {T : SimpleGraph W} {k d h : ℕ}

 

def A18Realization (T : SimpleGraph W) (a : O18Alphabet (k+1) h) : Prop :=
  ∀ N : ℕ, ∃ (f : Frame T k) (e : Bool) (g : List ℕ → f.g.V),
    (∀ P Q, O18Inc P → O18Inc Q → (∀ i ∈ P, i < N) → (∀ i ∈ Q, i < N) →
      (g P = g Q ↔ a.v P = a.v Q)) ∧
    ∀ i U Q, O18Inc (i::U) → O18Inc (i::Q) →
      (∀ j ∈ i::U, j < N) → (∀ j ∈ Q, j < N) →
      (f.dir e (g Q) (g (i::U)) ↔ a.G.Adj (a.v Q) (a.v (i::U)))

theorem A18Realization.restrict {a : O18Alphabet (k+1) h} (real : A18Realization T a)
    {σ : ℕ → ℕ} (mono : StrictMono σ) : A18Realization T (Unwanted.restrict a mono) := by
  intro N
  obtain ⟨f,e,g,eq,dir⟩ := real (σ N)
  have lower (P : List ℕ) (lo : ∀ i ∈ P, i < N) : ∀ i ∈ P.map σ, i < σ N := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact mono (lo _ hj)
  refine ⟨f,e,fun P => g (P.map σ),?_,?_⟩
  · exact fun P Q ip iq lp lq =>
      eq _ _ (o18IncMap ip mono) (o18IncMap iq mono) (lower P lp) (lower Q lq)
  · exact fun i U Q iu iq lu lq =>
      dir (σ i) (U.map σ) (Q.map σ) (o18IncMap iu mono) (o18IncMap iq mono)
        (lower _ lu) (lower _ lq)

def O18Realization (T : SimpleGraph W) (a : O18Alphabet k h) : Prop :=
  ∀ N : ℕ, ∃ (g : Graph) (v : List ℕ → g.V), (¬ T ⊴ g.G) ∧
    (∀ P Q, O18Inc P → O18Inc Q → (∀ i ∈ P, i < N) → (∀ i ∈ Q, i < N) →
      (v P = v Q ↔ a.v P = a.v Q)) ∧
    ∀ i U Q, O18Inc (i::U) → O18Inc (i::Q) →
      (∀ j ∈ i::U, j < N) → (∀ j ∈ Q, j < N) →
      (g.G.Adj (v Q) (v (i::U)) ↔ a.G.Adj (a.v Q) (a.v (i::U)))

theorem O18Realization.restrict {a : O18Alphabet k h} (real : O18Realization T a)
    {σ : ℕ → ℕ} (mono : StrictMono σ) : O18Realization T (Unwanted.restrict a mono) := by
  intro N
  obtain ⟨g,v,free,eq,dir⟩ := real (σ N)
  have lower (P : List ℕ) (lo : ∀ i ∈ P, i < N) : ∀ i ∈ P.map σ, i < σ N := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact mono (lo _ hj)
  refine ⟨g,fun P => v (P.map σ),free,?_,?_⟩
  · exact fun P Q ip iq lp lq =>
      eq _ _ (o18IncMap ip mono) (o18IncMap iq mono) (lower P lp) (lower Q lq)
  · exact fun i U Q iu iq lu lq =>
      dir (σ i) (U.map σ) (Q.map σ) (o18IncMap iu mono) (o18IncMap iq mono)
        (lower _ lu) (lower _ lq)

def O18Realized (T : SimpleGraph W) (k : ℕ) : Prop :=
  ∀ g : ℕ → Graph, (∀ n, ¬ T ⊴ (g n).G) → (∀ n, (g n).G.cliqueNum ≤ k) →
    O18Play g → ∃ (d h : ℕ) (a : O18Alphabet k h), T ⊴ Full d h ∧ O18Realization T a

def A18Realized (T : SimpleGraph W) (k : ℕ) : Prop :=
  ∀ (e : Bool) (f : ℕ → Frame T k) (X : A18Rows f),
    (∀ i, i < χ (f i).H (X i)) → A18Play (f := f) e X →
      ∃ (d h : ℕ) (a : O18Alphabet (k+1) h), T ⊴ Full d h ∧ A18Realization T a


theorem o18StageRealized (stage : O18Realized T k) : O18RamseyStage T k := by
  intro g free clique play
  obtain ⟨d,h,a,sub,r⟩ := stage g free clique play
  exact ⟨h,Unwanted.ramsey a (fun _ mono => o18RealTree sub _ (r.restrict mono))⟩

theorem ordinaryRealized (stage : O18Realized T k) : Ordinary18 T k :=
  ordinary18FromRamsey (o18StageRealized stage)

theorem arrowRealized (stage : A18Realized T k) : Arrow18 T k := by
  intro e f X large
  change A18Goal (f := f) e X
  by_contra bad
  obtain ⟨d,h,a,sub,r⟩ := stage e f X large (a18Tower large bad)
  obtain ⟨_,⟨edge⟩⟩ := Unwanted.ramsey a (fun _ mono => a18Tree sub _ (r.restrict mono))
  obtain ⟨words⟩ := o18Reduce edge
  exact o18Impossible words

end GS
