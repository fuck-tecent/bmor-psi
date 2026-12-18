import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Forest
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Batch

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS.Batch
open SimpleGraph

 
def Reject (c : Ctx) (h : ℕ) :=
  ∀ b, ∃ M, ∀ n (R : (c.g n).V → (c.g n).V → Prop) (S : ℕ → Set (c.g n).V),
    Forest R (c.R n) S b h → ∀ x ∈ S 0, ¬ O18Marked R M h x

variable {W : Type} {T : SimpleGraph W} {k d h : ℕ}

theorem o18Reject (sub : T ⊴ Full d h) (g : ℕ → Graph)
    (free : ∀ n, ¬ T ⊴ (g n).G) (clique : ∀ n, (g n).G.cliqueNum ≤ k) :
    Reject (ordinary g) h := by
  intro b
  obtain ⟨m,hm⟩ := o18Forest sub k b
  exact ⟨m,fun n R S => hm (g n).G R S ((clique_iff _ _).mp (clique n)) (free n)⟩

theorem a18Reject (sub : T ⊴ Full d h) (e : Bool) (f : ℕ → Frame T k) :
    Reject (arrow e f) h := by
  intro b
  obtain ⟨m,hm⟩ := a18Forest sub k b
  exact ⟨m,fun n R S => hm (f n) e R S⟩

end GS.Batch
