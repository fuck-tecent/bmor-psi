import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.GS

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS.Expanded
open SimpleGraph

 


def Statement : Prop :=
    ∀ (W : Type) [Finite W] (T : SimpleGraph W), T.Connected → T.IsAcyclic →
      ∀ k : ℕ, 0 < k → ∃ c : ℕ, ∀ (V : Type) [Finite V] (G : SimpleGraph V),
        (∀ S : Finset V, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) → S.card ≤ k) →
        (¬ ∃ f : W → V, Function.Injective f ∧
          ∀ x y : W, (T.Adj x y ↔ G.Adj (f x) (f y))) →
        ∃ color : V → Fin c, ∀ x y, G.Adj x y → color x ≠ color y

 

theorem paper_iff : GS.Paper ↔ Statement := by
  constructor
  · intro hp W _ T conn ac k hk
    obtain ⟨c,hc⟩ := hp T ⟨conn,ac⟩ k hk
    refine ⟨c,?_⟩
    intro V _ G clique forb
    have bound : G.cliqueNum ≤ k := by
      obtain ⟨S,hS⟩ := G.exists_isNClique_cliqueNum
      exact hS.card_eq ▸ clique S (fun x hx y hy ne => hS.isClique hx hy ne)
    have avoids : ¬ Nonempty (T ↪g G) := by
      rintro ⟨f⟩
      exact forb ⟨f, f.injective, fun _ _ => f.map_rel_iff.symm⟩
    obtain ⟨color⟩ := hc G bound avoids
    exact ⟨color, fun _ _ e => color.valid e⟩
  · intro h W _ T tree k hk
    obtain ⟨c,hc⟩ := h W T tree.connected tree.isAcyclic k hk
    refine ⟨c,?_⟩
    intro V _ G clique forb
    have bound (S : Finset V) (p : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) : S.card ≤ k := by
      have hS : G.IsClique (↑S) := fun {x} hx {y} hy e => p x hx y hy e
      exact (IsClique.card_le_cliqueNum (tc := hS)).trans clique
    have avoids : ¬ ∃ f : W → V, Function.Injective f ∧
          ∀ x y : W, (T.Adj x y ↔ G.Adj (f x) (f y)) := by
      rintro ⟨f,inj,edge⟩
      exact forb ⟨⟨⟨f,inj⟩,fun {x y} => (edge x y).symm⟩⟩
    obtain ⟨color,valid⟩ := hc V G bound avoids
    exact ⟨Coloring.mk color (fun {x y} => valid x y)⟩

end GS.Expanded
