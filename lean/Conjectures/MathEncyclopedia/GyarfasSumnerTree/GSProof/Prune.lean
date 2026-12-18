import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.MaxChain
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Vertex

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS.Overlap
open Records SimpleGraph
open scoped Classical
noncomputable section
variable {g : Graph} {r d h n K B : ℕ} {p : Blocks g r}
    {i : Fin r} {T : Finset g.V} {Z : Finset p.B}

theorem prune {J : Type} [Fintype J] {m : ℕ} {S : J × Fin m → Set p.B}
    (a : Selected p (h+2) n K B d i T Z S)
    (room : Fintype.card J * (Fintype.card J * (d*B)) < m) :
    ∃ f : J → Fin m, ∀ j k, j ≠ k → ∀ x, a.block (j,f j) ∉ p.support (a.row x (k,f k)) := by
  let victims := fun (k : J) (v : J × Fin m) (x : Fin d) =>
    Finset.univ.filter fun t => a.block v ∈ p.support (a.row x (k,t))
  let targets := fun k v => Finset.univ.biUnion (victims k v)
  let bad := fun (k : J) (f : J → Fin m) =>
    (Finset.univ.erase k).biUnion (fun j => targets k (j,f j))
  have cost (k v x) : (victims k v x).card ≤ B := by
    refine (Finset.card_le_card_of_injOn (fun t => (k,t)) ?_ ?_).trans (a.few v x)
    · exact fun _ ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ht).2⟩
    · exact fun _ _ _ _ e => (Prod.mk.inj e).2
  have total (k v) : (targets k v).card ≤ d*B := by
    simpa only [Finset.card_univ,Fintype.card_fin] using
      Finset.card_biUnion_le_card_mul Finset.univ (victims k v) B (fun x _ => cost k v x)
  have stable (k : J) (f : J → Fin m) (v : Fin m) : bad k (Function.update f k v) = bad k f := by
    unfold bad
    apply Finset.biUnion_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have few (k f) : (bad k f).card ≤ Fintype.card J * (d*B) :=
    (Finset.card_biUnion_le_card_mul _ _ _ (fun _ _ => total _ _)).trans
      (Nat.mul_le_mul_right _ (Finset.card_le_univ _))
  obtain ⟨f,hf⟩ := sample (fun _ : J => Fin m) bad stable few (fun _ => by simpa using room)
  refine ⟨f,?_⟩
  intro j k ne x e
  exact hf k (Finset.mem_biUnion.mpr ⟨j,Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩,
    Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩⟩)
end
end GS.Overlap
