import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Convert
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Play
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Forced
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Covered
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Claim
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Mark

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS
open SimpleGraph

variable {W : Type} [Finite W] {T : SimpleGraph W}

 
theorem ordinary18 (ht : T.IsTree) (k : ℕ) : Ordinary18 T k := by
  classical
  let := Fintype.ofFinite W
  have sub := universal ht (Fintype.equivFin W).toEmbedding
  apply ordinaryRealized
  intro g free clique play
  obtain ⟨t,s⟩ := Batch.ordPlay g play (Batch.partition (Batch.o18Reject sub g free clique))
  obtain ⟨a,ha⟩ := Batch.ordLimit g free clique t s
  exact ⟨_,_,a,sub,ha⟩

 
theorem ordered18 (ht : T.IsTree) (k : ℕ) : Arrow18 T k := by
  classical
  let := Fintype.ofFinite W
  have sub := universal ht (Fintype.equivFin W).toEmbedding
  apply arrowRealized
  intro e f X _ play
  obtain ⟨t,s⟩ := Batch.arrPlay e f X play (Batch.partition (Batch.a18Reject sub e f))
  obtain ⟨a,ha⟩ := Batch.arrLimit e f t s
  exact ⟨_,_,a,sub,ha⟩

theorem theorem17 (ht : T.IsTree) : Ordered17 T :=
  ordered17 (fun k _ => ordered18 ht k) (fun k _ => profiles ht k)

theorem listBound (ht : T.IsTree) : ListBound T := lemma3 ht (theorem17 ht)

theorem lemma6 (ht : T.IsTree) (k a : ℕ) (s : Shadow.RecordSystem T a)
    (clique : ∀ i, (s.g i).G.cliqueNum ≤ k) : Shadow.Conclusion s :=
  Shadow.lemma6 ht s k clique Sampling.epsilonNet

theorem theorem9 (ht : T.IsTree) (a : ℕ) : BipartiteLists T a :=
  Mark.theorem9 ht a

theorem vertexSuccessor {k F β h} (ht : T.IsTree) (a : Normal T k F β)
    (c : Cover F h) : Vertex F (h+1) :=
  Layer.vertexStep a (Layer.fromClaim7 a (lemma6 ht k) (Layer.claim7 a (listBound ht))) c
end GS
