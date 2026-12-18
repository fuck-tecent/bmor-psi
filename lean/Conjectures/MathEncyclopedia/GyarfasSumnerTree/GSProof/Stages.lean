import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Batch
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Model

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS.Batch
open SimpleGraph Limit
variable {c : Ctx} {m n h : ℕ} {A : ℕ → Rows c} {Y : Rows c} {b : ℕ → ℕ}

noncomputable def rank (c : Ctx) (n : ℕ) : (c.g n).V → ℕ :=
  letI := Fintype.ofFinite (c.g n).V
  fun x => ((Fintype.equivFin _ ) x).val

theorem rank_injective (c : Ctx) (n : ℕ) : Function.Injective (rank c n) := by
  let := Fintype.ofFinite (c.g n).V
  exact fun _ _ e => (Fintype.equivFin _).injective (Fin.ext e)

def Ordered (c : Ctx) (m : ℕ) (A : ℕ → Rows c) (Y : Rows c) : Prop :=
  ∀ P Q, Fits P m → Fits Q m → ∀ n, ∀ x ∈ Y n, ∀ n', ∀ y ∈ Y n',
    (rank c n (eval c A n P x) < rank c n (eval c A n Q x) ↔
      rank c n' (eval c A n' P y) < rank c n' (eval c A n' Q y))

def Tower.Sorted (t : Tower c h) := ∀ m, Ordered c m t.A (t.X m)

end GS.Batch
