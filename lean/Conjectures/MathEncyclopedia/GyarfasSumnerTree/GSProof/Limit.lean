import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Ordered

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS
open SimpleGraph
namespace Limit

def Fits (P : List ℕ) (n : ℕ) := O18Inc P ∧ ∀ i ∈ P, i < n

structure Table (k h : ℕ) where
  g : ℕ → Graph
  val : ∀ n, List ℕ → (g n).V
  rank : ∀ n, (g n).V → ℕ
  mono : ∀ n, Function.Injective (rank n)
  clique : ∀ n, (g n).G.CliqueFree (k+1)
  b : ℕ → ℕ
  cap : ∀ n i Q, Fits (i::Q) n →
    ∀ S : Finset (g n).V, (∀ x ∈ S, ∃ U, Fits (i::U) n ∧ val n (i::U) = x) →
      (∀ x ∈ S, (g n).G.Adj (val n Q) x) → S.card ≤ b i
  sep : ∀ n i j P Q, Fits (i::P) n → Fits (j::Q) n → val n (i::P) = val n (j::Q) → i = j
  arrow : ∀ n i P, Fits (i::P) n → (g n).G.Adj (val n P) (val n (i::P))
  pre : ∀ n i P Q, Fits (i::P) n → Fits (i::Q) n → val n P = val n Q →
    val n (i::P) = val n (i::Q)
  agree : ∀ m n P Q, Fits P m → Fits Q m → m ≤ n →
    (rank m (val m P) < rank m (val m Q) ↔ rank n (val n P) < rank n (val n Q)) ∧
    ((g m).G.Adj (val m P) (val m Q) ↔ (g n).G.Adj (val n P) (val n Q))
  shift : ∀ n e P Q, Fits P e → Fits Q e → e < n →
    (rank n (val n P) < rank n (val n Q) ↔
      rank n (val n (P ++ [e])) < rank n (val n (Q ++ [e]))) ∧
    ((g n).G.Adj (val n P) (val n Q) ↔
      (g n).G.Adj (val n (P ++ [e])) (val n (Q ++ [e])))
  force : ∀ (i : ℕ → ℕ) (P : ℕ → List ℕ) (W : ℕ → ℕ → List ℕ),
    (∀ l, l < h → i l < i (l+1)) →
    (∀ l, O18Inc (i l :: P l)) → (∀ l j, O18Inc (j :: W l j)) →
    (∃ N, ∀ n ≥ N, ∀ l m, l < m → m ≤ h →
      ((g n).G.Adj (val n (i m :: P m)) (val n (i l :: P l)) ↔ m = l+1)) →
    ∃ l, l < h ∧ ∀ j, i l < j → j < i (l+1) →
      (∃ N, ∀ n ≥ N, (g n).G.Adj (val n (j :: W l j)) (val n (i l :: P l))) →
      ∃ m, ∀ e, m ≤ e → ∀ n, e < n →
        val n (j :: i (l+1) :: P (l+1)) = val n ((j :: W l j) ++ [e]) →
        val n (j :: W l j) = val n ((j :: W l j) ++ [e])
end Limit
end GS
