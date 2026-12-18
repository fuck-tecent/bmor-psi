import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Records

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS.Designation
open SimpleGraph Positions
variable {g : Graph} {r : ℕ}

 

structure Book (p : Blocks g r) (L : Finset (Fin r)) (h n K c u v m : ℕ)
    (W : Set p.B) (U : Set g.V) where
  q : Proxy p
  big : ∀ x ∈ U, K+n*c < q.ν (p.support x)
  sub : U ⊆ p.X
  A : Type
  J : p.B → Finset A
  width : ∀ b, (J b).card ≤ v
  names : ∀ b, (J b).Nonempty
  traces : ∀ a, p.κ {b | b ∈ W ∧ a ∈ J b} U ≤ v
  label : p.B → Fin m → Fin r × Bool
  uses : ∀ b ∈ W, ∀ i, (label b i).1 ∈ L
  value : Fin m → p.B → g.V
  rows : ∀ i, ∀ b ∈ W, value i b ∈ p.X
  touch : ∀ i, ∀ b ∈ W, g.G.Adj (value i b) (p.pos (b,(label b i).1))
  mass : ∀ i, ∀ b ∈ W, K+n*c < q.ν (p.support (value i b))
  anti : 2 ≤ h → ∀ i j, ∀ b ∈ W, ∀ b' ∈ W, ¬ g.G.Adj (value i b) (value j b')
  avoids : 2 ≤ h → ∀ i, ∀ b ∈ W, ∀ y ∈ U, ¬ g.G.Adj (value i b) y
  tag : Fin m → p.B → Finset A
  H : Fin m → g.V → Finset A
  narrow : ∀ i y, (H i y).card ≤ u
  tagSub : ∀ i, ∀ b ∈ W, tag i b ⊆ J b
  record : ∀ i, ∀ b ∈ W, ∀ b' ∈ W, b' ∈ p.support (value i b) → ¬ Disjoint (tag i b) (J b')
  overlap : ∀ i, ∀ b ∈ W, ∀ y, (y ∈ U ∨ ∃ j > i, ∃ b' ∈ W, y = value j b') →
    Disjoint (tag i b) (H i y) → q.ν (p.support (value i b) ∩ p.support y) ≤ c
  same : ∀ i j, i < j → ∀ b ∈ W, (label b j).2 = true → Disjoint (tag i b) (H i (value j b))
  second : ∀ i, ∀ b ∈ W, (label b i).2 = false → ∀ t, t ≤ n → ∀ Y : Fin t → g.V, ∀ j : Fin t,
    Y j = value i b → (∀ j' < j, ∃ i' < i, ∃ b' ∈ W, Y j' = value i' b') →
    (∀ j' > j, Y j' ∈ U ∨ ∃ i' > i, ∃ b' ∈ W, Y j' = value i' b') →
    Nonempty (SecondRecord p Y j K)

def Books {F : Graph → Prop} {d h σ K : ℕ} {w : ℕ → ℕ}
    (s : FailedC F d h r σ K w) (L : Finset (Fin r)) (t n c u m : ℕ) :=
  ∃ v, ∀ b, ∃ (i : ℕ) (W : Set (s.p i).B) (U : Set (s.g i).V),
    TwoLists (s.p i) W U (lost (s.p i) L) t ∧ b < (s.p i).κ W U ∧
    Nonempty (Book (s.p i) L h n K c u v m W U)

end GS.Designation
