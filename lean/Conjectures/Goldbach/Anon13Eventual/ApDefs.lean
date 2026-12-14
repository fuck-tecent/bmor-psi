import Mathlib

noncomputable section
namespace AP
open Polynomial Filter
open scoped BigOperators Topology

def Sep {ι : Type} (z : ι → ℂ) : Prop :=
  (∀ i, z i ≠ 0) ∧ ∀ i j, i ≠ j → ∀ n : ℕ, 0 < n → z i ^ n ≠ z j ^ n

def powerSum {ι : Type} [Fintype ι] (a z : ι → ℂ) (n : ℕ) : ℂ :=
  ∑ i, a i * z i ^ n

def closeRel {ι : Type} [Fintype ι] (z w : ι → ℂ) (M : ℕ) : Prop :=
  ∀ e f : ι → ℕ, (∀ i, e i ≤ M) → (∀ i, f i ≤ M) →
    (∏ i, z i ^ e i) = (∏ i, z i ^ f i) → (∏ i, w i ^ e i) = (∏ i, w i ^ f i)

def charP (c : List ℤ) : Polynomial ℚ :=
  X ^ c.length - ∑ i ∈ Finset.range c.length, C (c.getD i 0 : ℚ) * X ^ i

def Rec (c v : List ℤ) (u : ℕ → ℤ) : Prop :=
  (∀ i < c.length, u i = v.getD i 0) ∧
  (∀ n, u (n + c.length) = ∑ i ∈ Finset.range c.length, c.getD i 0 * u (n+i))

def period (k : ℕ) := (2 * (k.factorial)^2).factorial
end AP
