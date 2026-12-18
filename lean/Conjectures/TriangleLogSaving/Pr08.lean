import Conjectures.TriangleLogSaving.Pr08.Tail
import Conjectures.EmberEdisonNumberTheory.LixiangGoldbachExceptionalSet.AnalyticNumberTheory.AdditiveNumberTheory.GoldbachBinaryMean
import Conjectures.EmberEdisonNumberTheory.LixiangGoldbachExceptionalSet.AnalyticNumberTheory.AdditiveNumberTheory.GoldbachBinaryPrimePowers
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.QuadLargeSieveHBLiRecursion

namespace BuyiPr08
open LixiangAnalyticNumberTheory.AdditiveNumberTheory

theorem strong : Subtable.FastRecovery ∧ PrimeMatrix.Community.SizeDensity ∧
    PrimeMatrix.Community.PR08 :=
  Subtable.via_community goldbachBinaryWeighted goldbachBinarySingularSeries
    goldbachBinaryWeighted_eq_sum
    (fun he hn => one_le_goldbachBinarySingularSeries_of_even he hn)
    goldbachBinaryWeighted_mean_isBigO
    (fun _ he => Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.heath_brown_quad_large_sieve_bilinear he)

end BuyiPr08

theorem Conjectures.TriangleLogSaving.Pr08 :
open scoped Classical in
let rows := fun n : ℕ => (Finset.range n).filter fun q =>
  n < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (n-q) ∧ Odd (n-q)
let sample := fun X : ℕ => (Finset.Icc 2 X).filter fun n => Even n ∧ (rows n).Nonempty
let bit := fun q j : ℕ =>
  if ∃ x : ℕ, x < q ∧ (x*x) % q = (Nat.nth Nat.Prime j) % q then (0:ℕ) else 1
let P := fun k : ℕ => ∏ i ∈ Finset.range k, (1 - 1/(2:ℝ)^(i+1))
let R := fun k : ℕ => ∑ h ∈ Finset.range (k+1),
  (P k)^2 / ((2:ℝ)^(h*h)*(P h)^2*P (k-h)) *
  (((2:ℝ)^(k-h)-1)/((2:ℝ)^k-1))
let prob := fun (n k : ℕ) (D : Fin k → Fin k → Bool) (u : Fin k → Bool) =>
 let m := (rows n).card
 let draws := (Finset.univ : Finset ((Fin k → Fin n) × (Fin k → Fin m))).filter fun t =>
  Function.Injective t.1 ∧ Function.Injective t.2 ∧ ∀ i, (t.1 i).val ∈ rows n
 let wins := draws.filter fun t => ∃ V : Finset (Fin k), ∀ j,
  (∑ i ∈ V, (bit (t.1 i).val (t.2 j).val + (D i j).toNat)) % 2 = (u j).toNat
 (wins.card:ℝ)/(draws.card:ℝ)
∀ η : ℝ, 0 < η → η < 1/2 → ∀ f : ℕ → ℕ, (∀ n, 1 ≤ f n) →
 (∀ b : ℕ, ∃ t : ℕ, ∀ n : ℕ, t ≤ n → b ≤ f n) →
 (∃ t : ℕ, ∀ n : ℕ, t ≤ n → (f n:ℝ) ≤ (n:ℝ)^((1:ℝ)/2-η)) →
 ∀ δ : ℝ, 0 < δ →
∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 8 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
let S := sample X
let bad := S.filter fun n =>
 let k := f n
 (rows n).card < k ∨ ∃ (D : Fin k → Fin k → Bool) (u : Fin k → Bool),
  (∃ j, u j = true) ∧ δ < |prob n k D u - R k|
(bad.card:ℝ) < ε*S.card :=
  BuyiPr08.strong.2.2
