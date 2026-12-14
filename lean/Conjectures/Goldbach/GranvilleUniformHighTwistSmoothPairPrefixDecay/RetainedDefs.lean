import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai37

/-!
Adapted from OpenAI math Family 007, commit 231fff3d, Apache License 2.0,
via DyadicChowlaOai007H1BaseBridge.  Two bounded weights replace Liouville.
-/

namespace DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge
open Finset Filter
open scoped Classical

noncomputable def retainedPairEdge (f g : ℕ → ℂ) (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (vert center : ℤ → ℝ) (L K : ℝ)
    (extra keep : ℤ → Prop) (h d q : ℕ) (n m : ℤ) : ℂ :=
  if keep n ∧ keep m ∧ q ∈ Q ∧ m = n + (h * q * d : ℕ) ∧
    eligible q ∧ (q : ℤ) ∣ n ∧ integerEdgeKeep Q u eligible vert L K extra n ∧
    integerEdgeKeep Q u eligible vert L K extra m then
      (u q * center n : ℝ) * f n.toNat * g m.toNat else 0

noncomputable def retainedPrimeEdge (f g : ℕ → ℂ) {J : ℕ} (P : Fin J → Finset ℕ)
    (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (keep : ℤ → Prop)
    (e : ((j : Fin J) → P j) × Q) (n m : ℤ) : ℂ :=
  if keep n ∧ keep m then
    retainedPairEdge f g Q u (eligible (∏ j, (e.1 j).val)) (actualPaddingVertex Qp)
      (centeredTuple (∏ j, (e.1 j).val).primeFactors) L K (extra (∏ j, (e.1 j).val))
      (fun z => (actualPaddingDegree (univ.biUnion P) z : ℝ) ≤ 6 * W * J ∧
        actualPaddingDegreeCut Qp L z) h (∏ j, (e.1 j).val) e.2.val n m
  else 0

noncomputable def retainedPrimePrefix (f g : ℕ → ℂ) {J : ℕ} (P : Fin J → Finset ℕ)
    (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (keep : ℤ → Prop) (N : ℕ) : ℂ :=
  positivePrefix (fun n => ∑ e : ((j : Fin J) → P j) × Q,
    retainedPrimeEdge f g P Q Qp u eligible L K W extra h keep e n
      ((n : ℤ) + (h * e.2.val * ∏ j, (e.1 j).val : ℕ))) N / (N : ℂ)

noncomputable def canonicalRetainedPrefix (f g : ℕ → ℂ) (h : ℕ) (E : Finset ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) (N : ℕ) : ℂ :=
  let J := primeSupplyCount W L
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let Qp := paddingPrimeSupply E L
  let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
  let data := canonicalTraceFamily h E W L eligible hL hW hE
  let keep := fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
    (fun d q => (d, q) ∈ data.pairs) z
  retainedPrimePrefix f g P Q Qp actualPaddingCoefficient (fun d q => (d, q) ∈ data.pairs)
    L (Real.exp (4 * J)) W (fun _ => actualPaddingDegreeCut Qp L)
    h keep N

noncomputable def retainedNumericalEdge (f g : ℕ → ℂ) {J : ℕ} (P : Fin J → Finset ℕ)
    (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (keep : ℤ → Prop) (d q : ℕ) (n m : ℤ) : ℂ :=
  if keep n ∧ keep m then
    retainedPairEdge f g Q u (eligible d) (actualPaddingVertex Qp)
      (centeredTuple d.primeFactors) L K (extra d)
      (fun z => (actualPaddingDegree (univ.biUnion P) z : ℝ) ≤ 6 * W * J ∧
        actualPaddingDegreeCut Qp L z) h d q n m
  else 0

noncomputable def uncutNumericalEdge (f g : ℕ → ℂ) (R : Finset ℕ) (eligible : ℕ → ℕ → Prop)
    (h : ℕ) (d q : ℕ) (n m : ℤ) : ℂ :=
  if q ∈ R ∧ eligible d q ∧ (q : ℤ) ∣ n ∧
      m = n + (h * q * d : ℕ) then
    (actualPaddingCoefficient q * centeredTuple d.primeFactors n : ℝ) *
      f n.toNat * g m.toNat
  else 0

noncomputable def uncutPrimePrefix (f g : ℕ → ℂ) {J : ℕ} (P : Fin J → Finset ℕ)
    (R : Finset ℕ) (eligible : ℕ → ℕ → Prop) (h : ℕ)
    (N : ℕ) : ℂ :=
  positivePrefix (fun n => ∑ d ∈ primeTupleDivisors P, ∑ q ∈ R,
    uncutNumericalEdge f g R eligible h d q n ((n : ℤ) + (h * q * d : ℕ))) N / (N : ℂ)

noncomputable def canonicalUncutPrefix (f g : ℕ → ℂ) (h : ℕ) (E : Finset ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (N : ℕ) : ℂ :=
  let J := primeSupplyCount W L
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let R := boundedPaddingDivisors (paddingPrimeSupply E L) ⌊100 * Real.log L⌋₊
  uncutPrimePrefix f g P R eligible h N

end DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge
