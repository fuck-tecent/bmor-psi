import Mathlib
import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems

/-!
# PROB-L1..L4 Shared Locked Interface (`L1Interface`)

Locks the exact verbatim target statements for the 4-task `ogp07-*-distinct` cascade:
- `L1Statement`: `L-goldbach-ogp07-cancellation-different` (`Ogp07CancellationDifferent`)
- `L2Statement`: `L-goldbach-ogp07-residues-distinct` (`Ogp07ResiduesDistinct`)
- `L3Statement`: `L-goldbach-ogp07-cancellation-both` (`Ogp07CancellationBoth`)
- `L4Statement`: `L-goldbach-ogp07-replace-distinct` (`Ogp07ReplaceDistinct`)

Defines the shared Wave 1 (global `U^2`, shipping `L3 + L4`) and Wave 2 (short-interval `U^2`,
shipping `L1 + L2`) contracts, proves foundational box/distance/Mertens lemmas, and proves:
- `l3_of_peluse_and_mrt : PeluseGlobalU2Hyp → MrtGlobalU2Hyp → L3Statement`
- `l1_of_peluse_and_mrt : PeluseLocalU2Hyp → MrtLocalU2Hyp → L1Statement`
-/

namespace Conjectures.Goldbach.Ogp07.Common

open Finset
open scoped BigOperators Classical

noncomputable section

/-! ### 1. Vendored GRH Hypothesis (Submodule-Safe; Supplied Only at Root via `Main`) -/

/-- Exact Dirichlet GRH contract matching `Main` and `GrhProgressionError`. -/
abbrev GrhHyp : Prop :=
  ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-! ### 2. Shared Verbatim Definitions Matching `L1..L4` -/

/-- `1`-bounded multiplicative function on positive naturals (exact `B` in `L1, L3, L4`). -/
def IsBoundedMult (f : ℕ → ℂ) : Prop :=
  (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) ∧
    ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a * b) = f a * f b

/-- Pretentious distance infimum over `q ≤ (log(2 X^2))^(1/125)` and `|t| ≤ T`
(exact `m` in `L1, L3`). -/
noncomputable def pretDist (X T : ℝ) (f : ℕ → ℂ) : ℝ :=
  sInf {r : ℝ | ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Real.log (2 * X ^ 2) ^ (1 / 125 : ℝ) ∧
    ∃ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ T ∧
      r = ∑ p ∈ (Finset.Icc 2 ⌊X / 2⌋₊).filter Nat.Prime,
        (1 - (f p * star (χ p) * Complex.exp (-Complex.I * t * Real.log p)).re) / (p : ℝ)}

/-- Archimedean pretentious distance `𝔻(h, n^{it}; M)^2` on primes `≤ M`. -/
noncomputable def archDistSq (M : ℕ) (h : ℕ → ℂ) (t : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime,
    (1 - (h p * Complex.exp (-Complex.I * t * Real.log p)).re) / (p : ℝ)

/-- Maximum degree `D` of the polynomial tuple `P` (exact `D` in `L1..L4`). -/
def PolyDeg {k : ℕ} (P : Fin (k + 1) → Polynomial ℤ) : ℕ :=
  Finset.univ.sup (fun i => (P i).natDegree)

/-- Distinct-degrees condition `G` (exact `G` in `L1..L4`). -/
def DistinctDegCond {k : ℕ} (P : Fin (k + 1) → Polynomial ℤ) : Prop :=
  ∃ b, ∀ i j, i ≠ b → j ≠ b → i ≠ j → (P i - P b).natDegree ≠ (P j - P b).natDegree

/-- Scale factor `c_P` such that `X = polyScale P * N` (exact coefficient in `L1, L3, L4`). -/
def polyScale {k : ℕ} (P : Fin (k + 1) → Polynomial ℤ) : ℕ :=
  16 + 2 * ∑ i, ∑ a ∈ Finset.range (PolyDeg P + 1), ((P i).coeff a).natAbs

/-- Sample box `S = [1, N] × [1, ⌊N^(1/D)⌋₊]` (exact `S` in `L1..L4`). -/
noncomputable def polyBox {k : ℕ} (P : Fin (k + 1) → Polynomial ℤ) (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 ⌊(N : ℝ) ^ (1 / (PolyDeg P : ℝ))⌋₊)

/-- Polynomial shift value `v(z, i) = z.1 + P_i(z.2)` (exact `v` in `L1..L4`). -/
def polyVal {k : ℕ} (P : Fin (k + 1) → Polynomial ℤ) (z : ℕ × ℕ) (i : Fin (k + 1)) : ℤ :=
  (z.1 : ℤ) + (P i).eval (z.2 : ℤ)

/-- Valid sample points `V = {z ∈ S | ∀ i, 0 < v z i}` (exact `V` in `L1..L4`). -/
noncomputable def polyValid {k : ℕ} (P : Fin (k + 1) → Polynomial ℤ) (N : ℕ) : Finset (ℕ × ℕ) :=
  (polyBox P N).filter (fun z => ∀ i, 0 < polyVal P z i)

/-- Standard additive character `e(x) = exp(2π i x)`. -/
noncomputable def eC (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)

/-! ### 3. Verbatim Locked Target Statements (`L1..L4`) -/

/-- Exact verbatim frozen statement of `L-goldbach-ogp07-cancellation-different` (`PROB-L1`). -/
def L1Statement : Prop := by
  classical
  exact
    let B := fun f : ℕ → ℂ => (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) ∧
      ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a*b) = f a * f b
    let m := fun (X T : ℝ) (f : ℕ → ℂ) => sInf {r : ℝ | ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Real.log (2*X^2) ^ (1/125 : ℝ) ∧
      ∃ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ T ∧
        r = ∑ p ∈ (Finset.Icc 2 ⌊X/2⌋₊).filter Nat.Prime, (1 - (f p * star (χ p) * Complex.exp (-Complex.I * t * Real.log p)).re) / (p : ℝ)}
    ∀ (k : ℕ) (P : Fin (k+1) → Polynomial ℤ), 1 ≤ k → P 0 = 0 → Function.Injective P → (∀ i, (P i).eval 0 = 0) →
    let D := Finset.univ.sup (fun i => (P i).natDegree)
    let F := ∀ i j, i ≠ j → (P i-P j).natDegree = D
    let G := ∃ b, ∀ i j, i ≠ b → j ≠ b → i ≠ j → (P i-P b).natDegree ≠ (P j-P b).natDegree
    G → let E : ℝ := 1
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    let S := (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 ⌊(N : ℝ)^(1/(D : ℝ))⌋₊)
    let v := fun (z : ℕ × ℕ) i => (z.1 : ℤ) + (P i).eval (z.2 : ℤ)
    let V := S.filter (fun z => ∀ i, 0 < v z i)
    let L := Real.log (Real.log N)
    let X := (16+2*∑ i, ∑ a ∈ Finset.range (D+1), ((P i).coeff a).natAbs : ℕ) * N
    ∀ (j : Fin (k+1)) (f : Fin (k+1) → ℕ → ℂ) (w : ℕ → ℂ),
    B (f j) → f j 1 = 1 → (∀ i n, 0 < n → ‖f i n‖ ≤ 1) → (∀ y, ‖w y‖ ≤ 1) →
    ‖∑ z ∈ V, w z.2 * ∏ i, f i (v z i).toNat‖ ≤ S.card * C * Real.exp (-c*(m X ((X : ℝ)^2) (f j))^(1/E))

/-- Exact verbatim frozen statement of `L-goldbach-ogp07-residues-distinct` (`PROB-L2`). -/
def L2Statement : Prop := by
  classical
  exact
    ∀ (k : ℕ) (P : Fin (k+1) → Polynomial ℤ), 1 ≤ k → P 0 = 0 → Function.Injective P → (∀ i, (P i).eval 0 = 0) →
    let D := Finset.univ.sup (fun i => (P i).natDegree)
    let F := ∀ i j, i ≠ j → (P i-P j).natDegree = D
    let G := ∃ b, ∀ i j, i ≠ b → j ≠ b → i ≠ j → (P i-P b).natDegree ≠ (P j-P b).natDegree
    G →
    let E : ℝ := 1
    ∀ b : ℕ, 2 ≤ b → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    let S := (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 ⌊(N : ℝ)^(1/(D : ℝ))⌋₊)
    let v := fun (z : ℕ × ℕ) i => (z.1 : ℤ) + (P i).eval (z.2 : ℤ)
    let V := S.filter (fun z => ∀ i, 0 < v z i)
    let L := Real.log (Real.log N)
    ∀ choice : Fin (k+1) → Bool,
    let A := fun z i => if choice i then (v z i).toNat.primeFactorsList.length else (v z i).toNat.primeFactors.card
    ∀ (a : Fin (k+1) → Fin b) (w : ℕ → ℂ), (∀ y, ‖w y‖ ≤ 1) →
    ‖(∑ z ∈ V.filter (fun z => ∀ i, A z i % b = (a i).val), w z.2) - (∑ z ∈ V, w z.2)/(b : ℂ)^(k+1)‖ ≤
    V.card * C * Real.exp (-c*L^(1/E))

/-- Exact verbatim frozen statement of `L-goldbach-ogp07-cancellation-both` (`PROB-L3`). -/
def L3Statement : Prop := by
  classical
  exact
    let B := fun f : ℕ → ℂ => (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) ∧
      ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a*b) = f a * f b
    let m := fun (X T : ℝ) (f : ℕ → ℂ) => sInf {r : ℝ | ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Real.log (2*X^2) ^ (1/125 : ℝ) ∧
      ∃ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ T ∧
        r = ∑ p ∈ (Finset.Icc 2 ⌊X/2⌋₊).filter Nat.Prime, (1 - (f p * star (χ p) * Complex.exp (-Complex.I * t * Real.log p)).re) / (p : ℝ)}
    ∀ (k : ℕ) (P : Fin (k+1) → Polynomial ℤ), 1 ≤ k → P 0 = 0 → Function.Injective P → (∀ i, (P i).eval 0 = 0) →
    let D := Finset.univ.sup (fun i => (P i).natDegree)
    let F := ∀ i j, i ≠ j → (P i-P j).natDegree = D
    let G := ∃ b, ∀ i j, i ≠ b → j ≠ b → i ≠ j → (P i-P b).natDegree ≠ (P j-P b).natDegree
    G → let E : ℝ := 1
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    let S := (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 ⌊(N : ℝ)^(1/(D : ℝ))⌋₊)
    let v := fun (z : ℕ × ℕ) i => (z.1 : ℤ) + (P i).eval (z.2 : ℤ)
    let V := S.filter (fun z => ∀ i, 0 < v z i)
    let L := Real.log (Real.log N)
    let X := (16+2*∑ i, ∑ a ∈ Finset.range (D+1), ((P i).coeff a).natAbs : ℕ) * N
    ∀ (j : Fin (k+1)) (f : Fin (k+1) → ℕ → ℂ) (w : ℕ → ℂ),
    (∀ i, i ≠ j → (P j - P i).natDegree = D) → B (f j) → f j 1 = 1 → (∀ i n, 0 < n → ‖f i n‖ ≤ 1) → (∀ y, ‖w y‖ ≤ 1) →
    ‖∑ z ∈ V, w z.2 * ∏ i, f i (v z i).toNat‖ ≤ S.card * C * Real.exp (-c*(m X (Real.log X) (f j))^(1/E))

/-- Exact verbatim frozen statement of `L-goldbach-ogp07-replace-distinct` (`PROB-L4`). -/
def L4Statement : Prop := by
  classical
  exact
    let B := fun f : ℕ → ℂ => (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) ∧
      ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a*b) = f a * f b
    let cal := fun (X : ℕ) (f g : ℕ → ℂ) =>
     let Y := Real.log X ^ (1/1000000 : ℝ)
     let small := ∀ u d k : ℕ, 0 < u → 0 < d → 0 < k → u+(k-1)*d ≤ X → ‖∑ i ∈ Finset.range k, f (u+i*d)‖ ≤ X/Y
     let D := fun (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) =>
       ∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime, (1-(f p*star (χ p)*Complex.exp (-Complex.I*t*Real.log p)).re)/p
     let R := fun n : ℕ => ∀ p ∈ n.primeFactors, 4*Y < (p : ℝ)
     let S := (Finset.Icc 1 X).filter R
     if small then (∀ n : ℕ, 1 ≤ n → n ≤ X → g n = 0) else
     ∃ (q : ℕ) (χ : DirichletCharacter ℂ q) (s t : ℝ), 0 < q ∧ (q : ℝ) ≤ 2*Y ∧ |s| ≤ Y^10 ∧
     (∀ (r : ℕ) (ψ : DirichletCharacter ℂ r) (v : ℝ), 0 < r → (r : ℝ) ≤ 2*Y → |v| ≤ Y^10 → D q χ s ≤ D r ψ v) ∧
     let A := fun v : ℝ => ‖∑' n : ℕ, if 0 < n ∧ R n then
       (∏ p ∈ n.primeFactors, (f p * star (χ p))^(n.factorization p)) *
        Complex.exp ((-1-1/(Real.log X : ℂ)-Complex.I*v)*Real.log n) else 0‖
     |t| ≤ Real.log X ∧ (∀ v : ℝ, |v| ≤ Real.log X → A v ≤ A t ∧ (A v = A t → t ≤ v)) ∧
     let b := (∑ a ∈ S, f a*star (χ a)*Complex.exp (-Complex.I*t*Real.log a))/S.card
     ∀ d a : ℕ, 0 < d → a ∈ S → d*a ≤ X → (∀ p ∈ d.primeFactors, (p : ℝ) ≤ 4*Y) →
     g (d*a) = f d*b*χ a*Complex.exp (Complex.I*t*Real.log a)
    ∀ (k : ℕ) (P : Fin (k+1) → Polynomial ℤ), 1 ≤ k → P 0 = 0 → Function.Injective P → (∀ i, (P i).eval 0 = 0) →
    let D := Finset.univ.sup (fun i => (P i).natDegree)
    let F := ∀ i j, i ≠ j → (P i-P j).natDegree = D
    let G := ∃ b, ∀ i j, i ≠ b → j ≠ b → i ≠ j → (P i-P b).natDegree ≠ (P j-P b).natDegree
    G →
    let E : ℝ := 1
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    let S := (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 ⌊(N : ℝ)^(1/(D : ℝ))⌋₊)
    let v := fun (z : ℕ × ℕ) i => (z.1 : ℤ) + (P i).eval (z.2 : ℤ)
    let V := S.filter (fun z => ∀ i, 0 < v z i)
    let L := Real.log (Real.log N)
    let X := (16+2*∑ i, ∑ a ∈ Finset.range (D+1), ((P i).coeff a).natAbs : ℕ) * N
    ∀ (f g : Fin (k+1) → ℕ → ℂ) (w : ℕ → ℂ),
    (∀ i n, 0 < n → ‖f i n‖ ≤ 1) → (∀ y, ‖w y‖ ≤ 1) →
    (∀ j, g j = f j ∨ ((∀ i, i ≠ j → (P j-P i).natDegree = D) ∧ B (f j) ∧ f j 1 = 1 ∧ cal X (f j) (g j))) →
    ‖∑ z ∈ V, w z.2 * ((∏ i, f i (v z i).toNat) - (∏ i, g i (v z i).toNat))‖ ≤ S.card * C * Real.exp (-c*L^(1/E))

abbrev L1MainHyp : Prop := L1Statement
abbrev L3MainHyp : Prop := L3Statement

/-! ### 4. Wave 1 & Wave 2 Bridge Contracts -/

/-- Wave 1 Track A contract (`@cut2-lead`): Peluse quantitative PET + degree lowering for a
unique top-degree index `j`, controlled by the global Fourier sup norm of `f j` on `Icc 1 M`
(`M = X / 2`). Hypotheses only require `‖f i n‖ ≤ 1` on `1..M`, so `PROB-L4` can plug in
`(1/2) • (f j - g j)` directly without values beyond `M`. -/
def PeluseGlobalU2Hyp : Prop :=
  ∀ (k : ℕ) (P : Fin (k + 1) → Polynomial ℤ),
    1 ≤ k → P 0 = 0 → Function.Injective P → (∀ i, (P i).eval 0 = 0) →
    DistinctDegCond P →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      let M : ℕ := (polyScale P * N) / 2
      ∀ (j : Fin (k + 1)) (f : Fin (k + 1) → ℕ → ℂ) (w : ℕ → ℂ) (δ : ℝ),
        (∀ i, i ≠ j → (P j - P i).natDegree = PolyDeg P) →
        0 < δ → δ ≤ 1 →
        (∀ i n, 0 < n → n ≤ M → ‖f i n‖ ≤ 1) → (∀ y, ‖w y‖ ≤ 1) →
        (∀ α : ℝ, ‖∑ n ∈ Finset.Icc 1 M, f j n * eC (α * n)‖ ≤ δ * (M : ℝ)) →
        ‖∑ z ∈ polyValid P N, w z.2 * ∏ i, f i (polyVal P z i).toNat‖ ≤
          ((polyBox P N).card : ℝ) * C * (δ ^ c + (Real.log (M : ℝ)) ^ (-c))

/-- Wave 1 Track B contract (`@prob-alpha`): classical Halász + Montgomery–Vaughan global
exponential sum bound matching `L3Statement`'s `pretDist (2*M) (log(2*M)) f`. -/
def MrtGlobalU2Hyp : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    ∀ f : ℕ → ℂ, IsBoundedMult f → f 1 = 1 →
      ∀ α : ℝ,
        ‖∑ n ∈ Finset.Icc 1 M, f n * eC (α * n)‖ ≤
          (M : ℝ) * C * Real.exp (-c * pretDist ((2 * M : ℕ) : ℝ) (Real.log ((2 * M : ℕ) : ℝ)) f)

/-- Shared Track B helper contract (`#450`, `@prob-alpha` → `@prob-gamma` `PROB-L4`):
Montgomery–Vaughan minor-arc bound. -/
def MvMinorArcHyp : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    ∀ f : ℕ → ℂ, IsBoundedMult f → f 1 = 1 →
      ∀ (α : ℝ) (a : ℤ) (q : ℕ) (R : ℝ),
        1 ≤ R → R ≤ (q : ℝ) → (q : ℝ) ≤ (M : ℝ) / R →
        Nat.Coprime a.natAbs q → |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2) →
        ‖∑ n ∈ Finset.Icc 1 M, f n * eC (α * n)‖ ≤
          (M : ℝ) * C * (R ^ (-c) + (Real.log (M : ℝ)) ^ (-c))

/-- Shared Track B helper contract (`#450`, `@prob-alpha` → `@prob-gamma` `PROB-L4`):
Halász mean-value theorem with explicit exponent `1 / 20`. -/
def HalaszMeanValueHyp : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    ∀ (h : ℕ → ℂ) (T : ℝ), IsBoundedMult h → h 1 = 1 → 1 ≤ T →
      ‖∑ n ∈ Finset.Icc 1 M, h n‖ ≤
        (M : ℝ) * C *
          (Real.exp (-(1 / 20 : ℝ) * sInf {r : ℝ | ∃ t : ℝ, |t| ≤ T ∧ r = archDistSq M h t}) +
            T ^ (-(1 / 4 : ℝ)) + (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)))

/-- Wave 2 Track A contract (`#451`, `@cut2-lead`): Peluse quantitative PET + degree lowering
for an arbitrary index `j`, controlled by the sliding-window Fourier average on
`H := ⌊N^(1/(2D))⌋₊` (`u ∈ Icc 0 (M - H)`, `1 ≤ u + h ≤ M`). -/
def PeluseLocalU2Hyp : Prop :=
  ∀ (k : ℕ) (P : Fin (k + 1) → Polynomial ℤ),
    1 ≤ k → P 0 = 0 → Function.Injective P → (∀ i, (P i).eval 0 = 0) →
    DistinctDegCond P →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      let M : ℕ := (polyScale P * N) / 2
      let H : ℕ := ⌊(N : ℝ) ^ (1 / (2 * (PolyDeg P : ℝ)))⌋₊
      ∀ (j : Fin (k + 1)) (f : Fin (k + 1) → ℕ → ℂ) (w : ℕ → ℂ) (δ : ℝ),
        0 < δ → δ ≤ 1 →
        (∀ i n, 0 < n → n ≤ M → ‖f i n‖ ≤ 1) → (∀ y, ‖w y‖ ≤ 1) →
        (∀ α : ℝ,
          ∑ u ∈ Finset.Icc 0 (M - H), ‖∑ h ∈ Finset.Icc 1 H, f j (u + h) * eC (α * ((u + h : ℕ) : ℝ))‖ ≤
            δ * (H : ℝ) * (M : ℝ)) →
        ‖∑ z ∈ polyValid P N, w z.2 * ∏ i, f i (polyVal P z i).toNat‖ ≤
          ((polyBox P N).card : ℝ) * C * (δ ^ c + (Real.log (M : ℝ)) ^ (-c))

/-- Wave 2 Track B contract (`#451`, `@prob-alpha`): Matomäki–Radziwiłł–Tao sliding-window
exponential sum bound matching `L1Statement`'s `pretDist (2*M) ((2*M)^2) f`. -/
def MrtLocalU2Hyp : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∀ H : ℕ, (M : ℝ) ^ ε ≤ (H : ℝ) → H ≤ M →
        ∀ f : ℕ → ℂ, IsBoundedMult f → f 1 = 1 →
          ∀ α : ℝ,
            ∑ u ∈ Finset.Icc 0 (M - H), ‖∑ h ∈ Finset.Icc 1 H, f (u + h) * eC (α * ((u + h : ℕ) : ℝ))‖ ≤
              (H : ℝ) * (M : ℝ) * C * Real.exp (-c * pretDist ((2 * M : ℕ) : ℝ) (((2 * M : ℕ) : ℝ) ^ 2) f)

/-! ### 5. Foundational Geometry, Range, and Pretentious-Distance Lemmas -/

lemma polyDeg_pos {k : ℕ} {P : Fin (k + 1) → Polynomial ℤ}
    (hk : 1 ≤ k) (hP0 : P 0 = 0) (hInj : Function.Injective P)
    (hEval0 : ∀ i, (P i).eval 0 = 0) : 1 ≤ PolyDeg P := by
  let i₁ : Fin (k + 1) := ⟨1, by omega⟩
  have hne : i₁ ≠ 0 := by intro h; exact absurd (congrArg Fin.val h) (by simp [i₁])
  have hP1ne : P i₁ ≠ 0 := by
    intro h
    exact hne (hInj (h.trans hP0.symm))
  have hdegPos : 1 ≤ (P i₁).natDegree := by
    by_contra h0
    have hd : (P i₁).natDegree = 0 := by omega
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hd
    have hc0 : (P i₁).coeff 0 = 0 := by
      have h1 := hEval0 i₁
      rw [hC, Polynomial.eval_C] at h1
      exact h1
    rw [hc0, map_zero] at hC
    exact hP1ne hC
  exact hdegPos.trans (Finset.le_sup (f := fun i => (P i).natDegree) (Finset.mem_univ i₁))

lemma polyScale_ge_16 {k : ℕ} (P : Fin (k + 1) → Polynomial ℤ) : 16 ≤ polyScale P := by
  unfold polyScale; omega

lemma two_mul_half_polyScale_mul {k : ℕ} (P : Fin (k + 1) → Polynomial ℤ) (N : ℕ) :
    2 * ((polyScale P * N) / 2) = polyScale P * N := by
  have hev : Even (polyScale P) := by
    unfold polyScale
    refine ⟨8 + ∑ i, ∑ a ∈ Finset.range (PolyDeg P + 1), ((P i).coeff a).natAbs, ?_⟩
    ring
  obtain ⟨m, hm⟩ := hev
  rw [hm]
  have h1 : (m + m) * N = 2 * (m * N) := by ring
  rw [h1, Nat.mul_div_right _ (by norm_num)]

lemma floor_half_polyScale_mul {k : ℕ} (P : Fin (k + 1) → Polynomial ℤ) (N : ℕ) :
    ⌊((polyScale P * N : ℕ) : ℝ) / 2⌋₊ = (polyScale P * N) / 2 := by
  have h2 := two_mul_half_polyScale_mul P N
  have hEq : ((polyScale P * N : ℕ) : ℝ) / 2 = (((polyScale P * N) / 2 : ℕ) : ℝ) := by
    have : ((polyScale P * N : ℕ) : ℝ) = 2 * (((polyScale P * N) / 2 : ℕ) : ℝ) := by
      exact_mod_cast h2.symm
    linarith
  rw [hEq, Nat.floor_natCast]

lemma abs_eval_le_coeff_sum_mul_pow {p : Polynomial ℤ} {D y : ℕ}
    (hdeg : p.natDegree ≤ D) (hy1 : 1 ≤ y) :
    |p.eval (y : ℤ)| ≤ ((∑ a ∈ Finset.range (D + 1), (p.coeff a).natAbs : ℕ) : ℤ) * (y : ℤ) ^ D := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  calc
    |∑ a ∈ Finset.range (D + 1), p.coeff a * (y : ℤ) ^ a|
        ≤ ∑ a ∈ Finset.range (D + 1), |p.coeff a * (y : ℤ) ^ a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ Finset.range (D + 1), ((p.coeff a).natAbs : ℤ) * (y : ℤ) ^ D := by
        refine Finset.sum_le_sum fun a ha => ?_
        have haD : a ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        rw [abs_mul, abs_of_nonneg (pow_nonneg (by positivity : (0 : ℤ) ≤ y) a)]
        have hpow : (y : ℤ) ^ a ≤ (y : ℤ) ^ D := pow_le_pow_right₀ (by exact_mod_cast hy1) haD
        have habs : |p.coeff a| = ((p.coeff a).natAbs : ℤ) := Int.abs_eq_natAbs _
        rw [habs]
        exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
    _ = ((∑ a ∈ Finset.range (D + 1), (p.coeff a).natAbs : ℕ) : ℤ) * (y : ℤ) ^ D := by
        rw [← Finset.sum_mul]; push_cast; rfl

lemma pow_le_of_le_floor_rpow_inv {y N D : ℕ} (hD : 1 ≤ D)
    (hy : y ≤ ⌊(N : ℝ) ^ (1 / (D : ℝ))⌋₊) : y ^ D ≤ N := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have h1 : (y : ℝ) ≤ (N : ℝ) ^ (1 / (D : ℝ)) :=
    (Nat.cast_le.mpr hy).trans (Nat.floor_le (by positivity))
  have h2 : (y : ℝ) ^ D ≤ ((N : ℝ) ^ (1 / (D : ℝ))) ^ D := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 D
  rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg _),
    one_div_mul_cancel hDpos.ne', Real.rpow_one] at h2
  exact_mod_cast h2

lemma polyVal_mem_Icc_halfX {k N : ℕ} {P : Fin (k + 1) → Polynomial ℤ}
    (hD : 1 ≤ PolyDeg P) {z : ℕ × ℕ} (hz : z ∈ polyValid P N) (i : Fin (k + 1)) :
    (polyVal P z i).toNat ∈ Finset.Icc 1 ((polyScale P * N) / 2) := by
  obtain ⟨hzS, hzPos⟩ := Finset.mem_filter.mp hz
  obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hzS
  obtain ⟨h1lo, h1hi⟩ := Finset.mem_Icc.mp hz1
  obtain ⟨h2lo, h2hi⟩ := Finset.mem_Icc.mp hz2
  have hpos : 0 < polyVal P z i := hzPos i
  have hdeg : (P i).natDegree ≤ PolyDeg P := Finset.le_sup (f := fun j => (P j).natDegree) (Finset.mem_univ i)
  have hyD : z.2 ^ PolyDeg P ≤ N := pow_le_of_le_floor_rpow_inv hD h2hi
  have heval := abs_eval_le_coeff_sum_mul_pow hdeg h2lo
  have hSumLe : ∑ a ∈ Finset.range (PolyDeg P + 1), ((P i).coeff a).natAbs ≤
      ∑ j, ∑ a ∈ Finset.range (PolyDeg P + 1), ((P j).coeff a).natAbs :=
    Finset.single_le_sum (f := fun j => ∑ a ∈ Finset.range (PolyDeg P + 1), ((P j).coeff a).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hValLe : polyVal P z i ≤ (((polyScale P * N) / 2 : ℕ) : ℤ) := by
    have h1 : (P i).eval (z.2 : ℤ) ≤
        ((∑ a ∈ Finset.range (PolyDeg P + 1), ((P i).coeff a).natAbs : ℕ) : ℤ) * (N : ℤ) :=
      (le_abs_self _).trans (heval.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hyD) (Nat.cast_nonneg _)))
    have h2 : ((polyScale P * N) / 2 : ℕ) =
        (8 + ∑ j, ∑ a ∈ Finset.range (PolyDeg P + 1), ((P j).coeff a).natAbs) * N := by
      have hsc : polyScale P = 2 * (8 + ∑ j, ∑ a ∈ Finset.range (PolyDeg P + 1), ((P j).coeff a).natAbs) := by
        unfold polyScale; ring
      rw [hsc, mul_assoc, Nat.mul_div_right _ (by norm_num)]
    rw [h2]
    have h3 : (1 + ∑ a ∈ Finset.range (PolyDeg P + 1), ((P i).coeff a).natAbs) * N ≤
        (8 + ∑ j, ∑ a ∈ Finset.range (PolyDeg P + 1), ((P j).coeff a).natAbs) * N :=
      Nat.mul_le_mul_right N (by omega)
    have h3Z : ((1 + ∑ a ∈ Finset.range (PolyDeg P + 1), ((P i).coeff a).natAbs : ℕ) : ℤ) * (N : ℤ) ≤
        ((8 + ∑ j, ∑ a ∈ Finset.range (PolyDeg P + 1), ((P j).coeff a).natAbs : ℕ) : ℤ) * (N : ℤ) := by
      exact_mod_cast h3
    unfold polyVal
    push_cast at h1 h3Z ⊢
    linarith [show (z.1 : ℤ) ≤ (N : ℤ) by exact_mod_cast h1hi]
  refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
  omega

lemma polyValid_card_lower {k : ℕ} {P : Fin (k + 1) → Polynomial ℤ} (hD : 1 ≤ PolyDeg P) :
    ∃ c_P : ℝ, 0 < c_P ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c_P * ((polyBox P N).card : ℝ) ≤ ((polyValid P N).card : ℝ) := by
  let D := PolyDeg P
  let B_P : ℕ := 1 + ∑ j, ∑ a ∈ Finset.range (D + 1), ((P j).coeff a).natAbs
  have hBP1 : 1 ≤ B_P := by dsimp [B_P]; omega
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  refine ⟨(1 / 4 : ℝ) * (2 * (B_P : ℝ)) ^ (-(1 / (D : ℝ))), by positivity, 16 * B_P, ?_⟩
  intro N hN
  let Y₁ : ℕ := ⌊((N : ℝ) / (2 * (B_P : ℝ))) ^ (1 / (D : ℝ))⌋₊
  let Y : ℕ := ⌊(N : ℝ) ^ (1 / (D : ℝ))⌋₊
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := by omega
    exact_mod_cast this
  have hRatioGe : (1 : ℝ) ≤ (N : ℝ) / (2 * (B_P : ℝ)) := by
    rw [one_le_div (by positivity)]
    have : 2 * B_P ≤ N := by omega
    exact_mod_cast this
  have hY1ge1 : 1 ≤ Y₁ := Nat.le_floor (Real.one_le_rpow hRatioGe (by positivity))
  have hY1leY : Y₁ ≤ Y := by
    refine Nat.floor_mono (Real.rpow_le_rpow (by positivity) ?_ (by positivity))
    have hBPge1 : (1 : ℝ) ≤ (B_P : ℝ) := by exact_mod_cast hBP1
    exact div_le_self hNpos.le (by linarith)
  have hSub : (Finset.Icc (N / 2 + 1) N) ×ˢ (Finset.Icc 1 Y₁) ⊆ polyValid P N := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hz
    obtain ⟨h1lo, h1hi⟩ := Finset.mem_Icc.mp hz1
    obtain ⟨h2lo, h2hi⟩ := Finset.mem_Icc.mp hz2
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, h1hi⟩, Finset.mem_Icc.mpr ⟨h2lo, h2hi.trans hY1leY⟩⟩, ?_⟩
    intro i
    have hdeg : (P i).natDegree ≤ D := Finset.le_sup (f := fun j => (P j).natDegree) (Finset.mem_univ i)
    have heval := abs_eval_le_coeff_sum_mul_pow hdeg h2lo
    have hSumLe : ∑ a ∈ Finset.range (D + 1), ((P i).coeff a).natAbs ≤ B_P := by
      have := Finset.single_le_sum (f := fun j => ∑ a ∈ Finset.range (D + 1), ((P j).coeff a).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      dsimp [B_P]; omega
    have hyDR : (z.2 : ℝ) ^ D ≤ (N : ℝ) / (2 * (B_P : ℝ)) := by
      have h1 : (z.2 : ℝ) ≤ ((N : ℝ) / (2 * (B_P : ℝ))) ^ (1 / (D : ℝ)) :=
        (Nat.cast_le.mpr h2hi).trans (Nat.floor_le (by positivity))
      have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 D
      rwa [← Real.rpow_natCast (((N : ℝ) / _) ^ _), ← Real.rpow_mul (by positivity),
        one_div_mul_cancel hDpos.ne', Real.rpow_one] at h2
    have hBmul : (B_P : ℝ) * (z.2 : ℝ) ^ D ≤ (N : ℝ) / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hyDR (show (0 : ℝ) ≤ (B_P : ℝ) by positivity)
      have hBPne : (B_P : ℝ) ≠ 0 := by positivity
      have hEq : (B_P : ℝ) * ((N : ℝ) / (2 * (B_P : ℝ))) = (N : ℝ) / 2 := by field_simp [hBPne]
      linarith
    have hEvalR : |(((P i).eval (z.2 : ℤ) : ℤ) : ℝ)| ≤ (N : ℝ) / 2 := by
      have h1 : |(((P i).eval (z.2 : ℤ) : ℤ) : ℝ)| ≤
          ((∑ a ∈ Finset.range (D + 1), ((P i).coeff a).natAbs : ℕ) : ℝ) * (z.2 : ℝ) ^ D := by
        have hZ : ((|Polynomial.eval (z.2 : ℤ) (P i)| : ℤ) : ℝ) ≤
            ((((∑ a ∈ Finset.range (D + 1), ((P i).coeff a).natAbs : ℕ) : ℤ) * (z.2 : ℤ) ^ D : ℤ) : ℝ) :=
          Int.cast_le.mpr heval
        simpa [Int.cast_abs] using hZ
      exact h1.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hSumLe) (by positivity)).trans hBmul)
    have hz1R : (N : ℝ) / 2 < (z.1 : ℝ) := by
      have h1 : N < 2 * z.1 := by omega
      have h2 : (N : ℝ) < 2 * (z.1 : ℝ) := by exact_mod_cast h1
      linarith
    have hPosR : (0 : ℝ) < (polyVal P z i : ℝ) := by
      unfold polyVal; push_cast; linarith [(neg_le_of_abs_le hEvalR)]
    exact_mod_cast hPosR
  have hCardSub : (((Finset.Icc (N / 2 + 1) N).card : ℝ) * ((Finset.Icc 1 Y₁).card : ℝ)) ≤
      ((polyValid P N).card : ℝ) := by
    have h1 := Finset.card_le_card hSub
    rw [Finset.card_product] at h1
    exact_mod_cast h1
  have hCard1 : (1 / 2 : ℝ) * (N : ℝ) ≤ ((Finset.Icc (N / 2 + 1) N).card : ℝ) := by
    rw [Nat.card_Icc]
    have h1 : N ≤ 2 * (N + 1 - (N / 2 + 1)) := by omega
    have h2 : (N : ℝ) ≤ 2 * ((N + 1 - (N / 2 + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have hCard2 : (1 / 2 : ℝ) * (2 * (B_P : ℝ)) ^ (-(1 / (D : ℝ))) * (Y : ℝ) ≤ ((Finset.Icc 1 Y₁).card : ℝ) := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    have hlt : ((N : ℝ) / (2 * (B_P : ℝ))) ^ (1 / (D : ℝ)) < (Y₁ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2Y1 : (Y₁ : ℝ) + 1 ≤ 2 * (Y₁ : ℝ) := by
      have h1 : (1 : ℝ) ≤ (Y₁ : ℝ) := by exact_mod_cast hY1ge1
      linarith
    have hSplit : ((N : ℝ) / (2 * (B_P : ℝ))) ^ (1 / (D : ℝ)) =
        (2 * (B_P : ℝ)) ^ (-(1 / (D : ℝ))) * (N : ℝ) ^ (1 / (D : ℝ)) := by
      rw [Real.div_rpow hNpos.le (by positivity), Real.rpow_neg (by positivity), div_eq_mul_inv, mul_comm]
    have hYle : (Y : ℝ) ≤ (N : ℝ) ^ (1 / (D : ℝ)) := Nat.floor_le (by positivity)
    have h3 : (2 * (B_P : ℝ)) ^ (-(1 / (D : ℝ))) * (Y : ℝ) ≤ 2 * (Y₁ : ℝ) :=
      (mul_le_mul_of_nonneg_left hYle (by positivity)).trans (by linarith only [hSplit, hlt, h2Y1])
    linarith
  have hBoxCard : ((polyBox P N).card : ℝ) = (N : ℝ) * (Y : ℝ) := by
    unfold polyBox
    rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel, Nat.add_sub_cancel]
    push_cast; rfl
  rw [hBoxCard]
  calc
    (1 / 4 : ℝ) * (2 * (B_P : ℝ)) ^ (-(1 / (D : ℝ))) * ((N : ℝ) * (Y : ℝ))
        = ((1 / 2 : ℝ) * (N : ℝ)) * ((1 / 2 : ℝ) * (2 * (B_P : ℝ)) ^ (-(1 / (D : ℝ))) * (Y : ℝ)) := by ring
    _ ≤ ((Finset.Icc (N / 2 + 1) N).card : ℝ) * ((Finset.Icc 1 Y₁).card : ℝ) :=
        mul_le_mul hCard1 hCard2 (by positivity) (by positivity)
    _ ≤ ((polyValid P N).card : ℝ) := hCardSub

lemma norm_dirichletChar_le_one {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖χ (n : ZMod q)‖ ≤ 1 := by
  by_cases hu : IsUnit (n : ZMod q)
  · obtain ⟨u, huEq⟩ := hu
    rw [← huEq]
    rcases eq_or_ne q 0 with rfl | hq
    · have hsq : u ^ 2 = 1 := by
        rcases Int.units_eq_one_or u with rfl | rfl <;> rfl
      have h1 : χ (u : ZMod 0) ^ 2 = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, hsq]; simp
      have hnsq : ‖χ (u : ZMod 0)‖ ^ 2 = 1 := by rw [← norm_pow, h1, norm_one]
      nlinarith [norm_nonneg (χ (u : ZMod 0))]
    · have : NeZero q := ⟨hq⟩
      have hfin : ∃ m : ℕ, 0 < m ∧ u ^ m = 1 := ⟨orderOf u, orderOf_pos u, pow_orderOf_eq_one u⟩
      obtain ⟨m, hm, hpow⟩ := hfin
      have h1 : χ (u : ZMod q) ^ m = 1 := by rw [← map_pow, ← Units.val_pow_eq_pow_val, hpow]; simp
      have hn : ‖χ (u : ZMod q)‖ ^ m = 1 := by rw [← norm_pow, h1, norm_one]
      by_contra hgt
      push Not at hgt
      have : (1 : ℝ) < ‖χ (u : ZMod q)‖ ^ m := one_lt_pow₀ hgt hm.ne'
      linarith
  · rw [MulChar.map_nonunit χ hu, norm_zero]; norm_num

lemma pretDist_term_nonneg {q : ℕ} (χ : DirichletCharacter ℂ q) {f : ℕ → ℂ} {p : ℕ}
    (hf : ‖f p‖ ≤ 1) (t : ℝ) :
    0 ≤ (1 - (f p * star (χ p) * Complex.exp (-Complex.I * t * Real.log p)).re) / (p : ℝ) := by
  have hnorm : ‖f p * star (χ p) * Complex.exp (-Complex.I * t * Real.log p)‖ ≤ 1 := by
    rw [norm_mul, norm_mul, norm_star]
    have hExp : ‖Complex.exp (-Complex.I * t * Real.log p)‖ = 1 := by
      rw [show (-Complex.I * (t : ℂ) * (Real.log p : ℂ)) = ((-(t * Real.log p) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hExp, mul_one]
    exact (mul_le_mul hf (norm_dirichletChar_le_one χ p) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hre : (f p * star (χ p) * Complex.exp (-Complex.I * t * Real.log p)).re ≤ 1 :=
    (Complex.re_le_norm _).trans hnorm
  exact div_nonneg (by linarith) (Nat.cast_nonneg p)

lemma pretDist_nonneg {X T : ℝ} {f : ℕ → ℂ} (_hX : 3 ≤ X) (_hT : 0 ≤ T)
    (hf : ∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) : 0 ≤ pretDist X T f := by
  unfold pretDist
  refine Real.sInf_nonneg ?_
  rintro r ⟨q, _, _, χ, t, _, rfl⟩
  exact Finset.sum_nonneg fun p hp =>
    pretDist_term_nonneg χ (hf p (Finset.mem_filter.mp hp).2.pos) t

lemma pretDist_le_two_log_log_add :
    ∃ C_m : ℝ, 0 < C_m ∧ ∀ (X T : ℝ) (f : ℕ → ℂ), 6 ≤ X → 0 ≤ T →
      (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) →
      pretDist X T f ≤ 2 * Real.log (Real.log (X / 2)) + C_m := by
  obtain ⟨M_mm, _, C_mert, hCmertPos, _, hMain⟩ :=
    Conjectures.Goldbach.Mertens1874ThreePrimeTheoremsAux.main (Classical.decPred Nat.Prime)
  refine ⟨2 * (|M_mm| + C_mert) + 1, by positivity, ?_⟩
  intro X T f hX hT hf
  have hM3 : 3 ≤ ⌊X / 2⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hMert := (hMain ⌊X / 2⌋₊ hM3).2.1
  have hLogM1 : 1 ≤ Real.log (⌊X / 2⌋₊ : ℝ) := by
    have h3 : (3 : ℝ) ≤ (⌊X / 2⌋₊ : ℝ) := by exact_mod_cast hM3
    have hlog3 : 1 ≤ Real.log 3 := by
      have : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
    exact hlog3.trans (Real.log_le_log (by norm_num) h3)
  have hSumInv : (∑ p ∈ (Finset.Icc 2 ⌊X / 2⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      Real.log (Real.log (X / 2)) + (|M_mm| + C_mert) := by
    have hSumEq :
        (∑ p ∈ (Finset.Icc 2 ⌊X / 2⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
        Finset.sum (@Finset.filter ℕ Nat.Prime (Classical.decPred Nat.Prime) (Finset.Icc 2 ⌊X / 2⌋₊))
          (fun p : ℕ => (1 : ℝ) / (p : ℝ)) := by
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p; simp [Finset.mem_filter]
    have h1 : Finset.sum (@Finset.filter ℕ Nat.Prime (Classical.decPred Nat.Prime) (Finset.Icc 2 ⌊X / 2⌋₊))
        (fun p : ℕ => (1 : ℝ) / (p : ℝ)) ≤
        Real.log (Real.log (⌊X / 2⌋₊ : ℝ)) + M_mm + C_mert / Real.log (⌊X / 2⌋₊ : ℝ) := by
      linarith [(abs_le.mp hMert).2]
    rw [← hSumEq] at h1
    have h2 : C_mert / Real.log (⌊X / 2⌋₊ : ℝ) ≤ C_mert :=
      div_le_self hCmertPos.le hLogM1
    have h3 : Real.log (Real.log (⌊X / 2⌋₊ : ℝ)) ≤ Real.log (Real.log (X / 2)) :=
      Real.log_le_log (by linarith) (Real.log_le_log (by positivity) (Nat.floor_le (by linarith)))
    linarith [le_abs_self M_mm]
  have hLog2X2 : 1 ≤ Real.log (2 * X ^ 2) ^ (1 / 125 : ℝ) := by
    have hge : Real.exp 1 ≤ 2 * X ^ 2 := by
      have : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
      nlinarith
    have hlog : 1 ≤ Real.log (2 * X ^ 2) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hge
    exact Real.one_le_rpow hlog (by norm_num)
  have hMem :
      (∑ p ∈ (Finset.Icc 2 ⌊X / 2⌋₊).filter Nat.Prime,
        (1 - (f p * star ((1 : DirichletCharacter ℂ 1) p) * Complex.exp (-Complex.I * (0 : ℝ) * Real.log p)).re) / (p : ℝ)) ∈
      {r : ℝ | ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Real.log (2 * X ^ 2) ^ (1 / 125 : ℝ) ∧
        ∃ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ T ∧
          r = ∑ p ∈ (Finset.Icc 2 ⌊X / 2⌋₊).filter Nat.Prime,
            (1 - (f p * star (χ p) * Complex.exp (-Complex.I * t * Real.log p)).re) / (p : ℝ)} :=
    ⟨1, le_rfl, by simpa using hLog2X2, 1, 0, by simpa using hT, rfl⟩
  have hBdd : BddBelow {r : ℝ | ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Real.log (2 * X ^ 2) ^ (1 / 125 : ℝ) ∧
      ∃ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ T ∧
        r = ∑ p ∈ (Finset.Icc 2 ⌊X / 2⌋₊).filter Nat.Prime,
          (1 - (f p * star (χ p) * Complex.exp (-Complex.I * t * Real.log p)).re) / (p : ℝ)} := by
    refine ⟨0, ?_⟩
    rintro r ⟨q, _, _, χ, t, _, rfl⟩
    exact Finset.sum_nonneg fun p hp =>
      pretDist_term_nonneg χ (hf p (Finset.mem_filter.mp hp).2.pos) t
  have hLe : pretDist X T f ≤
      ∑ p ∈ (Finset.Icc 2 ⌊X / 2⌋₊).filter Nat.Prime, (2 : ℝ) / (p : ℝ) := by
    refine (csInf_le hBdd hMem).trans (Finset.sum_le_sum fun p hp => ?_)
    have hnorm : ‖f p * star ((1 : DirichletCharacter ℂ 1) p) * Complex.exp (-Complex.I * (0 : ℝ) * Real.log p)‖ ≤ 1 := by
      rw [norm_mul, norm_mul, norm_star]
      have hExp : ‖Complex.exp (-Complex.I * ((0 : ℝ) : ℂ) * (Real.log p : ℂ))‖ = 1 := by simp
      rw [hExp, mul_one]
      exact (mul_le_mul (hf p (Finset.mem_filter.mp hp).2.pos)
        (norm_dirichletChar_le_one (1 : DirichletCharacter ℂ 1) p) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
    have hre : -1 ≤ (f p * star ((1 : DirichletCharacter ℂ 1) p) * Complex.exp (-Complex.I * (0 : ℝ) * Real.log p)).re := by
      linarith [neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hnorm)]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg p)
  have hTwo : (∑ p ∈ (Finset.Icc 2 ⌊X / 2⌋₊).filter Nat.Prime, (2 : ℝ) / (p : ℝ)) =
      2 * ∑ p ∈ (Finset.Icc 2 ⌊X / 2⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
  linarith [hLe, hTwo, hSumInv]

/-! ### 6. Verified Assembly Theorems (`L3` Wave 1 and `L1` Wave 2) -/

/-- Wave 1 Assembly: `PeluseGlobalU2Hyp → MrtGlobalU2Hyp → L3Statement`. -/
theorem l3_of_peluse_and_mrt (hPel : PeluseGlobalU2Hyp) (hMrt : MrtGlobalU2Hyp) :
    L3Statement := by
  unfold L3Statement
  intro B m k P hk hP0 hInj hEval0
  dsimp only [B, m]
  intro hG
  obtain ⟨C_pel, c_pel, hCpelPos, hcPelPos, N_pel, hPelAll⟩ := hPel k P hk hP0 hInj hEval0 hG
  obtain ⟨C_mrt, c_mrt, hCmrtPos, hcMrtPos, M_mrt, hMrtAll⟩ := hMrt
  obtain ⟨C_mert, hCmertPos, hMertAll⟩ := pretDist_le_two_log_log_add
  let c : ℝ := min (c_mrt * c_pel) (c_pel / 2)
  have hcPos : 0 < c := lt_min (mul_pos hcMrtPos hcPelPos) (by linarith)
  let C : ℝ := C_pel * (C_mrt ^ c_pel + Real.exp (c_pel * C_mert / 2))
  have hCPos : 0 < C := mul_pos hCpelPos (add_pos (Real.rpow_pos_of_pos hCmrtPos _) (Real.exp_pos _))
  refine ⟨C, c, hCPos, hcPos, max N_pel (max M_mrt 10), ?_⟩
  intro N hN j f w hTop hBj hf1 hfAll hwAll
  let X : ℕ := polyScale P * N
  let M : ℕ := X / 2
  have hNpel : N_pel ≤ N := (le_max_left _ _).trans hN
  have hNmrt : M_mrt ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN10 : 10 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have h2M : 2 * M = X := two_mul_half_polyScale_mul P N
  have hMge8N : 8 * N ≤ M := by
    have hsc := polyScale_ge_16 P
    have : 16 * N ≤ X := Nat.mul_le_mul_right N hsc
    omega
  have hMmrt : M_mrt ≤ M := hNmrt.trans (by omega)
  have hM80 : 80 ≤ M := by omega
  have hXge160 : (160 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 160 ≤ X by omega)
  have hX2eqM : ((2 * M : ℕ) : ℝ) = (X : ℝ) := by exact_mod_cast h2M
  have hHalfX : (X : ℝ) / 2 = (M : ℝ) := by linarith [show (2 : ℝ) * (M : ℝ) = (X : ℝ) by exact_mod_cast h2M]
  have hLogXpos : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by linarith)
  have hLogMgt1 : 1 < Real.log (M : ℝ) := by
    have h1 : Real.exp 1 < (M : ℝ) :=
      lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 80))
        (by exact_mod_cast hM80)
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h1
  let m_val : ℝ := pretDist (X : ℝ) (Real.log (X : ℝ)) (f j)
  have hmNn : 0 ≤ m_val := pretDist_nonneg (by linarith) hLogXpos hBj.1
  have hmLe : m_val ≤ 2 * Real.log (Real.log (M : ℝ)) + C_mert := by
    rw [← hHalfX]
    exact hMertAll (X : ℝ) (Real.log (X : ℝ)) (f j) (by linarith) hLogXpos hBj.1
  let δ : ℝ := min 1 (C_mrt * Real.exp (-c_mrt * m_val))
  have hδPos : 0 < δ := lt_min zero_lt_one (mul_pos hCmrtPos (Real.exp_pos _))
  have hδLe1 : δ ≤ 1 := min_le_left _ _
  have hFour : ∀ α : ℝ, ‖∑ n ∈ Finset.Icc 1 M, f j n * eC (α * n)‖ ≤ δ * (M : ℝ) := by
    intro α
    rw [min_mul_of_nonneg _ _ (Nat.cast_nonneg M), le_min_iff]
    constructor
    · calc
        ‖∑ n ∈ Finset.Icc 1 M, f j n * eC (α * n)‖
            ≤ ∑ n ∈ Finset.Icc 1 M, ‖f j n * eC (α * n)‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Icc 1 M, (1 : ℝ) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnPos : 0 < n := (Finset.mem_Icc.mp hn).1
            rw [norm_mul, show ‖eC (α * n)‖ = 1 by
              unfold eC
              rw [show 2 * (Real.pi : ℂ) * Complex.I * (α * (n : ℕ) : ℝ) =
                ((2 * Real.pi * (α * (n : ℕ)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
              exact Complex.norm_exp_ofReal_mul_I _]
            simpa using hBj.1 n hnPos
        _ = 1 * (M : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel]; simp
    · have h1 := hMrtAll M hMmrt (f j) hBj hf1 α
      rw [hX2eqM] at h1
      linarith only [h1, show (M : ℝ) * C_mrt * Real.exp (-c_mrt * m_val) =
        C_mrt * Real.exp (-c_mrt * m_val) * (M : ℝ) by ring]
  have hStep := hPelAll N hNpel j f w δ hTop hδPos hδLe1 (fun i n hn _ => hfAll i n hn) hwAll hFour
  have hδPow : δ ^ c_pel ≤ C_mrt ^ c_pel * Real.exp (-c * m_val) := by
    have h1 : δ ^ c_pel ≤ (C_mrt * Real.exp (-c_mrt * m_val)) ^ c_pel :=
      Real.rpow_le_rpow hδPos.le (min_le_right _ _) hcPelPos.le
    rw [Real.mul_rpow hCmrtPos.le (Real.exp_pos _).le, ← Real.exp_mul] at h1
    have hExp : Real.exp (-c_mrt * m_val * c_pel) ≤ Real.exp (-c * m_val) := by
      refine Real.exp_le_exp.mpr ?_
      have hc1 : c ≤ c_mrt * c_pel := min_le_left _ _
      nlinarith only [hc1, hmNn]
    exact h1.trans (mul_le_mul_of_nonneg_left hExp (by positivity))
  have hLogPow : (Real.log (M : ℝ)) ^ (-c_pel) ≤ Real.exp (c_pel * C_mert / 2) * Real.exp (-c * m_val) := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < Real.log (M : ℝ)), ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hc2 : c ≤ c_pel / 2 := min_le_right _ _
    have h1 : Real.log (Real.log (M : ℝ)) * (-c_pel) ≤ c_pel * C_mert / 2 - (c_pel / 2) * m_val := by
      nlinarith only [hmLe, hcPelPos]
    nlinarith only [h1, hc2, hmNn]
  have hSumLe : δ ^ c_pel + (Real.log (M : ℝ)) ^ (-c_pel) ≤
      (C_mrt ^ c_pel + Real.exp (c_pel * C_mert / 2)) * Real.exp (-c * m_val) := by
    linarith only [hδPow, hLogPow,
      show (C_mrt ^ c_pel + Real.exp (c_pel * C_mert / 2)) * Real.exp (-c * m_val) =
        C_mrt ^ c_pel * Real.exp (-c * m_val) + Real.exp (c_pel * C_mert / 2) * Real.exp (-c * m_val) by ring]
  have hFinal :
      ‖∑ z ∈ polyValid P N, w z.2 * ∏ i, f i (polyVal P z i).toNat‖ ≤
      ((polyBox P N).card : ℝ) * C * Real.exp (-c * m_val ^ (1 / (1 : ℝ))) := by
    rw [div_one, Real.rpow_one]
    calc
      _ ≤ ((polyBox P N).card : ℝ) * C_pel * (δ ^ c_pel + (Real.log (M : ℝ)) ^ (-c_pel)) := hStep
      _ ≤ ((polyBox P N).card : ℝ) * C_pel *
            ((C_mrt ^ c_pel + Real.exp (c_pel * C_mert / 2)) * Real.exp (-c * m_val)) :=
          mul_le_mul_of_nonneg_left hSumLe (by positivity)
      _ = ((polyBox P N).card : ℝ) * C * Real.exp (-c * m_val) := by dsimp [C]; ring
  convert hFinal using 2
  · exact Finset.sum_congr
      (by ext z; simp [polyValid, polyBox, polyVal, PolyDeg, Finset.mem_filter]) fun _ _ => rfl
  · rfl
  · dsimp only [m_val, pretDist, X, polyScale, PolyDeg]

/-- Wave 2 Assembly: `PeluseLocalU2Hyp → MrtLocalU2Hyp → L1Statement`. -/
theorem l1_of_peluse_and_mrt (hPel : PeluseLocalU2Hyp) (hMrt : MrtLocalU2Hyp) :
    L1Statement := by
  unfold L1Statement
  intro B m k P hk hP0 hInj hEval0
  dsimp only [B, m]
  intro hG
  have hDposNat : 1 ≤ PolyDeg P := polyDeg_pos hk hP0 hInj hEval0
  have hDposR : (0 : ℝ) < (PolyDeg P : ℝ) := by exact_mod_cast hDposNat
  let ε : ℝ := 1 / (3 * (PolyDeg P : ℝ))
  have hεPos : 0 < ε := by positivity
  obtain ⟨C_pel, c_pel, hCpelPos, hcPelPos, N_pel, hPelAll⟩ :=
    hPel k P hk hP0 hInj hEval0 hG
  obtain ⟨C_mrt, c_mrt, hCmrtPos, hcMrtPos, M_mrt, hMrtAll⟩ := hMrt ε hεPos
  obtain ⟨C_mert, hCmertPos, hMertAll⟩ := pretDist_le_two_log_log_add
  let c : ℝ := min (c_mrt * c_pel) (c_pel / 2)
  have hcPos : 0 < c := lt_min (mul_pos hcMrtPos hcPelPos) (by linarith)
  let C : ℝ := C_pel * (C_mrt ^ c_pel + Real.exp (c_pel * C_mert / 2))
  have hCPos : 0 < C := mul_pos hCpelPos (add_pos (Real.rpow_pos_of_pos hCmrtPos _) (Real.exp_pos _))
  let N_scale : ℕ := (2 * polyScale P) ^ (6 * PolyDeg P)
  refine ⟨C, c, hCPos, hcPos, max N_pel (max M_mrt (max N_scale 10)), ?_⟩
  intro N hN j f w hBj hf1 hfAll hwAll
  let X : ℕ := polyScale P * N
  let M : ℕ := X / 2
  let H : ℕ := ⌊(N : ℝ) ^ (1 / (2 * (PolyDeg P : ℝ)))⌋₊
  have hNpel : N_pel ≤ N := (le_max_left _ _).trans hN
  have hNmrt : M_mrt ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNsc : N_scale ≤ N := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hN10 : 10 ≤ N := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have h2M : 2 * M = X := two_mul_half_polyScale_mul P N
  have hMge8N : 8 * N ≤ M := by
    have hsc := polyScale_ge_16 P
    have : 16 * N ≤ X := Nat.mul_le_mul_right N hsc
    omega
  have hMmrt : M_mrt ≤ M := hNmrt.trans (by omega)
  have hM80 : 80 ≤ M := by omega
  have hNge1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hXge160 : (160 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 160 ≤ X by omega)
  have hX2eqM : ((2 * M : ℕ) : ℝ) = (X : ℝ) := by exact_mod_cast h2M
  have hHalfX : (X : ℝ) / 2 = (M : ℝ) := by linarith [show (2 : ℝ) * (M : ℝ) = (X : ℝ) by exact_mod_cast h2M]
  have hHge1 : 1 ≤ H := Nat.le_floor (Real.one_le_rpow hNge1R (by positivity))
  have hHleM : H ≤ M := by
    have h1 : (H : ℝ) ≤ (N : ℝ) :=
      (Nat.floor_le (by positivity)).trans
        ((Real.rpow_le_rpow_of_exponent_le hNge1R
          (div_le_one_of_le₀ (by linarith [show (1 : ℝ) ≤ (PolyDeg P : ℝ) by exact_mod_cast hDposNat])
            (by positivity))).trans_eq (Real.rpow_one _))
    have h2 : H ≤ N := by exact_mod_cast h1
    omega
  have hHgeMeps : (M : ℝ) ^ ε ≤ (H : ℝ) := by
    have hMleX : (M : ℝ) ≤ (polyScale P : ℝ) * (N : ℝ) := by
      have : M ≤ polyScale P * N := by omega
      exact_mod_cast this
    have hScGe1 : (1 : ℝ) ≤ (polyScale P : ℝ) := by exact_mod_cast (show 1 ≤ polyScale P by have := polyScale_ge_16 P; omega)
    have hPowSc : (2 * (polyScale P : ℝ)) ≤ (N : ℝ) ^ (1 / (6 * (PolyDeg P : ℝ))) := by
      have h1 : ((2 * polyScale P : ℕ) : ℝ) ^ (6 * PolyDeg P) ≤ (N : ℝ) := by exact_mod_cast hNsc
      have h2 := Real.rpow_le_rpow (by positivity) h1 (show 0 ≤ 1 / (6 * (PolyDeg P : ℝ)) by positivity)
      rw [← Real.rpow_natCast (((2 * polyScale P : ℕ) : ℝ)), ← Real.rpow_mul (by positivity)] at h2
      have hExp : ((6 * PolyDeg P : ℕ) : ℝ) * (1 / (6 * (PolyDeg P : ℝ))) = 1 := by
        push_cast; field_simp [hDposR.ne']
      rw [hExp, Real.rpow_one] at h2
      push_cast at h2; exact h2
    have hScPow : (polyScale P : ℝ) ^ ε ≤ (polyScale P : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hScGe1
        (div_le_one_of_le₀ (by linarith [show (1 : ℝ) ≤ (PolyDeg P : ℝ) by exact_mod_cast hDposNat])
          (by positivity))).trans_eq (Real.rpow_one _)
    have h2M : 2 * (M : ℝ) ^ ε ≤ (N : ℝ) ^ (1 / (2 * (PolyDeg P : ℝ))) := by
      calc
        2 * (M : ℝ) ^ ε ≤ 2 * ((polyScale P : ℝ) * (N : ℝ)) ^ ε :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hMleX hεPos.le) (by norm_num)
        _ = (2 * (polyScale P : ℝ) ^ ε) * (N : ℝ) ^ ε := by
            rw [Real.mul_rpow (by positivity) (by positivity)]; ring
        _ ≤ (2 * (polyScale P : ℝ)) * (N : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ (N : ℝ) ^ (1 / (6 * (PolyDeg P : ℝ))) * (N : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_right hPowSc (by positivity)
        _ = (N : ℝ) ^ (1 / (2 * (PolyDeg P : ℝ))) := by
            rw [← Real.rpow_add (by linarith)]
            congr 1; dsimp [ε]; field_simp [hDposR.ne']; ring
    have hlt : (N : ℝ) ^ (1 / (2 * (PolyDeg P : ℝ))) < (H : ℝ) + 1 := Nat.lt_floor_add_one _
    have hH1R : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hHge1
    linarith
  have hLogMgt1 : 1 < Real.log (M : ℝ) := by
    have h1 : Real.exp 1 < (M : ℝ) :=
      lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 80))
        (by exact_mod_cast hM80)
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h1
  let m_val : ℝ := pretDist (X : ℝ) ((X : ℝ) ^ 2) (f j)
  have hmNn : 0 ≤ m_val := pretDist_nonneg (by linarith) (by positivity) hBj.1
  have hmLe : m_val ≤ 2 * Real.log (Real.log (M : ℝ)) + C_mert := by
    rw [← hHalfX]
    exact hMertAll (X : ℝ) ((X : ℝ) ^ 2) (f j) (by linarith) (by positivity) hBj.1
  let δ : ℝ := min 1 (C_mrt * Real.exp (-c_mrt * m_val))
  have hδPos : 0 < δ := lt_min zero_lt_one (mul_pos hCmrtPos (Real.exp_pos _))
  have hδLe1 : δ ≤ 1 := min_le_left _ _
  have hLoc : ∀ α : ℝ,
      ∑ u ∈ Finset.Icc 0 (M - H), ‖∑ h ∈ Finset.Icc 1 H, f j (u + h) * eC (α * ((u + h : ℕ) : ℝ))‖ ≤
        δ * (H : ℝ) * (M : ℝ) := by
    intro α
    have hHMnn : 0 ≤ (H : ℝ) * (M : ℝ) := by positivity
    rw [mul_assoc, min_mul_of_nonneg _ _ hHMnn, le_min_iff]
    constructor
    · calc
        (∑ u ∈ Finset.Icc 0 (M - H), ‖∑ h ∈ Finset.Icc 1 H, f j (u + h) * eC (α * ((u + h : ℕ) : ℝ))‖)
            ≤ ∑ u ∈ Finset.Icc 0 (M - H), ∑ h ∈ Finset.Icc 1 H, ‖f j (u + h) * eC (α * ((u + h : ℕ) : ℝ))‖ :=
              Finset.sum_le_sum fun _ _ => norm_sum_le _ _
        _ ≤ ∑ _u ∈ Finset.Icc 0 (M - H), ∑ _h ∈ Finset.Icc 1 H, (1 : ℝ) := by
            refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun h hh => ?_
            have hpos : 0 < u + h := by have := (Finset.mem_Icc.mp hh).1; omega
            rw [norm_mul, show ‖eC (α * ((u + h : ℕ) : ℝ))‖ = 1 by
              unfold eC
              rw [show 2 * (Real.pi : ℂ) * Complex.I * (α * ((u + h : ℕ) : ℝ) : ℝ) =
                ((2 * Real.pi * (α * ((u + h : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
              exact Complex.norm_exp_ofReal_mul_I _]
            simpa using hBj.1 (u + h) hpos
        _ = ((M - H + 1 : ℕ) : ℝ) * (H : ℝ) := by
            simp [Finset.sum_const, Nat.card_Icc]
        _ ≤ 1 * ((H : ℝ) * (M : ℝ)) := by
            have h1 : ((M - H + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show M - H + 1 ≤ M by omega)
            rw [one_mul, mul_comm]
            exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg H)
    · have h1 := hMrtAll M hMmrt H hHgeMeps hHleM (f j) hBj hf1 α
      rw [hX2eqM] at h1
      linarith only [h1, show (H : ℝ) * (M : ℝ) * C_mrt * Real.exp (-c_mrt * m_val) =
        C_mrt * Real.exp (-c_mrt * m_val) * ((H : ℝ) * (M : ℝ)) by ring]
  have hStep := hPelAll N hNpel j f w δ hδPos hδLe1 (fun i n hn _ => hfAll i n hn) hwAll hLoc
  have hδPow : δ ^ c_pel ≤ C_mrt ^ c_pel * Real.exp (-c * m_val) := by
    have h1 : δ ^ c_pel ≤ (C_mrt * Real.exp (-c_mrt * m_val)) ^ c_pel :=
      Real.rpow_le_rpow hδPos.le (min_le_right _ _) hcPelPos.le
    rw [Real.mul_rpow hCmrtPos.le (Real.exp_pos _).le, ← Real.exp_mul] at h1
    have hExp : Real.exp (-c_mrt * m_val * c_pel) ≤ Real.exp (-c * m_val) := by
      refine Real.exp_le_exp.mpr ?_
      have hc1 : c ≤ c_mrt * c_pel := min_le_left _ _
      nlinarith only [hc1, hmNn]
    exact h1.trans (mul_le_mul_of_nonneg_left hExp (by positivity))
  have hLogPow : (Real.log (M : ℝ)) ^ (-c_pel) ≤ Real.exp (c_pel * C_mert / 2) * Real.exp (-c * m_val) := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < Real.log (M : ℝ)), ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hc2 : c ≤ c_pel / 2 := min_le_right _ _
    have h1 : Real.log (Real.log (M : ℝ)) * (-c_pel) ≤ c_pel * C_mert / 2 - (c_pel / 2) * m_val := by
      nlinarith only [hmLe, hcPelPos]
    nlinarith only [h1, hc2, hmNn]
  have hSumLe : δ ^ c_pel + (Real.log (M : ℝ)) ^ (-c_pel) ≤
      (C_mrt ^ c_pel + Real.exp (c_pel * C_mert / 2)) * Real.exp (-c * m_val) := by
    linarith only [hδPow, hLogPow,
      show (C_mrt ^ c_pel + Real.exp (c_pel * C_mert / 2)) * Real.exp (-c * m_val) =
        C_mrt ^ c_pel * Real.exp (-c * m_val) + Real.exp (c_pel * C_mert / 2) * Real.exp (-c * m_val) by ring]
  have hFinal :
      ‖∑ z ∈ polyValid P N, w z.2 * ∏ i, f i (polyVal P z i).toNat‖ ≤
      ((polyBox P N).card : ℝ) * C * Real.exp (-c * m_val ^ (1 / (1 : ℝ))) := by
    rw [div_one, Real.rpow_one]
    calc
      _ ≤ ((polyBox P N).card : ℝ) * C_pel * (δ ^ c_pel + (Real.log (M : ℝ)) ^ (-c_pel)) := hStep
      _ ≤ ((polyBox P N).card : ℝ) * C_pel *
            ((C_mrt ^ c_pel + Real.exp (c_pel * C_mert / 2)) * Real.exp (-c * m_val)) :=
          mul_le_mul_of_nonneg_left hSumLe (by positivity)
      _ = ((polyBox P N).card : ℝ) * C * Real.exp (-c * m_val) := by dsimp [C]; ring
  convert hFinal using 2
  · exact Finset.sum_congr
      (by ext z; simp [polyValid, polyBox, polyVal, PolyDeg, Finset.mem_filter]) fun _ _ => rfl
  · rfl
  · dsimp only [m_val, pretDist, X, polyScale, PolyDeg]

end

end Conjectures.Goldbach.Ogp07.Common
