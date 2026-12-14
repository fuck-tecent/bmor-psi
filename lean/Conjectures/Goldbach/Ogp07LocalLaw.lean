import Mathlib
import Conjectures.Goldbach.Ogp07LocalLaw.Part11Assembly

open OgpLaw Conjectures.Goldbach.Ogp07.Common

theorem Conjectures.Goldbach.Ogp07LocalLaw : (by
  classical
  exact
    ∀ (k : ℕ) (P : Fin (k+1) → Polynomial ℤ), 1 ≤ k → P 0 = 0 → Function.Injective P → (∀ i, (P i).eval 0 = 0) →
    let D := Finset.univ.sup (fun i => (P i).natDegree)
    let F := ∀ i j, i ≠ j → (P i-P j).natDegree = D
    let G := ∃ b, ∀ i j, i ≠ b → j ≠ b → i ≠ j → (P i-P b).natDegree ≠ (P j-P b).natDegree
    F ∨ G → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    let S := (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 ⌊(N : ℝ)^(1/(D : ℝ))⌋₊)
    let v := fun (z : ℕ × ℕ) i => (z.1 : ℤ) + (P i).eval (z.2 : ℤ)
    let V := S.filter (fun z => ∀ i, 0 < v z i)
    let L := Real.log (Real.log N)
    ∀ choice : Fin (k+1) → Bool,
    let A := fun z i => if choice i then (v z i).toNat.primeFactorsList.length else (v z i).toNat.primeFactors.card
    ∀ a : Fin (k+1) → ℤ,
    let d := ((k : ℝ)+1)/2
    |L^d * ((V.filter (fun z => ∀ i, (A z i : ℤ) = a i)).card : ℝ)/V.card -
    Real.exp (-(∑ i, ((a i : ℝ)-L)^2)/(2*L))/(2*Real.pi)^d| ≤ C/L^(1/3 : ℝ)) := by
  classical
  intro k P hk h0 hinj he D F G hclass
  have h : Family P := ⟨hk,h0,hinj,he⟩
  by_cases hg : DistinctDegCond P
  · exact local_distinct h hg
  · exact local_full h (Or.resolve_right hclass hg) hg short_phase
