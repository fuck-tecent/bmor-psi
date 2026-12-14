import Mathlib
import Main
import Conjectures.Goldbach.Ogp07ResiduesDistinct.L1Interface
import Conjectures.Goldbach.Ogp07ResiduesDistinct.MrtLocalMain
import Conjectures.Goldbach.Ogp07ResiduesDistinct.PeluseLocalMain
import Conjectures.Goldbach.Ogp07ResiduesDistinct.L2Main

theorem Conjectures.Goldbach.Ogp07ResiduesDistinct :
(by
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
    V.card * C * Real.exp (-c*L^(1/E))) :=
  Conjectures.Goldbach.Ogp07.L2.l2_of_grh_and_l1
    (fun Q _ χ s h1 h2 h0 => LFunction_eq_zero_re Q χ s h1 h2 h0)
    (Conjectures.Goldbach.Ogp07.Common.l1_of_peluse_and_mrt
      Conjectures.Goldbach.Ogp07.Endgame.peluse_local_u2_proved
      Conjectures.Goldbach.Ogp07.MrtLocal.mrt_local_u2_proved)
