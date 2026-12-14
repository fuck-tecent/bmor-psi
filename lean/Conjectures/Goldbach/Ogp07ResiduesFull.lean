import Mathlib
import Main
import Conjectures.Goldbach.Ogp02GowersShort
import Conjectures.Goldbach.Ogp07ResiduesDistinct.L2PretDist
import Conjectures.Goldbach.Ogp07ResiduesFull.VPResidue

theorem Conjectures.Goldbach.Ogp07ResiduesFull : (by
  classical
  exact
    ∀ (k : ℕ) (P : Fin (k+1) → Polynomial ℤ), 1 ≤ k → P 0 = 0 → Function.Injective P → (∀ i, (P i).eval 0 = 0) →
    let D := Finset.univ.sup (fun i => (P i).natDegree)
    let F := ∀ i j, i ≠ j → (P i-P j).natDegree = D
    let G := ∃ b, ∀ i j, i ≠ b → j ≠ b → i ≠ j → (P i-P b).natDegree ≠ (P j-P b).natDegree
    F → ∃ E : ℝ, 1 ≤ E ∧
    ∀ b : ℕ, 2 ≤ b → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    let S := (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 ⌊(N : ℝ)^(1/(D : ℝ))⌋₊)
    let v := fun (z : ℕ × ℕ) i => (z.1 : ℤ) + (P i).eval (z.2 : ℤ)
    let V := S.filter (fun z => ∀ i, 0 < v z i)
    let L := Real.log (Real.log N)
    ∀ choice : Fin (k+1) → Bool,
    let A := fun z i => if choice i then (v z i).toNat.primeFactorsList.length else (v z i).toNat.primeFactors.card
    ∀ (a : Fin (k+1) → Fin b) (w : ℕ → ℂ), (∀ y, ‖w y‖ ≤ 1) →
    ‖(∑ z ∈ V.filter (fun z => ∀ i, A z i % b = (a i).val), w z.2) - (∑ z ∈ V, w z.2)/(b : ℂ)^(k+1)‖ ≤
    V.card * C * Real.exp (-c*L^(1/E))) := by
  apply Conjectures.Goldbach.Ogp07.ResidueTransfer.solve
  · intro s hs
    obtain ⟨C,c,hC,hc,h⟩ := OGPWindow.High.all_orders s hs
    refine ⟨C,c,hC,hc,?_⟩
    intro M f hM hf h1
    simpa only [div_one, Real.rpow_one] using h M f hM hf h1
  · exact Conjectures.Goldbach.Ogp07.L2.pretDistConstRoot_of_grh
      (fun Q _ χ s h1 h2 h0 => LFunction_eq_zero_re Q χ s h1 h2 h0)
