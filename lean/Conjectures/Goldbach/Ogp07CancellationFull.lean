import Mathlib
import Conjectures.Goldbach.Ogp02GowersShort
import Conjectures.Goldbach.Ogp07CancellationFull.VPFinal

theorem Conjectures.Goldbach.Ogp07CancellationFull : (by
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
    ∃ E : ℝ, 1 ≤ E ∧
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    let S := (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 ⌊(N : ℝ)^(1/(D : ℝ))⌋₊)
    let v := fun (z : ℕ × ℕ) i => (z.1 : ℤ) + (P i).eval (z.2 : ℤ)
    let V := S.filter (fun z => ∀ i, 0 < v z i)
    let L := Real.log (Real.log N)
    let X := (16+2*∑ i, ∑ a ∈ Finset.range (D+1), ((P i).coeff a).natAbs : ℕ) * N
    ∀ (j : Fin (k+1)) (f : Fin (k+1) → ℕ → ℂ) (w : ℕ → ℂ),
    (∀ i, i ≠ j → (P j - P i).natDegree = D) → B (f j) → f j 1 = 1 → (∀ i n, 0 < n → ‖f i n‖ ≤ 1) → (∀ y, ‖w y‖ ≤ 1) →
    ‖∑ z ∈ V, w z.2 * ∏ i, f i (v z i).toNat‖ ≤ S.card * C * Real.exp (-c*(m X (Real.log X) (f j))^(1/E))) := by
  apply Conjectures.Goldbach.Ogp07.Peluse.Varied.ready
  intro s hs
  obtain ⟨C,c,hC,hc,h⟩ := OGPWindow.High.all_orders s hs
  refine ⟨C,c,hC,hc,?_⟩
  intro M f hM hf h1
  simpa only [div_one, Real.rpow_one] using h M f hM hf h1
