import Mathlib
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L1Interface
import Conjectures.Goldbach.Ogp07ReplaceDistinct.MrtMain
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L4Main
import Conjectures.Goldbach.Ogp07ReplaceDistinct.PeluseGlobalMain

theorem Conjectures.Goldbach.Ogp07ReplaceDistinct :
(by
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
    ‖∑ z ∈ V, w z.2 * ((∏ i, f i (v z i).toNat) - (∏ i, g i (v z i).toNat))‖ ≤ S.card * C * Real.exp (-c*L^(1/E))) :=
  Conjectures.Goldbach.Ogp07.L4.l4_of_peluse_mv_halasz
    Conjectures.Goldbach.Ogp07.Endgame.peluse_global_u2_proved
    Conjectures.Goldbach.Ogp07.Mrt.mv_minor_arc_proved
    Conjectures.Goldbach.Ogp07.Mrt.halasz_mean_value_proved
