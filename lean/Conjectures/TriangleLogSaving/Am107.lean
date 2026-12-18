import Conjectures.TriangleLogSaving.Am107.ModeBridge

/- Independent proof. Apply the approved unconditional Siegel-Walfisz
theorem to reduced residue classes and also with modulus one. The mass
outside the reduced classes is controlled by subtraction, using
positivity. The primitive sum is evaluated by Mobius inversion.
Exchange the triangular convolution factors and telescope a reciprocal
weight to extract exactly the desired rational mode. -/
theorem Conjectures.TriangleLogSaving.Am107 : (
open MeasureTheory in
open scoped Classical in
let e := fun u : ℝ => Complex.exp (Complex.I*u)
let z := fun n : ℕ => ArithmeticFunction.vonMangoldt n - 1
let S := fun n : ℕ => ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 (n-a), z a*z b

∀ A D : ℝ, 0 < A → 0 < D → ∃ C : ℝ, 0 < C ∧
∀ X a q : ℕ, 3 ≤ X → 1 ≤ a → a < q → Nat.Coprime a q →
 (q:ℝ) ≤ (Real.log X)^A →
 let t := -2*Real.pi*a/q
 let b : ℝ := if Squarefree q then 1/(q.totient:ℝ)^2 else 0
 ‖(∑ n ∈ Finset.Icc 1 X, (S n:ℂ)*e (t*n)/(n:ℂ))/(X:ℂ) -
   (b:ℂ)/(1-e t)‖ ≤ C/(Real.log X)^D
) := by
  exact Mode.extract Mode.sw
