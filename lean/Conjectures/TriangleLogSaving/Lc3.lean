import Conjectures.TriangleLogSaving.Lc3.TaggedLC
import Conjectures.TriangleLogSaving.Lc3.PrimeCountLC
import Main

theorem Conjectures.TriangleLogSaving.Lc3 :
open scoped Classical in
∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ M : ℕ, m₀ ≤ M →
let H : ℕ := 2^M
let N := 4*H
let G := Finset.range H
let n := fun x : ℕ => N/2+2*x+1
let P := G.filter fun x => (n x).Prime
let R := G.filter fun x => N < (n x).minFac^4
let a : ℝ := 23/1000
let C := (G.filter fun x => (N:ℝ)^a < ((n x).minFac:ℝ)) \ (R \ P)
let B := 2*((⌊(Real.log N)^((1:ℝ)/10)⌋₊ - 1)/2)+1
let m := M/B
let tag := fun (x : ℕ) (j : Fin m) =>
 decide (B < 2*((Finset.range B).filter fun i => x.testBit (j.val*B+i) = true).card)
let Ω := (Finset.univ : Finset ((Fin m → Bool) → Fin 73))
let S := fun τ : (Fin m → Bool) → Fin 73 => G.filter fun x =>
 (n x + 73 - (τ (tag x)).val) % 73 ∈ ({1,3,5} : Finset ℕ)
0 < C.card ∧ |(((Ω.sup fun τ => (S τ ∩ C).card) : ℕ):ℝ)/C.card - 3/72| < ε :=
  LC3.exact_frozen (LC3.tagged LFunction_eq_zero_re)
