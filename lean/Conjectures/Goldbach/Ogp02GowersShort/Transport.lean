import Conjectures.Goldbach.Ogp02GowersShort.Cubes
import Conjectures.Goldbach.Ms02ZeroExtendedCyclicGowersCubeAndPolyTwist

noncomputable section
namespace OGPWindow
open Finset
open scoped Classical

theorem transfer {s X R : ℕ} [NeZero R] (hs : 2 ≤ s) (hX : 1 ≤ X)
    (hR : 4*X < R) (f : ℕ → ℂ) :
    total s X f = cyclicTotal s (zeroMod (R := R) X f) := by
  rw [integer_total]
  have ht := Conjectures.Goldbach.Ms02ZeroExtendedCyclicGowersCubeAndPolyTwist s X R hs hX hR
  dsimp only at ht
  unfold integerTotal cyclicTotal box factor vertex support zeroMod
  convert ht.1 f using 1 <;> congr!

theorem transfer_card {s X R : ℕ} [NeZero R] (hs : 2 ≤ s) (hX : 1 ≤ X)
    (hR : 4*X < R) :
    ((cubes s X).card : ℂ) = cyclicTotal s (zeroMod (R := R) X (fun _ => 1)) := by
  rw [← transfer hs hX hR]
  simp [total,weight]

theorem polynomial_invariance {s X : ℕ} (hs : 2 ≤ s) (hX : 1 ≤ X)
    (f : ℕ → ℂ) (P : Polynomial ℝ) (hP : P.natDegree < s) :
    U s X (fun n => f n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((P.eval (n : ℝ) : ℝ) : ℂ)))
      = U s X f := by
  have : NeZero (5*X) := ⟨by omega⟩
  have ht := Conjectures.Goldbach.Ms02ZeroExtendedCyclicGowersCubeAndPolyTwist
    s X (5*X) hs hX (by omega)
  dsimp only at ht
  unfold U
  rw [integer_total,integer_total]
  have he : integerTotal s X (fun n =>
      f n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((P.eval (n : ℝ) : ℝ) : ℂ))) =
      integerTotal s X f := by
    unfold integerTotal box factor vertex support
    convert ht.2 f P hP using 1 <;> congr!
  rw [he]

end OGPWindow
