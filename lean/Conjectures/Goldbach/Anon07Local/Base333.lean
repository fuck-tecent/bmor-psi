import Mathlib
import Main
import Conjectures.Goldbach.Ogp00Additive
import Conjectures.Goldbach.Anon07Local.Joint2DDyadicHelpers
import Conjectures.Goldbach.Anon07Local.DischargedInputs

/- The joint additive function model, inversion and Elliott inputs are from
OurGoldbachProofs/anon-manuscript project 00 (Apache-2.0), as verified
in Ogp00Additive and Ogp00Joint. The progression here is n, n + y^2. -/
noncomputable section
open Finset Filter Real MeasureTheory AllScalesEPSElliott
open scoped Classical SchwartzMap FourierTransform
namespace Sq333
def U (X : ℕ) : ℝ := log (log X)
def v (X : ℕ) : ℝ := (U X) ^ (1/64 : ℝ)
def R (X : ℕ) : ℝ := (U X) ^ (15/32 : ℝ)
def cut (X : ℕ) : ℕ := ⌊(X : ℝ) ^ (1 / (v X)^2 : ℝ)⌋₊
def band (X h : ℕ) : Finset ℕ := (cut X).primesLE.filter (fun p => ¬ p ∣ h)
def val (n : ℕ) : ℤ := primeCountVal .total n
def subval (X h n : ℕ) : ℤ := primeBandCount .total (band X h) n
def P (a : ℝ) (n : ℕ) : ℂ := additiveChar a (val n)
def F (f : ℕ → ℂ) (X : ℕ) (b : ℝ) : ℂ := ∑ n ∈ Icc 1 X, f n * additiveChar b (n : ℤ)
def W (Y : ℕ) (b : ℝ) : ℂ := ∑ y ∈ Icc 1 Y, additiveChar b ((y^2 : ℕ) : ℤ)
end Sq333
end
