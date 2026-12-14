import Mathlib

/-! The local averages on a short cyclic interval. -/
noncomputable section
namespace ShortAP
open Finset
open scoped BigOperators

variable {q : ℕ} [NeZero q]

def P (f : ZMod q → ℝ) (z : ZMod q) : ℝ :=
  𝔼 d, f (z+d) * f (z-d)

def T (f : ZMod q → ℝ) (z : ZMod q) : ℝ :=
  𝔼 h, 𝔼 k, f (z+h) * f (z+k) * f (z+h+k)

def Δ (w : ZMod q → ℝ) (z : ZMod q) : ℝ := w z - 1

def energy (f : ZMod q → ℝ) : ℝ := 𝔼 z, f z * T f z

def mid (x y : ZMod q) : ZMod q := (x+y) * ((q+1)/2 : ℕ)

def traceSix (w : ZMod q → ℝ) : ℝ :=
  𝔼 x : Fin 6 → ZMod q, ∏ i : Fin 6, w (x i) * Δ w (mid (x i) (x (i+1)))

def density (f : ZMod q → ℝ) : ℝ := 𝔼 z, f z

def countAP (f : ZMod q → ℝ) : ℝ := 𝔼 z, f z * P f z

def errP (w : ZMod q → ℝ) : ℝ := 𝔼 z, (P w z - 1)^2

def errT (w : ZMod q → ℝ) : ℝ := 𝔼 z, (T w z - 1)^2

def signedP (w f : ZMod q → ℝ) : ℝ := 𝔼 z, Δ w z * P f z ^ 2

def signedT (w f : ZMod q → ℝ) : ℝ := 𝔼 z, Δ w z * T f z ^ 2

end ShortAP
