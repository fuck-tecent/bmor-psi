import Mathlib

namespace TFI.Rig

noncomputable section

variable {q : ℕ} [Fact q.Prime]

def χ (z : ZMod q) : ℝ := (quadraticChar (ZMod q) z : ℤ)

def δ (a z : ZMod q) : ℝ := if z = a then 1 else 0

def dwt (a : ZMod q) : ℝ := if a = 0 then 1 else 2

def D (a z : ZMod q) : ℝ := 1 + χ z - dwt a * δ a z

def G (a : ZMod q) (μ : ℝ) (C : ZMod q → ℝ) (z : ZMod q) : ℝ :=
  if z = 0 then 0 else C z - μ * D a z

def A (g : ZMod q → ℝ) (h : ZMod q) : ℝ := ∑ z, g z * g (z - h)

structure Data (a : ZMod q) (μ H : ℝ) (C : ZMod q → ℝ) : Prop where
  mu : 0 ≤ μ
  one : 1 ≤ H
  mu_le : μ ≤ H
  sq : a = 0 ∨ χ a = 1
  supp : ∀ z, z ≠ 0 → χ z ≠ 1 → C z = 0
  miss : |C a| ≤ 2
  mass : (∑ z, C z) = μ * ∑ z, D a z
  err : ∀ h, h ≠ 0 → |A C h - μ ^ 2 * A (D a) h| ≤ H

def Y (z h : ZMod q) : ℝ := χ (z + h) + χ (z - h)

def L (g : ZMod q → ℝ) (h : ZMod q) : ℝ := ∑ z, g z * Y z h

def nrm (g : ZMod q → ℝ) : ℝ := Real.sqrt (∑ z, g z ^ 2)

def supp (g : ZMod q → ℝ) : Prop := ∀ z, χ z ≠ 1 → g z = 0

def spike (a : ZMod q) (t : ℝ) (h : ZMod q) : ℝ :=
  if h = 0 then -2 * t else 2 * t * (δ a h + δ (-a) h)

def R (a : ZMod q) (t : ℝ) (g : ZMod q → ℝ) (h : ZMod q) : ℝ :=
  L g h - spike a t h

structure Normal (a : ZMod q) (t r : ℝ) (g : ZMod q → ℝ) : Prop where
  pos : 0 ≤ r
  sq : a = 0 ∨ χ a = 1
  support : supp g
  mass : (∑ z, g z) = -t
  miss : |g a| ≤ 2 * r
  miss0 : a = 0 → |t| ≤ 2 * r
  coarse : nrm g ^ 2 + (t - 1) ^ 2 ≤ 1 + ((q : ℝ) + 8) * r
  zero : L g 0 = -2 * t
  shift : ∀ h, h ≠ 0 → |R a t g h - dwt a * (g (a+h) + g (a-h)) +
    t * (g h + g (-h)) + A g h| ≤ r

end

end TFI.Rig
