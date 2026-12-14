import Mathlib

/-! Definitions for the discrete Fourier lower bound. -/

noncomputable section
namespace TFI
open Finset

def FT {q : ℕ} [NeZero q] (v : ZMod q → ℂ) (j : ZMod q) : ℂ :=
  ∑ a, v a * ZMod.stdAddChar (j*a)

def A {q : ℕ} [NeZero q] (v : ZMod q → ℂ) : ℝ := ∑ a, ‖v a‖^2

def Ts (K : ℕ) : Finset ℕ := (Icc (K^35) (2*K^35)).filter Nat.Prime

def arcJ (K q : ℕ) : ℕ := 16*K^80*q*(∏ t ∈ Ts K, t)

def width (K J : ℕ) : ℕ := J / (16*K^80)

abbrev ArcIndex := Σ _ : ℕ, ℕ × ℕ

def arcDom (K J : ℕ) : Finset ArcIndex :=
  (Ts K).sigma fun t => Ico 1 t ×ˢ range (width K J)

def arcPoint (J : ℕ) (v : ArcIndex) : ZMod J :=
  ((v.2.1 * (J/v.1) + v.2.2 : ℕ) : ZMod J)

def arcSet (K J : ℕ) : Finset (ZMod J) :=
  (arcDom K J).image (arcPoint J)

def shift {J q : ℕ} (α : ZMod J) (j : ZMod q) : ZMod J :=
  α + ((J/q:ℕ) : ZMod J) * j.val

def arcOrbit (K q : ℕ) [NeZero q] {J : ℕ} (α : ZMod J) : Finset (ZMod q) :=
  univ.filter fun j => shift α j ∈ arcSet K J

def cOrb (K q : ℕ) [NeZero q] {J : ℕ} (α : ZMod J) : ℝ :=
  (arcOrbit K q α).card

end TFI
