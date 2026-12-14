import Conjectures.Goldbach.Anon03Single.AsIDefs

open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace ASingle.TI

def first (z S W h X : ℕ) (F : ℕ → ℂ) : ℝ :=
  let P₁ := (Icc 1 z).filter (fun p => p.Prime ∧ p.Coprime h)
  ∑ s ∈ smooth z S h, ∑ d₁ ∈ rough z W h, ∑ d₂ ∈ rough z W h,
    (liouville s : ℝ) * (moebius d₁ : ℝ) * (moebius d₂ : ℝ) *
      ∑ m ∈ Ioc 0 ((X - 1) / (s * d₁ * d₂)),
        if m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ W < d₁ * d₂ * m then
          (F ((s * d₁ * d₂) * m - h)).re
        else 0

def repr (P : Finset ℕ) (σ G : ℕ → ℂ) (v : ℕ) : ℂ :=
  ∑ p ∈ P, if p ∣ v ∧ 1 ≤ v then
    σ p * (G (v/p) / ((1 + ((P.filter (fun w => w ∣ v/p)).card:ℕ):ℕ) : ℂ)) else 0

def divwt (P : Finset ℕ) (G : ℕ → ℂ) (t : ℕ) : ℂ :=
  G t / ((1 + ((P.filter (fun w => w ∣ t)).card:ℕ):ℕ) : ℂ)

def tailSet (z S X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter (fun n => S ≤ ChowlaCore.smoothPart z n)

end ASingle.TI
