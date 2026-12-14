import Conjectures.Goldbach.Anon03Single.AsDefs

open Finset ArithmeticFunction ChowlaPoolTypeI
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace ASingle.TI

def rc (r v : ℕ) : ℝ :=
  ∑ d ∈ r.divisors, if d ∣ v then (moebius (r / d) : ℝ) * (d : ℝ) else 0

def kern (r p q : ℕ) : ℝ :=
  ∑ d ∈ r.divisors, if p % d = q % d then (d : ℝ) else 0

def rough (z W h : ℕ) : Finset ℕ :=
  (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d)

def smooth (z S h : ℕ) : Finset ℕ :=
  (Icc 1 S).filter (fun s => ChowlaCore.isSmooth z s ∧ s.Coprime h)

abbrev Ix := ℕ × ℕ × ℕ × ℕ

def box (z S W h : ℕ) : Finset Ix :=
  smooth z S h ×ˢ smooth z S h ×ˢ rough z W h ×ˢ rough z W h

def scale (i : Ix) : ℕ := i.1 * i.2.1 * i.2.2.1 * i.2.2.2

def wt (i : Ix) : ℝ := (liouville i.1 : ℝ) * (moebius i.2.1 : ℝ) *
  (moebius i.2.2.1 : ℝ) * (moebius i.2.2.2 : ℝ)

def amp (z S W h p r : ℕ) : ℝ :=
  ∑ i ∈ box z S W h, if p.Coprime (scale i) ∧ r ∣ scale i then wt i / (scale i : ℝ) else 0

def endpt (X h p : ℕ) : ℕ := (X - 1 - h) / p

def big (R Q : ℕ) (a : ℕ → ℕ → ℝ) (h p t : ℕ) : ℝ :=
  ∑ r ∈ Ioc R Q, a p r * rc r (p*t+h)

def bil (X h : ℕ) (P : Finset ℕ) (σ G : ℕ → ℂ) (K : ℕ → ℕ → ℝ) : ℂ :=
  ∑ p ∈ P, ∑ t ∈ Icc 1 (endpt X h p), σ p * G t * (K p t : ℂ)

def combos (z S W h X : ℕ) (F : ℕ → ℂ) : ℂ :=
  ∑ i ∈ box z S W h, (wt i : ℂ) *
    ∑ m ∈ Ioc 0 ((X - 1) / scale i), F (scale i * m - h)

def HitOne (P : Finset ℕ) (F σ G : ℕ → ℂ) : Prop :=
  F 0 = 0 ∧ (∀ n, ‖F n‖ ≤ 1) ∧ (∀ n, ‖σ n‖ ≤ 1) ∧ (∀ n, ‖G n‖ ≤ 1) ∧
  (∀ v, F v ≠ 0 → ∃ p ∈ P, p ∣ v) ∧
  ∀ p ∈ P, ∀ t : ℕ, 1 ≤ t → p.Coprime t → F (p*t) = σ p * G t

def roughD (z W h : ℕ) : ℝ := ∑ d ∈ rough z W h, (moebius d : ℝ) / (d : ℝ)

def Lg (X : ℕ) : ℝ := 1 + Real.log X
def Zed (ε : ℝ) (H : ℕ) : ℕ := ⌊Real.exp ((Real.log H) ^ (1/2 - ε/16))⌋₊
def Cut (ε : ℝ) (H : ℕ) : ℕ := ⌊Real.exp ((Real.log H) ^ (1 - ε/16))⌋₊
def Wall (X : ℕ) : ℕ := ⌈(X:ℝ) ^ (1/40 : ℝ)⌉₊

end ASingle.TI
