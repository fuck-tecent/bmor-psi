import Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation

open Finset ChowlaPoolTypeI
open scoped Classical
noncomputable section
namespace ASingle

def Typical (ε : ℝ) (H k n : ℕ) : Prop :=
  3 * k ≤ ((range (poolB ε H)).filter (fun j => hitH ε H j n)).card

structure Good (ε : ℝ) (H : ℕ) (F σ : ℕ → ℂ) : Prop where
  zero : F 0 = 0
  bd : ∀ n, ‖F n‖ ≤ 1
  weight : ∀ p, ‖σ p‖ ≤ 1
  mul : ∀ j < poolB ε H, ∀ p ∈ poolH ε H j, ∀ t : ℕ, p.Coprime t → F (p * t) = σ p * F t

def twist (σ : ℕ → ℂ) (a : ℕ) : ℂ := ∏ p ∈ a.primeFactors, σ p

structure Extract {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k) (F σ G : ℕ → ℂ) : Prop where
  zero : F 0 = 0
  bd : ∀ n, ‖F n‖ ≤ 1
  weight : ∀ p, ‖σ p‖ ≤ 1
  tail : ∀ t, ‖G t‖ ≤ 1
  supp : ∀ v, F v ≠ 0 → ∀ i : Fin k, 1 ≤ ((P.pool i).filter (fun p => p ∣ v)).card
  fac : ∀ a ∈ ChowlaMinor.prodSet P, ∀ t : ℕ, 1 ≤ t → a.Coprime t →
    F (a * t) = twist σ a * G t

def masked (ε : ℝ) (H : ℕ) (F : ℕ → ℂ) (J Avoid : Finset ℕ) (v : ℕ) : ℂ :=
  if (∀ j ∈ J, hitH ε H j v) ∧ (∀ j ∈ Avoid, ¬ hitH ε H j v) then F v else 0

end ASingle
