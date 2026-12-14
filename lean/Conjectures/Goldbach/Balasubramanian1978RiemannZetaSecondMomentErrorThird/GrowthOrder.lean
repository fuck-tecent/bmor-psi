import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.RCLike
import Conjectures.Goldbach.Balasubramanian1978RiemannZetaSecondMomentErrorThird.Asymptotics

/- Derived from TauCeti.Analysis.Complex.GrowthOrder at v4.36.0.
Adapted to the project module layout for this proof. Apache License 2.0; see the entry file.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Authors: The Tau Ceti contributors
-/
section
open Complex Filter Asymptotics Bornology Topology
namespace TauCeti
def OrderLE (f : ℂ → ℂ) (A : ℝ) : Prop :=
  ∀ A' > A, f =O[cobounded ℂ] fun s ↦ Real.exp (‖s‖ ^ A')
variable {f g : ℂ → ℂ} {A B : ℝ}
namespace OrderLE
theorem mono (h : OrderLE f A) (hAB : A ≤ B) : OrderLE f B :=
  fun A' hA' ↦ h A' (hAB.trans_lt hA')
end OrderLE
@[simp]
theorem orderLE_const (c : ℂ) (A : ℝ) : OrderLE (fun _ ↦ c) A := fun A' _ ↦
  (isBigO_const_one ℝ c _).trans <| isBigO_of_le _ fun s ↦ by
    simpa using Real.one_le_exp (Real.rpow_nonneg (norm_nonneg s) A')
namespace OrderLE
theorem add (hf : OrderLE f A) (hg : OrderLE g A) : OrderLE (fun s ↦ f s + g s) A :=
  fun A' hA' ↦ (hf A' hA').add (hg A' hA')
theorem neg (hf : OrderLE f A) : OrderLE (fun s ↦ -f s) A :=
  fun A' hA' ↦ (hf A' hA').neg_left
theorem sub (hf : OrderLE f A) (hg : OrderLE g A) : OrderLE (fun s ↦ f s - g s) A :=
  fun A' hA' ↦ (hf A' hA').sub (hg A' hA')
theorem mul (hf : OrderLE f A) (hg : OrderLE g A) : OrderLE (fun s ↦ f s * g s) A := by
  intro A' hA'
  have h₁ : A < (A + A') / 2 := by linarith
  have h₂ : (A + A') / 2 < A' := by linarith
  refine ((hf _ h₁).mul (hg _ h₁)).trans <|
    (isBigO_exp_mul_norm_rpow 2 h₂).congr_left fun s ↦ ?_
  rw [← Real.exp_add, two_mul]
theorem const_mul (hf : OrderLE f A) (c : ℂ) : OrderLE (fun s ↦ c * f s) A :=
  (orderLE_const c A).mul hf
theorem pow (hf : OrderLE f A) (n : ℕ) : OrderLE (fun s ↦ f s ^ n) A := by
  induction n with
  | zero => simp
  | succ n ih => simpa [pow_succ] using ih.mul hf
end OrderLE
end TauCeti
