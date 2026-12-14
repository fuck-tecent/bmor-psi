import Conjectures.EmberEdisonNumberTheory.FrontierDigitRestrictedPrimeSum.Goldbach.DigitsDefs
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.ModelMajorAux2

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DigitsMomentAuxStep (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset Filter
open Goldbach.Digits
open scoped Classical

noncomputable section

namespace DigitsMoment

theorem sum_range_mul_eq {M : Type*} [AddCommMonoid M] (F : ℕ → M) (D g : ℕ) :
    ∑ ℓ ∈ range (D * g), F ℓ = ∑ c ∈ range g, ∑ x ∈ range D, F (D * c + x) := by
  induction g with
  | zero => simp
  | succ g ih =>
    have h : D * (g + 1) = D * g + D := by ring
    rw [h, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem digitSum_add_nat (g b k : ℕ) (θ : ℝ) (c : ℕ) :
    digitSum g b k (θ + c) = digitSum g b k θ := by
  unfold digitSum
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have h : (a : ℝ) * (θ + c) = ((a * c : ℕ) : ℝ) + (a : ℝ) * θ := by push_cast; ring
  rw [h, ModelMajor.e_natCast_add]

theorem digitSum_zero (g b : ℕ) (θ : ℝ) : digitSum g b 0 θ = 1 := by
  simp [digitSum, digitSet, e]

theorem digitSum_succ (hs : dg_split) (g b k : ℕ) (α : ℝ) :
    digitSum g b (k + 1) α = digitPoly g b α * digitSum g b k ((g : ℝ) * α) := by
  have h := hs g b 1 k α
  rw [Nat.add_comm k 1, h.1, h.2, pow_one]

theorem norm_step_rpow (hs : dg_split) (g b k D c x : ℕ) (hg : 0 < g) (hD : 0 < D) (p : ℝ) :
    ‖digitSum g b (k + 1) (((D * c + x : ℕ) : ℝ) / ((D * g : ℕ) : ℝ))‖ ^ p =
      ‖digitSum g b k ((x : ℝ) / (D : ℝ))‖ ^ p *
        ‖digitPoly g b (((c : ℝ) + (x : ℝ) / (D : ℝ)) / g)‖ ^ p := by
  have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hθ : ((D * c + x : ℕ) : ℝ) / ((D * g : ℕ) : ℝ) =
      ((c : ℝ) + (x : ℝ) / (D : ℝ)) / g := by
    push_cast
    field_simp
  have hgθ : (g : ℝ) * (((c : ℝ) + (x : ℝ) / (D : ℝ)) / g) = (x : ℝ) / (D : ℝ) + c := by
    field_simp
    ring
  rw [digitSum_succ hs, hθ, hgθ, digitSum_add_nat, norm_mul,
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _), mul_comm]

theorem sum_step (hs : dg_split) (g b k D : ℕ) (hg : 0 < g) (hD : 0 < D) (p : ℝ) :
    ∑ ℓ ∈ range (D * g), ‖digitSum g b (k + 1) ((ℓ : ℝ) / ((D * g : ℕ) : ℝ))‖ ^ p =
      ∑ x ∈ range D, ‖digitSum g b k ((x : ℝ) / (D : ℝ))‖ ^ p *
        ∑ c ∈ range g, ‖digitPoly g b (((c : ℝ) + (x : ℝ) / (D : ℝ)) / g)‖ ^ p := by
  refine (sum_range_mul_eq _ D g).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  exact norm_step_rpow hs g b k D c x hg hD p

end DigitsMoment

end
end Goldbach
