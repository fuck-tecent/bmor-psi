import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Channel

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Lift.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open MaynardFiniteRay NumberField CMGold
open scoped nonZeroDivisors
namespace Channel
variable {F D I J : Idl} {r y : R}

theorem characteristic (hd : ¬ D ∣ prin 2) (hy : IsUnit (red D y))
    (J : (Ideal (𝓞 K))⁰) (p : Idl) :
    inClass D y (p*J.val) (fun _ => 1) =
      if generatorResidue J hy.unit p then 1 else 0 := by
  rw [inClass]
  split
  next h =>
    obtain ⟨w,hw,he⟩ := h
    let b := iso.symm w
    have hb : b ∈ gens (p*J.val) := by
      rw [mem_gens,prin,hw]
      simp only [b,RingEquiv.apply_symm_apply,spanI]
    have ht : red D b = red D y := by
      change Ideal.Quotient.mk D (iso (iso.symm w)) = _
      rw [RingEquiv.apply_symm_apply]
      exact he
    rw [sum_eq_single_of_mem b hb,ite_eq_left ht]
    intro a ha e
    exact ite_eq_right (fun h' => e (unique hd hy h' ht
      ((mem_gens.mp ha).trans (mem_gens.mp hb).symm)))
  next h =>
    apply sum_eq_zero
    intro a ha
    refine ite_eq_right ?_
    intro e
    exact h ⟨iso a,(mem_gens.mp ha).symm,e⟩

theorem transfer (h : Channel F D r) (hj : J ≠ 0) (hd : IsCoprime J D) :
    ∃ T : (Ideal (𝓞 K))⁰, IsCoprime T.val D ∧ ∃ u : (O ⧸ D)ˣ, ∀ p : Idl,
      inClass (F*D) r (p*(F*J)) (fun _ => 1) =
        if generatorResidue T u p then 1 else 0 := by
  obtain ⟨E,x,c,hx,hc,he,hE,ht⟩ := h.multiplier
  obtain ⟨M,hm,hM⟩ := h.quotient
  have h₁ : IsCoprime E D := hE.of_isCoprime_of_dvd_right (dvd_mul_left _ _)
  have h₂ (Q : Idl) : prin x * (F*Q) = prin c * (E*Q) := by
    rw [← mul_assoc,ht,mul_assoc]
  obtain ⟨y,hy,hr⟩ := gens_equiv (h₂ M) hc (mem_gens.mpr hm)
  have h₃ : IsUnit (red D y) := by
    rw [unit_red,mem_gens.mp hy]
    exact h₁.mul_left hM
  let T : (Ideal (𝓞 K))⁰ := ⟨E*J,mem_nonZeroDivisors_of_ne_zero (mul_ne_zero he hj)⟩
  refine ⟨T,h₁.mul_left hd,h₃.unit,fun p => ?_⟩
  have eq : prin x * (p*(F*J)) = prin c * (p*T.val) := by
    change _ = prin c * (p*(E*J))
    rw [mul_left_comm (prin x),h₂,mul_left_comm p]
  rw [← characteristic h.distinguish h₃ T p]
  apply gens_swap eq hx hc
  intro a ha b hb hab
  rw [transport hE h.fixed hc ht hab hr]

def count (F D : Idl) (r : R) (J : Idl) (n : ℝ) :=
  ∑ p ∈ ball n, vm p * inClass (F*D) r (p*(F*J)) (fun _ => 1)

theorem control (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℝ in atTop, ∀ {F D : Idl} {r : R},
      Channel F D r → mass D ≤ (Real.log n)^B → ∀ {J : Idl}, J ≠ 0 → IsCoprime J D →
      |count F D r J n - residueDensity D*n| ≤ C*n/(Real.log n)^A := by
  obtain ⟨C,hC,h⟩ := generator_vm_polylog K A B hA hB
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with n hn
  intro F D r hr hd J hj hco
  obtain ⟨T,ht,u,hu⟩ := transfer hr hj hco
  have hmain := hn D hr.modulus hd T ht u
  unfold count
  rw [sum_filter] at hmain
  simpa only [hu,mul_ite,mul_one,mul_zero,ball,idealBall] using hmain

end Channel
end Disc47
