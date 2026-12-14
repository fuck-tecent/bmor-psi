import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Resolving

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Cancellation.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open Residues Real MaynardFiniteRay

namespace Channel

variable {s t : Finset Idl} {F D J : Idl} {r z : R} {L m B : ℝ} {n : ℕ}

def centre (F D : Idl) (r z : R) (J : Idl) (L m : ℝ) (s : Finset Idl) :=
  ∑ p ∈ band L m, ell p * inClass (F*D) r (p*(F*J)) (Residues.test s z)

theorem centre_eq (hc : IsCoprime (F*D) (md s))
    (hs : Primes s) (hf : Avoid s F) (hj : Avoid s J)
    (hp : ∀ p ∈ band L m, Avoid s p) (r z : R)
    [Fintype (O ⧸ md s)] :
    centre F D r z J L m s =
      ∑ u : O ⧸ md s, kernel s z (rep _ u) * window F (D*md s) (merge hc r u) J L m := by
  rw [centre]
  simp only [window,Finset.mul_sum]
  rw [sum_comm (s:=univ)]
  apply sum_congr rfl
  intro p h
  have he : inClass (F*D) r (p*(F*J)) (Residues.test s z) =
      inClass (F*D) r (p*(F*J)) (kernel s z) := by
    apply sum_congr rfl
    intro a ha
    have hg := Avoid.mul hs (hp _ h) (Avoid.mul hs hf hj)
    rw [← mem_gens.mp ha] at hg
    rw [test_unit hs hg.good]
  rw [he,resolve hc,Finset.mul_sum]
  apply sum_congr rfl
  intro u _
  rw [mul_left_comm, mul_assoc F D]

theorem cancellation (h : Channel F D r) (hs : Primes s) (hn : s.Nonempty)
    (hc : IsCoprime (F*D) (md s)) (hf : Avoid s F)
    (hj : IsCoprime J (D*md s)) (hj' : J ≠ 0) (ht : Avoid s J)
    (hp : ∀ p ∈ band L m, Avoid s p) (hz : Good s z)
    (ha : Accurate L n B) (hd : mass (D*md s) ≤ exp (B * log L)) (hm : L ≤ m) :
    |centre F D r z J L m s| ≤ mass (md s) * (exp m * loss L n) := by
  have := red_finite hs.nz
  let := Fintype.ofFinite (O ⧸ md s)
  let v := residueDensity (D*md s) * (exp m - exp L)
  let W (u : O ⧸ md s) := window F (D*md s) (merge hc r u) J L m
  let K (u : O ⧸ md s) := kernel s z (rep _ u)
  have hzero : ∑ u, K u = 0 := kernel_null hs hn z
  have he : centre F D r z J L m s = ∑ u, K u * (W u - v) := by
    simp only [mul_sub,sum_sub_distrib,← Finset.sum_mul,hzero,zero_mul,sub_zero]
    exact centre_eq hc hs hf ht hp r z
  have hbound (u : O ⧸ md s) (_ : u ∈ univ) :
      |K u * (W u-v)| ≤ exp m * loss L n := by
    by_cases eq : K u = 0
    · rw [eq,zero_mul,abs_zero]
      exact mul_nonneg (exp_pos _).le (loss_pos _ _).le
    obtain ⟨h₁,h₂⟩ := merge_ok hc r u
    have hu : IsUnit (red (md s) (merge hc r u)) := by
      rw [h₂]
      simpa only [red_rep] using kernel_support hs hz (a:=rep _ u) eq
    have hw : |W u-v| ≤ exp m * loss L n :=
      ha m hm (h.lift hs.nz h₁ hu) hd hj' hj
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (kernel_small hs hz _)).trans hw
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hbound).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,red_card,mass]

end Channel
end Disc47
