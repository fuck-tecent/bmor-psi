import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Bessel

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Bilinear.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

namespace Residues

variable {I : Idl} {s : Finset Idl} {X Y : Type*}
    {A : Finset X} {B : Finset Y} {w : X → ℝ} {v : Y → ℝ}
    {x : X → R} {y z : Y → R}

theorem mean_cauchy (hi : I ≠ 0) (f g : R → ℝ) :
    (mean I (fun a => f a * g a))^2 ≤
      mean I (fun a => f a ^ 2) * mean I (fun a => g a ^ 2) := by
  have := red_finite hi
  let := Fintype.ofFinite (O ⧸ I)
  rw [mean_eq hi,mean_eq hi,mean_eq hi,mul_pow,mul_mul_mul_comm (invN I) _ (invN I),← sq]
  exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq _
    (fun r => f (rep I r)) (fun r => g (rep I r))) (sq_nonneg _)

theorem energy_nonneg (hs : Primes s) (hx : ∀ i ∈ A, Good s (x i)) (w : X → ℝ) :
    0 ≤ energy A w x s := by
  rw [← packet_square A w hs hx]
  exact (mean _).nonneg _ fun _ => sq_nonneg _

theorem energy_congr (hy : ∀ j ∈ B, Good s (y j)) (hz : ∀ j ∈ B, Good s (z j))
    (he : ∀ p ∈ s, ∀ i ∈ B, ∀ j ∈ B,
      red p (y i) = red p (y j) ↔ red p (z i) = red p (z j)) (v : Y → ℝ) :
    energy B v y s = energy B v z s := by
  apply sum_congr rfl
  intro i hi
  apply congrArg (v i * ·)
  unfold packet
  apply congrArg (mass (md s) * ·)
  apply sum_congr rfl
  intro j hj
  apply congrArg (v j * ·)
  apply prod_congr rfl
  intro p hp
  rw [centred_at (hy i hi p hp),centred_at (hz i hi p hp),he p hp i hi j hj]

def corr (A : Finset X) (B : Finset Y) (w : X → ℝ) (v : Y → ℝ)
    (x : X → R) (z : Y → R) (s : Finset Idl) :=
  ∑ i ∈ A, w i * ∑ j ∈ B, v j * kernel s (z j) (x i)

theorem corr_sq (hs : Primes s) (hx : ∀ i ∈ A, Good s (x i))
    (hz : ∀ j ∈ B, Good s (z j)) (w : X → ℝ) (v : Y → ℝ) :
    (mass (md s) * corr A B w v x z s)^2 ≤ energy A w x s * energy B v z s := by
  have h := mean_cauchy hs.nz (packet A w x s) (packet B v z s)
  rw [packet_eval A w x hs hz,packet_square A w hs hx,packet_square B v hs hz] at h
  have eq : mass (md s) * corr A B w v x z s = ∑ i ∈ A, w i * packet B v z s (x i) := by
    rw [corr,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  rwa [eq]

variable {S : Finset Idl} {U : Finset (Finset Idl)} {T D ε Z W : ℝ}
    {n k d₁ d₂ : ℕ} {c₁ c₂ : ℤ}

theorem corr_bound (hu : Block U T) (hl : ∀ s ∈ U, D ≤ mass (md s)) (hD : 0 ≤ D)
    (hx : Fits U A x) (hy : Fits U B y) (hz : Fits U B z)
    (heq : ∀ s ∈ U, ∀ p ∈ s, ∀ i ∈ B, ∀ j ∈ B,
      red p (y i) = red p (y j) ↔ red p (z i) = red p (z j))
    (h₁ : Bound A w x c₁ d₁ Z) (h₂ : Bound B v y c₂ d₂ W)
    (hZ : 0 ≤ Z) (hW : 0 ≤ W)
    (hn : 0 < n) (he : 0 ≤ ε) (he' : ε ≤ 1) (hT : 252 * T ≤ ε * n)
    (hc : ε^(k+1) * U.card ≤ 1) :
    (D * ∑ s ∈ U, |corr A B w v x z s|)^2 ≤
      (4 * Z * ((d₁:ℝ) + ((k:ℝ)+1)*n)^2) * (4 * W * ((d₂:ℝ) + ((k:ℝ)+1)*n)^2) := by
  have hp (s) (h : s ∈ U) : 0 ≤ energy A w x s := energy_nonneg (hu.primes s h) (hx s h) w
  have hq (s) (h : s ∈ U) : 0 ≤ energy B v y s := energy_nonneg (hu.primes s h) (hy s h) v
  rw [Finset.mul_sum]
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul U hp hq ?_).trans
    (mul_le_mul (bessel hu hx h₁ hZ hn he he' hT hc) (bessel hu hy h₂ hW hn he he' hT hc)
      (sum_nonneg hq) (by positivity))
  intro s hs
  rw [energy_congr (hy s hs) (hz s hs) (heq s hs)]
  refine le_trans ?_ (corr_sq (hu.primes s hs) (hx s hs) (hz s hs) w v)
  rw [mul_pow,mul_pow,sq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD (hl s hs) _) (sq_nonneg _)

end Residues
end Disc47
