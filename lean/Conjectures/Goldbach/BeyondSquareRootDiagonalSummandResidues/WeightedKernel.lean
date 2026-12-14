import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.BesselDefs
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.CrossKernel

/- Expand only one of the finite-support test vectors against the kernel.
For each pair of output sites, the common sites form one progression. -/
namespace GBDiag.Bessel

open Finset Function
open scoped BigOperators

private theorem weighted_to_pair (N : ℕ) (a b : ℤ)
    (V : ℤ → ℝ) (μ : ℝ) {f g : ℤ → ℝ}
    (hf : HasFiniteSupport f) (hg : HasFiniteSupport g) :
    weighted V (P N (-a) f) (P N (-b) g) - μ * pair (P N (-a) f) (P N (-b) g) =
      pair f (P N a ((fun x => V x - μ) * P N (-b) g)) := by
  have h := (finite_P N (-a) hf).mul_left (P N (-b) g)
  rw [pair_comm f, ← pair_adjoint N a ((finite_P N (-b) hg).mul_right _) hf]
  unfold weighted pair
  rw [mul_finsum, ← finsum_sub_distrib
    (f := fun x => V x * (P N (-a) f x * P N (-b) g x))
    (g := fun x => μ * (P N (-a) f x * P N (-b) g x)) (h.mul_right V) (h.mul_right (fun _ => μ))]
  apply finsum_congr
  intro x
  simp only [Pi.mul_apply]
  ring

private theorem site_sum (C : Finset ℤ) {g : ℤ → ℝ}
    (hg : ∀ x, x ∉ C → g x = 0) (z u : ℤ) (v : ℝ) :
    v * g (z-u) = ∑ y ∈ C, (if z = y+u then v else 0) * g y := by
  simp only [← sub_eq_iff_eq_add, ite_mul, zero_mul, sum_ite_eq]
  split
  · rfl
  · rename_i h
    rw [hg _ h, mul_zero]

private theorem kernel_row (C : Finset ℤ) {g : ℤ → ℝ}
    (hg : ∀ x, x ∉ C → g x = 0) (N : ℕ) (a b x : ℤ) (W : ℤ → ℝ) :
    P N a (W * P N (-b) g) x =
    (∑ y ∈ C, (∑ s ∈ seg N, ∑ t ∈ seg N,
      if x + a*s = y + b*t then W (x+a*s) else 0) * g y) / (N : ℝ)^2 := by
  simp only [P, expect_eq_sum_div_card, seg_size, Pi.mul_apply, ← mul_div_assoc,
    ← sum_div, div_div, sq, mul_sum, neg_mul, ← sub_eq_add_neg]
  congr 1
  simp_rw [site_sum C hg]
  simp_rw [show ∀ s : ℤ, (∑ t ∈ seg N, ∑ y ∈ C,
      (if x+a*s = y+b*t then W (x+a*s) else 0) * g y) =
      ∑ y ∈ C, ∑ t ∈ seg N, (if x+a*s = y+b*t then W (x+a*s) else 0) * g y
      from fun _ => sum_comm]
  rw [sum_comm]
  simp only [sum_mul]

private theorem sum_abs_pair (C : Finset ℤ) {f g : ℤ → ℝ}
    (hf : ∀ x, x ∉ C → f x = 0) (hg : ∀ x, x ∉ C → g x = 0) :
    (∑ x ∈ C, ∑ y ∈ C, |f x| * |g y|) ≤
      (C.card:ℝ) * ((mass f + mass g) / 2) := by
  rw [mass_eq, mass_eq,
    finsum_of_sub C (fun x h => by rw [hf x h]; norm_num),
    finsum_of_sub C (fun x h => by rw [hg x h]; norm_num)]
  calc
    _ ≤ ∑ x ∈ C, ∑ y ∈ C, (f x ^ 2 + g y ^ 2) / 2 := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      nlinarith [sq_nonneg (|f x| - |g y|), sq_abs (f x), sq_abs (g y)]
    _ = _ := by
      simp only [← sum_div, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      ring

theorem weighted_kernel {N : ℕ} {a b : ℤ} {V : ℤ → ℝ} {μ E : ℝ}
    (hN : 0 < N) (ha : a ≠ 0) (hb : b ≠ 0) (hE : 0 ≤ E)
    (h : ∀ (z : ℤ) (n : ℕ), |∑ j ∈ range n,
      (V (z + (j:ℤ) * ↑(Nat.lcm a.natAbs b.natAbs)) - μ)| ≤ E)
    (C : Finset ℤ) {f g : ℤ → ℝ}
    (hf : ∀ x, x ∉ C → f x = 0) (hg : ∀ x, x ∉ C → g x = 0) :
    |weighted V (P N (-a) f) (P N (-b) g) - μ * pair (P N (-a) f) (P N (-b) g)| ≤
      (C.card:ℝ) * E / (N:ℝ)^2 * ((mass f + mass g) / 2) := by
  rw [weighted_to_pair N a b V μ (finite_of_sub hf) (finite_of_sub hg), pair,
    finsum_of_sub C (fun x hx => by rw [hf x hx, zero_mul])]
  simp_rw [kernel_row C hg]
  conv_lhs => simp only [← mul_div_assoc, ← sum_div, mul_sum, abs_div, abs_of_nonneg (sq_nonneg (N:ℝ))]
  calc
    _ ≤ (∑ x ∈ C, ∑ y ∈ C, E * (|f x| * |g y|)) / (N:ℝ)^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_))
      rw [abs_mul, abs_mul]
      calc
        _ ≤ |f x| * (E * |g y|) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (cross_kernel hN ha hb hE h x y) (abs_nonneg _))
            (abs_nonneg _)
        _ = _ := by ring
    _ ≤ _ := by
      have hs := sum_abs_pair C hf hg
      simp only [← mul_sum] at hs ⊢
      rw [show (C.card:ℝ) * E / (N:ℝ)^2 * ((mass f + mass g) / 2) =
        E * ((C.card:ℝ) * ((mass f + mass g) / 2)) / (N:ℝ)^2 by ring]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs hE) (sq_nonneg _)

end GBDiag.Bessel
