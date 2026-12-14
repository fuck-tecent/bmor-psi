import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.MomentClean
import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.SelbergWeights

/- The outer moduli and residue classes are averaged only after the
three Cauchy steps. Their normalizations therefore cost no extra factors. -/
namespace GBDiag
open Finset
open scoped BigOperators
namespace Moment

private theorem square_expect {S : Finset ℕ} (hS : S.Nonempty) (F : ℕ → ℝ) :
    (𝔼 i ∈ S, F i) ^ 2 ≤ 𝔼 i ∈ S, F i ^ 2 := by
  simpa only [one_mul, expect_const hS] using avg_weight_cs S F (fun _ => 1) (fun _ _ => zero_le_one)

private theorem eighth {S : Finset ℕ} (hS : S.Nonempty) (F : ℕ → ℝ) :
    (𝔼 i ∈ S, F i) ^ 8 ≤ 𝔼 i ∈ S, F i ^ 8 := by
  have h4 := (pow_le_pow_left₀ (sq_nonneg _) (square_expect hS F) 2).trans
    (square_expect hS (fun i => F i ^ 2))
  have h8 := (pow_le_pow_left₀ (sq_nonneg _) h4 2).trans
    (square_expect hS (fun i => (F i ^ 2) ^ 2))
  simpa only [← pow_mul, show 2 * 2 = (4 : ℕ) from rfl, show 4 * 2 = (8 : ℕ) from rfl] using h8

private theorem outer {D W₀ : ℕ} (hD : 0 < D) (hW₀ : (unitsOf W₀).Nonempty)
    (K B L : ℝ) (F : ℕ → ℕ → ℝ) (G : ℕ → ℝ)
    (he : ∀ d ∈ band D, ∀ a ∈ unitsOf W₀, F d a ^ 8 ≤ K * (B * G d + L)) :
    (𝔼 d ∈ band D, 𝔼 a ∈ unitsOf W₀, F d a) ^ 8 ≤
      K * (B * (𝔼 d ∈ band D, G d) + L) := by
  have hd : (band D).Nonempty := ⟨D, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  calc
    _ ≤ _ := eighth hd (fun d => 𝔼 a ∈ unitsOf W₀, F d a)
    _ ≤ 𝔼 d ∈ band D, K * (B * G d + L) := expect_le_expect fun d hd' =>
      (eighth hW₀ (F d)).trans (expect_le hW₀ (he d hd'))
    _ = _ := by rw [← mul_expect, expect_add_distrib, ← mul_expect, expect_const hd]

private theorem start_cut (H T W a : ℕ) (f ρ : ℤ → ℝ) (h g : ℤ) :
    start H T W a f ρ h g = start H T W a f (cutT T ρ) h g := by
  unfold start
  refine expect_congr rfl fun _ _ => expect_congr rfl fun t ht => ?_
  rw [cutT, ite_eq_left ht]

private theorem fixed {D Y W W₀ Z b T H A d a N₁ N₂ : ℕ} {C ε η : ℝ}
    {f : ℤ → ℝ} (hT : 0 < T) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hN : N₂ ≤ T)
    (hA : A / d * N₁ ≤ N₂) (hη : (N₂ : ℝ) ≤ η * T) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hf : ∀ x ∉ seg H, f x = 0) (hb : ∀ x, |f x| ≤ C * majorX W Z b x)
    (hMom : MomentBounds Y D A d N₁ N₂ H T W₀ a (majorX W Z b) (majorT W₀ Z a) ε) :
    (𝔼 u ∈ rad (Y / D), 𝔼 g ∈ rad Y, if nondeg ((d : ℤ) * u) g then
      start H T W₀ a f (majorT W₀ Z a) ((d : ℤ) * u) g else 0) ^ 8 ≤
      2 ^ 70 * C ^ 24 * (2 ^ 12 * (active Y D A d N₁ N₂ fun h g i j k =>
        cube H f (-h * W₀ * i) (-g * W₀ * j) (-(h + g) * W₀ * k)) +
        C ^ 8 * (2 ^ 9 * ε + 6 * 2 ^ 21 * η)) := by
  have hμ : ∀ x, 0 ≤ majorX W Z b x := fun _ =>
    (add_nonneg zero_le_one (mul_nonneg (GreenTao.selbergG_nonneg W Z) (sq_nonneg _)))
  have hρ : ∀ t, 0 ≤ majorT W₀ Z a t := fun _ =>
    mul_nonneg (GreenTao.selbergG_nonneg W₀ Z) (sq_nonneg _)
  have ht : ∀ t ∉ boxT T, cutT T (majorT W₀ Z a) t = 0 := fun _ ht => ite_eq_right ht
  simp_rw [start_cut H T W₀ a f (majorT W₀ Z a)]
  exact (iterate hN₁ hN₂ hN hA hf hμ hb ht hMom).trans
    (mul_le_mul_of_nonneg_left (clean hT hA hη hε hμ hρ hb hMom)
      (mul_nonneg (by positivity) (pow_nonneg hC _)))

end Moment

theorem raw_to_cube {D Y W W₀ Z b T H A N₁ N₂ : ℕ} {C ε η : ℝ}
    {f : ℤ → ℝ} (hD : 0 < D) (hW₀ : (unitsOf W₀).Nonempty)
    (hT : 0 < T) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hN : N₂ ≤ T)
    (hA : ∀ d ∈ band D, A / d * N₁ ≤ N₂)
    (hη : (N₂ : ℝ) ≤ η * T) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hf : ∀ x ∉ seg H, f x = 0)
    (hb : ∀ x, |f x| ≤ C * majorX W Z b x)
    (hMom : ∀ d ∈ band D, ∀ a ∈ unitsOf W₀, MomentBounds Y D A d N₁ N₂ H T W₀ a
      (majorX W Z b) (majorT W₀ Z a) ε) :
    raw D Y W₀ Z T H f ^ 8 ≤
      2 ^ 70 * C ^ 24 * (2 ^ 12 * cubeAv D Y W₀ A N₁ N₂ H f +
        C ^ 8 * (2 ^ 9 * ε + 6 * 2 ^ 21 * η)) := by
  exact Moment.outer hD hW₀ (2 ^ 70 * C ^ 24) (2 ^ 12) (C ^ 8 * (2 ^ 9 * ε + 6 * 2 ^ 21 * η))
    (fun d a => 𝔼 u ∈ rad (Y / D), 𝔼 g ∈ rad Y, if nondeg ((d : ℤ) * u) g then
      Moment.start H T W₀ a f (majorT W₀ Z a) ((d : ℤ) * u) g else 0)
    (fun d => Moment.active Y D A d N₁ N₂ fun h g i j k =>
      cube H f (-h * W₀ * i) (-g * W₀ * j) (-(h + g) * W₀ * k))
    (fun d hd a ha => Moment.fixed hT hN₁ hN₂ hN (hA d hd) hη hε hC hf hb (hMom d hd a ha))

end GBDiag
