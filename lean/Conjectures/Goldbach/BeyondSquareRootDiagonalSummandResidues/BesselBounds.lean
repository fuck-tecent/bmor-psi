import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.BesselFinal
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.FourSieve

/- Uniform bounds for the short rows of a four-point correlation. -/
namespace GBDiag.Bessel
open Finset Filter GreenTao
open scoped BigOperators

theorem quad_bal_support (w b m : ℕ) (u v : ℤ) :
    ∀ x, x ∉ seg (H w m) → quad (bal w b m) x u v = 0 := by
  intro x hx
  simp [quad, bal, hx]

theorem rows_good {ι : Type*} :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ w : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      ∀ b ∈ unitsOf (gtW w), ∀ (u v : ℤ) (I : Finset ι) (k : ι → ℤ)
        (N M L : ℕ) (β : ℝ),
      u * v * (u - v) * (u + v) * (∏ i ∈ I, k i) ≠ 0 →
      0 < H w m → 0 < N → 0 < M → I.Nonempty → 0 ≤ β →
      (∀ i ∈ I, (k i).natAbs * N ≤ 100 * H w m) → L * M ≤ H w m →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ t ∈ seg M,
        ∃ x y : ℤ, k i*x - k j*y = ↑L*t ∧ ((|x| + |y| : ℤ) : ℝ) ≤ β*N) →
      (𝔼 i ∈ I, row (H w m) N (k i) (fun x => quad (bal w b m) x u v)) ≤
        2 * row (H w m) M L (fun x => quad (bal w b m) x u v) +
        C * (1 / (I.card:ℝ) + β + (H w m:ℝ) * (m:ℝ)^(1/2:ℝ) / (N:ℝ)^2) *
          ell w 2 (u*v*(u-v)*(u+v)*(∏ i ∈ I, k i))^8 := by
  obtain ⟨C, hC, h⟩ := four_sieve (ι := ι)
  refine ⟨2000 * C, by linarith, ?_⟩
  filter_upwards [h] with w hw
  filter_upwards [hw] with m hm
  intro b hb u v I k N M L β hreg hH hN hM hI hβ hs hl hsmall
  obtain ⟨V, μ, hV, hμ, hμ', hK, hmass⟩ := hm b hb u v I k hreg
  have hk : ∀ i ∈ I, k i ≠ 0 := prod_ne_zero_iff.mp (right_ne_zero_of_mul hreg)
  have hC0 : 0 ≤ C := by linarith
  have hc : μ * (8 / (I.card:ℝ) + 16 * β) +
      2000 * (H w m:ℝ) * (m:ℝ)^(1/2:ℝ) / (N:ℝ)^2 ≤
      2000 * (1 / (I.card:ℝ) + β + (H w m:ℝ) * (m:ℝ)^(1/2:ℝ) / (N:ℝ)^2) := by
    have hμb := mul_le_mul_of_nonneg_right hμ'
      (show 0 ≤ 8 / (I.card:ℝ) + 16 * β by positivity)
    simp only [div_eq_mul_inv] at hμb ⊢
    linarith [show (0:ℝ) ≤ (I.card:ℝ)⁻¹ by positivity]
  refine (globalize _ _ _ _ I k V _ _ _ _ hH hN hM hI (by positivity) hμ hβ
    (quad_bal_support w b m u v) hV hk hs hl hK hsmall).trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left hmass (by positivity)).trans
    ((mul_le_mul_of_nonneg_right hc (by positivity)).trans (le_of_eq (by ring)))

theorem rows_bad {ι : Type*} :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ w : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      ∀ b ∈ unitsOf (gtW w), ∀ (u v : ℤ) (I : Finset ι) (k : ι → ℤ) (N : ℕ),
      u * v * (u - v) * (u + v) * (∏ i ∈ I, k i) ≠ 0 →
      0 < H w m → 0 < N → I.Nonempty →
      (∀ i ∈ I, (k i).natAbs * N ≤ 100 * H w m) →
      (𝔼 i ∈ I, row (H w m) N (k i) (fun x => quad (bal w b m) x u v)) ≤
        C * (1 + (H w m:ℝ) * (m:ℝ)^(1/2:ℝ) / (N:ℝ)^2) *
          ell w 2 (u*v*(u-v)*(u+v)*(∏ i ∈ I, k i))^8 := by
  obtain ⟨C, hC, h⟩ := four_sieve (ι := ι)
  refine ⟨2000 * C, by linarith, ?_⟩
  filter_upwards [h] with w hw
  filter_upwards [hw] with m hm
  intro b hb u v I k N hreg hH hN hI hs
  obtain ⟨V, μ, hV, hμ, hμ', hK, hmass⟩ := hm b hb u v I k hreg
  have hk : ∀ i ∈ I, k i ≠ 0 := prod_ne_zero_iff.mp (right_ne_zero_of_mul hreg)
  have hC0 : 0 ≤ C := by linarith
  have hc : μ + 250 * (H w m:ℝ) * (m:ℝ)^(1/2:ℝ) / (N:ℝ)^2 ≤
      2000 * (1 + (H w m:ℝ) * (m:ℝ)^(1/2:ℝ) / (N:ℝ)^2) := by
    have hp : 0 ≤ (H w m:ℝ) * (m:ℝ)^(1/2:ℝ) / (N:ℝ)^2 := by positivity
    simp only [div_eq_mul_inv] at hp ⊢
    linarith
  apply expect_le hI
  intro i hi
  have hki := hK i hi i hi
  simp only [Nat.lcm_self] at hki
  refine (single _ _ _ V _ _ _ hH hN (by positivity) hμ
    (quad_bal_support w b m u v) hV (hk i hi) (hs i hi) hki).trans ?_
  exact (mul_le_mul_of_nonneg_left hmass (by positivity)).trans
    ((mul_le_mul_of_nonneg_right hc (by positivity)).trans (le_of_eq (by ring)))

end GBDiag.Bessel
