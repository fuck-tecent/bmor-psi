import Conjectures.Goldbach.Anon03Single.AsSpotKernel
import Conjectures.Goldbach.Anon03Single.AsSpotPrime
import Conjectures.Goldbach.Anon03Single.AsHM
import Conjectures.Goldbach.Anon03Single.AsHMCover

/- SPDX-License-Identifier: Apache-2.0
We extend CuSpot from Goldbach-Proofs to arbitrary first pools.
We enlarge the index set for the Gram matrix and keep the original
coefficients on the original tuples. -/
open Finset Filter MeasureTheory
open scoped Classical
namespace ASingle.MA

private theorem pay_card {n L D : ℝ} (hn : 0 ≤ n) (hL : 8192 ≤ L)
    (h : (n * L^(-D))^2 ≤ 256 * n * (16 * L + n * 8 * L^(-(2*D+1)))) :
    n ≤ L^(2*D+2) := by
  have hl : 0 < L := by linarith
  rcases hn.eq_or_lt with hn | hn
  · rw [← hn]
    positivity
  have hh : 4096 * L^(-(2*D+1)) ≤ (L^(-D))^2 := by
    calc
      _ ≤ L * L^(-(2*D+1)) := by gcongr; linarith
      _ = _ := by
        rw [mul_comm, ← Real.rpow_add_one hl.ne', sq, ← Real.rpow_add hl]
        congr 1
        ring
  have hpay : n * (L^(-D))^2 ≤ 8192 * L := by
    apply le_of_mul_le_mul_left _ hn
    nlinarith only [h, mul_le_mul_of_nonneg_left hh (sq_nonneg n)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (L^(-D))^2)
  calc
    _ ≤ 8192 * L := hpay
    _ ≤ L * L := by gcongr
    _ = _ := by
      rw [sq, ← Real.rpow_add hl, ← Real.rpow_add hl, show 2*D+2+(-D + -D) = 2 by ring,
        Real.rpow_two, sq]

theorem spot {ε D : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (hD : 1 ≤ D) {k : ℕ} (hk : 1 ≤ k) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ᶠ H : ℕ in Filter.atTop,
      let L := Real.log (H:ℝ)
      ∀ (P : GoldbachQuasiRh.PrimePoolData k),
        (∀ i, P.V i = ∑ p ∈ P.pool i, (1:ℝ)/p) → (1/8:ℝ) ≤ P.V ⟨0,hk⟩ →
        (∀ i, ∀ p ∈ P.pool i, Real.exp (L^(ε/8)) < (p:ℝ) ∧ p ≤ H) →
        ∀ (q Q : ℕ) (j a : ℤ) (ω : ℝ) (χ : DirichletCharacter ℂ Q),
          (volume {t : ℝ | |t| ≤ (H:ℝ)^2 ∧ L^(-D) <
            ‖ChowlaMajor.Anorm P (∏ i : Fin k, P.V i) j q a ω Q χ t‖^2}).toReal ≤ L^E := by
  obtain ⟨E, hE, hprim⟩ := spot_prime hε hε' (show 1 ≤ 2*D+1 by linarith)
  refine ⟨E + (2*D+2) + 1, by linarith, ?_⟩
  have hlog : ∀ᶠ H : ℕ in atTop, (8192:ℝ) ≤ Real.log (H:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  filter_upwards [hprim, hlog, eventually_ge_atTop 2] with H hprime hl hH
  intro L P hV hV₀ hpool q Q j a ω χ
  obtain ⟨S, hS, hmem, hsum, hkernel⟩ := hprime
  have hL : 8192 ≤ L := hl
  have hL' : 0 < L := by linarith
  have hsub : P.pool ⟨0,hk⟩ ⊆ S := by
    intro p hp
    exact hmem p (P.prime_mem _ _ hp) (hpool _ p hp).1 (hpool _ p hp).2
  refine le_trans (spot_cover (R := L^E) (M := L^(2*D+2)) (by positivity)
    (by positivity) ?_) ?_
  · intro T hT hsep
    refine pay_card (Nat.cast_nonneg _) hL ?_
    refine spot_hm (by linarith : 1 ≤ L) (by positivity) (by positivity)
      (Spot.sub hsub) (fun i _ => Spot.mass_nonneg P i) (Spot.mass_sum P hV)
      (fun i _ => Spot.coeff_le P q Q j a ω χ i) (Spot.expand P q Q j a ω χ)
      (ChowlaMajor.Anorm_le_four P hV j q a ω Q χ) (fun t ht => (hT t ht).2.le) ?_
    intro t ht u hu
    by_cases heq : t = u
    · rw [ite_eq_left heq]
      exact (Spot.gram_diag hV hV₀ hS hsum).trans (le_add_of_nonneg_right (by positivity))
    · rw [ite_eq_right heq, zero_add]
      refine Spot.gram hV hV₀ hS (hkernel (t-u) (hsep t ht u hu heq) ?_)
      have hH' : (2:ℝ) ≤ H := by exact_mod_cast hH
      calc
        |t-u| ≤ |t| + |u| := abs_sub t u
        _ ≤ (H:ℝ)^2 + (H:ℝ)^2 := add_le_add (hT t ht).1 (hT u hu).1
        _ ≤ (H:ℝ)^3 := by nlinarith [mul_le_mul_of_nonneg_right hH' (sq_nonneg (H:ℝ))]
  · rw [Real.rpow_add_one hL'.ne', Real.rpow_add hL' E]
    calc
      _ = L^E * L^(2*D+2) * 2 := by ring
      _ ≤ _ := by gcongr; linarith

end ASingle.MA
