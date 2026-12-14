import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.Core.ShiftedPrimesK2
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.Sieve.ChenSwitching
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.Certificates.Soundness
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.Bridge
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-
Proof by Zhengwang Luo, Xidan Song and contributors to Buchstab Switching.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/Main.lean
Directory layout and source formatting adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2

open scoped ArithmeticFunction.Omega

def AllEvenPrimePlusAlmostPrime (K : ℕ) : Prop :=
  ∀ N : ℕ, 4 ≤ N → Even N → ∃ p m : ℕ, p.Prime ∧ 1 < m ∧ N = p + m ∧ Ω m ≤ K

theorem even_eq_prime_add_omegaMult_le_two_above_ray
    (hGRH : External.DirichletLNonvanishingRightOfHalf)
    (hRayExt : External.AsymptoticRayEnclosurePremiseK2)
    (N : ℕ) (hEven : Even N) (hN : asymptoticCert.X_LS ≤ N) :
    ∃ p m : ℕ, Nat.Prime p ∧ 1 < m ∧ omegaMult m ≤ 2 ∧ p + m = N := by
  have hray_valid := RayCert.valid_sound asymptoticCert_verified
  rcases hRayExt hGRH N hEven hN with ⟨z, y, scale, hz2, hzy, hy3, hscale_pos, hbal⟩
  have hmargin_pos : (0 : ℚ) < (asymptoticCert.main_lb - asymptoticCert.err_ub) * scale :=
    mul_pos (lt_of_lt_of_le hray_valid.2.1 hray_valid.2.2) hscale_pos
  have hgt : (1 : ℚ) < switchingBalance1p2 N z y := by linarith
  exact exists_prime_add_one_lt_omegaMult_le_two_of_switching_gt_one N z y hz2 hzy hy3 hgt

theorem chen_above_ray_of_premises
    (hGRH : External.DirichletLNonvanishingRightOfHalf)
    (hRayExt : External.RayExternalPremisesK2) :
    ∀ N : ℕ, asymptoticCert.X_LS ≤ N → Even N →
      ∃ p m : ℕ, p.Prime ∧ 1 < m ∧ N = p + m ∧ Ω m ≤ 2 := by
  intro N hN hEven
  rcases even_eq_prime_add_omegaMult_le_two_above_ray hGRH hRayExt.ray_enclosure N hEven hN with
    ⟨p, m, hp, hm1, hm, hpN⟩
  refine ⟨p, m, hp, hm1, hpN.symm, ?_⟩
  simpa [ArithmeticFunction.cardFactors_apply, omegaMult] using hm

theorem even_eq_prime_add_omegaMult_le_two
    (hGRH : External.DirichletLNonvanishingRightOfHalf)
    (hExt : External.ExternalPremisesK2)
    (N : ℕ) (hEven : Even N) (hN : 4 ≤ N) :
    ∃ p m : ℕ, Nat.Prime p ∧ 1 < m ∧ omegaMult m ≤ 2 ∧ p + m = N := by
  rcases exists_small_or_gap_or_ray N with hSmall | ⟨hlo, hhi⟩ | hRay
  ·
    rcases hExt.small_even N hEven hN hSmall with ⟨p, q, hp, hq, hpq⟩
    refine ⟨p, q, hp, hq.one_lt, ?_, hpq⟩
    rw [omegaMult_prime hq]
    decide
  ·
    rcases hExt.slab_gap_enclosure hGRH N hEven hlo hhi with
      ⟨z, y, scale, margin, hz2, hzy, hy3, hmargin_pos, hscale_pos, hbal⟩
    have hgt : (1 : ℚ) < switchingBalance1p2 N z y := by
      have hm : (0 : ℚ) < margin * scale := mul_pos hmargin_pos hscale_pos
      linarith
    exact exists_prime_add_one_lt_omegaMult_le_two_of_switching_gt_one N z y hz2 hzy hy3 hgt
  ·
    exact even_eq_prime_add_omegaMult_le_two_above_ray hGRH hExt.ray_enclosure N hEven hRay

theorem all_even_one_plus_two_of_premises
    (hGRH : External.DirichletLNonvanishingRightOfHalf)
    (hExt : External.ExternalPremisesK2) :
    AllEvenPrimePlusAlmostPrime 2 := by
  intro N hN hEven
  rcases even_eq_prime_add_omegaMult_le_two hGRH hExt N hEven hN with ⟨p, m, hp, hm1, hm, hpN⟩
  refine ⟨p, m, hp, hm1, hpN.symm, ?_⟩
  simpa [ArithmeticFunction.cardFactors_apply, omegaMult] using hm

end BuchstabSwitchingK2
