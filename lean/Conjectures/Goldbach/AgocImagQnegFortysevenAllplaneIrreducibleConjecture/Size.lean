import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.ClassNumber

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgocImagZnegFortyoneAllplaneIrreducibleConjecture.Presieve.
Use logarithmic norm and prime ranges in discriminant -47.
-/

open Finset Filter Topology
noncomputable section
namespace Disc47

open NumberField
open scoped Classical nonZeroDivisors

open Real

def mass (I : Idl) : ℝ := I.absNorm
def ell (I : Idl) : ℝ := log (mass I)
def invN (I : Idl) : ℝ := (mass I)⁻¹
def g (I : Idl) : ℝ := 2 * invN I

variable {I J : Idl}

theorem mass_pos (hi : I ≠ 0) : 0 < mass I := by
  unfold mass; exact_mod_cast norm_pos hi

theorem mass_one : mass 1 = 1 := by simp [mass]
theorem mass_mul (I J : Idl) : mass (I*J) = mass I * mass J := by simp [mass]
theorem mass_prod {α : Type*} (s : Finset α) (f : α → Idl) :
    mass (∏ a ∈ s, f a) = ∏ a ∈ s, mass (f a) := by simp [mass]
theorem mass_le {I J : Idl} (hd : I ∣ J) (hn : J ≠ 0) : mass I ≤ mass J := by
  unfold mass; exact_mod_cast norm_le_of_dvd hd hn

theorem invN_mul (I J : Idl) : invN (I*J) = invN I * invN J := by simp [invN,mass_mul,mul_comm]
theorem invN_pos (hi : I ≠ 0) : 0 < invN I := inv_pos.mpr (mass_pos hi)
theorem invN_nonneg (I : Idl) : 0 ≤ invN I := by unfold invN mass; positivity
theorem invN_one : invN 1 = 1 := by rw [invN,mass_one,inv_one]
theorem ell_one : ell 1 = 0 := by rw [ell,mass_one,log_one]
theorem ell_mul (hi : I ≠ 0) (hj : J ≠ 0) : ell (I*J) = ell I + ell J := by
  rw [ell,mass_mul,log_mul (mass_pos hi).ne' (mass_pos hj).ne']
  rfl

theorem ell_le {L : ℝ} (hi : I ≠ 0) : ell I ≤ L ↔ mass I ≤ exp L :=
  log_le_iff_le_exp (mass_pos hi)

theorem ell_lt {L : ℝ} (hi : I ≠ 0) : ell I < L ↔ mass I < exp L :=
  log_lt_iff_lt_exp (mass_pos hi)

theorem ell_nonneg (hi : I ≠ 0) : 0 ≤ ell I :=
  log_nonneg (mass_one.symm.le.trans (mass_le (one_dvd I) hi))

theorem prime_mass (hp : Prime I) : 1 < mass I := by unfold mass; exact_mod_cast prime_norm hp

theorem ell_pos (hp : Prime I) : 0 < ell I := log_pos (prime_mass hp)

theorem ell_ram : ell ram < 1 := by
  rw [ell_lt ram_nz,mass,ram_norm]
  push_cast
  linarith [exp_one_gt_d9]

theorem exp_ell (hi : I ≠ 0) : exp (ell I) = mass I := exp_log (mass_pos hi)

theorem ell_mono (hd : I ∣ J) (hj : J ≠ 0) : ell I ≤ ell J :=
  log_le_log (mass_pos (ne_zero_of_dvd_ne_zero hj hd)) (mass_le hd hj)

def ball (x : ℝ) : Finset Idl :=
  ((Ring.HasFiniteQuotients.finite_absNorm_le ⌊x⌋₊).toFinset).filter (· ≠ 0)

theorem mem_ball {x : ℝ} (hx : 0 ≤ x) : I ∈ ball x ↔ I ≠ 0 ∧ mass I ≤ x := by
  simp [ball, Nat.le_floor_iff hx, and_comm,mass]

def primes (L : ℝ) := (ball (exp L)).filter Prime
def band (B L : ℝ) := (primes L).filter fun p => B < ell p

theorem mem_primes {L : ℝ} : I ∈ primes L ↔ Prime I ∧ ell I ≤ L := by
  rw [primes,mem_filter,mem_ball (exp_pos L).le]
  exact ⟨fun h => ⟨h.2,(ell_le h.1.1).mpr h.1.2⟩,
    fun h => ⟨⟨h.1.ne_zero,(ell_le h.1.ne_zero).mp h.2⟩,h.1⟩⟩

theorem mem_band {B L : ℝ} : I ∈ band B L ↔ Prime I ∧ B < ell I ∧ ell I ≤ L := by
  rw [band,mem_filter,mem_primes]
  tauto

theorem red_lower {I J : Idl} (h : I ≤ J) {x y : R} (he : red I x = red I y) :
    red J x = red J y := Ideal.Quotient.eq.mpr (h (Ideal.Quotient.eq.mp he))

end Disc47
end
