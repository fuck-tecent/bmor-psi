import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Lattice

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgocImagZnegFortyoneAllplaneIrreducibleConjecture.Presieve.
The two prime ideals of norm two have product the principal ideal of two.
-/

open Finset Filter Topology
noncomputable section
namespace Disc47

open NumberField
open scoped Classical nonZeroDivisors

variable {I J : Idl}

theorem max_prime (hp : Prime I) : I.IsMaximal :=
  ((Ideal.prime_iff_isPrime hp.ne_zero).mp hp).isMaximal hp.ne_zero

theorem coprime_distinct (hi : Prime I) (hj : Prime J) (hne : I ≠ J) :
    IsCoprime I J := by
  have := max_prime hi
  have := max_prime hj
  exact Ideal.isCoprime_of_isMaximal hne

theorem crt (hc : IsCoprime I J) (r : O ⧸ I) (s : O ⧸ J) :
    ∃ w : O ⧸ (I*J), ∀ a : R, red (I*J) a = w ↔ red I a = r ∧ red J a = s := by
  rw [Ideal.mul_eq_inf_of_isCoprime hc]
  let e := Ideal.quotientInfEquivQuotientProd I J hc
  refine ⟨e.symm (r,s), fun a => ?_⟩
  rw [← e.injective.eq_iff,e.apply_symm_apply]
  exact Prod.mk.injEq _ _ _ _ |>.to_iff

theorem red_iff_dvd (I : Idl) (a : R) : red I a = 0 ↔ I ∣ prin a := by
  rw [red_zero,Ideal.dvd_iff_le,prin,Ideal.span_singleton_le_iff_mem]

theorem norm_le_of_dvd (hd : I ∣ J) (hj : J ≠ 0) : I.absNorm ≤ J.absNorm :=
  Nat.le_of_dvd (norm_pos hj) (Ideal.absNorm.map_dvd hd)

theorem prime_norm (hp : Prime I) : 1 < I.absNorm := by
  have h := norm_pos hp.ne_zero
  have h1 : I.absNorm ≠ 1 := by
    intro he
    rw [Ideal.absNorm_eq_one_iff,← Ideal.one_eq_top] at he
    exact hp.not_isUnit (he.symm ▸ isUnit_one)
  omega

theorem split_two : ram * other = Ideal.span {(2:O)} := by
  have hd (I : Idl) (hi : I.absNorm = 2) : I ∣ Ideal.span {(2:O)} := by
    rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
    simpa only [hi,Nat.cast_ofNat] using Ideal.absNorm_mem I
  apply equal_norm_dvd ((coprime_distinct ram_prime other_prime ram_ne).mul_dvd
    (hd ram ram_norm) (hd other other_norm)) (mul_ne_zero ram_nz other_prime.ne_zero)
  rw [map_mul,ram_norm,other_norm]
  simpa using (norm_int 2).symm

end Disc47
end
