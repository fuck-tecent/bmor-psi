import Conjectures.EmberEdisonNumberTheory.OaiCubicGramCharacterEstimate.MixedPoisson
import Conjectures.EmberEdisonNumberTheory.OaiCubicGramCharacterEstimate.Reciprocity
import Conjectures.EmberEdisonNumberTheory.OaiCubicGramCharacterEstimate.CubeExtraction

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI

 





noncomputable section
open scoped BigOperators
open UniqueFactorizationMonoid
noncomputable local instance oaiDecidableCubicRamifiedUnitPeriodicity (p : Prop) : Decidable p :=
  Classical.propDecidable p
namespace CubicFirstMoment

private lemma omega_ne_zero : omega ≠ 0 := omega_primitive.ne_zero (by decide)

private lemma normNat_int (a : Eisenstein) : (normNat a : ℤ) = Algebra.norm ℤ a := by
  apply Int.cast_injective (α := ℝ)
  simpa only [Int.cast_natCast, normNat_cast] using (algebra_norm_cast a).symm

private lemma primary_norm_third {a : Eisenstein} (ha : primary a) :
    ∃ k : ℤ, (normNat a : ℤ) = 3*k+1 := by
  obtain ⟨z,hz⟩ := ha
  obtain ⟨⟨x,y⟩,rfl⟩ := ofCoords_surjective z
  have he : a = ofCoords (1+3*x) (3*y) := by
    dsimp only [ofCoords] at hz ⊢
    push_cast
    linear_combination hz
  rw [normNat_int,he,algebra_norm_ofCoords]
  refine ⟨2*x-y+3*(x^2-x*y+y^2),?_⟩
  ring

private lemma symbol_omega_prime {p : Eisenstein} (hp : primaryPrime p) :
    cubicSymbol p omegaE = omega ^ ((normNat p-1)/3) := by
  let k := (normNat p-1)/3
  let j : Fin 3 := ⟨k % 3, Nat.mod_lt _ (by decide)⟩
  have he : omegaE^(j : ℕ) = omegaE^k := by
    change omegaE ^ (k % 3) = _
    simpa only [← omegaE_primitive.eq_orderOf] using pow_mod_orderOf omegaE k
  rw [cubicSymbol_prime hp]
  have hu : IsUnit (Ideal.Quotient.mk (modulus p) omegaE) :=
    omegaE_isUnit.map (Ideal.Quotient.mk (modulus p))
  rw [cubicSymbol_euler_value hp hu j (congrArg (Ideal.Quotient.mk (modulus p)) he.symm)]
  change omega^(k % 3) = omega^k
  simpa only [← omega_primitive.eq_orderOf] using pow_mod_orderOf omega k

 
lemma cubicSymbol_omega_norm {a : Eisenstein} (ha : primary a) :
    cubicSymbol a omegaE = omega ^ (((normNat a : ℤ)-1)/3) := by
  apply primary_induction (b := a) ?_ ?_ ha
  · norm_num [cubicSymbol_one_lower, normNat_of_isUnit isUnit_one]
  · intro p a hp ha ih
    obtain ⟨j,hj⟩ := primary_norm_third hp.1
    obtain ⟨k,hk⟩ := primary_norm_third ha
    have hpN : 1 ≤ normNat p := Nat.one_le_iff_ne_zero.mpr (normNat_ne_zero hp.2.ne_zero)
    have hcast : (((normNat p-1)/3 : ℕ) : ℤ) = j := by
      rw [Int.natCast_div, Int.natCast_sub hpN,hj]
      omega
    rw [cubicSymbol_mul_lower hp.2.ne_zero (primary_ne_zero ha), symbol_omega_prime hp, ih,
      ← zpow_natCast, hcast, normNat_mul, Nat.cast_mul, hj,hk]
    have hdiv : (((3*j+1)*(3*k+1)-1)/3 : ℤ) = j+k+3*(j*k) := by
      apply Int.ediv_eq_of_eq_mul_right (by decide : (3 : ℤ) ≠ 0)
      ring
    have hdk : (3*k+1-1)/3 = k := by omega
    rw [hdk,hdiv,zpow_add₀ omega_ne_zero,zpow_add₀ omega_ne_zero,
      zpow_mul,show omega ^ (3 : ℤ) = 1 by simpa using omega_cube,one_zpow,mul_one]

lemma cubicSymbol_omega_periodic {a b : Eisenstein} (ha : primary a) (hb : primary b)
    (hab : (9 : Eisenstein) ∣ a-b) : cubicSymbol a omegaE = cubicSymbol b omegaE := by
  obtain ⟨d,hd⟩ := hab
  obtain ⟨⟨x,y⟩,he⟩ := ofCoords_surjective b
  obtain ⟨⟨z,w⟩,hf⟩ := ofCoords_surjective d
  have ha' : a = ofCoords (x+9*z) (y+9*w) := by
    rw [← he,← hf] at hd
    dsimp only [ofCoords] at hd ⊢
    push_cast
    linear_combination hd
  have hn : (9 : ℤ) ∣ (normNat a : ℤ) - normNat b := by
    rw [normNat_int,normNat_int,ha',← he,algebra_norm_ofCoords,algebra_norm_ofCoords]
    refine ⟨2*x*z-x*w-z*y+2*y*w+9*(z^2-z*w+w^2),?_⟩
    ring
  obtain ⟨j,hj⟩ := primary_norm_third ha
  obtain ⟨k,hk⟩ := primary_norm_third hb
  obtain ⟨t,ht⟩ := hn
  have hjk : j = k+3*t := by omega
  rw [cubicSymbol_omega_norm ha,cubicSymbol_omega_norm hb,hj,hk]
  have hdj : (3*j+1-1)/3 = j := by omega
  have hdk : (3*k+1-1)/3 = k := by omega
  rw [hdj,hdk,hjk,zpow_add₀ omega_ne_zero,zpow_mul,
    show omega ^ (3 : ℤ) = 1 by simpa using omega_cube,one_zpow,mul_one]

end CubicFirstMoment
end
end OAI
