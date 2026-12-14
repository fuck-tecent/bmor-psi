import Conjectures.Goldbach.Anon16Fermat5p7.Part032
import Conjectures.Goldbach.Anon16Fermat5p7.Part033
import Mathlib.FieldTheory.IsAlgClosed.Basic

noncomputable section
namespace Fermat57.Dyadic
open Polynomial IntermediateField
local instance twoL : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {L : Type*} [NormedField L] [NormedAlgebra ℚ_[2] L] [CharZero L]
variable {A B : ℚ_[2][X]} {r x : L}

theorem root_equation (ha : aeval x A = 0) (hdiv : A ∣ X^7 - C (-(5^9/4)) - B^2) :
    (2 * aeval x B)^2 = 4*x^7 + 5^9 := by
  obtain ⟨g,hg⟩ := hdiv
  have e := congrArg (aeval x) hg
  rw [map_sub,map_sub,map_pow,aeval_X,aeval_C,map_neg,map_div₀,map_pow,map_ofNat,
    map_ofNat,map_pow,map_mul,ha,zero_mul] at e
  linear_combination -4*e

omit [CharZero L] in
theorem y_mem (x : L) (B : ℚ_[2][X]) : 2 * aeval x B ∈ ℚ_[2]⟮x⟯ := by
  apply mul_mem (by exact_mod_cast IntermediateField.natCast_mem ℚ_[2]⟮x⟯ 2)
  apply (mem_adjoin_simple_iff ℚ_[2] _).mpr
  exact ⟨B,1,by rw [map_one,div_one]⟩

variable [IsUltrametricDist L] [Algebra.IsAlgebraic ℚ_[2] L]

theorem witness_bound (hr : 5*r^7=2) (hm : A.Monic) (hi : Irreducible A)
    (hd : A.natDegree ≤ 3) (hdiv : A ∣ X^7 - C (-(5^9/4)) - B^2)
    (ha : aeval x A = 0) (hx : 1 < ‖x‖) :
    witness B r x ≠ 0 ∧ ‖(x-(-5/r^2))/(witness B r x)^2-1‖ ≤ 1/2 := by
  rw [minpoly.eq_of_irreducible_of_monic hi ha hm] at hd
  let s := (2 * aeval x B)/(2*x^3)
  let a := (r*s)⁻¹
  obtain ⟨hs,_,hv,_,hu⟩ := nonintegral_congruence hr hd (y_mem x B) hx (root_equation ha hdiv)
  change s ≠ 0 at hs
  change ‖1+a‖ = 1 at hv
  have h1 : 1+a ≠ 0 := norm_pos_iff.mp (by rw [hv];norm_num)
  have hrn := (root_norm hr).1
  have hxn := norm_pos_iff.mp (zero_lt_one.trans hx)
  have hw : witness B r x = s*(1+a) := by
    rw [mul_add,mul_one,show s*a = r⁻¹ by unfold a; field_simp]
    unfold witness s
    field_simp
  rw [hw,mul_pow,div_mul_eq_div_div,neg_div,sub_neg_eq_add]
  exact ⟨mul_ne_zero hs h1,unscale h1 hv hu⟩

variable [IsAlgClosed L]

theorem irreducible_near (hr : 5*r^7=2) (hm : A.Monic) (hi : Irreducible A)
    (hd : A.natDegree ≤ 3) (hdiv : A ∣ X^7 - C (-(5^9/4)) - B^2) :
    Near ℚ_[2]⟮r⟯ ((-1:L)^A.natDegree * aeval ((-5:L)/r^2) A) := by
  by_cases hi' : ∃ x : L, aeval x A = 0 ∧ ‖x‖ ≤ 1
  · obtain ⟨x,ha,hx⟩ := hi'
    exact integral_near hr hm (integral_coeff hm hi ha hx)
  have hs : (A.map (algebraMap ℚ_[2] L)).Splits := IsAlgClosed.splits _
  rw [←prod_eval_add hm hs]
  refine ⟨_,witness_mem hm hs B r,?_⟩
  apply near_prod
  intro x hx
  have ha : aeval x A = 0 := by
    rw [← eval_map_algebraMap]
    exact isRoot_of_mem_roots hx
  exact witness_bound hr hm hi hd hdiv ha (lt_of_not_ge (fun h => hi' ⟨x,ha,h⟩))

theorem polynomial_near (hr : 5*r^7=2) (hm : A.Monic)
    (hd : A.natDegree ≤ 3) (hdiv : A ∣ X^7 - C (-(5^9/4)) - B^2) :
    Near ℚ_[2]⟮r⟯ ((-1:L)^A.natDegree * aeval ((-5:L)/r^2) A) := by
  generalize hdegree : A.natDegree = n
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
      rw [← hdegree]
      by_cases hn : A.natDegree = 0
      · rw [eq_one_of_monic_natDegree_zero hm hn,natDegree_one,pow_zero,map_one,one_mul]
        exact ⟨1,one_mem _,one_ne_zero,by norm_num⟩
      obtain ⟨P,hP,hI,Q,hQ⟩ := A.exists_monic_irreducible_factor
        (not_isUnit_of_natDegree_pos _ (Nat.pos_of_ne_zero hn))
      subst A
      have hM := hP.of_mul_monic_left hm
      have he := natDegree_mul hP.ne_zero hM.ne_zero
      have hp := hP.natDegree_pos_of_not_isUnit hI.not_isUnit
      rw [he,pow_add,map_mul,mul_mul_mul_comm]
      apply Near.mul
      · exact irreducible_near hr hP hI (by omega) (dvd_trans (dvd_mul_right _ _) hdiv)
      · exact ih Q.natDegree (by omega) hM (by omega) (dvd_trans (dvd_mul_left _ _) hdiv) rfl

theorem local_near (hr : 5*r^7=2) {U V : ℚ[X]} (hm : U.Monic)
    (hd : U.natDegree ≤ 3) (hdiv : U ∣ X^7 - C (-(5^9/4)) - V^2) :
    Near ℚ_[2]⟮r⟯ ((-1:L)^U.natDegree * aeval ((-5:L)/r^2) U) := by
  let ι := algebraMap ℚ ℚ_[2]
  have hv := Polynomial.map_dvd ι hdiv
  rw [Polynomial.map_sub,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_pow,map_X,map_C,map_neg,map_div₀,map_pow,map_ofNat,map_ofNat] at hv
  have h := polynomial_near hr (hm.map ι) (natDegree_map_le.trans hd) hv
  rw [natDegree_map_eq_of_injective ι.injective,aeval_def,eval₂_map] at h
  have he : (algebraMap ℚ_[2] L).comp ι = algebraMap ℚ L := Subsingleton.elim _ _
  rw [he,←aeval_def] at h
  exact h

end Fermat57.Dyadic
