import Conjectures.Goldbach.FctCube9.C9CubicMaximal
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Analysis.Real.Pi.Bounds
open NumberField NumberField.InfinitePlace Module Ideal
open scoped nonZeroDivisors Real
namespace FctCube9.PureCubic

noncomputable def L : 𝓞 K := -A-2
noncomputable def B : 𝓞 K := 1-A
noncomputable def T : 𝓞 K := A^2+A-3
noncomputable def e : 𝓞 K := A^2+3*A-5
theorem norm_L : Algebra.norm ℤ L = -2 := by
  rw [show L = ((-2:ℤ):𝓞 K)+((-1:ℤ):𝓞 K)*A+((0:ℤ):𝓞 K)*A^2 by unfold L; push_cast; ring,norm_z]
  decide
theorem norm_B : Algebra.norm ℤ B = -2 := by
  rw [show B = ((1:ℤ):𝓞 K)+((-1:ℤ):𝓞 K)*A+((0:ℤ):𝓞 K)*A^2 by unfold B; push_cast; ring,norm_z]
  decide
theorem norm_T : Algebra.norm ℤ T = -3 := by
  rw [show T = ((-3:ℤ):𝓞 K)+((1:ℤ):𝓞 K)*A+((1:ℤ):𝓞 K)*A^2 by unfold T; push_cast; ring,norm_z]
  decide
theorem norm_e : Algebra.norm ℤ e = 1 := by
  rw [show e = ((-5:ℤ):𝓞 K)+((3:ℤ):𝓞 K)*A+((1:ℤ):𝓞 K)*A^2 by unfold e; push_cast; ring,norm_z]
  decide
theorem factor_two : L^2*B = -2 := by
  unfold L B
  linear_combination -A_relation
theorem factor_three : T^3 = -3*e := by
  unfold T e
  linear_combination (A^3-6*A+7)*A_relation
theorem e_unit : IsUnit e := by
  refine ⟨Units.mkOfMulEqOne e (5*A^2+21*A+25) ?_,rfl⟩
  unfold e
  linear_combination (5*A+21)*A_relation
theorem principal_of_prime_norm_member {I : Ideal (𝓞 K)} (hI : I.IsPrime) {x : 𝓞 K}
    (hx : x ∈ I) (hn : (Algebra.norm ℤ x).natAbs.Prime) : Submodule.IsPrincipal I := by
  have hnorm : (Ideal.absNorm (Ideal.span {x})).Prime := by
    rw [Ideal.absNorm_span_singleton]; exact hn
  have hp := Ideal.isPrime_of_irreducible_absNorm hnorm.prime.irreducible
  have hne : Ideal.span {x} ≠ ⊥ := by
    intro h
    rw [h,Ideal.absNorm_bot] at hnorm
    exact hnorm.ne_zero rfl
  exact ⟨⟨x,((hp.isMaximal hne).eq_of_le hI.ne_top (I.span_singleton_le_iff_mem.mpr hx)).symm⟩⟩

theorem prime_containing_two {I : Ideal (𝓞 K)} (hI : I.IsPrime) (h2 : (2:𝓞 K) ∈ I) :
    Submodule.IsPrincipal I := by
  have h : L^2*B ∈ I := by rw [factor_two]; exact neg_mem h2
  rcases hI.mem_or_mem h with h|h
  · apply principal_of_prime_norm_member hI (hI.mem_of_pow_mem (n:=2) h)
    rw [norm_L]; decide
  · apply principal_of_prime_norm_member hI h
    rw [norm_B]; decide

theorem prime_containing_three {I : Ideal (𝓞 K)} (hI : I.IsPrime) (h3 : (3:𝓞 K) ∈ I) :
    Submodule.IsPrincipal I := by
  have h : T^3 ∈ I := by
    rw [factor_three]
    exact I.mul_mem_right _ (neg_mem h3)
  apply principal_of_prime_norm_member hI (hI.mem_of_pow_mem (n:=3) h)
  rw [norm_T]; decide

theorem not_norm_five {I : Ideal (𝓞 K)} (hI0 : I≠⊥) (hn : Ideal.absNorm I=5) : False := by
  have he : Nat.card ((𝓞 K) ⧸ I) = 5 := by
    rw [← hn,Ideal.absNorm_of_ne_bot hI0,Submodule.cardQuot_apply]
  let : Finite ((𝓞 K) ⧸ I) := Nat.finite_of_card_ne_zero (by omega)
  let := Fintype.ofFinite ((𝓞 K) ⧸ I)
  rw [Nat.card_eq_fintype_card] at he
  let f := (ZMod.ringEquivOfPrime ((𝓞 K) ⧸ I) (by decide : Nat.Prime 5) he).symm.toRingHom.comp
    (Ideal.Quotient.mk I)
  have h := congrArg f A_relation
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero] at h
  exact (show ∀ z : ZMod 5, z^3+3*z^2-6≠0 by decide) (f A) h

theorem small_prime_principal {I : Ideal (𝓞 K)} (hI : I.IsPrime) (hI0 : I≠⊥)
    (hn : Ideal.absNorm I≤5) : Submodule.IsPrincipal I := by
  have h0 : Ideal.absNorm I ≠ 0 := by
    rw [Ne,Ideal.absNorm_eq_zero_iff]; exact hI0
  have h1 : Ideal.absNorm I ≠ 1 := by
    rw [Ne,Ideal.absNorm_eq_one_iff]; exact hI.ne_top
  have h := Ideal.absNorm_mem I
  have hs : Ideal.absNorm I=2 ∨ Ideal.absNorm I=3 ∨ Ideal.absNorm I=4 ∨ Ideal.absNorm I=5 := by omega
  rcases hs with hh|hh|hh|hh
  · rw [hh] at h; exact prime_containing_two hI (by simpa using h)
  · rw [hh] at h; exact prime_containing_three hI (by simpa using h)
  · rw [hh,show ((4:ℕ):𝓞 K)=2^2 by norm_num] at h
    exact prime_containing_two hI (hI.mem_of_pow_mem _ h)
  · exact (not_norm_five hI0 hh).elim

theorem complex_places : nrComplexPlaces K=1 := by
  have h := NumberField.sign_discr K
  rw [discr_K] at h
  have hc := (card_add_two_mul_card_eq_rank K).trans degree
  have hc' : nrComplexPlaces K = 0 ∨ nrComplexPlaces K = 1 := by omega
  rcases hc' with hh|hh
  · rw [hh,show (-324:ℤ).sign = -1 by decide] at h; norm_num at h
  · exact hh

theorem real_places : nrRealPlaces K=1 := by
  have hc := (card_add_two_mul_card_eq_rank K).trans degree
  rw [complex_places] at hc; omega

theorem minkowski_bound :
    (4/π)^1 * ((Nat.factorial 3:ℝ) / (3:ℝ)^3 * Real.sqrt |((-324:ℤ):ℝ)|) < 6 := by
  have hs : Real.sqrt 324 = 18 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)] ; norm_num
  norm_num [Nat.factorial,hs]
  rw [div_mul_eq_mul_div,div_lt_iff₀ Real.pi_pos]
  linarith only [Real.pi_gt_three]

theorem cubic_pid : IsPrincipalIdealRing (𝓞 K) := by
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hI hN
  apply small_prime_principal hI (nonZeroDivisors.ne_zero I.prop)
  rw [degree,complex_places,discr_K] at hN
  have h : (Ideal.absNorm (I:Ideal (𝓞 K)) : ℝ) < 6 := hN.trans_lt minkowski_bound
  have h' : Ideal.absNorm (I:Ideal (𝓞 K)) < 6 := by exact_mod_cast h
  omega

theorem class_number_one : NumberField.classNumber K = 1 :=
  NumberField.classNumber_eq_one_iff.mpr cubic_pid




end FctCube9.PureCubic
