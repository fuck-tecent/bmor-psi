import Conjectures.Goldbach.Anon16Fermat7p11.Part7Arithmetic

noncomputable section
namespace F711.D0
open NumberField Polynomial

theorem discr_base_le : (NumberField.discr K).natAbs ≤ 49 := by
  let E := CyclotomicField 7 ℚ
  have hL := CyclotomicField.isCyclotomicExtension 7 ℚ
  rw [Subsingleton.elim (CyclotomicField.algebra 7 ℚ)
    (DivisionRing.toRatAlgebra (R := CyclotomicField 7 ℚ))] at hL
  let z := IsCyclotomicExtension.zeta 7 ℚ E
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hz : IsPrimitiveRoot z 7 := IsCyclotomicExtension.zeta_spec 7 ℚ E
  have hφ := IsPrimitiveRoot.isRoot_cyclotomic (by decide : 0 < 7) hz
  rw [cyclotomic_prime, IsRoot.def] at hφ
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,eval_add,eval_pow,
    eval_X,eval_one,zero_add,pow_zero] at hφ
  have hr : f.eval₂ (algebraMap ℚ E) (2-(z+z⁻¹)) = 0 := by
    rw [f_rat]
    simp only [eval₂_sub,eval₂_add,eval₂_mul,eval₂_X,eval₂_pow,eval₂_ofNat]
    have hn := hz.ne_zero (by decide)
    field_simp
    linear_combination -hφ
  let : Algebra K E := (AdjoinRoot.lift (algebraMap ℚ E) _ hr).toAlgebra
  have hdim := Module.finrank_mul_finrank ℚ K E
  rw [F711.degree,IsCyclotomicExtension.finrank (n := 7) E
    (cyclotomic.irreducible_rat (by norm_num)),Nat.totient_prime (by decide : Nat.Prime 7)] at hdim
  have h2 : Module.finrank K E = 2 := by omega
  have hd := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) E (𝓞 E)
  rw [IsCyclotomicExtension.Rat.discr_prime 7 E,h2] at hd
  have hdv : (NumberField.discr K).natAbs ^ 2 ∣ 7^5 := ⟨_, by rw [mul_comm]; exact hd⟩
  obtain ⟨n,hn,h⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 7)).mp
    ((dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans hdv)
  rw [h] at hdv ⊢
  interval_cases n <;> first | decide | exact absurd hdv (by decide)

theorem pid_base : IsPrincipalIdealRing (𝓞 K) := by
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
  have h := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [F711.degree] at h ⊢
  have hb : |(NumberField.discr K : ℝ)| ≤ 49 := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast discr_base_le
  rw [Int.cast_abs]
  apply lt_of_le_of_lt hb
  have hc : InfinitePlace.nrComplexPlaces K ≤ 1 := by omega
  interval_cases InfinitePlace.nrComplexPlaces K
  · norm_num [Nat.factorial]
  · norm_num [Nat.factorial]
    calc
      _ < (2 * (3.14 / 4) * (9 / 2) : ℝ)^2 := by norm_num
      _ ≤ _ := by gcongr; exact Real.pi_gt_d2.le

end F711.D0
end
