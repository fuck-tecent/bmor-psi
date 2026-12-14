import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart1
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.Zeta

/-
Adapted from Conjectures.Goldbach.AgfHighdegShanksSevenMitsuiTpTernaryTheorem.PNT
in https://github.com/CGandGameEngineLearner/goldbach-proofs (Apache-2.0).
-/

/-! Prime ideal theorem and principal-character Siegel-Walfisz estimate for `K7 = ℚ(ζ_7)^+`. -/

open NumberField Finset Filter OAI.LargePrimeGaps
open scoped Classical

noncomputable section

namespace Shanks7

lemma extend_log_bound (f : ℕ → ℝ) (B : ℝ) {M : ℝ} (hM : 0 < M)
    (h : ∀ᶠ X : ℕ in atTop, |f X| ≤ M * X / Real.log (X : ℝ) ^ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      |f X| ≤ C * X / Real.log (X : ℝ) ^ B := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  let err (n : ℕ) := |f n| * Real.log (n : ℝ) ^ B
  let C := max M (∑ n ∈ Finset.range N, |err n|)
  have hmc : M ≤ C := le_max_left _ _
  have hc := hM.trans_le hmc
  refine ⟨C, hc, fun X hX => ?_⟩
  have hx : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X from hX)
  have hl := Real.rpow_pos_of_pos (Real.log_pos hx) B
  by_cases hn : N ≤ X
  · exact (hN X hn).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hmc (Nat.cast_nonneg _)) hl.le)
  · rw [le_div_iff₀ hl]
    have hb : |err X| ≤ ∑ n ∈ Finset.range N, |err n| :=
      Finset.single_le_sum (f := fun n => |err n|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (lt_of_not_ge hn))
    exact (le_abs_self (err X)).trans (hb.trans ((le_max_right _ _).trans
      (le_mul_of_one_le_right hc.le hx.le)))

private lemma idealVm_prefix7 (X : ℕ) :
    ((∑ I ∈ CMGold.idealBall K7 X, CMGold.vm I : ℝ) : ℂ) =
      primeCharacterPrefix (X : ℝ) (1 : DirichletCharacter ℂ 1) +
        ∑ χ ∈ evenNonTriv7, primeCharacterPrefix (X : ℝ) χ := by
  rw [Complex.ofReal_sum, CMGold.sum_idealBall_eq_sum_norm]
  simp_rw [sum_idealLayer_vm_eq_shanks]
  unfold primeCharacterPrefix
  rw [Nat.floor_natCast, Finset.sum_comm, ← Finset.sum_add_distrib,
    show Finset.Icc 1 X = Finset.Ioc 0 X from Finset.Icc_succ_left_eq_Ioc _ _]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h1 : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
    rw [Subsingleton.elim (n : ZMod 1) 1, map_one]
  rw [h1, add_mul, Finset.sum_mul]

private lemma idealVm_error7 (X : ℕ) :
    (((∑ I ∈ CMGold.idealBall K7 X, CMGold.vm I) - (X : ℝ) : ℝ) : ℂ) =
      primeCharacterError (X : ℝ) (1 : DirichletCharacter ℂ 1) +
        ∑ χ ∈ evenNonTriv7, primeCharacterError (X : ℝ) χ := by
  have hχ : ∀ χ ∈ evenNonTriv7,
      primeCharacterError (X : ℝ) χ = primeCharacterPrefix (X : ℝ) χ := by
    intro χ h
    rw [primeCharacterError, ite_eq_right (ne_one_of_mem_evenNonTriv7 h), sub_zero]
  rw [Complex.ofReal_sub, idealVm_prefix7, Finset.sum_congr rfl hχ,
    primeCharacterError, ite_eq_left rfl]
  ring

/-- Prime ideal theorem for `K7` with arbitrary logarithmic saving. -/
theorem shanks_prime_ideal_theorem (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      |(∑ I ∈ CMGold.idealBall K7 X, CMGold.vm I) - (X : ℝ)| ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
  obtain ⟨M, hM, x₀, hx₀, hSW⟩ := OAI.LargePrimeGaps.siegelWalfisz B 1 hB zero_lt_one
  refine extend_log_bound (fun X => (∑ I ∈ CMGold.idealBall K7 X, CMGold.vm I) - (X : ℝ)) B
    (M := (1 + (evenNonTriv7.card : ℝ)) * M) (by positivity) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x₀),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (7 : ℝ))] with X hx hlog
  change (7 : ℝ) ≤ Real.log (X : ℝ) at hlog
  have hsw1 := hSW (X : ℝ) hx 1 zero_lt_one (by
    rw [Real.rpow_one, Nat.cast_one]
    linarith) 1 DirichletCharacter.isPrimitive_one_level_one
  have hsw : ∀ χ ∈ evenNonTriv7, ‖primeCharacterError (X : ℝ) χ‖ ≤
      M * (X : ℝ) * (Real.log (X : ℝ)) ^ (-B) := by
    intro χ hχ
    have hprim : χ.IsPrimitive :=
      ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp χ.conductor_dvd_level).resolve_left
        (mt DirichletCharacter.eq_one_iff_conductor_eq_one.mpr (ne_one_of_mem_evenNonTriv7 hχ))
    exact hSW (X : ℝ) hx 7 (by decide) (by rw [Real.rpow_one]; exact hlog) χ hprim
  have hsum := (norm_sum_le evenNonTriv7 (fun χ => primeCharacterError (X : ℝ) χ)).trans
    (Finset.sum_le_card_nsmul evenNonTriv7 _ _ hsw)
  rw [nsmul_eq_mul] at hsum
  rw [← Real.norm_eq_abs, ← Complex.norm_real, idealVm_error7 X]
  refine (norm_add_le _ _).trans ((add_le_add hsw1 hsum).trans ?_)
  rw [Real.rpow_neg (Real.log_pos (hx₀.trans_le hx)).le, div_eq_mul_inv]
  exact le_of_eq (by ring)

private lemma bad_prime_power_dvd7 {P : Ideal (𝓞 K7)} (hP : Prime P) {k X : ℕ}
    (hx : Ideal.absNorm (P ^ k) ≤ X) {d : 𝓞 K7} (hn : ¬ IsCoprime (P ^ k) (CMGold.spanI d)) :
    P ^ k ∣ CMGold.spanI d ^ ⌊Real.log (X : ℝ) / Real.log 2⌋₊ := by
  have hne : P ⊔ CMGold.spanI d ≠ ⊤ := fun e => hn (Ideal.isCoprime_iff_sup_eq.mpr e).pow_left
  have he : P = P ⊔ CMGold.spanI d :=
    ((Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero).eq_of_le hne le_sup_left
  have hd : P ∣ CMGold.spanI d := Ideal.dvd_iff_le.mpr (le_sup_right.trans_eq he.symm)
  have h2k : 2 ^ k ≤ X := by
    rw [map_pow] at hx
    exact (Nat.pow_le_pow_left (CMGold.two_le_absNorm_of_prime hP) k).trans hx
  refine (pow_dvd_pow_of_dvd hd k).trans (pow_dvd_pow _ (Nat.le_floor ?_))
  rw [le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)), ← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast h2k)

lemma vm_not_coprime_le_log7 (X : ℕ) (hX : 2 ≤ X) (d : 𝓞 K7) (hd : d ≠ 0) :
    (∑ I ∈ (CMGold.idealBall K7 X).filter (fun I => ¬ IsCoprime I (CMGold.spanI d)), CMGold.vm I) ≤
      Real.log (X : ℝ) / Real.log 2 * (CMGold.nrm d : ℝ) := by
  let S := (CMGold.idealBall K7 X).filter (fun I => ¬ IsCoprime I (CMGold.spanI d))
  let m := ⌊Real.log (X : ℝ) / Real.log 2⌋₊
  have hm : CMGold.spanI d ^ m ≠ 0 := pow_ne_zero _ (mt CMGold.spanI_eq_zero.mp hd)
  have hsub : S.filter IsPrimePow ⊆ CMGold.idealDivisors (CMGold.spanI d ^ m) := by
    intro I hI
    obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hI
    obtain ⟨P, k, hP, _, rfl⟩ := hp
    obtain ⟨hball, hbad⟩ := Finset.mem_filter.mp hi
    exact (CMGold.mem_idealDivisors hm).mpr
      (bad_prime_power_dvd7 hP (CMGold.mem_idealBall.mp hball).2 hbad)
  have hsupport : ∀ I ∈ S, CMGold.vm I ≠ 0 → IsPrimePow I := by
    intro I _ hv
    by_contra h
    exact hv (by rw [CMGold.vm, dite_eq_right h])
  rw [← Finset.sum_filter_of_ne hsupport]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun I _ _ => CMGold.vm_nonneg I)).trans ?_
  rw [CMGold.sum_idealDivisors_vm hm, map_pow, CMGold.absNorm_spanI, Nat.cast_pow, Real.log_pow]
  have hl : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ X by omega))
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact (mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg _))
    (Nat.cast_nonneg m)).trans
      (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hl hl2.le)) (Nat.cast_nonneg _))

private lemma log_over_log_two_bound7 (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      |Real.log (X : ℝ) / Real.log 2| ≤ C * X / (Real.log (X : ℝ)) ^ B := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine extend_log_bound (fun X => Real.log (X : ℝ) / Real.log 2) B
    (M := 1 / Real.log 2) (by positivity) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (B + 1) zero_lt_one),
    eventually_ge_atTop (2 : ℕ)] with X h hX
  have hl := Real.log_pos (by exact_mod_cast (show 1 < X from hX) : 1 < (X : ℝ))
  rw [Real.rpow_one, Real.rpow_add_one hl.ne'] at h
  rw [abs_of_pos (div_pos hl hl2), le_div_iff₀ (Real.rpow_pos_of_pos hl B)]
  calc
    _ = (1 / Real.log 2) * (Real.log (X : ℝ) ^ B * Real.log (X : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

theorem not_coprime_error7 (B : ℝ) (_hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → ∀ d : 𝓞 K7, d ≠ 0 →
      (∑ I ∈ (CMGold.idealBall K7 X).filter (fun I => ¬ IsCoprime I (CMGold.spanI d)), CMGold.vm I) ≤
        C * CMGold.nrm d * X / (Real.log (X : ℝ)) ^ B := by
  obtain ⟨C, hc, hlog⟩ := log_over_log_two_bound7 B
  refine ⟨C, hc, fun X hX d hd => (vm_not_coprime_le_log7 X hX d hd).trans ?_⟩
  refine (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hlog X hX))
    (Nat.cast_nonneg (CMGold.nrm d))).trans ?_
  exact le_of_eq (by ring)

private lemma principal_vm_sum7 (X : ℕ) (d : 𝓞 K7) (ξ : Ideal (𝓞 K7) → ℂ)
    (hξ : ∀ I, I ≠ 0 → ξ I = if IsCoprime I (CMGold.spanI d) then 1 else 0) :
    (∑ I ∈ CMGold.idealBall K7 X, (CMGold.vm I : ℂ) * ξ I) - (X : ℂ) =
      ((((∑ I ∈ CMGold.idealBall K7 X, CMGold.vm I) - (X : ℝ)) -
        ∑ I ∈ (CMGold.idealBall K7 X).filter (fun I => ¬ IsCoprime I (CMGold.spanI d)), CMGold.vm I : ℝ) : ℂ) := by
  have he : (∑ I ∈ CMGold.idealBall K7 X, (CMGold.vm I : ℂ) * ξ I) =
      ((∑ I ∈ (CMGold.idealBall K7 X).filter (fun I => IsCoprime I (CMGold.spanI d)), CMGold.vm I : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [hξ I (CMGold.mem_idealBall.mp hI).1]
    split <;> simp
  rw [he, ← Finset.sum_filter_add_sum_filter_not (CMGold.idealBall K7 X)
    (fun I => IsCoprime I (CMGold.spanI d)) CMGold.vm, Complex.ofReal_sub, Complex.ofReal_sub,
    Complex.ofReal_natCast, Complex.ofReal_add]
  ring

theorem shanks_siegel_walfisz_principal : CMGold.SWPrincipalEstimate K7 := by
  intro B hB
  obtain ⟨A, ha, hpit⟩ := shanks_prime_ideal_theorem B hB
  obtain ⟨C, hc, hbad⟩ := not_coprime_error7 B hB
  refine ⟨A + C, add_pos ha hc, fun X hX d hd ξ hξ => ?_⟩
  have hn : 1 ≤ (CMGold.nrm d : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (CMGold.nrm_eq_zero.not.mpr hd)
  have hl := Real.log_pos (by exact_mod_cast (show 1 < X from hX) : 1 < (X : ℝ))
  have hmain := (hpit X hX).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ha.le hn) (Nat.cast_nonneg X))
    (Real.rpow_pos_of_pos hl B).le)
  rw [principal_vm_sum7 X d ξ hξ, Complex.norm_real]
  refine (norm_sub_le _ _).trans ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun I _ => CMGold.vm_nonneg I)]
  refine (add_le_add hmain (hbad X hX d hd)).trans ?_
  exact le_of_eq (by ring)

end Shanks7
end
