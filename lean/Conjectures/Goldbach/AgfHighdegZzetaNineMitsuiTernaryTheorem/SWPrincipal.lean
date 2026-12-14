import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.SWDefs
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.CycloPNT

/-! The principal character omits the powers of prime ideals over the modulus.
All such powers of norm at most X divide one fixed power of the modulus ideal. -/

open NumberField Finset Filter
open scoped Classical
noncomputable section
namespace CMGoldNine

variable (K : Type) [Field K] [NumberField K]

private lemma bad_prime_power_dvd {P : Ideal (𝓞 K)} (hP : Prime P) {k X : ℕ}
    (hx : Ideal.absNorm (P ^ k) ≤ X) {d : 𝓞 K} (hn : ¬ IsCoprime (P ^ k) (spanI d)) :
    P ^ k ∣ spanI d ^ ⌊Real.log (X : ℝ) / Real.log 2⌋₊ := by
  have hne : P ⊔ spanI d ≠ ⊤ := fun e => hn (Ideal.isCoprime_iff_sup_eq.mpr e).pow_left
  have he : P = P ⊔ spanI d :=
    ((Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero).eq_of_le hne le_sup_left
  have hd : P ∣ spanI d := Ideal.dvd_iff_le.mpr (le_sup_right.trans_eq he.symm)
  have h2k : 2 ^ k ≤ X := by
    rw [map_pow] at hx
    exact (Nat.pow_le_pow_left (two_le_absNorm_of_prime hP) k).trans hx
  refine (pow_dvd_pow_of_dvd hd k).trans (pow_dvd_pow _ (Nat.le_floor ?_))
  rw [le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)), ← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast h2k)

lemma vm_not_coprime_le_log (X : ℕ) (hX : 2 ≤ X) (d : 𝓞 K) (hd : d ≠ 0) :
    (∑ I ∈ (idealBall K X).filter (fun I => ¬ IsCoprime I (spanI d)), vm I) ≤
      Real.log (X : ℝ) / Real.log 2 * (nrm d : ℝ) := by
  let S := (idealBall K X).filter (fun I => ¬ IsCoprime I (spanI d))
  let m := ⌊Real.log (X : ℝ) / Real.log 2⌋₊
  have hm : spanI d ^ m ≠ 0 := pow_ne_zero _ (mt spanI_eq_zero.mp hd)
  have hsub : S.filter IsPrimePow ⊆ idealDivisors (spanI d ^ m) := by
    intro I hI
    obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hI
    obtain ⟨P, k, hP, _, rfl⟩ := hp
    obtain ⟨hball, hbad⟩ := Finset.mem_filter.mp hi
    exact (mem_idealDivisors hm).mpr
      (bad_prime_power_dvd K hP (mem_idealBall.mp hball).2 hbad)
  have hsupport : ∀ I ∈ S, vm I ≠ 0 → IsPrimePow I := by
    intro I _ hv
    by_contra h
    exact hv (by rw [vm, dite_eq_right h])
  rw [← Finset.sum_filter_of_ne hsupport]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun I _ _ => vm_nonneg I)).trans ?_
  rw [sum_idealDivisors_vm hm, map_pow, absNorm_spanI, Nat.cast_pow, Real.log_pow]
  have hl : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ X by omega))
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact (mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg _))
    (Nat.cast_nonneg m)).trans
      (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hl hl2.le)) (Nat.cast_nonneg _))

private lemma log_over_log_two_bound (B : ℝ) :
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

theorem not_coprime_error (B : ℝ) (_hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → ∀ d : 𝓞 K, d ≠ 0 →
      (∑ I ∈ (idealBall K X).filter (fun I => ¬ IsCoprime I (spanI d)), vm I) ≤
        C * nrm d * X / (Real.log (X : ℝ)) ^ B := by
  obtain ⟨C, hc, hlog⟩ := log_over_log_two_bound B
  refine ⟨C, hc, fun X hX d hd => (vm_not_coprime_le_log K X hX d hd).trans ?_⟩
  refine (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hlog X hX))
    (Nat.cast_nonneg (nrm d))).trans ?_
  exact le_of_eq (by ring)

private lemma principal_vm_sum (X : ℕ) (d : 𝓞 K) (ξ : Ideal (𝓞 K) → ℂ)
    (hξ : ∀ I, I ≠ 0 → ξ I = if IsCoprime I (spanI d) then 1 else 0) :
    (∑ I ∈ idealBall K X, (vm I : ℂ) * ξ I) - (X : ℂ) =
      ((((∑ I ∈ idealBall K X, vm I) - (X : ℝ)) -
        ∑ I ∈ (idealBall K X).filter (fun I => ¬ IsCoprime I (spanI d)), vm I : ℝ) : ℂ) := by
  have he : (∑ I ∈ idealBall K X, (vm I : ℂ) * ξ I) =
      ((∑ I ∈ (idealBall K X).filter (fun I => IsCoprime I (spanI d)), vm I : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [hξ I (mem_idealBall.mp hI).1]
    split <;> simp
  rw [he, ← Finset.sum_filter_add_sum_filter_not (idealBall K X)
    (fun I => IsCoprime I (spanI d)) vm, Complex.ofReal_sub, Complex.ofReal_sub,
    Complex.ofReal_natCast, Complex.ofReal_add]
  ring

variable (p : ℕ) [hp : Fact p.Prime] [hK : IsCyclotomicExtension {p ^ 2} ℚ K]

include hp hK in
theorem cyclo_siegel_walfisz_principal : SWPrincipalEstimate K := by
  intro B hB
  obtain ⟨A, ha, hpit⟩ := cyclo_prime_ideal_theorem K p B hB
  obtain ⟨C, hc, hbad⟩ := not_coprime_error K B hB
  refine ⟨A + C, add_pos ha hc, fun X hX d hd ξ hξ => ?_⟩
  have hn : 1 ≤ (nrm d : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (nrm_eq_zero.not.mpr hd)
  have hl := Real.log_pos (by exact_mod_cast (show 1 < X from hX) : 1 < (X : ℝ))
  have hmain := (hpit X hX).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ha.le hn) (Nat.cast_nonneg X))
    (Real.rpow_pos_of_pos hl B).le)
  rw [principal_vm_sum K X d ξ hξ, Complex.norm_real]
  refine (norm_sub_le _ _).trans ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun I _ => vm_nonneg I)]
  refine (add_le_add hmain (hbad X hX d hd)).trans ?_
  exact le_of_eq (by ring)

end CMGoldNine
end
