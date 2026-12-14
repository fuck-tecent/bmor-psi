import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.CycloZeta

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.CycloPNT (Apache-2.0). -/

/- Adapted from zc635, QGold5HeckeL1 (Apache-2.0).
The error term now contains all nontrivial characters modulo p. -/
open NumberField Finset Filter OAI.LargePrimeGaps
open scoped Classical
noncomputable section
namespace CMGold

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

variable (K : Type) [Field K] [NumberField K] (p : ℕ) [hp : Fact (p = 8)] [NeZero p]
  [hK : IsCyclotomicExtension {p} ℚ K]

private lemma idealVm_prefix (X : ℕ) :
    ((∑ I ∈ idealBall K X, vm I : ℝ) : ℂ) =
      primeCharacterPrefix (X : ℝ) (1 : DirichletCharacter ℂ 1) +
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ p)).erase 1,
          primeCharacterPrefix (X : ℝ) χ := by
  rw [Complex.ofReal_sum, sum_idealBall_eq_sum_norm]
  simp_rw [sum_idealLayer_vm_eq K p]
  unfold primeCharacterPrefix
  rw [Nat.floor_natCast, Finset.sum_comm, ← Finset.sum_add_distrib,
    show Finset.Icc 1 X = Finset.Ioc 0 X from Finset.Icc_succ_left_eq_Ioc _ _]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h1 : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
    rw [Subsingleton.elim (n : ZMod 1) 1, map_one]
  rw [h1, add_mul, Finset.sum_mul]

private lemma idealVm_error (X : ℕ) :
    (((∑ I ∈ idealBall K X, vm I) - (X : ℝ) : ℝ) : ℂ) =
      primeCharacterError (X : ℝ) (1 : DirichletCharacter ℂ 1) +
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ p)).erase 1,
          primeCharacterError (X : ℝ) χ := by
  have hχ : ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ p)).erase 1,
      primeCharacterError (X : ℝ) χ = primeCharacterPrefix (X : ℝ) χ := by
    intro χ h
    rw [primeCharacterError, ite_eq_right (Finset.mem_erase.mp h).1, sub_zero]
  rw [Complex.ofReal_sub, idealVm_prefix K p, Finset.sum_congr rfl hχ,
    primeCharacterError, ite_eq_left rfl]
  ring

include hp hK in
/-- Prime ideal theorem with a saving of any fixed positive power of the logarithm. -/
theorem cyclo_prime_ideal_theorem (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      |(∑ I ∈ idealBall K X, vm I) - (X : ℝ)| ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
  obtain ⟨M, hM, x₀, hx₀, hSW⟩ := OAI.LargePrimeGaps.siegelWalfisz B 1 hB zero_lt_one
  let T := (univ : Finset (DirichletCharacter ℂ p)).erase 1
  refine extend_log_bound (fun X => (∑ I ∈ idealBall K X, vm I) - (X : ℝ)) B
    (M := (1 + (T.card : ℝ)) * M) (by positivity) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x₀),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (p : ℝ))] with X hx hlog
  change (p : ℝ) ≤ Real.log (X : ℝ) at hlog
  have h1 : 1 ≤ (p : ℝ) := by exact_mod_cast (NeZero.pos p : 1 ≤ p)
  have hsw1 := hSW (X : ℝ) hx 1 zero_lt_one (by
    rw [Real.rpow_one, Nat.cast_one]
    exact h1.trans hlog) 1 DirichletCharacter.isPrimitive_one_level_one
  have hsw : ∀ χ ∈ T, ‖primeCharacterError (X : ℝ) χ‖ ≤
      M * (X : ℝ) * (Real.log (X : ℝ)) ^ (-B) := by
    intro χ hχ
    have hne := (Finset.mem_erase.mp hχ).1
    have hd := χ.conductor_dvd_level
    have h2 : 2 ∣ χ.conductor := by
      have hd := hd.trans (dvd_of_eq hp.out)
      have hn : χ.conductor ≠ 1 := mt DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hne
      have he : χ.conductor ∈ Finset.Icc 1 8 :=
        Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero χ.conductor_ne_zero, Nat.le_of_dvd (by decide) hd⟩
      generalize χ.conductor = m at hd hn he ⊢
      fin_cases he <;> revert hn hd <;> decide
    have h0 : 0 < χ.conductor := Nat.pos_of_ne_zero χ.conductor_ne_zero
    have hcond : (χ.conductor : ℝ) ≤ p := by exact_mod_cast Nat.le_of_dvd (NeZero.pos p) hd
    have he : primeCharacterError (X : ℝ) χ = primeCharacterError (X : ℝ) χ.primitiveCharacter := by
      rw [primeCharacterError, primeCharacterError, OAI.LargePrimeGaps.primitiveCharacter_eq_one_iff (NeZero.pos p)]
      congr 1
      unfold primeCharacterPrefix
      refine sum_congr rfl fun n _ => ?_
      by_cases hn : n.Coprime p
      · have ha := χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime
        simp only [Int.cast_natCast] at ha
        rw [ha]
      · have ht : 2 ∣ n := by
          rw [hp.out] at hn
          by_contra h
          exact hn ((Nat.prime_two.coprime_iff_not_dvd.mpr h).symm.pow_right 3)
        have hn' : ¬ n.Coprime χ.conductor := fun h =>
          Nat.prime_two.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd ht h2 : 2 ∣ 1)
        rw [MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime _ _).mp hn),
          MulChar.map_nonunit χ.primitiveCharacter (mt (ZMod.isUnit_iff_coprime _ _).mp hn')]
    rw [he]
    exact hSW (X : ℝ) hx χ.conductor h0 (by rw [Real.rpow_one]; exact hcond.trans hlog)
      χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
  have hsum := (norm_sum_le T (fun χ => primeCharacterError (X : ℝ) χ)).trans
    (Finset.sum_le_card_nsmul T _ _ hsw)
  rw [nsmul_eq_mul] at hsum
  rw [← Real.norm_eq_abs, ← Complex.norm_real, idealVm_error K p X]
  refine (norm_add_le _ _).trans ((add_le_add hsw1 hsum).trans ?_)
  rw [Real.rpow_neg (Real.log_pos (hx₀.trans_le hx)).le, div_eq_mul_inv]
  exact le_of_eq (by ring)

end CMGold
end
