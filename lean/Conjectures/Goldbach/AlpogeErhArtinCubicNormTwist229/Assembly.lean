import Mathlib
import Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229.CubicField229
import Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229.EulerAndLogDeriv
import Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229.ArtinNonvanishing
import Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229.BorelCaratheodoryPerron

/-!
# Final Assembly for `L-goldbach-alpoge-erh-artin-cubic-norm-twist-229`

Strips `n = 1`, `n = 229`, and higher prime powers `p ^ k` (`k ≥ 2`) from
`exists_cK_sub_vonMangoldt_twist_bound` to obtain the exact prime-sum bound
required by the frozen statement.
-/

namespace AlpogeCubic229

open scoped BigOperators Classical

noncomputable section

/-- Number of higher prime powers `p ^ k ≤ X` (`p.Prime, k ≥ 2`) is bounded by
`Nat.sqrt X * (Nat.log 2 X + 1)`. -/
theorem card_higher_prime_powers_le (X : ℕ) (_hX : 2 ≤ X) :
    ((Finset.Icc 1 X).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card ≤
      Nat.sqrt X * (Nat.log 2 X + 1) := by
  let S := (Finset.Icc 1 X).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)
  let P := (Finset.Icc 2 (Nat.sqrt X)) ×ˢ (Finset.Icc 2 (Nat.log 2 X + 2))
  have hsub : S ⊆ P.image (fun pk : ℕ × ℕ => pk.1 ^ pk.2) := by
    intro n hn
    obtain ⟨hn_Icc, hn_pp, hn_not_prime⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn_Icc
    rw [isPrimePow_nat_iff] at hn_pp
    obtain ⟨p, k, hp, hk_pos, rfl⟩ := hn_pp
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      rw [hk1, pow_one] at hn_not_prime
      exact hn_not_prime hp
    have hp_sq : p ^ 2 ≤ X := (Nat.pow_le_pow_right hp.pos hk2).trans hnX
    have hp_le_sqrt : p ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by simpa [sq] using hp_sq)
    have h2_pow : 2 ^ k ≤ X := (Nat.pow_le_pow_left hp.two_le k).trans hnX
    have hk_le_log : k ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by norm_num) h2_pow
    refine Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr ?_, rfl⟩
    exact ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_le_sqrt⟩, Finset.mem_Icc.mpr ⟨hk2, by omega⟩⟩
  calc S.card ≤ (P.image (fun pk : ℕ × ℕ => pk.1 ^ pk.2)).card := Finset.card_le_card hsub
    _ ≤ P.card := Finset.card_image_le
    _ = (Finset.Icc 2 (Nat.sqrt X)).card * (Finset.Icc 2 (Nat.log 2 X + 2)).card := Finset.card_product _ _
    _ ≤ Nat.sqrt X * (Nat.log 2 X + 1) := by
        have h1 : (Finset.Icc 2 (Nat.sqrt X)).card ≤ Nat.sqrt X := by
          rw [Nat.card_Icc]; omega
        have h2 : (Finset.Icc 2 (Nat.log 2 X + 2)).card = Nat.log 2 X + 1 := by
          rw [Nat.card_Icc]; omega
        rw [h2]
        exact Nat.mul_le_mul_right _ h1

/-- **Main Assembled Theorem**: matches the exact frozen statement of
`Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229`. -/
theorem main_alpoge_erh_artin_cubic_norm_twist_229
    (hERH : ERHHyp) (hArtin : ArtinHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q)
      (X : ℕ), 2 ≤ X → (q : ℝ) ≤ (Real.log X) ^ 8 →
      ‖∑ p ∈ (Finset.Icc 2 X).filter (fun p => p.Prime ∧ p ≠ 229),
        (↑(((rootCount229 p : ℝ) - 1) * Real.log p) : ℂ) * chi p‖ ≤
          C * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 4 := by
  obtain ⟨C0, hC0_pos, hmain⟩ := exists_cK_sub_vonMangoldt_twist_bound hERH hArtin
  refine ⟨C0 + 100, by linarith, fun q hq chi X hX2 hq_le => ?_⟩
  let S_pr := (Finset.Icc 2 X).filter (fun p => p.Prime ∧ p ≠ 229)
  have hS_sub : S_pr ⊆ Finset.Icc 1 X := by
    intro p hp
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_Icc.mpr ⟨by omega, h1.2⟩
  -- Rewrite the prime sum as ∑ p ∈ S_pr, dCoeff q chi p
  have hpr_eq : (∑ p ∈ S_pr, (↑(((rootCount229 p : ℝ) - 1) * Real.log p) : ℂ) * chi p) =
      ∑ p ∈ S_pr, dCoeff q chi p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2.1
    dsimp [dCoeff]
    rw [cK_prime hp_prime, ArithmeticFunction.vonMangoldt_apply_prime hp_prime]
    congr 1
    push_cast
    ring
  rw [hpr_eq]
  -- Split ∑_{n ∈ Icc 1 X} dCoeff q chi n = ∑_{p ∈ S_pr} + ∑_{n ∈ Icc 1 X \ S_pr}
  have hsplit : (∑ n ∈ Finset.Icc 1 X, dCoeff q chi n) =
      (∑ p ∈ S_pr, dCoeff q chi p) + ∑ n ∈ (Finset.Icc 1 X) \ S_pr, dCoeff q chi n := by
    rw [add_comm, Finset.sum_sdiff hS_sub]
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hlog_ge1 : 1 ≤ Real.log (2 * (q : ℝ) * X) := by
    have h4 : Real.exp 1 ≤ 2 * (q : ℝ) * (X : ℝ) := by
      have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      nlinarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 * (q : ℝ) * X) := Real.log_le_log (Real.exp_pos 1) h4
  have hlogX_le : Real.log (X : ℝ) ≤ Real.log (2 * (q : ℝ) * X) :=
    Real.log_le_log hX_pos (by nlinarith)
  -- Bound the remainder sum over (Icc 1 X) \ S_pr
  have hrem_bd : ‖∑ n ∈ (Finset.Icc 1 X) \ S_pr, dCoeff q chi n‖ ≤
      100 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 4 := by
    -- Only n = 229 and higher prime powers contribute nonzero terms!
    let S_hp := (Finset.Icc 1 X).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)
    have hsupp : ∀ n ∈ (Finset.Icc 1 X) \ S_pr,
        dCoeff q chi n ≠ 0 → n ∈ insert 229 S_hp := by
      intro n hn hne0
      obtain ⟨hn_Icc, hn_not_pr⟩ := Finset.mem_sdiff.mp hn
      obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn_Icc
      by_cases h229 : n = 229
      · exact Finset.mem_insert.mpr (Or.inl h229)
      · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hn_Icc, ?_, ?_⟩)
        · by_contra hnot_pp
          apply hne0
          have hv0 : ArithmeticFunction.vonMangoldt n = 0 :=
            ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot_pp
          have hc0 : cK n = 0 := by
            have hle := cK_le_three_vonMangoldt n
            have hge := cK_nonneg n
            linarith
          simp [dCoeff, hv0, hc0]
        · intro hp
          apply hn_not_pr
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hnX⟩, hp, h229⟩
    have hsum_eq : (∑ n ∈ (Finset.Icc 1 X) \ S_pr, dCoeff q chi n) =
        ∑ n ∈ ((Finset.Icc 1 X) \ S_pr) ∩ insert 229 S_hp, dCoeff q chi n := by
      refine (Finset.sum_subset Finset.inter_subset_left fun n hn hnot => ?_).symm
      by_contra hne0
      exact hnot (Finset.mem_inter.mpr ⟨hn, hsupp n hn hne0⟩)
    rw [hsum_eq]
    have hdCoeff_le : ∀ n ∈ ((Finset.Icc 1 X) \ S_pr) ∩ insert 229 S_hp,
        ‖dCoeff q chi n‖ ≤ 4 * Real.log (2 * (q : ℝ) * X) := by
      intro n hn
      have hn_Icc : n ∈ Finset.Icc 1 X := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hn).1).1
      obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn_Icc
      unfold dCoeff
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hchi := norm_dirichletChar_le_one chi (n : ZMod q)
      have h1 : |cK n - ArithmeticFunction.vonMangoldt n| ≤ 4 * ArithmeticFunction.vonMangoldt n := by
        have hc0 := cK_nonneg n
        have hc3 := cK_le_three_vonMangoldt n
        have hv0 := ArithmeticFunction.vonMangoldt_nonneg (n := n)
        rw [abs_le]; constructor <;> linarith
      have hv_le : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log
      have hlogn_le : Real.log (n : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnX)
      calc _ ≤ (4 * ArithmeticFunction.vonMangoldt n) * 1 :=
            mul_le_mul h1 hchi (norm_nonneg _) (by positivity)
        _ ≤ 4 * Real.log (2 * (q : ℝ) * X) := by linarith
    have hcard_le : (((Finset.Icc 1 X) \ S_pr) ∩ insert 229 S_hp).card ≤
        1 + Nat.sqrt X * (Nat.log 2 X + 1) := by
      calc _ ≤ (insert 229 S_hp).card := Finset.card_le_card Finset.inter_subset_right
        _ ≤ S_hp.card + 1 := Finset.card_insert_le _ _
        _ ≤ 1 + Nat.sqrt X * (Nat.log 2 X + 1) := by linarith [card_higher_prime_powers_le X hX2]
    have hsqrt_le : (Nat.sqrt X : ℝ) ≤ Real.rpow (X : ℝ) (3 / 4) := by
      have h1 : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) hX_pos.le, sq]
        exact_mod_cast Nat.sqrt_le X
      have h2 : Real.sqrt (X : ℝ) = Real.rpow (X : ℝ) (1 / 2) := Real.sqrt_eq_rpow _
      have h3 : Real.rpow (X : ℝ) (1 / 2) ≤ Real.rpow (X : ℝ) (3 / 4) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      linarith
    have hlog2_le : ((Nat.log 2 X : ℕ) : ℝ) ≤ 2 * Real.log (2 * (q : ℝ) * X) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 X) ≤ (X : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
      have hlog := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hlog
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 X)]
    have hcard_real : ((((Finset.Icc 1 X) \ S_pr) ∩ insert 229 S_hp).card : ℝ) ≤
        4 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) := by
      have h1 : ((((Finset.Icc 1 X) \ S_pr) ∩ insert 229 S_hp).card : ℝ) ≤
          1 + (Nat.sqrt X : ℝ) * (((Nat.log 2 X : ℕ) : ℝ) + 1) := by
        exact_mod_cast hcard_le
      have hX34_ge1 : 1 ≤ Real.rpow (X : ℝ) (3 / 4) := Real.one_le_rpow (by linarith) (by norm_num)
      have hprod : (Nat.sqrt X : ℝ) * (((Nat.log 2 X : ℕ) : ℝ) + 1) ≤
          Real.rpow (X : ℝ) (3 / 4) * (3 * Real.log (2 * (q : ℝ) * X)) :=
        mul_le_mul hsqrt_le (by linarith) (by positivity) (by positivity)
      nlinarith
    have hlog2_le4 : Real.log (2 * (q : ℝ) * X) ^ 2 ≤ Real.log (2 * (q : ℝ) * X) ^ 4 := by
      have hsq : 1 ≤ Real.log (2 * (q : ℝ) * X) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (Real.log (2 * (q : ℝ) * X))]
    calc ‖∑ n ∈ ((Finset.Icc 1 X) \ S_pr) ∩ insert 229 S_hp, dCoeff q chi n‖
        ≤ ∑ n ∈ ((Finset.Icc 1 X) \ S_pr) ∩ insert 229 S_hp, ‖dCoeff q chi n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ ((Finset.Icc 1 X) \ S_pr) ∩ insert 229 S_hp, (4 * Real.log (2 * (q : ℝ) * X)) :=
          Finset.sum_le_sum hdCoeff_le
      _ = ((((Finset.Icc 1 X) \ S_pr) ∩ insert 229 S_hp).card : ℝ) * (4 * Real.log (2 * (q : ℝ) * X)) := by
          simp
      _ ≤ (4 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X)) * (4 * Real.log (2 * (q : ℝ) * X)) :=
          mul_le_mul_of_nonneg_right hcard_real (by positivity)
      _ = 16 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 2 := by ring
      _ ≤ 100 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 4 := by
          have hnn : 0 ≤ Real.rpow (X : ℝ) (3 / 4) := Real.rpow_nonneg hX_pos.le _
          nlinarith [sq_nonneg (Real.log (2 * (q : ℝ) * X))]
  -- Combine main bound and remainder bound
  have hmain_bd := hmain q chi X hX2 hq_le
  have hlog3_le4 : Real.log (2 * (q : ℝ) * X) ^ 3 ≤ Real.log (2 * (q : ℝ) * X) ^ 4 := by
    have hnn : 0 ≤ Real.log (2 * (q : ℝ) * X) ^ 3 := by positivity
    nlinarith
  have hpr_sub : (∑ p ∈ S_pr, dCoeff q chi p) =
      (∑ n ∈ Finset.Icc 1 X, dCoeff q chi n) - ∑ n ∈ (Finset.Icc 1 X) \ S_pr, dCoeff q chi n := by
    linear_combination -hsplit
  rw [hpr_sub]
  calc ‖(∑ n ∈ Finset.Icc 1 X, dCoeff q chi n) - ∑ n ∈ (Finset.Icc 1 X) \ S_pr, dCoeff q chi n‖
      ≤ ‖∑ n ∈ Finset.Icc 1 X, dCoeff q chi n‖ + ‖∑ n ∈ (Finset.Icc 1 X) \ S_pr, dCoeff q chi n‖ :=
        norm_sub_le _ _
    _ ≤ C0 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 3 +
        100 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 4 := by
          exact add_le_add hmain_bd hrem_bd
    _ ≤ (C0 + 100) * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 4 := by
          have hnn : 0 ≤ C0 * Real.rpow (X : ℝ) (3 / 4) :=
            mul_nonneg hC0_pos.le (Real.rpow_nonneg hX_pos.le _)
          nlinarith

end

end AlpogeCubic229
