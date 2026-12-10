import Mathlib
import Conjectures.Goldbach.KcOmegaShiftOddBetahat.TypeIOdd
import Conjectures.Goldbach.KcOmegaShiftOddBetahat.MainCountOdd

/-!
# Final interior count assembly for fixed even shift `b`

Combines `MainCount.typeII_Munion_bound`, `TypeIGeneral.typeI_M_general`, `KcShiftP71.vaughanRough`,
`ExplicitPsiSubTheta`, and Mathlib's unconditional PNT (`Chebyshev.tendsto_theta_div_atTop`) to prove
`count_mid_shift_bounds`.
-/

namespace KcOmegaShiftOdd

open Real Filter Topology Finset KcShiftP71 KcOmegaShiftEven
open scoped BigOperators Classical

noncomputable section

/-! ### 1. Prime-power error between Vaughan LHS and `lhsM` -/

private theorem FM_le_one_of_uniq_odd {b : ℤ} {x : ℕ} {M : Finset ℕ} {η : ℝ}
    (hx : 4 ≤ x) (hb_lt : (b.natAbs : ℝ) < (η / 2) * (x : ℝ))
    (hsmall : ∀ a ∈ M, 2 * (a : ℝ) * (Naux b x : ℝ) ^ ((1 : ℝ) / 2) < (η / 2) * (x : ℝ))
    (hM_pos : ∀ a ∈ M, 1 ≤ a)
    (huniq : ∀ m : ℕ, 1 ≤ m → m ≤ Naux b x →
      (M.filter (fun a => a ∣ m ∧ (m / a).Prime ∧ (Naux b x : ℝ) ^ ((1 : ℝ) / 2) < ((m / a : ℕ) : ℝ))).card ≤ 1)
    (n : ℕ) :
    0 ≤ FM (x : ℝ) b (M.image (2 * ·)) (wLog (x : ℝ)) (η * (x : ℝ)) (x : ℝ) n ∧
    FM (x : ℝ) b (M.image (2 * ·)) (wLog (x : ℝ)) (η * (x : ℝ)) (x : ℝ) n ≤ 1 := by
  have hxR : (1 : ℝ) < (x : ℝ) := by exact_mod_cast (show 1 < x by omega)
  unfold FM
  refine ⟨Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exacts [(wLog_bounds hxR _).1, le_rfl], ?_⟩
  rw [Finset.sum_image (fun a₁ _ a₂ _ h => by omega)]
  by_cases hwin : η * (x : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (x : ℝ)
  · have hposZ : (0 : ℤ) < (n : ℤ) - b := by
      have h1 : (b.natAbs : ℝ) < (n : ℝ) := by linarith
      have h2 : (b.natAbs : ℤ) < (n : ℤ) := by exact_mod_cast h1
      linarith [Int.le_natAbs (a := b)]
    set m := ((n : ℤ) - b).toNat
    have hmZ : (m : ℤ) = (n : ℤ) - b := Int.toNat_of_nonneg hposZ.le
    have hm_ge : (η / 2) * (x : ℝ) ≤ (m : ℝ) := by
      have h1 : (m : ℝ) = (n : ℝ) - (b : ℝ) := by
        have := congrArg (fun z : ℤ => (z : ℝ)) hmZ; push_cast at this; exact this
      have h2 : (b : ℝ) ≤ (b.natAbs : ℝ) := by
        have h : |(b : ℝ)| = (b.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
        exact h ▸ le_abs_self (b : ℝ)
      linarith
    have hm_leN : m ≤ Naux b x := by
      have h1 : (m : ℝ) ≤ (x : ℝ) + (b.natAbs : ℝ) := by
        have h2 : (m : ℝ) = (n : ℝ) - (b : ℝ) := by
          have := congrArg (fun z : ℤ => (z : ℝ)) hmZ; push_cast at this; exact this
        have h3 : -(b : ℝ) ≤ (b.natAbs : ℝ) := by
          have h : |(b : ℝ)| = (b.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
          exact h ▸ neg_le_abs (b : ℝ)
        linarith
      have h2 : m ≤ x + b.natAbs := by exact_mod_cast h1
      exact h2.trans (le_trans (by omega) (Naux_ge b x))
    by_cases h2m : 2 ∣ m
    · set m' := m / 2
      have hm'_pos : 1 ≤ m' := by
        have : 1 ≤ m := by omega
        exact Nat.div_pos (Nat.le_of_dvd this h2m) (by norm_num)
      have hm'_leN : m' ≤ Naux b x := (Nat.div_le_self m 2).trans hm_leN
      set F := M.filter (fun a => a ∣ m' ∧ (m' / a).Prime ∧ (Naux b x : ℝ) ^ ((1 : ℝ) / 2) < ((m' / a : ℕ) : ℝ))
      have hper : ∀ a ∈ M, (∑ q ∈ rng (x : ℝ) b,
          if Nat.Prime q ∧ ((2 * a : ℕ) : ℤ) * (q : ℤ) = (n : ℤ) - b ∧ η * (x : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (x : ℝ)
          then wLog (x : ℝ) (q : ℝ) else 0) ≤ if a ∈ F then (1 : ℝ) else 0 := by
        intro a ha
        by_cases haF : a ∈ F
        · rw [ite_eq_left haF]
          exact (g_bound (2 * a) (by have := hM_pos a ha; omega) ((n : ℤ) - b) (η * (x : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (x : ℝ))
            (wLog (x : ℝ)) (wLog_bounds hxR) (rng (x : ℝ) b)).2.trans (by split_ifs <;> norm_num)
        · rw [ite_eq_right haF]
          have hzero : ∀ q ∈ rng (x : ℝ) b,
              (if Nat.Prime q ∧ ((2 * a : ℕ) : ℤ) * (q : ℤ) = (n : ℤ) - b ∧ η * (x : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (x : ℝ)
                then wLog (x : ℝ) (q : ℝ) else 0) = 0 := fun q _ => by
            rw [ite_eq_right]; rintro ⟨hqp, hqeq, _, _⟩
            apply haF
            have hmulN : (2 * a) * q = m := by
              have : (((2 * a) * q : ℕ) : ℤ) = (m : ℤ) := by push_cast at hqeq ⊢; linarith
              exact_mod_cast this
            have hmul' : a * q = m' := by
              have h2eq : 2 * (a * q) = 2 * m' := by rw [← mul_assoc, hmulN, Nat.mul_div_cancel' h2m]
              omega
            have hdvd : a ∣ m' := ⟨q, hmul'.symm⟩
            have hqeq' : m' / a = q := Nat.div_eq_of_eq_mul_right (hM_pos a ha) hmul'.symm
            have hqgt : (Naux b x : ℝ) ^ ((1 : ℝ) / 2) < ((m' / a : ℕ) : ℝ) := by
              rw [hqeq']
              have hmulR : 2 * (a : ℝ) * (q : ℝ) = (m : ℝ) := by
                have : 2 * a * q = m := hmulN
                exact_mod_cast this
              have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast hM_pos a ha
              have h1 := hsmall a ha
              nlinarith only [h1, hmulR, ha0, hm_ge]
            exact Finset.mem_filter.mpr ⟨ha, hdvd, hqeq' ▸ hqp, hqgt⟩
          rw [Finset.sum_eq_zero hzero]
      calc ∑ a ∈ M, _ ≤ ∑ a ∈ M, (if a ∈ F then (1 : ℝ) else 0) := Finset.sum_le_sum hper
        _ = (F.card : ℝ) := by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ 1 := by exact_mod_cast huniq m' hm'_pos hm'_leN
    · rw [Finset.sum_eq_zero]; norm_num
      intro a _; refine Finset.sum_eq_zero fun q _ => ite_eq_right fun hc => h2m ?_
      have hmulN : (2 * a) * q = m := by
        have hc2 := hc.2.1
        have : (((2 * a) * q : ℕ) : ℤ) = (m : ℤ) := by push_cast at hc2 ⊢; linarith [hc2, hmZ]
        exact_mod_cast this
      exact ⟨a * q, by linarith⟩
  · rw [Finset.sum_eq_zero]; norm_num
    intro a _; exact Finset.sum_eq_zero fun q _ => ite_eq_right (fun h => hwin ⟨h.2.2.1, h.2.2.2⟩)

private theorem lhsM_sub_vaughan_le {b : ℤ} {x : ℕ} {M : Finset ℕ} {ζ' η : ℝ}
    (hx : 4 ≤ x) (hz_lt : Real.exp (Real.log (x : ℝ) ^ ζ') < η * (x : ℝ))
    (hFM01 : ∀ n, 0 ≤ FM (x : ℝ) b M (wLog (x : ℝ)) (η * (x : ℝ)) (x : ℝ) n ∧
      FM (x : ℝ) b M (wLog (x : ℝ)) (η * (x : ℝ)) (x : ℝ) n ≤ 1) :
    |(∑ n ∈ Finset.Icc 1 x, ArithmeticFunction.vonMangoldt n *
        Rz (Real.exp (Real.log (x : ℝ) ^ ζ')) n *
        FM (x : ℝ) b M (wLog (x : ℝ)) (η * (x : ℝ)) (x : ℝ) n) -
      lhsM (x : ℝ) b M (wLog (x : ℝ)) (η * (x : ℝ)) (x : ℝ)| ≤
      Real.log 4 * Real.sqrt (x : ℝ) + 2 * (x : ℝ) ^ (1 / 3 : ℝ) * Real.log (x : ℝ) := by
  set z := Real.exp (Real.log (x : ℝ) ^ ζ')
  set F := FM (x : ℝ) b M (wLog (x : ℝ)) (η * (x : ℝ)) (x : ℝ)
  have hx1 : (1 : ℝ) < (x : ℝ) := by exact_mod_cast (show 1 < x by omega)
  have hprime_eq : ∑ p ∈ (Finset.Icc 1 x).filter Nat.Prime,
        ArithmeticFunction.vonMangoldt p * Rz z p * F p =
      lhsM (x : ℝ) b M (wLog (x : ℝ)) (η * (x : ℝ)) (x : ℝ) := by
    have h1 : ∀ p ∈ (Finset.Icc 1 x).filter Nat.Prime,
        ArithmeticFunction.vonMangoldt p * Rz z p * F p = Real.log (p : ℝ) * F p := fun p hp => by
      have hpr := (Finset.mem_filter.mp hp).2
      rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
      by_cases hFp : F p = 0
      · simp [hFp]
      · have hge : η * (x : ℝ) ≤ (p : ℝ) := by
          unfold F FM at hFp
          obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hFp
          obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
          by_contra hlt; exact hq (ite_eq_right fun h => hlt h.2.2.1)
        have hRz : Rz z p = 1 := by
          unfold Rz; rw [ite_eq_left (Or.inr (by rw [hpr.minFac_eq]; linarith))]
        rw [hRz, mul_one]
    rw [Finset.sum_congr rfl h1]
    unfold F FM lhsM
    have hsub : (Finset.Icc 1 x).filter Nat.Prime ⊆ rng (x : ℝ) b := fun p hp => by
      unfold rng; rw [Finset.mem_range, Nat.lt_succ_iff]
      have hpx : (p : ℝ) ≤ (x : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      exact Nat.le_floor (by linarith [Nat.cast_nonneg (α := ℝ) b.natAbs])
    have hzero_out : ∀ p ∈ rng (x : ℝ) b, p ∉ (Finset.Icc 1 x).filter Nat.Prime →
        ∑ a ∈ M, ∑ q ∈ rng (x : ℝ) b,
          (if Nat.Prime p ∧ Nat.Prime q ∧ η * (x : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ (x : ℝ) ∧ (p : ℤ) - b = (a : ℤ) * (q : ℤ)
            then Real.log (p : ℝ) * wLog (x : ℝ) (q : ℝ) else 0) = 0 := fun p _ hnot => by
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun q _ => ite_eq_right fun hc => hnot ?_
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc.1.one_lt.le, ?_⟩, hc.1⟩
      exact_mod_cast hc.2.2.2.1
    calc ∑ p ∈ (Finset.Icc 1 x).filter Nat.Prime, Real.log (p : ℝ) *
            (∑ a ∈ M, ∑ q ∈ rng (x : ℝ) b,
              if Nat.Prime q ∧ (a : ℤ) * (q : ℤ) = (p : ℤ) - b ∧ η * (x : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ (x : ℝ)
              then wLog (x : ℝ) (q : ℝ) else 0)
        = ∑ p ∈ (Finset.Icc 1 x).filter Nat.Prime, ∑ a ∈ M, ∑ q ∈ rng (x : ℝ) b,
            if Nat.Prime p ∧ Nat.Prime q ∧ η * (x : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ (x : ℝ) ∧ (p : ℤ) - b = (a : ℤ) * (q : ℤ)
            then Real.log (p : ℝ) * wLog (x : ℝ) (q : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hpr := (Finset.mem_filter.mp hp).2
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
          by_cases hc : Nat.Prime q ∧ (a : ℤ) * (q : ℤ) = (p : ℤ) - b ∧ η * (x : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ (x : ℝ)
          · rw [ite_eq_left hc, ite_eq_left ⟨hpr, hc.1, hc.2.2.1, hc.2.2.2, hc.2.1.symm⟩]
          · rw [ite_eq_right hc, mul_zero, ite_eq_right (fun h => hc ⟨h.2.1, h.2.2.2.2.symm, h.2.2.1, h.2.2.2.1⟩)]
      _ = ∑ p ∈ rng (x : ℝ) b, ∑ a ∈ M, ∑ q ∈ rng (x : ℝ) b,
            if Nat.Prime p ∧ Nat.Prime q ∧ η * (x : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ (x : ℝ) ∧ (p : ℤ) - b = (a : ℤ) * (q : ℤ)
            then Real.log (p : ℝ) * wLog (x : ℝ) (q : ℝ) else 0 :=
          Finset.sum_subset hsub hzero_out
      _ = ∑ a ∈ M, ∑ p ∈ rng (x : ℝ) b, ∑ q ∈ rng (x : ℝ) b,
            if Nat.Prime p ∧ Nat.Prime q ∧ η * (x : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ (x : ℝ) ∧ (p : ℤ) - b = (a : ℤ) * (q : ℤ)
            then Real.log (p : ℝ) * wLog (x : ℝ) (q : ℝ) else 0 := Finset.sum_comm
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 x) Nat.Prime, hprime_eq, add_sub_cancel_left]
  have hnonneg : ∀ n ∈ (Finset.Icc 1 x).filter (fun n => ¬ Nat.Prime n),
      0 ≤ ArithmeticFunction.vonMangoldt n * Rz z n * F n := fun n _ =>
    mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (rz_nonneg z n)) (hFM01 n).1
  rw [abs_of_nonneg (Finset.sum_nonneg hnonneg)]
  calc ∑ n ∈ (Finset.Icc 1 x).filter (fun n => ¬ Nat.Prime n), ArithmeticFunction.vonMangoldt n * Rz z n * F n
      ≤ ∑ n ∈ (Finset.Icc 1 x).filter (fun n => ¬ Nat.Prime n), ArithmeticFunction.vonMangoldt n := by
        refine Finset.sum_le_sum fun n _ => ?_
        have hRz_le : Rz z n ≤ 1 := by unfold Rz; split_ifs <;> norm_num
        have h1 : Rz z n * F n ≤ 1 := by nlinarith [rz_nonneg z n, (hFM01 n).1, (hFM01 n).2]
        nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
    _ = Chebyshev.psi (x : ℝ) - Chebyshev.theta (x : ℝ) := by
        have h := sum_nonprime_vonMangoldt (x : ℝ); rwa [Nat.floor_natCast] at h
    _ ≤ Real.log 4 * Real.sqrt (x : ℝ) + 2 * (x : ℝ) ^ (1 / 3 : ℝ) * Real.log (x : ℝ) :=
        (Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound (by exact_mod_cast show 2 ≤ x by omega)).2

/-! ### 2. `Sa b a / a` vs `Sb b / φ(a)` and PNT evaluation of `mainM` -/

private theorem Ser_eq_Sb (b : ℤ) : Ser b = Sb b := by
  unfold Ser Sb C2; rw [Finset.prod_filter]

private theorem Sa_div_bounds {b : ℤ} {r : ℕ} {Y : ℝ} (hY2 : 2 < Y) {a : ℕ}
    (hsq : Squarefree a) (hcard : a.primeFactors.card = r)
    (hpf_lo : ∀ p ∈ a.primeFactors, Y < (p : ℝ)) :
    Sb b / (Nat.totient a : ℝ) ≤ Sa b a / (a : ℝ) ∧
    Sa b a / (a : ℝ) ≤ (1 + 1 / (Y * (Y - 2))) ^ r * (Sb b / (Nat.totient a : ℝ)) := by
  have ha0 : a ≠ 0 := hsq.ne_zero
  have hodd : ∀ p ∈ a.primeFactors, 2 < p := fun p hp => by
    have : (2 : ℝ) < (p : ℝ) := hY2.trans (hpf_lo p hp); exact_mod_cast this
  have hprod_a : (a : ℝ) = ∏ p ∈ a.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
  have htot_a : (Nat.totient a : ℝ) = ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) := by
    have hnat : Nat.totient a = ∏ p ∈ a.primeFactors, (p - 1) := by
      have h1 := Nat.totient_eq_prod_factorization ha0
      rw [h1]; refine Finset.prod_congr rfl fun p hp => ?_
      have hle := (Nat.squarefree_iff_factorization_le_one ha0).mp hsq p
      have hpos := Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) ha0 (Nat.dvd_of_mem_primeFactors hp)
      have heq : a.factorization p = 1 := by omega
      rw [heq]; simp
    rw [hnat, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one]
  have hSa_eq : Sa b a / (a : ℝ) = (Sb b / (Nat.totient a : ℝ)) *
      ∏ p ∈ a.primeFactors, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
    unfold Sa; rw [Ser_eq_Sb, hprod_a, htot_a]
    have hprod_num : (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) =
        ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
      Finset.prod_congr rfl fun p hp => ite_eq_left (hodd p hp)
    rw [hprod_num, mul_div_assoc, div_mul_eq_mul_div, mul_div_assoc]
    congr 1
    rw [← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hodd p hp; omega)
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith]
    ring
  have hSb0 := Sb_pos b
  have htot_pos : (0 : ℝ) < (Nat.totient a : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero ha0)
  have hprod_ge1 : (1 : ℝ) ≤ ∏ p ∈ a.primeFactors, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
    have h1 : (1 : ℝ) = ∏ _p ∈ a.primeFactors, (1 : ℝ) := by simp
    conv_lhs => rw [h1]
    refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p hp => ?_
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hodd p hp; omega)
    have : 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 2)) := div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
    linarith
  have hprod_le : ∏ p ∈ a.primeFactors, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤ (1 + 1 / (Y * (Y - 2))) ^ r := by
    calc ∏ p ∈ a.primeFactors, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))
        ≤ ∏ _p ∈ a.primeFactors, (1 + 1 / (Y * (Y - 2))) := by
          refine Finset.prod_le_prod₀ (fun p hp => by
            have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hodd p hp; omega)
            have : 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 2)) := div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
            linarith) fun p hp => ?_
          have hlo := hpf_lo p hp
          have hmul_le : Y * (Y - 2) ≤ (p : ℝ) * ((p : ℝ) - 2) :=
            mul_le_mul hlo.le (by linarith) (by linarith) (by linarith)
          have hdiv_le := one_div_le_one_div_of_le (show 0 < Y * (Y - 2) by nlinarith) hmul_le
          linarith
      _ = (1 + 1 / (Y * (Y - 2))) ^ a.primeFactors.card := by rw [Finset.prod_const]
      _ = (1 + 1 / (Y * (Y - 2))) ^ r := by rw [hcard]
  rw [hSa_eq]
  exact ⟨by nlinarith [div_pos hSb0 htot_pos], by nlinarith [div_pos hSb0 htot_pos]⟩

private theorem interval_theta_pnt_approx {Y l r E : ℝ} (hY : 1 ≤ Y)
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ Y)
    (hel : |Chebyshev.theta l - l| ≤ E) (her : |Chebyshev.theta r - r| ≤ E) :
    |(∑ q ∈ Finset.range (Nat.floor Y + 1),
        if q.Prime ∧ l ≤ (q : ℝ) ∧ (q : ℝ) ≤ r then Real.log (q : ℝ) else 0) - (r - l)| ≤
      Real.log Y + 2 * E := by
  let T (y : ℝ) := (Finset.Icc 1 (Nat.floor y)).filter Nat.Prime
  let J := (Finset.range (Nat.floor Y + 1)).filter (fun q : ℕ => q.Prime ∧ l ≤ (q : ℝ) ∧ (q : ℝ) ≤ r)
  let Eq := J.filter (fun q : ℕ => (q : ℝ) = l)
  have hsub : T l ⊆ T r := fun q hq => by
    obtain ⟨hI, hp⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, (Finset.mem_Icc.mp hI).2.trans (Nat.floor_mono hlr)⟩, hp⟩
  have hdisj : Disjoint (T r \ T l) Eq := Finset.disjoint_left.mpr fun q hq he => by
    obtain ⟨hqJ, hql⟩ := Finset.mem_filter.mp he
    have hp := (Finset.mem_filter.mp hqJ).2.1
    exact (Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, Nat.le_floor hql.le⟩, hp⟩)
  have hun : (T r \ T l) ∪ Eq = J := by
    ext q; constructor
    · intro hq; rcases Finset.mem_union.mp hq with hq | he
      · obtain ⟨ht, hnt⟩ := Finset.mem_sdiff.mp hq
        obtain ⟨hI, hp⟩ := Finset.mem_filter.mp ht
        have hqr : (q : ℝ) ≤ r := (Nat.le_floor_iff (hl.trans hlr)).mp (Finset.mem_Icc.mp hI).2
        have hql : l < (q : ℝ) := by
          by_contra h; push Not at h
          exact hnt (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, Nat.le_floor h⟩, hp⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hqr.trans hr))), hp, hql.le, hqr⟩
      · exact (Finset.mem_filter.mp he).1
    · intro hq; obtain ⟨_, hp, hql, hqr⟩ := Finset.mem_filter.mp hq
      rcases lt_or_eq_of_le hql with hlt | he
      · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, Nat.le_floor hqr⟩, hp⟩, fun hb => ?_⟩)
        exact not_le_of_gt hlt ((Nat.le_floor_iff hl).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, he.symm⟩)
  have hdecomp : (∑ q ∈ Finset.range (Nat.floor Y + 1),
        if q.Prime ∧ l ≤ (q : ℝ) ∧ (q : ℝ) ≤ r then Real.log (q : ℝ) else 0) -
      (Chebyshev.theta r - Chebyshev.theta l) = ∑ q ∈ Eq, Real.log (q : ℝ) := by
    rw [← Conjectures.Goldbach.ExplicitPsiSubTheta_aux.theta_sum_eq_chebyshev,
      ← Conjectures.Goldbach.ExplicitPsiSubTheta_aux.theta_sum_eq_chebyshev, ← Finset.sum_filter]
    change (∑ q ∈ J, Real.log (q : ℝ)) - ((∑ q ∈ T r, Real.log (q : ℝ)) - ∑ q ∈ T l, Real.log (q : ℝ)) = _
    rw [← hun, Finset.sum_union hdisj]
    linarith [Finset.sum_sdiff (f := fun q : ℕ => Real.log (q : ℝ)) hsub]
  have hEq_nn : 0 ≤ ∑ q ∈ Eq, Real.log (q : ℝ) := Finset.sum_nonneg fun q hq =>
    Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.1.one_lt.le)
  have hEq_le : ∑ q ∈ Eq, Real.log (q : ℝ) ≤ Real.log Y := by
    have hcard : Eq.card ≤ 1 := Finset.card_le_one.mpr fun q₁ h₁ q₂ h₂ => by
      exact_mod_cast (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm
    calc ∑ q ∈ Eq, Real.log (q : ℝ) ≤ ∑ _q ∈ Eq, Real.log Y := Finset.sum_le_sum fun q hq =>
            Real.log_le_log (by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.1.pos)
              ((Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.2.2.trans hr)
      _ = (Eq.card : ℝ) * Real.log Y := by simp
      _ ≤ 1 * Real.log Y := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.log_nonneg hY)
      _ = Real.log Y := one_mul _
  have h1 : |(∑ q ∈ Finset.range (Nat.floor Y + 1),
        if q.Prime ∧ l ≤ (q : ℝ) ∧ (q : ℝ) ≤ r then Real.log (q : ℝ) else 0) -
      (Chebyshev.theta r - Chebyshev.theta l)| ≤ Real.log Y := by
    rw [hdecomp, abs_of_nonneg hEq_nn]; exact hEq_le
  have h2 : |(Chebyshev.theta r - Chebyshev.theta l) - (r - l)| ≤ 2 * E := by
    have heq : (Chebyshev.theta r - Chebyshev.theta l) - (r - l) = (Chebyshev.theta r - r) - (Chebyshev.theta l - l) := by ring
    rw [heq]
    have htri := abs_sub (Chebyshev.theta r - r) (Chebyshev.theta l - l)
    linarith
  exact (abs_sub_le _ (Chebyshev.theta r - Chebyshev.theta l) _).trans (by linarith)

/-! ### 3. Main theorem `count_mid_shift_bounds` -/

set_option maxHeartbeats 1600000 in
theorem count_mid_shift_bounds_odd {b : ℤ} (hb : b ≠ 0) (hbo : Odd b)
    {r : ℕ} (hr : 7 ≤ r) {θ : ℕ → ℝ}
    (hθ0 : ∀ k < 7, θ k = 0) (hθ_pos : ∀ k ∈ Finset.Icc 7 r, 0 < θ k)
    (hθ_lt : ∀ k ∈ Finset.Icc 7 r, θ k < gamma k)
    (hθ_mono : ∀ k ∈ Finset.Icc 7 (r - 1), θ k ≤ θ (k + 1))
    {ζ : ℝ} (hζlo : (1 : ℝ) / 2 ≤ ζ) (hζ1 : ζ < 1)
    {δd : ℝ} (hδ0 : 0 < δd) (hδhi : δd ≤ 1 / 200)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ B₀ : ℝ, 12 ≤ B₀ ∧ ∀ B : ℝ, B₀ ≤ B →
      ∀ η : ℝ, 0 < η → η ≤ 1 / 4 →
      (∃ N_t : ℕ, ∀ N : ℕ, N_t ≤ N →
        |∑ a' ∈ Munion θ B ζ δd r N, (1 : ℝ) / (Nat.totient a' : ℝ) -
          multinomGood r θ * (Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ)| ≤
          (τ / 8) * (Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ)) →
      ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
        let N := Naux b x
        let M := Munion θ B ζ δd r N
        let Mid := (Finset.range (x + 1)).filter (fun p : ℕ =>
          Nat.Prime p ∧ η * (x : ℝ) ≤ (p : ℝ) ∧ b.natAbs < p ∧
          ∃ a' ∈ M, (2 * a') ∣ Int.natAbs ((p : ℤ) - b) ∧ (Int.natAbs ((p : ℤ) - b) / (2 * a')).Prime)
        (Mid.card : ℝ) ≤ (pibb b (r + 2) x : ℝ) ∧
        ((1 - η) * multinomGood r θ - τ) * HbOdd b (r + 2) x ≤ (Mid.card : ℝ) ∧
        (Mid.card : ℝ) ≤ (((1 - η) * multinomGood r θ + τ) / (1 - 4 * δd)) * HbOdd b (r + 2) x := by
  obtain ⟨ζ', hζ_lt, hζ'_lt1, B₀, hB₀, hTII_all⟩ :=
    typeII_Munion_bound_odd hb hr hθ_pos hθ_lt hθ_mono hζlo hζ1 hδ0 hδhi
  obtain ⟨C₁, hC₁, x₁, hx₁, hTI⟩ :=
    typeI_M_general_odd ζ' (by linarith) hζ'_lt1 2 (by norm_num) b hb
  refine ⟨B₀, hB₀, fun B hB η hη hη4 hTot_ex => ?_⟩
  have hB12 : 12 ≤ B := hB₀.trans hB
  obtain ⟨N_t, hTot⟩ := hTot_ex
  obtain ⟨N_mu, hMu⟩ := Munion_properties hr hθ_pos hθ_lt hθ_mono hB12 hζlo hζ1 hδ0 hδhi hη hη4
  have hG01 : 0 ≤ multinomGood r θ ∧ multinomGood r θ ≤ 1 := by
    have hnn : ∀ v : Fin r → ℕ, 0 ≤ multinomTerm r (fun i => θ ((i : ℕ) + 1) - θ (i : ℕ)) (1 - θ r) v := fun v => by
      unfold multinomTerm
      have hθ_le : ∀ i : Fin r, 0 ≤ θ ((i : ℕ) + 1) - θ (i : ℕ) := fun i => by
        by_cases h6 : (i : ℕ) < 6
        · rw [hθ0 ((i : ℕ) + 1) (by omega), hθ0 (i : ℕ) (by omega)]; norm_num
        · by_cases heq : (i : ℕ) = 6
          · rw [heq, hθ0 6 (by norm_num), sub_zero]; exact (hθ_pos 7 (Finset.mem_Icc.mpr ⟨le_rfl, hr⟩)).le
          · linarith [hθ_mono (i : ℕ) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
      have h1θ : 0 ≤ 1 - θ r := by linarith [hθ_lt r (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩), gamma_lt_half r]
      exact mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => pow_nonneg (hθ_le i) _)) (pow_nonneg h1θ _)
    have hG0 : 0 ≤ multinomGood r θ := Finset.sum_nonneg fun v _ => by split_ifs <;> [exact hnn v; exact le_rfl]
    have hB0 : 0 ≤ multinomBad r θ := Finset.sum_nonneg fun v _ => by split_ifs <;> [exact hnn v; exact le_rfl]
    have hsum := multinomBad_add_multinomGood r θ (hθ0 0 (by norm_num))
    exact ⟨hG0, by linarith⟩
  have hSb0 := Sb_pos b
  have htau_II : 0 < (τ / 8) * (Sb b / 2) / (Nat.factorial r : ℝ) := by positivity
  obtain ⟨x_II, hTII⟩ := hTII_all B hB η hη hη4 ((τ / 8) * (Sb b / 2) / (Nat.factorial r : ℝ)) htau_II
  -- PNT relative error: `|θ(y) - y| ≤ δ_pnt * y` for `y ≥ Y_pnt`
  let δ_pnt : ℝ := (τ / 64) / (1 + τ / 8)
  have hδpnt : 0 < δ_pnt := by positivity
  obtain ⟨Y_pnt, hYpnt⟩ := Metric.tendsto_atTop.mp Chebyshev.tendsto_theta_div_atTop δ_pnt hδpnt
  have htheta_err : ∀ y : ℝ, max Y_pnt 4 ≤ y → |Chebyshev.theta y - y| ≤ δ_pnt * y := fun y hy => by
    have hdist := hYpnt y ((le_max_left _ _).trans hy)
    have hy0 : 0 < y := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hy)
    rw [Real.dist_eq] at hdist
    have hrew : Chebyshev.theta y / y - 1 = (Chebyshev.theta y - y) / y := by field_simp [hy0.ne']
    rw [hrew, abs_div, abs_of_pos hy0, div_lt_iff₀ hy0] at hdist
    exact hdist.le
  have hlog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hlogN : Tendsto (fun x : ℕ => Real.log (Naux b x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (Naux_tendsto b))
  have hllN : Tendsto (fun x : ℕ => Real.log (Real.log (Naux b x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlogN
  -- Collect asymptotic thresholds on `x`
  have haux : ∀ᶠ x : ℕ in atTop,
      x₁ ≤ (x : ℝ) ∧ 4 * (x : ℝ) ^ (3 / 4 : ℝ) ≤ η * (x : ℝ) ∧
      Real.exp (Real.log (x : ℝ) ^ ζ') < η * (x : ℝ) ∧
      (b.natAbs : ℝ) < (η / 2) * (x : ℝ) ∧
      (b.natAbs : ℝ) < (Real.log (Naux b x : ℝ)) ^ B ∧
      2 * (Naux b x : ℝ) ^ (2 * δd) ≤ (x : ℝ) ^ (1 / 10 : ℝ) ∧
      2 * (Naux b x : ℝ) ^ (2 * δd) * (Naux b x : ℝ) ^ ((1 : ℝ) / 2) < (η / 2) * (x : ℝ) ∧
      zz ζ (Naux b x) ≤ Real.exp (Real.log (x : ℝ) ^ ζ') ∧
      max Y_pnt 4 ≤ ((η / 2) * (x : ℝ)) / (2 * (Naux b x : ℝ) ^ (2 * δd)) ∧
      Real.log ((x : ℝ) + (b.natAbs : ℝ)) ≤ δ_pnt * (((η / 2) * (x : ℝ)) / (2 * (Naux b x : ℝ) ^ (2 * δd))) ∧
      (Real.log (x : ℝ) : ℝ) ^ (-(1 : ℝ)) * (C₁ * (2 * Real.log (Real.log (Naux b x : ℝ))) ^ r) ≤
        (τ / 8) * (Sb b / 2) / (Nat.factorial r : ℝ) ∧
      (Real.log 4 * Real.sqrt (x : ℝ) + 2 * (x : ℝ) ^ (1 / 3 : ℝ) * Real.log (x : ℝ)) ≤
        (τ / 8) * (Sb b / 2) * ((x : ℝ) / Real.log (x : ℝ)) / (Nat.factorial r : ℝ) ∧
      (1 + 1 / ((Real.log (Naux b x : ℝ)) ^ B * ((Real.log (Naux b x : ℝ)) ^ B - 2))) ^ r ≤ 1 + (τ / 32) / (1 + τ / 8) ∧
      |(Real.log (Real.log (Naux b x : ℝ)) / Real.log (Real.log (x : ℝ))) ^ r - 1| ≤ (τ / 32) / (1 + τ / 8) ∧
      (1 - δd) * Real.log (x : ℝ) ≤ Real.log (η * (x : ℝ)) ∧
      (1 - 3 * δd) * Real.log (x : ℝ) ≤ Real.log (((η / 2) * (x : ℝ)) / (2 * (Naux b x : ℝ) ^ (2 * δd))) := by
    -- Each of the 16 inequalities holds eventually as `x → ∞`!
    have h1 : ∀ᶠ x : ℕ in atTop, x₁ ≤ (x : ℝ) := tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x₁)
    have h2 : ∀ᶠ x : ℕ in atTop, 4 * (x : ℝ) ^ (3 / 4 : ℝ) ≤ η * (x : ℝ) := by
      filter_upwards [((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (4 / η)), eventually_ge_atTop (1 : ℕ)] with x hx hx1
      have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
      change 4 / η ≤ (x : ℝ) ^ (1 / 4 : ℝ) at hx
      have hm := mul_le_mul_of_nonneg_left hx hη.le; rw [mul_div_cancel₀ _ hη.ne'] at hm
      calc 4 * (x : ℝ) ^ (3 / 4 : ℝ) ≤ (η * (x : ℝ) ^ (1 / 4 : ℝ)) * (x : ℝ) ^ (3 / 4 : ℝ) := mul_le_mul_of_nonneg_right hm (by positivity)
        _ = η * ((x : ℝ) ^ (1 / 4 : ℝ) * (x : ℝ) ^ (3 / 4 : ℝ)) := by ring
        _ = η * (x : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
    have h3 : ∀ᶠ x : ℕ in atTop, Real.exp (Real.log (x : ℝ) ^ ζ') < η * (x : ℝ) := by
      filter_upwards [h2, hlog.eventually (eventually_ge_atTop ((4 / 3 : ℝ) ^ ((1 - ζ')⁻¹))),
        eventually_ge_atTop (3 : ℕ)] with x h2x hLx hx3
      have hlt := z_lt ζ' hζ'_lt1 (x : ℝ) (by exact_mod_cast show 1 < x by omega) hLx
      linarith
    have h4 : ∀ᶠ x : ℕ in atTop, (b.natAbs : ℝ) < (η / 2) * (x : ℝ) := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2 * (b.natAbs : ℝ) / η))] with x hx
      have hm := mul_lt_mul_of_pos_left hx hη; rw [mul_div_cancel₀ _ hη.ne'] at hm; linarith
    have h5 : ∀ᶠ x : ℕ in atTop, (b.natAbs : ℝ) < (Real.log (Naux b x : ℝ)) ^ B := by
      filter_upwards [((tendsto_rpow_atTop (by linarith : (0 : ℝ) < B)).comp hlogN).eventually (eventually_gt_atTop (b.natAbs : ℝ))] with x hx
      exact hx
    have h6 : ∀ᶠ x : ℕ in atTop, 2 * (Naux b x : ℝ) ^ (2 * δd) ≤ (x : ℝ) ^ (1 / 10 : ℝ) := by
      filter_upwards [((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 - 2 * δd by linarith)).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (8 : ℝ)), eventually_ge_atTop (max (b.natAbs + 10) 10)] with x hx hx10
      have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast show 0 < x by have := (le_max_right _ _).trans hx10; omega
      have hNle4 : (Naux b x : ℝ) ≤ 4 * (x : ℝ) := by
        have := Naux_le b x; have := (le_max_left _ _).trans hx10; exact_mod_cast (show Naux b x ≤ 4 * x by omega)
      have h4p : (4 : ℝ) ^ (2 * δd) ≤ 4 := by
        conv_rhs => rw [← Real.rpow_one (4 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      change (8 : ℝ) ≤ (x : ℝ) ^ (1 / 10 - 2 * δd) at hx
      calc 2 * (Naux b x : ℝ) ^ (2 * δd) ≤ 2 * (4 * (x : ℝ)) ^ (2 * δd) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hNle4 (by positivity)) (by norm_num)
        _ = 2 * ((4 : ℝ) ^ (2 * δd) * (x : ℝ) ^ (2 * δd)) := by rw [Real.mul_rpow (by norm_num) hx0.le]
        _ ≤ 2 * (4 * (x : ℝ) ^ (2 * δd)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4p (by positivity)) (by norm_num)
        _ = 8 * (x : ℝ) ^ (2 * δd) := by ring
        _ ≤ (x : ℝ) ^ (1 / 10 - 2 * δd) * (x : ℝ) ^ (2 * δd) := mul_le_mul_of_nonneg_right hx (by positivity)
        _ = (x : ℝ) ^ (1 / 10 : ℝ) := by rw [← Real.rpow_add hx0]; ring_nf
    have h7 : ∀ᶠ x : ℕ in atTop, 2 * (Naux b x : ℝ) ^ (2 * δd) * (Naux b x : ℝ) ^ ((1 : ℝ) / 2) < (η / 2) * (x : ℝ) := by
      filter_upwards [((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 - 2 * δd by linarith)).comp
        (tendsto_natCast_atTop_atTop.comp (Naux_tendsto b))).eventually (eventually_gt_atTop (32 / η)),
        eventually_ge_atTop (max (b.natAbs + 10) 10)] with x hx hx10
      have hN0 : (0 : ℝ) < (Naux b x : ℝ) := by exact_mod_cast show 0 < Naux b x by have := Naux_ge b x; omega
      have hNle4 : (Naux b x : ℝ) ≤ 4 * (x : ℝ) := by
        have := Naux_le b x; have := (le_max_left _ _).trans hx10; exact_mod_cast (show Naux b x ≤ 4 * x by omega)
      change 32 / η < (Naux b x : ℝ) ^ ((1 : ℝ) / 2 - 2 * δd) at hx
      have hm := mul_lt_mul_of_pos_right hx (Real.rpow_pos_of_pos hN0 (2 * δd + 1 / 2))
      rw [← Real.rpow_add hN0, show ((1 : ℝ) / 2 - 2 * δd) + (2 * δd + 1 / 2) = 1 by ring, Real.rpow_one] at hm
      rw [mul_assoc, ← Real.rpow_add hN0]
      have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast show 0 < x by have := (le_max_right _ _).trans hx10; omega
      have hN4 : η * (Naux b x : ℝ) ≤ 4 * η * (x : ℝ) := by nlinarith only [hNle4, hη]
      have hηx : 0 < η * (x : ℝ) := mul_pos hη hx0
      have hm2 := mul_lt_mul_of_pos_left hm hη; rw [← mul_assoc, mul_div_cancel₀ _ hη.ne'] at hm2
      linarith only [hm2, hN4, hηx]
    have h8 : ∀ᶠ x : ℕ in atTop, zz ζ (Naux b x) ≤ Real.exp (Real.log (x : ℝ) ^ ζ') := by
      have hgap : 0 < ζ' - ζ := by linarith
      filter_upwards [((tendsto_rpow_atTop hgap).comp hlog).eventually (eventually_ge_atTop ((2 : ℝ) ^ ζ)),
        eventually_ge_atTop (max (b.natAbs + 10) 10), hlog.eventually (eventually_ge_atTop (8 : ℝ))] with x hx1 hx hL4
      have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast show 0 < x by have := (le_max_right _ _).trans hx; omega
      have hNle4 : (Naux b x : ℝ) ≤ 4 * (x : ℝ) := by
        have := Naux_le b x; have := (le_max_left _ _).trans hx; exact_mod_cast (show Naux b x ≤ 4 * x by omega)
      have hLN_le : Real.log (Naux b x : ℝ) ≤ 2 * Real.log (x : ℝ) := by
        have h1' := Real.log_le_log (by exact_mod_cast show 0 < Naux b x by have := Naux_ge b x; omega) hNle4
        rw [Real.log_mul (by norm_num) hx0.ne'] at h1'
        have : Real.log 4 ≤ 2 := by rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
        linarith
      unfold zz
      refine Real.exp_le_exp.mpr ?_
      change (2 : ℝ) ^ ζ ≤ Real.log (x : ℝ) ^ (ζ' - ζ) at hx1
      calc (Real.log (Naux b x : ℝ)) ^ ζ ≤ (2 * Real.log (x : ℝ)) ^ ζ :=
            Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast show 1 ≤ Naux b x by have := Naux_ge b x; omega)) hLN_le (by linarith)
        _ = (2 : ℝ) ^ ζ * (Real.log (x : ℝ)) ^ ζ := Real.mul_rpow (by norm_num) (by linarith)
        _ ≤ (Real.log (x : ℝ)) ^ (ζ' - ζ) * (Real.log (x : ℝ)) ^ ζ := mul_le_mul_of_nonneg_right hx1 (by positivity)
        _ = (Real.log (x : ℝ)) ^ ζ' := by rw [← Real.rpow_add (by linarith)]; ring_nf
    have hfrac_lower : ∀ᶠ x : ℕ in atTop,
        (η / 16) * (x : ℝ) ^ (1 - 2 * δd) ≤ ((η / 2) * (x : ℝ)) / (2 * (Naux b x : ℝ) ^ (2 * δd)) := by
      filter_upwards [eventually_ge_atTop (max (b.natAbs + 10) 10)] with x hx
      have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast show 0 < x by have := (le_max_right _ _).trans hx; omega
      have hN0 : (0 : ℝ) < (Naux b x : ℝ) := by exact_mod_cast show 0 < Naux b x by have := Naux_ge b x; omega
      have hNle4 : (Naux b x : ℝ) ≤ 4 * (x : ℝ) := by
        have := Naux_le b x; have := (le_max_left _ _).trans hx; exact_mod_cast (show Naux b x ≤ 4 * x by omega)
      have hN2δ : (Naux b x : ℝ) ^ (2 * δd) ≤ 4 * (x : ℝ) ^ (2 * δd) := by
        have h4p : (4 : ℝ) ^ (2 * δd) ≤ 4 := by
          conv_rhs => rw [← Real.rpow_one (4 : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        calc _ ≤ (4 * (x : ℝ)) ^ (2 * δd) := Real.rpow_le_rpow (Nat.cast_nonneg _) hNle4 (by positivity)
          _ = (4 : ℝ) ^ (2 * δd) * (x : ℝ) ^ (2 * δd) := Real.mul_rpow (by norm_num) hx0.le
          _ ≤ 4 * (x : ℝ) ^ (2 * δd) := mul_le_mul_of_nonneg_right h4p (by positivity)
      rw [le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) (Real.rpow_pos_of_pos hN0 _))]
      calc (η / 16) * (x : ℝ) ^ (1 - 2 * δd) * (2 * (Naux b x : ℝ) ^ (2 * δd))
          ≤ (η / 16) * (x : ℝ) ^ (1 - 2 * δd) * (8 * (x : ℝ) ^ (2 * δd)) := mul_le_mul_of_nonneg_left (show 2 * (Naux b x : ℝ) ^ (2 * δd) ≤ 8 * (x : ℝ) ^ (2 * δd) by linarith) (by positivity)
        _ = (η / 2) * ((x : ℝ) ^ (1 - 2 * δd) * (x : ℝ) ^ (2 * δd)) := by ring
        _ = (η / 2) * (x : ℝ) := by rw [← Real.rpow_add hx0, sub_add_cancel, Real.rpow_one]
    have h9 : ∀ᶠ x : ℕ in atTop, max Y_pnt 4 ≤ ((η / 2) * (x : ℝ)) / (2 * (Naux b x : ℝ) ^ (2 * δd)) := by
      filter_upwards [hfrac_lower, ((tendsto_rpow_atTop (show (0 : ℝ) < 1 - 2 * δd by linarith)).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (16 * max Y_pnt 4 / η))] with x hfl hx
      change 16 * max Y_pnt 4 / η ≤ (x : ℝ) ^ (1 - 2 * δd) at hx
      have hm := mul_le_mul_of_nonneg_left hx (show 0 ≤ η / 16 by positivity)
      have hrew : (η / 16) * (16 * max Y_pnt 4 / η) = max Y_pnt 4 := by field_simp [hη.ne']
      linarith
    have h10 : ∀ᶠ x : ℕ in atTop,
        Real.log ((x : ℝ) + (b.natAbs : ℝ)) ≤ δ_pnt * (((η / 2) * (x : ℝ)) / (2 * (Naux b x : ℝ) ^ (2 * δd))) := by
      have hlo := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 - 2 * δd by linarith)).bound
        (show (0 : ℝ) < δ_pnt * (η / 32) by positivity)
      filter_upwards [hfrac_lower, (tendsto_natCast_atTop_atTop : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop).eventually hlo,
        eventually_ge_atTop (max (b.natAbs + 10) 10), hlog.eventually (eventually_ge_atTop (8 : ℝ))] with x hfl hbx hx hL4
      have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast show 0 < x by have := (le_max_right _ _).trans hx; omega
      have hxb : (b.natAbs : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show b.natAbs ≤ x by have := (le_max_left _ _).trans hx; omega)
      rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hbx
      have hlg : Real.log ((x : ℝ) + (b.natAbs : ℝ)) ≤ 2 * Real.log (x : ℝ) := by
        have h1' : Real.log ((x : ℝ) + (b.natAbs : ℝ)) ≤ Real.log (2 * (x : ℝ)) := Real.log_le_log (by linarith) (by linarith)
        rw [Real.log_mul (by norm_num) hx0.ne'] at h1'
        linarith [Real.log_two_lt_d9]
      have h2 := mul_le_mul_of_nonneg_left hfl hδpnt.le
      linarith
    have h11 : ∀ᶠ x : ℕ in atTop,
        (Real.log (x : ℝ)) ^ (-(1 : ℝ)) * (C₁ * (2 * Real.log (Real.log (Naux b x : ℝ))) ^ r) ≤
          (τ / 8) * (Sb b / 2) / (Nat.factorial r : ℝ) := by
      have hlo := (isLittleO_log_rpow_rpow_atTop (r : ℝ) one_pos).bound
        (show (0 : ℝ) < ((τ / 8) * (Sb b / 2) / (Nat.factorial r : ℝ)) / (C₁ * (4 : ℝ) ^ r) by positivity)
      filter_upwards [hlog.eventually hlo, (ll_Naux_ratio_tendsto b).eventually (eventually_le_nhds (by norm_num : (1 : ℝ) < 2)),
        hlog.eventually (eventually_ge_atTop (8 : ℝ)), hll.eventually (eventually_ge_atTop (1 : ℝ))] with x hx hrat hL4 hll1
      have hL0 : 0 < Real.log (x : ℝ) := by linarith
      have hll0 : 0 < Real.log (Real.log (x : ℝ)) := by linarith
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hll0.le _), Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),
        Real.rpow_natCast, Real.rpow_one] at hx
      have hL2N : 2 * Real.log (Real.log (Naux b x : ℝ)) ≤ 4 * Real.log (Real.log (x : ℝ)) := by
        have := (div_le_iff₀ hll0).mp hrat; linarith
      have hpow : (2 * Real.log (Real.log (Naux b x : ℝ))) ^ r ≤ (4 : ℝ) ^ r * (Real.log (Real.log (x : ℝ))) ^ r := by
        have hxpos : (0 : ℝ) < (x : ℝ) := by
          have h0 : 0 < x := by
            by_contra h0; push Not at h0
            have : x = 0 := by omega
            subst this; norm_num at hL4
          exact_mod_cast h0
        have hL2N_nn : 0 ≤ Real.log (Real.log (Naux b x : ℝ)) := by
          have h1 := Real.log_le_log hxpos (Nat.cast_le.mpr (le_trans (by omega : x ≤ x + b.natAbs + 1) (Naux_ge b x)))
          exact Real.log_nonneg (by linarith)
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hL2N r
      rw [Real.rpow_neg_one]
      have hmul := mul_le_mul_of_nonneg_left hx (show 0 ≤ C₁ * (4 : ℝ) ^ r by positivity)
      rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)] at hmul
      have hdiv := (div_le_iff₀ hL0).mpr (by linarith [mul_le_mul_of_nonneg_left hpow hC₁.le] :
        C₁ * (2 * Real.log (Real.log (Naux b x : ℝ))) ^ r ≤ ((τ / 8) * (Sb b / 2) / (Nat.factorial r : ℝ)) * Real.log (x : ℝ))
      rwa [inv_mul_eq_div]
    have h12 : ∀ᶠ x : ℕ in atTop,
        (Real.log 4 * Real.sqrt (x : ℝ) + 2 * (x : ℝ) ^ (1 / 3 : ℝ) * Real.log (x : ℝ)) ≤
          (τ / 8) * (Sb b / 2) * ((x : ℝ) / Real.log (x : ℝ)) / (Nat.factorial r : ℝ) := by
      have hlo := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).bound
        (show (0 : ℝ) < (τ / 8) * (Sb b / 2) / (4 * (Nat.factorial r : ℝ)) by positivity)
      filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop).eventually hlo,
        hlog.eventually (eventually_ge_atTop (8 : ℝ)), eventually_ge_atTop (10 : ℕ)] with x hx hL4 hx10
      have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast show 0 < x by omega
      have hL0 : 0 < Real.log (x : ℝ) := by linarith
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _), Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hx
      have hlog4 : Real.log 4 ≤ 2 := by rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
      have hx13 : (x : ℝ) ^ (1 / 3 : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast show 1 ≤ x by omega) (by norm_num)
      have hsq : Real.sqrt (x : ℝ) = (x : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (x : ℝ)
      have hLHS : (Real.log 4 * Real.sqrt (x : ℝ) + 2 * (x : ℝ) ^ (1 / 3 : ℝ) * Real.log (x : ℝ)) * Real.log (x : ℝ) ≤
          4 * (x : ℝ) ^ (1 / 2 : ℝ) * Real.log (x : ℝ) ^ 2 := by
        rw [hsq]
        have h1 : Real.log 4 * (x : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * (x : ℝ) ^ (1 / 2 : ℝ) * Real.log (x : ℝ) := by
          have : Real.log 4 ≤ 2 * Real.log (x : ℝ) := by linarith
          have hm := mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hx0.le (1 / 2 : ℝ))
          linarith [show 2 * Real.log (x : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) = 2 * (x : ℝ) ^ (1 / 2 : ℝ) * Real.log (x : ℝ) by ring]
        have h2 : 2 * (x : ℝ) ^ (1 / 3 : ℝ) * Real.log (x : ℝ) ≤ 2 * (x : ℝ) ^ (1 / 2 : ℝ) * Real.log (x : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx13 (by norm_num)) hL0.le
        nlinarith
      have hRHS : 4 * (x : ℝ) ^ (1 / 2 : ℝ) * Real.log (x : ℝ) ^ 2 ≤ ((τ / 8) * (Sb b / 2) / (Nat.factorial r : ℝ)) * (x : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hx (show 0 ≤ 4 * (x : ℝ) ^ (1 / 2 : ℝ) by positivity)
        have hpow : (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) = (x : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
        calc 4 * (x : ℝ) ^ (1 / 2 : ℝ) * Real.log (x : ℝ) ^ 2
            ≤ 4 * (x : ℝ) ^ (1 / 2 : ℝ) * (((τ / 8) * (Sb b / 2) / (4 * (Nat.factorial r : ℝ))) * (x : ℝ) ^ (1 / 2 : ℝ)) := hmul
          _ = ((τ / 8) * (Sb b / 2) / (Nat.factorial r : ℝ)) * ((x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ)) := by
              field_simp [show (Nat.factorial r : ℝ) ≠ 0 by positivity]
          _ = ((τ / 8) * (Sb b / 2) / (Nat.factorial r : ℝ)) * (x : ℝ) := by rw [hpow]
      have hdiv := (le_div_iff₀ hL0).mpr (hLHS.trans hRHS)
      refine hdiv.trans_eq ?_; ring
    have h13 : ∀ᶠ x : ℕ in atTop,
        (1 + 1 / ((Real.log (Naux b x : ℝ)) ^ B * ((Real.log (Naux b x : ℝ)) ^ B - 2))) ^ r ≤
          1 + (τ / 32) / (1 + τ / 8) := by
      have hLB : Tendsto (fun x : ℕ => (Real.log (Naux b x : ℝ)) ^ B) atTop atTop :=
        (tendsto_rpow_atTop (by linarith : (0 : ℝ) < B)).comp hlogN
      have hden : Tendsto (fun x : ℕ => (Real.log (Naux b x : ℝ)) ^ B * ((Real.log (Naux b x : ℝ)) ^ B - 2)) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun M => by
          obtain ⟨X, hX⟩ := eventually_atTop.mp (hLB.eventually (eventually_ge_atTop (max M 4)))
          refine ⟨X, fun x hx => ?_⟩
          have h4 : 4 ≤ (Real.log (Naux b x : ℝ)) ^ B := (le_max_right _ _).trans (hX x hx)
          have hM : M ≤ (Real.log (Naux b x : ℝ)) ^ B := (le_max_left _ _).trans (hX x hx)
          nlinarith only [h4, hM]
      have hlim : Tendsto (fun x : ℕ => (1 + 1 / ((Real.log (Naux b x : ℝ)) ^ B * ((Real.log (Naux b x : ℝ)) ^ B - 2))) ^ r)
          atTop (nhds 1) := by
        convert ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop hden)).pow r using 1
        norm_num
      have hlt1 : (1 : ℝ) < 1 + (τ / 32) / (1 + τ / 8) := by
        have hpos : 0 < (τ / 32) / (1 + τ / 8) := by positivity
        linarith
      exact hlim.eventually (eventually_le_nhds hlt1)
    have h14 : ∀ᶠ x : ℕ in atTop,
        |(Real.log (Real.log (Naux b x : ℝ)) / Real.log (Real.log (x : ℝ))) ^ r - 1| ≤ (τ / 32) / (1 + τ / 8) := by
      have hlim : Tendsto (fun x : ℕ => (Real.log (Real.log (Naux b x : ℝ)) / Real.log (Real.log (x : ℝ))) ^ r)
          atTop (nhds 1) := by convert (ll_Naux_ratio_tendsto b).pow r using 1; simp
      filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hlim ((τ / 32) / (1 + τ / 8)) (by positivity))] with x hx
      rw [Real.dist_eq] at hx; exact hx.le
    have h15 : ∀ᶠ x : ℕ in atTop, (1 - δd) * Real.log (x : ℝ) ≤ Real.log (η * (x : ℝ)) := by
      filter_upwards [hlog.eventually (eventually_ge_atTop (-Real.log η / δd + 1)), eventually_ge_atTop (2 : ℕ)] with x hx hx2
      have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast show 0 < x by omega
      rw [Real.log_mul hη.ne' hx0.ne']
      have hm := mul_le_mul_of_nonneg_left hx hδ0.le
      have hrew : δd * (-Real.log η / δd + 1) = -Real.log η + δd := by field_simp [hδ0.ne']
      linarith
    have h16 : ∀ᶠ x : ℕ in atTop,
        (1 - 3 * δd) * Real.log (x : ℝ) ≤ Real.log (((η / 2) * (x : ℝ)) / (2 * (Naux b x : ℝ) ^ (2 * δd))) := by
      filter_upwards [hfrac_lower, hlog.eventually (eventually_ge_atTop (-Real.log (η / 16) / δd + 1)),
        eventually_ge_atTop (2 : ℕ)] with x hfl hx hx2
      have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast show 0 < x by omega
      have hlg := Real.log_le_log (by positivity) hfl
      rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0] at hlg
      have hm := mul_le_mul_of_nonneg_left hx hδ0.le
      have hrew : δd * (-Real.log (η / 16) / δd + 1) = -Real.log (η / 16) + δd := by field_simp [hδ0.ne']
      linarith
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16] with
      x a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩
  have hcomb : ∀ᶠ x : ℕ in atTop,
      let N := Naux b x
      let M := Munion θ B ζ δd r N
      let Mid := (Finset.range (x + 1)).filter (fun p : ℕ =>
        Nat.Prime p ∧ η * (x : ℝ) ≤ (p : ℝ) ∧ b.natAbs < p ∧
        ∃ a' ∈ M, (2 * a') ∣ Int.natAbs ((p : ℤ) - b) ∧ (Int.natAbs ((p : ℤ) - b) / (2 * a')).Prime)
      (Mid.card : ℝ) ≤ (pibb b (r + 2) x : ℝ) ∧
      ((1 - η) * multinomGood r θ - τ) * HbOdd b (r + 2) x ≤ (Mid.card : ℝ) ∧
      (Mid.card : ℝ) ≤ (((1 - η) * multinomGood r θ + τ) / (1 - 4 * δd)) * HbOdd b (r + 2) x := by
    filter_upwards [eventually_ge_atTop (max x_II 100),
      (Naux_tendsto b).eventually (eventually_ge_atTop (max N_mu N_t)),
      hlog.eventually (eventually_ge_atTop (8 : ℝ)), hll.eventually (eventually_ge_atTop (1 : ℝ)),
      hlogN.eventually (eventually_ge_atTop (8 : ℝ)), hllN.eventually (eventually_ge_atTop (1 : ℝ)),
      haux] with x hx hNbig hL4 hll1 hLN4 hllN1 ha
    obtain ⟨hx1_le, h4x34, hz_lt, hb_lt, hb_LB, hN2δ_10, hN2δ_half, hzz_le, hYp_le, hlg_le, hTI_sm, hpp_sm, hSa_sm, hrat_sm, h1mδ, h1m3δ⟩ := ha
    set N := Naux b x
    set M := Munion θ B ζ δd r N
    set M₂ := M.image (2 * ·)
    set L := Real.log (x : ℝ)
    set L2 := Real.log (Real.log (x : ℝ))
    set W := wLog (x : ℝ)
    set u0 := η * (x : ℝ)
    set v0 := (x : ℝ)
    set Mid := (Finset.range (x + 1)).filter (fun p : ℕ =>
      Nat.Prime p ∧ u0 ≤ (p : ℝ) ∧ b.natAbs < p ∧
      ∃ a' ∈ M, (2 * a') ∣ Int.natAbs ((p : ℤ) - b) ∧ (Int.natAbs ((p : ℤ) - b) / (2 * a')).Prime)
    have hxII : x_II ≤ x := (le_max_left _ _).trans hx
    have hx100 : 100 ≤ x := (le_max_right _ _).trans hx
    have hNmu : N_mu ≤ N := (le_max_left _ _).trans hNbig
    have hNt : N_t ≤ N := (le_max_right _ _).trans hNbig
    have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast show 0 < x by omega
    have hxR1 : (1 : ℝ) < (x : ℝ) := by exact_mod_cast show 1 < x by omega
    have hL0 : 0 < L := by linarith
    have hLN0 : 0 < Real.log (N : ℝ) := by linarith
    have hll0 : 0 < L2 := by linarith
    have hllN0 : 0 < Real.log (Real.log (N : ℝ)) := by linarith
    have hll_r : (1 : ℝ) ≤ L2 ^ r := one_le_pow₀ hll1
    have hH_pos : 0 < HbOdd b (r + 2) x := by unfold HbOdd; simp only [Nat.add_sub_cancel]; positivity
    have hLH : L * HbOdd b (r + 2) x = (Sb b / 2) * (x : ℝ) * L2 ^ r / ((Nat.factorial r : ℝ) * L) := by
      unfold HbOdd; simp only [Nat.add_sub_cancel]
      change L * ((Sb b / 2) * (x : ℝ) * L2 ^ r / ((Nat.factorial r : ℝ) * L ^ 2)) = _
      field_simp [hL0.ne']
    obtain ⟨hMGood, ha'_le2δ, _, _, hUniq, _⟩ := hMu N hNmu
    have hsmall_a : ∀ a' ∈ M, 2 * (a' : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) < (η / 2) * (x : ℝ) := fun a' ha' => by
      have h1 : (a' : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ (2 * δd) * (N : ℝ) ^ ((1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right (ha'_le2δ a' ha') (by positivity)
      linarith only [h1, hN2δ_half]
    have hM_cop_b : ∀ a' ∈ M, Nat.Coprime a' b.natAbs := fun a' ha' => by
      refine Nat.coprime_of_dvd fun p hp hpa hpb => ?_
      have hpf : p ∈ a'.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa, by have := hMGood.pos a' ha'; omega⟩
      have hlo := hMGood.pf_lo a' ha' p hpf
      have hple : (p : ℝ) ≤ (b.natAbs : ℝ) := by exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hb) hpb
      linarith
    have hM_ge_LB : ∀ a' ∈ M, (Real.log (N : ℝ)) ^ B < (a' : ℝ) := fun a' ha' => by
      have hne : a'.primeFactors.Nonempty := Finset.card_pos.mp (by rw [hMGood.card_pf a' ha']; omega)
      obtain ⟨p, hp⟩ := hne
      have hlo := hMGood.pf_lo a' ha' p hp
      have hle : (p : ℝ) ≤ (a' : ℝ) := by exact_mod_cast Nat.le_of_dvd (hMGood.pos a' ha') (Nat.dvd_of_mem_primeFactors hp)
      linarith
    have hLB_gt2 : (2 : ℝ) < (Real.log (N : ℝ)) ^ B := by
      have h1 : (Real.log (N : ℝ)) ^ (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ B :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      rw [Real.rpow_one] at h1; linarith
    have hM_odd : ∀ a' ∈ M, ¬ 2 ∣ a' := fun a' ha' h2 => by
      have hpf : 2 ∈ a'.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, by have := hMGood.pos a' ha'; omega⟩
      have hlo := hMGood.pf_lo a' ha' 2 hpf
      norm_num at hlo; linarith
    -- Part A: `Mid.card ≤ pibb b (r + 2) x`
    have hMid_le_pibb : (Mid.card : ℝ) ≤ (pibb b (r + 2) x : ℝ) := by
      refine Nat.cast_le.mpr (Finset.card_le_card fun p hp => ?_)
      obtain ⟨hpR, hpr, hpu0, hpb, a', ha'M, hdvd, hqp⟩ := Finset.mem_filter.mp hp
      have hposZ : (0 : ℤ) < (p : ℤ) - b := by
        have : (b.natAbs : ℤ) < (p : ℤ) := by exact_mod_cast hpb
        linarith [Int.le_natAbs (a := b)]
      set m := Int.natAbs ((p : ℤ) - b)
      have hmZ : (m : ℤ) = (p : ℤ) - b := Int.natAbs_of_nonneg hposZ.le
      have h2m : 2 ∣ m := (dvd_mul_right 2 a').trans hdvd
      set m' := m / 2
      have hm1 : 1 ≤ m := by omega
      have hm'1 : 1 ≤ m' := Nat.div_pos (Nat.le_of_dvd hm1 h2m) (by norm_num)
      have hpx : (p : ℝ) ≤ (x : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hpR)
      have hm_leN : m ≤ N := by
        have h1 : (m : ℝ) ≤ (x : ℝ) + (b.natAbs : ℝ) := by
          have h2 : (m : ℝ) = (p : ℝ) - (b : ℝ) := by have := congrArg (fun z : ℤ => (z : ℝ)) hmZ; push_cast at this; exact this
          have h3 : -(b : ℝ) ≤ (b.natAbs : ℝ) := by
            have h : |(b : ℝ)| = (b.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
            exact h ▸ neg_le_abs (b : ℝ)
          linarith
        exact (show m ≤ x + b.natAbs by exact_mod_cast h1).trans (le_trans (by omega) (Naux_ge b x))
      have hm'_leN : m' ≤ N := (Nat.div_le_self m 2).trans hm_leN
      have hm_ge : (η / 2) * (x : ℝ) ≤ (m : ℝ) := by
        have h2 : (m : ℝ) = (p : ℝ) - (b : ℝ) := by have := congrArg (fun z : ℤ => (z : ℝ)) hmZ; push_cast at this; exact this
        have h3 : (b : ℝ) ≤ (b.natAbs : ℝ) := by
          have h : |(b : ℝ)| = (b.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
          exact h ▸ le_abs_self (b : ℝ)
        linarith
      have ha'dvd : a' ∣ m' := by
        obtain ⟨q, hq⟩ := hdvd
        have h2eq : 2 * (a' * q) = 2 * m' := by rw [← mul_assoc, ← hq, Nat.mul_div_cancel' h2m]
        exact ⟨q, by omega⟩
      have hdiv_eq : m' / a' = m / (2 * a') := by dsimp [m']; rw [Nat.div_div_eq_div_mul]
      have hqgt : (N : ℝ) ^ ((1 : ℝ) / 2) < ((m' / a' : ℕ) : ℝ) := by
        rw [hdiv_eq]
        have hmulR : 2 * (a' : ℝ) * ((m / (2 * a') : ℕ) : ℝ) = (m : ℝ) := by
          have : 2 * a' * (m / (2 * a')) = m := Nat.mul_div_cancel' hdvd
          exact_mod_cast this
        have ha0 : (0 : ℝ) < (a' : ℝ) := by exact_mod_cast hMGood.pos a' ha'M
        nlinarith only [hsmall_a a' ha'M, hmulR, ha0, hm_ge]
      have hcnt1 : 1 ≤ (M.filter (fun a => a ∣ m' ∧ (m' / a).Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 2) < ((m' / a : ℕ) : ℝ))).card :=
        Finset.card_pos.mpr ⟨a', Finset.mem_filter.mpr ⟨ha'M, ha'dvd, hdiv_eq ▸ hqp, hqgt⟩⟩
      obtain ⟨hsq_m', hcard_m'⟩ := (hUniq m' hm'1 hm'_leN).2 hcnt1
      have h2_nd_m' : ¬ 2 ∣ m' := by
        intro h2d
        have hq_gt2 : 2 < m' / a' := by
          have hN9 : (9 : ℝ) ≤ (N : ℝ) := by exact_mod_cast show 9 ≤ N by have := Naux_ge b x; omega
          have h2lt : (2 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 2) := by
            calc (2 : ℝ) < (9 : ℝ) ^ ((1 : ℝ) / 2) := by
                  rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
              _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by norm_num) hN9 (by norm_num)
          exact_mod_cast h2lt.trans hqgt
        have hmul' : a' * (m' / a') = m' := Nat.mul_div_cancel' ha'dvd
        rw [← hmul'] at h2d
        rcases Nat.prime_two.dvd_mul.mp h2d with h2a' | h2q
        · exact hM_odd a' ha'M h2a'
        · have hqp' : (m' / a').Prime := hdiv_eq ▸ hqp
          have : 2 = m' / a' := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hqp').mp h2q
          omega
      have hcop_2m' : Nat.Coprime 2 m' := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2_nd_m'
      have hsq_m : Squarefree m := by
        rw [← Nat.mul_div_cancel' h2m]
        refine (Nat.squarefree_mul hcop_2m').mpr ⟨fun d hd => ?_, hsq_m'⟩
        have hd0 : 0 < d := Nat.pos_of_dvd_of_pos ((dvd_mul_right d d).trans hd) (by norm_num)
        have hle : d * d ≤ 2 := Nat.le_of_dvd (by norm_num) hd
        exact isUnit_iff_eq_one.mpr (by nlinarith)
      have hcard_m : m.primeFactors.card = r + 2 := by
        rw [← Nat.mul_div_cancel' h2m, Nat.primeFactors_mul (by norm_num) (by omega),
          Finset.card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors hcop_2m'),
          Nat.Prime.primeFactors Nat.prime_two, Finset.card_singleton, hcard_m']
        omega
      exact Finset.mem_filter.mpr ⟨hpR, hpr, hsq_m, hcard_m⟩
    -- Part B: Vaughan + Type I + Type II => `|lhsM - mainM| ≤ (3 * τ / 8) * L * HbOdd`
    have hFM01 := FM_le_one_of_uniq_odd (b := b) (x := x) (M := M) (η := η) (by omega) hb_lt hsmall_a hMGood.pos
      (fun n hn1 hnN => (hUniq n hn1 hnN).1)
    have hV_eq := vaughanRough (Nat.floor (x : ℝ)) (Real.exp (L ^ ζ')) ((x : ℝ) ^ (1 / 10 : ℝ)) ((x : ℝ) ^ (1 / 10 : ℝ))
      (Real.one_le_rpow hxR1.le (by norm_num)) (Real.one_le_rpow hxR1.le (by norm_num))
      (FM (x : ℝ) b M₂ W u0 v0) (FM_support hxR1 h4x34 le_rfl)
    rw [Nat.floor_natCast] at hV_eq
    have hLhs_err := lhsM_sub_vaughan_le (b := b) (x := x) (M := M₂) (ζ' := ζ') (η := η) (by omega) hz_lt hFM01
    have hM2_ok : ∀ a₂ ∈ M₂, 1 ≤ a₂ ∧ 2 ∣ a₂ ∧ ¬ 4 ∣ a₂ ∧ Nat.Coprime a₂ b.natAbs ∧
        (a₂ : ℝ) ≤ (x : ℝ) ^ (1 / 10 : ℝ) ∧ ∀ p ∈ a₂.primeFactors, (p : ℝ) ≤ Real.exp (L ^ ζ') := by
      intro a₂ ha₂
      obtain ⟨a', ha'M, rfl⟩ := Finset.mem_image.mp ha₂
      have ha'1 := hMGood.pos a' ha'M
      have h2nd := hM_odd a' ha'M
      refine ⟨by omega, dvd_mul_right 2 a', fun ⟨k, hk⟩ => h2nd ⟨k, by omega⟩,
        coprime_two_mul_of_odd hbo (hM_cop_b a' ha'M), ?_, ?_⟩
      · calc ((2 * a' : ℕ) : ℝ) = 2 * (a' : ℝ) := by push_cast; ring
          _ ≤ 2 * (N : ℝ) ^ (2 * δd) := mul_le_mul_of_nonneg_left (ha'_le2δ a' ha'M) (by norm_num)
          _ ≤ (x : ℝ) ^ (1 / 10 : ℝ) := hN2δ_10
      · intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hpd := Nat.dvd_of_mem_primeFactors hp
        rcases hpr.dvd_mul.mp hpd with h2 | ha'p
        · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp h2
          subst hp2
          have h1 : (1 : ℝ) ≤ L ^ ζ' := Real.one_le_rpow (by linarith) (by linarith)
          have := Real.add_one_le_exp (L ^ ζ'); norm_num; linarith
        · exact (hMGood.pf_hi a' ha'M p (Nat.mem_primeFactors.mpr ⟨hpr, ha'p, by omega⟩)).trans hzz_le
    have hT12_err := hTI (x : ℝ) hx1_le M₂ hM2_ok
      W (wLog_bounds hxR1) (wLog_mono hxR1) u0 v0 h4x34 (by dsimp [u0, v0]; nlinarith only [hη4, hx0]) le_rfl
    have hT3_err := hTII x hxII
    have hM2_inv_le : ∑ a₂ ∈ M₂, (1 : ℝ) / (a₂ : ℝ) ≤ (2 * Real.log (Real.log (N : ℝ))) ^ r := by
      rw [Finset.sum_image (fun a₁ _ a₂ _ h => by omega)]
      have hle : ∑ a' ∈ M, (1 : ℝ) / ((2 * a' : ℕ) : ℝ) ≤ ∑ a' ∈ M, (1 : ℝ) / (a' : ℝ) :=
        Finset.sum_le_sum fun a' ha' => by
          have ha'1 := hMGood.pos a' ha'
          push_cast; exact one_div_le_one_div_of_le (by exact_mod_cast ha'1) (by linarith [show (0 : ℝ) < (a' : ℝ) by exact_mod_cast ha'1])
      exact hle.trans hMGood.sum_inv_le
    have hT12_le : |T1 (Nat.floor (x : ℝ)) (Real.exp (L ^ ζ')) ((x : ℝ) ^ (1 / 10 : ℝ)) (FM (x : ℝ) b M₂ W u0 v0) -
        T2 (Nat.floor (x : ℝ)) (Real.exp (L ^ ζ')) ((x : ℝ) ^ (1 / 10 : ℝ)) ((x : ℝ) ^ (1 / 10 : ℝ)) (FM (x : ℝ) b M₂ W u0 v0) -
        mainM (x : ℝ) b M₂ W u0 v0| ≤ (τ / 8) * L * HbOdd b (r + 2) x := by
      have h1 : C₁ * (∑ a₂ ∈ M₂, (1 : ℝ) / (a₂ : ℝ)) * (x : ℝ) * L ^ (-(2 : ℝ)) ≤
          ((L ^ (-(1 : ℝ))) * (C₁ * (2 * Real.log (Real.log (N : ℝ))) ^ r)) * ((x : ℝ) / L) := by
        have hpow : L ^ (-(2 : ℝ)) = L ^ (-(1 : ℝ)) / L := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hL0]; norm_num
        rw [hpow]
        have h2 := mul_le_mul_of_nonneg_left hM2_inv_le hC₁.le
        have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (x : ℝ) * (L ^ (-(1 : ℝ)) / L) by positivity)
        linarith [show C₁ * (∑ a₂ ∈ M₂, (1 : ℝ) / (a₂ : ℝ)) * (x : ℝ) * (L ^ (-(1 : ℝ)) / L) =
          (C₁ * ∑ a₂ ∈ M₂, (1 : ℝ) / (a₂ : ℝ)) * ((x : ℝ) * (L ^ (-(1 : ℝ)) / L)) by ring,
          show (L ^ (-(1 : ℝ))) * (C₁ * (2 * Real.log (Real.log (N : ℝ))) ^ r) * ((x : ℝ) / L) =
          (C₁ * (2 * Real.log (Real.log (N : ℝ))) ^ r) * ((x : ℝ) * (L ^ (-(1 : ℝ)) / L)) by ring]
      have h2 : ((τ / 8) * (Sb b / 2) / (Nat.factorial r : ℝ)) * ((x : ℝ) / L) ≤ (τ / 8) * L * HbOdd b (r + 2) x := by
        conv_rhs => rw [mul_assoc, hLH]
        have hnum := mul_le_mul_of_nonneg_left hll_r (show 0 ≤ (τ / 8) * (Sb b / 2) * (x : ℝ) by positivity)
        have hdiv := div_le_div_of_nonneg_right hnum (show 0 ≤ (Nat.factorial r : ℝ) * L by positivity)
        refine (le_of_eq ?_).trans (hdiv.trans_eq ?_) <;> ring
      exact hT12_err.trans (h1.trans ((mul_le_mul_of_nonneg_right hTI_sm (by positivity)).trans h2))
    have hT3_le : |T3 (Nat.floor (x : ℝ)) (Real.exp (L ^ ζ')) ((x : ℝ) ^ (1 / 10 : ℝ)) ((x : ℝ) ^ (1 / 10 : ℝ))
        (FM (x : ℝ) b M₂ W u0 v0)| ≤ (τ / 8) * L * HbOdd b (r + 2) x := by
      refine hT3_err.trans ?_
      conv_rhs => rw [mul_assoc, hLH]
      have hnum := mul_le_mul_of_nonneg_left hll_r (show 0 ≤ (τ / 8) * (Sb b / 2) * (x : ℝ) by positivity)
      have hdiv := div_le_div_of_nonneg_right hnum (show 0 ≤ (Nat.factorial r : ℝ) * L by positivity)
      refine (le_of_eq ?_).trans (hdiv.trans_eq ?_) <;> ring
    have hLhs_le : |(∑ n ∈ Finset.Icc 1 x, ArithmeticFunction.vonMangoldt n * Rz (Real.exp (L ^ ζ')) n *
        FM (x : ℝ) b M₂ W u0 v0 n) - lhsM (x : ℝ) b M₂ W u0 v0| ≤ (τ / 8) * L * HbOdd b (r + 2) x := by
      refine hLhs_err.trans (hpp_sm.trans ?_)
      conv_rhs => rw [mul_assoc, hLH]
      have hnum := mul_le_mul_of_nonneg_left hll_r (show 0 ≤ (τ / 8) * (Sb b / 2) * (x : ℝ) by positivity)
      have hdiv := div_le_div_of_nonneg_right hnum (show 0 ≤ (Nat.factorial r : ℝ) * L by positivity)
      refine (le_of_eq ?_).trans (hdiv.trans_eq ?_) <;> ring
    have hlhs_sub_main : |lhsM (x : ℝ) b M₂ W u0 v0 - mainM (x : ℝ) b M₂ W u0 v0| ≤ (3 * τ / 8) * L * HbOdd b (r + 2) x := by
      rw [Nat.floor_natCast] at hT12_le hT3_le
      set A1 := -(∑ n ∈ Finset.Icc 1 x, ArithmeticFunction.vonMangoldt n * Rz (Real.exp (L ^ ζ')) n * FM (x : ℝ) b M₂ W u0 v0 n -
            lhsM (x : ℝ) b M₂ W u0 v0)
      set A2 := T1 x (Real.exp (L ^ ζ')) ((x : ℝ) ^ (1 / 10 : ℝ)) (FM (x : ℝ) b M₂ W u0 v0) -
            T2 x (Real.exp (L ^ ζ')) ((x : ℝ) ^ (1 / 10 : ℝ)) ((x : ℝ) ^ (1 / 10 : ℝ)) (FM (x : ℝ) b M₂ W u0 v0) -
            mainM (x : ℝ) b M₂ W u0 v0
      set A3 := T3 x (Real.exp (L ^ ζ')) ((x : ℝ) ^ (1 / 10 : ℝ)) ((x : ℝ) ^ (1 / 10 : ℝ)) (FM (x : ℝ) b M₂ W u0 v0)
      have heq : lhsM (x : ℝ) b M₂ W u0 v0 - mainM (x : ℝ) b M₂ W u0 v0 = A1 + A2 + A3 := by
        dsimp [A1, A2, A3]; linarith [hV_eq]
      have hA1 : |A1| ≤ (τ / 8) * L * HbOdd b (r + 2) x := by dsimp [A1]; rw [abs_neg]; exact hLhs_le
      rw [heq]
      have htri : |A1 + A2 + A3| ≤ |A1| + |A2| + |A3| :=
        (abs_add_le (A1 + A2) A3).trans (add_le_add (abs_add_le A1 A2) le_rfl)
      linarith [htri, hA1, hT12_le, hT3_le]
    -- Part C: Main term evaluation `|mainM - (1 - η) * multinomGood r θ * L * HbOdd| ≤ (5 * τ / 8) * L * HbOdd`
    have hmain_approx : |mainM (x : ℝ) b M₂ W u0 v0 - (1 - η) * multinomGood r θ * L * HbOdd b (r + 2) x| ≤
        (5 * τ / 8) * L * HbOdd b (r + 2) x := by
      have hper_a : ∀ a₂ ∈ M₂,
          |(∑ q ∈ rng (x : ℝ) b,
              if Nat.Prime q ∧ u0 ≤ (a₂ : ℝ) * (q : ℝ) + (b : ℝ) ∧ (a₂ : ℝ) * (q : ℝ) + (b : ℝ) ≤ v0
              then W (q : ℝ) else 0) - (1 - η) * ((x : ℝ) / ((a₂ : ℝ) * L))| ≤
            (5 * δ_pnt) * ((x : ℝ) / ((a₂ : ℝ) * L)) := by
        intro a₂ ha₂
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha₂
        have ha1 : 1 ≤ a := hMGood.pos a ha
        have ha_pos : (0 : ℝ) < ((2 * a : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * a by omega)
        have ha_gt2 : (2 : ℝ) < ((2 * a : ℕ) : ℝ) := by
          have := hLB_gt2.trans (hM_ge_LB a ha); push_cast; linarith
        have ha₂_le : ((2 * a : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ (2 * δd) := by
          push_cast; exact mul_le_mul_of_nonneg_left (ha'_le2δ a ha) (by norm_num)
        set l := (u0 - (b : ℝ)) / ((2 * a : ℕ) : ℝ)
        set r_end := (v0 - (b : ℝ)) / ((2 * a : ℕ) : ℝ)
        have hb_abs : |(b : ℝ)| ≤ (b.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
        have hl_ge : ((η / 2) * (x : ℝ)) / (2 * (N : ℝ) ^ (2 * δd)) ≤ l := by
          have h1 : (η / 2) * (x : ℝ) ≤ u0 - (b : ℝ) := by linarith [(abs_le.mp hb_abs).2]
          calc ((η / 2) * (x : ℝ)) / (2 * (N : ℝ) ^ (2 * δd)) ≤ ((η / 2) * (x : ℝ)) / ((2 * a : ℕ) : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) ha_pos ha₂_le
            _ ≤ l := div_le_div_of_nonneg_right h1 ha_pos.le
        have hlr : l ≤ r_end := div_le_div_of_nonneg_right (by dsimp [u0, v0]; nlinarith only [hη4, hx0]) ha_pos.le
        have hr_le_x : r_end ≤ (x : ℝ) := by
          have hηx : (η / 2) * (x : ℝ) ≤ (x : ℝ) := by nlinarith only [hη4, hx0]
          have h1 : v0 - (b : ℝ) ≤ 2 * (x : ℝ) := by dsimp [v0]; linarith only [(abs_le.mp hb_abs).1, hb_lt, hηx]
          rw [div_le_iff₀ ha_pos]; nlinarith only [h1, ha_gt2, hx0]
        have hr_le_Y : r_end ≤ (x : ℝ) + (b.natAbs : ℝ) := hr_le_x.trans (by linarith [Nat.cast_nonneg (α := ℝ) b.natAbs])
        have hsum_eq : L * (∑ q ∈ rng (x : ℝ) b,
            if Nat.Prime q ∧ u0 ≤ ((2 * a : ℕ) : ℝ) * (q : ℝ) + (b : ℝ) ∧ ((2 * a : ℕ) : ℝ) * (q : ℝ) + (b : ℝ) ≤ v0
            then W (q : ℝ) else 0) =
            ∑ q ∈ rng (x : ℝ) b, if Nat.Prime q ∧ l ≤ (q : ℝ) ∧ (q : ℝ) ≤ r_end then Real.log (q : ℝ) else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
          have hlo_iff : l ≤ (q : ℝ) ↔ u0 ≤ ((2 * a : ℕ) : ℝ) * (q : ℝ) + (b : ℝ) := by
            dsimp [l]; rw [div_le_iff₀ ha_pos, mul_comm (q : ℝ) ((2 * a : ℕ) : ℝ), sub_le_iff_le_add]
          have hhi_iff : (q : ℝ) ≤ r_end ↔ ((2 * a : ℕ) : ℝ) * (q : ℝ) + (b : ℝ) ≤ v0 := by
            dsimp [r_end]; rw [le_div_iff₀ ha_pos, mul_comm (q : ℝ) ((2 * a : ℕ) : ℝ), le_sub_iff_add_le]
          by_cases hc : Nat.Prime q ∧ l ≤ (q : ℝ) ∧ (q : ℝ) ≤ r_end
          · rw [ite_eq_left ⟨hc.1, hlo_iff.mp hc.2.1, hhi_iff.mp hc.2.2⟩, ite_eq_left hc]
            have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hc.1.one_lt.le
            have hqx : (q : ℝ) ≤ (x : ℝ) := hc.2.2.trans hr_le_x
            dsimp [W]; rw [wLog_eq hq1 hqx]
            change L * (Real.log (q : ℝ) / L) = Real.log (q : ℝ)
            field_simp [hL0.ne']
          · rw [ite_eq_right (fun h => hc ⟨h.1, hlo_iff.mpr h.2.1, hhi_iff.mpr h.2.2⟩), ite_eq_right hc, mul_zero]
        have hr_le_2x : r_end ≤ 2 * (x : ℝ) / ((2 * a : ℕ) : ℝ) := by
          have hηx : (η / 2) * (x : ℝ) ≤ (x : ℝ) := by nlinarith only [hη4, hx0]
          have h1 : v0 - (b : ℝ) ≤ 2 * (x : ℝ) := by dsimp [v0]; linarith only [(abs_le.mp hb_abs).1, hb_lt, hηx]
          exact div_le_div_of_nonneg_right h1 ha_pos.le
        have hel : |Chebyshev.theta l - l| ≤ δ_pnt * (2 * (x : ℝ) / ((2 * a : ℕ) : ℝ)) :=
          (htheta_err l (hYp_le.trans hl_ge)).trans (mul_le_mul_of_nonneg_left (hlr.trans hr_le_2x) hδpnt.le)
        have her : |Chebyshev.theta r_end - r_end| ≤ δ_pnt * (2 * (x : ℝ) / ((2 * a : ℕ) : ℝ)) :=
          (htheta_err r_end (hYp_le.trans (hl_ge.trans hlr))).trans (mul_le_mul_of_nonneg_left hr_le_2x hδpnt.le)
        have hpnt := interval_theta_pnt_approx (Y := (x : ℝ) + (b.natAbs : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) b.natAbs])
          (le_trans (by positivity) hl_ge) hlr hr_le_Y hel her
        have hrl_eq : r_end - l = (1 - η) * ((x : ℝ) / ((2 * a : ℕ) : ℝ)) := by dsimp [l, r_end, u0, v0]; field_simp [ha_pos.ne']; ring
        have hlg_bd : Real.log ((x : ℝ) + (b.natAbs : ℝ)) ≤ δ_pnt * ((x : ℝ) / ((2 * a : ℕ) : ℝ)) :=
          hlg_le.trans (mul_le_mul_of_nonneg_left (calc ((η / 2) * (x : ℝ)) / (2 * (N : ℝ) ^ (2 * δd))
              ≤ ((η / 2) * (x : ℝ)) / ((2 * a : ℕ) : ℝ) := div_le_div_of_nonneg_left (by positivity) ha_pos ha₂_le
            _ ≤ (x : ℝ) / ((2 * a : ℕ) : ℝ) := div_le_div_of_nonneg_right (by nlinarith only [hη4, hx0]) ha_pos.le) hδpnt.le)
        have hmul_bd : |L * (∑ q ∈ rng (x : ℝ) b,
            if Nat.Prime q ∧ u0 ≤ ((2 * a : ℕ) : ℝ) * (q : ℝ) + (b : ℝ) ∧ ((2 * a : ℕ) : ℝ) * (q : ℝ) + (b : ℝ) ≤ v0
            then W (q : ℝ) else 0) - (1 - η) * ((x : ℝ) / ((2 * a : ℕ) : ℝ))| ≤
            (5 * δ_pnt) * ((x : ℝ) / ((2 * a : ℕ) : ℝ)) := by
          rw [hsum_eq, ← hrl_eq]
          refine hpnt.trans ?_
          linarith [show 2 * (δ_pnt * (2 * (x : ℝ) / ((2 * a : ℕ) : ℝ))) = 4 * δ_pnt * ((x : ℝ) / ((2 * a : ℕ) : ℝ)) by ring]
        have hLHS_mul : |(∑ q ∈ rng (x : ℝ) b,
            if Nat.Prime q ∧ u0 ≤ ((2 * a : ℕ) : ℝ) * (q : ℝ) + (b : ℝ) ∧ ((2 * a : ℕ) : ℝ) * (q : ℝ) + (b : ℝ) ≤ v0
            then W (q : ℝ) else 0) - (1 - η) * ((x : ℝ) / (((2 * a : ℕ) : ℝ) * L))| * L =
            |L * (∑ q ∈ rng (x : ℝ) b,
              if Nat.Prime q ∧ u0 ≤ ((2 * a : ℕ) : ℝ) * (q : ℝ) + (b : ℝ) ∧ ((2 * a : ℕ) : ℝ) * (q : ℝ) + (b : ℝ) ≤ v0
              then W (q : ℝ) else 0) - (1 - η) * ((x : ℝ) / ((2 * a : ℕ) : ℝ))| := by
          calc _ = |_| * |L| := by rw [abs_of_pos hL0]
            _ = |((∑ q ∈ rng (x : ℝ) b,
                if Nat.Prime q ∧ u0 ≤ ((2 * a : ℕ) : ℝ) * (q : ℝ) + (b : ℝ) ∧ ((2 * a : ℕ) : ℝ) * (q : ℝ) + (b : ℝ) ≤ v0
                then W (q : ℝ) else 0) - (1 - η) * ((x : ℝ) / (((2 * a : ℕ) : ℝ) * L))) * L| := (abs_mul _ _).symm
            _ = _ := by congr 1; field_simp [hL0.ne']
        have hRHS_mul : (5 * δ_pnt) * ((x : ℝ) / (((2 * a : ℕ) : ℝ) * L)) * L = (5 * δ_pnt) * ((x : ℝ) / ((2 * a : ℕ) : ℝ)) := by
          field_simp [hL0.ne']
        exact le_of_mul_le_mul_right (by rw [hLHS_mul, hRHS_mul]; exact hmul_bd) hL0
      have hSa2_sum_eq : ∑ a₂ ∈ M₂, Sa b a₂ / (a₂ : ℝ) = (1 / 2) * ∑ a ∈ M, Sa b a / (a : ℝ) := by
        rw [Finset.sum_image (fun a₁ _ a₂ _ h => by omega), Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Sa_two_mul b (hMGood.pos a ha), Nat.cast_mul, Nat.cast_ofNat]; ring
      have hmain_step1 : |mainM (x : ℝ) b M₂ W u0 v0 - (1 - η) * ((x : ℝ) / L) * ∑ a₂ ∈ M₂, Sa b a₂ / (a₂ : ℝ)| ≤
          (5 * δ_pnt) * ((x : ℝ) / L) * ∑ a₂ ∈ M₂, Sa b a₂ / (a₂ : ℝ) := by
        unfold mainM
        have hrew : (1 - η) * ((x : ℝ) / L) * ∑ a₂ ∈ M₂, Sa b a₂ / (a₂ : ℝ) =
            ∑ a₂ ∈ M₂, Sa b a₂ * ((1 - η) * ((x : ℝ) / ((a₂ : ℝ) * L))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        rw [hrew, ← Finset.sum_sub_distrib]
        calc |∑ a₂ ∈ M₂, (Sa b a₂ * _ - Sa b a₂ * _)|
            ≤ ∑ a₂ ∈ M₂, |Sa b a₂ * _ - Sa b a₂ * _| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ a₂ ∈ M₂, Sa b a₂ * |(_ : ℝ) - (1 - η) * ((x : ℝ) / ((a₂ : ℝ) * L))| := by
              refine Finset.sum_congr rfl fun a₂ _ => ?_
              have hSa_nn : 0 ≤ Sa b a₂ := by
                unfold Sa; rw [Ser_eq_Sb]
                refine mul_nonneg hSb0.le (Finset.prod_nonneg fun p _ => ?_)
                split_ifs with h2
                · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
                  exact div_nonneg (by linarith) (by linarith)
                · exact zero_le_one
              rw [← mul_sub, abs_mul, abs_of_nonneg hSa_nn]
          _ ≤ ∑ a₂ ∈ M₂, Sa b a₂ * ((5 * δ_pnt) * ((x : ℝ) / ((a₂ : ℝ) * L))) := by
              refine Finset.sum_le_sum fun a₂ ha₂ => mul_le_mul_of_nonneg_left (hper_a a₂ ha₂) ?_
              unfold Sa; rw [Ser_eq_Sb]
              refine mul_nonneg hSb0.le (Finset.prod_nonneg fun p _ => ?_)
              split_ifs with h2
              · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
                exact div_nonneg (by linarith) (by linarith)
              · exact zero_le_one
          _ = (5 * δ_pnt) * ((x : ℝ) / L) * ∑ a₂ ∈ M₂, Sa b a₂ / (a₂ : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      set V := ∑ a ∈ M, (1 : ℝ) / (Nat.totient a : ℝ)
      set VN := (Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ)
      set Vx := L2 ^ r / (Nat.factorial r : ℝ)
      have hVN0 : 0 < VN := by dsimp [VN]; positivity
      have hVx0 : 0 < Vx := by dsimp [Vx]; positivity
      have hV_close : |V - multinomGood r θ * VN| ≤ (τ / 8) * VN := by
        convert hTot N hNt using 2 <;> (dsimp [V, VN]; ring)
      have hVN_sub_Vx : |VN - Vx| ≤ ((τ / 32) / (1 + τ / 8)) * Vx := by
        have heq : VN - Vx = ((Real.log (Real.log (N : ℝ)) / L2) ^ r - 1) * Vx := by
          dsimp [VN, Vx]; rw [div_pow]; field_simp [(pow_pos hll0 r).ne', show (Nat.factorial r : ℝ) ≠ 0 by positivity]
        rw [heq, abs_mul, abs_of_pos hVx0]
        exact mul_le_mul_of_nonneg_right hrat_sm hVx0.le
      have hVN_le : VN ≤ (1 + (τ / 32) / (1 + τ / 8)) * Vx := by linarith [(abs_le.mp hVN_sub_Vx).2]
      have hV_sub_Gx : |V - multinomGood r θ * Vx| ≤ (τ / 4) * Vx := by
        have h1 : |V - multinomGood r θ * VN| ≤ (τ / 8) * (1 + (τ / 32) / (1 + τ / 8)) * Vx :=
          hV_close.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hVN_le (by positivity))
        have h2 : |multinomGood r θ * VN - multinomGood r θ * Vx| ≤ ((τ / 32) / (1 + τ / 8)) * Vx := by
          rw [← mul_sub, abs_mul, abs_of_nonneg hG01.1]
          exact (mul_le_mul_of_nonneg_left hVN_sub_Vx hG01.1).trans
            ((mul_le_mul_of_nonneg_right hG01.2 (by positivity)).trans_eq (one_mul _))
        have hτ1 : (τ / 32) / (1 + τ / 8) ≤ τ / 32 := div_le_self (by positivity) (by linarith only [hτ])
        have hτ2 : (τ / 8) * ((τ / 32) / (1 + τ / 8)) ≤ τ / 32 := by
          have hle1 : (τ / 8) / (1 + τ / 8) ≤ 1 := (div_le_one (by linarith only [hτ])).mpr (by linarith only [hτ])
          have hrew : (τ / 8) * ((τ / 32) / (1 + τ / 8)) = ((τ / 8) / (1 + τ / 8)) * (τ / 32) := by ring
          rw [hrew]; exact (mul_le_mul_of_nonneg_right hle1 (by positivity)).trans_eq (one_mul _)
        have htri := (abs_sub_le V (multinomGood r θ * VN) (multinomGood r θ * Vx)).trans (add_le_add h1 h2)
        have hcoeff : (τ / 8) * (1 + (τ / 32) / (1 + τ / 8)) + (τ / 32) / (1 + τ / 8) ≤ τ / 4 := by
          linarith only [hτ1, hτ2, hτ]
        calc |V - multinomGood r θ * Vx|
            ≤ ((τ / 8) * (1 + (τ / 32) / (1 + τ / 8)) + (τ / 32) / (1 + τ / 8)) * Vx := by linarith only [htri]
          _ ≤ (τ / 4) * Vx := mul_le_mul_of_nonneg_right hcoeff hVx0.le
      have hV_le_x : V ≤ (1 + τ / 4) * Vx := by linarith [(abs_le.mp hV_sub_Gx).2, mul_le_mul_of_nonneg_right hG01.2 hVx0.le]
      have hSa_sum : Sb b * V ≤ ∑ a ∈ M, Sa b a / (a : ℝ) ∧
          ∑ a ∈ M, Sa b a / (a : ℝ) ≤ (1 + (τ / 32) / (1 + τ / 8)) * (Sb b * V) := by
        have hlow : ∀ a ∈ M, Sb b / (Nat.totient a : ℝ) ≤ Sa b a / (a : ℝ) := fun a ha =>
          (Sa_div_bounds hLB_gt2 (hMGood.sqf a ha) (hMGood.card_pf a ha) (hMGood.pf_lo a ha)).1
        have hhi : ∀ a ∈ M, Sa b a / (a : ℝ) ≤ (1 + (τ / 32) / (1 + τ / 8)) * (Sb b / (Nat.totient a : ℝ)) := fun a ha =>
          (Sa_div_bounds hLB_gt2 (hMGood.sqf a ha) (hMGood.card_pf a ha) (hMGood.pf_lo a ha)).2.trans
            (mul_le_mul_of_nonneg_right hSa_sm (by positivity))
        constructor
        · calc Sb b * V = ∑ a ∈ M, Sb b / (Nat.totient a : ℝ) := by
                dsimp [V]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
            _ ≤ _ := Finset.sum_le_sum hlow
        · calc _ ≤ ∑ a ∈ M, (1 + (τ / 32) / (1 + τ / 8)) * (Sb b / (Nat.totient a : ℝ)) := Finset.sum_le_sum hhi
            _ = (1 + (τ / 32) / (1 + τ / 8)) * (Sb b * V) := by
                dsimp [V]; rw [← Finset.mul_sum]; congr 1
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => (mul_one_div _ _).symm
      have hSa_sub : |(∑ a ∈ M, Sa b a / (a : ℝ)) - Sb b * multinomGood r θ * Vx| ≤ (3 * τ / 8) * Sb b * Vx := by
        have h1 : |(∑ a ∈ M, Sa b a / (a : ℝ)) - Sb b * V| ≤ ((τ / 32) / (1 + τ / 8)) * Sb b * V := by
          rw [abs_of_nonneg (by linarith [hSa_sum.1])]; linarith [hSa_sum.2]
        have h2 : ((τ / 32) / (1 + τ / 8)) * Sb b * V ≤ (τ / 16) * Sb b * Vx := by
          have h1' : ((τ / 32) / (1 + τ / 8)) * (1 + τ / 4) ≤ τ / 16 := by
            have hle2 : (1 + τ / 4) / (1 + τ / 8) ≤ 2 := (div_le_iff₀ (by linarith only [hτ])).mpr (by linarith only [hτ])
            have hrew : ((τ / 32) / (1 + τ / 8)) * (1 + τ / 4) = (τ / 32) * ((1 + τ / 4) / (1 + τ / 8)) := by ring
            rw [hrew]; exact (mul_le_mul_of_nonneg_left hle2 (by positivity)).trans_eq (by ring)
          calc ((τ / 32) / (1 + τ / 8)) * Sb b * V
              ≤ ((τ / 32) / (1 + τ / 8)) * Sb b * ((1 + τ / 4) * Vx) := mul_le_mul_of_nonneg_left hV_le_x (by positivity)
            _ = (((τ / 32) / (1 + τ / 8)) * (1 + τ / 4)) * (Sb b * Vx) := by ring
            _ ≤ (τ / 16) * (Sb b * Vx) := mul_le_mul_of_nonneg_right h1' (by positivity)
            _ = (τ / 16) * Sb b * Vx := by ring
        have h3 : |Sb b * V - Sb b * multinomGood r θ * Vx| ≤ (τ / 4) * Sb b * Vx := by
          rw [show Sb b * V - Sb b * multinomGood r θ * Vx = Sb b * (V - multinomGood r θ * Vx) by ring,
            abs_mul, abs_of_pos hSb0]
          calc Sb b * |V - multinomGood r θ * Vx| ≤ Sb b * ((τ / 4) * Vx) := mul_le_mul_of_nonneg_left hV_sub_Gx hSb0.le
            _ = (τ / 4) * Sb b * Vx := by ring
        have htri := (abs_sub_le (∑ a ∈ M, Sa b a / (a : ℝ)) (Sb b * V) (Sb b * multinomGood r θ * Vx)).trans (add_le_add (h1.trans h2) h3)
        have hpos : 0 < Sb b * Vx := mul_pos hSb0 hVx0
        nlinarith only [htri, hpos, hτ]
      have hSa2_sub : |(∑ a₂ ∈ M₂, Sa b a₂ / (a₂ : ℝ)) - (Sb b / 2) * multinomGood r θ * Vx| ≤ (3 * τ / 8) * (Sb b / 2) * Vx := by
        rw [hSa2_sum_eq]
        have heq : (1 / 2) * (∑ a ∈ M, Sa b a / (a : ℝ)) - (Sb b / 2) * multinomGood r θ * Vx =
            (1 / 2) * ((∑ a ∈ M, Sa b a / (a : ℝ)) - Sb b * multinomGood r θ * Vx) := by ring
        rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith [hSa_sub]
      have hSa2_le_tot : ∑ a₂ ∈ M₂, Sa b a₂ / (a₂ : ℝ) ≤ (1 + 3 * τ / 8) * (Sb b / 2) * Vx := by
        linarith only [(abs_le.mp hSa2_sub).2, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG01.2 (Sb_div_two_pos b).le) hVx0.le]
      have hmain_step2 : |(1 - η) * ((x : ℝ) / L) * (∑ a₂ ∈ M₂, Sa b a₂ / (a₂ : ℝ)) -
          (1 - η) * multinomGood r θ * L * HbOdd b (r + 2) x| ≤ (3 * τ / 8) * L * HbOdd b (r + 2) x := by
        have hrew : (1 - η) * multinomGood r θ * L * HbOdd b (r + 2) x =
            (1 - η) * ((x : ℝ) / L) * ((Sb b / 2) * multinomGood r θ * Vx) := by
          rw [mul_assoc ((1 - η) * multinomGood r θ) L, hLH]; dsimp [Vx]; ring
        rw [hrew, ← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (by linarith only [hη4]) (div_nonneg hx0.le hL0.le))]
        have h1m : (1 - η) * ((x : ℝ) / L) ≤ (x : ℝ) / L := by nlinarith only [hη, div_pos hx0 hL0]
        calc (1 - η) * ((x : ℝ) / L) * |(∑ a₂ ∈ M₂, Sa b a₂ / (a₂ : ℝ)) - (Sb b / 2) * multinomGood r θ * Vx|
            ≤ ((x : ℝ) / L) * ((3 * τ / 8) * (Sb b / 2) * Vx) := mul_le_mul h1m hSa2_sub (abs_nonneg _) (by positivity)
          _ = (3 * τ / 8) * L * HbOdd b (r + 2) x := by rw [mul_assoc (3 * τ / 8) L, hLH]; dsimp [Vx]; ring
      have herr1_le : (5 * δ_pnt) * ((x : ℝ) / L) * (∑ a₂ ∈ M₂, Sa b a₂ / (a₂ : ℝ)) ≤
          (τ / 4) * L * HbOdd b (r + 2) x := by
        have hcoeff : (5 * δ_pnt) * (1 + 3 * τ / 8) ≤ τ / 4 := by
          have hrat3 : (1 + 3 * τ / 8) / (1 + τ / 8) ≤ 3 := (div_le_iff₀ (by linarith only [hτ])).mpr (by linarith only [hτ])
          dsimp [δ_pnt]
          have hrew : (5 * ((τ / 64) / (1 + τ / 8))) * (1 + 3 * τ / 8) =
              (5 * τ / 64) * ((1 + 3 * τ / 8) / (1 + τ / 8)) := by ring
          rw [hrew]; exact (mul_le_mul_of_nonneg_left hrat3 (by positivity)).trans (by linarith only [hτ])
        calc _ ≤ (5 * δ_pnt) * ((x : ℝ) / L) * ((1 + 3 * τ / 8) * (Sb b / 2) * Vx) :=
              mul_le_mul_of_nonneg_left hSa2_le_tot (by positivity)
          _ = ((5 * δ_pnt) * (1 + 3 * τ / 8)) * (L * HbOdd b (r + 2) x) := by rw [hLH]; dsimp [Vx]; ring
          _ ≤ (τ / 4) * (L * HbOdd b (r + 2) x) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
          _ = (τ / 4) * L * HbOdd b (r + 2) x := by ring
      exact (abs_sub_le _ ((1 - η) * ((x : ℝ) / L) * ∑ a₂ ∈ M₂, Sa b a₂ / (a₂ : ℝ)) _).trans
        (by linarith [hmain_step1.trans herr1_le, hmain_step2])
    -- Part D: Sandwich `lhsM` with `Mid.card`
    have hlhs_sand : (1 - 4 * δd) * L * (Mid.card : ℝ) ≤ lhsM (x : ℝ) b M₂ W u0 v0 ∧
        lhsM (x : ℝ) b M₂ W u0 v0 ≤ L * (Mid.card : ℝ) := by
      have hterm_eq : lhsM (x : ℝ) b M₂ W u0 v0 = ∑ p ∈ Mid,
          Real.log (p : ℝ) * (∑ a₂ ∈ M₂, ∑ q ∈ rng (x : ℝ) b,
            if Nat.Prime q ∧ (p : ℤ) - b = (a₂ : ℤ) * (q : ℤ) then W (q : ℝ) else 0) := by
        unfold lhsM
        rw [Finset.sum_comm]
        have hsub : Mid ⊆ rng (x : ℝ) b := fun p hp => by
          unfold rng; rw [Finset.mem_range, Nat.lt_succ_iff]
          have hpx : (p : ℝ) ≤ (x : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
          exact Nat.le_floor (by linarith [Nat.cast_nonneg (α := ℝ) b.natAbs])
        have hzero : ∀ p ∈ rng (x : ℝ) b, p ∉ Mid →
            ∑ a₂ ∈ M₂, ∑ q ∈ rng (x : ℝ) b,
              (if Nat.Prime p ∧ Nat.Prime q ∧ u0 ≤ (p : ℝ) ∧ (p : ℝ) ≤ v0 ∧ (p : ℤ) - b = (a₂ : ℤ) * (q : ℤ)
                then Real.log (p : ℝ) * W (q : ℝ) else 0) = 0 := fun p _ hnot => by
          refine Finset.sum_eq_zero fun a₂ ha₂ => Finset.sum_eq_zero fun q _ => ite_eq_right fun hc => hnot ?_
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha₂
          have hpb : b.natAbs < p := by
            have : (b.natAbs : ℝ) < (p : ℝ) := by linarith [hb_lt, hc.2.2.1]
            exact_mod_cast this
          have hposZ : (0 : ℤ) < (p : ℤ) - b := by
            have : (b.natAbs : ℤ) < (p : ℤ) := by exact_mod_cast hpb
            linarith [Int.le_natAbs (a := b)]
          have hmulN : (2 * a) * q = Int.natAbs ((p : ℤ) - b) := by
            have hc2 := hc.2.2.2.2
            have : (((2 * a) * q : ℕ) : ℤ) = (Int.natAbs ((p : ℤ) - b) : ℤ) := by
              rw [Int.natAbs_of_nonneg hposZ.le]; push_cast at hc2 ⊢; linarith [hc2]
            exact_mod_cast this
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (by dsimp [v0] at hc; exact_mod_cast hc.2.2.2.1)),
            hc.1, hc.2.2.1, hpb, a, ha, ⟨q, hmulN.symm⟩, ?_⟩
          have h2a_pos : 0 < 2 * a := by have := hMGood.pos a ha; omega
          rw [← hmulN, Nat.mul_div_cancel_left q h2a_pos]; exact hc.2.1
        rw [← Finset.sum_subset hsub hzero]
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨hpR, hpr, hpu0, _, _⟩ := Finset.mem_filter.mp hp
        have hpv0 : (p : ℝ) ≤ v0 := by dsimp [v0]; exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hpR)
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
        by_cases h1 : Nat.Prime q ∧ (p : ℤ) - b = (a₂ : ℤ) * (q : ℤ)
        · rw [ite_eq_left ⟨hpr, h1.1, hpu0, hpv0, h1.2⟩, ite_eq_left h1]
        · rw [ite_eq_right (fun h => h1 ⟨h.2.1, h.2.2.2.2⟩), ite_eq_right h1, mul_zero]
      rw [hterm_eq]
      have hper_p : ∀ p ∈ Mid,
          (1 - 4 * δd) * L ≤ Real.log (p : ℝ) * (∑ a₂ ∈ M₂, ∑ q ∈ rng (x : ℝ) b,
            if Nat.Prime q ∧ (p : ℤ) - b = (a₂ : ℤ) * (q : ℤ) then W (q : ℝ) else 0) ∧
          Real.log (p : ℝ) * (∑ a₂ ∈ M₂, ∑ q ∈ rng (x : ℝ) b,
            if Nat.Prime q ∧ (p : ℤ) - b = (a₂ : ℤ) * (q : ℤ) then W (q : ℝ) else 0) ≤ L := by
        intro p hp
        obtain ⟨hpR, hpr, hpu0, hpb, a0, ha0M, hdvd0, hqp0⟩ := Finset.mem_filter.mp hp
        have hpx : (p : ℝ) ≤ (x : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hpR)
        have hlogp_le : Real.log (p : ℝ) ≤ L := Real.log_le_log (by exact_mod_cast hpr.pos) hpx
        have hlogp_ge : (1 - δd) * L ≤ Real.log (p : ℝ) := h1mδ.trans (Real.log_le_log (by positivity) hpu0)
        have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
        have hsum_le1 : (∑ a₂ ∈ M₂, ∑ q ∈ rng (x : ℝ) b,
            if Nat.Prime q ∧ (p : ℤ) - b = (a₂ : ℤ) * (q : ℤ) then W (q : ℝ) else 0) ≤ 1 := by
          have h1 := (hFM01 p).2
          refine (le_of_eq ?_).trans h1
          unfold FM; refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun q _ => ?_
          by_cases hc : Nat.Prime q ∧ (p : ℤ) - b = (a₂ : ℤ) * (q : ℤ)
          · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, hc.2.symm, hpu0, hpx⟩]
          · rw [ite_eq_right hc, ite_eq_right (fun h => hc ⟨h.1, h.2.1.symm⟩)]
        have hposZ : (0 : ℤ) < (p : ℤ) - b := by
          have : (b.natAbs : ℤ) < (p : ℤ) := by exact_mod_cast hpb
          linarith [Int.le_natAbs (a := b)]
        set m := Int.natAbs ((p : ℤ) - b)
        set q0 := m / (2 * a0)
        have hmZ : (m : ℤ) = (p : ℤ) - b := Int.natAbs_of_nonneg hposZ.le
        have hq0_mem : q0 ∈ rng (x : ℝ) b := by
          unfold rng; rw [Finset.mem_range, Nat.lt_succ_iff]
          have hm_le : (m : ℝ) ≤ (x : ℝ) + (b.natAbs : ℝ) := by
            have h2 : (m : ℝ) = (p : ℝ) - (b : ℝ) := by have := congrArg (fun z : ℤ => (z : ℝ)) hmZ; push_cast at this; exact this
            have h3 : -(b : ℝ) ≤ (b.natAbs : ℝ) := by
              have h : |(b : ℝ)| = (b.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
              exact h ▸ neg_le_abs (b : ℝ)
            linarith
          exact Nat.le_floor ((show (q0 : ℝ) ≤ (m : ℝ) by exact_mod_cast Nat.div_le_self m (2 * a0)).trans hm_le)
        have hq0_ge : ((η / 2) * (x : ℝ)) / (2 * (N : ℝ) ^ (2 * δd)) ≤ (q0 : ℝ) := by
          have hm_ge : (η / 2) * (x : ℝ) ≤ (m : ℝ) := by
            have h2 : (m : ℝ) = (p : ℝ) - (b : ℝ) := by have := congrArg (fun z : ℤ => (z : ℝ)) hmZ; push_cast at this; exact this
            have h3 : (b : ℝ) ≤ (b.natAbs : ℝ) := by
              have h : |(b : ℝ)| = (b.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
              exact h ▸ le_abs_self (b : ℝ)
            linarith
          have ha0_pos : (0 : ℝ) < ((2 * a0 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * a0 by have := hMGood.pos a0 ha0M; omega)
          have hmulR : ((2 * a0 : ℕ) : ℝ) * (q0 : ℝ) = (m : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdvd0
          have ha0_le : ((2 * a0 : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ (2 * δd) := by
            push_cast; exact mul_le_mul_of_nonneg_left (ha'_le2δ a0 ha0M) (by norm_num)
          calc ((η / 2) * (x : ℝ)) / (2 * (N : ℝ) ^ (2 * δd)) ≤ ((η / 2) * (x : ℝ)) / ((2 * a0 : ℕ) : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) ha0_pos ha0_le
            _ ≤ (m : ℝ) / ((2 * a0 : ℕ) : ℝ) := div_le_div_of_nonneg_right hm_ge ha0_pos.le
            _ = (q0 : ℝ) := by rw [← hmulR, mul_div_cancel_left₀ _ ha0_pos.ne']
        have hq0_le_x : (q0 : ℝ) ≤ (x : ℝ) := by
          have ha0_gt2 : (2 : ℝ) < ((2 * a0 : ℕ) : ℝ) := by
            have := hLB_gt2.trans (hM_ge_LB a0 ha0M); push_cast; linarith
          have hm_le : (m : ℝ) ≤ 2 * (x : ℝ) := by
            have h2 : (m : ℝ) = (p : ℝ) - (b : ℝ) := by have := congrArg (fun z : ℤ => (z : ℝ)) hmZ; push_cast at this; exact this
            have h3 : -(b : ℝ) ≤ (b.natAbs : ℝ) := by
              have h : |(b : ℝ)| = (b.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
              exact h ▸ neg_le_abs (b : ℝ)
            have hηx : (η / 2) * (x : ℝ) ≤ (x : ℝ) := by nlinarith only [hη4, hx0]
            linarith only [h2, h3, hpx, hb_lt, hηx]
          have hmulR : ((2 * a0 : ℕ) : ℝ) * (q0 : ℝ) = (m : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdvd0
          nlinarith only [ha0_gt2, hm_le, hmulR]
        have hWq0 : 1 - 3 * δd ≤ W (q0 : ℝ) := by
          have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast show 0 < N by have := Naux_ge b x; omega
          dsimp [W]; rw [wLog_eq (by exact_mod_cast hqp0.one_lt.le) hq0_le_x]
          exact (le_div_iff₀ hL0).mpr (h1m3δ.trans (Real.log_le_log (div_pos (by positivity) (mul_pos (by norm_num) (Real.rpow_pos_of_pos hN0 _))) hq0_ge))
        have hsum_ge : 1 - 3 * δd ≤ ∑ a₂ ∈ M₂, ∑ q ∈ rng (x : ℝ) b,
            if Nat.Prime q ∧ (p : ℤ) - b = (a₂ : ℤ) * (q : ℤ) then W (q : ℝ) else 0 := by
          have hinner : W (q0 : ℝ) ≤ ∑ q ∈ rng (x : ℝ) b,
              if Nat.Prime q ∧ (p : ℤ) - b = ((2 * a0 : ℕ) : ℤ) * (q : ℤ) then W (q : ℝ) else 0 := by
            have h1 := Finset.single_le_sum (f := fun q => if Nat.Prime q ∧ (p : ℤ) - b = ((2 * a0 : ℕ) : ℤ) * (q : ℤ) then W (q : ℝ) else 0)
              (fun q _ => by dsimp [W]; split_ifs; exacts [(wLog_bounds hxR1 _).1, le_rfl]) hq0_mem
            have heq : (p : ℤ) - b = ((2 * a0 : ℕ) : ℤ) * (q0 : ℤ) := by
              rw [← hmZ]; exact_mod_cast (Nat.mul_div_cancel' hdvd0).symm
            rwa [ite_eq_left ⟨hqp0, heq⟩] at h1
          have h2a0_mem : 2 * a0 ∈ M₂ := Finset.mem_image.mpr ⟨a0, ha0M, rfl⟩
          have houter : (∑ q ∈ rng (x : ℝ) b, if Nat.Prime q ∧ (p : ℤ) - b = ((2 * a0 : ℕ) : ℤ) * (q : ℤ) then W (q : ℝ) else 0) ≤
              ∑ a₂ ∈ M₂, ∑ q ∈ rng (x : ℝ) b, if Nat.Prime q ∧ (p : ℤ) - b = (a₂ : ℤ) * (q : ℤ) then W (q : ℝ) else 0 := by
            refine Finset.single_le_sum (f := fun a₂ : ℕ => ∑ q ∈ rng (x : ℝ) b,
              if Nat.Prime q ∧ (p : ℤ) - b = (a₂ : ℤ) * (q : ℤ) then W (q : ℝ) else 0) ?_ h2a0_mem
            intro a₂ _
            exact Finset.sum_nonneg fun q _ => by dsimp [W]; split_ifs; exacts [(wLog_bounds hxR1 _).1, le_rfl]
          linarith
        constructor
        · have hprod : (1 - 4 * δd) * L ≤ ((1 - δd) * L) * (1 - 3 * δd) := by nlinarith only [sq_nonneg δd, hL0]
          exact hprod.trans (mul_le_mul hlogp_ge hsum_ge (by linarith) hlogp_nn)
        · exact (mul_le_mul hlogp_le hsum_le1 (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exacts [(wLog_bounds hxR1 _).1, le_rfl]) hL0.le).trans_eq (mul_one L)
      constructor
      · calc (1 - 4 * δd) * L * (Mid.card : ℝ) = ∑ _p ∈ Mid, (1 - 4 * δd) * L := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ _ := Finset.sum_le_sum fun p hp => (hper_p p hp).1
      · calc _ ≤ ∑ _p ∈ Mid, L := Finset.sum_le_sum fun p hp => (hper_p p hp).2
          _ = L * (Mid.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    -- Part E: Final inequalities for `Mid.card`
    have hlhs_tot : |lhsM (x : ℝ) b M₂ W u0 v0 - (1 - η) * multinomGood r θ * L * HbOdd b (r + 2) x| ≤
        τ * L * HbOdd b (r + 2) x := by
      have htri := (abs_sub_le _ (mainM (x : ℝ) b M₂ W u0 v0) _).trans (add_le_add hlhs_sub_main hmain_approx)
      linarith
    have hlhs_lo := (abs_le.mp hlhs_tot).1
    have hlhs_hi := (abs_le.mp hlhs_tot).2
    refine ⟨hMid_le_pibb, ?_, ?_⟩
    · have h1 : ((1 - η) * multinomGood r θ - τ) * HbOdd b (r + 2) x * L ≤ (Mid.card : ℝ) * L := by
        linarith [hlhs_sand.2]
      exact le_of_mul_le_mul_right h1 hL0
    · have h1m4 : 0 < 1 - 4 * δd := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ h1m4]
      have h1 : (Mid.card : ℝ) * (1 - 4 * δd) * L ≤ ((1 - η) * multinomGood r θ + τ) * HbOdd b (r + 2) x * L := by
        linarith [hlhs_sand.1]
      exact le_of_mul_le_mul_right h1 hL0
  exact eventually_atTop.mp hcomb

end

end KcOmegaShiftOdd
