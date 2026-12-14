import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.PrimeGridSoundness_P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.PrimeBitmaskSieveCheck
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.PrimeBitmaskSieve_P01

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.PrimeBitmaskSieve (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators

open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

private lemma neg_log_one_sub_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    t + t ^ 2 / 2 ≤ -Real.log (1 - t) ∧ -Real.log (1 - t) ≤ t + t ^ 2 / (2 * (1 - t)) := by
  have hd_sub : ∀ x : ℝ, HasDerivAt (fun u : ℝ => 1 - u) (-1) x := fun x => by
    have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    convert h using 1
    · ext u; rfl
    · norm_num
  have hd_log : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt (fun u => -Real.log (1 - u)) (1 / (1 - x)) x := by
    intro x hx
    have h1 : 1 - x ≠ 0 := by linarith [hx.2]
    have hlog := (Real.hasDerivAt_log h1).comp x (hd_sub x)
    have hneg := hlog.neg
    convert hneg using 1
    · ext u; rfl
    · field_simp [h1]
  have hlo : 0 ≤ -Real.log (1 - t) - (t + t ^ 2 / 2) := by
    let F : ℝ → ℝ := fun u => -Real.log (1 - u) - (u + u ^ 2 / 2)
    have hF : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt F (x ^ 2 / (1 - x)) x := by
      intro x hx
      have h1 : 1 - x ≠ 0 := by linarith [hx.2]
      have hd := (hd_log x hx).sub ((hasDerivAt_id x).add ((hasDerivAt_pow 2 x).div_const 2))
      convert hd using 1
      · ext u; simp [F]
      · norm_num; field_simp [h1]; ring
    have hmono : MonotoneOn F (Set.Ico 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
        (fun u hu => (hF u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hF u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          have hu' : u ∈ Set.Ico (0 : ℝ) 1 := interior_subset hu
          rw [(hF u hu').deriv]
          exact div_nonneg (sq_nonneg u) (by linarith [hu'.2]))
    have h0 : F 0 = 0 := by simp [F]
    simpa [F, h0] using hmono ⟨le_rfl, zero_lt_one⟩ ⟨ht0, ht1⟩ ht0
  have hhi : 0 ≤ (t + t ^ 2 / (2 * (1 - t))) - (-Real.log (1 - t)) := by
    let G : ℝ → ℝ := fun u => u + u ^ 2 / (2 * (1 - u)) + Real.log (1 - u)
    have hG : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt G (x ^ 2 / (2 * (1 - x) ^ 2)) x := by
      intro x hx
      have h1 : 1 - x ≠ 0 := by linarith [hx.2]
      have hden : HasDerivAt (fun u : ℝ => 2 * (1 - u)) (-2) x := by
        simpa using (hd_sub x).const_mul 2
      have hq := (hasDerivAt_pow 2 x).div hden (mul_ne_zero two_ne_zero h1)
      have hlog := (Real.hasDerivAt_log h1).comp x (hd_sub x)
      have hd := ((hasDerivAt_id x).add hq).add hlog
      convert hd using 1
      · ext u; simp [G]
      · norm_num; field_simp [h1]; ring
    have hmono : MonotoneOn G (Set.Ico 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
        (fun u hu => (hG u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hG u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          have hu' : u ∈ Set.Ico (0 : ℝ) 1 := interior_subset hu
          rw [(hG u hu').deriv]
          exact div_nonneg (sq_nonneg u) (by positivity))
    have h0 : G 0 = 0 := by simp [G]
    have hge := hmono ⟨le_rfl, zero_lt_one⟩ ⟨ht0, ht1⟩ ht0
    dsimp [G] at hge h0; linarith only [hge, h0]
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

private lemma finalizeSwarBin_valid {A B : ℕ} {ma : SwarNatAcc}
    (hA : 3 ≤ A) (hv : SwarAccValidIdx ((A + 1) / 2) ((B + 1) / 2) ma) :
    ElemSummaryValid A B (finalizeSwarBin A ma) := by
  have himg := oddPrimesIoc_eq_image_idx (B := B) (by lia : 1 ≤ A)
  have hinj : Function.Injective (fun i : ℕ => 2 * i + 1) := fun _ _ h => by lia
  have hcast : ∀ i : ℕ, (((2 * i + 1 : ℕ) : ℝ) - 1) = 2 * (i : ℝ) := fun i => by push_cast; ring
  have hcast2 : ∀ i : ℕ, ((2 * i + 1 : ℕ) : ℝ) = 2 * (i : ℝ) + 1 := fun i => by push_cast; ring
  have hcnt : ma.cnt = (oddPrimesIoc A B).card := by
    rw [himg, Finset.card_image_of_injective _ hinj]; exact hv.cnt_eq
  have hmLo : (((ma.mLoP : ℤ) - (ma.mLoN : ℤ) : ℤ) : ℝ) / (PREC20 : ℝ) ≤
      ∑ p ∈ oddPrimesIoc A B, (1 : ℝ) / ((p : ℝ) - 1) := by
    rw [himg, Finset.sum_image (fun _ _ _ _ heq => hinj heq)]
    simpa [hcast] using hv.mLo_le
  have hmHi : ∑ p ∈ oddPrimesIoc A B, (1 : ℝ) / ((p : ℝ) - 1) ≤
      (((ma.mHiP : ℤ) - (ma.mHiN : ℤ) : ℤ) : ℝ) / (PREC20 : ℝ) := by
    rw [himg, Finset.sum_image (fun _ _ _ _ heq => hinj heq)]
    simpa [hcast] using hv.mHi_ge
  have hsqLo : (ma.sqLo : ℝ) / (PREC20 : ℝ) ≤
      ∑ p ∈ oddPrimesIoc A B, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [himg, Finset.sum_image (fun _ _ _ _ heq => hinj heq)]
    simpa [hcast, hcast2] using hv.sqLo_le
  have hsqHi : ∑ p ∈ oddPrimesIoc A B, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      (ma.sqHi : ℝ) / (PREC20 : ℝ) := by
    rw [himg, Finset.sum_image (fun _ _ _ _ heq => hinj heq)]
    simpa [hcast, hcast2] using hv.sqHi_ge
  have hP := PREC20_pos_real

  have hprod_eq : ∏ p ∈ oddPrimesIoc A B, (1 - (1 : ℝ) / ((p : ℝ) - 1)) =
      Real.exp (-(∑ p ∈ oddPrimesIoc A B, -Real.log (1 - (1 : ℝ) / ((p : ℝ) - 1)))) := by
    rw [Finset.sum_neg_distrib, neg_neg, Real.exp_sum]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp4 : (4 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (show 4 ≤ p by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1; lia)
    have hpos : 0 < 1 - (1 : ℝ) / ((p : ℝ) - 1) := by
      have : (1 : ℝ) / ((p : ℝ) - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    exact (Real.exp_log hpos).symm
  set mLo : ℤ := (ma.mLoP : ℤ) - (ma.mLoN : ℤ)
  set mHi : ℤ := (ma.mHiP : ℤ) - (ma.mHiN : ℤ)
  set pmin : ℕ := A + 1
  set xHi : ℕ := mHi.toNat + ceilDivNat (ma.sqHi * pmin) (2 * (pmin - 2))
  set xLo : ℕ := (mLo + ((ma.sqLo / 2 : ℕ) : ℤ)).toNat
  refine ⟨hcnt, hmLo, hmHi, hsqLo, hsqHi, ?_, ?_⟩
  ·
    change (expNegLo20 xHi : ℝ) / (PREC20 : ℝ) ≤ ∏ p ∈ oddPrimesIoc A B, (1 - (1 : ℝ) / ((p : ℝ) - 1))
    rw [hprod_eq]
    refine (expNegLo20_le xHi).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    have hm_nn : 0 ≤ ∑ p ∈ oddPrimesIoc A B, (1 : ℝ) / ((p : ℝ) - 1) :=
      Finset.sum_nonneg fun p hp => by
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := (Finset.mem_filter.mp hp).2.2; lia)
        exact div_nonneg zero_le_one (by linarith)
    have hmHi_nn : 0 ≤ mHi := by
      have h1 : (0 : ℝ) ≤ (mHi : ℝ) / (PREC20 : ℝ) := hm_nn.trans hmHi
      have h2 : (0 : ℝ) ≤ (mHi : ℝ) := (div_nonneg_iff.mp h1).elim (fun h => h.1) (fun h => by linarith)
      exact_mod_cast h2
    have hterm_le : ∀ p ∈ oddPrimesIoc A B,
        -Real.log (1 - (1 : ℝ) / ((p : ℝ) - 1)) ≤
          (1 : ℝ) / ((p : ℝ) - 1) +
            ((pmin : ℝ) / (2 * ((pmin - 2 : ℕ) : ℝ))) * ((1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
      intro p hp
      have hp_ge : pmin ≤ p := by dsimp [pmin]; have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1; lia
      have hp4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 4 ≤ p by dsimp [pmin] at hp_ge; lia)
      have ht0 : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
      have ht1 : (1 : ℝ) / ((p : ℝ) - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hlog := (neg_log_one_sub_bounds ht0 ht1).2
      have hq_eq : (1 / ((p : ℝ) - 1)) ^ 2 / (2 * (1 - 1 / ((p : ℝ) - 1))) =
          ((p : ℝ) / (2 * ((p : ℝ) - 2))) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
        have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
        have h3 : (p : ℝ) ≠ 0 := by linarith
        have h12 : (p : ℝ) - 1 - 1 = (p : ℝ) - 2 := by ring
        field_simp [h1, h2, h3]
        rw [h12, div_self h2]
      have hmono : (p : ℝ) / (2 * ((p : ℝ) - 2)) ≤ (pmin : ℝ) / (2 * ((pmin - 2 : ℕ) : ℝ)) := by
        have hpmin_ge : (4 : ℝ) ≤ (pmin : ℝ) := by exact_mod_cast (show 4 ≤ pmin by dsimp [pmin]; lia)
        have hcast_pm : ((pmin - 2 : ℕ) : ℝ) = (pmin : ℝ) - 2 := by rw [Nat.cast_sub (by dsimp [pmin]; lia)]; norm_num
        rw [hcast_pm, div_le_div_iff₀ (by linarith) (by linarith)]
        have hp_geR : (pmin : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
        nlinarith only [hp_geR]
      rw [hq_eq] at hlog
      have hfac_nn : 0 ≤ (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) :=
        div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
      exact hlog.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hmono hfac_nn))
    have hsum_le : ∑ p ∈ oddPrimesIoc A B, -Real.log (1 - (1 : ℝ) / ((p : ℝ) - 1)) ≤
        (mHi : ℝ) / (PREC20 : ℝ) +
          ((pmin : ℝ) / (2 * ((pmin - 2 : ℕ) : ℝ))) * ((ma.sqHi : ℝ) / (PREC20 : ℝ)) := by
      calc ∑ p ∈ oddPrimesIoc A B, -Real.log (1 - (1 : ℝ) / ((p : ℝ) - 1))
          ≤ ∑ p ∈ oddPrimesIoc A B, ((1 : ℝ) / ((p : ℝ) - 1) +
              ((pmin : ℝ) / (2 * ((pmin - 2 : ℕ) : ℝ))) * ((1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))) :=
            Finset.sum_le_sum hterm_le
        _ = (∑ p ∈ oddPrimesIoc A B, (1 : ℝ) / ((p : ℝ) - 1)) +
            ((pmin : ℝ) / (2 * ((pmin - 2 : ℕ) : ℝ))) *
              ∑ p ∈ oddPrimesIoc A B, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ _ := add_le_add hmHi (mul_le_mul_of_nonneg_left hsqHi (by positivity))
    have hcd := le_ceilDivNat_real (ma.sqHi * pmin) (2 * (pmin - 2)) (by dsimp [pmin]; lia)
    have hsq_term : ((pmin : ℝ) / (2 * ((pmin - 2 : ℕ) : ℝ))) * ((ma.sqHi : ℝ) / (PREC20 : ℝ)) ≤
        ((ceilDivNat (ma.sqHi * pmin) (2 * (pmin - 2)) : ℕ) : ℝ) / (PREC20 : ℝ) := by
      calc _ = (((ma.sqHi * pmin : ℕ) : ℝ) / ((2 * (pmin - 2) : ℕ) : ℝ)) / (PREC20 : ℝ) := by push_cast; ring
        _ ≤ _ := div_le_div_of_nonneg_right hcd hP.le
    have hxHi_R : (xHi : ℝ) / (PREC20 : ℝ) =
        (mHi : ℝ) / (PREC20 : ℝ) +
          ((ceilDivNat (ma.sqHi * pmin) (2 * (pmin - 2)) : ℕ) : ℝ) / (PREC20 : ℝ) := by
      dsimp [xHi]; push_cast
      rw [show (mHi.toNat : ℝ) = (mHi : ℝ) by exact_mod_cast Int.toNat_of_nonneg hmHi_nn, add_div]
    linarith only [hsum_le, hsq_term, hxHi_R]
  ·
    change ∏ p ∈ oddPrimesIoc A B, (1 - (1 : ℝ) / ((p : ℝ) - 1)) ≤ (expNegHi20 xLo : ℝ) / (PREC20 : ℝ)
    by_cases hx0 : 0 ≤ mLo + ((ma.sqLo / 2 : ℕ) : ℤ)
    · rw [hprod_eq]
      refine (Real.exp_le_exp.mpr (neg_le_neg ?_)).trans (le_expNegHi20 xLo)
      have hterm_ge : ∀ p ∈ oddPrimesIoc A B,
          (1 : ℝ) / ((p : ℝ) - 1) + (1 / 2 : ℝ) * ((1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤
            -Real.log (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
        intro p hp
        have hp4 : (4 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (show 4 ≤ p by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1; lia)
        have ht0 : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
        have ht1 : (1 : ℝ) / ((p : ℝ) - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        have hlog := (neg_log_one_sub_bounds ht0 ht1).1
        have hsq_cmp : (1 / 2 : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ (1 / ((p : ℝ) - 1)) ^ 2 / 2 := by
          have : (1 / ((p : ℝ) - 1)) ^ 2 / 2 = (1 / 2 : ℝ) * (1 / (((p : ℝ) - 1) * ((p : ℝ) - 1))) := by
            field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]
          rw [this]
          refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (mul_pos (by linarith) (by linarith)) ?_) (by norm_num)
          nlinarith only [hp4]
        linarith only [hlog, hsq_cmp]
      have hdiv2 : ((ma.sqLo / 2 : ℕ) : ℝ) / (PREC20 : ℝ) ≤ (1 / 2 : ℝ) * ((ma.sqLo : ℝ) / (PREC20 : ℝ)) := by
        have h1 := nat_div_real_le_sieve ma.sqLo 2 (by decide)
        calc ((ma.sqLo / 2 : ℕ) : ℝ) / (PREC20 : ℝ)
            ≤ ((ma.sqLo : ℝ) / 2) / (PREC20 : ℝ) := div_le_div_of_nonneg_right h1 hP.le
          _ = (1 / 2 : ℝ) * ((ma.sqLo : ℝ) / (PREC20 : ℝ)) := by ring
      have hxLo_R : (xLo : ℝ) / (PREC20 : ℝ) =
          (mLo : ℝ) / (PREC20 : ℝ) + ((ma.sqLo / 2 : ℕ) : ℝ) / (PREC20 : ℝ) := by
        dsimp [xLo]
        have hdivZ : ((ma.sqLo : ℤ) / 2) = ((ma.sqLo / 2 : ℕ) : ℤ) := by
          have hm : (2 : ℤ) * ((ma.sqLo / 2 : ℕ) : ℤ) + ((ma.sqLo % 2 : ℕ) : ℤ) = (ma.sqLo : ℤ) := by
            exact_mod_cast Nat.div_add_mod ma.sqLo 2
          have hr := Nat.mod_lt ma.sqLo (by decide : 0 < 2)
          lia
        have hZ : (((mLo + ((ma.sqLo / 2 : ℕ) : ℤ)).toNat : ℕ) : ℤ) = mLo + ((ma.sqLo / 2 : ℕ) : ℤ) :=
          Int.toNat_of_nonneg hx0
        have h1 : (((mLo + ((ma.sqLo / 2 : ℕ) : ℤ)).toNat : ℕ) : ℝ) =
            (mLo : ℝ) + ((ma.sqLo / 2 : ℕ) : ℝ) := by
          have hR : ((((mLo + ((ma.sqLo / 2 : ℕ) : ℤ)).toNat : ℕ) : ℤ) : ℝ) =
              ((mLo + ((ma.sqLo / 2 : ℕ) : ℤ) : ℤ) : ℝ) := by exact_mod_cast hZ
          simp only [Int.cast_natCast, Int.cast_add] at hR
          exact hR
        rw [hdivZ, h1, add_div]
      calc (xLo : ℝ) / (PREC20 : ℝ)
          ≤ (∑ p ∈ oddPrimesIoc A B, (1 : ℝ) / ((p : ℝ) - 1)) +
              (1 / 2 : ℝ) * ∑ p ∈ oddPrimesIoc A B, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
            linarith only [hxLo_R, hmLo, hsqLo, hdiv2]
        _ = ∑ p ∈ oddPrimesIoc A B, ((1 : ℝ) / ((p : ℝ) - 1) +
              (1 / 2 : ℝ) * ((1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ ∑ p ∈ oddPrimesIoc A B, -Real.log (1 - (1 : ℝ) / ((p : ℝ) - 1)) :=
            Finset.sum_le_sum hterm_ge
    · have hxLo0 : xLo = 0 := by
        dsimp [xLo]; exact Int.toNat_of_nonpos (by lia)
      rw [hxLo0]
      have hexp0 : (expNegHi20 0 : ℝ) / (PREC20 : ℝ) = 1 := by
        have h0 : expNegHi20 0 = (PREC20 : ℤ) := by decide +kernel
        rw [h0]; push_cast; exact div_self hP.ne'
      rw [hexp0, hprod_eq, Real.exp_le_one_iff, neg_nonpos]
      refine Finset.sum_nonneg fun p hp => ?_
      have hp4 : (4 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (show 4 ≤ p by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1; lia)
      have hpos : 0 < 1 - (1 : ℝ) / ((p : ℝ) - 1) := by
        have : (1 : ℝ) / ((p : ℝ) - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        linarith
      have hle1 : 1 - (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := by
        have : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
        linarith
      exact neg_nonneg.mpr (Real.log_nonpos hpos.le hle1)

private lemma eps16_step_mono {j : ℕ} (hj : j < 304) : eps16 j ≤ eps16 (j + 1) := by
  have h := List.all_eq_true.mp eps16_mono_0_304 j (List.mem_range.mpr hj)
  exact Nat.ble_eq.mp h

private lemma eps16_mono_le {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 304) : eps16 a ≤ eps16 b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hak ih => exact (ih (by lia)).trans (eps16_step_mono (by lia))

private lemma chForBin_cases (j : ℕ) :
    chForBin j = 16 ∨ chForBin j = 64 ∨ chForBin j = 256 ∨ chForBin j = 512 := by
  unfold chForBin
  split_ifs <;> simp

private lemma segWForCh_pos {ch : ℕ} (hch : ch = 16 ∨ ch = 64 ∨ ch = 256 ∨ ch = 512) :
    0 < segWForCh ch := by
  rcases hch with rfl | rfl | rfl | rfl <;> decide

theorem certElemBin_valid {j : ℕ} (hj1 : 1 ≤ j) (hj304 : j ≤ 304) :
    ElemSummaryValid (eps16 (j - 1)) (eps16 j) (certElemBin j) := by
  have hA1 : 1 ≤ eps16 (j - 1) := by
    rw [← eps16_0_eq]; exact eps16_mono_le (Nat.zero_le _) (by lia)
  have hAB : eps16 (j - 1) ≤ eps16 j := by
    simpa [Nat.sub_add_cancel hj1] using eps16_step_mono (j := j - 1) (by lia)
  have hB_le : eps16 j ≤ 178482300 := by
    rw [← eps16_304_eq]; exact eps16_mono_le hj304 le_rfl
  unfold certElemBin
  dsimp only
  set A := eps16 (j - 1)
  set B := eps16 j
  set L0 := (A + 1) / 2
  set L1 := (B + 1) / 2
  have hL0_pos : 1 ≤ L0 := by dsimp [L0]; lia
  have hL0L1 : L0 ≤ L1 := by dsimp [L0, L1]; lia
  have hL1_hi : 2 * L1 ≤ 13368 * 13368 := by dsimp [L1]; lia
  by_cases hle : L1 ≤ L0
  · simp only [hle, ↓reduceIte]
    exact elemSummaryValid_of_idx hA1 (emptySummary_validIdx hle)
  · simp only [hle, ↓reduceIte]
    by_cases hj224 : j ≤ 224
    · simp only [hj224, ↓reduceIte]
      have hfuel : L1 ≤ L0 + ((L1 - L0) / SEG_W_EXACT + 2) * SEG_W_EXACT := by
        have hmod := Nat.div_add_mod (L1 - L0) SEG_W_EXACT
        have hlt := Nat.mod_lt (L1 - L0) (by decide : 0 < SEG_W_EXACT)
        rw [Nat.add_mul, mul_comm] at *; lia
      exact elemSummaryValid_of_idx hA1
        (runExactSegs_validIdx hL0_pos hL1_hi _ L0 emptySummary le_rfl hL0L1 hfuel (emptySummary_validIdx le_rfl))
    · simp only [hj224, ↓reduceIte]
      have hA_ge3 : 3 ≤ A := by
        have h224 : eps16 224 ≤ A := eps16_mono_le (by lia) (by lia)
        rw [eps16_224_eq] at h224; lia
      have hch := chForBin_cases j
      have hsw_pos := segWForCh_pos hch
      have hfuel : L1 ≤ L0 + ((L1 - L0) / segWForCh (chForBin j) + 2) * segWForCh (chForBin j) := by
        have hmod := Nat.div_add_mod (L1 - L0) (segWForCh (chForBin j))
        have hlt := Nat.mod_lt (L1 - L0) hsw_pos
        rw [Nat.add_mul, mul_comm (segWForCh (chForBin j))] at *; lia
      exact finalizeSwarBin_valid hA_ge3
        (runSwarSegs_validIdx hch hL0_pos hL1_hi _ L0 emptySwarAcc le_rfl hL0L1 hfuel (emptySwarAcc_validIdx le_rfl))

private lemma sum_pow_div_fact_le_exp_sieve {x : ℝ} (hx : 0 ≤ x) :
    ∀ N : ℕ, ∑ k ∈ Finset.range N, x ^ k / (Nat.factorial k : ℝ) ≤ Real.exp x
  | 0 => by simp [(Real.exp_pos x).le]
  | N + 1 => by
    have ih : ∀ t ≥ 0, ∑ k ∈ Finset.range N, t ^ k / (Nat.factorial k : ℝ) ≤ Real.exp t :=
      fun t ht => sum_pow_div_fact_le_exp_sieve ht N
    let F : ℝ → ℝ := fun t => Real.exp t - ∑ k ∈ Finset.range (N + 1), t ^ k / (Nat.factorial k : ℝ)
    have hF : ∀ t ≥ 0, HasDerivAt F (Real.exp t - ∑ k ∈ Finset.range N, t ^ k / (Nat.factorial k : ℝ)) t := by
      intro t _
      have hsum : HasDerivAt (fun u : ℝ => ∑ k ∈ Finset.range (N + 1), u ^ k / (Nat.factorial k : ℝ))
          (∑ k ∈ Finset.range N, t ^ k / (Nat.factorial k : ℝ)) t := by
        have h1 : HasDerivAt (fun u : ℝ => ∑ k ∈ Finset.range (N + 1), u ^ k / (Nat.factorial k : ℝ))
            (∑ k ∈ Finset.range (N + 1), ((k : ℝ) * t ^ (k - 1)) / (Nat.factorial k : ℝ)) t := by
          exact HasDerivAt.fun_sum fun k _ => (hasDerivAt_pow k t).div_const (Nat.factorial k : ℝ)
        convert h1 using 1
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
        have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        field_simp [hk]
      exact (Real.hasDerivAt_exp t).sub hsum
    have h0 : 0 ≤ F 0 := by
      dsimp [F]
      rw [Real.exp_zero, Finset.sum_range_succ']
      simp [Nat.factorial]
    have hge := nonneg_of_deriv_nonneg hF (fun t ht => sub_nonneg.mpr (ih t ht)) h0 x hx
    dsimp [F] at hge; linarith only [hge]

private lemma exp_le_sum_pow_div_fact_add_sieve {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (N : ℕ) :
    Real.exp x ≤ (∑ k ∈ Finset.range N, x ^ k / (Nat.factorial k : ℝ)) +
      3 * x ^ N / (Nat.factorial N : ℝ) := by
  induction N generalizing x with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one, div_one, zero_add]
    exact (Real.exp_le_exp.mpr hx1).trans (by linarith [Real.exp_one_lt_d9])
  | succ N ih =>
    let G : ℝ → ℝ := fun t =>
      (∑ k ∈ Finset.range (N + 1), t ^ k / (Nat.factorial k : ℝ)) +
        3 * t ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) - Real.exp t
    have hG : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt G
        ((∑ k ∈ Finset.range N, t ^ k / (Nat.factorial k : ℝ)) +
          3 * t ^ N / (Nat.factorial N : ℝ) - Real.exp t) t := by
      intro t _
      have hsum : HasDerivAt (fun u : ℝ => ∑ k ∈ Finset.range (N + 1), u ^ k / (Nat.factorial k : ℝ))
          (∑ k ∈ Finset.range N, t ^ k / (Nat.factorial k : ℝ)) t := by
        have h1 : HasDerivAt (fun u : ℝ => ∑ k ∈ Finset.range (N + 1), u ^ k / (Nat.factorial k : ℝ))
            (∑ k ∈ Finset.range (N + 1), ((k : ℝ) * t ^ (k - 1)) / (Nat.factorial k : ℝ)) t :=
          HasDerivAt.fun_sum fun k _ => (hasDerivAt_pow k t).div_const (Nat.factorial k : ℝ)
        convert h1 using 1
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
        have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        field_simp [hk]
      have hrem : HasDerivAt (fun u : ℝ => 3 * u ^ (N + 1) / (Nat.factorial (N + 1) : ℝ))
          (3 * t ^ N / (Nat.factorial N : ℝ)) t := by
        have h1 := ((hasDerivAt_pow (N + 1) t).const_mul 3).div_const (Nat.factorial (N + 1) : ℝ)
        convert h1 using 1
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
        have hk : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
        field_simp [hk]
      exact (hsum.add hrem).sub (Real.hasDerivAt_exp t)
    have hmono : MonotoneOn G (Set.Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t ht => (hG t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hG t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht' := interior_subset ht
          rw [(hG t ht').deriv]
          exact sub_nonneg.mpr (ih ht'.1 ht'.2))
    have h0 : G 0 = 0 := by
      dsimp [G]
      rw [Real.exp_zero, Finset.sum_range_succ']
      simp [Nat.factorial]
    have hge := hmono ⟨le_rfl, zero_le_one⟩ ⟨hx0, hx1⟩ hx0
    dsimp [G] at hge h0; linarith only [hge, h0]

private lemma exp_sixteenth_bounds :
    (E16_LO : ℝ) / (PREC20 : ℝ) ≤ Real.exp (1 / 16 : ℝ) ∧
      Real.exp (1 / 16 : ℝ) ≤ (E16_HI : ℝ) / (PREC20 : ℝ) := by
  have hlo := sum_pow_div_fact_le_exp_sieve (x := (1 / 16 : ℝ)) (by norm_num) 15
  have hhi := exp_le_sum_pow_div_fact_add_sieve (x := (1 / 16 : ℝ)) (by norm_num) (by norm_num) 15
  have hlo_num : (E16_LO : ℝ) / (PREC20 : ℝ) ≤
      ∑ k ∈ Finset.range 15, (1 / 16 : ℝ) ^ k / (Nat.factorial k : ℝ) := by
    unfold E16_LO PREC20; norm_num [Finset.sum_range_succ, Nat.factorial]
  have hhi_num : (∑ k ∈ Finset.range 15, (1 / 16 : ℝ) ^ k / (Nat.factorial k : ℝ)) +
      3 * (1 / 16 : ℝ) ^ 15 / (Nat.factorial 15 : ℝ) ≤
      (E16_HI : ℝ) / (PREC20 : ℝ) := by
    unfold E16_HI PREC20; norm_num [Finset.sum_range_succ, Nat.factorial]
  exact ⟨hlo_num.trans hlo, hhi.trans hhi_num⟩

private lemma checkEps16Loop_valid :
    ∀ (steps j lo hi : ℕ),
      (lo : ℝ) / (PREC20 : ℝ) ≤ Real.exp ((j : ℝ) / 16) →
      Real.exp ((j : ℝ) / 16) ≤ (hi : ℝ) / (PREC20 : ℝ) →
      checkEps16Loop steps j lo hi = true →
      ∀ k, j ≤ k → k ≤ j + steps → eps16 k = Nat.floor (Real.exp ((k : ℝ) / 16))
  | 0, j, lo, hi, hlo, hhi, hchk, k, hjk, hkj => by
    have rflk : k = j := by lia
    subst rflk
    unfold checkEps16Loop at hchk
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
    have hP := PREC20_pos_real
    have h1 : (eps16 k : ℝ) ≤ (lo : ℝ) / (PREC20 : ℝ) := by
      rw [le_div_iff₀ hP]; exact_mod_cast hchk.1
    have h2 : (hi : ℝ) / (PREC20 : ℝ) < ((eps16 k + 1 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hP]; exact_mod_cast hchk.2
    exact (Nat.floor_eq_iff (Real.exp_pos _).le).mpr ⟨h1.trans hlo, lt_of_le_of_lt hhi (by push_cast at h2 ⊢; exact h2)⟩ |>.symm
  | steps + 1, j, lo, hi, hlo, hhi, hchk, k, hjk, hkj => by
    unfold checkEps16Loop at hchk
    dsimp only at hchk
    split_ifs at hchk with hok
    · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hok
      have hP := PREC20_pos_real
      have hPn := PREC20_pos_nat
      rcases eq_or_lt_of_le hjk with rfl | hlt
      · have h1 : (eps16 j : ℝ) ≤ (lo : ℝ) / (PREC20 : ℝ) := by
          rw [le_div_iff₀ hP]; exact_mod_cast hok.1
        have h2 : (hi : ℝ) / (PREC20 : ℝ) < ((eps16 j + 1 : ℕ) : ℝ) := by
          rw [div_lt_iff₀ hP]; exact_mod_cast hok.2
        exact (Nat.floor_eq_iff (Real.exp_pos _).le).mpr ⟨h1.trans hlo, lt_of_le_of_lt hhi (by push_cast at h2 ⊢; exact h2)⟩ |>.symm
      · have hexp16 := exp_sixteenth_bounds
        have hsplit : Real.exp (((j + 1 : ℕ) : ℝ) / 16) = Real.exp ((j : ℝ) / 16) * Real.exp (1 / 16 : ℝ) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        have hlo' : (((lo * E16_LO) / PREC20 : ℕ) : ℝ) / (PREC20 : ℝ) ≤ Real.exp (((j + 1 : ℕ) : ℝ) / 16) := by
          rw [hsplit]
          calc (((lo * E16_LO) / PREC20 : ℕ) : ℝ) / (PREC20 : ℝ)
              ≤ (((lo * E16_LO : ℕ) : ℝ) / (PREC20 : ℝ)) / (PREC20 : ℝ) :=
                div_le_div_of_nonneg_right (nat_div_real_le_sieve (lo * E16_LO) PREC20 hPn) hP.le
            _ = ((lo : ℝ) / (PREC20 : ℝ)) * ((E16_LO : ℝ) / (PREC20 : ℝ)) := by push_cast; ring
            _ ≤ Real.exp ((j : ℝ) / 16) * Real.exp (1 / 16 : ℝ) :=
                mul_le_mul hlo hexp16.1 (by positivity) (Real.exp_pos _).le
        have hhi' : Real.exp (((j + 1 : ℕ) : ℝ) / 16) ≤ ((ceilDivNat (hi * E16_HI) PREC20 : ℕ) : ℝ) / (PREC20 : ℝ) := by
          rw [hsplit]
          calc Real.exp ((j : ℝ) / 16) * Real.exp (1 / 16 : ℝ)
              ≤ ((hi : ℝ) / (PREC20 : ℝ)) * ((E16_HI : ℝ) / (PREC20 : ℝ)) :=
                mul_le_mul hhi hexp16.2 (Real.exp_pos _).le (by positivity)
            _ = (((hi * E16_HI : ℕ) : ℝ) / (PREC20 : ℝ)) / (PREC20 : ℝ) := by push_cast; ring
            _ ≤ _ := div_le_div_of_nonneg_right (le_ceilDivNat_real (hi * E16_HI) PREC20 hPn) hP.le
        exact checkEps16Loop_valid steps (j + 1) _ _ hlo' hhi' hchk k (by lia) (by lia)

theorem eps16_eq_floor_exp {j : ℕ} (hj : j ≤ 304) :
    eps16 j = Nat.floor (Real.exp ((j : ℝ) / 16)) := by
  have hP := PREC20_pos_real
  exact checkEps16Loop_valid 304 0 PREC20 PREC20
    (by simp [div_self hP.ne']) (by simp [div_self hP.ne']) check_eps16_0_304 j (Nat.zero_le _) (by lia)

private lemma primeBinValid_of_checkElemBox {stepInv j A B : ℕ} {s : ElemSummary} {box : PrimeBinData}
    (hA : Nat.floor (Real.exp (binLo stepInv j)) = A)
    (hB : Nat.floor (Real.exp (binHi stepInv j)) = B)
    (hv : ElemSummaryValid A B s)
    (hchk : checkElemBox s box = true) :
    PrimeBinValid stepInv j box := by
  unfold checkElemBox at hchk
  simp only [Bool.and_eq_true, bleInt_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hokCnt, hokMass⟩, hokSq⟩, hokS0⟩, hokSLoNN⟩, hokSLo⟩, hokSHi⟩
  have hbin_eq : oddPrimesInBin (binLo stepInv j) (binHi stepInv j) = oddPrimesIoc A B := by
    unfold oddPrimesInBin; rw [hA, hB]
  have hP_eq : (PREC20 : ℝ) = (SCALE : ℝ) * (EXTRA10 : ℝ) := by
    have := PREC20_eq_scale_extra10
    exact_mod_cast this
  have hS_pos : (0 : ℝ) < (SCALE : ℝ) := SCALE_real_pos
  have hcnt0 : 0 ≤ box.countSci.mant := by
    by_cases hb0 : 0 ≤ box.countSci.mant
    · exact hb0
    · simp only [hb0, ↓reduceIte] at hokCnt
      exact absurd hokCnt Bool.false_ne_true
  refine ⟨?_, ?_, ?_, hokS0, ?_⟩
  ·
    refine ⟨hcnt0, ?_⟩
    unfold oddPrimeBinCount SciHi.val
    rw [hbin_eq, ← hv.cnt_eq]
    simp only [hcnt0, ↓reduceIte] at hokCnt
    have h10_pos : (0 : ℝ) < (10 : ℝ) := by norm_num
    have hmant_eq : (box.countSci.mant.toNat : ℝ) = (box.countSci.mant : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hcnt0
    split_ifs at hokCnt with he0
    · rw [Nat.ble_eq] at hokCnt
      have hR : (s.cnt : ℝ) ≤ (box.countSci.mant.toNat : ℝ) * (10 : ℝ) ^ box.countSci.exp10.toNat := by
        exact_mod_cast hokCnt
      rw [hmant_eq, ← zpow_natCast, Int.toNat_of_nonneg he0] at hR
      exact hR
    · rw [Nat.ble_eq] at hokCnt
      have hR : (s.cnt : ℝ) * (10 : ℝ) ^ (-box.countSci.exp10).toNat ≤ (box.countSci.mant.toNat : ℝ) := by
        exact_mod_cast hokCnt
      have hneg : 0 ≤ -box.countSci.exp10 := by lia
      rw [hmant_eq, ← zpow_natCast, Int.toNat_of_nonneg hneg, zpow_neg] at hR
      have hpos : (0 : ℝ) < (10 : ℝ) ^ box.countSci.exp10 := zpow_pos h10_pos _
      calc (s.cnt : ℝ) = ((s.cnt : ℝ) * ((10 : ℝ) ^ box.countSci.exp10)⁻¹) * (10 : ℝ) ^ box.countSci.exp10 := by
            field_simp [hpos.ne']
        _ ≤ (box.countSci.mant : ℝ) * (10 : ℝ) ^ box.countSci.exp10 :=
            mul_le_mul_of_nonneg_right hR hpos.le
  ·
    unfold oddPrimeBinMass; rw [hbin_eq]
    have hcd := le_ceilDiv_real s.mHi EXTRA10_pos_int
    have h1 : (s.mHi : ℝ) / (PREC20 : ℝ) ≤ ((ceilDiv s.mHi (EXTRA10 : ℤ) : ℤ) : ℝ) / (SCALE : ℝ) := by
      rw [hP_eq, div_mul_eq_div_div, div_right_comm]
      exact div_le_div_of_nonneg_right hcd hS_pos.le
    exact (hv.mHi_ge.trans h1).trans (div_le_div_of_nonneg_right (by exact_mod_cast hokMass) hS_pos.le)
  ·
    unfold oddPrimeBinSquareMass; rw [hbin_eq]
    have hcd := le_ceilDiv_real s.sqHi EXTRA10_pos_int
    have h1 : (s.sqHi : ℝ) / (PREC20 : ℝ) ≤ ((ceilDiv s.sqHi (EXTRA10 : ℤ) : ℤ) : ℝ) / (SCALE : ℝ) := by
      rw [hP_eq, div_mul_eq_div_div, div_right_comm]
      exact div_le_div_of_nonneg_right hcd hS_pos.le
    exact (hv.sqHi_ge.trans h1).trans (div_le_div_of_nonneg_right (by exact_mod_cast hokSq) hS_pos.le)
  ·
    unfold GridI.Mem oddPrimeBinSurvival; rw [hbin_eq]
    constructor
    · have hed := ediv_real_le s.sLo EXTRA10_pos_int
      have h1 : ((s.sLo / (EXTRA10 : ℤ) : ℤ) : ℝ) / (SCALE : ℝ) ≤ (s.sLo : ℝ) / (PREC20 : ℝ) := by
        rw [hP_eq, div_mul_eq_div_div, div_right_comm]
        exact div_le_div_of_nonneg_right hed hS_pos.le
      exact ((div_le_div_of_nonneg_right (by exact_mod_cast hokSLo) hS_pos.le).trans h1).trans hv.sLo_le
    · have hcd := le_ceilDiv_real s.sHi EXTRA10_pos_int
      have h1 : (s.sHi : ℝ) / (PREC20 : ℝ) ≤ ((ceilDiv s.sHi (EXTRA10 : ℤ) : ℤ) : ℝ) / (SCALE : ℝ) := by
        rw [hP_eq, div_mul_eq_div_div, div_right_comm]
        exact div_le_div_of_nonneg_right hcd hS_pos.le
      exact (hv.sHi_ge.trans h1).trans (div_le_div_of_nonneg_right (by exact_mod_cast hokSHi) hS_pos.le)

private lemma takeMerge_valid :
    ∀ (k eStart cur : ℕ) (xs : List ElemSummary) (acc s : ElemSummary) (rest : List ElemSummary),
      eStart ≤ cur →
      cur + k ≤ 304 →
      (∀ t < xs.length, xs[t]? = some (certElemBin (cur + 1 + t))) →
      (∀ x ∈ xs, 0 ≤ x.sLo) →
      ElemSummaryValid (eps16 eStart) (eps16 cur) acc →
      0 ≤ acc.sLo →
      takeMerge k xs acc = some (s, rest) →
      ElemSummaryValid (eps16 eStart) (eps16 (cur + k)) s ∧
        0 ≤ s.sLo ∧
        (∀ t < rest.length, rest[t]? = some (certElemBin (cur + k + 1 + t))) ∧
        (∀ x ∈ rest, 0 ≤ x.sLo)
  | 0, eStart, cur, xs, acc, s, rest, _, _, hxs, hnn, hacc, hacc_nn, htm => by
    unfold takeMerge at htm
    injection htm with hpair
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    simpa [Nat.add_zero] using ⟨hacc, hacc_nn, hxs, hnn⟩
  | k + 1, _, _, [], _, _, _, _, _, _, _, _, _, htm => by cases htm
  | k + 1, eStart, cur, x :: xs, acc, s, rest, hec, hk304, hxs, hnn, hacc, hacc_nn, htm => by
    unfold takeMerge at htm
    have hx_eq : x = certElemBin (cur + 1) := by
      have h0 := hxs 0 (Nat.zero_lt_succ _)
      simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero] at h0
      exact h0
    have hx_valid : ElemSummaryValid (eps16 cur) (eps16 (cur + 1)) x := by
      rw [hx_eq]
      simpa [Nat.add_sub_cancel] using certElemBin_valid (j := cur + 1) (by lia) (by lia)
    have hx_nn : 0 ≤ x.sLo := hnn x List.mem_cons_self
    have hmerge := mergeSummary_valid
      (eps16_mono_le hec (by lia)) (eps16_step_mono (by lia)) hacc_nn hx_nn hacc hx_valid
    have hxs' : ∀ t < xs.length, xs[t]? = some (certElemBin (cur + 1 + 1 + t)) := by
      intro t ht
      have h1 := hxs (t + 1) (Nat.succ_lt_succ ht)
      simpa [List.getElem?_cons_succ, show cur + 1 + (t + 1) = cur + 1 + 1 + t by lia] using h1
    have hnn' : ∀ y ∈ xs, 0 ≤ y.sLo := fun y hy => hnn y (List.mem_cons_of_mem x hy)
    have hrec := takeMerge_valid k eStart (cur + 1) xs (mergeSummary acc x) s rest
      (by lia) (by lia) hxs' hnn' hmerge.1 hmerge.2 htm
    simpa [show cur + 1 + k = cur + (k + 1) by lia] using hrec

private lemma checkGridFromElems_valid {stepInv groupSize : ℕ} {bins : BinTab}
    (hs_pos : 0 < stepInv) (hprod : stepInv * groupSize = 16) :
    ∀ (numBins j : ℕ) (xs : List ElemSummary),
      1 ≤ j →
      (j - 1 + numBins) * groupSize ≤ 304 →
      (∀ t < xs.length, xs[t]? = some (certElemBin ((j - 1) * groupSize + 1 + t))) →
      (∀ x ∈ xs, 0 ≤ x.sLo) →
      checkGridFromElems groupSize bins numBins j xs = true →
      ∀ k, j ≤ k → k < j + numBins →
        ∃ box : PrimeBinData, bins.get k = some box ∧ PrimeBinValid stepInv k box
  | 0, _, _, _, _, _, _, _, _, hjk, hlt => by lia
  | numBins + 1, j, xs, hj1, hbound, hxs, hnn, hchk, k, hjk, hlt => by
    unfold checkGridFromElems at hchk
    cases htm : takeMerge groupSize xs emptySummary with
    | none => rw [htm] at hchk; cases hchk
    | some sr =>
      rcases sr with ⟨s, rest⟩
      rw [htm] at hchk
      cases hget : bins.get j with
      | none => rw [hget] at hchk; cases hchk
      | some box =>
        rw [hget] at hchk
        dsimp only at hchk
        split_ifs at hchk with hbox
        · have htm_v := takeMerge_valid groupSize ((j - 1) * groupSize) ((j - 1) * groupSize) xs
            emptySummary s rest le_rfl (by nlinarith) hxs hnn (emptySummary_valid le_rfl)
            (by unfold emptySummary PREC20; decide) htm
          rcases eq_or_lt_of_le hjk with rfl | hlt_jk
          · have hA : Nat.floor (Real.exp (binLo stepInv j)) = eps16 ((j - 1) * groupSize) := by
              rw [eps16_eq_floor_exp (by nlinarith)]
              congr 2; unfold binLo
              have hpR : (stepInv : ℝ) * (groupSize : ℝ) = 16 := by exact_mod_cast hprod
              have hsR : (stepInv : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
              push_cast; field_simp [hsR]; nlinarith only [hpR]
            have hB : Nat.floor (Real.exp (binHi stepInv j)) = eps16 ((j - 1) * groupSize + groupSize) := by
              rw [eps16_eq_floor_exp (by nlinarith)]
              congr 2; unfold binHi
              have hpR : (stepInv : ℝ) * (groupSize : ℝ) = 16 := by exact_mod_cast hprod
              have hsR : (stepInv : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
              have hj_eq : ((j - 1) * groupSize + groupSize : ℕ) = j * groupSize := by
                have := Nat.sub_add_cancel hj1
                calc (j - 1) * groupSize + groupSize = (j - 1 + 1) * groupSize := by ring
                  _ = j * groupSize := by rw [this]
              rw [hj_eq]; push_cast; field_simp [hsR]; nlinarith only [hpR]
            exact ⟨box, hget, primeBinValid_of_checkElemBox hA hB htm_v.1 hbox⟩
          · have hj_step : (j + 1 - 1) * groupSize = (j - 1) * groupSize + groupSize := by
              have := Nat.sub_add_cancel hj1
              calc (j + 1 - 1) * groupSize = j * groupSize := by simp
                _ = (j - 1 + 1) * groupSize := by rw [this]
                _ = (j - 1) * groupSize + groupSize := by ring
            have hxs' : ∀ t < rest.length, rest[t]? = some (certElemBin ((j + 1 - 1) * groupSize + 1 + t)) := by
              rw [hj_step]; exact htm_v.2.2.1
            exact checkGridFromElems_valid hs_pos hprod numBins (j + 1) rest (by lia)
              (by nlinarith) hxs' htm_v.2.2.2 hchk k (by lia) (by lia)

lemma evalShardRange_go_getElem? :
    ∀ (n cur t : ℕ), t < n →
      (evalShardRange.go cur n)[t]? = some (certElemBin (cur + t))
  | 0, _, _, ht => by lia
  | n + 1, cur, 0, _ => by simp [evalShardRange.go]
  | n + 1, cur, t + 1, ht => by
    simp only [evalShardRange.go, List.getElem?_cons_succ]
    simpa [show cur + 1 + t = cur + (t + 1) by lia] using evalShardRange_go_getElem? n (cur + 1) t (by lia)

private lemma evalShardRange_go_length :
    ∀ (n cur : ℕ), (evalShardRange.go cur n).length = n
  | 0, _ => rfl
  | n + 1, cur => by simp [evalShardRange.go, evalShardRange_go_length n (cur + 1)]

private lemma allShardSummaries_spec :
    (∀ t < allShardSummaries.length, allShardSummaries[t]? = some (certElemBin (1 + t))) ∧
    (∀ x ∈ allShardSummaries, 0 ≤ x.sLo) := by
  constructor
  · intro t ht
    rw [← evalShardRange_1_304] at ht ⊢
    unfold evalShardRange at ht ⊢
    simp only [show ¬ (304 < 1) by decide, ↓reduceIte] at ht ⊢
    rw [evalShardRange_go_length] at ht
    exact evalShardRange_go_getElem? 304 1 t ht
  · intro x hx
    have h := List.all_eq_true.mp allShardSummaries_sLo_nonneg x hx
    rw [bleInt_eq, decide_eq_true_eq] at h
    exact h

private theorem primeGridValid_of_checkGridFromElems {grid : SharedPrimeGrid} {groupSize numBins : ℕ}
    (hs_pos : 0 < grid.stepInv) (hprod : grid.stepInv * groupSize = 16)
    (hbound : numBins * groupSize ≤ 304)
    (hchk : checkGridFromElems groupSize grid.bins numBins 1 allShardSummaries = true) :
    PrimeGridValid grid numBins := by
  refine ⟨hs_pos, fun k hk1 hkn => ?_⟩
  have hspec := allShardSummaries_spec
  exact checkGridFromElems_valid hs_pos hprod numBins 1 allShardSummaries le_rfl (by simpa using hbound)
    (by simpa using hspec.1) hspec.2 hchk k hk1 (by lia)

theorem sharedGrid16_valid : PrimeGridValid SharedDataInternal.sharedGrid16 285 :=
  primeGridValid_of_checkGridFromElems (by decide) (by decide) (by decide) check_sharedGrid16_u19

theorem sharedGrid8_u19_valid : PrimeGridValid SharedDataInternal.sharedGrid8 152 :=
  primeGridValid_of_checkGridFromElems (by decide) (by decide) (by decide) check_sharedGrid8_u19

theorem sharedGrid4_u19_valid : PrimeGridValid SharedDataInternal.sharedGrid4 76 :=
  primeGridValid_of_checkGridFromElems (by decide) (by decide) (by decide) check_sharedGrid4_u19

theorem sharedGrid2_u19_valid : PrimeGridValid SharedDataInternal.sharedGrid2 38 :=
  primeGridValid_of_checkGridFromElems (by decide) (by decide) (by decide) check_sharedGrid2_u19

theorem sharedGrid1_u19_valid : PrimeGridValid SharedDataInternal.sharedGrid1 19 :=
  primeGridValid_of_checkGridFromElems (by decide) (by decide) (by decide) check_sharedGrid1_u19

theorem sharedGridExt1_u19_valid : PrimeGridValid sharedGridExt1 19 :=
  primeGridValid_of_checkGridFromElems (by decide) (by decide) (by decide) check_sharedGridExt1_u19

end BuchstabSwitchingK2.FiniteSlabs
