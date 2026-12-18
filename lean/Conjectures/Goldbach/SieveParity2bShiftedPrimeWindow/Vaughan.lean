import Conjectures.Goldbach.SieveParity2bShiftedPrimeWindow.Active

/-
Adapted under Apache-2.0 from caciniep (CacinieP), CGandGameEngineLearner/goldbach-proofs.
lean/Conjectures/SieveParity/SignedTitchmarshGrhClosure.lean
Commit 9ceab88e854e5bfe7d77d07ac1ac39e82c2204fa.
Changes include splitting out the required lemmas into a new namespace for the window problem.
Uniform divisor-bounded weights. The exponents in the prime sum now grow with k.
-/

open scoped BigOperators Classical

namespace ShiftedPrimeWindow

set_option maxHeartbeats 4000000 in
lemma abel_sum_Ioo_identity (a b : ℕ) (hab : a + 2 ≤ b) (w F : ℕ → ℝ) :
    ∑ n ∈ Finset.Ioo a b, w n * F n =
      w (b - 1) * (∑ n ∈ Finset.Ioo a b, F n) +
        ∑ m ∈ Finset.Ioo (a + 1) b, (w (m - 1) - w m) * (∑ n ∈ Finset.Ioo a m, F n) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hbase : b = a + 1
    · subst hbase
      have h1 : Finset.Ioo a (a + 2) = {a + 1} := by ext x; simp only [Finset.mem_Ioo, Finset.mem_singleton]; omega
      have h2 : Finset.Ioo (a + 1) (a + 2) = ∅ := by
        ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false, not_and]; omega
      rw [h1, h2]; simp
    · have hab' : a + 2 ≤ b := by omega
      have hI1 : Finset.Ioo a (b + 1) = insert b (Finset.Ioo a b) := by
        ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
      have hI2 : Finset.Ioo (a + 1) (b + 1) = insert b (Finset.Ioo (a + 1) b) := by
        ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
      have hnb1 : b ∉ Finset.Ioo a b := by simp
      have hnb2 : b ∉ Finset.Ioo (a + 1) b := by simp
      rw [hI1, Finset.sum_insert hnb1, Finset.sum_insert hnb1, hI2, Finset.sum_insert hnb2,
        Nat.add_sub_cancel, ih hab']
      ring

set_option maxHeartbeats 4000000 in
lemma sum_sub_pred_Ioo (a b : ℕ) (hab : a + 2 ≤ b) (w : ℕ → ℝ) :
    ∑ m ∈ Finset.Ioo (a + 1) b, (w (m - 1) - w m) = w (a + 1) - w (b - 1) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hbase : b = a + 1
    · subst hbase
      have h2 : Finset.Ioo (a + 1) (a + 2) = ∅ := by
        ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false, not_and]; omega
      rw [h2]; simp
    · have hab' : a + 2 ≤ b := by omega
      have hI2 : Finset.Ioo (a + 1) (b + 1) = insert b (Finset.Ioo (a + 1) b) := by
        ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
      rw [hI2, Finset.sum_insert (by simp), Nat.add_sub_cancel, ih hab']
      ring

set_option maxHeartbeats 4000000 in
lemma abel_summation_inv_log_real (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b)
    (F : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hinit : ∀ X ∈ Finset.Icc a b, |∑ n ∈ Finset.Ioo a X, F n| ≤ M) :
    |∑ n ∈ Finset.Ioo a b, (1 / Real.log (n : ℝ)) * F n| ≤
      (1 / Real.log (a : ℝ)) * M := by
  have hloga : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  by_cases hsmall : b < a + 2
  · have hemp : Finset.Ioo a b = ∅ := by
      ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false, not_and]; omega
    rw [hemp, Finset.sum_empty, abs_zero]
    positivity
  · have hab2 : a + 2 ≤ b := by omega
    let w : ℕ → ℝ := fun n => 1 / Real.log (n : ℝ)
    have hw_pos : ∀ n, a ≤ n → 0 < w n := fun n hn => by
      simp only [w]
      exact div_pos one_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
    have hw_anti : ∀ m n, a ≤ m → m ≤ n → w n ≤ w m := fun m n hm hmn => by
      simp only [w]
      exact div_le_div_of_nonneg_left zero_le_one
        (Real.log_pos (by exact_mod_cast (by omega : 1 < m)))
        (Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast hmn))
    rw [abel_sum_Ioo_identity a b hab2 w F]
    have h1 : |w (b - 1) * ∑ n ∈ Finset.Ioo a b, F n| ≤ w (b - 1) * M := by
      rw [abs_mul, abs_of_pos (hw_pos (b - 1) (by omega))]
      exact mul_le_mul_of_nonneg_left (hinit b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)) (hw_pos _ (by omega)).le
    have h2 : |∑ m ∈ Finset.Ioo (a + 1) b, (w (m - 1) - w m) * ∑ n ∈ Finset.Ioo a m, F n| ≤
        (w (a + 1) - w (b - 1)) * M := by
      calc |∑ m ∈ Finset.Ioo (a + 1) b, (w (m - 1) - w m) * ∑ n ∈ Finset.Ioo a m, F n|
          ≤ ∑ m ∈ Finset.Ioo (a + 1) b, |(w (m - 1) - w m) * ∑ n ∈ Finset.Ioo a m, F n| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.Ioo (a + 1) b, (w (m - 1) - w m) * M := by
            refine Finset.sum_le_sum fun m hm => ?_
            rcases Finset.mem_Ioo.mp hm with ⟨hma, hmb⟩
            have hnn : 0 ≤ w (m - 1) - w m := sub_nonneg.mpr (hw_anti (m - 1) m (by omega) (by omega))
            rw [abs_mul, abs_of_nonneg hnn]
            exact mul_le_mul_of_nonneg_left (hinit m (Finset.mem_Icc.mpr ⟨by omega, hmb.le⟩)) hnn
        _ = (∑ m ∈ Finset.Ioo (a + 1) b, (w (m - 1) - w m)) * M := (Finset.sum_mul _ _ _).symm
        _ = (w (a + 1) - w (b - 1)) * M := by rw [sum_sub_pred_Ioo a b hab2 w]
    have hwa : w (a + 1) ≤ w a := hw_anti a (a + 1) le_rfl (by omega)
    calc |w (b - 1) * ∑ n ∈ Finset.Ioo a b, F n +
            ∑ m ∈ Finset.Ioo (a + 1) b, (w (m - 1) - w m) * ∑ n ∈ Finset.Ioo a m, F n|
        ≤ |w (b - 1) * ∑ n ∈ Finset.Ioo a b, F n| +
            |∑ m ∈ Finset.Ioo (a + 1) b, (w (m - 1) - w m) * ∑ n ∈ Finset.Ioo a m, F n| := abs_add_le _ _
      _ ≤ w (b - 1) * M + (w (a + 1) - w (b - 1)) * M := add_le_add h1 h2
      _ = w (a + 1) * M := by ring
      _ ≤ w a * M := mul_le_mul_of_nonneg_right hwa hM

set_option maxHeartbeats 4000000 in
lemma abel_summation_log_real (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b)
    (G : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hinit : ∀ X ∈ Finset.Icc a b, |∑ n ∈ Finset.Ioo a X, G n| ≤ M) :
    |∑ n ∈ Finset.Ioo a b, Real.log (n : ℝ) * G n| ≤
      2 * Real.log (b : ℝ) * M := by
  have hlogb : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b))
  by_cases hsmall : b < a + 2
  · have hemp : Finset.Ioo a b = ∅ := by
      ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false, not_and]; omega
    rw [hemp, Finset.sum_empty, abs_zero]
    positivity
  · have hab2 : a + 2 ≤ b := by omega
    let w : ℕ → ℝ := fun n => Real.log (n : ℝ)
    have hw_nn : ∀ n, a ≤ n → 0 ≤ w n := fun n hn =>
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hw_mono : ∀ m n, a ≤ m → m ≤ n → w m ≤ w n := fun m n hm hmn =>
      Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast hmn)
    rw [abel_sum_Ioo_identity a b hab2 w G]
    have h1 : |w (b - 1) * ∑ n ∈ Finset.Ioo a b, G n| ≤ w (b - 1) * M := by
      rw [abs_mul, abs_of_nonneg (hw_nn (b - 1) (by omega))]
      exact mul_le_mul_of_nonneg_left (hinit b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)) (hw_nn _ (by omega))
    have h2 : |∑ m ∈ Finset.Ioo (a + 1) b, (w (m - 1) - w m) * ∑ n ∈ Finset.Ioo a m, G n| ≤
        (w (b - 1) - w (a + 1)) * M := by
      calc |∑ m ∈ Finset.Ioo (a + 1) b, (w (m - 1) - w m) * ∑ n ∈ Finset.Ioo a m, G n|
          ≤ ∑ m ∈ Finset.Ioo (a + 1) b, |(w (m - 1) - w m) * ∑ n ∈ Finset.Ioo a m, G n| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.Ioo (a + 1) b, (w m - w (m - 1)) * M := by
            refine Finset.sum_le_sum fun m hm => ?_
            rcases Finset.mem_Ioo.mp hm with ⟨hma, hmb⟩
            have hle : w (m - 1) ≤ w m := hw_mono (m - 1) m (by omega) (by omega)
            rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
            exact mul_le_mul_of_nonneg_left (hinit m (Finset.mem_Icc.mpr ⟨by omega, hmb.le⟩))
              (sub_nonneg.mpr hle)
        _ = (∑ m ∈ Finset.Ioo (a + 1) b, (w m - w (m - 1))) * M := (Finset.sum_mul _ _ _).symm
        _ = (-(∑ m ∈ Finset.Ioo (a + 1) b, (w (m - 1) - w m))) * M := by
            congr 1; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun m _ => by ring
        _ = (w (b - 1) - w (a + 1)) * M := by rw [sum_sub_pred_Ioo a b hab2 w]; ring
    have hwb : w (b - 1) ≤ Real.log (b : ℝ) := hw_mono (b - 1) b (by omega) (by omega)
    have hwa0 : 0 ≤ w (a + 1) := hw_nn (a + 1) (by omega)
    calc |w (b - 1) * ∑ n ∈ Finset.Ioo a b, G n +
            ∑ m ∈ Finset.Ioo (a + 1) b, (w (m - 1) - w m) * ∑ n ∈ Finset.Ioo a m, G n|
        ≤ |w (b - 1) * ∑ n ∈ Finset.Ioo a b, G n| +
            |∑ m ∈ Finset.Ioo (a + 1) b, (w (m - 1) - w m) * ∑ n ∈ Finset.Ioo a m, G n| := abs_add_le _ _
      _ ≤ w (b - 1) * M + (w (b - 1) - w (a + 1)) * M := add_le_add h1 h2
      _ ≤ (2 * w (b - 1)) * M := by nlinarith
      _ ≤ (2 * Real.log (b : ℝ)) * M := mul_le_mul_of_nonneg_right (by linarith) hM

/- In this form of Vaughan’s identity, the first three sums involve divisors
at most U squared. Both factors in the final bilinear sum exceed U. -/
open Classical in
set_option maxHeartbeats 4000000 in
lemma vaughan_vonMangoldt_identity (U n : ℕ) (hU : 1 ≤ U) (hn : U < n) :
    (ArithmeticFunction.vonMangoldt n : ℝ) =
      (∑ d ∈ n.divisors.filter (· ≤ U), (ArithmeticFunction.moebius d : ℝ) * Real.log (n : ℝ)) -
      (∑ d ∈ n.divisors.filter (· ≤ U), (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) -
      (∑ q ∈ n.divisors.filter (· ≤ U ^ 2),
        ∑ d ∈ q.divisors.filter (fun d => d ≤ U ∧ q / d ≤ U),
          (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.vonMangoldt (q / d) : ℝ)) +
      (∑ m ∈ n.divisors.filter (fun m => U < m ∧ U < n / m),
        (ArithmeticFunction.moebius m : ℝ) *
          ∑ b ∈ (n / m).divisors.filter (U < ·), (ArithmeticFunction.vonMangoldt b : ℝ)) := by
  classical
  have hn0 : n ≠ 0 := by omega
  let T := (n.divisors ×ˢ n.divisors).filter (fun p => p.1 * p.2 ∣ n)
  let f : ℕ × ℕ → ℝ := fun p => (ArithmeticFunction.moebius p.1 : ℝ) * (ArithmeticFunction.vonMangoldt p.2 : ℝ)
  have hsum_T : ∑ p ∈ T, f p = (ArithmeticFunction.vonMangoldt n : ℝ) := by
    have hmaps : ∀ p ∈ T, p.2 ∈ n.divisors := fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ b ∈ n.divisors,
        ∑ p ∈ T.filter (fun p => p.2 = b), f p =
          (ArithmeticFunction.vonMangoldt b : ℝ) * ∑ d ∈ (n / b).divisors, (ArithmeticFunction.moebius d : ℝ) := by
      intro b hb
      have hbn : b ∣ n := (Nat.mem_divisors.mp hb).1
      have hb0 : b ≠ 0 := (Nat.pos_of_mem_divisors hb).ne'
      have hnb0 : n / b ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) hbn) (by omega)).ne'
      have hbij : ∑ p ∈ T.filter (fun p => p.2 = b), f p =
          ∑ d ∈ (n / b).divisors, (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.vonMangoldt b : ℝ) := by
        refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
        · intro p hp
          have hpT := (Finset.mem_filter.mp hp).1
          have hp2 : p.2 = b := (Finset.mem_filter.mp hp).2
          have hdvd : p.1 * b ∣ n := hp2 ▸ (Finset.mem_filter.mp hpT).2
          have hdvd' : p.1 ∣ n / b := by
            rw [Nat.dvd_div_iff_mul_dvd hbn]; rwa [mul_comm]
          exact Nat.mem_divisors.mpr ⟨hdvd', hnb0⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          exact Prod.ext heq (by rw [(Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2])
        · intro d hd
          have hdnb : d ∣ n / b := (Nat.mem_divisors.mp hd).1
          have hdbn : d * b ∣ n := by
            have h1 := (Nat.dvd_div_iff_mul_dvd hbn).mp hdnb; rwa [mul_comm] at h1
          have hdn : d ∣ n := dvd_trans (dvd_mul_right d b) hdbn
          refine ⟨(d, b), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hdn, hn0⟩, hb⟩, hdbn⟩, rfl⟩, rfl⟩
        · intro p hp; simp only [f, (Finset.mem_filter.mp hp).2]
      rw [hbij, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [Finset.sum_congr rfl hfib]
    have hsingle : ∑ b ∈ n.divisors, (ArithmeticFunction.vonMangoldt b : ℝ) *
          ∑ d ∈ (n / b).divisors, (ArithmeticFunction.moebius d : ℝ) =
        (ArithmeticFunction.vonMangoldt n : ℝ) * ∑ d ∈ (n / n).divisors, (ArithmeticFunction.moebius d : ℝ) := by
      refine Finset.sum_eq_single n ?_ (fun h => absurd (Nat.mem_divisors.mpr ⟨dvd_refl n, hn0⟩) h)
      intro b hb hne
      rw [sum_moebius_divisors_real]
      have hnb_ne1 : n / b ≠ 1 := by
        intro h1
        have hbn : b ∣ n := (Nat.mem_divisors.mp hb).1
        have : n = b := by
          calc n = b * (n / b) := (Nat.mul_div_cancel' hbn).symm
            _ = b * 1 := by rw [h1]
            _ = b := mul_one b
        exact hne this.symm
      simp [hnb_ne1]
    rw [hsingle, Nat.div_self (by omega), sum_moebius_divisors_real]; simp
  let A := T.filter (fun p => p.1 ≤ U)
  let B := T.filter (fun p => p.2 ≤ U)
  let AB := T.filter (fun p => p.1 ≤ U ∧ p.2 ≤ U)
  let C := T.filter (fun p => U < p.1 ∧ U < p.2)
  have hpart : ∑ p ∈ T, f p = (∑ p ∈ A, f p) + (∑ p ∈ B, f p) - (∑ p ∈ AB, f p) + (∑ p ∈ C, f p) := by
    have hA : ∑ p ∈ A, f p = ∑ p ∈ T, if p.1 ≤ U then f p else 0 := Finset.sum_filter _ _
    have hB : ∑ p ∈ B, f p = ∑ p ∈ T, if p.2 ≤ U then f p else 0 := Finset.sum_filter _ _
    have hAB : ∑ p ∈ AB, f p = ∑ p ∈ T, if p.1 ≤ U ∧ p.2 ≤ U then f p else 0 := Finset.sum_filter _ _
    have hC : ∑ p ∈ C, f p = ∑ p ∈ T, if U < p.1 ∧ U < p.2 then f p else 0 := Finset.sum_filter _ _
    rw [hA, hB, hAB, hC, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h1 : p.1 ≤ U <;> by_cases h2 : p.2 ≤ U
    · have hn1 : ¬ U < p.1 := by omega
      simp [h1, h2, hn1]
    · have hgt2 : U < p.2 := by omega
      have hn1 : ¬ U < p.1 := by omega
      simp [h1, h2, hn1]
    · have hgt1 : U < p.1 := by omega
      have hn2 : ¬ U < p.2 := by omega
      simp [h1, h2, hn2]
    · have hgt1 : U < p.1 := by omega
      have hgt2 : U < p.2 := by omega
      simp [h1, h2, hgt1, hgt2]
  have hsum_A : ∑ p ∈ A, f p =
      (∑ d ∈ n.divisors.filter (· ≤ U), (ArithmeticFunction.moebius d : ℝ) * Real.log (n : ℝ)) -
      (∑ d ∈ n.divisors.filter (· ≤ U), (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) := by
    have hmaps : ∀ p ∈ A, p.1 ∈ n.divisors.filter (· ≤ U) := fun p hp =>
      Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1,
        (Finset.mem_filter.mp hp).2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    rcases Finset.mem_filter.mp hd with ⟨hdn, hdU⟩
    have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hdn).1
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hdn
    have hnd0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd0).ne'
    have hbij : ∑ p ∈ A.filter (fun p => p.1 = d), f p =
        (ArithmeticFunction.moebius d : ℝ) * ∑ b ∈ (n / d).divisors, (ArithmeticFunction.vonMangoldt b : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
      · intro p hp
        have hpA := (Finset.mem_filter.mp hp).1
        have hp1 : p.1 = d := (Finset.mem_filter.mp hp).2
        have hdvd : d * p.2 ∣ n := hp1 ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hpA).1).2
        exact Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hd_dvd).mpr hdvd, hnd0⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        exact Prod.ext (by rw [(Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2]) heq
      · intro b hb
        have hbd : b ∣ n / d := (Nat.mem_divisors.mp hb).1
        have hdbn : d * b ∣ n := (Nat.dvd_div_iff_mul_dvd hd_dvd).mp hbd
        have hbn : b ∣ n := dvd_trans (dvd_mul_left b d) hdbn
        refine ⟨(d, b), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hdn, Nat.mem_divisors.mpr ⟨hbn, hn0⟩⟩, hdbn⟩, hdU⟩,
          rfl⟩, rfl⟩
      · intro p hp; simp only [f, (Finset.mem_filter.mp hp).2]
    rw [hbij, ArithmeticFunction.vonMangoldt_sum]
    have hcast : ((n / d : ℕ) : ℝ) = (n : ℝ) / (d : ℝ) := Nat.cast_div hd_dvd (by exact_mod_cast hd0.ne')
    rw [hcast, Real.log_div (by exact_mod_cast hn0) (by exact_mod_cast hd0.ne')]; ring
  have hsum_B : ∑ p ∈ B, f p = 0 := by
    have hmaps : ∀ p ∈ B, p.2 ∈ n.divisors.filter (· ≤ U) := fun p hp =>
      Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2,
        (Finset.mem_filter.mp hp).2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_eq_zero fun b hb => ?_
    rcases Finset.mem_filter.mp hb with ⟨hbn, hbU⟩
    have hb_dvd : b ∣ n := (Nat.mem_divisors.mp hbn).1
    have hb0 : 0 < b := Nat.pos_of_mem_divisors hbn
    have hnb0 : n / b ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) hb_dvd) hb0).ne'
    have hbij : ∑ p ∈ B.filter (fun p => p.2 = b), f p =
        (ArithmeticFunction.vonMangoldt b : ℝ) * ∑ d ∈ (n / b).divisors, (ArithmeticFunction.moebius d : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp
        have hpB := (Finset.mem_filter.mp hp).1
        have hp2 : p.2 = b := (Finset.mem_filter.mp hp).2
        have hdvd : p.1 * b ∣ n := hp2 ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hpB).1).2
        exact Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hb_dvd).mpr (by rwa [mul_comm]), hnb0⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        exact Prod.ext heq (by rw [(Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2])
      · intro d hd
        have hdnb : d ∣ n / b := (Nat.mem_divisors.mp hd).1
        have hdbn : d * b ∣ n := by have h1 := (Nat.dvd_div_iff_mul_dvd hb_dvd).mp hdnb; rwa [mul_comm] at h1
        have hdn : d ∣ n := dvd_trans (dvd_mul_right d b) hdbn
        refine ⟨(d, b), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hdn, hn0⟩, hbn⟩, hdbn⟩, hbU⟩,
          rfl⟩, rfl⟩
      · intro p hp; simp only [f, (Finset.mem_filter.mp hp).2]; ring
    rw [hbij, sum_moebius_divisors_real]
    have hnb_ne1 : n / b ≠ 1 := by
      intro h1
      have : n = b := by
        calc n = b * (n / b) := (Nat.mul_div_cancel' hb_dvd).symm
          _ = b * 1 := by rw [h1]
          _ = b := mul_one b
      omega
    simp [hnb_ne1]
  have hsum_AB : ∑ p ∈ AB, f p =
      ∑ q ∈ n.divisors.filter (· ≤ U ^ 2),
        ∑ d ∈ q.divisors.filter (fun d => d ≤ U ∧ q / d ≤ U),
          (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.vonMangoldt (q / d) : ℝ) := by
    have hmaps : ∀ p ∈ AB, p.1 * p.2 ∈ n.divisors.filter (· ≤ U ^ 2) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpT, hp1U, hp2U⟩
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hpT).2, hn0⟩, ?_⟩
      calc p.1 * p.2 ≤ U * U := Nat.mul_le_mul hp1U hp2U
        _ = U ^ 2 := (sq U).symm
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun q hq => ?_
    rcases Finset.mem_filter.mp hq with ⟨hqn, _⟩
    have hq_dvd : q ∣ n := (Nat.mem_divisors.mp hqn).1
    have hq0 : q ≠ 0 := (Nat.pos_of_mem_divisors hqn).ne'
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpAB, hmul⟩
      rcases Finset.mem_filter.mp hpAB with ⟨hpT, hp1U, hp2U⟩
      have hp1pos : 0 < p.1 := Nat.pos_of_mem_divisors (Finset.mem_product.mp (Finset.mem_filter.mp hpT).1).1
      have hqd : q / p.1 = p.2 := by rw [← hmul, Nat.mul_div_cancel_left _ hp1pos]
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨p.2, hmul.symm⟩, hq0⟩, hp1U, hqd ▸ hp2U⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have hmul1 : p₁.1 * p₁.2 = q := (Finset.mem_filter.mp hp₁).2
      have hmul2 : p₂.1 * p₂.2 = q := (Finset.mem_filter.mp hp₂).2
      have hp1pos : 0 < p₁.1 := Nat.pos_of_mem_divisors
        (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1).1).1
      exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hp1pos (by rw [hmul1, ← hmul2, heq]))
    · intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdq, hdU, hqdU⟩
      have hd_dvd : d ∣ q := (Nat.mem_divisors.mp hdq).1
      have hmul : d * (q / d) = q := Nat.mul_div_cancel' hd_dvd
      have hdn : d ∣ n := dvd_trans hd_dvd hq_dvd
      have hqdn : q / d ∣ n := dvd_trans (Nat.div_dvd_of_dvd hd_dvd) hq_dvd
      refine ⟨(d, q / d), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hdn, hn0⟩, Nat.mem_divisors.mpr ⟨hqdn, hn0⟩⟩,
          hmul.symm ▸ hq_dvd⟩, hdU, hqdU⟩, hmul⟩, rfl⟩
    · intro p hp
      have hmul : p.1 * p.2 = q := (Finset.mem_filter.mp hp).2
      have hp1pos : 0 < p.1 := Nat.pos_of_mem_divisors
        (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1).1
      have hqd : q / p.1 = p.2 := by rw [← hmul, Nat.mul_div_cancel_left _ hp1pos]
      simp only [f, hqd]
  have hsum_C : ∑ p ∈ C, f p =
      ∑ m ∈ n.divisors.filter (fun m => U < m ∧ U < n / m),
        (ArithmeticFunction.moebius m : ℝ) *
          ∑ b ∈ (n / m).divisors.filter (U < ·), (ArithmeticFunction.vonMangoldt b : ℝ) := by
    have hmaps : ∀ p ∈ C, p.1 ∈ n.divisors.filter (fun m => U < m ∧ U < n / m) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpT, hp1gt, hp2gt⟩
      have hp1m : p.1 ∈ n.divisors := (Finset.mem_product.mp (Finset.mem_filter.mp hpT).1).1
      have hp1dvd : p.1 ∣ n := (Nat.mem_divisors.mp hp1m).1
      have hp2dvd : p.2 ∣ n / p.1 := (Nat.dvd_div_iff_mul_dvd hp1dvd).mpr (Finset.mem_filter.mp hpT).2
      have hnmpos : 0 < n / p.1 := Nat.div_pos (Nat.le_of_dvd (by omega) hp1dvd) (by omega)
      have hp2le : p.2 ≤ n / p.1 := Nat.le_of_dvd hnmpos hp2dvd
      exact Finset.mem_filter.mpr ⟨hp1m, hp1gt, lt_of_lt_of_le hp2gt hp2le⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun m hm => ?_
    rcases Finset.mem_filter.mp hm with ⟨hmn, hmU, hnmU⟩
    have hm_dvd : m ∣ n := (Nat.mem_divisors.mp hmn).1
    have hnm0 : n / m ≠ 0 := by omega
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpC, hp1m⟩
      rcases Finset.mem_filter.mp hpC with ⟨hpT, _, hp2U⟩
      have hdvd : m * p.2 ∣ n := hp1m ▸ (Finset.mem_filter.mp hpT).2
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hm_dvd).mpr hdvd, hnm0⟩, hp2U⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      exact Prod.ext (by rw [(Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2]) heq
    · intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hbnm, hbU⟩
      have hmbn : m * b ∣ n := (Nat.dvd_div_iff_mul_dvd hm_dvd).mp (Nat.mem_divisors.mp hbnm).1
      have hbn : b ∣ n := dvd_trans (dvd_mul_left b m) hmbn
      refine ⟨(m, b), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hmn, Nat.mem_divisors.mpr ⟨hbn, hn0⟩⟩, hmbn⟩, hmU, hbU⟩, rfl⟩, rfl⟩
    · intro p hp; simp only [f, (Finset.mem_filter.mp hp).2]
  rw [← hsum_T, hpart, hsum_A, hsum_B, hsum_AB, hsum_C]
  ring

set_option maxHeartbeats 4000000 in
lemma short_interval_tauK_bound (k H Y₀ : ℕ) (hk : 1 ≤ k) (hH : 4 ≤ H) (hY₀ : Y₀ < H) :
    ∑ p ∈ (Finset.Ioo 1 (Y₀ + 1)).filter Nat.Prime, (tauK k (H - p) : ℝ) ≤
      Real.sqrt (Y₀ : ℝ) * Real.sqrt (H : ℝ) * (Real.log (H : ℝ) + 1) ^ (k ^ 2) := by
  set L := Real.log (H : ℝ)
  have hL1 : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hsub : (Finset.Ioo 1 (Y₀ + 1)).filter Nat.Prime ⊆ Finset.Ioo 0 (Y₀ + 1) := by
    intro p hp
    rcases Finset.mem_Ioo.mp (Finset.mem_filter.mp hp).1 with ⟨h1, h2⟩
    exact Finset.mem_Ioo.mpr ⟨by omega, h2⟩
  have hle1 : ∑ p ∈ (Finset.Ioo 1 (Y₀ + 1)).filter Nat.Prime, (tauK k (H - p) : ℝ) ≤
      ∑ n ∈ Finset.Ioo 0 (Y₀ + 1), (tauK k (H - n) : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ioo 0 (Y₀ + 1)) (fun _ => (1 : ℝ))
    (fun n => (tauK k (H - n) : ℝ))
  have hF1 : ∑ _n ∈ Finset.Ioo 0 (Y₀ + 1), (1 : ℝ) ^ 2 = (Y₀ : ℝ) := by
    simp [Nat.card_Ioo]
  have hF2 : ∑ n ∈ Finset.Ioo 0 (Y₀ + 1), (tauK k (H - n) : ℝ) ^ 2 ≤ (H : ℝ) * (L + 1) ^ (k ^ 2) := by
    have himg : (Finset.Ioo 0 (Y₀ + 1)).image (fun n => H - n) ⊆ Finset.Icc 1 H := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨n, hn, rfl⟩
      rcases Finset.mem_Ioo.mp hn with ⟨hn0, hnY⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hinj : Set.InjOn (fun n => H - n) ((Finset.Ioo 0 (Y₀ + 1)) : Set ℕ) := by
      intro a ha b hb hab
      have haH : a ≤ H := by have := (Finset.mem_Ioo.mp ha).2; omega
      have hbH : b ≤ H := by have := (Finset.mem_Ioo.mp hb).2; omega
      dsimp only at hab; omega
    have htau := sum_tauK_sq_le k H hk
    rw [max_eq_left (by exact_mod_cast (by omega : 1 ≤ H) : (1 : ℝ) ≤ (H : ℝ))] at htau
    calc ∑ n ∈ Finset.Ioo 0 (Y₀ + 1), (tauK k (H - n) : ℝ) ^ 2
        = ∑ u ∈ (Finset.Ioo 0 (Y₀ + 1)).image (fun n => H - n), (tauK k u : ℝ) ^ 2 :=
          (Finset.sum_image (f := fun u : ℕ => (tauK k u : ℝ) ^ 2) (g := fun n => H - n)
            (fun a ha b hb hab => hinj ha hb hab)).symm
      _ ≤ ∑ u ∈ Finset.Icc 1 H, (tauK k u : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => sq_nonneg _
      _ ≤ (H : ℝ) * (L + 1) ^ (k ^ 2 - 1) := htau
      _ ≤ (H : ℝ) * (L + 1) ^ (k ^ 2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)) (Nat.cast_nonneg _)
  have hsq : (∑ n ∈ Finset.Ioo 0 (Y₀ + 1), (tauK k (H - n) : ℝ)) ^ 2 ≤
      (Real.sqrt (Y₀ : ℝ) * Real.sqrt (H : ℝ) * (L + 1) ^ (k ^ 2)) ^ 2 := by
    have hpow_le : (L + 1) ^ (k ^ 2) ≤ ((L + 1) ^ (k ^ 2)) ^ 2 := by
      have : (1 : ℝ) ≤ (L + 1) ^ (k ^ 2) := one_le_pow₀ (by linarith)
      nlinarith
    have hCS' : (∑ n ∈ Finset.Ioo 0 (Y₀ + 1), (tauK k (H - n) : ℝ)) ^ 2 ≤
        (Y₀ : ℝ) * ∑ n ∈ Finset.Ioo 0 (Y₀ + 1), (tauK k (H - n) : ℝ) ^ 2 := by simpa [hF1] using hCS
    have hrhs : (Real.sqrt (Y₀ : ℝ) * Real.sqrt (H : ℝ) * (L + 1) ^ (k ^ 2)) ^ 2 =
        (Y₀ : ℝ) * ((H : ℝ) * ((L + 1) ^ (k ^ 2)) ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]; ring
    rw [hrhs]
    calc (∑ n ∈ Finset.Ioo 0 (Y₀ + 1), (tauK k (H - n) : ℝ)) ^ 2
        ≤ (Y₀ : ℝ) * ∑ n ∈ Finset.Ioo 0 (Y₀ + 1), (tauK k (H - n) : ℝ) ^ 2 := hCS'
      _ ≤ (Y₀ : ℝ) * ((H : ℝ) * (L + 1) ^ (k ^ 2)) := mul_le_mul_of_nonneg_left hF2 (Nat.cast_nonneg _)
      _ ≤ (Y₀ : ℝ) * ((H : ℝ) * ((L + 1) ^ (k ^ 2)) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  exact le_trans hle1 (le_of_sq_le_sq hsq (by positivity))

open Classical in
set_option maxHeartbeats 4000000 in
lemma prime_power_tail_bound (k H Y₀ : ℕ) (hH : 4 ≤ H) (hY₀ : 1 ≤ Y₀)
    {M_div : ℝ} (hM : 0 ≤ M_div)
    (htau_rpow : ∀ u : ℕ, 1 ≤ u → (tauK k u : ℝ) ≤ M_div * (u : ℝ) ^ ((1 : ℝ) / 4)) :
    ∑ n ∈ (Finset.Ioo Y₀ H).filter (fun n => ¬ n.Prime),
      (ArithmeticFunction.vonMangoldt n : ℝ) * (tauK k (H - n) : ℝ) ≤
      2 * M_div * (Real.log (H : ℝ)) ^ 2 * (H : ℝ) ^ ((3 : ℝ) / 4) := by
  classical
  set L := Real.log (H : ℝ)
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hL1 : (1 : ℝ) < L := one_lt_log_of_four_le hH
  let PP := (Finset.Ioo Y₀ H).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)
  have hrestrict : ∑ n ∈ (Finset.Ioo Y₀ H).filter (fun n => ¬ n.Prime),
        (ArithmeticFunction.vonMangoldt n : ℝ) * (tauK k (H - n) : ℝ) =
      ∑ n ∈ PP, (ArithmeticFunction.vonMangoldt n : ℝ) * (tauK k (H - n) : ℝ) := by
    symm
    refine Finset.sum_subset (fun n hn => ?_) fun n hn hnot => ?_
    · rcases Finset.mem_filter.mp hn with ⟨hnI, _, hnp⟩
      exact Finset.mem_filter.mpr ⟨hnI, hnp⟩
    · rcases Finset.mem_filter.mp hn with ⟨hnI, hnp⟩
      have hnotpp : ¬ IsPrimePow n := fun hpp => hnot (Finset.mem_filter.mpr ⟨hnI, hpp, hnp⟩)
      rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnotpp, zero_mul]
  have hPP_sub : PP ⊆ (Finset.Icc 2 (Nat.sqrt H) ×ˢ Finset.Icc 2 (Nat.log 2 H)).image (fun pa => pa.1 ^ pa.2) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hpp, hnp⟩
    rcases Finset.mem_Ioo.mp hnI with ⟨hnY, hnH⟩
    rw [isPrimePow_nat_iff] at hpp
    rcases hpp with ⟨p, a, hp, ha0, rfl⟩
    have ha2 : 2 ≤ a := by
      by_contra hlt
      have ha1 : a = 1 := by omega
      subst ha1; simp at hnp; exact hnp hp
    have hp_le : p ≤ Nat.sqrt H := by
      rw [Nat.le_sqrt]
      calc p * p = p ^ 2 := (sq p).symm
        _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha2
        _ ≤ H := hnH.le
    have ha_le : a ≤ Nat.log 2 H := by
      have h2a : 2 ^ a < 2 ^ (Nat.log 2 H + 1) := by
        calc 2 ^ a ≤ p ^ a := Nat.pow_le_pow_left hp.two_le a
          _ < H := hnH
          _ < 2 ^ (Nat.log 2 H + 1) := Nat.lt_pow_succ_log_self (by decide) H
      have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2a
      omega
    exact Finset.mem_image.mpr ⟨(p, a), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_le⟩, Finset.mem_Icc.mpr ⟨ha2, ha_le⟩⟩, rfl⟩
  have hPP_card : (PP.card : ℝ) ≤ Real.sqrt (H : ℝ) * (2 * L) := by
    have hcard_nat : PP.card ≤ Nat.sqrt H * Nat.log 2 H := by
      calc PP.card ≤ ((Finset.Icc 2 (Nat.sqrt H) ×ˢ Finset.Icc 2 (Nat.log 2 H)).image (fun pa => pa.1 ^ pa.2)).card :=
            Finset.card_le_card hPP_sub
        _ ≤ (Finset.Icc 2 (Nat.sqrt H) ×ˢ Finset.Icc 2 (Nat.log 2 H)).card := Finset.card_image_le
        _ = (Finset.Icc 2 (Nat.sqrt H)).card * (Finset.Icc 2 (Nat.log 2 H)).card := Finset.card_product _ _
        _ ≤ Nat.sqrt H * Nat.log 2 H := Nat.mul_le_mul (by rw [Nat.card_Icc]; omega) (by rw [Nat.card_Icc]; omega)
    have hsqrt_le : (Nat.sqrt H : ℝ) ≤ Real.sqrt (H : ℝ) := by
      have h1 : ((Nat.sqrt H : ℕ) : ℝ) ^ 2 ≤ (H : ℝ) := by
        rw [sq]; exact_mod_cast Nat.sqrt_le H
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at h2
    have hlog_le : (Nat.log 2 H : ℝ) ≤ 2 * L := by
      have hp : ((2 ^ Nat.log 2 H : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlog := Real.log_le_log (by positivity) hp
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
      have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hmul : (Nat.log 2 H : ℝ) * (0.69 : ℝ) ≤ (Nat.log 2 H : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2.le (Nat.cast_nonneg _)
      linarith
    calc (PP.card : ℝ) ≤ ((Nat.sqrt H * Nat.log 2 H : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      _ = (Nat.sqrt H : ℝ) * (Nat.log 2 H : ℝ) := by push_cast; rfl
      _ ≤ Real.sqrt (H : ℝ) * (2 * L) := mul_le_mul hsqrt_le hlog_le (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  rw [hrestrict]
  have hterm : ∀ n ∈ PP, (ArithmeticFunction.vonMangoldt n : ℝ) * (tauK k (H - n) : ℝ) ≤
      L * (M_div * (H : ℝ) ^ ((1 : ℝ) / 4)) := by
    intro n hn
    rcases Finset.mem_Ioo.mp (Finset.mem_filter.mp hn).1 with ⟨hnY, hnH⟩
    have hn0 : 0 < n := by omega
    have hlam : (ArithmeticFunction.vonMangoldt n : ℝ) ≤ L := by
      have h1 : (ArithmeticFunction.vonMangoldt n : ℝ) ≤ ∑ d ∈ n.divisors, (ArithmeticFunction.vonMangoldt d : ℝ) :=
        Finset.single_le_sum (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
          (Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩)
      rw [ArithmeticFunction.vonMangoldt_sum] at h1
      exact le_trans h1 (Real.log_le_log (by exact_mod_cast hn0) (by exact_mod_cast hnH.le))
    have htau : (tauK k (H - n) : ℝ) ≤ M_div * (H : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 := htau_rpow (H - n) (by omega)
      have h2 : ((H - n : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ (H : ℝ) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le H n) (by norm_num)
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hM)
    exact mul_le_mul hlam htau (Nat.cast_nonneg _) (by linarith)
  have hH34 : Real.sqrt (H : ℝ) * (H : ℝ) ^ ((1 : ℝ) / 4) = (H : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hHpos]; norm_num
  calc ∑ n ∈ PP, (ArithmeticFunction.vonMangoldt n : ℝ) * (tauK k (H - n) : ℝ)
      ≤ ∑ _n ∈ PP, (L * (M_div * (H : ℝ) ^ ((1 : ℝ) / 4))) := Finset.sum_le_sum hterm
    _ = (PP.card : ℝ) * (L * (M_div * (H : ℝ) ^ ((1 : ℝ) / 4))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.sqrt (H : ℝ) * (2 * L)) * (L * (M_div * (H : ℝ) ^ ((1 : ℝ) / 4))) :=
        mul_le_mul_of_nonneg_right hPP_card (by positivity)
    _ = 2 * M_div * L ^ 2 * (Real.sqrt (H : ℝ) * (H : ℝ) ^ ((1 : ℝ) / 4)) := by ring
    _ = 2 * M_div * L ^ 2 * (H : ℝ) ^ ((3 : ℝ) / 4) := by rw [hH34]

open Classical in
set_option maxHeartbeats 4000000 in
lemma vaughan_typeI_strip_bound {H X W Q : ℕ} {ε z C_I A : ℝ}
    (hH : 4 ≤ H) (hXH : X ≤ H) (hW2H : W ^ 2 + 1 ≤ H) (hQW4 : Q ≤ W ^ 4) (hCI : 0 ≤ C_I)
    (J : Finset ℕ) (g : ℕ → ℝ)
    (a : ℕ → ℝ) (ha_bd : ∀ q ∈ Finset.Icc 1 Q, |a q| ≤ Real.log (H : ℝ))
    (hTypeI : ∀ X' : ℕ, X' ≤ H → ∀ a' : ℕ → ℝ, (∀ q ∈ Finset.Icc 1 (W ^ 4), |a' q| ≤ Real.log (H : ℝ)) →
      |∑ q ∈ Finset.Icc 1 (W ^ 4), a' q *
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X' ∧
          (h = 1 ∨ z < (h.minFac : ℝ)) ∧ patBlock ε H J (H - q * h)),
          g (H - q * h)| ≤ C_I * (H : ℝ) / (Real.log (H : ℝ)) ^ A) :
    |∑ n ∈ (Finset.Ioo (W ^ 2) X).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε H J (H - n)),
      (∑ d ∈ n.divisors.filter (· ≤ Q), a d) * g (H - n)| ≤
      2 * C_I * (H : ℝ) / (Real.log (H : ℝ)) ^ A := by
  classical
  set L := Real.log (H : ℝ)
  have hLpos : 0 < L := lt_trans zero_lt_one (one_lt_log_of_four_le hH)
  by_cases hle : X ≤ W ^ 2
  · have hemp : Finset.Ioo (W ^ 2) X = ∅ := Finset.Ioo_eq_empty (by omega)
    rw [hemp, Finset.filter_empty, Finset.sum_empty, abs_zero]
    positivity
  · have hW2X : W ^ 2 + 1 ≤ X := by omega
    let a' : ℕ → ℝ := fun q => if q ≤ Q ∧ (q = 1 ∨ z < (q.minFac : ℝ)) then a q else 0
    have ha'_bd : ∀ q ∈ Finset.Icc 1 (W ^ 4), |a' q| ≤ L := by
      intro q hq
      simp only [a']
      split_ifs with hc
      · exact ha_bd q (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq).1, hc.1⟩)
      · rw [abs_zero]; exact hLpos.le
    have hprefix : ∀ Y : ℕ, Y ≤ H →
        ∑ n ∈ (Finset.Ioo 0 Y).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε H J (H - n)),
          (∑ d ∈ n.divisors.filter (· ≤ Q), a d) * g (H - n) =
        ∑ q ∈ Finset.Icc 1 (W ^ 4), a' q *
          ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < Y ∧
            (h = 1 ∨ z < (h.minFac : ℝ)) ∧ patBlock ε H J (H - q * h)),
            g (H - q * h) := by
      intro Y hYH
      let Pairs := (Finset.Icc 1 (W ^ 4) ×ˢ Finset.Ioo 0 H).filter (fun p =>
        (p.1 ≤ Q ∧ (p.1 = 1 ∨ z < (p.1.minFac : ℝ))) ∧
        (p.1 * p.2 < Y ∧ (p.2 = 1 ∨ z < (p.2.minFac : ℝ)) ∧ patBlock ε H J (H - p.1 * p.2)))
      have hRHS : ∑ q ∈ Finset.Icc 1 (W ^ 4), a' q *
            ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < Y ∧
              (h = 1 ∨ z < (h.minFac : ℝ)) ∧ patBlock ε H J (H - q * h)),
              g (H - q * h) =
          ∑ p ∈ Pairs, a p.1 * g (H - p.1 * p.2) := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [a']
        split_ifs with hc
        · rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun h _ => by simp only [hc, true_and]
        · rw [zero_mul]; symm
          exact Finset.sum_eq_zero fun h _ => by simp only [hc, false_and, ↓reduceIte]
      rw [hRHS]
      have hmaps : ∀ p ∈ Pairs, p.1 * p.2 ∈
          (Finset.Ioo 0 Y).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε H J (H - n)) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpP, ⟨_, hp1R⟩, hmulY, hp2R, hpat⟩
        rcases Finset.mem_product.mp hpP with ⟨hq, hh⟩
        have hq1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hq).1
        have hh1 : 1 ≤ p.2 := by have := (Finset.mem_Ioo.mp hh).1; omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨Nat.mul_pos (by omega) (by omega), hmulY⟩,
          isRough_mul (by omega) (by omega) hp1R hp2R, hpat⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun n hn => ?_
      rcases Finset.mem_filter.mp hn with ⟨hnI, hnR, hpat⟩
      rcases Finset.mem_Ioo.mp hnI with ⟨hn0, hnY⟩
      rw [Finset.sum_mul]
      symm
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpPairs, hmul⟩
        rcases Finset.mem_filter.mp hpPairs with ⟨_, ⟨hp1Q, _⟩, _⟩
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨p.2, hmul.symm⟩, by omega⟩, hp1Q⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have hmul1 : p₁.1 * p₁.2 = n := (Finset.mem_filter.mp hp₁).2
        have hmul2 : p₂.1 * p₂.2 = n := (Finset.mem_filter.mp hp₂).2
        have hp1pos : 0 < p₁.1 := (Finset.mem_Icc.mp
          (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1).1).1
        exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hp1pos (by rw [hmul1, ← hmul2, heq]))
      · intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hdn, hdQ⟩
        have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hdn).1
        have hdpos : 0 < d := Nat.pos_of_mem_divisors hdn
        have hndpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn0 hd_dvd) hdpos
        have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
        have hndH : n / d < H := lt_of_le_of_lt (Nat.div_le_self n d) (lt_of_lt_of_le hnY hYH)
        have hdR : d = 1 ∨ z < (d.minFac : ℝ) := isRough_of_dvd hd_dvd hnR
        have hndR : n / d = 1 ∨ z < ((n / d).minFac : ℝ) := isRough_of_dvd (Nat.div_dvd_of_dvd hd_dvd) hnR
        refine ⟨(d, n / d), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hdpos, le_trans hdQ hQW4⟩, Finset.mem_Ioo.mpr ⟨hndpos, hndH⟩⟩,
          ⟨hdQ, hdR⟩, hmul.symm ▸ hnY, hndR, hmul.symm ▸ hpat⟩, hmul⟩, rfl⟩
      · intro p hp; rw [(Finset.mem_filter.mp hp).2]
    have hsplit :
        ∑ n ∈ (Finset.Ioo (W ^ 2) X).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε H J (H - n)),
          (∑ d ∈ n.divisors.filter (· ≤ Q), a d) * g (H - n) =
        (∑ n ∈ (Finset.Ioo 0 X).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε H J (H - n)),
          (∑ d ∈ n.divisors.filter (· ≤ Q), a d) * g (H - n)) -
        (∑ n ∈ (Finset.Ioo 0 (W ^ 2 + 1)).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε H J (H - n)),
          (∑ d ∈ n.divisors.filter (· ≤ Q), a d) * g (H - n)) := by
      have hunion :
          (Finset.Ioo 0 X).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε H J (H - n)) =
          (Finset.Ioo 0 (W ^ 2 + 1)).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε H J (H - n)) ∪
          (Finset.Ioo (W ^ 2) X).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε H J (H - n)) := by
        ext n
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioo]
        constructor
        · rintro ⟨⟨h0, hX⟩, hP⟩
          by_cases hleW : n ≤ W ^ 2
          · exact Or.inl ⟨⟨h0, by omega⟩, hP⟩
          · exact Or.inr ⟨⟨by omega, hX⟩, hP⟩
        · rintro (⟨⟨h0, hW⟩, hP⟩ | ⟨⟨hW, hX⟩, hP⟩)
          · exact ⟨⟨h0, by omega⟩, hP⟩
          · exact ⟨⟨by omega, hX⟩, hP⟩
      have hdisj : Disjoint
          ((Finset.Ioo 0 (W ^ 2 + 1)).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε H J (H - n)))
          ((Finset.Ioo (W ^ 2) X).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε H J (H - n))) := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        have ha1 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp h1).1).2
        have ha2 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp h2).1).1
        omega
      rw [hunion, Finset.sum_union hdisj]; ring
    rw [hsplit, hprefix X hXH, hprefix (W ^ 2 + 1) hW2H]
    have h1 := hTypeI X hXH a' ha'_bd
    have h2 := hTypeI (W ^ 2 + 1) hW2H a' ha'_bd
    have htri := abs_sub
      (∑ q ∈ Finset.Icc 1 (W ^ 4), a' q *
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧
          (h = 1 ∨ z < (h.minFac : ℝ)) ∧ patBlock ε H J (H - q * h)),
          g (H - q * h))
      (∑ q ∈ Finset.Icc 1 (W ^ 4), a' q *
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < W ^ 2 + 1 ∧
          (h = 1 ∨ z < (h.minFac : ℝ)) ∧ patBlock ε H J (H - q * h)),
          g (H - q * h))
    have hadd : C_I * (H : ℝ) / L ^ A + C_I * (H : ℝ) / L ^ A = 2 * C_I * (H : ℝ) / L ^ A := by ring
    linarith

open Classical in
set_option maxHeartbeats 4000000 in
lemma vaughan_rough_pat_bound {k H X W : ℕ} {ε z C_I C_II : ℝ}
    (hH : 4 ≤ H) (hXH : X ≤ H) (hW1 : 1 ≤ W) (hW4H : W ^ 4 < H)
    (hCI : 0 ≤ C_I) (hCII : 0 ≤ C_II)
    (J : Finset ℕ) (g : ℕ → ℝ)
    (hTypeI : ∀ X' : ℕ, X' ≤ H → ∀ a' : ℕ → ℝ, (∀ q ∈ Finset.Icc 1 (W ^ 4), |a' q| ≤ Real.log (H : ℝ)) →
      |∑ q ∈ Finset.Icc 1 (W ^ 4), a' q *
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X' ∧
          (h = 1 ∨ z < (h.minFac : ℝ)) ∧ patBlock ε H J (H - q * h)),
          g (H - q * h)| ≤ C_I * (H : ℝ) / (Real.log (H : ℝ)) ^ (14 + (k : ℝ)))
    (hTypeII : ∀ b : ℕ → ℝ, (∀ r, |b r| ≤ (Real.log (H : ℝ)) ^ (1 : ℝ)) →
      |∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
        ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ patBlock ε H J (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * g (H - m * r)| ≤
        C_II * (H : ℝ) / (Real.log (H : ℝ)) ^ (13 + (k : ℝ))) :
    |∑ n ∈ (Finset.Ioo (W ^ 2) X).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε H J (H - n)),
      (ArithmeticFunction.vonMangoldt n : ℝ) * g (H - n)| ≤
      (8 * C_I + C_II) * (H : ℝ) / (Real.log (H : ℝ)) ^ (13 + (k : ℝ)) := by
  classical
  set L := Real.log (H : ℝ)
  have hL1 : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : 0 < L := by linarith
  have hW2_pos : 1 ≤ W ^ 2 := by nlinarith
  have hW2_le_W4 : W ^ 2 ≤ W ^ 4 := by
    have : W ^ 4 = W ^ 2 * W ^ 2 := by ring
    nlinarith
  have hW2H : W ^ 2 + 1 ≤ H := by omega
  by_cases hle : X ≤ W ^ 2
  · have hemp : Finset.Ioo (W ^ 2) X = ∅ := Finset.Ioo_eq_empty (by omega)
    rw [hemp, Finset.filter_empty, Finset.sum_empty, abs_zero]; positivity
  · have hW2ltX : W ^ 2 < X := by omega
    let S_n := (Finset.Ioo (W ^ 2) X).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε H J (H - n))
    have hsplit :
        ∑ n ∈ S_n, (ArithmeticFunction.vonMangoldt n : ℝ) * g (H - n) =
        (∑ n ∈ S_n, Real.log (n : ℝ) * ((∑ d ∈ n.divisors.filter (· ≤ W ^ 2), (ArithmeticFunction.moebius d : ℝ)) *
          g (H - n))) -
        (∑ n ∈ S_n, (∑ d ∈ n.divisors.filter (· ≤ W ^ 2), (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) *
          g (H - n)) -
        (∑ n ∈ S_n, (∑ q ∈ n.divisors.filter (· ≤ W ^ 4),
          ∑ d ∈ q.divisors.filter (fun d => d ≤ W ^ 2 ∧ q / d ≤ W ^ 2),
            (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.vonMangoldt (q / d) : ℝ)) *
          g (H - n)) +
        (∑ n ∈ S_n, (∑ m ∈ n.divisors.filter (fun m => W ^ 2 < m ∧ W ^ 2 < n / m),
          (ArithmeticFunction.moebius m : ℝ) *
            ∑ b ∈ (n / m).divisors.filter (W ^ 2 < ·), (ArithmeticFunction.vonMangoldt b : ℝ)) *
          g (H - n)) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn_gt : W ^ 2 < n := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hn).1).1
      rw [vaughan_vonMangoldt_identity (W ^ 2) n hW2_pos hn_gt,
        show (W ^ 2) ^ 2 = W ^ 4 by ring]
      have hpull : (∑ d ∈ n.divisors.filter (· ≤ W ^ 2), (ArithmeticFunction.moebius d : ℝ) * Real.log (n : ℝ)) =
          Real.log (n : ℝ) * ∑ d ∈ n.divisors.filter (· ≤ W ^ 2), (ArithmeticFunction.moebius d : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
      rw [hpull]; ring
    have hL14_13 : (H : ℝ) / L ^ (14 + (k : ℝ)) ≤ (H : ℝ) / L ^ (13 + (k : ℝ)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hLpos _)
        (Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith))
    -- Term 1: log n * Type I
    have hT1 : |∑ n ∈ S_n, Real.log (n : ℝ) *
          ((∑ d ∈ n.divisors.filter (· ≤ W ^ 2), (ArithmeticFunction.moebius d : ℝ)) * g (H - n))| ≤
        4 * C_I * (H : ℝ) / L ^ (13 + (k : ℝ)) := by
      let G : ℕ → ℝ := fun n =>
        if (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε H J (H - n) then
          (∑ d ∈ n.divisors.filter (· ≤ W ^ 2), (ArithmeticFunction.moebius d : ℝ)) * g (H - n)
        else 0
      have hrewrite : ∑ n ∈ S_n, Real.log (n : ℝ) *
            ((∑ d ∈ n.divisors.filter (· ≤ W ^ 2), (ArithmeticFunction.moebius d : ℝ)) * g (H - n)) =
          ∑ n ∈ Finset.Ioo (W ^ 2) X, Real.log (n : ℝ) * G n := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => by simp only [G]; split_ifs <;> ring
      rw [hrewrite]
      have hab := abel_summation_log_real (W ^ 2) X hW2_pos hW2ltX.le G (2 * C_I * (H : ℝ) / L ^ (14 + (k : ℝ)))
        (by positivity) (fun X' hX' => by
          have hX'H : X' ≤ H := le_trans (Finset.mem_Icc.mp hX').2 hXH
          have heq : ∑ n ∈ Finset.Ioo (W ^ 2) X', G n =
              ∑ n ∈ (Finset.Ioo (W ^ 2) X').filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε H J (H - n)),
                (∑ d ∈ n.divisors.filter (· ≤ W ^ 2), (ArithmeticFunction.moebius d : ℝ)) * g (H - n) := by
            rw [Finset.sum_filter]
          rw [heq]
          exact vaughan_typeI_strip_bound hH hX'H hW2H hW2_le_W4 hCI J g
            (fun d => (ArithmeticFunction.moebius d : ℝ))
            (fun d _ => le_trans (abs_moebius_real_le_one d) hL1.le) hTypeI)
      have hlogX : Real.log (X : ℝ) ≤ L :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < X)) (by exact_mod_cast hXH)
      have h1 : 2 * Real.log (X : ℝ) * (2 * C_I * (H : ℝ) / L ^ (14 + (k : ℝ))) ≤
          2 * L * (2 * C_I * (H : ℝ) / L ^ (14 + (k : ℝ))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : 2 * L * (2 * C_I * (H : ℝ) / L ^ (14 + (k : ℝ))) = 4 * C_I * (H : ℝ) / L ^ (13 + (k : ℝ)) := by
        have h14 : L ^ (14 + (k : ℝ)) = L * L ^ (13 + (k : ℝ)) := by
          have : (14 + (k : ℝ)) = 1 + (13 + (k : ℝ)) := by ring
          rw [this, Real.rpow_add hLpos, Real.rpow_one]
        rw [h14]
        have hLne : L ≠ 0 := hLpos.ne'
        have h13ne : L ^ (13 + (k : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
        field_simp [hLne, h13ne]; ring
      exact le_trans hab (h1.trans_eq h2)
    -- Term 2: μ(d) log d
    have hT2 : |∑ n ∈ S_n, (∑ d ∈ n.divisors.filter (· ≤ W ^ 2), (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) *
          g (H - n)| ≤ 2 * C_I * (H : ℝ) / L ^ (13 + (k : ℝ)) := by
      have hbd := vaughan_typeI_strip_bound (Q := W ^ 2) (A := 14 + (k : ℝ)) hH hXH hW2H hW2_le_W4 hCI J g
        (fun d => (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) (fun d hd => by
          rcases Finset.mem_Icc.mp hd with ⟨hd1, hdW2⟩
          rw [abs_mul, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hd1))]
          have hlogd : Real.log (d : ℝ) ≤ L :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < d)) (by exact_mod_cast (by omega : d ≤ H))
          exact (mul_le_mul (abs_moebius_real_le_one d) hlogd (Real.log_nonneg (by exact_mod_cast hd1)) zero_le_one).trans_eq (one_mul _))
        hTypeI
      exact le_trans hbd (by
        have h1 : 2 * C_I * (H : ℝ) / L ^ (14 + (k : ℝ)) = (2 * C_I) * ((H : ℝ) / L ^ (14 + (k : ℝ))) := by ring
        have h2 : 2 * C_I * (H : ℝ) / L ^ (13 + (k : ℝ)) = (2 * C_I) * ((H : ℝ) / L ^ (13 + (k : ℝ))) := by ring
        rw [h1, h2]; exact mul_le_mul_of_nonneg_left hL14_13 (by positivity))
    -- Term 3: q ≤ W^4
    have hT3 : |∑ n ∈ S_n, (∑ q ∈ n.divisors.filter (· ≤ W ^ 4),
          ∑ d ∈ q.divisors.filter (fun d => d ≤ W ^ 2 ∧ q / d ≤ W ^ 2),
            (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.vonMangoldt (q / d) : ℝ)) *
          g (H - n)| ≤ 2 * C_I * (H : ℝ) / L ^ (13 + (k : ℝ)) := by
      have hbd := vaughan_typeI_strip_bound (Q := W ^ 4) (A := 14 + (k : ℝ)) hH hXH hW2H le_rfl hCI J g
        (fun q => ∑ d ∈ q.divisors.filter (fun d => d ≤ W ^ 2 ∧ q / d ≤ W ^ 2),
          (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.vonMangoldt (q / d) : ℝ))
        (fun q hq => by
          rcases Finset.mem_Icc.mp hq with ⟨hq1, hqW4⟩
          have hlogq : Real.log (q : ℝ) ≤ L :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < q)) (by exact_mod_cast (by omega : q ≤ H))
          calc |∑ d ∈ q.divisors.filter (fun d => d ≤ W ^ 2 ∧ q / d ≤ W ^ 2),
                (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.vonMangoldt (q / d) : ℝ)|
              ≤ ∑ d ∈ q.divisors.filter (fun d => d ≤ W ^ 2 ∧ q / d ≤ W ^ 2),
                  |(ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.vonMangoldt (q / d) : ℝ)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ d ∈ q.divisors, (ArithmeticFunction.vonMangoldt (q / d) : ℝ) := by
                refine le_trans (Finset.sum_le_sum fun d _ => ?_)
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
                rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
                exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (abs_moebius_real_le_one d)
            _ = ∑ b ∈ q.divisors, (ArithmeticFunction.vonMangoldt b : ℝ) := by
                refine Finset.sum_bij (fun d _ => q / d) ?_ ?_ ?_ (fun _ _ => rfl)
                · intro d hd; exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, by omega⟩
                · intro d₁ hd₁ d₂ hd₂ heq
                  have h1 := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd₁).1
                  have h2 := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd₂).1
                  have hqdp : 0 < q / d₁ := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd₁).1)
                    (Nat.pos_of_mem_divisors hd₁)
                  have hmul : d₁ * (q / d₁) = d₂ * (q / d₁) := by
                    calc d₁ * (q / d₁) = q := h1
                      _ = d₂ * (q / d₂) := h2.symm
                      _ = d₂ * (q / d₁) := by rw [heq]
                  exact Nat.eq_of_mul_eq_mul_right hqdp hmul
                · intro b hb
                  refine ⟨q / b, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hb).1, by omega⟩, ?_⟩
                  exact Nat.div_div_self (Nat.mem_divisors.mp hb).1 (by omega)
            _ = Real.log (q : ℝ) := ArithmeticFunction.vonMangoldt_sum
            _ ≤ L := hlogq)
        hTypeI
      exact le_trans hbd (by
        have h1 : 2 * C_I * (H : ℝ) / L ^ (14 + (k : ℝ)) = (2 * C_I) * ((H : ℝ) / L ^ (14 + (k : ℝ))) := by ring
        have h2 : 2 * C_I * (H : ℝ) / L ^ (13 + (k : ℝ)) = (2 * C_I) * ((H : ℝ) / L ^ (13 + (k : ℝ))) := by ring
        rw [h1, h2]; exact mul_le_mul_of_nonneg_left hL14_13 (by positivity))
    -- Term 4: Type II
    have hT4 : |∑ n ∈ S_n, (∑ m ∈ n.divisors.filter (fun m => W ^ 2 < m ∧ W ^ 2 < n / m),
          (ArithmeticFunction.moebius m : ℝ) *
            ∑ b ∈ (n / m).divisors.filter (W ^ 2 < ·), (ArithmeticFunction.vonMangoldt b : ℝ)) *
          g (H - n)| ≤ C_II * (H : ℝ) / L ^ (13 + (k : ℝ)) := by
      let b_fun : ℕ → ℝ := fun r =>
        if r < H ∧ (r = 1 ∨ z < (r.minFac : ℝ)) then
          ∑ d ∈ r.divisors.filter (W ^ 2 < ·), (ArithmeticFunction.vonMangoldt d : ℝ)
        else 0
      have hb_bd : ∀ r, |b_fun r| ≤ L ^ (1 : ℝ) := by
        intro r
        rw [Real.rpow_one]
        simp only [b_fun]
        split_ifs with hc
        · by_cases hr0 : r = 0
          · subst hr0; simp [hLpos.le]
          · rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)]
            calc ∑ d ∈ r.divisors.filter (W ^ 2 < ·), (ArithmeticFunction.vonMangoldt d : ℝ)
                ≤ ∑ d ∈ r.divisors, (ArithmeticFunction.vonMangoldt d : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
              _ = Real.log (r : ℝ) := ArithmeticFunction.vonMangoldt_sum
              _ ≤ L := Real.log_le_log (by exact_mod_cast (by omega : 0 < r)) (by exact_mod_cast hc.1.le)
        · rw [abs_zero]; exact hLpos.le
      have heq_II :
          ∑ n ∈ S_n, (∑ m ∈ n.divisors.filter (fun m => W ^ 2 < m ∧ W ^ 2 < n / m),
            (ArithmeticFunction.moebius m : ℝ) *
              ∑ b ∈ (n / m).divisors.filter (W ^ 2 < ·), (ArithmeticFunction.vonMangoldt b : ℝ)) *
            g (H - n) =
          ∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
            ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ patBlock ε H J (H - m * r)),
              (ArithmeticFunction.moebius m : ℝ) * b_fun r * g (H - m * r) := by
        let Pairs := ((Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)) ×ˢ
            (Finset.Ioo (W ^ 2) H).filter (fun r => r = 1 ∨ z < (r.minFac : ℝ))).filter
            (fun p => p.1 * p.2 < X ∧ patBlock ε H J (H - p.1 * p.2))
        have hRHS :
            ∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
              ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ patBlock ε H J (H - m * r)),
                (ArithmeticFunction.moebius m : ℝ) * b_fun r * g (H - m * r) =
            ∑ p ∈ Pairs, (ArithmeticFunction.moebius p.1 : ℝ) *
              (∑ d ∈ p.2.divisors.filter (W ^ 2 < ·), (ArithmeticFunction.vonMangoldt d : ℝ)) *
              g (H - p.1 * p.2) := by
          conv_rhs => rw [Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_filter]
          conv_rhs => rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrH : r < H := (Finset.mem_Ioo.mp hr).2
          simp only [b_fun, hrH, true_and]
          by_cases h1 : r = 1 ∨ z < (r.minFac : ℝ) <;> by_cases h2 : m * r < X ∧ patBlock ε H J (H - m * r) <;>
            simp [h1, h2]
        rw [hRHS]
        have hmaps : ∀ p ∈ Pairs, p.1 * p.2 ∈ S_n := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpP, hmulX, hpat⟩
          rcases Finset.mem_product.mp hpP with ⟨hm, hr⟩
          rcases Finset.mem_filter.mp hm with ⟨hmI, hmR⟩
          rcases Finset.mem_filter.mp hr with ⟨hrI, hrR⟩
          have hmgt := (Finset.mem_Ioo.mp hmI).1
          have hrgt := (Finset.mem_Ioo.mp hrI).1
          have hmul_gt : W ^ 2 < p.1 * p.2 := by nlinarith
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hmul_gt, hmulX⟩,
            isRough_mul (by omega) (by omega) hmR hrR, hpat⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_congr rfl fun n hn => ?_
        rcases Finset.mem_filter.mp hn with ⟨hnI, hnR, hpat⟩
        rcases Finset.mem_Ioo.mp hnI with ⟨hnW2, hnX⟩
        rw [Finset.sum_mul]
        symm
        refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpPairs, hmul⟩
          rcases Finset.mem_product.mp (Finset.mem_filter.mp hpPairs).1 with ⟨hm, hr⟩
          have hmgt := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hm).1).1
          have hrgt := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hr).1).1
          have hnm : n / p.1 = p.2 := by rw [← hmul, Nat.mul_div_cancel_left _ (by omega)]
          exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨p.2, hmul.symm⟩, by omega⟩, hmgt, hnm ▸ hrgt⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          have hmul1 : p₁.1 * p₁.2 = n := (Finset.mem_filter.mp hp₁).2
          have hmul2 : p₂.1 * p₂.2 = n := (Finset.mem_filter.mp hp₂).2
          have hm1 : 0 < p₁.1 := by
            have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.mem_product.mp
              (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1).1).1).1; omega
          exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hm1 (by rw [hmul1, ← hmul2, heq]))
        · intro m hm
          rcases Finset.mem_filter.mp hm with ⟨hmn, hmgt, hnmgt⟩
          have hm_dvd : m ∣ n := (Nat.mem_divisors.mp hmn).1
          have hmul : m * (n / m) = n := Nat.mul_div_cancel' hm_dvd
          have hmH : m < H := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hm_dvd) (lt_of_lt_of_le hnX hXH)
          have hnmH : n / m < H := lt_of_le_of_lt (Nat.div_le_self n m) (lt_of_lt_of_le hnX hXH)
          have hmR : m = 1 ∨ z < (m.minFac : ℝ) := isRough_of_dvd hm_dvd hnR
          have hnmR : n / m = 1 ∨ z < ((n / m).minFac : ℝ) := isRough_of_dvd (Nat.div_dvd_of_dvd hm_dvd) hnR
          refine ⟨(m, n / m), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hmgt, hmH⟩, hmR⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hnmgt, hnmH⟩, hnmR⟩⟩,
            hmul.symm ▸ hnX, hmul.symm ▸ hpat⟩, hmul⟩, rfl⟩
        · intro p hp
          have hmul : p.1 * p.2 = n := (Finset.mem_filter.mp hp).2
          have hm1 : 0 < p.1 := by
            have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.mem_product.mp
              (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1).1).1; omega
          have hnm : n / p.1 = p.2 := by rw [← hmul, Nat.mul_div_cancel_left _ hm1]
          rw [hnm, hmul]
      rw [heq_II]
      exact hTypeII b_fun hb_bd
    rw [hsplit]
    have htri1 := abs_add_le
      ((∑ n ∈ S_n, Real.log (n : ℝ) * ((∑ d ∈ n.divisors.filter (· ≤ W ^ 2), (ArithmeticFunction.moebius d : ℝ)) *
          g (H - n))) -
       (∑ n ∈ S_n, (∑ d ∈ n.divisors.filter (· ≤ W ^ 2), (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) *
          g (H - n)) -
       (∑ n ∈ S_n, (∑ q ∈ n.divisors.filter (· ≤ W ^ 4),
          ∑ d ∈ q.divisors.filter (fun d => d ≤ W ^ 2 ∧ q / d ≤ W ^ 2),
            (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.vonMangoldt (q / d) : ℝ)) *
          g (H - n)))
      (∑ n ∈ S_n, (∑ m ∈ n.divisors.filter (fun m => W ^ 2 < m ∧ W ^ 2 < n / m),
        (ArithmeticFunction.moebius m : ℝ) *
          ∑ b ∈ (n / m).divisors.filter (W ^ 2 < ·), (ArithmeticFunction.vonMangoldt b : ℝ)) *
        g (H - n))
    have htri2 := abs_sub
      ((∑ n ∈ S_n, Real.log (n : ℝ) * ((∑ d ∈ n.divisors.filter (· ≤ W ^ 2), (ArithmeticFunction.moebius d : ℝ)) *
          g (H - n))) -
       (∑ n ∈ S_n, (∑ d ∈ n.divisors.filter (· ≤ W ^ 2), (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) *
          g (H - n)))
      (∑ n ∈ S_n, (∑ q ∈ n.divisors.filter (· ≤ W ^ 4),
        ∑ d ∈ q.divisors.filter (fun d => d ≤ W ^ 2 ∧ q / d ≤ W ^ 2),
          (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.vonMangoldt (q / d) : ℝ)) *
        g (H - n))
    have htri3 := abs_sub
      (∑ n ∈ S_n, Real.log (n : ℝ) * ((∑ d ∈ n.divisors.filter (· ≤ W ^ 2), (ArithmeticFunction.moebius d : ℝ)) *
        g (H - n)))
      (∑ n ∈ S_n, (∑ d ∈ n.divisors.filter (· ≤ W ^ 2), (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) *
        g (H - n))
    have hsum_eq : 4 * C_I * (H : ℝ) / L ^ (13 + (k : ℝ)) + 2 * C_I * (H : ℝ) / L ^ (13 + (k : ℝ)) +
        2 * C_I * (H : ℝ) / L ^ (13 + (k : ℝ)) + C_II * (H : ℝ) / L ^ (13 + (k : ℝ)) =
        (8 * C_I + C_II) * (H : ℝ) / L ^ (13 + (k : ℝ)) := by ring
    linarith

/- First estimate the sum weighted by the von Mangoldt function on the long interval.
Remove prime powers and then use summation by parts to undo the logarithmic weight. -/
open Classical in
set_option maxHeartbeats 4000000 in
lemma typical_titchmarsh_hi_bound {k K H Y₀ W : ℕ} {ε' M_div C_I C_II : ℝ}
    (hH4 : 4 ≤ H) (hε'0 : 0 < ε') (hε'1 : ε' < 1)
    (hM_div1 : 1 ≤ M_div) (hCI : 0 < C_I) (hCII : 0 < C_II)
    (hY0_ge16 : 16 ≤ Y₀) (hY0_lt_H : Y₀ + 1 < H)
    (hW_ge1 : 1 ≤ W) (hW4_lt_Y0 : W ^ 4 < Y₀) (hW2_lt_Y0 : W ^ 2 < Y₀)
    (hL1 : (1 : ℝ) ≤ Real.log (H : ℝ))
    (hL12 : (Real.log (H : ℝ)) ^ (12 + (k : ℝ)) ≤ (H : ℝ) ^ ((1 : ℝ) / 4))
    (hlogY0 : Real.log (H : ℝ) / 2 ≤ Real.log (Y₀ : ℝ))
    (hz_lt_Y0 : Real.exp ((Real.log (H : ℝ)) ^ ((3 : ℝ) / 4)) < (Y₀ : ℝ))
    (htau_rpow : ∀ u : ℕ, 1 ≤ u → (tauK k u : ℝ) ≤ M_div * (u : ℝ) ^ ((1 : ℝ) / 4))
    (g : ℕ → ℝ) (hg : ∀ u, |g u| ≤ (tauK k u : ℝ))
    (hI_H : ∀ X : ℕ, X ≤ H → ∀ J ∈ (Finset.range ⌊(1 / 2 - ε' / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊).powersetCard (3 * K),
      ∀ a : ℕ → ℝ, (∀ q ∈ Finset.Icc 1 (W ^ 4), |a q| ≤ Real.log (H : ℝ)) →
      |∑ q ∈ Finset.Icc 1 (W ^ 4), a q *
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < X ∧
          (h = 1 ∨ Real.exp ((Real.log (H : ℝ)) ^ ((3 : ℝ) / 4)) < (h.minFac : ℝ)) ∧ patBlock ε' H J (H - q * h)),
          g (H - q * h)| ≤ C_I * (H : ℝ) / (Real.log (H : ℝ)) ^ (14 + (k : ℝ)))
    (hII_H : ∀ X : ℕ, X ≤ H → ∀ J ∈ (Finset.range ⌊(1 / 2 - ε' / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊).powersetCard (3 * K),
      ∀ b : ℕ → ℝ, (∀ r, |b r| ≤ (Real.log (H : ℝ)) ^ (1 : ℝ)) →
      |∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ Real.exp ((Real.log (H : ℝ)) ^ ((3 : ℝ) / 4)) < (m.minFac : ℝ)),
        ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ patBlock ε' H J (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * g (H - m * r)| ≤
        C_II * (H : ℝ) / (Real.log (H : ℝ)) ^ (13 + (k : ℝ))) :
    |∑ p ∈ (Finset.Ioo Y₀ H).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)),
      g (H - p)| ≤
      (2 * M_div + 4 * (((3 * K).factorial : ℝ) + 1) * (8 * C_I + C_II)) *
        ((H : ℝ) / (Real.log (H : ℝ)) ^ (9 + (k : ℝ))) := by
  classical
  set L := Real.log (H : ℝ)
  set B := ⌊(1 / 2 - ε' / 4) * Real.log L / Real.log 2⌋₊
  set z := Real.exp (L ^ ((3 : ℝ) / 4))
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hLpos : 0 < L := by linarith
  let S_lam : ℝ :=
    ∑ n ∈ (Finset.Ioo Y₀ H).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ typBlock ε' K H (H - n)),
      (1 / Real.log (n : ℝ)) * (ArithmeticFunction.vonMangoldt n : ℝ) * g (H - n)
  have hPartB_diff :
      |(∑ p ∈ (Finset.Ioo Y₀ H).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)), g (H - p)) -
       S_lam| ≤ 2 * M_div * (H : ℝ) / L ^ (10 + (k : ℝ)) := by
    have hprime_eq :
        ∑ p ∈ (Finset.Ioo Y₀ H).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)), g (H - p) =
        ∑ p ∈ (Finset.Ioo Y₀ H).filter (fun p => p.Prime ∧ (p = 1 ∨ z < (p.minFac : ℝ)) ∧ typBlock ε' K H (H - p)),
          (1 / Real.log (p : ℝ)) * (ArithmeticFunction.vonMangoldt p : ℝ) * g (H - p) := by
      refine Finset.sum_congr ?_ fun p hp => ?_
      · ext p; simp only [Finset.mem_filter, Finset.mem_Ioo]
        refine ⟨fun ⟨⟨hpY, hpH⟩, hpr, htyp⟩ => ⟨⟨hpY, hpH⟩, hpr, Or.inr (by
            rw [Nat.Prime.minFac_eq hpr]
            exact lt_of_lt_of_le hz_lt_Y0 (by exact_mod_cast hpY.le)), htyp⟩,
          fun ⟨hI, hpr, _, htyp⟩ => ⟨hI, hpr, htyp⟩⟩
      · rcases Finset.mem_filter.mp hp with ⟨_, hpr, _⟩
        have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
        rw [ArithmeticFunction.vonMangoldt_apply_prime hpr, one_div_mul_cancel hlogp, one_mul]
    have hdiff :
        (∑ p ∈ (Finset.Ioo Y₀ H).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)), g (H - p)) - S_lam =
        -(∑ n ∈ (Finset.Ioo Y₀ H).filter (fun n => ¬ n.Prime ∧ (n = 1 ∨ z < (n.minFac : ℝ)) ∧ typBlock ε' K H (H - n)),
          (1 / Real.log (n : ℝ)) * (ArithmeticFunction.vonMangoldt n : ℝ) * g (H - n)) := by
      rw [hprime_eq]
      have hsp := Finset.sum_filter_add_sum_filter_not
        ((Finset.Ioo Y₀ H).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ typBlock ε' K H (H - n)))
        Nat.Prime
        (fun n => (1 / Real.log (n : ℝ)) * (ArithmeticFunction.vonMangoldt n : ℝ) * g (H - n))
      have h1 : ((Finset.Ioo Y₀ H).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ typBlock ε' K H (H - n))).filter Nat.Prime =
          (Finset.Ioo Y₀ H).filter (fun p => p.Prime ∧ (p = 1 ∨ z < (p.minFac : ℝ)) ∧ typBlock ε' K H (H - p)) := by
        ext n; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨hI, hR, hT⟩, hP⟩ => ⟨hI, hP, hR, hT⟩, fun ⟨hI, hP, hR, hT⟩ => ⟨⟨hI, hR, hT⟩, hP⟩⟩
      have h2 : ((Finset.Ioo Y₀ H).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ typBlock ε' K H (H - n))).filter (fun n => ¬ n.Prime) =
          (Finset.Ioo Y₀ H).filter (fun n => ¬ n.Prime ∧ (n = 1 ∨ z < (n.minFac : ℝ)) ∧ typBlock ε' K H (H - n)) := by
        ext n; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨hI, hR, hT⟩, hP⟩ => ⟨hI, hP, hR, hT⟩, fun ⟨hI, hP, hR, hT⟩ => ⟨⟨hI, hR, hT⟩, hP⟩⟩
      rw [h1, h2] at hsp
      dsimp only [S_lam]; linarith
    rw [hdiff, abs_neg]
    have hle_pp :
        |∑ n ∈ (Finset.Ioo Y₀ H).filter (fun n => ¬ n.Prime ∧ (n = 1 ∨ z < (n.minFac : ℝ)) ∧ typBlock ε' K H (H - n)),
          (1 / Real.log (n : ℝ)) * (ArithmeticFunction.vonMangoldt n : ℝ) * g (H - n)| ≤
        ∑ n ∈ (Finset.Ioo Y₀ H).filter (fun n => ¬ n.Prime),
          (ArithmeticFunction.vonMangoldt n : ℝ) * (tauK k (H - n) : ℝ) := by
      let E_np : Finset ℕ := (Finset.Ioo Y₀ H).filter
        (fun n => ¬ n.Prime ∧ (n = 1 ∨ z < (n.minFac : ℝ)) ∧ typBlock ε' K H (H - n))
      have hsub : E_np ⊆ (Finset.Ioo Y₀ H).filter (fun n => ¬ n.Prime) := fun n hn => by
        rcases Finset.mem_filter.mp hn with ⟨hI, hnp, _⟩; exact Finset.mem_filter.mpr ⟨hI, hnp⟩
      calc |∑ n ∈ E_np,
              (1 / Real.log (n : ℝ)) * (ArithmeticFunction.vonMangoldt n : ℝ) * g (H - n)|
          ≤ ∑ n ∈ E_np,
              |(1 / Real.log (n : ℝ)) * (ArithmeticFunction.vonMangoldt n : ℝ) * g (H - n)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ E_np, (ArithmeticFunction.vonMangoldt n : ℝ) * (tauK k (H - n) : ℝ) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnY : Y₀ < n := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hn).1).1
            have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
              linarith [one_lt_log_of_four_le (by omega : 4 ≤ n)]
            have hinv : 1 / Real.log (n : ℝ) ≤ 1 := div_le_one_of_le₀ hlog1 (by linarith)
            rw [abs_mul, abs_mul, abs_of_pos (div_pos one_pos (by linarith)),
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            have h12 : (1 / Real.log (n : ℝ)) * (ArithmeticFunction.vonMangoldt n : ℝ) ≤
                (ArithmeticFunction.vonMangoldt n : ℝ) :=
              mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg hinv
            exact mul_le_mul h12 (hg _) (abs_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
        _ ≤ ∑ n ∈ (Finset.Ioo Y₀ H).filter (fun n => ¬ n.Prime),
              (ArithmeticFunction.vonMangoldt n : ℝ) * (tauK k (H - n) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
              mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
    have hpp := prime_power_tail_bound k H Y₀ hH4 (by omega) (by linarith) htau_rpow
    have hkill : 2 * M_div * L ^ 2 * (H : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 * M_div * (H : ℝ) / L ^ (10 + (k : ℝ)) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hLpos _)]
      have h1 : L ^ 2 * L ^ (10 + (k : ℝ)) = L ^ (12 + (k : ℝ)) := by
        rw [← Real.rpow_natCast L 2, ← Real.rpow_add hLpos]; congr 1; ring
      have h2 : (H : ℝ) ^ ((3 : ℝ) / 4) * (H : ℝ) ^ ((1 : ℝ) / 4) = (H : ℝ) := by
        rw [← Real.rpow_add hHpos, show (3 : ℝ) / 4 + 1 / 4 = 1 by norm_num, Real.rpow_one]
      calc 2 * M_div * L ^ 2 * (H : ℝ) ^ ((3 : ℝ) / 4) * L ^ (10 + (k : ℝ))
          = 2 * M_div * ((H : ℝ) ^ ((3 : ℝ) / 4) * (L ^ 2 * L ^ (10 + (k : ℝ)))) := by ring
        _ = 2 * M_div * ((H : ℝ) ^ ((3 : ℝ) / 4) * L ^ (12 + (k : ℝ))) := by rw [h1]
        _ ≤ 2 * M_div * ((H : ℝ) ^ ((3 : ℝ) / 4) * (H : ℝ) ^ ((1 : ℝ) / 4)) := by gcongr
        _ = 2 * M_div * (H : ℝ) := by rw [h2]
    exact le_trans (le_trans hle_pp hpp) hkill
  have hPartC : |S_lam| ≤ 4 * (((3 * K).factorial : ℝ) + 1) * (8 * C_I + C_II) * (H : ℝ) / L ^ (13 + (k : ℝ)) := by
    have hS_decomp : S_lam = ∑ J ∈ (Finset.range B).powersetCard (3 * K),
        ∑ n ∈ Finset.Ioo Y₀ H, (1 / Real.log (n : ℝ)) *
          (if (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε' H J (H - n) then
            (ArithmeticFunction.vonMangoldt n : ℝ) * g (H - n) else 0) := by
      rw [Finset.sum_comm]
      simp only [S_lam, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hR : n = 1 ∨ z < (n.minFac : ℝ)
      · by_cases htyp : typBlock ε' K H (H - n)
        · simp only [hR, htyp, and_self, ↓reduceIte]
          obtain ⟨J₀, ⟨hJ₀mem, hJ₀pat⟩, hJ₀uniq⟩ := (typBlock_iff_exists_unique_patBlock ε' K H (H - n)).mp htyp
          symm
          rw [Finset.sum_eq_single J₀]
          · simp only [hJ₀pat, and_self, ↓reduceIte]; ring
          · intro J hJ hne
            have hnot : ¬ patBlock ε' H J (H - n) := fun hp => hne (hJ₀uniq J ⟨hJ, hp⟩)
            simp only [hnot, and_false, ↓reduceIte, mul_zero]
          · intro hnot; exact absurd hJ₀mem hnot
        · simp only [htyp, and_false, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun J hJ => ?_
          have hnot : ¬ patBlock ε' H J (H - n) := fun hp =>
            htyp ((typBlock_iff_exists_unique_patBlock ε' K H (H - n)).mpr ⟨J, ⟨hJ, hp⟩, fun J' hJ' => by
              have h1 := hp; have h2 := hJ'.2
              unfold patBlock at h1 h2; dsimp only at h1 h2
              rw [(Finset.mem_powersetCard.mp hJ).2] at h1
              rw [(Finset.mem_powersetCard.mp hJ'.1).2] at h2
              rw [← h2, h1]⟩)
          simp only [hnot, and_false, ↓reduceIte, mul_zero]
      · simp only [hR, false_and, ↓reduceIte]
        symm; exact Finset.sum_eq_zero fun J _ => by simp only [mul_zero]
    have hper_J : ∀ J ∈ (Finset.range B).powersetCard (3 * K),
        |∑ n ∈ Finset.Ioo Y₀ H, (1 / Real.log (n : ℝ)) *
          (if (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε' H J (H - n) then
            (ArithmeticFunction.vonMangoldt n : ℝ) * g (H - n) else 0)| ≤
        4 * (8 * C_I + C_II) * (H : ℝ) / L ^ (14 + (k : ℝ)) := by
      intro J hJ
      let F_J : ℕ → ℝ := fun n =>
        if (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε' H J (H - n) then
          (ArithmeticFunction.vonMangoldt n : ℝ) * g (H - n) else 0
      have hv_bound : ∀ X' : ℕ, X' ≤ H →
          |∑ n ∈ (Finset.Ioo (W ^ 2) X').filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε' H J (H - n)),
            (ArithmeticFunction.vonMangoldt n : ℝ) * g (H - n)| ≤
          (8 * C_I + C_II) * (H : ℝ) / L ^ (13 + (k : ℝ)) := fun X' hX'H =>
        vaughan_rough_pat_bound (k := k) hH4 hX'H hW_ge1 (by omega) hCI.le hCII.le J g
          (fun X'' hX'' a' ha' => hI_H X'' hX'' J hJ a' ha')
          (fun b hb => hII_H X' hX'H J hJ b hb)
      have hab := abel_summation_inv_log_real Y₀ H (by omega) (by omega) F_J
        (2 * (8 * C_I + C_II) * (H : ℝ) / L ^ (13 + (k : ℝ))) (by positivity) (fun X hX => by
          rcases Finset.mem_Icc.mp hX with ⟨hY0X, hXH⟩
          by_cases hXeq : X = Y₀
          · subst hXeq; simp only [Finset.Ioo_self, Finset.sum_empty, abs_zero]; positivity
          · have hY0ltX : Y₀ + 1 ≤ X := by omega
            have hsub : ∑ n ∈ Finset.Ioo Y₀ X, F_J n =
                (∑ n ∈ Finset.Ioo (W ^ 2) X, F_J n) - (∑ n ∈ Finset.Ioo (W ^ 2) (Y₀ + 1), F_J n) := by
              have hu : Finset.Ioo (W ^ 2) X = Finset.Ioo (W ^ 2) (Y₀ + 1) ∪ Finset.Ioo Y₀ X := by
                ext n; simp only [Finset.mem_union, Finset.mem_Ioo]; omega
              have hd : Disjoint (Finset.Ioo (W ^ 2) (Y₀ + 1)) (Finset.Ioo Y₀ X) := by
                rw [Finset.disjoint_left]; intro n h1 h2
                have a1 := (Finset.mem_Ioo.mp h1).2; have a2 := (Finset.mem_Ioo.mp h2).1; omega
              rw [hu, Finset.sum_union hd]; ring
            rw [hsub]
            have heq1 : ∑ n ∈ Finset.Ioo (W ^ 2) X, F_J n =
                ∑ n ∈ (Finset.Ioo (W ^ 2) X).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε' H J (H - n)),
                  (ArithmeticFunction.vonMangoldt n : ℝ) * g (H - n) := by rw [Finset.sum_filter]
            have heq2 : ∑ n ∈ Finset.Ioo (W ^ 2) (Y₀ + 1), F_J n =
                ∑ n ∈ (Finset.Ioo (W ^ 2) (Y₀ + 1)).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε' H J (H - n)),
                  (ArithmeticFunction.vonMangoldt n : ℝ) * g (H - n) := by rw [Finset.sum_filter]
            rw [heq1, heq2]
            have b1 := hv_bound X hXH
            have b2 := hv_bound (Y₀ + 1) (by omega)
            have htri := abs_sub
              (∑ n ∈ (Finset.Ioo (W ^ 2) X).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε' H J (H - n)),
                (ArithmeticFunction.vonMangoldt n : ℝ) * g (H - n))
              (∑ n ∈ (Finset.Ioo (W ^ 2) (Y₀ + 1)).filter (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε' H J (H - n)),
                (ArithmeticFunction.vonMangoldt n : ℝ) * g (H - n))
            have hadd : (8 * C_I + C_II) * (H : ℝ) / L ^ (13 + (k : ℝ)) + (8 * C_I + C_II) * (H : ℝ) / L ^ (13 + (k : ℝ)) =
                2 * (8 * C_I + C_II) * (H : ℝ) / L ^ (13 + (k : ℝ)) := by ring
            linarith)
      have hinv : 1 / Real.log (Y₀ : ℝ) ≤ 2 / L := by
        rw [div_le_div_iff₀ (by linarith) hLpos]; linarith
      have hmul : (2 / L) * (2 * (8 * C_I + C_II) * (H : ℝ) / L ^ (13 + (k : ℝ))) =
          4 * (8 * C_I + C_II) * (H : ℝ) / L ^ (14 + (k : ℝ)) := by
        have h14 : L ^ (14 + (k : ℝ)) = L * L ^ (13 + (k : ℝ)) := by
          have : (14 + (k : ℝ)) = 1 + (13 + (k : ℝ)) := by ring
          rw [this, Real.rpow_add hLpos, Real.rpow_one]
        rw [h14]; ring
      exact le_trans hab ((mul_le_mul_of_nonneg_right hinv (by positivity)).trans_eq hmul)
    have hcardJ := card_powersetCard_B_le (ε := ε') hH4 hε'0 hε'1 (3 * K)
    rw [hS_decomp]
    calc |∑ J ∈ (Finset.range B).powersetCard (3 * K),
            ∑ n ∈ Finset.Ioo Y₀ H, (1 / Real.log (n : ℝ)) *
              (if (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε' H J (H - n) then
                (ArithmeticFunction.vonMangoldt n : ℝ) * g (H - n) else 0)|
        ≤ ∑ J ∈ (Finset.range B).powersetCard (3 * K),
            |∑ n ∈ Finset.Ioo Y₀ H, (1 / Real.log (n : ℝ)) *
              (if (n = 1 ∨ z < (n.minFac : ℝ)) ∧ patBlock ε' H J (H - n) then
                (ArithmeticFunction.vonMangoldt n : ℝ) * g (H - n) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _J ∈ (Finset.range B).powersetCard (3 * K), (4 * (8 * C_I + C_II) * (H : ℝ) / L ^ (14 + (k : ℝ))) :=
          Finset.sum_le_sum hper_J
      _ = ((((Finset.range B).powersetCard (3 * K)).card : ℕ) : ℝ) * (4 * (8 * C_I + C_II) * (H : ℝ) / L ^ (14 + (k : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((((3 * K).factorial : ℝ) + 1) * L) * (4 * (8 * C_I + C_II) * (H : ℝ) / L ^ (14 + (k : ℝ))) :=
          mul_le_mul_of_nonneg_right hcardJ (by positivity)
      _ = 4 * (((3 * K).factorial : ℝ) + 1) * (8 * C_I + C_II) * (H : ℝ) / L ^ (13 + (k : ℝ)) := by
          have h14 : L ^ (14 + (k : ℝ)) = L * L ^ (13 + (k : ℝ)) := by
            have : (14 + (k : ℝ)) = 1 + (13 + (k : ℝ)) := by ring
            rw [this, Real.rpow_add hLpos, Real.rpow_one]
          rw [h14]
          have hLne : L ≠ 0 := hLpos.ne'
          have h13ne : L ^ (13 + (k : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
          field_simp [hLne, h13ne]
  have h10_9 : (H : ℝ) / L ^ (10 + (k : ℝ)) ≤ (H : ℝ) / L ^ (9 + (k : ℝ)) :=
    div_le_div_of_nonneg_left hHpos.le (Real.rpow_pos_of_pos hLpos _)
      (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
  have h13_9 : (H : ℝ) / L ^ (13 + (k : ℝ)) ≤ (H : ℝ) / L ^ (9 + (k : ℝ)) :=
    div_le_div_of_nonneg_left hHpos.le (Real.rpow_pos_of_pos hLpos _)
      (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
  have htri := abs_add_le
    ((∑ p ∈ (Finset.Ioo Y₀ H).filter (fun p => p.Prime ∧ typBlock ε' K H (H - p)), g (H - p)) - S_lam)
    S_lam
  rw [sub_add_cancel] at htri
  have hb1 : 2 * M_div * (H : ℝ) / L ^ (10 + (k : ℝ)) ≤ (2 * M_div) * ((H : ℝ) / L ^ (9 + (k : ℝ))) := by
    rw [show 2 * M_div * (H : ℝ) / L ^ (10 + (k : ℝ)) = (2 * M_div) * ((H : ℝ) / L ^ (10 + (k : ℝ))) by ring]
    exact mul_le_mul_of_nonneg_left h10_9 (by positivity)
  have hb2 : 4 * (((3 * K).factorial : ℝ) + 1) * (8 * C_I + C_II) * (H : ℝ) / L ^ (13 + (k : ℝ)) ≤
      (4 * (((3 * K).factorial : ℝ) + 1) * (8 * C_I + C_II)) * ((H : ℝ) / L ^ (9 + (k : ℝ))) := by
    rw [show 4 * (((3 * K).factorial : ℝ) + 1) * (8 * C_I + C_II) * (H : ℝ) / L ^ (13 + (k : ℝ)) =
      (4 * (((3 * K).factorial : ℝ) + 1) * (8 * C_I + C_II)) * ((H : ℝ) / L ^ (13 + (k : ℝ))) by ring]
    exact mul_le_mul_of_nonneg_left h13_9 (by positivity)
  linarith [htri, hPartB_diff, hPartC, hb1, hb2]

end ShiftedPrimeWindow
