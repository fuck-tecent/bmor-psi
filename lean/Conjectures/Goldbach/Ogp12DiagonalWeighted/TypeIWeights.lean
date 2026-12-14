import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIFullDisk
import Conjectures.Goldbach.Ogp12DiagonalWeighted.DivisorSum

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset ArithmeticFunction
noncomputable section

def diskTerm (a b U V d : ℕ) (z : ℕ × ℤ) : ℝ :=
  Real.log z.1 * divisorWeight U V (normSq a b z) d * modes a b d z

lemma leading_bound (V d : ℕ) : |leading V d| ≤ 1 := by
  rw [leading]; split
  · exact_mod_cast abs_moebius_le_one (n := d)
  · norm_num

lemma weight_bound {U V d n : ℕ} {L : ℝ} (hd : 1 ≤ d) (hdl : Real.log d ≤ L)
    (hn : 1 ≤ n) (hnl : Real.log n ≤ L) : |divisorWeight U V n d| ≤ 3 * L := by
  have he (k : ℕ) (hk : 1 ≤ k) (hl : Real.log k ≤ L) : |leading V d * Real.log k| ≤ L := by
    rw [abs_mul, abs_of_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hk))]
    exact (mul_le_of_le_one_left (Real.log_nonneg (Nat.one_le_cast.mpr hk))
      (leading_bound V d)).trans hl
  rw [divisorWeight, constantPart]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  exact (add_le_add (he n hn hnl) ((abs_add_le _ _).trans
    (add_le_add (he d hd hdl) ((shortCoeff_bound U V d).trans hdl)))).trans_eq (by ring)

def logStep (j : ℕ) : ℝ := Real.log (j + 1 : ℕ) - Real.log j

lemma logStep_nonneg {j : ℕ} (hj : 1 ≤ j) : 0 ≤ logStep j := sub_nonneg.mpr
  (Real.log_le_log (Nat.cast_pos.mpr hj) (Nat.cast_le.mpr (Nat.le_succ _)))

lemma weight_telescope (U V d : ℕ) {n N : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) :
    divisorWeight U V n d = divisorWeight U V N d -
      ∑ j ∈ Ico 1 N, if n ≤ j then leading V d * logStep j else 0 := by
  have he : (Ico 1 N).filter (fun j => n ≤ j) = Ico n N := by
    ext j; rw [mem_filter, mem_Ico, mem_Ico]; omega
  rw [← sum_filter, he, ← mul_sum, logStep_sum, divisorWeight, divisorWeight]; ring
where
  logStep_sum : ∑ j ∈ Ico n N, logStep j = Real.log N - Real.log n :=
    sum_Ico_sub (fun j => Real.log j) hnN

lemma disk_filter_pos {a b j N : ℕ} (ha : 0 < a) (hb : 0 < b) (hj : j ≤ N)
    (P : Finset ℕ) (q c : ℕ) :
    (fullDisk a b P N q c).filter (fun z => normSq a b z ≤ j) = fullDisk a b P j q c := by
  ext ⟨n, m⟩
  simp only [mem_filter, disk_mem ha hb]
  exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.2, h.1.2.2.2⟩,
    fun h => ⟨⟨h.1, h.2.1, h.2.2.1.trans hj, h.2.2.2⟩, h.2.2.1⟩⟩

lemma diskTerm_expand {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (U V d N q c : ℕ) (P : Finset ℕ) :
    (∑ z ∈ fullDisk a b P N q c, diskTerm a b U V d z) =
      divisorWeight U V N d * diskMode a b P N q c d -
      ∑ j ∈ Ico 1 N, leading V d * logStep j * diskMode a b P j q c d := by
  have he (z : ℕ × ℤ) (hz : z ∈ fullDisk a b P N q c) : diskTerm a b U V d z =
      divisorWeight U V N d * (Real.log z.1 * modes a b d z) - ∑ j ∈ Ico 1 N,
        if normSq a b z ≤ j then leading V d * logStep j * (Real.log z.1 * modes a b d z) else 0 := by
    have hn := normSq_mem ha (mem_filter.mp hz).1
    rw [Nat.floor_natCast, mem_Icc] at hn
    rw [diskTerm, weight_telescope U V d hn.1 hn.2, ← sum_filter, ← sum_filter, ← sum_mul]
    ring
  rw [sum_congr rfl he, sum_sub_distrib, ← mul_sum, sum_comm (t := Ico _ _)]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_filter, disk_filter_pos ha hb (mem_Ico.mp hj).2.le, ← mul_sum]; rfl

theorem weighted_disk {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {P : Finset ℕ} {U V N q c : ℕ}
    {D : Finset ℕ} {L B : ℝ} (hN : 1 ≤ N)
    (hlog : Real.log N ≤ L) (hl : 0 ≤ L) (hbB : 0 ≤ B)
    (hd : ∀ d ∈ D, 1 ≤ d ∧ Real.log d ≤ L)
    (h : ∀ j ≤ N, ∑ d ∈ D, |diskMode a b P j q c d| ≤ B) :
    |∑ d ∈ D, ∑ z ∈ fullDisk a b P N q c, diskTerm a b U V d z| ≤ 4 * L * B := by
  simp_rw [diskTerm_expand ha hb]
  rw [sum_sub_distrib, sum_comm (t := Ico _ _)]
  refine (abs_sub _ _).trans (le_trans (b := 3 * L * B + L * B) (add_le_add ?_ ?_) (by linarith))
  · refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left (h N le_rfl) (by positivity)))
    rw [mul_sum]
    refine sum_le_sum fun d hd' => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (weight_bound (hd d hd').1 (hd d hd').2 hN hlog) (abs_nonneg _)
  · have hsum : ∑ j ∈ Ico 1 N, logStep j ≤ L := by
      unfold logStep; rw [sum_Ico_sub (fun j => Real.log j) hN]; simpa using hlog
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hsum hbB))
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    have hj' := logStep_nonneg (mem_Ico.mp hj).1
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left (h j (mem_Ico.mp hj).2.le) hj'))
    rw [mul_sum]
    refine sum_le_sum fun d _ => ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hj']
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hj' (leading_bound V d)) (abs_nonneg _)

lemma mode_abs {a b d : ℕ} (hd : 1 ≤ d) (z : ℕ × ℤ) : |modes a b d z| ≤
    (if d ∣ normSq a b z then (roots a b d : ℝ) else 0) + roots a b d / (d : ℝ) := by
  let : NeZero d := ⟨by omega⟩
  rw [modes, dite_eq_right (by omega : d ≠ 0)]
  have h (ν : ℕ) (hν : ν ∈ rootSet a b d) : |oscillation (residual d ν z)| ≤
      (if d ∣ normSq a b z then (1 : ℝ) else 0) + 1 / d := by
    rw [show oscillation (residual d ν z) = (if residual d ν z = 0 then (1 : ℝ) else 0) - 1 / d by
      rw [character_indicator]; ring]
    refine (abs_sub _ _).trans (add_le_add ?_ (le_of_eq (abs_of_nonneg (by positivity))))
    by_cases he : residual d ν z = 0
    · simp [he, root_dvd hν he]
    · rw [ite_eq_right he, abs_zero]; split <;> simp
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans_eq ?_)
  rw [sum_const, nsmul_eq_mul, show (rootSet a b d).card = roots a b d from rfl]
  split <;> ring

lemma mode_total {a b : ℕ} {D : Finset ℕ} {N : ℕ} (hn : 1 ≤ N) (hd : D ⊆ Icc 1 N)
    (hcop : ∀ d ∈ D, d.Coprime a ∧ d.Coprime b)
    {z : ℕ × ℤ} (hz : 1 ≤ normSq a b z) :
    ∑ d ∈ D, |modes a b d z| ≤ 2 * tau (normSq a b z) ^ 2 + 2 * (1 + Real.log N) ^ 2 := by
  refine (sum_le_sum fun d h => mode_abs (mem_Icc.mp (hd h)).1 z).trans ?_
  rw [sum_add_distrib, ← sum_filter]
  apply add_le_add
  · have hs : D.filter (fun d => d ∣ normSq a b z) ⊆ (normSq a b z).divisors := fun d h =>
      Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2, by omega⟩
    refine (sum_le_sum fun d h => by
      have hm := (mem_filter.mp h).1
      exact (roots_divisor_bound_coprime (mem_Icc.mp (hd hm)).1 (hcop d hm).1 (hcop d hm).2).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd
          (by omega : normSq a b z ≠ 0) (mem_filter.mp h).2))) (by norm_num))).trans ?_
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
    rw [sum_const, nsmul_eq_mul]; unfold tau; exact le_of_eq (by ring)
  · have hh : ∑ d ∈ Icc 1 N, tau d / d ≤ (1 + Real.log N) ^ 2 := by simpa using harmonic_majorant hn 1
    refine le_trans (b := ∑ d ∈ D, 2 * (tau d / (d : ℝ))) (sum_le_sum fun d h => ?_) ?_
    · rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (roots_divisor_bound_coprime (mem_Icc.mp (hd h)).1 (hcop d h).1 (hcop d h).2)
        (by positivity)
    · rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact (sum_le_sum_of_subset_of_nonneg hd (fun _ _ _ => by unfold tau; positivity)).trans hh

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
