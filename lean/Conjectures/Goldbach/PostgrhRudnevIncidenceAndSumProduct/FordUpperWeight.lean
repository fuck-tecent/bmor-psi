import Conjectures.Cuts.Refuted0433ff96e50a765e89f3b86
import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.FordDivisorWindows

/-! The insertion and moment arguments adapt the repository proof of Erdős 859.
Here the local weights are reciprocal primes, and the observable is Ford's divisor-window length. -/

namespace Conjectures.Goldbach.Ford.UpperWeight

open Finset Real MeasureTheory
open Erdos859Verification (insertionWeightedSum insertionWeightedSum_nonneg insertionWeightedSum_mono
  insertionWeightedSum_const_mul insertionWeightedSum_power_moment insertionWeightedSum_by_largest
  insertionWeightedSum_universe_mono fordLogMomentConstant fordFourthMomentConstant
  fordFourthMomentConstant_pos fordLogDenominator fordLogDenominator_mark fordLogDenominator_sum)

noncomputable def primeWeight (p : ℕ) : ℝ := (p : ℝ)⁻¹

private theorem primeWeight_nonneg (p : ℕ) : 0 ≤ primeWeight p := inv_nonneg.mpr (Nat.cast_nonneg _)

theorem primeWeight_le_odds {p : ℕ} (hp : p.Prime) : primeWeight p ≤ Erdos859Verification.fordPrimeOdds p := by
  rw [Erdos859Verification.fordPrimeOdds_eq hp]
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  change ((p : ℝ)⁻¹) ≤ _
  rw [← one_div]
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

noncomputable def cofactorWindows (S : Finset ℕ) (d : ℕ) : Set ℝ :=
  divisorWindows ((d+1) * ∏ p ∈ S.filter Nat.Prime, p)

private theorem cofactorWindows_insert (S : Finset ℕ) (p d : ℕ) :
    volume.real (cofactorWindows (insert p S) d) ≤ 2 * volume.real (cofactorWindows S d) := by
  classical
  by_cases hp : p.Prime
  · by_cases hin : p ∈ S
    · rw [insert_eq_of_mem hin]
      linarith [show 0 ≤ volume.real (cofactorWindows S d) from measureReal_nonneg]
    · have hp' : p ∉ S.filter Nat.Prime := by simp [hin]
      let a := (d+1) * ∏ q ∈ S.filter Nat.Prime, q
      have ha : 0 < a := Nat.mul_pos (by omega) (prod_pos (fun q hq => (mem_filter.mp hq).2.pos))
      have h := windowLength_mul_le ha hp.pos
      rw [hp.divisors] at h
      simp [Ne.symm hp.ne_one] at h
      change windowLength ((d+1) * ∏ q ∈ (insert p S).filter Nat.Prime, q) ≤ 2*windowLength a
      rw [filter_insert, ite_eq_left hp, prod_insert hp',
        show (d+1)*(p*∏ q ∈ S.filter Nat.Prime, q) = a*p by dsimp [a]; ring]
      exact h
  · have hf : (insert p S).filter Nat.Prime = S.filter Nat.Prime := by rw [filter_insert, ite_eq_right hp]
    unfold cofactorWindows
    rw [hf]
    linarith [show 0 ≤ volume.real (divisorWindows ((d+1)*∏ q ∈ S.filter Nat.Prime, q)) from measureReal_nonneg]

private theorem primeWeight_normalized_log_sum_le {P : Finset ℕ} {x : ℝ}
    (hx : 2 ≤ x) (hP : ∀ p ∈ P, p.Prime) (hPx : ∀ p ∈ P, (p : ℝ) ≤ x) :
    (∑ p ∈ P, primeWeight p * (log (p : ℝ) / log x)) ≤ fordLogMomentConstant :=
  (sum_le_sum (fun p hp ↦ mul_le_mul_of_nonneg_right (primeWeight_le_odds (hP p hp))
    (div_nonneg (log_natCast_nonneg p) (log_nonneg (by linarith))))).trans
    (Erdos859Verification.fordPrimeOdds_normalized_log_sum_le hx hP hPx)

private theorem fordSupport_normalized_log_moment {P : Finset ℕ} {x : ℝ}
    (hx : 2 ≤ x) (hP : ∀ p ∈ P, p.Prime) (hPx : ∀ p ∈ P, (p : ℝ) ≤ x)
    (d : ℕ) (r : ℕ) :
    insertionWeightedSum P primeWeight (fun S ↦
      volume.real (cofactorWindows S d) * (∑ p ∈ S, log (p : ℝ) / log x) ^ r) ≤
      (r.factorial : ℝ) * insertionWeightedSum P primeWeight
        (fun S ↦ volume.real (cofactorWindows S d)) *
          exp (2 * (exp 1 - 1) * fordLogMomentConstant) := by
  have hlx : 0 < log x := log_pos (by linarith)
  have hf : ∀ S : Finset ℕ, 0 ≤ volume.real (cofactorWindows S d) :=
    fun _ ↦ measureReal_nonneg
  have h := insertionWeightedSum_power_moment P primeWeight
    (fun p ↦ log (p : ℝ) / log x) (by norm_num : (0 : ℝ) ≤ 2)
    primeWeight_nonneg (fun p ↦ div_nonneg (log_natCast_nonneg p) hlx.le)
    (fun p hp ↦ (div_le_one hlx).mpr (log_le_log (by exact_mod_cast (hP p hp).pos) (hPx p hp)))
    (fun S ↦ volume.real (cofactorWindows S d)) hf
    (fun S p ↦ cofactorWindows_insert S p d) r
  apply h.trans
  apply mul_le_mul_of_nonneg_left
  · apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left (primeWeight_normalized_log_sum_le hx hP hPx)
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (one_le_exp (by norm_num)))
  · exact mul_nonneg (Nat.cast_nonneg _) (insertionWeightedSum_nonneg P primeWeight_nonneg hf)

private theorem fordSupport_log_fourth_moment {P : Finset ℕ} {x : ℝ}
    (hx : 2 ≤ x) (hP : ∀ p ∈ P, p.Prime) (hPx : ∀ p ∈ P, (p : ℝ) ≤ x) (d : ℕ) :
    insertionWeightedSum P primeWeight (fun S ↦
      volume.real (cofactorWindows S d) * (∑ p ∈ S, log (p : ℝ)) ^ 4) ≤
      (24 * exp (2 * (exp 1 - 1) * fordLogMomentConstant)) * (log x) ^ 4 *
        insertionWeightedSum P primeWeight (fun S ↦ volume.real (cofactorWindows S d)) := by
  have hlx : log x ≠ 0 := (log_pos (by linarith : 1 < x)).ne'
  have hid : insertionWeightedSum P primeWeight (fun S ↦
      volume.real (cofactorWindows S d) * (∑ p ∈ S, log (p : ℝ)) ^ 4) =
      (log x) ^ 4 * insertionWeightedSum P primeWeight (fun S ↦
        volume.real (cofactorWindows S d) * (∑ p ∈ S, log (p : ℝ) / log x) ^ 4) := by
    rw [← insertionWeightedSum_const_mul]
    unfold insertionWeightedSum
    apply sum_congr rfl
    intro S _
    dsimp only
    rw [← sum_div]
    field_simp
  rw [hid]
  have h := mul_le_mul_of_nonneg_left (fordSupport_normalized_log_moment hx hP hPx d 4)
    (pow_nonneg (log_nonneg (by linarith : 1 ≤ x)) 4)
  norm_num only [Nat.factorial, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h
  nlinarith only [h]


private theorem primeWeight_log_sq_sum_le {P : Finset ℕ} {x : ℝ}
    (hx : 2 ≤ x) (hP : ∀ p ∈ P, p.Prime) (hPx : ∀ p ∈ P, (p : ℝ) ≤ x) :
    (∑ p ∈ P, primeWeight p * (log (p : ℝ)) ^ 2) ≤ fordLogMomentConstant * (log x) ^ 2 :=
  (sum_le_sum (fun p hp ↦ mul_le_mul_of_nonneg_right (primeWeight_le_odds (hP p hp))
    (sq_nonneg _))).trans (Erdos859Verification.fordPrimeOdds_log_sq_sum_le hx hP hPx)

private theorem fordSupport_large_log_sum_mass {P : Finset ℕ} {x L : ℝ}
    (hx : 2 ≤ x) (hP : ∀ p ∈ P, p.Prime) (hPx : ∀ p ∈ P, (p : ℝ) ≤ x)
    (hL : 0 < L) (d : ℕ) :
    (∑ S ∈ P.powerset.filter (fun S : Finset ℕ ↦ L ≤ ∑ p ∈ S, log (p : ℝ)),
      (∏ p ∈ S, primeWeight p) * volume.real (cofactorWindows S d)) ≤
      (24 * exp (2 * (exp 1 - 1) * fordLogMomentConstant)) * (log x) ^ 4 / L ^ 4 *
        insertionWeightedSum P primeWeight (fun S ↦ volume.real (cofactorWindows S d)) := by
  classical
  have hmoment := fordSupport_log_fourth_moment hx hP hPx d
  have htail : (∑ S ∈ P.powerset.filter (fun S : Finset ℕ ↦ L ≤ ∑ p ∈ S, log (p : ℝ)),
      (∏ p ∈ S, primeWeight p) * volume.real (cofactorWindows S d)) * L ^ 4 ≤
      insertionWeightedSum P primeWeight (fun S ↦
        volume.real (cofactorWindows S d) * (∑ p ∈ S, log (p : ℝ)) ^ 4) := by
    rw [sum_mul]
    unfold insertionWeightedSum
    apply (sum_le_sum (fun S hS ↦ ?_)).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun S _ _ ↦ ?_))
    · have hw : 0 ≤ (∏ p ∈ S, primeWeight p) * volume.real (cofactorWindows S d) :=
        mul_nonneg (prod_nonneg fun p _ ↦ primeWeight_nonneg p) measureReal_nonneg
      have h := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hL.le (mem_filter.mp hS).2 4) hw
      simpa only [mul_assoc] using h
    · exact mul_nonneg (prod_nonneg fun p _ ↦ primeWeight_nonneg p)
        (mul_nonneg measureReal_nonneg (pow_nonneg (sum_nonneg fun p _ ↦ log_natCast_nonneg p) 4))
  have h := (le_div_iff₀ (pow_pos hL 4)).mpr (htail.trans hmoment)
  simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h


private theorem fordSupport_small_denominator_term {p : ℕ} (hp : p.Prime)
    {R : Finset ℕ} (hpR : p ∉ R) {D L : ℝ}
    (hDp : log (p : ℝ) ≤ D)
    (hDL : L ≤ D + ∑ q ∈ insert p R, log (q : ℝ)) (d : ℕ) :
    (if D < L / 4 then volume.real (cofactorWindows (insert p R) d) / D ^ 2 else 0) ≤
      if L / 2 ≤ ∑ q ∈ R, log (q : ℝ) then
        2 * volume.real (cofactorWindows R d) / (log (p : ℝ)) ^ 2 else 0 := by
  have hlp : 0 < log (p : ℝ) := log_pos (by exact_mod_cast hp.one_lt)
  have hD : 0 < D := hlp.trans_le hDp
  by_cases hsmall : D < L / 4
  · have htail : L / 2 ≤ ∑ q ∈ R, log (q : ℝ) := by
      rw [sum_insert hpR] at hDL
      linarith
    rw [ite_eq_left hsmall, ite_eq_left htail]
    calc
      _ ≤ (2 * volume.real (cofactorWindows R d)) / D ^ 2 :=
        div_le_div_of_nonneg_right (cofactorWindows_insert R p d) (sq_nonneg D)
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (by norm_num) measureReal_nonneg)
        (pow_pos hlp 2) (pow_le_pow_left₀ hlp.le hDp 2)
  · rw [ite_eq_right hsmall]
    split_ifs <;> positivity

private theorem fordSupport_small_denominator_prefix {P : Finset ℕ} {p : ℕ} (hpP : p ∈ P)
    (hP : ∀ q ∈ P, q.Prime) {L : ℝ} (hL : 0 < L) (d : ℕ)
    (D : Finset ℕ → ℝ)
    (hDmark : ∀ S ⊆ P, ∀ q ∈ S, log (q : ℝ) ≤ D S)
    (hDsum : ∀ S ⊆ P, L ≤ D S + ∑ q ∈ S, log (q : ℝ)) :
    insertionWeightedSum (P.filter (fun q ↦ q < p)) primeWeight
      (fun R ↦ if D (insert p R) < L / 4 then
        volume.real (cofactorWindows (insert p R) d) / D (insert p R) ^ 2 else 0) ≤
      32 * fordFourthMomentConstant * (log (p : ℝ)) ^ 2 / L ^ 4 *
        insertionWeightedSum P primeWeight (fun S ↦ volume.real (cofactorWindows S d)) := by
  classical
  let Q := P.filter (fun q ↦ q < p)
  have hp : p.Prime := hP p hpP
  have hlp : 0 < log (p : ℝ) := log_pos (by exact_mod_cast hp.one_lt)
  have hQ : Q ⊆ P := filter_subset _ _
  have hQprime : ∀ q ∈ Q, q.Prime := fun q hq ↦ hP q (hQ hq)
  have hQle : ∀ q ∈ Q, (q : ℝ) ≤ p := fun q hq ↦ by
    exact_mod_cast (mem_filter.mp hq).2.le
  have hZ : insertionWeightedSum Q primeWeight (fun S ↦ volume.real (cofactorWindows S d)) ≤
      insertionWeightedSum P primeWeight (fun S ↦ volume.real (cofactorWindows S d)) :=
    insertionWeightedSum_universe_mono hQ primeWeight_nonneg (fun _ ↦ measureReal_nonneg)
  have htail := fordSupport_large_log_sum_mass (by exact_mod_cast hp.two_le) hQprime hQle
    (by linarith : 0 < L / 2) d
  change (∑ S ∈ Q.powerset.filter (fun S : Finset ℕ ↦ L / 2 ≤ ∑ q ∈ S, log (q : ℝ)),
      (∏ q ∈ S, primeWeight q) * volume.real (cofactorWindows S d)) ≤
    fordFourthMomentConstant * log (p : ℝ) ^ 4 / (L / 2) ^ 4 *
      insertionWeightedSum Q primeWeight (fun S ↦ volume.real (cofactorWindows S d)) at htail
  have hsum : insertionWeightedSum Q primeWeight
      (fun R ↦ if D (insert p R) < L / 4 then
        volume.real (cofactorWindows (insert p R) d) / D (insert p R) ^ 2 else 0) ≤
      (2 / (log (p : ℝ)) ^ 2) *
        ∑ S ∈ Q.powerset.filter (fun S : Finset ℕ ↦ L / 2 ≤ ∑ q ∈ S, log (q : ℝ)),
          (∏ q ∈ S, primeWeight q) * volume.real (cofactorWindows S d) := by
    unfold insertionWeightedSum
    rw [sum_filter, mul_sum]
    apply sum_le_sum
    intro R hR
    have hRQ : R ⊆ Q := mem_powerset.mp hR
    have hpR : p ∉ R := fun hmem ↦ (lt_irrefl p) (mem_filter.mp (hRQ hmem)).2
    have hSR : insert p R ⊆ P := insert_subset hpP (hRQ.trans hQ)
    have hterm := fordSupport_small_denominator_term hp hpR
      (hDmark _ hSR p (mem_insert_self _ _)) (hDsum _ hSR) d
    have hw : 0 ≤ ∏ q ∈ R, primeWeight q := prod_nonneg fun q _ ↦ primeWeight_nonneg q
    apply (mul_le_mul_of_nonneg_left hterm hw).trans_eq
    split_ifs <;> ring
  calc
    _ ≤ _ := hsum
    _ ≤ (2 / (log (p : ℝ)) ^ 2) *
        (fordFourthMomentConstant * log (p : ℝ) ^ 4 / (L / 2) ^ 4 *
          insertionWeightedSum Q primeWeight (fun S ↦ volume.real (cofactorWindows S d))) :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    _ ≤ (2 / (log (p : ℝ)) ^ 2) *
        (fordFourthMomentConstant * log (p : ℝ) ^ 4 / (L / 2) ^ 4 *
          insertionWeightedSum P primeWeight (fun S ↦ volume.real (cofactorWindows S d))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hZ (by
        have := fordFourthMomentConstant_pos
        positivity)
    _ = _ := by field_simp; ring

private theorem fordSupport_small_denominator_mass {P : Finset ℕ} {x : ℝ}
    (hx : 2 ≤ x) (hP : ∀ q ∈ P, q.Prime) (hPx : ∀ q ∈ P, (q : ℝ) ≤ x)
    (d : ℕ) (D : Finset ℕ → ℝ)
    (hDmark : ∀ S ⊆ P, ∀ q ∈ S, log (q : ℝ) ≤ D S)
    (hDsum : ∀ S ⊆ P, log x ≤ D S + ∑ q ∈ S, log (q : ℝ)) :
    insertionWeightedSum P primeWeight
      (fun S ↦ if D S < log x / 4 then volume.real (cofactorWindows S d) / D S ^ 2 else 0) ≤
      (32 * fordFourthMomentConstant * fordLogMomentConstant / (log x) ^ 2) *
        insertionWeightedSum P primeWeight (fun S ↦ volume.real (cofactorWindows S d)) := by
  have hlx : 0 < log x := log_pos (by linarith)
  have hDempty : log x ≤ D ∅ := by simpa using hDsum ∅ (empty_subset P)
  have hempty : ¬ D ∅ < log x / 4 := by linarith
  have hZ : 0 ≤ insertionWeightedSum P primeWeight
      (fun S ↦ volume.real (cofactorWindows S d)) :=
    insertionWeightedSum_nonneg P primeWeight_nonneg (fun _ ↦ measureReal_nonneg)
  calc
    _ = ∑ p ∈ P, primeWeight p *
        insertionWeightedSum (P.filter (fun q ↦ q < p)) primeWeight
          (fun R ↦ if D (insert p R) < log x / 4 then
            volume.real (cofactorWindows (insert p R) d) / D (insert p R) ^ 2 else 0) := by
      rw [insertionWeightedSum_by_largest]
      simp only [ite_eq_right hempty, zero_add]
    _ ≤ ∑ p ∈ P, primeWeight p *
        (32 * fordFourthMomentConstant * (log (p : ℝ)) ^ 2 / (log x) ^ 4 *
          insertionWeightedSum P primeWeight (fun S ↦ volume.real (cofactorWindows S d))) := by
      apply sum_le_sum
      intro p hp
      exact mul_le_mul_of_nonneg_left
        (fordSupport_small_denominator_prefix hp hP hlx d D hDmark hDsum)
        (primeWeight_nonneg p)
    _ = (32 * fordFourthMomentConstant / (log x) ^ 4 *
        insertionWeightedSum P primeWeight (fun S ↦ volume.real (cofactorWindows S d))) *
          ∑ p ∈ P, primeWeight p * (log (p : ℝ)) ^ 2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      ring
    _ ≤ (32 * fordFourthMomentConstant / (log x) ^ 4 *
        insertionWeightedSum P primeWeight (fun S ↦ volume.real (cofactorWindows S d))) *
          (fordLogMomentConstant * (log x) ^ 2) := by
      apply mul_le_mul_of_nonneg_left (primeWeight_log_sq_sum_le hx hP hPx)
      have := fordFourthMomentConstant_pos
      positivity
    _ = _ := by field_simp

theorem fordSupport_denominator_reduction {P : Finset ℕ} {x : ℝ}
    (hx : 2 ≤ x) (hP : ∀ q ∈ P, q.Prime) (hPx : ∀ q ∈ P, (q : ℝ) ≤ x)
    (d : ℕ) (D : Finset ℕ → ℝ)
    (hDmark : ∀ S ⊆ P, ∀ q ∈ S, log (q : ℝ) ≤ D S)
    (hDsum : ∀ S ⊆ P, log x ≤ D S + ∑ q ∈ S, log (q : ℝ)) :
    insertionWeightedSum P primeWeight
      (fun S ↦ volume.real (cofactorWindows S d) / D S ^ 2) ≤
      ((16 + 32 * fordFourthMomentConstant * fordLogMomentConstant) / (log x) ^ 2) *
        insertionWeightedSum P primeWeight (fun S ↦ volume.real (cofactorWindows S d)) := by
  have hlx : 0 < log x := log_pos (by linarith)
  let f : Finset ℕ → ℝ := fun S ↦ volume.real (cofactorWindows S d)
  let bad : Finset ℕ → ℝ := fun S ↦ if D S < log x / 4 then f S / D S ^ 2 else 0
  have hpoint (S : Finset ℕ) : f S / D S ^ 2 ≤ (16 / (log x) ^ 2) * f S + bad S := by
    have hf : 0 ≤ f S := measureReal_nonneg
    by_cases hsmall : D S < log x / 4
    · simp only [bad, ite_eq_left hsmall]
      have hnonneg : 0 ≤ (16 / (log x) ^ 2) * f S := by positivity
      linarith
    · have hD : log x / 4 ≤ D S := le_of_not_gt hsmall
      have hsq : (log x) ^ 2 / 16 ≤ D S ^ 2 := by nlinarith
      simp only [bad, ite_eq_right hsmall, add_zero]
      calc
        _ ≤ f S / ((log x) ^ 2 / 16) :=
          div_le_div_of_nonneg_left hf (by positivity) hsq
        _ = _ := by ring
  calc
    _ ≤ insertionWeightedSum P primeWeight (fun S ↦ (16 / (log x) ^ 2) * f S + bad S) :=
      insertionWeightedSum_mono P primeWeight_nonneg hpoint
    _ = (16 / (log x) ^ 2) * insertionWeightedSum P primeWeight f +
        insertionWeightedSum P primeWeight bad := by
      unfold insertionWeightedSum
      simp only [mul_add, sum_add_distrib, mul_sum]
      congr 1
      apply sum_congr rfl
      intro S _
      ring
    _ ≤ (16 / (log x) ^ 2) * insertionWeightedSum P primeWeight f +
        (32 * fordFourthMomentConstant * fordLogMomentConstant / (log x) ^ 2) *
          insertionWeightedSum P primeWeight f := add_le_add
       le_rfl (fordSupport_small_denominator_mass hx hP hPx d D hDmark hDsum)
    _ = _ := by dsimp [f]; ring

theorem fordSupport_actual_denominator_reduction {P : Finset ℕ} {x : ℝ}
    (hx : 2 ≤ x) (hP : ∀ p ∈ P, p.Prime) (hPx : ∀ p ∈ P, (p : ℝ) ≤ x) (d : ℕ) :
    insertionWeightedSum P primeWeight
      (fun S ↦ volume.real (cofactorWindows S d) / fordLogDenominator x S ^ 2) ≤
      ((16 + 32 * fordFourthMomentConstant * fordLogMomentConstant) / (log x) ^ 2) *
        insertionWeightedSum P primeWeight (fun S ↦ volume.real (cofactorWindows S d)) :=
  fordSupport_denominator_reduction hx hP hPx d (fordLogDenominator x)
    (fun _ hS _ hp ↦ fordLogDenominator_mark hS hP (by linarith) hp)
    (fun _ hS ↦ fordLogDenominator_sum hS hP (by linarith))



noncomputable def denominatorConstant : ℝ :=
  16 + 32 * fordFourthMomentConstant * fordLogMomentConstant

theorem denominatorConstant_pos : 0 < denominatorConstant := by
  have h : 0 < fordLogMomentConstant := by unfold fordLogMomentConstant; positivity
  have := fordFourthMomentConstant_pos
  unfold denominatorConstant
  positivity

private theorem primeWeight_window_sum {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (g : Finset ℕ → ℝ) :
    insertionWeightedSum P primeWeight (fun S ↦ volume.real (cofactorWindows S 0) * g S) =
      ∑ S ∈ P.powerset, windowLength (∏ q ∈ S, q) / (∏ q ∈ S, q : ℕ) * g S := by
  classical
  apply sum_congr rfl
  intro S hS
  have hf : S.filter Nat.Prime = S := filter_eq_self.mpr fun _ hq ↦ hP _ ((mem_powerset.mp hS) hq)
  simp [cofactorWindows, hf, windowLength, primeWeight, Nat.cast_prod, div_eq_mul_inv,
    mul_comm, mul_left_comm]

theorem window_denominator_reduction {P : Finset ℕ} {x : ℝ} (hx : 2 ≤ x)
    (hP : ∀ q ∈ P, q.Prime) (hPx : ∀ q ∈ P, (q : ℝ) ≤ x) (D : Finset ℕ → ℝ)
    (hmark : ∀ S ⊆ P, ∀ q ∈ S, log (q : ℝ) ≤ D S)
    (hsum : ∀ S ⊆ P, log x ≤ D S + ∑ q ∈ S, log (q : ℝ)) :
    (∑ S ∈ P.powerset, windowLength (∏ q ∈ S, q) / (∏ q ∈ S, q : ℕ) / D S ^ 2) ≤
      denominatorConstant / (log x)^2 *
        ∑ S ∈ P.powerset, windowLength (∏ q ∈ S, q) / (∏ q ∈ S, q : ℕ) := by
  have h := fordSupport_denominator_reduction hx hP hPx 0 D hmark hsum
  have h₁ := primeWeight_window_sum hP (fun S ↦ (D S ^ 2)⁻¹)
  have h₂ := primeWeight_window_sum hP (fun _ ↦ 1)
  simp only [← div_eq_mul_inv] at h₁
  simp only [mul_one] at h₂
  rwa [← h₁, ← h₂]

theorem squarefree_window_denominator_reduction {P T : Finset ℕ} {x : ℝ} (hx : 2 ≤ x)
    (hP : ∀ q ∈ P, q.Prime) (hPx : ∀ q ∈ P, (q : ℝ) ≤ x)
    (hT : ∀ n ∈ T, Squarefree n) (hTP : ∀ n ∈ T, n.primeFactors ⊆ P) :
    (∑ n ∈ T, windowLength n / n /
      (log (((n.primeFactors.sup id : ℕ) : ℝ) + x / n)) ^ 2) ≤
      denominatorConstant / (log x)^2 *
        ∑ S ∈ P.powerset, windowLength (∏ q ∈ S, q) / (∏ q ∈ S, q : ℕ) := by
  classical
  let g := fun S : Finset ℕ ↦ windowLength (∏ q ∈ S, q) /
    (∏ q ∈ S, q : ℕ) / fordLogDenominator x S ^ 2
  have hinj : Set.InjOn Nat.primeFactors (T : Set ℕ) := by
    intro a ha b hb hab
    rw [← Nat.prod_primeFactors_of_squarefree (hT a ha),
      ← Nat.prod_primeFactors_of_squarefree (hT b hb), hab]
  have hsub : T.image Nat.primeFactors ⊆ P.powerset := by
    intro S hS
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hS
    exact mem_powerset.mpr (hTP n hn)
  calc
    _ = ∑ S ∈ T.image Nat.primeFactors, g S := by
      rw [sum_image hinj]
      apply sum_congr rfl
      intro n hn
      have hp := Nat.prod_primeFactors_of_squarefree (hT n hn)
      have hpR : (∏ q ∈ n.primeFactors, (q : ℝ)) = n := by
        simpa only [Nat.cast_prod] using congrArg (fun k : ℕ ↦ (k : ℝ)) hp
      simp only [g, fordLogDenominator, hp, hpR]
    _ ≤ ∑ S ∈ P.powerset, g S := sum_le_sum_of_subset_of_nonneg hsub fun S _ _ ↦
      div_nonneg (div_nonneg measureReal_nonneg (Nat.cast_nonneg _)) (sq_nonneg _)
    _ ≤ _ := window_denominator_reduction hx hP hPx (fordLogDenominator x)
      (fun _ hS _ hp ↦ fordLogDenominator_mark hS hP (by linarith) hp)
      (fun _ hS ↦ fordLogDenominator_sum hS hP (by linarith))



/-- The denominator used at a stopping prime. -/
noncomputable def stoppingLog (t : ℝ) (n : ℕ) : ℝ :=
  log (max 2 (max (n.maxPrimeFac : ℝ) (t / n)))

noncomputable def primesUpTo (x : ℝ) : Finset ℕ :=
  (Ioc 0 ⌊x⌋₊).filter Nat.Prime

private theorem stoppingLog_transfer {n : ℕ} (hn : Squarefree n) {t : ℝ} (ht : 2 ≤ t) :
    windowLength n / n / stoppingLog t n ^ 2 ≤
      9 * (windowLength n / n / (log (((n.primeFactors.sup id : ℕ) : ℝ) + (2*t) / n)) ^ 2) := by
  let B : ℝ := max 2 (max (n.maxPrimeFac : ℝ) (t / n))
  have hB : 2 ≤ B := le_max_left _ _
  have hBprime : (n.maxPrimeFac : ℝ) ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBt : t / n ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn.ne_zero
  have hs : ((n.primeFactors.sup id : ℕ) : ℝ) ≤ (n.maxPrimeFac : ℝ) := by
    exact_mod_cast Finset.sup_le (fun p hp ↦ Nat.le_maxPrimeFac hn.ne_zero
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
  let E := ((n.primeFactors.sup id : ℕ) : ℝ) + (2*t)/n
  have hlE : 0 < log E := by
    apply log_pos
    by_cases h1 : n = 1
    · subst n
      simp only [E, Nat.primeFactors_one, sup_empty, Nat.cast_one, div_one]
      linarith
    · obtain ⟨p,hp⟩ := Nat.nonempty_primeFactors.mpr (by have := hn.ne_zero; omega : 1 < n)
      have hp2 : 2 ≤ n.primeFactors.sup id := (Nat.prime_of_mem_primeFactors hp).two_le.trans
        (Finset.le_sup (f := id) hp)
      have hs2 : (2 : ℝ) ≤ ((n.primeFactors.sup id : ℕ) : ℝ) := by exact_mod_cast hp2
      dsimp [E]
      linarith [div_pos (show 0 < 2*t by linarith) hnR]
  have hlB : 0 < log B := log_pos (by linarith)
  have hEB : E ≤ B ^ 3 := by
    have h1 : E ≤ 3*B := by dsimp [E]; rw [mul_div_assoc]; linarith
    have h2 : 0 ≤ B^2 - 3 := by nlinarith [sq_nonneg (B-2)]
    exact h1.trans (by nlinarith [mul_nonneg (show 0 ≤ B by linarith) h2])
  have hlEB := log_le_log (show 0 < E by dsimp [E]; positivity) hEB
  rw [log_pow] at hlEB
  norm_num at hlEB
  have hlSq : (log E)^2 ≤ 9*(log B)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 3*log B-log E by linarith)
      (show 0 ≤ 3*log B+log E by linarith)]
  have hW : 0 ≤ windowLength n / n := div_nonneg measureReal_nonneg hnR.le
  change windowLength n / n / (log B)^2 ≤ 9 * (windowLength n / n / (log E)^2)
  rw [← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos hlB) (sq_pos_of_pos hlE)]
  nlinarith [mul_le_mul_of_nonneg_left hlSq hW]

theorem squarefree_stopping_log_bound {T : Finset ℕ} {t : ℝ} (ht : 2 ≤ t)
    (hT : ∀ n ∈ T, Squarefree n) (hmax : ∀ n ∈ T, (n.maxPrimeFac : ℝ) ≤ 2*t) :
    (∑ n ∈ T, windowLength n / n / stoppingLog t n ^ 2) ≤
      (9 * denominatorConstant) / (log (2*t))^2 *
        ∑ S ∈ (primesUpTo (2*t)).powerset, windowLength (∏ q ∈ S, q) / (∏ q ∈ S, q : ℕ) := by
  have hP : ∀ p ∈ primesUpTo (2*t), p.Prime := fun _ h ↦ (mem_filter.mp h).2
  have hPx : ∀ p ∈ primesUpTo (2*t), (p : ℝ) ≤ 2*t := fun _ h ↦
    (Nat.le_floor_iff (by linarith)).mp (mem_Ioc.mp (mem_filter.mp h).1).2
  have hTP : ∀ n ∈ T, n.primeFactors ⊆ primesUpTo (2*t) := by
    intro n hn p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hmax' : (p : ℝ) ≤ n.maxPrimeFac := by
      exact_mod_cast (Nat.le_maxPrimeFac (hT n hn).ne_zero hp' (Nat.dvd_of_mem_primeFactors hp))
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp'.pos,
      (Nat.le_floor_iff (by linarith)).mpr (hmax'.trans (hmax n hn))⟩, hp'⟩
  have h := squarefree_window_denominator_reduction (by linarith : 2 ≤ 2*t) hP hPx hT hTP
  calc
    _ ≤ ∑ n ∈ T, 9 * (windowLength n / n /
      (log (((n.primeFactors.sup id : ℕ) : ℝ) + (2*t) / n)) ^ 2) :=
        sum_le_sum (fun n hn ↦ stoppingLog_transfer (hT n hn) ht)
    _ = 9 * ∑ n ∈ T, windowLength n / n /
      (log (((n.primeFactors.sup id : ℕ) : ℝ) + (2*t) / n)) ^ 2 := (mul_sum ..).symm
    _ ≤ _ := by
      calc
        _ ≤ 9 * (denominatorConstant / (log (2*t))^2 *
          ∑ S ∈ (primesUpTo (2*t)).powerset, windowLength (∏ q ∈ S, q) / (∏ q ∈ S, q : ℕ)) :=
            mul_le_mul_of_nonneg_left h (by norm_num)
        _ = _ := by ring


end Conjectures.Goldbach.Ford.UpperWeight
