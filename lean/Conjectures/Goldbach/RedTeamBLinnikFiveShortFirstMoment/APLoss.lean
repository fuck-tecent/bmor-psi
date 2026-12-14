import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.APPeriodCoeff
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.APTail

/-!
The absolute off-diagonal loss for the folded coefficients. We enlarge both
index sets before using the uniform bound on the full square of shifts.
-/

namespace Five.AP
open Finset Filter GBLin.ShiftDisp

theorem loss {u : ℝ → ℝ} (h01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (h1 : ∀ x : ℝ, 0 ≤ x → x ≤ (0.28568:ℝ)/0.2857 → u x = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ M P l : ℕ, Squarefree M → 2 ≤ P →
      (∀ p : ℕ, p.Prime → p ≤ P → p ∣ M) → ∀ I : Finset ℕ, I ⊆ range l →
      (∑ i ∈ I, ∑ j ∈ I, if i = j then (0:ℝ) else
        2 * (∑ q ∈ active M R, folded u M R q ^ 2 *
          |(ramSum q ((2:ℤ)^(i+1) - 2^(j+1)).natAbs:ℝ)|)) ≤
        C * ((M:ℝ)/M.totient)^4 * (P:ℝ)^(-(1:ℝ)/8) * (l:ℝ)^2 := by
  obtain ⟨A,hA,hf⟩ := folded_bound h01 h1
  obtain ⟨B,hB,ht⟩ := ram_tail
  refine ⟨2 * A^2 * B, by positivity, ?_⟩
  filter_upwards [hf] with R hR M P l hM hP hdiv I hI
  have hq (q : ℕ) (hq : q ∈ active M R) :
      1 < q ∧ Odd q ∧ Squarefree q ∧ ∀ p ∈ q.primeFactors, P < p := by
    obtain ⟨hqr,hs,hc⟩ := mem_filter.mp hq
    have ho : Odd q := Nat.coprime_two_left.mp
      (hc.symm.coprime_dvd_left (hdiv 2 Nat.prime_two hP))
    refine ⟨(mem_Icc.mp hqr).1, ho, hs, fun p hp => ?_⟩
    have hpr := Nat.prime_of_mem_primeFactors hp
    exact lt_of_not_ge fun hle => hpr.coprime_iff_not_dvd.mp
      (hc.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)) (hdiv p hpr hle)
  let D := (M:ℝ) / M.totient
  let G (i j : ℕ) : ℝ := if i = j then 0 else
    ∑ q ∈ active M R, ((3:ℝ)^q.primeFactors.card / q.totient)^2 *
      |(ramSum q ((2:ℤ)^(i+1) - 2^(j+1)).natAbs:ℝ)|
  have hG (i j : ℕ) : 0 ≤ G i j := by
    unfold G
    split
    · exact le_rfl
    · exact sum_nonneg fun _ _ => by positivity
  have hsum : (∑ i ∈ I, ∑ j ∈ I, G i j) ≤
      B * (P:ℝ)^(-(1:ℝ)/8) * (l:ℝ)^2 := by
    refine le_trans ?_ (ht P l hP (active M R) hq)
    exact (sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg hI
      (fun j _ _ => hG i j)).trans (sum_le_sum_of_subset_of_nonneg hI
        (fun i _ _ => sum_nonneg fun j _ => hG i j))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hsum
    (show 0 ≤ 2 * (A * D^2)^2 by positivity)).trans_eq (by unfold D; ring))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  unfold G
  by_cases he : i = j
  · rw [ite_eq_left he, ite_eq_left he, mul_zero]
  rw [ite_eq_right he, ite_eq_right he, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_sum]
  refine sum_le_sum fun q hmem => ?_
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (hR M hM q hmem) 2
  rw [sq_abs, mul_pow] at hsq
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hsq (abs_nonneg _)

end Five.AP
