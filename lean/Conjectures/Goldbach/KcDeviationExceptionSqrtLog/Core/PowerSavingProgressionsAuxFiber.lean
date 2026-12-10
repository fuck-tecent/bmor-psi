import Mathlib
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.Goldbach.KcDeviationExceptionSqrtLog.Core.PowerSavingDefs
import Conjectures.Goldbach.KcDeviationExceptionSqrtLog.Support.KcDeviationProgressionExceptions

/-
Candidate port from goldbach-frontier b9a1090c996159da138958e0939535a836e49d63.
Original authors and contributors; Apache-2.0. Exact inputs and source removals are bound in the adjacent manifest.
Isolated static candidate: no compilation or formal verification has been run.
-/


/-! Bound the triple fiber over a fixed quotient by applying Main8 to each first target. -/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

private lemma mem_Aℤ_toNat {A : Finset ℕ} {b : ℤ} (hb : b ∈ Aℤ A) :
    0 ≤ b ∧ b.toNat ∈ A := by
  obtain ⟨n, hn, rfl⟩ := mem_map.mp hb
  exact ⟨Int.natCast_nonneg n, hn⟩

private lemma first_fiber_progression (X N : ℕ) (A : Finset ℕ) (h first : ℤ)
    (hA : A ⊆ sumFailures X) (hh : h ≠ 0) :
    let S := ((tripleSet (Aℤ A) N).filter (fun t => tripleQuot t = h)).filter
      (fun t => t.1.1 = first)
    ∃ start : ℕ, S.card ≤ ((range N).filter
      (fun j => start + h.natAbs * j ∈ sumFailures X)).card := by
  let S := ((tripleSet (Aℤ A) N).filter (fun t => tripleQuot t = h)).filter
    (fun t => t.1.1 = first)
  change ∃ start : ℕ, S.card ≤ ((range N).filter
    (fun j => start + h.natAbs * j ∈ sumFailures X)).card
  rcases S.eq_empty_or_nonempty with hEmpty | hNonempty
  · exact ⟨0, by simp [hEmpty]⟩
  have hdata (t : (ℤ × ℤ) × ℕ) (ht : t ∈ S) :
      t.1.1 = first ∧ t.1.2 ∈ Aℤ A ∧ t.2 ∈ Ico N (2 * N) ∧
        t.1.2 + h * (t.2 : ℤ) = first := by
    obtain ⟨ht, hfirst⟩ := mem_filter.mp ht
    obtain ⟨ht, hquot⟩ := mem_filter.mp ht
    obtain ⟨ht, _, hdvd⟩ := mem_filter.mp ht
    obtain ⟨ht, hn⟩ := mem_product.mp ht
    have heq : tripleQuot t * (t.2 : ℤ) = t.1.1 - t.1.2 := Int.ediv_mul_cancel hdvd
    rw [hquot, hfirst] at heq
    exact ⟨hfirst, (mem_product.mp ht).2, hn, by omega⟩
  let seconds := S.image (fun t => t.1.2)
  have hseconds : seconds.Nonempty := hNonempty.image _
  let start := seconds.min' hseconds
  have hstart : start ∈ seconds := min'_mem _ _
  obtain ⟨base, hbase, hbaseStart⟩ := mem_image.mp hstart
  have hstart₀ : 0 ≤ start := by
    rw [← hbaseStart]
    exact (mem_Aℤ_toNat (hdata base hbase).2.1).1
  let index (t : (ℤ × ℤ) × ℕ) : ℕ := ((base.2 : ℤ) - (t.2 : ℤ)).natAbs
  have hterm (t : (ℤ × ℤ) × ℕ) (ht : t ∈ S) :
      (start.toNat : ℤ) + (h.natAbs : ℤ) * (index t : ℤ) = t.1.2 := by
    have hle : start ≤ t.1.2 := min'_le seconds _ (mem_image_of_mem (fun u => u.1.2) ht)
    have hdifference : t.1.2 - start = h * ((base.2 : ℤ) - (t.2 : ℤ)) := by
      rw [mul_sub, ← hbaseStart]
      have h₁ := (hdata base hbase).2.2.2
      have h₂ := (hdata t ht).2.2.2
      omega
    have habs : t.1.2 - start = (h.natAbs : ℤ) * (index t : ℤ) := by
      calc
        _ = |t.1.2 - start| := (abs_of_nonneg (sub_nonneg.mpr hle)).symm
        _ = _ := by simp only [hdifference, index, Int.natCast_natAbs, abs_mul]
    rw [Int.toNat_of_nonneg hstart₀]
    omega
  refine ⟨start.toNat, card_le_card_of_injOn index (fun t ht => ?_) (fun t ht u hu heq => ?_)⟩
  · refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
    · have hb := mem_Ico.mp (hdata base hbase).2.2.1
      have hn := mem_Ico.mp (hdata t ht).2.2.1
      have hindex : (index t : ℤ) < (N : ℤ) := by
        dsimp [index]
        rw [Int.natCast_natAbs]
        exact abs_lt.mpr ⟨by omega, by omega⟩
      exact_mod_cast hindex
    · obtain ⟨ht₀, htA⟩ := mem_Aℤ_toNat (hdata t ht).2.1
      have hnat : start.toNat + h.natAbs * index t = t.1.2.toNat := by
        exact_mod_cast (show (start.toNat : ℤ) + (h.natAbs : ℤ) * (index t : ℤ) =
          (t.1.2.toNat : ℤ) from by rw [Int.toNat_of_nonneg ht₀]; exact hterm t ht)
      rw [hnat]
      exact hA htA
  · have hsecond : t.1.2 = u.1.2 := by rw [← hterm t ht, ← hterm u hu, heq]
    have hmul : h * (t.2 : ℤ) = h * (u.2 : ℤ) := by
      have ht' := (hdata t ht).2.2.2
      have hu' := (hdata u hu).2.2.2
      omega
    have hn : t.2 = u.2 := by exact_mod_cast mul_left_cancel₀ hh hmul
    exact Prod.ext (Prod.ext ((hdata t ht).1.trans (hdata u hu).1.symm) hsecond) hn

/-- For each first target, the second targets inject into one progression of length `N`. -/
theorem ps_progression_fiber_of (hLog : ps_log_budget) : ps_progression_fiber := by
  intro hGRH p
  obtain ⟨C, hC, hcount⟩ := Conjectures.Goldbach.KcDeviationProgressionExceptions
  obtain ⟨X₁, hX₁, hbudget⟩ := hLog C (ξ p) 3 (div_pos p.s_pos (by norm_num))
  refine ⟨X₁, hX₁, ?_⟩
  intro X hX A N h hA _ hh
  have hx : 1 ≤ x X := by unfold x; exact_mod_cast (show 1 ≤ X by omega)
  have hlog : 0 ≤ Real.log (3 * x X) := Real.log_nonneg (by linarith only [hx])
  have hlogL : Real.log (3 * x X) ≤ L X := by
    calc
      Real.log (3 * x X) ≤ Real.log (Real.exp 1 * (2 * x X)) := by
        apply Real.log_le_log (by positivity)
        have he := mul_le_mul_of_nonneg_right Real.exp_one_gt_two.le
          (show 0 ≤ 2 * x X by positivity)
        nlinarith
      _ = L X := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
        rfl
  have hpow : C * (Real.log (3 * x X)) ^ 3 ≤ x X ^ ξ p := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog hlogL 3) hC.le).trans
    simpa only [abs_of_pos hC] using hbudget X hX
  let bound := x X ^ ξ p * Real.sqrt (N : ℝ)
  have hstep (start : ℕ) : (((range N).filter
      (fun j => start + h.natAbs * j ∈ sumFailures X)).card : ℝ) ≤ bound := by
    let T := (range N).filter (fun j : ℕ =>
      let n : ℤ := (start : ℤ) + (h.natAbs : ℤ) * (j : ℤ)
      x X ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x X ∧ Even n ∧
        ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p : ℤ) + (q : ℤ) = n)
    have hsub : ((range N).filter
        (fun j => start + h.natAbs * j ∈ sumFailures X)) ⊆ T := by
      intro j hj
      obtain ⟨hjR, hjF⟩ := mem_filter.mp hj
      have hf := Goldbach.Exc.mem_sumFailures.mp hjF
      have ht : (start : ℤ) + (h.natAbs : ℤ) * (j : ℤ) =
          ((start + h.natAbs * j : ℕ) : ℤ) := by
        simp only [Nat.cast_add, Nat.cast_mul]
      change j ∈ (range N).filter _
      refine mem_filter.mpr ⟨hjR, ?_⟩
      dsimp only
      rw [ht]
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp [x]
        exact_mod_cast hf.1.1
      · dsimp [x]
        exact_mod_cast hf.1.2
      · obtain ⟨r, hr⟩ := hf.2.1
        exact ⟨(r : ℤ), by exact_mod_cast hr⟩
      · rintro ⟨p, q, hp, hq, hpq⟩
        apply hf.2.2
        exact ⟨p, q, hp, hq, by exact_mod_cast hpq⟩
    have hd : (h.natAbs : ℤ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Int.natAbs_pos.mpr hh))
    have hXR : 3 ≤ x X := by
      dsimp [x]
      exact_mod_cast (hX₁.trans hX)
    have hpublic : (T.card : ℝ) ≤
        C * Real.sqrt (N : ℝ) * (Real.log (3 * x X)) ^ 3 := by
      dsimp [T]
      exact hcount (x X) hXR (start : ℤ) (h.natAbs : ℤ) N hd
    calc
      _ ≤ (T.card : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
      _ ≤ C * Real.sqrt (N : ℝ) * (Real.log (3 * x X)) ^ 3 := hpublic
      _ = (C * (Real.log (3 * x X)) ^ 3) * Real.sqrt N := by ring
      _ ≤ bound := mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg _)
  let S := (tripleSet (Aℤ A) N).filter (fun t => tripleQuot t = h)
  let first (t : (ℤ × ℤ) × ℕ) : ℤ := t.1.1
  have hsupp : S.image first ⊆ Aℤ A := by
    intro b hb
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hb
    have ht' := (mem_filter.mp (mem_filter.mp ht).1).1
    exact (mem_product.mp (mem_product.mp ht').1).1
  change (S.card : ℝ) ≤ m A * x X ^ ξ p * Real.sqrt N
  calc
    _ = ∑ b ∈ S.image first, ((S.filter (fun t => first t = b)).card : ℝ) := by
      exact_mod_cast card_eq_sum_card_image first S
    _ ≤ ∑ _ ∈ S.image first, bound := by
      apply sum_le_sum
      intro b _
      obtain ⟨start, hfiber⟩ := first_fiber_progression X N A h b hA hh
      exact (Nat.cast_le.mpr hfiber).trans (hstep start)
    _ = ((S.image first).card : ℝ) * bound := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((Aℤ A).card : ℝ) * bound :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsupp)) (by dsimp [bound, x]; positivity)
    _ = _ := by simp only [Aℤ, card_map, m, bound]; ring

end
end Goldbach
