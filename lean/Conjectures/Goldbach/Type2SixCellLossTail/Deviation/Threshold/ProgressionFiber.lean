import Mathlib
import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Core.PowerSavingDefs
import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Threshold.EventCount

/-
The finite triple injection is adapted from goldbach-frontier commit
b9a1090c996159da138958e0939535a836e49d63, Apache-2.0.
The threshold and sign argument uses the separately bound public source family.
-/
namespace Goldbach.GlobalDeviation
open Goldbach
open Finset
open scoped Classical
noncomputable section

private lemma mem_Aℤ_toNat {A : Finset ℕ} {b : ℤ} (hb : b ∈ Aℤ A) :
    0 ≤ b ∧ b.toNat ∈ A := by
  obtain ⟨n, hn, rfl⟩ := mem_map.mp hb
  exact ⟨Int.natCast_nonneg n, hn⟩

private lemma first_fiber_progression (σ : ℝ) (X N : ℕ) (A : Finset ℕ) (h first : ℤ)
    (hA : A ⊆ deviationSet σ X) (hh : h ≠ 0) :
    let S := ((tripleSet (Aℤ A) N).filter (fun t => tripleQuot t = h)).filter
      (fun t => t.1.1 = first)
    ∃ start : ℕ, S.card ≤ ((range N).filter
      (fun j => start + h.natAbs * j ∈ deviationSet σ X)).card := by
  let S := ((tripleSet (Aℤ A) N).filter (fun t => tripleQuot t = h)).filter
    (fun t => t.1.1 = first)
  change ∃ start : ℕ, S.card ≤ ((range N).filter
    (fun j => start + h.natAbs * j ∈ deviationSet σ X)).card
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

/-- The exact signed fiber property, with the threshold loss paid by the logarithmic budget. -/
theorem threshold_progression_fiber_of (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hLog : Goldbach.ps_log_budget) : ps_progression_fiber σ := by
  intro hGRH p
  obtain ⟨C, hC, hcount⟩ := signed_progression_bound σ hσ hGRH
  have hξ : 0 < ξ p := div_pos p.s_pos (by norm_num)
  obtain ⟨Xlog, hXlog3, hbudget⟩ := hLog C (ξ p / 2) 3 (div_pos hξ (by norm_num))
  obtain ⟨Xcut, hXcut3, hcut⟩ := endpoint_cutoff_eventually (tau p) (tau_pos p)
  refine ⟨max Xlog Xcut, hXlog3.trans (le_max_left _ _), ?_⟩
  intro X hX A N h hA _ hh
  have hXlog : Xlog ≤ X := (le_max_left _ _).trans hX
  have hXcut : Xcut ≤ X := (le_max_right _ _).trans hX
  have hX3 : 3 ≤ X := hXlog3.trans hXlog
  have hx : 1 ≤ x X := by unfold x; exact_mod_cast (show 1 ≤ X by omega)
  have hx0 : 0 < x X := by unfold x; exact_mod_cast (show 0 < X by omega)
  let θ : ℝ := x X ^ (-tau p)
  have hθ : 0 < θ := Real.rpow_pos_of_pos hx0 _
  have hθ1 : θ ≤ 1 := by
    dsimp [θ]
    rw [Real.rpow_def_of_pos hx0]
    have hn : Real.log (x X) * (-tau p) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.log_nonneg hx) (neg_nonpos.mpr (tau_pos p).le)
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hn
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
  have hpow : C * (Real.log (3 * x X)) ^ 3 ≤ x X ^ (ξ p / 2) := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog hlogL 3) hC.le).trans
    simpa only [abs_of_pos hC] using hbudget X hXlog
  have hinv : 1 / θ ^ 2 = x X ^ (2 * tau p) := by
    have hmul : θ ^ 2 * x X ^ (2 * tau p) = 1 := by
      dsimp [θ]
      rw [pow_two, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
      rw [show (-tau p + -tau p) + 2 * tau p = 0 by ring, Real.rpow_zero]
    apply (div_eq_iff (pow_ne_zero 2 (ne_of_gt hθ))).2
    nlinarith [hmul]
  have hpower : (1 / θ ^ 2) * x X ^ (ξ p / 2) = x X ^ ξ p := by
    rw [hinv, ← Real.rpow_add hx0]
    congr 1
    dsimp [tau]
    ring
  let bound := x X ^ ξ p * Real.sqrt (N : ℝ)
  have hstep (start : ℕ) : (((range N).filter
      (fun j => start + h.natAbs * j ∈ deviationSet σ X)).card : ℝ) ≤ bound := by
    have hnatstep : h.natAbs ≠ 0 := Nat.ne_of_gt (Int.natAbs_pos.mpr hh)
    have hfinite := hcount X θ hX3 hθ hθ1
      (fun n hnX hn2X => by simpa only [θ, x] using hcut X hXcut n hnX hn2X)
      start h.natAbs N hnatstep
    calc
      _ ≤ C * (1 / θ ^ 2) * Real.sqrt (N : ℝ) * (Real.log (3 * x X)) ^ 3 := by
        simpa only [x] using hfinite
      _ = ((1 / θ ^ 2) * (C * (Real.log (3 * x X)) ^ 3)) * Real.sqrt N := by ring
      _ ≤ ((1 / θ ^ 2) * x X ^ (ξ p / 2)) * Real.sqrt N :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow (by positivity)) (Real.sqrt_nonneg _)
      _ = bound := by rw [hpower]
  let T := (tripleSet (Aℤ A) N).filter (fun t => tripleQuot t = h)
  let first (t : (ℤ × ℤ) × ℕ) : ℤ := t.1.1
  have hsupp : T.image first ⊆ Aℤ A := by
    intro b hb
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hb
    have ht' := (mem_filter.mp (mem_filter.mp ht).1).1
    exact (mem_product.mp (mem_product.mp ht').1).1
  change (T.card : ℝ) ≤ m A * x X ^ ξ p * Real.sqrt N
  calc
    _ = ∑ b ∈ T.image first, ((T.filter (fun t => first t = b)).card : ℝ) := by
      exact_mod_cast card_eq_sum_card_image first T
    _ ≤ ∑ _ ∈ T.image first, bound := by
      apply sum_le_sum
      intro b _
      obtain ⟨start, hfiber⟩ := first_fiber_progression σ X N A h b hA hh
      exact (Nat.cast_le.mpr hfiber).trans (hstep start)
    _ = ((T.image first).card : ℝ) * bound := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((Aℤ A).card : ℝ) * bound :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsupp))
        (by dsimp [bound, x]; positivity)
    _ = _ := by simp only [Aℤ, card_map, m, bound]; ring

end
end Goldbach.GlobalDeviation
