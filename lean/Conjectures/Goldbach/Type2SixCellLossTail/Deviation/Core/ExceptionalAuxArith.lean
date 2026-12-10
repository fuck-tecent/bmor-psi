import Mathlib
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612

/-
Isolated core candidate v2. Original goldbach-frontier b9a1090c996159da138958e0939535a836e49d63 authors/contributors; Apache-2.0.
Exact original declaration ranges and unchanged proof bodies are bound by candidate-v2-manifest.json. Not compiled.
-/

namespace Goldbach.Exc
open Finset
open scoped Classical

theorem norm_vM (m : ℕ) : ‖vM m‖ = ArithmeticFunction.vonMangoldt m := by
  unfold vM
  exact Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg

theorem sum_vM_sq_le (N : ℕ) :
    ∑ m ∈ Icc 1 N, ‖vM m‖ ^ 2 ≤ (Real.log 4 + 4) * N * Real.log N := by
  have hIcc : Icc 1 N = Ioc 0 N := by
    ext m
    simp only [mem_Icc, mem_Ioc]
    omega
  have hpsi : ∑ m ∈ Icc 1 N, ArithmeticFunction.vonMangoldt m = Chebyshev.psi N := by
    rw [Chebyshev.psi, Nat.floor_natCast, hIcc]
  have hpsile : Chebyshev.psi N ≤ (Real.log 4 + 4) * N :=
    Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N)
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  calc ∑ m ∈ Icc 1 N, ‖vM m‖ ^ 2
      ≤ ∑ m ∈ Icc 1 N, ArithmeticFunction.vonMangoldt m * Real.log N := by
        refine Finset.sum_le_sum (fun m hm => ?_)
        rw [mem_Icc] at hm
        rw [norm_vM, sq]
        have h1 : ArithmeticFunction.vonMangoldt m ≤ Real.log N :=
          ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hm.2))
        exact mul_le_mul_of_nonneg_left h1 ArithmeticFunction.vonMangoldt_nonneg
    _ = Chebyshev.psi N * Real.log N := by rw [← Finset.sum_mul, hpsi]
    _ ≤ (Real.log 4 + 4) * N * Real.log N := mul_le_mul_of_nonneg_right hpsile hlogN

theorem addCount_vM_re_le {N n : ℕ} (hN : 1 ≤ N)
    (hnp : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) :
    (addCount vM vM N n).re ≤ 4 * Real.sqrt N * (Real.log N) ^ 2 := by
  unfold addCount
  refine (re_sum_vM_mul _ (fun m => n - m)).trans_le ?_
  refine pair_sum_le hN _ (fun m => n - m) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    omega
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    show 0 < n - m ∧ n - m ≤ N
    omega
  · intro m₁ h₁ m₂ h₂ h
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at h₁ h₂
    have h' : n - m₁ = n - m₂ := h
    omega
  · intro m hm hpq
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    exact hnp ⟨m, n - m, hpq.1, hpq.2, by omega⟩

theorem card_sumFailures_le (X : ℕ) : ((sumFailures X).card : ℝ) ≤ (X : ℝ) + 1 := by
  have hsub : sumFailures X ⊆ Icc X (2 * X) := fun n hn => by
    rw [mem_sumFailures] at hn
    exact Finset.mem_Icc.mpr hn.1
  have h := Finset.card_le_card hsub
  rw [Nat.card_Icc] at h
  have h' : (sumFailures X).card ≤ X + 1 := by omega
  exact_mod_cast h'

end Goldbach.Exc
