import Conjectures.Legendre.SplitPrimeMassManySquareWindows.Average
import Conjectures.Legendre.SplitPrimeMassManySquareWindows.Short

noncomputable section
namespace SplitFive
open Finset Real Filter

lemma cap : ∀ᶠ n : ℕ in atTop, W n ≤ 129*(n:ℝ) := by
  filter_upwards [ModFiveSieve.short,eventually_ge_atTop 4] with n h hn
  have h1 : n ≤ n^2 := Nat.le_self_pow (by decide) n
  have h2 : n^2+2*n ≤ n^4 := by
    nlinarith [Nat.pow_le_pow_right (show 0 < n by omega) (show 3 ≤ 4 by decide),
      Nat.mul_le_mul_left (n^2) hn]
  have h3 := h _ _ h1 (Nat.le_add_right (n^2) (2*n)) h2
  push_cast at h3
  refine le_trans (b := ∑ p ∈ (Ioc (n^2) (n^2+2*n)).filter Nat.Prime, log p) ?_ ?_
  · apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩
    · exact fun p _ _ => log_natCast_nonneg p
  · linarith [Nat.cast_nonneg (α := ℝ) n]

theorem many : ∃ c : ℝ, 0 < c ∧ ∃ M₀ : ℕ, ∀ (M : ℕ), M₀ ≤ M →
    c*(M:ℝ) ≤ (((Ico M (2*M)).filter fun (n : ℕ) => (n:ℝ)/2 ≤ W n).card : ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp cap
  refine ⟨1/1032,by norm_num,eventually_atTop.mp ?_⟩
  filter_upwards [mean.eventually (lt_mem_nhds (show (5:ℝ)/4 < 3/2 by norm_num)),
    eventually_ge_atTop N, eventually_gt_atTop 0] with M h hN' hM
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hx : (5:ℝ)/4 * (M:ℝ)^2 < ∑ n ∈ Ico M (2*M), W n :=
    (lt_div_iff₀ (sq_pos_of_pos hm)).mp h
  have hb : (∑ n ∈ Ico M (2*M), W n) ≤ ∑ n ∈ Ico M (2*M),
      ((M:ℝ) + if (n:ℝ)/2 ≤ W n then 258*(M:ℝ) else 0) := by
    refine sum_le_sum fun n hn => ?_
    obtain ⟨hn₁,hn₂⟩ := mem_Ico.mp hn
    have hu : (n:ℝ) < 2*M := by exact_mod_cast hn₂
    split_ifs with hg
    · linarith [hN n (hN'.trans hn₁)]
    · linarith
  rw [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,Nat.card_Ico,
    show 2*M-M=M by omega,sum_const,nsmul_eq_mul] at hb
  apply le_of_mul_le_mul_right _ hm
  linarith

end SplitFive
