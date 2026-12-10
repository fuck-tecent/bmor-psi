import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.ExactCharacter
open scoped Topology Classical
open ArithmeticFunction GoldbachDensityProgression GouExactCharacter
namespace GouNoncoprime
noncomputable section

def convolution (N:ℕ) : ℝ := ∑m∈Finset.range (N+1),vonMangoldt m*vonMangoldt (N-m)

theorem mangoldt_le_log {N m:ℕ} (hN:0<N) (hm:m ≤ N) : vonMangoldt m ≤ Real.log N := by
  by_cases hz:m=0
  · subst m
    simp only [ArithmeticFunction.map_zero]
    exact Real.log_nonneg (by exact_mod_cast hN)
  · exact (vonMangoldt_le_log (n:=m)).trans (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz) (by exact_mod_cast hm))

theorem convolution_difference (N:ℕ) (hN:0<N) :
    0 ≤ convolution N-coprimeConvolution N ∧
    convolution N-coprimeConvolution N ≤ Real.log N*(Real.log N/Real.log 2*Real.log N) := by
  have he:convolution N-coprimeConvolution N=
      ∑m∈Finset.range (N+1),if (N-m).Coprime N then 0 else vonMangoldt m*vonMangoldt (N-m):=by
    rw [convolution,coprimeConvolution,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    split_ifs <;> ring
  rw [he]
  constructor
  · apply Finset.sum_nonneg
    intro m hm
    split_ifs <;> positivity [vonMangoldt_nonneg (n:=m),vonMangoldt_nonneg (n:=N-m)]
  · calc
      _ ≤ ∑m∈Finset.range (N+1),Real.log N*(if (N-m).Coprime N then 0 else vonMangoldt (N-m)) := by
        apply Finset.sum_le_sum
        intro m hm
        split_ifs
        · simp
        · exact mul_le_mul_of_nonneg_right (mangoldt_le_log hN (by simpa using Finset.mem_range.mp hm)) vonMangoldt_nonneg
      _ = Real.log N*(∑n∈Finset.range (N+1),if n.Coprime N then 0 else vonMangoldt n) := by
        rw [← Finset.mul_sum]
        congr 1
        exact Finset.sum_range_reflect (fun n=>if n.Coprime N then 0 else vonMangoldt n) (N+1)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg (by exact_mod_cast hN))
        have hh:=sum_vonMangoldt_not_coprime_le_logs N N hN hN
        simpa [Finset.sum_filter,ite_not] using hh

end
end GouNoncoprime
