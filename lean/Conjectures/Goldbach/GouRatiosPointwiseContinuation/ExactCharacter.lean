import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.CharacterSeries
open scoped Topology Classical
open Complex Real Set Filter MeasureTheory GoldbachDensity GouSmoothedBounds GouMellinSelector GouAveraging GouInductionIntegrated GouCharacterSeries
namespace GouExactCharacter
noncomputable section

def coprimeConvolution (N:ℕ) : ℝ := ∑m∈Finset.range (N+1),
  if (N-m).Coprime N then ArithmeticFunction.vonMangoldt m*ArithmeticFunction.vonMangoldt (N-m) else 0

theorem pair_selector (N m n:ℕ) (hN:0<N) :
    (if n.Coprime N ∧ N∣m+n then (N.totient:ℂ) else 0)*
      (ArithmeticFunction.vonMangoldt m:ℂ)*(ArithmeticFunction.vonMangoldt n:ℂ)*
      (GouExactSelector.select (((m+n:ℕ):ℝ)/N):ℂ)=
    if m+n=N then (N.totient:ℂ)*(if n.Coprime N then (ArithmeticFunction.vonMangoldt m:ℂ)*(ArithmeticFunction.vonMangoldt n:ℂ) else 0) else 0 := by
  have hh:=GouExactSelector.select_multiple (m:=m) (n:=n) hN
  have hz:=congrArg (fun x:ℝ=>if n.Coprime N then (N.totient:ℂ)*(ArithmeticFunction.vonMangoldt m:ℂ)*(ArithmeticFunction.vonMangoldt n:ℂ)*(x:ℂ) else 0) hh
  split_ifs at hz ⊢ <;> simp_all <;> ring

theorem pair_tsum (N:ℕ) (c:ℕ→ℕ→ℂ) :
    (∑'k:ℕ×ℕ,if k.1+k.2=N then c k.1 k.2 else 0)=∑m∈Finset.range (N+1),c m (N-m) := by
  rw [tsum_eq_sum (s:=Finset.HasAntidiagonal.antidiagonal N) (fun k hk=>if_neg (by simpa only [Finset.HasAntidiagonal.mem_antidiagonal] using hk))]
  simp only [Finset.sum_ite_of_true (fun k hk=>Finset.HasAntidiagonal.mem_antidiagonal.mp hk)]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun m n=>c m n) N

theorem exact_character_average (N:ℕ) [NeZero N] (hN:32 ≤ N) :
    average (fun p=>fullPairs N (scaled N (freq p)))=(N.totient:ℂ)*(coprimeConvolution N:ℂ) := by
  rw [full_average_series N hN]
  simp_rw [pair_selector N _ _ (NeZero.pos N)]
  rw [pair_tsum N (fun m n=>(N.totient:ℂ)*(if n.Coprime N then (ArithmeticFunction.vonMangoldt m:ℂ)*(ArithmeticFunction.vonMangoldt n:ℂ) else 0)),← Finset.mul_sum]
  congr 1
  unfold coprimeConvolution
  push_cast
  apply Finset.sum_congr rfl
  intro m hm
  split_ifs <;> simp

end
end GouExactCharacter
