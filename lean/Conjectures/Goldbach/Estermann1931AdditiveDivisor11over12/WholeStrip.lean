import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.DyadicStrip
import Mathlib.Data.Nat.Log
open Finset
namespace Estermann
noncomputable section

theorem sum_scales (F : ℕ → ℝ) (T : ℕ) (E : ℝ) (hE : 0 ≤ E)
    (block : ∀ t : ℕ, 0 < t → t ≤ T → |∑ x ∈ Ioc (t/2) t, F x| ≤ E) :
    |∑ x ∈ Ioc 0 T, F x| ≤ (1+(Nat.log 2 T:ℝ))*E := by
  have go (n : ℕ) (hn : n ≤ T) : |∑ x ∈ Ioc 0 n, F x| ≤ (1+(Nat.log 2 n:ℝ))*E := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hz : n=0
      · subst n; simpa using hE
      have h1 := block n (by omega) hn
      by_cases hone : n=1
      · subst n; simpa using h1
      have h0 := ih (n/2) (by omega) (by omega)
      rw [join_rows F (Nat.zero_le (n/2)) (by omega : n/2 ≤ n), Nat.log_of_one_lt_of_le
        (by decide : 1<2) (by omega : 2≤n), Nat.cast_add,Nat.cast_one]
      exact (abs_add_le ..).trans (by linarith [add_le_add h0 h1])
  exact go T le_rfl

theorem prefix_strip {q f K A B T : ℕ} {V : ℝ} (hq : 0 < q) (hf : 0 < f) (hK : 0 < K)
    (hAB : A ≤ B) (hT : T^2 ≤ B) (hV : 0 ≤ V) (boxes : BoxControl q f V) :
    |∑ x ∈ Ioc 0 T, stripRow q f A B x| ≤ (1+(Nat.log 2 T:ℝ)) *
      ((1+(K:ℝ)+(T:ℝ)/q)*V + (2*(T:ℝ)+3*(B:ℝ)/K)*(f/q:ℝ)) := by
  apply sum_scales _ _ _ (by positivity)
  intro t ht htT
  let X := t/2+1
  let N := t-t/2
  have hX : 0 < X := by dsimp [X]; omega
  have hXt : X ≤ t := by dsimp [X]; omega
  have hRT : (X:ℝ) ≤ T := by exact_mod_cast hXt.trans htT
  have hN : N ≤ X := by dsimp [N,X]; omega
  have hh := dyadic_strip (N:=N) hq hf hX hK hAB hN
    ((Nat.pow_le_pow_left (hXt.trans htT) 2).trans hT) hV boxes
  have hbot : X-1=t/2 := by dsimp [X]
  have htop : X-1+N=t := by dsimp [N,X]; omega
  rw [htop,hbot] at hh
  exact hh.trans (by gcongr)

end
end Estermann
