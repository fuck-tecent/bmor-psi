import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Intervals
open Finset
namespace Estermann

theorem join_rows (F : ℕ → ℝ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ x ∈ Ioc a c, F x = (∑ x ∈ Ioc a b, F x) + ∑ x ∈ Ioc b c, F x := by
  have hu : Ioc a c = Ioc a b ∪ Ioc b c := by
    ext x
    simp only [mem_Ioc,mem_union]
    omega
  rw [hu, sum_union]
  exact disjoint_left.mpr fun x h1 h2 => (mem_Ioc.mp h2).1.not_ge (mem_Ioc.mp h1).2

theorem tile_rows (F : ℕ → ℝ) {base N w : ℕ} (hw : 0 < w) (A B : ℝ) (hA : 0 ≤ A)
    (short : ∀ L d : ℕ, base ≤ L → L+d ≤ base+N → d ≤ w →
        |∑ x ∈ Ioc L (L+d), F x| ≤ A + B*d) :
    |∑ x ∈ Ioc base (base+N), F x| ≤ (1 + (↑(N/w):ℝ))*A + B*N := by
  have go (n : ℕ) (hn : n ≤ N) :
      |∑ x ∈ Ioc base (base+n), F x| ≤ (1+(↑(n/w):ℝ))*A+B*n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hs : n ≤ w
      · exact (short base n le_rfl (by omega) hs).trans (by
          nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (n/w)) hA])
      · let d := n-w
        have he : d+w=n := by dsimp [d]; omega
        have hd : d<n := by omega
        have hpre := ih d hd (by omega)
        have hlast := short (base+d) w (by omega) (by omega) le_rfl
        have hdiv : n/w = d/w+1 := he ▸ Nat.add_div_right d hw
        have heR : (d:ℝ)+w=n := by exact_mod_cast he
        rw [join_rows F (show base ≤ base+d by omega) (show base+d ≤ base+n by omega)]
        have he' : base+d+w=base+n := by omega
        rw [he'] at hlast
        rw [hdiv, Nat.cast_add, Nat.cast_one]
        exact (abs_add_le ..).trans (by linarith [add_le_add hpre hlast, congrArg (B * ·) heR])
  exact go N le_rfl

end Estermann
