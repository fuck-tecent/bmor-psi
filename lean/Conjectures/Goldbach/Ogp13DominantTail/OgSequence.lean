import Conjectures.Goldbach.Ogp13DominantTail.OgInput
import Conjectures.Goldbach.Ogp13DominantTail.OgMatrix

namespace OG
open Polynomial Finset

theorem seq_alg {P : List ℤ} {α : ℝ} {d : ℕ} {c v : Data} {u : ℕ → ℝ}
    (hp : Irreducible (poly P)) (ha : val α P = 0) (hd : 0 < d) (hu : Rec α d c v u)
    (K r n : ℕ) : IsAlgebraic ℚ (seq u K r n) := by
  have hα : IsAlgebraic ℚ (α : ℂ) := by
    refine ⟨poly P, hp.ne_zero, ?_⟩
    simpa only [poly, map_sum, map_mul, map_pow, map_intCast, aeval_X, val] using ha
  have hv (t : List ℤ) : IsIntegral ℚ (val α t) := by
    unfold val
    exact IsIntegral.sum _ fun i _ => (isIntegral_intCast _).mul (hα.isIntegral.pow i)
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h (m : ℕ) : IsIntegral ℚ (u m : ℂ) := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      have ht : IsIntegral ℚ ((d:ℂ) * u m) := by
        by_cases hm : m < c.length
        · rw [hu.1 m hm]
          exact hv _
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hm)
        rw [hu.2]
        exact IsIntegral.sum _ fun i hi =>
          (hv _).mul (ih _ (Nat.add_lt_add_left (mem_range.mp hi) k))
      simpa only [inv_mul_cancel_left₀ hd'] using (isIntegral_natCast d).inv.mul ht
  exact (h (K + r + AP.period K * n)).isAlgebraic

theorem pre_eq {P : List ℤ} {l r : ℤ} {d : ℕ} {c v : Data} {α : ℝ}
    {u : ℕ → ℝ} {w : ℕ → ℂ} (hd : 0 < d) (hu : Rec α d c v u)
    (hw : Pre (P,l,r,d,c,v) α w) :
    ∀ n < cap (width P c), w n = (u n : ℂ) := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    apply mul_left_cancel₀ hd'
    by_cases hi : n < c.length
    · exact (hw.2.1 n hi).trans (hu.1 n hi).symm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hi)
    rw [hw.2.2 m (by omega), hu.2]
    refine sum_congr rfl fun i h => ?_
    have hit := Nat.add_lt_add_left (mem_range.mp h) m
    rw [ih _ hit (hit.trans hn)]

end OG
