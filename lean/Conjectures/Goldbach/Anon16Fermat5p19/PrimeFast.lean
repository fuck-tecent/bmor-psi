import Conjectures.Goldbach.Anon16Fermat5p19.PrimeScore

namespace Fermat519.Analytic

def fastInner (p : ℕ) : ℤ :=
  ((List.range' 1 12).map (fun m => if p^m < 8192 then score p m else 0)).sum

def fastGroup (lo hi : ℕ) : ℤ :=
  ((List.range' lo (hi-lo)).map
    (fun p => if (2 ≤ p ∧ p.minFac=p) ∧ p % 19≠1 then fastInner p else 0)).sum

private theorem fastInner_eq (p : ℕ) :
    fastInner p = ∑ m ∈ (Finset.Icc 1 12).filter (fun m => p^m<8192), score p m := by
  rw [Finset.sum_filter, show Finset.Icc 1 12 = Finset.Ico 1 13 from by decide]
  rw [Nat.Ico_eq_range']
  rfl

theorem group_fast_eq (lo hi : ℕ) : groupScore lo hi = fastGroup lo hi := by
  unfold groupScore fastGroup
  rw [Finset.sum_filter, Nat.Ico_eq_range']
  simp_rw [Nat.prime_def_minFac, ← fastInner_eq]
  rfl

end Fermat519.Analytic
