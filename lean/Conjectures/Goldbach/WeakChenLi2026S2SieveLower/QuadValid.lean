import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.QuadTest
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.QuadWitness

/-! A full check of the proposed placements, including boxes of zero mass. -/
namespace Wang2.Tail.Quad

private def allN (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => allN f n && f n

private lemma of_allN {n : ℕ} {f : ℕ → Bool} (h : allN f n = true)
    {i : ℕ} (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allN, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with heq | hlt
    · exact heq.symm ▸ h.2
    exact ih h.1 hlt

private def good (i j k : ℕ) : Bool :=
  let m := witness i j k
  valid i j k (m % 512) (m / 4096) (m / 512 % 8)

private theorem verified :
    allN (fun i => allN (fun j => allN (good i j) (j+1)) (i+1)) 39 = true := by
  decide +kernel

theorem valid_witness (i j k : ℕ) (hi : i < 39) (hj : j ≤ i) (hk : k ≤ j) :
    let m := witness i j k
    valid i j k (m % 512) (m / 4096) (m / 512 % 8) = true := by
  exact of_allN (of_allN (of_allN verified hi) (Nat.lt_succ_of_le hj)) (Nat.lt_succ_of_le hk)

end Wang2.Tail.Quad
