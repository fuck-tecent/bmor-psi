import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.SievePass

/-! Conversion of the matched weighted estimate to a count of starting positions. -/

namespace FixedCluster
open Finset Filter
noncomputable section

theorem Pass.count {X K k U B a b m : ℕ} {C ε δ c : ℝ} {E : Finset ℕ}
    (p : Pass X K k U B C ε δ) (ha : a ∈ Icc X (2*X))
    (hb : b ∈ wheelShifts K (cut X) a)
    (hE : E ⊆ Icc X (2*X)) (hz : (scale X)^998 ≤ (E.card:ℝ))
    (hmod : ∀ N ∈ E, N % wh X = a % wh X) (hm : 1 ≤ m)
    (hc : 0 < c) (hval : c * cost K * k = 1) (hlog : 40 ≤ c^2 * (lg X : ℝ))
    (q : Score X (cut X) (lev X) (PrimeMid.radius X) (leftRoots K U) C ε (100*k))
    (right : ∀ ι : Fin k ↪ Fin K,
      Nonempty (Score X (cut X) (lev X) (PrimeMid.radius X) (rightRoots U ι) C ε (100*m))) :
    E.card * (block X b).card ≤
      (∑ N ∈ E, ((block X b).filter fun n => m ≤ (pairHits K U N n).card).card)
        * (lg X)^(B+1) := by
  obtain ⟨ι,g,hg,hp,hg'⟩ := p.choose ha hb q
  obtain ⟨w⟩ := right ι
  have hw := p.reflect_sum hb hE hz hmod hm q ι w g hg hp hg'
  let S := block X b
  let P := fun N n => m ≤ (pairHits K U N n).card
  let wt := fun (N n : ℕ) => g n * w.f ((N:ℤ)-n)
  let mass := ∑ N ∈ E, ∑ n ∈ S.filter (P N), wt N n
  refine deweight_count_nat S E P wt hc ?_ ?_
  · have hpos : 0 ≤ cost K := by unfold cost; positivity
    calc
      _ ≤ c * E.card * (cost K * ∑ n ∈ S, g n) :=
        mul_le_mul_of_nonneg_left hg' (by positivity)
      _ = c * cost K * ((E.card:ℝ) * ∑ n ∈ S, g n) := by ring
      _ ≤ c * cost K * (k * mass) := mul_le_mul_of_nonneg_left hw (by positivity)
      _ = mass := by rw [← mul_assoc,hval,one_mul]
  · intro N _
    have h4 := p.r.fourth (wheelShifts_lt hb) ι q.base w.base hg N
    refine h4.trans ?_
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [Nat.cast_pow, pow_succ' (lg X : ℝ) B, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hlog (by positivity)

end
end FixedCluster
