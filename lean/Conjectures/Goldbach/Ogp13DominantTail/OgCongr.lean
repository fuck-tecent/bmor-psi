import Conjectures.Goldbach.Ogp13DominantTail.OgInput

namespace OG
open Finset

theorem pre_congr {P : List ℤ} {l r : ℤ} {d : ℕ} {c v : Data} {α : ℝ} {u u' : ℕ → ℂ}
    (he : ∀ n < cap (width P c), u n = u' n) :
    Pre (P,l,r,d,c,v) α u ↔ Pre (P,l,r,d,c,v) α u' := by
  simp only [Pre]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · refine forall_congr' fun i => forall_congr' fun hi => ?_
    rw [he i (hi.trans_le (le_cap P c))]
  · refine forall_congr' fun n => forall_congr' fun hn => ?_
    have hnk : n + c.length < cap (width P c) := by omega
    have hsum : (∑ i ∈ range c.length, val α (c.getD i []) * u (n+i)) =
        ∑ i ∈ range c.length, val α (c.getD i []) * u' (n+i) := by
      refine sum_congr rfl fun i hi => ?_
      rw [he _ ((Nat.add_lt_add_left (mem_range.mp hi) n).trans hnk)]
    rw [he _ hnk, hsum]

theorem witness_congr {mode M K : ℕ} {f g : ℕ → ℂ}
    (he : ∀ n < bound K, f n = g n) :
    Witness mode M K f ↔ Witness mode M K g := by
  simp (config := { contextual := true }) only [Witness, Block, he]

theorem match_congr {mode M K : ℕ} {u u' : ℕ → ℂ}
    (he : ∀ n < cap K, u n = u' n) :
    Match mode M K u ↔ Match mode M K u' := by
  have h (r : ℕ) (hr : r < AP.period K) :
      Witness mode M K (sub u K r) ↔ Witness mode M K (sub u' K r) :=
    witness_congr fun n hn => he _ (idx_lt hr hn)
  unfold Match
  split
  · exact exists_congr fun r => and_congr_right (h r)
  · exact forall_congr' fun r => forall_congr' (h r)

end OG
