import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenGridCharge

/-!
A lower cut can be raised one short interval at a time. Each loss
has a genuine prime divisor in that interval. The data used here
are exact counts, without smooth weights or distribution assumptions.
-/
noncomputable section
namespace ChenMass
open Finset Grid
open scoped Classical

def picked (N : ℕ) (x : ℝ) : Finset ℕ :=
  (range N).filter fun p => p.Prime ∧ ¬ p ∣ N ∧
    ∀ q : ℕ, q.Prime → q ∣ N-p → (N:ℝ)^x ≤ (q:ℝ)

def bill (N : ℕ) (a x y : ℝ) : ℝ :=
  ∑ p ∈ picked N a, ((interval N (N-p) x y).card:ℝ)

theorem bill_le_mark {N : ℕ} (hN : 1 < N) {a z : ℝ} (hz : z < a) (x y : ℝ) :
    bill N a x y ≤ markCount N z x y := by
  unfold bill markCount
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
  intro p hp
  obtain ⟨h, hp, hnd, hall⟩ := mem_filter.mp hp
  apply mem_filter.mpr
  refine ⟨h,hp,hnd,fun q hq hd => ?_⟩
  have hN' : (1:ℝ) < N := by exact_mod_cast hN
  exact (Real.rpow_lt_rpow_of_exponent_lt hN' hz).trans_le (hall q hq hd)

theorem one_cut {N : ℕ} (hN : 1 < N) {z x : ℝ} (hz : z < x) (y : ℝ) :
    ((picked N x).card:ℝ) ≤ ((picked N y).card:ℝ) + markCount N z x y := by
  let A := picked N x
  let B := picked N y
  have hs : (∑ _p ∈ A, (1:ℝ)) ≤ ∑ p ∈ A,
      ((if p ∈ B then (1:ℝ) else 0) + ((interval N (N-p) x y).card:ℝ)) := by
    apply sum_le_sum
    intro p hp
    by_cases h : p ∈ B
    · rw [ite_eq_left h]
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    rw [ite_eq_right h,zero_add]
    obtain ⟨hm,hp',hd,hl⟩ := mem_filter.mp hp
    have he : ¬ ∀ q : ℕ, q.Prime → q ∣ N-p → (N:ℝ)^y ≤ (q:ℝ) :=
      fun hu => h (mem_filter.mpr ⟨hm,hp',hd,hu⟩)
    push Not at he
    obtain ⟨q,hq,hdiv,hu⟩ := he
    have hn := (Nat.sub_pos_of_lt (mem_range.mp hm)).ne'
    have hmem : q ∈ interval N (N-p) x y :=
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,hdiv,hn⟩, hl q hq hdiv, hu⟩
    exact_mod_cast (show 1 ≤ (interval N (N-p) x y).card from
      card_pos.mpr ⟨q,hmem⟩)
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    mul_one, mul_one] at hs
  refine hs.trans (add_le_add (Nat.cast_le.mpr (card_le_card ?_)) (bill_le_mark hN hz x y))
  exact fun _ h => (mem_filter.mp h).2

theorem raised {N : ℕ} (hN : 1 < N) :
    ((picked N (9/100)).card:ℝ) ≤ ((picked N (1/10)).card:ℝ) +
      ∑ i ∈ range 100, charge N (first i) := by
  have aux (m : ℕ) (hm : m ≤ 100) :
      ((picked N (unit (front 0))).card:ℝ) ≤ ((picked N (unit (front m))).card:ℝ) +
        ∑ i ∈ range m, charge N (first i) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h := cell (validFirst m hm)
      have he := one_cut hN h.low (unit (front (m+1)))
      rw [sum_range_succ]
      refine (ih (Nat.le_of_succ_le hm)).trans ?_
      rw [add_comm (∑ i ∈ range m, _), ← add_assoc]
      exact add_le_add_left he _
  rw [← start, ← one_tenth]
  exact aux 100 le_rfl

theorem bill_subadd (N : ℕ) (a x y w : ℝ) :
    bill N a x w ≤ bill N a x y + bill N a y w := by
  unfold bill
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p _
  have sub : interval N (N-p) x w ⊆ interval N (N-p) x y ∪ interval N (N-p) y w := by
    intro q hq
    obtain ⟨hm,hl,hu⟩ := mem_filter.mp hq
    rcases lt_or_ge (q:ℝ) ((N:ℝ)^y) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,hl,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hm,h,hu⟩)
  exact_mod_cast (card_le_card sub).trans (card_union_le _ _)

theorem paid {N : ℕ} (hN : 1 < N) :
    bill N (1/10) (1/10) (1/3) ≤ ∑ i ∈ range 700, charge N (second i) := by
  have aux (m : ℕ) :
      bill N (1/10) (unit (edge 0)) (unit (edge m)) ≤
        ∑ i ∈ range m, charge N (second i) := by
    induction m with
    | zero =>
      have he (n : ℕ) : interval N n (unit (edge 0)) (unit (edge 0)) = ∅ := by
        ext p
        simp only [interval, mem_filter, notMem_empty, iff_false]
        exact fun h => h.2.2.not_ge h.2.1
      simp [bill,he]
    | succ m ih =>
      rw [sum_range_succ]
      exact (bill_subadd N _ _ (unit (edge m)) _).trans
        (add_le_add ih (bill_le_mark hN (second_z m) _ _))
  simpa only [initial, Grid.last] using aux 700

end ChenMass
end
