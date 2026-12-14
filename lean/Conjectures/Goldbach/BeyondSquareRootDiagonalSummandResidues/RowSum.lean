import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.RowIndex
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.RowDefs

namespace GBDiag.Row

noncomputable section
open Finset GreenTao
open scoped BigOperators

def value (w m r : ℕ) (z : ℕ × ℕ) : ℤ → ℝ :=
  rowDelta (gtW w) r z.1 z.2 (H w m)
    (bal w z.1 m + indH (H w m)) (bal w z.2 m + indH (H w m))

theorem term_modEq {w b c r : ℕ} {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((gtW w : ℤ) * x + b) ≡ ((gtW w : ℤ) * y + c) [ZMOD r] ↔
      term w b x % r = term w c y % r := by
  rw [← term_eq (b := b) hx, ← term_eq (b := c) hy, Int.natCast_modEq_iff]
  rfl

theorem cut_sum {w m n : ℕ} (hw : gtW w ≤ m) (hn : n ≤ 2 * X m) (r : ℕ) :
    delta (gtW w) ^ 2 * cutErr m r n =
      ∑ z ∈ unitPairs w n, value w m r z (time w z n) := by
  let F : ℕ → ℕ → ℝ := fun p q =>
    (r : ℝ) * (if p % r = q % r then truncTheta m p * truncTheta m q else 0) -
      truncTheta m p * truncTheta m q
  have hF : ∀ p q, truncTheta m p = 0 ∨ truncTheta m q = 0 → F p q = 0 := by
    intro p q h
    rcases h with h | h <;> simp [F, h]
  have hE : cutErr m r n = ∑ p ∈ range (n + 1), F p (n - p) := by
    rw [cutErr, Finset.mul_sum, ← sum_sub_distrib]
  rw [hE, slots_sum hw hn F hF, Finset.mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [value, rowDelta, Finset.mul_sum, Finset.mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hx' : 0 ≤ x := le_trans (by decide : (0 : ℤ) ≤ 1) (mem_Icc.mp hx).1
  by_cases hy : time w z n - x ∈ seg (H w m)
  · have hy' : 0 ≤ time w z n - x :=
      le_trans (by decide : (0 : ℤ) ≤ 1) (mem_Icc.mp hy).1
    simp only [term_modEq hx' hy']
    simp only [hy, ite_true, Pi.add_apply, bal, hx, indH, sub_add_cancel, F, term]
    split <;> ring
  · simp [hy, bal, indH]

/-- The row estimate is needed only for the image of one residue class under
the map from an integer sum to its quotient coordinate. -/
def Counts (w m : ℕ) (K : ℝ) : Prop :=
  ∀ z ∈ (unitsOf (gtW w) ×ˢ unitsOf (gtW w)), ∀ S : Finset ℤ, S.card ≤ X m →
    (𝔼 r ∈ primeMods m, ∑ t ∈ S, value w m r z t ^ 2) ≤ K

def block (w m s : ℕ) := (Ioc (X m) (2 * X m)).filter (fun n => n % gtW w = s)

theorem card_block (w m s : ℕ) : (block w m s).card ≤ X m := by
  apply (card_le_card (filter_subset _ (Ioc (X m) (2 * X m)))).trans
  rw [Nat.card_Ioc]
  omega

theorem block_sq {w m s : ℕ} (hw : gtW w ≤ m) (hs : s < gtW w) {K : ℝ}
    (hrow : Counts w m K) :
    (𝔼 r ∈ primeMods m, ∑ n ∈ block w m s, (delta (gtW w) ^ 2 * cutErr m r n) ^ 2) ≤
      ((unitPairs w s).card : ℝ) ^ 2 * K := by
  have hmod : ∀ n ∈ block w m s, n % gtW w = s % gtW w := fun _ h =>
    (mem_filter.mp h).2.trans (Nat.mod_eq_of_lt hs).symm
  calc
    _ ≤ 𝔼 r ∈ primeMods m, ∑ n ∈ block w m s, ((unitPairs w s).card : ℝ) *
        ∑ z ∈ unitPairs w s, value w m r z (time w z n) ^ 2 := by
      refine expect_le_expect fun r _ => sum_le_sum fun n hn => ?_
      have he : unitPairs w n = unitPairs w s := by simp only [unitPairs, hmod n hn]
      rw [cut_sum hw (mem_Ioc.mp (mem_filter.mp hn).1).2 r, he]
      simpa using sum_mul_sq_le_sq_mul_sq (unitPairs w s) (fun _ => (1 : ℝ))
        (fun z => value w m r z (time w z n))
    _ = ((unitPairs w s).card : ℝ) * ∑ z ∈ unitPairs w s,
        𝔼 r ∈ primeMods m, ∑ n ∈ block w m s, value w m r z (time w z n) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← expect_sum_comm, mul_expect]
      refine expect_congr rfl fun r _ => ?_
      rw [sum_comm]
    _ ≤ ((unitPairs w s).card : ℝ) * ∑ _z ∈ unitPairs w s, K := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun z hz => ?_) (by positivity)
      have hj : Set.InjOn (time w z) ↑(block w m s) :=
        fun n hn m hm => time_inj hz (hmod n hn) (hmod m hm)
      have h := hrow z (mem_filter.mp hz).1 ((block w m s).image (time w z))
        (card_image_le.trans (card_block _ _ _))
      simpa only [sum_image hj] using h
    _ = _ := by rw [sum_const, nsmul_eq_mul, sq, mul_assoc]

theorem all_sq {w m : ℕ} (hw : gtW w ≤ m) {K : ℝ} (hrow : Counts w m K) :
    delta (gtW w) ^ 4 * (𝔼 r ∈ primeMods m,
      ∑ n ∈ Ioc (X m) (2 * X m), cutErr m r n ^ 2) ≤
      (∑ s ∈ range (gtW w), ((unitPairs w s).card : ℝ) ^ 2) * K := by
  have hw' : 0 < gtW w := TZPS.primorial_pos w
  have he : ∀ r : ℕ, delta (gtW w) ^ 4 *
      (∑ n ∈ Ioc (X m) (2 * X m), cutErr m r n ^ 2) =
      ∑ s ∈ range (gtW w), ∑ n ∈ block w m s, (delta (gtW w) ^ 2 * cutErr m r n) ^ 2 := by
    intro r
    have ht : ∀ n ∈ Ioc (X m) (2 * X m), n % gtW w ∈ range (gtW w) :=
      fun n _ => mem_range.mpr (Nat.mod_lt n hw')
    unfold block
    rw [sum_fiberwise_of_maps_to (g := fun n => n % gtW w) ht, Finset.mul_sum]
    exact sum_congr rfl fun n _ => by ring
  simp_rw [mul_expect, he]
  rw [expect_sum_comm, Finset.sum_mul]
  exact sum_le_sum fun s hs => block_sq hw (mem_range.mp hs) hrow

end
end GBDiag.Row
