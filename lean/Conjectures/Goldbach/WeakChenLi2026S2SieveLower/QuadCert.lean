import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.QuadValid
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.QuadFeeNat

/-! Sum the rounded costs over ordered triples of intervals. -/
open Finset
namespace Wang2.Tail.Quad

def cell (i j k : ℕ) : ℕ :=
  let y := witness i j k % 512
  if skip i j k y then 0 else feeNat i j k y

private def foldN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => foldN f n + f n

private lemma foldN_eq (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ range n, f i = foldN f n := by
  induction n with
  | zero => simp [foldN]
  | succ n ih => rw [sum_range_succ,ih,foldN]

private theorem exact_cost :
    foldN (fun i => foldN (fun j => foldN (cell i j) (j+1)) (i+1)) 39 =
      4781508151 := by
  decide +kernel

theorem cert :
    (∑ i ∈ range 39, ∑ j ∈ range (i+1), ∑ k ∈ range (j+1), cell i j k) ≤
      4800000000 := by
  simp_rw [foldN_eq]
  exact exact_cost.le.trans (by decide)

end Wang2.Tail.Quad
