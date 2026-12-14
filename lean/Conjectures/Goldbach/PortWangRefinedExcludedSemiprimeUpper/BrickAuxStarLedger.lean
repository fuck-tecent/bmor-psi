import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarFeeNat
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarTriGeom
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarFiveGeom

/- BrickAuxStarLedger -/
section

/-! Validity and cost are evaluated together. An invalid hint is charged
one unit, so a total below one automatically certifies all hints. -/
open Finset
namespace EXBrick.Star

def tab (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => tab f n + f n

theorem tab_eq (f : ℕ → ℕ) (n : ℕ) : tab f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [tab]
  | succ n ih => rw [tab, ih, sum_range_succ]

theorem tab_le {f : ℕ → ℕ} {i n : ℕ} (hi : i < n) : f i ≤ tab f n := by
  rw [tab_eq]
  exact single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)

def Ledger (f : ℕ → ℕ) (a b total : ℕ) : Prop := tab f b = tab f a + total

theorem ledger {f : ℕ → ℕ} {a w b : ℕ}
    (h : tab (fun i => f (a+i)) w = b) : Ledger f a (a+w) b := by
  unfold Ledger
  rw [← h]
  clear h
  induction w with
  | zero => simp [tab]
  | succ w ih => rw [Nat.add_succ,tab,tab,ih,add_assoc]

theorem Ledger.join {f : ℕ → ℕ} {a b c d e : ℕ}
    (h : Ledger f a b d) (j : Ledger f b c e) : Ledger f a c (d+e) := by
  unfold Ledger at *
  rw [j,h,add_assoc]

theorem Ledger.done {f : ℕ → ℕ} {n b : ℕ} (h : Ledger f 0 n b) : tab f n = b := by
  simpa [Ledger,tab] using h

def Tri.record (lo : ℕ → ℕ) (i j m : ℕ) : ℕ :=
  if valid lo i j m then cell lo i j (m % 2048) else 10^12

def Tri.row (lo : ℕ → ℕ) (hint : ℕ → ℕ → ℕ) (i : ℕ) : ℕ :=
  tab (fun j => record lo i j (hint i j)) (i+1)

def Five.record (lo : ℕ → ℕ) (i j k l m : ℕ) : ℕ :=
  if valid lo i j k l m then cell lo i j k l (m % 2048) else 10^12

def Five.row (lo : ℕ → ℕ) (hint : ℕ → ℕ → ℕ → ℕ → ℕ) (i : ℕ) : ℕ :=
  tab (fun j => tab (fun k => tab
    (fun l => record lo i j k l (hint i j k l)) (k+1)) (j+1)) (i+1)

end EXBrick.Star

end
