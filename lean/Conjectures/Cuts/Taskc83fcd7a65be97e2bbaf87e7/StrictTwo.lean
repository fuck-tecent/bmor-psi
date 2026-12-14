import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Strict
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Edges2

/-!
Strict endpoints for the powers of two.  The four fine moments and three
coarsened moments use the layout of Task526c9b49614d44d25300ea64.EngineB10.
All row operations and coarse enclosures are those of its Edges2.
The eighth power is identically zero below 37^8.
-/
noncomputable section

namespace QuadAP
open Finset Ap2PowBoxes Ap2PowShortInt Ap2PowCoarsePair
open Ap2PowLogShort Ap2PowWheelCertificate Ap2PowBinTransfer Ap2PowEdges

def strictRow (R q B k a J : ℕ) : Box :=
  ⟨(row R q B k a J).lo, (row R q B k a (J - 1)).hi⟩

def strictPair (R s q B p r a J : ℕ) : Box :=
  ⟨(rowPair R s q B p r a J).lo, (rowPair R s q B p r a (J - 1)).hi⟩

def strictCoarseExact (R q B a J : ℕ) : Box :=
  add (add (times (coeff 0) (strictRow R q B 1 a J))
    (add (times (coeff 1) (strictRow R q B 2 a J))
      (add (times (coeff 2) (strictRow R q B 3 a J)) (times (coeff 3) (strictRow R q B 4 a J)))))
    (add (times (coeff 4) (strictPair R 4 q B 4 1 a J))
      (add (times (coeff 5) (strictPair R 16 q B 4 2 a J)) (times (coeff 6) (strictPair R 64 q B 4 3 a J))))

def powerMoment (q B a x k : ℕ) : ℝ :=
  ∑ n ∈ (range (x + 1)).filter (fun n => n % q = a % q), Real.log n * (atoms B ^ k) n

theorem strictRow_ok {R q B k a x J : ℕ} (hR : 0 < R) (hk : 0 < k) (hB : 1 ≤ B)
    (hx : 0 < x) (hJ : 0 < J)
    (hl : Real.log x < (J : ℝ) / R) (hu : (J : ℝ) / R ≤ Real.log ((x : ℝ) + 1)) :
    Contains (strictRow R q B k a J) (R * powerMoment q B a x k) := by
  have e : (range (J + 1)).filter (fun i => i + k ≤ J) = range (J + 1 - k) := by
    ext i; simp only [mem_range, mem_filter]; omega
  have hb := Strict.tuple_bounds (R := ⟨R, hR⟩) (q := q) (a := a) (L := J) (U := J)
    (f := count q B (logBin R) k a) (mass := powerMoment q B a x k)
    hk hx hu hl (@Ap2PowAtomTuples.value B) Ap2PowAtomTuples.value_pos
    (weighted_counts q B (logBin R) k a) (Ap2PowAtomTuples.weighted_power_as_tuples q B k x a hB)
  simpa only [Contains, strictRow, row, e, Nat.sub_add_cancel hJ, Int.cast_natCast,
    Strict.moment, ite_true, Bool.false_eq_true, ite_false, Nat.add_zero] using! hb

theorem strictPair_ok {R q B p r s a x J : ℕ} (hR : 0 < R) (hq : 0 < q) (hs : 0 < s)
    (hk : 0 < p + r) (hB : 1 ≤ B) (hx : 0 < x) (hJ : 0 < J)
    (hl : Real.log x < (J : ℝ) / R) (hu : (J : ℝ) / R ≤ Real.log ((x : ℝ) + 1)) :
    Contains (strictPair R s q B p r a J) (R * powerMoment q B a x (p + r)) := by
  have hb := strictRow_ok (q := q) (a := a) hR hk hB hx hJ hl hu
  exact ⟨(Int.cast_le.mpr (enclosed hs hq R B p r a J).1).trans hb.1,
    hb.2.trans (Int.cast_le.mpr (enclosed hs hq R B p r a (J - 1)).2)⟩

private theorem short_eq_seven {q B x a : ℕ} (hB : 1 ≤ B) (hx : x < 37 ^ 8) :
    (∑ n ∈ (range (x + 1)).filter (fun n => n % q = a % q), short B n) =
      ∑ m ∈ range 7, (-1 : ℝ)^m / ((m : ℝ) + 1) * powerMoment q B a x (m + 1) := by
  have ha (k : ℕ) : Ap2PowLogSplit.above (atoms B ^ k) (37 ^ k) := by
    induction k with
    | zero => simpa only [pow_zero] using Ap2PowLogSplit.above_one (1 : Ap2PowLogSplit.AF)
    | succ k ih => simpa only [pow_succ] using Ap2PowLogSplit.above_mul ih (atoms_above B hB)
  have hz : powerMoment q B a x 8 = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    have hn' := (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hn).1)).trans_lt hx
    rw [ha 8 n hn', mul_zero]
  simp only [short, powerMoment, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  change (∑ m ∈ range (7 + 1), _) = _
  rw [Finset.sum_range_succ]
  have h := congrArg (fun v => (-1 : ℝ) ^ 7 / ((7 : ℕ) + 1 : ℝ) * v) hz
  simp only [powerMoment, Finset.mul_sum, mul_zero] at h
  rw [h, add_zero]

theorem strictCoarseExact_ok {R q B x a J : ℕ}
    (hR : 0 < R) (hq : 0 < q) (hB : 1 ≤ B) (hx : 0 < x) (xhigh : x < 37 ^ 8)
    (hJ : 0 < J) (hl : Real.log x < (J : ℝ) / R) (hu : (J : ℝ) / R ≤ Real.log ((x : ℝ) + 1)) :
    Contains (strictCoarseExact R q B a J)
      (840 * R * ∑ n ∈ (range (x + 1)).filter (fun n => n % q = a % q), short B n) := by
  have fine (k : ℕ) (h : 0 < k) :=
    strictRow_ok (q := q) (a := a) hR h hB hx hJ hl hu
  have coarse (s r : ℕ) (hs : 0 < s) :=
    strictPair_ok (p := 4) (r := r) (a := a) hR hq hs (by omega) hB hx hJ hl hu
  have h := add_ok
    (add_ok (times_ok (coeff 0) (fine 1 (by decide)))
      (add_ok (times_ok (coeff 1) (fine 2 (by decide)))
        (add_ok (times_ok (coeff 2) (fine 3 (by decide))) (times_ok (coeff 3) (fine 4 (by decide))))))
    (add_ok (times_ok (coeff 4) (coarse 4 1 (by decide)))
      (add_ok (times_ok (coeff 5) (coarse 16 2 (by decide))) (times_ok (coeff 6) (coarse 64 3 (by decide)))))
  rw [short_eq_seven hB xhigh]
  unfold strictCoarseExact
  convert h using 1
  norm_num [coeff, Finset.sum_range_succ]
  ring

end QuadAP
end
