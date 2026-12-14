import CircleFixedTarget.Splits

open Finset
open scoped Classical

namespace CircleFixedTarget

noncomputable section

/-- The auxiliary cutoff depends on the actual short factor. -/
def b22SecondaryCutoff (n a : ℕ) : ℕ := Nat.sqrt (verifiedStepCap n / a)

def b22VaughanMain (n a k : ℕ) : ℝ := vaughanMain (b22SecondaryCutoff n a) k

def b22VaughanRest (n a k : ℕ) : ℝ := vaughanRest (b22SecondaryCutoff n a) k

/-- The two factors retained by the secondary remainder cross the original step cap. -/
theorem b22Secondary_step_gt {n a d r : ℕ} (ha : 0 < a)
    (hd : b22SecondaryCutoff n a < d) (hr : b22SecondaryCutoff n a < r) :
    verifiedStepCap n < a * d * r := by
  have hs : verifiedStepCap n / a < (b22SecondaryCutoff n a + 1) *
      (b22SecondaryCutoff n a + 1) :=
    Nat.sqrt_lt.mp (Nat.lt_succ_self (b22SecondaryCutoff n a))
  have h := (Nat.div_lt_iff_lt_mul ha).mp (hs.trans_le (Nat.mul_le_mul hd hr))
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h

/-- The remaining free multiplier is restricted by the step cap. -/
theorem b22Secondary_free_le {n a d r h : ℕ} (ha : 0 < a)
    (hd : b22SecondaryCutoff n a < d) (hr : b22SecondaryCutoff n a < r)
    (hProduct : a * d * r * h ≤ n) : h ≤ n / (verifiedStepCap n + 1) := by
  apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).2
  refine (Nat.mul_le_mul_left h (Nat.succ_le_of_lt (b22Secondary_step_gt ha hd hr))).trans ?_
  simpa only [mul_comm h] using hProduct

/-- Evaluate replacement long weights on the original atoms and sharp scale condition. -/
def b22SeparatedWeighted (n : ℕ) (u v : ℕ → ℕ → ℝ) : ℂ :=
  ∑ r ∈ atoms n .second, ∑ t ∈ atoms n .second,
    if ¬ balancedShorts n r t then
      (r.weight (u r.short) : ℂ) * (t.weight (v t.short) : ℂ) *
        kernel (wideArcs n)ᶜ ((r.physical : ℤ) + t.physical - n)
    else 0

def b22SeparatedMixedValue (n : ℕ) : ℂ :=
  b22SeparatedWeighted n (b22VaughanMain n) (fun _ => lambda) +
    b22SeparatedWeighted n (fun _ => lambda) (b22VaughanMain n) -
    b22SeparatedWeighted n (b22VaughanMain n) (b22VaughanMain n)

def b22SeparatedBilateralValue (n : ℕ) : ℂ :=
  b22SeparatedWeighted n (b22VaughanRest n) (b22VaughanRest n)

private theorem b22Vaughan_at (n a k : ℕ) :
    b22VaughanMain n a k + b22VaughanRest n a k = lambda k :=
  DFunLike.congr_fun (secondary_vaughan (b22SecondaryCutoff n a)) k

/-- Exact partition at each target, with the original wide-arc complement, both
original short weights, and the strict ratio test. -/
theorem b22Separated_vaughan_partition (n : ℕ) :
    b22SeparatedMixedValue n + b22SeparatedBilateralValue n =
      deepPart .second .second (fun n r t => ¬ balancedShorts n r t) n := by
  change _ = b22SeparatedWeighted n (fun _ => lambda) (fun _ => lambda)
  unfold b22SeparatedMixedValue b22SeparatedBilateralValue b22SeparatedWeighted
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun t _ => ?_
  by_cases h : ¬ balancedShorts n r t
  · simp only [ite_eq_left h, Atom.weight, ← b22Vaughan_at n r.short r.long,
      ← b22Vaughan_at n t.short t.long]
    push_cast
    ring
  · simp [h]

/-- An analytic input for the terms with at least one Vaughan main weight. -/
def B22SeparatedMixed : Prop := Saving b22SeparatedMixedValue

/-- The fixed-target correlation of the two secondary Vaughan remainders. -/
def B22SeparatedBilateral : Prop := Saving b22SeparatedBilateralValue

theorem b22Separated_recovery (hMixed : B22SeparatedMixed)
    (hBilateral : B22SeparatedBilateral) : B22Separated :=
  hMixed.add hBilateral (fun n _ => b22Separated_vaughan_partition n)

end

end CircleFixedTarget
