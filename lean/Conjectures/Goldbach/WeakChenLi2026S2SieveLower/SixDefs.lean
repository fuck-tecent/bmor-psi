import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutGuard
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.TailSum

/-! The potentially obstructing four remaining terms after the first-moment estimate. -/

noncomputable section
namespace Wang2.Tail.Six

def RiskAt (t : ℝ) (xs : Multiset ℝ) (r : ℝ) : Prop :=
  t ≤ r ∧ r ≤ 0.16182 ∧
    0 ≤ 0.58002 - xs.sum - r - 3*t ∧
    2 * (0.58002 - xs.sum - r - 3*t) ≤ t - 0.0172 ∧
    ∃ A : ℝ, 0.02397 ≤ A ∧ A ≤ 0.41747 ∧
      ¬ Wang2.Sort.fits (t ::ₘ t ::ₘ r ::ₘ xs) A (0.58002-A) 0.1602 0.17745

open scoped Classical

def riskSet (P : Finset ℕ) (x : ℕ → ℝ) (t : ℝ) (s : Finset ℕ) :=
  P.filter (fun i => RiskAt t (s.val.map x) (x i))

def slice (P : Finset ℕ) (x w : ℕ → ℝ) (t : ℝ) (s : Finset ℕ) :=
  ∑ i ∈ riskSet P x t s, w i * x i * fee t (gap 0.58002 t x s - x i)

def sumBox (k : ℕ) (bins : List (ℕ × ℕ)) (w : ℕ × ℕ → ℝ) (F : List (ℕ × ℕ) → ℝ) : ℝ :=
  match bins with
  | [] => if k = 0 then F [] else 0
  | b :: bs => ∑ j ∈ Finset.range (k + 1),
      w b ^ j / (j.factorial : ℝ) * sumBox (k-j) bs w (fun s => F (List.replicate j b ++ s))

def InBin (x : ℝ) (b : ℕ × ℕ) : Prop :=
  (b.1 : ℝ) ≤ 10^6 * x ∧ 10^6 * x ≤ (b.2 : ℝ)

end Wang2.Tail.Six
end
