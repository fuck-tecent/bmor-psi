import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.FeeBad
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.QuadFee

/-! Common grid for the four-element exceptional sets. -/
open Finset
noncomputable section
namespace Wang2.Tail.Quad

def lo (i : ℕ) : ℕ := min (17200 + 3750*i) 161820
def hi (i : ℕ) : ℕ := lo (i+1)
def L (i j k : ℕ) : ℕ := max 51600 (580020 - hi i - hi j - hi k)
def U (i j k : ℕ) : ℕ := 580020 - lo i - lo j - lo k

def mass (i : ℕ) : ℝ := ((hi i : ℝ) - lo i) / lo i + 1/10^10

def mem (i : ℕ) (a : ℝ) : Prop := (lo i:ℝ)/10^6 ≤ a ∧ a ≤ (hi i:ℝ)/10^6

def fail (a b c t : ℝ) : Prop :=
  a ≤ 0.16182 ∧ b ≤ a ∧ c ≤ b ∧ t ≤ c ∧ 0.0172 ≤ t ∧ a + 3*b ≤ 0.58002 ∧
    0 ≤ 0.58002-a-b-c-3*t ∧ 2*(0.58002-a-b-c-3*t) ≤ t-0.0172 ∧
    ∃ A : ℝ, 0.02397 ≤ A ∧ A ≤ 0.41747 ∧
      ¬Sort.fits (t ::ₘ a ::ₘ b ::ₘ c ::ₘ t ::ₘ (0 : Multiset ℝ)) A (0.58002-A) 0.1602 0.17745

end Wang2.Tail.Quad
end
