import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.CountDefs

/-! Rates and normalizations before taking the finite sum over cells. -/
open Filter WangSieve Dyadic2k.RI Wang2
open scoped Classical
noncomputable section
namespace PM.Cell

def u (c : PM.Cell) : ℝ := min 0.3598 (c.d-0.00009)
def rate (x : ℝ) : ℝ := 4 * Real.log (x/(9/100)-1)/x
def scale (c : PM.Cell) : ℝ :=
  (2*(c.S-c.s)/(c.S+c.s)) * (2*(c.T-c.t)/(c.T+c.t)) /
    (if c.s = c.t then 2 else 1)
def RawLower (c : PM.Cell) (w : ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k →
    ∀ η : ℝ, η ≤ 1/10^10 →
      w * rosserDensityProduct (band η (9/100) N) ≤
      densityLimit (9/100) * oddTotientMass (c.level N)
        (Wang2.Sort.outer c.pass false k (c.level N) (band η (9/100) N))

end PM.Cell
end
