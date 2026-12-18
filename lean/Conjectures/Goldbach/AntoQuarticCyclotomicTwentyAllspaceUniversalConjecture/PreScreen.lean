import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Mid
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Charge
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.WedgeSchedule

/- Adapted from @zhengjieji, Seven, 24 (108bb05fa).
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 20, degree eight and four positions. -/
open Seven

-- Reduction
section
open scoped Classical
open Finset Real Filter
namespace Twenty
noncomputable section
namespace Aux

open Twenty.ConeSelection
open scoped BigOperators

variable {m D : ℕ} {z : O} {ε δ c C t θ : ℝ}

def tail (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q) [Fintype (Γ g.n)]
    (x : ℝ) :=
  𝔼 ξ, highLoss (gridMap g.n) z (positions realPeriod) (unitPool m (scaleT t))
    (q.F g.n) x ξ

theorem grid_pos {q : FiberShell m z ε δ c C t} (g : UnitGridChoice q) : 0 < g.n := by
  exact Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) g.lo)

def Bridge (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q) [Fintype (Γ g.n)]
    (θ : ℝ) : Prop :=
  tail q g (midCut t) ≤ tail q g θ + 0.01 * q.density * totalMass (q.F g.n)


end Aux
end
end Twenty
end
-- PreScreen
section
open Finset Filter Real
open scoped Classical
namespace Twenty
noncomputable section
namespace Aux
open Twenty.ConeSelection

variable {m : ℕ} {z : O} {ε δ c C t : ℝ}

def auxGate (q : FiberShell m z ε δ c C t) (N : ℕ) [Fintype (Γ N)]
    (i j k : Fin 4) (a : ℝ) : Γ N → ℂ :=
  wedgeInv fun ξ => (Gate.gate (a^2/4)
    (‖edgeSymbol (gridMap N) z (positions realPeriod) (unitPool m (scaleT t)) ξ i j‖^2) : ℂ)
    * realTransform (q.F N k) ξ

def PreScreen (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q) (D : ℝ) : Prop :=
  ∀ a, midCut t / 10 ≤ a → a ≤ 1 → ∀ i j : Fin 4, i ≠ j → ∀ k : Fin 4,
    ∃ (N : ℕ) (_ : Fintype (Γ N)), g.n ≤ N ∧ principalGrid N ≤ principalGrid g.n ∧
    ∃ W : Finset (AddChar (Γ N) ℂ), (W.card:ℝ) ≤ (t^100)^(highK t) ∧
    ∃ J : Γ N → ℂ, (∀ x, J x * q.slideSource N k x = q.slideSource N k x) ∧
      (∀ ξ ∉ W, fiberFourier J ξ = 0) ∧
      highStart t * (∑ x, ‖J x * auxGate q N i j k a x‖^2) ≤
        D / sqrt (sqrt a) * q.density * t^100 * ((∑ x, ‖auxGate q N i j k a x‖^2) +
          q.density * totalMass (q.F N))

end Aux
end
end Twenty
end
