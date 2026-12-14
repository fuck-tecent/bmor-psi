import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.HardRange
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.LargeHolder

/-! A quadratic mean over the modulus and the middle factor. -/
noncomputable section
open Finset
namespace Dwork.Tau.Mean

def wave (a : ℤ) (c d h x : ℕ) : ℂ :=
  if hc : c = 0 then 0 else
    letI : NeZero c := ⟨hc⟩
    phase ((a : ZMod c) * (h : ZMod c) * (d : ZMod c)⁻¹ * (x : ZMod c)⁻¹)

def energy (a : ℤ) (Q V H U : ℕ) (α : ℕ → ℕ → ℂ) : ℝ :=
  ∑ c ∈ Ioc (Q / 2) Q, ∑ d ∈ Recip.units c 0 V,
    ‖∑ h ∈ Icc 1 H, ∑ x ∈ Recip.units c (U / 2) U, α h x * wave a c d h x‖ ^ 2

def price (Q V H U : ℝ) : ℝ :=
  Q * V * H * U + Real.sqrt (Q * V) * max (U^2) Q * H * U +
    Q * H^2 * U^2 + H^2 * U^2 + Q * V * H^2 * U^2 * (H / U)^6

def EnergyBound (a : ℤ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧
    ∀ X Q V H U : ℕ, 3 ≤ X → 1 ≤ Q → Q ≤ X → 1 ≤ V → 256 * V ≤ Q →
      1 ≤ H → H ≤ U → 1 ≤ U → U ≤ V → Q ≤ U^2 * V →
      ∀ α : ℕ → ℕ → ℂ, (∀ h x, ‖α h x‖ ≤ 1) →
        energy a Q V H U α ≤ C * (X : ℝ)^η * price Q V H U

def row (a : ℤ) (q u U v V t : ℕ) : ℂ :=
  ∑ d ∈ Recip.units q v V, ∑ x ∈ Recip.units q u U, wave a q d t x

def PacketBound (a : ℤ) (e : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X Q u U v V w W H : ℕ, 3 ≤ X → 1 ≤ Q →
    (X : ℝ) ^ (51 / 100 : ℝ) ≤ Q →
    (Q : ℝ) ≤ (X : ℝ) ^ (9 / 17 - 1000 * e) →
    CoreBox X u U v V w W → U / 2 ≤ u →
    1 ≤ H → (H : ℝ) ≤ (Q : ℝ) / W * (X : ℝ) ^ (5 * e) →
    ∀ β : ℕ → ℂ, (∀ t, ‖β t‖ ≤ 1) →
      (W : ℝ) / Q * (∑ q ∈ Ioc (Q / 2) Q,
        ‖∑ t ∈ Icc 1 H, β t * row a q u U v V t‖) ≤ C * (X : ℝ) ^ (1 - 10 * e)

end Dwork.Tau.Mean
