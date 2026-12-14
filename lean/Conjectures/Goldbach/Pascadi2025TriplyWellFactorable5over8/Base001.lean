import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.SwitchDispFourier

-- Fixed-residue adaptation of FrequencyDefs.
noncomputable section
open Finset TwinSwitch.ETwo DistributionSwitch
open scoped Classical ComplexConjugate

namespace Pascal

def shiftInner (a₀ S : ℕ) (freq : Finset ℤ) (v : ℕ → ℂ) (g : ℤ → ℂ)
    (f b c : ℕ) : ℂ :=
  if Odd b ∧ Odd c ∧ b.Coprime c then
    ∑ s ∈ Icc S (2*S), if s.Coprime c then
      v s * ∑ h ∈ freq, g h * phaseInv (b*s) c ((a₀:ℤ)*h*f)
    else 0
  else 0

def shiftFour (a₀ N Q R S : ℕ) (freq : Finset ℤ) (v : ℕ → ℂ) (g : ℤ → ℂ) : ℝ :=
  ∑ k ∈ DistributionSwitch.DispLabel.keyWindow N Q R S,
    ‖shiftInner a₀ S freq v g k.1 k.2.1 k.2.2‖^2

end Pascal
end
