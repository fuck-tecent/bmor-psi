import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpDefs

/-! Gram majorant for the signed auxiliary rows. -/
noncomputable section
namespace Dwork.FKM
open Finset

def ampGram {p : ℕ} [Fact p.Prime] (G : ℝ) (a : ZMod p) (s : ℤ)
    (M T : ℝ) (Cs : Finset AmpPrime) (Ls : Finset ℕ) (D A : ℕ) : ℝ :=
  letI : ∀ i : AmpIndex, Fact i.1.val.Prime := fun i => ⟨i.1.property⟩
  ∑ i ∈ ampSet Cs Ls T D, ∑ j ∈ ampSet Cs Ls T D,
    ampW p M i * ampW p M j *
      (G * p * Real.sqrt p * (∑ t : ZMod p, massTone t (ampX p s i) (ampX p s j) A) +
        if ampU a s i * (j.2.1 : ZMod p) = ampU a s j * (i.2.1 : ZMod p) ∧
            ampU a s i * ampJ p s j = ampU a s j * ampJ p s i then
          4 * (p:ℝ)^2 * massTone (0:ZMod p) (ampX p s i) (ampX p s j) A else 0)

end Dwork.FKM
