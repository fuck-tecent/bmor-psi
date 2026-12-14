import Conjectures.EmberEdisonNumberTheory.OaiCubicThetaPrimaryClassesModNine.Theta_CubicThetaPrimaryResidueNine

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI

 
noncomputable section
open scoped BigOperators
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

namespace CubicFirstMoment

theorem cubicThetaPrimaryNine_sum (f : Residues (9:Eisenstein) → ℂ) :
    (∑' x : Residues (9:Eisenstein),
      if primary (residueRepresentative 9 x) then f x else 0)=
    ∑' y : Residues (3:Eisenstein), f (cubicThetaPrimaryNineLift y).val := by
  classical
  let : Finite (Residues (9:Eisenstein)) := finite_residues (by norm_num)
  let : Finite (Residues (3:Eisenstein)) := finite_residues (by norm_num)
  let : Fintype (Residues (9:Eisenstein)) := Fintype.ofFinite _
  let : Fintype (Residues (3:Eisenstein)) := Fintype.ofFinite _
  rw [tsum_fintype,tsum_fintype,Finset.sum_ite,Finset.sum_const_zero,add_zero,
    Finset.sum_subtype (p:=fun x : Residues (9:Eisenstein) =>
      primary (residueRepresentative 9 x)) _ (by simp) f]
  exact (Equiv.sum_comp cubicThetaPrimaryNineEquiv (fun x => f x.val)).symm

end CubicFirstMoment

end

end OAI
