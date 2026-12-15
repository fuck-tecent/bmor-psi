import Conjectures.Goldbach.Anon16Fermat7p11.Part13UnitsBound
import Conjectures.Goldbach.Anon16Fermat7p11.Part13UnitsData1
import Conjectures.Goldbach.Anon16Fermat7p11.Part13UnitsData2
import Conjectures.Goldbach.Anon16Fermat7p11.Part13UnitsData3

/- The rows p and q in the three data files come from the unit and inverse
columns of relay/units1.jsonl through relay/units3.jsonl, in the same order.
Write s^11 = 4u, u = l^7 v and a = s^6/2. For j in 0..10, put
f = floor(2j/11) and i = 2j - 11f. Multiply the cubic coefficient in
block j by v^(-(j-6f)) and store it in block i. Its basis element is
a^i / l^floor(42i/11). The function prep clears the common denominator.

The rows g record the outputs of relay/check_units.py shifted one place
because we differentiate with X times the formal derivative. This operator
descends modulo X^11. The rows w give a left inverse via the cubic trace.
All products, derivative values and pairings are checked in the data files. -/

namespace F711.Relay
open NumberField UnitCert
local instance : Fact (Irreducible d0) := ⟨Descent.d0_irreducible⟩
local instance : Module.Finite K D0.L := (AdjoinRoot.powerBasis Descent.d0_irreducible.ne_zero).finite
local instance : NumberField D0.L := NumberField.of_module_finite K D0.L

theorem reciprocalC : (AdjoinRoot.root c3)⁻¹ ^ 11 =
    4 * val (algebraMap K Descent.L t) Case1.u := by
  have e : 4 * val (algebraMap K Descent.L t) Case1.u =
      -(algebraMap K Descent.L (4*Descent.uC)) := by
    norm_num [val,Case1.u,Descent.uC,map_ofNat]
    ring
  rw [inv_pow,e]
  apply inv_eq_of_mul_eq_one_right
  rw [mul_neg,mul_comm,Descent.c3_root,neg_neg]

theorem reciprocalD0 : (AdjoinRoot.root d0)⁻¹ ^ 11 =
    4 * val (algebraMap K D0.L t) Case2.u := by
  have h : ((2*t+3)^2/7) * (4 * val t Case2.u) = 196 := by
    norm_num [val,Case2.u]
    linear_combination (448*t+448)*cubic
  have h' := congrArg (algebraMap K D0.L) h
  rw [map_mul,← D0.root_ident,map_mul,map_ofNat,map_ofNat,val_map,mul_assoc] at h'
  rw [inv_pow]
  apply inv_eq_of_mul_eq_one_right
  exact mul_left_cancel₀ (by norm_num : (196 : D0.L) ≠ 0) (h'.trans (mul_one _).symm)

theorem reciprocalD4 : (AdjoinRoot.root d4)⁻¹ ^ 11 =
    4 * val (algebraMap K D4.L t) Case3.u := by
  have e : 4 * val (algebraMap K D4.L t) Case3.u =
      algebraMap K D4.L (4*Descent.uD) := by
    norm_num [val,Case3.u,Descent.uD,map_ofNat]
    ring
  rw [inv_pow,e]
  apply inv_eq_of_mul_eq_one_right
  rw [mul_comm,D4.root_ident]

/-- The three trace matrices certify independence of the logarithmic derivatives. -/
theorem unitRanks :
    16384 ≤ Nat.card (Dyadic.unitRed Descent.L).range ∧
      32768 ≤ Nat.card (Dyadic.unitRed D0.L).range ∧
      16384 ≤ Nat.card (Dyadic.unitRed D4.L).range := by
  refine ⟨?_,?_,?_⟩
  · exact bound Descent.L Descent.relative_degree Descent.relative_unit_classes
      _ _ _ _ Case1.div_spec Case1.inv_spec Case1.l_spec _ reciprocalC
      _ _ _ _ Case1.pairs Case1.values Case1.lengths Case1.matrix
  · exact bound D0.L D0.relative_degree D0.relative_unit_classes
      _ _ _ _ Case2.div_spec Case2.inv_spec Case2.l_spec _ reciprocalD0
      _ _ _ _ Case2.pairs Case2.values Case2.lengths Case2.matrix
  · exact bound D4.L D4.relative_degree D4.relative_unit_classes
      _ _ _ _ Case3.div_spec Case3.inv_spec Case3.l_spec _ reciprocalD4
      _ _ _ _ Case3.pairs Case3.values Case3.lengths Case3.matrix

end F711.Relay
