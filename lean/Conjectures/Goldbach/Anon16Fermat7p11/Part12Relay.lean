import Conjectures.Goldbach.Anon16Fermat7p11.Part12Cover
import Conjectures.Goldbach.Anon16Fermat7p11.Part12Local
import Conjectures.Goldbach.Anon16Fermat7p11.Part12Cartier
import Conjectures.Goldbach.Anon16Fermat7p11.Part12D4Derivative
import Conjectures.Goldbach.Anon16Fermat7p11.Part12Height
import Conjectures.Goldbach.Anon16Fermat7p11.Part11Assembly

namespace F711.Relay
open NumberField
local instance : Fact (Irreducible d0) := ⟨Descent.d0_irreducible⟩
local instance : Module.Finite K D0.L := (AdjoinRoot.powerBasis Descent.d0_irreducible.ne_zero).finite
local instance : NumberField D0.L := NumberField.of_module_finite K D0.L


theorem seven_free (P : Jac d4) (h : (7:ℤ) • P = 0) : P = 0 :=
  J4.no_seven (J4.of_log J4.log_root) J4.head_separated P h

theorem c_bound (a : Short.Products Descent.L 70000 22)
    (b : 16384 ≤ Nat.card (Dyadic.unitRed Descent.L).range)
    (c : Dyadic.LocalC) (m : Nonempty (HeightData.Model c3)) (P Q : Jac c3) :
    Dependent P Q := by
  apply Descent.rankC_of_small (HeightData.fgC m.some) _ P Q
  apply Dyadic.boundC _ c
  rw [Short.classC (Short.rows_of_products a),one_mul,Dyadic.range_eq _ Descent.relative_degree]
  exact b

theorem d_bound (a : Short.Products D0.L 91000 154)
    (b : 32768 ≤ Nat.card (Dyadic.unitRed D0.L).range)
    (c : Dyadic.LocalD0) (m : Nonempty (HeightData.Model d0)) (P : Jac d0) :
    Torsion P := by
  let := HeightData.fgD0 m.some
  apply Descent.torsion_of_doubling _ P
  apply Dyadic.doubleD0 _ c
  rw [Short.classD0 (Short.rows_of_products a),one_mul,Dyadic.range_eq _ D0.relative_degree]
  exact b

theorem j_bound (a : Short.Products D4.L 70000 22)
    (b : 16384 ≤ Nat.card (Dyadic.unitRed D4.L).range)
    (c : Dyadic.LocalD4) (m : Nonempty (HeightData.Model d4)) (P Q : Jac d4) :
    ∃ r s : ℤ, (¬ (7:ℤ) ∣ r ∨ ¬ (7:ℤ) ∣ s) ∧ r • P + s • Q = 0 := by
  let := HeightData.fgD4 m.some
  apply D4.primitive P Q seven_free
  apply Descent.relation_of_double_cover D4.point _ P Q
  apply D4.cover
  apply Dyadic.boundD4 _ c
  rw [Short.classD4 (Short.rows_of_products a),one_mul,Dyadic.range_eq _ D4.relative_degree]
  exact b

theorem conditional
    (a : Short.Products Descent.L 70000 22 ∧ Short.Products D0.L 91000 154 ∧
      Short.Products D4.L 70000 22)
    (b : 16384 ≤ Nat.card (Dyadic.unitRed Descent.L).range ∧
      32768 ≤ Nat.card (Dyadic.unitRed D0.L).range ∧
      16384 ≤ Nat.card (Dyadic.unitRed D4.L).range)
    (c : Dyadic.LocalC ∧ Dyadic.LocalD0 ∧ Dyadic.LocalD4)
    (d : Nonempty (HeightData.Model c3) ∧ Nonempty (HeightData.Model d0) ∧
      Nonempty (HeightData.Model d4))
    : ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^7 + y^7 ≠ z^11 :=
  from_ranks (c_bound a.1 b.1 c.1 d.1) (d_bound a.2.1 b.2.1 c.2.1 d.2.1)
    (j_bound a.2.2 b.2.2 c.2.2 d.2.2)

end F711.Relay
