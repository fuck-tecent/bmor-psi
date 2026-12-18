import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterCoefficientAlgebra
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterLatticeToBox

namespace SelectionLeinster

open BigOperators Polynomial LeinsterLattice

def integerSign (x : ZMod 2) : ℤ := if x = 0 then 1 else -1

def binaryValue (x : ZMod 2) : ℤ := if x = 0 then 0 else 1

def booleanValue (x : Bool) : ZMod 2 := if x then 1 else 0

theorem integerSign_add (x y : ZMod 2) : integerSign (x+y) = integerSign x * integerSign y := by
  fin_cases x <;> fin_cases y <;> decide

theorem binaryValue_xor_change (x : ZMod 2) (e f : Bool) :
    binaryValue (x+booleanValue e)-binaryValue (x+booleanValue f) =
    integerSign x*((if e then 1 else 0)-(if f then 1 else 0)) := by
  fin_cases x <;> cases e <;> cases f <;> decide

theorem integerSign_sum {A : Type*} (s : Finset A) (f : A → ZMod 2) :
    integerSign (∑ a ∈ s, f a) = ∏ a ∈ s, integerSign (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integerSign]
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.prod_insert has, integerSign_add, ih]

theorem sign_parity {ι : Type*} [Fintype ι] (bits : ι → Bool) :
    integerSign ((Fintype.card ι : ZMod 2) + ∑ i, booleanValue (bits i)) =
      ∏ i, if bits i then (1:ℤ) else -1 := by
  have hc : (Fintype.card ι : ZMod 2) = ∑ _i : ι, (1:ZMod 2) := by simp
  rw [hc, ← Finset.sum_add_distrib, integerSign_sum]
  apply Finset.prod_congr rfl
  intro i _
  cases bits i <;> decide

theorem sum_raw_affine_switches {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    (p K : ℤ) (e f : Bool) (q : ι → A → Prop) (n : A → ℕ) :
    letI : ∀ i, DecidablePred (q i) := fun _ => Classical.decPred _
    letI : ∀ a, Decidable (∀ i, q i a) := fun _ => Classical.propDecidable _
    (∑ a : A, ∑ bits : ι → Bool,
      C ((K*p) * (binaryValue ((Fintype.card ι : ZMod 2) +
        ∑ i, booleanValue (bits i) + booleanValue e) -
       binaryValue ((Fintype.card ι : ZMod 2) +
        ∑ i, booleanValue (bits i) + booleanValue f)) *
        ∏ i, if bits i then 1+p*(if q i a then 1 else 0) else 1) * X^(n a)) =
      C (K*(((if e then 1 else 0) - (if f then 1 else 0))*p^(Fintype.card ι+1))) *
        ∑ a : A, if ∀ i, q i a then X^(n a) else 0 := by
  classical
  let D : ℤ := (if e then 1 else 0) - (if f then 1 else 0)
  have he (a : A) (bits : ι → Bool) :
      (K*p) * (binaryValue ((Fintype.card ι : ZMod 2) +
        ∑ i, booleanValue (bits i) + booleanValue e) -
       binaryValue ((Fintype.card ι : ZMod 2) +
        ∑ i, booleanValue (bits i) + booleanValue f)) *
        (∏ i, if bits i then 1+p*(if q i a then 1 else 0) else 1) =
      (K*D*p) * ∏ i, if bits i then 1+p*(if q i a then 1 else 0) else -1 := by
    rw [binaryValue_xor_change, sign_parity]
    have hprod : (∏ i, (if bits i then (1:ℤ) else -1) *
          (if bits i then 1+p*(if q i a then 1 else 0) else 1)) =
        ∏ i, if bits i then 1+p*(if q i a then 1 else 0) else -1 := by
      apply Finset.prod_congr rfl
      intro i _
      cases bits i <;> simp_all
    change _ * (_ * D) * _ = _
    rw [show ∀ P Q : ℤ, K*p*(P*D)*Q = K*D*p*(P*Q) by intros; ring,
      ← Finset.prod_mul_distrib, hprod]
  simp_rw [he]
  rw [sum_switch_polynomial]
  dsimp [D]
  congr 2 <;> first | rfl | ring

end SelectionLeinster
