import Mathlib

/- Derived from FixedDiameterClusterPowerExceptions.Starts and Counting in the same project. -/

namespace FixedCluster

def starts (X W b : ℕ) : Finset ℕ :=
  (Finset.Ioc (X / 3) (2 * X / 5)).filter fun n => n % W = b

theorem mem_starts {X W b n : ℕ} :
    n ∈ starts X W b ↔ X / 3 < n ∧ n ≤ 2 * X / 5 ∧ n % W = b := by
  simp only [starts, Finset.mem_filter, Finset.mem_Ioc, and_assoc]

end FixedCluster

namespace FixedCluster
open Finset

theorem starts_lower {X W b : ℕ} (hW : 0 < W) (hb : b < W) (hX : 100 * W ≤ X) :
    X ≤ 30 * W * (starts X W b).card := by
  let q := (2 * X / 5 - X / 3) / W
  let f (i : ℕ) := W * (X / 3 / W + (i + 1)) + b
  have hc : q - 1 ≤ (starts X W b).card := by
    rw [← card_range (q-1)]
    apply card_le_card_of_injOn f
    · intro i hi
      have h := mem_range.mp hi
      have hmul := Nat.mul_le_mul_left W (show i + 1 + 1 ≤ q by omega)
      rw [Nat.mul_add, Nat.mul_one] at hmul
      have hm : W * q ≤ 2 * X / 5 - X / 3 := Nat.mul_div_le _ _
      have hdiv := Nat.div_add_mod (X / 3) W
      have hmod := Nat.mod_lt (X / 3) hW
      have hlow := Nat.mul_le_mul_left W (show 1 ≤ i+1 by omega)
      rw [Nat.mul_one] at hlow
      apply mem_starts.mpr
      refine ⟨?_, ?_, ?_⟩
      · unfold f
        rw [Nat.mul_add]
        omega
      · unfold f
        rw [Nat.mul_add]
        omega
      · unfold f
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    · intro i _ j _ he
      have e := Nat.eq_of_mul_eq_mul_left hW (Nat.add_right_cancel he)
      omega
  have hdiv : 2 * X / 5 - X / 3 < W * (q+1) := Nat.lt_mul_div_succ _ hW
  rw [Nat.mul_add,Nat.mul_one] at hdiv
  refine le_trans ?_ (Nat.mul_le_mul_left (30 * W) hc)
  rw [Nat.mul_assoc, Nat.mul_sub, Nat.mul_one]
  omega

theorem starts_upper (X W b : ℕ) : (starts X W b).card ≤ X := by
  unfold starts
  refine (card_filter_le _ _).trans ?_
  rw [Nat.card_Ioc]
  omega

end FixedCluster
