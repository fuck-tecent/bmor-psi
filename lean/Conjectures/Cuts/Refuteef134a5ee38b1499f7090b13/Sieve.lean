import Mathlib.Tactic
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.DoneX
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.DoneY
namespace Rev23

theorem rep_bit {d : ℕ} (hd : 0 < d) (k t : ℕ) :
    (rep d k).testBit t = true ↔ d ∣ t ∧ t < d*2^k := by
  -- Doubling masks as in FastBitmaskSieve from Refute0afe46120c2c4213935df1d1.
  induction k generalizing t with
  | zero =>
    cases t with
    | zero => simp [rep,hd]
    | succ t =>
      have f : ¬(d ∣ t+1 ∧ t+1 < d) := fun e => by
        have := Nat.le_of_dvd (Nat.succ_pos _) e.1
        omega
      rw [rep,Nat.testBit_add_one]
      simp [f]
  | succ k ih =>
    simp only [rep,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq,ih,pow_succ,← mul_assoc]
    by_cases hs : d*2^k ≤ t
    · rw [Nat.dvd_sub_iff_left hs (dvd_mul_right d _)]
      omega
    · omega

theorem on_prime {d : ℕ} (hd : d.Prime) : on d = true := by
  have h {p : ℕ} (hp : 2 ≤ p) : d ≤ p ∨ d % p ≠ 0 := by
    by_cases e : d % p = 0
    · have := (Nat.dvd_prime hd).mp (Nat.dvd_of_mod_eq_zero e)
      omega
    · exact Or.inr e
  simp only [on,Bool.and_eq_true,decide_eq_true_eq]
  repeat' first | exact h (by decide) | constructor

set_option maxRecDepth 8192 in
theorem stage_bound (j : ℕ) (hj : j < 1450) :
    width ≤ (2*j+3)*2^stages (2*j+3) := by
  have all : ∀ i : Fin 1450, width ≤ (2*i.val+3)*2^stages (2*i.val+3) := by
    decide +kernel
  exact all ⟨j,hj⟩

def num (b : Bool) (t : ℕ) : ℕ :=
  if b then 8408675-2*t else 2*t+1

def proper (z d : ℕ) : Prop := d ∣ z ∧ d < z

set_option maxRecDepth 8192 in
theorem shift_ok (j : ℕ) (hj : j < 1450) :
    let d := 2*j+3
    2*shift false d + 1=3*d ∧ shift true d < d ∧ d ∣ num true (shift true d) := by
  have all : ∀ i : Fin 1450, let d := 2*i.val+3
        2*shift false d + 1=3*d ∧ shift true d < d ∧ d ∣ num true (shift true d) := by
    decide +kernel
  exact all ⟨j,hj⟩

lemma odd_cancel (j u : ℕ) (h : 2*j+3 ∣ 2*u) : 2*j+3 ∣ u := by
  have hc : (2*j+3).Coprime 2 := by rw [Nat.coprime_two_right];exact ⟨j+1,by omega⟩
  exact hc.dvd_of_dvd_mul_left h
end Rev23
