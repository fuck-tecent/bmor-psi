import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Mark
namespace Rev23
open Finset

lemma bit_clear {t : ℕ} (ht : t < width) (b : Bool) :
    (clear b).testBit t = true ↔ (num b t).Prime := by
  have h : ((1 <<< width)-1 : ℕ).testBit t = true := by
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact ht
  rw [clear,rect,Nat.testBit_xor,Nat.testBit_and,h]
  have he := rejected ht b
  cases hx : (sieve b 1450).testBit t <;> simp [hx] at he ⊢ <;> exact he

lemma bit_X {t : ℕ} (ht : t < 2097290) :
    X.testBit t = true ↔ (2*t+1).Prime := by
  rw [doneX]
  exact bit_clear ht false
lemma bit_Y {t : ℕ} (ht : t < 2097290) :
    Y.testBit t = true ↔ (8408675-2*t).Prime := by
  rw [doneY]
  exact bit_clear ht true

lemma rim (t : ℕ) :
    ((1 <<< 2097152)-4 : ℕ).testBit t = true ↔ 2 ≤ t ∧ t < 2097152 := by
  have e : (3 : ℕ).testBit t = decide (t<2) := Nat.testBit_two_pow_sub_one 2 t
  have gen (n : ℕ) (hn : 2 ≤ n) :
      ((1 <<< n)-4 : ℕ).testBit t = true ↔ 2 ≤ t ∧ t < n := by
    rw [Nat.shiftLeft_eq,one_mul,show 4=3+1 by decide,
      Nat.testBit_two_pow_sub_succ ((show 3 < 2^2 by decide).trans_le (Nat.pow_le_pow_right (by decide) hn)),e]
    simp [and_comm]; omega
  exact gen _ (by decide)

def pt (t : ℕ) := 2*t+1
def points : Finset ℕ := (Icc 5 4194304).filter (fun p => Nat.Prime p ∧ Nat.Prime (8408400-p))

lemma bit_P (t : ℕ) :
    P.testBit t = true ↔ pt t ∈ points := by
  simp only [P,Nat.testBit_and,Bool.and_eq_true,rim,points,mem_filter,mem_Icc,pt]
  by_cases h : 2 ≤ t ∧ t < 2097152
  · rw [bit_X (by omega),Nat.testBit_shiftRight,bit_Y (by omega),
      show 8408675-2*(138+t)=8408400-(2*t+1) by omega]
    have h' : 5 ≤ 2*t+1 ∧ 2*t+1 ≤ 4194304 := by omega
    simp only [h,h',true_and,and_true]
  · have h' : ¬(5 ≤ 2*t+1 ∧ 2*t+1 ≤ 4194304) := by omega
    simp only [h,h',and_false,false_and]
end Rev23
