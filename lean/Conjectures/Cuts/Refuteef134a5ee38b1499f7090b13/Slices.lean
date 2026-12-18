import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Columns
namespace Rev23
open Finset

lemma slice_bit {m t : ℕ} (hm : 4 ≤ m) (ht : t < 2097152) (c : ℕ)
    {a : ℕ} (ha : a ≤ m) :
    (slice m c a).testBit t = true ↔ t % m < a ∧ pt (t % m) % m < c := by
  induction a with
  | zero => simp [slice]
  | succ a ih =>
    have eq : (rep m 19 <<< a).testBit t = true ↔ t % m = a := by
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,rep_bit (by omega)]
      constructor
      · rintro ⟨l,e,h⟩
        rw [show t=t-a+a by omega,Nat.add_mod,Nat.mod_eq_zero_of_dvd e,
          Nat.mod_eq_of_lt (show a<m by omega),zero_add,Nat.mod_eq_of_lt (show a<m by omega)]
      · intro h
        have he := Nat.mod_add_div t m
        rw [h] at he
        exact ⟨by omega,⟨t/m,by omega⟩,by omega⟩
    rw [slice]
    split
    · rw [Nat.testBit_or,Bool.or_eq_true,ih (by omega),eq]
      unfold pt
      grind
    · rw [ih (by omega)]
      unfold pt
      grind

def half (m c : ℕ) := points.filter (fun p => p % m < c)

theorem bit_U {m : ℕ} (hm : 4 ≤ m) (c t : ℕ) :
    (U m c).testBit t = true ↔ pt t ∈ half m c := by
  rw [U,Nat.testBit_and,Bool.and_eq_true,bit_P,half,mem_filter]
  apply and_congr_right
  intro hp
  rw [slice_bit hm (bound_t hp) c le_rfl]
  have hl := Nat.mod_lt t (by omega : 0 < m)
  simp only [hl,true_and,pt,two_mul]
  rw [Nat.add_mod (t % m+t % m),Nat.add_mod (t+t),← Nat.add_mod t t]
end Rev23
