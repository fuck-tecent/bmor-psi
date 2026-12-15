import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

theorem Conjectures.Cuts.Refute99aa247687911c8a63874309 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let T := 2^(Nat.log 2 (k^3-1)+1)
      let R := fun x i : ℕ =>
        let p := 2*(x ^^^ i)+1
        decide (Nat.Prime p ∧ Nat.Prime (n-p))
      ∀ x < 2^(k-1), ∀ y < 2^(k-1), x ≠ y →
        4*k < ((Finset.range T).filter (fun i => R x i ≠ R y i)).card) := by
  intro h
  have hk : Nat.log 2 262144 = 18 := Nat.log_pow (by omega : 1 < 2) 18
  have ht : Nat.log 2 (18^3-1) = 12 := by
    apply (Nat.log_eq_iff (Or.inl (by omega))).2
    constructor <;> omega
  specialize h 262144 (le_refl _) ⟨131072, rfl⟩
  dsimp only at h
  rw [hk, ht] at h
  specialize h 0 (by omega) 131071 (by omega) (by omega)
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) h)
  obtain ⟨hi, hd⟩ := Finset.mem_filter.mp hi
  have hi' : i < 8192 := Finset.mem_range.mp hi
  have hb : i < 2^17 := by omega
  have hx : 131071 ^^^ i = 131071 - i := by
    have e := congrArg BitVec.toNat (BitVec.allOnes_xor (x := BitVec.ofNatLT i hb))
    rw [BitVec.toNat_xor, BitVec.toNat_allOnes, BitVec.toNat_not, BitVec.toNat_ofNatLT] at e
    exact e
  apply hd
  have hp : 2*(131071-i)+1 = 262144-(2*i+1) := by omega
  have hq : 262144-(262144-(2*i+1)) = 2*i+1 := by omega
  simp only [Nat.zero_xor, hx, hp, hq, and_comm]
