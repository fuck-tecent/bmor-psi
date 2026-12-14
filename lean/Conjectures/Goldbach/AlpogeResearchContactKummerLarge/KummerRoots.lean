import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.Defs

namespace KummerLarge

open Finset ProbeSieve

theorem roots (N d : ℕ) (hd : d ∣ N) :
    ∃ R : ℕ → Finset ℕ, Valid (ps (N/d) N) R 2 ∧
      ∀ k : ℕ, k < N/d → ∀ p ∈ ps (N/d) N,
        hit R p k → p ∣ d*k+1 ∨ p ∣ N-(d*k+1) := by
  classical
  let a := fun p : ℕ => ((-1 : ZMod p) * (d : ZMod p)⁻¹)
  let b := fun p : ℕ => (((N : ZMod p) - 1) * (d : ZMod p)⁻¹)
  have eqn (p : ℕ) (hp : p ∈ ps (N/d) N) :
      (d : ZMod p) * a p = -1 ∧ (d : ZMod p) * b p = (N : ZMod p) - 1 := by
    obtain ⟨h,_,hn⟩ := mem_filter.mp hp
    let : Fact p.Prime := ⟨(Nat.mem_primesLE.mp h).2⟩
    have hz : (d : ZMod p) ≠ 0 := fun e => hn (dvd_trans ((ZMod.natCast_eq_zero_iff d p).mp e) hd)
    dsimp [a,b]
    rw [mul_left_comm, mul_inv_cancel₀ hz, mul_one, mul_left_comm, mul_inv_cancel₀ hz, mul_one]
    exact ⟨rfl,rfl⟩
  refine ⟨fun p => {(a p).val, (b p).val}, ?_, ?_⟩
  · intro p hp
    obtain ⟨h,_,hn⟩ := mem_filter.mp hp
    let : Fact p.Prime := ⟨(Nat.mem_primesLE.mp h).2⟩
    constructor
    · intro x hx
      rcases mem_insert.mp hx with he|he
      · exact mem_range.mpr (he.symm ▸ (a p).val_lt)
      · rw [mem_singleton.mp he]
        exact mem_range.mpr (b p).val_lt
    · apply card_pair
      intro hval
      have h := (eqn p hp).1
      rw [ZMod.val_injective p hval, (eqn p hp).2] at h
      apply hn
      apply (ZMod.natCast_eq_zero_iff N p).mp
      exact sub_left_inj.mp (h.trans (zero_sub (1 : ZMod p)).symm)
  · intro k hk p hp hh
    let : Fact p.Prime := ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2⟩
    rcases mem_insert.mp hh with h|h
    · left
      have he := ZMod.val_injective p ((ZMod.val_natCast p k).trans h)
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, Nat.cast_one, he, (eqn p hp).1,
        neg_add_cancel]
    · right
      have he := ZMod.val_injective p ((ZMod.val_natCast p k).trans (mem_singleton.mp h))
      have hpos : 0 < d := Nat.pos_of_ne_zero (by intro e; simp [e] at hk)
      have hk' : d*k+1 ≤ N := (Nat.mul_lt_mul_of_pos_left hk hpos).trans_le (Nat.mul_div_le N d)
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hk', Nat.cast_add, Nat.cast_mul, Nat.cast_one,
        he, (eqn p hp).2, sub_add_cancel, sub_self]

end KummerLarge
