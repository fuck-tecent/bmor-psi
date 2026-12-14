import Conjectures.Goldbach.AlpogeProbePairAdditiveEnergy.Defs

noncomputable section
open Finset
namespace ProbeSieve

def roots (N t p : ℕ) : Finset ℕ := {0, N % p, t % p, ((t : ZMod p) - (N : ZMod p)).val}

private lemma four_count {p : ℕ} [NeZero p] {a b : ZMod p}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (h2 : 2 * a ≠ b) :
    ({0, a.val, b.val, (b - a).val} : Finset ℕ).card = 4 := by
  have h3 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have h4 : a ≠ b - a := by
    intro e
    apply h2
    rw [two_mul, ← sub_eq_iff_eq_add.mp e.symm]
  have h5 : b ≠ b - a := by
    intro e
    exact ha (sub_eq_self.mp e.symm)
  have h6 (x : ZMod p) (hx : x ≠ 0) : 0 ≠ x.val := by
    intro e
    apply hx
    apply ZMod.val_injective p
    simpa only [ZMod.val_zero] using e.symm
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  all_goals simp only [mem_insert, mem_singleton, not_or,
    (ZMod.val_injective p).eq_iff, hab, h4, h5, h6 _ ha, h6 _ hb, h6 _ h3]
  all_goals tauto

theorem four_valid {N t : ℕ} (h : 10 ≤ N) (ht : 0 < t) (ht' : t < 2*N) (hne : t ≠ N) :
    ∃ D : ℕ, 0 < D ∧ D ≤ N^100 ∧ Valid (ps N D) (roots N t) 4 := by
  let d := (N-t)+(t-N)
  have hd : 0 < d := by unfold d; omega
  have hN : 0 < N := by omega
  have h₁ : 0 < 2*N-t := by omega
  have h₂ : 2*N ≤ N^2 := by nlinarith
  refine ⟨N*t*d*(2*N-t), by positivity, ?_, ?_⟩
  · calc
      _ ≤ N * N^2 * N^2 * N^2 := by
        have : d ≤ N^2 := by unfold d; omega
        gcongr <;> omega
      _ = N^7 := by ring
      _ ≤ N^100 := Nat.pow_le_pow_right hN (by decide)
  · intro p hp
    obtain ⟨hp,_,hD⟩ := mem_filter.mp hp
    have hp' := (Nat.mem_primesLE.mp hp).2.pos
    let : Fact p.Prime := ⟨(Nat.mem_primesLE.mp hp).2⟩
    have nz : ((N*t*d*(2*N-t) : ℕ) : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hD
    simp only [Nat.cast_mul, mul_ne_zero_iff] at nz
    obtain ⟨⟨⟨ha,hb⟩,hc⟩,he⟩ := nz
    have hab : (N : ZMod p) ≠ t := by
      intro e
      apply hc
      unfold d
      rcases le_total N t with hn|hn
      · rw [Nat.sub_eq_zero_of_le hn, zero_add, Nat.cast_sub hn, e, sub_self]
      · rw [Nat.sub_eq_zero_of_le hn, add_zero, Nat.cast_sub hn, e, sub_self]
    have h2 : (2 : ZMod p) * N ≠ t := by
      intro e
      apply he
      rw [Nat.cast_sub ht'.le, Nat.cast_mul, Nat.cast_ofNat, e, sub_self]
    unfold roots
    rw [← ZMod.val_natCast, ← ZMod.val_natCast]
    refine ⟨?_, four_count ha hb hab h2⟩
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact mem_range.mpr hp'
    all_goals exact mem_range.mpr (ZMod.val_lt _)

end ProbeSieve
