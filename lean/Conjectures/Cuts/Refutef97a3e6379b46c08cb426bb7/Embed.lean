import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.GridDefs

noncomputable section
namespace PreGcd
open Finset Real Filter

private theorem avoid {X W t d u z p : ℕ} (hz : z^16 ≤ X) (hp : p ∈ primesTo z)
    (h : pairOK X W t d u) :
    (d:ZMod p)*(u:ZMod p)+1 ≠ 0 ∧ (W:ZMod p)*(t:ZMod p) ≠ (d:ZMod p)*(u:ZMod p) := by
  obtain ⟨hpz,hpr⟩ := mem_filter.mp hp
  have hsmall : p^16 ≤ X := (Nat.pow_le_pow_left (mem_Icc.mp hpz).2 16).trans hz
  obtain ⟨ha,hb,han,hbn⟩ := h
  have hn : d*u ≤ W*t := (Nat.sub_pos_iff_lt.mp hb.pos).le
  constructor
  · intro he
    have hdiv : p ∣ d*u+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact he)
    rw [(Nat.prime_dvd_prime_iff_eq hpr ha).mp hdiv] at hsmall
    exact (not_lt_of_ge hsmall) han
  · intro he
    have hdiv : p ∣ W*t-d*u := (ZMod.natCast_eq_zero_iff _ _).mp (by
      rw [Nat.cast_sub hn, Nat.cast_mul, Nat.cast_mul, he, sub_self])
    rw [(Nat.prime_dvd_prime_iff_eq hpr hb).mp hdiv] at hsmall
    exact (not_lt_of_ge hsmall) hbn

theorem low_embed {X W d z : ℕ} (hz : z^16 ≤ X) :
    (low X W d).card ≤ (gridSift ![X/W, X/d, X/d] z (badLo W d)).card := by
  classical
  let f := fun x : ℕ × ℕ × ℕ => ![x.1,x.2.1,x.2.2]
  refine card_le_card_of_injOn f ?_ ?_
  · rintro ⟨t,u,v⟩ hx
    obtain ⟨hb, h, h'⟩ := mem_filter.mp hx
    obtain ⟨ht,hu,hv⟩ := by simpa only [mem_product] using hb
    refine mem_filter.mpr ⟨?_, ?_⟩
    · rw [grid, Fintype.mem_piFinset]
      intro i
      fin_cases i
      · exact ht
      · exact hu
      · exact hv
    · intro p hp
      obtain ⟨e₁,e₂⟩ := avoid hz hp h
      obtain ⟨e₃,e₄⟩ := avoid hz hp h'
      exact not_or.mpr ⟨e₁,not_or.mpr ⟨e₃,not_or.mpr ⟨e₂,e₄⟩⟩⟩
  · intro x _ y _ he
    exact Prod.ext (congrFun he 0) (Prod.ext (congrFun he 1) (congrFun he 2))

theorem high_embed {X W u v z : ℕ} (hz : z^16 ≤ X) :
    (high X W u v).card ≤ (gridSift ![X/W, X/v] z (badHi W u v)).card := by
  classical
  let f := fun x : ℕ × ℕ => ![x.1,x.2]
  refine card_le_card_of_injOn f ?_ ?_
  · rintro ⟨t,d⟩ hx
    obtain ⟨hb,h,h'⟩ := mem_filter.mp hx
    obtain ⟨ht,hd⟩ := mem_product.mp hb
    refine mem_filter.mpr ⟨?_, ?_⟩
    · rw [grid, Fintype.mem_piFinset]
      intro i
      fin_cases i
      · exact ht
      · exact hd
    · intro p hp
      obtain ⟨e₁,e₂⟩ := avoid hz hp h
      obtain ⟨e₃,e₄⟩ := avoid hz hp h'
      change (d:ZMod p)*(u:ZMod p)+1 ≠ 0 at e₁
      change (W:ZMod p)*(t:ZMod p) ≠ (d:ZMod p)*(u:ZMod p) at e₂
      change (d:ZMod p)*(v:ZMod p)+1 ≠ 0 at e₃
      change (W:ZMod p)*(t:ZMod p) ≠ (d:ZMod p)*(v:ZMod p) at e₄
      rw [mul_comm (d:ZMod p)] at e₁ e₂ e₃ e₄
      exact not_or.mpr ⟨e₁,not_or.mpr ⟨e₃,not_or.mpr ⟨e₂,e₄⟩⟩⟩
  · intro x _ y _ he
    exact Prod.ext (congrFun he 0) (congrFun he 1)

end PreGcd
