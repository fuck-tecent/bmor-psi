import Conjectures.Cuts.Refute3d2a359aab85a3fdc728e58e.LiftBase

namespace LiftTail
open Finset

private lemma exp_room (k : ℕ) (hk : 12 ≤ k) : 100*(k+1) ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih => rw [pow_succ]; omega

theorem params_of_ap
    (ap : ∃ X₀ : ℕ, ∀ X Q : ℕ, X₀ ≤ X → 1 ≤ Q → Q^10 ≤ X → AP X Q)
    (X₀ t₀ : ℕ) : ∃ t X Q : ℕ, ∃ P : Finset ℕ,
      t₀ ≤ t ∧ X₀ ≤ X ∧ X=2^(t^4) ∧ 1 ≤ Q ∧ Q^10 ≤ X ∧ Params t Q P := by
  obtain ⟨Y₀,hap⟩ := ap
  obtain ⟨k,hk⟩ : ∃ k : ℕ, 4^10 ≤ k ∧ Y₀ ≤ k ∧ X₀ ≤ k ∧ t₀ ≤ k :=
    ⟨X₀ + t₀ + Y₀ + 4^10,by omega⟩
  let t := 2^k
  have ht : 100*(k+1) ≤ t := exp_room k (by omega)

  have tpos : 0 < t := by omega
  have tt : t ≤ t^4 := Nat.le_self_pow (by decide) _
  have ap' := hap (4*t^4) 4 (by omega) (by decide) (by omega)
  have hcount := (ap'.2 1 (by decide)).1
  let Y := 4*t^4
  have ly : 0 < Real.log Y := Real.log_pos (by exact_mod_cast (show 1 < Y by unfold Y; omega))
  have yeq : Y = 2^(2+k*4) := by rw [pow_add,pow_mul]; rfl
  have ly' : 10 * Real.log Y ≤ (t:ℝ) := by
    rw [yeq, Nat.cast_pow, Real.log_pow]
    push_cast
    have bound : 10 * ((2:ℝ)+k*4) ≤ t := by exact_mod_cast (show 10*(2+k*4) ≤ t by omega)
    have a : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    exact le_trans (by rw [← mul_assoc]; exact mul_le_of_le_one_right (by positivity) a) bound
  have hc : t^3 ≤ (lowP Y 4 1).card := by
    suffices h : (t:ℝ)^3 ≤ ((lowP Y 4 1).card:ℝ) by exact_mod_cast h
    apply le_trans _ hcount
    change (t:ℝ)^3 ≤ (Y:ℝ) / (10*(4:ℕ)*Real.log Y)
    apply (le_div_iff₀ (by positivity)).mpr
    have v := mul_le_mul_of_nonneg_left ly' (show 0 ≤ 4*(t:ℝ)^3 by positivity)
    have y : (Y:ℝ) = 4*(t:ℝ)^4 := by unfold Y; push_cast; rfl
    push_cast
    linarith only [v,y]
  obtain ⟨P,sub,pc⟩ := Finset.exists_subset_card_eq hc
  have good : ∀ p ∈ P, Nat.Prime p ∧ Nat.mod p 4 = 1 ∧ 4*t^4 ≤ p ∧ p ≤ 8*t^4 := by
    intro p hp
    obtain ⟨h,hp',e⟩ := mem_filter.mp (sub hp)
    obtain ⟨l,u⟩ := mem_Icc.mp h
    exact ⟨hp',e,l,by unfold Y at u; omega⟩
  let Q := ∏ p ∈ P, p^2
  have qpos : 0 < Q := prod_pos fun p hp => pow_pos (good p hp).1.pos _
  have qbound : Q ≤ (2^((3+k*4)*2))^(t^3) := by
    rw [← pc,← prod_const]
    apply prod_le_prod
    intro p hp
    rw [pow_mul,pow_add,pow_mul]
    exact Nat.pow_le_pow_left (good p hp).2.2.2 _
  refine ⟨t,2^(t^4),Q,P,by omega,by have := Nat.lt_two_pow_self (n:=t^4);omega,
    rfl,qpos,?_,by omega,pc,rfl,good⟩
  apply (Nat.pow_le_pow_left qbound 10).trans
  rw [← pow_mul, ← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ = t^3*((3+k*4)*2*10) := by ring
    _ ≤ t^3*t := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

end LiftTail
