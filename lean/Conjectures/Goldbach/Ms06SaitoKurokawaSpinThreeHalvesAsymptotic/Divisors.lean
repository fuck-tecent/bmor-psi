import Mathlib

namespace Sesame7.Spin
open Finset

lemma hyp (X : ℕ) (w : ℕ → ℕ → ℝ) :
    (∑ n ∈ Icc 1 X, ∑ m ∈ n.divisors, w m (n/m)) =
      ∑ m ∈ Icc 1 X, ∑ k ∈ Icc 1 (X/m), w m k := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.2,p.1/p.2⟩) (fun q _ => ⟨q.1*q.2,q.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n,m⟩ hp
    obtain ⟨hn,hm⟩ := mem_sigma.mp hp
    have h := (Nat.mem_divisors.mp hm).1
    have hn' := (mem_Icc.mp hn).2
    have pos := Nat.pos_of_mem_divisors hm
    have le := Nat.le_of_dvd (show 0 < n from (mem_Icc.mp hn).1) h
    refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨pos,le.trans hn'⟩,mem_Icc.mpr ⟨?_,?_⟩⟩
    · exact (Nat.le_div_iff_mul_le pos).mpr (by simpa using le)
    · exact Nat.div_le_div_right hn'
  · rintro ⟨m,k⟩ hq
    obtain ⟨hm,hk⟩ := mem_sigma.mp hq
    have pos : 0 < m := (mem_Icc.mp hm).1
    have pos' : 0 < k := (mem_Icc.mp hk).1
    have le : k * m ≤ X := (Nat.le_div_iff_mul_le pos).mp (mem_Icc.mp hk).2
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos pos pos',(mul_comm m k).trans_le le⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,(Nat.mul_pos pos pos').ne'⟩⟩
  · rintro ⟨n,m⟩ hp
    have h : m ∣ n := (Nat.mem_divisors.mp (mem_sigma.mp hp).2).1
    simp only [Nat.mul_div_cancel' h]
  · rintro ⟨m,k⟩ hq
    have h : 0 < m := (mem_Icc.mp (mem_sigma.mp hq).1).1
    simp only [Nat.mul_div_cancel_left _ h]
  · exact fun _ _ => rfl

end Sesame7.Spin
