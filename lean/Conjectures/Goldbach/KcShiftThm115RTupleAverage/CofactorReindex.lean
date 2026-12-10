import Conjectures.Goldbach.KcShiftThm115RTupleAverage.TypeII

open Finset KcShiftTII

namespace KcShiftTuple

/-- Reindex the multiplier/cofactor convolution by the shifted integer. -/
theorem cofactor_fiber {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    (D S : Finset ℕ) (h c : ℕ → ℂ) (hD : D ⊆ Aset x N k lam)
    (ha : ∀ a ∈ D, 0 < a) (hq : ∀ q ∈ S, 0 < q)
    (hc : ∀ q ∉ S, c q = 0) (n : ℕ) :
    Gh x N k lam (fun a => if a ∈ D then h a else 0) c ((n : ℤ)-N) =
      (1/(Vmass x N k lam : ℂ))*∑ a ∈ D, ∑ q ∈ S,
        (if (n : ℤ) = (a : ℤ)*q+N then h a*c q else 0) := by
  classical
  let v := (n : ℤ)-N
  unfold Gh
  by_cases hv : 0 < v
  · change (if 0 < v then _ else _) = _
    simp only [hv,↓reduceIte]
    congr 1
    let I := Aset x N k lam
    have hsum : (∑ a ∈ I.filter (fun a => a ∣ v.toNat), (if a ∈ D then h a else 0)*c (v.toNat/a)) =
        ∑ a ∈ D, if a ∣ v.toNat then h a*c (v.toNat/a) else 0 := by
      rw [sum_filter]
      calc _ = ∑ a ∈ I, if a ∈ D then (if a ∣ v.toNat then h a*c (v.toNat/a) else 0) else 0 := by
                 apply sum_congr rfl
                 intro a _
                 by_cases h : a ∈ D <;> by_cases hd : a ∣ v.toNat <;> simp [h,hd]
           _ = _ := by rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hD]
    change (∑ a ∈ I.filter (fun a => a ∣ v.toNat), _) = _
    rw [hsum]
    apply sum_congr rfl
    intro a had
    have heq (q : ℕ) : (n : ℤ) = (a : ℤ)*q+N ↔ v.toNat = a*q := by
      rw [← Int.natCast_inj,Int.toNat_of_nonneg hv.le,Nat.cast_mul]
      dsimp [v]; omega
    by_cases hd : a ∣ v.toNat
    · have he (q : ℕ) : v.toNat = a*q ↔ q = v.toNat/a := by
        constructor
        · intro h
          rw [h,Nat.mul_div_cancel_left q (ha a had)]
        · rintro rfl; exact (Nat.mul_div_cancel' hd).symm
      simp_rw [heq,he]
      by_cases hq' : v.toNat/a ∈ S
      · simp [hd,hq']
      · simp [hd,hq',hc _ hq']
    · have hneg (q : ℕ) : ¬(n : ℤ) = (a : ℤ)*q+N := fun h => hd ⟨q,(heq q).mp h⟩
      simp [hd,hneg]
  · change (if 0 < v then _ else _) = _
    simp only [hv,↓reduceIte]
    have hn (a : ℕ) (had : a ∈ D) (q : ℕ) (hqs : q ∈ S) : ¬(n : ℤ) = (a : ℤ)*q+N := by
      intro he
      apply hv
      dsimp [v]; rw [he,add_sub_cancel_right]
      exact_mod_cast Nat.mul_pos (ha a had) (hq q hqs)
    rw [sum_eq_zero (fun a had => sum_eq_zero (fun q hqs => by simp [hn a had q hqs])),mul_zero]

end KcShiftTuple
