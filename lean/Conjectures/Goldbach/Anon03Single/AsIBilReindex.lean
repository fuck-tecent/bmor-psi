import Conjectures.Goldbach.Anon03Single.AsIExpandDefs

namespace ASingle.TI
open Finset

/-- On the positive part of the shift the equality d*m = p*t+h gives a
bijection. The endpoint is exclusive in the original variable d*m. -/
lemma repr_reindex {X h d p : ℕ} (hX : 1 ≤ X) (hh : 1 ≤ h) (hd : 1 ≤ d)
    (hp : p.Prime) (F : ℕ → ℂ) :
    (∑ m ∈ Ioc 0 ((X - 1) / d),
      if p ∣ d * m - h ∧ 1 ≤ d * m - h then F ((d * m - h) / p) else 0) =
    ∑ t ∈ Icc 1 (endpt X h p), if d ∣ p*t+h then F t else 0 := by
  rw [← sum_filter, ← sum_filter]
  refine sum_nbij' (fun m => (d*m-h)/p) (fun t => (p*t+h)/d) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    obtain ⟨hm,hdiv,hpos⟩ := mem_filter.mp hm
    have hle : d*m ≤ X-1 := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hd).mp (mem_Ioc.mp hm).2
    have hlt : d*m < X := by omega
    have ht : p*((d*m-h)/p)+h = d*m := by rw [Nat.mul_div_cancel' hdiv]; omega
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,ht.symm ▸ dvd_mul_right d m⟩
    · exact Nat.pos_of_mul_pos_left (show 0 < p*((d*m-h)/p) by omega)
    · rw [endpt, Nat.le_div_iff_mul_le hp.pos, mul_comm, Nat.mul_div_cancel' hdiv]
      omega
  · intro t ht
    obtain ⟨ht,hdiv⟩ := mem_filter.mp ht
    obtain ⟨ht1,ht2⟩ := mem_Icc.mp ht
    have hp1 := Nat.mul_pos hp.pos ht1
    have hp2 : p*t ≤ X-1-h := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hp.pos).mp ht2
    have hm : d*((p*t+h)/d) = p*t+h := Nat.mul_div_cancel' hdiv
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,?_,?_⟩
    · exact Nat.pos_of_mul_pos_left (show 0 < d*((p*t+h)/d) by omega)
    · exact Nat.div_le_div_right (by omega)
    · rw [hm,Nat.add_sub_cancel]
      exact dvd_mul_right p t
    · rw [hm,Nat.add_sub_cancel]
      exact hp1
  · intro m hm
    obtain ⟨_,hdiv,hpos⟩ := mem_filter.mp hm
    rw [Nat.mul_div_cancel' hdiv,Nat.sub_add_cancel (by omega),Nat.mul_div_cancel_left _ hd]
  · intro t ht
    have hdiv := (mem_filter.mp ht).2
    rw [Nat.mul_div_cancel' hdiv,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ hp.pos]

end ASingle.TI
