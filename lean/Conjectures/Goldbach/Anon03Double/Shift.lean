import Mathlib

open Finset
open scoped Classical
noncomputable section
namespace ADouble.TI

/-- A common representative of the additive inverse of h for all the box moduli. -/
def offset (Q h : ℕ) : ℕ := h * Q.factorial - h

lemma offset_dvd {Q d : ℕ} (h : ℕ) (hd : 1 ≤ d) (hdQ : d ≤ Q) :
    d ∣ h + offset Q h := by
  unfold offset
  have hh : h ≤ h * Q.factorial := Nat.le_mul_of_pos_right h Q.factorial_pos
  rw [Nat.add_sub_of_le hh]
  exact dvd_mul_of_dvd_right (Nat.dvd_factorial hd hdQ) _

lemma offset_coprime {Q d h : ℕ} (hd : 1 ≤ d) (hdQ : d ≤ Q) (hc : h.Coprime d) :
    (offset Q h).Coprime d := by
  refine Nat.coprime_of_dvd' (fun p _ hp hpd => ?_)
  have hp' : p ∣ h := (Nat.dvd_add_iff_left hp).mpr (hpd.trans (offset_dvd h hd hdQ))
  exact hc.gcd_eq_one ▸ Nat.dvd_gcd hp' hpd

def endpt (X h p : ℕ) : ℕ := min X ((X-1+h)/p)

lemma endpt_le (X h p : ℕ) : endpt X h p ≤ X := min_le_left _ _

lemma endpt_mul {X h : ℕ} (hh : h ≤ X) (p : ℕ) :
    endpt X h p * p ≤ 2 * X := by
  have h' := Nat.mul_le_mul_right p (show endpt X h p ≤ (X-1+h)/p from min_le_right _ _)
  exact h'.trans ((Nat.div_mul_le_self _ p).trans (by omega))

lemma repr_reindex {X h d p y : ℕ} (hX : 1 ≤ X) (hd : 1 ≤ d)
    (hp : p.Prime) (hph : h < p) (hy : d ∣ h+y) (F : ℕ → ℂ) :
    (∑ m ∈ Ioc 0 ((X - 1) / d),
      if p ∣ d * m + h ∧ 1 ≤ d * m + h then F ((d * m + h) / p) else 0) =
    ∑ t ∈ Icc 1 (endpt X h p), if d ∣ p*t+y then F t else 0 := by
  rw [← sum_filter, ← sum_filter]
  refine sum_nbij' (fun m => (d*m+h)/p) (fun t => (p*t-h)/d) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    obtain ⟨hm,hdiv,hpos⟩ := mem_filter.mp hm
    have hle : d*m ≤ X-1 := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hd).mp (mem_Ioc.mp hm).2
    have ht := Nat.mul_div_cancel' hdiv
    have hq : 1 ≤ (d*m+h)/p := Nat.div_pos (Nat.le_of_dvd hpos hdiv) hp.pos
    have hqX : (d*m+h)/p ≤ X := by
      by_contra! hh
      have hm' := Nat.mul_le_mul_left p (show X+1 ≤ (d*m+h)/p by omega)
      rw [Nat.mul_add, Nat.mul_one, ht] at hm'
      have := Nat.le_mul_of_pos_left X hp.pos
      omega
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hq, le_min hqX (Nat.div_le_div_right (by omega))⟩,?_⟩
    rw [ht, Nat.add_assoc]
    exact dvd_add (dvd_mul_right _ _) hy
  · intro t ht
    obtain ⟨ht,hdiv⟩ := mem_filter.mp ht
    obtain ⟨ht1,ht2⟩ := mem_Icc.mp ht
    have hp1 : h < p*t := hph.trans_le (Nat.le_mul_of_pos_right p ht1)
    have hp2 : p*t ≤ X-1+h := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hp.pos).mp (ht2.trans (min_le_right _ _))
    have hdv : d ∣ p*t-h := by
      rw [Nat.dvd_add_iff_left hy, show p*t-h+(h+y) = p*t+y by omega]
      exact hdiv
    have hm := Nat.mul_div_cancel' hdv
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdv) hd,
      Nat.div_le_div_right (by omega)⟩,?_,?_⟩
    · rw [hm,Nat.sub_add_cancel hp1.le]
      exact dvd_mul_right p t
    · rw [hm,Nat.sub_add_cancel hp1.le]
      omega
  · intro m hm
    obtain ⟨_,hdiv,_⟩ := mem_filter.mp hm
    rw [Nat.mul_div_cancel' hdiv,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ hd]
  · intro t ht
    obtain ⟨ht,hdiv⟩ := mem_filter.mp ht
    have hp1 : h < p*t := hph.trans_le (Nat.le_mul_of_pos_right p (mem_Icc.mp ht).1)
    have hdv : d ∣ p*t-h := by
      rw [Nat.dvd_add_iff_left hy, show p*t-h+(h+y) = p*t+y by omega]
      exact hdiv
    rw [Nat.mul_div_cancel' hdv,Nat.sub_add_cancel hp1.le,Nat.mul_div_cancel_left _ hp.pos]

end ADouble.TI
end
