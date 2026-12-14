import Conjectures.Goldbach.Anon03Single.AsIExpandDefs
import Conjectures.Goldbach.Anon03Single.AsIBox
import Conjectures.Goldbach.Anon03Single.AsIRc

open Finset
open scoped Classical
namespace ASingle.TI

/-- The divisors of each scale give the exact expansion of its divisibility
indicator. The factor coprime to the shift need not be prime. -/
lemma sum_box_eq_big {z S W h Q p : ℕ} (hQ : S*S*W*W ≤ Q)
    (hp : p.Coprime h) (t : ℕ) :
    (∑ i ∈ box z S W h, if scale i ∣ p*t+h then wt i else 0) =
      big 0 Q (amp z S W h) h p t := by
  unfold big amp
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hm : 0 < scale i := scale_pos hi
  by_cases hc : p.Coprime (scale i)
  · have he : (Ioc 0 Q).filter (fun r => p.Coprime (scale i) ∧ r ∣ scale i) =
        (scale i).divisors := by
      ext r
      simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
      exact ⟨fun a => ⟨a.2.2, hm.ne'⟩, fun a =>
        ⟨⟨Nat.pos_of_dvd_of_pos a.1 hm, (Nat.le_of_dvd hm a.1).trans
          ((scale_le hi).trans hQ)⟩, hc, a.1⟩⟩
    simp only [ite_mul, zero_mul]
    rw [← sum_filter, he, ← mul_sum, rc_sum hm]
    split
    · exact (div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')).symm
    · exact (mul_zero _).symm
  · have hn : ¬ scale i ∣ p*t+h :=
      fun hd => hc (((Nat.coprime_mul_left_add_right p h t).mpr hp).coprime_dvd_right hd)
    simp [hn, hc]

end ASingle.TI
