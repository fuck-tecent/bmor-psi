import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixDefs
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixSum

/-!
Refine the second marked interval by intersecting the general risk
condition with the additional bound on the gap for this particular box.
-/

open Finset
open scoped Classical
noncomputable section
namespace Wang2.Tail.Six

theorem slice_bound {P : Finset ℕ} {x w : ℕ → ℝ} {s : Finset ℕ}
    {t : ℝ} {a b c : ℕ} (hm : Measure P x w 0.16182) (hp : ∀ i ∈ s, t ≤ x i)
    (ht : 0.0172 ≤ t) (ha : 17200 ≤ a) (hb : b ≤ 72510) (hi : InBin t (a,b))
    (he : ∀ r : ℝ, RiskAt t (s.val.map x) r →
      2*10^6*(0.58002-(s.val.map x).sum-r-3*t) ≤ (c:ℝ)) :
    slice P x w t s / (0.579-3.5*t) ≤
      charge (min (width 0.0172 ((b:ℝ)/10^6)) ((c:ℝ)/(2*a)+1/10^6)) /
        (0.579-3.5 * ((b:ℝ)/10^6)) := by
  let τ : ℝ := max 0.0172 (t - c / 10^6)
  have ht₀ : 0 < t := by linarith
  have hτ : τ ≤ t := max_le ht (sub_le_self _ (by positivity))
  have ht₁ : (a:ℝ) ≤ 10^6*t := hi.1
  have ht₂ : 10^6*t ≤ (b:ℝ) := hi.2
  have ha₀ : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hb₀ : (b:ℝ) ≤ 72510 := by exact_mod_cast hb
  have htB : t ≤ (b:ℝ)/10^6 := by linarith
  have hb₁ := ht₀.trans_le htB
  have hs : slice P x w t s ≤ charge (width τ t) := by
    unfold slice
    refine marked_fee hm (filter_subset _ P) (by linarith) hτ ?_ ?_
    · have hsum : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i h => ht₀.le.trans (hp i h)
      unfold gap
      linarith
    · intro i h
      have hR : RiskAt t (s.val.map x) (x i) := (mem_filter.mp h).2
      have hE := he _ hR
      obtain ⟨hlt,_,hlo,hhi,_⟩ := hR
      unfold gap
      rw [sum_eq_multiset_sum]
      refine ⟨hlt, by linarith only [hlo], ?_⟩
      rw [le_sub_comm]
      exact max_le (by linarith only [hhi]) (by linarith only [hE])
  have hw : width τ t ≤ min (width 0.0172 ((b:ℝ)/10^6)) ((c:ℝ)/(2*a)+1/10^6) := by
    unfold width
    refine le_min (add_le_add_left ?_ _) (add_le_add_left ?_ _)
    · refine (div_le_div_of_nonneg_right
        (sub_le_sub_left (show 0.0172 ≤ τ from le_max_left _ _) t) (by positivity)).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [htB]
    · have hgap : t - τ ≤ (c:ℝ) / 10^6 := by
        linarith only [show t - c / 10^6 ≤ τ from le_max_right _ _]
      refine (div_le_div_of_nonneg_right hgap (by positivity)).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left ht₁ (Nat.cast_nonneg (α := ℝ) c)]
  have hw₀ := width_nonneg ht₀.le hτ
  have hd : 0 < 0.579-3.5*((b:ℝ)/10^6) := by linarith only [hb₀]
  have hd' : 0.579-3.5*((b:ℝ)/10^6) ≤ 0.579-3.5*t := by linarith only [htB]
  refine (div_le_div_of_nonneg_right (hs.trans (charge_mono hw₀ hw)) (hd.le.trans hd')).trans ?_
  exact div_le_div_of_nonneg_left (charge_nonneg (hw₀.trans hw)) hd hd'

theorem slice_le {P : Finset ℕ} {x w : ℕ → ℝ} {s : Finset ℕ}
    {t : ℝ} {a b c : ℕ} (hm : Measure P x w 0.16182) (hp : ∀ i ∈ s, t ≤ x i)
    (ht : 0.0172 ≤ t) (ha : 17200 ≤ a) (hb : b ≤ 72510) (hi : InBin t (a,b))
    (he : ∀ r : ℝ, RiskAt t (s.val.map x) r →
      2*10^6*(0.58002-(s.val.map x).sum-r-3*t) ≤ (c:ℝ)) :
    slice P x w t s / (0.579-3.5*t) ≤ (factorZ a b c:ℝ)/10^9 := by
  have hab : a ≤ b := by exact_mod_cast (show (a:ℝ) ≤ (b:ℝ) from hi.1.trans hi.2)
  exact (slice_bound hm hp ht ha hb hi he).trans (factorZ_bound ha hab hb)

end Wang2.Tail.Six
end
