import Conjectures.Goldbach.Anon12Factor.AfClean
import Conjectures.Goldbach.Anon12Factor.AfSplit
import Conjectures.Goldbach.Anon12Factor.AfSSum
import Conjectures.Goldbach.Anon12Factor.AfRecip

namespace Conjectures.Goldbach.Anon12Factor_aux

open Finset Filter Topology Ogp12ErdosTotal_aux Ogp12SieveShift_aux
open scoped Classical
noncomputable section

def AfUpperBound (a : ℕ) (ε δ : ℝ) :=
  ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, q.Prime →
      (X:ℝ)^(0.1:ℝ) ≤ q → (q:ℝ) < (X:ℝ)^(0.4:ℝ) →
      ∀ I : Finset ℕ, (∀ p ∈ I, p.Prime ∧
        (∃ u v : ℕ, u.Prime ∧ (X:ℝ)^(0.4:ℝ)<u ∧ p=u^2+v^2) ∧
        (X:ℝ)^(1-δ)<p ∧ p≤X ∧ q ∣ p+a) →
      (I.card:ℝ) ≤ ssBase X * (ssG (-(a:ℤ)) q * ((1+ε)/(1/2-ssT X q))) +
        (X:ℝ)^(1-δ)/q

set_option maxHeartbeats 800000 in
theorem afLarge (h : SsVolume) {a : ℕ} (ha : 0 < a) {η b ε δ κ : ℝ}
    (hη : 0.1 ≤ η) (hηb : η < b) (hb : b < 0.4) (he : 0 < ε)
    (hd : 0 < δ) (hk : κ ≤ δ) (hf : AfUpperBound a ε δ) :
    ∀ᶠ X : ℕ in atTop, afMass a (afClean κ X) (ssBlock X η b) ≤
      ((1+ε)*(afInt η b + ε)+ε)*(ssBase X*Real.log X) := by
  have hc : -(a:ℤ) ≠ 0 := by omega
  unfold AfUpperBound at hf
  filter_upwards [hf,afSum hc hη hηb hb he,afRecip,
    afPowSmall h (b:=1-δ) (by linarith) 4 he,ssBase_pos h,eventually_gt_atTop 1]
    with X hfix hsum hrec herr hbase hx
  have hx' : 1 < (X:ℝ) := Nat.one_lt_cast.mpr hx
  have hl := Real.log_pos hx'
  have hsub : ssBlock X η b ⊆ ssBlock X 0.1 0.4 := by
    intro q hm
    obtain ⟨hp,h1,h2⟩ := ssBlock_mem.mp hm
    exact ssBlock_mem.mpr ⟨hp,(Real.rpow_le_rpow_of_exponent_le hx'.le hη).trans h1,
      h2.trans_le (Real.rpow_le_rpow_of_exponent_le hx'.le hb.le)⟩
  have hr : ∑ q ∈ ssBlock X η b, 1/(q:ℝ) ≤ 4 :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans hrec
  have hq (q : ℕ) (hm : q ∈ ssBlock X η b) :
      Real.log q * (afFiber a (afClean κ X) q).card ≤ (1+ε)*(ssBase X*Real.log X)*
        (ssG (-(a:ℤ)) q * (ssT X q / (1/2-ssT X q))) +
        ((X:ℝ)^(1-δ)*Real.log X)*(1/(q:ℝ)) := by
    obtain ⟨hp,h1,h2⟩ := ssBlock_mem.mp (hsub hm)
    have hI := hfix q hp h1 h2 (afFiber a (afClean κ X) q) (by
      intro p hpm
      obtain ⟨hcl,hdiv⟩ := mem_filter.mp hpm
      obtain ⟨hp',hu,h3,h4⟩ := afClean_mem hcl
      exact ⟨hp',hu,(Real.rpow_le_rpow_of_exponent_le hx'.le
        (sub_le_sub_left hk 1)).trans_lt h3,h4,hdiv⟩)
    refine (mul_le_mul_of_nonneg_left hI (Real.log_natCast_nonneg _)).trans ?_
    rw [mul_add]
    refine add_le_add (le_of_eq ?_) ?_
    · unfold ssT
      simp only [div_eq_mul_inv]
      field_simp
    · have hqX := h2.le.trans (Real.rpow_le_self_of_one_le hx'.le (by norm_num : (0.4:ℝ) ≤ 1))
      have hqL := Real.log_le_log (Nat.cast_pos.mpr hp.pos) hqX
      exact (mul_le_mul_of_nonneg_right hqL (by positivity :
        0 ≤ (X:ℝ)^(1-δ)/q)).trans_eq (by ring)
  refine (sum_le_sum hq).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have h1 := mul_le_mul_of_nonneg_left hsum
    (show 0 ≤ (1+ε)*(ssBase X*Real.log X) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hr (show 0 ≤ (X:ℝ)^(1-δ)*Real.log X by positivity)
  linarith only [h1,h2,mul_le_mul_of_nonneg_right herr hl.le]

end
end Conjectures.Goldbach.Anon12Factor_aux
