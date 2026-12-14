import Mathlib.NumberTheory.Harmonic.Bounds
import Conjectures.Goldbach.Ogp12FactorWeighted.FwPInduct

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
namespace PDisp
open Finset
noncomputable section

lemma reciprocal_sum {N : ℕ} (hn : 1 ≤ N) :
    (∑ s ∈ Icc 1 N, (1:ℝ)/s) ≤ 1 + Real.log N := by
  simpa only [one_div,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    using harmonic_le_one_add_log N

lemma multiples_sum {N : ℕ} (hn : 1 ≤ N) (d : ℕ) (hd : 1 ≤ d)
    {S : Finset ℕ} (hs : S ⊆ Icc 1 N) :
    (∑ s ∈ S with d ∣ s, (1:ℝ)/s) ≤ (1+Real.log N)/d := by
  let A := S.filter fun s => d ∣ s
  have hA : ∀ s ∈ A, d * (s / d) = s := fun _ h => Nat.mul_div_cancel' (mem_filter.mp h).2
  have hi : Set.InjOn (fun s => s / d) A := by
    intro i hi j hj he
    exact (hA i hi).symm.trans ((congrArg (d * ·) he).trans (hA j hj))
  have hb : A.image (fun s => s/d) ⊆ Icc 1 N := by
    intro i hi
    obtain ⟨s,h,rfl⟩ := mem_image.mp hi
    obtain ⟨hl,hr⟩ := mem_Icc.mp (hs (mem_filter.mp h).1)
    refine mem_Icc.mpr ⟨?_,(Nat.div_le_self _ _).trans hr⟩
    exact Nat.div_pos (Nat.le_of_dvd hl (mem_filter.mp h).2) hd
  calc
    _ = (∑ i ∈ A.image (fun s => s/d), (1:ℝ)/i) / d := by
      rw [sum_image hi, sum_div]
      refine sum_congr rfl fun s h => ?_
      rw [div_div, mul_comm, ← Nat.cast_mul, hA s h]
    _ ≤ _ := by
      refine div_le_div_of_nonneg_right (le_trans ?_ (reciprocal_sum hn)) (by positivity)
      exact sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ => by positivity)

lemma gcd_sum {N : ℕ} (hn : 1 ≤ N) {S : Finset ℕ} (hs : S ⊆ Icc 1 N) :
    (∑ s ∈ S, ∑ t ∈ S, (s.gcd t:ℝ) / ((s:ℝ)*t)) ≤ (1+Real.log N)^3 := by
  let L := 1 + Real.log N
  have hl : 0 ≤ L := add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hn))
  let W (d n : ℕ) : ℝ := if d ∣ n then 1/(n:ℝ) else 0
  have hw : ∀ d n, 0 ≤ W d n := by
    intro d n; dsimp [W]; split <;> positivity
  calc
    _ ≤ ∑ s ∈ S, ∑ t ∈ S, ∑ d ∈ Icc 1 N, (d:ℝ) * W d s * W d t := by
      refine sum_le_sum fun s hs' => sum_le_sum fun t ht' => ?_
      obtain ⟨hl',hr'⟩ := mem_Icc.mp (hs hs')
      have hg : s.gcd t ∈ Icc 1 N := mem_Icc.mpr
        ⟨Nat.gcd_pos_of_pos_left t hl', (Nat.gcd_le_left t hl').trans hr'⟩
      have hb := single_le_sum (f := fun d : ℕ => (d:ℝ)*W d s*W d t)
        (fun d _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw _ _)) (hw _ _)) hg
      refine le_trans (le_of_eq ?_) hb
      simp only [W, if_pos (Nat.gcd_dvd_left s t), if_pos (Nat.gcd_dvd_right s t),div_eq_mul_inv,mul_inv]
      ring
    _ = ∑ d ∈ Icc 1 N, (d:ℝ) * (∑ s ∈ S, W d s)^2 := by
      simp_rw [sum_comm (s := S) (t := Icc 1 N)]
      simp only [sq,mul_sum,sum_mul]
      refine sum_congr rfl fun d _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring
    _ ≤ ∑ d ∈ Icc 1 N, L^2 * (1/(d:ℝ)) := by
      refine sum_le_sum fun d hd => ?_
      have hd' := (mem_Icc.mp hd).1
      have hw' : (∑ s ∈ S, W d s) ≤ L/d := by
        simpa only [W,sum_filter,L] using multiples_sum hn d hd' hs
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ => hw _ _) hw' 2)
        (Nat.cast_nonneg d)).trans_eq ?_
      have hdp : (0:ℝ) < d := Nat.cast_pos.mpr hd'
      field_simp
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (reciprocal_sum hn) (sq_nonneg L)).trans_eq
        (by dsimp [L]; ring)

end
end PDisp
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
