import Conjectures.Goldbach.PcFixedShiftApDistribution.Digits
import Conjectures.Goldbach.PcFixedShiftApDistribution.Harmonic

noncomputable section
open Finset ArithmeticFunction
open PCMom PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

def edge (i : ℕ) : ℝ := if i = 0 then 1 else 25/48 * (i:ℝ)⁻¹
def cap (b i : ℕ) := edge i + edge (b-1-i)

theorem edge_nn (i : ℕ) : 0 ≤ edge i := by unfold edge; split <;> positivity
theorem cap_nn (b i : ℕ) : 0 ≤ cap b i := add_nonneg (edge_nn _) (edge_nn _)

theorem sine_lower {x : ℝ} (hx : |x| ≤ 1/2) : 2 * |x| ≤ S x := by
  have h : |Real.pi*x| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  refine le_trans (le_of_eq ?_) (Real.mul_abs_le_abs_sin h)
  rw [abs_mul,abs_of_pos Real.pi_pos]
  field_simp

theorem sine_lower' {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1/2) : 2*x ≤ S x := by
  simpa only [abs_of_nonneg hx] using sine_lower (x := x) (by rwa [abs_of_nonneg hx])

theorem edge_le {b n i : ℕ} (hn : Allowed b n) {x : ℝ} (hi : 2*i ≤ (b:ℝ)*S x) :
    G n x ≤ edge i := by
  by_cases h : i = 0
  · rw [edge,ite_eq_left h]; exact gu _ _
  obtain ⟨hb,hn1,_,hs⟩ := dims hn
  have hb' : (0:ℝ) < b := by positivity
  have hn' : (0:ℝ) < n := by positivity
  have hi' : (0:ℝ) < i := by positivity
  have hs' : 24 * (b:ℝ) ≤ 25 * n := by exact_mod_cast hs
  have hh : (n:ℝ) * (G n x * S x) ≤ 1 := by
    rw [sineK,← mul_assoc,mul_inv_cancel₀ hn'.ne',one_mul]
    exact su _
  have hh' := mul_le_mul_of_nonneg_left hi (gn n x)
  rw [edge,ite_eq_right h,← div_eq_mul_inv,le_div_iff₀ hi']
  apply le_of_mul_le_mul_left _ hn'
  nlinarith only [hs',mul_le_mul_of_nonneg_left hh' hn'.le,mul_le_mul_of_nonneg_left hh hb'.le]

theorem cap_le {b n i : ℕ} (hn : Allowed b n) {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1)
    (hi : (i:ℝ) ≤ b*x) (hi' : (b:ℝ)*x < i+1) :
    G n x ≤ cap b i := by
  obtain ⟨hb,_,_⟩ := dims hn
  have hb' : (0:ℝ) < b := by positivity
  unfold cap
  rcases le_total x (1/2) with h|h
  · apply le_trans _ (le_add_of_nonneg_right (edge_nn _))
    exact edge_le hn (by nlinarith [sine_lower' hx h])
  · apply le_trans _ (le_add_of_nonneg_left (edge_nn _))
    have he : S (1-x) = S x := by
      simpa only [Int.cast_one,show -x+1 = 1-x by ring,sneg] using speriod (-x) 1
    have h1 := sine_lower' (x := 1-x) (by linarith) (by linarith)
    rw [he] at h1
    apply edge_le hn
    have h2 : i+1 ≤ b := by
      have : (i:ℝ) < b := by nlinarith
      exact Nat.succ_le_of_lt (by exact_mod_cast this)
    rw [Nat.cast_sub (by omega : i ≤ b-1),Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one]
    nlinarith

theorem sum_edge {b : ℕ} (hb : 0 < b) :
    ∑ i ∈ range b, edge i ≤ 1 + 25/48 * (1+Real.log b) := by
  have he : (range b).erase 0 ⊆ Icc 1 b := by
    intro i hi
    rw [mem_erase,mem_range] at hi
    rw [mem_Icc]
    omega
  rw [← add_sum_erase _ _ (mem_range.mpr hb : 0 ∈ range b),show edge 0 = 1 by simp [edge]]
  apply add_le_add le_rfl
  calc
    _ = ∑ i ∈ (range b).erase 0, 25/48 * (i:ℝ)⁻¹ :=
      sum_congr rfl fun _ hi => ite_eq_right (mem_erase.mp hi).1
    _ ≤ ∑ i ∈ Icc 1 b, 25/48 * (i:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (harm_le b) (by norm_num)

theorem log_growth {x : ℝ} (hx : 100 ≤ x) :
    2 + 25/24 * (1+Real.log x) ≤ x^(12/25:ℝ) := by
  have hp : 0 < x := by linarith
  have hl : Real.log 100 ≤ 5 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    rw [show (5:ℝ) = (5:ℕ) * (1:ℝ) by norm_num,Real.exp_nat_mul]
    exact (by norm_num : (100:ℝ) ≤ (2.7:ℝ)^5).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _)
  have h9 : (9:ℝ) ≤ (100:ℝ)^(12/25:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (25:ℕ) ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 100),
      show (12/25:ℝ)*(25:ℕ) = (12:ℕ) by norm_num,Real.rpow_natCast]
    norm_num
  have h := Real.log_le_sub_one_of_pos (show 0 < (x/100)^(12/25:ℝ) by positivity)
  rw [Real.log_rpow (by positivity),Real.log_div hp.ne' (by norm_num)] at h
  have ht : 1 ≤ (x/100)^(12/25:ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have he : x^(12/25:ℝ) = (100:ℝ)^(12/25:ℝ) * (x/100)^(12/25:ℝ) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity),show (100:ℝ)*(x/100) = x by ring]
  rw [he]
  linarith only [h,ht,hl,mul_le_mul_of_nonneg_right h9 (zero_le_one.trans ht)]

theorem sum_cap {b : ℕ} (hb : 100 ≤ b) :
    ∑ i ∈ range b, cap b i ≤ (b:ℝ)^(12/25:ℝ) := by
  unfold cap
  rw [sum_add_distrib,sum_range_reflect]
  linarith [sum_edge (show 0 < b by omega),log_growth (by exact_mod_cast hb : (100:ℝ) ≤ b)]

end PCDist
