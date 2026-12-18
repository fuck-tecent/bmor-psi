import Mathlib

open scoped ComplexConjugate
open Finset
noncomputable section
namespace SquareWindow

def ph (x : ℝ) := Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ))

lemma ph_zero : ph 0 = 1 := by simp [ph]

lemma ph_norm (x : ℝ) : ‖ph x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

lemma ph_add (x y : ℝ) : ph (x+y) = ph x * ph y := by
  unfold ph
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma ph_neg (x : ℝ) : ph (-x) = conj (ph x) := by
  unfold ph
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul,Complex.conj_I,Complex.conj_ofReal,mul_neg,Complex.ofReal_neg, neg_mul]

lemma ph_sub (x y : ℝ) : ph (x-y) = ph x * conj (ph y) := by
  rw [sub_eq_add_neg,ph_add,ph_neg]

lemma ph_pow (x : ℝ) (n : ℕ) : ph (x*n) = ph x ^ n := by
  unfold ph
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma ph_nat (n : ℕ) : ph n = 1 := by
  unfold ph
  rw [show Complex.I * ((2 * Real.pi * (n:ℝ) : ℝ) : ℂ) =
    ((n:ℤ):ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I _

lemma ph_div {q : ℕ} (hq : 0 < q) (m : ℕ) :
    ph ((m:ℝ)/q) = 1 ↔ q ∣ m := by
  have hq₀ : (q:ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    obtain ⟨z,hz⟩ := Complex.exp_eq_one_iff.mp h
    have h' : ((m:ℝ)/q : ℝ) = (z:ℝ) := by
      apply Complex.ofReal_injective
      apply mul_right_cancel₀ (show (2*Real.pi*Complex.I : ℂ) ≠ 0 by
        exact mul_ne_zero (by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)) Complex.I_ne_zero)
      rw [Complex.ofReal_intCast,← hz]
      push_cast
      ring
    rw [div_eq_iff hq₀,mul_comm] at h'
    exact Int.natCast_dvd_natCast.mp ⟨z,by exact_mod_cast h'⟩
  · rintro ⟨n,rfl⟩
    rw [Nat.cast_mul, mul_div_cancel_left₀ _ hq₀, ph_nat]

def geo (n : ℕ) (x : ℝ) := ∑ j ∈ range n, ph (x*j)

lemma geo_pow (n : ℕ) (x : ℝ) : geo n x = ∑ j ∈ range n, ph x ^ j := by
  simp only [geo,ph_pow]

lemma geo_count (n : ℕ) (x : ℝ) : ‖geo n x‖ ≤ (n:ℝ) := by
  unfold geo
  apply (norm_sum_le _ _).trans
  simp [ph_norm]

lemma geo_orth {q : ℕ} (hq : 0 < q) (m : ℕ) :
    geo q ((m:ℝ)/q) = if q ∣ m then (q:ℂ) else 0 := by
  rw [geo_pow]
  split_ifs with h
  · simp [(ph_div hq m).mpr h]
  · rw [geom_sum_eq (mt (ph_div hq m).mp h),← ph_pow,div_mul_cancel₀ _ (by positivity : (q:ℝ) ≠ 0),
      ph_nat,sub_self,zero_div]

lemma chord {x : ℝ} (hx : |x| ≤ 1/2) : 2*|x| ≤ ‖ph x - 1‖ := by
  unfold ph
  rw [Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    show 2*Real.pi*x/2 = Real.pi*x by ring]
  have h := Real.mul_abs_le_abs_sin (x := Real.pi*x) (by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos])
  rw [abs_mul,abs_of_pos Real.pi_pos,← mul_assoc,
    div_mul_cancel₀ _ Real.pi_pos.ne'] at h
  linarith [abs_nonneg x]

lemma geo_bound (n : ℕ) {x : ℝ} (h₀ : x ≠ 0) (hx : |x| ≤ 1/2) :
    ‖geo n x‖ ≤ 1/|x| := by
  have h : ‖geo n x‖ * ‖ph x - 1‖ ≤ 2 := by
    rw [← norm_mul, geo_pow,geom_sum_mul]
    apply (norm_sub_le _ _).trans
    rw [norm_pow,ph_norm,one_pow,norm_one]
    norm_num
  rw [le_div_iff₀ (abs_pos.mpr h₀)]
  linarith [mul_le_mul_of_nonneg_left (chord hx) (norm_nonneg (geo n x))]

end SquareWindow
end
