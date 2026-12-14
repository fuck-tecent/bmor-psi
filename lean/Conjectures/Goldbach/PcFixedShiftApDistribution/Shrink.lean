import Conjectures.Goldbach.PcFixedShiftApDistribution.Separated

noncomputable section
open Finset ArithmeticFunction
open PCMom PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

def rho (b : ℕ) := 1 - ((b:ℝ)^3)⁻¹

theorem rho_spec {b : ℕ} (hb : 100 ≤ b) : 0 < rho b ∧ rho b < 1 := by
  have h : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have h1 : (1:ℝ) < (b:ℝ)^3 := one_lt_pow₀ h (by decide)
  unfold rho
  exact ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ h1),sub_lt_self _ (by positivity)⟩

theorem shifted_sine (x : ℝ) : 2 * |shift x| ≤ S x := by
  have h := sine_lower (abs_sub_round x)
  have he := speriod (x - round x) (round x)
  rw [sub_add_cancel] at he
  exact h.trans_eq he.symm

theorem pair_loss (x : ℝ) : ‖1 + e x‖ ≤ 2 - (S x)^2 := by
  have h := parallelogram_law_with_norm ℂ (e x) 1
  rw [eh,enorm,norm_one,add_comm (e x)] at h
  have h1 := su x
  have h2 := sn x
  apply le_of_sq_le_sq _ (by nlinarith)
  nlinarith [sq_nonneg ((S x)^2)]

theorem step_loss {m : ℕ} (hm : 2 ≤ m) (x : ℝ) :
    (m:ℝ) * G m x ≤ m - (S x)^2 := by
  have hp : (m:ℝ) ≠ 0 := by positivity
  rw [Geq,← mul_assoc,mul_inv_cancel₀ hp,one_mul]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [sum_range_add,show (∑ j ∈ range 2, e (j*x)) = 1 + e x by
    rw [sum_range_succ,sum_range_one]; simp [ez]]
  refine (norm_add_le _ _).trans ((add_le_add (pair_loss x) (norm_sum_le _ _)).trans ?_)
  simp only [enorm,sum_const,card_range,nsmul_eq_mul,mul_one]
  push_cast
  linarith

theorem shrink_step {b m : ℕ} (hm : Allowed b m) {x : ℝ}
    (hx : 1 ≤ 2*b*|shift x|) : G m x ≤ rho b := by
  obtain ⟨hb,h1,h2,_⟩ := dims hm
  have hp : (0:ℝ) < m := by positivity
  have hb' : (0:ℝ) < b := by positivity
  have h3 : (1:ℝ) ≤ (b:ℝ)*S x := by nlinarith [shifted_sine x]
  have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h3 2
  have h5 : (m:ℝ) * ((b:ℝ)^3)⁻¹ ≤ S x ^ 2 := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left h4 hb'.le,
      show (m:ℝ) ≤ b by exact_mod_cast h2]
  unfold rho
  apply le_of_mul_le_mul_left _ hp
  nlinarith [step_loss h1 x]

theorem block_shrink {b k : ℕ} (_hb : 100 ≤ b) (m : ℕ → ℕ) (x : ℝ) (i : ℕ)
    (hi : i < k) (hm : Allowed b (m i))
    (hx : 1 ≤ 2*b*|shift ((b:ℝ)^i*x)|) :
    A b m k x ≤ rho b := by
  let f := fun j => G (m j) ((b:ℝ)^j*x)
  have h : A b m k x = f i * ∏ j ∈ (range k).erase i, f j :=
    (mul_prod_erase _ _ (mem_range.mpr hi)).symm
  rw [h]
  exact (mul_le_of_le_one_right (gn _ _) (prod_le_one₀ (fun _ _ => gn _ _)
    (fun _ _ => gu _ _))).trans (shrink_step hm hx)

theorem shift_next {b : ℕ} {x : ℝ} (hx : 2*b*|shift x| < 1) :
    shift ((b:ℝ)*x) = b * shift x := by
  have he : |(b:ℝ)*x - ↑((b:ℤ)*round x)| < 1/2 := by
    push_cast
    rw [← mul_sub,abs_mul,Nat.abs_cast]
    unfold shift at hx
    linarith
  have h1 := abs_sub_round ((b:ℝ)*x)
  have h2 := abs_sub_le (↑(round ((b:ℝ)*x)):ℝ) ((b:ℝ)*x) (↑((b:ℤ)*round x):ℝ)
  rw [abs_sub_comm (↑(round ((b:ℝ)*x)):ℝ) ((b:ℝ)*x)] at h2
  have h3 : round ((b:ℝ)*x) - (b:ℤ)*round x = 0 := by
    by_contra hn
    have h4 := int_gap hn
    rw [Int.cast_sub] at h4
    linarith
  unfold shift
  rw [sub_eq_zero.mp h3,Int.cast_mul,Int.cast_natCast,mul_sub]

theorem hit_block {b k : ℕ} (_hb : 100 ≤ b) {x : ℝ} (hx : 1 < 2*(b:ℝ)^k * |shift x|) :
    ∃ i < k, 1 ≤ 2*b*|shift ((b:ℝ)^i*x)| := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero] at hx
    exfalso
    have he := abs_sub_round x
    unfold shift at hx
    linarith
  | succ k ih =>
    by_cases h : 1 ≤ 2*b*|shift x|
    · exact ⟨0,by omega,by simpa using h⟩
    have h1 : 1 < 2*(b:ℝ)^k * |shift ((b:ℝ)*x)| := by
      rw [shift_next (not_le.mp h),abs_mul,Nat.abs_cast]
      rw [pow_succ] at hx
      linarith
    obtain ⟨i,hi,hi'⟩ := ih h1
    exact ⟨i+1,by omega,by rwa [pow_succ,mul_assoc ((b:ℝ)^i)]⟩

end PCDist
