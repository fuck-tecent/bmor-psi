import Conjectures.Goldbach.Ogp01Maass.Part9Convolution

noncomputable section
namespace MaassReduction.Harcos

open MaassMode Finset
open scoped ComplexConjugate

def packet (a : ℕ → ℂ) (T r : ℕ) (W : ℝ → ℝ) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 T, ((W (r*n) : ℝ) : ℂ)*a n*e ((r:ℝ)*n*x)

theorem packet_continuous (a : ℕ → ℂ) (T r : ℕ) (W : ℝ → ℝ) :
    Continuous (packet a T r W) := by
  unfold packet
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul (e_cont.comp (continuous_const.mul continuous_id'))

theorem e_orthogonal (k : ℤ) :
    (∫ x in (0:ℝ)..1, e (k*x)) = if k = 0 then 1 else 0 := by
  by_cases h : k = 0
  · simp [h,e]
  let c : ℂ := ((-k:ℤ) : ℂ) * (2 * Real.pi * Complex.I)
  have hc : c ≠ 0 := by
    unfold c
    exact mul_ne_zero (by exact_mod_cast neg_ne_zero.mpr h)
      (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_pos.ne')) Complex.I_ne_zero)
  have he (x : ℝ) : e (k*x) = Complex.exp (c*x) := by
    unfold e c
    push_cast
    congr 1
    ring
  simp_rw [he]
  rw [integral_exp_mul_complex hc]
  simp [h, show Complex.exp c = 1 from Complex.exp_int_mul_two_pi_mul_I (-k)]

theorem e_conj (x : ℝ) : conj (e x) = e (-x) := by
  rw [e,e,← Complex.exp_conj]
  simp [map_ofNat]

theorem packet_expansion (a : ℕ → ℂ) (T p r : ℕ) (b : ℤ) (W G : ℝ → ℝ) (x : ℝ) :
    e (-(b:ℝ)*x) * (packet a T r W x * conj (packet a T p G x)) =
    ∑ uv ∈ (Icc 1 T) ×ˢ (Icc 1 T),
      (((W (r*uv.1) * G (p*uv.2) : ℝ) : ℂ) * (a uv.1 * conj (a uv.2))) *
        e (((((r:ℤ)*uv.1 - (p:ℤ)*uv.2 - b) : ℤ) : ℝ)*x) := by
  rw [packet,packet,map_sum,sum_product,sum_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [map_mul, Complex.conj_ofReal, e_conj,Complex.ofReal_mul]
  push_cast
  rw [show ((r:ℝ)*i - (p:ℝ)*j - b)*x =
    -(b:ℝ)*x + ((r:ℝ)*i*x + -((p:ℝ)*j*x)) by ring, e_add,e_add]
  ring

theorem packet_identity (a : ℕ → ℂ) (T p r : ℕ) (b : ℤ) (W G : ℝ → ℝ) :
    (∑ uv ∈ ((Icc 1 T) ×ˢ (Icc 1 T)).filter (fun uv => (r:ℤ)*uv.1 - (p:ℤ)*uv.2 = b),
      ((W (r*uv.1) * G (p*uv.2) : ℝ) : ℂ) * (a uv.1 * conj (a uv.2))) =
    ∫ x in (0:ℝ)..1, e (-(b:ℝ)*x) * (packet a T r W x * conj (packet a T p G x)) := by
  let c (uv : ℕ × ℕ) := ((W (r*uv.1) * G (p*uv.2) : ℝ) : ℂ) * (a uv.1 * conj (a uv.2))
  let k (uv : ℕ × ℕ) := (r:ℤ)*uv.1 - (p:ℤ)*uv.2 - b
  simp_rw [packet_expansion]
  rw [intervalIntegral.integral_finsetSum (f := fun uv x => c uv * e (k uv*x))
    (fun uv _ => (continuous_const.mul
      (e_cont.comp (continuous_const.mul continuous_id'))).intervalIntegrable _ _),sum_filter]
  apply sum_congr rfl
  intro uv _
  rw [intervalIntegral.integral_const_mul, e_orthogonal]
  simp [k,c,sub_eq_zero, mul_ite]

theorem packet_parseval (a : ℕ → ℂ) (T r : ℕ) (W : ℝ → ℝ) (hr : 0 < r) :
    (∫ x in (0:ℝ)..1, ‖packet a T r W x‖^2) =
      ∑ n ∈ Icc 1 T, W (r*n)^2 * ‖a n‖^2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, Complex.ofReal_sum]
  have h := (packet_identity a T r r 0 W W).symm
  have he0 : e 0 = 1 := by simp [e]
  simp only [Int.cast_zero,neg_zero,zero_mul,he0,one_mul,Complex.mul_conj,
    Complex.normSq_eq_norm_sq] at h
  rw [h, sum_filter, sum_product]
  apply sum_congr rfl
  intro i hi
  rw [sum_eq_single_of_mem i hi]
  · simp only [sub_self,ite_true,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.ofReal_mul,pow_two]
  intro j _ hj
  have hne : (r:ℤ)*i - (r:ℤ)*j ≠ 0 := by
    intro he
    exact hj (Int.ofNat_inj.mp (mul_left_cancel₀
      (by exact_mod_cast hr.ne' : (r:ℤ) ≠ 0) (sub_eq_zero.mp he))).symm
  exact ite_eq_right hne

theorem packet_second {a : ℕ → ℂ} (ha : LinearSecond a) (D : ℕ → ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {T r : ℕ} {W : ℝ → ℝ} {M U : ℝ}, 0 < r → 0 < U → Test D M U W →
      (∫ x in (0:ℝ)..1, ‖packet a T r W x‖^2) ≤ K * T := by
  obtain ⟨C,hC,h⟩ := ha
  refine ⟨((D 0)^2+1)*C, by positivity, ?_⟩
  intro T r W M U hr hU hw
  rw [packet_parseval _ _ _ _ hr,mul_assoc]
  have hb := h T (by positivity) (Icc 1 T) (fun n hn =>
    ⟨(mem_Icc.mp hn).1, Nat.cast_le.mpr (mem_Icc.mp hn).2⟩)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ (D 0)^2+1))
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  have hn' := (mem_Icc.mp hn).1
  have hx : (0:ℝ) < r*n := by positivity
  have h0 := hw.2 0 (r*n) hx
  simp only [pow_zero, iteratedDeriv_zero, one_mul,mul_one] at h0
  have h1 : |W (r*n)| ≤ D 0 :=
    (le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right
      (div_nonneg hx.le hU.le))).trans h0
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans (le_add_of_nonneg_right zero_le_one)

end MaassReduction.Harcos
end
