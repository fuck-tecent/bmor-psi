import Conjectures.Goldbach.AlreadFewValues.Character

/-!
# 分裂素数生成的整数
把分裂整数的调和和平方，以特征和常数函数的卷积控制。再用冯·曼戈尔特
恒等式将调和估计转化为带对数权的计数估计。
-/
namespace Conjectures.Goldbach.ValueCount
open Finset ArithmeticFunction
noncomputable section

/-- 按乘积分组与按第一个因子分组的双重计数。 -/
theorem hyperbola (N : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, f d (n/d)) =
      ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 (N/d), f d e := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.2,x.1/x.2⟩) (fun x _ => ⟨x.1*x.2,x.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n,d⟩ h
    obtain ⟨hn,hd⟩ := mem_sigma.mp h
    have hl := (mem_Icc.mp hn).2
    have hp := Nat.pos_of_mem_divisors hd
    have hd' := Nat.le_of_dvd (mem_Icc.mp hn).1 (Nat.mem_divisors.mp hd).1
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hp,hd'.trans hl⟩,
      mem_Icc.mpr ⟨Nat.div_pos hd' hp,Nat.div_le_div_right hl⟩⟩
  · rintro ⟨d,e⟩ h
    obtain ⟨hd,he⟩ := mem_sigma.mp h
    have hp := (mem_Icc.mp hd).1
    have he' := (mem_Icc.mp he).1
    have hl := (Nat.le_div_iff_mul_le hp).mp (mem_Icc.mp he).2
    rw [mul_comm] at hl
    have pos : 0 < d*e := Nat.mul_pos hp he'
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨pos,hl⟩,Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,pos.ne'⟩⟩
  · rintro ⟨n,d⟩ h
    have he := Nat.mul_div_cancel' (Nat.mem_divisors.mp (mem_sigma.mp h).2).1
    simp only [he]
  · rintro ⟨d,e⟩ h
    simp only [Nat.mul_div_cancel_left e (mem_Icc.mp (mem_sigma.mp h).1).1]
  · intro x _
    rfl

/-- 特征的约数和。 -/
def coeffSum (D n : ℕ) : ℝ := ∑ d ∈ n.divisors, chi D d

/-- 素数幂处只出现非负项的和或交错和，互素乘法性推广到所有整数。 -/
theorem coeff_nonneg (D n : ℕ) : 0 ≤ coeffSum D n := by
  let c : ArithmeticFunction ℝ := ⟨chi D,by simp [chi]⟩
  have hc : c.IsMultiplicative :=
    ⟨by change chi D 1 = 1; simp [chi,jacobiSym.one_right],fun {_ _} _ => chi_mul _ _ _⟩
  have ev (j : ℕ) : coeffSum D j = (c * (zeta : ArithmeticFunction ℝ)) j :=
    (coe_mul_zeta_apply (f := c) (x := j)).symm
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp [coeffSum]
  | prime_pow p n hp =>
    have pw (i : ℕ) : chi D (p^i) = (chi D p)^i := by
      induction i with
      | zero => simp [chi,jacobiSym.one_right]
      | succ i ih => rw [pow_succ,chi_mul,ih,pow_succ]
    unfold coeffSum
    rw [Nat.sum_divisors_prime_pow hp]
    simp_rw [pw]
    rcases chi_cases D p with h|h|h
    · rw [h]; exact sum_nonneg (fun _ _ => by positivity)
    · rw [h]; exact sum_nonneg (fun _ _ => by positivity)
    · rw [h]
      have he := geom_sum_mul (-1:ℝ) (n+1)
      rcases neg_one_pow_eq_or ℝ (n+1) with k|k <;> rw [k] at he <;> linarith
  | coprime a b _ _ h ha hb =>
    rw [ev,(hc.mul isMultiplicative_zeta.natCast).map_mul_of_coprime h,← ev,← ev]
    exact mul_nonneg ha hb

/-- 将卷积的调和和写成内层特征和，取绝对常数上界。 -/
theorem coeff_bound (D : ℕ) (hd : 0 < D) (N : ℕ) :
    ∑ n ∈ Icc 1 N, coeffSum D n/n ≤ (1+Real.log N)*(4*D) := by
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, (d:ℝ)⁻¹ * (chi D (n/d) / (↑(n/d):ℝ)) := by
      apply sum_congr rfl
      intro n _
      unfold coeffSum
      rw [← Nat.sum_div_divisors n (chi D),sum_div]
      apply sum_congr rfl
      intro d hd'
      have h : (n:ℝ) = d * (↑(n/d):ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.mem_divisors.mp hd').1).symm
      rw [h,div_eq_mul_inv,mul_inv,div_eq_mul_inv]
      ring
    _ = ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 (N/d), (d:ℝ)⁻¹ * (chi D e / e) :=
        hyperbola N (fun d e => (d:ℝ)⁻¹ * (chi D e / e))
    _ ≤ ∑ d ∈ Icc 1 N, (d:ℝ)⁻¹ * (4*D) := by
      refine sum_le_sum fun d _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (chi_harmonic D hd _) (by positivity)
    _ ≤ _ := by
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      simpa [harmonic_eq_sum_Icc] using harmonic_le_one_add_log N

/-- 所有素因子均分裂。 -/
def Split (D n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → chi D p = 1

/-- 分裂条件对约数保持。 -/
theorem Split.dvd {D n a : ℕ} (h : Split D n) (ha : a ∣ n) : Split D a :=
  fun p hp hpa => h p hp (hpa.trans ha)

/-- 完全乘法性给出分裂整数的特征值。 -/
theorem Split.one {D n : ℕ} (h : Split D n) (hn : n ≠ 0) : chi D n = 1 := by
  induction n using Nat.recOnMul with
  | zero => contradiction
  | one => simp [chi,jacobiSym.one_right]
  | prime p hp => exact h p hp (dvd_refl _)
  | mul a b ha hb =>
    rw [chi_mul,ha (h.dvd (dvd_mul_right _ _)) (left_ne_zero_of_mul hn),
      hb (h.dvd (dvd_mul_left _ _)) (right_ne_zero_of_mul hn),one_mul]

open scoped Classical in
/-- 分裂条件的示性函数。 -/
def bit (D n : ℕ) : ℝ := if Split D n then 1 else 0

/-- 示性函数非负。 -/
theorem bit_nn (D n : ℕ) : 0 ≤ bit D n := by unfold bit; split <;> norm_num

/-- 两个分裂因子的卷积被特征约数和控制。 -/
theorem square_majorant (D n : ℕ) :
    ∑ d ∈ n.divisors, bit D d * bit D (n/d) ≤ coeffSum D n := by
  by_cases hs : Split D n
  · unfold coeffSum
    refine sum_le_sum fun d hd => ?_
    rw [(hs.dvd (Nat.mem_divisors.mp hd).1).one (Nat.pos_of_mem_divisors hd).ne']
    unfold bit
    split <;> split <;> norm_num
  · refine le_trans (b := 0) ?_ (coeff_nonneg D n)
    rw [sum_eq_zero]
    intro d hd
    unfold bit
    split
    · rename_i h
      split
      · rename_i h'
        exfalso
        apply hs
        intro p hp hp'
        rw [← Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1] at hp'
        exact (hp.dvd_mul.mp hp').elim (h p hp) (h' p hp)
      · simp
    · simp

/-- 倒数加权的示性函数。 -/
def harmonicBit (D n : ℕ) : ℝ := bit D n / n

/-- 倒数权非负。 -/
theorem harmonicBit_nn (D n : ℕ) : 0 ≤ harmonicBit D n :=
  div_nonneg (bit_nn _ _) (by positivity)

/-- 两个不超过 N 的整数的积不超过 N²，故平方和由一重卷积和控制。 -/
theorem harmonic_square (D : ℕ) (hd : 0 < D) (N : ℕ) :
    (∑ n ∈ Icc 1 N, harmonicBit D n)^2 ≤ (1+Real.log ((N:ℝ)^2))*(4*D) := by
  have pr (a b) : 0 ≤ harmonicBit D a * harmonicBit D b :=
    mul_nonneg (harmonicBit_nn _ _) (harmonicBit_nn _ _)
  rw [sq,sum_mul_sum]
  calc
    _ ≤ ∑ d ∈ Icc 1 (N^2), ∑ e ∈ Icc 1 (N^2/d), harmonicBit D d * harmonicBit D e := by
      apply le_trans (b := ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 (N^2/d), harmonicBit D d * harmonicBit D e)
      · refine sum_le_sum fun d h => sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pr _ _)
        obtain ⟨hp,hl⟩ := mem_Icc.mp h
        exact Icc_subset_Icc_right ((Nat.le_div_iff_mul_le hp).mpr (by
          rw [sq]; exact Nat.mul_le_mul_left _ hl))
      · exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.le_self_pow (by decide) _))
          (fun _ _ _ => sum_nonneg fun _ _ => pr _ _)
    _ = ∑ n ∈ Icc 1 (N^2), ∑ d ∈ n.divisors, harmonicBit D d * harmonicBit D (n/d) :=
      (hyperbola _ (fun d e => harmonicBit D d * harmonicBit D e)).symm
    _ ≤ ∑ n ∈ Icc 1 (N^2), coeffSum D n/n := by
      refine sum_le_sum fun n _ => le_trans ?_ (div_le_div_of_nonneg_right
        (square_majorant D n) (by positivity : 0 ≤ (n:ℝ)))
      rw [sum_div]
      refine sum_le_sum fun d h => le_of_eq ?_
      unfold harmonicBit
      rw [div_mul_div_comm,← Nat.cast_mul,Nat.mul_div_cancel' (Nat.mem_divisors.mp h).1]
    _ ≤ _ := by rw [← Nat.cast_pow]; exact coeff_bound D hd (N^2)

/-- 冯·曼戈尔特恒等式和切比雪夫上界给出对数加权计数。 -/
theorem log_weight (D N : ℕ) :
    ∑ n ∈ Icc 1 N, bit D n * Real.log n ≤
      (Real.log 4+4)*N * ∑ d ∈ Icc 1 N, harmonicBit D d := by
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, bit D d * vonMangoldt (n/d) := by
      refine sum_le_sum fun n _ => ?_
      rw [← vonMangoldt_sum,← Nat.sum_div_divisors n vonMangoldt,mul_sum]
      apply sum_le_sum
      intro d hd
      apply mul_le_mul_of_nonneg_right _ vonMangoldt_nonneg
      by_cases hs : Split D n
      · simp [bit,hs,hs.dvd (Nat.mem_divisors.mp hd).1]
      · simpa [bit,hs] using bit_nn D d
    _ = ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 (N/d), bit D d * vonMangoldt e :=
      hyperbola _ (fun d e => bit D d * vonMangoldt e)
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun d hd => ?_
      have dp := (mem_Icc.mp hd).1
      have dr : (0:ℝ) < d := by exact_mod_cast dp
      have le : (↑(N/d):ℝ) ≤ N/(d:ℝ) := (le_div_iff₀ dr).mpr (by
        exact_mod_cast Nat.div_mul_le_self N d)
      have eq : ∑ e ∈ Icc 1 (N/d), vonMangoldt e = Chebyshev.psi (↑(N/d):ℝ) := by
        rw [Chebyshev.psi,Nat.floor_natCast]
        congr 1
      rw [← mul_sum,eq]
      have step := (Chebyshev.psi_le_const_mul_self (by positivity : (0:ℝ) ≤ ↑(N/d))).trans
        (mul_le_mul_of_nonneg_left le (by positivity))
      apply (mul_le_mul_of_nonneg_left step (bit_nn D d)).trans_eq
      unfold harmonicBit
      ring

end
end Conjectures.Goldbach.ValueCount
