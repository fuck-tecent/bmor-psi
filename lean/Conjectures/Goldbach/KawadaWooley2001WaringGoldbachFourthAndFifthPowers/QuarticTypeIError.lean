import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticDilationAverage

namespace KawadaWooley.Vaughan
open Finset KawadaWooley.QuarticWeight
noncomputable section

/-- The sum of the minor-interval errors from (3.23), with explicit harmonic factors. -/
theorem typeI_error_sum {P δ : ℝ} (hP : 2 ≤ P) (hδ : 0 ≤ δ) {M N : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : ((M*N:ℕ):ℝ) ≤ P) :
    (∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, (P/((m:ℝ)*n))^(7/8+δ)) ≤
      P^(7/8+δ)*((M*N:ℕ):ℝ)^(1/8:ℝ)*(1+Real.log (2*P))^2 := by
  have hp : 0 < P := by linarith
  let U := P^(7/8+δ)*((M*N:ℕ):ℝ)^(1/8:ℝ)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hpt (m n : ℕ) (hm : m ∈ Icc 1 M) (hn : n ∈ Icc 1 N) :
      (P/((m:ℝ)*n))^(7/8+δ) ≤ U*((m:ℝ)⁻¹*(n:ℝ)⁻¹) := by
    let d := (m:ℝ)*n
    have hd1 : 1 ≤ d := by dsimp [d]; exact_mod_cast Nat.mul_pos (mem_Icc.mp hm).1 (mem_Icc.mp hn).1
    have hd : 0 < d := zero_lt_one.trans_le hd1
    have hbig : d ≤ ((M*N:ℕ):ℝ) := by dsimp [d]; exact_mod_cast Nat.mul_le_mul (mem_Icc.mp hm).2 (mem_Icc.mp hn).2
    have hpow : d^(1/8-δ) ≤ ((M*N:ℕ):ℝ)^(1/8:ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)).trans
        (Real.rpow_le_rpow hd.le hbig (by norm_num))
    change (P/d)^(7/8+δ) ≤ _
    rw [show (m:ℝ)⁻¹*(n:ℝ)⁻¹ = 1/d by dsimp [d]; ring,← div_eq_mul_one_div,
      le_div_iff₀ hd,Real.div_rpow hp.le hd.le]
    have heq : d/d^(7/8+δ)=d^(1/8-δ) := by
      nth_rw 1 [← Real.rpow_one d]
      rw [← Real.rpow_sub hd,show 1-(7/8+δ)=1/8-δ by ring]
    calc P^(7/8+δ) / d^(7/8+δ) * d = P^(7/8+δ)*(d/d^(7/8+δ)) := by ring
         _ ≤ U := by rw [heq]; exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have har (j : ℕ) (hj : (j:ℝ) ≤ P) : (∑ i ∈ Icc 1 j, (i:ℝ)⁻¹) ≤ 1+Real.log (2*P) := by
    rw [← show (harmonic j:ℝ)=∑ i ∈ Icc 1 j, (i:ℝ)⁻¹ by simp [harmonic_eq_sum_Icc]]
    obtain rfl | hj0 := Nat.eq_zero_or_pos j
    · simp; linarith [Real.log_nonneg (by linarith : 1≤2*P)]
    exact (harmonic_le_one_add_log j).trans
      (add_le_add le_rfl (Real.log_le_log (Nat.cast_pos.mpr hj0) (by linarith : (j:ℝ) ≤ 2*P)))
  have h1 := har M ((by exact_mod_cast Nat.le_mul_of_pos_right M hN : (M:ℝ) ≤ ((M*N:ℕ):ℝ)).trans hMN)
  have h2 := har N ((by exact_mod_cast Nat.le_mul_of_pos_left N hM : (N:ℝ) ≤ ((M*N:ℕ):ℝ)).trans hMN)
  calc _ ≤ ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, U*((m:ℝ)⁻¹*(n:ℝ)⁻¹) :=
           sum_le_sum fun m hm => sum_le_sum fun n hn => hpt m n hm hn
       _ = U*((∑ m ∈ Icc 1 M, (m:ℝ)⁻¹)*(∑ n ∈ Icc 1 N, (n:ℝ)⁻¹)) := by
           simp only [Finset.mul_sum,Finset.sum_mul]
           rw [sum_comm]
       _ ≤ _ := by
           rw [sq]
           exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity)
             (by linarith [Real.log_nonneg (by linarith : 1≤2*P)])) hU

/-- Four logarithmic losses in the minor-interval error fit inside any positive exponent. -/
theorem typeI_log_absorb {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, 2 ≤ P → (1+Real.log (2*P))^4 ≤ C*P^δ := by
  let z := δ/4
  have hz : 0 < z := by dsimp [z]; positivity
  let B := 1+Real.log 2+1/z
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B^4,pow_pos hB _,fun P hP => ?_⟩
  have hp : 0 < P := by linarith
  have hzP : 1 ≤ P^z := Real.one_le_rpow (by linarith) hz.le
  have hlog := Real.log_le_rpow_div hp.le hz
  have hbase : 1+Real.log (2*P) ≤ B*P^z := by
    rw [Real.log_mul (by norm_num) hp.ne']
    have hh := mul_le_mul_of_nonneg_left hzP (show 0 ≤ 1+Real.log 2 by positivity)
    dsimp [B]
    calc _ ≤ (1+Real.log 2)*P^z+P^z/z := by linarith only [hh,hlog]
         _ = _ := by ring
  apply (pow_le_pow_left₀ (by linarith [Real.log_nonneg (by linarith : 1 ≤ 2*P)]) hbase 4).trans_eq
  rw [mul_pow,← Real.rpow_mul_natCast hp.le,show z*(4:ℕ)=δ by dsimp [z]; ring]

end
end KawadaWooley.Vaughan
