import Conjectures.Goldbach.Ogp12SmallPrimes.Dilation
import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIIScales

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform

open NumberField Filter Finset Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
open CMGold MaynardHeckeBoundary MaynardFiniteRay MaynardClassChar
open scoped Classical nonZeroDivisors
noncomputable section

variable {K : Type} [Field K] [NumberField K] {ξ : Ideal (𝓞 K) →*₀ ℂ}

private theorem triangular_bound {ξ : Ideal (𝓞 K) →*₀ ℂ} {δ B : ℝ}
    (hb : 0 ≤ B) (hs : SmError ξ δ B 0) {m : ℕ} (hm : 1 ≤ m)
    {R : ℝ} (hR : 0 ≤ R) {h : ℕ} (hh : R ≤ h) (hp : (m:ℝ)^(1-δ/2) ≤ 2*R) :
    ‖∑ j ∈ range m, qDirSum ξ j‖ ≤ 4*B*h*R := by
  have hm0 : 0 < (m:ℝ) := by positivity
  have hsm := hs m hm
  rw [mul_zero,sub_zero] at hsm
  rw [← sm_partial, norm_mul, Complex.norm_natCast]
  calc
    _ ≤ (m:ℝ) * (B * (m:ℝ)^(1-δ)) := mul_le_mul_of_nonneg_left hsm hm0.le
    _ = B * ((m:ℝ)^(1-δ/2))^2 := by
      rw [← Real.rpow_mul_natCast hm0.le, show (1-δ/2)*((2:ℕ):ℝ) = 1+(1-δ) by push_cast; ring,
        Real.rpow_add hm0, Real.rpow_one]
      ring
    _ ≤ B * (2*R)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp _) hb
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg hb hR)]

lemma local_increment : ∃ A : ℝ, 1 ≤ A ∧ ∀ (K : Type) [Field K] [NumberField K],
    Module.finrank ℚ K = 2 → ∀ ξ : Ideal (𝓞 K) →*₀ ℂ, (∀ I, ‖ξ I‖ ≤ 1) →
    ∀ N j : ℕ, 1 ≤ N → j ≤ N →
    ‖qDirSum ξ (N+j) - qDirSum ξ N‖ ≤ j * (A * (N : ℝ)^(1/16 : ℝ)) := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp (small_divisors (by norm_num : (0:ℝ) < 1/32))
  let M := max 2 X
  have hm : 2 ≤ M := le_max_left ..
  have hm0 : 0 < M := by linarith
  refine ⟨M,by linarith,?_⟩
  intro K _ _ hk ξ hξ N j hn hj
  have hn1 : 1 ≤ (N:ℝ) := Nat.one_le_cast.mpr hn
  have hlow : X ≤ M * (N:ℝ) := (le_max_right ..).trans (le_mul_of_one_le_right hm0.le hn1)
  have hs : Icc 1 N ⊆ Icc 1 (N+j) := Icc_subset_Icc_right (Nat.le_add_right N j)
  have he : Icc 1 (N+j) \ Icc 1 N = Ioc N (N+j) := by
    apply Finset.ext
    intro n
    rw [Finset.mem_sdiff,Finset.mem_Icc,Finset.mem_Icc,Finset.mem_Ioc]; omega
  rw [qDirSum_eq_sum_qDirCoeff,qDirSum_eq_sum_qDirCoeff,← sum_sdiff_eq_sub hs,he]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _n ∈ Ioc N (N+j), M * (N : ℝ)^(1/16 : ℝ) := by
      refine sum_le_sum fun n hn' => ?_
      have h1 : 0 < n := (show 0 < N from hn).trans (mem_Ioc.mp hn').1
      have h2 : (n : ℝ) ≤ M * N := by
        have hle : n ≤ N+j := (Finset.mem_Ioc.mp hn').2
        have hh : (n : ℝ) ≤ 2 * N := by exact_mod_cast (show n ≤ 2*N by omega)
        exact hh.trans (by gcongr)
      have hrep : (qRepCount K n : ℝ) ≤ tau n ^ 2 := by
        unfold tau; exact_mod_cast repCount_divisors K hk n
      refine ((norm_qDirCoeff_le hξ n).trans hrep).trans ?_
      apply (pow_le_pow_left₀ (by unfold tau;positivity) (hX _ hlow n h1 h2) 2).trans
      rw [← Real.rpow_mul_natCast (by positivity),show (1/32 : ℝ)*((2:ℕ):ℝ)=1/16 by norm_num,
        Real.mul_rpow hm0.le (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by linarith) (by norm_num))
        (by positivity)
    _ = _ := by rw [sum_const,Nat.card_Ioc,Nat.add_sub_cancel_left,nsmul_eq_mul]

theorem sharp_bound : ∃ A : ℝ, 1 ≤ A ∧ ∀ (K : Type) [Field K] [NumberField K],
    Module.finrank ℚ K = 2 → ∀ ξ : Ideal (𝓞 K) →*₀ ℂ, (∀ I, ‖ξ I‖ ≤ 1) →
    ∀ B : ℝ, 0 ≤ B → SmError ξ (1/4) B 0 → DirBound ξ (1/16) (8*B+2*A) := by
  obtain ⟨A,hA,inc⟩ := local_increment
  refine ⟨A,hA,?_⟩
  intro K _ _ hk ξ hξ B hb hs N hN
  let R := (N:ℝ)^(1-(1/4)/2 : ℝ)
  let H := ⌈R⌉₊
  let Y := (N:ℝ)^(1-(1/16) : ℝ)
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 := zero_lt_one.trans_le hn
  have hR : 1 ≤ R := Real.one_le_rpow hn (by norm_num)
  have hR0 := zero_lt_one.trans_le hR
  have hlo : R ≤ H := Nat.le_ceil _
  have hhi : (H:ℝ) ≤ 2*R := by linarith only [hR, Nat.ceil_lt_add_one hR0.le]
  have hH : H ≤ N := Nat.ceil_le.mpr (Real.rpow_le_self_of_one_le hn (by norm_num))
  have hH0 := hR0.trans_le hlo
  have hRY : R ≤ Y := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have hp (m : ℕ) (hm : m ≤ N+H) : (m:ℝ)^(1-(1/4)/2 : ℝ) ≤ 2*R := by
    have hm2 : (m:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast (show m ≤ 2*N by omega)
    apply (Real.rpow_le_rpow (by positivity) hm2 (by norm_num : (0 : ℝ) ≤ 1-(1/4)/2)).trans
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) hR0.le
  have hv (j : ℕ) (hj : j ∈ range H) :
      ‖qDirSum ξ (N+j) - qDirSum ξ N‖ ≤ 2*A*Y := by
    have hjH := (mem_range.mp hj).le
    have hjR := (Nat.cast_le.mpr hjH).trans hhi
    apply (inc K hk ξ hξ N j hN (hjH.trans hH)).trans
    have hA0 := zero_lt_one.trans_le hA
    apply (mul_le_mul_of_nonneg_right hjR (by positivity : 0 ≤ A * (N:ℝ)^(1/16 : ℝ))).trans_eq
    rw [show Y = R * (N:ℝ)^(1/16 : ℝ) by
      unfold Y R;rw [← Real.rpow_add hn0];norm_num]
    ring
  let T := fun m => ∑ j ∈ range m, qDirSum ξ j
  have hvar : ‖T (N+H) - T N - (H:ℂ)*qDirSum ξ N‖ ≤ (H:ℝ)*(2*A*Y) := by
    calc
      _ = ‖∑ j ∈ range H, (qDirSum ξ (N+j) - qDirSum ξ N)‖ := by
        simp [T,sum_range_add,sum_sub_distrib]
      _ ≤ ∑ j ∈ range H, ‖qDirSum ξ (N+j) - qDirSum ξ N‖ := norm_sum_le ..
      _ ≤ ∑ _j ∈ range H, 2*A*Y := sum_le_sum hv
      _ = _ := by simp
  have hsum : ‖T (N+H) - T N‖ ≤ 4*B*H*R + 4*B*H*R :=
    (norm_sub_le _ _).trans (add_le_add
      (triangular_bound hb hs (by omega : 1 ≤ N+H) hR0.le hlo (hp _ le_rfl))
      (triangular_bound hb hs hN hR0.le hlo (hp _ (Nat.le_add_right ..))))
  have he := norm_sub_le (T (N+H) - T N) (T (N+H) - T N - (H:ℂ) * qDirSum ξ N)
  rw [sub_sub_cancel, norm_mul, Complex.norm_natCast] at he
  change ‖qDirSum ξ N‖ ≤ (8*B+2*A)*Y
  apply (mul_le_mul_iff_right₀ hH0).mp
  linarith only [he,hsum,hvar,mul_le_mul_of_nonneg_left hRY (show 0 ≤ 8*B*(H:ℝ) by positivity)]

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform
