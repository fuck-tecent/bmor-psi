import Conjectures.Goldbach.MoebiusShiftedPrimesSubexpShift

/- The bilinear estimate is GoldbachSubexpMajor.bilinear_hybrid_l2_bound from
MoebiusShiftedPrimesSubexpShift. Its continuity argument is adapted below to
the zero offset. The length condition makes the estimate uniform in the modulus. -/
open Finset MeasureTheory GoldbachQuasiRh
open scoped Classical

namespace CU.MA

theorem hls_continuous (M h Z N : ℕ) (β : ℕ → ℂ) (Q : ℕ) (χ : DirichletCharacter ℂ Q) :
    Continuous (fun t : ℝ => ‖q2w M h Z 0 Q χ t * q30 N β Q χ t‖ ^ 2) := by
  have hw : Continuous (fun t : ℝ => q2w M h Z 0 Q χ t) := by
    unfold q2w
    refine continuous_const.mul (continuous_finsetSum _ fun m hm => continuous_const.mul ?_)
    have hm0 : m ≠ 0 := (Nat.zero_lt_of_lt (mem_Ioc.mp hm).1).ne'
    exact Continuous.const_cpow (by fun_prop) (.inl (by exact_mod_cast hm0))
  have hb : Continuous (fun t : ℝ => q30 N β Q χ t) := by
    unfold q30
    refine continuous_const.mul (continuous_finsetSum _ fun n hn => continuous_const.mul ?_)
    have hn0 : n ≠ 0 := (Nat.zero_lt_of_lt (mem_Ioc.mp hn).1).ne'
    exact Continuous.const_cpow (by fun_prop) (.inl (by exact_mod_cast hn0))
  exact (hw.mul hb).norm.pow 2

theorem hls_integrable (M h Z N : ℕ) (β : ℕ → ℂ) (Q : ℕ) (χ : DirichletCharacter ℂ Q) (T : ℝ) :
    IntegrableOn (fun t : ℝ => ‖q2w M h Z 0 Q χ t * q30 N β Q χ t‖ ^ 2)
      (Set.Icc (-T) T) volume :=
  (hls_continuous M h Z N β Q χ).integrableOn_Icc

private theorem hls_loss {H X Q B T φ : ℝ} (hL : 10 ≤ Real.log H) (hX : 1 ≤ X)
    (hXH : X ≤ 2 * H) (hQ : 0 < Q) (hT : 1 ≤ T) (hsize : X ≤ 2 * T * Q)
    (hφ : 0 ≤ φ) :
    4 * Real.exp 1 * Real.sqrt Real.pi * φ * (T + 16 * X / Q) *
        (Real.log H ^ B) ^ 2 * (1 + Real.log (4 * X)) ^ 3 / X ≤
      φ * Real.log H ^ (2 * B + 9) * T / X := by
  have hX0 : 0 < X := by linarith
  have hH : 0 < H := by linarith
  have hL0 : 0 < Real.log H := by linarith
  have hT0 : 0 < T := by linarith
  have hbig : T + 16 * X / Q ≤ 33 * T := by
    rw [← le_sub_iff_add_le', div_le_iff₀ hQ]
    linarith
  have hlog0 : 0 ≤ Real.log (4 * X) := Real.log_nonneg (by linarith)
  have hlog : 1 + Real.log (4 * X) ≤ 3 * Real.log H := by
    have hh := Real.log_le_log (by positivity : 0 < 4 * X) (show 4 * X ≤ 8 * H by linarith)
    rw [Real.log_mul (by norm_num) hH.ne'] at hh
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)]
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hp : Real.sqrt Real.pi ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  have hc : 4 * 3 * 2 * 33 * 3 ^ 3 ≤ Real.log H ^ 6 := by
    exact le_trans (by norm_num : (4:ℝ) * 3 * 2 * 33 * 3 ^ 3 ≤ 10 ^ 6)
      (pow_le_pow_left₀ (by norm_num) hL 6)
  have hpow : Real.log H ^ (2 * B + 9) = (Real.log H ^ B) ^ 2 * Real.log H ^ 9 := by
    rw [Real.rpow_add hL0, mul_comm (2:ℝ) B]
    norm_cast
    rw [← Real.rpow_mul_natCast hL0.le, ← Real.rpow_natCast]
    norm_num
  rw [hpow]
  calc
    _ ≤ 4 * 3 * 2 * φ * (33 * T) * (Real.log H ^ B) ^ 2 * (3 * Real.log H) ^ 3 / X := by
      gcongr
    _ = φ * (Real.log H ^ B) ^ 2 * Real.log H ^ 3 * T * (4 * 3 * 2 * 33 * 3 ^ 3) / X := by ring
    _ ≤ φ * (Real.log H ^ B) ^ 2 * Real.log H ^ 3 * T * Real.log H ^ 6 / X := by gcongr
    _ = _ := by ring

theorem hls {H h s M N Z : ℕ} [NeZero (s*h)] {C_beta T : ℝ} {β : ℕ → ℂ}
    (hL : 10 ≤ Real.log (H:ℝ)) (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : M*N ≤ 2*H)
    (hβ : ∀ n ∈ Ioc N (2*N), ‖β n‖ ≤ Real.log (H:ℝ)^C_beta)
    (hT : 1 ≤ T) (hsize : (M:ℝ)*N ≤ 2*T*((s*h:ℕ):ℝ)) :
    (∑ χ : DirichletCharacter ℂ (s*h),
      ∫ t in Set.Icc (-T) T, ‖q2w M h Z 0 (s*h) χ t * q30 N β (s*h) χ t‖^2) ≤
    ((s*h).totient:ℝ) * Real.log (H:ℝ)^(2*C_beta+9)*T/((M:ℝ)*N) := by
  have hB : 0 ≤ Real.log (H:ℝ)^C_beta := Real.rpow_nonneg (by linarith) _
  have hb := GoldbachSubexpMajor.bilinear_hybrid_l2_bound
    (fun Q _ X hX u hu c => GoldbachSubexp.hybrid_large_sieve_dirichlet Q X hX u
      (lt_of_lt_of_le zero_lt_one hu) c)
    (q := s) (h := h) (Z := Z) hM hN hT hB 0 β hβ
  have hQ : 0 < ((s*h:ℕ):ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (s*h))
  dsimp only at hb
  rw [Nat.cast_mul M N] at hb
  apply hb.trans
  exact hls_loss hL (by exact_mod_cast Nat.mul_pos hM hN)
    (by exact_mod_cast hMN) hQ hT hsize (Nat.cast_nonneg _)

end CU.MA
