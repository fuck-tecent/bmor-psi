import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RobertLargeAlpha
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RobertRecurrence

/-! The dyadic depth can be chosen uniformly logarithmic even when the
original stationary interval nearly meets the endpoint of a dyadic band. -/
namespace RivatSargos2001
open Finset MeasureTheory
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK eK_norm)
noncomputable section

theorem rs_choose_depth {N M : ℝ} (hN : 16 ≤ N) (hM : 5 ≤ M) (hMN : M ≤ N) :
    ∃ K : ℕ, 1 ≤ K ∧ 4*M+34 ≤ ((2^K:ℕ):ℝ) ∧ ((2^K:ℕ):ℝ) ≤ 22*M ∧
      (K:ℝ) ≤ 3/Real.log 2*Real.log N := by
  let q := ⌈4*M+34⌉₊
  let K := Nat.log 2 q+1
  have hqR : 4*M+34 ≤ (q:ℝ) := Nat.le_ceil _
  have hqR' : (q:ℝ) < 4*M+34+1 := Nat.ceil_lt_add_one (by linarith)
  have hq : q ≠ 0 := by intro h; rw [h,Nat.cast_zero] at hqR; linarith
  have h1 : 1 ≤ K := by dsimp [K]; omega
  have hlow := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) q
  have hhigh := Nat.pow_log_le_self 2 hq
  have hhi : ((2^K:ℕ):ℝ) ≤ 22*M := by
    have hhi' : 2^K ≤ q*2 := by dsimp [K]; rw [pow_succ]; omega
    have hhiR : ((2^K:ℕ):ℝ) ≤ (q:ℝ)*2 := by exact_mod_cast hhi'
    linarith
  refine ⟨K,h1,hqR.trans (by exact_mod_cast hlow.le),hhi,?_⟩
  have hpow : ((2^K:ℕ):ℝ) ≤ N^3 := by
    have hN2 : 22 ≤ N^2 := by nlinarith [sq_nonneg (N-16)]
    have h := mul_le_mul_of_nonneg_right hN2 (show 0 ≤ N by linarith)
    linarith
  have hlog := Real.log_le_log (by positivity : 0 < ((2^K:ℕ):ℝ)) hpow
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Real.log_pow] at hlog
  have h2 := Real.log_pos (by norm_num : 1 < (2:ℝ))
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ h2).mpr
  simpa using hlog

theorem rs_original_trivial {N Δ : ℝ} (hN : 0 < N) (hΔ : 0 < Δ) : rsR Δ N ≤ 128*Δ*N^3 := by
  let L := 1/N^3
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hF : Continuous (rsOriginalSixth N).uncurry := by
    unfold rsOriginalSixth Function.uncurry rsQuartic eK
    fun_prop
  have hFi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hF (-L) L
  have hcard : ((rsBand N).card:ℝ) ≤ 2*N := by
    have hle : (rsBand N).card ≤ ⌊2*N⌋₊ := by simp [rsBand]
    exact (show ((rsBand N).card:ℝ) ≤ (⌊2*N⌋₊:ℝ) by exact_mod_cast hle).trans
      (Nat.floor_le (by positivity))
  have hpt (a g : ℝ) : rsOriginalSixth N a g ≤ (2*N)^6 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply (norm_sum_le _ _).trans
    simpa only [eK_norm,sum_const, nsmul_eq_mul,mul_one] using hcard
  calc
    _ ≤ ∫ _a : ℝ in Δ..2*Δ, ∫ _g : ℝ in -L..L, (2*N)^6 := by
      apply intervalIntegral.integral_mono_on (by linarith) (hFi.intervalIntegrable _ _) intervalIntegrable_const
      intro a _
      exact intervalIntegral.integral_mono_on (neg_le_self hL) ((hF.uncurry_left a).intervalIntegrable _ _)
        intervalIntegrable_const (fun g _ => hpt a g)
    _ = _ := by simp only [intervalIntegral.integral_const,smul_eq_mul,L]; field_simp; ring

end
end RivatSargos2001

/-! Robert–Sargos, Part I, Lemma 5, on the complete parameter range (6.3). -/
namespace RivatSargos2001
noncomputable section

/-- On N ≥ 16 the critical lower bound Δ ≥ N⁻¹ᐟ² is written as 1 ≤ N Δ².
Both reference integrals use their own natural quartic frequency width. -/
theorem rs_lemma_five :
    ∃ C : ℝ, 0 < C ∧ ∀ {N Δ : ℝ}, 16 ≤ N → 0 < Δ → Δ ≤ 1/4 → 1 ≤ N*Δ^2 →
      rsR Δ N ≤ C*Δ*(Real.log N)^6*(rsI (2*Δ*N)+rsI (4*Δ*N)) := by
  let E := 1458*rsOriginalErrorConstant^6+128*(48^2:ℝ)^3+1
  let B := (729*16384)*rsOriginalMainConstant^6*(1+2*Real.pi*(384*(22:ℝ)^6))^6*8
  let C := (8*E+64*B)*(3/Real.log 2)^6
  have hE : 0 < E := by dsimp [E]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro N Δ hN hΔ hΔ1 hscale
  let M := 2*Δ*N
  have hN0 : 0 < N := by linarith
  have hM0 : 0 < M := by dsimp [M]; positivity
  have hM : 5 ≤ M := by
    have hh := mul_le_mul_of_nonneg_left hscale hN0.le
    by_contra! hn
    have hsm : Δ*N < 5/2 := by dsimp [M] at hn; linarith
    have hs := pow_lt_pow_left₀ hsm (mul_nonneg hΔ.le hN0.le) (by norm_num : (2:ℕ) ≠ 0)
    nlinarith only [hs,hh,hN]
  have hMN : M ≤ N := by dsimp [M]; nlinarith only [mul_le_mul_of_nonneg_right hΔ1 hN0.le,hN]
  obtain ⟨K,hK1,hKlow,hKhigh,hKlog⟩ := rs_choose_depth hN hM hMN
  let I := rsI M
  let J := rsI (2*M)
  have hI : 0 ≤ I := rs_wide_nonneg _ (by positivity)
  have hJ : 0 ≤ J := rs_wide_nonneg _ (by dsimp [M]; positivity)
  have hbase : 1 ≤ 8*I := rs_I_lower (by linarith : 2 ≤ M)
  have hKpow : 1 ≤ (K:ℝ)^6 := one_le_pow₀ (by exact_mod_cast hK1)
  have hwide : rsWideMoment (rsBand (2*M)) (1/M^3) ≤ 64*J := rs_double_window hM0
  have hmaster : rsR Δ N ≤ E*Δ + B*Δ*(K:ℝ)^6*(I+64*J) := by
    by_cases hlarge : 48^2 ≤ N
    · have hh := rs_original_large_alpha hlarge hΔ (by linarith) hscale hM K hKlow hKhigh
      refine hh.trans (add_le_add ?_ ?_)
      · apply mul_le_mul_of_nonneg_right _ hΔ.le
        dsimp [E]; linarith
      · have h := mul_le_mul_of_nonneg_left (add_le_add_right hwide I)
          (show 0 ≤ B*Δ*(K:ℝ)^6 by positivity)
        convert! h using 1; dsimp only [B,I,J,rsI,M]; ring
    · have hN3 := pow_le_pow_left₀ hN0.le (le_of_not_ge hlarge) 3
      have ht := rs_original_trivial hN0 hΔ
      apply ht.trans
      have hz : 0 ≤ B*Δ*(K:ℝ)^6*(I+64*J) := by positivity
      have hE' : 128*N^3 ≤ E := by
        dsimp [E]
        linarith only [hN3,show 0 ≤ rsOriginalErrorConstant^6 by positivity]
      have hh := mul_le_mul_of_nonneg_right hE' hΔ.le
      linarith only [hh,hz]
  have hnorm : 1 ≤ (K:ℝ)^6*(8*(I+J)) := by
    have h1 : 1 ≤ 8*(I+J) := by linarith
    simpa only [one_mul] using mul_le_mul hKpow h1 zero_le_one (by positivity : 0 ≤ (K:ℝ)^6)
  have hEpart := mul_le_mul_of_nonneg_left hnorm (show 0 ≤ E*Δ by positivity)
  have hBpart := mul_le_mul_of_nonneg_left (show I+64*J ≤ 64*(I+J) by linarith)
    (show 0 ≤ B*Δ*(K:ℝ)^6 by positivity)
  have hbefore : rsR Δ N ≤ (8*E+64*B)*Δ*(K:ℝ)^6*(I+J) := by
    linarith only [hmaster,hEpart,hBpart]
  have hpow := pow_le_pow_left₀ (show 0 ≤ (K:ℝ) by positivity) hKlog 6
  have hfin := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (show 0 ≤ (8*E+64*B)*Δ by positivity)) (add_nonneg hI hJ)
  apply hbefore.trans (hfin.trans_eq ?_)
  dsimp only [C,I,J,M]
  rw [show 2*(2*Δ*N)=4*Δ*N by ring,mul_pow]
  ring

end
end RivatSargos2001
