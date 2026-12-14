import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuHybridMean
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuHLSCore
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuBad
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuSupp

/-! Apply the bilinear hybrid estimate in MoebiusShiftedPrimesSubexpShift.lean
and the short interval estimate for the exceptional characters. -/
open Finset Filter GoldbachQuasiRh
open scoped Classical
noncomputable section
namespace CU.MA.Hybrid

theorem kernel (hGRH : q7f (1/2:ℝ))
    {ε A0 C_beta D A1 E : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hA : 1 ≤ A0)
    (hCb : 0 ≤ C_beta) (hD : 1 ≤ D) (hA1 : 1 ≤ A1) (hE : 1 ≤ E) :
    ∀ᶠ H : ℕ in atTop, let L := Real.log (H:ℝ)
    ∀ (h q s M N Z : ℕ), h ∣ H → 1 ≤ h → 1 ≤ q → (q:ℝ) ≤ L^A0 → s ∣ q →
    1 ≤ M → 1 ≤ N → Real.exp (L/100) ≤ (M:ℝ) → M*N ≤ 2*H →
    8 ≤ Z → (Z:ℝ) ≤ Real.exp (L ^ (1/2 - ε/16)) →
    ∀ (β : ℕ → ℂ) (R : ℝ), (∀ n ∈ Ioc N (2*N), ‖β n‖ ≤ L^C_beta) →
    1 ≤ R → R ≤ (H:ℝ) → (M:ℝ)*N ≤ 2 * R * ((s*h:ℕ):ℝ) →
    ∀ A : DirichletCharacter ℂ (s*h) → ℝ → ℝ, (∀ χ, Continuous (A χ)) →
    (∀ χ t, A χ t ≤ 16) →
    ∀ Bad : Finset (DirichletCharacter ℂ (s*h)), Bad.card ≤ q →
    (∀ χ t, |t| ≤ (H:ℝ)^2 → χ ∉ Bad ∨ L^E ≤ |t| →
      A χ t ≤ L^(-(D+A1+2*C_beta+20))) →
    let B := fun (χ : DirichletCharacter ℂ (s*h)) (t : ℝ) =>
      ‖q2w M h Z 0 (s*h) χ t * q30 N β (s*h) χ t‖^2
    let F := fun t => ((s*h).totient:ℝ)⁻¹ * ∑ χ, A χ t * B χ t
    (∀ T : ℝ, R ≤ T → on F T ≤ L^(2*C_beta+10)*T/((M:ℝ)*N)) ∧
    on F (R * L^A1) ≤ L^(-D)*R/((M:ℝ)*N) := by
  let D2 := D+A0+E+2*C_beta+20
  have hD2 : 1 ≤ D2 := by unfold D2; linarith
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [supp hGRH hε hε' hA hE hD2, bad_pay hA hCb hD hE, log_le A1,
    ht.eventually_ge_atTop 16, eventually_ge_atTop 1]
    with H hsupp hpay hpow hL hH L h q s M N Z hd hh hq hqL hs hM hN hM' hMN hZ hZ'
      β R hβ hR hRH hsize A hc h16 Bad hcard hgood B F
  have hl : 16 ≤ L := hL
  have hlp : 0 < L := by linarith
  have hr : 0 ≤ R := zero_le_one.trans hR
  have hhH := Nat.le_of_dvd hH hd
  have hQ : 0 < s*h := Nat.mul_pos (Nat.pos_of_dvd_of_pos hs hq) hh
  have : NeZero (s*h) := ⟨hQ.ne'⟩
  have hφ : 0 < ((s*h).totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hQL : ((s*h:ℕ):ℝ) ≤ L^A0 * H := by
    rw [Nat.cast_mul]
    exact mul_le_mul ((Nat.cast_le.mpr (Nat.le_of_dvd hq hs)).trans hqL)
      (Nat.cast_le.mpr hhH) (by positivity) (by positivity)
  have hB (χ) : Continuous (B χ) := hls_continuous M h Z N β (s*h) χ
  have hB₀ (χ t) : 0 ≤ B χ t := sq_nonneg _
  have hls' (T : ℝ) (hT : R ≤ T) :
      (∑ χ, ∫ t in Set.Icc (-T) T, B χ t) ≤
        ((s*h).totient:ℝ) * L^(2*C_beta+9)*T/((M:ℝ)*N) := by
    exact hls (Z := Z) (H := H) (h := h) (s := s) (β := β) (C_beta := C_beta)
      (show 10 ≤ L by linarith) hM hN hMN hβ (hR.trans hT)
      (hsize.trans (by gcongr))
  constructor
  · intro T hT
    have h0 := mean A B ∅ (q := 0) le_rfl hφ (show (0:ℝ) ≤ 16 by norm_num)
      (V := 0) le_rfl (W := 0) le_rfl hc hB hB₀ (fun i t _ _ => h16 i t)
      (fun _ hi => False.elim (notMem_empty _ hi)) (hls' T hT)
    simp only [Nat.cast_zero,mul_zero,add_zero] at h0
    exact h0.trans (trivial_pay hl (hr.trans hT) (by positivity))
  · let T := R * L^A1
    have hT : R ≤ T := le_mul_of_one_le_right hr
      (Real.one_le_rpow (by linarith) (zero_le_one.trans hA1))
    have hTH : T ≤ (H:ℝ)^2 := by
      rw [pow_two]
      exact mul_le_mul hRH hpow (by positivity) (by positivity)
    have hsmall := hsupp h (s*h) M Z hh hhH hQL hM' hZ hZ'
    have hbad : ∀ χ ∈ Bad, ∀ t, |t| ≤ L^E →
        A χ t * B χ t ≤ 16 * (L^(-D2) * L^C_beta)^2 := by
      intro χ _ t htt
      refine mul_le_mul (h16 χ t) ?_ (hB₀ χ t) (by norm_num)
      unfold B
      rw [norm_mul]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul (hsmall χ t htt) (q30_bound hN (by positivity) hβ χ t)
          (norm_nonneg _) (by positivity)) 2
    have h0 := mean A B Bad hcard hφ (δ := L^(-(D+A1+2*C_beta+20))) (by positivity)
      (V := L^E) (by positivity) (W := 16 * (L^(-D2) * L^C_beta)^2) (by positivity)
      hc hB hB₀ (fun χ t htt => hgood χ t (htt.trans hTH)) hbad (hls' T hT)
    refine h0.trans ?_
    exact (add_le_add (saving_pay hl hr (by positivity))
      (hpay (s*h) q M N hM hN hqL hQL R hR hsize)).trans_eq (add_halves _)

end CU.MA.Hybrid
end
