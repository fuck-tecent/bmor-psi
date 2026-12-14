import Conjectures.Goldbach.Anon01Shift.Twist
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuWave
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuHLS
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuBad
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuHybridMean

/- SPDX-License-Identifier: Apache-2.0
Adapted from Ogp03IntervalOne.Hybrid by Goldbach-Proofs contributors.
Only the active characters enter the cost of the exceptional sets.
Their number and the measure per character are controlled independently. -/

open Finset Filter GoldbachQuasiRh MeasureTheory
open CU.MA (on hls hls_continuous bad_pay q30_bound)
open CU.MA.Hybrid (trivial_pay saving_pay log_le)
open scoped Classical
noncomputable section
namespace DeltaShift.MA.Hybrid

theorem kernel (hGRH : q7f (1/2:ℝ))
    {ε A0 C_beta D A1 E : ℝ} (hε : 0 < ε) (hA : 1 ≤ A0)
    (hCb : 0 ≤ C_beta) (hD : 1 ≤ D) (hA1 : 1 ≤ A1) (hE : 1 ≤ E)
    (U : ℝ) (hU : 1 ≤ U) :
    ∀ᶠ H : ℕ in atTop, let L := Real.log (H:ℝ)
    ∀ (h q s M N Z : ℕ), h ∣ H → 1 ≤ h → 1 ≤ q → (q:ℝ) ≤ L^A0 → s ∣ q →
    1 ≤ M → 1 ≤ N → Real.exp (L/100) ≤ (M:ℝ) → M*N ≤ 2*H →
    8 ≤ Z → (Z:ℝ) ≤ Real.exp (L ^ (1-ε/8)) →
    ∀ (β : ℕ → ℂ) (R : ℝ), (∀ n ∈ Ioc N (2*N), ‖β n‖ ≤ L^C_beta) →
    1 ≤ R → R ≤ (H:ℝ) → (M:ℝ)*N ≤ 2 * R * ((s*h:ℕ):ℝ) →
    ∀ A : DirichletCharacter ℂ (s*h) → ℝ → ℝ, (∀ χ, Continuous (A χ)) →
    (∀ χ t, A χ t ≤ 16) →
    (∀ χ, (volume {t : ℝ | |t| ≤ (H:ℝ)^2 ∧ L^(-(D+A1+2*C_beta+20)) < A χ t}).toReal ≤ L^E) →
    ((active A ((H:ℝ)^2) (L^(-(D+A1+2*C_beta+20)))).card:ℝ) ≤ L^U →
    let B := fun (χ : DirichletCharacter ℂ (s*h)) (t : ℝ) =>
      ‖q2w M h Z 0 (s*h) χ t * q30 N β (s*h) χ t‖^2
    let F := fun t => ((s*h).totient:ℝ)⁻¹ * ∑ χ, A χ t * B χ t
    (∀ T : ℝ, R ≤ T → on F T ≤ L^(2*C_beta+10)*T/((M:ℝ)*N)) ∧
    on F (R * L^A1) ≤ L^(-D)*R/((M:ℝ)*N) := by
  let A2 := A0+U
  have hA2 : 1 ≤ A2 := by unfold A2; linarith
  let D2 := D+A2+E+2*C_beta+20
  have hD2 : 1 ≤ D2 := by unfold D2; linarith
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [char_supp (A0 := A2) (D := D2) hGRH hε, bad_pay hA2 hCb hD hE, log_le A1,
    ht.eventually_ge_atTop 16, eventually_ge_atTop 1]
    with H hsupp hpay hpow hL hH L h q s M N Z hd hh hq hqL hs hM hN hM' hMN hZ hZ'
      β R hβ hR hRH hsize A hc h16 hgood hcount B F
  have hl : 16 ≤ L := hL
  have hlp : 0 < L := by linarith
  have hr : 0 ≤ R := zero_le_one.trans hR
  have hhH := Nat.le_of_dvd hH hd
  have hQ : 0 < s*h := Nat.mul_pos (Nat.pos_of_dvd_of_pos hs hq) hh
  have : NeZero (s*h) := ⟨hQ.ne'⟩
  have hφ : 0 < ((s*h).totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hQH : ((s*h:ℕ):ℝ) ≤ L^A2 * H := by
    rw [Nat.cast_mul]
    exact mul_le_mul (((Nat.cast_le.mpr (Nat.le_of_dvd hq hs)).trans hqL).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold A2; linarith)))
      (Nat.cast_le.mpr hhH) (by positivity) (by positivity)
  have hQL := hcount.trans (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L)
    (show U ≤ A2 by unfold A2; linarith))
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
    have h0 := CU.MA.Hybrid.mean A B ∅ (q := 0) le_rfl hφ (show (0:ℝ) ≤ 16 by norm_num)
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
    have hsmall := hsupp h (s*h) M Z hh hhH hQH hM' hZ hZ'
    have hbad : ∀ χ t, |t| ≤ T →
        A χ t * B χ t ≤ 16 * (L^(-D2) * L^C_beta)^2 := by
      intro χ t htt
      refine mul_le_mul (h16 χ t) ?_ (hB₀ χ t) (by norm_num)
      unfold B
      rw [norm_mul]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul (hsmall χ t (htt.trans hTH)) (q30_bound hN (by positivity) hβ χ t)
          (norm_nonneg _) (by positivity)) 2
    have h0 := DeltaShift.mean A B hTH hφ
      (δ := L^(-(D+A1+2*C_beta+20))) (by positivity) (V := L^E) (by positivity)
      (W := 16 * (L^(-D2) * L^C_beta)^2) (by positivity)
      hc hB hB₀ hgood hbad (hls' T hT)
    refine h0.trans ?_
    exact (add_le_add (saving_pay hl hr (by positivity))
      (hpay (s*h) _ M N hM hN hQL hQH R hR hsize)).trans_eq (add_halves _)

end DeltaShift.MA.Hybrid

open ChowlaMajor ArithmeticFunction
open scoped ArithmeticFunction.Moebius BigOperators
namespace DeltaShift.MA
open CU.MA (BChar hls_A_continuous)

theorem hybrid (hGRH : GoldbachQuasiRh.q7f (1/2:ℝ))
    {ε A0 C_beta D A1 : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hA : 1 ≤ A0)
    (hCb : 0 ≤ C_beta) (hD : 1 ≤ D) (hA1 : 1 ≤ A1) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ H : ℕ in Filter.atTop, let L := Real.log (H:ℝ)
    ∀ (h q s M N Z : ℕ), h ∣ H → 1 ≤ h → 1 ≤ q → (q:ℝ) ≤ L^A0 → s ∣ q →
    1 ≤ M → 1 ≤ N → Real.exp (L/100) ≤ (M:ℝ) → M*N ≤ 2*H →
    8 ≤ Z → (Z:ℝ) ≤ Real.exp (L ^ (1-ε/8)) →
    ∀ (P : GoldbachQuasiRh.PrimePoolData k), (∀ i, P.V i = ∑ p ∈ P.pool i, (1:ℝ)/p) →
    (1/8:ℝ) ≤ P.V ⟨0,hk⟩ →
    (∀ i, ∀ p ∈ P.pool i, p.Coprime (q*h) ∧ Real.exp (L^(ε/8)) < (p:ℝ) ∧ p ≤ H) →
    ∀ (β : ℕ → ℂ) (j a : ℤ) (ω R : ℝ), (∀ n ∈ Ioc N (2*N), ‖β n‖ ≤ L^C_beta) →
    |ω| ≤ 2*L^A0 → 1 ≤ R → R ≤ (H:ℝ) → (M:ℝ)*N ≤ 2 * R * ((s*h:ℕ):ℝ) →
    let F := fun t => BChar P h (s*h) M N Z j q a ω t β
    (∀ T : ℝ, R ≤ T → on F T ≤ L^(2*C_beta+10)*T/((M:ℝ)*N)) ∧
    on F (R * L^A1) ≤ L^(-D)*R/((M:ℝ)*N) := by
  obtain ⟨E,hE,hspot⟩ := ASingle.MA.spot hε hε'
    (show 1 ≤ D+A1+2*C_beta+20 by linarith) hk
  let U := 2*(D+A1+2*C_beta+20)+2
  have hU : 1 ≤ U := by unfold U; linarith
  have hcnt := char_count hε hε' (show 1 ≤ D+A1+2*C_beta+20 by linarith) hk
  filter_upwards [hspot, Hybrid.kernel hGRH hε hA hCb hD hA1 hE U hU, hcnt, log_le A0,
    eventually_ge_atTop 1] with H hpt hker hcount hqH hH L h q s M N Z hd hh hq hqL hs hM hN hM' hMN hZ hZ'
      P hV hV₀ hcop β j a ω R hβ _hω hR hRH hsize F
  let A := fun χ t => ‖Anorm P (∏ i : Fin k, P.V i) j q a ω (s*h) χ t‖^2
  refine hker h q s M N Z hd hh hq hqL hs hM hN hM' hMN hZ hZ'
    β R hβ hR hRH hsize A (hls_A_continuous P j q a ω (s*h)) ?_ ?_ ?_
  · intro χ t
    exact (pow_le_pow_left₀ (norm_nonneg _) (Anorm_le_four P hV j q a ω (s*h) χ t) 2).trans_eq
      (by norm_num)
  · exact hpt P hV hV₀ (fun i p hp => (hcop i p hp).2) q (s*h) j a ω

  · have hQ : 0 < s*h := Nat.mul_pos (Nat.pos_of_dvd_of_pos hs hq) hh
    have : NeZero (s*h) := ⟨hQ.ne'⟩
    have hQH : ((s*h:ℕ):ℝ) ≤ (H:ℝ)^2 := by
      rw [Nat.cast_mul, sq]
      exact mul_le_mul (((Nat.cast_le.mpr (Nat.le_of_dvd hq hs)).trans hqL).trans hqH)
        (Nat.cast_le.mpr (Nat.le_of_dvd hH hd)) (by positivity) (by positivity)
    exact hcount P hV hV₀ (fun i p hp => (hcop i p hp).2) q (s*h) hQH j a ω

end DeltaShift.MA
end
