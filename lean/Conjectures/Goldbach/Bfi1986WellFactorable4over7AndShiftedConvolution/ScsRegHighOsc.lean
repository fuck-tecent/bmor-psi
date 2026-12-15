import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsRegularSpectral

/-!
# High-Oscillation (`ε = -1`, `|lam| ≥ 1`) Regular Spectral Channel Bound (`ScsRegHighOsc`)

Combines:
- `j = 0`: trivial `R7LogKernel 0` bound,
- `1 ≤ j`, `2^(2j) ≤ 4 * (B_ψ + |lam|)^(1 + δ)`: sharp `r7BesselK_sharp_decomp` + `u`-VDC (`scs_reg_bessel_u_vdc`),
- `2 ≤ j`, `4 * (B_ψ + |lam|)^(1 + δ) < 2^(2j)`: arbitrary-order ODE decay (`r7_kernel_decay_iter m`),
to prove `scs_reg_channel_high_osc_le` with zero extra loss on `|lam|`!
-/

noncomputable section

namespace Bfi47Scs

open Finset Filter MeasureTheory Set Real Complex
open scoped UpperHalfPlane ComplexConjugate BigOperators ContDiff Topology
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window

set_option maxHeartbeats 2400000 in
/-- **Master Regular Channel Bound — High Oscillation (`ε = -1`, `1 ≤ |lam|`, `1 ≤ B_ψ ≤ |lam|`)**. -/
theorem scs_reg_channel_high_osc_le {δ : ℝ} (hδ : 0 < δ) (hδ10 : δ ≤ 1 / 10) :
    let m : ℕ := Nat.ceil (3 / δ) + 2
    ∃ C_hi : ℝ, 0 < C_hi ∧
      ∀ {A_set : Finset ℕ} {m₀ s_cusp h₁ N A_lo A_hi : ℕ} {X M_wa M_ψ B_ψ lam A_res : ℝ}
        {ψ : ℝ → ℂ} {W_a cR : ℕ → ℂ},
        (hm₀ : 0 < m₀) → (hs : 0 < s_cusp) → 0 < h₁ → 1 ≤ N → (hAlo : 1 ≤ A_lo) →
        0 < X → X ≤ 2 * Real.exp (-8) → 0 ≤ M_wa → 0 ≤ M_ψ → 1 ≤ B_ψ → B_ψ ≤ |lam| → 0 ≤ A_res →
        (hA_rng : ∀ a ∈ A_set, A_lo ≤ a ∧ a ≤ A_hi) →
        (∀ a ∈ A_set, ‖W_a a‖ ≤ M_wa) →
        ContDiff ℝ ∞ ψ → Function.support ψ ⊆ Set.Icc (-8 : ℝ) 8 →
        (∀ k ≤ 2 * m, ∀ u ∈ Set.Icc (-8 : ℝ) 8, ‖iteratedDeriv k ψ u‖ ≤ M_ψ * B_ψ ^ k) →
        let φ : ℝ → ℂ := fun u => ψ u * Complex.exp (Complex.I * ((-(lam * Real.exp u) : ℝ) : ℂ))
        ∀ (P : ∀ (a : ℕ) (ha : a ∈ A_set),
          haveI : NeZero (a * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by have := (hA_rng a ha).1; omega) hm₀.ne') hs.ne'⟩
          ScsAnyRes (a * m₀) s_cusp (-1) A_res),
        (∑ a ∈ A_set.attach,
          haveI : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by have := (hA_rng a.1 a.2).1; omega) hm₀.ne') hs.ne'⟩
          let Pa := P a.1 a.2
          let _ := Pa.mΩ
          ‖W_a a.1‖ * ∑' j : ℕ, ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
            (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_reg j‖) ≤
          C_hi * M_wa * M_ψ * (A_res + 1) * (1 + |Real.log X|) * B_ψ *
            (|lam| * (N : ℝ) * ((A_hi * m₀ * s_cusp : ℕ) : ℝ)) ^ (4 * δ) *
            Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) *
            Real.sqrt ((A_set.card : ℝ) + (h₁ : ℝ) ^ (1 / 2 + δ)) *
            Real.sqrt ((A_set.card : ℝ) * coeffSq (Finset.Icc 1 N) cR) *
            (|lam| + Real.sqrt (1 + (N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ))) := by
  intro m
  obtain ⟨C_lr, hClr_pos, hlr⟩ := scs_reg_per_j_cs hδ
  obtain ⟨C_m, hCm_pos, hdec⟩ := r7_kernel_decay_iter m
  obtain ⟨C_vdc, hCvdc_pos, hvdc⟩ := scs_reg_bessel_u_vdc
  choose Cs hCs_pos hCs using norm_iteratedDeriv_mul_exp_I_lam_exp_le
  let C_st : ℝ := ∑ k ∈ Finset.range (2 * m + 1), Cs k
  have hCst_pos : 0 < C_st := Finset.sum_pos (fun k _ => hCs_pos k) ⟨0, Finset.mem_range.mpr (by omega)⟩
  let C_mid : ℝ := C_vdc * (64 / δ + 8) * 512 * (20 + 8 / δ)
  refine ⟨C_lr * (512 + C_mid + 4 * C_m * C_st), by positivity, ?_⟩
  intro A_set m₀ s_cusp h₁ N A_lo A_hi X M_wa M_ψ B_ψ lam A_res ψ W_a cR
    hm₀ hs hh₁ hN hAlo hX hXle hMwa hMψ hBψ hB_lam hAres hA_rng hWa hψ hsupp hψ_d φ P
  have hA_pos : ∀ a ∈ A_set, 0 < a := fun a ha => by have := (hA_rng a ha).1; omega
  have hlam1 : 1 ≤ |lam| := hBψ.trans hB_lam
  have hlam_pos : 0 < |lam| := by linarith
  have hX1 : X ≤ 1 := by
    have h1 : Real.exp (-8) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      have : (2 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
      exact (inv_le_comm₀ (Real.exp_pos 8) (by norm_num)).mpr (by norm_num; exact this)
    linarith
  have hφ_sm : ContDiff ℝ ∞ φ :=
    hψ.mul (Complex.contDiff_exp.comp (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul Real.contDiff_exp).neg))))
  have hφ_supp : Function.support φ ⊆ Set.Icc (-8 : ℝ) 8 := fun u hu => by
    apply hsupp; intro h0; exact hu (by dsimp only [φ]; rw [h0, zero_mul])
  rw [scs_reg_sum_tsum_eq hm₀ hs hh₁ hX hA_pos hφ_sm hφ_supp P]
  have hcs_nn : 0 ≤ coeffSq (Finset.Icc 1 N) cR := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA_le_hi : A_set.Nonempty → 1 ≤ A_hi := fun ⟨a, ha⟩ => hAlo.trans ((hA_rng a ha).1.trans (hA_rng a ha).2)
  have hNAhi_ge1 : A_set.Nonempty → 1 ≤ (N : ℝ) * ((A_hi * m₀ * s_cusp : ℕ) : ℝ) := fun hne => by
    have h1 : 1 ≤ N * (A_hi * m₀ * s_cusp) := Nat.mul_pos hN (Nat.mul_pos (Nat.mul_pos (hA_le_hi hne) hm₀) hs)
    exact_mod_cast h1
  -- Handle `A_set = ∅` immediately so `1 ≤ N * A_hi * m₀ * s_cusp` holds!
  by_cases hA_emp : A_set = ∅
  · subst hA_emp
    simp only [Finset.attach_empty, Finset.sum_empty, tsum_zero]
    positivity
  have hAne : A_set.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA_emp
  have hNA1 : 1 ≤ (N : ℝ) * ((A_hi * m₀ * s_cusp : ℕ) : ℝ) := hNAhi_ge1 hAne
  have hNA_pos : 0 < (N : ℝ) * ((A_hi * m₀ * s_cusp : ℕ) : ℝ) := by linarith
  have hNA_mono : ((N : ℝ) * ((A_hi * m₀ * s_cusp : ℕ) : ℝ)) ^ (δ / 2) ≤
      (|lam| * (N : ℝ) * ((A_hi * m₀ * s_cusp : ℕ) : ℝ)) ^ (4 * δ) := by
    have h1 : ((N : ℝ) * ((A_hi * m₀ * s_cusp : ℕ) : ℝ)) ^ (δ / 2) ≤
        ((N : ℝ) * ((A_hi * m₀ * s_cusp : ℕ) : ℝ)) ^ (4 * δ) :=
      Real.rpow_le_rpow_of_exponent_le hNA1 (by linarith)
    have h2 : (N : ℝ) * ((A_hi * m₀ * s_cusp : ℕ) : ℝ) ≤ |lam| * (N : ℝ) * ((A_hi * m₀ * s_cusp : ℕ) : ℝ) := by
      rw [mul_assoc |lam|]; exact le_mul_of_one_le_left hNA_pos.le hlam1
    exact h1.trans (Real.rpow_le_rpow hNA_pos.le h2 (by positivity))
  have hlam_NA_split : |lam| ^ (4 * δ) * ((N : ℝ) * ((A_hi * m₀ * s_cusp : ℕ) : ℝ)) ^ (δ / 2) ≤
      (|lam| * (N : ℝ) * ((A_hi * m₀ * s_cusp : ℕ) : ℝ)) ^ (4 * δ) := by
    rw [mul_assoc |lam|, Real.mul_rpow hlam_pos.le hNA_pos.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNA1 (by linarith)) (by positivity)
  set F_osc : ℝ := B_ψ + |lam|
  have hF_ge1 : 1 ≤ F_osc := by dsimp only [F_osc]; linarith
  have hF_le : F_osc ≤ 2 * |lam| := by dsimp only [F_osc]; linarith
  set T_cut : ℝ := 4 * F_osc ^ (1 + δ)
  have hTcut_le : T_cut ≤ 16 * |lam| ^ (1 + δ) := by
    dsimp only [T_cut]
    have h2 : (2 : ℝ) ^ (1 + δ) ≤ 4 := by
      calc (2 : ℝ) ^ (1 + δ) ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 4 := by norm_num
    calc 4 * F_osc ^ (1 + δ) ≤ 4 * (2 * |lam|) ^ (1 + δ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hF_le (by positivity)) (by norm_num)
      _ = 4 * (2 : ℝ) ^ (1 + δ) * |lam| ^ (1 + δ) := by rw [Real.mul_rpow (by norm_num) hlam_pos.le]; ring
      _ ≤ 4 * 4 * |lam| ^ (1 + δ) := by gcongr
      _ = 16 * |lam| ^ (1 + δ) := by ring
  set R_fac : ℝ := |lam| + Real.sqrt (1 + (N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ))
  have hR_nn : 0 ≤ R_fac := by dsimp only [R_fac]; positivity
  set Base : ℝ := C_lr * M_wa * M_ψ * (A_res + 1) * (1 + |Real.log X|) * B_ψ *
      ((N : ℝ) * ((A_hi * m₀ * s_cusp : ℕ) : ℝ)) ^ (δ / 2) *
      Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) *
      Real.sqrt ((A_set.card : ℝ) + (h₁ : ℝ) ^ (1 / 2 + δ)) *
      Real.sqrt ((A_set.card : ℝ) * coeffSq (Finset.Icc 1 N) cR) * R_fac
  have hBase_nn : 0 ≤ Base := by dsimp only [Base]; positivity
  -- Derivative bound on `φ` up to `2 * m`:
  have hφ_d : ∀ k ≤ 2 * m, ∀ u ∈ Set.Icc (-8 : ℝ) 8, ‖iteratedDeriv k φ u‖ ≤ (C_st * M_ψ) * F_osc ^ k := fun k hk u hu => by
    have h1 := hCs k (lam := lam) hMψ hBψ hψ (fun r hr => hψ_d r (hr.trans hk)) u hu
    have hle : Cs k ≤ C_st := Finset.single_le_sum (f := Cs) (fun i _ => (hCs_pos i).le) (Finset.mem_range.mpr (by omega))
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hMψ) (by positivity))
  -- Per-`j` bound `g_j`:
  let g_j : ℕ → ℝ := fun j =>
    if j = 0 then
      Base * 512
    else if (2 : ℝ) ^ (2 * j) ≤ T_cut then
      Base * (C_vdc * (64 / δ + 8) * 512 * |lam| ^ (3 * δ))
    else
      Base * (2 * C_m * C_st * (1 / 4 : ℝ) ^ j)
  have hper_j : ∀ j : ℕ,
      (∑ a ∈ A_set.attach,
        haveI : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a.1 a.2).ne' hm₀.ne') hs.ne'⟩
        let Pa := P a.1 a.2
        let _ := Pa.mΩ
        ‖W_a a.1‖ * ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
          (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_reg j‖) ≤ g_j j := fun j => by
    set T : ℝ := (2 : ℝ) ^ (2 * j)
    have hT_pos : 0 < T := by dsimp only [T]; positivity
    have hT_ge1 : 1 ≤ T := one_le_pow₀ (by norm_num)
    have hsqrt_le : Real.sqrt ((N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)) ≤
        Real.sqrt (1 + (N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)) := Real.sqrt_le_sqrt (by linarith)
    dsimp only [g_j]
    by_cases hj0 : j = 0
    · rw [ite_eq_left_iff.mpr fun h => False.elim (h hj0)]
      subst hj0
      have hK_ae : ∀ (a : ℕ) (ha : a ∈ A_set),
          haveI : NeZero (a * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a ha).ne' hm₀.ne') hs.ne'⟩
          let Pa := P a ha
          let _ := Pa.mΩ
          ∀ᵐ i ∂Pa.μ_reg 0, ‖r7SpectralIntegral X φ (Pa.K i)‖ ≤ 256 * M_ψ * A_res * (1 + |Real.log X|) := fun a ha => by
        have : NeZero (a * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a ha).ne' hm₀.ne') hs.ne'⟩
        let Pa := P a ha
        let _ : MeasurableSpace Pa.Ω := Pa.mΩ
        have hkl := (Measure.absolutelyContinuous_of_le (Measure.le_add_right (Measure.le_add_left le_rfl))).ae_le (Pa.kernel_log 0 X hX)
        filter_upwards [Pa.reg_kernel 0, hkl] with i hreg hlog
        change R7LogKernel 0 X (A_res * (1 + |Real.log X|) ^ 1 * (max 1 ((4 * Real.pi / X) ^ 2)) ^ Pa.a i)
          (fun v => Pa.K i (X * Real.exp v)) at hlog
        rw [hreg.1, Real.rpow_zero, mul_one, pow_one] at hlog
        have hpt_u : ∀ u ∈ Set.Icc (-8 : ℝ) 8, ‖φ u * Pa.K i (X * Real.exp u)‖ ≤
            16 * M_ψ * A_res * (1 + |Real.log X|) := fun u hu => by
          rw [norm_mul]
          have hφ0 : ‖φ u‖ ≤ M_ψ := by
            dsimp only [φ]; rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
            simpa only [iteratedDeriv_zero, pow_zero, mul_one] using hψ_d 0 (by omega) u hu
          have hKu : ‖Pa.K i (X * Real.exp u)‖ ≤ 16 * (A_res * (1 + |Real.log X|)) := by
            rcases hlog with ⟨_, hb⟩ | ⟨_, _, _, _, _, _, hb⟩
            · have h16 : (1 + X) ^ 4 ≤ 16 := by
                calc (1 + X) ^ 4 ≤ (1 + 1) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
                  _ = 16 := by norm_num
              calc ‖Pa.K i (X * Real.exp u)‖ ≤ A_res * (1 + |Real.log X|) * (1 + X) ^ 4 := hb u hu
                _ ≤ 16 * (A_res * (1 + |Real.log X|)) := by nlinarith [show 0 ≤ A_res * (1 + |Real.log X|) by positivity]
            · have h1 := hb u hu; simp only [Nat.cast_zero, zero_add, mul_one] at h1
              linarith [show 0 ≤ A_res * (1 + |Real.log X|) by positivity]
          calc ‖φ u‖ * ‖Pa.K i (X * Real.exp u)‖
              ≤ M_ψ * (16 * (A_res * (1 + |Real.log X|))) := mul_le_mul hφ0 hKu (norm_nonneg _) hMψ
            _ = 16 * M_ψ * A_res * (1 + |Real.log X|) := by ring
        unfold r7SpectralIntegral
        refine (norm_setIntegral_le_of_norm_le_const (by simp) hpt_u).trans_eq ?_
        rw [Real.volume_real_Icc_of_le (by norm_num : (-8 : ℝ) ≤ 8)]; ring
      have h1 := hlr (cR := cR) (by norm_num : |(-1 : ℤ)| = 1) hm₀ hs hh₁ hN hAlo hX hMwa (by positivity) hA_rng hWa hφ_sm hφ_supp P hK_ae
      simp only [mul_zero, pow_zero, Real.one_rpow, mul_one] at h1
      refine h1.trans ?_
      have hR1 : 1 + Real.sqrt ((N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)) ≤ 2 * R_fac := by
        dsimp only [R_fac]; linarith
      have hAB : A_res ≤ (A_res + 1) * B_ψ := by nlinarith
      set P0 : ℝ := C_lr * M_wa * (256 * M_ψ * (1 + |Real.log X|)) *
          ((N : ℝ) * ((A_hi * m₀ * s_cusp : ℕ) : ℝ)) ^ (δ / 2) *
          Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) *
          Real.sqrt ((A_set.card : ℝ) + (h₁ : ℝ) ^ (1 / 2 + δ)) *
          Real.sqrt ((A_set.card : ℝ) * coeffSq (Finset.Icc 1 N) cR)
      have hP0_nn : 0 ≤ P0 := by dsimp only [P0]; positivity
      calc C_lr * M_wa * (256 * M_ψ * A_res * (1 + |Real.log X|)) *
              ((N : ℝ) * ((A_hi * m₀ * s_cusp : ℕ) : ℝ)) ^ (δ / 2) *
              Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) *
              Real.sqrt ((A_set.card : ℝ) + (h₁ : ℝ) ^ (1 / 2 + δ)) *
              Real.sqrt ((A_set.card : ℝ) * coeffSq (Finset.Icc 1 N) cR) *
              (1 + Real.sqrt ((N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)))
          = P0 * (A_res * (1 + Real.sqrt ((N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)))) := by dsimp only [P0]; ring
        _ ≤ P0 * (((A_res + 1) * B_ψ) * (2 * R_fac)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hAB hR1 (by positivity) (by positivity)) hP0_nn
        _ = Base * 512 := by dsimp only [P0, Base]; ring
    · rw [ite_eq_right_iff.mpr fun h => False.elim (hj0 h)]
      by_cases hle : T ≤ T_cut
      · -- Intermediate `1 ≤ j` with `T ≤ T_cut`: apply `scs_reg_bessel_u_vdc`!
        rw [ite_eq_left_iff.mpr fun h => False.elim (h hle)]
        have hT4 : 4 ≤ T := by
          dsimp only [T]
          have : 2 ≤ 2 * j := by omega
          calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
            _ ≤ (2 : ℝ) ^ (2 * j) := pow_le_pow_right₀ (by norm_num) this
        set K_mid : ℝ := C_vdc * (64 / δ + 8) * M_ψ * B_ψ * (1 + |Real.log X|) *
            (1 / (Real.sqrt T * Real.sqrt |lam|) + T ^ (δ / 2 - 1))
        have hK_ae : ∀ (a : ℕ) (ha : a ∈ A_set),
            haveI : NeZero (a * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a ha).ne' hm₀.ne') hs.ne'⟩
            let Pa := P a ha
            let _ := Pa.mΩ
            ∀ᵐ i ∂Pa.μ_reg j, ‖r7SpectralIntegral X φ (Pa.K i)‖ ≤ K_mid := fun a ha => by
          have : NeZero (a * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a ha).ne' hm₀.ne') hs.ne'⟩
          let Pa := P a ha
          let _ : MeasurableSpace Pa.Ω := Pa.mΩ
          have hkl := (Measure.absolutelyContinuous_of_le (Measure.le_add_right (Measure.le_add_left le_rfl))).ae_le (Pa.kernel_log j X hX)
          filter_upwards [Pa.reg_kernel j, hkl] with i hreg hlog
          change R7LogKernel j X (A_res * (1 + |Real.log X|) ^ 1 * (max 1 ((4 * Real.pi / X) ^ 2)) ^ Pa.a i)
            (fun v => Pa.K i (X * Real.exp v)) at hlog
          rw [hreg.1, Real.rpow_zero, mul_one, pow_one] at hlog
          have hu_lo : T / 4 ≤ |Pa.u i| := by
            rcases hreg.2.1.1 with h0 | h4
            · exact False.elim (hj0 h0)
            · linarith
          have hu_hi : |Pa.u i| ≤ 4 * T := hreg.2.1.2
          have hu_half : (1 / 2 : ℝ) ≤ |Pa.u i| := by linarith
          have hKe : ∀ x, Pa.K i x = r7WaveKernel (r7BesselK (Pa.u i : ℂ)) x := by
            intro x; have h := hreg.2.2 x; simp only [show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte] at h; exact h
          have hK_int : IntegrableOn (fun u : ℝ => φ u * r7WaveKernel (r7BesselK (Pa.u i : ℂ)) (X * Real.exp u))
              (Set.Icc (-8 : ℝ) 8) := by
            have hmeas : Measurable (fun u : ℝ => φ u * Pa.K i (X * Real.exp u)) :=
              hφ_sm.continuous.measurable.mul
                (Pa.K_meas.comp (measurable_const.prodMk (measurable_const.mul Real.continuous_exp.measurable)))
            have hbd_u : ∀ u ∈ Set.Icc (-8 : ℝ) 8,
                ‖φ u * Pa.K i (X * Real.exp u)‖ ≤ M_ψ * (16 * A_res * (1 + |Real.log X|) * ((j : ℝ) + 1)) := fun u hu => by
              rw [norm_mul]
              have hφ0 : ‖φ u‖ ≤ M_ψ := by
                dsimp only [φ]; rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
                simpa only [iteratedDeriv_zero, pow_zero, mul_one] using hψ_d 0 (by omega) u hu
              have hKu : ‖Pa.K i (X * Real.exp u)‖ ≤ 16 * A_res * (1 + |Real.log X|) * ((j : ℝ) + 1) := by
                rcases hlog with ⟨_, hb⟩ | ⟨_, _, _, _, _, _, hb⟩
                · have h16 : (1 + X) ^ 4 ≤ 16 := by
                    calc (1 + X) ^ 4 ≤ (1 + 1) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
                      _ = 16 := by norm_num
                  have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
                  calc ‖Pa.K i (X * Real.exp u)‖ ≤ A_res * (1 + |Real.log X|) * (1 + X) ^ 4 := hb u hu
                    _ ≤ A_res * (1 + |Real.log X|) * 16 := mul_le_mul_of_nonneg_left h16 (by positivity)
                    _ ≤ 16 * A_res * (1 + |Real.log X|) * ((j : ℝ) + 1) := by nlinarith [show 0 ≤ A_res * (1 + |Real.log X|) by positivity]
                · exact (hb u hu).trans (by nlinarith [show 0 ≤ A_res * (1 + |Real.log X|) * ((j : ℝ) + 1) by positivity])
              exact mul_le_mul hφ0 hKu (norm_nonneg _) hMψ
            have hint1 : IntegrableOn (fun u : ℝ => φ u * Pa.K i (X * Real.exp u)) (Set.Icc (-8 : ℝ) 8) :=
              (integrableOn_const (hs := by simp)).mono' hmeas.aestronglyMeasurable
                ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hbd_u))
            exact hint1.congr_fun (fun u _ => by dsimp only; rw [hKe]) measurableSet_Icc
          have hrew : r7SpectralIntegral X φ (Pa.K i) = r7SpectralIntegral X φ (r7WaveKernel (r7BesselK (Pa.u i : ℂ))) := by
            unfold r7SpectralIntegral; exact setIntegral_congr_fun measurableSet_Icc fun u _ => by rw [hKe]
          rw [hrew]
          have hv := hvdc (M₁ := M_ψ * B_ψ) hu_half hX hXle hlam1 hMψ (by positivity) hψ
            (fun u hu => by simpa only [iteratedDeriv_zero, pow_zero, mul_one] using hψ_d 0 (by omega) u hu)
            (fun u hu => by simpa only [iteratedDeriv_one, pow_one] using hψ_d 1 (by omega) u hu) hK_int
          refine hv.trans ?_
          -- Bound each term inside `C_vdc * (...)`:
          have hsqrt_u : Real.sqrt T / 2 ≤ Real.sqrt |Pa.u i| := by
            calc Real.sqrt T / 2 = Real.sqrt (T / 4) := by
                  rw [Real.sqrt_div hT_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
              _ ≤ Real.sqrt |Pa.u i| := Real.sqrt_le_sqrt hu_lo
          have ht1 : (M_ψ + M_ψ * B_ψ) / (Real.sqrt |Pa.u i| * Real.sqrt |lam|) ≤
              4 * M_ψ * B_ψ / (Real.sqrt T * Real.sqrt |lam|) := by
            have hnum : M_ψ + M_ψ * B_ψ ≤ 2 * M_ψ * B_ψ := by nlinarith
            calc (M_ψ + M_ψ * B_ψ) / (Real.sqrt |Pa.u i| * Real.sqrt |lam|)
                ≤ (2 * M_ψ * B_ψ) / ((Real.sqrt T / 2) * Real.sqrt |lam|) :=
                  div_le_div₀ (by positivity) hnum (by positivity) (mul_le_mul_of_nonneg_right hsqrt_u (Real.sqrt_nonneg _))
              _ = 4 * M_ψ * B_ψ / (Real.sqrt T * Real.sqrt |lam|) := by ring
          have hlog_u : Real.log (1 + |Pa.u i|) ≤ (16 / δ) * T ^ (δ / 2) := by
            have h1 : 1 + |Pa.u i| ≤ 5 * T := by linarith
            have h2 := Real.log_le_sub_one_of_pos (show 0 < (5 * T) ^ (δ / 2) by positivity)
            rw [Real.log_rpow (by positivity)] at h2
            have h3 : Real.log (5 * T) ≤ (2 / δ) * (5 * T) ^ (δ / 2) := by
              have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 / δ by positivity)
              have hcan : (2 / δ) * (δ / 2 * Real.log (5 * T)) = Real.log (5 * T) := by field_simp [hδ.ne']
              linarith [show 0 < 2 / δ by positivity]
            have h5 : (5 : ℝ) ^ (δ / 2) ≤ 5 := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 5)
            calc Real.log (1 + |Pa.u i|) ≤ Real.log (5 * T) := Real.log_le_log (by linarith) h1
              _ ≤ (2 / δ) * (5 * T) ^ (δ / 2) := h3
              _ = (2 / δ) * (5 : ℝ) ^ (δ / 2) * T ^ (δ / 2) := by rw [Real.mul_rpow (by norm_num) hT_pos.le]; ring
              _ ≤ (16 / δ) * T ^ (δ / 2) := by
                  have h16 : (2 / δ) * 5 ≤ 16 / δ := by
                    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by norm_num) hδ.le
                  calc (2 / δ) * (5 : ℝ) ^ (δ / 2) * T ^ (δ / 2)
                      ≤ (2 / δ) * 5 * T ^ (δ / 2) := by gcongr
                    _ ≤ (16 / δ) * T ^ (δ / 2) := by gcongr
          have ht2 : M_ψ * X ^ 2 * (1 + |Real.log X| + Real.log (1 + |Pa.u i|)) / |Pa.u i| ≤
              (64 / δ + 4) * M_ψ * B_ψ * (1 + |Real.log X|) * T ^ (δ / 2 - 1) := by
            have hXsq : X ^ 2 ≤ 1 := by nlinarith
            have hTge : 1 ≤ T ^ (δ / 2) := Real.one_le_rpow hT_ge1 (by positivity)
            have hlogX1 : 1 ≤ 1 + |Real.log X| := by linarith [abs_nonneg (Real.log X)]
            have hnum : 1 + |Real.log X| + Real.log (1 + |Pa.u i|) ≤ (16 / δ + 1) * (1 + |Real.log X|) * T ^ (δ / 2) := by
              have ha : 1 + |Real.log X| ≤ (1 + |Real.log X|) * T ^ (δ / 2) := le_mul_of_one_le_right (by linarith) hTge
              have hb : Real.log (1 + |Pa.u i|) ≤ (16 / δ) * (1 + |Real.log X|) * T ^ (δ / 2) := by
                calc Real.log (1 + |Pa.u i|) ≤ (16 / δ) * T ^ (δ / 2) := hlog_u
                  _ = (16 / δ) * 1 * T ^ (δ / 2) := by ring
                  _ ≤ (16 / δ) * (1 + |Real.log X|) * T ^ (δ / 2) := by gcongr
              linarith
            have hTdiv : T ^ (δ / 2) / T = T ^ (δ / 2 - 1) := by
              conv_lhs => arg 2; rw [← Real.rpow_one T]
              exact (Real.rpow_sub hT_pos (δ / 2) 1).symm
            calc M_ψ * X ^ 2 * (1 + |Real.log X| + Real.log (1 + |Pa.u i|)) / |Pa.u i|
                ≤ M_ψ * 1 * ((16 / δ + 1) * (1 + |Real.log X|) * T ^ (δ / 2)) / (T / 4) := by
                  have hnn : 0 ≤ 1 + |Real.log X| + Real.log (1 + |Pa.u i|) := by
                    have := Real.log_nonneg (show 1 ≤ 1 + |Pa.u i| by linarith); positivity
                  exact div_le_div₀ (by positivity)
                    (mul_le_mul (mul_le_mul_of_nonneg_left hXsq hMψ) hnum hnn (mul_nonneg hMψ zero_le_one)) (by positivity) hu_lo
              _ = (64 / δ + 4) * M_ψ * (1 + |Real.log X|) * (T ^ (δ / 2) / T) := by ring
              _ = (64 / δ + 4) * M_ψ * (1 + |Real.log X|) * T ^ (δ / 2 - 1) := by rw [hTdiv]
              _ ≤ (64 / δ + 4) * M_ψ * B_ψ * (1 + |Real.log X|) * T ^ (δ / 2 - 1) := by
                  have hnn : 0 ≤ (64 / δ + 4) * M_ψ * (1 + |Real.log X|) * T ^ (δ / 2 - 1) := by positivity
                  nlinarith [hBψ]
          dsimp only [K_mid]
          rw [show C_vdc * (64 / δ + 8) * M_ψ * B_ψ * (1 + |Real.log X|) *
              (1 / (Real.sqrt T * Real.sqrt |lam|) + T ^ (δ / 2 - 1)) =
            C_vdc * ((64 / δ + 8) * M_ψ * B_ψ * (1 + |Real.log X|) *
              (1 / (Real.sqrt T * Real.sqrt |lam|) + T ^ (δ / 2 - 1))) by ring]
          refine mul_le_mul_of_nonneg_left ?_ hCvdc_pos.le
          have h1log : 1 ≤ 1 + |Real.log X| := by linarith [abs_nonneg (Real.log X)]
          have ht1' : 4 * M_ψ * B_ψ / (Real.sqrt T * Real.sqrt |lam|) ≤
              (64 / δ + 8) * M_ψ * B_ψ * (1 + |Real.log X|) * (1 / (Real.sqrt T * Real.sqrt |lam|)) := by
            have hnn : 0 ≤ M_ψ * B_ψ / (Real.sqrt T * Real.sqrt |lam|) := by positivity
            have h64 : 0 ≤ 64 / δ := by positivity
            calc 4 * M_ψ * B_ψ / (Real.sqrt T * Real.sqrt |lam|)
                = 4 * (M_ψ * B_ψ / (Real.sqrt T * Real.sqrt |lam|)) := by ring
              _ ≤ (64 / δ + 8) * (1 + |Real.log X|) * (M_ψ * B_ψ / (Real.sqrt T * Real.sqrt |lam|)) :=
                  mul_le_mul_of_nonneg_right (by nlinarith) hnn
              _ = _ := by ring
          have ht2' : (64 / δ + 4) * M_ψ * B_ψ * (1 + |Real.log X|) * T ^ (δ / 2 - 1) ≤
              (64 / δ + 8) * M_ψ * B_ψ * (1 + |Real.log X|) * T ^ (δ / 2 - 1) := by gcongr; linarith
          calc _ ≤ 4 * M_ψ * B_ψ / (Real.sqrt T * Real.sqrt |lam|) +
                  (64 / δ + 4) * M_ψ * B_ψ * (1 + |Real.log X|) * T ^ (δ / 2 - 1) := add_le_add ht1 ht2
            _ ≤ (64 / δ + 8) * M_ψ * B_ψ * (1 + |Real.log X|) * (1 / (Real.sqrt T * Real.sqrt |lam|)) +
                  (64 / δ + 8) * M_ψ * B_ψ * (1 + |Real.log X|) * T ^ (δ / 2 - 1) := add_le_add ht1' ht2'
            _ = _ := by ring
        have h1 := hlr (cR := cR) (by norm_num : |(-1 : ℤ)| = 1) hm₀ hs hh₁ hN hAlo hX hMwa (by dsimp only [K_mid]; positivity) hA_rng hWa hφ_sm hφ_supp P hK_ae
        -- Simplify `(1 / (√T √|lam|) + T^(δ/2 - 1)) * T^(1 + δ/2) * (T + √(N/lev)) ≤ 512 * |lam|^(3δ) * R_fac`!
        have hT_le_lam : T ≤ 16 * |lam| ^ (1 + δ) := hle.trans hTcut_le
        have hfac1 : (1 / (Real.sqrt T * Real.sqrt |lam|) + T ^ (δ / 2 - 1)) * T ^ (1 + δ / 2) ≤ 32 * |lam| ^ (2 * δ) := by
          have hA : (1 / (Real.sqrt T * Real.sqrt |lam|)) * T ^ (1 + δ / 2) = T ^ ((1 : ℝ) / 2 + δ / 2) / |lam| ^ ((1 : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, one_div, mul_inv,
              show (T ^ ((1 : ℝ) / 2))⁻¹ * (|lam| ^ ((1 : ℝ) / 2))⁻¹ * T ^ (1 + δ / 2) =
                (T ^ (1 + δ / 2) / T ^ ((1 : ℝ) / 2)) / |lam| ^ ((1 : ℝ) / 2) by ring,
              ← Real.rpow_sub hT_pos]
            congr 2; ring
          have hA_le : T ^ ((1 : ℝ) / 2 + δ / 2) / |lam| ^ ((1 : ℝ) / 2) ≤ 16 * |lam| ^ (2 * δ) := by
            have h16 : (16 : ℝ) ^ ((1 : ℝ) / 2 + δ / 2) ≤ 16 :=
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 16)
            calc T ^ ((1 : ℝ) / 2 + δ / 2) / |lam| ^ ((1 : ℝ) / 2)
                ≤ (16 * |lam| ^ (1 + δ)) ^ ((1 : ℝ) / 2 + δ / 2) / |lam| ^ ((1 : ℝ) / 2) :=
                  div_le_div_of_nonneg_right (Real.rpow_le_rpow hT_pos.le hT_le_lam (by positivity)) (by positivity)
              _ = (16 : ℝ) ^ ((1 : ℝ) / 2 + δ / 2) * (|lam| ^ ((1 + δ) * ((1 : ℝ) / 2 + δ / 2)) / |lam| ^ ((1 : ℝ) / 2)) := by
                  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hlam_pos.le]; ring
              _ = (16 : ℝ) ^ ((1 : ℝ) / 2 + δ / 2) * |lam| ^ ((1 + δ) * ((1 : ℝ) / 2 + δ / 2) - (1 : ℝ) / 2) := by
                  rw [← Real.rpow_sub hlam_pos]
              _ ≤ 16 * |lam| ^ (2 * δ) := mul_le_mul h16 (Real.rpow_le_rpow_of_exponent_le hlam1 (by nlinarith)) (by positivity) (by norm_num)
          have hB : T ^ (δ / 2 - 1) * T ^ (1 + δ / 2) = T ^ δ := by
            rw [← Real.rpow_add hT_pos]; congr 1; ring
          have hB_le : T ^ δ ≤ 16 * |lam| ^ (2 * δ) := by
            have h16 : (16 : ℝ) ^ δ ≤ 16 := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 16)
            calc T ^ δ ≤ (16 * |lam| ^ (1 + δ)) ^ δ := Real.rpow_le_rpow hT_pos.le hT_le_lam hδ.le
              _ = (16 : ℝ) ^ δ * |lam| ^ ((1 + δ) * δ) := by
                  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hlam_pos.le]
              _ ≤ 16 * |lam| ^ (2 * δ) := mul_le_mul h16 (Real.rpow_le_rpow_of_exponent_le hlam1 (by nlinarith)) (by positivity) (by norm_num)
          rw [add_mul, hA, hB]; linarith
        have hfac2 : T + Real.sqrt ((N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)) ≤ 16 * |lam| ^ δ * R_fac := by
          have hlam_d : 1 ≤ |lam| ^ δ := Real.one_le_rpow hlam1 hδ.le
          have hlam_add : |lam| ^ (1 + δ) = |lam| * |lam| ^ δ := by rw [Real.rpow_add hlam_pos, Real.rpow_one]
          dsimp only [R_fac]
          nlinarith [hT_le_lam, hsqrt_le, hlam_d, hlam_add, Real.sqrt_nonneg (1 + (N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ))]
        refine h1.trans ?_
        have hA_one : (1 : ℝ) ≤ A_res + 1 := by linarith
        set P_mid : ℝ := C_lr * M_wa * (C_vdc * (64 / δ + 8)) * M_ψ * (1 + |Real.log X|) * B_ψ *
            ((N : ℝ) * ((A_hi * m₀ * s_cusp : ℕ) : ℝ)) ^ (δ / 2) *
            Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) *
            Real.sqrt ((A_set.card : ℝ) + (h₁ : ℝ) ^ (1 / 2 + δ)) *
            Real.sqrt ((A_set.card : ℝ) * coeffSq (Finset.Icc 1 N) cR)
        have hPmid_nn : 0 ≤ P_mid := by dsimp only [P_mid]; positivity
        calc _ = P_mid * ((1 : ℝ) *
                  (((1 / (Real.sqrt T * Real.sqrt |lam|) + T ^ (δ / 2 - 1)) * T ^ (1 + δ / 2)) *
                    (T + Real.sqrt ((N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ))))) := by dsimp only [P_mid, K_mid]; ring
          _ ≤ P_mid * ((A_res + 1) * ((32 * |lam| ^ (2 * δ)) * (16 * |lam| ^ δ * R_fac))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hA_one (mul_le_mul hfac1 hfac2 (by positivity) (by positivity)) (by positivity) (by positivity))
                hPmid_nn
          _ = Base * (C_vdc * (64 / δ + 8) * 512 * (|lam| ^ (2 * δ) * |lam| ^ δ)) := by dsimp only [P_mid, Base]; ring
          _ = Base * (C_vdc * (64 / δ + 8) * 512 * |lam| ^ (3 * δ)) := by
              rw [← Real.rpow_add hlam_pos]; congr 3; ring
      · -- Tail `2 ≤ j` with `T_cut < T`: apply `r7_kernel_decay_iter m`!
        rw [ite_eq_right_iff.mpr fun h => False.elim (hle h)]
        push Not at hle
        have hj2 : 2 ≤ j := by
          by_contra hlt; push Not at hlt
          have hT4 : T ≤ 4 := by dsimp only [T]; interval_cases j <;> norm_num
          have hTc4 : 4 ≤ T_cut := by dsimp only [T_cut]; linarith [Real.one_le_rpow hF_ge1 (by positivity : (0 : ℝ) ≤ 1 + δ)]
          linarith
        have hK_ae : ∀ (a : ℕ) (ha : a ∈ A_set),
            haveI : NeZero (a * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a ha).ne' hm₀.ne') hs.ne'⟩
            let Pa := P a ha
            let _ := Pa.mΩ
            ∀ᵐ i ∂Pa.μ_reg j, ‖r7SpectralIntegral X φ (Pa.K i)‖ ≤
              C_m * (C_st * M_ψ) * (A_res * (1 + |Real.log X|)) * ((j : ℝ) + 1) * (F_osc / T) ^ (2 * m) := fun a ha => by
          have : NeZero (a * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a ha).ne' hm₀.ne') hs.ne'⟩
          let Pa := P a ha
          let _ : MeasurableSpace Pa.Ω := Pa.mΩ
          have hkl := (Measure.absolutelyContinuous_of_le (Measure.le_add_right (Measure.le_add_left le_rfl))).ae_le (Pa.kernel_log j X hX)
          filter_upwards [Pa.reg_kernel j, hkl] with i hreg hlog
          change R7LogKernel j X (A_res * (1 + |Real.log X|) ^ 1 * (max 1 ((4 * Real.pi / X) ^ 2)) ^ Pa.a i)
            (fun v => Pa.K i (X * Real.exp v)) at hlog
          rw [hreg.1, Real.rpow_zero, mul_one, pow_one] at hlog
          exact hdec hj2 hX hX1 hF_ge1 (by positivity) (by positivity) hφ_sm hφ_supp hφ_d hlog
        have h1 := hlr (cR := cR) (by norm_num : |(-1 : ℤ)| = 1) hm₀ hs hh₁ hN hAlo hX hMwa (by positivity) hA_rng hWa hφ_sm hφ_supp P hK_ae
        have htail := scs_reg_tail_factor_le hδ hδ10 hF_ge1 hle
        have hTpow : T ^ (1 + δ / 2) * T = T ^ (2 + δ / 2) := by
          calc T ^ (1 + δ / 2) * T = T ^ (1 + δ / 2) * T ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = T ^ (2 + δ / 2) := by rw [← Real.rpow_add hT_pos]; congr 1; ring
        have hT_add : T + Real.sqrt ((N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)) ≤ T * (2 * R_fac) := by
          have : 1 + Real.sqrt ((N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)) ≤ 2 * R_fac := by dsimp only [R_fac]; linarith
          nlinarith [Real.sqrt_nonneg ((N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ))]
        refine h1.trans ?_
        have hAB : A_res ≤ (A_res + 1) * B_ψ := by nlinarith
        set P1 : ℝ := C_lr * M_wa * (C_m * (C_st * M_ψ) * (1 + |Real.log X|) * ((j : ℝ) + 1) * (F_osc / T) ^ (2 * m)) *
            T ^ (1 + δ / 2) *
            ((N : ℝ) * ((A_hi * m₀ * s_cusp : ℕ) : ℝ)) ^ (δ / 2) *
            Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) *
            Real.sqrt ((A_set.card : ℝ) + (h₁ : ℝ) ^ (1 / 2 + δ)) *
            Real.sqrt ((A_set.card : ℝ) * coeffSq (Finset.Icc 1 N) cR)
        have hP1_nn : 0 ≤ P1 := by dsimp only [P1]; positivity
        calc _ = P1 * (A_res * (T + Real.sqrt ((N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)))) := by dsimp only [P1]; ring
          _ ≤ P1 * (((A_res + 1) * B_ψ) * (T * (2 * R_fac))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hAB hT_add (by positivity) (by positivity)) hP1_nn
          _ = Base * (2 * C_m * C_st * (((j : ℝ) + 1) * (F_osc / T) ^ (2 * m) * (T ^ (1 + δ / 2) * T))) := by dsimp only [P1, Base]; ring
          _ = Base * (2 * C_m * C_st * (((j : ℝ) + 1) * (F_osc / T) ^ (2 * m) * T ^ (2 + δ / 2))) := by rw [hTpow]
          _ ≤ Base * (2 * C_m * C_st * (1 / 4 : ℝ) ^ j) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htail (by positivity)) hBase_nn
  -- Sum `g_j j` over all `j : ℕ`:
  set J_cut : ℕ := Nat.clog 4 ⌈T_cut⌉₊ + 1
  have hgt_cut : ∀ j : ℕ, J_cut ≤ j → ¬ (2 : ℝ) ^ (2 * j) ≤ T_cut := fun j hj => by
    push Not
    have h4 : (2 : ℝ) ^ (2 * j) = (4 : ℝ) ^ j := by rw [pow_mul]; norm_num
    rw [h4]
    have h1 : (⌈T_cut⌉₊ : ℝ) ≤ (4 : ℝ) ^ (Nat.clog 4 ⌈T_cut⌉₊) := by
      exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 4) ⌈T_cut⌉₊
    have h2 : (4 : ℝ) ^ (Nat.clog 4 ⌈T_cut⌉₊) < (4 : ℝ) ^ j := by
      exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (by dsimp only [J_cut] at hj; omega)
    exact lt_of_le_of_lt ((Nat.le_ceil T_cut).trans h1) h2
  have hJcut_bd : (J_cut : ℝ) ≤ (20 + 8 / δ) * |lam| ^ δ := by
    have hT_le_lam2 : T_cut ≤ 16 * |lam| ^ 2 := by
      refine hTcut_le.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      exact (Real.rpow_le_rpow_of_exponent_le hlam1 (by push_cast; linarith only [hδ10])).trans_eq (Real.rpow_natCast |lam| 2)
    have hceil_le : (⌈T_cut⌉₊ : ℝ) ≤ 17 * |lam| ^ 2 := by
      have h1 : (⌈T_cut⌉₊ : ℝ) < T_cut + 1 := Nat.ceil_lt_add_one (by dsimp only [T_cut]; positivity)
      nlinarith only [h1, hT_le_lam2, hlam1]
    have hlog_lam : Real.log |lam| ≤ (1 / δ) * |lam| ^ δ := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < |lam| ^ δ by positivity)
      rw [Real.log_rpow hlam_pos] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / δ by positivity)
      have hcan : (1 / δ) * (δ * Real.log |lam|) = Real.log |lam| := by field_simp [hδ.ne']
      linarith only [h2, hcan, show (0 : ℝ) < 1 / δ by positivity]
    have hge1 : 1 ≤ |lam| ^ δ := Real.one_le_rpow hlam1 hδ.le
    rcases eq_or_ne (Nat.clog 4 ⌈T_cut⌉₊) 0 with h0 | hne
    · dsimp only [J_cut]; rw [h0, zero_add, Nat.cast_one]
      have hpos : 0 < 8 / δ := by positivity
      nlinarith only [hge1, hpos]
    · have hgt : 4 ^ (Nat.clog 4 ⌈T_cut⌉₊ - 1) < ⌈T_cut⌉₊ := by
        by_contra hle'; push Not at hle'
        have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 4)).mpr hle'
        omega
      have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
        have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
        rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at h1
        have h2 : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
        linarith only [h1, h2]
      have h1 : (4 : ℝ) ^ (Nat.clog 4 ⌈T_cut⌉₊ - 1) ≤ 17 * |lam| ^ 2 :=
        (by exact_mod_cast hgt.le : (4 : ℝ) ^ (Nat.clog 4 ⌈T_cut⌉₊ - 1) ≤ (⌈T_cut⌉₊ : ℝ)).trans hceil_le
      have h2 : ((Nat.clog 4 ⌈T_cut⌉₊ - 1 : ℕ) : ℝ) * Real.log 4 ≤ Real.log (17 * |lam| ^ 2) := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h1
      have hlog17 : Real.log 17 ≤ 16 := by linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 17 by norm_num)]
      have h3 : Real.log (17 * |lam| ^ 2) = Real.log 17 + 2 * Real.log |lam| := by
        rw [Real.log_mul (by norm_num : (17 : ℝ) ≠ 0) (pow_ne_zero 2 hlam_pos.ne'), Real.log_pow]; push_cast; ring
      have h4 : 1 ≤ Nat.clog 4 ⌈T_cut⌉₊ := Nat.pos_of_ne_zero hne
      have hcast : (J_cut : ℝ) = ((Nat.clog 4 ⌈T_cut⌉₊ - 1 : ℕ) : ℝ) + 2 := by
        dsimp only [J_cut]; rw [Nat.cast_add, Nat.cast_sub h4]; push_cast; ring
      have hnn_c : (0 : ℝ) ≤ ((Nat.clog 4 ⌈T_cut⌉₊ - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hpos : 0 < 1 / δ := by positivity
      have h8 : 8 / δ = 8 * (1 / δ) := by ring
      nlinarith only [hlog4, h2, hlog17, h3, hcast, hnn_c, hlog_lam, hge1, hpos, h8]
  have hsumm_g : Summable g_j := by
    refine (summable_nat_add_iff (J_cut + 1)).mp ?_
    have heq : (fun k => g_j (k + (J_cut + 1))) = fun k => (Base * (2 * C_m * C_st) * (1 / 4 : ℝ) ^ (J_cut + 1)) * (1 / 4 : ℝ) ^ k := by
      funext k; dsimp only [g_j]
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr fun h => False.elim (hgt_cut (k + (J_cut + 1)) (by omega) h),
        pow_add]; ring
    rw [heq]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsumm_lhs : Summable (fun j : ℕ => ∑ a ∈ A_set.attach,
      haveI : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a.1 a.2).ne' hm₀.ne') hs.ne'⟩
      let Pa := P a.1 a.2
      let _ := Pa.mΩ
      ‖W_a a.1‖ * ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
        (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_reg j‖) :=
    Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => by positivity) hper_j hsumm_g
  refine (hsumm_lhs.tsum_le_tsum hper_j hsumm_g).trans ?_
  -- Split `∑' j, g_j j` into `j = 0`, `j ∈ Finset.range J_cut` (mid), and geometric tail `(1/4)^j`:
  have hsplit_g : (∑' j : ℕ, g_j j) ≤
      Base * 512 +
      (J_cut : ℝ) * (Base * (C_vdc * (64 / δ + 8) * 512 * |lam| ^ (3 * δ))) +
      Base * (4 * C_m * C_st) := by
    let f0 : ℕ → ℝ := fun j => if j = 0 then Base * 512 else 0
    let f1 : ℕ → ℝ := fun j => if j ∈ Finset.range J_cut then Base * (C_vdc * (64 / δ + 8) * 512 * |lam| ^ (3 * δ)) else 0
    let f2 : ℕ → ℝ := fun j => Base * (2 * C_m * C_st * (1 / 4 : ℝ) ^ j)
    have hpt : ∀ j : ℕ, g_j j ≤ f0 j + f1 j + f2 j := fun j => by
      dsimp only [g_j, f0, f1, f2]
      by_cases h0 : j = 0
      · subst h0; simp only [↓reduceIte]
        have h1 : 0 ≤ (if 0 ∈ Finset.range J_cut then Base * (C_vdc * (64 / δ + 8) * 512 * |lam| ^ (3 * δ)) else 0) := by
          split_ifs
          · exact mul_nonneg hBase_nn (by positivity)
          · exact le_rfl
        have h2 : 0 ≤ Base * (2 * C_m * C_st * (1 / 4 : ℝ) ^ 0) := mul_nonneg hBase_nn (by positivity)
        linarith
      · rw [ite_eq_right_iff.mpr fun h => False.elim (h0 h), ite_eq_right_iff.mpr fun h => False.elim (h0 h), zero_add]
        by_cases hle : (2 : ℝ) ^ (2 * j) ≤ T_cut
        · have hj_mem : j ∈ Finset.range J_cut := Finset.mem_range.mpr (by by_contra hge; push Not at hge; exact hgt_cut j hge hle)
          rw [ite_eq_left_iff.mpr fun h => False.elim (h hle), ite_eq_left_iff.mpr fun h => False.elim (h hj_mem)]
          have h0' : 0 ≤ Base * (2 * C_m * C_st * (1 / 4 : ℝ) ^ j) := mul_nonneg hBase_nn (by positivity)
          linarith
        · rw [ite_eq_right_iff.mpr fun h => False.elim (hle h)]
          have h1 : 0 ≤ (if j ∈ Finset.range J_cut then Base * (C_vdc * (64 / δ + 8) * 512 * |lam| ^ (3 * δ)) else 0) := by
            split_ifs
            · exact mul_nonneg hBase_nn (by positivity)
            · exact le_rfl
          linarith
    have hs0 : Summable f0 := summable_of_ne_finset_zero (s := {0}) fun j hj =>
      ite_eq_right_iff.mpr fun h => False.elim (hj (Finset.mem_singleton.mpr h))
    have hs1 : Summable f1 := summable_of_ne_finset_zero (s := Finset.range J_cut) fun j hj =>
      ite_eq_right_iff.mpr fun h => False.elim (hj h)
    have hs2 : Summable f2 := ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 * C_m * C_st)).mul_left Base
    refine (hsumm_g.tsum_le_tsum hpt ((hs0.add hs1).add hs2)).trans ?_
    rw [(hs0.add hs1).tsum_add hs2, hs0.tsum_add hs1]
    have ht0 : (∑' j, f0 j) = Base * 512 := by
      dsimp only [f0]; rw [tsum_ite_eq]
    have ht1 : (∑' j, f1 j) = (J_cut : ℝ) * (Base * (C_vdc * (64 / δ + 8) * 512 * |lam| ^ (3 * δ))) := by
      dsimp only [f1]
      rw [tsum_eq_sum (s := Finset.range J_cut) (fun j hj => ite_eq_right_iff.mpr fun h => False.elim (hj h))]
      rw [Finset.sum_congr rfl fun j hj => ite_eq_left_iff.mpr fun h => False.elim (h hj),
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have ht2 : (∑' j, f2 j) ≤ Base * (4 * C_m * C_st) := by
      dsimp only [f2]
      rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      have h1 : (1 - (1 / 4 : ℝ))⁻¹ ≤ 2 := by norm_num
      have hnn : 0 ≤ Base * (2 * C_m * C_st) := mul_nonneg hBase_nn (by positivity)
      nlinarith
    linarith
  refine hsplit_g.trans ?_
  have hlam4 : (1 : ℝ) ≤ |lam| ^ (4 * δ) := Real.one_le_rpow hlam1 (by positivity)
  have hmid : (J_cut : ℝ) * (Base * (C_vdc * (64 / δ + 8) * 512 * |lam| ^ (3 * δ))) ≤
      Base * (C_mid * |lam| ^ (4 * δ)) := by
    calc _ ≤ ((20 + 8 / δ) * |lam| ^ δ) * (Base * (C_vdc * (64 / δ + 8) * 512 * |lam| ^ (3 * δ))) :=
          mul_le_mul_of_nonneg_right hJcut_bd (mul_nonneg hBase_nn (by positivity))
      _ = Base * (C_mid * (|lam| ^ δ * |lam| ^ (3 * δ))) := by dsimp only [C_mid]; ring
      _ = Base * (C_mid * |lam| ^ (4 * δ)) := by rw [← Real.rpow_add hlam_pos]; congr 3; ring
  have htot : Base * 512 + (J_cut : ℝ) * (Base * (C_vdc * (64 / δ + 8) * 512 * |lam| ^ (3 * δ))) +
      Base * (4 * C_m * C_st) ≤ Base * ((512 + C_mid + 4 * C_m * C_st) * |lam| ^ (4 * δ)) := by
    have h1 : Base * 512 ≤ Base * (512 * |lam| ^ (4 * δ)) := by nlinarith
    have h3 : Base * (4 * C_m * C_st) ≤ Base * (4 * C_m * C_st * |lam| ^ (4 * δ)) := by
      have : 0 ≤ Base * (4 * C_m * C_st) := mul_nonneg hBase_nn (by positivity)
      nlinarith
    linarith
  refine htot.trans ?_
  calc Base * ((512 + C_mid + 4 * C_m * C_st) * |lam| ^ (4 * δ))
      = (C_lr * (512 + C_mid + 4 * C_m * C_st)) * M_wa * M_ψ * (A_res + 1) * (1 + |Real.log X|) * B_ψ *
          (|lam| ^ (4 * δ) * ((N : ℝ) * ((A_hi * m₀ * s_cusp : ℕ) : ℝ)) ^ (δ / 2)) *
          Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) *
          Real.sqrt ((A_set.card : ℝ) + (h₁ : ℝ) ^ (1 / 2 + δ)) *
          Real.sqrt ((A_set.card : ℝ) * coeffSq (Finset.Icc 1 N) cR) * R_fac := by dsimp only [Base]; ring
    _ ≤ _ := by gcongr

end Bfi47Scs
