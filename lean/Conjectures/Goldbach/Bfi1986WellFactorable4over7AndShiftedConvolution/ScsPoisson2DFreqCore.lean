import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsSmoothBox
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsPoisson2DPrep
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsBesselAnalytic

/-!
Part 2 (`τ₃ * d` shifted convolution at `x^(8/9 + ε)`, `1 ≤ h ≤ x^(2/3)`):
2D Poisson Frequency Reduction, Ramanujan Bound, 81-Piece Refinement, & Non-Stationary IBP (`ScsPoisson2DFreq`).

Exports:
1. `scsSubCenter`, `scsSubW`, `scsSubWLog`, and `scs_subW_log_fourier_uniform`.
2. `scsBoxF`, `scsBoxSubF`, pure-1D `y`/`z` derivative bounds (`scsBoxF_1d_bounds`), and
   `scs_box_ramanujan_sum_le` (`≤ C * x^(8/9 + 4 * δ)`).
3. `scsShellSum`, `scs_nonstat_rat_ibp_decay`, `scsShellSum_nonstat_le`, and
   `scs_box_freq_reduction`: reduces `|scsSmoothBoxErr h p|` to `O(x^(8/9 + 4 * δ))` plus
   `O((log x)^2)` surviving Low-Osc or High-Osc shells!
-/

noncomputable section

namespace Bfi47Scs

open Complex Finset Filter MeasureTheory Set
open scoped FourierTransform BigOperators ContDiff Topology
open Goldbach.Dyadic2k.HighModulus

/-! ### 1. 3-Piece Smooth Refinement `scsSubW (r : Fin 3)` Supported on `[3/4, 4/3]` -/

/-- Dyadic sub-piece centers `5/8, 1, 8/5`. -/
def scsSubCenter (r : Fin 3) : ℝ :=
  match r with
  | ⟨0, _⟩ => 5 / 8
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 8 / 5

theorem scsSubCenter_pos (r : Fin 3) : 0 < scsSubCenter r := by
  fin_cases r <;> unfold scsSubCenter <;> norm_num

theorem scsSubCenter_ge (r : Fin 3) : (5 / 8 : ℝ) ≤ scsSubCenter r := by
  fin_cases r <;> unfold scsSubCenter <;> norm_num

theorem scsSubCenter_le (r : Fin 3) : scsSubCenter r ≤ 8 / 5 := by
  fin_cases r <;> unfold scsSubCenter <;> norm_num

/-- Smooth 3-piece partition of unity on `ℝ`. -/
def scsSubPart (r : Fin 3) (t : ℝ) : ℝ :=
  match r with
  | ⟨0, _⟩ => 1 - Real.smoothTransition (20 * t - 15)
  | ⟨1, _⟩ => Real.smoothTransition (20 * t - 15) - Real.smoothTransition (20 * t - 24)
  | ⟨2, _⟩ => Real.smoothTransition (20 * t - 24)

theorem scsSubPart_contDiff (r : Fin 3) : ContDiff ℝ ∞ (scsSubPart r) := by
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (20 * t - 15)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have h2 : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (20 * t - 24)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  fin_cases r
  · exact contDiff_const.sub h1
  · exact h1.sub h2
  · exact h2

theorem sum_scsSubPart_eq_one (t : ℝ) : (∑ r : Fin 3, scsSubPart r t) = 1 := by
  rw [Fin.sum_univ_three]
  dsimp only [scsSubPart]
  ring

theorem scsSubPart_nonneg (r : Fin 3) (t : ℝ) : 0 ≤ scsSubPart r t := by
  fin_cases r <;> dsimp only [scsSubPart]
  · linarith [Real.smoothTransition.le_one (20 * t - 15)]
  · have h := Real.smoothTransition.monotone (show 20 * t - 24 ≤ 20 * t - 15 by linarith)
    linarith
  · exact Real.smoothTransition.nonneg _

theorem scsSubPart_le_one (r : Fin 3) (t : ℝ) : scsSubPart r t ≤ 1 := by
  fin_cases r <;> dsimp only [scsSubPart]
  · linarith [Real.smoothTransition.nonneg (20 * t - 15)]
  · linarith [Real.smoothTransition.le_one (20 * t - 15), Real.smoothTransition.nonneg (20 * t - 24)]
  · exact Real.smoothTransition.le_one _

/-- Refined dyadic bump supported on `[3/4, 4/3]`. -/
def scsSubW (r : Fin 3) (t : ℝ) : ℝ :=
  scsDyadW0 (scsSubCenter r * t) * scsSubPart r (scsSubCenter r * t)

theorem scsSubW_contDiff (r : Fin 3) : ContDiff ℝ ∞ (scsSubW r) :=
  (scsDyadW0_contDiff.comp (contDiff_const.mul contDiff_id)).mul
    ((scsSubPart_contDiff r).comp (contDiff_const.mul contDiff_id))

theorem scsSubW_nonneg (r : Fin 3) (t : ℝ) : 0 ≤ scsSubW r t :=
  mul_nonneg (scsDyadW0_nonneg _) (scsSubPart_nonneg r _)

theorem scsSubW_le_one (r : Fin 3) (t : ℝ) : scsSubW r t ≤ 1 :=
  calc scsSubW r t ≤ 1 * 1 := mul_le_mul (scsDyadW0_le_one _) (scsSubPart_le_one r _)
        (scsSubPart_nonneg r _) zero_le_one
    _ = 1 := one_mul 1

theorem scsSubW_zero_of_not_mem (r : Fin 3) {t : ℝ} (ht : t ∉ Set.Icc (3 / 4 : ℝ) (4 / 3)) :
    scsSubW r t = 0 := by
  have hhor : t < 3 / 4 ∨ 4 / 3 < t := by
    simp only [Set.mem_Icc, not_and_or, not_le] at ht; exact ht
  unfold scsSubW
  fin_cases r <;> dsimp only [scsSubCenter, scsSubPart]
  · rcases hhor with hlo | hhi
    · rw [scsDyadW0_zero_of_le_half (by linarith), zero_mul]
    · rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self, mul_zero]
  · rcases hhor with hlo | hhi
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith), sub_self, mul_zero]
    · rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith), sub_self, mul_zero]
  · rcases hhor with hlo | hhi
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
    · rw [scsDyadW0_zero_of_two_le (by linarith), zero_mul]

theorem scsSubW_zero_of_dyad_not_mem (r : Fin 3) {t : ℝ}
    (ht : scsSubCenter r * t ∉ Set.Icc (1 / 2 : ℝ) 2) : scsSubW r t = 0 := by
  have hhor : scsSubCenter r * t < 1 / 2 ∨ 2 < scsSubCenter r * t := by
    simp only [Set.mem_Icc, not_and_or, not_le] at ht; exact ht
  unfold scsSubW
  rcases hhor with hlo | hhi
  · rw [scsDyadW0_zero_of_le_half hlo.le, zero_mul]
  · rw [scsDyadW0_zero_of_two_le hhi.le, zero_mul]

theorem sum_scsSubW_eq_dyadW0 {B : ℝ} (hB : 0 < B) (u : ℝ) :
    (∑ r : Fin 3, scsSubW r (u / (scsSubCenter r * B))) = scsDyadW0 (u / B) := by
  have hterm : ∀ r : Fin 3,
      scsSubW r (u / (scsSubCenter r * B)) = scsDyadW0 (u / B) * scsSubPart r (u / B) := fun r => by
    unfold scsSubW
    have hc : scsSubCenter r * (u / (scsSubCenter r * B)) = u / B := by
      have hc0 := (scsSubCenter_pos r).ne'
      field_simp [hc0, hB.ne']
    rw [hc]
  simp_rw [hterm, ← Finset.mul_sum, sum_scsSubPart_eq_one, mul_one]

theorem scsSubW_iteratedDeriv_bound (m : ℕ) :
    ∃ C_m : ℝ, 0 < C_m ∧ ∀ (r : Fin 3) (t : ℝ), |iteratedDeriv m (scsSubW r) t| ≤ C_m := by
  have hsingle : ∀ r : Fin 3, ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, |iteratedDeriv m (scsSubW r) t| ≤ M := fun r => by
    have hcont : Continuous (iteratedDeriv m (scsSubW r)) :=
      (scsSubW_contDiff r).continuous_iteratedDeriv m (WithTop.coe_le_coe.mpr le_top)
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 2)).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M 0 + 1, by positivity, fun t => ?_⟩
    by_cases ht : t ∈ Set.Icc (1 / 2 : ℝ) 2
    · exact (hM t ht).trans (by linarith [le_max_left M 0])
    · have hev : scsSubW r =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        have hhor : t < 1 / 2 ∨ 2 < t := by
          simp only [Set.mem_Icc, not_and_or, not_le] at ht; exact ht
        rcases hhor with hlo | hhi
        · filter_upwards [Iio_mem_nhds (by linarith : t < 3 / 4)] with y hy
          exact scsSubW_zero_of_not_mem r (fun h => not_lt.mpr h.1 hy)
        · filter_upwards [Ioi_mem_nhds (by linarith : 4 / 3 < t)] with y hy
          exact scsSubW_zero_of_not_mem r (fun h => not_lt.mpr h.2 hy)
      rw [hev.iteratedDeriv_eq m]
      have h0 : ∀ (r : ℕ) (x : ℝ), iteratedDeriv r (fun _ : ℝ => (0 : ℝ)) x = 0 := fun r => by
        induction r with
        | zero => intro _; simp
        | succ k ih => intro x; rw [iteratedDeriv_succ, show iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 from funext ih, deriv_const]
      rw [h0 m t, abs_zero]; positivity
  choose M hM_pos hM using hsingle
  refine ⟨∑ r : Fin 3, M r, Finset.sum_pos (fun r _ => hM_pos r) ⟨0, Finset.mem_univ _⟩, fun r t => ?_⟩
  exact (hM r t).trans (Finset.single_le_sum (fun i _ => (hM_pos i).le) (Finset.mem_univ r))

/-- Log-coordinate refined dyadic bump `scsSubWLog r s = scsSubW r (exp s)`. -/
def scsSubWLog (r : Fin 3) (s : ℝ) : ℂ :=
  (scsSubW r (Real.exp s) : ℂ)

theorem scs_subW_log_fourier_uniform (k : ℕ) (hk : 2 ≤ k) :
    ∃ C_k : ℝ, 0 < C_k ∧ ∀ r : Fin 3,
      Integrable (𝓕 (scsSubWLog r)) ∧
      (∀ s : ℝ, scsSubWLog r s =
        ∫ ν : ℝ, Complex.exp (2 * ↑Real.pi * Complex.I * (ν : ℂ) * (s : ℂ)) * 𝓕 (scsSubWLog r) ν) ∧
      (∫ ν : ℝ, ‖𝓕 (scsSubWLog r) ν‖) ≤ C_k ∧
      (∀ Ξ : ℝ, 1 ≤ Ξ → (∫ ν in {ν : ℝ | Ξ < |ν|}, ‖𝓕 (scsSubWLog r) ν‖) ≤ C_k * Ξ ^ (1 - (k : ℝ))) := by
  have hsingle : ∀ r : Fin 3, ∃ C : ℝ, 0 < C ∧
      Integrable (𝓕 (scsSubWLog r)) ∧
      (∀ s : ℝ, scsSubWLog r s =
        ∫ ν : ℝ, Complex.exp (2 * ↑Real.pi * Complex.I * (ν : ℂ) * (s : ℂ)) * 𝓕 (scsSubWLog r) ν) ∧
      (∫ ν : ℝ, ‖𝓕 (scsSubWLog r) ν‖) ≤ C ∧
      (∀ Ξ : ℝ, 1 ≤ Ξ → (∫ ν in {ν : ℝ | Ξ < |ν|}, ‖𝓕 (scsSubWLog r) ν‖) ≤ C * Ξ ^ (1 - (k : ℝ))) := fun r => by
    have hsm_r : ContDiff ℝ ∞ (fun s : ℝ => scsSubW r (Real.exp s)) :=
      (scsSubW_contDiff r).comp Real.contDiff_exp
    have hsm : ContDiff ℝ ∞ (scsSubWLog r) := Complex.ofRealCLM.contDiff.comp hsm_r
    have hsupp : ∀ s ∉ Set.Icc (-1 : ℝ) 1, scsSubWLog r s = 0 := fun s hs => by
      unfold scsSubWLog
      have hhor : s < -1 ∨ 1 < s := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hs; exact hs
      have hnot : Real.exp s ∉ Set.Icc (3 / 4 : ℝ) (4 / 3) := by
        intro hmem
        rcases hhor with hlo | hhi
        · have he1 : Real.exp s < Real.exp (-1) := Real.exp_lt_exp.mpr hlo
          have he2 : Real.exp (-1) < 1 / 2 := by
            rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
            linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num), Real.exp_one_gt_d9]
          linarith [hmem.1]
        · have he1 : Real.exp 1 < Real.exp s := Real.exp_lt_exp.mpr hhi
          have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          linarith [hmem.2]
      rw [scsSubW_zero_of_not_mem r hnot, Complex.ofReal_zero]
    have hbd_m : ∀ m : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, ‖iteratedDeriv m (scsSubWLog r) s‖ ≤ M := fun m => by
      have hcont : Continuous (iteratedDeriv m (scsSubWLog r)) :=
        hsm.continuous_iteratedDeriv m (WithTop.coe_le_coe.mpr le_top)
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn hcont.continuousOn
      refine ⟨max M 0, le_max_right _ _, fun s => ?_⟩
      by_cases hs : s ∈ Set.Icc (-2 : ℝ) 2
      · exact (hM s hs).trans (le_max_left _ _)
      · have hev : scsSubWLog r =ᶠ[𝓝 s] fun _ => (0 : ℂ) := by
          have hhor : s < -2 ∨ 2 < s := by
            simp only [Set.mem_Icc, not_and_or, not_le] at hs; exact hs
          rcases hhor with hlo | hhi
          · filter_upwards [Iio_mem_nhds (by linarith : s < -1)] with y hy
            exact hsupp y (fun h => not_lt.mpr h.1 hy)
          · filter_upwards [Ioi_mem_nhds (by linarith : 1 < s)] with y hy
            exact hsupp y (fun h => not_lt.mpr h.2 hy)
        rw [hev.iteratedDeriv_eq m]
        have h0 : ∀ (q : ℕ) (x : ℝ), iteratedDeriv q (fun _ : ℝ => (0 : ℂ)) x = 0 := fun q => by
          induction q with
          | zero => intro _; simp
          | succ j ih => intro x; rw [iteratedDeriv_succ, show iteratedDeriv j (fun _ : ℝ => (0 : ℂ)) = fun _ => 0 from funext ih, deriv_const]
        rw [h0 m s, norm_zero]; exact le_max_right _ _
    obtain ⟨M₂, hM₂_nn, hM₂⟩ := hbd_m 2
    obtain ⟨Mk, hMk_nn, hMk⟩ := hbd_m k
    have h0 : ∀ s : ℝ, ‖scsSubWLog r s‖ ≤ 1 := fun s => by
      unfold scsSubWLog
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (scsSubW_nonneg r _)]
      exact scsSubW_le_one r _
    obtain ⟨hint, hinv, hL1, htail⟩ := scs_fourier_L1_and_tail (a := (-1 : ℝ)) (b := 1) (by norm_num) hk
      zero_le_one hM₂_nn hMk_nn (hsm.of_le (WithTop.coe_le_coe.mpr le_top)) hsupp h0 hM₂ hMk
    set C : ℝ := 4 * (1 + M₂ / (2 * Real.pi) ^ 2) + 4 * Mk / ((2 * Real.pi) ^ k * ((k : ℝ) - 1)) + 1
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    refine ⟨C, by dsimp only [C]; positivity, hint, hinv, ?_, ?_⟩
    · refine hL1.trans ?_
      have h1 : 2 * (1 - (-1 : ℝ)) * (1 + M₂ / (2 * Real.pi) ^ 2) = 4 * (1 + M₂ / (2 * Real.pi) ^ 2) := by ring
      rw [h1]; dsimp only [C]; linarith [show 0 ≤ 4 * Mk / ((2 * Real.pi) ^ k * ((k : ℝ) - 1)) by positivity]
    · intro Ξ hΞ
      refine (htail Ξ hΞ).trans ?_
      have hΞ_pos : 0 < Ξ := lt_of_lt_of_le zero_lt_one hΞ
      have hpow : Ξ ^ (1 - (k : ℝ)) = (Ξ ^ ((k : ℝ) - 1))⁻¹ := by
        rw [show (1 : ℝ) - (k : ℝ) = -((k : ℝ) - 1) by ring, Real.rpow_neg hΞ_pos.le]
      rw [hpow]
      have hrew : 2 * (1 - (-1 : ℝ)) * Mk / ((2 * Real.pi) ^ k * ((k : ℝ) - 1) * Ξ ^ ((k : ℝ) - 1)) =
          (4 * Mk / ((2 * Real.pi) ^ k * ((k : ℝ) - 1))) * (Ξ ^ ((k : ℝ) - 1))⁻¹ := by
        rw [div_mul_eq_div_div, div_eq_mul_inv]; ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      dsimp only [C]; linarith [show 0 ≤ 4 * (1 + M₂ / (2 * Real.pi) ^ 2) by positivity]
  choose C hC_pos hC using hsingle
  refine ⟨∑ r : Fin 3, C r, Finset.sum_pos (fun r _ => hC_pos r) ⟨0, Finset.mem_univ _⟩, fun r => ?_⟩
  have hle : C r ≤ ∑ i : Fin 3, C i := Finset.single_le_sum (fun i _ => (hC_pos i).le) (Finset.mem_univ r)
  refine ⟨(hC r).1, (hC r).2.1, (hC r).2.2.1.trans hle, fun Ξ hΞ => ?_⟩
  exact ((hC r).2.2.2 Ξ hΞ).trans (mul_le_mul_of_nonneg_right hle (by positivity))

/-! ### 2. `scsBoxF`, `scsBoxSubF`, Pure-1D Derivative Bounds, and Ramanujan Sum Bound -/

/-- Smooth 2D weight inside `scsSmoothBoxErr h p` at fixed `(a, q')`. -/
def scsBoxF (x : ℝ) {h : ℕ} (p : ScsSmoothBoxParams x h) (a q' : ℕ) (y z : ℝ) : ℂ :=
  ((scsDyadW0 (y / p.B) * scsDyadW0 (z / p.C) *
    scsCutP p.P ((a : ℝ) * y * z / p.Z₀) *
    (if p.isSum2 then scsDyadStep (2 * ((p.j * a : ℕ) : ℝ) * y * z / ((q' : ℝ) * Real.sqrt x)) else 1) : ℝ) : ℂ)

/-- Sub-piece refined 2D weight for `(ry, rz : Fin 3)`. -/
def scsBoxSubF (x : ℝ) {h : ℕ} (p : ScsSmoothBoxParams x h) (ry rz : Fin 3) (a q' : ℕ) (y z : ℝ) : ℂ :=
  ((scsSubW ry (y / (scsSubCenter ry * p.B)) * scsSubW rz (z / (scsSubCenter rz * p.C)) *
    scsCutP p.P ((a : ℝ) * y * z / p.Z₀) *
    (if p.isSum2 then scsDyadStep (2 * ((p.j * a : ℕ) : ℝ) * y * z / ((q' : ℝ) * Real.sqrt x)) else 1) : ℝ) : ℂ)

theorem sum_scsBoxSubF_eq (x : ℝ) {h : ℕ} (p : ScsSmoothBoxParams x h) (a q' : ℕ) (y z : ℝ) :
    (∑ ry : Fin 3, ∑ rz : Fin 3, scsBoxSubF x p ry rz a q' y z) = scsBoxF x p a q' y z := by
  have hB : 0 < p.B := lt_of_lt_of_le zero_lt_one (p.hA_ge.trans p.hAB)
  have hC : 0 < p.C := lt_of_lt_of_le zero_lt_one (p.hA_ge.trans (p.hAB.trans p.hBC))
  unfold scsBoxSubF scsBoxF
  simp_rw [← Complex.ofReal_sum]
  congr 1
  set tail : ℝ := scsCutP p.P ((a : ℝ) * y * z / p.Z₀) *
    (if p.isSum2 then scsDyadStep (2 * ((p.j * a : ℕ) : ℝ) * y * z / ((q' : ℝ) * Real.sqrt x)) else 1)
  calc (∑ ry : Fin 3, ∑ rz : Fin 3,
        scsSubW ry (y / (scsSubCenter ry * p.B)) * scsSubW rz (z / (scsSubCenter rz * p.C)) *
          scsCutP p.P ((a : ℝ) * y * z / p.Z₀) *
          (if p.isSum2 then scsDyadStep (2 * ((p.j * a : ℕ) : ℝ) * y * z / ((q' : ℝ) * Real.sqrt x)) else 1))
      = (∑ ry : Fin 3, scsSubW ry (y / (scsSubCenter ry * p.B)) *
          (∑ rz : Fin 3, scsSubW rz (z / (scsSubCenter rz * p.C))) * tail) := by
        refine Finset.sum_congr rfl fun ry _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun rz _ => by dsimp only [tail]; ring
    _ = (∑ ry : Fin 3, scsSubW ry (y / (scsSubCenter ry * p.B))) * scsDyadW0 (z / p.C) * tail := by
        rw [sum_scsSubW_eq_dyadW0 hC z, ← Finset.sum_mul, ← Finset.sum_mul]
    _ = scsDyadW0 (y / p.B) * scsDyadW0 (z / p.C) *
          scsCutP p.P ((a : ℝ) * y * z / p.Z₀) *
          (if p.isSum2 then scsDyadStep (2 * ((p.j * a : ℕ) : ℝ) * y * z / ((q' : ℝ) * Real.sqrt x)) else 1) := by
        rw [sum_scsSubW_eq_dyadW0 hB y]; dsimp only [tail]; ring

theorem scsDyadW0_iteratedDeriv_bound (r : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, |iteratedDeriv r scsDyadW0 t| ≤ M := by
  obtain ⟨M, hM_pos, hM⟩ := smoothTransition_iteratedDeriv_bound r
  refine ⟨2 * 2 ^ r * M + 1, by positivity, fun t => ?_⟩
  unfold scsDyadW0 scsDyadStep
  have h1 : ContDiff ℝ ∞ (fun u : ℝ => Real.smoothTransition (2 * u - 1)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have h2 : ContDiff ℝ ∞ (fun u : ℝ => Real.smoothTransition (u - 1)) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hsub : (fun u : ℝ => Real.smoothTransition (2 * u - 1) - Real.smoothTransition (2 * (u / 2) - 1)) =
      (fun u : ℝ => Real.smoothTransition (2 * u - 1) - Real.smoothTransition (u - 1)) := by
    funext u; congr 2; ring
  rw [hsub]
  have hd : iteratedDeriv r (fun u : ℝ => Real.smoothTransition (2 * u - 1) - Real.smoothTransition (u - 1)) t =
      iteratedDeriv r (fun u : ℝ => Real.smoothTransition (2 * u - 1)) t -
      iteratedDeriv r (fun u : ℝ => Real.smoothTransition (u - 1)) t :=
    iteratedDeriv_sub (h1.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
      (h2.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  rw [hd]
  have ha := iteratedDeriv_comp_affine_smooth r Real.smoothTransition.contDiff 2 (-1) t
  have hb := iteratedDeriv_comp_affine_smooth r Real.smoothTransition.contDiff 1 (-1) t
  have ha' : iteratedDeriv r (fun u : ℝ => Real.smoothTransition (2 * u - 1)) t =
      2 ^ r * iteratedDeriv r Real.smoothTransition (2 * t - 1) := by
    simpa [sub_eq_add_neg] using ha
  have hb' : iteratedDeriv r (fun u : ℝ => Real.smoothTransition (u - 1)) t =
      iteratedDeriv r Real.smoothTransition (t - 1) := by
    simpa [sub_eq_add_neg, one_mul, one_pow] using hb
  rw [ha', hb']
  calc |2 ^ r * iteratedDeriv r Real.smoothTransition (2 * t - 1) - iteratedDeriv r Real.smoothTransition (t - 1)|
      ≤ |2 ^ r * iteratedDeriv r Real.smoothTransition (2 * t - 1)| + |iteratedDeriv r Real.smoothTransition (t - 1)| :=
        abs_sub _ _
    _ = 2 ^ r * |iteratedDeriv r Real.smoothTransition (2 * t - 1)| + |iteratedDeriv r Real.smoothTransition (t - 1)| := by
        rw [abs_mul, abs_of_pos (by positivity)]
    _ ≤ 2 ^ r * M + M := add_le_add (mul_le_mul_of_nonneg_left (hM _) (by positivity)) (hM _)
    _ ≤ 2 * 2 ^ r * M + 1 := by
        have h2r : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
        nlinarith only [h2r, hM_pos]

theorem scsCutP_iteratedDeriv_bound (r : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (P : ℝ), 1 ≤ P → ∀ t : ℝ, |iteratedDeriv r (scsCutP P) t| ≤ M * P ^ r := by
  obtain ⟨M, hM_pos, hM⟩ := smoothTransition_iteratedDeriv_bound r
  refine ⟨M + 1, by positivity, fun P hP t => ?_⟩
  rcases eq_or_ne r 0 with rfl | hr0
  · simp only [iteratedDeriv_zero, pow_zero, mul_one, abs_of_nonneg (scsCutP_nonneg P t)]
    linarith [scsCutP_le_one P t, hM_pos]
  · have heq : scsCutP P = fun u : ℝ => 1 - Real.smoothTransition (P * u + (1 - P)) := by
      funext u; unfold scsCutP; congr 2; ring
    rw [heq]
    have hsm : ContDiff ℝ ∞ (fun u : ℝ => Real.smoothTransition (P * u + (1 - P))) :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
    rw [iteratedDeriv_one_sub_smooth hr0 hsm t, abs_neg,
      iteratedDeriv_comp_affine_smooth r Real.smoothTransition.contDiff P (1 - P) t,
      abs_mul, abs_of_nonneg (pow_nonneg (by linarith) r)]
    calc P ^ r * |iteratedDeriv r Real.smoothTransition (P * t + (1 - P))|
        ≤ P ^ r * M := mul_le_mul_of_nonneg_left (hM _) (pow_nonneg (by linarith) r)
      _ ≤ (M + 1) * P ^ r := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ P) r]

/-- Universal `(2 / B)^r` bound for `scsDyadStep (α * ·)` at ANY `y ≥ B / 2` and ANY `α ≥ 0`! -/
theorem scsDyadStep_scale_iteratedDeriv_bound (r : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {B α y : ℝ}, 0 < B → 0 ≤ α → B / 2 ≤ y →
      |iteratedDeriv r (fun u : ℝ => scsDyadStep (α * u)) y| ≤ M * (2 / B) ^ r := by
  obtain ⟨M, hM_pos, hM⟩ := smoothTransition_iteratedDeriv_bound r
  refine ⟨2 ^ r * M + 1, by positivity, fun {B α y} hB hα hy => ?_⟩
  rcases eq_or_ne r 0 with rfl | hr0
  · simp only [iteratedDeriv_zero, pow_zero, mul_one, abs_of_nonneg (scsDyadStep_nonneg _)]
    linarith [scsDyadStep_le_one (α * y), hM_pos]
  · by_cases hmid : 1 / 2 ≤ α * y ∧ α * y ≤ 1
    · have hα_le : α ≤ 2 / B := by
        have hy_pos : 0 < y := by linarith
        calc α = (α * y) / y := by field_simp [hy_pos.ne']
          _ ≤ 1 / (B / 2) := div_le_div₀ zero_le_one hmid.2 (by positivity) hy
          _ = 2 / B := by ring
      have heq : (fun u : ℝ => scsDyadStep (α * u)) = fun u => Real.smoothTransition ((2 * α) * u + (-1)) := by
        funext u; unfold scsDyadStep; ring_nf
      rw [heq, iteratedDeriv_comp_affine_smooth r Real.smoothTransition.contDiff (2 * α) (-1) y,
        abs_mul, abs_of_nonneg (pow_nonneg (by positivity) r), mul_pow]
      calc 2 ^ r * α ^ r * |iteratedDeriv r Real.smoothTransition (2 * α * y + -1)|
          ≤ 2 ^ r * (2 / B) ^ r * M :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα hα_le r) (by positivity))
              (hM _) (abs_nonneg _) (by positivity)
        _ ≤ (2 ^ r * M + 1) * (2 / B) ^ r := by
            nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 / B by positivity) r]
    · have hhor : α * y < 1 / 2 ∨ 1 < α * y := by
        rcases lt_or_ge (α * y) (1 / 2) with h | h
        · exact Or.inl h
        · exact Or.inr (lt_of_not_ge fun h2 => hmid ⟨h, h2⟩)
      have hconst_zero : ∀ c : ℝ, iteratedDeriv r (fun _ : ℝ => c) y = 0 := fun c => by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
        rw [iteratedDeriv_succ']
        have h0 : deriv (fun _ : ℝ => c) = fun _ => (0 : ℝ) := funext fun _ => deriv_const _ _
        rw [h0]
        have hz : ∀ (k : ℕ) (t : ℝ), iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) t = 0 := fun k => by
          induction k with
          | zero => intro _; simp
          | succ j ih => intro t; rw [iteratedDeriv_succ, show iteratedDeriv j (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 from funext ih, deriv_const]
        exact hz m y
      have hzero : iteratedDeriv r (fun u : ℝ => scsDyadStep (α * u)) y = 0 := by
        have hcont : Continuous (fun u : ℝ => α * u) := continuous_const.mul continuous_id
        rcases hhor with hlo | hhi
        · have hev : (fun u : ℝ => scsDyadStep (α * u)) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
            filter_upwards [hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds hlo)] with u hu
            exact scsDyadStep_zero_of_le_half (Set.mem_Iio.mp hu).le
          rw [hev.iteratedDeriv_eq r]; exact hconst_zero 0
        · have hev : (fun u : ℝ => scsDyadStep (α * u)) =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
            filter_upwards [hcont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hhi)] with u hu
            exact scsDyadStep_one_of_one_le (Set.mem_Ioi.mp hu).le
          rw [hev.iteratedDeriv_eq r]; exact hconst_zero 1
      rw [hzero, abs_zero]; positivity

/-- Helper: Leibniz product bound for `iteratedDeriv n (f * g)` when `|f^(j)| ≤ C₁ L^j`, `|g^(j)| ≤ C₂ L^j`. -/
private theorem abs_iteratedDeriv_mul_scale {f g : ℝ → ℝ} {C₁ C₂ L x : ℝ} {n : ℕ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hC₁ : 0 ≤ C₁) (_hC₂ : 0 ≤ C₂) (hL : 0 ≤ L)
    (hfb : ∀ j ≤ n, |iteratedDeriv j f x| ≤ C₁ * L ^ j)
    (hgb : ∀ j ≤ n, |iteratedDeriv j g x| ≤ C₂ * L ^ j) :
    |iteratedDeriv n (fun u => f u * g u) x| ≤ (2 : ℝ) ^ n * (C₁ * C₂) * L ^ n := by
  have hleib := iteratedDeriv_mul (n := n) (x := x)
    (hf.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    (hg.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  change |iteratedDeriv n (f * g) x| ≤ _
  rw [hleib]
  calc |∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * iteratedDeriv i f x * iteratedDeriv (n - i) g x|
      ≤ ∑ i ∈ Finset.range (n + 1), |(n.choose i : ℝ) * iteratedDeriv i f x * iteratedDeriv (n - i) g x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (C₁ * L ^ i) * (C₂ * L ^ (n - i)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hfb i hi_le) (Nat.cast_nonneg _))
          (hgb (n - i) (Nat.sub_le n i)) (abs_nonneg _) (by positivity)
    _ = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ((C₁ * C₂) * L ^ n) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hpow : L ^ i * L ^ (n - i) = L ^ n := by rw [← pow_add, Nat.add_sub_cancel' hi_le]
        calc (n.choose i : ℝ) * (C₁ * L ^ i) * (C₂ * L ^ (n - i))
            = (n.choose i : ℝ) * ((C₁ * C₂) * (L ^ i * L ^ (n - i))) := by ring
          _ = (n.choose i : ℝ) * ((C₁ * C₂) * L ^ n) := by rw [hpow]
    _ = (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) * ((C₁ * C₂) * L ^ n) := by rw [← Finset.sum_mul]
    _ = (2 : ℝ) ^ n * (C₁ * C₂) * L ^ n := by
        have hbin : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = (2 : ℝ) ^ n := by
          exact_mod_cast Nat.sum_range_choose n
        rw [hbin]; ring

set_option maxHeartbeats 800000 in
/-- Pure-1D `y` and `z` derivative bounds for `scsBoxF x p a q'` with effective scale `P_eff`
(`P_eff = 1` on interior boxes `A*B*C ≤ Z₀/16`, `P_eff = P` on boundary boxes)! -/
theorem scsBoxF_1d_bounds (m : ℕ) :
    ∃ C_m : ℝ, 1 ≤ C_m ∧
      ∀ {x : ℝ} {h : ℕ} (p : ScsSmoothBoxParams x h) {a q' : ℕ},
        2 ^ 18 ≤ x → 1 ≤ a → (a : ℝ) ≤ 2 * p.A → 1 ≤ q' →
        let P_eff : ℝ := if p.A * p.B * p.C ≤ p.Z₀ / 16 then 1 else p.P
        let Λy : ℝ := C_m * P_eff / p.B
        let Λz : ℝ := C_m * P_eff / p.C
        ContDiff ℝ ∞ (Function.uncurry (scsBoxF x p a q')) ∧
        (∀ y z, (y ∉ Set.Icc (p.B / 2) (2 * p.B) ∨ z ∉ Set.Icc (p.C / 2) (2 * p.C)) → scsBoxF x p a q' y z = 0) ∧
        (∀ y z, ‖scsBoxF x p a q' y z‖ ≤ 1) ∧
        (∀ y z, ‖iteratedDeriv m (fun u => scsBoxF x p a q' u z) y‖ ≤ Λy ^ m) ∧
        (∀ y z, ‖iteratedDeriv m (fun v => scsBoxF x p a q' y v) z‖ ≤ Λz ^ m) := by
  choose Mw hMw_pos hMw using scsDyadW0_iteratedDeriv_bound
  choose Mc hMc_pos hMc using scsCutP_iteratedDeriv_bound
  choose Ms hMs_pos hMs using scsDyadStep_scale_iteratedDeriv_bound
  set M_all : ℝ := (∑ j ∈ Finset.range (m + 1), (Mw j + Mc j + Ms j)) + 2
  have hMall_ge1 : 1 ≤ M_all := by
    have hnn : 0 ≤ ∑ j ∈ Finset.range (m + 1), (Mw j + Mc j + Ms j) :=
      Finset.sum_nonneg fun j _ => by have := hMw_pos j; have := hMc_pos j; have := hMs_pos j; positivity
    dsimp only [M_all]; linarith
  set C_m : ℝ := 256 * (2 : ℝ) ^ (2 * m) * M_all ^ 3
  have hCm_ge1 : 1 ≤ C_m := by
    dsimp only [C_m]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * m) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ M_all ^ 3 := one_le_pow₀ hMall_ge1
    nlinarith only [h1, h2]
  refine ⟨C_m, hCm_ge1, fun {x h} p {a q'} hx ha ha_le hq' => ?_⟩
  intro P_eff Λy Λz
  have hx_pos : 0 < x := by linarith
  have hA_pos : 0 < p.A := lt_of_lt_of_le zero_lt_one p.hA_ge
  have hB_pos : 0 < p.B := lt_of_lt_of_le hA_pos p.hAB
  have hC_pos : 0 < p.C := lt_of_lt_of_le hB_pos p.hBC
  have hgj_pos : (0 : ℝ) < ((p.g * p.j : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos p.hg_pos p.hj_pos
  have hZ₀_pos : 0 < p.Z₀ := div_pos hx_pos hgj_pos
  have hP_ge4 : 4 ≤ p.P := by
    show (4 : ℝ) ≤ x ^ ((1 : ℝ) / 9)
    have h1 : (4 : ℝ) = ((2 : ℝ) ^ (18 : ℕ)) ^ ((1 : ℝ) / 9) := by
      rw [← Real.rpow_natCast (2 : ℝ) 18, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [h1]
    exact Real.rpow_le_rpow (by positivity) hx (by norm_num)
  have hP_ge1 : 1 ≤ p.P := by linarith
  have hPeff_ge1 : 1 ≤ P_eff := by
    dsimp only [P_eff]; split_ifs <;> linarith
  have hsm : ContDiff ℝ ∞ (Function.uncurry (scsBoxF x p a q')) := by
    have hreal : ContDiff ℝ ∞ (fun yz : ℝ × ℝ =>
        scsDyadW0 (yz.1 / p.B) * scsDyadW0 (yz.2 / p.C) *
          scsCutP p.P ((a : ℝ) * yz.1 * yz.2 / p.Z₀) *
          (if p.isSum2 then scsDyadStep (2 * ((p.j * a : ℕ) : ℝ) * yz.1 * yz.2 / ((q' : ℝ) * Real.sqrt x)) else 1)) := by
      have h1 : ContDiff ℝ ∞ (fun yz : ℝ × ℝ => scsDyadW0 (yz.1 / p.B)) :=
        scsDyadW0_contDiff.comp (contDiff_fst.div_const p.B)
      have h2 : ContDiff ℝ ∞ (fun yz : ℝ × ℝ => scsDyadW0 (yz.2 / p.C)) :=
        scsDyadW0_contDiff.comp (contDiff_snd.div_const p.C)
      have h3 : ContDiff ℝ ∞ (fun yz : ℝ × ℝ => scsCutP p.P ((a : ℝ) * yz.1 * yz.2 / p.Z₀)) :=
        (scsCutP_contDiff p.P).comp (((contDiff_const.mul contDiff_fst).mul contDiff_snd).div_const p.Z₀)
      have h4 : ContDiff ℝ ∞ (fun yz : ℝ × ℝ =>
          if p.isSum2 then scsDyadStep (2 * ((p.j * a : ℕ) : ℝ) * yz.1 * yz.2 / ((q' : ℝ) * Real.sqrt x)) else 1) := by
        cases p.isSum2
        · simpa using contDiff_const
        · simp only [↓reduceIte]
          exact scsDyadStep_contDiff.comp
            (((contDiff_const.mul contDiff_fst).mul contDiff_snd).div_const ((q' : ℝ) * Real.sqrt x))
      exact ((h1.mul h2).mul h3).mul h4
    exact Complex.ofRealCLM.contDiff.comp hreal
  have hsupp : ∀ y z, (y ∉ Set.Icc (p.B / 2) (2 * p.B) ∨ z ∉ Set.Icc (p.C / 2) (2 * p.C)) →
      scsBoxF x p a q' y z = 0 := fun y z h => by
    unfold scsBoxF
    rcases h with hy | hz
    · have hhor : y < p.B / 2 ∨ 2 * p.B < y := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hy; exact hy
      have h0 : scsDyadW0 (y / p.B) = 0 := by
        rcases hhor with hlo | hhi
        · exact scsDyadW0_zero_of_le_half ((div_le_iff₀ hB_pos).mpr (by linarith))
        · exact scsDyadW0_zero_of_two_le ((le_div_iff₀ hB_pos).mpr (by linarith))
      rw [h0, zero_mul, zero_mul, zero_mul, Complex.ofReal_zero]
    · have hhor : z < p.C / 2 ∨ 2 * p.C < z := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hz; exact hz
      have h0 : scsDyadW0 (z / p.C) = 0 := by
        rcases hhor with hlo | hhi
        · exact scsDyadW0_zero_of_le_half ((div_le_iff₀ hC_pos).mpr (by linarith))
        · exact scsDyadW0_zero_of_two_le ((le_div_iff₀ hC_pos).mpr (by linarith))
      rw [h0, mul_zero, zero_mul, zero_mul, Complex.ofReal_zero]
  have hb0 : ∀ y z, ‖scsBoxF x p a q' y z‖ ≤ 1 := fun y z => by
    unfold scsBoxF
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h4_nn : 0 ≤ (if p.isSum2 then scsDyadStep (2 * ((p.j * a : ℕ) : ℝ) * y * z / ((q' : ℝ) * Real.sqrt x)) else 1) := by
      split_ifs; exact scsDyadStep_nonneg _; exact zero_le_one
    have h4_le : (if p.isSum2 then scsDyadStep (2 * ((p.j * a : ℕ) : ℝ) * y * z / ((q' : ℝ) * Real.sqrt x)) else 1) ≤ 1 := by
      split_ifs; exact scsDyadStep_le_one _; exact le_rfl
    have hnn : 0 ≤ scsDyadW0 (y / p.B) * scsDyadW0 (z / p.C) * scsCutP p.P ((a : ℝ) * y * z / p.Z₀) *
        (if p.isSum2 then scsDyadStep (2 * ((p.j * a : ℕ) : ℝ) * y * z / ((q' : ℝ) * Real.sqrt x)) else 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (scsDyadW0_nonneg _) (scsDyadW0_nonneg _)) (scsCutP_nonneg _ _)) h4_nn
    rw [abs_of_nonneg hnn]
    calc _ ≤ 1 * 1 * 1 * 1 :=
          mul_le_mul (mul_le_mul (mul_le_mul (scsDyadW0_le_one _) (scsDyadW0_le_one _) (scsDyadW0_nonneg _) zero_le_one)
            (scsCutP_le_one _ _) (scsCutP_nonneg _ _) (by norm_num)) h4_le h4_nn (by norm_num)
      _ = 1 := by ring
  -- Shared 1D real-valued triple-product derivative bound!
  have h1d_core : ∀ (hm0 : m ≠ 0) {B_v C_v : ℝ}, 0 < B_v → 0 < C_v →
      p.A * B_v * C_v ≤ 16 * p.Z₀ →
      (p.A * p.B * p.C ≤ p.Z₀ / 16 → p.A * B_v * C_v ≤ p.Z₀ / 16) →
      ∀ (y z : ℝ),
        |iteratedDeriv m (fun u : ℝ =>
          scsDyadW0 (u / B_v) * scsDyadW0 (z / C_v) *
            scsCutP p.P ((a : ℝ) * u * z / p.Z₀) *
            (if p.isSum2 then scsDyadStep (2 * ((p.j * a : ℕ) : ℝ) * u * z / ((q' : ℝ) * Real.sqrt x)) else 1)) y| ≤
          (C_m * P_eff / B_v) ^ m := fun hm0 {B_v C_v} hBv hCv hABvCv hint_eq y z => by
    let g_fn : ℝ → ℝ := fun u =>
      scsDyadW0 (u / B_v) * scsDyadW0 (z / C_v) *
        scsCutP p.P ((a : ℝ) * u * z / p.Z₀) *
        (if p.isSum2 then scsDyadStep (2 * ((p.j * a : ℕ) : ℝ) * u * z / ((q' : ℝ) * Real.sqrt x)) else 1)
    by_cases hyz : y ∈ Set.Icc (B_v / 2) (2 * B_v) ∧ z ∈ Set.Icc (C_v / 2) (2 * C_v)
    · -- Inside `[B_v/2, 2 B_v] × [C_v/2, 2 C_v]`: bound all 3 factors with `L := 64 * P_eff / B_v`!
      set L : ℝ := 64 * P_eff / B_v
      have hL_pos : 0 < L := by dsimp only [L]; positivity
      let f1 : ℝ → ℝ := fun u => scsDyadW0 (u / B_v) * scsDyadW0 (z / C_v)
      let f2 : ℝ → ℝ := fun u => scsCutP p.P ((a : ℝ) * u * z / p.Z₀)
      let f3 : ℝ → ℝ := fun u =>
        if p.isSum2 then scsDyadStep (2 * ((p.j * a : ℕ) : ℝ) * u * z / ((q' : ℝ) * Real.sqrt x)) else 1
      have hf1_sm : ContDiff ℝ ∞ f1 := (scsDyadW0_contDiff.comp (contDiff_id.div_const B_v)).mul contDiff_const
      have hf2_sm : ContDiff ℝ ∞ f2 := (scsCutP_contDiff p.P).comp (((contDiff_const.mul contDiff_id).mul contDiff_const).div_const p.Z₀)
      have hf3_sm : ContDiff ℝ ∞ f3 := by
        dsimp only [f3]; cases p.isSum2
        · simpa using contDiff_const
        · simp only [↓reduceIte]
          exact scsDyadStep_contDiff.comp (((contDiff_const.mul contDiff_id).mul contDiff_const).div_const _)
      have hMj_le : ∀ j ≤ m, Mw j ≤ M_all ∧ Mc j ≤ M_all ∧ Ms j ≤ M_all := fun j hj => by
        have hmem : j ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
        have hle := Finset.single_le_sum (f := fun i => Mw i + Mc i + Ms i)
          (fun i _ => by have := hMw_pos i; have := hMc_pos i; have := hMs_pos i; positivity) hmem
        have := hMw_pos j; have := hMc_pos j; have := hMs_pos j
        dsimp only [M_all]; exact ⟨by linarith, by linarith, by linarith⟩
      have hf1_bd : ∀ j ≤ m, |iteratedDeriv j f1 y| ≤ M_all * L ^ j := fun j hj => by
        have hrew : f1 = fun u => scsDyadW0 (z / C_v) * scsDyadW0 ((1 / B_v) * u + 0) := by
          funext u; dsimp only [f1]; rw [add_zero, mul_comm (scsDyadW0 (z / C_v))]; congr 2; ring
        rw [hrew, iteratedDeriv_const_mul_field, iteratedDeriv_comp_affine_smooth j scsDyadW0_contDiff (1 / B_v) 0 y,
          abs_mul, abs_mul, abs_of_nonneg (scsDyadW0_nonneg _), abs_of_nonneg (pow_nonneg (by positivity) j)]
        have hinv_le : 1 / B_v ≤ L := by
          dsimp only [L]; rw [div_le_div_iff₀ hBv hBv]; nlinarith only [hPeff_ge1, hBv]
        calc scsDyadW0 (z / C_v) * ((1 / B_v) ^ j * |iteratedDeriv j scsDyadW0 (1 / B_v * y + 0)|)
            ≤ 1 * (L ^ j * Mw j) :=
              mul_le_mul (scsDyadW0_le_one _)
                (mul_le_mul (pow_le_pow_left₀ (by positivity) hinv_le j) (hMw j _) (abs_nonneg _) (pow_nonneg hL_pos.le j))
                (by positivity) zero_le_one
          _ ≤ M_all * L ^ j := by nlinarith [(hMj_le j hj).1, pow_nonneg hL_pos.le j]
      have hf2_bd : ∀ j ≤ m, |iteratedDeriv j f2 y| ≤ M_all * L ^ j := fun j hj => by
        by_cases hint : p.A * p.B * p.C ≤ p.Z₀ / 16
        · have hint_v := hint_eq hint
          have hev : f2 =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
            filter_upwards [Iio_mem_nhds (by linarith [hyz.1.2] : y < 21 / 10 * B_v)] with u hu
            dsimp only [f2]
            apply scsCutP_one_of_le (by linarith)
            have hauz : (a : ℝ) * u * z ≤ 3 / 4 * p.Z₀ := by
              have hz_nn : 0 ≤ z := by linarith [hyz.2.1, hCv]
              have hu_le : u ≤ 21 / 10 * B_v := (Set.mem_Iio.mp hu).le
              by_cases hu0 : 0 ≤ u
              · calc (a : ℝ) * u * z ≤ (2 * p.A) * (21 / 10 * B_v) * (2 * C_v) := by
                      gcongr; exact hyz.2.2
                  _ = (42 / 5) * (p.A * B_v * C_v) := by ring
                  _ ≤ (42 / 5) * (p.Z₀ / 16) := by gcongr
                  _ ≤ 3 / 4 * p.Z₀ := by linarith
              · have hle0 : (a : ℝ) * u * z ≤ 0 :=
                  mul_nonpos_of_nonpos_of_nonneg
                    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_ge hu0)) hz_nn
                linarith
            have hinvP : 1 / p.P ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hP_ge4
            calc (a : ℝ) * u * z / p.Z₀ ≤ (3 / 4 * p.Z₀) / p.Z₀ := div_le_div_of_nonneg_right hauz hZ₀_pos.le
              _ = 3 / 4 := by field_simp [hZ₀_pos.ne']
              _ ≤ 1 - 1 / p.P := by linarith
          rw [hev.iteratedDeriv_eq j]
          rcases eq_or_ne j 0 with rfl | hj0
          · simp only [iteratedDeriv_zero, abs_one, pow_zero, mul_one]; exact hMall_ge1
          · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
            rw [iteratedDeriv_succ']
            have h0 : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => (0 : ℝ) := funext fun _ => deriv_const _ _
            rw [h0]
            have hz : ∀ (r : ℕ) (t : ℝ), iteratedDeriv r (fun _ : ℝ => (0 : ℝ)) t = 0 := fun r => by
              induction r with
              | zero => intro _; simp
              | succ r' ih => intro t; rw [iteratedDeriv_succ, show iteratedDeriv r' (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 from funext ih, deriv_const]
            rw [hz k y, abs_zero]; positivity
        · have hPeff_eq : P_eff = p.P := ite_eq_right hint
          set c₂ : ℝ := (a : ℝ) * z / p.Z₀
          have hz_nn : 0 ≤ z := by linarith [hyz.2.1, hCv]
          have hc₂_nn : 0 ≤ c₂ := div_nonneg (mul_nonneg (Nat.cast_nonneg _) hz_nn) hZ₀_pos.le
          have hc₂_le : c₂ ≤ 64 / B_v := by
            dsimp only [c₂]
            have h1 : (a : ℝ) * z * B_v ≤ 64 * p.Z₀ := by
              calc (a : ℝ) * z * B_v ≤ (2 * p.A) * (2 * C_v) * B_v := by
                    have hz_nn : 0 ≤ z := by linarith [hyz.2.1, hCv]
                    gcongr; exact hyz.2.2
                _ = 4 * (p.A * B_v * C_v) := by ring
                _ ≤ 4 * (16 * p.Z₀) := by gcongr
                _ = 64 * p.Z₀ := by ring
            rw [div_le_div_iff₀ hZ₀_pos hBv]; linarith
          have hrew : f2 = fun u => scsCutP p.P (c₂ * u + 0) := by
            funext u; dsimp only [f2, c₂]; rw [add_zero]; congr 1; ring
          rw [hrew, iteratedDeriv_comp_affine_smooth j (scsCutP_contDiff p.P) c₂ 0 y,
            abs_mul, abs_of_nonneg (pow_nonneg hc₂_nn j)]
          calc c₂ ^ j * |iteratedDeriv j (scsCutP p.P) (c₂ * y + 0)|
              ≤ (64 / B_v) ^ j * (Mc j * p.P ^ j) :=
                mul_le_mul (pow_le_pow_left₀ hc₂_nn hc₂_le j) (hMc j p.P hP_ge1 _) (abs_nonneg _) (by positivity)
            _ = Mc j * (64 * P_eff / B_v) ^ j := by
                rw [hPeff_eq, mul_left_comm, ← mul_pow]; congr 2; ring
            _ ≤ M_all * L ^ j := by
                dsimp only [L]; exact mul_le_mul_of_nonneg_right (hMj_le j hj).2.1 (pow_nonneg hL_pos.le j)
      have hf3_bd : ∀ j ≤ m, |iteratedDeriv j f3 y| ≤ M_all * L ^ j := fun j hj => by
        dsimp only [f3]
        cases p.isSum2
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rcases eq_or_ne j 0 with rfl | hj0
          · simp only [iteratedDeriv_zero, abs_one, pow_zero, mul_one]; exact hMall_ge1
          · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
            rw [iteratedDeriv_succ']
            have h0 : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => (0 : ℝ) := funext fun _ => deriv_const _ _
            rw [h0]
            have hz : ∀ (r : ℕ) (t : ℝ), iteratedDeriv r (fun _ : ℝ => (0 : ℝ)) t = 0 := fun r => by
              induction r with
              | zero => intro _; simp
              | succ r' ih => intro t; rw [iteratedDeriv_succ, show iteratedDeriv r' (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 from funext ih, deriv_const]
            rw [hz k y, abs_zero]; positivity
        · simp only [↓reduceIte]
          set α : ℝ := 2 * ((p.j * a : ℕ) : ℝ) * z / ((q' : ℝ) * Real.sqrt x)
          have hz_nn : 0 ≤ z := by linarith [hyz.2.1, hCv]
          have hα_nn : 0 ≤ α := div_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hz_nn)
            (mul_pos (by exact_mod_cast hq') (Real.sqrt_pos.mpr hx_pos)).le
          have hrew : (fun u : ℝ => scsDyadStep (2 * ((p.j * a : ℕ) : ℝ) * u * z / ((q' : ℝ) * Real.sqrt x))) =
              fun u => scsDyadStep (α * u) := by
            funext u; dsimp only [α]; congr 1; ring
          rw [hrew]
          have h2_le : 2 / B_v ≤ L := by
            dsimp only [L]; rw [div_le_div_iff₀ hBv hBv]; nlinarith only [hPeff_ge1, hBv]
          calc |iteratedDeriv j (fun u => scsDyadStep (α * u)) y|
              ≤ Ms j * (2 / B_v) ^ j := hMs j hBv hα_nn hyz.1.1
            _ ≤ M_all * L ^ j := mul_le_mul (hMj_le j hj).2.2 (pow_le_pow_left₀ (by positivity) h2_le j)
                (by positivity) (by linarith)
      have hf12_bd : ∀ j ≤ m, |iteratedDeriv j (fun u => f1 u * f2 u) y| ≤ (2 : ℝ) ^ j * (M_all * M_all) * L ^ j :=
        fun j hj => abs_iteratedDeriv_mul_scale hf1_sm hf2_sm (by linarith) (by linarith) hL_pos.le
          (fun i hi => hf1_bd i (hi.trans hj)) (fun i hi => hf2_bd i (hi.trans hj))
      have htot := abs_iteratedDeriv_mul_scale (hf1_sm.mul hf2_sm) hf3_sm
        (show 0 ≤ (2 : ℝ) ^ m * (M_all * M_all) by positivity) (by linarith) hL_pos.le
        (fun j hj => (hf12_bd j hj).trans (by
          have h2le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hj
          gcongr))
        hf3_bd
      have hgeq : g_fn = fun u => (f1 u * f2 u) * f3 u := rfl
      change |iteratedDeriv m g_fn y| ≤ _
      rw [hgeq]
      refine htot.trans ?_
      have h1 : (2 : ℝ) ^ m * ((2 : ℝ) ^ m * (M_all * M_all) * M_all) * L ^ m =
          ((2 : ℝ) ^ (2 * m) * M_all ^ 3 * 64 ^ m) * (P_eff / B_v) ^ m := by
        dsimp only [L]; rw [mul_div_assoc, mul_pow, show (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ m by rw [two_mul, pow_add]]; ring
      have h2 : (2 : ℝ) ^ (2 * m) * M_all ^ 3 * 64 ^ m ≤ C_m ^ m := by
        have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        have h64 : (64 : ℝ) ≤ C_m := by
          dsimp only [C_m]
          have h1' : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * m) := one_le_pow₀ (by norm_num)
          have h2' : (1 : ℝ) ≤ M_all ^ 3 := one_le_pow₀ hMall_ge1
          nlinarith only [h1', h2']
        have hbase : (2 : ℝ) ^ (2 * m) * M_all ^ 3 * 64 ≤ C_m := by
          dsimp only [C_m]; nlinarith only [show 0 ≤ (2 : ℝ) ^ (2 * m) * M_all ^ 3 by positivity]
        calc (2 : ℝ) ^ (2 * m) * M_all ^ 3 * 64 ^ m
            = ((2 : ℝ) ^ (2 * m) * M_all ^ 3 * 64) * 64 ^ (m - 1) := by
              rw [mul_assoc ((2 : ℝ) ^ (2 * m) * M_all ^ 3), ← pow_succ', Nat.sub_add_cancel hm1]
          _ ≤ C_m * C_m ^ (m - 1) := mul_le_mul hbase (pow_le_pow_left₀ (by norm_num) h64 _) (by positivity) (by linarith)
          _ = C_m ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm1]
      rw [h1, show C_m * P_eff / B_v = C_m * (P_eff / B_v) by ring, mul_pow]
      exact mul_le_mul_of_nonneg_right h2 (pow_nonneg (by positivity) m)
    · -- Outside `[B_v/2, 2 B_v] × [C_v/2, 2 C_v]`: `g_fn` vanishes identically in a neighborhood (or at `m = 0`, `g_fn y = 0`)!
      have hhor : y < B_v / 2 ∨ 2 * B_v < y ∨ z < C_v / 2 ∨ 2 * C_v < z := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hyz
        rcases hyz with (h | h) | (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      have hev : g_fn =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        rcases hhor with hylo | hyhi | hzlo | hzhi
        · filter_upwards [Iio_mem_nhds hylo] with u hu
          dsimp only [g_fn]
          rw [scsDyadW0_zero_of_le_half ((div_le_iff₀ hBv).mpr (by linarith [Set.mem_Iio.mp hu])),
            zero_mul, zero_mul, zero_mul]
        · filter_upwards [Ioi_mem_nhds hyhi] with u hu
          dsimp only [g_fn]
          rw [scsDyadW0_zero_of_two_le ((le_div_iff₀ hBv).mpr (by linarith [Set.mem_Ioi.mp hu])),
            zero_mul, zero_mul, zero_mul]
        · refine Eventually.of_forall fun u => ?_
          dsimp only [g_fn]
          rw [scsDyadW0_zero_of_le_half ((div_le_iff₀ hCv).mpr (by linarith)), mul_zero, zero_mul, zero_mul]
        · refine Eventually.of_forall fun u => ?_
          dsimp only [g_fn]
          rw [scsDyadW0_zero_of_two_le ((le_div_iff₀ hCv).mpr (by linarith)), mul_zero, zero_mul, zero_mul]
      change |iteratedDeriv m g_fn y| ≤ _
      rw [hev.iteratedDeriv_eq m]
      have hz : ∀ (r : ℕ) (t : ℝ), iteratedDeriv r (fun _ : ℝ => (0 : ℝ)) t = 0 := fun r => by
        induction r with
        | zero => intro _; simp
        | succ r' ih => intro t; rw [iteratedDeriv_succ, show iteratedDeriv r' (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 from funext ih, deriv_const]
      rw [hz m y, abs_zero]; positivity
  -- Wait: notice `h1d_core` above had `m = 0` inside `by_cases` — let's cleanly separate `m = 0` before calling `h1d_core`!
  refine ⟨hsm, hsupp, hb0, ?_, ?_⟩
  · intro y z
    rcases eq_or_ne m 0 with rfl | hm0
    · simpa [iteratedDeriv_zero] using hb0 y z
    · have hreal_sm : ContDiff ℝ ∞ (fun u : ℝ =>
          scsDyadW0 (u / p.B) * scsDyadW0 (z / p.C) *
            scsCutP p.P ((a : ℝ) * u * z / p.Z₀) *
            (if p.isSum2 then scsDyadStep (2 * ((p.j * a : ℕ) : ℝ) * u * z / ((q' : ℝ) * Real.sqrt x)) else 1)) := by
        have h1 : ContDiff ℝ ∞ (fun u : ℝ => scsDyadW0 (u / p.B)) := scsDyadW0_contDiff.comp (contDiff_id.div_const p.B)
        have h3 : ContDiff ℝ ∞ (fun u : ℝ => scsCutP p.P ((a : ℝ) * u * z / p.Z₀)) :=
          (scsCutP_contDiff p.P).comp (((contDiff_const.mul contDiff_id).mul contDiff_const).div_const p.Z₀)
        have h4 : ContDiff ℝ ∞ (fun u : ℝ =>
            if p.isSum2 then scsDyadStep (2 * ((p.j * a : ℕ) : ℝ) * u * z / ((q' : ℝ) * Real.sqrt x)) else 1) := by
          cases p.isSum2
          · simpa using contDiff_const
          · simp only [↓reduceIte]
            exact scsDyadStep_contDiff.comp (((contDiff_const.mul contDiff_id).mul contDiff_const).div_const _)
        exact ((h1.mul contDiff_const).mul h3).mul h4
      have heq_c : (fun u : ℝ => scsBoxF x p a q' u z) = fun u =>
          ((scsDyadW0 (u / p.B) * scsDyadW0 (z / p.C) *
            scsCutP p.P ((a : ℝ) * u * z / p.Z₀) *
            (if p.isSum2 then scsDyadStep (2 * ((p.j * a : ℕ) : ℝ) * u * z / ((q' : ℝ) * Real.sqrt x)) else 1) : ℝ) : ℂ) := rfl
      rw [heq_c, iteratedDeriv_ofReal_smooth m hreal_sm y, Complex.norm_real, Real.norm_eq_abs]
      exact h1d_core hm0 hB_pos hC_pos p.hABC_hi (fun h => h) y z
  · intro y z
    rcases eq_or_ne m 0 with rfl | hm0
    · simpa [iteratedDeriv_zero] using hb0 y z
    · have hreal_sm : ContDiff ℝ ∞ (fun v : ℝ =>
          scsDyadW0 (v / p.C) * scsDyadW0 (y / p.B) *
            scsCutP p.P ((a : ℝ) * v * y / p.Z₀) *
            (if p.isSum2 then scsDyadStep (2 * ((p.j * a : ℕ) : ℝ) * v * y / ((q' : ℝ) * Real.sqrt x)) else 1)) := by
        have h1 : ContDiff ℝ ∞ (fun v : ℝ => scsDyadW0 (v / p.C)) := scsDyadW0_contDiff.comp (contDiff_id.div_const p.C)
        have h3 : ContDiff ℝ ∞ (fun v : ℝ => scsCutP p.P ((a : ℝ) * v * y / p.Z₀)) :=
          (scsCutP_contDiff p.P).comp (((contDiff_const.mul contDiff_id).mul contDiff_const).div_const p.Z₀)
        have h4 : ContDiff ℝ ∞ (fun v : ℝ =>
            if p.isSum2 then scsDyadStep (2 * ((p.j * a : ℕ) : ℝ) * v * y / ((q' : ℝ) * Real.sqrt x)) else 1) := by
          cases p.isSum2
          · simpa using contDiff_const
          · simp only [↓reduceIte]
            exact scsDyadStep_contDiff.comp (((contDiff_const.mul contDiff_id).mul contDiff_const).div_const _)
        exact ((h1.mul contDiff_const).mul h3).mul h4
      have heq_c : (fun v : ℝ => scsBoxF x p a q' y v) = fun v =>
          ((scsDyadW0 (v / p.C) * scsDyadW0 (y / p.B) *
            scsCutP p.P ((a : ℝ) * v * y / p.Z₀) *
            (if p.isSum2 then scsDyadStep (2 * ((p.j * a : ℕ) : ℝ) * v * y / ((q' : ℝ) * Real.sqrt x)) else 1) : ℝ) : ℂ) := by
        funext v; unfold scsBoxF; congr 1
        have h1 : (a : ℝ) * y * v / p.Z₀ = (a : ℝ) * v * y / p.Z₀ := by ring
        have h2 : 2 * ((p.j * a : ℕ) : ℝ) * y * v / ((q' : ℝ) * Real.sqrt x) =
            2 * ((p.j * a : ℕ) : ℝ) * v * y / ((q' : ℝ) * Real.sqrt x) := by ring
        rw [h1, h2]; ring
      rw [heq_c, iteratedDeriv_ofReal_smooth m hreal_sm z, Complex.norm_real, Real.norm_eq_abs]
      exact h1d_core hm0 hC_pos hB_pos
        (by rw [show p.A * p.C * p.B = p.A * p.B * p.C by ring]; exact p.hABC_hi)
        (fun h => by rw [show p.A * p.C * p.B = p.A * p.B * p.C by ring]; exact h) z y

/-- Elementary 4-term bound for the Ramanujan error: `A * (P + B / Q₀) * (P + C / Q₀) ≤ 4096 * x^(8/9)`. -/
theorem scs_ramanujan_geom_le {x : ℝ} {h : ℕ} (p : ScsSmoothBoxParams x h) (hx : 2 ^ 18 ≤ x) :
    p.A * (p.P + p.B / p.Q₀) * (p.P + p.C / p.Q₀) ≤ 10000 * x ^ ((8 : ℝ) / 9) := by
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hA_pos : 0 < p.A := lt_of_lt_of_le zero_lt_one p.hA_ge
  have hB_pos : 0 < p.B := lt_of_lt_of_le hA_pos p.hAB
  have hC_pos : 0 < p.C := lt_of_lt_of_le hB_pos p.hBC
  have hQ₀_pos : 0 < p.Q₀ := lt_of_lt_of_le zero_lt_one p.hQ₀_ge
  have hgj_ge1 : (1 : ℝ) ≤ ((p.g * p.j : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos p.hg_pos p.hj_pos
  have hABC_x : p.A * p.B * p.C ≤ 16 * x :=
    p.hABC_hi.trans (mul_le_mul_of_nonneg_left (div_le_self hx_pos.le hgj_ge1) (by norm_num))
  have hA3 : p.A ^ 3 ≤ 16 * x := by
    calc p.A ^ 3 = p.A * p.A * p.A := by ring
      _ ≤ p.A * p.B * p.C := by gcongr; exact p.hAB; exact p.hAB.trans p.hBC
      _ ≤ 16 * x := hABC_x
  have hA_le : p.A ≤ 4 * x ^ ((1 : ℝ) / 3) := by
    have h1 : p.A ≤ (16 * x) ^ ((1 : ℝ) / 3) := by
      have hpow : p.A = (p.A ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast p.A 3, ← Real.rpow_mul hA_pos.le]; norm_num
      rw [hpow]; exact Real.rpow_le_rpow (by positivity) hA3 (by norm_num)
    refine h1.trans ?_
    rw [Real.mul_rpow (by norm_num) hx_pos.le]
    have h16 : (16 : ℝ) ^ ((1 : ℝ) / 3) ≤ 4 := by
      rw [show (4 : ℝ) = (64 : ℝ) ^ ((1 : ℝ) / 3) by
        rw [show (64 : ℝ) = (4 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (4 : ℝ) 3,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num]
      exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    exact mul_le_mul_of_nonneg_right h16 (by positivity)
  have hAB_le : p.A * p.B ≤ 16 * x ^ ((2 : ℝ) / 3) := by
    have h3 : (p.A * p.B) ^ 3 ≤ (16 * x) ^ 2 := by
      have hAB_C : p.A * p.B ≤ p.C ^ 2 := by
        have h1 : p.A ≤ p.C := p.hAB.trans p.hBC
        nlinarith [p.hBC, hA_pos, hB_pos, hC_pos]
      calc (p.A * p.B) ^ 3 = (p.A * p.B) ^ 2 * (p.A * p.B) := by ring
        _ ≤ (p.A * p.B) ^ 2 * p.C ^ 2 := mul_le_mul_of_nonneg_left hAB_C (by positivity)
        _ = (p.A * p.B * p.C) ^ 2 := by ring
        _ ≤ (16 * x) ^ 2 := pow_le_pow_left₀ (by positivity) hABC_x 2
    have h1 : p.A * p.B ≤ ((16 * x) ^ (2 : ℕ)) ^ ((1 : ℝ) / 3) := by
      have hpow : p.A * p.B = ((p.A * p.B) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast (p.A * p.B) 3, ← Real.rpow_mul (by positivity)]; norm_num
      rw [hpow]; exact Real.rpow_le_rpow (by positivity) h3 (by norm_num)
    refine h1.trans ?_
    rw [← Real.rpow_natCast (16 * x) 2, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 2 / 3 by norm_num, Real.mul_rpow (by norm_num) hx_pos.le]
    have h16 : (16 : ℝ) ^ ((2 : ℝ) / 3) ≤ 16 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16) (by norm_num : (2 : ℝ) / 3 ≤ 1)).trans_eq (Real.rpow_one _)
    exact mul_le_mul_of_nonneg_right h16 (by positivity)
  have hinvQ₀ : 1 / p.Q₀ ≤ 16 * x ^ (-(2 : ℝ) / 9) := by
    have h1 : 1 / p.Q₀ ≤ p.A * p.B / x ^ ((8 : ℝ) / 9) := by
      rw [div_le_div_iff₀ hQ₀_pos (by positivity), one_mul]
      exact p.hABQ_lo.le
    calc 1 / p.Q₀ ≤ (16 * x ^ ((2 : ℝ) / 3)) / x ^ ((8 : ℝ) / 9) :=
          h1.trans (div_le_div_of_nonneg_right hAB_le (by positivity))
      _ = 16 * (x ^ ((2 : ℝ) / 3) / x ^ ((8 : ℝ) / 9)) := by ring
      _ = 16 * x ^ (-(2 : ℝ) / 9) := by rw [← Real.rpow_sub hx_pos]; norm_num
  have ht1 : p.A * p.P ^ 2 ≤ 4 * x ^ ((8 : ℝ) / 9) := by
    show p.A * (x ^ ((1 : ℝ) / 9)) ^ 2 ≤ 4 * x ^ ((8 : ℝ) / 9)
    calc p.A * (x ^ ((1 : ℝ) / 9)) ^ 2
        ≤ (4 * x ^ ((1 : ℝ) / 3)) * x ^ ((2 : ℝ) / 9) := by
          rw [← Real.rpow_natCast (x ^ ((1 : ℝ) / 9)) 2, ← Real.rpow_mul hx_pos.le]
          have : ((1 : ℝ) / 9) * ((2 : ℕ) : ℝ) = 2 / 9 := by norm_num
          rw [this]; exact mul_le_mul_of_nonneg_right hA_le (by positivity)
      _ = 4 * x ^ ((5 : ℝ) / 9) := by rw [mul_assoc, ← Real.rpow_add hx_pos]; norm_num
      _ ≤ 4 * x ^ ((8 : ℝ) / 9) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) (by norm_num)
  have ht2 : p.A * p.P * (p.B / p.Q₀) ≤ 256 * x ^ ((8 : ℝ) / 9) := by
    calc p.A * p.P * (p.B / p.Q₀) = (p.A * p.B) * x ^ ((1 : ℝ) / 9) * (1 / p.Q₀) := by
          change p.A * x ^ ((1 : ℝ) / 9) * (p.B / p.Q₀) = _; ring
      _ ≤ (16 * x ^ ((2 : ℝ) / 3)) * x ^ ((1 : ℝ) / 9) * (16 * x ^ (-(2 : ℝ) / 9)) := by gcongr
      _ = 256 * x ^ ((5 : ℝ) / 9) := by
          rw [show (16 * x ^ ((2 : ℝ) / 3)) * x ^ ((1 : ℝ) / 9) * (16 * x ^ (-(2 : ℝ) / 9)) =
            256 * ((x ^ ((2 : ℝ) / 3) * x ^ ((1 : ℝ) / 9)) * x ^ (-(2 : ℝ) / 9)) by ring,
            ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
      _ ≤ 256 * x ^ ((8 : ℝ) / 9) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) (by norm_num)
  have ht3 : p.A * p.P * (p.C / p.Q₀) ≤ 256 * x ^ ((8 : ℝ) / 9) := by
    have hAC : p.A * p.C ≤ p.A * p.B * p.C := by
      have hB1 : 1 ≤ p.B := p.hA_ge.trans p.hAB
      calc p.A * p.C = p.A * 1 * p.C := by ring
        _ ≤ p.A * p.B * p.C := by gcongr
    calc p.A * p.P * (p.C / p.Q₀) = (p.A * p.C) * x ^ ((1 : ℝ) / 9) * (1 / p.Q₀) := by
          change p.A * x ^ ((1 : ℝ) / 9) * (p.C / p.Q₀) = _; ring
      _ ≤ (16 * x) * x ^ ((1 : ℝ) / 9) * (16 * x ^ (-(2 : ℝ) / 9)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hAC.trans hABC_x) (by positivity)) hinvQ₀ (by positivity) (by positivity)
      _ = 256 * x ^ ((8 : ℝ) / 9) := by
          rw [show (16 * x) * x ^ ((1 : ℝ) / 9) * (16 * x ^ (-(2 : ℝ) / 9)) =
            256 * ((x ^ (1 : ℝ) * x ^ ((1 : ℝ) / 9)) * x ^ (-(2 : ℝ) / 9)) by rw [Real.rpow_one]; ring,
            ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
  have ht4 : p.A * (p.B / p.Q₀) * (p.C / p.Q₀) ≤ 4096 * x ^ ((8 : ℝ) / 9) := by
    calc p.A * (p.B / p.Q₀) * (p.C / p.Q₀) = (p.A * p.B * p.C) * (1 / p.Q₀) ^ 2 := by ring
      _ ≤ (16 * x) * (16 * x ^ (-(2 : ℝ) / 9)) ^ 2 :=
          mul_le_mul hABC_x (pow_le_pow_left₀ (by positivity) hinvQ₀ 2) (by positivity) (by positivity)
      _ = 4096 * x ^ ((5 : ℝ) / 9) := by
          rw [mul_pow, ← Real.rpow_natCast (x ^ (-(2 : ℝ) / 9)) 2, ← Real.rpow_mul hx_pos.le,
            show (16 * x) * (16 ^ 2 * x ^ (-(2 : ℝ) / 9 * ((2 : ℕ) : ℝ))) =
              4096 * (x ^ (1 : ℝ) * x ^ (-(2 : ℝ) / 9 * ((2 : ℕ) : ℝ))) by rw [Real.rpow_one]; ring,
            ← Real.rpow_add hx_pos]; norm_num
      _ ≤ 4096 * x ^ ((8 : ℝ) / 9) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) (by norm_num)
  have hexp : p.A * (p.P + p.B / p.Q₀) * (p.P + p.C / p.Q₀) =
      p.A * p.P ^ 2 + p.A * p.P * (p.B / p.Q₀) + p.A * p.P * (p.C / p.Q₀) + p.A * (p.B / p.Q₀) * (p.C / p.Q₀) := by ring
  have hx89_nn : 0 ≤ x ^ ((8 : ℝ) / 9) := by positivity
  rw [hexp]; linarith only [ht1, ht2, ht3, ht4, hx89_nn]

/-- Elementary telescoping harmonic sum bound `∑_{n ∈ Icc 1 N} (1 / n) ≤ 1 + Real.log (max 1 N)`. -/
theorem scs_harmonic_le_one_add_log (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) ≤ 1 + Real.log (max 1 (N : ℝ)) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hmax_k : max (1 : ℝ) (k : ℝ) = (k : ℝ) := max_eq_right (by exact_mod_cast hk1)
      have hmax_k1 : max (1 : ℝ) ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) :=
        max_eq_right (by exact_mod_cast Nat.le_add_left 1 k)
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
        rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
        have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = - (1 / ((k + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hk1_pos.ne']; ring
        linarith
      rw [hmax_k] at ih
      rw [hmax_k1]
      linarith

/-- Elementary log-to-power bound `1 + Real.log x ≤ (1 / δ + 1) * x ^ δ` for `1 ≤ x`, `0 < δ`. -/
theorem scs_one_add_log_le_rpow {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) :
    1 + Real.log x ≤ (1 / δ + 1) * x ^ δ := by
  have hx_pos : 0 < x := by linarith
  have h1 : δ * Real.log x ≤ x ^ δ := by
    have ha := Real.add_one_le_exp (δ * Real.log x)
    have he : Real.exp (δ * Real.log x) = x ^ δ := by
      rw [Real.rpow_def_of_pos hx_pos, mul_comm]
    linarith
  have hlog : Real.log x ≤ (1 / δ) * x ^ δ := by
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / δ by positivity)
    have hc : (1 / δ) * (δ * Real.log x) = Real.log x := by field_simp [hδ.ne']
    linarith
  have hge1 : 1 ≤ x ^ δ := Real.one_le_rpow hx hδ.le
  linarith [show (1 / δ + 1) * x ^ δ = (1 / δ) * x ^ δ + x ^ δ by ring]

set_option maxHeartbeats 1200000 in
/-- Complete bound on the Ramanujan term summed over `(q', a)` after `scs_poisson2d_exact`. -/
theorem scs_box_ramanujan_sum_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_ram : ℝ, 0 < C_ram ∧
      ∀ {x : ℝ} {h : ℕ} (p : ScsSmoothBoxParams x h), 2 ^ 18 ≤ x →
        ‖∑ q' ∈ (Finset.Icc 1 ⌊2 * p.Q₀⌋₊).filter (fun q' => q'.Coprime p.h₁ ∧ q'.Coprime p.j),
          ((p.Wq ((q' : ℝ) / p.Q₀) : ℝ) : ℂ) *
          ∑ a ∈ (Finset.Icc 1 ⌊2 * p.A⌋₊).filter (fun a => a.Coprime q'),
            ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
            if hq' : 0 < q' then
              have : NeZero q' := ⟨hq'.ne'⟩
              ((q' : ℂ) ^ 2)⁻¹ * ∑' kl : ℤ × ℤ,
                if kl.1 ≠ 0 ∧ kl.2 ≠ 0 then
                  scsFhat2D (scsBoxF x p a q') ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ)) *
                    (kloostermanSum q' (kl.1 : ZMod q') 0 * kloostermanSum q' (kl.2 : ZMod q') 0 /
                      (Nat.totient q' : ℂ))
                else 0
            else 0‖ ≤ C_ram * x ^ ((8 : ℝ) / 9 + 4 * δ) := by
  obtain ⟨C₆, hC₆_ge1, hF6⟩ := scsBoxF_1d_bounds 6
  obtain ⟨C_d, hCd_pos, hCd⟩ := card_divisors_le_rpow hδ
  obtain ⟨C_φ, hCφ_pos, hCφ⟩ := div_totient_le_rpow hδ
  refine ⟨10 ^ 12 * (1 / δ + 1) * C₆ ^ 2 * C_d ^ 2 * C_φ, by positivity, fun {x h} p hx => ?_⟩
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hA_pos : 0 < p.A := lt_of_lt_of_le zero_lt_one p.hA_ge
  have hB_ge1 : 1 ≤ p.B := p.hA_ge.trans p.hAB
  have hC_ge1 : 1 ≤ p.C := hB_ge1.trans p.hBC
  have hQ₀_pos : 0 < p.Q₀ := lt_of_lt_of_le zero_lt_one p.hQ₀_ge
  have hQ₀_x : 2 * p.Q₀ ≤ x := by
    have h1 : p.Q₀ ≤ 8 * Real.sqrt x :=
      (le_mul_of_one_le_left hQ₀_pos.le (by exact_mod_cast p.hg_pos)).trans p.hQ₀_le
    have hsq : 16 * Real.sqrt x ≤ x := by
      have : (16 : ℝ) ≤ Real.sqrt x := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16)]
        exact Real.sqrt_le_sqrt (by linarith)
      nlinarith [Real.mul_self_sqrt hx_pos.le]
    linarith
  have hP_ge1 : 1 ≤ p.P := Real.one_le_rpow hx1 (by norm_num)
  have hWq_le1 : ∀ t : ℝ, 0 ≤ p.Wq t ∧ p.Wq t ≤ 1 := fun t => by
    unfold ScsSmoothBoxParams.Wq
    exact ⟨mul_nonneg (scsDyadW0_nonneg _) (scsHypW_nonneg _),
      (mul_le_mul (scsDyadW0_le_one _) (scsHypW_le_one _) (scsHypW_nonneg _) zero_le_one).trans_eq (one_mul 1)⟩
  refine (norm_sum_le _ _).trans ?_
  calc (∑ q' ∈ (Finset.Icc 1 ⌊2 * p.Q₀⌋₊).filter (fun q' => q'.Coprime p.h₁ ∧ q'.Coprime p.j),
        ‖((p.Wq ((q' : ℝ) / p.Q₀) : ℝ) : ℂ) * _‖)
      ≤ ∑ q' ∈ (Finset.Icc 1 ⌊2 * p.Q₀⌋₊).filter (fun q' => q'.Coprime p.h₁ ∧ q'.Coprime p.j),
          (if p.Q₀ / 2 ≤ (q' : ℝ) then
            (2 * p.A) * (18432 * (q'.divisors.card : ℝ) ^ 2 * (4 * C₆ ^ 2) *
              (p.P + p.B / p.Q₀) * (p.P + p.C / p.Q₀) / (Nat.totient q' : ℝ))
          else 0) := by
        refine Finset.sum_le_sum fun q' hq' => ?_
        have hq'1 : 1 ≤ q' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).1
        have hq'_pos : 0 < q' := hq'1
        by_cases hqlo : p.Q₀ / 2 ≤ (q' : ℝ)
        · rw [ite_eq_left hqlo, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (hWq_le1 _).1]
          refine (mul_le_of_le_one_left (norm_nonneg _) (hWq_le1 _).2).trans ?_
          refine (norm_sum_le _ _).trans ?_
          have hcardA : (((Finset.Icc 1 ⌊2 * p.A⌋₊).filter (fun a => a.Coprime q')).card : ℝ) ≤ 2 * p.A := by
            calc (((Finset.Icc 1 ⌊2 * p.A⌋₊).filter (fun a => a.Coprime q')).card : ℝ)
                ≤ ((Finset.Icc 1 ⌊2 * p.A⌋₊).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
              _ = (⌊2 * p.A⌋₊ : ℝ) := by rw [Nat.card_Icc, show ⌊2 * p.A⌋₊ + 1 - 1 = ⌊2 * p.A⌋₊ by omega]
              _ ≤ 2 * p.A := Nat.floor_le (by positivity)
          have hterm_a : ∀ a ∈ (Finset.Icc 1 ⌊2 * p.A⌋₊).filter (fun a => a.Coprime q'),
              ‖((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
                (if hq' : 0 < q' then
                  have : NeZero q' := ⟨hq'.ne'⟩
                  ((q' : ℂ) ^ 2)⁻¹ * ∑' kl : ℤ × ℤ,
                    if kl.1 ≠ 0 ∧ kl.2 ≠ 0 then
                      scsFhat2D (scsBoxF x p a q') ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ)) *
                        (kloostermanSum q' (kl.1 : ZMod q') 0 * kloostermanSum q' (kl.2 : ZMod q') 0 /
                          (Nat.totient q' : ℂ))
                    else 0
                else 0)‖ ≤
              18432 * (q'.divisors.card : ℝ) ^ 2 * (4 * C₆ ^ 2) *
                (p.P + p.B / p.Q₀) * (p.P + p.C / p.Q₀) / (Nat.totient q' : ℝ) := fun a ha => by
            have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
            have ha_le : (a : ℝ) ≤ 2 * p.A :=
              (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2).trans (Nat.floor_le (by positivity))
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (scsDyadW0_nonneg _),
              dite_eq_left hq'_pos]
            refine (mul_le_of_le_one_left (norm_nonneg _) (scsDyadW0_le_one _)).trans ?_
            have : NeZero q' := ⟨hq'_pos.ne'⟩
            obtain ⟨hsm, hsupp, hb0, hby, hbz⟩ := hF6 p hx ha1 ha_le hq'1
            set P_eff : ℝ := if p.A * p.B * p.C ≤ p.Z₀ / 16 then 1 else p.P
            have hPeff_le : P_eff ≤ p.P := by dsimp only [P_eff]; split_ifs <;> linarith
            have hPeff_pos : 0 < P_eff := by dsimp only [P_eff]; split_ifs <;> linarith
            have hram := scs_poisson2d_ramanujan_single_le (q' := q')
              hB_ge1 hC_ge1 (by positivity : 0 < C₆ * P_eff / p.B) (by positivity : 0 < C₆ * P_eff / p.C)
              zero_le_one hsm.continuous hsupp
              (fun z => (hsm.comp (contDiff_id.prodMk contDiff_const)).of_le (WithTop.coe_le_coe.mpr le_top))
              (fun y => (hsm.comp (contDiff_const.prodMk contDiff_id)).of_le (WithTop.coe_le_coe.mpr le_top))
              hb0 (fun y z => by simpa only [one_mul] using hby y z)
              (fun y z => by simpa only [one_mul] using hbz y z)
            refine hram.trans ?_
            have hphi_pos : (0 : ℝ) < (Nat.totient q' : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq'_pos
            have hq'_posR : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'_pos
            have h1 : p.B * (C₆ * P_eff / p.B + 1 / (q' : ℝ)) ≤ 2 * C₆ * (p.P + p.B / p.Q₀) := by
              have hinv : 1 / (q' : ℝ) ≤ 2 / p.Q₀ := by
                rw [div_le_div_iff₀ hq'_posR hQ₀_pos]; linarith
              calc p.B * (C₆ * P_eff / p.B + 1 / (q' : ℝ)) = C₆ * P_eff + p.B * (1 / (q' : ℝ)) := by
                    field_simp [(by linarith : p.B ≠ 0)]
                _ ≤ C₆ * p.P + p.B * (2 / p.Q₀) := by gcongr
                _ = C₆ * p.P + 2 * (p.B / p.Q₀) := by ring
                _ ≤ 2 * C₆ * (p.P + p.B / p.Q₀) := by
                    have h1' : 0 ≤ p.B / p.Q₀ := by positivity
                    have h2' : 0 ≤ p.P := by positivity
                    nlinarith only [hC₆_ge1, h1', h2']
            have h2 : p.C * (C₆ * P_eff / p.C + 1 / (q' : ℝ)) ≤ 2 * C₆ * (p.P + p.C / p.Q₀) := by
              have hinv : 1 / (q' : ℝ) ≤ 2 / p.Q₀ := by
                rw [div_le_div_iff₀ hq'_posR hQ₀_pos]; linarith
              calc p.C * (C₆ * P_eff / p.C + 1 / (q' : ℝ)) = C₆ * P_eff + p.C * (1 / (q' : ℝ)) := by
                    field_simp [(by linarith : p.C ≠ 0)]
                _ ≤ C₆ * p.P + p.C * (2 / p.Q₀) := by gcongr
                _ = C₆ * p.P + 2 * (p.C / p.Q₀) := by ring
                _ ≤ 2 * C₆ * (p.P + p.C / p.Q₀) := by
                    have h1' : 0 ≤ p.C / p.Q₀ := by positivity
                    have h2' : 0 ≤ p.P := by positivity
                    nlinarith only [hC₆_ge1, h1', h2']
            refine div_le_div_of_nonneg_right ?_ hphi_pos.le
            calc 18432 * (q'.divisors.card : ℝ) ^ 2 * p.B * p.C * 1 *
                    (C₆ * P_eff / p.B + 1 / (q' : ℝ)) * (C₆ * P_eff / p.C + 1 / (q' : ℝ))
                = 18432 * (q'.divisors.card : ℝ) ^ 2 *
                    (p.B * (C₆ * P_eff / p.B + 1 / (q' : ℝ))) * (p.C * (C₆ * P_eff / p.C + 1 / (q' : ℝ))) := by ring
              _ ≤ 18432 * (q'.divisors.card : ℝ) ^ 2 *
                    (2 * C₆ * (p.P + p.B / p.Q₀)) * (2 * C₆ * (p.P + p.C / p.Q₀)) := by gcongr
              _ = 18432 * (q'.divisors.card : ℝ) ^ 2 * (4 * C₆ ^ 2) *
                    (p.P + p.B / p.Q₀) * (p.P + p.C / p.Q₀) := by ring
          set M_q : ℝ := 18432 * (q'.divisors.card : ℝ) ^ 2 * (4 * C₆ ^ 2) *
              (p.P + p.B / p.Q₀) * (p.P + p.C / p.Q₀) / (Nat.totient q' : ℝ)
          calc (∑ a ∈ (Finset.Icc 1 ⌊2 * p.A⌋₊).filter (fun a => a.Coprime q'),
                  ‖((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
                    if hq' : 0 < q' then
                      have : NeZero q' := ⟨hq'.ne'⟩
                      ((q' : ℂ) ^ 2)⁻¹ * ∑' kl : ℤ × ℤ,
                        if kl.1 ≠ 0 ∧ kl.2 ≠ 0 then
                          scsFhat2D (scsBoxF x p a q') ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ)) *
                            (kloostermanSum q' (kl.1 : ZMod q') 0 * kloostermanSum q' (kl.2 : ZMod q') 0 /
                              (Nat.totient q' : ℂ))
                        else 0
                    else 0‖)
              ≤ ∑ _a ∈ (Finset.Icc 1 ⌊2 * p.A⌋₊).filter (fun a => a.Coprime q'), M_q :=
                Finset.sum_le_sum hterm_a
            _ = (((Finset.Icc 1 ⌊2 * p.A⌋₊).filter (fun a => a.Coprime q')).card : ℝ) * M_q := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (2 * p.A) * M_q := mul_le_mul_of_nonneg_right hcardA (by dsimp only [M_q]; positivity)
        · rw [ite_eq_right hqlo]
          have hWq0 : p.Wq ((q' : ℝ) / p.Q₀) = 0 := by
            unfold ScsSmoothBoxParams.Wq
            rw [scsDyadW0_zero_of_le_half ((div_le_iff₀ hQ₀_pos).mpr (by linarith)), zero_mul]
          rw [hWq0, Complex.ofReal_zero, zero_mul, norm_zero]
    _ ≤ (2 * 18432 * 4 * C₆ ^ 2 * (p.A * (p.P + p.B / p.Q₀) * (p.P + p.C / p.Q₀))) *
          ∑ q' ∈ Finset.Icc 1 ⌊2 * p.Q₀⌋₊, (q'.divisors.card : ℝ) ^ 2 / (Nat.totient q' : ℝ) := by
        have hpull : ∀ q' : ℕ,
            (if p.Q₀ / 2 ≤ (q' : ℝ) then
              (2 * p.A) * (18432 * (q'.divisors.card : ℝ) ^ 2 * (4 * C₆ ^ 2) *
                (p.P + p.B / p.Q₀) * (p.P + p.C / p.Q₀) / (Nat.totient q' : ℝ))
            else 0) ≤
            (2 * 18432 * 4 * C₆ ^ 2 * (p.A * (p.P + p.B / p.Q₀) * (p.P + p.C / p.Q₀))) *
              ((q'.divisors.card : ℝ) ^ 2 / (Nat.totient q' : ℝ)) := fun q' => by
          split_ifs
          · exact le_of_eq (by ring)
          · positivity
        calc _ ≤ ∑ q' ∈ (Finset.Icc 1 ⌊2 * p.Q₀⌋₊).filter (fun q' => q'.Coprime p.h₁ ∧ q'.Coprime p.j),
              ((2 * 18432 * 4 * C₆ ^ 2 * (p.A * (p.P + p.B / p.Q₀) * (p.P + p.C / p.Q₀))) *
                ((q'.divisors.card : ℝ) ^ 2 / (Nat.totient q' : ℝ))) :=
              Finset.sum_le_sum fun q' _ => hpull q'
          _ ≤ ∑ q' ∈ Finset.Icc 1 ⌊2 * p.Q₀⌋₊, _ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
          _ = _ := by rw [← Finset.mul_sum]
    _ ≤ (2 * 18432 * 4 * C₆ ^ 2 * (10000 * x ^ ((8 : ℝ) / 9))) *
          ((1 / δ + 1) * C_d ^ 2 * C_φ * x ^ (4 * δ)) := by
        have hgeom := scs_ramanujan_geom_le p hx
        have hsum_q : (∑ q' ∈ Finset.Icc 1 ⌊2 * p.Q₀⌋₊, (q'.divisors.card : ℝ) ^ 2 / (Nat.totient q' : ℝ)) ≤
            (1 / δ + 1) * C_d ^ 2 * C_φ * x ^ (4 * δ) := by
          have hterm : ∀ q' ∈ Finset.Icc 1 ⌊2 * p.Q₀⌋₊,
              (q'.divisors.card : ℝ) ^ 2 / (Nat.totient q' : ℝ) ≤
                C_d ^ 2 * C_φ * x ^ (3 * δ) * (1 / (q' : ℝ)) := fun q' hq' => by
            have hq'1 : 1 ≤ q' := (Finset.mem_Icc.mp hq').1
            have hq'_posR : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'1
            have hq'_x : (q' : ℝ) ≤ x :=
              ((Nat.cast_le.mpr (Finset.mem_Icc.mp hq').2).trans (Nat.floor_le (by positivity))).trans hQ₀_x
            have hd := hCd q' hq'1
            have hφ := hCφ q' hq'1
            calc (q'.divisors.card : ℝ) ^ 2 / (Nat.totient q' : ℝ)
                = (q'.divisors.card : ℝ) ^ 2 * ((q' : ℝ) / (Nat.totient q' : ℝ)) * (1 / (q' : ℝ)) := by
                  field_simp [hq'_posR.ne']
              _ ≤ (C_d * (q' : ℝ) ^ δ) ^ 2 * (C_φ * (q' : ℝ) ^ δ) * (1 / (q' : ℝ)) := by gcongr
              _ = C_d ^ 2 * C_φ * ((q' : ℝ) ^ δ * (q' : ℝ) ^ δ * (q' : ℝ) ^ δ) * (1 / (q' : ℝ)) := by ring
              _ = C_d ^ 2 * C_φ * (q' : ℝ) ^ (3 * δ) * (1 / (q' : ℝ)) := by
                  rw [← Real.rpow_add hq'_posR, ← Real.rpow_add hq'_posR]; congr 3; ring
              _ ≤ C_d ^ 2 * C_φ * x ^ (3 * δ) * (1 / (q' : ℝ)) := by gcongr
          have hharm : (∑ q' ∈ Finset.Icc 1 ⌊2 * p.Q₀⌋₊, (1 : ℝ) / (q' : ℝ)) ≤ (1 / δ + 1) * x ^ δ := by
            have h1 := scs_harmonic_le_one_add_log ⌊2 * p.Q₀⌋₊
            have hmax_le : max (1 : ℝ) (⌊2 * p.Q₀⌋₊ : ℝ) ≤ x :=
              max_le hx1 ((Nat.floor_le (by positivity)).trans hQ₀_x)
            have h2 : 1 + Real.log (max 1 (⌊2 * p.Q₀⌋₊ : ℝ)) ≤ 1 + Real.log x := by
              linarith [Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax_le]
            exact (h1.trans h2).trans (scs_one_add_log_le_rpow hx1 hδ)
          calc (∑ q' ∈ Finset.Icc 1 ⌊2 * p.Q₀⌋₊, _)
              ≤ ∑ q' ∈ Finset.Icc 1 ⌊2 * p.Q₀⌋₊, (C_d ^ 2 * C_φ * x ^ (3 * δ) * (1 / (q' : ℝ))) :=
                Finset.sum_le_sum hterm
            _ = C_d ^ 2 * C_φ * x ^ (3 * δ) * ∑ q' ∈ Finset.Icc 1 ⌊2 * p.Q₀⌋₊, (1 : ℝ) / (q' : ℝ) := by
                rw [← Finset.mul_sum]
            _ ≤ C_d ^ 2 * C_φ * x ^ (3 * δ) * ((1 / δ + 1) * x ^ δ) := mul_le_mul_of_nonneg_left hharm (by positivity)
            _ = (1 / δ + 1) * C_d ^ 2 * C_φ * x ^ (4 * δ) := by
                rw [show C_d ^ 2 * C_φ * x ^ (3 * δ) * ((1 / δ + 1) * x ^ δ) =
                  (1 / δ + 1) * C_d ^ 2 * C_φ * (x ^ (3 * δ) * x ^ δ) by ring, ← Real.rpow_add hx_pos]; congr 2; ring
        exact mul_le_mul (mul_le_mul_of_nonneg_left hgeom (by positivity)) hsum_q
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ ≤ 10 ^ 12 * (1 / δ + 1) * C₆ ^ 2 * C_d ^ 2 * C_φ * x ^ ((8 : ℝ) / 9 + 4 * δ) := by
        rw [show (2 * 18432 * 4 * C₆ ^ 2 * (10000 * x ^ ((8 : ℝ) / 9))) * ((1 / δ + 1) * C_d ^ 2 * C_φ * x ^ (4 * δ)) =
          (2 * 18432 * 4 * 10000) * (1 / δ + 1) * C₆ ^ 2 * C_d ^ 2 * C_φ * (x ^ ((8 : ℝ) / 9) * x ^ (4 * δ)) by ring,
          ← Real.rpow_add hx_pos]
        gcongr; norm_num

end Bfi47Scs
