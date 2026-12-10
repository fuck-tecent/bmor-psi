import Conjectures.Goldbach.KcTargetThm12Existence.RoughWindowDefs
import Conjectures.Goldbach.KcTargetThm12Existence.InteriorBoxBridge
import Conjectures.Goldbach.KcTargetThm12Existence.Section17Enhanced

open Filter
open scoped Topology

namespace KcSieveInterior

open KcThm26.MinRed

private theorem eventually_mark_lower (B ν : ℝ) (hν : 0 < ν) :
    ∀ᶠ N : ℕ in atTop, B * Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) ^ ν := by
  have h := (isLittleO_log_rpow_atTop hν).const_mul_left B
  have h' := h.bound (show (0 : ℝ) < 1 by norm_num)
  have hL : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hL.eventually h', hL.eventually_ge_atTop (1 : ℝ)] with N h₁ h₂
  exact (le_abs_self _).trans (by
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h₂) ν)] using h₁)

private theorem eventually_mark_upper {θ ν : ℝ} (hθν : ν < θ) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, K * Real.log (N : ℝ) ^ ν ≤ Real.log (N : ℝ) ^ θ := by
  have hL : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hPow := (tendsto_rpow_atTop (show 0 < θ - ν by linarith)).comp hL
  filter_upwards [hL.eventually_gt_atTop (0 : ℝ), hPow.eventually_ge_atTop K] with N hn hK
  calc
    _ ≤ Real.log (N : ℝ) ^ (θ - ν) * Real.log (N : ℝ) ^ ν :=
      mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hn.le ν)
    _ = _ := by rw [← Real.rpow_add hn]; congr 1; ring

private theorem mark_succ_seven (ε : ℝ) (N i : ℕ) (hi : 1 ≤ i) :
    7 * KcSieveInterior.lam ε N i = KcSieveInterior.lam ε N (i + 1) := by
  unfold KcSieveInterior.lam
  have h1 : ((i + 1 - 1 : ℕ) : ℝ) = ((i - 1 : ℕ) : ℝ) + 1 := by
    have : i + 1 - 1 = (i - 1) + 1 := by omega
    rw [this]; push_cast; ring
  rw [h1, Real.rpow_add (by norm_num : (0 : ℝ) < 7), Real.rpow_one]
  ring

private theorem box_divisorWeight_eq (ε : ℝ) (N k : ℕ) (c : ℕ → ℂ) (u : ℕ) :
    fixedKDivisorWeight N k (KcSieveInterior.lam ε N) c u = KcSieveInterior.Gf ε N k c u := by
  classical
  have hP (i : Fin k) : KcThm26.markSet N k (KcSieveInterior.lam ε N) i = Pset ε N k i := by
    ext p
    simp only [KcThm26.markSet, Pset, Finset.mem_filter]
  have hA (a : ℕ) : KcThm26.InA N k (KcSieveInterior.lam ε N) a ↔ inA ε N k a := by
    simp only [KcThm26.InA, inA, hP]
  have hV : KcThm26.Vmass N k (KcSieveInterior.lam ε N) = Vn ε N k := by
    simp only [KcThm26.Vmass, Vn, hP]
  unfold fixedKDivisorWeight Gf
  rw [hV]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext a
  simp only [Finset.mem_filter, hA]

set_option maxHeartbeats 2500000 in
theorem interiorBox_of_window {θ ζ C E ε τ W σ : ℝ} {c : ℕ → ℕ → ℂ}
    (hε : 0 < ε) (hθ : ε / 2 < θ) (hτ : 0 < τ) (hW : 0 < W)
    (ha : 0 ≤ E / 2 + σ / 2 - ε / 2 - τ)
    (hc : ∀ N n, ‖c N n‖ ≤ 1)
    (hms : ∀ᶠ N : ℕ in atTop, CoeffMeanSquare N (c N) W σ)
    (hwin : FixedKRoughWindowBound θ ζ C E (7 ^ (6 : ℕ)) (ε / 2) 7) :
    InteriorBoxBound ζ ε c (E / 2 + σ / 2 - ε / 2 - τ) := by
  obtain ⟨B, hB, hw⟩ := hwin
  obtain ⟨K, hK, N₀, happly⟩ := hw (1 / 20) (1 / 4) W σ τ
    (by norm_num) (by norm_num) le_rfl (by norm_num) hW hτ ha
  refine ⟨K, hK, ?_⟩
  filter_upwards [hms, eventually_ge_atTop N₀,
    eventually_mark_lower B (ε / 2) (by positivity), eventually_mark_upper hθ (7 ^ (6 : ℕ))]
    with N hMS hN hLo hHi
  intro _ M R hM hR hBox β hβ hβs
  have hLam1 : B * Real.log (Real.log (N : ℝ)) ≤ KcSieveInterior.lam ε N 1 := by
    simpa [KcSieveInterior.lam] using hLo
  have hLam7 : KcSieveInterior.lam ε N 7 = 7 ^ (6 : ℕ) * Real.log (N : ℝ) ^ (ε / 2) := by
    unfold KcSieveInterior.lam
    norm_num [Real.rpow_natCast]
  have hu : (1 / 4 : ℝ) * N ≤ (KcSieveInterior.u0 (1 / 4) N : ℝ) := Nat.le_ceil _
  have hv : (KcSieveInterior.v0 (1 / 4) N : ℝ) ≤ (1 - (1 / 4 : ℝ)) * N :=
    Nat.floor_le (by positivity)
  have hh := happly N hN (KcSieveInterior.lam ε N) hLam1 (by simpa only [hLam7] using hHi)
    (fun i hi _ => (mark_succ_seven ε N i hi).le) hLam7.le
    M R hM hR hBox.2 M (2 * M) le_rfl le_rfl (KcSieveInterior.u0 (1 / 4) N) (KcSieveInterior.v0 (1 / 4) N)
    hu hv β hβ hβs (c N) (hc N) hMS
  simp only [interiorBilinearBox, box_divisorWeight_eq, zz, KcSieveParameters.cutoff] at hh ⊢
  refine (le_of_eq ?_).trans hh
  apply congrArg norm
  refine Finset.sum_congr rfl fun m _ => ?_
  apply congrArg₂ (fun x y : ℂ => x * y)
  · by_cases hrough : m = 1 ∨ Real.exp (Real.log (N : ℝ) ^ ζ) < (m.minFac : ℝ) <;>
      by_cases hcop : Nat.Coprime m N <;> simp [hrough, hcop]
  · simp only [Finset.sum_filter]

theorem enhanced_eventualSevenBoxes
    (hwin : ZeroFree → ∀ ε : ℝ, 0 < ε → ε < 1 / 9 →
      let p := KCSevenEnhanced.parameters ε
      FixedKRoughWindowBound p.theta p.zeta p.C p.E (7 ^ (6 : ℕ)) (ε / 2) 7) :
    EventualSevenBoxes := by
  intro hZ ε hε hε9
  let p := KCSevenEnhanced.parameters ε
  let τ : ℝ := (1 - 9 * ε) / 32
  have hτ : 0 < τ := by dsimp [τ]; linarith
  obtain ⟨hC, hE, hθ0, hθ12, hθζ, hζ1, _⟩ := KCSevenEnhanced.parameters_admissible ε hε hε9
  have hp : ε / 2 < p.theta := by dsimp [p, KCSevenEnhanced.parameters]; linarith
  have hp1 := KCSevenEnhanced.parameter_box_exponent ε 1
  have hp0 := KCSevenEnhanced.parameter_box_exponent ε 0
  have h1 : 3 < p.E / 2 + 1 / 2 - ε / 2 - τ := by dsimp only [p, τ]; linarith
  have h0 : 2 < p.E / 2 + 0 / 2 - ε / 2 - τ := by dsimp only [p, τ]; linarith
  refine ⟨p.zeta, _, _, hθ0.trans hθζ, hζ1, hp.trans hθζ, h1, h0, ?_, ?_⟩
  · exact interiorBox_of_window hε hp hτ (by positivity : 0 < 2 * (Real.log 4 + 1))
      (by linarith only [h1]) c1_norm_le_one
      (eventually_c1_mean_square.mono (fun N hN U hU _ => by
        simpa [Real.rpow_neg_one, div_eq_mul_inv] using hN U hU)) (hwin hZ ε hε hε9)
  · exact interiorBox_of_window hε hp hτ (by norm_num : (0 : ℝ) < 1)
      (by linarith only [h0]) c2_norm_le_one
      (Filter.Eventually.of_forall (fun N U _ _ => by simpa using c2_mean_square N U)) (hwin hZ ε hε hε9)

end KcSieveInterior
