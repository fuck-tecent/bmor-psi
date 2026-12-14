import Conjectures.Tfc.Tf001
import Conjectures.Tfc.Tf128.VelocitySource
import Conjectures.Tfc.Tf128.PotentialCont
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace TfcTf128Aux

lemma pot3_translate {p : ℝ} {u v : X3 → ℝ} {a₀ : X3}
    (hu_eq : u =ᵐ[volume] fun x => v (x - a₀)) (x : X3) :
    pot3 p v x = pot3 p u (x + a₀) := by
  have hshift : (fun y : X3 => u (y + a₀)) =ᵐ[volume] v := by
    have hmp := measurePreserving_add_right (volume : Measure X3) a₀
    filter_upwards [hmp.quasiMeasurePreserving.ae hu_eq] with y hy
    simpa [add_sub_cancel_right] using hy
  have heq : (fun y : X3 => K3 (x - y) * |v y| ^ p) =ᵐ[volume]
      (fun y : X3 => K3 ((x + a₀) - (y + a₀)) * |u (y + a₀)| ^ p) := by
    filter_upwards [hshift] with y hy
    rw [hy, show (x + a₀) - (y + a₀) = x - y by abel]
  rw [pot3, integral_congr_ae heq, pot3]
  exact integral_add_right_eq_self (μ := (volume : Measure X3))
    (fun y : X3 => K3 ((x + a₀) - y) * |u y| ^ p) a₀

lemma transfer_microscopic {p : ℝ} {u v : X3 → ℝ} {a₀ : X3}
    {f : ℝ → ℝ} {C a b : ℝ}
    (hu_eq : u =ᵐ[volume] fun x => v (x - a₀))
    (hmic : ∀ᵐ x : X3 ∂volume, (u x) ^ p = velSource f C (a * pot3 p u x - b)) :
    ∀ᵐ x : X3 ∂volume, (v x) ^ p = velSource f C (a * pot3 p v x - b) := by
  have hmp := measurePreserving_add_right (volume : Measure X3) a₀
  filter_upwards [hmp.quasiMeasurePreserving.ae hu_eq, hmp.quasiMeasurePreserving.ae hmic] with x hx1 hx2
  have hvx : u (x + a₀) = v x := by simpa [add_sub_cancel_right] using hx1
  rw [← hvx, pot3_translate hu_eq x]
  exact hx2

lemma transfer_EL {p q : ℝ} {u v : X3 → ℝ} {a₀ : X3}
    (hu_eq : u =ᵐ[volume] fun x => v (x - a₀))
    (hEL : ∀ᵐ x : X3 ∂volume, u x + (u x) ^ (q - 1) = pot3 p u x * (u x) ^ (p - 1)) :
    ∀ᵐ x : X3 ∂volume, v x + (v x) ^ (q - 1) = pot3 p v x * (v x) ^ (p - 1) := by
  have hmp := measurePreserving_add_right (volume : Measure X3) a₀
  filter_upwards [hmp.quasiMeasurePreserving.ae hu_eq, hmp.quasiMeasurePreserving.ae hEL] with x hx1 hx2
  have hvx : u (x + a₀) = v x := by simpa [add_sub_cancel_right] using hx1
  rw [← hvx, pot3_translate hu_eq x]
  exact hx2

lemma shell_measure_pos {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hlt : r₁ < r₂) :
    0 < volume (Metric.ball (0 : X3) r₂ \ Metric.ball (0 : X3) r₁) := by
  let e0 : X3 := WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then (1 : ℝ) else 0)
  have he0 : ‖e0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e0]
  let m : ℝ := (r₁ + r₂) / 2
  let rad : ℝ := (r₂ - r₁) / 4
  have hrad : 0 < rad := by dsimp only [rad]; linarith
  have hm_pos : 0 < m := by dsimp only [m]; linarith
  let x₀ : X3 := m • e0
  have hx₀ : ‖x₀‖ = m := by
    dsimp only [x₀]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm_pos, he0, mul_one]
  have hsub : Metric.ball x₀ rad ⊆ Metric.ball (0 : X3) r₂ \ Metric.ball (0 : X3) r₁ := by
    intro y hy
    have hdist : ‖y - x₀‖ < rad := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hy_le : ‖y‖ ≤ ‖x₀‖ + ‖y - x₀‖ := by
      have := norm_add_le x₀ (y - x₀)
      rwa [add_sub_cancel] at this
    have hx_le : ‖x₀‖ - ‖y‖ ≤ ‖y - x₀‖ := by
      have := norm_sub_norm_le x₀ y
      rwa [norm_sub_rev] at this
    refine ⟨?_, ?_⟩
    · simp only [Metric.mem_ball, dist_zero_right]
      dsimp only [m, rad] at *; linarith
    · simp only [Metric.mem_ball, dist_zero_right, not_lt]
      dsimp only [m, rad] at *; linarith
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume x₀ hrad) (measure_mono hsub)

lemma case_p6_q10 {u : X3 → ℝ} {f : ℝ → ℝ} {C a b : ℝ}
    (hu2 : MemLp u 2 volume) (hu10 : MemLp u (ENNReal.ofReal 10) volume)
    (hu_nz : ¬ (u =ᵐ[volume] fun _ => 0))
    (hu_P : ((3 : ℕ) : ℝ) * ((∫ x : X3, |u x| ^ (2 : ℕ)) / 2 + (∫ x : X3, |u x| ^ (10 : ℝ)) / 10) -
      (((3 : ℕ) : ℝ) + 1) * (∫ x : X3, pot3 6 u x * |u x| ^ (6 : ℝ)) / (2 * 6) = 0)
    (hu_nn : ∀ᵐ x : X3 ∂volume, 0 ≤ u x)
    (hu_EL : ∀ᵐ x : X3 ∂volume, u x + (u x) ^ ((10 : ℝ) - 1) = pot3 6 u x * (u x) ^ ((6 : ℝ) - 1))
    (hu_min : ∀ w : X3 → ℝ,
      (MemLp w 2 volume ∧ MemLp w (ENNReal.ofReal 10) volume ∧ ¬ (w =ᵐ[volume] fun _ => 0) ∧
        ((3 : ℕ) : ℝ) * ((∫ x : X3, |w x| ^ (2 : ℕ)) / 2 + (∫ x : X3, |w x| ^ (10 : ℝ)) / 10) -
          (((3 : ℕ) : ℝ) + 1) * (∫ x : X3, pot3 6 w x * |w x| ^ (6 : ℝ)) / (2 * 6) = 0) →
      ((∫ x : X3, |u x| ^ (2 : ℕ)) / 2 + (∫ x : X3, |u x| ^ (10 : ℝ)) / 10) -
        (∫ x : X3, pot3 6 u x * |u x| ^ (6 : ℝ)) / (2 * 6) ≤
      ((∫ x : X3, |w x| ^ (2 : ℕ)) / 2 + (∫ x : X3, |w x| ^ (10 : ℝ)) / 10) -
        (∫ x : X3, pot3 6 w x * |w x| ^ (6 : ℝ)) / (2 * 6))
    (hf_cont : Continuous f) (hf_zero : ∀ e, 0 ≤ e → f e = 0)
    (hmic : ∀ᵐ x : X3 ∂volume, (u x) ^ (6 : ℝ) = velSource f C (a * pot3 6 u x - b)) :
    False := by
  have htf := (Conjectures.Tfc.Tf001 3 1 6 10).2 u
  have hadm : 1 ≤ (3 : ℕ) ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) < (3 : ℕ) ∧
      (((3 : ℕ) : ℝ) + 1) / ((3 : ℕ) : ℝ) < 6 ∧ 2 * ((3 : ℕ) : ℝ) * 6 / (((3 : ℕ) : ℝ) + 1) < 10 := by
    norm_num
  have hP_eq : ∀ w : X3 → ℝ,
      ((3 : ℕ) : ℝ) * (∫ x : X3, |w x| ^ (2 : ℕ)) / 2 + ((3 : ℕ) : ℝ) * (∫ x : X3, |w x| ^ (10 : ℝ)) / 10 -
        (((3 : ℕ) : ℝ) + 1) * (∫ x : X3, pot3 6 w x * |w x| ^ (6 : ℝ)) / (2 * 6) =
      ((3 : ℕ) : ℝ) * ((∫ x : X3, |w x| ^ (2 : ℕ)) / 2 + (∫ x : X3, |w x| ^ (10 : ℝ)) / 10) -
        (((3 : ℕ) : ℝ) + 1) * (∫ x : X3, pot3 6 w x * |w x| ^ (6 : ℝ)) / (2 * 6) := by
    intro w; ring
  have hground_001 :
      (1 ≤ (3 : ℕ) ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) < (3 : ℕ) ∧
        (((3 : ℕ) : ℝ) + 1) / ((3 : ℕ) : ℝ) < 6 ∧ 2 * ((3 : ℕ) : ℝ) * 6 / (((3 : ℕ) : ℝ) + 1) < 10) ∧
      ((MemLp u 2 volume ∧ MemLp u (ENNReal.ofReal 10) volume) ∧
        (∀ᵐ x : X3 ∂volume, 0 ≤ u x) ∧ (¬ u =ᵐ[volume] 0) ∧
        (∀ᵐ x : X3 ∂volume, u x + (u x) ^ ((10 : ℝ) - 1) = pot3 6 u x * (u x) ^ ((6 : ℝ) - 1))) ∧
      ((MemLp u 2 volume ∧ MemLp u (ENNReal.ofReal 10) volume) ∧ (¬ u =ᵐ[volume] 0) ∧
        ((3 : ℕ) : ℝ) * (∫ x : X3, |u x| ^ (2 : ℕ)) / 2 + ((3 : ℕ) : ℝ) * (∫ x : X3, |u x| ^ (10 : ℝ)) / 10 -
          (((3 : ℕ) : ℝ) + 1) * (∫ x : X3, pot3 6 u x * |u x| ^ (6 : ℝ)) / (2 * 6) = 0) ∧
      ∀ w : X3 → ℝ,
        ((MemLp w 2 volume ∧ MemLp w (ENNReal.ofReal 10) volume) ∧ (¬ w =ᵐ[volume] 0) ∧
          ((3 : ℕ) : ℝ) * (∫ x : X3, |w x| ^ (2 : ℕ)) / 2 + ((3 : ℕ) : ℝ) * (∫ x : X3, |w x| ^ (10 : ℝ)) / 10 -
            (((3 : ℕ) : ℝ) + 1) * (∫ x : X3, pot3 6 w x * |w x| ^ (6 : ℝ)) / (2 * 6) = 0) →
        (∫ x : X3, |u x| ^ (2 : ℕ)) / 2 + (∫ x : X3, |u x| ^ (10 : ℝ)) / 10 -
          (∫ x : X3, pot3 6 u x * |u x| ^ (6 : ℝ)) / (2 * 6) ≤
        (∫ x : X3, |w x| ^ (2 : ℕ)) / 2 + (∫ x : X3, |w x| ^ (10 : ℝ)) / 10 -
          (∫ x : X3, pot3 6 w x * |w x| ^ (6 : ℝ)) / (2 * 6) := by
    refine ⟨hadm, ⟨⟨hu2, hu10⟩, hu_nn, hu_nz, hu_EL⟩, ⟨⟨hu2, hu10⟩, hu_nz, ?_⟩, fun w hw => ?_⟩
    · rw [hP_eq]; exact hu_P
    · exact hu_min w ⟨hw.1.1, hw.1.2, hw.2.1, by rw [← hP_eq]; exact hw.2.2⟩
  rcases htf hground_001 (by norm_num : (2 : ℝ) < 6) with ⟨v, _, ⟨a₀, hu_eq⟩, R, L, hedge⟩
  rcases hedge with ⟨hR, hL, hout_zero, htr_v_ins, htr_V_ins, htr_V_out, _⟩
  let bL : ℝ := L ^ ((2 : ℝ) - 6) + L ^ ((10 : ℝ) - 6)
  have hmic_v : ∀ᵐ x : X3 ∂volume, (v x) ^ (6 : ℝ) = velSource f C (a * pot3 6 v x - b) :=
    transfer_microscopic hu_eq hmic
  have hG_cont : Continuous (fun V : ℝ => velSource f C (a * V - b)) :=
    (continuous_velSource hf_cont hf_zero).comp ((continuous_const.mul continuous_id).sub continuous_const)
  -- Step 1: velSource f C (a * bL - b) = L ^ (6 : ℝ)
  have hval_ins : velSource f C (a * bL - b) = L ^ (6 : ℝ) := by
    by_contra hne
    let ε : ℝ := |velSource f C (a * bL - b) - L ^ (6 : ℝ)| / 2
    have hε : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) two_pos
    rcases (Metric.continuousAt_iff.mp hG_cont.continuousAt) ε hε with ⟨η₁, hη₁, hη₁_close⟩
    have hrpow_cont : ContinuousAt (fun s : ℝ => s ^ (6 : ℝ)) L :=
      Real.continuousAt_rpow_const L (6 : ℝ) (Or.inl hL.ne')
    rcases (Metric.continuousAt_iff.mp hrpow_cont) ε hε with ⟨η₂, hη₂, hη₂_close⟩
    rcases htr_v_ins (η₂ / 2) (by linarith) with ⟨δ₁, hδ₁, hδ₁_spec⟩
    rcases htr_V_ins (η₁ / 2) (by linarith) with ⟨δ₂, hδ₂, hδ₂_spec⟩
    let eps : ℝ := min (R / 2) (min (δ₁ / 2) (δ₂ / 2))
    have heps_pos : 0 < eps := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have heps_lt1 : eps < δ₁ := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)
    have heps_lt2 : eps < δ₂ := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by linarith)
    have heps_leR : eps ≤ R / 2 := min_le_left _ _
    let S : Set X3 := Metric.ball (0 : X3) R \ Metric.ball (0 : X3) (R - eps)
    have hS_pos : 0 < volume S := shell_measure_pos (by linarith) (by linarith)
    have hae : ∀ᵐ x : X3 ∂volume,
        (x ∈ S → |v x - L| ≤ η₂ / 2) ∧ (x ∈ S → |pot3 6 v x - bL| ≤ η₁ / 2) ∧
        (v x) ^ (6 : ℝ) = velSource f C (a * pot3 6 v x - b) := by
      filter_upwards [hδ₁_spec eps heps_pos heps_lt1, hδ₂_spec eps heps_pos heps_lt2, hmic_v] with x h1 h2 h3
      exact ⟨h1, h2, h3⟩
    have hex : ∃ x ∈ S, |v x - L| ≤ η₂ / 2 ∧ |pot3 6 v x - bL| ≤ η₁ / 2 ∧
        (v x) ^ (6 : ℝ) = velSource f C (a * pot3 6 v x - b) := by
      by_contra hall
      push Not at hall
      have hS_null : volume S = 0 := by
        refine measure_mono_null (t := {x : X3 | ¬ ((x ∈ S → |v x - L| ≤ η₂ / 2) ∧
          (x ∈ S → |pot3 6 v x - bL| ≤ η₁ / 2) ∧
          (v x) ^ (6 : ℝ) = velSource f C (a * pot3 6 v x - b))}) ?_ (ae_iff.mp hae)
        intro x hx hgood
        exact hall x hx (hgood.1 hx) (hgood.2.1 hx) hgood.2.2
      exact hS_pos.ne' hS_null
    rcases hex with ⟨x, _, hvx, hVx, hEq⟩
    have hG_close : |velSource f C (a * pot3 6 v x - b) - velSource f C (a * bL - b)| < ε := by
      have hdist : dist (pot3 6 v x) bL < η₁ := by rw [Real.dist_eq]; linarith
      simpa [Real.dist_eq] using hη₁_close hdist
    have hp_close : |(v x) ^ (6 : ℝ) - L ^ (6 : ℝ)| < ε := by
      have hdist : dist (v x) L < η₂ := by rw [Real.dist_eq]; linarith
      simpa [Real.dist_eq] using hη₂_close hdist
    have htri : |velSource f C (a * bL - b) - L ^ (6 : ℝ)| ≤
        |velSource f C (a * pot3 6 v x - b) - velSource f C (a * bL - b)| + |(v x) ^ (6 : ℝ) - L ^ (6 : ℝ)| := by
      rw [hEq]
      calc |velSource f C (a * bL - b) - L ^ (6 : ℝ)|
          = |(velSource f C (a * bL - b) - velSource f C (a * pot3 6 v x - b)) +
              (velSource f C (a * pot3 6 v x - b) - L ^ (6 : ℝ))| := by congr 1; ring
        _ ≤ |velSource f C (a * bL - b) - velSource f C (a * pot3 6 v x - b)| +
            |velSource f C (a * pot3 6 v x - b) - L ^ (6 : ℝ)| := abs_add_le _ _
        _ = |velSource f C (a * pot3 6 v x - b) - velSource f C (a * bL - b)| +
            |velSource f C (a * pot3 6 v x - b) - L ^ (6 : ℝ)| := by rw [abs_sub_comm]
    dsimp only [ε] at *; linarith
  -- Step 2: velSource f C (a * bL - b) = 0
  have hval_out : velSource f C (a * bL - b) = 0 := by
    by_contra hne
    let ε : ℝ := |velSource f C (a * bL - b)| / 2
    have hε : 0 < ε := div_pos (abs_pos.mpr hne) two_pos
    rcases (Metric.continuousAt_iff.mp hG_cont.continuousAt) ε hε with ⟨η₁, hη₁, hη₁_close⟩
    rcases htr_V_out (η₁ / 2) (by linarith) with ⟨δ₂, hδ₂, hδ₂_spec⟩
    let eps : ℝ := δ₂ / 2
    have heps_pos : 0 < eps := by dsimp only [eps]; linarith
    have heps_lt2 : eps < δ₂ := by dsimp only [eps]; linarith
    let S : Set X3 := Metric.ball (0 : X3) (R + eps) \ Metric.ball (0 : X3) R
    have hS_pos : 0 < volume S := shell_measure_pos hR.le (by linarith)
    have hae : ∀ᵐ x : X3 ∂volume,
        (x ∉ Metric.ball (0 : X3) R → v x = 0) ∧ (x ∈ S → |pot3 6 v x - bL| ≤ η₁ / 2) ∧
        (v x) ^ (6 : ℝ) = velSource f C (a * pot3 6 v x - b) := by
      filter_upwards [hout_zero, hδ₂_spec eps heps_pos heps_lt2, hmic_v] with x h1 h2 h3
      exact ⟨h1, h2, h3⟩
    have hex : ∃ x ∈ S, v x = 0 ∧ |pot3 6 v x - bL| ≤ η₁ / 2 ∧
        (v x) ^ (6 : ℝ) = velSource f C (a * pot3 6 v x - b) := by
      by_contra hall
      push Not at hall
      have hS_null : volume S = 0 := by
        refine measure_mono_null (t := {x : X3 | ¬ ((x ∉ Metric.ball (0 : X3) R → v x = 0) ∧
          (x ∈ S → |pot3 6 v x - bL| ≤ η₁ / 2) ∧
          (v x) ^ (6 : ℝ) = velSource f C (a * pot3 6 v x - b))}) ?_ (ae_iff.mp hae)
        intro x hx hgood
        exact hall x hx (hgood.1 hx.2) (hgood.2.1 hx) hgood.2.2
      exact hS_pos.ne' hS_null
    rcases hex with ⟨x, _, hvx, hVx, hEq⟩
    have hG0 : velSource f C (a * pot3 6 v x - b) = 0 := by
      rw [← hEq, hvx, Real.zero_rpow (by norm_num)]
    have hG_close : |velSource f C (a * pot3 6 v x - b) - velSource f C (a * bL - b)| < ε := by
      have hdist : dist (pot3 6 v x) bL < η₁ := by rw [Real.dist_eq]; linarith
      simpa [Real.dist_eq] using hη₁_close hdist
    rw [hG0, zero_sub, abs_neg] at hG_close
    dsimp only [ε] at *; linarith
  have hL6_pos : 0 < L ^ (6 : ℝ) := Real.rpow_pos_of_pos hL 6
  linarith

lemma case_p32_q4 {u : X3 → ℝ} {f : ℝ → ℝ} {C a b : ℝ}
    (hu2 : MemLp u 2 volume) (hu4 : MemLp u (ENNReal.ofReal 4) volume)
    (hu_nz : ¬ (u =ᵐ[volume] fun _ => 0))
    (hu_P : ((3 : ℕ) : ℝ) * ((∫ x : X3, |u x| ^ (2 : ℕ)) / 2 + (∫ x : X3, |u x| ^ (4 : ℝ)) / 4) -
      (((3 : ℕ) : ℝ) + 1) * (∫ x : X3, pot3 ((3 : ℝ) / 2) u x * |u x| ^ ((3 : ℝ) / 2)) / (2 * ((3 : ℝ) / 2)) = 0)
    (hu_nn : ∀ᵐ x : X3 ∂volume, 0 ≤ u x)
    (hu_EL : ∀ᵐ x : X3 ∂volume, u x + (u x) ^ ((4 : ℝ) - 1) = pot3 ((3 : ℝ) / 2) u x * (u x) ^ (((3 : ℝ) / 2) - 1))
    (hu_min : ∀ w : X3 → ℝ,
      (MemLp w 2 volume ∧ MemLp w (ENNReal.ofReal 4) volume ∧ ¬ (w =ᵐ[volume] fun _ => 0) ∧
        ((3 : ℕ) : ℝ) * ((∫ x : X3, |w x| ^ (2 : ℕ)) / 2 + (∫ x : X3, |w x| ^ (4 : ℝ)) / 4) -
          (((3 : ℕ) : ℝ) + 1) * (∫ x : X3, pot3 ((3 : ℝ) / 2) w x * |w x| ^ ((3 : ℝ) / 2)) / (2 * ((3 : ℝ) / 2)) = 0) →
      ((∫ x : X3, |u x| ^ (2 : ℕ)) / 2 + (∫ x : X3, |u x| ^ (4 : ℝ)) / 4) -
        (∫ x : X3, pot3 ((3 : ℝ) / 2) u x * |u x| ^ ((3 : ℝ) / 2)) / (2 * ((3 : ℝ) / 2)) ≤
      ((∫ x : X3, |w x| ^ (2 : ℕ)) / 2 + (∫ x : X3, |w x| ^ (4 : ℝ)) / 4) -
        (∫ x : X3, pot3 ((3 : ℝ) / 2) w x * |w x| ^ ((3 : ℝ) / 2)) / (2 * ((3 : ℝ) / 2)))
    (hf_cont : Continuous f) (hf_anti : StrictAntiOn f (Set.Iio 0))
    (hf_pos : ∀ e < 0, 0 < f e) (hf_zero : ∀ e, 0 ≤ e → f e = 0)
    (hC : 0 < C) (ha : 0 < a)
    (hmic : ∀ᵐ x : X3 ∂volume, (u x) ^ ((3 : ℝ) / 2) = velSource f C (a * pot3 ((3 : ℝ) / 2) u x - b)) :
    False := by
  have htf := Conjectures.Tfc.Tf000 3 1 ((3 : ℝ) / 2) 4 u
  have hadm : 1 ≤ (3 : ℕ) ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) < (3 : ℕ) ∧
      (((3 : ℕ) : ℝ) + 1) / ((3 : ℕ) : ℝ) < (3 : ℝ) / 2 ∧
      2 * ((3 : ℕ) : ℝ) * ((3 : ℝ) / 2) / (((3 : ℕ) : ℝ) + 1) < 4 := by
    norm_num
  have hP_eq : ∀ w : X3 → ℝ,
      ((3 : ℕ) : ℝ) * (∫ x : X3, |w x| ^ (2 : ℕ)) / 2 + ((3 : ℕ) : ℝ) * (∫ x : X3, |w x| ^ (4 : ℝ)) / 4 -
        (((3 : ℕ) : ℝ) + 1) * (∫ x : X3, pot3 ((3 : ℝ) / 2) w x * |w x| ^ ((3 : ℝ) / 2)) / (2 * ((3 : ℝ) / 2)) =
      ((3 : ℕ) : ℝ) * ((∫ x : X3, |w x| ^ (2 : ℕ)) / 2 + (∫ x : X3, |w x| ^ (4 : ℝ)) / 4) -
        (((3 : ℕ) : ℝ) + 1) * (∫ x : X3, pot3 ((3 : ℝ) / 2) w x * |w x| ^ ((3 : ℝ) / 2)) / (2 * ((3 : ℝ) / 2)) := by
    intro w; ring
  have hminim_000 :
      (1 ≤ (3 : ℕ) ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) < (3 : ℕ) ∧
        (((3 : ℕ) : ℝ) + 1) / ((3 : ℕ) : ℝ) < (3 : ℝ) / 2 ∧
        2 * ((3 : ℕ) : ℝ) * ((3 : ℝ) / 2) / (((3 : ℕ) : ℝ) + 1) < 4) ∧
      (∀ᵐ x : X3 ∂volume, 0 ≤ u x) ∧
      ((MemLp u 2 volume ∧ MemLp u (ENNReal.ofReal 4) volume) ∧ (¬ u =ᵐ[volume] 0) ∧
        ((3 : ℕ) : ℝ) * (∫ x : X3, |u x| ^ (2 : ℕ)) / 2 + ((3 : ℕ) : ℝ) * (∫ x : X3, |u x| ^ (4 : ℝ)) / 4 -
          (((3 : ℕ) : ℝ) + 1) * (∫ x : X3, pot3 ((3 : ℝ) / 2) u x * |u x| ^ ((3 : ℝ) / 2)) / (2 * ((3 : ℝ) / 2)) = 0) ∧
      ∀ w : X3 → ℝ,
        ((MemLp w 2 volume ∧ MemLp w (ENNReal.ofReal 4) volume) ∧ (¬ w =ᵐ[volume] 0) ∧
          ((3 : ℕ) : ℝ) * (∫ x : X3, |w x| ^ (2 : ℕ)) / 2 + ((3 : ℕ) : ℝ) * (∫ x : X3, |w x| ^ (4 : ℝ)) / 4 -
            (((3 : ℕ) : ℝ) + 1) * (∫ x : X3, pot3 ((3 : ℝ) / 2) w x * |w x| ^ ((3 : ℝ) / 2)) / (2 * ((3 : ℝ) / 2)) = 0) →
        (∫ x : X3, |u x| ^ (2 : ℕ)) / 2 + (∫ x : X3, |u x| ^ (4 : ℝ)) / 4 -
          (∫ x : X3, pot3 ((3 : ℝ) / 2) u x * |u x| ^ ((3 : ℝ) / 2)) / (2 * ((3 : ℝ) / 2)) ≤
        (∫ x : X3, |w x| ^ (2 : ℕ)) / 2 + (∫ x : X3, |w x| ^ (4 : ℝ)) / 4 -
          (∫ x : X3, pot3 ((3 : ℝ) / 2) w x * |w x| ^ ((3 : ℝ) / 2)) / (2 * ((3 : ℝ) / 2)) := by
    refine ⟨hadm, hu_nn, ⟨⟨hu2, hu4⟩, hu_nz, ?_⟩, fun w hw => ?_⟩
    · rw [hP_eq]; exact hu_P
    · exact hu_min w ⟨hw.1.1, hw.1.2, hw.2.1, by rw [← hP_eq]; exact hw.2.2⟩
  rcases htf hminim_000 with ⟨a₀, hu_eq, hrearr, hminim_v⟩
  have hv_pack : ∃ v : X3 → ℝ,
      (u =ᵐ[volume] fun x => v (x - a₀)) ∧
      (∀ x : X3, 0 ≤ v x) ∧
      (∃ g : ℝ → ℝ, AntitoneOn g (Set.Ioi 0) ∧ (∀ r > 0, 0 ≤ g r) ∧ ∀ x : X3, x ≠ 0 → v x = g ‖x‖) ∧
      MemLp v 2 volume ∧ MemLp v (ENNReal.ofReal 4) volume ∧
      (¬ v =ᵐ[volume] 0) ∧
      (((3 : ℕ) : ℝ) * (∫ x : X3, |v x| ^ (2 : ℕ)) / 2 + ((3 : ℕ) : ℝ) * (∫ x : X3, |v x| ^ (4 : ℝ)) / 4 -
        (((3 : ℕ) : ℝ) + 1) * (∫ x : X3, pot3 ((3 : ℝ) / 2) v x * |v x| ^ ((3 : ℝ) / 2)) / (2 * ((3 : ℝ) / 2)) = 0) :=
    ⟨_, hu_eq, hrearr.2.2.2.2.1, hrearr.2.2.2.2.2.1, hminim_v.2.2.1.1.1, hminim_v.2.2.1.1.2,
      hminim_v.2.2.1.2.1, hminim_v.2.2.1.2.2⟩
  rcases hv_pack with ⟨v, hu_eq, hv_nn, ⟨g, hg_anti, hg_nn, hvg⟩, hv2, hv4, hv_nz, hv_P⟩
  have hEL_v : ∀ᵐ x : X3 ∂volume, v x + (v x) ^ ((4 : ℝ) - 1) = pot3 ((3 : ℝ) / 2) v x * (v x) ^ (((3 : ℝ) / 2) - 1) :=
    transfer_EL hu_eq hu_EL
  have hmic_v : ∀ᵐ x : X3 ∂volume, (v x) ^ ((3 : ℝ) / 2) = velSource f C (a * pot3 ((3 : ℝ) / 2) v x - b) :=
    transfer_microscopic hu_eq hmic
  -- Integrability of v^2 and v^4
  have hint2 : Integrable (fun x : X3 => (v x) ^ (2 : ℕ)) volume := memLp2_integrable_sq hv2
  have hint4 : Integrable (fun x : X3 => (v x) ^ (4 : ℕ)) volume := by
    have h4 := hv4.integrable_norm_rpow (by norm_num) (by norm_num)
    refine h4.congr (ae_of_all _ fun x => ?_)
    dsimp only
    rw [Real.norm_eq_abs, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, abs_of_nonneg (hv_nn x)]
  -- Compute A + B = D v from EL equation
  let A : ℝ := ∫ x : X3, (v x) ^ (2 : ℕ)
  let B : ℝ := ∫ x : X3, (v x) ^ (4 : ℕ)
  have hA_eq : ∫ x : X3, |v x| ^ (2 : ℕ) = A := by
    congr 1; ext x; exact sq_abs (v x)
  have hB_eq : ∫ x : X3, |v x| ^ (4 : ℝ) = B := by
    congr 1; ext x
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, abs_of_nonneg (hv_nn x)]
  have hD_eq : ∫ x : X3, pot3 ((3 : ℝ) / 2) v x * |v x| ^ ((3 : ℝ) / 2) = A + B := by
    have hae_eq : (fun x : X3 => pot3 ((3 : ℝ) / 2) v x * |v x| ^ ((3 : ℝ) / 2)) =ᵐ[volume]
        (fun x : X3 => (v x) ^ (2 : ℕ) + (v x) ^ (4 : ℕ)) := by
      filter_upwards [hEL_v] with x hx
      have hnn : 0 ≤ v x := hv_nn x
      rw [abs_of_nonneg hnn]
      have hlhs : (v x) ^ (2 : ℕ) + (v x) ^ (4 : ℕ) = (v x + (v x) ^ ((4 : ℝ) - 1)) * v x := by
        rw [show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring
      have hrhs : pot3 ((3 : ℝ) / 2) v x * (v x) ^ ((3 : ℝ) / 2) =
          (pot3 ((3 : ℝ) / 2) v x * (v x) ^ (((3 : ℝ) / 2) - 1)) * v x := by
        by_cases h0 : v x = 0
        · rw [h0, Real.zero_rpow (by norm_num), mul_zero, mul_zero]
        · have hpos : 0 < v x := lt_of_le_of_ne hnn (Ne.symm h0)
          rw [mul_assoc]
          congr 1
          calc (v x) ^ ((3 : ℝ) / 2) = (v x) ^ ((((3 : ℝ) / 2) - 1) + 1) := by congr 1; ring
            _ = (v x) ^ (((3 : ℝ) / 2) - 1) * (v x) ^ (1 : ℝ) := Real.rpow_add hpos _ _
            _ = (v x) ^ (((3 : ℝ) / 2) - 1) * v x := by rw [Real.rpow_one]
      rw [hlhs, hrhs, hx]
    rw [integral_congr_ae hae_eq, integral_add hint2 hint4]
  -- From P v = 0: B = (2 / 7) * A
  rw [hA_eq, hB_eq, hD_eq] at hv_P
  have hBA : B = (2 / 7 : ℝ) * A := by
    have : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [this] at hv_P
    linarith
  -- Show {x | 2 / 7 ≤ (v x)^2} has positive measure!
  have hpos_meas : volume {x : X3 | (2 / 7 : ℝ) ≤ (v x) ^ (2 : ℕ)} ≠ 0 := by
    intro hnull
    have hae_lt : ∀ᵐ x : X3 ∂volume, (v x) ^ (2 : ℕ) < (2 / 7 : ℝ) := by
      rw [ae_iff]
      convert hnull using 2
      ext x; simp [not_lt]
    have hdiff_int : Integrable (fun x : X3 => (2 / 7 : ℝ) * (v x) ^ (2 : ℕ) - (v x) ^ (4 : ℕ)) volume :=
      (hint2.const_mul (2 / 7 : ℝ)).sub hint4
    have hdiff_nn : ∀ᵐ x : X3 ∂volume, 0 ≤ (2 / 7 : ℝ) * (v x) ^ (2 : ℕ) - (v x) ^ (4 : ℕ) := by
      filter_upwards [hae_lt] with x hx
      have : (v x) ^ (4 : ℕ) = (v x) ^ (2 : ℕ) * (v x) ^ (2 : ℕ) := by ring
      rw [this]
      nlinarith [sq_nonneg (v x)]
    have hdiff_pos : 0 < ∫ x : X3, ((2 / 7 : ℝ) * (v x) ^ (2 : ℕ) - (v x) ^ (4 : ℕ)) := by
      rw [integral_pos_iff_support_of_nonneg_ae hdiff_nn hdiff_int]
      have hsupp_nz : volume {x : X3 | v x ≠ 0} ≠ 0 := by
        intro h0
        apply hv_nz
        rw [Filter.EventuallyEq, ae_iff]
        exact h0
      have hsub_ae : volume ({x : X3 | v x ≠ 0} \ {x : X3 | (2 / 7 : ℝ) ≤ (v x) ^ (2 : ℕ)}) ≤
          volume (Function.support (fun x : X3 => (2 / 7 : ℝ) * (v x) ^ (2 : ℕ) - (v x) ^ (4 : ℕ))) := by
        refine measure_mono fun x hx => ?_
        have hlt : (v x) ^ (2 : ℕ) < 2 / 7 := not_le.mp hx.2
        have hsq_pos : 0 < (v x) ^ (2 : ℕ) := sq_pos_of_ne_zero hx.1
        have h4 : (v x) ^ (4 : ℕ) = (v x) ^ (2 : ℕ) * (v x) ^ (2 : ℕ) := by ring
        have hgt : 0 < (2 / 7 : ℝ) * (v x) ^ (2 : ℕ) - (v x) ^ (4 : ℕ) := by rw [h4]; nlinarith
        exact hgt.ne'
      have hdiff_meas : volume ({x : X3 | v x ≠ 0} \ {x : X3 | (2 / 7 : ℝ) ≤ (v x) ^ (2 : ℕ)}) =
          volume {x : X3 | v x ≠ 0} := measure_sdiff_null hnull
      rw [hdiff_meas] at hsub_ae
      exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hsupp_nz) hsub_ae
    rw [integral_sub (hint2.const_mul (2 / 7 : ℝ)) hint4, integral_const_mul] at hdiff_pos
    change 0 < (2 / 7 : ℝ) * A - B at hdiff_pos
    linarith
  -- Pick x₀ ≠ 0 in {x | 2/7 ≤ (v x)^2} where hEL_v and hmic_v hold
  have hgood_ae : ∀ᵐ x : X3 ∂volume,
      x ≠ 0 ∧ (v x + (v x) ^ ((4 : ℝ) - 1) = pot3 ((3 : ℝ) / 2) v x * (v x) ^ (((3 : ℝ) / 2) - 1)) ∧
      ((v x) ^ ((3 : ℝ) / 2) = velSource f C (a * pot3 ((3 : ℝ) / 2) v x - b)) := by
    have hne0 : ∀ᵐ x : X3 ∂volume, x ≠ 0 := by
      rw [ae_iff]; simp only [not_not]; exact measure_singleton (0 : X3)
    filter_upwards [hne0, hEL_v, hmic_v] with x h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hex0 : ∃ x₀ : X3, (2 / 7 : ℝ) ≤ (v x₀) ^ (2 : ℕ) ∧ x₀ ≠ 0 ∧
      (v x₀ + (v x₀) ^ ((4 : ℝ) - 1) = pot3 ((3 : ℝ) / 2) v x₀ * (v x₀) ^ (((3 : ℝ) / 2) - 1)) ∧
      ((v x₀) ^ ((3 : ℝ) / 2) = velSource f C (a * pot3 ((3 : ℝ) / 2) v x₀ - b)) := by
    by_contra hall
    push Not at hall
    apply hpos_meas
    refine measure_mono_null (t := {x : X3 | ¬ (x ≠ 0 ∧
      (v x + (v x) ^ ((4 : ℝ) - 1) = pot3 ((3 : ℝ) / 2) v x * (v x) ^ (((3 : ℝ) / 2) - 1)) ∧
      ((v x) ^ ((3 : ℝ) / 2) = velSource f C (a * pot3 ((3 : ℝ) / 2) v x - b)))}) ?_ (ae_iff.mp hgood_ae)
    intro x hx hgood
    exact hall x hx hgood.1 hgood.2.1 hgood.2.2
  rcases hex0 with ⟨x₀, hvx₀_ge, hx₀_ne, hEL₀, hmic₀⟩
  have hvx₀_pos : 0 < v x₀ := by
    have hnn := hv_nn x₀
    by_contra hle
    have h0 : v x₀ = 0 := le_antisymm (not_lt.mp hle) hnn
    rw [h0] at hvx₀_ge; norm_num at hvx₀_ge
  let s₀ : ℝ := Real.sqrt (v x₀)
  have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr hvx₀_pos
  have hs₀_sq : s₀ ^ (2 : ℕ) = v x₀ := Real.sq_sqrt hvx₀_pos.le
  let V₀ : ℝ := pot3 ((3 : ℝ) / 2) v x₀
  have hV₀_eq : V₀ = phiFun s₀ := by
    have hrpow1 : (v x₀) ^ ((4 : ℝ) - 1) = s₀ ^ (6 : ℕ) := by
      rw [show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← hs₀_sq]; ring
    have hrpow2 : (v x₀) ^ (((3 : ℝ) / 2) - 1) = s₀ := by
      rw [show ((3 : ℝ) / 2) - 1 = (1 : ℝ) / 2 by norm_num, ← Real.sqrt_eq_rpow]
    rw [hrpow1, hrpow2, ← hs₀_sq] at hEL₀
    dsimp only [V₀, phiFun]
    have hmul : (s₀ + s₀ ^ (5 : ℕ)) * s₀ = pot3 ((3 : ℝ) / 2) v x₀ * s₀ := by linarith
    exact (mul_right_cancel₀ hs₀_pos.ne' hmul).symm
  let sStar : ℝ := (1 / 5 : ℝ) ^ ((1 : ℝ) / 4)
  have hsStar_pos : 0 < sStar := Real.rpow_pos_of_pos (by norm_num) _
  have hsStar4 : sStar ^ (4 : ℕ) = 1 / 5 := by
    dsimp only [sStar]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hsStar_lt_s₀ : sStar < s₀ := by
    by_contra hle
    have h4 : s₀ ^ (4 : ℕ) ≤ sStar ^ (4 : ℕ) := pow_le_pow_left₀ hs₀_pos.le (not_lt.mp hle) 4
    have hs₀4 : s₀ ^ (4 : ℕ) = (v x₀) ^ (2 : ℕ) := by
      calc s₀ ^ (4 : ℕ) = (s₀ ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
        _ = (v x₀) ^ (2 : ℕ) := by rw [hs₀_sq]
    rw [hs₀4, hsStar4] at h4
    linarith
  have hphi_lt_V₀ : phiFun sStar < V₀ := by
    rw [hV₀_eq]
    exact strictMonoOn_phiFun hsStar_pos.le hs₀_pos.le hsStar_lt_s₀
  have hba_lt_V₀ : b / a < V₀ := by
    have hpos_v32 : 0 < velSource f C (a * V₀ - b) := by
      rw [← hmic₀]
      exact Real.rpow_pos_of_pos hvx₀_pos _
    have harg_pos : 0 < a * V₀ - b := by
      by_contra hle
      have h0 := velSource_eq_zero_of_nonpos hf_zero (not_lt.mp hle) (C := C)
      linarith
    exact (div_lt_iff₀ ha).mpr (by linarith)
  let lo : ℝ := max (b / a) (phiFun sStar)
  have hlo_pos : 0 < lo := by
    have hphi_pos : 0 < phiFun sStar := by dsimp only [phiFun]; positivity
    exact lt_of_lt_of_le hphi_pos (le_max_right _ _)
  have hlo_lt_V₀ : lo < V₀ := max_lt hba_lt_V₀ hphi_lt_V₀
  -- Step 3: Using continuity on {0}ᶜ and decay at ∞, every t ∈ Ioo lo V₀ is attained by pot3 (3/2) v
  have hV_cont : ContinuousOn (pot3 ((3 : ℝ) / 2) v) ({(0 : X3)}ᶜ) :=
    continuousOn_pot3_compl_zero hv2 hg_anti hg_nn hvg
  rcases pot3_decay_at_infinity hv2 hg_anti hg_nn hvg lo hlo_pos with ⟨R_dec, hR_dec, hdec⟩
  let t₁ : ℝ := max 2 (R_dec / ‖x₀‖)
  have ht₁_ge1 : (1 : ℝ) ≤ t₁ := le_trans (by norm_num) (le_max_left _ _)
  have hx₀_norm_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
  have hVt₁_lt : pot3 ((3 : ℝ) / 2) v (t₁ • x₀) < lo := by
    refine hdec (t₁ • x₀) ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have h1 : R_dec / ‖x₀‖ ≤ t₁ := le_max_right _ _
    have := (div_le_iff₀ hx₀_norm_pos).mp h1
    linarith
  have hray_cont : ContinuousOn (fun s : ℝ => pot3 ((3 : ℝ) / 2) v (s • x₀)) (Set.Icc (1 : ℝ) t₁) := by
    refine hV_cont.comp (continuous_id.smul continuous_const).continuousOn ?_
    intro s hs h0
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
    exact (smul_ne_zero hs_pos.ne' hx₀_ne) h0
  have hattain : ∀ t ∈ Set.Ioo lo V₀, ∃ x : X3, x ≠ 0 ∧ pot3 ((3 : ℝ) / 2) v x = t := by
    intro t ht
    have hmem : t ∈ Set.Icc (pot3 ((3 : ℝ) / 2) v (t₁ • x₀)) (pot3 ((3 : ℝ) / 2) v ((1 : ℝ) • x₀)) := by
      rw [one_smul]
      exact ⟨le_trans hVt₁_lt.le ht.1.le, ht.2.le⟩
    rcases intermediate_value_Icc' ht₁_ge1 hray_cont hmem with ⟨s, hs, hEq⟩
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
    exact ⟨s • x₀, smul_ne_zero hs_pos.ne' hx₀_ne, hEq⟩
  -- Step 4: On Ioo lo V₀, velSource f C (a * t - b) = hFun t
  have hG_eq_h : ∀ t ∈ Set.Ioo lo V₀, velSource f C (a * t - b) = hFun t := by
    intro t ht
    rcases hattain t ht with ⟨xt, hxt_ne, hVxt⟩
    have ht_pos : 0 < t := lt_trans hlo_pos ht.1
    have hba_lt_t : b / a < t := lt_of_le_of_lt (le_max_left _ _) ht.1
    by_contra hne
    let ε : ℝ := |velSource f C (a * t - b) - hFun t| / 2
    have hε : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) two_pos
    have hG_cont : Continuous (fun V : ℝ => velSource f C (a * V - b)) :=
      (continuous_velSource hf_cont hf_zero).comp ((continuous_const.mul continuous_id).sub continuous_const)
    rcases (Metric.continuousAt_iff.mp hG_cont.continuousAt) ε hε with ⟨η₁, hη₁, hη₁_close⟩
    have hh_contAt : ContinuousAt hFun t :=
      continuousOn_hFun.continuousAt (Ici_mem_nhds ht_pos)
    rcases (Metric.continuousAt_iff.mp hh_contAt) ε hε with ⟨η₂, hη₂, hη₂_close⟩
    let η : ℝ := min (min η₁ η₂) (t - b / a)
    have hη_pos : 0 < η := lt_min (lt_min hη₁ hη₂) (by linarith)
    have hV_contAt : ContinuousAt (pot3 ((3 : ℝ) / 2) v) xt :=
      hV_cont.continuousAt ((isOpen_compl_singleton).mem_nhds hxt_ne)
    rcases (Metric.continuousAt_iff.mp hV_contAt) η hη_pos with ⟨r, hr, hr_close⟩
    have hball_pos : 0 < volume (Metric.ball xt r) := Metric.measure_ball_pos volume xt hr
    have hex : ∃ y ∈ Metric.ball xt r,
        (v y + (v y) ^ ((4 : ℝ) - 1) = pot3 ((3 : ℝ) / 2) v y * (v y) ^ (((3 : ℝ) / 2) - 1)) ∧
        ((v y) ^ ((3 : ℝ) / 2) = velSource f C (a * pot3 ((3 : ℝ) / 2) v y - b)) := by
      by_contra hall
      push Not at hall
      have hae : ∀ᵐ y : X3 ∂volume,
          (v y + (v y) ^ ((4 : ℝ) - 1) = pot3 ((3 : ℝ) / 2) v y * (v y) ^ (((3 : ℝ) / 2) - 1)) ∧
          ((v y) ^ ((3 : ℝ) / 2) = velSource f C (a * pot3 ((3 : ℝ) / 2) v y - b)) :=
        hEL_v.and hmic_v
      have hnull : volume (Metric.ball xt r) = 0 := by
        refine measure_mono_null (t := {y : X3 | ¬ ((v y + (v y) ^ ((4 : ℝ) - 1) =
          pot3 ((3 : ℝ) / 2) v y * (v y) ^ (((3 : ℝ) / 2) - 1)) ∧
          ((v y) ^ ((3 : ℝ) / 2) = velSource f C (a * pot3 ((3 : ℝ) / 2) v y - b)))}) ?_ (ae_iff.mp hae)
        intro y hy hgood
        exact hall y hy hgood.1 hgood.2
      exact hball_pos.ne' hnull
    rcases hex with ⟨y, hy_ball, hELy, hmicy⟩
    have hVy_close : |pot3 ((3 : ℝ) / 2) v y - t| < η := by
      rw [← hVxt]
      simpa [Real.dist_eq] using hr_close hy_ball
    have hba_lt_Vy : b / a < pot3 ((3 : ℝ) / 2) v y := by
      have h1 : η ≤ t - b / a := min_le_right _ _
      linarith [(abs_lt.mp hVy_close).1]
    have harg_pos : 0 < a * pot3 ((3 : ℝ) / 2) v y - b := by
      have := (div_lt_iff₀ ha).mp hba_lt_Vy
      linarith
    have hG_pos : 0 < velSource f C (a * pot3 ((3 : ℝ) / 2) v y - b) :=
      velSource_pos_of_pos hf_cont hf_pos hf_zero hC harg_pos
    have hvy_pos : 0 < v y := by
      have hnn := hv_nn y
      by_contra hle
      have h0 : v y = 0 := le_antisymm (not_lt.mp hle) hnn
      rw [h0, Real.zero_rpow (by norm_num)] at hmicy
      linarith
    -- From EL at y: pot3 (3/2) v y = phiFun (sqrt (v y)), so hFun (pot3 (3/2) v y) = (v y)^(3/2)
    have hhy_eq : hFun (pot3 ((3 : ℝ) / 2) v y) = (v y) ^ ((3 : ℝ) / 2) := by
      let sy : ℝ := Real.sqrt (v y)
      have hsy_pos : 0 < sy := Real.sqrt_pos.mpr hvy_pos
      have hsy_sq : sy ^ (2 : ℕ) = v y := Real.sq_sqrt hvy_pos.le
      have hVy_phi : pot3 ((3 : ℝ) / 2) v y = phiFun sy := by
        have hr1 : (v y) ^ ((4 : ℝ) - 1) = sy ^ (6 : ℕ) := by
          rw [show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← hsy_sq]; ring
        have hr2 : (v y) ^ (((3 : ℝ) / 2) - 1) = sy := by
          rw [show ((3 : ℝ) / 2) - 1 = (1 : ℝ) / 2 by norm_num, ← Real.sqrt_eq_rpow]
        rw [hr1, hr2, ← hsy_sq] at hELy
        dsimp only [phiFun]
        exact (mul_right_cancel₀ hsy_pos.ne' (by linarith : (sy + sy ^ (5 : ℕ)) * sy = pot3 ((3 : ℝ) / 2) v y * sy)).symm
      rw [hVy_phi, hFun_phiFun hsy_pos.le]
      rw [show sy = (v y) ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow (v y), ← Real.rpow_natCast,
        ← Real.rpow_mul hvy_pos.le]
      norm_num
    have hGy_eq_hy : velSource f C (a * pot3 ((3 : ℝ) / 2) v y - b) = hFun (pot3 ((3 : ℝ) / 2) v y) := by
      rw [hhy_eq, hmicy]
    have h1 : |velSource f C (a * pot3 ((3 : ℝ) / 2) v y - b) - velSource f C (a * t - b)| < ε := by
      have hdist : dist (pot3 ((3 : ℝ) / 2) v y) t < η₁ := by
        rw [Real.dist_eq]
        exact lt_of_lt_of_le hVy_close (le_trans (min_le_left _ _) (min_le_left _ _))
      simpa [Real.dist_eq] using hη₁_close hdist
    have h2 : |hFun (pot3 ((3 : ℝ) / 2) v y) - hFun t| < ε := by
      have hdist : dist (pot3 ((3 : ℝ) / 2) v y) t < η₂ := by
        rw [Real.dist_eq]
        exact lt_of_lt_of_le hVy_close (le_trans (min_le_left _ _) (min_le_right _ _))
      simpa [Real.dist_eq] using hη₂_close hdist
    have htri : |velSource f C (a * t - b) - hFun t| ≤
        |velSource f C (a * pot3 ((3 : ℝ) / 2) v y - b) - velSource f C (a * t - b)| +
        |hFun (pot3 ((3 : ℝ) / 2) v y) - hFun t| := by
      rw [← hGy_eq_hy]
      calc |velSource f C (a * t - b) - hFun t|
          = |(velSource f C (a * t - b) - velSource f C (a * pot3 ((3 : ℝ) / 2) v y - b)) +
              (velSource f C (a * pot3 ((3 : ℝ) / 2) v y - b) - hFun t)| := by congr 1; ring
        _ ≤ |velSource f C (a * t - b) - velSource f C (a * pot3 ((3 : ℝ) / 2) v y - b)| +
            |velSource f C (a * pot3 ((3 : ℝ) / 2) v y - b) - hFun t| := abs_add_le _ _
        _ = |velSource f C (a * pot3 ((3 : ℝ) / 2) v y - b) - velSource f C (a * t - b)| +
            |velSource f C (a * pot3 ((3 : ℝ) / 2) v y - b) - hFun t| := by rw [abs_sub_comm]
    dsimp only [ε] at *; linarith
  -- Step 5: Strict convexity of velSource vs strict concavity of hFun on Ioo lo V₀
  let V₁ : ℝ := lo + (V₀ - lo) / 4
  let V₃ : ℝ := lo + 3 * (V₀ - lo) / 4
  let V₂ : ℝ := (V₁ + V₃) / 2
  have hV₁_mem : V₁ ∈ Set.Ioo lo V₀ := ⟨by dsimp only [V₁]; linarith only [hlo_lt_V₀], by dsimp only [V₁]; linarith only [hlo_lt_V₀]⟩
  have hV₃_mem : V₃ ∈ Set.Ioo lo V₀ := ⟨by dsimp only [V₃]; linarith only [hlo_lt_V₀], by dsimp only [V₃]; linarith only [hlo_lt_V₀]⟩
  have hV₂_mem : V₂ ∈ Set.Ioo lo V₀ := ⟨by dsimp only [V₂, V₁, V₃]; linarith only [hlo_lt_V₀], by dsimp only [V₂, V₁, V₃]; linarith only [hlo_lt_V₀]⟩
  have hV₁₃ : V₁ < V₃ := by dsimp only [V₁, V₃]; linarith only [hlo_lt_V₀]
  have hU₁_pos : 0 < a * V₁ - b := by
    have h1 : b / a < V₁ := lt_of_le_of_lt (le_max_left _ _) hV₁_mem.1
    have h2 := (div_lt_iff₀ ha).mp h1
    linarith only [h2]
  have hU₁₃ : a * V₁ - b < a * V₃ - b := sub_lt_sub_right (mul_lt_mul_of_pos_left hV₁₃ ha) b
  have hconv := velSource_midpoint_strictConvex hf_cont hf_anti hf_pos hf_zero hC hU₁_pos hU₁₃
  have hmidU : ((a * V₁ - b) + (a * V₃ - b)) / 2 = a * V₂ - b := by dsimp only [V₂]; ring
  rw [hmidU] at hconv
  have hconc := hFun_midpoint_strictConcave (lt_of_le_of_lt (le_max_right _ _) hV₁_mem.1) hV₁₃
  rw [hG_eq_h V₁ hV₁_mem, hG_eq_h V₂ hV₂_mem, hG_eq_h V₃ hV₃_mem] at hconv
  change (hFun V₁ + hFun V₃) / 2 < hFun V₂ at hconc
  linarith only [hconv, hconc]

end TfcTf128Aux

theorem Conjectures.Tfc.Tf128 : (by
    classical
    exact
    let N : ℕ := 3; let α : ℝ := 1;
    ∀ (p q : ℝ), ((p = 3/2 ∧ q = 4) ∨ (p = 6 ∧ q = 10)) →
    let X := EuclideanSpace ℝ (Fin N);
    let K : X → ℝ := fun z => if z = 0 then 0 else
      Real.Gamma (((N : ℝ) - α) / 2) /
        (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
    let potential : (X → ℝ) → X → ℝ := fun u x =>
      ∫ y : X, K (x-y) * |u y|^p;
    let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
    let C : (X → ℝ) → ℝ := fun u =>
      (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
    let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
    let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
    let admissible : (X → ℝ) → Prop := fun u =>
      MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
        ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
    let ground : (X → ℝ) → Prop := fun u =>
      admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
      (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
      (∀ w, admissible w → E u ≤ E w);
    ∀ u : X → ℝ, ground u →
      ¬ ∃ (f : ℝ → ℝ) (C a b : ℝ),
        Continuous f ∧ StrictAntiOn f (Set.Iio 0) ∧ (∀ e < 0, 0 < f e) ∧
        (∀ e, 0 ≤ e → f e = 0) ∧ 0 < C ∧ 0 < a ∧
        (∀ᵐ x ∂MeasureTheory.volume, (u x)^p = C*(∫ v : X, f (‖v‖^2/2 - (a*potential u x-b))))) := by
  classical
  dsimp only
  intro p q hpq u hground hEx
  rcases hground with ⟨⟨hu2, huq, hunz, huP⟩, hunn, huEL, humin⟩
  rcases hEx with ⟨f, C, a, b, hf_cont, hf_anti, hf_pos, hf_zero, hC, ha, hmic⟩
  rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact TfcTf128Aux.case_p32_q4 hu2 huq hunz huP hunn huEL humin
      hf_cont hf_anti hf_pos hf_zero hC ha hmic
  · exact TfcTf128Aux.case_p6_q10 hu2 huq hunz huP hunn huEL humin
      hf_cont hf_zero hmic

end
