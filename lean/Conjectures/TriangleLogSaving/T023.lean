import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open scoped BigOperators
open MeasureTheory Set

private def tlsLen (X a b h : ℝ) : ℝ :=
  max 0 (min (2 * X) (min a b) - max X (max (a - h) (b - h)))

private noncomputable def tlsStep (a b c : ℝ) : ℝ → ℝ :=
  (Ico a b).indicator (fun _ => c)

private lemma tlsStep_intOn (a b c X : ℝ) :
    IntegrableOn (tlsStep a b c) (Icc X (2 * X)) := by
  have hc : IntegrableOn (fun _ : ℝ => c) (Ico a b) :=
    integrableOn_const (by simp [Real.volume_Ico])
  exact (hc.integrable_indicator measurableSet_Ico).integrableOn

private lemma tlsStep_int (a b c X : ℝ) :
    (∫ y in Icc X (2 * X), tlsStep a b c y) =
      c * max 0 (min (2 * X) b - max X a) := by
  have hI : Ico a b ∩ Ico X (2 * X) = Ico (max X a) (min (2 * X) b) := by
    ext y
    simp only [mem_inter_iff, mem_Ico, max_le_iff, lt_min_iff]
    tauto
  rw [integral_Icc_eq_integral_Ico]
  simp only [tlsStep, integral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico]
  rw [hI, setIntegral_const, Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal', smul_eq_mul]
  rw [max_comm 0, mul_comm]

private lemma tlsLen_cont (X a b : ℝ) : Continuous (fun h => tlsLen X a b h) := by
  unfold tlsLen
  fun_prop

private lemma tlsStep_sq (a b h c d y : ℝ) :
    tlsStep (max (a - h) (b - h)) (min a b) (c * d) y =
      (if y < a ∧ a ≤ y + h then c else 0) * (if y < b ∧ b ≤ y + h then d else 0) := by
  have he : y ∈ Ico (max (a - h) (b - h)) (min a b) ↔
      (y < a ∧ a ≤ y + h) ∧ (y < b ∧ b ≤ y + h) := by
    simp only [mem_Ico, max_le_iff, lt_min_iff, sub_le_iff_le_add]
    tauto
  simp only [tlsStep, indicator_apply, he]
  split_ifs <;> simp_all

private lemma tlsStep_single (a h c y : ℝ) :
    tlsStep (a - h) a c y = (if y < a ∧ a ≤ y + h then c else 0) := by
  simp [tlsStep, indicator_apply, mem_Ico, and_comm]

private lemma tlsLinear (μ : Measure ℝ) (f g : ℝ → ℝ) (c d : ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ) (hd : Integrable (fun _ : ℝ => d) μ) :
    (∫ y, f y - c * g y + d ∂μ) =
      (∫ y, f y ∂μ) - c * (∫ y, g y ∂μ) + (∫ _ : ℝ, d ∂μ) := by
  calc
    _ = (∫ y, f y - c * g y ∂μ) + ∫ _ : ℝ, d ∂μ :=
      integral_add (hf.sub (hg.const_mul c)) hd
    _ = _ := by rw [integral_sub hf (hg.const_mul c), integral_const_mul]

private lemma tlsInner (X h : ℝ) (n : ℕ) (u w : Fin n → ℝ) (hX : 0 ≤ X) (hh : h ≠ 0) :
    (∫ y in Icc X (2 * X),
      ((∑ i : Fin n, if y < u i ∧ u i ≤ y + h then w i else 0) - h) ^ 2) / (h ^ 2)
      = (∑ i : Fin n, ∑ j : Fin n, w i * w j * (tlsLen X (u i) (u j) h / (h ^ 2)))
        - 2 * (∑ i : Fin n, w i * (tlsLen X (u i) (u i) h / h)) + X := by
  classical
  let μ : Measure ℝ := volume.restrict (Icc X (2 * X))
  let S (y : ℝ) := ∑ i : Fin n, if y < u i ∧ u i ≤ y + h then w i else 0
  let Q (i j : Fin n) := tlsStep (max (u i - h) (u j - h)) (min (u i) (u j)) (w i * w j)
  let R (i : Fin n) := tlsStep (u i - h) (u i) (w i)
  have hS (y : ℝ) : S y = ∑ i : Fin n, R i y := by
    simp only [S, R, tlsStep_single]
  have hS2 (y : ℝ) : S y ^ 2 = ∑ i : Fin n, ∑ j : Fin n, Q i j y := by
    simp only [S, Q, tlsStep_sq, pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hA (i j : Fin n) : Integrable (Q i j) μ :=
    tlsStep_intOn _ _ _ _
  have hB (i : Fin n) : Integrable (R i) μ :=
    tlsStep_intOn _ _ _ _
  have ha : Integrable (fun y => ∑ i : Fin n, ∑ j : Fin n, Q i j y) μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hA i j
  have hb : Integrable (fun y => ∑ i : Fin n, R i y) μ :=
    integrable_finsetSum _ fun i _ => hB i
  have hc : Integrable (fun _ : ℝ => h ^ 2) μ :=
    integrableOn_const (by simp [Real.volume_Icc])
  have hfun (y : ℝ) : (S y - h) ^ 2 =
      (∑ i : Fin n, ∑ j : Fin n, Q i j y) - (2 * h) * (∑ i : Fin n, R i y) + h ^ 2 := by
    rw [← hS2, ← hS]
    ring
  have hint : (∫ y, (S y - h) ^ 2 ∂μ) =
      (∑ i : Fin n, ∑ j : Fin n, w i * w j * tlsLen X (u i) (u j) h)
        - (2 * h) * (∑ i : Fin n, w i * tlsLen X (u i) (u i) h) + X * h ^ 2 := by
    simp_rw [hfun]
    rw [tlsLinear μ _ _ (2 * h) (h ^ 2) ha hb hc]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hA i j)]
    simp_rw [integral_finsetSum _ (fun j _ => hA _ j)]
    rw [integral_finsetSum _ (fun i _ => hB i)]
    have hq (i j : Fin n) : (∫ y, Q i j y ∂μ) = w i * w j * tlsLen X (u i) (u j) h :=
      tlsStep_int _ _ _ _
    have hr (i : Fin n) : (∫ y, R i y ∂μ) = w i * tlsLen X (u i) (u i) h := by
      change (∫ y in Icc X (2 * X), tlsStep (u i - h) (u i) (w i) y) = _
      rw [tlsStep_int]
      simp [tlsLen]
    have hconst : (∫ _ : ℝ, h ^ 2 ∂μ) = X * h ^ 2 := by
      change (∫ _ in Icc X (2 * X), h ^ 2) = _
      rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      ring
    simp_rw [hq, hr, hconst]
  change (∫ y, (S y - h) ^ 2 ∂μ) / (h ^ 2) = _
  rw [hint]
  simp_rw [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
  field_simp


theorem Conjectures.TriangleLogSaving.T023 : (∀ (X H : ℝ) (n : ℕ) (u w : Fin n → ℝ),
  1 < H → H ≤ X →
  let Lx : ℝ → ℝ → ℝ → ℝ := fun a b h =>
    max 0 (min (2 * X) (min a b) - max X (max (a - h) (b - h)))
  (∫ h in Set.Icc (1 : ℝ) H,
    (∫ y in Set.Icc X (2 * X),
      ((∑ i : Fin n, if y < u i ∧ u i ≤ y + h then w i else 0) - h) ^ 2) / (h ^ 2)
    = (∑ i : Fin n, ∑ j : Fin n, w i * w j * ∫ h in Set.Icc (1 : ℝ) H, Lx (u i) (u j) h / (h ^ 2))
      - 2 * (∑ i : Fin n, w i * ∫ h in Set.Icc (1 : ℝ) H, Lx (u i) (u i) h / h)
      + X * (H - 1)) ∧
  (∀ a b h : ℝ, X + H ≤ a → a ≤ 2 * X → X + H ≤ b → b ≤ 2 * X → 1 ≤ h → h ≤ H →
    Lx a b h = max 0 (h - |a - b|)) ∧
  (∀ a b h : ℝ, 1 ≤ h → h ≤ H →
    (a < X ∨ 2 * X + H < a ∨ b < X ∨ 2 * X + H < b) → Lx a b h = 0)) := by
  classical
  intro X H n u w Hgt HX Lx
  have hX : 0 ≤ X := by linarith
  refine ⟨?_, ?_, ?_⟩
  · let ν : Measure ℝ := volume.restrict (Icc (1 : ℝ) H)
    let A (i j : Fin n) (h : ℝ) := w i * w j * (Lx (u i) (u j) h / h ^ 2)
    let B (i : Fin n) (h : ℝ) := w i * (Lx (u i) (u i) h / h)
    have hn (h : ℝ) (hh : h ∈ Icc (1 : ℝ) H) : h ≠ 0 := by
      have := hh.1
      linarith
    have hA (i j : Fin n) : Integrable (A i j) ν := by
      apply ContinuousOn.integrableOn_Icc
      exact continuousOn_const.mul ((tlsLen_cont X (u i) (u j)).continuousOn.div
        (continuous_id.pow 2).continuousOn (fun h hh => pow_ne_zero 2 (hn h hh)))
    have hB (i : Fin n) : Integrable (B i) ν := by
      apply ContinuousOn.integrableOn_Icc
      exact continuousOn_const.mul ((tlsLen_cont X (u i) (u i)).continuousOn.div
        continuous_id.continuousOn hn)
    have ha : Integrable (fun h => ∑ i : Fin n, ∑ j : Fin n, A i j h) ν :=
      integrable_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hA i j)
    have hb : Integrable (fun h => ∑ i : Fin n, B i h) ν :=
      integrable_finsetSum _ (fun i _ => hB i)
    have hc : Integrable (fun _ : ℝ => X) ν :=
      integrableOn_const (by simp [Real.volume_Icc])
    calc
      _ = ∫ h, ((∑ i : Fin n, ∑ j : Fin n, A i j h) - 2 * (∑ i : Fin n, B i h) + X) ∂ν := by
        exact setIntegral_congr_fun measurableSet_Icc (fun h hh => tlsInner X h n u w hX (hn h hh))
      _ = _ := by
        rw [tlsLinear ν _ _ 2 X ha hb hc]
        rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hA i j)]
        simp_rw [integral_finsetSum _ (fun j _ => hA _ j)]
        rw [integral_finsetSum _ (fun i _ => hB i)]
        have hconst : (∫ _ : ℝ, X ∂ν) = X * (H - 1) := by
          change (∫ _ in Icc (1 : ℝ) H, X) = _
          rw [setIntegral_const, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_comm]
        simp only [A, B, integral_const_mul, hconst]
        rfl
  · intro a b h ha hax hb hbx hh hhH
    dsimp [Lx]
    rw [min_eq_right (le_trans (min_le_left a b) hax),
      max_eq_right (le_trans (show X ≤ a - h by linarith) (le_max_left _ _))]
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, max_eq_right (sub_le_sub_right hab h), abs_of_nonpos (sub_nonpos.mpr hab)]
      congr 1
      ring
    · rw [min_eq_right hba, max_eq_left (sub_le_sub_right hba h), abs_of_nonneg (sub_nonneg.mpr hba)]
      congr 1
      ring
  · intro a b h hh hhH hbad
    dsimp [Lx]
    apply max_eq_left
    have hu₁ := min_le_left (2 * X) (min a b)
    have hu₂ := le_trans (min_le_right (2 * X) (min a b)) (min_le_left a b)
    have hu₃ := le_trans (min_le_right (2 * X) (min a b)) (min_le_right a b)
    have hl₁ := le_max_left X (max (a - h) (b - h))
    have hl₂ := le_trans (le_max_left (a - h) (b - h)) (le_max_right X (max (a - h) (b - h)))
    have hl₃ := le_trans (le_max_right (a - h) (b - h)) (le_max_right X (max (a - h) (b - h)))
    rcases hbad with ha | ha | hb | hb <;> linarith

