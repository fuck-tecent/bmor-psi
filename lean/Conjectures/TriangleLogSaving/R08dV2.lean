import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.TriangleLogSaving.R08dV2 : (∀ (ε : ℝ), 0 < ε →
  ∃ K0 : ℝ, 10 ≤ K0 ∧
    ∀ (K Llen ER : ℝ) (ES Eshift : ℝ → ℝ),
      K0 ≤ K → 0 < Llen → 0 < ER →
      (∀ τ0 : ℝ, 0 ≤ ES τ0 ∧ 0 ≤ Eshift τ0) →
      MeasurableSet {τ0 ∈ Set.Icc (0 : ℝ) Llen | ES τ0 ≤ ε * ER} →
      MeasurableSet {τ0 ∈ Set.Icc (0 : ℝ) Llen | Eshift τ0 ≤ ε * ER} →
      (MeasureTheory.volume {τ0 ∈ Set.Icc (0 : ℝ) Llen | ES τ0 ≤ ε * ER}).toReal
        ≥ (1 - ε / 2) * Llen →
      (MeasureTheory.volume {τ0 ∈ Set.Icc (0 : ℝ) Llen | Eshift τ0 ≤ ε * ER}).toReal
        ≥ (1 - ε / 2) * Llen →
      ε < 1 →
      ∃ τ0 ∈ Set.Icc (0 : ℝ) Llen, ES τ0 ≤ ε * ER ∧ Eshift τ0 ≤ ε * ER) := by
  intro ε hε
  refine ⟨10, le_rfl, ?_⟩
  intro K Llen ER ES Eshift _ hLlen _ _ _ hB_meas hA_vol hB_vol hε1
  set A : Set ℝ := {τ0 ∈ Set.Icc (0 : ℝ) Llen | ES τ0 ≤ ε * ER}
  set B : Set ℝ := {τ0 ∈ Set.Icc (0 : ℝ) Llen | Eshift τ0 ≤ ε * ER}
  by_contra hnone
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    exact hnone ⟨x, hxA.1, hxA.2, hxB.2⟩
  have hsub : A ∪ B ⊆ Set.Icc (0 : ℝ) Llen :=
    Set.union_subset (fun _ hx => hx.1) (fun _ hx => hx.1)
  have hvol_union : MeasureTheory.volume (A ∪ B) ≤ MeasureTheory.volume (Set.Icc (0 : ℝ) Llen) :=
    MeasureTheory.measure_mono hsub
  rw [MeasureTheory.measure_union hdisj hB_meas, Real.volume_Icc, sub_zero] at hvol_union
  have hfin_Icc : ENNReal.ofReal Llen ≠ ⊤ := ENNReal.ofReal_ne_top
  have hA_ne_top : MeasureTheory.volume A ≠ ⊤ :=
    ne_top_of_le_ne_top hfin_Icc (le_trans le_self_add hvol_union)
  have hB_ne_top : MeasureTheory.volume B ≠ ⊤ :=
    ne_top_of_le_ne_top hfin_Icc (le_trans le_add_self hvol_union)
  have htoReal : (MeasureTheory.volume A + MeasureTheory.volume B).toReal ≤
      (ENNReal.ofReal Llen).toReal :=
    ENNReal.toReal_mono hfin_Icc hvol_union
  rw [ENNReal.toReal_add hA_ne_top hB_ne_top, ENNReal.toReal_ofReal (le_of_lt hLlen)] at htoReal
  nlinarith
