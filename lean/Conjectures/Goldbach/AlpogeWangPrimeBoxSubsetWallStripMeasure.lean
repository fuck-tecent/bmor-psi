import Mathlib

open Finset MeasureTheory

namespace AlpogeWangPrimeBoxSubsetWallStripMeasureAux

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_cons_self a s)
    have hfs : Continuous (fun x => ∑ i ∈ s, f i x) :=
      ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    have hfun : (fun x => ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x => f a x + ∑ i ∈ s, f i x := by
      funext x
      exact Finset.sum_cons ha
    rw [hfun]
    exact hfa.add hfs

private lemma isClosed_region (k : ℕ) (S : Finset (Fin (k + 1))) (b δ : ℝ) :
    IsClosed {z : Fin k → ℝ |
      (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧
      |(∑ i ∈ S, Fin.snoc z (1 - ∑ j, z j) i) - b| ≤ δ} := by
  have hcoord : ∀ i : Fin (k + 1),
      Continuous (fun z : Fin k → ℝ => Fin.snoc (α := fun _ => ℝ) z (1 - ∑ j, z j) i) := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.snoc_last]
      exact continuous_const.sub (continuous_finset_sum_real Finset.univ _ fun j _ => continuous_apply j)
    · intro j
      simp only [Fin.snoc_castSucc]
      exact continuous_apply j
  have hsum_cont : Continuous (fun z : Fin k → ℝ =>
      |(∑ i ∈ S, Fin.snoc (α := fun _ => ℝ) z (1 - ∑ j, z j) i) - b|) :=
    ((continuous_finset_sum_real S _ fun i _ => hcoord i).sub continuous_const).abs
  have hbox : IsClosed {z : Fin k → ℝ | ∀ i, 0 ≤ z i ∧ z i ≤ 1} := by
    have heq : {z : Fin k → ℝ | ∀ i, 0 ≤ z i ∧ z i ≤ 1} =
        ⋂ i : Fin k, (fun z : Fin k → ℝ => z i) ⁻¹' Set.Icc (0 : ℝ) 1 := by
      ext z
      simp [Set.mem_Icc]
    rw [heq]
    exact isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)
  have hstrip : IsClosed {z : Fin k → ℝ |
      |(∑ i ∈ S, Fin.snoc (α := fun _ => ℝ) z (1 - ∑ j, z j) i) - b| ≤ δ} :=
    isClosed_le hsum_cont continuous_const
  exact hbox.inter hstrip

private lemma exists_pivot_decomp (m : ℕ) (S : Finset (Fin (m + 2))) (b : ℝ)
    (hSne : S.Nonempty) (hSuniv : S ≠ Finset.univ) :
    ∃ (i₀ : Fin (m + 1)) (h : (Fin m → ℝ) → ℝ),
      ∀ (t : ℝ) (y : Fin m → ℝ),
        |(∑ i ∈ S, Fin.snoc (α := fun _ => ℝ) (i₀.insertNth t y)
            (1 - ∑ j, i₀.insertNth t y j) i) - b| = |t - h y| := by
  let T : Finset (Fin (m + 1)) := Finset.univ.filter (fun j => j.castSucc ∈ S)
  have hsplit : ∀ z : Fin (m + 1) → ℝ,
      ∑ i ∈ S, Fin.snoc (α := fun _ => ℝ) z (1 - ∑ j, z j) i =
        (∑ j ∈ T, z j) + (if Fin.last (m + 1) ∈ S then 1 - ∑ j, z j else 0) := by
    intro z
    rw [← Finset.sum_filter_add_sum_filter_not S (fun i => i = Fin.last (m + 1))]
    rw [add_comm]
    congr 1
    · refine (Finset.sum_nbij (fun j : Fin (m + 1) => j.castSucc) ?_ ?_ ?_ ?_).symm
      · intro j hj
        have hjS : j.castSucc ∈ S := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨hjS, Fin.castSucc_ne_last j⟩
      · intro j₁ _ j₂ _ heq
        exact Fin.castSucc_inj.mp heq
      · intro i hi
        obtain ⟨hiS, hine⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
        refine Fin.lastCases (fun _ h => absurd rfl h) (fun j hj _ => ?_) i hiS hine
        exact ⟨j, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩), rfl⟩
      · intro j _
        simp only [Fin.snoc_castSucc]
    · by_cases hlast : Fin.last (m + 1) ∈ S
      · have hfilt : S.filter (fun i => i = Fin.last (m + 1)) = {Fin.last (m + 1)} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hlast, h⟩⟩
        rw [hfilt, Finset.sum_singleton, Fin.snoc_last]
        split_ifs
        rfl
      · have hfilt : S.filter (fun i => i = Fin.last (m + 1)) = ∅ := by
          ext i
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hi heq
          exact hlast (heq ▸ hi)
        rw [hfilt, Finset.sum_empty]
        split_ifs
        rfl
  have hsum_erase_succAbove : ∀ (A : Finset (Fin (m + 1))) (i₀ : Fin (m + 1))
      (t : ℝ) (y : Fin m → ℝ), i₀ ∈ A →
      ∑ j ∈ A, i₀.insertNth t y j =
        t + ∑ r ∈ Finset.univ.filter (fun r : Fin m => i₀.succAbove r ∈ A), y r := by
    intro A i₀ t y hi₀
    rw [← Finset.add_sum_erase A _ hi₀, Fin.insertNth_apply_same]
    congr 1
    refine (Finset.sum_nbij (fun r : Fin m => i₀.succAbove r) ?_ ?_ ?_ ?_).symm
    · intro r hr
      have hrA : i₀.succAbove r ∈ A := (Finset.mem_filter.mp hr).2
      exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne i₀ r, hrA⟩
    · intro r₁ _ r₂ _ heq
      exact Fin.succAbove_right_injective heq
    · intro j hj
      obtain ⟨hj_ne, hjA⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hj)
      obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hj_ne
      exact ⟨r, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hjA⟩), rfl⟩
    · intro r _
      exact (Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i₀ t y r).symm
  by_cases hlast : Fin.last (m + 1) ∈ S
  · have hTc_ne : Tᶜ.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hSuniv
      ext i
      simp only [Finset.mem_univ, iff_true]
      refine Fin.lastCases hlast (fun j => ?_) i
      by_contra hnot
      have hjc : j ∈ Tᶜ := by
        simp only [T, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hnot
      rw [hempty] at hjc
      exact Finset.notMem_empty j hjc
    obtain ⟨i₀, hi₀⟩ := hTc_ne
    let R : Finset (Fin m) := Finset.univ.filter (fun r => i₀.succAbove r ∈ Tᶜ)
    refine ⟨i₀, fun y => 1 - b - ∑ r ∈ R, y r, fun t y => ?_⟩
    rw [hsplit]
    split_ifs
    have hcomp : (∑ j ∈ T, i₀.insertNth t y j) + (1 - ∑ j, i₀.insertNth t y j) =
        1 - ∑ j ∈ Tᶜ, i₀.insertNth t y j := by
      have htot := Finset.sum_add_sum_compl T (fun j => i₀.insertNth t y j)
      linarith
    rw [hcomp, hsum_erase_succAbove Tᶜ i₀ t y hi₀, ← abs_neg]
    congr 1
    ring
  · have hT_ne : T.Nonempty := by
      obtain ⟨i, hiS⟩ := hSne
      refine Fin.lastCases (fun h => absurd h hlast) (fun j hj => ?_) i hiS
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    obtain ⟨i₀, hi₀⟩ := hT_ne
    let R : Finset (Fin m) := Finset.univ.filter (fun r => i₀.succAbove r ∈ T)
    refine ⟨i₀, fun y => b - ∑ r ∈ R, y r, fun t y => ?_⟩
    rw [hsplit]
    split_ifs
    rw [add_zero, hsum_erase_succAbove T i₀ t y hi₀]
    congr 1
    ring

end AlpogeWangPrimeBoxSubsetWallStripMeasureAux

theorem Conjectures.Goldbach.AlpogeWangPrimeBoxSubsetWallStripMeasure : (by
  classical
  exact
    let lift := fun (k : ℕ) (z : Fin k → ℝ) =>
      Fin.snoc z (1-∑ i, z i)
    ∀ (k : ℕ) (S : Finset (Fin (k+1))) (b δ : ℝ),
      S.Nonempty → S ≠ Finset.univ → 0 ≤ δ →
      let region := {z : Fin k → ℝ |
        (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧
        |(∑ i ∈ S, lift k z i)-b| ≤ δ}
      MeasurableSet region ∧ MeasureTheory.volume region ≤ ENNReal.ofReal (2*δ)) := by
  dsimp only
  intro k S b δ hSne hSuniv hδ
  have hmeas : MeasurableSet {z : Fin k → ℝ |
      (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧
      |(∑ i ∈ S, Fin.snoc (α := fun _ => ℝ) z (1 - ∑ j, z j) i) - b| ≤ δ} :=
    (AlpogeWangPrimeBoxSubsetWallStripMeasureAux.isClosed_region k S b δ).measurableSet
  refine ⟨hmeas, ?_⟩
  rcases k with _ | m
  · exfalso
    obtain ⟨i, hiS⟩ := hSne
    apply hSuniv
    ext j
    simp only [Finset.mem_univ, iff_true]
    have hij : j = i := Fin.ext (by omega)
    exact hij ▸ hiS
  obtain ⟨i₀, h, hdecomp⟩ :=
    AlpogeWangPrimeBoxSubsetWallStripMeasureAux.exists_pivot_decomp m S b hSne hSuniv
  let region : Set (Fin (m + 1) → ℝ) := {z : Fin (m + 1) → ℝ |
    (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧
    |(∑ i ∈ S, Fin.snoc (α := fun _ => ℝ) z (1 - ∑ j, z j) i) - b| ≤ δ}
  let e : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i₀
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i₀
  have hvol_eq : volume region = (volume.prod volume) (e.symm ⁻¹' region) := by
    rw [← hmp.symm.measure_preimage hmeas.nullMeasurableSet]
  have hmeas_pre : MeasurableSet (e.symm ⁻¹' region) := hmeas.preimage e.symm.measurable
  rw [show volume {z : Fin (m + 1) → ℝ |
      (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧
      |(∑ i ∈ S, Fin.snoc (α := fun _ => ℝ) z (1 - ∑ j, z j) i) - b| ≤ δ} = volume region from rfl]
  rw [hvol_eq, Measure.prod_apply_symm hmeas_pre]
  let Q : Set (Fin m → ℝ) := Set.univ.pi (fun _ : Fin m => Set.Icc (0 : ℝ) 1)
  have hQ_meas : MeasurableSet Q :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hQ_vol : volume Q = 1 := by
    dsimp only [Q]
    rw [MeasureTheory.volume_pi, Measure.pi_pi]
    simp [Real.volume_Icc]
  have hslice_le : ∀ y : Fin m → ℝ,
      volume ((fun t : ℝ => (t, y)) ⁻¹' (e.symm ⁻¹' region)) ≤
        Q.indicator (fun _ => ENNReal.ofReal (2 * δ)) y := by
    intro y
    by_cases hyQ : y ∈ Q
    · rw [Set.indicator_of_mem hyQ]
      have hsub : ((fun t : ℝ => (t, y)) ⁻¹' (e.symm ⁻¹' region)) ⊆ Set.Icc (h y - δ) (h y + δ) := by
        intro t ht
        have hmem : i₀.insertNth t y ∈ region := ht
        have hstrip : |t - h y| ≤ δ := by
          rw [← hdecomp t y]
          exact hmem.2
        rw [abs_le] at hstrip
        exact ⟨by linarith, by linarith⟩
      calc volume ((fun t : ℝ => (t, y)) ⁻¹' (e.symm ⁻¹' region))
          ≤ volume (Set.Icc (h y - δ) (h y + δ)) := measure_mono hsub
        _ = ENNReal.ofReal ((h y + δ) - (h y - δ)) := Real.volume_Icc
        _ = ENNReal.ofReal (2 * δ) := by ring_nf
    · rw [Set.indicator_of_notMem hyQ]
      have hempty : ((fun t : ℝ => (t, y)) ⁻¹' (e.symm ⁻¹' region)) = ∅ := by
        ext t
        simp only [Set.mem_empty_iff_false, iff_false]
        intro ht
        have hmem : i₀.insertNth t y ∈ region := ht
        apply hyQ
        intro r _
        have hbox := hmem.1 (i₀.succAbove r)
        rw [Fin.insertNth_apply_succAbove] at hbox
        exact hbox
      rw [hempty, measure_empty]
  calc ∫⁻ y, volume ((fun t : ℝ => (t, y)) ⁻¹' (e.symm ⁻¹' region)) ∂volume
      ≤ ∫⁻ y, Q.indicator (fun _ => ENNReal.ofReal (2 * δ)) y ∂volume :=
        lintegral_mono hslice_le
    _ = ENNReal.ofReal (2 * δ) * volume Q := lintegral_indicator_const hQ_meas _
    _ = ENNReal.ofReal (2 * δ) := by rw [hQ_vol, mul_one]
