import Mathlib

open MeasureTheory Set

namespace PrimeBoxMesh

-- Isolate one affine coordinate. The other coordinates range over a cube of volume one.
private lemma fiberBound {k : ℕ} (i : Fin k) (f : (Fin k → ℝ) → ℝ)
    (hf : Continuous f) (hstep : ∀ z t, f (Function.update z i t) = f z - z i + t)
    (b δ : ℝ) :
    volume {z : Fin k → ℝ | (∀ j, 0 ≤ z j ∧ z j ≤ 1) ∧ |f z - b| ≤ δ} ≤
      ENNReal.ofReal (2*δ) := by
  classical
  cases k with
  | zero => exact Fin.elim0 i
  | succ m =>
    let E := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) i).symm
    let U := Icc (0 : Fin m → ℝ) 1
    let A := {z : Fin (m+1) → ℝ | (∀ j, 0 ≤ z j ∧ z j ≤ 1) ∧ |f z - b| ≤ δ}
    have hA : MeasurableSet A := by
      unfold A
      rw [ofPred_and]
      apply MeasurableSet.inter
      · rw [ofPred_forall]
        exact MeasurableSet.iInter fun j => measurableSet_Icc.preimage (measurable_pi_apply j)
      · exact measurableSet_le (hf.sub continuous_const).abs.measurable measurable_const
    have he : MeasurePreserving E :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) i).symm
    have hval (t : ℝ) (y : Fin m → ℝ) : E (t,y) = i.insertNth t y := rfl
    have hU : volume U = 1 := by
      simp [U, Real.volume_Icc_pi]
    change volume A ≤ _
    rw [← he.measure_preimage hA.nullMeasurableSet]
    change (volume.prod volume) (E ⁻¹' A) ≤ _
    rw [Measure.prod_apply_symm (hA.preimage he.measurable)]
    refine le_trans (b := ∫⁻ y : Fin m → ℝ, U.indicator (fun _ => ENNReal.ofReal (2*δ)) y) ?_ ?_
    · apply lintegral_mono
      intro y
      by_cases hy : y ∈ U
      · rw [indicator_of_mem hy]
        let c := b - f (E (0,y))
        refine (measure_mono (t := Icc (c-δ) (c+δ)) ?_).trans ?_
        · intro t ht
          have ht' : |f (E (t,y)) - b| ≤ δ := ht.2
          have h := hstep (E (0,y)) t
          rw [hval, Fin.update_insertNth, Fin.insertNth_apply_same, ← hval, ← hval] at h
          rw [h] at ht'
          rw [mem_Icc]
          dsimp [c]
          constructor <;> linarith [abs_le.mp ht' |>.1, abs_le.mp ht' |>.2]
        · rw [Real.volume_Icc, show c+δ-(c-δ) = 2*δ by ring]
      · rw [indicator_of_notMem hy]
        refine le_trans (measure_mono (t := (∅ : Set ℝ)) ?_) (by simp)
        intro t ht
        have h (j : Fin m) : 0 ≤ y j ∧ y j ≤ 1 := by
          have hj : 0 ≤ E (t,y) (i.succAbove j) ∧ E (t,y) (i.succAbove j) ≤ 1 :=
            ht.1 (i.succAbove j)
          rwa [hval, Fin.insertNth_apply_succAbove] at hj
        exact hy ⟨fun j => (h j).1, fun j => (h j).2⟩
    · rw [lintegral_indicator_const (show MeasurableSet U from measurableSet_Icc), hU, mul_one]

private noncomputable def liftZ {k : ℕ} (z : Fin k → ℝ) : Fin (k+1) → ℝ :=
  Fin.snoc z (1-∑ i, z i)

private lemma continuous_coord {k : ℕ} (j : Fin (k+1)) :
    Continuous (fun z : Fin k → ℝ => liftZ z j) := by
  cases j using Fin.lastCases with
  | last =>
    simp only [liftZ, Fin.snoc_last]
    fun_prop
  | cast i =>
    simp only [liftZ, Fin.snoc_castSucc]
    exact continuous_apply i

private lemma shortStrip {k : ℕ} (S : Finset (Fin (k+1)))
    (hs : S.Nonempty) (hl : Fin.last k ∉ S) (b δ : ℝ) :
    volume {z : Fin k → ℝ | (∀ j, 0 ≤ z j ∧ z j ≤ 1) ∧
      |(∑ j ∈ S, liftZ z j)-b| ≤ δ} ≤ ENNReal.ofReal (2*δ) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i : Fin k, i.castSucc ∈ S := by
    obtain ⟨j,hj⟩ := hs
    cases j using Fin.lastCases with
    | last => exact (hl hj).elim
    | cast i => exact ⟨i,hj⟩
  refine fiberBound i (fun z => ∑ j ∈ S, liftZ z j)
    (continuous_finsetSum _ fun j _ => continuous_coord j) ?_ b δ
  intro z t
  have hrest : ∑ j ∈ S.erase i.castSucc, liftZ (Function.update z i t) j =
      ∑ j ∈ S.erase i.castSucc, liftZ z j := by
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hne, hj'⟩ := Finset.mem_erase.mp hj
    cases j using Fin.lastCases with
    | last => exact (hl hj').elim
    | cast a =>
      have ha : a ≠ i := fun e => hne (congrArg Fin.castSucc e)
      simp only [liftZ, Fin.snoc_castSucc, Function.update_of_ne ha]
  rw [← Finset.sum_erase_add _ _ hi, ← Finset.sum_erase_add S (liftZ z) hi, hrest]
  simp only [liftZ, Fin.snoc_castSucc, Function.update_self, add_sub_cancel_right]

-- If the last coordinate is present, pass to the complement using the sum-one constraint.
private lemma wallStrip {k : ℕ} (S : Finset (Fin (k+1))) (b δ : ℝ)
    (hs : S.Nonempty) (hne : S ≠ Finset.univ) :
    volume {z : Fin k → ℝ | (∀ j, 0 ≤ z j ∧ z j ≤ 1) ∧
      |(∑ j ∈ S, liftZ z j)-b| ≤ δ} ≤ ENNReal.ofReal (2*δ) := by
  classical
  by_cases hl : Fin.last k ∈ S
  · have hc : Sᶜ.Nonempty := by
      by_contra h
      apply hne
      ext i
      simp only [Finset.mem_univ, iff_true]
      by_contra hi
      exact h ⟨i, Finset.mem_compl.mpr hi⟩
    refine le_trans (measure_mono ?_) (shortStrip Sᶜ hc (Finset.notMem_compl.mpr hl) (1-b) δ)
    intro z hz
    refine ⟨hz.1, ?_⟩
    have htotal : ∑ i, liftZ z i = 1 := by
      rw [Fin.sum_univ_castSucc]
      simp [liftZ]
    have h := Finset.sum_add_sum_compl S (liftZ z)
    rw [htotal] at h
    rw [show (∑ i ∈ Sᶜ, liftZ z i) - (1-b) = -((∑ i ∈ S, liftZ z i)-b) by linarith, abs_neg]
    exact hz.2
  · exact shortStrip S hs hl b δ

end PrimeBoxMesh

open PrimeBoxMesh

theorem Conjectures.Goldbach.AlpogeWangPrimeBoxTaggedMeshTotalMeasure : (by
  classical
  exact
    let lift := fun (k : ℕ) (z : Fin k → ℝ) =>
      Fin.snoc z (1-∑ i, z i)
    ∀ (k J : ℕ) (h : ℝ) (l u : Fin J → Fin (k+1) → ℝ)
        (W : Finset (Finset (Fin (k+1)) × ℚ)),
      0 ≤ h → (∀ j i, l j i ≤ u j i ∧ u j i-l j i ≤ h) →
      (∀ wall ∈ W, wall.1.Nonempty ∧ wall.1 ≠ Finset.univ) →
      let tagged := {z : Fin k → ℝ |
        (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧ ∃ j : Fin J,
          (∀ i, lift k z i ∈ Set.Icc (l j i-2*h) (u j i+2*h)) ∧
          ∃ wall ∈ W, ∃ y : Fin (k+1) → ℝ,
            (∀ i, y i ∈ Set.Icc (l j i-2*h) (u j i+2*h)) ∧
            (∑ i ∈ wall.1, y i) = (wall.2 : ℝ)}
      MeasurableSet tagged ∧ MeasureTheory.volume tagged ≤
        ENNReal.ofReal (10*h*(∑ wall ∈ W, (wall.1.card : ℝ)))) := by

  classical
  intro lift k J h l u W hh hwidth hW tagged
  constructor
  · unfold tagged
    rw [ofPred_and, ofPred_exists, ofPred_forall]
    refine MeasurableSet.inter (MeasurableSet.iInter fun i =>
      measurableSet_Icc.preimage (measurable_pi_apply i)) (MeasurableSet.iUnion fun j => ?_)
    rw [ofPred_and, ofPred_forall]
    refine MeasurableSet.inter (MeasurableSet.iInter fun i =>
      measurableSet_Icc.preimage (continuous_coord i).measurable) ?_
    exact MeasurableSet.const _
  · let strip := fun wall : Finset (Fin (k+1)) × ℚ =>
      {z : Fin k → ℝ | (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧
        |(∑ i ∈ wall.1, liftZ z i)-(wall.2 : ℝ)| ≤ 5*h*(wall.1.card : ℝ)}
    have cover : tagged ⊆ ⋃ wall ∈ W, strip wall := by
      rintro z ⟨hc, j, hz, wall, hw, y, hy, he⟩
      refine mem_iUnion₂.mpr ⟨wall, hw, hc, ?_⟩
      rw [← he, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hd (i : Fin (k+1)) : |liftZ z i - y i| ≤ 5*h := by
        have hz' : liftZ z i ∈ Icc (l j i-2*h) (u j i+2*h) := hz i
        rw [abs_le]
        constructor <;> linarith [hz'.1, hz'.2, (hy i).1, (hy i).2, (hwidth j i).2]
      calc
        _ ≤ ∑ _i ∈ wall.1, 5*h := Finset.sum_le_sum fun i _ => hd i
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    refine (measure_mono cover).trans ((measure_biUnion_finset_le _ _).trans ?_)
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
    refine Finset.sum_le_sum fun wall hw => ?_
    refine (wallStrip wall.1 (wall.2 : ℝ) (5*h*(wall.1.card : ℝ))
      (hW wall hw).1 (hW wall hw).2).trans ?_
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))
