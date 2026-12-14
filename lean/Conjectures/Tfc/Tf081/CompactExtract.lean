import Conjectures.Tfc.Tf081.Compact
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.Tfc.Tf086SmoothTests.Upstream.Compactness by
kamyururi (KamyuRuri), PR 10170, adapted there by mili-ux for TF086.
Here each member of the sequence has its own kernel.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/LICENSE
-/
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
open Tf086LocalProof.TF086compact
noncomputable section
namespace TF081
private theorem positive_fatou {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    {F : ℕ → Y → ℝ} {f : Y → ℝ} {M : ℝ}
    (hi : ∀ n, Integrable (F n) ν)
    (hp : ∀ n, ∀ᵐ y ∂ν, 0 ≤ F n y)
    (ht : ∀ᵐ y ∂ν, Tendsto (fun n => F n y) atTop (𝓝 (f y)))
    (hl : Tendsto (fun n => ∫ y, F n y ∂ν) atTop (𝓝 M)) :
    Integrable f ν ∧ (∫ y, f y ∂ν) ≤ M := by
  have hM := ge_of_tendsto hl (.of_forall fun n => integral_nonneg_of_ae (hp n))
  have hf : 0 ≤ᵐ[ν] f := by
    filter_upwards [ht, ae_all_iff.mpr hp] with y hy hy'
    exact ge_of_tendsto hy (.of_forall hy')
  have he : (∫⁻ y, ENNReal.ofReal (f y) ∂ν) ≤ ENNReal.ofReal M := by
    calc
      _ = ∫⁻ y, liminf (fun n => ENNReal.ofReal (F n y)) atTop ∂ν := by
        apply lintegral_congr_ae
        filter_upwards [ht] with y hy using (ENNReal.tendsto_ofReal hy).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ y, ENNReal.ofReal (F n y) ∂ν) atTop :=
        lintegral_liminf_le' (fun n => (hi n).aemeasurable.ennreal_ofReal)
      _ = ENNReal.ofReal M := by
        apply Tendsto.liminf_eq
        refine (ENNReal.tendsto_ofReal hl).congr' (.of_forall fun n => ?_)
        exact ofReal_integral_eq_lintegral_ofReal (hi n) (hp n)
  have hfi : Integrable f ν :=
    ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi n).aestronglyMeasurable) ht,
      (hasFiniteIntegral_iff_ofReal hf).mpr (he.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hf] at he
  exact ⟨hfi, (ENNReal.ofReal_le_ofReal_iff hM).mp he⟩

theorem increment_limit {a : ℕ → ℝ} (ha : ∀ n, 0<a n ∧ a n<1)
    (hat : Tendsto a atTop (𝓝 0)) {H : ℕ → ℝ → ℝ} {h : ℝ → ℝ}
    (ht : ∀ᵐ t ∂volume, Tendsto (fun n => H n t) atTop (𝓝 (h t))) :
    ∀ᵐ z ∂(volume : Measure ℝ).prod volume,
      Tendsto (fun n => Ek (a n) (H n) z) atTop (𝓝 (E h z)) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht,
    Measure.quasiMeasurePreserving_snd.ae ht] with z hz hz'
  have hal : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hat,.of_forall fun n => (ha n).1⟩
  exact (((K_limit (z.1-z.2)).comp hal).mul (hz.sub hz')).mul (hz.sub hz')

/-- A localized loss-of-mass estimate. A potential uniformly bounded from below
    and at least one outside a fixed window suffices. No global strong convergence
    of the unit vectors is assumed. -/
theorem escape_bound {H V : ℕ → ℝ → ℝ} {h v : ℝ → ℝ} {C : ℝ} {I : Set ℝ}
    {a : ℕ → ℝ} (ha : ∀ n, 0<a n ∧ a n<1)
    (hat : Tendsto a atTop (𝓝 0)) (hC : 0 ≤ C) (hI : MeasurableSet I)
    (hH : ∀ n, MemLp (H n) 2 volume)
    (hN : ∀ n, (∫ t, (H n t)^2) = 1)
    (hJ : ∀ n, Integrable (Ek (a n) (H n)) ((volume : Measure ℝ).prod volume))
    (hV : ∀ n, Integrable (fun t => V n t * (H n t)^2) volume)
    (hT : ∀ n, (∫ z, Ek (a n) (H n) z ∂(volume : Measure ℝ).prod volume) +
      (∫ t, V n t * (H n t)^2) ≤ 0)
    (hl : ∀ n, ∀ᵐ t ∂volume, 1 - C ≤ V n t ∧ (t ∉ I → 1 ≤ V n t))
    (hHt : ∀ᵐ t ∂volume, Tendsto (fun n => H n t) atTop (𝓝 (h t)))
    (hVt : ∀ᵐ t ∂volume, Tendsto (fun n => V n t) atTop (𝓝 (v t)))
    (hIt : Tendsto (fun n => ∫ t in I, (H n t)^2) atTop (𝓝 (∫ t in I, (h t)^2))) :
    MemLp h 2 volume ∧ (∫ t, (h t)^2) ≤ 1 ∧ ¬ h =ᵐ[volume] (fun _ => 0) ∧
    Integrable (E h) ((volume : Measure ℝ).prod volume) ∧
    Integrable (fun t => v t * (h t)^2) volume ∧
    (∫ z, E h z ∂(volume : Measure ℝ).prod volume) +
      (∫ t, v t * (h t)^2) ≤ (∫ t, (h t)^2) - 1 := by
  let ν : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  let J := fun n => ∫ z, Ek (a n) (H n) z ∂ν
  let W := fun (p u : ℝ → ℝ) t =>
    p t * (u t)^2 - (u t)^2 + C * I.indicator (fun s => (u s)^2) t
  have hHi (n : ℕ) := (hH n).integrable_sq
  have hWi (n : ℕ) : Integrable (W (V n) (H n)) volume :=
    ((hV n).sub (hHi n)).add (((hHi n).indicator hI).const_mul _)
  have hWp (n : ℕ) : ∀ᵐ t ∂volume, 0 ≤ W (V n) (H n) t := by
    filter_upwards [hl n] with t ht
    unfold W
    by_cases hti : t ∈ I
    · rw [indicator_of_mem hti]
      nlinarith [mul_le_mul_of_nonneg_right ht.1 (sq_nonneg (H n t))]
    · rw [indicator_of_notMem hti]
      nlinarith [mul_le_mul_of_nonneg_right (ht.2 hti) (sq_nonneg (H n t))]
  have hWe (n : ℕ) : (∫ t, W (V n) (H n) t) ≤
      C * (∫ t in I, (H n t)^2) - 1 - J n := by
    have hi : Integrable (fun t => V n t * (H n t)^2 - (H n t)^2) volume :=
      (hV n).sub (hHi n)
    unfold W
    rw [integral_add hi (((hHi n).indicator hI).const_mul C),
      integral_sub (hV n) (hHi n), integral_const_mul, integral_indicator hI, hN n]
    unfold J ν
    linarith [hT n]
  have hJp (n : ℕ) (z : ℝ × ℝ) : 0 ≤ Ek (a n) (H n) z := by
    exact Ek_nonneg (ha n) _ z
  have hJb (n : ℕ) : J n ∈ Icc 0 C := by
    refine ⟨integral_nonneg (hJp n), ?_⟩
    have hB : (∫ t in I, (H n t)^2) ≤ 1 :=
      (setIntegral_le_integral (hHi n) (.of_forall fun _ => sq_nonneg _)).trans (hN n).le
    have h0 := integral_nonneg_of_ae (hWp n)
    replace h0 := h0.trans (hWe n)
    nlinarith [mul_le_mul_of_nonneg_left hB hC]
  obtain ⟨b, hb, φ, hφ, hJt⟩ := isCompact_Icc.tendsto_subseq hJb
  have hsub := hφ.tendsto_atTop
  have hwc (n : ℕ) : (∫ t, W (V (φ n)) (H (φ n)) t) ∈ Icc (0:ℝ) C := by
    refine ⟨integral_nonneg_of_ae (hWp _), (hWe _).trans ?_⟩
    have hB : (∫ t in I, (H (φ n) t)^2) ≤ 1 :=
      (setIntegral_le_integral (hHi _) (.of_forall fun _ => sq_nonneg _)).trans (hN _).le
    linarith [(hJb (φ n)).1,mul_le_mul_of_nonneg_left hB hC]
  obtain ⟨r,_,ψ,hψ,hWt⟩ := isCompact_Icc.tendsto_subseq hwc
  have hwle : r ≤ C * (∫ t in I, (h t)^2) - 1 - b :=
    le_of_tendsto_of_tendsto' hWt
      ((((hIt.comp hsub).const_mul C).sub_const 1).sub hJt |>.comp hψ.tendsto_atTop)
      (fun n => hWe (φ (ψ n)))
  obtain ⟨hKi, hKe⟩ := positive_fatou (fun n => hJ (φ n))
    (fun n => .of_forall (hJp (φ n))) (f := E h)
    ((increment_limit ha hat hHt).mono fun _ hz => hz.comp hsub) hJt
  obtain ⟨hwi, hwe⟩ := positive_fatou (fun n => hWi (φ (ψ n)))
    (fun n => hWp (φ (ψ n))) (f := W v h) (by
      filter_upwards [hHt, hVt] with t ht vt
      have ht2 := ((ht.comp hsub).comp hψ.tendsto_atTop).pow 2
      have ht3 := (((vt.comp hsub).comp hψ.tendsto_atTop).mul ht2).sub ht2
      unfold W
      by_cases hti : t ∈ I
      · simp only [indicator_of_mem hti]
        exact ht3.add (ht2.const_mul C)
      · simp only [indicator_of_notMem hti, mul_zero, add_zero]
        exact ht3) hWt
  obtain ⟨hhi, hhe⟩ := positive_fatou hHi
    (fun _ => .of_forall fun _ => sq_nonneg _) (f := fun t => (h t)^2)
    (hHt.mono fun _ ht => ht.pow 2) (M := 1) (by simp only [hN]; exact tendsto_const_nhds)
  have hh : MemLp h 2 volume := (memLp_two_iff_integrable_sq
    (aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hH n).aestronglyMeasurable) hHt)).mpr hhi
  have hvi : Integrable (fun t => v t * (h t)^2) volume := by
    refine ((hwi.sub ((hhi.indicator hI).const_mul C)).add hhi).congr (.of_forall fun t => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, W]
    ring
  have hsi : Integrable (fun t => v t * (h t)^2 - (h t)^2) volume := hvi.sub hhi
  unfold W at hwe
  rw [integral_add hsi ((hhi.indicator hI).const_mul C), integral_sub hvi hhi,
    integral_const_mul, integral_indicator hI] at hwe
  have hfinal : (∫ z, E h z ∂ν) + (∫ t, v t * (h t)^2) ≤
      (∫ t, (h t)^2) - 1 := by unfold ν; linarith
  refine ⟨hh, hhe, ?_, hKi, hvi, hfinal⟩
  intro hz
  have h0 : (∫ t, (h t)^2) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with t ht
    simp [ht]
  have h0' : (∫ t, v t * (h t)^2) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with t ht
    simp [ht]
  have hpos : 0 ≤ (∫ z, E h z ∂ν) := by
    apply integral_nonneg
    intro z
    rw [E, mul_assoc]
    exact mul_nonneg (Tf086LocalProof.TF086compact.K_nonneg _) (mul_self_nonneg _)
  linarith only [hpos, h0', h0, hfinal]


theorem extract_nonzero {H V : ℕ → ℝ → ℝ} {v : ℝ → ℝ} {C R : ℝ} {I : Set ℝ}
    {a : ℕ → ℝ} (ha : ∀ n, 0<a n ∧ a n<1) (hat : Tendsto a atTop (𝓝 0))
    (hI : MeasurableSet I) (hR : ∀ x ∈ I, |x| ≤ R)
    (hH : ∀ n, MemLp (H n) 2 volume) (hN : ∀ n, (∫ t, (H n t)^2) = 1)
    (hJ : ∀ n, Integrable (Ek (a n) (H n)) ν)
    (hV : ∀ n, Integrable (fun t => V n t * (H n t)^2) volume)
    (hT : ∀ n, (∫ z, Ek (a n) (H n) z ∂ν) + (∫ t, V n t * (H n t)^2) ≤ 0)
    (hl : ∀ n, ∀ᵐ t ∂volume, 1 - C ≤ V n t ∧ (t ∉ I → 1 ≤ V n t))
    (hVt : ∀ᵐ t ∂volume, Tendsto (fun n => V n t) atTop (𝓝 (v t))) :
    ∃ (φ : ℕ → ℕ) (h : ℝ → ℝ), StrictMono φ ∧ MemLp h 2 volume ∧
      (∀ᵐ x ∂volume, Tendsto (fun n => H (φ n) x) atTop (𝓝 (h x))) ∧
      ¬ h =ᵐ[volume] (fun _ => 0) ∧ (∫ t, (h t)^2) ≤ 1 ∧
      Integrable (E h) ν ∧ Integrable (fun t => v t * (h t)^2) volume ∧
      (∫ z, E h z ∂ν) + (∫ t, v t * (h t)^2) ≤ (∫ t, (h t)^2) - 1 := by
  have hM (n : ℕ) : (∫ z, Ek (a n) (H n) z ∂ν) ≤ C - 1 := by
    have hb : (∫ t, (1-C) * (H n t)^2) ≤ (∫ t, V n t * (H n t)^2) := by
      apply integral_mono_ae ((hH n).integrable_sq.const_mul _) (hV n)
      filter_upwards [hl n] with t ht using mul_le_mul_of_nonneg_right ht.1 (sq_nonneg _)
    rw [integral_const_mul, hN] at hb
    linarith [hT n]
  obtain ⟨φ, h, hφ, hh, hb, ht, hloc⟩ :=
    localCompact ha hat hH (fun n => (hN n).le) hJ hM
  obtain ⟨_, _, hn, hi, hj, he⟩ := escape_bound (H := H ∘ φ) (V := V ∘ φ)
    (v := v) (a := a ∘ φ) (fun n => ha _) (hat.comp hφ.tendsto_atTop) (abs_nonneg C) hI
    (fun n => hH _) (fun n => hN _) (fun n => hJ _) (fun n => hV _) (fun n => hT _)
    (fun n => (hl (φ n)).mono fun x hx =>
      ⟨(sub_le_sub_left (le_abs_self C) 1).trans hx.1, hx.2⟩) ht
    (hVt.mono fun x hx => hx.comp hφ.tendsto_atTop) (hloc I hI R hR).2
  exact ⟨φ, h, hφ, hh, ht, hn, hb, hi, hj, he⟩


end TF081
end
