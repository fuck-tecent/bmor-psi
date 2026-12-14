import Conjectures.Tfc.Tf052.Prior45CompactMass
import Conjectures.Tfc.Tf052.Prior45CompactStrong
import Conjectures.Tfc.Tf052.Prior45CompactWeak

-- Use the weak subsequence and compact truncated pair forms of TF042.
-- The logarithmic annular lower bound and weighted truncation retain the full norm.
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology Metric TF45.Weak
open scoped ENNReal
noncomputable section
namespace TF45

theorem strongCompact {N : ℕ} {γ C : ℝ} {α : ℕ → ℝ} {h : ℕ → Profile N}
    (hn : 1 ≤ N) (hg : 0 < γ) (hc : 0 < C) (ha : Tendsto α atTop (𝓝 0))
    (hm : ∀ i, MemLp (h i) 2 volume) (hu : ∀ i, (∫ x,(h i x)^2) = 1)
    (hi : ∀ i, Integrable (fun x => (1+‖x‖)^γ*(h i x)^2) volume)
    (hw : ∀ i, (∫ x,(1+‖x‖)^γ*(h i x)^2) ≤ C)
    (he : ∀ i, (∫⁻ z : Space N, if 0 < ‖z‖ ∧ ‖z‖ < 1 then
      ENNReal.ofReal (‖z‖^(α i-(N:ℝ)) * (∫ x, |h i (x-z) - h i x|^2)) else 0) ≤ ENNReal.ofReal C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : Profile N, MemLp f 2 volume ∧
      Tendsto (fun j => eLpNorm (h (φ j) - f) 2 volume) atTop (𝓝 0) ∧
      ∀ᵐ x ∂volume, Tendsto (fun j => h (φ j) x) atTop (𝓝 (f x)) := by
  have hm1 (i : ℕ) : massL2 (h i) = 1 := by simpa only [massL2, lebesgue, sq_abs] using hu i
  obtain ⟨φ,hφ,f,hf,hweak⟩ := weak_extract hm hm1
  have hle : 1 ≤ massL2 f := by
    refine retain (h:=h ∘ φ) hn hg hc (ha.comp hφ.tendsto_atTop)
      (fun i => hm (φ i)) (fun i => hm1 (φ i)) (fun i => hi (φ i))
      (fun i => hw (φ i)) (fun i => he (φ i)) hf ?_
    intro R δ hd
    have hs : MeasurableSet (ball (0:Space N) R) := measurableSet_ball
    have hfin : volume (ball (0:Space N) R) ≠ ⊤ := (measure_ball_lt_top ..).ne
    exact weak_pair_limit (cutoff_meas N δ) (cutoffNearKernel_integrable hd)
      (cutoff_L2 hd) hs hfin (fun i => (hm (φ i)).indicator hs.nullMeasurableSet)
      (fun i => (massL2_indicator_le (hm (φ i)) hs).trans_eq (hm1 (φ i)))
      (fun _ _ hx => indicator_of_notMem hx _) (hf.indicator hs.nullMeasurableSet)
      (fun _ hx => indicator_of_notMem hx _) (hweak.cut hs)
  have ht := normLimit (h:=h ∘ φ) hf (fun i => hm (φ i)) (fun i => hu (φ i)) hle (hweak f hf)
  have hv : TendstoInMeasure volume (h ∘ φ) atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) ht
  obtain ⟨ψ,hψ,hpt⟩ := hv.exists_seq_tendsto_ae
  exact ⟨φ ∘ ψ,hφ.comp hψ,f,hf,ht.comp hψ.tendsto_atTop,hpt⟩

theorem compactUnit {N : ℕ} {γ C : ℝ} {α : ℕ → ℝ} {h : ℕ → Profile N}
    (hn : 1 ≤ N) (hg : 0 < γ) (hc : 0 < C) (ha : Tendsto α atTop (𝓝 0))
    (hm : ∀ i, MemLp (h i) 2 volume) (hu : ∀ i, massL2 (h i) = 1)
    (hi : ∀ i, Integrable (fun x => (1+‖x‖)^γ*(h i x)^2) volume)
    (hw : ∀ i, (∫ x,(1+‖x‖)^γ*(h i x)^2) ≤ C)
    (he : ∀ i, extendedNearTranslationIntegral (α i) (h i) ≤ ENNReal.ofReal C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : Profile N, MemLp f 2 volume ∧ massL2 f = 1 ∧
      Tendsto (fun j => massL2 (h (φ j) - f)) atTop (𝓝 0) ∧
      ∀ᵐ x ∂volume, Tendsto (fun j => h (φ j) x) atTop (𝓝 (f x)) := by
  have hs := strongCompact hn hg hc ha hm
    (fun i => by simpa only [massL2,lebesgue,sq_abs] using hu i) hi hw
  have hs' := hs (fun i => by
    refine le_trans (lintegral_mono ?_) (he i)
    intro z
    by_cases hz : 0 < ‖z‖ ∧ ‖z‖ < 1
    · have ht : (∫ x, |h i (x-z) - h i x|^2) = translationError (h i) z :=
        integral_congr_ae (Eventually.of_forall fun x => congrArg (· ^ 2) (abs_sub_comm _ _))
      simp only [hz,ht,and_self,↓reduceIte,criticalNearKernel,indicator_of_mem (show z ∈ ball (0 : Space N) 1 by simpa using hz.2),le_refl]
    · simp only [hz,↓reduceIte,zero_le])
  obtain ⟨φ,hφ,f,hf,ht,hpt⟩ := hs'
  have hsq {g : Profile N} (hg' : MemLp g 2 volume) : ‖hg'.toLp g‖^2 = massL2 g := by
    rw [l2sq]
    simp only [massL2,lebesgue,sq_abs]
  have hnorm : Tendsto (fun i => ‖(hm (φ i)).toLp _ - hf.toLp _‖) atTop (𝓝 0) := by
    have hreal := (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).comp ht
    rw [ENNReal.toReal_zero] at hreal
    apply hreal.congr'
    refine Eventually.of_forall fun i => ?_
    change (eLpNorm (h (φ i) - f) 2 volume).toReal = _
    rw [← Lp.norm_toLp _ ((hm (φ i)).sub hf),MemLp.toLp_sub]
  refine ⟨φ,hφ,f,hf,?_,?_,hpt⟩
  · have hlim := ((tendsto_iff_norm_sub_tendsto_zero.mpr hnorm).norm.pow 2)
    rw [hsq hf] at hlim
    simp only [hsq,hu] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  · have ht2 := hnorm.pow 2
    rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at ht2
    refine ht2.congr' (Eventually.of_forall fun i => ?_)
    rw [← MemLp.toLp_sub,hsq]
end TF45
