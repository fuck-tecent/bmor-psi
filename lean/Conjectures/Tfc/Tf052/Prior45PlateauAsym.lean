import Conjectures.Tfc.Tf052.Prior45PlateauGap
import Conjectures.Tfc.Tf052.Prior45Ball
noncomputable section
namespace TF45
open MeasureTheory Real TfcTf000 TfcTf000.AlphaZero Filter Set Topology
open TfcTf000.HalfspacePolarization
variable {N : ℕ} {m t : ℝ} {e : Space N} {f w : Profile N}

lemma patchAxis {c : Space N} {r:ℝ} (hn : 1≤N) (he : ‖e‖=1) (ht:0<t)
    (hr:0<r) (hu : Metric.ball c r ⊆ side e t)
    (ha : ∀ᵐ y ∂volume, y∈Metric.ball c r → f y=f (reflection e t y))
    (hf : ∃ F:ℝ→ℝ, AntitoneOn F (Ici 0) ∧ ∀ᵐ x ∂volume,f x=F ‖x‖)
    (hi : ∀ᶠ a in 𝓝[>] 0, Integrable (patchGap e t f (patch c r) a) (volume.prod volume))
    (hl : Tendsto (fun a=>∫ z,patchGap e t f (patch c r) a z ∂volume.prod volume)
      (𝓝[>] 0) (𝓝 0)) :
    ∀ᵐ y ∂volume, f y=f (reflection e t y) := by
  let R:=reflection e t
  have hN : (0:ℝ)<N := by exact_mod_cast hn
  have hs : ∀ᶠ a in 𝓝[>] (0:ℝ), a<(N:ℝ) := (gt_mem_nhds hN).filter_mono nhdsWithin_le_nhds
  obtain ⟨F,hF,hf⟩ := hf
  have ho : ∀ᵐ x ∂volume, (‖x‖≤‖R x‖ → f (R x)≤f x) ∧ (‖R x‖≤‖x‖ → f x≤f (R x)) := by
    filter_upwards [hf,(reflection_measurePreserving e t).quasiMeasurePreserving.ae hf] with x hx hy
    rw [hx,show f (R x) = F ‖R x‖ from hy]
    exact ⟨hF (norm_nonneg _) (norm_nonneg _),hF (norm_nonneg _) (norm_nonneg _)⟩
  have hb (x y: Space N) (hx : f x≠f (R x)) (h : f y=f (R y)) :
      x≠y ∧ x≠R y := by
    constructor
    · rintro rfl; exact hx h
    rintro rfl
    rw [show R (R y)=y from reflection_involutive e t y] at hx
    exact hx h.symm
  have hpos : ∀ᶠ a in 𝓝[>] (0:ℝ), Integrable (patchGap e t f (patch c r) a)
      (volume.prod volume) ∧ 0 ≤ᵐ[volume.prod volume] patchGap e t f (patch c r) a := by
    filter_upwards [hi,hs,self_mem_nhdsWithin] with a hia haa hpa
    refine ⟨hia,?_⟩
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ho,Measure.quasiMeasurePreserving_snd.ae ha]
      with z hx hy
    rcases z with ⟨x,y⟩
    change 0 ≤ patchGap e t f (patch c r) a (x,y)
    by_cases hxy : y∈Metric.ball c r
    · by_cases hxx : f x=f (R x)
      · simp only [patchGap,← show f x=f (reflection e t x) from hxx,sub_self,zero_mul,zero_div,le_refl]
      obtain ⟨hd,hd'⟩ := hb x y hxx (hy hxy)
      rw [patchRewrite haa]
      exact (mul_pos (div_pos (rieszConstant_pos hpa haa) hpa)
        (patchGapPos he ht x y (hu hxy) (indicator_of_mem hxy _) hxx hx.1 hx.2 hd hd' haa)).le
    simp [patchGap,patch,indicator_of_notMem hxy]
  have H := Measure.ae_ae_of_ae_prod (patchZero _ hpos hl)
  filter_upwards [ho,H] with x hx hL
  by_contra hh
  have hball : volume (Metric.ball c r) ≠ 0 :=
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hr)).ne'
  obtain ⟨y,hy,hy'⟩ : ∃ y∈Metric.ball c r, (y∈Metric.ball c r → f y=f (reflection e t y)) ∧
      ∀ L:ℝ,Tendsto (fun a=>patchGap e t f (patch c r) a (x,y)) (𝓝[>] 0) (𝓝 L) → L=0 := by
    by_contra Hn
    apply hball
    have hm : ∀ᵐ y ∂volume, y∉Metric.ball c r := by
      filter_upwards [ha,hL] with y hh hll hy
      exact Hn ⟨y,hy,hh,hll⟩
    simpa only [not_not,ofPred_mem_eq] using ae_iff.mp hm
  obtain ⟨hd,hd'⟩ := hb x y hh (hy'.1 hy)
  have h1 := norm_pos_iff.mpr (sub_ne_zero.mpr hd)
  have h2 := norm_pos_iff.mpr (sub_ne_zero.mpr hd')
  have hpow (b:ℝ) (hb:0<b) : Tendsto (fun a:ℝ=>b^(a-(N:ℝ))) (𝓝[>] 0)
      (𝓝 (b^(0-(N:ℝ)))) :=
    tendsto_const_nhds.rpow ((tendsto_id.mono_left nhdsWithin_le_nhds) |>.sub_const _) (Or.inl hb.ne')
  have ht' := (rieszConstant_div_alpha_tendsto hn).mul
    ((((hpow _ h1).sub (hpow _ h2)).const_mul (f (R x)-f x)).mul_const (patch c r y))
  have heq := hy'.2 _ (ht'.congr' (hs.mono fun a h => (patchRewrite h x y).symm))
  exact (mul_pos (div_pos one_pos (sphereCoefficient_pos hn))
    (patchGapPos he ht x y (hu hy) (indicator_of_mem hy _) hh hx.1 hx.2 hd hd' hN)).ne' heq
end TF45
