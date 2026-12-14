import Mathlib
import Conjectures.Tfc.Tf000
import Conjectures.Tfc.Tf039.AlphaZeroCorrelation
import Conjectures.Tfc.Tf039.AlphaZeroKernelConstants
noncomputable section
namespace TF45
open MeasureTheory Real TfcTf000 TfcTf000.AlphaZero Filter Set Topology
open TfcTf000.HalfspacePolarization
variable {N : ℕ} {m t : ℝ} {e : Space N} {f w : Profile N}

lemma patchZero {Ω : Type} [MeasurableSpace Ω] {μ:Measure Ω}
    (F : ℝ → Ω → ℝ)
    (hi : ∀ᶠ a in 𝓝[>] (0:ℝ), Integrable (F a) μ ∧ 0 ≤ᵐ[μ] F a)
    (ht : Tendsto (fun a=>∫ z,F a z ∂μ) (𝓝[>] 0) (𝓝 0)) :
    ∀ᵐ z ∂μ, ∀ L:ℝ, Tendsto (fun a=> F a z) (𝓝[>] 0) (𝓝 L) → L=0 := by
  obtain ⟨a,ha⟩:=exists_seq_tendsto (𝓝[>] (0:ℝ))
  have ht' : Tendsto (fun i=>eLpNorm (F (a i) - (fun _=> (0:ℝ))) 1 μ) atTop (𝓝 0) := by
    have hh := (ENNReal.tendsto_ofReal (ht.comp ha))
    rw [ENNReal.ofReal_zero] at hh
    refine hh.congr' ?_
    filter_upwards [ha.eventually hi] with i h
    change ENNReal.ofReal (∫ z,F (a i) z ∂μ) = eLpNorm (F (a i)-0) 1 μ
    rw [sub_zero,eLpNorm_one_eq_lintegral_eNorm h.1.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm h.1]
    apply congrArg
    apply integral_congr_ae
    filter_upwards [h.2] with z hz
    exact (Real.norm_of_nonneg hz).symm
  obtain ⟨b,hb,hl⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ht').exists_seq_tendsto_ae
  filter_upwards [hl] with z hz L hL
  exact tendsto_nhds_unique (hL.comp (ha.comp hb.tendsto_atTop)) hz

def patchGap (e:Space N) (t:ℝ) (f w:Profile N) (a:ℝ) (z:Space N × Space N) :=
  (f (reflection e t z.1)-f z.1) *
    (rieszKernel N a (z.1-z.2) - rieszKernel N a (z.1-reflection e t z.2))*w z.2/a

lemma patchOrient (he : ‖e‖=1) (ht:0<t) (x y : Space N)
    (hy : y∈side e t) (h : f x ≠ f (reflection e t x))
    (ho : ‖x‖≤‖reflection e t x‖ → f (reflection e t x)≤f x)
    (ho' : ‖reflection e t x‖≤‖x‖ → f x≤f (reflection e t x)) :
    (f x < f (reflection e t x) ∧ ‖x-y‖ < ‖x-reflection e t y‖) ∨
    (f (reflection e t x)<f x ∧ ‖x-reflection e t y‖ < ‖x-y‖) := by
  have H:=cross_distance_sq_gap he t 0 x
  simp only [zero_sub,norm_neg,inner_zero_right] at H
  change t < inner ℝ e y at hy
  have hxy := cross_distance_sq_gap he t x y
  rcases lt_or_gt_of_ne h with ha|ha
  · have hh : t < inner ℝ e x := by
      by_contra! hx
      apply ha.not_ge
      apply ho
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) ht.le,norm_nonneg x,
        norm_nonneg (reflection e t x)]
    exact Or.inl ⟨ha,same_side_distance_lt_cross he hh hy⟩
  have hh : inner ℝ e x<t := by
    by_contra! hx
    apply ha.not_ge
    apply ho'
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) ht.le,norm_nonneg x,norm_nonneg (reflection e t x)]
  refine Or.inr ⟨ha,?_⟩
  nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr hh) (sub_pos.mpr hy),norm_nonneg (x-y),
    norm_nonneg (x-reflection e t y)]

lemma patchGapPos (he : ‖e‖=1) (ht:0<t) (x y : Space N)
    (hy : y∈side e t) (hw : w y = 1)
    (h : f x ≠ f (reflection e t x))
    (ho : ‖x‖≤‖reflection e t x‖ → f (reflection e t x)≤f x)
    (ho' : ‖reflection e t x‖≤‖x‖ → f x≤f (reflection e t x))
    (hd : x≠y) (hd' : x≠reflection e t y) {a:ℝ} (ha:a<(N:ℝ)) :
    0 < (f (reflection e t x)-f x)*(‖x-y‖^(a-(N:ℝ))-‖x-reflection e t y‖^(a-(N:ℝ)))*w y := by
  rw [hw,mul_one]
  rcases patchOrient he ht x y hy h ho ho' with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact mul_pos (sub_pos.mpr h₁) (sub_pos.mpr (Real.rpow_lt_rpow_of_neg
      (norm_pos_iff.mpr (sub_ne_zero.mpr hd)) h₂ (sub_neg.mpr ha)))
  exact mul_pos_of_neg_of_neg (sub_neg.mpr h₁) (sub_neg.mpr (Real.rpow_lt_rpow_of_neg
    (norm_pos_iff.mpr (sub_ne_zero.mpr hd')) h₂ (sub_neg.mpr ha)))

open TfcTf000.PolarizationOrbit hiding pairIntegrand in
lemma patchIntegrate {a:ℝ}
    (h₁ : Integrable (pairIntegrand (rieszKernel N a) f w) (volume.prod volume))
    (h₂ : Integrable (pairIntegrand (rieszKernel N a) f (w ∘ reflection e t)) (volume.prod volume)) :
    Integrable (patchGap e t f w a) (volume.prod volume) ∧
      (∫ z, patchGap e t f w a z ∂volume.prod volume) =
      2 * (pairEnergy (rieszKernel N a) f (w ∘ reflection e t) -
        pairEnergy (rieszKernel N a) f w)/a := by
  let R := reflection e t
  let A := pairIntegrand (rieszKernel N a) f w
  let B := pairIntegrand (rieszKernel N a) f (w ∘ R)
  let I := id (α:=Space N)
  have hR : MeasurePreserving R volume volume := reflection_measurePreserving e t
  have hI:=MeasurePreserving.id (volume:Measure (Space N))
  have hE:=reflection_measurableEmbedding e t
  have hJ : MeasurableEmbedding I := MeasurableEmbedding.id
  have hi₁ := ((hR.prod hR).integrable_comp_emb (hE.prodMap hE)).mpr h₂
  have hi₂ := ((hI.prod hR).integrable_comp_emb (hJ.prodMap hE)).mpr h₂
  have hi₃ := ((hR.prod hI).integrable_comp_emb (hE.prodMap hJ)).mpr h₁
  have he : patchGap e t f w a = fun z =>
      (B (Prod.map R R z) + B (Prod.map I R z) - (A z + A (Prod.map R I z)))/a := by
    funext z
    simp only [patchGap,A,B,pairIntegrand,I,R,Prod.map_fst,Prod.map_snd,Function.comp_apply,
      reflection_involutive e t z.2,kernel_reflection_left,id_eq]
    ring
  rw [he]
  refine ⟨((hi₁.add hi₂).sub (h₁.add hi₃)).div_const a,?_⟩
  have hA : Integrable (fun z => B (Prod.map R R z)) (volume.prod volume) := hi₁
  have hB : Integrable (fun z => B (Prod.map I R z)) (volume.prod volume) := hi₂
  have hC : Integrable (fun z => A (Prod.map R I z)) (volume.prod volume) := hi₃
  change Integrable A (volume.prod volume) at h₁
  rw [integral_div,integral_sub (f:=fun z => B (Prod.map R R z)+B (Prod.map I R z)) (g:=fun z => A z+A (Prod.map R I z)) (hA.add hB) (h₁.add hC),integral_add hA hB,integral_add h₁ hC]
  rw [(hR.prod hR).integral_comp (hE.prodMap hE) B,(hI.prod hR).integral_comp (hJ.prodMap hE) B,
    (hR.prod hI).integral_comp (hE.prodMap hJ) A]
  unfold pairEnergy lebesgue
  dsimp only [A,B,R]
  ring

lemma patchRewrite {a:ℝ} (ha:a<(N:ℝ)) (x y : Space N) :
    patchGap e t f w a (x,y) = rieszConstant N a / a *
      ((f (reflection e t x)-f x)*(‖x-y‖^(a-(N:ℝ))-‖x-reflection e t y‖^(a-(N:ℝ)))*w y) := by
  simp only [patchGap,rieszKernel_eq_norm_rpow ha]
  ring

end TF45
