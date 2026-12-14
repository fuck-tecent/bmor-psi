import Conjectures.Tfc.Tf022Part01.FieldAscoli
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
open TfcTf000 Filter Topology
namespace CriticalScale
theorem recover_profile {N : ℕ} {w V : ℕ → Profile N} {W : Profile N} {R e b : ℕ → ℝ} {b₀ : ℝ}
    (hW : Continuous W) (hV : TendstoLocallyUniformly V W atTop) (hw : ∀ n x, 0≤w n x)
    (hb : Tendsto b atTop (𝓝 b₀)) (hb₀ : 0<b₀) (hbpos : ∀ n, 0<b n)
    (hR : Tendsto R atTop atTop) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ n x, ‖x‖<R n → w n x^(b n)≤V n x ∧ V n x≤w n x^(b n)+e n) :
    TendstoLocallyUniformly w (fun x => (W x)^(b₀⁻¹)) atTop := by
  apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
  intro x
  let L := (atTop : Filter ℕ) ×ˢ 𝓝 x
  have ht₁ : Tendsto Prod.fst L atTop := tendsto_fst
  have ht₂ : Tendsto Prod.snd L (𝓝 x) := tendsto_snd
  have hwlim := hW.continuousAt.tendsto.comp ht₂
  have hvlim : Tendsto (fun a : ℕ × Space N => V a.1 a.2) L (𝓝 (W x)) :=
    hwlim.congr_uniformity (tendstoLocallyUniformly_iff_forall_tendsto.mp hV x)
  have helim := he.comp ht₁
  have hr₁ := (hR.comp ht₁).eventually_gt_atTop (‖x‖+1)
  have hr₂ := (continuous_norm.continuousAt.tendsto.comp ht₂).eventually_lt_const (by linarith : ‖x‖<‖x‖+1)
  have hs : ∀ᶠ a : ℕ × Space N in L, w a.1 a.2^(b a.1)≤V a.1 a.2 ∧ V a.1 a.2≤w a.1 a.2^(b a.1)+e a.1 := by
    filter_upwards [hr₁,hr₂] with a h₁ h₂
    exact h _ _ (h₂.trans h₁)
  have hpow : Tendsto (fun a : ℕ × Space N => w a.1 a.2^(b a.1)) L (𝓝 (W x)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun a : ℕ × Space N => V a.1 a.2-e a.1)
      (h:=fun a : ℕ × Space N => V a.1 a.2)
    · simpa only [sub_zero,Function.comp_apply] using hvlim.sub helim
    · exact hvlim
    · exact hs.mono fun a ha => by linarith [ha.2]
    · exact hs.mono fun a ha => ha.1
  have hwl := hpow.rpow ((hb.comp ht₁).inv₀ hb₀.ne') (Or.inr (inv_pos.mpr hb₀))
  have hw' : Tendsto (fun a : ℕ × Space N => w a.1 a.2) L (𝓝 ((W x)^b₀⁻¹)) := by
    simpa only [Function.comp_apply,←Real.rpow_mul (hw _ _),mul_inv_cancel₀ (hbpos _).ne',Real.rpow_one] using hwl
  have hw₀ := hwlim.rpow_const (Or.inr (inv_nonneg.mpr hb₀.le))
  apply tendsto_uniformity_iff_dist_tendsto_zero.mpr
  simpa only [dist_self,Function.comp_apply,L] using hw₀.dist hw'
end CriticalScale
