import Conjectures.Tfc.Tf045.Prior041Midpoint
import Conjectures.Tfc.Tf039.AlphaZeroCriticalUpperLimit
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
namespace TF45
variable {N : ℕ} {m : ℝ} {f g : Profile N}

lemma sumFatou {A B : ℕ → Profile N} {u : ℕ → ℝ} {b : ℝ}
    (hi : ∀ i, Integrable (A i) volume) (hj : ∀ i, Integrable (B i) volume)
    (ha : ∀ i, ∀ᵐ x ∂volume, 0≤A i x) (hb : ∀ i, ∀ᵐ x ∂volume, 0≤B i x)
    (ta : ∀ᵐ x ∂volume,Tendsto (fun i => A i x) atTop (𝓝 (f x)))
    (tb : ∀ᵐ x ∂volume,Tendsto (fun i => B i x) atTop (𝓝 (g x)))
    (tu : Tendsto u atTop (𝓝 b))
    (hc : ∀ᶠ i in atTop, (∫ x,A i x)+(∫ x,B i x)≤u i) :
    Integrable f volume ∧ Integrable g volume ∧ (∫ x,f x)+(∫ x,g x) ≤ b := by
  have pf : ∀ᵐ x ∂volume,0≤f x := by
    filter_upwards [ta,ae_all_iff.mpr ha] with x h p using ge_of_tendsto h (.of_forall p)
  have pg : ∀ᵐ x ∂volume,0≤g x := by
    filter_upwards [tb,ae_all_iff.mpr hb] with x h p using ge_of_tendsto h (.of_forall p)
  have hf := aestronglyMeasurable_of_tendsto_ae _ (fun i => (hi i).aestronglyMeasurable) ta
  have hg := aestronglyMeasurable_of_tendsto_ae _ (fun i => (hj i).aestronglyMeasurable) tb
  let F (i : ℕ) (x : Space N) := ENNReal.ofReal (A i x+B i x)
  have hF (i) : AEMeasurable (F i) volume :=
    ((hi i).add (hj i)).aemeasurable.ennreal_ofReal
  have l : (∫⁻ x, ENNReal.ofReal (f x+g x)) ≤ ENNReal.ofReal b := by
    have he : (∫⁻ x, ENNReal.ofReal (f x+g x)) = ∫⁻ x, liminf (fun i => F i x) atTop := by
      apply lintegral_congr_ae
      filter_upwards [ta,tb] with x h k using (ENNReal.tendsto_ofReal (h.add k)).liminf_eq.symm
    rw [he,← (ENNReal.tendsto_ofReal tu).liminf_eq]
    apply (lintegral_liminf_le' (u:=atTop) hF).trans
    refine liminf_le_liminf ?_
    filter_upwards [hc] with i h
    have h0 : ∀ᵐ x ∂volume, 0≤A i x+B i x := by
      filter_upwards [ha i,hb i] with x p q using add_nonneg p q
    unfold F
    rw [← ofReal_integral_eq_lintegral_ofReal (f:=fun x=>A i x+B i x) ((hi i).add (hj i)) h0,integral_add (hi i) (hj i)]
    exact ENNReal.ofReal_le_ofReal h
  have h0 : ∀ᵐ x ∂volume,0≤f x+g x := by
    filter_upwards [pf,pg] with x p q using add_nonneg p q
  have int : Integrable (fun x=>f x+g x) volume :=
    ⟨hf.add hg,(hasFiniteIntegral_iff_ofReal h0).mpr (l.trans_lt ENNReal.ofReal_lt_top)⟩
  have hif := int.mono' hf (by
    filter_upwards [pf,pg] with x p q
    rw [Real.norm_of_nonneg p]
    exact le_add_of_nonneg_right q)
  have hig := int.mono' hg (by
    filter_upwards [pf,pg] with x p q
    rw [Real.norm_of_nonneg q]
    exact le_add_of_nonneg_left p)
  have hbp : 0≤b := by
    apply ge_of_tendsto tu
    filter_upwards [hc] with i h using
      (add_nonneg (integral_nonneg_of_ae (ha i)) (integral_nonneg_of_ae (hb i))).trans h
  rw [←ofReal_integral_eq_lintegral_ofReal int h0,integral_add hif hig] at l
  exact ⟨hif,hig,(ENNReal.ofReal_le_ofReal_iff hbp).mp l⟩
end TF45
