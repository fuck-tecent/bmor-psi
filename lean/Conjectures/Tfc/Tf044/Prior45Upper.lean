import Conjectures.Tfc.Tf044.Prior041Midpoint
import Conjectures.Tfc.Tf039.AlphaZeroCriticalUpperLimit
import Conjectures.Tfc.Tf044.Prior45Cost

-- Adapted from Goldbach Proofs Tf045.Fatou (Apache-2.0).
section Prior45Fatou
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
end
end Prior45Fatou

-- Adapted from Goldbach Proofs Tf045.Upper (Apache-2.0).
section Prior45Upper
/- Signed first variation from Tf039.AlphaZeroCriticalIdentity. We apply Fatou
to both nonnegative terms at once, allowing zero and positive orders to mix. -/
namespace TF45
open MeasureTheory Filter Topology Set TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
private lemma extendZero {a : ℕ → ℝ} {F : ℝ → ℝ} {b : ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (h : ∀ i, 0≤a i)
    (ht : Tendsto F (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun i => if a i=0 then b else F (a i)) atTop (𝓝 b) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hd,hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp ht ε he
  filter_upwards [Metric.tendsto_nhds.mp ha δ hd] with i hi
  split_ifs with hz
  · simpa using he
  · exact hδ ((h i).lt_of_ne (Ne.symm hz)) hi

private lemma criticalSplit {N : ℕ} {g : Profile N} (hg : massL2 g = 1) :
    criticalForm g = firstCoefficient N - (1/sphereCoefficient N)/2 * nearTranslationIntegral 0 g +
      (1/sphereCoefficient N)*farCorrelationIntegral 0 g := by
  rw [criticalForm,hg,mul_one]
  ring

set_option maxHeartbeats 800000 in
theorem upper {N : ℕ} {γ B : ℝ} {a : ℕ→ℝ} {f : ℕ→Profile N} {h : Profile N}
    {V : ℕ→Profile N} {W : Profile N} {L : ℕ→ℝ} {l : ℝ}
    (hn : 1≤N) (hg : 0<γ) (ha : Tendsto a atTop (𝓝 0))
    (hf : ∀ i, MemLp (f i) 2 volume ∧ massL2 (f i)=1) (hh : MemLp h 2 volume)
    (hm : massL2 h=1) (hs : Tendsto (fun i=>massL2 (f i-h)) atTop (𝓝 0))
    (hi : ∀ i, Integrable (fun x=>(1+‖x‖)^γ*f i x^2) volume)
    (hb : ∀ i,(∫ x,(1+‖x‖)^γ*f i x^2)≤B)
    (hd : ∀ i, 0≤a i ∧ a i<(N:ℝ))
    (hv : ∀ᵐ x ∂volume, Tendsto (fun i=>V i x) atTop (𝓝 (W x)))
    (hp : ∀ᵐ x ∂volume, Tendsto (fun i=>f i x) atTop (𝓝 (h x)))
    (hnn : ∀ i, ∀ᵐ x ∂volume, 0≤V i x)
    (hI : ∀ i, Integrable (fun x => V i x*f i x^2) volume)
    (hl : Tendsto L atTop (𝓝 l))
    (hz : ∀ i, a i=0 → FiniteNearForm (f i) ∧ (∫ x,V i x*f i x^2) ≤ L i+criticalForm (f i))
    (ht : ∀ i, 0<a i → Integrable (pairIntegrand (rieszKernel N (a i)) (f i) (f i))
      (volume.prod volume) ∧ (∫ x,V i x*f i x^2) ≤ L i+
        (pairEnergy (rieszKernel N (a i)) (f i) (f i)-massL2 (f i))/a i) :
    FiniteNearForm h ∧ Integrable (fun x=>W x*h x^2) volume ∧
      (∫ x,W x*h x^2) ≤ l+criticalForm h := by
  let : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  let k := 1/sphereCoefficient N
  let r (i : ℕ) := if a i=0 then k else rieszConstant N (a i)/a i
  let s (i : ℕ) := if a i=0 then firstCoefficient N else (kernelMassFactor N (a i)-1)/a i
  have hk : 0 < k := one_div_pos.mpr (sphereCoefficient_pos hn)
  have hr : Tendsto r atTop (𝓝 k) :=
    extendZero ha (fun i => (hd i).1) (rieszConstant_div_alpha_tendsto hn)
  have hsr : Tendsto s atTop (𝓝 (firstCoefficient N)) :=
    extendZero ha (fun i => (hd i).1) (kernelMassFactor_first_order hn)
  let G (i : ℕ) (z : Space N) := (r i/2)*(criticalNearKernel N (a i) z * translationError (f i) z)
  let g (z : Space N) := (k/2)*(criticalNearKernel N 0 z * translationError h z)
  have ig (i) : Integrable (G i) volume := by
    apply Integrable.const_mul
    rcases (hd i).1.eq_or_lt with e|e
    · rw [←e]
      exact (hz i e.symm).1
    exact nearTranslation_integrable hn e (hd i).2 (hf i).1
  have ng (i) : ∀ᵐ x ∂volume, 0 ≤ G i x := by
    have pr : 0 ≤ r i := by
      unfold r
      split_ifs with e
      · exact hk.le
      have pp := (hd i).1.lt_of_ne (Ne.symm e)
      exact (div_pos (rieszConstant_pos pp (hd i).2) pp).le
    exact Eventually.of_forall fun x => mul_nonneg (div_nonneg pr two_pos.le) (criticalNearIntegrand_nonneg _ _ _)
  have tg : ∀ᵐ x ∂volume, Tendsto (fun i=>G i x) atTop (𝓝 (g x)) := by
    filter_upwards [(volume : Measure (Space N)).ae_ne 0] with z hne
    exact (hr.div_const 2).mul ((criticalNearKernel_tendsto ha hne).mul
      (translationError_tendsto_of_unit_density_limit (Eventually.of_forall hf) hh hm hs z))
  have tv : ∀ᵐ x ∂volume, Tendsto (fun i=>V i x*f i x^2) atTop (𝓝 (W x*h x^2)) := by
    filter_upwards [hv,hp] with x e e' using e.mul (e'.pow 2)
  have nv (i) : ∀ᵐ x ∂volume, 0 ≤ V i x*f i x^2 :=
    (hnn i).mono fun x e => mul_nonneg e (sq_nonneg _)
  have tf := farLimit hn hg ha hf hh hm hs hi hb
  have bd (i) : (∫ x,V i x*f i x^2)+(∫ x,G i x) ≤ L i+s i+r i*farCorrelationIntegral (a i) (f i) := by
    unfold G
    rw [integral_const_mul]
    change _ + r i / 2 * nearTranslationIntegral (a i) (f i) ≤ _
    rcases (hd i).1.eq_or_lt with e|e
    · have hz' := (hz i e.symm).2
      rw [criticalSplit (hf i).2] at hz'
      simp only [s,r,←e,ite_true,k]
      linarith only [hz']
    · obtain ⟨hints,hup⟩ := ht i e
      rw [(pairEnergy_first_order_identity hn e (hd i).2 (hf i).1 hints).2,
        (hf i).2,mul_one] at hup
      simp only [s,r,ite_eq_right e.ne']
      rw [show rieszConstant N (a i)/(2*a i) = rieszConstant N (a i)/a i/2 by ring] at hup
      linarith only [hup]
  obtain ⟨iv,ig',hup⟩ := sumFatou hI ig nv ng tv tg ((hl.add hsr).add (hr.mul tf))
    (Eventually.of_forall bd)
  have fin : FiniteNearForm h :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (half_pos hk).ne') _).mp ig'
  unfold g at hup
  rw [integral_const_mul] at hup
  change _ + k/2*nearTranslationIntegral 0 h ≤ _ at hup
  refine ⟨fin,iv,?_⟩
  rw [criticalSplit hm]
  unfold k at hup
  linarith only [hup]
end TF45
end Prior45Upper
