import Conjectures.Tfc.Tf052.Prior45BoundFar
import Conjectures.Tfc.Tf052.Prior45Fatou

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
