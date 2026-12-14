import Mathlib
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumSource

open MeasureTheory Filter Topology
namespace BilateralAnchor

private theorem trial_scale {B : ℝ} {a b c u v w : ℂ}
    (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) (hv : ‖v‖ ≤ B) (hw : ‖w‖ ≤ B) :
    ‖a*b*c - u*v*w‖ ≤ B^2 * (‖a-u‖ + ‖b-v‖ + ‖c-w‖) := by
  have hp := (norm_nonneg a).trans ha
  rw [show a*b*c - u*v*w = ((a-u)*v*w + a*(b-v)*w) + a*b*(c-w) by ring]
  apply le_trans (b := (‖a-u‖*B*B+B*‖b-v‖*B)+B*B*‖c-w‖) _ (le_of_eq (by ring))
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_add_le _ _).trans ?_
    simp only [norm_mul]
    exact add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_left hv (norm_nonneg _)) hw (norm_nonneg _) (by positivity))
      (mul_le_mul (mul_le_mul_of_nonneg_right ha (norm_nonneg _)) hw (norm_nonneg _) (by positivity))
  · simp only [norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul ha hb (norm_nonneg _) hp) (norm_nonneg _)

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

noncomputable def specTrial (f : Fin 3 → X → Y) (u : Fin 3 → Y → ℂ) (x : X) : ℂ :=
  u 0 (f 0 x) * u 1 (f 1 x) * u 2 (f 2 x)

theorem specTrial_integrable (μ : Measure X) [IsFiniteMeasure μ]
    (f : Fin 3 → X → Y) (hf : ∀ i, Measurable (f i))
    (u : Fin 3 → Y → ℂ) (hu : ∀ i, Measurable (u i)) (B : ℝ)
    (hb : ∀ i, ∀ᵐ x ∂μ, ‖u i (f i x)‖ ≤ B) :
    Integrable (specTrial f u) μ := by
  have hm (i) := (hu i).comp (hf i)
  apply Integrable.of_bound (((hm 0).mul (hm 1)).mul (hm 2)).aestronglyMeasurable (B*B*B)
  filter_upwards [hb 0,hb 1,hb 2] with x h₀ h₁ h₂
  simp only [Pi.mul_apply,Function.comp_apply,norm_mul]
  have hp := (norm_nonneg _).trans h₀
  exact mul_le_mul (mul_le_mul h₀ h₁ (norm_nonneg _) hp) h₂ (norm_nonneg _) (by positivity)

theorem specTrial_bound (μ : Measure X) [IsFiniteMeasure μ]
    (κ : Fin 3 → Measure Y) [∀ i, IsFiniteMeasure (κ i)]
    (f : Fin 3 → X → Y) (hf : ∀ i, Measurable (f i))
    (hκ : ∀ i, μ.map (f i) ≤ κ i)
    (u v : Fin 3 → Y → ℂ) (hu : ∀ i, Measurable (u i)) (hv : ∀ i, Measurable (v i))
    (B : ℝ) (hb : ∀ i, ∀ᵐ y ∂κ i, ‖u i y‖ ≤ B) (hc : ∀ i, ∀ᵐ y ∂κ i, ‖v i y‖ ≤ B) :
    let E := fun i => ∫ y, ‖u i y - v i y‖ ∂κ i
    ‖(∫ x, specTrial f u x ∂μ) - ∫ x, specTrial f v x ∂μ‖ ≤ B^2 * (E 0 + E 1 + E 2) := by
  have h₁ (i) := ae_of_ae_map (hf i).aemeasurable ((hκ i).absolutelyContinuous.ae_le (hb i))
  have h₂ (i) := ae_of_ae_map (hf i).aemeasurable ((hκ i).absolutelyContinuous.ae_le (hc i))
  let D (i : Fin 3) (x : X) := ‖u i (f i x) - v i (f i x)‖
  have hi (i) : Integrable (D i) μ := by
    refine Integrable.of_bound ((((hu i).sub (hv i)).norm.comp (hf i)).aestronglyMeasurable)
      (B+B) ?_
    filter_upwards [h₁ i,h₂ i] with x hx hy
    simp only [D,Real.norm_eq_abs,abs_norm]
    exact (norm_sub_le _ _).trans (add_le_add hx hy)
  have hd (i) : (∫ x, D i x ∂μ) ≤ ∫ y, ‖u i y - v i y‖ ∂κ i := by
    have hme := ((hu i).sub (hv i)).norm.aestronglyMeasurable (μ := μ.map (f i))
    rw [show (∫ x, D i x ∂μ) = (∫ y, ‖u i y - v i y‖ ∂μ.map (f i)) from
      (integral_map (hf i).aemeasurable hme).symm]
    refine integral_mono_measure (hκ i) (ae_of_all _ fun _ => norm_nonneg _)
      (Integrable.of_bound ((hu i).sub (hv i)).norm.aestronglyMeasurable (B+B) ?_)
    filter_upwards [hb i,hc i] with y hx hy
    simp only [Real.norm_eq_abs,abs_norm]
    exact (norm_sub_le _ _).trans (add_le_add hx hy)
  dsimp only
  rw [← integral_sub (specTrial_integrable μ f hf u hu B h₁)
    (specTrial_integrable μ f hf v hv B h₂)]
  refine le_trans (norm_integral_le_of_norm_le (((hi 0).add (hi 1) |>.add (hi 2)).const_mul
    (B^2)) ?_) ?_
  · filter_upwards [h₁ 0,h₁ 1,h₂ 1,h₂ 2] with x ha hb hv hw
    exact trial_scale ha hb hv hw
  · simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add (show Integrable (fun x => D 0 x + D 1 x) μ from (hi 0).add (hi 1)) (hi 2),integral_add (hi 0) (hi 1)]
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hd 0) (hd 1)) (hd 2)) (sq_nonneg _)

end BilateralAnchor

open MeasureTheory Filter Topology
namespace BilateralAnchor

/-- A uniform approximation estimate interchanges the two limits. -/
theorem spec_exchange (u : ℕ → ℕ → ℂ) (v w z : ℕ → ℂ) (L : ℂ) (E : ℕ → ℝ)
    (he : Tendsto E atTop (𝓝 0))
    (hz : Tendsto z atTop (𝓝 0))
    (hu : ∀ n, Tendsto (u n) atTop (𝓝 (w n)))
    (ht : ∀ p, Tendsto (fun n => u n p) atTop (𝓝 (z p)))
    (ha : ∀ n p, ‖u n p - v p‖ ≤ E n)
    (hb : ∀ n, ‖w n - L‖ ≤ E n) : L = 0 := by
  have hev (p) : z p = v p := by
    have hh := le_of_tendsto_of_tendsto' (((ht p).sub_const (v p)).norm) he (fun n => ha n p)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)
  have hn (n) : ‖w n‖ ≤ E n := by
    have hh := le_of_tendsto (((hu n).sub hz).norm)
      (Eventually.of_forall fun p => by rw [hev]; exact ha n p)
    simpa only [sub_zero] using hh
  have hh : ‖L‖ ≤ 0 + (0:ℝ) := by
    apply ge_of_tendsto (he.add he)
    refine Eventually.of_forall fun n => ?_
    change ‖L‖ ≤ E n + E n
    convert (norm_sub_le (w n) (w n - L)).trans (add_le_add (hn n) (hb n)) using 2
    abel
  exact norm_le_zero_iff.mp (by simpa using hh)

end BilateralAnchor

open Filter MeasureTheory Topology

namespace BilateralAnchor

/-- A common essential bound lets L¹ convergence pass to any absolutely
continuous finite measure, without a bound on its Radon-Nikodym derivative. -/
theorem spec_transfer_L1 {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : ν ≪ μ)
    (u : ℕ → X → ℂ) (v : X → ℂ)
    (hu : ∀ n, Measurable (u n)) (hv : Measurable v) (B : ℝ)
    (hub : ∀ n, ∀ᵐ x ∂μ, ‖u n x‖ ≤ B) (hvb : ∀ᵐ x ∂μ, ‖v x‖ ≤ B)
    (he : Tendsto (fun n => ∫ x, ‖u n x - v x‖ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖u n x - v x‖ ∂ν) atTop (𝓝 0) := by
  have hi (n : ℕ) : Integrable (u n - v) μ :=
    (Integrable.of_bound (hu n).aestronglyMeasurable B (hub n)).sub
      (Integrable.of_bound hv.aestronglyMeasurable B hvb)
  have ht : TendstoInMeasure μ u atTop v := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    have h₀ := ENNReal.continuous_ofReal.continuousAt.tendsto.comp he
    rw [ENNReal.ofReal_zero] at h₀
    refine h₀.congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [eLpNorm_one_eq_lintegral_eNorm (hi n).aestronglyMeasurable]
    exact ofReal_integral_norm_eq_lintegral_eNorm (hi n)
  refine tendsto_of_subseq_tendsto fun s hs => ?_
  obtain ⟨t, _, ha⟩ := (ht.comp hs).exists_seq_tendsto_ae
  refine ⟨t, ?_⟩
  have hd : Tendsto (fun n => ∫ x, ‖u (s (t n)) x - v x‖ ∂ν) atTop
      (𝓝 (∫ _ : X, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B + B)
      (fun n => ((hu (s (t n))).sub hv).norm.aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro n
      filter_upwards [h.ae_le (hub (s (t n))), h.ae_le hvb] with x hx hy
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add hx hy)
    · filter_upwards [h.ae_le ha] with x hx
      simpa only [Function.comp_apply, sub_self, norm_zero] using
        (hx.sub (tendsto_const_nhds (x := v x))).norm
  simpa only [integral_zero] using hd

end BilateralAnchor

open MeasureTheory Filter Topology
namespace BilateralAnchor

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem spec_trial_limit (μ : ℕ → Measure X) [∀ p, IsFiniteMeasure (μ p)]
    (ν : Measure X) [IsFiniteMeasure ν] (κ ρ : Fin 3 → Measure Y)
    [∀ i, IsFiniteMeasure (κ i)] [∀ i, IsFiniteMeasure (ρ i)]
    (f : Fin 3 → X → Y) (hf : ∀ i, Measurable (f i))
    (hμ : ∀ p i, (μ p).map (f i) ≤ κ i) (hν : ∀ i, ν.map (f i) ≤ κ i)
    (hκ : ∀ i, κ i ≪ ρ i)
    (u : ℕ → Fin 3 → Y → ℂ) (v : Fin 3 → Y → ℂ)
    (hu : ∀ n i, Measurable (u n i)) (hv : ∀ i, Measurable (v i))
    (B : ℝ) (hb : ∀ n i, ∀ᵐ y ∂ρ i, ‖u n i y‖ ≤ B) (hc : ∀ i, ∀ᵐ y ∂ρ i, ‖v i y‖ ≤ B)
    (he : ∀ i, Tendsto (fun n => ∫ y, ‖u n i y - v i y‖ ∂ρ i) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : Tendsto z atTop (𝓝 0))
    (ht : ∀ p, Tendsto (fun n => ∫ x, specTrial f (u n) x ∂μ p) atTop (𝓝 (z p)))
    (hw : ∀ n, Tendsto (fun p => ∫ x, specTrial f (u n) x ∂μ p) atTop
      (𝓝 (∫ x, specTrial f (u n) x ∂ν))) :
    (∫ x, specTrial f v x ∂ν) = 0 := by
  let E (n : ℕ) (i : Fin 3) := ∫ y, ‖u n i y - v i y‖ ∂κ i
  have he' (i) : Tendsto (fun n => E n i) atTop (𝓝 0) :=
    spec_transfer_L1 _ _ (hκ i) (fun n => u n i) (v i) (fun n => hu n i) (hv i) B
      (fun n => hb n i) (hc i) (he i)
  have he'' : Tendsto (fun n => B^2 * (E n 0 + E n 1 + E n 2)) atTop (𝓝 0) := by
    simpa only [zero_add,mul_zero] using
      ((((he' 0).add (he' 1)).add (he' 2)).const_mul (B^2))
  have hb' (n i) := (hκ i).ae_le (hb n i)
  have hc' (i) := (hκ i).ae_le (hc i)
  exact spec_exchange (fun n p => ∫ x, specTrial f (u n) x ∂μ p)
    (fun p => ∫ x, specTrial f v x ∂μ p) _ _ _ _ he'' hz hw ht
    (fun n p => specTrial_bound _ _ f hf (hμ p) _ _ (hu n) hv B (hb' n) hc')
    (fun n => specTrial_bound _ _ f hf hν _ _ (hu n) hv B (hb' n) hc')

end BilateralAnchor

open MeasureTheory Filter Topology
namespace BilateralAnchor

def specSide (j : Bool) (i : Fin 3) : Bool := if i = 2 then !j else j

/-- A limiting distribution of residue pairs with uniformly controlled
one-dimensional projections. -/
def specJointLimit (ρ : Bool → Measure specResidueGroup) (j : Bool)
    (τ : ℕ → Measure specPair) (ν : Measure specPair) : Prop :=
  ∃ (σ : ℕ → ℕ) (κ : Fin 3 → Measure specResidueGroup),
    StrictMono σ ∧ (∀ i, IsFiniteMeasure (κ i)) ∧
    (∀ p i, (τ (σ p)).map (specRoute i) ≤ κ i) ∧ (∀ i, ν.map (specRoute i) ≤ κ i) ∧
    (∀ i, κ i ≪ ρ (specSide j i)) ∧
    ∀ u : specPair → ℂ, Continuous u →
      Tendsto (fun p => ∫ r, u r ∂τ (σ p)) atTop (𝓝 (∫ r, u r ∂ν))

theorem specInterior_measurable {g : specSpace → ℝ} (h : Measurable g) :
    Measurable (specInterior g) :=
  Complex.continuous_ofReal.measurable.comp (specHalf_continuous.measurable.mul h)

theorem specInterior_bound {g : specSpace → ℝ} {m : ℝ}
    (h : ∀ z, 0 ≤ g z ∧ g z ≤ m) (t : specSpace) : ‖specInterior g t‖ ≤ 2 * (m+1) := by
  rw [specInterior,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (specHalf_bounds t).1 (h t).1)]
  have := mul_le_of_le_one_left (h t).1 (specHalf_bounds t).2
  linarith [(h t).1,(h t).2]

variable {d : ℕ → specFrame} {hd : specSeq d}

theorem specEmbedding.joint_limit (e : specEmbedding d hd)
    (ρ : Bool → Measure specResidueGroup) [∀ j, IsFiniteMeasure (ρ j)]
    (α : Measure (ℕ → Solo)) [IsProbabilityMeasure α] [α.IsAddHaarMeasure]
    (j : Bool) (τ : ℕ → Measure specPair) [∀ p, IsFiniteMeasure (τ p)]
    (ν : Measure specPair) [IsFiniteMeasure ν] (ht : specJointLimit ρ j τ ν)
    (m : ℝ) (g : Bool → specSpace → ℝ) (u : Bool → ℕ → specSpace → ℂ)
    (hg : ∀ b, Measurable (g b) ∧ ∀ t, 0 ≤ g b t ∧ g b t ≤ m)
    (hu : ∀ b n, Continuous (u b n))
    (hb : ∀ b n, ∀ᵐ t ∂e.full (specArchLaw.prod (ρ b)) α, ‖u b n t‖ ≤ 2 * (m + 1))
    (he : ∀ b, Tendsto (fun n => ∫ t, ‖u b n t - specInterior (g b) t‖
          ∂e.full (specArchLaw.prod (ρ b)) α) atTop (𝓝 0))
    (hz : ∃ z : ℕ → ℂ, Tendsto z atTop (𝓝 0) ∧
        ∀ P, Tendsto (fun n => ∫ p, e.nodeIntegral α p.1 p.2
          (u j n) (u j n) (u (!j) n) ∂τ P) atTop (𝓝 (z P))) :
    (∫ q, specInterior (g j) (e.node 0 q) * specInterior (g j) (e.node 1 q) *
      specInterior (g (!j)) (e.node 2 q) ∂specSourceLaw ν α) = 0 := by
  obtain ⟨σ,κ,hσ,hκ,hτ,hν,hac,hw⟩ := ht
  obtain ⟨z,hz,hl⟩ := hz
  let F (n : ℕ) (i : Fin 3) := u (specSide j i) n
  let G (i : Fin 3) := specInterior (g (specSide j i))
  have hF (ξ : Measure specPair) [IsFiniteMeasure ξ] (n : ℕ) :
      (∫ x, specTrial e.node (F n) x ∂specSourceLaw ξ α) =
        ∫ p, e.nodeIntegral α p.1 p.2 (u j n) (u j n) (u (!j) n) ∂ξ :=
    e.source_integral ξ α (hu j n) (hu j n) (hu (!j) n)
  refine spec_trial_limit (fun p => specSourceLaw (τ (σ p)) α) (specSourceLaw ν α)
    (fun i => e.nodeBound (κ i) α)
    (fun i => e.full (specArchLaw.prod (ρ (specSide j i))) α)
    e.node e.node_measurable (fun p i => e.node_le _ _ α i (hτ p i))
    (fun i => e.node_le _ _ α i (hν i)) (fun i => e.node_ac _ _ α (hac i))
    F G (fun n i => (hu _ n).measurable) (fun i => specInterior_measurable (hg _).1)
    (2*(m+1)) (fun n i => hb _ n) (fun i => ae_of_all _ (specInterior_bound (hg _).2))
    (fun i => he _) (z ∘ σ) (hz.comp hσ.tendsto_atTop) ?_ ?_
  · intro p
    simp_rw [hF]
    exact hl (σ p)
  · intro n
    simp_rw [hF]
    exact hw _ (e.nodeIntegral_continuous α (hu j n) (hu j n) (hu (!j) n))

end BilateralAnchor

open MeasureTheory Filter Topology Finset
namespace BilateralAnchor

def specSampling (ρ : Bool → Measure specResidueGroup) : Prop :=
  ∃ (D : ResidueData specResidueGroup) (τ : Bool → ℕ → Measure specPair)
    (ν : Bool → Measure specPair),
    (∀ j, D.law j ≪ ρ j) ∧ (∀ j P, IsFiniteMeasure (τ j P)) ∧
    (∀ j, IsFiniteMeasure (ν j)) ∧
    (∀ j P, specCluster (ρ j) (ρ (!j)) P (τ j P)) ∧
    (∀ j, specJointLimit ρ j (τ j) (ν j)) ∧
    residueSampling D (fun j => (ν j).map specRoutes)

noncomputable def specHaar : Measure (ℕ → Solo) :=
  Measure.addHaarMeasure (⟨⟨Set.univ,isCompact_univ⟩, by simp⟩ :
    TopologicalSpace.PositiveCompacts (ℕ → Solo))

instance specHaar_prob : IsProbabilityMeasure specHaar :=
  ⟨Measure.addHaarMeasure_self⟩

instance specHaar_haar : specHaar.IsAddHaarMeasure := by
  unfold specHaar
  infer_instance

def specBoxes (l : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ a b c, a+b+c ∈ Icc 1 10 → 0 ≤ l a b c ∧ l a b c ≤ Cost.boxBound a b c

theorem specBoxes.loss {l : ℕ → ℕ → ℕ → ℝ} (h : specBoxes l) : 0 ≤ Cost.loss l := by
  have hh : Cost.table (fun _ _ _ => 0) ≤ Cost.loss l := Cost.table_le fun a b c hj =>
    mul_nonneg (h a b c hj).1 (le_max_left _ _)
  simpa only [Cost.table,sum_const_zero] using hh

variable {d : ℕ → specFrame} {hd : specSeq d}

theorem specSampling.contradiction {A : specData d} (ha : specRepresents d A) (hs : specStable d)
    (e : specEmbedding d hd)
    (μ : Bool → Measure specSpace) [∀ j, IsFiniteMeasure (μ j)]
    (hw : ∀ j, specWeak d j (μ j))
    (ρ : Bool → Measure specResidueGroup) [∀ j, IsFiniteMeasure (ρ j)] (hρ : specSampling ρ)
    (l : ℕ → ℕ → ℕ → ℝ) (hl : specBoxes l) (hm : 0 ≤ Cost.signedMass l)
    (hin : ∀ j, ∃ u v, specSieveInput d hd j
      (e.reference (specArchLaw.prod (ρ j)) specHaar) (Cost.signedMass l) (Cost.loss l) u v) :
    False := by
  obtain ⟨D,τ,ν,hD,hτ,hν,ht,hw',hs'⟩ := hρ
  obtain ⟨g,u,hg,hf,hu,hb,he,hz⟩ := spec_physical_pair ha hs e ρ specHaar μ hw
    _ _ hm hl.loss hin τ ht
  refine e.source_window D specHaar ν hs' l hl g hg ?_ ?_
  · exact fun b => (hf b).mono fun t ha ht => (hD b).ae_le (ha ht)
  · intro b
    exact e.joint_limit ρ specHaar b _ _ (hw' b) _ g u hg hu hb he (hz b)

/-- Remaining arithmetic inputs along every stable sequence of selected windows. -/
def specArithmetic (S : ℕ → ℕ → Finset ℕ) : Prop :=
  ∀ (w : ℕ → specFrame) (σ : ℕ → ℕ), StrictMono σ →
    (∀ k, (w k).t ∈ S (σ k) (w k).N) →
    ∀ hw : specSeq w, specStable w → specResidues w →
    ∀ e : specEmbedding w hw,
    ∃ (ρ : Bool → Measure specResidueGroup) (l : ℕ → ℕ → ℕ → ℝ),
      (∀ j, IsFiniteMeasure (ρ j)) ∧ specSampling ρ ∧ specBoxes l ∧ 0 ≤ Cost.signedMass l ∧
      ∀ j, ∃ u v, specSieveInput w hw j (e.reference (specArchLaw.prod (ρ j)) specHaar)
        (Cost.signedMass l) (Cost.loss l) u v

theorem no_deficit_of_arithmetic (S : ℕ → ℕ → Finset ℕ)
    (hS : ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, Even N →
      S k N ⊆ startBand N ∧ δ * N ≤ ((S k N).card : ℝ))
    (h : specArithmetic S) : ¬ deficitSequence := by
  intro hbad
  obtain ⟨w,σ,μ,A,hσ,ht,hw,hs,hr,ha,hμ,hweak⟩ := spec_measure_transfer hbad S hS
  obtain ⟨e⟩ := specEmbedding.exists_of hw hs
  obtain ⟨ρ,l,hρ,hsm,hl,hm,hin⟩ := h w σ hσ ht hw hs hr e
  exact specSampling.contradiction ha hs e μ hweak ρ hsm l hl hm hin

end BilateralAnchor
