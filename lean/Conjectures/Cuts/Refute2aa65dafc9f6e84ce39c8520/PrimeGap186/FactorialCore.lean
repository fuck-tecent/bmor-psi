import Conjectures.Cuts.Refute2aa65dafc9f6e84ce39c8520.PrimeGap186.IntegralCore
import Conjectures.EmberEdisonNumberTheory.PrimeGap186Conditional.CharacterAverages

section
open PrimeGap186 Finset MeasureTheory
open scoped Classical ENNReal

namespace Physical186
noncomputable section

def intensity (a c : ℝ) := (volume.restrict (Set.Ioc a c)).withDensity
  (fun u : ℝ => ENNReal.ofReal (1/u))

theorem intensity_total {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) :
    intensity a c Set.univ = ENNReal.ofReal (Real.log (c/a)) := by
  have hc := ha.trans_le hac
  have hi : IntervalIntegrable (fun u : ℝ => 1 / u) volume a c := by
    simpa only [one_div] using
      (intervalIntegrable_inv_iff.mpr (Or.inr (Set.notMem_uIcc_of_lt ha hc)))
  have hn : 0 ≤ᵐ[volume.restrict (Set.Ioc a c)] fun u : ℝ => 1 / u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact one_div_nonneg.mpr (ha.trans hu.1).le
  rw [intensity,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi.1 hn,← intervalIntegral.integral_of_le hac,
    integral_one_div_of_pos ha hc]

theorem intensity_finite {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) :
    IsFiniteMeasure (intensity a c) :=
  ⟨(intensity_total ha hac).trans_lt ENNReal.ofReal_lt_top⟩

def window {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) : Config :=
  ⟨intensity a c,intensity_finite ha hac⟩

theorem window_mass {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) :
    ((window ha hac).mass : ℝ) = Real.log (c/a) := by
  change ((window ha hac).mass : ℝ≥0∞).toReal = _
  rw [FiniteMeasure.ennreal_mass]
  change (intensity a c Set.univ).toReal = _
  rw [intensity_total ha hac,ENNReal.toReal_ofReal]
  exact Real.log_nonneg ((le_div_iff₀ ha).mpr (by simpa using hac))

theorem intensity_split {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) :
    intensity 0 c = intensity 0 a + intensity a c := by
  unfold intensity
  rw [← Set.Ioc_union_Ioc_eq_Ioc ha hac,
    Measure.restrict_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
    withDensity_add_measure]

theorem measurable_config_add : Measurable (fun p : Config × Config => p.1 + p.2) := by
  exact Measurable.subtype_mk ((measurable_subtype_coe.comp measurable_fst).add
    (measurable_subtype_coe.comp measurable_snd))

theorem negExp_add (a b : ℝ≥0∞) :
    EReal.exp (-((a + b : ℝ≥0∞) : EReal)) = EReal.exp (-(a : EReal)) * EReal.exp (-(b : EReal)) := by
  rw [EReal.coe_ennreal_add,
    EReal.neg_add (.inl (EReal.coe_ennreal_ne_bot _)) (.inr (EReal.coe_ennreal_ne_bot _)),
    sub_eq_add_neg,EReal.exp_add]

theorem fragmentLaw_split {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) :
    fragmentLaw c =
      Measure.map (fun p : Config × Config => p.1 + p.2)
        ((fragmentLaw a).prod (finitePoissonLaw (window ha hac))) := by
  let : IsProbabilityMeasure (fragmentLaw a) := fragmentLaw_isProbabilityMeasure a
  let : IsProbabilityMeasure (fragmentLaw c) := fragmentLaw_isProbabilityMeasure c
  let : IsProbabilityMeasure (finitePoissonLaw (window ha hac)) :=
    finitePoissonLaw_isProbabilityMeasure _
  let : IsProbabilityMeasure (Measure.map (fun p : Config × Config => p.1 + p.2)
      ((fragmentLaw a).prod (finitePoissonLaw (window ha hac)))) :=
    inferInstance
  apply MeasureTheory.finiteMeasure_probability_ext_of_laplace_functional
  intro h hh
  let F (X : Config) := EReal.exp (-((∫⁻ u, h u ∂(X : Measure ℝ)) : EReal))
  have hF : Measurable F :=
    ((Measure.measurable_lintegral hh).comp measurable_subtype_coe).coe_ereal_ennreal.neg.ereal_exp
  have he (p : Config × Config) : F (p.1 + p.2) = F p.1 * F p.2 := by
    unfold F
    rw [FiniteMeasure.toMeasure_add,lintegral_add_measure,negExp_add]
  change (∫⁻ X, F X ∂fragmentLaw c) = ∫⁻ X, F X ∂_
  rw [lintegral_map hF measurable_config_add]
  simp_rw [he]
  rw [lintegral_prod_mul hF.aemeasurable hF.aemeasurable]
  unfold F
  rw [lintegral_exp_neg_fragmentLaw c h hh,lintegral_exp_neg_fragmentLaw a h hh,
    lintegral_exp_neg_finitePoissonLaw _ h hh]
  let G (u : ℝ) := 1 - EReal.exp (-((ENNReal.ofReal u * h u : ℝ≥0∞) : EReal))
  change EReal.exp (-((∫⁻ u, G u ∂intensity 0 c) : EReal)) =
    EReal.exp (-((∫⁻ u, G u ∂intensity 0 a) : EReal)) *
      EReal.exp (-((∫⁻ u, G u ∂intensity a c) : EReal))
  rw [intensity_split ha.le hac,lintegral_add_measure,negExp_add]

end
end Physical186
end

section
open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Finset MeasureTheory
open scoped Classical ENNReal

namespace Physical186
noncomputable section

def atom (t : ℝ) := weightedEmpirical 1 (fun _ => t)

theorem atom_measurable : Measurable atom :=
  (measurable_weightedEmpirical 1).comp
    (show Measurable (fun t : ℝ => fun _ : Fin 1 => t) from Measurable.of_eval (fun _ => measurable_id))

theorem empirical_insert {n : ℕ} (i : Fin (n+1)) (t : ℝ) (x : Fin n → ℝ) :
    weightedEmpirical (n+1) (i.insertNth t x) = weightedEmpirical n x + atom t := by
  rw [weightedEmpirical,Fin.sum_univ_succAbove _ i]
  simp only [weightedEmpirical,atom,Fin.sum_univ_one,Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove]
  exact add_comm _ _

def tuples (μ : Config) (n : ℕ) := Measure.pi (fun _ : Fin n => (μ : Measure ℝ))

scoped instance (μ : Config) (n : ℕ) : IsFiniteMeasure (tuples μ n) := by
  unfold tuples
  infer_instance


def insertTest (μ : Config) (F : Config × ℝ → ℝ≥0∞) (X : Config) :=
  ∫⁻ t, F (X + atom t,t) ∂(μ : Measure ℝ)

theorem measurable_insertTest (μ : Config) {F : Config × ℝ → ℝ≥0∞} (hF : Measurable F) :
    Measurable (insertTest μ F) := by
  have hm : Measurable (fun p : Config × ℝ => (p.1 + atom p.2,p.2)) :=
    (measurable_config_add.comp (measurable_fst.prodMk (atom_measurable.comp measurable_snd))).prodMk
      measurable_snd
  exact (hF.comp hm).lintegral_prod_right'

theorem measurable_insert_left (Y : Config) (n : ℕ) :
    Measurable (fun x : Fin n → ℝ => Y + weightedEmpirical n x) :=
  measurable_config_add.comp (measurable_const.prodMk (measurable_weightedEmpirical n))

theorem tuple_mark (μ Y : Config) {F : Config × ℝ → ℝ≥0∞} (hF : Measurable F)
    {n : ℕ} (i : Fin (n+1)) :
    (∫⁻ x, F (Y + weightedEmpirical (n+1) x,x i) ∂tuples μ (n+1)) =
      ∫⁻ x, insertTest μ F (Y + weightedEmpirical n x) ∂tuples μ n := by
  let f (x : Fin (n+1) → ℝ) := F (Y + weightedEmpirical (n+1) x,x i)
  have hf : Measurable f :=
    hF.comp ((measurable_insert_left Y _).prodMk (measurable_pi_apply i))
  let e := (measurePreserving_piFinSuccAbove (fun _ => (μ : Measure ℝ)) i).symm
  rw [tuples,← e.lintegral_comp hf]
  refine (lintegral_prod_symm _ (hf.comp e.measurable).aemeasurable).trans ?_
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv_apply,
    Fin.insertNth_apply_same,empirical_insert,← add_assoc,tuples,insertTest,f,Function.comp_apply]

theorem tuple_marks (μ Y : Config) {F : Config × ℝ → ℝ≥0∞} (hF : Measurable F)
    (n : ℕ) :
    (∫⁻ x, ∑ i, F (Y + weightedEmpirical (n+1) x,x i) ∂tuples μ (n+1)) =
      (n+1 : ℕ) * ∫⁻ x, insertTest μ F (Y + weightedEmpirical n x) ∂tuples μ n := by
  rw [lintegral_finsetSum]
  · simp only [tuple_mark μ Y hF,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  · exact fun i _ => hF.comp ((measurable_insert_left Y _).prodMk (measurable_pi_apply i))

theorem ae_tuple_high {a : ℝ} (μ : Config)
    (hμ : ∀ᵐ x ∂(μ : Measure ℝ), a < x) (n : ℕ) :
    ∀ᵐ x ∂tuples μ n, ∀ i, a < x i := by
  rw [ae_all_iff]
  exact fun i => (Measure.quasiMeasurePreserving_eval (fun _ => (μ : Measure ℝ)) i).ae hμ

theorem oneCount_empirical {a : ℝ} (ha : 0 < a) {Y : Config}
    (hY : Y.restrict (Set.Ioc 0 a) = Y) {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, a < x i) :
    (oneCount (Y + weightedEmpirical n x)).restrict (Set.Ioi a) = ∑ i, Measure.dirac (x i) := by
  have h := physicalSourceCountMeasure_finite_tail 1 a ha (fun _ => Y)
    (fun _ => n) (fun _ => x) (fun _ => hY) (fun _ i => hx i)
  rw [Fin.sum_univ_one] at h
  exact h

end
end Physical186
end

section
open PrimeGap186 Finset MeasureTheory
open scoped Classical ENNReal

namespace Physical186
noncomputable section

def sampleTest (a : ℝ) (F : Config × ℝ → ℝ≥0∞) (X : Config) :=
  ∫⁻ t in Set.Ioi a, F (X,t) ∂oneCount X

theorem tuple_sample {a : ℝ} (ha : 0 < a) {μ Y : Config}
    (hμ : ∀ᵐ x ∂(μ : Measure ℝ), a < x)
    (hY : Y.restrict (Set.Ioc 0 a) = Y)
    (F : Config × ℝ → ℝ≥0∞) (n : ℕ) :
    (∫⁻ x, sampleTest a F (Y + weightedEmpirical n x) ∂tuples μ n) =
      ∫⁻ x, ∑ i, F (Y + weightedEmpirical n x,x i) ∂tuples μ n := by
  apply lintegral_congr_ae
  filter_upwards [ae_tuple_high μ hμ n] with x hx
  rw [sampleTest,oneCount_empirical ha hY hx,lintegral_finsetSum_measure]
  simp only [lintegral_dirac]

theorem finite_mecke {a : ℝ} (ha : 0 < a) {μ Y : Config}
    (hμ : ∀ᵐ x ∂(μ : Measure ℝ), a < x) (hY : Y.restrict (Set.Ioc 0 a) = Y)
    {F : Config × ℝ → ℝ≥0∞} (hF : Measurable F) (hS : Measurable (sampleTest a F)) :
    (∫⁻ Z, sampleTest a F (Y + Z) ∂finitePoissonLaw μ) =
    ∫⁻ Z, insertTest μ F (Y + Z) ∂finitePoissonLaw μ := by
  have hm : Measurable (fun Z : Config => Y + Z) :=
    measurable_config_add.comp (measurable_const.prodMk measurable_id)
  have hs : Measurable (fun Z : Config => sampleTest a F (Y + Z)) := hS.comp hm
  have hi : Measurable (fun Z : Config => insertTest μ F (Y + Z)) :=
    (measurable_insertTest μ hF).comp hm
  rw [lintegral_finitePoissonLaw _ _ hs,lintegral_finitePoissonLaw _ _ hi]
  refine congrArg (_ * ·) ?_
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  change ((0:ℕ).factorial : ℝ≥0∞)⁻¹ * (∫⁻ x, sampleTest a F (Y + weightedEmpirical 0 x)
    ∂tuples μ 0) + _ = _
  rw [tuple_sample ha hμ hY]
  simp only [Finset.univ_eq_empty,Finset.sum_empty,lintegral_zero,mul_zero,zero_add]
  refine tsum_congr ?_
  intro n
  have hfac : ((↑(n+1).factorial : ℝ≥0∞)⁻¹ * ↑(n+1)) = (↑n.factorial : ℝ≥0∞)⁻¹ := by
    rw [Nat.factorial_succ,Nat.cast_mul,ENNReal.mul_inv
      (.inr (by finiteness)) (.inl (by finiteness)),mul_right_comm,ENNReal.inv_mul_cancel
        (by positivity) (by finiteness),one_mul]
  change (↑(n+1).factorial : ℝ≥0∞)⁻¹ * (∫⁻ x, sampleTest a F
    (Y + weightedEmpirical (n+1) x) ∂tuples μ (n+1)) = _
  rw [tuple_sample ha hμ hY,tuple_marks μ Y hF,← mul_assoc,hfac]
  rfl

theorem intensity_ae (a c : ℝ) : ∀ᵐ t ∂intensity a c, t ∈ Set.Ioc a c :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)

theorem fragment_mecke {a c : ℝ} (ha : 0 < a) (hac : a ≤ c)
    {F : Config × ℝ → ℝ≥0∞} (hF : Measurable F) (hS : Measurable (sampleTest a F)) :
    (∫⁻ X, sampleTest a F X ∂fragmentLaw c) =
    ∫⁻ X, insertTest (window ha hac) F X ∂fragmentLaw c := by
  let μ := window ha hac
  let : IsProbabilityMeasure (finitePoissonLaw (window ha hac)) :=
    finitePoissonLaw_isProbabilityMeasure _
  have hμ : ∀ᵐ t ∂(μ : Measure ℝ), a < t :=
    (intensity_ae a c).mono (fun _ ht => ht.1)
  have hi := measurable_insertTest μ hF
  rw [fragmentLaw_split ha hac,lintegral_map hS measurable_config_add,
    lintegral_map hi measurable_config_add]
  have hleft : Measurable (fun p : Config × Config => sampleTest a F (p.1 + p.2)) :=
    hS.comp measurable_config_add
  have hright : Measurable (fun p : Config × Config => insertTest (window ha hac) F (p.1 + p.2)) :=
    hi.comp measurable_config_add
  rw [lintegral_prod _ hleft.aemeasurable,lintegral_prod _ hright.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_Ioc_fragmentLaw a] with Y hY
  exact finite_mecke ha hμ hY hF hS

end
end Physical186
end

section
open PrimeGap186 MeasureTheory Finset
open scoped Classical ENNReal

namespace Physical186
noncomputable section

def law (c : ℝ) := ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * c) • fragmentLaw c

def mass (X : Config) : ℝ := X.mass

def densityLaw (c : ℝ) := (volume.restrict (Set.Ici (0 : ℝ))).withDensity
  (fun t => ENNReal.ofReal (dickmanRho (t / c)))

def width (c : ℕ) : ℝ := (c:ℝ) * (trialMesh:ℝ)

def interval (j : ℕ) : Set ℝ := Set.Ico (width j) (width (j+1))

theorem measurable_mass : Measurable mass := by
  have h : Measurable (fun X : Config => (X : Measure ℝ) Set.univ) :=
    (Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe
  unfold mass
  simpa only [← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal] using h.ennreal_toReal

theorem cellIndex_iff_interval (X : Config) (j : ℕ) :
    trialCellIndex X = j ↔ mass X ∈ interval j := by
  simp only [interval,width,Nat.cast_add,Nat.cast_one,mass,cellIndex_iff]

theorem law_finite (c : ℝ) : IsFiniteMeasure (law c) := by
  let : IsProbabilityMeasure (fragmentLaw c) := fragmentLaw_isProbabilityMeasure _
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

scoped instance (c : ℝ) : IsFiniteMeasure (law c) := law_finite c

theorem law_density {c : ℝ} (hc : 0 < c) : (law c).map mass = densityLaw c := by
  rw [law,Measure.map_smul _ measurable_mass.aemeasurable]
  exact normalized_fragmentLaw_mass_eq_dickman c hc

theorem width_pos {c : ℕ} (hc : 0 < c) : 0 < width c := mul_pos (Nat.cast_pos.mpr hc) mesh_pos

theorem law_cap {c : ℕ} (hc : 0 < c) (hC : c ≤ 68225) :
    trialPhysicalMeasure.restrict {X | below c X} = law (width c) := by
  refine (fragmentLaw_full_configuration_cap_restriction _ _ (width_pos hc) ?_).2
  rw [trialLargestCap,Rat.cast_mul,Rat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hC) mesh_pos.le

theorem law_cell {c : ℕ} (hc : 0 < c) (hC : c ≤ 68225) (j : ℕ) :
    trialPhysicalMeasure.restrict (capCell c j) =
      (law (width c)).restrict (mass ⁻¹' interval j) := by
  rw [← law_cap hc hC,Measure.restrict_restrict (measurable_mass (show MeasurableSet (interval j) from measurableSet_Ico))]
  congr 1
  ext X
  exact and_congr (cellIndex_iff_interval X j) Iff.rfl

theorem law_mecke {a c : ℝ} (ha : 0 < a) (hac : a ≤ c)
    {F : Config × ℝ → ℝ≥0∞} (hF : Measurable F) (hS : Measurable (sampleTest a F)) :
    (∫⁻ X, sampleTest a F X ∂law c) =
    ∫⁻ X, insertTest (window ha hac) F X ∂law c := by
  rw [law,lintegral_smul_measure,lintegral_smul_measure,fragment_mecke ha hac hF hS]

theorem law_scale {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) :
    ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * c) *
      ENNReal.ofReal (Real.exp (-((window ha hac).mass : ℝ))) =
    ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * a) := by
  have hc := ha.trans_le hac
  rw [window_mass,Real.exp_neg,Real.exp_log (div_pos hc ha),inv_div,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

theorem law_expansion {a c : ℝ} (ha : 0 < a) (hac : a ≤ c)
    {F : Config → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ X, F X ∂law c) = ∫⁻ Y, ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ *
      ∫⁻ x, F (Y + weightedEmpirical n x) ∂tuples (window ha hac) n ∂law a := by
  let μ := window ha hac
  let : IsProbabilityMeasure (finitePoissonLaw (window ha hac)) :=
    finitePoissonLaw_isProbabilityMeasure _
  have hm : Measurable (fun p : Config × Config => F (p.1 + p.2)) := hF.comp measurable_config_add
  rw [law,lintegral_smul_measure,fragmentLaw_split ha hac,lintegral_map hF measurable_config_add,
    lintegral_prod _ hm.aemeasurable]
  have he (Y : Config) : (∫⁻ Z, F (Y + Z) ∂finitePoissonLaw μ) =
      ENNReal.ofReal (Real.exp (-(μ.mass:ℝ))) *
        ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ *
          ∫⁻ x, F (Y + weightedEmpirical n x) ∂tuples μ n :=
    lintegral_finitePoissonLaw μ (fun Z => F (Y+Z))
      (hF.comp (measurable_config_add.comp (measurable_const.prodMk measurable_id)))
  dsimp only [μ] at he
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,smul_eq_mul,← mul_assoc,
    law_scale ha hac,law,lintegral_smul_measure,smul_eq_mul]

end
end Physical186
end

section
open PrimeGap186 MeasureTheory Finset
open scoped Classical ENNReal

namespace Physical186
noncomputable section

theorem mass_add (X Y : Config) : mass (X+Y) = mass X + mass Y := by
  change ((X + Y : Config) : Measure ℝ).real Set.univ =
    (X : Measure ℝ).real Set.univ + (Y : Measure ℝ).real Set.univ
  rw [FiniteMeasure.toMeasure_add]
  simp only [Measure.real,add_apply,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

theorem mass_empirical {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    mass (weightedEmpirical n x) = ∑ i, x i := by
  change ((weightedEmpirical n x : Measure ℝ) Set.univ).toReal = _
  rw [coe_weightedEmpirical,sum_apply]
  simp only [smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one,
    ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),ENNReal.toReal_ofReal (hx _)]

theorem small_empirical {a : ℝ} {Y : Config}
    (hY : Y.restrict (Set.Ioc 0 a) = Y)
    {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, a < x i) :
    small a (Y + weightedEmpirical n x) = mass Y := by
  have hh := congrArg (fun X : Config => (X : Measure ℝ) Set.univ) hY
  change (Y : Measure ℝ).restrict (Set.Ioc 0 a) Set.univ = _ at hh
  rw [Measure.restrict_apply_univ] at hh
  have hz : (weightedEmpirical n x : Measure ℝ) (Set.Ioc 0 a) = 0 := by
    rw [coe_weightedEmpirical,sum_apply]
    refine sum_eq_zero ?_
    intro i _
    have hi : x i ∉ Set.Ioc 0 a := fun h => (hx i).not_ge h.2
    simp [hi]
  rw [small,Measure.real,FiniteMeasure.toMeasure_add,add_apply,hz,add_zero,hh]
  rfl

theorem ae_law_small (a : ℝ) : ∀ᵐ Y ∂law a, Y.restrict (Set.Ioc 0 a) = Y :=
  Measure.ae_smul_measure (ae_restrict_Ioc_fragmentLaw a) _

def seriesIntegral (a : ℝ) (μ : Config) (H : ℕ → ℝ → ℝ → ℝ≥0∞) :=
  ∫⁻ s, ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ *
    ∫⁻ x, H n s (s + ∑ i, x i) ∂tuples μ n ∂densityLaw a

theorem series_measurable (μ : Config) {H : ℕ → ℝ → ℝ → ℝ≥0∞}
    (hH : ∀ n, Measurable (Function.uncurry (H n))) :
    Measurable (fun s => ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ *
      ∫⁻ x, H n s (s + ∑ i, x i) ∂tuples μ n) := by
  refine Measurable.tsum (fun n => measurable_const.mul ?_)
  refine Measurable.lintegral_prod_right ?_
  exact (hH n).comp (measurable_fst.prodMk
    (measurable_fst.add (Finset.measurable_sum _ (fun i _ =>
      (measurable_pi_apply i).comp measurable_snd))))

theorem expand_law {a c : ℝ} (ha : 0 < a) (hac : a ≤ c)
    {H : ℕ → ℝ → ℝ → ℝ≥0∞} (hH : ∀ n, Measurable (Function.uncurry (H n)))
    {F : Config → ℝ≥0∞} (hF : Measurable F)
    (he : ∀ X, F X = H (countN a X) (small a X) (mass X)) :
    (∫⁻ X, F X ∂law c) = seriesIntegral a (window ha hac) H := by
  rw [law_expansion ha hac hF,seriesIntegral,← law_density ha,
    lintegral_map (series_measurable _ hH) measurable_mass]
  apply lintegral_congr_ae
  filter_upwards [ae_law_small a] with Y hY
  refine tsum_congr ?_
  intro n
  refine congrArg (_ * ·) (lintegral_congr_ae ?_)
  have hμ : ∀ᵐ t ∂((window ha hac) : Measure ℝ), a < t :=
    (intensity_ae a c).mono (fun _ ht => ht.1)
  filter_upwards [ae_tuple_high _ hμ n] with x hx
  rw [he,countN,oneCount_tail ha _ _ _ hY hx,Nat.floor_natCast,small_empirical hY hx,
    mass_add,mass_empirical _ (fun i => (ha.trans (hx i)).le)]

def cellWeight (j : ℕ) (F : Config → ℝ) (X : Config) : ℝ≥0∞ :=
  (interval j).indicator (fun _ => ENNReal.ofReal (F X)) (mass X)

theorem cellWeight_measurable {F : Config → ℝ} (hF : Measurable F) (j : ℕ) :
    Measurable (cellWeight j F) := by
  exact hF.ennreal_ofReal.indicator (measurable_mass
    (show MeasurableSet (interval j) from measurableSet_Ico))

theorem cellKernel_lintegral {c : ℕ} (hc : 0 < c) (hC : c ≤ 68225) (j : ℕ)
    {F : Config → ℝ} (hF : Measurable F) (h0 : ∀ X, 0 ≤ F X) :
    oneCellKernel c F j = (∫⁻ X, cellWeight j F X ∂law (width c)).toReal := by
  rw [oneCellKernel,law_cell hc hC,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hF.aestronglyMeasurable]
  rw [← lintegral_indicator (measurable_mass
    (show MeasurableSet (interval j) from measurableSet_Ico))]
  rfl

end
end Physical186
end

section
open PrimeGap186 PrimeGap186.PhysicalIntegralBridge MeasureTheory Finset
open scoped Classical ENNReal

namespace Physical186
noncomputable section

theorem hardCap_pos : ∀ b, 0 < hardCap b := by decide
theorem hardCap_top : ∀ b, hardCap b ≤ 68225 := by decide

theorem hardCap_width (b : Fin 6) : width (hardCap b) = ((physicalSourceGroup b).cap : ℝ) := by
  rw [hardCap_eq,Rat.cast_mul,Rat.cast_natCast]
  rfl

theorem split_le (b : Fin 6) : splitPoint b ≤ width (hardCap b) := by
  rw [hardCap_width]
  exact Rat.cast_le.mpr (physicalSource_cover_fixed_geometry.1 b).2.2.1

def jetIntegrand (j k n : ℕ) (_s t : ℝ) :=
  (interval j).indicator (fun _ => (n.choose k : ℝ≥0∞)) t

def tiltedIntegrand (j : ℕ) (θ : ℝ) (_n : ℕ) (s t : ℝ) :=
  (interval j).indicator (fun _ => ENNReal.ofReal (Real.exp (-(θ * s)))) t

theorem factorialKernel_eq {a : ℝ} {c : ℕ} (hc : 0 < c) (hC : c ≤ 68225)
    (ha : 0 < a) (hac : a ≤ width c) (j k : ℕ) :
    factorialKernel a c k j =
      (seriesIntegral a (window ha hac) (jetIntegrand j k)).toReal := by
  have hm : Measurable (chooseCount a k) :=
    (measurable_of_countable (fun n : ℕ => (n.choose k : ℝ))).comp (countN_measurable a)
  rw [factorialKernel,cellKernel_lintegral hc hC j hm (fun X => Nat.cast_nonneg _)]
  refine congrArg ENNReal.toReal (expand_law ha hac ?_ (cellWeight_measurable hm _) ?_)
  · intro n
    exact measurable_const.indicator (measurable_snd
      (show MeasurableSet (interval j) from measurableSet_Ico))
  · intro X
    simp only [cellWeight,chooseCount,ENNReal.ofReal_natCast,jetIntegrand]

theorem highKernel_eq (b : Fin 6) (j k : ℕ) :
    highKernel b k j =
      (seriesIntegral (splitPoint b) (window (splitPoint_pos b) (split_le b))
        (jetIntegrand j k)).toReal :=
  factorialKernel_eq (hardCap_pos b) (hardCap_top b) (splitPoint_pos b) (split_le b) j k

theorem tiltedKernel_eq {a : ℝ} {c : ℕ} (hc : 0 < c) (hC : c ≤ 68225)
    (ha : 0 < a) (hac : a ≤ width c) (j : ℕ) (θ : ℝ) :
    oneCellKernel c (tilt a θ) j =
      (seriesIntegral a (window ha hac) (tiltedIntegrand j θ)).toReal := by
  have hm := tilt_measurable a θ
  rw [cellKernel_lintegral hc hC j hm (fun X => (Real.exp_pos _).le)]
  refine congrArg ENNReal.toReal (expand_law ha hac ?_ (cellWeight_measurable hm _) ?_)
  · intro n
    have hg : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (Real.exp (-(θ * z.1)))) := by
      fun_prop
    exact hg.indicator (measurable_snd (show MeasurableSet (interval j) from measurableSet_Ico))
  · exact fun _ => rfl

theorem atom_mass {t : ℝ} (ht : 0 < t) : mass (atom t) = t := by
  rw [atom,mass_empirical _ (fun _ => ht.le),Fin.sum_univ_one]

theorem small_add_atom {a t : ℝ} (ht : a < t) (X : Config) :
    small a (X + atom t) = small a X := by
  have hz : (atom t : Measure ℝ) (Set.Ioc 0 a) = 0 := by
    have hn : t ∉ Set.Ioc 0 a := fun h => ht.not_ge h.2
    simp [atom,coe_weightedEmpirical,hn]
  rw [small,Measure.real,FiniteMeasure.toMeasure_add,add_apply,hz,add_zero]
  rfl

theorem oneCount_add_atom {t : ℝ} (ht : 0 < t) (X : Config) :
    oneCount (X + atom t) = oneCount X + Measure.dirac t := by
  have he : (atom t : Measure ℝ) = ENNReal.ofReal t • Measure.dirac t := by
    rw [atom,coe_weightedEmpirical,Fin.sum_univ_one]
  unfold oneCount physicalSourceCountMeasure
  simp only [Fin.sum_univ_one,FiniteMeasure.toMeasure_add,Measure.restrict_add,withDensity_add_measure]
  rw [he,Measure.restrict_smul,restrict_dirac,ite_eq_left (show t ∈ Set.Ioi 0 from ht),
    withDensity_smul_measure,dirac_withDensity,smul_smul,← ENNReal.ofReal_mul ht.le,
    mul_inv_cancel₀ ht.ne',ENNReal.ofReal_one,one_smul]

end
end Physical186
end

section
open PrimeGap186 PrimeGap186.PhysicalIntegralBridge

namespace Physical186
noncomputable section

set_option maxHeartbeats 2000000 in
theorem low_pairwise (b : Fin 6) : (physicalSourceLowBoundaries b).Pairwise (· < ·) := by
  fin_cases b <;> decide +kernel

theorem rank_pairwise (b : Fin 6) : (physicalSourceRankFractions b).Pairwise (· < ·) := by
  fin_cases b <;> decide +kernel

theorem consecutive {l : List ℚ} {q : ℕ} (hl : l.Pairwise (· < ·))
    (hq : q < l.length - 1) :
    l.getD 0 0 ≤ l.getD q 0 ∧ l.getD q 0 < l.getD (q+1) 0 ∧
      l.getD (q+1) 0 ≤ l.getD (l.length - 1) 0 := by
  have he {i j : ℕ} (hj : j < l.length) (hij : i < j) : l.getD i 0 < l.getD j 0 := by
    rw [List.getD_eq_getElem _ _ (hij.trans hj),List.getD_eq_getElem _ _ hj]
    exact List.pairwise_iff_getElem.mp hl i j (hij.trans hj) hj hij
  refine ⟨?_, he (by omega) (by omega), ?_⟩
  · by_cases h : q = 0
    · rw [h]
    · exact (he (by omega) (by omega)).le
  · by_cases h : q+1 = l.length - 1
    · rw [h]
    · exact (he (by omega) (by omega)).le

variable {b : Fin 6} {q : ℕ}

theorem low_order (hk : physicalSourceComponentKind b q = 0) :
    cutLo b q < cutHi b q ∧ cutHi b q ≤ width (hardCap b) := by
  have hq : q < physicalSourceLowCount b := by
    unfold physicalSourceComponentKind at hk
    split_ifs at hk
    omega
  obtain ⟨_,hab,hb⟩ := consecutive (low_pairwise b) hq
  have hlast : (physicalSourceLowBoundaries b).getD (physicalSourceLowCount b) 0 =
      (physicalSourceGroup b).split := by fin_cases b <;> rfl
  simp only [cutLo,cutHi,physicalSourceComponentEndpoints,hk,ite_true]
  exact ⟨Rat.cast_lt.mpr hab,(Rat.cast_le.mpr (hb.trans_eq hlast)).trans (split_le b)⟩

theorem rank_order (hk : physicalSourceComponentKind b q = 1) :
    (rankBand hk).lo < (rankBand hk).hi ∧ (rankBand hk).hi ≤ width (hardCap b) ∧
      (rankBand hk).threshold (rankBand hk).lo ≤ (rankBand hk).lo := by
  let G := physicalSourceGroup b
  let x := G.threshold / (G.order + 1)
  have hq : q - physicalSourceLowCount b < physicalSourceRankCount b := by
    unfold physicalSourceComponentKind at hk
    split_ifs at hk <;> omega
  obtain ⟨ha,hab,hb⟩ := consecutive (rank_pairwise b) hq
  have hf : (physicalSourceRankFractions b).getD 0 0 = 0 := by fin_cases b <;> rfl
  have hl : (physicalSourceRankFractions b).getD
      ((physicalSourceRankFractions b).length - 1) 0 = 1 := by fin_cases b <;> rfl
  rw [hf] at ha
  rw [hl] at hb
  have hg := physicalSource_cover_fixed_geometry.1 b
  have hm : 0 < G.order := hg.2.2.2.1
  have hx : x < G.cap := hg.2.2.2.2.2.2.1
  have hp := sub_pos.mpr hx
  have hgc : 0 < G.order + 1 := by positivity
  have he : G.threshold = x * (G.order + 1) := (div_mul_cancel₀ _ hgc.ne').symm
  change cutLo b q < cutHi b q ∧ cutHi b q ≤ width (hardCap b) ∧
    (↑G.threshold - cutLo b q) / (G.order : ℝ) ≤ cutLo b q
  rw [hardCap_width]
  simp only [cutLo,cutHi,physicalSourceComponentEndpoints,hk,show ¬(1:ℕ)=0 by decide,
    ite_false,ite_true,← Rat.cast_sub,← Rat.cast_div,Rat.cast_le,Rat.cast_lt]
  refine ⟨add_lt_add_right (mul_lt_mul_of_pos_right hab hp) x,?_,?_⟩
  · have hu := mul_le_mul_of_nonneg_right hb hp.le
    exact (add_le_add_right hu x).trans_eq (by rw [one_mul,add_sub_cancel])
  · apply (div_le_iff₀ hm).mpr
    have hu := mul_nonneg ha hp.le
    have ht := mul_nonneg hu hm.le
    change G.threshold - (x + _ * (G.cap - x)) ≤ (x + _ * (G.cap - x)) * G.order
    linarith only [he,hu,ht]

end
end Physical186
end

section
open PrimeGap186 MeasureTheory
open scoped Classical ENNReal

namespace Physical186
noncomputable section

def witnessTest (a b θ : ℝ) (j : ℕ) (z : Config × ℝ) :=
  (Set.Ioc a b).indicator (fun _ => cellWeight j (tilt a θ) z.1) z.2

def witnessIntegrand (a b θ : ℝ) (j : ℕ) (_n : ℕ) (s t : ℝ) :=
  ∫⁻ y, (interval j).indicator (fun _ => ENNReal.ofReal (Real.exp (-(θ * s)))) (t + y)
    ∂intensity a b

theorem sample_witness {a : ℝ} (ha : 0 < a) (b θ : ℝ) (j : ℕ) (X : Config) :
    sampleTest a (witnessTest a b θ j) X = cellWeight j (mark a b * tilt a θ) X := by
  have hf : oneCount X (Set.Ioc a b) ≠ ∞ := ne_top_of_le_ne_top (oneCount_Ioi ha X).1
    (measure_mono (fun _ h => h.1))
  rw [sampleTest]
  simp only [witnessTest]
  rw [lintegral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset (show Set.Ioc a b ⊆ Set.Ioi a from fun _ h => h.1),
    lintegral_const,Measure.restrict_apply_univ]
  unfold cellWeight
  by_cases h : mass X ∈ interval j
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem h,Pi.mul_apply,
      ENNReal.ofReal_mul (show 0 ≤ mark a b X from measureReal_nonneg),mark,Measure.real,
      ENNReal.ofReal_toReal hf,mul_comm]
  · simp [h]

theorem measurable_witnessTest (a b θ : ℝ) (j : ℕ) : Measurable (witnessTest a b θ j) :=
  ((cellWeight_measurable (tilt_measurable a θ) j).comp measurable_fst).indicator
    (measurable_snd measurableSet_Ioc)

theorem insert_witness {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) {b : ℝ} (hb : b ≤ c)
    (θ : ℝ) (j : ℕ) (X : Config) :
    insertTest (window ha hac) (witnessTest a b θ j) X =
      witnessIntegrand a b θ j (countN a X) (small a X) (mass X) := by
  have hres : (intensity a c).restrict (Set.Ioc a b) = intensity a b := by
    rw [intensity,restrict_withDensity measurableSet_Ioc,
      Measure.restrict_restrict_of_subset (Set.Ioc_subset_Ioc le_rfl hb)]
    rfl
  have hfun : (fun t => witnessTest a b θ j (X + atom t,t)) =
      (Set.Ioc a b).indicator (fun y => cellWeight j (tilt a θ) (X + atom y)) := by
    funext t
    by_cases ht : t ∈ Set.Ioc a b <;> simp [witnessTest,ht]
  rw [insertTest,hfun,lintegral_indicator measurableSet_Ioc]
  change (∫⁻ t, cellWeight j (tilt a θ) (X + atom t)
      ∂(intensity a c).restrict (Set.Ioc a b)) = _
  rw [hres,witnessIntegrand]
  apply lintegral_congr_ae
  filter_upwards [intensity_ae a b] with y hy
  rw [cellWeight,mass_add,atom_mass (ha.trans hy.1),tilt,small_add_atom hy.1]

theorem witnessKernel_eq {a b : ℝ} {c : ℕ} (hc : 0 < c) (hC : c ≤ 68225)
    (ha : 0 < a) (hac : a ≤ width c) (hab : a ≤ b) (hb : b ≤ width c)
    (j : ℕ) (θ : ℝ) :
    oneCellKernel c (mark a b * tilt a θ) j =
      (seriesIntegral a (window ha hac) (witnessIntegrand a b θ j)).toReal := by
  let F := witnessTest a b θ j
  have hF := measurable_witnessTest a b θ j
  have hm : Measurable (mark a b * tilt a θ) := (mark_measurable a b).mul (tilt_measurable _ _)
  have hs : Measurable (sampleTest a F) := by
    rw [funext (sample_witness ha b θ j)]
    exact cellWeight_measurable hm _
  rw [cellKernel_lintegral hc hC j hm (fun _ => mul_nonneg measureReal_nonneg (Real.exp_pos _).le),
    ← funext (sample_witness ha b θ j),law_mecke ha hac hF hs]
  refine congrArg ENNReal.toReal (expand_law ha hac ?_
    (measurable_insertTest _ hF) (insert_witness ha hac hb θ j))
  intro n
  let : IsFiniteMeasure (intensity a b) := intensity_finite ha hab
  have hnum : Measurable (fun z : (ℝ × ℝ) × ℝ =>
      ENNReal.ofReal (Real.exp (-(θ*z.1.1)))) := by fun_prop
  have hadd : Measurable (fun z : (ℝ × ℝ) × ℝ => z.1.2 + z.2) := by fun_prop
  exact (hnum.indicator (hadd (show MeasurableSet (interval j) from measurableSet_Ico))).lintegral_prod_right'

end
end Physical186
end

section
open PrimeGap186

namespace Physical186
noncomputable section

variable {b : Fin 6} {q : ℕ}

def lowWindow (hk : physicalSourceComponentKind b q = 0) : Config :=
  window (low_pos hk).1 ((low_order hk).1.le.trans (low_order hk).2)

theorem lowBase_eq (hk : physicalSourceComponentKind b q = 0) (j : ℕ) :
    lowBase b q j =
      (seriesIntegral (cutLo b q) (lowWindow hk) (tiltedIntegrand j (rate b q))).toReal :=
  tiltedKernel_eq (hardCap_pos b) (hardCap_top b) (low_pos hk).1
    ((low_order hk).1.le.trans (low_order hk).2) j _

theorem lowWitness_eq (hk : physicalSourceComponentKind b q = 0) (j : ℕ) :
    lowWitness b q j =
      (seriesIntegral (cutLo b q) (lowWindow hk)
        (witnessIntegrand (cutLo b q) (cutHi b q) (rate b q) j)).toReal :=
  witnessKernel_eq (hardCap_pos b) (hardCap_top b) (low_pos hk).1
    ((low_order hk).1.le.trans (low_order hk).2) (low_order hk).1.le (low_order hk).2 j _

end
end Physical186
end

section
open PrimeGap186 PrimeGap186.PhysicalIntegralBridge MeasureTheory
open scoped ENNReal Classical

namespace Physical186
noncomputable section

def capped (a : ℝ) := {X : Config | oneCount X (Set.Ioi a) = 0}

theorem measurableSet_capped (a : ℝ) : MeasurableSet (capped a) :=
  measurableSet_eq_fun ((Measure.measurable_coe measurableSet_Ioi).comp measurable_oneCount)
    measurable_const

theorem capped_mono : Monotone capped :=
  fun _ _ h _ hx => measure_mono_null (Set.Ioi_subset_Ioi h) hx

theorem capped_eq {a : ℝ} (ha : 0 < a) :
    capped a = {X : Config | (X : Measure ℝ) (Set.Ioi a) = 0} := by
  ext X
  have he : {t : ℝ | ENNReal.ofReal t⁻¹ ≠ 0} ∩ Set.Ioi a = Set.Ioi a := by
    exact Set.inter_eq_self_of_subset_right (fun t ht =>
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr (ha.trans ht))).ne')
  simp only [capped,oneCount,physicalSourceCountMeasure,Fin.sum_univ_one,Set.mem_ofPred_eq]
  rw [withDensity_apply_eq_zero (by fun_prop),he,
    Measure.restrict_apply measurableSet_Ioi,
    Set.inter_eq_self_of_subset_left (Set.Ioi_subset_Ioi ha.le)]

theorem law_capped {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) :
    (law c).restrict (capped a) = law a := by
  rw [capped_eq ha]
  exact (fragmentLaw_full_configuration_cap_restriction c a ha hac).2

def massEvent (S : Set ℝ) (a : ℝ) := (mass ⁻¹' S) ∩ capped a

theorem measurableSet_massEvent {S : Set ℝ} (hS : MeasurableSet S) (a : ℝ) :
    MeasurableSet (massEvent S a) := (measurable_mass hS).inter (measurableSet_capped a)

theorem massEvent_mono (S : Set ℝ) : Monotone (massEvent S) :=
  fun _ _ h => Set.inter_subset_inter_right _ (capped_mono h)

theorem law_massEvent {a c : ℝ} {S : Set ℝ} (ha : 0 < a) (hac : a ≤ c) (hS : MeasurableSet S) :
    law c (massEvent S a) = densityLaw a S := by
  rw [← law_density ha,Measure.map_apply measurable_mass hS,← law_capped ha hac,
    Measure.restrict_apply (measurable_mass hS)]
  rfl

theorem law_massEvent_sdiff {a b c : ℝ} {S : Set ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hS : MeasurableSet S) :
    law c (massEvent S b \ massEvent S a) = densityLaw b S - densityLaw a S := by
  rw [measure_sdiff (massEvent_mono S hab) (measurableSet_massEvent hS a).nullMeasurableSet
      (measure_ne_top _ _),law_massEvent (ha.trans_le hab) hbc hS,
      law_massEvent ha (hab.trans hbc) hS]

theorem interval_measurable (j : ℕ) : MeasurableSet (interval j) := measurableSet_Ico

def residual (j : ℕ) (t : ℝ) : Set ℝ := (fun s : ℝ => s + t) ⁻¹' interval j

theorem residual_measurable (j : ℕ) (t : ℝ) : MeasurableSet (residual j t) :=
  (measurable_id.add measurable_const) (interval_measurable _)

theorem indicator_one_integral {A : Set Config} (hA : MeasurableSet A) (c : ℝ) :
    (∫⁻ X, A.indicator (fun _ => (1 : ℝ≥0∞)) X ∂law c) = law c A := by
  rw [lintegral_indicator hA,lintegral_const,Measure.restrict_apply_univ,one_mul]

end
end Physical186
end

section
open PrimeGap186 PrimeGap186.PhysicalIntegralBridge MeasureTheory
open scoped ENNReal Classical

namespace Physical186
noncomputable section

def slice (j : ℕ) (t : ℝ) := residual j t ∩ Set.Ici 0

theorem measurableSet_slice (j : ℕ) (t : ℝ) : MeasurableSet (slice j t) :=
  (residual_measurable j t).inter measurableSet_Ici

theorem width_succ (j : ℕ) : width (j+1) = width j + (trialMesh : ℝ) := by
  rw [width,width,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

theorem width_nonneg (j : ℕ) : 0 ≤ width j := mul_nonneg (Nat.cast_nonneg _) mesh_pos.le

theorem slice_volume (j : ℕ) (t : ℝ) : volume (slice j t) ≤ ENNReal.ofReal (trialMesh : ℝ) := by
  have he : residual j t = Set.Ico (width j - t) (width (j+1) - t) := by
    ext x
    exact and_congr sub_le_iff_le_add.symm lt_sub_iff_add_lt.symm
  refine (measure_mono (show slice j t ⊆ residual j t from Set.inter_subset_left)).trans ?_
  rw [he,Real.volume_Ico,width_succ]
  exact (congrArg ENNReal.ofReal (by ring : width j + (trialMesh:ℝ) - t - (width j - t) =
    (trialMesh:ℝ))).le

theorem density_residual (c : ℝ) (j : ℕ) (t : ℝ) :
    densityLaw c (residual j t) =
      ∫⁻ x in slice j t, ENNReal.ofReal (dickmanRho (x / c)) := by
  rw [densityLaw,withDensity_apply _ (residual_measurable _ _),
    Measure.restrict_restrict (residual_measurable _ _)]
  rfl

theorem density_volume_le {c t U : ℝ} {j : ℕ}
    (hu : ∀ x ∈ slice j t, dickmanRho (x / c) ≤ U) :
    densityLaw c (residual j t) ≤ volume (slice j t) * ENNReal.ofReal U := by
  rw [density_residual,mul_comm,← Measure.restrict_apply_univ,← lintegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (measurableSet_slice j t)] with x hx
  exact ENNReal.ofReal_le_ofReal (hu x hx)

theorem volume_le_density {c t L : ℝ} {j : ℕ}
    (hl : ∀ x ∈ slice j t, L ≤ dickmanRho (x / c)) :
    volume (slice j t) * ENNReal.ofReal L ≤ densityLaw c (residual j t) := by
  rw [density_residual,mul_comm,← Measure.restrict_apply_univ,← lintegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (measurableSet_slice j t)] with x hx
  exact ENNReal.ofReal_le_ofReal (hl x hx)

theorem density_le {c t U : ℝ} {j : ℕ}
    (hu : ∀ x ∈ slice j t, dickmanRho (x / c) ≤ U) :
    densityLaw c (residual j t) ≤ ENNReal.ofReal ((trialMesh:ℝ) * U) := by
  rw [ENNReal.ofReal_mul mesh_pos.le]
  exact (density_volume_le hu).trans (mul_le_mul_left (slice_volume _ _) _)

theorem density_diff_le {b c t L U : ℝ} {j : ℕ}
    (hu : ∀ x ∈ slice j t, dickmanRho (x / b) ≤ U)
    (hl : ∀ x ∈ slice j t, L ≤ dickmanRho (x / c)) :
    densityLaw b (residual j t) - densityLaw c (residual j t) ≤
      ENNReal.ofReal ((trialMesh:ℝ) * max 0 (U - L)) := by
  have h : ENNReal.ofReal U ≤ ENNReal.ofReal (max 0 (U-L)) + ENNReal.ofReal L :=
    (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp (le_max_right _ _))).trans ENNReal.ofReal_add_le
  rw [tsub_le_iff_right,ENNReal.ofReal_mul mesh_pos.le]
  refine (density_volume_le hu).trans ?_
  refine (mul_le_mul_right h _).trans ?_
  rw [mul_add]
  exact add_le_add (mul_le_mul_left (slice_volume _ _) _) (volume_le_density hl)

theorem density_empty {j : ℕ} {t : ℝ} (h : width (j+1) ≤ t) (c : ℝ) :
    densityLaw c (residual j t) = 0 := by
  have he : slice j t = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
    hx.1.2.not_ge (h.trans (le_add_of_nonneg_left hx.2))
  rw [density_residual,he,setLIntegral_empty]

theorem density_same_empty {j : ℕ} {t b c : ℝ} (hc : 0 < c)
    (h : width (j+1) ≤ t+c) :
    densityLaw b (residual j t) - densityLaw c (residual j t) = 0 := by
  have hx (x : ℝ) (hx : x ∈ slice j t) : dickmanRho (x/c) = 1 := by
    have hlt : x + t < width (j+1) := hx.1.2
    exact dickmanRho_analytic.2.1 _ ⟨div_nonneg hx.2 hc.le,
      (div_le_one hc).mpr (by linarith)⟩
  apply tsub_eq_zero_of_le
  exact (density_volume_le (fun x _ => (dickmanRho_analytic.2.2.2.2.2.1 (x/b)).2)).trans
    (volume_le_density (fun x h => (hx x h).ge))

end
end Physical186
end

section
open PrimeGap186 MeasureTheory
open scoped ENNReal Classical

namespace Physical186
noncomputable section

theorem residual_zero (j : ℕ) : residual j 0 = interval j := by
  simp [residual]

theorem width_ratio (j M : ℕ) : width j / width M = (j:ℝ) / M := by
  exact mul_div_mul_right _ _ mesh_pos.ne'

theorem shifted_lower {x t : ℝ} {j k : ℕ} (hx : x ∈ slice j t)
    (ht : t ≤ width k) : width (j-k) ≤ x := by
  by_cases hjk : k ≤ j
  · have h : width j ≤ x+t := hx.1.1
    have hsub : width (j-k) = width j - width k := by
      rw [width,width,width,Nat.cast_sub hjk,sub_mul]
    rw [hsub]
    linarith
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge hjk)]
  simpa [width] using (show 0 ≤ x from hx.2)

theorem shifted_upper {x t : ℝ} {j k : ℕ} (hx : x ∈ slice j t)
    (ht : width k ≤ t) : x ≤ width (j+1-k) := by
  have h : x+t < width (j+1) := hx.1.2
  have hsub : width (j+1) - width k ≤ width (j+1-k) := by
    rw [width,width,width,← sub_mul]
    refine mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr ?_) mesh_pos.le
    exact_mod_cast (show j+1 ≤ j+1-k+k by omega)
  linarith

theorem rho_up {x c : ℝ} {j M : ℕ} (hc : 0 < c) (hM : c ≤ width M)
    (hx : width j ≤ x) :
    dickmanRho (x/c) ≤ dickmanRho ((j:ℝ)/M) := by
  have hx0 := (width_nonneg j).trans hx
  rw [← width_ratio]
  exact dickmanRho_analytic.2.2.2.2.2.2.1
    (div_nonneg (width_nonneg j) (width_nonneg M)) (div_nonneg hx0 hc.le)
    (div_le_div₀ hx0 hx hc hM)

theorem rho_down {x c : ℝ} {j M : ℕ} (hM : 0 < M) (hc : width M ≤ c)
    (hx0 : 0 ≤ x) (hx : x ≤ width j) :
    dickmanRho ((j:ℝ)/M) ≤ dickmanRho (x/c) := by
  rw [← width_ratio]
  exact dickmanRho_analytic.2.2.2.2.2.2.1
    (div_nonneg hx0 ((width_pos hM).le.trans hc))
    (div_nonneg (width_nonneg j) (width_nonneg M))
    (div_le_div₀ (width_nonneg j) hx (width_pos hM) hc)

theorem rho_nonneg (x : ℝ) : 0 ≤ dickmanRho x := (dickmanRho_analytic.2.2.2.2.2.1 _).1

end
end Physical186
end

section
open PrimeGap186 PrimeGap186.PhysicalIntegralBridge MeasureTheory Finset
open scoped Classical ENNReal

namespace Physical186
noncomputable section

def decay (θ s : ℝ) := ENNReal.ofReal (Real.exp (-(θ*s)))

def smoothDensity (a θ : ℝ) := (densityLaw a).withDensity (decay θ)

theorem measurable_decay (θ : ℝ) : Measurable (decay θ) := by
  unfold decay
  fun_prop

theorem smoothDensity_eq (a θ : ℝ) :
    smoothDensity a θ = (volume.restrict (Set.Ici (0:ℝ))).withDensity
      (fun s => ENNReal.ofReal (dickmanRho (s/a) * Real.exp (-(θ*s)))) := by
  have hf : Measurable (fun s => ENNReal.ofReal (dickmanRho (s/a))) :=
    (dickmanRho_analytic.2.2.2.1.comp (measurable_id.div_const _)).ennreal_ofReal
  rw [smoothDensity,densityLaw,← withDensity_mul _ hf (measurable_decay θ)]
  congr 1
  funext s
  rw [Pi.mul_apply,ENNReal.ofReal_mul (rho_nonneg _)]
  rfl

def cellsμ (a b c θ : ℝ) (e : Fin 2) (n : ℕ)
    (i : Fin (n + e.val + 1)) : Measure ℝ :=
  if i.val = 0 then smoothDensity a θ
  else if i.val ≤ e.val then intensity a b else intensity a c

def sampleCell {m : ℕ} (μ : Fin m → Measure ℝ) (j : ℕ) (s : ℝ) :=
  ∫⁻ x, (interval j).indicator (fun _ => (1 : ℝ≥0∞)) (s + ∑ i, x i) ∂Measure.pi μ

theorem sampleCell_succ {n : ℕ} (μ : Fin (n+1) → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (j : ℕ) (s : ℝ) :
    sampleCell μ j s = ∫⁻ y, sampleCell (fun i : Fin n => μ i.succ) j (s+y) ∂μ 0 := by
  let f := fun x : Fin (n+1) → ℝ =>
    (interval j).indicator (fun _ => (1 : ℝ≥0∞)) (s + ∑ i, x i)
  have hf : Measurable f := measurable_const.indicator
    ((measurable_const.add (measurable_sum _ (fun i _ => measurable_pi_apply i)))
      (interval_measurable _))
  let e := (measurePreserving_piFinSuccAbove μ 0).symm
  unfold sampleCell
  rw [← e.lintegral_comp hf]
  refine (lintegral_prod _ (hf.comp e.measurable).aemeasurable).trans ?_
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv_apply,
    Fin.sum_univ_succ,Fin.insertNth_apply_same,Fin.zero_succAbove,Fin.cons_succ,cast_eq,
    ← add_assoc,Function.comp_apply,f,Fin.insertNth_zero]

theorem sampleCell_mass {m : ℕ} (μ : Fin m → Measure ℝ) (j : ℕ) :
    sampleCell μ j 0 = Measure.pi μ ((fun x => ∑ i, x i) ⁻¹' interval j) := by
  have hm : Measurable (fun x : Fin m → ℝ => ∑ i, x i) := by fun_prop
  have he : (fun x : Fin m → ℝ =>
      (interval j).indicator (fun _ => (1:ℝ≥0∞)) ((0:ℝ) + ∑ i, x i)) =
      ((fun x => ∑ i, x i) ⁻¹' interval j).indicator (fun _ => 1) := by
    funext x
    simp [Set.indicator]
  rw [sampleCell,he,lintegral_indicator (hm (interval_measurable j)),lintegral_const,
    Measure.restrict_apply_univ,one_mul]

def layer (a b c θ : ℝ) (e : Fin 2) (n j : ℕ) :=
  sampleCell (cellsμ a b c θ e n) j 0

def extraμ (a b c : ℝ) (e : Fin 2) (n : ℕ) (i : Fin (n + e.val)) : Measure ℝ :=
  if i.val < e.val then intensity a b else intensity a c

theorem cellsμ_sigma (a b c θ : ℝ) (e : Fin 2) (n : ℕ) (i : Fin (n+e.val+1)) :
    SigmaFinite (cellsμ a b c θ e n i) := by
  unfold cellsμ smoothDensity densityLaw decay intensity
  split_ifs <;> infer_instance

theorem layer_eq (a b c θ : ℝ) (e : Fin 2) (n j : ℕ) :
    layer a b c θ e n j =
      ∫⁻ s, decay θ s * sampleCell (extraμ a b c e n) j s ∂densityLaw a := by
  let _ := cellsμ_sigma a b c θ e n
  have he : (fun i : Fin (n+e.val) => cellsμ a b c θ e n i.succ) = extraμ a b c e n := by
    funext i
    simp [cellsμ,extraμ]
  rw [layer,sampleCell_succ,he]
  change (∫⁻ s, sampleCell (extraμ a b c e n) j (0+s) ∂smoothDensity a θ) = _
  rw [smoothDensity,lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (measurable_decay _) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [Pi.mul_apply,zero_add]

end
end Physical186
end

section
open PrimeGap186 PrimeGap186.PhysicalIntegralBridge MeasureTheory Finset
open scoped ENNReal Classical

namespace Physical186
noncomputable section

def layered (a b c θ : ℝ) (e : Fin 2) (k j : ℕ) :=
  ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ * ((n.choose k : ℝ≥0∞) * layer a b c θ e n j)

theorem series_terms (a : ℝ) (μ : Config) {H : ℕ → ℝ → ℝ → ℝ≥0∞}
    (hm : ∀ n, Measurable (Function.uncurry (H n))) :
    seriesIntegral a μ H = ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ *
      ∫⁻ s, ∫⁻ x, H n s (s+∑ i, x i) ∂tuples μ n ∂densityLaw a := by
  have hh (n : ℕ) : Measurable (fun s => ∫⁻ x, H n s (s+∑ i, x i) ∂tuples μ n) := by
    refine Measurable.lintegral_prod_right ?_
    exact (hm n).comp (measurable_fst.prodMk (measurable_fst.add (measurable_sum _ (fun i _ =>
      (measurable_pi_apply i).comp measurable_snd))))
  rw [seriesIntegral,lintegral_tsum]
  · exact tsum_congr (fun n => lintegral_const_mul _ (hh n))
  · exact fun n => (measurable_const.mul (hh n)).aemeasurable

theorem extra_zero {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) (b : ℝ) (n j : ℕ) (s : ℝ) :
    sampleCell (extraμ a b c 0 n) j s =
      ∫⁻ x, (interval j).indicator (fun _ => (1 : ℝ≥0∞)) (s + ∑ i, x i)
        ∂tuples (window ha hac) n := by
  have he : extraμ a b c 0 n = (fun _ : Fin n => intensity a c) := by
    funext i
    simp [extraμ]
  rw [sampleCell,he]
  rfl

theorem series_jet {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) (j k : ℕ) :
    seriesIntegral a (window ha hac) (jetIntegrand j k) = layered a c c 0 0 k j := by
  rw [series_terms a _ (H := jetIntegrand j k) (fun _ =>
    measurable_const.indicator (measurable_snd (interval_measurable j)))]
  refine tsum_congr ?_
  intro n
  refine congrArg ((n.factorial : ℝ≥0∞)⁻¹ * ·) ?_
  rw [layer_eq,← lintegral_const_mul' (n.choose k : ℝ≥0∞) _ (by finiteness)]
  apply lintegral_congr
  intro s
  rw [extra_zero ha hac]
  simp only [decay,zero_mul,neg_zero,Real.exp_zero,ENNReal.ofReal_one,one_mul]
  rw [← lintegral_const_mul' (n.choose k : ℝ≥0∞) _ (by finiteness)]
  apply lintegral_congr
  intro x
  simp [jetIntegrand,Set.indicator]

theorem series_tilt {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) (b θ : ℝ) (j : ℕ) :
    seriesIntegral a (window ha hac) (tiltedIntegrand j θ) = layered a b c θ 0 0 j := by
  have hm (n : ℕ) : Measurable (Function.uncurry (tiltedIntegrand j θ n)) :=
    ((measurable_decay θ).comp measurable_fst).indicator (measurable_snd (interval_measurable j))
  rw [series_terms _ _ hm]
  refine tsum_congr ?_
  intro n
  rw [Nat.choose_zero_right,Nat.cast_one,one_mul,layer_eq]
  refine congrArg (_ * ·) (lintegral_congr ?_)
  intro s
  rw [extra_zero ha hac,← lintegral_const_mul' (decay θ s) _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  simp [tiltedIntegrand,decay,Set.indicator]

end
end Physical186
end

section
open PrimeGap186 PrimeGap186.PhysicalIntegralBridge MeasureTheory Finset
open scoped ENNReal Classical

namespace Physical186
noncomputable section

theorem width_mono : Monotone width :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) mesh_pos.le

theorem cellsμ_lower (a b c θ : ℝ) (e : Fin 2) (n : ℕ) (i : Fin (n+e.val+1)) :
    ∀ᵐ t ∂cellsμ a b c θ e n i, (if i.val = 0 then 0 else a) ≤ t := by
  unfold cellsμ
  split
  · rw [smoothDensity_eq]
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ici)
  · split_ifs <;> exact (intensity_ae _ _).mono fun _ h => h.1.le

theorem cellsμ_nonneg {a : ℝ} (ha : 0 ≤ a) (b c θ : ℝ) (e : Fin 2) (n : ℕ)
    (i : Fin (n+e.val+1)) : ∀ᵐ t ∂cellsμ a b c θ e n i, 0 ≤ t := by
  filter_upwards [cellsμ_lower a b c θ e n i] with t ht
  split at ht
  · exact ht
  · exact ha.trans ht

theorem layer_zero {a b c θ : ℝ} {e : Fin 2} {n j : ℕ}
    (hle : width (j+1) ≤ (↑(n+e.val) : ℝ) * a) :
    layer a b c θ e n j = 0 := by
  let _ := cellsμ_sigma a b c θ e n
  rw [layer,sampleCell_mass]
  apply measure_eq_zero_iff_ae_notMem.mpr
  have hs : ∀ᵐ x ∂Measure.pi (cellsμ a b c θ e n), ∀ i,
      (if i.val = 0 then 0 else a) ≤ x i :=
    Filter.eventually_all.2 (fun i =>
      (Measure.tendsto_eval_ae_ae (i:=i)).eventually (cellsμ_lower _ _ _ _ _ _ i))
  filter_upwards [hs] with x hx
  intro hxj
  apply hxj.2.not_ge
  refine hle.trans ?_
  simp only [Fin.sum_univ_succ]
  refine le_trans ?_ (le_add_of_nonneg_left (by simpa using hx 0))
  have hh (i : Fin (n+e.val)) : a ≤ x i.succ := by simpa using hx i.succ
  simpa using sum_le_sum (fun i (_ : i ∈ univ) => hh i)

theorem layered_sum {M A m j : ℕ} (hm : M ≤ m*A) (hj : j < M) (b c θ : ℝ) (e : Fin 2) (k : ℕ) :
    layered (width A) b c θ e k j = ∑ n ∈ range m, (n.factorial : ℝ≥0∞)⁻¹ *
      ((n.choose k : ℝ≥0∞) * layer (width A) b c θ e n j) := by
  apply tsum_eq_sum
  intro n hn
  have ht : m ≤ n + e.val := (not_lt.mp (mt mem_range.mpr hn)).trans (Nat.le_add_right _ _)
  have hw := width_mono (show j+1 ≤ (n+e.val)*A from
    (show j+1 ≤ M from hj).trans (hm.trans (Nat.mul_le_mul_right _ ht)))
  have he : width ((n+e.val)*A) = (↑(n+e.val) : ℝ) * width A := by
    rw [width,width,Nat.cast_mul,mul_assoc]
  rw [layer_zero (hw.trans_eq he),mul_zero,mul_zero]

end
end Physical186
end

section
open PrimeGap186 PrimeGap186.PhysicalIntegralBridge MeasureTheory Finset Polynomial
open scoped ENNReal Classical

namespace Physical186
noncomputable section

def carry (m : ℕ) := (eulerianCarryPolynomial m).map (Rat.castHom ℝ)

theorem carry_nonneg {m : ℕ} (hm : 0 < m) (j : ℕ) : 0 ≤ (carry m).coeff j :=
  envelope_coeff_map_rat_nonneg _ (fun i => (eulerianCarryPolynomial_coeff_nonneg_le m i hm).1) j

structure Mixture where
  bins : Finset ℕ
  weights : ℕ → ℝ
  nonneg : ∀ i ∈ bins, 0 ≤ weights i

namespace Mixture

def poly (P : Mixture) : ℝ[X] := ∑ i ∈ P.bins, monomial i (P.weights i)

def md (P : Mixture) : Measure ℝ :=
  ∑ i ∈ P.bins, ENNReal.ofReal (P.weights i / (trialMesh:ℝ)) •
    volume.restrict (Set.Ico ((i:ℝ) * (trialMesh:ℝ)) (((i:ℝ) + 1) * (trialMesh:ℝ)))

theorem coeff_nonneg (P : Mixture) (j : ℕ) : 0 ≤ P.poly.coeff j :=
  envelope_monomial_sum_coeff_nonneg _ _ P.nonneg j

theorem dom {M m j : ℕ} (hm : 0 < m) (hj : j < M) (μ : Fin m → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] (hμ : ∀ i, ∀ᵐ x ∂μ i, 0 ≤ x)
    (P : Fin m → Mixture) (hp : ∀ i, (μ i).restrict (Set.Iio (width M)) ≤ (P i).md) :
    sampleCell μ j 0 ≤ ENNReal.ofReal (((∏ i, (P i).poly) * carry m).coeff j) := by
  let E := (fun x : Fin m → ℝ => ∑ i, x i) ⁻¹' interval j
  have he (x) (hx : x ∈ E) : (∑ i, x i) < width M :=
    hx.2.trans_le (width_mono hj)
  have hl := congrArg (fun η : Measure (Fin m → ℝ) => η Set.univ)
    (pi_restrict_low_output_eq μ hμ E (width M) he)
  simp only [Measure.restrict_apply_univ] at hl
  rw [sampleCell_mass,hl]
  refine ((pi_mono_coordinatewise _ _ hp) E).trans ?_
  have h := physical_cell_mixture_sum_mass_eq_eulerian m j hm _ mesh_pos
    (fun i => (P i).bins) (fun i => (P i).weights) (fun i => (P i).nonneg)
  have hs : Measurable (fun x : Fin m → ℝ => ∑ i, x i) := by fun_prop
  dsimp only at h
  rw [Measure.map_apply hs measurableSet_Ico] at h
  simp only [E,interval,width,Nat.cast_add,Nat.cast_one]
  exact h.le

def reciprocal (A B : ℕ) : Mixture :=
  ⟨Ico A B,fun i => (i:ℝ)⁻¹,fun i _ => by positivity⟩

theorem reciprocal_dom {A B : ℕ} (hA : 0 < A) (hB : A ≤ B) :
    intensity (width A) (width B) ≤ (reciprocal A B).md := by
  rw [intensity,physical_withDensity_Ioc_eq_Ico]
  refine withDensity_physical_cells_le _ mesh_pos A B hB _ _ ?_
  intro i hi
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  apply ENNReal.ofReal_le_ofReal
  have hp := width_pos (hA.trans_le (mem_Ico.mp hi).1)
  exact (one_div_le_one_div_of_le hp hx.1).trans_eq
    (by simp [reciprocal,width,mul_inv_rev,div_eq_mul_inv,mul_comm])

def base (M : ℕ) (g : ℕ → ℝ) (hg : ∀ j < M, 0 ≤ g j) : Mixture :=
  ⟨range M,fun j => (trialMesh:ℝ)*g j,
    fun _ hj => mul_nonneg mesh_pos.le (hg _ (mem_range.mp hj))⟩

def Upper (M A : ℕ) (θ : ℝ) (g : ℕ → ℝ) : Prop :=
  ∀ j < M, dickmanRho ((j:ℝ) / A) * Real.exp (-(θ * width j)) ≤ g j

theorem Upper.nonneg {M A : ℕ} {θ : ℝ} {g : ℕ → ℝ} (hg : Upper M A θ g) :
    ∀ j < M, 0 ≤ g j :=
  fun j hj => (mul_nonneg (rho_nonneg _) (Real.exp_pos _).le).trans (hg j hj)

theorem base_dom {M A : ℕ} {θ : ℝ} {g : ℕ → ℝ} (hA : 0 < A) (hθ : 0 ≤ θ) (hg : Upper M A θ g) :
    (smoothDensity (width A) θ).restrict (Set.Iio (width M)) ≤ (base M g hg.nonneg).md := by
  rw [smoothDensity_eq,withDensity_Ici_zero_restrict_Iio]
  dsimp only [md,base,width]
  refine withDensity_physical_range_le _ mesh_pos M _ _ ?_
  intro i hi
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  apply ENNReal.ofReal_le_ofReal
  have hu := rho_up (width_pos hA) le_rfl (show width i ≤ x from hx.1)
  have he := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
    (show width i ≤ x from hx.1) hθ))
  refine (mul_le_mul hu he (Real.exp_pos _).le (rho_nonneg _)).trans ?_
  simpa only [mul_div_cancel_left₀ _ mesh_pos.ne'] using hg i (mem_Ico.mp hi).2

end Mixture
end
end Physical186
end

section
open PrimeGap186 PrimeGap186.PhysicalIntegralBridge MeasureTheory Finset Polynomial
open scoped ENNReal Classical

namespace Physical186
noncomputable section

def smoothPoly (M : ℕ) (g : ℕ → ℝ) : ℝ[X] :=
  ∑ i ∈ range M, monomial i ((trialMesh:ℝ) * g i)

def recipPoly (A B : ℕ) := (Mixture.reciprocal A B).poly

def layerPoly (M A B H : ℕ) (g : ℕ → ℝ) (e : Fin 2) (n : ℕ) :=
  smoothPoly M g * recipPoly A B ^ e.val * recipPoly A H ^ n * carry (n+e.val+1)

def jetPoly (M A B H : ℕ) (g : ℕ → ℝ) (e : Fin 2) (k m : ℕ) :=
  ∑ n ∈ range m, C ((n.factorial:ℝ)⁻¹ * (n.choose k:ℝ)) * layerPoly M A B H g e n

variable {M A B H j : ℕ} {θ : ℝ} {g : ℕ → ℝ}

theorem smoothPoly_nonneg (hg : ∀ i < M, 0 ≤ g i) (j : ℕ) :
    0 ≤ (smoothPoly M g).coeff j :=
  (Mixture.base M g hg).coeff_nonneg j

theorem recipPoly_nonneg (A B j : ℕ) : 0 ≤ (recipPoly A B).coeff j :=
  (Mixture.reciprocal A B).coeff_nonneg j

theorem layerPoly_nonneg (hg : ∀ i < M, 0 ≤ g i) (A B H : ℕ) (e : Fin 2) (n j : ℕ) :
    0 ≤ (layerPoly M A B H g e n).coeff j :=
  coefficient_mul_nonneg
    (coefficient_mul_nonneg
      (coefficient_mul_nonneg (smoothPoly_nonneg hg)
        (coefficient_pow_nonneg (recipPoly_nonneg _ _) _))
      (coefficient_pow_nonneg (recipPoly_nonneg _ _) _))
    (carry_nonneg (Nat.succ_pos _)) j

theorem layer_le (hA : 0 < A) (hB : A ≤ B) (hH : A ≤ H)
    (hθ : 0 ≤ θ) (hg : Mixture.Upper M A θ g) (hj : j < M) (e : Fin 2) (n : ℕ) :
    layer (width A) (width B) (width H) θ e n j ≤
      ENNReal.ofReal ((layerPoly M A B H g e n).coeff j) := by
  let μ := cellsμ (width A) (width B) (width H) θ e n
  let _ := cellsμ_sigma (width A) (width B) (width H) θ e n
  let P (i : Fin (n + e.val + 1)) : Mixture :=
    if i.val = 0 then Mixture.base M g hg.nonneg
    else if i.val ≤ e.val then Mixture.reciprocal A B else Mixture.reciprocal A H
  have hdom (i : Fin (n+e.val+1)) : (μ i).restrict (Set.Iio (width M)) ≤ (P i).md := by
    dsimp only [μ,P,cellsμ]
    split
    · exact Mixture.base_dom hA hθ hg
    · split
      · exact Measure.restrict_le_self.trans (Mixture.reciprocal_dom hA hB)
      · exact Measure.restrict_le_self.trans (Mixture.reciprocal_dom hA hH)
  have he : (∏ i, (P i).poly) = smoothPoly M g * recipPoly A B ^ e.val * recipPoly A H ^ n := by
    rw [← firstOuterLow_coordinate_polynomial_product]
    refine prod_congr rfl ?_
    intro i _
    unfold P
    split_ifs <;> rfl
  have h := Mixture.dom (Nat.succ_pos _) hj μ
    (cellsμ_nonneg (width_nonneg _) _ _ _ _ _) P hdom
  rw [he] at h
  exact h

theorem jet_term_nonneg (hg : ∀ i < M, 0 ≤ g i) (A B H : ℕ) (e : Fin 2) (n k j : ℕ) :
    0 ≤ (n.factorial:ℝ)⁻¹ * (n.choose k:ℝ) * (layerPoly M A B H g e n).coeff j :=
  mul_nonneg (by positivity) (layerPoly_nonneg hg _ _ _ _ _ _)

theorem layered_le {m : ℕ} (hA : 0 < A) (hB : A ≤ B) (hH : A ≤ H)
    (hθ : 0 ≤ θ) (hg : Mixture.Upper M A θ g) (hj : j < M) (hm : M ≤ m*A)
    (e : Fin 2) (k : ℕ) :
    (layered (width A) (width B) (width H) θ e k j).toReal ≤
      (jetPoly M A B H g e k m).coeff j := by
  rw [layered_sum hm hj,jetPoly,finsetSum_coeff]
  simp only [coeff_C_mul]
  have h0 (n : ℕ) := jet_term_nonneg hg.nonneg A B H e n k j
  have hpos := sum_nonneg (s := range m) (fun n _ => h0 n)
  refine le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_) (ENNReal.toReal_ofReal hpos).le
  rw [ENNReal.ofReal_sum_of_nonneg (fun n _ => h0 n)]
  refine sum_le_sum ?_
  intro n _
  have hf : 0 < (n.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos hf,ENNReal.ofReal_natCast,ENNReal.ofReal_natCast,mul_assoc]
  exact mul_le_mul_right (mul_le_mul_right (layer_le hA hB hH hθ hg hj e n) _) _

end
end Physical186
end

section
open PrimeGap186 PrimeGap186.PhysicalIntegralBridge MeasureTheory Finset
open scoped ENNReal Classical

namespace Physical186
noncomputable section

theorem extra_one {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hac : a ≤ c)
    (n j : ℕ) (s : ℝ) :
    sampleCell (extraμ a b c 1 n) j s =
      ∫⁻ x, ∫⁻ y, (interval j).indicator (fun _ => (1 : ℝ≥0∞)) ((s + ∑ i, x i)+y)
        ∂intensity a b ∂tuples (window ha hac) n := by
  let μ : Fin (n+1) → Measure ℝ := extraμ a b c 1 n
  let : IsFiniteMeasure (intensity a b) := intensity_finite ha hab
  let : IsFiniteMeasure (intensity a c) := intensity_finite ha hac
  let _ (i : Fin (n+1)) : IsFiniteMeasure (μ i) := by unfold μ extraμ; split_ifs <;> infer_instance
  have he : (fun i : Fin n => μ i.succ) = fun _ => intensity a c := by
    funext i
    simp [μ,extraμ]
  have h0 : μ 0 = intensity a b := by simp [μ,extraμ]
  have hm : Measurable (fun z : ℝ × (Fin n → ℝ) =>
      (interval j).indicator (fun _ => (1 : ℝ≥0∞)) (s + z.1 + ∑ i, z.2 i)) :=
    measurable_const.indicator ((show Measurable (fun z : ℝ × (Fin n → ℝ) =>
      s + z.1 + ∑ i, z.2 i) from by fun_prop) (interval_measurable _))
  rw [sampleCell_succ μ,he,h0]
  simp only [sampleCell]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro y
  rw [add_right_comm]

theorem series_witness {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hac : a ≤ c)
    (θ : ℝ) (j : ℕ) :
    seriesIntegral a (window ha hac) (witnessIntegrand a b θ j) =
      layered a b c θ 1 0 j := by
  let : IsFiniteMeasure (intensity a b) := intensity_finite ha hab
  have hm (n : ℕ) : Measurable (Function.uncurry (witnessIntegrand a b θ j n)) := by
    have hnum : Measurable (fun z : (ℝ × ℝ) × ℝ => decay θ z.1.1) :=
      (measurable_decay θ).comp measurable_fst.fst
    have hadd : Measurable (fun z : (ℝ × ℝ) × ℝ => z.1.2 + z.2) := by fun_prop
    exact (hnum.indicator (hadd (interval_measurable j))).lintegral_prod_right'
  rw [series_terms _ _ hm]
  refine tsum_congr ?_
  intro n
  rw [Nat.choose_zero_right,Nat.cast_one,one_mul,layer_eq]
  refine congrArg (_ * ·) (lintegral_congr ?_)
  intro s
  rw [extra_one ha hab hac,← lintegral_const_mul' (decay θ s) _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  rw [witnessIntegrand,← lintegral_const_mul' (decay θ s) _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro y
  simp [decay,Set.indicator]

end
end Physical186
end

section
open PrimeGap186 PrimeGap186.PhysicalIntegralBridge MeasureTheory Finset Polynomial
open scoped ENNReal Classical

namespace Physical186
noncomputable section

variable {b : Fin 6} {q M A B m j : ℕ} {g : ℕ → ℝ}

theorem tilt_anti {a x θ : ℝ} (ha : a ≤ x) (hθ : 0 ≤ θ) (Y : Config) :
    tilt x θ Y ≤ tilt a θ Y := by
  have hs : small a Y ≤ small x Y := measureReal_mono (Set.Ioc_subset_Ioc le_rfl ha)
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hs hθ))

theorem lowBase_align (hk : physicalSourceComponentKind b q = 0) {a : ℝ} (ha : a ≤ cutLo b q) (j : ℕ) :
    lowBase b q j ≤ oneCellKernel (hardCap b) (tilt a (rate b q)) j :=
  integral_mono_of_nonneg (ae_of_all _ (fun _ => (Real.exp_pos _).le))
    (tilt_integrable (low_pos hk).2 a).integrableOn (ae_of_all _ (tilt_anti ha (low_pos hk).2))

theorem lowWitness_align (hk : physicalSourceComponentKind b q = 0) {a y : ℝ}
    (ha : 0 < a) (hx : a ≤ cutLo b q) (hy : cutHi b q ≤ y) (j : ℕ) :
    lowWitness b q j ≤ oneCellKernel (hardCap b) (mark a y * tilt a (rate b q)) j := by
  have hθ := (low_pos hk).2
  refine integral_mono_of_nonneg (ae_of_all _ (fun _ =>
    mul_nonneg measureReal_nonneg (Real.exp_pos _).le)) (mark_integrable hθ ha y _ _) (ae_of_all _ ?_)
  intro X
  have hf : oneCount X (Set.Ioc a y) ≠ ∞ :=
    ne_top_of_le_ne_top (oneCount_Ioi ha X).1 (measure_mono fun _ h => h.1)
  have hm : mark (cutLo b q) (cutHi b q) X ≤ mark a y X :=
    measureReal_mono (Set.Ioc_subset_Ioc hx hy) hf
  exact mul_le_mul hm (tilt_anti hx hθ X) (Real.exp_pos _).le measureReal_nonneg

structure LowInput (b : Fin 6) (q M A B m : ℕ) (g : ℕ → ℝ) : Prop where
  first : 0 < A
  le_last : A ≤ B
  last : B ≤ hardCap b
  lo : width A ≤ cutLo b q
  hi : cutHi b q ≤ width B
  smooth : Mixture.Upper M A (rate b q) g
  stop : M ≤ m*A

theorem low_to_kernel_le (hk : physicalSourceComponentKind b q = 0)
    (h : LowInput b q M A B m g) (hj : j < M) :
    lowBase b q j ≤ (jetPoly M A B (hardCap b) g 0 0 m).coeff j ∧
    lowWitness b q j ≤ (jetPoly M A B (hardCap b) g 1 0 m).coeff j := by
  have hc := hardCap_pos b
  have hC := hardCap_top b
  have ha := width_pos h.first
  have hab := width_mono h.le_last
  have hH := h.le_last.trans h.last
  have hac := width_mono hH
  constructor
  · refine (lowBase_align hk h.lo j).trans ?_
    rw [tiltedKernel_eq hc hC ha hac,series_tilt ha hac (width B)]
    exact layered_le h.first h.le_last hH (low_pos hk).2 h.smooth hj h.stop 0 0
  · refine (lowWitness_align hk ha h.lo h.hi j).trans ?_
    rw [witnessKernel_eq hc hC ha hac hab (width_mono h.last),series_witness ha hab hac]
    exact layered_le h.first h.le_last hH (low_pos hk).2 h.smooth hj h.stop 1 0

def splitIndex (b : Fin 6) : ℕ := ![24576,19660,22390,17912,22488,17990] b

theorem splitIndex_pos : ∀ b, 0 < splitIndex b := by decide
theorem splitIndex_le : ∀ b, splitIndex b ≤ hardCap b := by decide

theorem splitIndex_eq (b : Fin 6) : splitPoint b = width (splitIndex b) := by
  have h : (physicalSourceGroup b).split = (splitIndex b:ℚ) * trialMesh := by
    fin_cases b <;> norm_num [physicalSourceGroup,splitIndex]
  rw [splitPoint,h,Rat.cast_mul,Rat.cast_natCast]
  rfl

theorem high_to_kernel_le (b : Fin 6) (k : ℕ)
    (hg : ∀ i < M, dickmanRho ((i:ℝ)/splitIndex b) ≤ g i)
    (hm : M ≤ m * splitIndex b) (hj : j < M) :
    highKernel b k j ≤ (jetPoly M (splitIndex b) (hardCap b) (hardCap b) g 0 k m).coeff j := by
  have hd : Mixture.Upper M (splitIndex b) 0 g := by
    intro i hi
    simpa using hg i hi
  rw [highKernel_eq,series_jet,splitIndex_eq]
  exact layered_le (splitIndex_pos b) (splitIndex_le b) (splitIndex_le b) le_rfl hd hj hm _ _

end
end Physical186
end

section
open PrimeGap186 Finset
open scoped Classical

namespace Physical186
noncomputable section

variable {R : Type*} [CommSemiring R] [Algebra ℝ R]
  {T : Type*} [CommSemiring T] [Algebra ℝ T]
  {d : ℕ} {K : ℕ → R} {L : ℕ → T} {W V : ℕ → ℝ} {ψ : R →ₗ[ℝ] ℝ} {φ : T →ₗ[ℝ] ℝ}

def KernelBound (d : ℕ) (K : ℕ → R) (W : ℕ → ℝ) (ψ : R →ₗ[ℝ] ℝ)
    (L : ℕ → T) (V : ℕ → ℝ) (φ : T →ₗ[ℝ] ℝ) : Prop :=
  ∀ j : Fin d → ℕ, total j < N →
    W (total j) * ψ (productAt K j) ≤ V (total j) * φ (productAt L j)

theorem KernelBound.onGrid (h : KernelBound d K W ψ L V φ)
    {f : (Fin d → ℕ) → ℝ} (hf : ∀ j, 0 ≤ f j) :
    applyGrid N d K (readWeighted W ψ) f ≤ applyGrid N d L (readWeighted V φ) f := by
  refine sum_le_sum ?_
  intro j _
  split
  · rename_i hj
    exact mul_le_mul_of_nonneg_right (h _ hj) (hf _)
  · exact le_rfl

theorem KernelBound.root (h : KernelBound 40 K W ψ L V φ) :
    rootUpper K W ψ ≤ rootUpper L V φ := by
  rw [rootUpper,rootUpper,rootContraction_eq,rootContraction_eq]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (h.onGrid (fun _ => sq_nonneg _)) (by norm_num)) normalizer_nonneg

theorem KernelBound.inner (h : KernelBound 39 K W ψ L V φ) (b : Fin 6) :
    innerFaceUpper b K W ψ ≤ innerFaceUpper b L V φ := by
  rw [innerFaceUpper,innerFaceUpper,faceContraction_eq,faceContraction_eq]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (h.onGrid (faceBound_nonneg _)) (by norm_num)) normalizer_nonneg

theorem KernelBound.outer (h : KernelBound 40 K W ψ L V φ) (b : Fin 6) :
    outerFaceUpper b K W ψ ≤ outerFaceUpper b L V φ := by
  rw [outerFaceUpper,outerFaceUpper,faceContraction_eq,faceContraction_eq,
    ← applyGrid_erased N K W ψ b 0,← applyGrid_erased N L V φ b 0]
  have hh : ∀ j, 0 ≤ erasedFace b 0 j :=
    fun j => mul_nonneg (facePrice_range _).1 (faceBound_nonneg _ _)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (h.onGrid hh) (by norm_num)) normalizer_nonneg

theorem total_coord_lt {j : Fin d → ℕ} (hj : total j < N) (i : Fin d) : j i < N :=
  (single_le_sum (f := j) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_lt hj

end
end Physical186
end

section
open PrimeGap186 Finset Polynomial
open scoped Classical

namespace Physical186
noncomputable section

variable {b : Fin 6} {q d : ℕ} {K L V : ℕ → ℝ} {F : ℕ → ℕ → ℝ}

theorem low_kernel_bound (hkl : ∀ j < N, lowBase b q j ≤ K j ∧ lowWitness b q j ≤ L j)
    (hv : ∀ r < N, lowRadial b q d r ≤ V r) :
    KernelBound d (linearMark (lowBase b q) (lowWitness b q)) (lowRadial b q d) (lcoeff ℝ 1)
      (linearMark K L) V (lcoeff ℝ 1) := by
  intro j hj
  rw [lcoeff_apply,lcoeff_apply,linearMark_coeff,linearMark_coeff]
  refine mul_le_mul (hv _ hj) ?_
    (singleMark_nonneg (lowBase_nonneg b q) (lowWitness_nonneg b q) j)
    ((lowRadial_nonneg _ _ _ _).trans (hv _ hj))
  refine sum_le_sum ?_
  intro i _
  refine prod_le_prod₀ ?_ ?_
  · intro a _
    split <;> [exact lowWitness_nonneg _ _ _;exact lowBase_nonneg _ _ _]
  · intro a _
    split <;> [exact (hkl _ (total_coord_lt hj a)).2;exact (hkl _ (total_coord_lt hj a)).1]

theorem low_outer_transfer (hk : physicalSourceComponentKind b q = 0)
    (hkl : ∀ j < N, lowBase b q j ≤ K j ∧ lowWitness b q j ≤ L j)
    (hv : ∀ r < N, lowRadial b q 40 r ≤ V r) :
    (outerAmounts b q).1 ≤ rootUpper (linearMark K L) V (lcoeff ℝ 1) ∧
    (outerAmounts b q).2 ≤ outerFaceUpper b (linearMark K L) V (lcoeff ℝ 1) := by
  rw [outerAmounts,ite_eq_left hk]
  exact ⟨(low_kernel_bound hkl hv).root,(low_kernel_bound hkl hv).outer b⟩

theorem low_inner_transfer (hk : physicalSourceComponentKind b q = 0)
    (hkl : ∀ j < N, lowBase b q j ≤ K j ∧ lowWitness b q j ≤ L j)
    (hv : ∀ r < N, lowRadial b q 39 r ≤ V r) :
    innerAmount b q ≤ innerFaceUpper b (linearMark K L) V (lcoeff ℝ 1) := by
  rw [innerAmount,ite_eq_left hk]
  exact (low_kernel_bound hkl hv).inner b

theorem high_kernel_bound (hf : ∀ k ≤ 3, ∀ j < N, highKernel b k j ≤ F k j) (q d : ℕ) :
    KernelBound d (factorialMark 3 (highKernel b)) (physicalSourceRadialMask b q d) (lcoeff ℝ 3)
      (factorialMark 3 F) (physicalSourceRadialMask b q d) (lcoeff ℝ 3) := by
  intro j hj
  rw [lcoeff_apply,lcoeff_apply,factorialMark_coeff,factorialMark_coeff]
  refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (mask_nonneg _ _ _ _)
  intro l hl
  exact prod_le_prod₀ (fun i _ => factorialKernel_nonneg _ _ _ _)
    (fun i _ => hf _ (antidiag_le hl i) _ (total_coord_lt hj i))

theorem high_outer_transfer (hk : physicalSourceComponentKind b q = 2)
    (hf : ∀ k ≤ 3, ∀ j < N, highKernel b k j ≤ F k j) :
    (outerAmounts b q).1 ≤ rootUpper (factorialMark 3 F) (physicalSourceRadialMask b q 40)
      (lcoeff ℝ 3) ∧
    (outerAmounts b q).2 ≤ outerFaceUpper b (factorialMark 3 F) (physicalSourceRadialMask b q 40)
      (lcoeff ℝ 3) := by
  rw [outerAmounts,ite_eq_right (show physicalSourceComponentKind b q ≠ 0 from by omega),
    dite_eq_right (show physicalSourceComponentKind b q ≠ 1 from by omega)]
  exact ⟨(high_kernel_bound hf q 40).root,(high_kernel_bound hf q 40).outer b⟩

theorem high_inner_transfer (hk : physicalSourceComponentKind b q = 2)
    (hf : ∀ k ≤ 3, ∀ j < N, highKernel b k j ≤ F k j) :
    innerAmount b q ≤ innerFaceUpper b (factorialMark 3 F) (physicalSourceRadialMask b q 39)
      (lcoeff ℝ 3) := by
  rw [innerAmount,ite_eq_right (show physicalSourceComponentKind b q ≠ 0 from by omega),
    dite_eq_right (show physicalSourceComponentKind b q ≠ 1 from by omega)]
  exact (high_kernel_bound hf q 39).inner b

end
end Physical186
end

section
open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Finset Polynomial
open scoped Classical

namespace Physical186
noncomputable section

theorem carry_coeff {m : ℕ} (hm : 0 < m) (j : ℕ) :
    (carry m).coeff j = (eulerianNumber m j : ℝ) / m.factorial := by
  have hq : (eulerianCarryPolynomial m).coeff j =
      (eulerianNumber m j : ℚ) / m.factorial := by
    rw [eulerianCarryPolynomial_eq]
    by_cases hj : j < m
    · simp [div_eq_mul_inv,mul_comm,hj]
    · simp [div_eq_mul_inv,mul_comm,hj,
        eulerianNumber_eq_zero m j (hm.trans_le (not_lt.mp hj)) (not_lt.mp hj)]
  simp [carry,coeff_map,hq]

theorem eulerianNumber_step (m j : ℕ) (hm : 0 < m) :
    eulerianNumber (m+1) j ≤ (m+1) *
      (eulerianNumber m j + if j = 0 then 0 else eulerianNumber m (j-1)) := by
  change (j+1) * eulerianNumber m j +
    (if j = 0 then 0 else (m+1-j)*eulerianNumber m (j-1)) ≤ _
  rw [mul_add]
  apply Nat.add_le_add
  · by_cases h : j ≤ m
    · exact Nat.mul_le_mul_right _ (Nat.succ_le_succ h)
    rw [eulerianNumber_eq_zero m j (by omega) (by omega),mul_zero,mul_zero]
  · split
    · simp
    · exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

theorem carry_step {m : ℕ} (hm : 0 < m) (j : ℕ) :
    (carry (m+1)).coeff j ≤ (carry m * (1+X)).coeff j := by
  have he : (carry m * X).coeff j =
      if j = 0 then 0 else (carry m).coeff (j-1) := by
    cases j <;> simp
  rw [mul_add,mul_one,coeff_add,he,carry_coeff hm,carry_coeff (Nat.succ_pos _),
    carry_coeff hm,Nat.factorial_succ,Nat.cast_mul]
  have hf : (if j = 0 then 0 else (eulerianNumber m (j-1):ℝ) / m.factorial) =
      ((if j = 0 then 0 else eulerianNumber m (j-1):ℕ) : ℝ) / m.factorial := by
    split <;> simp
  rw [hf,← add_div,← div_div,div_le_div_iff_of_pos_right (by positivity),
    div_le_iff₀ (by positivity),mul_comm]
  exact_mod_cast eulerianNumber_step m j hm

theorem binary_geometric (Q : ℝ[X]) (t : ℕ) :
    (∑ i ∈ range (2^t), Q ^ i) = ∏ i ∈ range t, (1 + Q ^ (2^i)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ,mul_two,sum_range_add,prod_range_succ,← ih,mul_add,mul_one,sum_mul]
    simp only [pow_add]
    exact congrArg (_ + ·) (sum_congr rfl (fun _ _ => mul_comm _ _))

end
end Physical186
end

section
open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Finset Polynomial
open scoped Classical

namespace Physical186
noncomputable section

def factPower (Q : ℝ[X]) (n : ℕ) := C (n.factorial:ℝ)⁻¹ * Q ^ n

def bgTerm (Q : ℝ[X]) (e : Fin 2) (n : ℕ) := factPower Q n * carry (n+e.val+1)

def tailRatio (Q : ℝ[X]) (ℓ : ℕ) := C ((ℓ+1:ℕ):ℝ)⁻¹ * Q * (1 + X)

def tailProduct (Q : ℝ[X]) (ℓ t : ℕ) := ∏ i ∈ range t, (1 + tailRatio Q ℓ ^ (2^i))

def positiveBackground (Q : ℝ[X]) (e : Fin 2) (ℓ t : ℕ) :=
  (∑ n ∈ range ℓ, bgTerm Q e n) + bgTerm Q e ℓ * tailProduct Q ℓ t

variable {Q : ℝ[X]} (hq : ∀ i, 0 ≤ Q.coeff i)

theorem factPower_succ (Q : ℝ[X]) (n : ℕ) :
    factPower Q (n+1) = factPower Q n * (C ((n+1:ℕ):ℝ)⁻¹ * Q) := by
  rw [factPower,factPower,Nat.factorial_succ,Nat.cast_mul,mul_inv_rev,map_mul,pow_succ]
  ring

include hq

theorem factPower_nonneg (n j : ℕ) : 0 ≤ (factPower Q n).coeff j := by
  rw [factPower,coeff_C_mul]
  exact mul_nonneg (by positivity) (coefficient_pow_nonneg hq _ _)

theorem bgTerm_nonneg (e : Fin 2) (n j : ℕ) : 0 ≤ (bgTerm Q e n).coeff j :=
  coefficient_mul_nonneg (factPower_nonneg hq _) (carry_nonneg (Nat.succ_pos _)) j

theorem tailRatio_nonneg (ℓ j : ℕ) : 0 ≤ (tailRatio Q ℓ).coeff j := by
  refine coefficient_mul_nonneg (P := C ((ℓ+1:ℕ):ℝ)⁻¹ * Q) (Q := 1+X) ?_ ?_ j
  · intro i
    rw [coeff_C_mul]
    exact mul_nonneg (by positivity) (hq i)
  · intro i
    simp only [coeff_add,coeff_one,coeff_X]
    split_ifs <;> norm_num

theorem bgTerm_step (e : Fin 2) {n ℓ : ℕ} (hn : ℓ ≤ n) (j : ℕ) :
    (bgTerm Q e (n+1)).coeff j ≤ (bgTerm Q e n * tailRatio Q ℓ).coeff j := by
  have he : n+1+e.val+1 = n+e.val+1+1 := by omega
  have hstep (i : ℕ) : (factPower Q (n+1)).coeff i ≤
      (factPower Q n * (C ((ℓ+1:ℕ):ℝ)⁻¹ * Q)).coeff i := by
    rw [factPower_succ]
    refine envelope_coeff_mul_mono_right _ _ _ (factPower_nonneg hq _) ?_ _
    intro a
    rw [coeff_C_mul,coeff_C_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hq a)
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr (Nat.succ_le_succ hn))
  have hzero := carry_nonneg (show 0 < n+e.val+1 by omega)
  rw [bgTerm,bgTerm,he,tailRatio]
  refine (envelope_coeff_mul_mono_right _ _ _ (factPower_nonneg hq (n+1))
    (carry_step (Nat.succ_pos (n+e.val))) j).trans ?_
  have hm : ∀ i, 0 ≤ (carry (n+e.val+1) * (1+X)).coeff i := by
    refine coefficient_mul_nonneg hzero ?_
    intro i
    simp only [coeff_add,coeff_one,coeff_X]
    split_ifs <;> norm_num
  refine (coefficient_mul_mono_left hstep hm _).trans_eq ?_
  apply congrArg (fun p : ℝ[X] => p.coeff j)
  ac_rfl

theorem bgTerm_geometric (e : Fin 2) (ℓ i j : ℕ) :
    (bgTerm Q e (ℓ+i)).coeff j ≤ (bgTerm Q e ℓ * tailRatio Q ℓ ^ i).coeff j := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,← mul_assoc,← Nat.add_assoc]
    exact (bgTerm_step hq e (Nat.le_add_right ℓ i) _).trans
      (coefficient_mul_mono_left ih (tailRatio_nonneg hq ℓ) _)

theorem positiveBackground_le (e : Fin 2) {m ℓ t : ℕ} (hm : m ≤ ℓ + 2^t) (j : ℕ) :
    (∑ n ∈ range m, bgTerm Q e n).coeff j ≤ (positiveBackground Q e ℓ t).coeff j := by
  have hmono : (∑ n ∈ range m, bgTerm Q e n).coeff j ≤
      (∑ n ∈ range (ℓ + 2^t), bgTerm Q e n).coeff j := by
    rw [finsetSum_coeff,finsetSum_coeff]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hm)
      (fun n _ _ => bgTerm_nonneg hq e n j)
  refine hmono.trans ?_
  rw [sum_range_add,positiveBackground,tailProduct,← binary_geometric,mul_sum,
    coeff_add,coeff_add,finsetSum_coeff,finsetSum_coeff,finsetSum_coeff]
  exact add_le_add le_rfl (sum_le_sum (fun i _ => bgTerm_geometric hq e ℓ i j))

end
end Physical186
end

section
open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Finset Polynomial
open scoped Classical

namespace Physical186
noncomputable section

def lowPoly (M A B H : ℕ) (g : ℕ → ℝ) (e : Fin 2) (ℓ t : ℕ) :=
  smoothPoly M g * recipPoly A B ^ e.val * positiveBackground (recipPoly A H) e ℓ t

theorem jetPoly_low_eq (M A B H : ℕ) (g : ℕ → ℝ) (e : Fin 2) (m : ℕ) :
    jetPoly M A B H g e 0 m =
      smoothPoly M g * recipPoly A B ^ e.val * ∑ n ∈ range m, bgTerm (recipPoly A H) e n := by
  rw [jetPoly,mul_sum]
  refine sum_congr rfl ?_
  intro n _
  rw [Nat.choose_zero_right,Nat.cast_one,mul_one,layerPoly,bgTerm,factPower]
  ac_rfl

theorem jetPoly_low_le {M m ℓ t : ℕ} (hm : m ≤ ℓ + 2^t) {g : ℕ → ℝ}
    (hg : ∀ i < M, 0 ≤ g i) (A B H : ℕ) (e : Fin 2) (j : ℕ) :
    (jetPoly M A B H g e 0 m).coeff j ≤ (lowPoly M A B H g e ℓ t).coeff j := by
  rw [jetPoly_low_eq,lowPoly]
  exact envelope_coeff_mul_mono_right _ _ _
    (coefficient_mul_nonneg (smoothPoly_nonneg hg)
      (coefficient_pow_nonneg (recipPoly_nonneg A B) e.val))
    (positiveBackground_le (recipPoly_nonneg A H) e hm) j

theorem low_positive_le {b : Fin 6} {q M A B m j ℓ t : ℕ} {g : ℕ → ℝ}
    (hk : physicalSourceComponentKind b q = 0) (h : LowInput b q M A B m g)
    (hm : m ≤ ℓ + 2^t) (hj : j < M) :
    lowBase b q j ≤ (lowPoly M A B (hardCap b) g 0 ℓ t).coeff j ∧
    lowWitness b q j ≤ (lowPoly M A B (hardCap b) g 1 ℓ t).coeff j := by
  obtain ⟨h0,h1⟩ := low_to_kernel_le hk h hj
  exact ⟨h0.trans (jetPoly_low_le hm h.smooth.nonneg _ _ _ 0 _),
    h1.trans (jetPoly_low_le hm h.smooth.nonneg _ _ _ 1 _)⟩

end
end Physical186
end
