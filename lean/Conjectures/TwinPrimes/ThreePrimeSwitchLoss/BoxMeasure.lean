import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.Measures
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.AxisMoments
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.StageSupport

section PartPriceBoxTransport

namespace Tri.Price

open Set MeasureTheory Filter Tri.Bary Tri.LayerBox
open scoped ENNReal

noncomputable section

def Box.fourthMass (b : Box) : ℝ := (b.mult : ℝ)/b.subdiv

def lowFourthAxis (j : ℕ) : AxisLaw :=
  affineAxis (2*j/(2*j+1)) (2/(2*j+1))
    (fun t ht => by have h := ht.1; positivity)
    (by field_simp)

def Box.fourthAxis (b : Box) : AxisLaw :=
  if b.row.stage = 2 then lowFourthAxis b.j else uniformAxis

theorem lowFourthAxis_mean (j : ℕ) :
    (lowFourthAxis j).mean = ((3 : ℝ)*j+2)/(6*j+3) := by
  unfold lowFourthAxis
  rw [affineAxis_mean]
  field_simp
  ring

theorem Box.fourthAxis_mean (b : Box) :
    b.fourthAxis.mean = (b.vNumer : ℝ)/b.vDen := by
  unfold Box.fourthAxis Box.vNumer Box.vDen
  by_cases h : b.row.stage = 2
  · simpa [h] using lowFourthAxis_mean b.j
  · simp [h, uniformAxis_mean]

theorem Box.fourthAxis_variance (b : Box) : b.fourthAxis.VarianceBound (1/3) := by
  unfold Box.fourthAxis
  split
  · exact affineAxis_variance _ _ _ _
  · exact uniformAxis_variance

def Box.physicalFourth (b : Box) : Measure ℝ :=
  let m := volume.restrict (Icc b.lo.v b.hi.v)
  if b.row.stage = 2 then m.withDensity (affineDensity 0 2) else m

theorem Box.v_span (b : Box) (_hn : 0 < b.n) : b.hi.v-b.lo.v = 1/(b.n : ℝ) := by
  simp only [Box.lo, Box.hi, ← sub_div, add_sub_cancel_left]

theorem Box.v_lt (b : Box) (hn : 0 < b.n) : b.lo.v < b.hi.v := by
  have h : (0 : ℝ) < 1/(b.n : ℝ) := by positivity
  exact sub_pos.mp (b.v_span hn ▸ h)

theorem Box.map_fourth (b : Box) (hn : 0 < b.n) :
    Measure.map (normalizeAxis b.lo.v b.hi.v) b.physicalFourth =
      ENNReal.ofReal b.fourthMass • b.fourthAxis.measure := by
  by_cases h : b.row.stage = 2
  · unfold Box.physicalFourth Box.fourthAxis Box.fourthMass Box.mult Box.subdiv
    simp only [h, ite_true]
    rw [map_normalizeAxis_density (b.v_lt hn), b.v_span hn]
    change ENNReal.ofReal (1/(b.n : ℝ)) •
        unitVolume.withDensity (affineDensity (0+2*b.lo.v) (2*(1/(b.n : ℝ)))) =
      ENNReal.ofReal ((Nat.succ (2*b.j) : ℝ)/(b.n*b.n : ℕ)) •
        unitVolume.withDensity (affineDensity (2*b.j/(2*b.j+1)) (2/(2*b.j+1)))
    have h₁ : 0 < ((2:ℝ)*b.j+1)/(b.n : ℝ) := by positivity
    have hf : affineDensity (0+2*b.lo.v) (2*(1/(b.n : ℝ))) =
        ENNReal.ofReal (((2:ℝ)*b.j+1)/b.n) •
          affineDensity (2*b.j/(2*b.j+1)) (2/(2*b.j+1)) := by
      funext t
      simp only [Pi.smul_apply, smul_eq_mul, affineDensity, ← ENNReal.ofReal_mul h₁.le, Box.lo]
      congr 1
      field_simp
      ring
    rw [hf, withDensity_smul _ (affineDensity_measurable _ _), smul_smul, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    push_cast
    field_simp
  · unfold Box.physicalFourth Box.fourthAxis Box.fourthMass Box.mult Box.subdiv
    simp only [h, ite_false]
    rw [map_normalizeAxis_volume (b.v_lt hn), b.v_span hn, uniformAxis_measure]
    simp [h]

def fourProduct (K P U V : Measure ℝ) : Measure EndpointCoordinate :=
  K.prod (P.prod (U.prod (V.prod (Measure.dirac ()))))

def Box.normalize (b : Box) (x : EndpointCoordinate) : EndpointCoordinate :=
  (normalizeAxis b.lo.k b.hi.k x.1, normalizeAxis b.lo.p b.hi.p x.2.1,
   normalizeAxis b.lo.u b.hi.u x.2.2.1, normalizeAxis b.lo.v b.hi.v x.2.2.2.1, ())

theorem Box.normalize_measurable (b : Box) : Measurable b.normalize := by
  unfold Box.normalize
  exact (normalizeAxis_measurable _ _).comp measurable_fst |>.prodMk
    (((normalizeAxis_measurable _ _).comp measurable_snd.fst).prodMk
      (((normalizeAxis_measurable _ _).comp measurable_snd.snd.fst).prodMk
        (((normalizeAxis_measurable _ _).comp measurable_snd.snd.snd.fst).prodMk measurable_const)))

theorem Box.map_fourProduct (b : Box) (K P U V : Measure ℝ)
    [SFinite K] [SFinite P] [SFinite U] [SFinite V] :
    Measure.map b.normalize (fourProduct K P U V) =
      fourProduct (Measure.map (normalizeAxis b.lo.k b.hi.k) K)
        (Measure.map (normalizeAxis b.lo.p b.hi.p) P)
        (Measure.map (normalizeAxis b.lo.u b.hi.u) U)
        (Measure.map (normalizeAxis b.lo.v b.hi.v) V) := by
  let K' := normalizeAxis b.lo.k b.hi.k
  let P' := normalizeAxis b.lo.p b.hi.p
  let U' := normalizeAxis b.lo.u b.hi.u
  let V' := normalizeAxis b.lo.v b.hi.v
  have he : b.normalize = Prod.map K' (Prod.map P' (Prod.map U' (Prod.map V' id))) := by
    funext x
    change (_, _, _, _, ()) = (_, _, _, _, x.2.2.2.2)
    congr
  have hmK : Measurable K' := normalizeAxis_measurable _ _
  have hmP : Measurable P' := normalizeAxis_measurable _ _
  have hmU : Measurable U' := normalizeAxis_measurable _ _
  have hmV : Measurable V' := normalizeAxis_measurable _ _
  unfold fourProduct
  rw [he, ← Measure.map_prod_map _ _ hmK (hmP.prodMap (hmU.prodMap (hmV.prodMap measurable_id))),
    ← Measure.map_prod_map _ _ hmP (hmU.prodMap (hmV.prodMap measurable_id)),
    ← Measure.map_prod_map _ _ hmU (hmV.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hmV measurable_id, Measure.map_id]

theorem fourProduct_mono {K P U V K' P' U' V' : Measure ℝ}
    [SFinite P'] [SFinite U'] [SFinite V']
    (hK : K ≤ K') (hP : P ≤ P') (hU : U ≤ U') (hV : V ≤ V') :
    fourProduct K P U V ≤ fourProduct K' P' U' V' :=
  Measure.prod_mono hK (Measure.prod_mono hP (Measure.prod_mono hU (Measure.prod_mono hV le_rfl)))

theorem fourProduct_smul (K P U V : Measure ℝ) [SFinite P] [SFinite U] [SFinite V]
    (a b c d : ℝ≥0∞) :
    fourProduct (a • K) (b • P) (c • U) (d • V) = (a*b*c*d) • fourProduct K P U V := by
  unfold fourProduct
  simp only [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  congr 1
  ac_rfl

def Box.physicalK (b : Box) : Measure ℝ := volume.restrict (Icc b.lo.k b.hi.k)

def Box.physicalP (b : Box) : Measure ℝ := volume.restrict (Icc b.lo.p b.hi.p)

def Box.physicalBase (b : Box) (U : Measure ℝ) : Measure EndpointCoordinate :=
  fourProduct b.physicalK b.physicalP U b.physicalFourth

def Box.jacobian (_b : Box) (x : EndpointCoordinate) : ℝ≥0∞ :=
  ENNReal.ofReal (1/(((budget : ℝ)/Tri.Price.scale-x.1-x.2.1)^2))

def Box.physicalMeasure (b : Box) (U : Measure ℝ) : Measure EndpointCoordinate :=
  (b.physicalBase U).withDensity b.jacobian

def Box.uMass (b : Box) : ℝ := (b.row.mass : ℝ)/100000000000000

private instance physicalK_finite (b : Box) : IsFiniteMeasure b.physicalK := by
  apply isFiniteMeasure_restrict.mpr
  simp [Real.volume_Icc]

private instance physicalP_finite (b : Box) : IsFiniteMeasure b.physicalP := by
  apply isFiniteMeasure_restrict.mpr
  simp [Real.volume_Icc]

theorem Box.physicalFourth_finite (b : Box) (hn : 0 < b.n) :
    IsFiniteMeasure b.physicalFourth := by
  have h := b.map_fourth hn
  constructor
  rw [← show Measure.map (normalizeAxis b.lo.v b.hi.v) b.physicalFourth univ =
    b.physicalFourth univ by rw [Measure.map_apply (normalizeAxis_measurable _ _) MeasurableSet.univ,
      preimage_univ], h]
  simp

theorem Box.k_width (b : Box) (hk : b.k₀ ≤ b.k₁) :
    b.hi.k-b.lo.k = ((b.k₁-b.k₀:ℕ):ℝ)/Tri.Price.scale := by
  simp [Box.lo, Box.hi, Nat.cast_sub hk, sub_div]

theorem Box.p_width (b : Box) (hp : b.p₀ ≤ b.p₁) :
    b.hi.p-b.lo.p = ((b.p₁-b.p₀:ℕ):ℝ)/Tri.Price.scale := by
  simp [Box.lo, Box.hi, Nat.cast_sub hp, sub_div]

theorem Box.map_physicalBase_le (b : Box) {U : Measure ℝ} [SFinite U] (ULaw : AxisLaw)
    (hn : 0 < b.n) (hk : b.k₀ < b.k₁) (hp : b.p₀ < b.p₁)
    (hu : Measure.map (normalizeAxis b.lo.u b.hi.u) U ≤ ENNReal.ofReal b.uMass • ULaw.measure) :
    Measure.map b.normalize (b.physicalBase U) ≤
      (ENNReal.ofReal (b.hi.k-b.lo.k)*ENNReal.ofReal (b.hi.p-b.lo.p)*
        ENNReal.ofReal b.uMass*ENNReal.ofReal b.fourthMass) •
        (layerLaw uniformAxis uniformAxis ULaw b.fourthAxis).measure := by
  let : IsFiniteMeasure b.physicalFourth := b.physicalFourth_finite hn
  have hk' : b.lo.k < b.hi.k := by
    apply sub_pos.mp
    rw [b.k_width hk.le]
    exact div_pos (by exact_mod_cast Nat.sub_pos_of_lt hk) (by norm_num [Tri.Price.scale])
  have hp' : b.lo.p < b.hi.p := by
    apply sub_pos.mp
    rw [b.p_width hp.le]
    exact div_pos (by exact_mod_cast Nat.sub_pos_of_lt hp) (by norm_num [Tri.Price.scale])
  have hK : Measure.map (normalizeAxis b.lo.k b.hi.k) b.physicalK =
      ENNReal.ofReal (b.hi.k-b.lo.k) • uniformAxis.measure := by
    rw [uniformAxis_measure]
    exact map_normalizeAxis_volume hk'
  have hP : Measure.map (normalizeAxis b.lo.p b.hi.p) b.physicalP =
      ENNReal.ofReal (b.hi.p-b.lo.p) • uniformAxis.measure := by
    rw [uniformAxis_measure]
    exact map_normalizeAxis_volume hp'
  unfold Box.physicalBase
  rw [Box.map_fourProduct, hK, hP, b.map_fourth hn]
  refine (fourProduct_mono le_rfl le_rfl hu le_rfl).trans_eq ?_
  rw [fourProduct_smul]
  rfl

theorem Box.physicalBase_ae_kp (b : Box) {U : Measure ℝ} [SFinite U] (hn : 0 < b.n) :
    ∀ᵐ x ∂b.physicalBase U, x.1 ∈ Icc b.lo.k b.hi.k ∧ x.2.1 ∈ Icc b.lo.p b.hi.p := by
  let : IsFiniteMeasure b.physicalFourth := b.physicalFourth_finite hn
  let s := Icc b.lo.k b.hi.k
  let t := Icc b.lo.p b.hi.p
  have hs : MeasurableSet s := measurableSet_Icc
  have ht : MeasurableSet t := measurableSet_Icc
  have hk : ∀ᵐ k ∂b.physicalK, k ∈ s := ae_restrict_mem hs
  have hp : ∀ᵐ p ∂b.physicalP, p ∈ t := ae_restrict_mem ht
  have hh : ∀ᵐ x ∂b.physicalBase U, x ∈ s ×ˢ (t ×ˢ (univ : Set (Coordinate 2))) := by
    unfold Box.physicalBase fourProduct
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (hs.prod (ht.prod MeasurableSet.univ))).2
    filter_upwards [hk] with k hk
    apply (Measure.ae_prod_mem_iff_ae_ae_mem
      (show MeasurableSet ((fun x : ℝ × Coordinate 2 => (k,x)) ⁻¹'
        (s ×ˢ (t ×ˢ univ))) from
          (hs.prod (ht.prod MeasurableSet.univ)).preimage (measurable_const.prodMk measurable_id))).2
    filter_upwards [hp] with p hp
    exact Eventually.of_forall fun x => ⟨hk, hp, mem_univ x⟩
  filter_upwards [hh] with x hx
  exact ⟨hx.1, hx.2.1⟩

def Box.jacobianMax (b : Box) : ℝ := ((Tri.Price.scale : ℝ)/b.delta)^2

theorem Box.jacobian_le (b : Box) {x : EndpointCoordinate}
    (hk : x.1 ≤ b.hi.k) (hp : x.2.1 ≤ b.hi.p) (hbudget : b.k₁+b.p₁ < budget) :
    b.jacobian x ≤ ENNReal.ofReal b.jacobianMax := by
  have hnat : b.delta+b.k₁+b.p₁ = budget := by simp only [Box.delta, Nat.sub_eq]; omega
  have hj : (0 : ℝ) < (b.delta : ℝ)/Tri.Price.scale := by
    apply div_pos
    · exact_mod_cast (show 0 < b.delta by simp only [Box.delta, Nat.sub_eq]; omega)
    · norm_num [Tri.Price.scale]
  have hEq : (budget : ℝ)/Tri.Price.scale =
      (b.delta : ℝ)/Tri.Price.scale+b.hi.k+b.hi.p := by
    have he : (b.delta : ℝ)+b.k₁+b.p₁ = budget := by exact_mod_cast hnat
    unfold Box.hi
    simp only
    rw [← add_div, ← add_div, he]
  have hb : (b.delta : ℝ)/Tri.Price.scale ≤ (budget : ℝ)/Tri.Price.scale-x.1-x.2.1 := by
    rw [hEq]
    linarith only [hk, hp]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ 1/((b.delta : ℝ)/Tri.Price.scale)^2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hj) (pow_le_pow_left₀ hj.le hb 2)
    _ = _ := by unfold Box.jacobianMax; field_simp

theorem Box.paymentMass_factors (b : Box) (hk : b.k₀ ≤ b.k₁) (hp : b.p₀ ≤ b.p₁) :
    b.jacobianMax*(b.hi.k-b.lo.k)*(b.hi.p-b.lo.p)*b.uMass*b.fourthMass = b.paymentMass := by
  rw [b.k_width hk, b.p_width hp]
  unfold Box.jacobianMax Box.uMass Box.fourthMass Box.paymentMass
  push_cast
  norm_num [Tri.Price.scale]
  ring

theorem Box.map_physicalMeasure_le (b : Box) {U : Measure ℝ} [SFinite U] (ULaw : AxisLaw)
    (hn : 0 < b.n) (hk : b.k₀ < b.k₁) (hp : b.p₀ < b.p₁) (hbudget : b.k₁+b.p₁ < budget)
    (hu : Measure.map (normalizeAxis b.lo.u b.hi.u) U ≤ ENNReal.ofReal b.uMass • ULaw.measure) :
    Measure.map b.normalize (b.physicalMeasure U) ≤
      ENNReal.ofReal b.paymentMass • (layerLaw uniformAxis uniformAxis ULaw b.fourthAxis).measure := by
  have hj : ∀ᵐ x ∂b.physicalBase U, b.jacobian x ≤ ENNReal.ofReal b.jacobianMax := by
    filter_upwards [b.physicalBase_ae_kp hn (U := U)] with x hx
    exact b.jacobian_le hx.1.2 hx.2.2 hbudget
  have hm : b.physicalMeasure U ≤ ENNReal.ofReal b.jacobianMax • b.physicalBase U := by
    unfold Box.physicalMeasure
    rw [← withDensity_const]
    exact withDensity_mono hj
  have hmap := Measure.map_mono hm b.normalize_measurable
  rw [Measure.map_smul _ b.normalize_measurable.aemeasurable] at hmap
  refine hmap.trans ?_
  have hb := b.map_physicalBase_le ULaw hn hk hp hu
  have hb' : ENNReal.ofReal b.jacobianMax • Measure.map b.normalize (b.physicalBase U) ≤
      ENNReal.ofReal b.jacobianMax •
        ((ENNReal.ofReal (b.hi.k-b.lo.k)*ENNReal.ofReal (b.hi.p-b.lo.p)*
          ENNReal.ofReal b.uMass*ENNReal.ofReal b.fourthMass) •
          (layerLaw uniformAxis uniformAxis ULaw b.fourthAxis).measure) := by
    intro s
    have hs := hb s
    calc
      _ = ENNReal.ofReal b.jacobianMax * (Measure.map b.normalize (b.physicalBase U)) s := rfl
      _ ≤ ENNReal.ofReal b.jacobianMax *
          (((ENNReal.ofReal (b.hi.k-b.lo.k)*ENNReal.ofReal (b.hi.p-b.lo.p)*
            ENNReal.ofReal b.uMass*ENNReal.ofReal b.fourthMass) •
            (layerLaw uniformAxis uniformAxis ULaw b.fourthAxis).measure) s) := by
              gcongr
              exact hs
      _ = _ := rfl
  refine hb'.trans_eq ?_
  rw [smul_smul]
  congr 1
  have hk' : 0 ≤ b.hi.k-b.lo.k := by rw [b.k_width hk.le]; positivity
  have hp' : 0 ≤ b.hi.p-b.lo.p := by rw [b.p_width hp.le]; positivity
  have hu' : 0 ≤ b.uMass := by unfold Box.uMass; positivity
  have hj' : 0 ≤ b.jacobianMax := by unfold Box.jacobianMax; positivity
  rw [← ENNReal.ofReal_mul hk', ← ENNReal.ofReal_mul (mul_nonneg hk' hp'),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hk' hp') hu'),
    ← ENNReal.ofReal_mul hj', ← b.paymentMass_factors hk.le hp.le]
  congr 1
  ring

theorem Box.normalize_inv (b : Box) (x : EndpointCoordinate)
    (hk : b.lo.k < b.hi.k) (hp : b.lo.p < b.hi.p) (hu : b.lo.u < b.hi.u) (hv : b.lo.v < b.hi.v) :
    coord b.lo b.hi (pointOfCoordinate (b.normalize x)) = pointOfCoordinate x := by
  have he (a b y : ℝ) (h : a < b) : edge (normalizeAxis a b y) a b = y := by
    calc
      _ = a+(b-a)*normalizeAxis a b y := by unfold edge; ring
      _ = _ := normalizeAxis_comp a b y h
  unfold coord pointOfCoordinate Box.normalize
  dsimp only
  rw [he _ _ _ hk, he _ _ _ hp, he _ _ _ hu, he _ _ _ hv]

private theorem axis_variance_mono (A : AxisLaw) {v w : ℝ}
    (hv : A.VarianceBound v) (hvw : v ≤ w) : A.VarianceBound w := by
  have h : 0 ≤ A.mean*(1-A.mean) := mul_nonneg A.mean_in_unit.1 (sub_nonneg.mpr A.mean_in_unit.2)
  exact hv.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hvw h)

def Box.varianceLaw (b : Box) (U : AxisLaw) (hfactor : (b.variance : ℝ)/1000 ≤ 1)
    (hU : U.VarianceBound ((b.variance : ℝ)/1000)) : VarianceBox where
  kLaw := uniformAxis
  pLaw := uniformAxis
  uLaw := U
  vLaw := b.fourthAxis
  factor := (b.variance : ℝ)/1000
  factor_nonneg := by positivity
  factor_le_one := hfactor
  k_bound := axis_variance_mono _ uniformAxis_variance (by
    have h : (334 : ℝ) ≤ b.variance := by exact_mod_cast le_max_right b.row.ratio 334
    linarith)
  p_bound := axis_variance_mono _ uniformAxis_variance (by
    have h : (334 : ℝ) ≤ b.variance := by exact_mod_cast le_max_right b.row.ratio 334
    linarith)
  u_bound := hU
  v_bound := axis_variance_mono _ b.fourthAxis_variance (by
    have h : (334 : ℝ) ≤ b.variance := by exact_mod_cast le_max_right b.row.ratio 334
    linarith)

theorem Box.varianceLaw_center (b : Box) (U : AxisLaw) (hfactor : (b.variance : ℝ)/1000 ≤ 1)
    (hU : U.VarianceBound ((b.variance : ℝ)/1000))
    (hm : U.mean = (b.row.center : ℝ)/65536) :
    (b.varianceLaw U hfactor hU).center = b.mean := by
  unfold VarianceBox.center Box.varianceLaw layerLawMean Box.mean
  simp only [uniformAxis_mean, b.fourthAxis_mean, hm]

theorem Box.map_physicalMeasure_le_varianceLaw (b : Box) {U : Measure ℝ} [SFinite U] (ULaw : AxisLaw)
    (hn : 0 < b.n) (hk : b.k₀ < b.k₁) (hp : b.p₀ < b.p₁) (hbudget : b.k₁+b.p₁ < budget)
    (hfactor : (b.variance : ℝ)/1000 ≤ 1)
    (hU : ULaw.VarianceBound ((b.variance : ℝ)/1000))
    (hu : Measure.map (normalizeAxis b.lo.u b.hi.u) U ≤ ENNReal.ofReal b.uMass • ULaw.measure) :
    Measure.map b.normalize (b.physicalMeasure U) ≤
      ENNReal.ofReal b.paymentMass • (b.varianceLaw ULaw hfactor hU).law.measure :=
  b.map_physicalMeasure_le ULaw hn hk hp hbudget hu

def Box.physicalU (b : Box) (M : Measure ℝ) : Measure ℝ :=
  Measure.map (fun t => b.lo.u+(b.hi.u-b.lo.u)*t) M

theorem Box.map_physicalU (b : Box) (M : Measure ℝ) (hu : b.lo.u < b.hi.u) :
    Measure.map (normalizeAxis b.lo.u b.hi.u) (b.physicalU M) = M := by
  unfold Box.physicalU
  rw [Measure.map_map (normalizeAxis_measurable _ _) (by fun_prop)]
  have he : normalizeAxis b.lo.u b.hi.u ∘ (fun t => b.lo.u+(b.hi.u-b.lo.u)*t) = id := by
    funext t
    unfold normalizeAxis
    simp only [Function.comp_apply, id_eq, add_sub_cancel_left]
    have hd : b.hi.u-b.lo.u ≠ 0 := sub_ne_zero.mpr hu.ne'
    exact (div_eq_iff hd).2 (mul_comm _ _)
  rw [he, Measure.map_id]

end
end Tri.Price

end PartPriceBoxTransport

section PartPriceRowTransport

namespace Tri.Price

open Set MeasureTheory Tri.Bary Tri.LayerBox
open scoped ENNReal

noncomputable section

def Box.rowMeasure (b : Box) : Measure ℝ :=
  (volume.restrict (Icc b.lo.u b.hi.u)).withDensity
    (fun u => ENNReal.ofReal (uWeight b.row.stage u))

theorem Box.uLo_eq (b : Box) : (uRowLo b.row : ℝ) = b.lo.u := by
  unfold uRowLo Box.lo
  push_cast
  rfl

theorem Box.uHi_eq (b : Box) : (uRowHi b.row : ℝ) = b.hi.u := by
  unfold uRowHi Box.hi
  push_cast
  rfl

theorem Box.uMass_eq (b : Box) : (uRowWeight b.row : ℝ) = b.uMass := by
  unfold uRowWeight Box.uMass
  push_cast
  norm_num

theorem Box.map_rowMeasure (b : Box) :
    Measure.map (normalizeAxis b.lo.u b.hi.u) b.rowMeasure = uMeasure b.row := by
  unfold uMeasure uNorm Box.rowMeasure
  simp only [b.uLo_eq, b.uHi_eq]
  rfl

theorem Box.rowMeasure_finite (b : Box) (L : AxisLaw)
    (hM : uMeasure b.row ≤ ENNReal.ofReal (uRowWeight b.row : ℝ) • L.measure) :
    IsFiniteMeasure b.rowMeasure := by
  have h := (normalizeAxis_measurable b.lo.u b.hi.u).aemeasurable (μ := b.rowMeasure)
  let : IsFiniteMeasure (ENNReal.ofReal (uRowWeight b.row : ℝ) • L.measure) := by
    constructor
    rw [smul_apply, smul_eq_mul]
    simp
  let : IsFiniteMeasure (uMeasure b.row) := isFiniteMeasure_of_le _ hM
  let : IsFiniteMeasure (Measure.map (normalizeAxis b.lo.u b.hi.u) b.rowMeasure) :=
    b.map_rowMeasure.symm ▸ (inferInstance : IsFiniteMeasure (uMeasure b.row))
  exact Measure.isFiniteMeasure_of_map h

theorem Box.rowVariance (b : Box) (L : AxisLaw)
    (h : L.VarianceBound (uRowRatio b.row : ℝ)) :
    L.VarianceBound ((b.variance : ℝ)/1000) := by
  have hle : (uRowRatio b.row : ℝ) ≤ (b.variance : ℝ)/1000 := by
    unfold uRowRatio
    push_cast
    exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_left b.row.ratio 334) (by norm_num)
  have hn : 0 ≤ L.mean*(1-L.mean) := mul_nonneg L.mean_in_unit.1 (sub_nonneg.mpr L.mean_in_unit.2)
  exact h.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hle hn)

theorem Box.rowVarianceLaw_center (b : Box) (L : AxisLaw)
    (hfactor : (b.variance : ℝ)/1000 ≤ 1) (hVar : L.VarianceBound (uRowRatio b.row : ℝ))
    (hm : L.mean = (uRowMean b.row : ℝ)) :
    (b.varianceLaw L hfactor (b.rowVariance L hVar)).center = b.mean := by
  apply b.varianceLaw_center
  unfold uRowMean at hm
  push_cast at hm
  exact hm

theorem Box.map_rowPhysicalMeasure_le (b : Box) (L : AxisLaw)
    (hn : 0 < b.n) (hk : b.k₀ < b.k₁) (hp : b.p₀ < b.p₁) (hbudget : b.k₁+b.p₁ < budget)
    (hfactor : (b.variance : ℝ)/1000 ≤ 1) (hVar : L.VarianceBound (uRowRatio b.row : ℝ))
    (hM : uMeasure b.row ≤ ENNReal.ofReal (uRowWeight b.row : ℝ) • L.measure) :
    Measure.map b.normalize (b.physicalMeasure b.rowMeasure) ≤
      ENNReal.ofReal b.paymentMass • (b.varianceLaw L hfactor (b.rowVariance L hVar)).law.measure := by
  let : IsFiniteMeasure b.rowMeasure := b.rowMeasure_finite L hM
  apply b.map_physicalMeasure_le_varianceLaw L hn hk hp hbudget
  rw [b.map_rowMeasure, ← b.uMass_eq]
  exact hM

end
end Tri.Price

end PartPriceRowTransport

section PartPriceUAxisLaw

namespace Tri

open Set MeasureTheory Filter Tri.Bary
open scoped ENNReal

noncomputable section

theorem uWeight_continuousOn (stage : ℕ) {l h : ℝ} (hl : 0 < l) (hh : h ≤ 1/3) :
    ContinuousOn (uWeight stage) (Icc l h) := by
  have hpos (u : ℝ) (hu : u ∈ Icc l h) : 0 < u := hl.trans_le hu.1
  have hsmall (u : ℝ) (hu : u ∈ Icc l h) : 0 < 1-u := by linarith only [hu.2, hh]
  have hratio : ContinuousOn (fun u : ℝ => u/(1-u)) (Icc l h) :=
    continuousOn_id.div (continuousOn_const.sub continuousOn_id) (fun u hu => (hsmall u hu).ne')
  have hden : ContinuousOn (fun u : ℝ => u*(1-u)^2) (Icc l h) :=
    continuousOn_id.mul ((continuousOn_const.sub continuousOn_id).pow 2)
  have hden₀ (u : ℝ) (hu : u ∈ Icc l h) : u*(1-u)^2 ≠ 0 :=
    mul_ne_zero (hpos u hu).ne' (pow_ne_zero _ (hsmall u hu).ne')
  have hhi : ContinuousOn fourthJHigh (Icc l h) := by
    unfold fourthJHigh
    exact ((continuousOn_const.sup (hratio.sub continuousOn_const)).const_mul _).div hden hden₀
  have hlo : ContinuousOn fourthJLow (Icc l h) := by
    unfold fourthJLow
    exact (((continuousOn_const.sup
      ((continuousOn_const.inf hratio).sub continuousOn_const)).pow 2).const_mul _).div hden hden₀
  have hm : ContinuousOn marginalU (Icc l h) := by
    unfold marginalU
    apply marginalZ_continuousOn.mono
    intro u hu
    exact ⟨hpos u hu, hu.2.trans hh⟩
  match stage with
  | 0 => exact hhi.add hlo
  | 1 => exact hhi
  | 2 => exact hlo
  | 3 => exact (hm.sub hhi).sub hlo
  | _+4 => exact continuousOn_const

theorem uNorm_mem_Icc (r : Price.Row) (h : (uRowLo r : ℝ) < uRowHi r)
    {u : ℝ} (hu : u ∈ Icc (uRowLo r : ℝ) (uRowHi r : ℝ)) : uNorm r u ∈ Icc (0 : ℝ) 1 := by
  have hd := sub_pos.mpr h
  refine ⟨div_nonneg (sub_nonneg.mpr hu.1) hd.le, ?_⟩
  unfold uNorm
  rw [div_le_iff₀ hd, one_mul]
  exact sub_le_sub_right hu.2 _

private def uPhysical (r : Price.Row) : Measure ℝ :=
  (volume.restrict (Icc (uRowLo r : ℝ) (uRowHi r : ℝ))).withDensity
    (fun u => ENNReal.ofReal (uWeight r.stage u))

theorem uNorm_measurable (r : Price.Row) : Measurable (uNorm r) := by
  unfold uNorm
  fun_prop

private theorem uPhysical_finite (r : Price.Row) (hl : (0 : ℝ) < uRowLo r)
    (hh : (uRowHi r : ℝ) ≤ 1/3) : IsFiniteMeasure (uPhysical r) := by
  have hW : IntegrableOn (uWeight r.stage) (Icc (uRowLo r : ℝ) (uRowHi r : ℝ)) volume :=
    (uWeight_continuousOn r.stage hl hh).integrableOn_Icc
  unfold uPhysical
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal hW]
  · exact ENNReal.ofReal_ne_top
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with u hu
    exact uWeight_nonneg r.stage (hl.trans_le hu.1) (hu.2.trans hh)

theorem uMeasure_average (r : Price.Row) (hl : (0 : ℝ) < uRowLo r)
    (hab : (uRowLo r : ℝ) ≤ uRowHi r) (hh : (uRowHi r : ℝ) ≤ 1/3)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ t, f t ∂uMeasure r) =
      ∫ u in (uRowLo r : ℝ)..(uRowHi r : ℝ), f (uNorm r u)*uWeight r.stage u := by
  let a : ℝ := uRowLo r
  let b : ℝ := uRowHi r
  have hT : AEMeasurable (uNorm r) (uPhysical r) := (uNorm_measurable r).aemeasurable
  change (∫ t, f t ∂Measure.map (uNorm r) (uPhysical r)) = _
  rw [integral_map hT hf.aestronglyMeasurable]
  unfold uPhysical
  have hW : AEMeasurable (fun u => ENNReal.ofReal (uWeight r.stage u))
      (volume.restrict (Icc a b)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((uWeight_continuousOn r.stage hl hh).aemeasurable measurableSet_Icc)
  rw [integral_withDensity_eq_integral_toReal_smul₀ hW
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), intervalIntegral.integral_of_le hab,
    setIntegral_congr_set (Ioc_ae_eq_Icc (μ := volume))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Icc a b) measurableSet_Icc] with u hu
  rw [ENNReal.toReal_ofReal (uWeight_nonneg r.stage (hl.trans_le hu.1) (hu.2.trans hh)),
    smul_eq_mul, mul_comm]

theorem uAxisLaw_of_bounds (r : Price.Row) (hr : uRowBounds r) :
    ∃ L : Bary.AxisLaw, uMeasure r ≤ ENNReal.ofReal (uRowWeight r : ℝ) • L.measure ∧
      L.mean = (uRowMean r : ℝ) ∧ L.VarianceBound (uRowRatio r : ℝ) := by
  let W : ℝ := uRowWeight r
  let m : ℝ := uRowMean r
  let q : ℝ := uRowRatio r
  let M := uMeasure r
  obtain ⟨hlo, hab, hhi, hW, _, _, _, hR, hL, hQ⟩ := hr
  let : IsFiniteMeasure (uPhysical r) := uPhysical_finite r hlo hhi
  let : IsFiniteMeasure M := Measure.isFiniteMeasure_map (uPhysical r) (uNorm r)
  have hu : ∀ᵐ x ∂M, x ∈ Icc (0 : ℝ) 1 := by
    change ∀ᵐ x ∂Measure.map (uNorm r) (uPhysical r), x ∈ Icc (0 : ℝ) 1
    rw [ae_map_iff (uNorm_measurable r).aemeasurable
      (p := fun x => x ∈ Icc (0 : ℝ) 1) measurableSet_Icc]
    have hraw : ∀ᵐ x ∂uPhysical r, x ∈ Icc (uRowLo r : ℝ) (uRowHi r : ℝ) := by
      apply (ae_restrict_mem measurableSet_Icc (μ := volume)).filter_mono
      exact Measure.ae_mono' (withDensity_absolutelyContinuous _ _)
    filter_upwards [hraw] with x hx
    exact uNorm_mem_Icc r hab hx
  have hI : Integrable (fun x : ℝ => x) M := by
    rw [← Measure.restrict_eq_self_of_ae_mem hu]
    exact continuous_id.continuousOn.integrableOn_compact isCompact_Icc
  have hl : 0 ≤ endpointLeft M W m := by
    unfold endpointLeft
    rw [← integral_sub (integrable_const 1) hI, uMeasure_average r hlo hab.le hhi (by fun_prop)]
    exact sub_nonneg.mpr hL
  have hh : 0 ≤ endpointRight M W m := by
    unfold endpointRight
    rw [uMeasure_average r hlo hab.le hhi (f := fun x => x) continuous_id]
    exact sub_nonneg.mpr hR
  have hv : (1-q)*(W*m*(1-m)) ≤ ∫ x, x*(1-x) ∂M := by
    rw [uMeasure_average r hlo hab.le hhi (by fun_prop)]
    convert hQ using 1
    ring
  let L := endpointLaw M hu hW hl hh
  refine ⟨L, ?_, endpointLaw_mean M hu hW hl hh, endpointLaw_varianceBound M hu hW hl hh hv⟩
  change M ≤ ENNReal.ofReal W • (ENNReal.ofReal (1/W) • endpointExtend M W m)
  rw [smul_smul, ← ENNReal.ofReal_mul hW.le, mul_one_div_cancel hW.ne', ENNReal.ofReal_one, one_smul]
  intro s
  simp only [endpointExtend, add_apply, smul_apply, smul_eq_mul]
  exact le_self_add.trans le_self_add

end
end Tri

end PartPriceUAxisLaw

section PartPriceStagePhysical

namespace Tri.Price

open Set MeasureTheory Filter Tri.Bary Tri.LayerBox
open scoped ENNReal

noncomputable section

theorem Box.rowMeasure_finite_of_bounds (b : Box) (hr : uRowBounds b.row) :
    IsFiniteMeasure b.rowMeasure := by
  obtain ⟨L,hL,_,_⟩ := uAxisLaw_of_bounds b.row hr
  exact b.rowMeasure_finite L hL

theorem Box.physicalMeasure_u_in (b : Box) (hn : 0 < b.n) (hr : uRowBounds b.row) :
    ∀ᵐ x ∂b.physicalMeasure b.rowMeasure, x.2.2.1 ∈ Icc b.lo.u b.hi.u := by
  let : IsFiniteMeasure b.rowMeasure := b.rowMeasure_finite_of_bounds hr
  let : IsFiniteMeasure b.physicalFourth := b.physicalFourth_finite hn
  have hweak : ae (b.physicalMeasure b.rowMeasure) ≤ ae (b.physicalBase b.rowMeasure) :=
    Measure.ae_mono' (withDensity_absolutelyContinuous _ _)
  refine Eventually.filter_mono hweak ?_
  let S := Icc b.lo.u b.hi.u
  have hs : MeasurableSet S := measurableSet_Icc
  have ha : ∀ᵐ t ∂b.rowMeasure, t ∈ S :=
    (ae_restrict_mem hs (μ := volume)).filter_mono (Measure.ae_mono'
      (withDensity_absolutelyContinuous _ _))
  let Q : Set EndpointCoordinate := univ ×ˢ (univ ×ˢ (S ×ˢ univ))
  have hm : MeasurableSet Q := MeasurableSet.univ.prod
    (MeasurableSet.univ.prod (hs.prod MeasurableSet.univ))
  suffices hQ : ∀ᵐ x ∂b.physicalBase b.rowMeasure, x ∈ Q by
    filter_upwards [hQ] with x hx
    exact hx.2.2.1
  unfold Box.physicalBase fourProduct
  apply (Measure.ae_prod_mem_iff_ae_ae_mem hm).2
  apply Eventually.of_forall
  intro k
  have hkm : MeasurableSet ((fun x : Coordinate 3 => (k,x)) ⁻¹' Q) :=
    hm.preimage (measurable_const.prodMk measurable_id)
  apply (Measure.ae_prod_mem_iff_ae_ae_mem hkm).2
  apply Eventually.of_forall
  intro p
  have hpm : MeasurableSet ((fun x : Coordinate 2 => (k,p,x)) ⁻¹' Q) :=
    hm.preimage (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  apply (Measure.ae_prod_mem_iff_ae_ae_mem hpm).2
  filter_upwards [ha] with u hu
  exact Eventually.of_forall fun x => ⟨mem_univ k, mem_univ p, hu, mem_univ x⟩

theorem Box.row_normalize_inv (b : Box) (x : EndpointCoordinate)
    (hn : 0 < b.n) (hk : b.k₀ < b.k₁) (hp : b.p₀ < b.p₁) (hr : uRowBounds b.row) :
    coord b.lo b.hi (pointOfCoordinate (b.normalize x)) = pointOfCoordinate x := by
  have hk' : b.lo.k < b.hi.k := by
    apply sub_pos.mp
    rw [b.k_width hk.le]
    exact div_pos (by exact_mod_cast Nat.sub_pos_of_lt hk) (by norm_num [Tri.Price.scale])
  have hp' : b.lo.p < b.hi.p := by
    apply sub_pos.mp
    rw [b.p_width hp.le]
    exact div_pos (by exact_mod_cast Nat.sub_pos_of_lt hp) (by norm_num [Tri.Price.scale])
  obtain ⟨_,h,_,_⟩ := hr
  rw [b.uLo_eq, b.uHi_eq] at h
  exact b.normalize_inv x hk' hp' h (b.v_lt hn)


end
end Tri.Price

end PartPriceStagePhysical

section PartPriceStageTransport

namespace Tri.Price

open Set MeasureTheory Filter Tri.Bary Tri.LayerBox
open scoped ENNReal

noncomputable section

private theorem lintegral_fourProduct (K P U V : Measure ℝ)
    [SFinite P] [SFinite U] [SFinite V]
    (F : EndpointCoordinate → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, F x ∂fourProduct K P U V) =
      ∫⁻ k, ∫⁻ p, ∫⁻ u, ∫⁻ v, F (k,p,u,v,()) ∂V ∂U ∂P ∂K := by
  unfold fourProduct
  rw [lintegral_prod F hF.aemeasurable]
  congr 1
  funext k
  have hk : Measurable (fun x : Coordinate 3 => F (k,x)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ hk.aemeasurable]
  congr 1
  funext p
  have hp : Measurable (fun x : Coordinate 2 => F (k,p,x)) :=
    hk.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ hp.aemeasurable]
  congr 1
  funext u
  have hu : Measurable (fun x : Coordinate 1 => F (k,p,u,x)) :=
    hp.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ hu.aemeasurable]
  congr 1
  funext v
  have hv : Measurable (fun x : Unit => F (k,p,u,v,x)) :=
    hu.comp (measurable_const.prodMk measurable_id)
  exact lintegral_dirac' () hv

private theorem Box.lintegral_physicalFourth (b : Box) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ v, f v ∂b.physicalFourth) =
      ∫⁻ v in Icc b.lo.v b.hi.v, ENNReal.ofReal (vDensity b.row.stage v)*f v := by
  unfold Box.physicalFourth vDensity
  by_cases h : b.row.stage = 2
  · simp only [h, ite_true]
    simpa [affineDensity, Pi.mul_apply] using
      lintegral_withDensity_eq_lintegral_mul (volume.restrict (Icc b.lo.v b.hi.v))
        (affineDensity_measurable 0 2) hf
  · simp [h]

private theorem Box.paid_measurable_coord (b : Box) (n : ℕ) :
    Measurable (fun x : EndpointCoordinate => ENNReal.ofReal
      (paid n b.row.stage (pointOfCoordinate x))) :=
  (measurable_paid n b.row.stage measurable_fst measurable_snd.fst
    measurable_snd.snd.fst measurable_snd.snd.snd.fst).ennreal_ofReal

private theorem Box.jacobian_measurable (b : Box) :
    Measurable b.jacobian := by
  have hk : Measurable (fun x : EndpointCoordinate => x.1) := measurable_fst
  have hp : Measurable (fun x : EndpointCoordinate => x.2.1) := measurable_snd.fst
  unfold Box.jacobian
  fun_prop

private theorem Box.stageDensity_factor (b : Box) (n : ℕ) {k p u v : ℝ}
    (hu : 0 ≤ uWeight b.row.stage u) (hv : 0 ≤ v) :
    stageDensity n b.row.stage ⟨k,p,u,v⟩ =
      ENNReal.ofReal (uWeight b.row.stage u) *
        (ENNReal.ofReal (vDensity b.row.stage v) *
          (b.jacobian (k,p,u,v,())*ENNReal.ofReal (paid n b.row.stage ⟨k,p,u,v⟩))) := by
  have hj : 0 ≤ (1:ℝ)/(5/8-k-p)^2 := by positivity
  have he : ((budget : ℝ)/Tri.Price.scale) = 5/8 := by norm_num [budget, Tri.Price.scale]
  unfold stageDensity Box.jacobian level
  dsimp only
  have hv' : 0 ≤ vDensity b.row.stage v := by
    unfold vDensity
    split <;> positivity
  rw [he, ← ENNReal.ofReal_mul hj, ← ENNReal.ofReal_mul hv', ← ENNReal.ofReal_mul hu]
  congr 1
  ring

theorem Box.stageDensity_integral_eq (b : Box) (n : ℕ) (hn : 0 < b.n) (hr : uRowBounds b.row) :
    (∫⁻ x in priceCell b.k₀ b.k₁ b.p₀ b.p₁,
      ∫⁻ u in Icc (uRowLo b.row : ℝ) (uRowHi b.row : ℝ),
      ∫⁻ v in Icc b.lo.v b.hi.v, stageDensity n b.row.stage ⟨x.1,x.2,u,v⟩) =
    ∫⁻ x, ENNReal.ofReal (paid n b.row.stage (pointOfCoordinate x))
      ∂b.physicalMeasure b.rowMeasure := by
  let : IsFiniteMeasure b.rowMeasure := b.rowMeasure_finite_of_bounds hr
  let : IsFiniteMeasure b.physicalFourth := b.physicalFourth_finite hn
  let F : EndpointCoordinate → ℝ≥0∞ := fun x =>
    b.jacobian x*ENNReal.ofReal (paid n b.row.stage (pointOfCoordinate x))
  have hF : Measurable F := b.jacobian_measurable.mul (b.paid_measurable_coord n)
  have hUV (k p : ℝ) : Measurable (fun x : ℝ × ℝ => F (k,p,x.1,x.2,())) := by
    apply hF.comp
    exact measurable_const.prodMk (measurable_const.prodMk
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
  have hX : Measurable (fun x : ℝ × ℝ =>
      ∫⁻ u in Icc (uRowLo b.row : ℝ) (uRowHi b.row : ℝ), ∫⁻ v in Icc b.lo.v b.hi.v,
        stageDensity n b.row.stage ⟨x.1,x.2,u,v⟩) := by
    apply Measurable.lintegral_prod_right
    apply Measurable.lintegral_prod_right
    apply measurable_stageDensity <;> fun_prop
  unfold Box.physicalMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ b.jacobian_measurable (b.paid_measurable_coord n)]
  change _ = ∫⁻ x, F x ∂fourProduct b.physicalK b.physicalP b.rowMeasure b.physicalFourth
  rw [lintegral_fourProduct _ _ _ _ F hF]
  have hcell : volume.restrict (priceCell b.k₀ b.k₁ b.p₀ b.p₁) =
      b.physicalK.prod b.physicalP := by
    change (((volume : Measure ℝ).prod volume).restrict
       (Icc b.lo.k b.hi.k ×ˢ Icc b.lo.p b.hi.p)) =
      ((volume : Measure ℝ).restrict (Icc b.lo.k b.hi.k)).prod
        ((volume : Measure ℝ).restrict (Icc b.lo.p b.hi.p))
    exact (Measure.prod_restrict _ _).symm
  rw [hcell, lintegral_prod _ hX.aemeasurable]
  congr 1
  funext k
  congr 1
  funext p
  unfold Box.rowMeasure
  rw [← b.uLo_eq, ← b.uHi_eq]
  rw [lintegral_withDensity_eq_lintegral_mul _
    (measurableUWeight b.row.stage).ennreal_ofReal ((hUV k p).lintegral_prod_right')]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume)
    (s := Icc (uRowLo b.row : ℝ) (uRowHi b.row : ℝ)) measurableSet_Icc] with u hu
  obtain ⟨hlo,_,hhi,_⟩ := hr
  have hpos := uWeight_nonneg b.row.stage (hlo.trans_le hu.1) (hu.2.trans hhi)
  have hFV : Measurable (fun v : ℝ => F (k,p,u,v,())) :=
    Measurable.comp (g := fun q : ℝ × ℝ => F (k,p,q.1,q.2,()))
      (f := fun v : ℝ => (u,v)) (hUV k p) (measurable_const.prodMk measurable_id)
  simp only [Pi.mul_apply]
  have hprod : Measurable
      (fun v : ℝ => ENNReal.ofReal (vDensity b.row.stage v)*F (k,p,u,v,())) :=
    (measurableVDensity b.row.stage).ennreal_ofReal.mul hFV
  rw [b.lintegral_physicalFourth _ hFV, ← lintegral_const_mul _ hprod]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Icc b.lo.v b.hi.v) measurableSet_Icc]
    with v hv
  have hloV : 0 ≤ b.lo.v := by unfold Box.lo; positivity
  exact b.stageDensity_factor n hpos (hloV.trans hv.1)

end
end Tri.Price

end PartPriceStageTransport
