import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part030RadialMellinPair
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part031HeckeSphereLattices
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part032RelativeMellinVariation
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part025OppositeIntervalTransform
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part027SameVariableBoxes
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass

-- HaarAspectWindow
section
open Real MeasureTheory Finset Set Filter
open scoped Topology
namespace YoungWu

noncomputable def hurwitzDyadicAspectScale (D i : ℕ) : ℝ := (2:ℝ)^i/(2:ℝ)^D

noncomputable def hurwitzHaarAspectWindow (D : ℕ) (R : ℝ) : ℝ :=
  (∫u in (1:ℝ)..2,if R∈Set.Ioc (hurwitzDyadicAspectScale D 0/u) (hurwitzDyadicAspectScale D (2*D+1)/u) then u⁻¹ else 0)/log 2

theorem hurwitz_dyadic_aspect_succ (D i : ℕ) : hurwitzDyadicAspectScale D (i+1)=2*hurwitzDyadicAspectScale D i := by
  dsimp [hurwitzDyadicAspectScale];rw [pow_succ];ring

theorem hurwitz_dyadic_aspect_edges (D : ℕ) :
    hurwitzDyadicAspectScale D 0=1/(2:ℝ)^D ∧ hurwitzDyadicAspectScale D (2*D+1)=2*(2:ℝ)^D := by
  constructor
  · simp [hurwitzDyadicAspectScale]
  · rw [hurwitz_dyadic_aspect_succ];dsimp only [hurwitzDyadicAspectScale];rw [show 2*D=D+D by omega,pow_add];field_simp

theorem hurwitz_haar_aspect_window_meas (D : ℕ) : Measurable (hurwitzHaarAspectWindow D) := by
  let f (i : ℝ×ℝ):=if i.1∈Set.Ioc (hurwitzDyadicAspectScale D 0/i.2) (hurwitzDyadicAspectScale D (2*D+1)/i.2) then i.2⁻¹ else 0
  have fm : Measurable f := by
    unfold f
    refine Measurable.ite ?_ measurable_snd.inv measurable_const
    exact (measurableSet_lt (measurable_const.div measurable_snd) measurable_fst).inter (measurableSet_le measurable_fst (measurable_const.div measurable_snd))
  have h:=fm.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Set.Ioc (1:ℝ) 2))
  unfold hurwitzHaarAspectWindow
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2)]
  exact h.measurable.div_const _

private theorem interval_h (l r R : ℝ) :
    IntervalIntegrable (fun u:ℝ=>if R∈Set.Ioc (l/u) (r/u) then u⁻¹ else 0) volume 1 2 := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
  apply IntegrableOn.of_bound (by rw [Real.volume_Ioc];finiteness) (by
    apply Measurable.aestronglyMeasurable
    refine Measurable.ite ?_ measurable_id.inv measurable_const
    exact (measurableSet_lt (measurable_const.div measurable_id) measurable_const).inter (measurableSet_le measurable_const (measurable_const.div measurable_id))) 1
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(1:ℝ)) (b:=2))] with u hu
  split_ifs
  · rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (zero_lt_one.trans hu.1).le)];simpa using inv_anti₀ zero_lt_one hu.1.le
  · norm_num

theorem hurwitz_haar_aspect_window_bounds (D : ℕ) (R : ℝ) : 0 ≤ hurwitzHaarAspectWindow D R ∧ hurwitzHaarAspectWindow D R ≤ 1 := by
  have half : (0:ℝ)∉Set.uIcc (1:ℝ) 2 := by norm_num [Set.uIcc_of_le]
  have a:=integral_inv half
  simp only [div_one] at a
  have hi : IntervalIntegrable (fun u:ℝ=>u⁻¹) volume 1 2 := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_inv₀.mono
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hu
    exact (zero_lt_one.trans_le hu.1).ne'
  have g:=log_pos (by norm_num : (1:ℝ)<2)
  unfold hurwitzHaarAspectWindow
  constructor
  · apply div_nonneg _ g.le
    apply intervalIntegral.integral_nonneg (by norm_num);intro u hu;split_ifs
    · exact inv_nonneg.mpr (zero_le_one.trans hu.1)
    · exact le_rfl
  · apply (div_le_one g).mpr;rw [←a]
    apply intervalIntegral.integral_mono_on (by norm_num : (1:ℝ)≤2) (interval_h ..)
      hi
    intro u hu;split_ifs
    · exact le_rfl
    · exact inv_nonneg.mpr (zero_le_one.trans hu.1)

theorem hurwitz_haar_aspect_window_one {D : ℕ} {R : ℝ} (lo : 1/(2:ℝ)^D < R) (hi : R ≤ (2:ℝ)^D) :
    hurwitzHaarAspectWindow D R=1 := by
  have g:=log_pos (by norm_num : (1:ℝ)<2)
  unfold hurwitzHaarAspectWindow
  apply (div_eq_one_iff_eq g.ne').mpr
  have eg:=hurwitz_dyadic_aspect_edges D
  rw [eg.1,eg.2]
  have id:=integral_inv (a:=(1:ℝ)) (b:=2) (by norm_num [Set.uIcc_of_le])
  simp only [div_one] at id
  rw [←id]
  apply intervalIntegral.integral_congr;intro u hu
  rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hu
  dsimp only
  apply ite_eq_left
  have up:=zero_lt_one.trans_le hu.1
  exact ⟨(div_le_self (by positivity) hu.1).trans_lt lo,(le_div_iff₀ up).mpr
    ((mul_le_mul hi hu.2 up.le (by positivity)).trans_eq (by ring))⟩

theorem hurwitz_haar_aspect_window_eventually {R : ℝ} (rp : 0 < R) :
    ∀ᶠ D : ℕ in atTop,hurwitzHaarAspectWindow D R=1 := by
  have t:=tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  filter_upwards [t.eventually_gt_atTop (1/R),t.eventually_ge_atTop R] with D lo hi
  apply hurwitz_haar_aspect_window_one _ hi
  exact (div_lt_iff₀ (by positivity : 0<(2:ℝ)^D)).mpr (by linarith only [(div_lt_iff₀ rp).mp lo,mul_comm ((2:ℝ)^D) R])

end YoungWu
end

-- HaarAspectSum
section
open Real MeasureTheory Finset Set Filter
open scoped Topology
namespace YoungWu

noncomputable def hurwitzHaarAspectCell (q : ℝ) (F : ℝ→ℂ) : ℂ :=
  ∫u in (1:ℝ)..2,u⁻¹ • (∫v in (1:ℝ)..2,v⁻¹ • F (q*v/u))

private theorem haar_inner {q u : ℝ} (qp : 0 < q) (up : 0 < u) (F : ℝ→ℂ) :
    (∫v in (1:ℝ)..2,v⁻¹ • F (q*v/u)) =
    ∫R in (q/u)..(2*q/u),(Set.Ioi (0:ℝ)).indicator (fun R:ℝ=>R⁻¹ • F R) R := by
  let c:=q/u
  let g:ℝ→ℂ:=(Set.Ioi (0:ℝ)).indicator (fun R:ℝ=>R⁻¹ • F R)
  have cp : 0<c:=div_pos qp up
  calc
    _=∫v in (1:ℝ)..2,c • g (c*v):=by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [Set.uIcc_of_le (by norm_num : (1:ℝ)≤2)] at hv
      have vp:=zero_lt_one.trans_le hv.1
      dsimp only [g]
      rw [Set.indicator_of_mem (show c*v∈Set.Ioi 0 from mul_pos cp vp),smul_smul]
      rw [show q*v/u=c*v by dsimp only [c];ring,show c*(c*v)⁻¹=v⁻¹ by field_simp]
    _=_:=by
      rw [intervalIntegral.integral_smul,intervalIntegral.smul_integral_comp_mul_left,mul_one]
      change (∫ R in q/u..q/u*2,g R)=_
      rw [show q/u*2=2*q/u by ring]

private theorem sliding_integrable {g : ℝ→ℂ} (hg : Integrable g) (a b : ℝ) :
    IntervalIntegrable (fun u:ℝ=>u⁻¹ • ∫R in (a/u)..(b/u),g R) volume 1 2 := by
  let G (x:ℝ):=∫R in (0:ℝ)..x,g R
  have gc:Continuous G:=hg.continuous_primitive 0
  have invc:ContinuousOn (fun u:ℝ=>u⁻¹) (Set.uIcc 1 2):=by
    apply continuousOn_inv₀.mono
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (1:ℝ)≤2)] at hu
    exact (zero_lt_one.trans_le hu.1).ne'
  have e (u:ℝ): (∫R in (a/u)..(b/u),g R)=G (b/u)-G (a/u) :=(intervalIntegral.integral_interval_sub_left hg.intervalIntegrable hg.intervalIntegrable).symm
  simp_rw [e,div_eq_mul_inv]
  exact (invc.smul ((gc.comp_continuousOn (continuousOn_const.mul invc)).sub (gc.comp_continuousOn (continuousOn_const.mul invc)))).intervalIntegrable

private theorem angular_fubini {g : ℝ→ℂ} (hg : Integrable g) (a b : ℝ) (hab : a ≤ b) :
    (∫u in (1:ℝ)..2,u⁻¹ • ∫R in (a/u)..(b/u),g R)=
    ∫R,(∫u in (1:ℝ)..2,if R∈Set.Ioc (a/u) (b/u) then u⁻¹ else 0) • g R := by
  let S:Set (ℝ×ℝ):={z | z.2∈Set.Ioc (a/z.1) (b/z.1)}
  have sm : MeasurableSet S:=(measurableSet_lt (measurable_const.div measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_const.div measurable_fst))
  let f (u R:ℝ):=if R∈Set.Ioc (a/u) (b/u) then u⁻¹ • g R else 0
  have iu : IntegrableOn (fun u:ℝ=>u⁻¹) (Set.uIoc 1 2) := by
    apply IntervalIntegrable.def'
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_inv₀.mono
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (1:ℝ)≤2)] at hu
    exact (zero_lt_one.trans_le hu.1).ne'
  have fi : Integrable (Function.uncurry f) ((volume.restrict (Set.uIoc 1 2)).prod volume) := by
    apply ((iu.smul_prod hg).indicator sm).congr
    filter_upwards with y
    by_cases hy:y∈S
    · rw [Set.indicator_of_mem hy];exact (ite_eq_left hy).symm
    · rw [Set.indicator_of_notMem hy];exact (ite_eq_right hy).symm
  calc
    _=∫u in (1:ℝ)..2,∫R,f u R:=by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le (by norm_num : (1:ℝ)≤2)] at hu
      dsimp only
      rw [intervalIntegral.integral_of_le (div_le_div_of_nonneg_right hab (zero_le_one.trans hu.1)),←integral_smul]
      rw [←integral_indicator measurableSet_Ioc]
      apply integral_congr_ae;filter_upwards with R
      by_cases hr:R∈Set.Ioc (a/u) (b/u)
      · rw [Set.indicator_of_mem hr];exact (ite_eq_left hr).symm
      · rw [Set.indicator_of_notMem hr];exact (ite_eq_right hr).symm
    _=∫R,∫u in (1:ℝ)..2,f u R:=intervalIntegral_integral_swap fi
    _=_:=by
      apply integral_congr_ae
      filter_upwards with R
      rw [←intervalIntegral.integral_smul_const]
      apply intervalIntegral.integral_congr;intro u _
      dsimp only [f];split_ifs <;> simp

theorem hurwitz_haar_aspect_sum (D : ℕ) (F : ℝ→ℂ)
    (hf : IntegrableOn (fun R:ℝ=>R⁻¹ • F R) (Set.Ioi 0)) :
    (∑i∈range (2*D+1),hurwitzHaarAspectCell (hurwitzDyadicAspectScale D i) F)=
    log 2 • ∫R in Set.Ioi (0:ℝ),hurwitzHaarAspectWindow D R • (R⁻¹ • F R) := by
  let q:=hurwitzDyadicAspectScale D
  let g:ℝ→ℂ:=(Set.Ioi (0:ℝ)).indicator (fun R:ℝ=>R⁻¹ • F R)
  have gi : Integrable g:=(integrable_indicator_iff measurableSet_Ioi).mpr hf
  have qp (i:ℕ):0<q i:=by dsimp [q,hurwitzDyadicAspectScale];positivity
  have e (i:ℕ) : hurwitzHaarAspectCell (q i) F=∫u in (1:ℝ)..2,u⁻¹ • ∫R in (q i/u)..(q (i+1)/u),g R :=by
    unfold hurwitzHaarAspectCell
    apply intervalIntegral.integral_congr;intro u hu
    rw [Set.uIcc_of_le (by norm_num : (1:ℝ)≤2)] at hu
    dsimp only
    rw [haar_inner (qp i) (zero_lt_one.trans_le hu.1),show q (i+1)=2*q i from hurwitz_dyadic_aspect_succ ..]
  change (∑i∈range (2*D+1),hurwitzHaarAspectCell (q i) F)=_
  simp_rw [e]
  rw [←intervalIntegral.integral_finsetSum (fun i _=>sliding_integrable gi (q i) (q (i+1)))]
  have sums (u:ℝ) : (∑i∈range (2*D+1),u⁻¹ • ∫R in (q i/u)..(q (i+1)/u),g R)=u⁻¹ • ∫R in (q 0/u)..(q (2*D+1)/u),g R := by
    rw [←Finset.smul_sum]
    exact congrArg (u⁻¹ • ·) (intervalIntegral.sum_integral_adjacent_intervals (a:=fun i=>q i/u) (fun _ _=>gi.intervalIntegrable))
  simp_rw [sums]
  have hab : q 0 ≤ q (2*D+1) := by
    dsimp only [q,hurwitzDyadicAspectScale];gcongr <;> norm_num
  rw [angular_fubini gi _ _ hab,←integral_smul,←integral_indicator measurableSet_Ioi]
  apply integral_congr_ae;filter_upwards with R
  by_cases hR:0<R
  · rw [Set.indicator_of_mem (s:=Set.Ioi 0) hR]
    unfold g;rw [Set.indicator_of_mem (s:=Set.Ioi 0) hR]
    nth_rw 2 [smul_smul]
    apply congrArg (· • (R⁻¹ • F R))
    unfold hurwitzHaarAspectWindow;change _=log 2*(_/log 2)
    field_simp [(log_pos (by norm_num : (1:ℝ)<2)).ne'];rfl
  · unfold g;rw [Set.indicator_of_notMem (s:=Set.Ioi 0) hR,Set.indicator_of_notMem (s:=Set.Ioi 0) hR];simp

theorem hurwitz_haar_aspect_sum_limit (F : ℝ→ℂ)
    (hf : IntegrableOn (fun R:ℝ=>R⁻¹ • F R) (Set.Ioi 0)) :
    Tendsto (fun D : ℕ=>∑i∈range (2*D+1),hurwitzHaarAspectCell (hurwitzDyadicAspectScale D i) F)
      atTop (𝓝 (log 2 • ∫R in Set.Ioi (0:ℝ),R⁻¹ • F R)) := by
  simp_rw [hurwitz_haar_aspect_sum _ _ hf]
  apply tendsto_const_nhds.smul
  apply tendsto_integral_of_dominated_convergence (fun R:ℝ=>‖R⁻¹ • F R‖)
  · intro D;exact (hurwitz_haar_aspect_window_meas D).aestronglyMeasurable.smul hf.aestronglyMeasurable
  · exact hf.norm
  · intro D;filter_upwards with R
    obtain ⟨lo,hi⟩:=hurwitz_haar_aspect_window_bounds D R
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg lo]
    exact mul_le_of_le_one_left (norm_nonneg _) hi
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with R hR
    apply tendsto_const_nhds.congr'
    filter_upwards [hurwitz_haar_aspect_window_eventually hR] with D hd
    rw [hd,one_smul]

end YoungWu
end

-- LayerBochner
section
open Complex Real MeasureTheory Set Filter
open scoped Topology
namespace YoungWu

theorem hurwitz_integrate_layer {α:Type*} [MeasurableSpace α] (μ:Measure α)
    (P Q:ℝ→α→ℂ) (E:α→ℝ) (ei:Integrable E μ) (e0:∀ᵐ v ∂μ,0≤E v)
    (mP:∀w,Measurable (P w)) (mQ:∀w,Measurable (Q w))
    (bd:∀ᵐ v ∂μ,∀w:ℝ,0<w→‖P w v‖≤w^(-(3/2):ℝ)*E v ∧ ‖Q w v‖≤w^(-(3/2):ℝ)*E v)
    (dr:∀ᵐ v ∂μ,∀w:ℝ,0<w→HasDerivAt (fun y:ℝ=>(y:ℂ)*P y v) (Q w v) w) {y:ℝ} (yp:0<y) :
    let f (w:ℝ):=∫v,(w:ℂ)*P w v ∂μ
    HasDerivAt f (∫v,Q y v ∂μ) y ∧ Integrable (P y) μ ∧ Integrable (Q y) μ ∧
      ‖f y‖≤(∫v,E v ∂μ)*y^(-(1/2):ℝ) ∧ ‖(y:ℂ)*deriv f y‖≤(∫v,E v ∂μ)*y^(-(1/2):ℝ) :=by
  intro f
  let F (w:ℝ) (v:α):=(w:ℂ)*P w v
  have pi:Integrable (P y) μ:=(ei.const_mul (y^(-(3/2):ℝ))).mono' (mP _).aestronglyMeasurable (bd.mono fun _ h=>(h y yp).1)
  have fi:Integrable (F y) μ:=pi.const_mul _
  let I:=Ioi (y/2)
  have iv:I∈𝓝 y:=Ioi_mem_nhds (by linarith)
  have d:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=Q) (μ:=μ) iv
    (.of_forall (fun w=>(measurable_const.mul (mP w)).aestronglyMeasurable)) fi (mQ _).aestronglyMeasurable
    (bound:=fun v=>(y/2)^(-(3/2):ℝ)*E v) ((bd.and e0).mono (fun v hv w (hw:y/2<w)=>by
      apply (hv.1 w ((half_pos yp).trans hw)).2.trans
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (half_pos yp) hw.le (by norm_num)) hv.2))
    (ei.const_mul _) (dr.mono (fun v hv w (hw:y/2<w)=>hv w ((half_pos yp).trans hw)))
  have est (G:α→ℂ) (hl:∀ᵐ v ∂μ,‖G v‖≤y^(-(3/2):ℝ)*E v) :
      y*‖∫v,G v ∂μ‖≤(∫v,E v ∂μ)*y^(-(1/2):ℝ):=by
    have h:=norm_integral_le_of_norm_le (ei.const_mul (y^(-(3/2):ℝ))) hl
    rw [MeasureTheory.integral_const_mul] at h
    apply (mul_le_mul_of_nonneg_left h yp.le).trans_eq
    have k:y*y^(-(3/2):ℝ)=y^(-(1/2):ℝ):=by rw [show -(1/2:ℝ)=1+ -(3/2:ℝ) by norm_num,Real.rpow_add yp,Real.rpow_one]
    linear_combination (∫v,E v ∂μ)*k
  refine ⟨d.2,pi,d.1,?_,?_⟩
  · dsimp only [f];rw [MeasureTheory.integral_const_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos yp]
    exact est _ (bd.mono fun _ h=>(h y yp).1)
  · change ‖(y:ℂ)*deriv (fun w=>∫v,F w v ∂μ) y‖≤_
    rw [d.2.deriv,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos yp]
    exact est _ (bd.mono fun _ h=>(h y yp).2)

end YoungWu
end

-- GeometricLayerLimit
section
open Real Complex MeasureTheory Set Filter
open scoped Topology
namespace YoungWu

theorem hurwitz_geometric_layer_limit (f:ℝ→ℂ) {B:ℝ} (b0:0≤B)
    (df:∀{y:ℝ},0<y→DifferentiableAt ℝ f y)
    (H:∀y:ℝ,0<y→‖f y‖≤B*y^(-(1/2):ℝ) ∧ ‖(y:ℂ)*deriv f y‖≤B*y^(-(1/2):ℝ)) :
    let U (y:ℝ):=(hurwitzTotientDiscrepancy y:ℂ)*deriv f y
    IntegrableOn U (Ioi 0) ∧ Tendsto (hurwitzCenteredLayerPrefix f) atTop (𝓝 (-(∫y in Ioi 0,U y))) :=by
  intro U
  have h:=(hurwitz_totient_discrepancy_mellin (z:=1/2) (by norm_num) (by norm_num)).1.norm
  have ui:IntegrableOn U (Ioi 0):=by
    apply (h.const_mul B).mono' (Complex.measurable_ofReal.comp hurwitz_totient_discrepancy_measurable
      |>.aestronglyMeasurable.mul (aestronglyMeasurable_deriv _ _)) ?_
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y (yp:0<y)
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_cpow_eq_rpow_re_of_pos yp];norm_num
    have hl:=(H y yp).2
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos yp] at hl
    have he:y*y^(-(3/2):ℝ)=y^(-(1/2):ℝ):=by rw [show -(1/2:ℝ)=1 + -(3/2:ℝ) by norm_num,Real.rpow_add yp,Real.rpow_one]
    have dh:‖deriv f y‖≤B*y^(-(3/2):ℝ):=by apply le_of_mul_le_mul_left _ yp;rw [←he] at hl;nlinarith only [hl,le_refl (B*(y*y^(-(3/2):ℝ)))]
    apply (mul_le_mul_of_nonneg_left dh (abs_nonneg _)).trans_eq;ring_nf
  refine ⟨ui,?_⟩
  have bnd:=hurwitz_layer_boundary_vanish b0 (f:=f) (fun y hy=>(H y (zero_lt_one.trans_le hy)).1)
  let A (n:ℕ):=Ioc (0:ℝ) (n:ℝ)
  have un : (⋃ n:ℕ,A n)=Ioi 0 :=by
    ext y;constructor
    · rintro ⟨_,⟨n,rfl⟩,hy⟩;exact hy.1
    · intro (hy:0<y);obtain ⟨n,hn⟩:=exists_nat_ge y;exact mem_iUnion.mpr ⟨n,hy,hn⟩
  have i:IntegrableOn U (⋃ n:ℕ,A n):=un.symm ▸ ui
  have cv:=tendsto_setIntegral_of_monotone (f:=U) (s:=A) (fun _=>measurableSet_Ioc)
    (fun n m h=>Ioc_subset_Ioc_right (by exact_mod_cast h)) i
  rw [un] at cv
  have tend:=bnd.sub cv
  rw [zero_sub] at tend
  apply tend.congr' _
  filter_upwards [eventually_ge_atTop 1] with N hn
  have np:0<N:=hn
  have pri:=hurwitz_weighted_layer_primitive f (Nat.cast_pos.mpr np) df H
  exact (hurwitz_centered_layer_abel f np (fun _ hp=>df hp) pri.2.1 (ui.mono_set (fun _ h=>h.1)) pri.2.2).symm

end YoungWu
end

-- HaarCellLinear
section
open Real MeasureTheory Set
namespace YoungWu

private theorem unit_integrable {f:ℝ→ℂ} (fm:Measurable f) {B:ℝ} (P:∀x∈Ioc (1:ℝ) 2,‖f x‖≤B) :
    IntervalIntegrable f volume 1 2 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
    (IntegrableOn.of_bound (by rw [Real.volume_Ioc];finiteness) fm.aestronglyMeasurable B ((ae_restrict_mem measurableSet_Ioc).mono P))

private theorem rect_int {f:ℝ×ℝ→ℂ} (fm:Measurable f) {B:ℝ}
    (bd:∀u∈Icc (1:ℝ) 2,∀v∈Icc (1:ℝ) 2,‖f (u,v)‖≤B) :
    (∀u∈Icc (1:ℝ) 2,IntervalIntegrable (fun v:ℝ=>f (u,v)) volume 1 2) ∧
    IntervalIntegrable (fun u:ℝ=>∫v in (1:ℝ)..2,f (u,v)) volume 1 2 := by
  constructor
  · intro u hu
    exact unit_integrable (fm.comp (measurable_const.prodMk measurable_id)) fun v hv=>bd u hu v ⟨hv.1.le,hv.2⟩
  · apply unit_integrable (B:=B)
    · simp_rw [intervalIntegral.integral_of_le (by norm_num : (1:ℝ)≤2)]
      exact (fm.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc (1:ℝ) 2))).measurable
    · intro u hu
      have h:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(1:ℝ)) (b:=2) (f:=fun v=>f (u,v)) (fun v hv=>bd u ⟨hu.1.le,hu.2⟩ v ⟨((Set.uIoc_of_le (by norm_num : (1:ℝ)≤2) ▸ hv).1).le,(Set.uIoc_of_le (by norm_num : (1:ℝ)≤2) ▸ hv).2⟩)
      simpa only [show |(2:ℝ)-1|=1 by norm_num,mul_one] using h

private noncomputable def cellKernel (q:ℝ) (F:ℝ→ℂ) (i:ℝ×ℝ):ℂ:=i.1⁻¹ • (i.2⁻¹ • F (q*i.2/i.1))
private theorem cell_repr (q:ℝ) (F:ℝ→ℂ) :
    hurwitzHaarAspectCell q F=∫u in (1:ℝ)..2,∫v in (1:ℝ)..2,cellKernel q F (u,v):=by
  unfold hurwitzHaarAspectCell cellKernel;simp_rw [intervalIntegral.integral_smul]

private theorem kernel_rect (q:ℝ) (F:ℝ→ℂ) (fm:Measurable F) {C:ℝ}
    (bd:∀u∈Icc (1:ℝ) 2,∀v∈Icc (1:ℝ) 2,‖F (q*v/u)‖≤C) :
    (∀u∈Icc (1:ℝ) 2,IntervalIntegrable (fun v:ℝ=>cellKernel q F (u,v)) volume 1 2) ∧
    IntervalIntegrable (fun u:ℝ=>∫v in (1:ℝ)..2,cellKernel q F (u,v)) volume 1 2:=by
  apply rect_int (f:=cellKernel q F) (B:=C)
  · exact measurable_fst.inv.smul (measurable_snd.inv.smul (fm.comp ((measurable_const.mul measurable_snd).div measurable_fst)))
  · intro u hu v hv
    dsimp only [cellKernel];rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le hu.1)),abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le hv.1))]
    apply (mul_le_of_le_one_left (mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hv.1)) (norm_nonneg _)) (by simpa using inv_anti₀ zero_lt_one hu.1)).trans
    exact (mul_le_of_le_one_left (norm_nonneg _) (by simpa using inv_anti₀ zero_lt_one hv.1)).trans (bd u hu v hv)

theorem hurwitz_haar_cell_sub_const {q:ℝ} {F:ℝ→ℂ} (fm:Measurable F) {C:ℝ}
    (bd:∀u∈Icc (1:ℝ) 2,∀v∈Icc (1:ℝ) 2,‖F (q*v/u)‖≤C) (b:ℂ) :
    hurwitzHaarAspectCell q (fun R=>F R-b)=hurwitzHaarAspectCell q F-hurwitzHaarAspectCell q (fun _=>b) :=by
  have fi:=kernel_rect q F fm bd
  have bi:=kernel_rect q (fun _=>b) measurable_const (C:=‖b‖) (fun _ _ _ _=>le_rfl)
  rw [cell_repr q (fun R=>F R-b),cell_repr q F,cell_repr q (fun _=>b)]
  rw [←intervalIntegral.integral_sub fi.2 bi.2]
  apply intervalIntegral.integral_congr;intro u hu
  rw [Set.uIcc_of_le (by norm_num : (1:ℝ)≤2)] at hu
  dsimp only;rw [←intervalIntegral.integral_sub (fi.1 u hu) (bi.1 u hu)]
  apply intervalIntegral.integral_congr;intro v _;simp only [cellKernel,smul_sub]

end YoungWu
end

-- ForwardCellFibers
section
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu
open private sign_iff from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass

def hurwitzSieveLower (H k : ℕ) := max H k
def hurwitzSieveUpper (p H k : ℕ) := min (2*H) (p^2/k)
noncomputable def hurwitzSieveShorts (p H K : ℕ) :=
  (Ico K (2*K)).filter (fun k=>¬p∣k ∧ hurwitzSieveLower H k<hurwitzSieveUpper p H k)
noncomputable def hurwitzSieveLongs (p H k : ℕ) :=
  (Ioc (hurwitzSieveLower H k) (hurwitzSieveUpper p H k)).filter (fun h=>h.Coprime k ∧ ¬p∣h)

theorem hurwitz_forward_cell_fibers {M : Type*} [AddCommMonoid M] (p : ℕ) [Fact p.Prime]
    (a : ℕ×ℕ) (f : ℕ×ℕ→M) :
    let H := 2^a.1
    let K := 2^a.2
    (∑z∈hurwitzForwardRayCell p a,f z) =
      ∑ k∈hurwitzSieveShorts p H K,∑ h∈hurwitzSieveLongs p H k,f (h,k) := by
  intro H K
  let V := hurwitzSieveShorts p H K
  let I := Ioc H (2*H)
  let T := (V×ˢI).filter (fun w=>w.2∈hurwitzSieveLongs p H w.1)
  have hk {k h : ℕ} (m : h∈hurwitzSieveLongs p H k) : h∈I := by
    obtain ⟨r,_⟩ := mem_filter.mp m
    obtain ⟨lo,hi⟩ := mem_Ioc.mp r
    exact mem_Ioc.mpr ⟨(le_max_left H k).trans_lt lo,hi.trans (min_le_left ..)⟩
  have id : hurwitzForwardRayCell p a=T.image Prod.swap := by
    ext z
    constructor
    · intro h
      obtain ⟨fw,lev⟩ := mem_filter.mp h
      obtain ⟨unit,orient⟩ := mem_filter.mp fw
      obtain ⟨raw,hu,ku⟩ := mem_filter.mp unit
      obtain ⟨hp,kp,co,ar⟩ := hurwitz_second_ray_facts raw
      have geo := hurwitz_oriented_level kp orient
      rw [lev] at geo
      obtain ⟨lo,hi,sl,sr,_⟩ := geo
      have nq (n : ℕ) (ne : (n:ZMod p)≠0) : ¬p∣n := fun d=>ne ((ZMod.natCast_eq_zero_iff ..).mpr d)
      have inside : z.1∈Ioc (hurwitzSieveLower H z.2) (hurwitzSieveUpper p H z.2) := mem_Ioc.mpr
        ⟨max_lt lo orient,le_min hi ((Nat.le_div_iff_mul_le kp).mpr ar)⟩
      have long : z.1∈hurwitzSieveLongs p H z.2 := mem_filter.mpr ⟨inside,co,nq _ hu⟩
      have short : z.2∈V := mem_filter.mpr ⟨mem_Ico.mpr ⟨sl,sr⟩,nq _ ku,(mem_Ioc.mp inside).1.trans_le (mem_Ioc.mp inside).2⟩
      exact mem_image.mpr ⟨z.swap,mem_filter.mpr ⟨mem_product.mpr ⟨short,hk long⟩,long⟩,Prod.swap_swap _⟩
    · intro m;obtain ⟨⟨k,h⟩,mem,rfl⟩ := mem_image.mp m
      obtain ⟨wh,lo⟩ := mem_filter.mp mem
      obtain ⟨sh,_⟩ := mem_product.mp wh
      obtain ⟨sc,ku,_⟩ := mem_filter.mp sh
      obtain ⟨ic,c,hu⟩ := mem_filter.mp lo
      obtain ⟨lh,uh⟩ := mem_Ioc.mp ic
      obtain ⟨hk,kh⟩ := max_lt_iff.mp lh
      obtain ⟨hH,cap⟩ := le_min_iff.mp uh
      obtain ⟨kK,KK⟩ := mem_Ico.mp sc
      have kp : 0<k := (pow_pos (by decide : 0<2) a.2).trans_le kK
      have hp := kp.trans kh
      have nu (n : ℕ) (u : ¬p∣n) : (n:ZMod p)≠0 := fun q=>u ((ZMod.natCast_eq_zero_iff ..).mp q)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hurwitz_second_rays_iff.mpr
        ⟨hp,kp,c,(Nat.le_div_iff_mul_le kp).mp cap⟩,nu _ hu,nu _ ku⟩,kh⟩,hurwitz_mem_oriented_level hk hH kK KK⟩
  rw [id,sum_image Prod.swap_injective.injOn]
  dsimp only [T];rw [sum_filter,sum_product]
  apply sum_congr rfl;intro k _
  rw [←sum_filter]
  have fset : I.filter (fun h=>h∈hurwitzSieveLongs p H k)=hurwitzSieveLongs p H k := by
    ext h;simp only [mem_filter,and_iff_right_iff_imp];exact hk
  rw [fset];rfl

private theorem cross_ne {h k j l : ℕ} (hp : 0<h) (c : h.Coprime k) (d : j.Coprime l) :
    (h,k)≠(j,l) ↔ h*l≠j*k := by
  apply not_congr;constructor
  · intro e;obtain ⟨rfl,rfl⟩ := Prod.mk.inj e;rfl
  · intro e
    have x : h∣j := c.dvd_of_dvd_mul_right (e ▸ dvd_mul_right h l)
    have y : j∣h := d.dvd_of_dvd_mul_right (e.symm ▸ dvd_mul_right j k)
    have hj := Nat.dvd_antisymm x y
    rw [←hj] at e
    exact Prod.ext hj (Nat.eq_of_mul_eq_mul_left hp e.symm)

theorem hurwitz_masked_interval (p x X y Y : ℕ) [Fact p.Prime] (k l : ℕ) (s t : Bool) :
    (∑h∈(Ioc x X).filter (fun h=>h.Coprime k ∧ ¬p∣h),∑ j∈(Ioc y Y).filter (fun j=>j.Coprime l ∧ ¬p∣j),
      (hurwitzMellinSignedRayWeight p ((h,k),s)*conj (hurwitzMellinSignedRayWeight p ((j,l),t)))*
      (((if (h,k)≠(j,l) ∧ hurwitzSignedRayResidue p ((h,k),s)=hurwitzSignedRayResidue p ((j,l),t) then (1:ℝ) else 0)-1/p:ℝ):ℂ))=
    hurwitzDistinctPrimitiveBox p k l (s.xor t) x X y Y (hurwitzSieveUnitWeight p k s) (fun j=>conj (hurwitzSieveUnitWeight p l t j)) := by
  simp only [hurwitzDistinctPrimitiveBox,sum_filter]
  apply sum_congr rfl;intro h hh
  by_cases c : h.Coprime k
  · rw [ite_eq_left c]
    by_cases hu : p∣h
    · rw [ite_eq_right (fun a : h.Coprime k ∧ ¬p∣h=>a.2 hu)]
      simp [hurwitzSieveUnitWeight,hu]
    · rw [ite_eq_left ⟨c,hu⟩]
      apply sum_congr rfl;intro j hj
      by_cases d : j.Coprime l
      · rw [ite_eq_left d]
        by_cases ju : p∣j
        · rw [ite_eq_right (fun a : j.Coprime l ∧ ¬p∣j=>a.2 ju)]
          simp [hurwitzSieveUnitWeight,ju]
        · rw [ite_eq_left ⟨d,ju⟩]
          have ne := cross_ne (Nat.zero_lt_of_lt (mem_Ioc.mp hh).1) c d
          have un (n : ℕ) (q : ¬p∣n) : (n:ZMod p)≠0 := fun e=>q ((ZMod.natCast_eq_zero_iff ..).mp e)
          have eq := sign_iff p s t (a:=k) (b:=l) (un h hu) (un j ju)
          have sign : hurwitzSignedRayResidue p ((h,k),s)=hurwitzSignedRayResidue p ((j,l),t) ↔
              ((h*l:ℕ):ZMod p)=(if s.xor t then -((j*k:ℕ):ZMod p) else ((j*k:ℕ):ZMod p)) := by
            rw [eq,Nat.cast_mul,Nat.cast_mul,mul_comm (h:ZMod p),mul_comm (j:ZMod p),neg_mul]
          simp only [hurwitzSieveUnitWeight,ite_eq_right hu,ite_eq_right ju,hurwitzDistinctDensityKernel,hurwitzDistinctLinearWeight,ne,sign]
      · rw [ite_eq_right d,ite_eq_right (fun a : j.Coprime l ∧ ¬p∣j=>d a.1)]
  · rw [ite_eq_right c,ite_eq_right (fun a : h.Coprime k ∧ ¬p∣h=>c a.1)]

theorem hurwitz_distinct_physical_cell_rows (p : ℕ) [Fact p.Prime] (a b : ℕ×ℕ) (s t : Bool) :
    let H := 2^a.1
    let K := 2^a.2
    let J := 2^b.1
    let L := 2^b.2
    hurwitzDistinctPhysicalDiscrepancy p (hurwitzForwardRayCell p a ×ˢ hurwitzForwardRayCell p b) s t (hurwitzMellinSignedRayWeight p)=
    ∑z∈hurwitzSieveShorts p H K ×ˢ hurwitzSieveShorts p J L,
      hurwitzDistinctPrimitiveBox p z.1 z.2 (s.xor t) (hurwitzSieveLower H z.1) (hurwitzSieveUpper p H z.1)
      (hurwitzSieveLower J z.2) (hurwitzSieveUpper p J z.2) (hurwitzSieveUnitWeight p z.1 s) (fun j=>conj (hurwitzSieveUnitWeight p z.2 t j)) := by
  intro H K J L
  rw [hurwitzDistinctPhysicalDiscrepancy,sum_product,hurwitz_forward_cell_fibers,sum_product]
  apply sum_congr rfl;intro k _
  simp_rw [hurwitz_forward_cell_fibers p b]
  rw [sum_comm]
  apply sum_congr rfl;intro l _
  exact hurwitz_masked_interval p _ _ _ _ k l s t

end YoungWu
end

-- ForwardCellBound
section
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu

noncomputable def hurwitzSieveActiveCost (P H K J L R : ℝ) :=
  K*L*((1+min (H/K) (J/L))*(1+log R)^3+(H*L+J*K)/P)+H*K*J*L/P/sqrt R

private theorem short_input {p H K k : ℕ} (kp : 0<K) (m : k∈hurwitzSieveShorts p H K) :
    0<k ∧ K≤k ∧ k≤2*K ∧ ¬p∣k ∧ H≤hurwitzSieveLower H k ∧
    hurwitzSieveLower H k≤hurwitzSieveUpper p H k ∧ hurwitzSieveUpper p H k≤2*H :=
  ⟨kp.trans_le (mem_Ico.mp (mem_filter.mp m).1).1,(mem_Ico.mp (mem_filter.mp m).1).1,
    (mem_Ico.mp (mem_filter.mp m).1).2.le,(mem_filter.mp m).2.1,le_max_left ..,(mem_filter.mp m).2.2.le,min_le_left ..⟩

theorem hurwitz_forward_active_rows :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] (a b : ℕ×ℕ) (s t : Bool) (R : ℕ),
    let H := 2^a.1
    let K := 2^a.2
    let J := 2^b.1
    let L := 2^b.2
    0<R → 4*(H*L+J*K)≤p*R →
    ∀ (S : Finset (ℕ×ℕ)),S⊆hurwitzSieveShorts p H K×ˢhurwitzSieveShorts p J L →
    ∀ (x X y Y : ℕ→ℕ),
      (∀ v∈S,H≤x v.1 ∧ x v.1≤X v.1 ∧ X v.1≤2*H ∧ J≤y v.2 ∧ y v.2≤Y v.2 ∧ Y v.2≤2*J) →
    ‖∑ v∈S,hurwitzDistinctPrimitiveBox p v.1 v.2 (s.xor t) (x v.1) (X v.1) (y v.2) (Y v.2)
      (hurwitzSieveUnitWeight p v.1 s) (fun j=>conj (hurwitzSieveUnitWeight p v.2 t j))‖≤
      C*hurwitzSieveRadialEnvelope 2 p ((H:ℝ)*K)*hurwitzSieveRadialEnvelope 2 p ((J:ℝ)*L)*
        hurwitzSieveActiveCost p H K J L R := by
  obtain ⟨C,c0,W⟩ := hurwitz_distinct_primitive_weighted_variable_box
  obtain ⟨E,e0,V⟩ := hurwitz_mellin_unit_window_envelope (A:=2) (by norm_num)
  refine ⟨16*(C+1)*E^2,by positivity,?_⟩
  intro p _ a b s t R H K J L rp cap S contain x xhi y yhi clipped
  have hp : 0<H := pow_pos (by decide) _;have kp : 0<K := pow_pos (by decide) _
  have jp : 0<J := pow_pos (by decide) _;have lp : 0<L := pow_pos (by decide) _
  have pp := (Fact.out : p.Prime).pos
  let A := ((H:ℝ)*L+J*K)/p
  let B := min ((H:ℝ)/K) ((J:ℝ)/L)
  let X := hurwitzSieveRadialEnvelope 2 p ((H:ℝ)*K)
  let Y := hurwitzSieveRadialEnvelope 2 p ((J:ℝ)*L)
  have a0 : 0≤A := by dsimp [A];positivity
  have b0 : 0≤B := le_min (by positivity) (by positivity)
  have x0 : 0≤X := hurwitz_sieve_radial_envelope_nonneg (Nat.cast_nonneg _) (by positivity)
  have y0 : 0≤Y := hurwitz_sieve_radial_envelope_nonneg (Nat.cast_nonneg _) (by positivity)
  have sub : S⊆Ioc 0 (2*K) ×ˢ Ioc 0 (2*L) := by
    intro z m;obtain ⟨k,l⟩ := mem_product.mp (contain m)
    obtain ⟨u,_,v,_⟩ := short_input kp k;obtain ⟨w,_,r,_⟩ := short_input lp l
    exact mem_product.mpr ⟨mem_Ioc.mpr ⟨u,v⟩,mem_Ioc.mpr ⟨w,r⟩⟩
  have cap' : (2*H)*(2*L)+(2*J)*(2*K)≤p*R := by convert cap using 1;ring
  have geo (z : _) (m : z∈S) :
      ¬p∣z.1 ∧ ¬p∣z.2 ∧ ((z.2:ℝ)*(2*H:ℕ)+z.1*(2*J:ℕ))/p≤4*A ∧
      2*min (((2*H:ℕ):ℝ)/z.1) (((2*J:ℕ):ℝ)/z.2)≤4*B := by
    obtain ⟨k,l⟩ := mem_product.mp (contain m)
    obtain ⟨q,k1,k2,uk,_⟩ := short_input kp k;obtain ⟨q',l1,l2,ul,_⟩ := short_input lp l
    refine ⟨uk,ul,?_,?_⟩
    · have z1 := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ).mpr l2) (Nat.cast_nonneg (α:=ℝ) (2*H))
      have z2 := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ).mpr k2) (Nat.cast_nonneg (α:=ℝ) (2*J))
      apply (div_le_div_of_nonneg_right (add_le_add z1 z2) (Nat.cast_nonneg p)).trans_eq
      dsimp only [A];push_cast;ring
    · push_cast
      have a := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) H) (Nat.cast_pos.mpr kp) (Nat.cast_le.mpr k1)
      have b := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) J) (Nat.cast_pos.mpr lp) (Nat.cast_le.mpr l1)
      rw [mul_div_assoc,mul_div_assoc,←mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤2)]
      dsimp only [B];linarith only [min_le_min a b]
  have z := W p (2*H) (2*K) (2*J) (2*L) R rp cap' S sub (mul_nonneg (by norm_num) a0) (mul_nonneg (by norm_num) b0)
    geo (s.xor t) x xhi y yhi
    (fun k=>hurwitzSieveUnitWeight p k s) (fun l j=>conj (hurwitzSieveUnitWeight p l t j)) (mul_nonneg e0 x0) (mul_nonneg e0 y0)
    (fun v hv=>by
      obtain ⟨l,r⟩ := mem_product.mp (contain hv)
      obtain ⟨_,uk,_⟩ := short_input kp l;obtain ⟨_,ul,_⟩ := short_input lp r
      obtain ⟨xh,xb,hb,yj,yb,jb⟩:=clipped v hv
      rw [hurwitz_window_variation_conj]
      exact ⟨hb,jb,V pp kp uk hp xh xb hb s,V pp lp ul jp yj yb jb t⟩)
  apply (norm_sum_le ..).trans (z.trans ?_)
  let w := (1+log (R:ℝ))^3
  have w0 : 0≤w := by dsimp [w];positivity [log_nonneg (by exact_mod_cast rp : (1:ℝ)≤R)]
  let Z := (H:ℝ)*K*J*L/(p:ℝ)/sqrt R
  have z0 : 0≤Z := by dsimp [Z];positivity
  have eq : (↑(2*H:ℕ):ℝ)*(2*K:ℕ)*(2*J:ℕ)*(2*L:ℕ)/p*(C/sqrt R)=16*C*Z := by dsimp [Z];push_cast;ring
  rw [eq];push_cast
  change ((2*K*(2*L)*((1+4*B)*w+C*(4*A))+16*C*Z)*(E*X))*(E*Y)≤
      16*(C+1)*E^2*X*Y*((K:ℝ)*L*((1+B)*w+A)+Z)
  have geom : (2*(K:ℝ)*(2*L)*((1+4*B)*w+C*(4*A))+16*C*Z)≤16*(C+1)*((K:ℝ)*L*((1+B)*w+A)+Z) := by
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) (Nat.cast_nonneg (α:=ℝ) L),
      mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) (Nat.cast_nonneg (α:=ℝ) L)) w0,
      mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) (Nat.cast_nonneg (α:=ℝ) L)) a0,
      mul_nonneg c0 (mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) (Nat.cast_nonneg (α:=ℝ) L)) w0),
      mul_nonneg (mul_nonneg c0 b0) (mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) (Nat.cast_nonneg (α:=ℝ) L)) w0),z0]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right geom (mul_nonneg e0 x0)) (mul_nonneg e0 y0)).trans_eq (by ring)

theorem hurwitz_forward_active_cell :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] (a b : ℕ×ℕ) (s t : Bool) (R : ℕ),
    let H := 2^a.1
    let K := 2^a.2
    let J := 2^b.1
    let L := 2^b.2
    0<R → 4*(H*L+J*K)≤p*R →
    ‖hurwitzDistinctPhysicalDiscrepancy p (hurwitzForwardRayCell p a ×ˢ hurwitzForwardRayCell p b) s t (hurwitzMellinSignedRayWeight p)‖≤
      C*hurwitzSieveRadialEnvelope 2 p ((H:ℝ)*K)*hurwitzSieveRadialEnvelope 2 p ((J:ℝ)*L)*
        hurwitzSieveActiveCost p H K J L R := by
  obtain ⟨C,c0,F⟩:=hurwitz_forward_active_rows
  refine ⟨C,c0,?_⟩;intro p _ a b s t R H K J L rp cap
  rw [hurwitz_distinct_physical_cell_rows]
  exact F p a b s t R rp cap _ Subset.rfl _ _ _ _ (fun v hv=>by
    obtain ⟨l,r⟩:=mem_product.mp hv
    obtain ⟨_,_,_,_,xh,xb,hb⟩:=short_input (pow_pos (by decide : 0<2) _) l
    obtain ⟨_,_,_,_,yj,yb,jb⟩:=short_input (pow_pos (by decide : 0<2) _) r
    exact ⟨xh,xb,hb,yj,yb,jb⟩)

end YoungWu
end

-- InactiveCell
section
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu

private theorem member {p : ℕ} [Fact p.Prime] {a z : ℕ×ℕ} (m : z∈hurwitzForwardRayCell p a) :
    z∈hurwitzUnitRays p (p^2) ∧ 0<z.1 ∧ 0<z.2 ∧ 2^a.1<z.1 ∧ z.1≤2*2^a.1 ∧ 2^a.2≤z.2 ∧ z.2≤2*2^a.2 := by
  obtain ⟨fw,e⟩ := mem_filter.mp m;obtain ⟨u,ord⟩ := mem_filter.mp fw
  obtain ⟨h,k,_,_⟩ := hurwitz_second_ray_facts (mem_filter.mp u).1
  have row := hurwitz_oriented_level k ord;rw [e] at row
  exact ⟨u,h,k,row.1,row.2.1,row.2.2.1,row.2.2.2.1.le⟩

theorem hurwitz_forward_inactive_subset :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] (a b : ℕ×ℕ) (s t : Bool),
    let H := 2^a.1
    let K := 2^a.2
    let J := 2^b.1
    let L := 2^b.2
    4*(H*L+J*K)<p →
    ∀ (S₀ : Finset ((ℕ×ℕ)×(ℕ×ℕ))),S₀⊆hurwitzForwardRayCell p a ×ˢ hurwitzForwardRayCell p b →
    ‖hurwitzDistinctPhysicalDiscrepancy p S₀ s t (hurwitzMellinSignedRayWeight p)‖≤
      C*hurwitzSieveRadialEnvelope 2 p ((H:ℝ)*K)*hurwitzSieveRadialEnvelope 2 p ((J:ℝ)*L)*((H:ℝ)*K*J*L/p) := by
  obtain ⟨E,e0,V⟩ := hurwitz_mellin_signed_envelope_variation (A:=2) (by norm_num)
  refine ⟨16*E^2,by positivity,?_⟩
  intro p _ a b s t H K J L below S₀ sub
  let W := hurwitzMellinSignedRayWeight p
  let S := hurwitzForwardRayCell p a ×ˢ hurwitzForwardRayCell p b
  let X := hurwitzSieveRadialEnvelope 2 p ((H:ℝ)*K)
  let Y := hurwitzSieveRadialEnvelope 2 p ((J:ℝ)*L)
  have pp := (Fact.out : p.Prime).pos
  have pr := Nat.cast_pos (α:=ℝ).mpr pp
  have x0 : 0≤X := hurwitz_sieve_radial_envelope_nonneg pr.le (by positivity)
  have y0 : 0≤Y := hurwitz_sieve_radial_envelope_nonneg pr.le (by positivity)
  have weight (v : ℕ×ℕ) (c : ℕ×ℕ) (m : v∈hurwitzForwardRayCell p c) (s : Bool) :
      ‖W (v,s)‖≤E*hurwitzSieveRadialEnvelope 2 p ((2^c.1:ℕ)*(2^c.2:ℝ)) := by
    obtain ⟨_,_,_,h,h',k,_⟩ := member m
    have u := V pp (pow_pos (by decide : 0<2) c.2) k (pow_pos (by decide : 0<2) c.1) h.le h' s
    apply le_trans _ (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using u)
    exact le_add_of_nonneg_right (sum_nonneg (fun _ _=>norm_nonneg _))
  have nom {z : _} (hz : z∈S) :
      ¬(z.1≠z.2 ∧ hurwitzSignedRayResidue p (z.1,s)=hurwitzSignedRayResidue p (z.2,t)) := by
    rintro ⟨ne,eq⟩
    obtain ⟨m,n⟩ := mem_product.mp hz
    obtain ⟨u,_,_,_,h,_,k⟩ := member m
    obtain ⟨v,_,_,_,j,_,l⟩ := member n
    have c := hurwitz_distinct_ray_gcd_cap u v ne s t eq
    have g1 := Nat.gcd_pos_of_pos_left z.2.2 (member m).2.2.1
    have q := (Nat.le_mul_of_pos_right p g1).trans (c.trans (Nat.add_le_add (Nat.mul_le_mul h l) (Nat.mul_le_mul j k)))
    apply (not_le_of_gt below)
    exact q.trans_eq (by dsimp only [H,K,J,L];ring)
  have card (c : ℕ×ℕ) : (hurwitzForwardRayCell p c).card≤(2*2^c.1)*(2*2^c.2) := by
    have sub : hurwitzForwardRayCell p c⊆Ioc 0 (2*2^c.1) ×ˢ Ioc 0 (2*2^c.2) := by
      intro z m;obtain ⟨_,h,k,_,u,_,v⟩ := member m
      exact mem_product.mpr ⟨mem_Ioc.mpr ⟨h,u⟩,mem_Ioc.mpr ⟨k,v⟩⟩
    simpa only [card_product,Nat.card_Ioc,Nat.sub_zero] using card_le_card sub
  have cnt : (S.card:ℝ)≤16*(H:ℝ)*K*J*L := by
    have r := Nat.mul_le_mul (card a) (card b)
    rw [show S=hurwitzForwardRayCell p a ×ˢ hurwitzForwardRayCell p b from rfl,card_product]
    exact_mod_cast r.trans_eq (by dsimp [H,K,J,L];ring)
  rw [hurwitzDistinctPhysicalDiscrepancy]
  apply (norm_sum_le ..).trans
  apply (sum_le_sum (g:=fun _=>((E*X)*(E*Y))/p) (fun z hz=>?_)).trans
  · rw [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ).mpr (card_le_card sub)).trans cnt) (by positivity)).trans_eq
    ring
  · rw [ite_eq_right (nom (sub hz)),zero_sub,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
      abs_neg,abs_of_nonneg (by positivity : 0≤1/(p:ℝ))]
    obtain ⟨q,r⟩ := mem_product.mp (sub hz)
    have la : ‖W (z.1,s)‖≤E*X := by simpa only [X,H,K,Nat.cast_pow,Nat.cast_ofNat] using weight z.1 a q s
    have rb : ‖W (z.2,t)‖≤E*Y := by simpa only [Y,J,L,Nat.cast_pow,Nat.cast_ofNat] using weight z.2 b r t
    exact (mul_le_mul_of_nonneg_right (mul_le_mul la rb (norm_nonneg _) (mul_nonneg e0 x0)) (by positivity : 0≤1/(p:ℝ))).trans_eq (by ring)

theorem hurwitz_forward_inactive_cell :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] (a b : ℕ×ℕ) (s t : Bool),
    let H := 2^a.1
    let K := 2^a.2
    let J := 2^b.1
    let L := 2^b.2
    4*(H*L+J*K)<p →
    ‖hurwitzDistinctPhysicalDiscrepancy p (hurwitzForwardRayCell p a ×ˢ hurwitzForwardRayCell p b) s t (hurwitzMellinSignedRayWeight p)‖≤
      C*hurwitzSieveRadialEnvelope 2 p ((H:ℝ)*K)*hurwitzSieveRadialEnvelope 2 p ((J:ℝ)*L)*((H:ℝ)*K*J*L/p) := by
  obtain ⟨C,c0,h⟩:=hurwitz_forward_inactive_subset
  exact ⟨C,c0,fun p _ a b s t small=>h p a b s t small _ Subset.rfl⟩

end YoungWu
end

-- ClippedForwardCells
section
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu

noncomputable def hurwitzClippedForwardCell (p : ℕ) (a : ℕ×ℕ) (lo hi : ℕ→ℕ) :=
  (hurwitzForwardRayCell p a).filter (fun v=>lo v.2<v.1 ∧ v.1≤hi v.2)

def hurwitzClippedLower (p H : ℕ) (lo : ℕ→ℕ) (k : ℕ) :=
  max (hurwitzSieveLower H k) (min (hurwitzSieveUpper p H k) (lo k))
def hurwitzClippedUpper (p H : ℕ) (lo hi : ℕ→ℕ) (k : ℕ) :=
  max (hurwitzClippedLower p H lo k) (min (hurwitzSieveUpper p H k) (hi k))

theorem hurwitz_clipped_forward_fibers {M : Type*} [AddCommMonoid M] (p : ℕ) [Fact p.Prime]
    (a : ℕ×ℕ) (lo hi : ℕ→ℕ) (f : ℕ×ℕ→M) :
    let H := 2^a.1
    let K := 2^a.2
    (∑v∈hurwitzClippedForwardCell p a lo hi,f v) =
      ∑ k∈hurwitzSieveShorts p H K,
        ∑ h∈(Ioc (hurwitzClippedLower p H lo k) (hurwitzClippedUpper p H lo hi k)).filter (fun h=>h.Coprime k ∧ ¬p∣h), f (h,k) := by
  intro H K
  rw [hurwitzClippedForwardCell,sum_filter,hurwitz_forward_cell_fibers]
  apply sum_congr rfl;intro k hk
  rw [←sum_filter]
  congr 1
  ext h
  simp only [H,hurwitzSieveLongs,mem_filter,mem_Ioc,hurwitzClippedLower,hurwitzClippedUpper]
  omega

theorem hurwitz_clipped_forward_rows (p : ℕ) [Fact p.Prime] (a b : ℕ×ℕ) (s t : Bool)
    (u U v V : ℕ→ℕ) :
    let H := 2^a.1
    let K := 2^a.2
    let J := 2^b.1
    let L := 2^b.2
    hurwitzDistinctPhysicalDiscrepancy p (hurwitzClippedForwardCell p a u U ×ˢ hurwitzClippedForwardCell p b v V) s t (hurwitzMellinSignedRayWeight p)=
    ∑z∈hurwitzSieveShorts p H K ×ˢ hurwitzSieveShorts p J L,
      hurwitzDistinctPrimitiveBox p z.1 z.2 (s.xor t) (hurwitzClippedLower p H u z.1) (hurwitzClippedUpper p H u U z.1)
      (hurwitzClippedLower p J v z.2) (hurwitzClippedUpper p J v V z.2) (hurwitzSieveUnitWeight p z.1 s) (fun j=>conj (hurwitzSieveUnitWeight p z.2 t j)) := by
  intro H K J L
  rw [hurwitzDistinctPhysicalDiscrepancy,sum_product,hurwitz_clipped_forward_fibers,sum_product]
  apply sum_congr rfl;intro k _
  simp_rw [hurwitz_clipped_forward_fibers p b]
  rw [sum_comm]
  apply sum_congr rfl;intro l _
  exact hurwitz_masked_interval p _ _ _ _ k l s t

theorem hurwitz_clipped_geometry {p H K k : ℕ} (m : k∈hurwitzSieveShorts p H K) (lo hi : ℕ→ℕ) :
    H≤hurwitzClippedLower p H lo k ∧ hurwitzClippedLower p H lo k≤hurwitzClippedUpper p H lo hi k ∧
    hurwitzClippedUpper p H lo hi k≤2*H := by
  have h := (mem_filter.mp m).2.2
  have h1 : H≤hurwitzSieveLower H k:=le_max_left ..
  have h2 : hurwitzSieveUpper p H k≤2*H:=min_le_left ..
  unfold hurwitzClippedUpper hurwitzClippedLower
  omega

end YoungWu
end

-- SieveShapeGeometry
section
open Real
namespace YoungWu

private theorem env_log {p Q : ℝ} (pp : 0<p) (qp : 0<Q) :
    hurwitzSieveRadialEnvelope 2 p Q=hurwitzLogRadialFactor (log (Q/p))/sqrt Q := by
  let x := log (Q/p)
  have e : p/Q=exp (-x) := by dsimp [x];rw [exp_neg,exp_log (div_pos qp pp),inv_div]
  have k : min 1 ((p/Q)^(2:ℝ))=exp (-2*max 0 x) := by
    rw [e,rpow_two,←exp_nat_mul]
    by_cases h : 0≤x
    · rw [max_eq_right h,min_eq_right (by apply Real.exp_le_one_iff.mpr;push_cast;linarith)]
      congr 1;push_cast;ring
    · rw [max_eq_left (le_of_not_ge h),min_eq_left (by apply Real.one_le_exp;push_cast;linarith)]
      simp
  unfold hurwitzSieveRadialEnvelope hurwitzLogRadialFactor
  rw [k,e,log_exp];dsimp only [x];ring

private theorem parameter_cost {p H K J L : ℝ} (pp : 0<p) (hp : 0<H) (kp : 0<K) (jp : 0<J) (lp : 0<L)
    (kh : K≤H) (lj : L≤J) :
    let Q := H*K
    let V := J*L
    let x := log (Q/p)
    let y := log (V/p)
    let a := log (H/K)
    let b := log (J/L)
    let Z := (x+y)/2
    let D := |a-b|
    let m := sqrt Q*sqrt V
    let τ := (H*L+J*K)/p
    0≤a ∧ 0≤b ∧ m/p=exp Z ∧ exp (Z+D/2)≤τ ∧ τ≤2*exp (Z+D/2) ∧
    K*L/m*(1+min (H/K) (J/L))≤2*exp (-D/2) ∧
    K*L/m*τ=exp Z*(exp (-a)+exp (-b)) := by
  intro Q V x y a b Z D m τ
  have qp : 0<Q := mul_pos hp kp;have vp : 0<V := mul_pos jp lp
  have a0 : 0≤a := log_nonneg ((one_le_div kp).mpr kh)
  have b0 : 0≤b := log_nonneg ((one_le_div lp).mpr lj)
  have eq {s t : ℝ} (s0 : 0<s) (l : log s=t) : s=exp t := by rw [←l,exp_log s0]
  have mZ : m/p=exp Z := by
    apply eq (div_pos (mul_pos (sqrt_pos.mpr qp) (sqrt_pos.mpr vp)) pp)
    dsimp only [m,Z,x,y,Q,V]
    simp (disch := positivity) only [log_div,log_mul,log_sqrt];ring
  have klM : K*L/m=exp (-(a+b)/2) := by
    apply eq (div_pos (mul_pos kp lp) (mul_pos (sqrt_pos.mpr qp) (sqrt_pos.mpr vp)))
    dsimp only [a,b,m,Q,V];simp (disch := positivity) only [log_div,log_mul,log_sqrt];ring
  have normal₁ : H*L/p=exp (Z+(a-b)/2) := by
    apply eq (by positivity)
    dsimp only [Z,a,b,x,y,Q,V];simp (disch := positivity) only [log_div,log_mul];ring
  have normal₂ : J*K/p=exp (Z+(b-a)/2) := by
    apply eq (by positivity)
    dsimp only [Z,a,b,x,y,Q,V];simp (disch := positivity) only [log_div,log_mul];ring
  have normal : τ=exp (Z+(a-b)/2)+exp (Z+(b-a)/2) := by dsimp only [τ];rw [add_div,normal₁,normal₂]
  have bounds : exp (Z+D/2)≤τ ∧ τ≤2*exp (Z+D/2) := by
    rw [normal]
    rcases le_total b a with h|h
    · dsimp only [D];rw [abs_of_nonneg (sub_nonneg.mpr h)]
      constructor
      · exact le_add_of_nonneg_right (exp_nonneg _)
      · linarith only [exp_le_exp.mpr (by linarith : Z+(b-a)/2≤Z+(a-b)/2)]
    · dsimp only [D];rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
      constructor
      · exact le_add_of_nonneg_left (exp_nonneg _)
      · linarith only [exp_le_exp.mpr (by linarith : Z+(a-b)/2≤Z+(b-a)/2)]
  have min_ : K*L/m*min (H/K) (J/L)=exp (-D/2) := by
    rw [klM,show H/K=exp a from (exp_log (div_pos hp kp)).symm,show J/L=exp b from (exp_log (div_pos jp lp)).symm]
    rcases le_total a b with h|h
    · rw [min_eq_left (exp_le_exp.mpr h),←exp_add];dsimp only [D];rw [abs_of_nonpos (sub_nonpos.mpr h)];congr 1;ring
    · rw [min_eq_right (exp_le_exp.mpr h),←exp_add];dsimp only [D];rw [abs_of_nonneg (sub_nonneg.mpr h)];congr 1;ring
  have Kbound : K*L/m≤exp (-D/2) := by
    rw [klM];apply exp_le_exp.mpr
    dsimp only [D];have ad := abs_sub_le a 0 b
    rw [sub_zero,zero_sub,abs_neg,abs_of_nonneg a0,abs_of_nonneg b0] at ad
    linarith
  refine ⟨a0,b0,mZ,bounds.1,bounds.2,?_,?_⟩
  · rw [mul_add,mul_one,min_];linarith
  · rw [add_comm (exp (-a)) (exp (-b)),normal,klM,mul_add,mul_add,←exp_add,←exp_add,←exp_add,←exp_add]
    congr 1 <;> congr 1 <;> ring

theorem hurwitz_sieve_active_geometry :
    ∃ C : ℝ,0≤C ∧ ∀ {p H K J L R : ℝ},0<p → 0<H → 0<K → 0<J → 0<L → K≤H → L≤J → 1≤R →
    4*((H*L+J*K)/p)≤R → R≤8*((H*L+J*K)/p) →
    hurwitzSieveRadialEnvelope 2 p (H*K)*hurwitzSieveRadialEnvelope 2 p (J*L)*
        hurwitzSieveActiveCost p H K J L R ≤
      C*hurwitzLogShapeKernel (log (H*K/p)) (log (J*L/p)) (log (H/K)) (log (J/L)) := by
  obtain ⟨C,c0,apply_⟩ := hurwitz_sieve_log_envelope_active
  refine ⟨2*C,by positivity,?_⟩;intro p H K J L R pp hp kp jp lp kh lj r1 low high
  let x := log (H*K/p);let y := log (J*L/p);let a := log (H/K);let b := log (J/L)
  let Z := (x+y)/2;let D := |a-b|;let T := log R;let m := sqrt (H*K)*sqrt (J*L)
  let τ := (H*L+J*K)/p
  let F := hurwitzLogRadialFactor x*hurwitzLogRadialFactor y
  obtain ⟨a0,b0,mm,tl,tr,bd,id⟩ := parameter_cost pp hp kp jp lp kh lj
  change m/p=exp Z at mm;change exp (Z+D/2)≤τ at tl;change τ≤2*exp (Z+D/2) at tr
  change K*L/m*(1+min (H/K) (J/L))≤2*exp (-D/2) at bd
  change K*L/m*τ=exp Z*(exp (-a)+exp (-b)) at id
  change 4*τ≤R at low;change R≤8*τ at high
  have tau0 : 0≤τ := by dsimp [τ];positivity
  have T0 : 0≤T := log_nonneg r1
  have tl' : Z+D/2≤T := by rw [←log_exp (Z+D/2)];exact log_le_log (exp_pos _) (tl.trans (by linarith only [low,tau0]))
  have tmax : R≤16*exp (Z+D/2) := by linarith
  have th : T≤4+Z+D/2 := by
    have ln := log_le_log (zero_lt_one.trans_le r1) tmax
    rw [log_mul (by norm_num) (exp_pos _).ne',log_exp,show (16:ℝ)=2^4 by norm_num,log_pow] at ln
    have two := log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))
    dsimp only [T];push_cast at ln;linarith
  have G := apply_ x y a b T a0 b0 T0 (by dsimp only [Z,D] at tl';linarith only [tl'])
    (by dsimp only [Z,D] at th;linarith only [th])
  have qp := mul_pos hp kp;have vp := mul_pos jp lp
  have mp : 0 < m := mul_pos (sqrt_pos.mpr qp) (sqrt_pos.mpr vp)
  have r0 := zero_lt_one.trans_le r1
  have sq : sqrt R=exp (T/2) := by rw [←exp_log (sqrt_pos.mpr r0),log_sqrt r0.le]
  have tail : m/p/sqrt R=exp (Z-T/2) := by rw [mm,sq,exp_sub]
  have f0 : 0≤F := by dsimp [F,hurwitzLogRadialFactor];positivity
  have area : H*K*J*L=m^2 := by dsimp only [m];rw [mul_pow,sq_sqrt qp.le,sq_sqrt vp.le];ring
  have factor : hurwitzSieveRadialEnvelope 2 p (H*K)*hurwitzSieveRadialEnvelope 2 p (J*L)*hurwitzSieveActiveCost p H K J L R=
      F*((K*L/m*(1+min (H/K) (J/L)))*(1+T)^3+K*L/m*τ+m/p/sqrt R) := by
    rw [env_log pp qp,env_log pp vp]
    dsimp only [hurwitzSieveActiveCost]
    change (hurwitzLogRadialFactor x/sqrt (H*K))*(hurwitzLogRadialFactor y/sqrt (J*L))*
      (K*L*((1+min (H/K) (J/L))*(1+T)^3+τ)+H*K*J*L/p/sqrt R)=_
    rw [area]
    change _ = (hurwitzLogRadialFactor x*hurwitzLogRadialFactor y)*_
    field_simp [mp.ne',(sqrt_pos.mpr qp).ne',(sqrt_pos.mpr vp).ne',pp.ne',(sqrt_pos.mpr r0).ne']
    dsimp only [m];ring
  rw [factor,id,tail]
  have e0 := exp_nonneg (Z-T/2)
  have d0 := mul_nonneg (exp_nonneg Z) (add_nonneg (exp_nonneg (-a)) (exp_nonneg (-b)))
  have v := mul_le_mul_of_nonneg_right bd (show 0≤(1+T)^3 by positivity)
  have U := mul_le_mul_of_nonneg_left (show
    K*L/m*(1+min (H/K) (J/L))*(1+T)^3+exp Z*(exp (-a)+exp (-b))+exp (Z-T/2)≤
    2*(exp (-D/2)*(1+T)^3+exp Z*(exp (-a)+exp (-b))+exp (Z-T/2)) by linarith only [v,e0,d0]) f0
  change F*(exp (-D/2)*(1+T)^3+exp Z*(exp (-a)+exp (-b))+exp (Z-T/2))≤C*hurwitzLogShapeKernel x y a b at G
  exact U.trans (by dsimp only [x,y,a,b] at G ⊢;linarith only [G])

theorem hurwitz_sieve_inactive_geometry {p H K J L : ℝ} (pp : 0<p) (hp : 0<H) (kp : 0<K)
    (jp : 0<J) (lp : 0<L) (kh : K≤H) (lj : L≤J) (small : 4*(H*L+J*K)<p) :
    hurwitzSieveRadialEnvelope 2 p (H*K)*hurwitzSieveRadialEnvelope 2 p (J*L)*(H*K*J*L/p)≤
      1089*hurwitzLogShapeKernel (log (H*K/p)) (log (J*L/p)) (log (H/K)) (log (J/L)) := by
  let x := log (H*K/p);let y := log (J*L/p);let a := log (H/K);let b := log (J/L)
  let m := sqrt (H*K)*sqrt (J*L)
  obtain ⟨_,_,mm,z,_,_,_⟩ := parameter_cost pp hp kp jp lp kh lj
  have off : (H*L+J*K)/p≤1 := (div_le_one pp).mpr (by nlinarith only [small,mul_nonneg hp.le lp.le,mul_nonneg jp.le kp.le])
  have e := Real.exp_le_one_iff.mp (z.trans off)
  change (x+y)/2+|a-b|/2≤0 at e
  have app := hurwitz_sieve_log_envelope_inactive x y a b (by linarith only [e])
  have qp := mul_pos hp kp;have vp := mul_pos jp lp
  change m/p=exp ((x+y)/2) at mm
  rw [env_log pp qp,env_log pp vp]
  have area : H*K*J*L=m^2 := by dsimp [m];rw [mul_pow,sq_sqrt qp.le,sq_sqrt vp.le];ring
  rw [area]
  change hurwitzLogRadialFactor x/sqrt (H*K)*(hurwitzLogRadialFactor y/sqrt (J*L))*(m^2/p)≤1089*hurwitzLogShapeKernel x y a b
  apply le_trans _ (app.trans _)
  · apply le_of_eq
    rw [←mm];field_simp [(sqrt_pos.mpr qp).ne',(sqrt_pos.mpr vp).ne',pp.ne'];dsimp only [m];ring
  · unfold hurwitzLogShapeKernel
    gcongr
    linarith only [exp_nonneg (-a/16),exp_nonneg (-b/16)]

end YoungWu
end

-- ForwardConvolution
section
open Finset Real
open scoped Classical
namespace YoungWu

noncomputable def hurwitzLevelLogArea (p : ℕ) (a : ℕ×ℕ) : ℝ :=
  ((a.1:ℝ)+a.2)*log 2-log p

noncomputable def hurwitzLevelLogAspect (a : ℕ×ℕ) : ℝ := ((a.1-a.2:ℕ):ℝ)*log 2

noncomputable def hurwitzLevelShapeKernel (p : ℕ) (a c : ℕ×ℕ) :=
  hurwitzLogShapeKernel (hurwitzLevelLogArea p a) (hurwitzLevelLogArea p c)
    (hurwitzLevelLogAspect a) (hurwitzLevelLogAspect c)

theorem hurwitz_log_level_coordinates {p : ℕ} (pp : 0<p) (a : ℕ×ℕ) (ha : a.2≤a.1) :
    log (((2:ℝ)^a.1*2^a.2)/p)=hurwitzLevelLogArea p a ∧
    log (((2:ℝ)^a.1)/2^a.2)=hurwitzLevelLogAspect a := by
  have x : (2:ℝ)^a.1≠0 := pow_ne_zero _ (by norm_num)
  have y : (2:ℝ)^a.2≠0 := pow_ne_zero _ (by norm_num)
  have q : (p:ℝ)≠0 := Nat.cast_ne_zero.mpr pp.ne'
  rw [log_div (mul_ne_zero x y) q,log_mul x y,log_div x y,log_pow,log_pow]
  dsimp only [hurwitzLevelLogArea,hurwitzLevelLogAspect]
  rw [Nat.cast_sub ha]
  constructor <;> ring

private theorem support_index {p : ℕ} {z : ℕ×ℕ} (hz : z∈hurwitzForwardRays p) :
    (hurwitzOrientedLevel z).2≤(hurwitzOrientedLevel z).1 ∧ (hurwitzOrientedLevel z).1≤Nat.log 2 (p^2) := by
  obtain ⟨m,h⟩:=mem_filter.mp hz
  obtain ⟨_,kp,_,cap⟩:=hurwitz_second_ray_facts (mem_filter.mp m).1
  obtain ⟨_,_,_,_,less⟩:=hurwitz_oriented_level kp h
  refine ⟨less,?_⟩
  change Nat.log 2 (z.1-1)≤Nat.log 2 (p^2)
  exact Nat.log_mono_right ((Nat.sub_le z.1 1).trans ((Nat.le_mul_of_pos_right _ kp).trans cap))

end YoungWu
end

-- ForwardCellEnvelope
section
open Real Finset
namespace YoungWu

theorem hurwitz_forward_envelope_from {A B : ℝ} (a0 : 0≤A) (b0 : 0≤B) :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] (a b : ℕ×ℕ),a.2≤a.1 → b.2≤b.1 →
    let H : ℕ := 2^a.1
    let K : ℕ := 2^a.2
    let J : ℕ := 2^b.1
    let L : ℕ := 2^b.2
    let X := hurwitzSieveRadialEnvelope 2 p ((H:ℝ)*K)
    let Y := hurwitzSieveRadialEnvelope 2 p ((J:ℝ)*L)
    ∀ N : ℝ,(4*(H*L+J*K)<p → N≤B*X*Y*((H:ℝ)*K*J*L/p)) →
    (∀ R : ℕ,0<R → 4*(H*L+J*K)≤p*R → N≤A*X*Y*hurwitzSieveActiveCost p H K J L R) →
    N≤C*hurwitzLevelShapeKernel p a b := by
  obtain ⟨D,d0,shape⟩ := hurwitz_sieve_active_geometry
  refine ⟨max (A*D) (B*1089),le_max_of_le_left (mul_nonneg a0 d0),?_⟩
  intro p _ a b ha hb H K J L X Y N inactive active
  have pp := (Fact.out : p.Prime).pos
  have pr := Nat.cast_pos (α:=ℝ).mpr pp
  have hp : (0:ℝ)<H := by dsimp [H];positivity
  have kp : (0:ℝ)<K := by dsimp [K];positivity
  have jp : (0:ℝ)<J := by dsimp [J];positivity
  have lp : (0:ℝ)<L := by dsimp [L];positivity
  have kh : (K:ℝ)≤H := by dsimp [K,H];exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) ha
  have lj : (L:ℝ)≤J := by dsimp [L,J];exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) hb
  let U := hurwitzLevelShapeKernel p a b
  have u0 : 0≤U := by dsimp [U,hurwitzLevelShapeKernel,hurwitzLogShapeKernel];positivity
  have coordinate : hurwitzLogShapeKernel (log ((H:ℝ)*K/p)) (log ((J:ℝ)*L/p)) (log ((H:ℝ)/K)) (log ((J:ℝ)/L))=U := by
    dsimp only [U,hurwitzLevelShapeKernel,H,K,J,L]
    push_cast
    obtain ⟨x,aa⟩ := hurwitz_log_level_coordinates pp a ha
    obtain ⟨y,bb⟩ := hurwitz_log_level_coordinates pp b hb
    rw [x,aa,y,bb]
  let n := 4*(H*L+J*K)
  have normn : (n:ℝ)=4*((H:ℝ)*L+J*K) := by dsimp [n];push_cast;rfl
  by_cases small : n<p
  · have f := inactive small
    have below : 4*((H:ℝ)*L+J*K)<p := normn ▸ (Nat.cast_lt (α:=ℝ).mpr small)
    have g := hurwitz_sieve_inactive_geometry pr hp kp jp lp kh lj below
    rw [coordinate] at g
    change X*Y*((H:ℝ)*K*J*L/p)≤1089*U at g
    apply f.trans
    change B*X*Y*((H:ℝ)*K*J*L/p)≤ max (A*D) (B*1089)*U
    calc
      _=B*(X*Y*((H:ℝ)*K*J*L/p)) := by ring
      _≤B*(1089*U) := mul_le_mul_of_nonneg_left g b0
      _≤_ := by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (le_max_right ..) u0
  · let τ := ((H:ℝ)*L+J*K)/p
    let R := ⌈4*τ⌉₊
    have normτ : (n:ℝ)/p=4*τ := by rw [normn];dsimp only [τ];ring
    have t1 : 1≤4*τ := by rw [←normτ];exact (one_le_div pr).mpr (Nat.cast_le.mpr (le_of_not_gt small))
    have leR : 4*τ≤(R:ℝ) := Nat.le_ceil _
    have r1 : (1:ℝ)≤R := t1.trans leR
    have rp : 0<R := by exact_mod_cast r1
    have cap : n≤p*R := by
      have c := (div_le_iff₀ pr).mp (normτ.trans_le leR)
      exact_mod_cast c.trans_eq (mul_comm ..)
    have rh : (R:ℝ)≤8*τ := by
      have h := Nat.ceil_lt_add_one (a:=4*τ) (show 0≤4*τ by linarith only [t1])
      change (R:ℝ)<4*τ+1 at h
      linarith only [h,t1]
    have z := active R rp cap
    have g := shape pr hp kp jp lp kh lj r1 leR rh
    rw [coordinate] at g
    let cost := hurwitzSieveActiveCost p H K J L R
    change X*Y*cost≤D*U at g
    apply z.trans
    change A*X*Y*cost≤ max (A*D) (B*1089)*U
    calc
      _=A*(X*Y*cost) := by ring
      _≤A*(D*U) := mul_le_mul_of_nonneg_left g a0
      _≤_ := by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (le_max_left ..) u0

theorem hurwitz_forward_distinct_cell_envelope :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] (a b : ℕ×ℕ),a.2≤a.1 → b.2≤b.1 → ∀ s t : Bool,
    ‖hurwitzDistinctPhysicalDiscrepancy p (hurwitzForwardRayCell p a ×ˢ hurwitzForwardRayCell p b) s t (hurwitzMellinSignedRayWeight p)‖≤
      C*hurwitzLevelShapeKernel p a b := by
  obtain ⟨A,a0,active⟩ := hurwitz_forward_active_cell
  obtain ⟨B,b0,inactive⟩ := hurwitz_forward_inactive_cell
  obtain ⟨C,c0,estimate⟩:=hurwitz_forward_envelope_from a0 b0
  exact ⟨C,c0,fun p _ a b ha hb s t=>estimate p a b ha hb _ (inactive p a b s t) (active p a b s t)⟩

end YoungWu
end

-- DistinctWeightReplacement
section
open Finset
open scoped Classical ComplexConjugate
namespace YoungWu

private theorem distinct_split (p : ℕ) [Fact p.Prime] (S : Finset ((ℕ×ℕ)×(ℕ×ℕ))) (s t : Bool)
    (W : (ℕ×ℕ)×Bool→ℂ) :
    let I:=S.filter (fun z=>z.1≠z.2 ∧ hurwitzSignedRayResidue p (z.1,s)=hurwitzSignedRayResidue p (z.2,t))
    let f (z : (ℕ×ℕ)×(ℕ×ℕ)) := W (z.1,s)*conj (W (z.2,t))
    hurwitzDistinctPhysicalDiscrepancy p S s t W=(∑ z∈I,f z)-(1/(p:ℂ))*(∑ z∈S,f z) := by
  intro I f
  unfold hurwitzDistinctPhysicalDiscrepancy
  rw [show (∑ z∈I,f z)=∑ z∈S,if z.1≠z.2 ∧ hurwitzSignedRayResidue p (z.1,s)=hurwitzSignedRayResidue p (z.2,t) then f z else 0 from sum_filter ..,
    mul_sum,←sum_sub_distrib]
  apply sum_congr rfl;intro z _
  change f z*_ = _
  split_ifs <;> simp only [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_zero] <;> ring

theorem hurwitz_distinct_physical_weight_replacement {B : ℝ} (bp : 0≤B) :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] (S : Finset ((ℕ×ℕ)×(ℕ×ℕ))), S⊆hurwitzRayPairs p (p^2) →
    ∀ s t : Bool,‖hurwitzDistinctPhysicalDiscrepancy p S s t (hurwitzSignedRayWeight p (p^2))-
      hurwitzDistinctPhysicalDiscrepancy p S s t (hurwitzMellinSignedRayWeight p)‖ ≤ C*(p:ℝ)^(-B) := by
  obtain ⟨C,c0,H⟩:=hurwitz_mellin_signed_pair_replacement bp
  refine ⟨2*C,by positivity,fun p _ S sub s t=>?_⟩
  let I:=S.filter (fun z=>z.1≠z.2 ∧ hurwitzSignedRayResidue p (z.1,s)=hurwitzSignedRayResidue p (z.2,t))
  let f (z : (ℕ×ℕ)×(ℕ×ℕ)) := hurwitzSignedRayWeight p (p^2) (z.1,s)*conj (hurwitzSignedRayWeight p (p^2) (z.2,t))
  let g (z : (ℕ×ℕ)×(ℕ×ℕ)) := hurwitzMellinSignedRayWeight p (z.1,s)*conj (hurwitzMellinSignedRayWeight p (z.2,t))
  let U (T : Finset ((ℕ×ℕ)×(ℕ×ℕ))) := (∑ z∈T,f z)-∑ z∈T,g z
  have a : ‖U I‖≤C*(p:ℝ)^(-B) := H p I (Subset.trans (filter_subset ..) sub) s t
  have d : ‖U S‖≤C*(p:ℝ)^(-B) := H p S sub s t
  have p1 : (1:ℝ)≤p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have inv : ‖1/(p:ℂ)‖≤1 := by simp only [norm_div,norm_one,Complex.norm_natCast];exact (div_le_one (zero_lt_one.trans_le p1)).mpr p1
  rw [distinct_split,distinct_split]
  change ‖((∑ z∈I,f z)-_*∑ z∈S,f z)-((∑ z∈I,g z)-_*∑ z∈S,g z)‖≤_
  rw [show ((∑ z∈I,f z)-(1/(p:ℂ))*(∑ z∈S,f z))-((∑ z∈I,g z)-(1/(p:ℂ))*(∑ z∈S,g z))=U I-(1/(p:ℂ))*U S by dsimp only [U];ring]
  apply (norm_sub_le ..).trans
  rw [norm_mul]
  exact (add_le_add a ((mul_le_mul_of_nonneg_right inv (norm_nonneg _)).trans ((one_mul _).le.trans d))).trans_eq (by ring)

end YoungWu
end

-- ForwardTailConvolution
section
open Finset Real
open scoped Classical
namespace YoungWu

open private natbound from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part027SameVariableBoxes

private noncomputable def slowLogShape (x y a b : ℝ) :=
  exp (-(|x|+|y|)/32)*(exp (-|a-b|/32)+exp (-a/32)+exp (-b/32))

private noncomputable def slowShape (p:ℕ) (a b:ℕ×ℕ) :=
  slowLogShape (hurwitzLevelLogArea p a) (hurwitzLevelLogArea p b) (hurwitzLevelLogAspect a) (hurwitzLevelLogAspect b)

private theorem slow_sum : ∃ C : ℝ,0≤C ∧ ∀ (p N : ℕ) (S : Finset (ℕ×ℕ)),
    (∀ v∈S,v.2≤v.1 ∧ v.1≤N) → (∑ v∈S,∑ w∈S,slowShape p v w)≤C*(N+1) := by
  have lp : 0<log 2 := log_pos (by norm_num)
  let b:=log 2/32
  obtain ⟨C,c0,H⟩:=hurwitz_angular_convolution (b:=b) (by dsimp [b];positivity)
  refine ⟨C,c0,fun p N S hs=>?_⟩
  let m:=log (p:ℝ)/log 2
  let R (v : ℕ×ℕ):=hurwitzAngularBump b (v.1+v.2) m
  let t (v : ℕ×ℕ) : ℝ := (v.1-v.2:ℕ)
  have r (a : ℕ×ℕ) : exp (-|hurwitzLevelLogArea p a|/32)=R a := by
    have eq : hurwitzLevelLogArea p a=(((a.1:ℝ)+a.2)-m)*log 2 := by dsimp [hurwitzLevelLogArea,m];field_simp
    rw [eq,abs_mul,abs_of_pos lp]
    unfold R hurwitzAngularBump b
    congr 1;ring
  have k (v w : ℕ×ℕ) : slowShape p v w=R v*R w*
      (hurwitzAngularBump b (t w) (t v)+hurwitzAngularBump b (t v) 0+hurwitzAngularBump b (t w) 0) := by
    have a : -( |hurwitzLevelLogArea p v|+|hurwitzLevelLogArea p w|)/32=
      -|hurwitzLevelLogArea p v|/32+-|hurwitzLevelLogArea p w|/32 := by ring
    unfold slowShape slowLogShape
    rw [a,exp_add,r,r]
    have cross : exp (-|hurwitzLevelLogAspect v-hurwitzLevelLogAspect w|/32)=hurwitzAngularBump b (t w) (t v) := by
      change exp (-|t v*log 2-t w*log 2|/32)=exp (-b*|t w-t v|)
      rw [←sub_mul,abs_mul,abs_of_pos lp,abs_sub_comm (t v) (t w)]
      congr 1;dsimp [b];ring
    have axis (v : ℕ×ℕ) : exp (-hurwitzLevelLogAspect v/32)=hurwitzAngularBump b (t v) 0 := by
      change exp (-(t v*log 2)/32)=exp (-b*|t v-0|)
      rw [sub_zero,abs_of_nonneg (show 0≤t v from Nat.cast_nonneg _)]
      congr 1;dsimp [b];ring
    rw [cross,axis,axis]
  simp_rw [k]
  exact H N m S hs

def HurwitzFarLevelPair (p:ℕ) (D:ℝ) (a b:ℕ×ℕ) : Prop :=
  D≤|hurwitzLevelLogArea p a|+|hurwitzLevelLogArea p b| ∨
    D≤|hurwitzLevelLogAspect a-hurwitzLevelLogAspect b| ∧ D≤hurwitzLevelLogAspect a ∧ D≤hurwitzLevelLogAspect b

private theorem peel (p:ℕ) (D:ℝ) {a b:ℕ×ℕ} (h:HurwitzFarLevelPair p D a b) :
    hurwitzLevelShapeKernel p a b≤exp (-D/32)*slowShape p a b := by
  let R:=|hurwitzLevelLogArea p a|+|hurwitzLevelLogArea p b|
  let A:=hurwitzLevelLogAspect a
  let B:=hurwitzLevelLogAspect b
  have rn : 0≤R:=add_nonneg (abs_nonneg _) (abs_nonneg _)
  have asp (v:ℕ×ℕ) : 0≤hurwitzLevelLogAspect v:=by unfold hurwitzLevelLogAspect;positivity
  have hc (y:ℝ) (yp:0≤y) (hy:D≤R ∨ D≤y) : exp (-R/16)*exp (-y/16)≤exp (-D/32)*(exp (-R/32)*exp (-y/32)) := by
    simp only [←exp_add,exp_le_exp]
    rcases hy with hi|hi <;> linarith
  change D≤R ∨ D≤|A-B| ∧ D≤A ∧ D≤B at h
  have h1:=hc _ (abs_nonneg (A-B)) (h.imp_right (fun z=>z.1))
  have h2:=hc A (asp a) (h.imp_right (fun z=>z.2.1))
  have h3:=hc B (asp b) (h.imp_right (fun z=>z.2.2))
  change exp (-R/16)*(_+_+_)≤exp (-D/32)*(exp (-R/32)*(_+_+_))
  linarith only [h1,h2,h3]

theorem hurwitz_forward_far_cells :
    ∃ C:ℝ,0≤C ∧ ∀ (p:ℕ) [Fact p.Prime] (D:ℝ) (T:Finset ((ℕ×ℕ)×(ℕ×ℕ))),
    let S:=(hurwitzForwardRays p).image hurwitzOrientedLevel
    T⊆S×ˢS → (∀ e∈T,HurwitzFarLevelPair p D e.1 e.2) → ∀ s t:Bool,
    (∑ e∈T,‖hurwitzDistinctPhysicalDiscrepancy p (hurwitzForwardRayCell p e.1×ˢhurwitzForwardRayCell p e.2) s t
      (hurwitzMellinSignedRayWeight p)‖)≤C*exp (-D/32)*(1+log p) := by
  obtain ⟨F,f0,H⟩:=hurwitz_forward_distinct_cell_envelope
  obtain ⟨B,b0,G⟩:=slow_sum
  have l2 : 0<log 2:=log_pos (by norm_num)
  refine ⟨F*B*(1+2/log 2),by positivity,?_⟩
  intro p _ D T S sub ht s t
  have ord (a:ℕ×ℕ) (ha:a∈S) : a.2≤a.1 ∧ a.1≤Nat.log 2 (p^2):=by obtain ⟨z,hz,rfl⟩:=mem_image.mp ha;exact support_index hz
  have z (a b:ℕ×ℕ) : 0 ≤ slowShape p a b:=by dsimp [slowShape,slowLogShape];positivity
  have e0:=exp_nonneg (-D/32)
  have f0':=mul_nonneg f0 e0
  calc
    _ ≤ ∑ e∈T,(F*exp (-D/32))*slowShape p e.1 e.2 := by
      apply sum_le_sum;intro e he
      obtain ⟨ha,hb⟩:=mem_product.mp (sub he)
      exact (H p e.1 e.2 (ord _ ha).1 (ord _ hb).1 s t).trans ((mul_le_mul_of_nonneg_left (peel p D (ht e he)) f0).trans_eq (mul_assoc ..).symm)
    _ ≤ ∑ e∈S×ˢS,(F*exp (-D/32))*slowShape p e.1 e.2 := sum_le_sum_of_subset_of_nonneg sub (fun e _ _=>mul_nonneg f0' (z ..))
    _ = (F*exp (-D/32))*(∑ a∈S,∑ b∈S,slowShape p a b) := by rw [sum_product];simp_rw [←mul_sum]
    _ ≤ (F*exp (-D/32))*(B*((Nat.log 2 (p^2):ℝ)+1)) := mul_le_mul_of_nonneg_left (G p _ S ord) f0'
    _ ≤ (F*exp (-D/32))*(B*((1+2/log 2)*(1+log p))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (natbound p) b0) f0'
    _ = _ := by ring

noncomputable def hurwitzForwardLevelPairs (p:ℕ) (T:Finset ((ℕ×ℕ)×(ℕ×ℕ))) :=
  (hurwitzForwardRays p×ˢhurwitzForwardRays p).filter (fun z=>hurwitzOrientedIndex z∈T)

private theorem selected_pairs_sum (p:ℕ) [Fact p.Prime] (T:Finset ((ℕ×ℕ)×(ℕ×ℕ))) (s t:Bool) (W:HurwitzSignedRay→ℂ) :
    hurwitzDistinctPhysicalDiscrepancy p (hurwitzForwardLevelPairs p T) s t W=
      ∑ e∈T,hurwitzDistinctPhysicalDiscrepancy p (hurwitzForwardRayCell p e.1×ˢhurwitzForwardRayCell p e.2) s t W := by
  let Z:=hurwitzForwardLevelPairs p T
  have hit (z:(ℕ×ℕ)×(ℕ×ℕ)) (hz:z∈Z) : hurwitzOrientedIndex z∈T := (mem_filter.mp hz).2
  have eq (q:(ℕ×ℕ)×(ℕ×ℕ)) (hq:q∈T) : (Z.filter (fun z=>hurwitzOrientedIndex z=q))=
      hurwitzForwardRayCell p q.1×ˢhurwitzForwardRayCell p q.2 := by
    ext z
    rw [mem_filter];change (z∈((hurwitzForwardRays p×ˢhurwitzForwardRays p).filter _) ∧ _)↔_
    rw [mem_filter];simp only [hurwitzForwardRayCell,mem_product,mem_filter,hurwitzOrientedIndex,Prod.ext_iff]
    constructor
    · rintro ⟨⟨⟨a,b⟩,_⟩,l,r⟩;exact ⟨⟨a,l⟩,b,r⟩
    · rintro ⟨⟨a,l⟩,b,r⟩;exact ⟨⟨⟨a,b⟩,by rw [Prod.ext l.1 l.2,Prod.ext r.1 r.2];exact hq⟩,l,r⟩
  unfold hurwitzDistinctPhysicalDiscrepancy
  rw [←sum_fiberwise_of_maps_to hit];apply sum_congr rfl;intro e he;rw [eq e he]

theorem hurwitz_forward_finite_tail {J:ℝ} (jp:0≤J) :
    ∃ C:ℝ,0≤C ∧ ∀ (p:ℕ) [Fact p.Prime] (D:ℝ) (T:Finset ((ℕ×ℕ)×(ℕ×ℕ))),
    let S:=(hurwitzForwardRays p).image hurwitzOrientedLevel
    T⊆S×ˢS → (∀ e∈T,HurwitzFarLevelPair p D e.1 e.2) → ∀ s t:Bool,
    ‖hurwitzDistinctPhysicalDiscrepancy p (hurwitzForwardLevelPairs p T) s t (hurwitzSignedRayWeight p (p^2))‖
      ≤ C*(exp (-D/32)*(1+log p)+(p:ℝ)^(-J)) := by
  obtain ⟨A,a0,F⟩:=hurwitz_forward_far_cells
  obtain ⟨B,b0,G⟩:=hurwitz_distinct_physical_weight_replacement jp
  refine ⟨A+B,by positivity,?_⟩
  intro p _ D T S sub ht s t
  let U:=hurwitzForwardLevelPairs p T
  have contain : U⊆hurwitzRayPairs p (p^2) :=
    (filter_subset ..).trans (product_subset_product (filter_subset ..) (filter_subset ..))
  have cor:=G p U contain s t
  have est:=F p D T sub ht s t
  have m : ‖hurwitzDistinctPhysicalDiscrepancy p U s t (hurwitzMellinSignedRayWeight p)‖ ≤ A*exp (-D/32)*(1+log p) := by
    dsimp only [U];rw [selected_pairs_sum];exact (norm_sum_le ..).trans est
  have l0:=log_nonneg (show 1≤(p:ℝ) by exact_mod_cast (Fact.out:p.Prime).one_le)
  have r0:=Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) p) (-J)
  have caps := add_le_add cor m
  have tri (u v:ℂ) : ‖u‖≤‖u-v‖+‖v‖ := by simpa only [sub_zero] using norm_sub_le_norm_sub_add_norm_sub u v 0
  apply (tri _ _).trans (caps.trans ?_)
  nlinarith only [mul_nonneg a0 r0,mul_nonneg b0 (mul_nonneg (exp_nonneg (-D/32)) (show 0≤1+log p by linarith))]

end YoungWu
end

-- ClippedForwardTail
section
open Finset Real
open scoped Classical
namespace YoungWu


open private natbound from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part027SameVariableBoxes

theorem hurwitz_clipped_forward_envelope :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] (a b : ℕ×ℕ),a.2≤a.1 → b.2≤b.1 →
    ∀ (s t : Bool) (u U v V : ℕ→ℕ),
    ‖hurwitzDistinctPhysicalDiscrepancy p (hurwitzClippedForwardCell p a u U ×ˢ hurwitzClippedForwardCell p b v V) s t
      (hurwitzMellinSignedRayWeight p)‖≤C*hurwitzLevelShapeKernel p a b := by
  obtain ⟨A,a0,F⟩:=hurwitz_forward_active_rows
  obtain ⟨B,b0,G⟩:=hurwitz_forward_inactive_subset
  obtain ⟨C,c0,E⟩:=hurwitz_forward_envelope_from a0 b0
  refine ⟨C,c0,?_⟩
  intro p _ a b ha hb s t u U v V
  apply E p a b ha hb
  · intro h;exact G p a b s t h _ (product_subset_product (filter_subset ..) (filter_subset ..))
  · intro R rp cap
    rw [hurwitz_clipped_forward_rows]
    apply F p a b s t R rp cap _ Subset.rfl
    intro w hw
    obtain ⟨k,l⟩:=mem_product.mp hw
    obtain ⟨i,j,m⟩:=hurwitz_clipped_geometry k u U
    exact ⟨i,j,m,hurwitz_clipped_geometry l v V⟩

abbrev HurwitzRayLevelPair := (ℕ×ℕ)×(ℕ×ℕ)

theorem hurwitz_clipped_forward_far_cells :
    ∃ C:ℝ,0≤C ∧ ∀ (p:ℕ) [Fact p.Prime] (D:ℝ) (T:Finset HurwitzRayLevelPair),
    let S:=(hurwitzForwardRays p).image hurwitzOrientedLevel
    T⊆S×ˢS → (∀ e∈T,HurwitzFarLevelPair p D e.1 e.2) → ∀ (s t:Bool) (u U v V : HurwitzRayLevelPair→ℕ→ℕ),
    (∑ e∈T,‖hurwitzDistinctPhysicalDiscrepancy p
      (hurwitzClippedForwardCell p e.1 (u e) (U e) ×ˢ hurwitzClippedForwardCell p e.2 (v e) (V e)) s t
      (hurwitzMellinSignedRayWeight p)‖)≤C*exp (-D/32)*(1+log p) := by
  obtain ⟨F,f0,H⟩:=hurwitz_clipped_forward_envelope
  obtain ⟨B,b0,G⟩:=slow_sum
  have l2 : 0<log 2:=log_pos (by norm_num)
  refine ⟨F*B*(1+2/log 2),by positivity,?_⟩
  intro p _ D T S sub ht s t u U v V
  have ord (a:ℕ×ℕ) (ha:a∈S) : a.2≤a.1 ∧ a.1≤Nat.log 2 (p^2):=by obtain ⟨z,hz,rfl⟩:=mem_image.mp ha;exact support_index hz
  have z (a b:ℕ×ℕ) : 0 ≤ slowShape p a b:=by dsimp [slowShape,slowLogShape];positivity
  have e0:=exp_nonneg (-D/32)
  have f0':=mul_nonneg f0 e0
  calc
    _ ≤ ∑ e∈T,(F*exp (-D/32))*slowShape p e.1 e.2 := by
      apply sum_le_sum;intro e he
      obtain ⟨ha,hb⟩:=mem_product.mp (sub he)
      exact (H p e.1 e.2 (ord _ ha).1 (ord _ hb).1 s t (u e) (U e) (v e) (V e)).trans ((mul_le_mul_of_nonneg_left (peel p D (ht e he)) f0).trans_eq (mul_assoc ..).symm)
    _ ≤ ∑ e∈S×ˢS,(F*exp (-D/32))*slowShape p e.1 e.2 := sum_le_sum_of_subset_of_nonneg sub (fun e _ _=>mul_nonneg f0' (z ..))
    _ = (F*exp (-D/32))*(∑ a∈S,∑ b∈S,slowShape p a b) := by rw [sum_product];simp_rw [←mul_sum]
    _ ≤ (F*exp (-D/32))*(B*((Nat.log 2 (p^2):ℝ)+1)) := mul_le_mul_of_nonneg_left (G p _ S ord) f0'
    _ ≤ (F*exp (-D/32))*(B*((1+2/log 2)*(1+log p))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (natbound p) b0) f0'
    _ = _ := by ring

end YoungWu
end

-- ClippedFiniteTail
section
open Real Finset
open scoped Classical
namespace YoungWu

noncomputable def hurwitzClippedLevelPairs (p : ℕ) (T : Finset HurwitzRayLevelPair)
    (u U v V : HurwitzRayLevelPair→ℕ→ℕ) :=
  (hurwitzForwardLevelPairs p T).filter (fun z=>
    let e:=hurwitzOrientedIndex z
    (u e z.1.2<z.1.1 ∧ z.1.1≤U e z.1.2) ∧ (v e z.2.2<z.2.1 ∧ z.2.1≤V e z.2.2))

theorem hurwitz_clipped_level_pairs_sum (p : ℕ) [Fact p.Prime] (T : Finset HurwitzRayLevelPair)
    (u U v V : HurwitzRayLevelPair→ℕ→ℕ) (s t : Bool) (W : HurwitzSignedRay→ℂ) :
    hurwitzDistinctPhysicalDiscrepancy p (hurwitzClippedLevelPairs p T u U v V) s t W=
      ∑ e∈T,hurwitzDistinctPhysicalDiscrepancy p (hurwitzClippedForwardCell p e.1 (u e) (U e) ×ˢ
        hurwitzClippedForwardCell p e.2 (v e) (V e)) s t W := by
  let Z:=hurwitzClippedLevelPairs p T u U v V
  have hit (z : HurwitzRayLevelPair) (hz : z∈Z) : hurwitzOrientedIndex z∈T := (mem_filter.mp (mem_filter.mp hz).1).2
  have eq (e : HurwitzRayLevelPair) (he : e∈T) :
      Z.filter (fun z=>hurwitzOrientedIndex z=e)=
        hurwitzClippedForwardCell p e.1 (u e) (U e) ×ˢ hurwitzClippedForwardCell p e.2 (v e) (V e) := by
    ext z
    simp only [Z,hurwitzClippedLevelPairs,hurwitzForwardLevelPairs,hurwitzClippedForwardCell,
      hurwitzForwardRayCell,mem_filter,mem_product]
    constructor
    · rintro ⟨⟨⟨⟨ha,hb⟩,_⟩,hz⟩,zi⟩
      rw [zi] at hz
      exact ⟨⟨⟨ha,congrArg Prod.fst zi⟩,hz.1⟩,⟨hb,congrArg Prod.snd zi⟩,hz.2⟩
    · rintro ⟨⟨⟨ha,ea⟩,ca⟩,⟨hb,eb⟩,cb⟩
      have zi : hurwitzOrientedIndex z=e:=Prod.ext ea eb
      rw [zi]
      exact ⟨⟨⟨⟨ha,hb⟩,he⟩,ca,cb⟩,rfl⟩
  unfold hurwitzDistinctPhysicalDiscrepancy
  rw [←sum_fiberwise_of_maps_to hit];apply sum_congr rfl;intro e he;rw [eq e he]

theorem hurwitz_clipped_finite_forward_tail {J:ℝ} (jp:0≤J) :
    ∃ C:ℝ,0≤C ∧ ∀ (p:ℕ) [Fact p.Prime] (D:ℝ) (T:Finset HurwitzRayLevelPair),
    let S:=(hurwitzForwardRays p).image hurwitzOrientedLevel
    T⊆S×ˢS → (∀ e∈T,HurwitzFarLevelPair p D e.1 e.2) → ∀ (s t:Bool) (u U v V:HurwitzRayLevelPair→ℕ→ℕ),
    ‖hurwitzDistinctPhysicalDiscrepancy p (hurwitzClippedLevelPairs p T u U v V) s t (hurwitzSignedRayWeight p (p^2))‖
      ≤ C*(exp (-D/32)*(1+log p)+(p:ℝ)^(-J)) := by
  obtain ⟨A,a0,F⟩:=hurwitz_clipped_forward_far_cells
  obtain ⟨B,b0,G⟩:=hurwitz_distinct_physical_weight_replacement jp
  refine ⟨A+B,by positivity,?_⟩
  intro p _ D T S sub ht s t u U v V
  let Q:=hurwitzClippedLevelPairs p T u U v V
  have contain : Q⊆hurwitzRayPairs p (p^2) :=
    (filter_subset ..).trans ((filter_subset ..).trans (product_subset_product (filter_subset ..) (filter_subset ..)))
  have cor:=G p Q contain s t
  have est:=F p D T sub ht s t u U v V
  have m : ‖hurwitzDistinctPhysicalDiscrepancy p Q s t (hurwitzMellinSignedRayWeight p)‖ ≤ A*exp (-D/32)*(1+log p) := by
    dsimp only [Q];rw [hurwitz_clipped_level_pairs_sum];exact (norm_sum_le ..).trans est
  have l0:=log_nonneg (show 1≤(p:ℝ) by exact_mod_cast (Fact.out:p.Prime).one_le)
  have r0:=Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) p) (-J)
  have tri (x y:ℂ) : ‖x‖≤‖x-y‖+‖y‖ := by simpa only [sub_zero] using norm_sub_le_norm_sub_add_norm_sub x y 0
  apply (tri _ _).trans ((add_le_add cor m).trans ?_)
  nlinarith only [mul_nonneg a0 r0,mul_nonneg b0 (mul_nonneg (exp_nonneg (-D/32)) (show 0≤1+log p by linarith))]
end YoungWu
end

-- ScaledRadialCut
section
open Finset Real
open scoped Classical
namespace YoungWu

noncomputable def hurwitzRadialCut (p : ℕ) (a : ℕ×ℕ) (r : ℝ) :=
  ⌊r*((p:ℝ)/(2:ℝ)^a.2)⌋₊




theorem hurwitz_scaled_radial_low {p : ℕ} [Fact p.Prime] {a z : ℕ×ℕ}
    (hz : z∈hurwitzForwardRayCell p a) {D : ℝ} (low : z.1≤hurwitzRadialCut p a (exp (-D))) :
    D≤-hurwitzLevelLogArea p a := by
  obtain ⟨_,_,_,lower,_,_,_⟩:=member hz
  have ha: a.2≤a.1:=by
    obtain ⟨m,lev⟩:=mem_filter.mp hz
    simpa only [lev] using (support_index m).1
  have pp:=(Fact.out : p.Prime).pos
  have pr:=Nat.cast_pos (α:=ℝ).mpr pp
  have cap : (z.1:ℝ)≤exp (-D)*((p:ℝ)/(2:ℝ)^a.2):=
    (Nat.cast_le.mpr low).trans (Nat.floor_le (by positivity))
  have bound : ((2:ℝ)^a.1*2^a.2)/p≤exp (-D) := by
    rw [←mul_div_assoc] at cap
    apply (div_le_iff₀ pr).mpr
    exact (le_div_iff₀ (by positivity : 0<(2:ℝ)^a.2)).mp ((by exact_mod_cast lower.le : (2:ℝ)^a.1≤z.1).trans cap)
  have lg:=log_le_log (by positivity) bound
  rw [(hurwitz_log_level_coordinates pp a ha).1,log_exp] at lg
  linarith

theorem hurwitz_scaled_radial_high {p : ℕ} [Fact p.Prime] {a z : ℕ×ℕ}
    (hz : z∈hurwitzForwardRayCell p a) {D : ℝ} (high : hurwitzRadialCut p a (2*exp D)<z.1) :
    D≤hurwitzLevelLogArea p a := by
  obtain ⟨_,_,_,_,upper,_,_⟩:=member hz
  have ha: a.2≤a.1:=by
    obtain ⟨m,lev⟩:=mem_filter.mp hz
    simpa only [lev] using (support_index m).1
  have pp:=(Fact.out : p.Prime).pos
  have pr:=Nat.cast_pos (α:=ℝ).mpr pp
  have cap : 2*exp D*((p:ℝ)/(2:ℝ)^a.2)<z.1:= (Nat.floor_lt' (by positivity)).mp high
  have bound : exp D≤((2:ℝ)^a.1*2^a.2)/p := by
    rw [←mul_div_assoc] at cap
    have hi : (z.1:ℝ)≤2*(2:ℝ)^a.1:=by exact_mod_cast upper
    have q:=(div_lt_iff₀ (by positivity : 0<(2:ℝ)^a.2)).mp (cap.trans_le hi)
    apply (le_div_iff₀ pr).mpr
    linarith only [q]
  have lg:=log_le_log (exp_pos _) bound
  rwa [(hurwitz_log_level_coordinates pp a ha).1,log_exp] at lg

end YoungWu
end

-- SparseDirection
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu
open private uniform_bump oriented_sum from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part025OppositeIntervalTransform

theorem hurwitz_sparse_angular_convolution {b : ℝ} (hb : 0<b) : ∃ C : ℝ,0≤C ∧
    ∀ (N : ℕ) (m : ℝ) (S : Finset (ℕ×ℕ)),(∀ v∈S,v.2≤v.1 ∧ v.1≤N) →
    let R (v : ℕ×ℕ) := hurwitzAngularBump b (v.1+v.2) m
    let t (v : ℕ×ℕ) : ℝ := (v.1-v.2:ℕ)
    (∑ v∈S,∑ w∈S,R v*R w*(hurwitzAngularBump b (t w) (t v)+
      hurwitzAngularBump b (t v) 0+hurwitzAngularBump b (t w) 0))≤C*S.card := by
  obtain ⟨B,b0,bound⟩:=uniform_bump hb
  refine ⟨3*B^2,by positivity,fun N m S hs=>?_⟩
  intro R t
  let F (i : ℕ) := hurwitzAngularBump b i m
  have rf (v : ℕ×ℕ) : R v=F (v.1+v.2) := by dsimp [R,F];norm_cast
  have rn (v : ℕ×ℕ) : 0≤R v := exp_nonneg _
  have fn (i : ℕ) : 0≤F i := exp_nonneg _
  have single (c : ℝ) : (∑ w∈S,R w*hurwitzAngularBump b (t w) c)≤B^2 := by
    simp_rw [rf]
    apply (oriented_sum hs F (fun i=>hurwitzAngularBump b i c) fn (fun i=>exp_nonneg _)).trans
    exact (mul_le_mul (bound _ m) (bound _ c) (sum_nonneg (fun _ _=>exp_nonneg _)) b0).trans_eq (pow_two B).symm
  have mass : (∑ w∈S,R w)≤(S.card:ℝ) := by
    apply le_trans (sum_le_sum (g:=fun _=>(1:ℝ)) (fun w _=>?_)) (by simp)
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (abs_nonneg _))
  have row (v : ℕ×ℕ) :
      (∑ w∈S,R v*R w*(hurwitzAngularBump b (t w) (t v)+hurwitzAngularBump b (t v) 0+hurwitzAngularBump b (t w) 0))≤
      R v*(2*B^2)+(R v*hurwitzAngularBump b (t v) 0)*(S.card:ℝ) := by
    have eq (w : ℕ×ℕ) : R v*R w*(hurwitzAngularBump b (t w) (t v)+hurwitzAngularBump b (t v) 0+hurwitzAngularBump b (t w) 0)=
        R v*(R w*hurwitzAngularBump b (t w) (t v))+R v*(R w*hurwitzAngularBump b (t w) 0)+(R v*hurwitzAngularBump b (t v) 0)*R w := by ring
    simp_rw [eq,sum_add_distrib,←mul_sum]
    nlinarith only [mul_le_mul_of_nonneg_left (single (t v)) (rn v),
      mul_le_mul_of_nonneg_left (single 0) (rn v),mul_le_mul_of_nonneg_left mass (mul_nonneg (rn v) (show 0≤hurwitzAngularBump b (t v) 0 from exp_nonneg _))]
  apply (sum_le_sum (fun v _=>row v)).trans
  rw [sum_add_distrib,←sum_mul,←sum_mul]
  nlinarith only [mul_le_mul_of_nonneg_right mass (show 0≤2*B^2 by positivity),
    mul_le_mul_of_nonneg_right (single 0) (Nat.cast_nonneg (α:=ℝ) S.card)]

theorem hurwitz_sparse_level_shape : ∃ C : ℝ,0≤C ∧ ∀ (p N : ℕ) (S : Finset (ℕ×ℕ)),
    (∀ v∈S,v.2≤v.1 ∧ v.1≤N) → (∑ v∈S,∑ w∈S,hurwitzLevelShapeKernel p v w)≤C*S.card := by
  have lp : 0<log 2 := log_pos (by norm_num)
  let b:=log 2/16
  obtain ⟨C,c0,H⟩:=hurwitz_sparse_angular_convolution (b:=b) (by dsimp [b];positivity)
  refine ⟨C,c0,fun p N S hs=>?_⟩
  let m:=log (p:ℝ)/log 2
  let R (v : ℕ×ℕ):=hurwitzAngularBump b (v.1+v.2) m
  let t (v : ℕ×ℕ) : ℝ := (v.1-v.2:ℕ)
  have r (a : ℕ×ℕ) : exp (-|hurwitzLevelLogArea p a|/16)=R a := by
    have eq : hurwitzLevelLogArea p a=(((a.1:ℝ)+a.2)-m)*log 2 := by dsimp [hurwitzLevelLogArea,m];field_simp
    rw [eq,abs_mul,abs_of_pos lp]
    unfold R hurwitzAngularBump b
    congr 1;ring
  have k (v w : ℕ×ℕ) : hurwitzLevelShapeKernel p v w=R v*R w*
      (hurwitzAngularBump b (t w) (t v)+hurwitzAngularBump b (t v) 0+hurwitzAngularBump b (t w) 0) := by
    have a : -( |hurwitzLevelLogArea p v|+|hurwitzLevelLogArea p w|)/16=
      -|hurwitzLevelLogArea p v|/16+-|hurwitzLevelLogArea p w|/16 := by ring
    unfold hurwitzLevelShapeKernel hurwitzLogShapeKernel
    rw [a,exp_add,r,r]
    have cross : exp (-|hurwitzLevelLogAspect v-hurwitzLevelLogAspect w|/16)=hurwitzAngularBump b (t w) (t v) := by
      change exp (-|t v*log 2-t w*log 2|/16)=exp (-b*|t w-t v|)
      rw [←sub_mul,abs_mul,abs_of_pos lp,abs_sub_comm (t v) (t w)]
      congr 1;dsimp [b];ring
    have axis (v : ℕ×ℕ) : exp (-hurwitzLevelLogAspect v/16)=hurwitzAngularBump b (t v) 0 := by
      change exp (-(t v*log 2)/16)=exp (-b*|t v-0|)
      rw [sub_zero,abs_of_nonneg (show 0≤t v from Nat.cast_nonneg _)]
      congr 1;dsimp [b];ring
    rw [cross,axis,axis]
  simp_rw [k]
  exact H N m S hs

end YoungWu
end

-- SelectedLevelEnergy
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu
open private difference_flat from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass

noncomputable def hurwitzSelectedRays (p : ℕ) (S : Finset (ℕ×ℕ)) :=
  (hurwitzForwardRays p).filter (fun z=>hurwitzOrientedLevel z∈S)

theorem hurwitz_distinct_selected_sum (p : ℕ) [Fact p.Prime] (S T : Finset (ℕ×ℕ)) (s t : Bool) (W : HurwitzSignedRay→ℂ) :
    hurwitzDistinctPhysicalDiscrepancy p (hurwitzSelectedRays p S×ˢhurwitzSelectedRays p T) s t W=
    ∑ a∈S,∑ b∈T,hurwitzDistinctPhysicalDiscrepancy p (hurwitzForwardRayCell p a×ˢhurwitzForwardRayCell p b) s t W := by
  have hit (z : (ℕ×ℕ)×(ℕ×ℕ)) (hz : z∈hurwitzSelectedRays p S×ˢhurwitzSelectedRays p T) : hurwitzOrientedIndex z∈S×ˢT :=
    mem_product.mpr ⟨(mem_filter.mp (mem_product.mp hz).1).2,(mem_filter.mp (mem_product.mp hz).2).2⟩
  have eq (q : (ℕ×ℕ)×(ℕ×ℕ)) (hq : q∈S×ˢT) :
      ((hurwitzSelectedRays p S×ˢhurwitzSelectedRays p T).filter fun z=>hurwitzOrientedIndex z=q)=
      hurwitzForwardRayCell p q.1×ˢhurwitzForwardRayCell p q.2 := by
    obtain ⟨qa,qb⟩:=mem_product.mp hq
    ext z
    simp only [hurwitzForwardRayCell,hurwitzSelectedRays,hurwitzOrientedIndex,mem_filter,mem_product,Prod.ext_iff]
    grind
  unfold hurwitzDistinctPhysicalDiscrepancy
  rw [←sum_fiberwise_of_maps_to hit,sum_product]
  apply sum_congr rfl;intro a ha;apply sum_congr rfl;intro b hb
  rw [eq (a,b) (mem_product.mpr ⟨ha,hb⟩)]

theorem hurwitz_direction_geometric_mean (p : ℕ) [Fact p.Prime] (G H : Finset (ℕ×ℕ)) (s t : Bool) (W : HurwitzSignedRay→ℂ) :
    ‖hurwitzSignedPairDiscrepancy p (G×ˢH) s t W‖≤
    sqrt ‖hurwitzSignedPairDiscrepancy p (G×ˢG) s s W‖*sqrt ‖hurwitzSignedPairDiscrepancy p (H×ˢH) t t W‖ := by
  rw [hurwitz_direction_self_energy,hurwitz_direction_self_energy,hurwitz_rectangle_covariance]
  apply (norm_sum_le ..).trans
  simp only [norm_mul,Complex.norm_conj]
  exact Real.sum_mul_le_sqrt_mul_sqrt ..

theorem hurwitz_self_adds_diagonal (p : ℕ) [Fact p.Prime] (G : Finset (ℕ×ℕ)) (s : Bool) (W : HurwitzSignedRay→ℂ) :
    hurwitzSignedPairDiscrepancy p (G×ˢG) s s W=hurwitzDistinctPhysicalDiscrepancy p (G×ˢG) s s W+
      (∑ v∈G,(‖W (v,s)‖^2:ℝ):ℂ) := by
  let f (v : ℕ×ℕ):=((‖W (v,s)‖^2:ℝ):ℂ)
  have d : (∑ v∈G,(‖W (v,s)‖^2:ℝ):ℂ)=∑ z∈G×ˢG,if z.1=z.2 then f z.1 else 0 := by
    rw [sum_product];simp [f, Finset.inter_self]
  rw [difference_flat,hurwitzDistinctPhysicalDiscrepancy,d,←sum_add_distrib]
  apply sum_congr rfl;intro z _
  by_cases same : z.1=z.2
  · rw [same]
    simp only [eq_self,ite_true,ne_eq,not_true_eq_false,false_and,ite_false,Complex.ofReal_sub,Complex.ofReal_zero,Complex.ofReal_one,
      Complex.mul_conj,Complex.normSq_eq_norm_sq,f];ring
  · simp [same]

end YoungWu
end

-- AnnularEnergy
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu

theorem hurwitz_forward_ray_cell_card (p : ℕ) (a : ℕ×ℕ) :
    (hurwitzForwardRayCell p a).card≤hurwitzLevelArea a := by
  let H:=2^a.1
  let K:=2^a.2
  have sub : hurwitzForwardRayCell p a⊆Ioc H (2*H)×ˢIco K (2*K) := by
    intro z hz
    obtain ⟨m,eq⟩:=mem_filter.mp hz
    obtain ⟨u,kh⟩:=mem_filter.mp m
    have kp:=(hurwitz_second_ray_facts (mem_filter.mp u).1).2.1
    obtain ⟨hn,hb,kn,kb,_⟩:=hurwitz_oriented_level kp kh
    change hurwitzOrientedLevel (z.1,z.2)=a at eq
    change 2^(hurwitzOrientedLevel (z.1,z.2)).1<z.1 at hn
    change z.1≤2*2^(hurwitzOrientedLevel (z.1,z.2)).1 at hb
    change 2^(hurwitzOrientedLevel (z.1,z.2)).2≤z.2 at kn
    change z.2<2*2^(hurwitzOrientedLevel (z.1,z.2)).2 at kb
    rw [eq] at hn hb kn kb
    exact mem_product.mpr ⟨mem_Ioc.mpr ⟨hn,hb⟩,mem_Ico.mpr ⟨kn,kb⟩⟩
  apply (card_le_card sub).trans_eq
  rw [card_product,Nat.card_Ioc,Nat.card_Ico,show 2*H-H=H by omega,show 2*K-K=K by omega]
  exact (pow_add ..).symm

theorem hurwitz_annular_cell_diagonal {r D : ℝ} (rp : 0<r) :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] (a : ℕ×ℕ),
      r*p≤(hurwitzLevelArea a:ℝ) → (hurwitzLevelArea a:ℝ)≤D*p → ∀ s : Bool,
      (∑ v∈hurwitzForwardRayCell p a,‖hurwitzMellinSignedRayWeight p (v,s)‖^2)≤C := by
  obtain ⟨M,mp,prof⟩:=hurwitz_signed_profile_lipschitz rp
  refine ⟨max D 0*M^2,by positivity,fun p _ a lo hi s=>?_⟩
  have np:=(Fact.out:p.Prime).pos
  have pr:=Nat.cast_pos (α:=ℝ).mpr np
  have sp:=sqrt_pos.mpr pr
  have q (v : ℕ×ℕ) (hv : v∈hurwitzForwardRayCell p a) : ‖hurwitzMellinSignedRayWeight p (v,s)‖^2≤M^2/(p:ℝ) := by
    obtain ⟨m,e⟩:=mem_filter.mp hv
    obtain ⟨u,kh⟩:=mem_filter.mp m
    have vpos:=(hurwitz_second_ray_facts (mem_filter.mp u).1).2.1
    have area:=(hurwitz_oriented_area vpos kh).1
    change hurwitzLevelArea (hurwitzOrientedLevel v)≤v.1*v.2 at area
    rw [e] at area
    have lower : r≤(v.1:ℝ)*v.2/p := (le_div_iff₀ pr).mpr (lo.trans (by exact_mod_cast area))
    have eq:=congrArg norm (hurwitz_signed_profile_exact p np v.1 v.2 s)
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos sp] at eq
    have z:=pow_le_pow_left₀ (mul_nonneg sp.le (norm_nonneg _)) (eq.trans_le ((prof s).1 _ lower)) 2
    rw [mul_pow,sq_sqrt pr.le] at z
    apply (le_div_iff₀ pr).mpr;simpa only [mul_comm (p:ℝ)] using z
  apply (sum_le_sum q).trans
  rw [sum_const,nsmul_eq_mul]
  have c : ((hurwitzForwardRayCell p a).card:ℝ)≤D*p:=(Nat.cast_le.mpr (hurwitz_forward_ray_cell_card p a)).trans hi
  have z:=mul_le_mul_of_nonneg_right c (div_nonneg (sq_nonneg M) pr.le)
  apply z.trans
  rw [show D*p*(M^2/p)=D*M^2 by field_simp]
  exact mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg M)

theorem hurwitz_annular_selected_energy {r D : ℝ} (rp : 0<r) :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] (N : ℕ) (S : Finset (ℕ×ℕ)),
    (∀ a∈S,a.2≤a.1 ∧ a.1≤N ∧ r*p≤(hurwitzLevelArea a:ℝ) ∧ (hurwitzLevelArea a:ℝ)≤D*p) →
    ∀ s : Bool,let G:=hurwitzSelectedRays p S
    ‖hurwitzSignedPairDiscrepancy p (G×ˢG) s s (hurwitzMellinSignedRayWeight p)‖≤C*S.card := by
  obtain ⟨F,f0,dist⟩:=hurwitz_forward_distinct_cell_envelope
  obtain ⟨B,b0,shape⟩:=hurwitz_sparse_level_shape
  obtain ⟨A,a0,diag⟩:=hurwitz_annular_cell_diagonal (D:=D) rp
  refine ⟨F*B+A,by positivity,fun p _ N S hs s=>?_⟩
  intro G
  let W:=hurwitzMellinSignedRayWeight p
  have off : ‖hurwitzDistinctPhysicalDiscrepancy p (G×ˢG) s s W‖≤F*B*S.card := by
    rw [hurwitz_distinct_selected_sum]
    apply (norm_sum_le ..).trans
    trans ∑ a∈S,∑ b∈S,F*hurwitzLevelShapeKernel p a b
    · apply sum_le_sum;intro a ha
      exact (norm_sum_le ..).trans (sum_le_sum (fun b hb=>dist p a b (hs a ha).1 (hs b hb).1 s s))
    · simp_rw [←mul_sum]
      exact (mul_le_mul_of_nonneg_left (shape p N S (fun a ha=>⟨(hs a ha).1,(hs a ha).2.1⟩)) f0).trans_eq (by ring)
  let F0 (v : ℕ×ℕ):=‖W (v,s)‖^2
  have hit (z : ℕ×ℕ) (h : z∈G) : hurwitzOrientedLevel z∈S := (mem_filter.mp h).2
  have dd : (∑ z∈G,F0 z)≤A*S.card := by
    rw [←sum_fiberwise_of_maps_to hit]
    trans ∑ _a∈S,A
    · apply sum_le_sum;intro a ha
      have eq : (G.filter fun z=>hurwitzOrientedLevel z=a)=hurwitzForwardRayCell p a := by
        ext z;simp only [G,hurwitzSelectedRays,hurwitzForwardRayCell,mem_filter];grind
      rw [eq];exact diag p a (hs a ha).2.2.1 (hs a ha).2.2.2 s
    · simp [mul_comm]
  rw [hurwitz_self_adds_diagonal]
  apply (norm_add_le ..).trans
  rw [←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg (fun _ _=>sq_nonneg _))]
  exact (add_le_add off dd).trans_eq (by ring)

end YoungWu
end

-- AngularBoundaryCount
section
open Real Finset
namespace YoungWu

def hurwitzBoundaryIndex (short : Bool) (a : ℕ×ℕ) := if short then a.2 else a.1-a.2

theorem hurwitz_boundary_level_card {p B J V : ℕ} (pp : 0<p) {r D : ℝ} (_rp : 0<r)
    (width : D≤r*(2:ℝ)^B) (short : Bool) (S : Finset (ℕ×ℕ))
    (scope : ∀ a∈S,a.2≤a.1 ∧ r*p≤(hurwitzLevelArea a:ℝ) ∧ (hurwitzLevelArea a:ℝ)≤D*p ∧
      V≤hurwitzBoundaryIndex short a ∧ hurwitzBoundaryIndex short a≤V+J) :
    S.card≤(B+1)*(J+1) := by
  classical
  by_cases se : S.Nonempty
  · let P:=S.image (fun a=>a.1+a.2)
    have pn:P.Nonempty:=se.image _
    let m:=P.min' pn
    obtain ⟨w,hw,eq⟩:=mem_image.mp (show m∈P from min'_mem ..)
    have atmin : r*p≤(2:ℝ)^m:=by simpa only [hurwitzLevelArea,Nat.cast_pow,Nat.cast_ofNat,eq] using (scope w hw).2.1
    have pr:=Nat.cast_pos (α:=ℝ).mpr pp
    let idx (a : ℕ×ℕ):=(a.1+a.2,hurwitzBoundaryIndex short a)
    have inject : Set.InjOn idx S := by
      rintro ⟨u,v⟩ uv ⟨i,j⟩ ij eq
      have vu:= (scope _ uv).1;have ji:=(scope _ ij).1
      change v≤u at vu;change j ≤ i at ji
      obtain ⟨e,f⟩:=Prod.mk.inj eq
      cases short <;> simp only [hurwitzBoundaryIndex,Bool.false_eq_true,ite_false,ite_true] at e f <;> exact Prod.ext (by omega) (by omega)
    have hi {a : ℕ×ℕ} (ha : a∈S) : a.1+a.2 ≤ m+B := by
      have z : (2:ℝ)^(a.1+a.2)≤D*p := by simpa only [hurwitzLevelArea,Nat.cast_pow,Nat.cast_ofNat] using (scope a ha).2.2.1
      have b : D*p≤(2:ℝ)^(m+B) := by
        rw [pow_add]
        apply (mul_le_mul_of_nonneg_right width pr.le).trans
        exact (mul_le_mul_of_nonneg_right atmin (by positivity : 0≤(2:ℝ)^B)).trans_eq' (by ring)
      exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp (z.trans b)
    have sub : S.image idx ⊆ Icc m (m+B)×ˢIcc V (V+J) := by
      intro z hz;obtain ⟨a,ha,rfl⟩:=mem_image.mp hz
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨min'_le _ _ (mem_image_of_mem _ ha),hi ha⟩,
        mem_Icc.mpr (scope a ha).2.2.2⟩
    have b:=card_le_card sub
    rw [card_image_of_injOn inject,card_product,Nat.card_Icc,Nat.card_Icc] at b
    simpa only [show m+B+1-m=B+1 by omega,show V+J+1-V=J+1 by omega] using b
  · simp [not_nonempty_iff_eq_empty.mp se]

end YoungWu
end

-- PowerEdgeCard
section
open Finset Real
open scoped Classical
namespace YoungWu

def HurwitzPowerEdge (p:ℕ) (δ:ℝ) (a:ℕ×ℕ) : Prop :=
  (2:ℝ)^a.2≤(p:ℝ)^δ ∨ (p:ℝ)^(1/2-δ)≤2*(2:ℝ)^a.2

private noncomputable def edgeWidth (p:ℕ) (D δ:ℝ) : ℕ :=
  ⌈(2*δ*log p+log (max 1 D)+2*log 2)/log 2⌉₊

private theorem edge_bounds {p:ℕ} (pp:0<p) {D δ:ℝ} (dp:0≤δ) {a:ℕ×ℕ} (ord:a.2≤a.1)
    (cap:(hurwitzLevelArea a:ℝ)≤D*p) (edge:HurwitzPowerEdge p δ a) :
    a.2≤edgeWidth p D δ ∨ a.1-a.2≤edgeWidth p D δ := by
  let u:ℝ:=(2*δ*log p+log (max 1 D)+2*log 2)/log 2
  have l2 : 0<log 2:=log_pos (by norm_num)
  have d1 : 0 < max 1 D:=zero_lt_one.trans_le (le_max_left ..)
  have dl : 0≤log (max 1 D):=log_nonneg (le_max_left ..)
  have pr:=Nat.cast_pos (α:=ℝ).mpr pp
  have pl:=log_nonneg (show 1≤(p:ℝ) by exact_mod_cast pp)
  have ub {n:ℕ} (e:(n:ℝ)*log 2≤2*δ*log p+log (max 1 D)+2*log 2) : n≤edgeWidth p D δ :=by
    change n≤⌈u⌉₊
    exact_mod_cast ((le_div_iff₀ l2).mpr e : (n:ℝ)≤u).trans (Nat.le_ceil _)
  rcases edge with small|large
  · have h:=log_le_log (by positivity) small
    rw [log_pow,log_rpow pr] at h
    exact Or.inl (ub (by nlinarith only [h,mul_nonneg dp pl,dl,l2]))
  · have c : (2:ℝ)^(a.1+a.2)≤ max 1 D*p :=
      (show (2:ℝ)^(a.1+a.2)≤D*p by simpa only [hurwitzLevelArea,Nat.cast_pow,Nat.cast_ofNat] using cap).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) pr.le)
    have uc:=log_le_log (by positivity) c
    rw [log_pow,log_mul d1.ne' pr.ne',Nat.cast_add] at uc
    have lc:=log_le_log (rpow_pos_of_pos pr _) large
    rw [log_rpow pr,log_mul (by norm_num) (by positivity),log_pow] at lc
    apply Or.inr (ub ?_)
    rw [Nat.cast_sub ord];nlinarith only [uc,lc]

theorem hurwitz_power_edge_card {r D:ℝ} (rp:0<r) {B:ℕ} (width:D≤r*(2:ℝ)^B) :
    ∃ C:ℝ,0≤C ∧ ∀ (p:ℕ),0<p → ∀ (δ:ℝ),0≤δ → ∀ (S:Finset (ℕ×ℕ)),
    (∀ a∈S,a.2≤a.1 ∧ r*p≤(hurwitzLevelArea a:ℝ) ∧ (hurwitzLevelArea a:ℝ)≤D*p ∧ HurwitzPowerEdge p δ a) →
      (S.card:ℝ)≤C*(1+δ*log p) := by
  let c:=2/log 2+log (max 1 D)/log 2+4
  have l2 : 0<log 2:=log_pos (by norm_num)
  have dl : 0≤log (max 1 D):=log_nonneg (le_max_left ..)
  have c0 : 0≤c:=by dsimp only [c];positivity
  refine ⟨2*(B+1:ℝ)*c,by positivity,fun p pp δ dp S hs=>?_⟩
  let J:=edgeWidth p D δ
  let T:=S.filter (fun a=>a.2≤J)
  have card (short:Bool) (U:Finset (ℕ×ℕ)) (sub:U⊆S) (h:∀ a∈U,hurwitzBoundaryIndex short a≤J) :
      U.card≤(B+1)*(J+1) := hurwitz_boundary_level_card (J:=J) (V:=0) pp rp width short U (fun a ha=>
        ⟨(hs a (sub ha)).1,(hs a (sub ha)).2.1,(hs a (sub ha)).2.2.1,Nat.zero_le _,by simpa using h a ha⟩)
  have a:=card true T (filter_subset ..) (fun a ha=>(mem_filter.mp ha).2)
  have b:=card false (S\T) sdiff_subset (fun a ha=>by
    obtain ⟨m,n⟩:=mem_sdiff.mp ha
    exact (edge_bounds pp dp (hs a m).1 (hs a m).2.2.1 (hs a m).2.2.2).resolve_left (fun e=>n (mem_filter.mpr ⟨m,e⟩)))
  have ht:=card_sdiff_add_card_eq_card (show T⊆S from filter_subset ..)
  have uc : (S.card:ℝ)≤2*(B+1:ℝ)*(J+1:ℝ):=by exact_mod_cast (show S.card≤2*(B+1)*(J+1) by rw [mul_assoc];omega)
  have pl:=log_nonneg (show 1≤(p:ℝ) by exact_mod_cast pp)
  have pos:=mul_nonneg dp pl
  have e : (J:ℝ)≤(2*δ*log p+log (max 1 D)+2*log 2)/log 2+1 :=by
    apply (Nat.ceil_lt_add_one ?_).le
    positivity
  have w : (J:ℝ)+1≤c*(1+δ*log p) :=by
    dsimp only [c]
    have cost : 0≤(log (max 1 D)/log 2+4)*(δ*log p):=mul_nonneg (by positivity) pos
    have step : (2*δ*log p+log (max 1 D)+2*log 2)/log 2=
      (2/log 2)*(δ*log p)+log (max 1 D)/log 2+2:=by field_simp
    rw [step] at e
    nlinarith only [e,cost,div_pos (by norm_num : (0:ℝ)<2) l2]
  exact uc.trans ((mul_le_mul_of_nonneg_left w (by positivity : 0≤2*(B+1:ℝ))).trans_eq (by ring))

end YoungWu
end

-- AngularBoundaryEnergy
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu

open private natbound from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part027SameVariableBoxes

def HurwitzInAnnulus (p : ℕ) (r D : ℝ) (S : Finset (ℕ×ℕ)) : Prop :=
  S⊆(hurwitzForwardRays p).image hurwitzOrientedLevel ∧
  ∀ a∈S,r*p≤(hurwitzLevelArea a:ℝ) ∧ (hurwitzLevelArea a:ℝ)≤D*p

theorem HurwitzInAnnulus.scope {p : ℕ} {r D : ℝ} {S : Finset (ℕ×ℕ)} (h : HurwitzInAnnulus p r D S)
    {a : ℕ×ℕ} (ha : a∈S) :
    a.2≤a.1 ∧ a.1≤Nat.log 2 (p^2) ∧ r*p≤(hurwitzLevelArea a:ℝ) ∧ (hurwitzLevelArea a:ℝ)≤D*p := by
  obtain ⟨z,hz,e⟩:=mem_image.mp (h.1 ha)
  have d:=support_index hz
  rw [e] at d
  exact ⟨d.1,d.2,h.2 _ ha⟩

theorem hurwitz_full_annulus_card {r D : ℝ} (rp : 0<r) {B : ℕ} (width : D≤r*(2:ℝ)^B)
    (p : ℕ) [Fact p.Prime] {T : Finset (ℕ×ℕ)} (ht : HurwitzInAnnulus p r D T) :
    (T.card:ℝ)≤((B:ℝ)+1)*(1+2/log 2)*(1+log (p:ℝ)) := by
  let N:=Nat.log 2 (p^2)
  have b:=hurwitz_boundary_level_card (Fact.out:p.Prime).pos rp width (J:=N) (V:=0) true T
    (fun a ha=>⟨(ht.scope ha).1,(ht.2 a ha).1,(ht.2 a ha).2,Nat.zero_le _,by simpa [N,hurwitzBoundaryIndex] using (ht.scope ha).1.trans (ht.scope ha).2.1⟩)
  have q : (T.card:ℝ)≤((B:ℝ)+1)*((N:ℝ)+1):=by exact_mod_cast b
  exact q.trans ((mul_le_mul_of_nonneg_left (natbound p) (by positivity : 0≤(B:ℝ)+1)).trans_eq (by ring))

end YoungWu
end

-- ForwardTruncationGeometry
section
open Real Finset
open scoped Classical
namespace YoungWu



noncomputable def hurwitzLevelSupport (p : ℕ) := (hurwitzForwardRays p).image hurwitzOrientedLevel

noncomputable def hurwitzLogAnnulus (p : ℕ) (D : ℝ) :=
  (hurwitzLevelSupport p).filter (fun a=>|hurwitzLevelLogArea p a|≤D)

noncomputable def hurwitzInteriorLevels (p : ℕ) (D δ : ℝ) :=
  (hurwitzLogAnnulus p D).filter (fun a=>(p:ℝ)^δ≤(2:ℝ)^a.2 ∧ (2:ℝ)^a.2≤(p:ℝ)^(1/2-δ))

theorem hurwitz_selected_level_product (p : ℕ) (A B : Finset (ℕ×ℕ)) :
    hurwitzForwardLevelPairs p (A×ˢB)=hurwitzSelectedRays p A×ˢhurwitzSelectedRays p B := by
  ext z
  simp only [hurwitzForwardLevelPairs,hurwitzSelectedRays,hurwitzOrientedIndex,mem_filter,mem_product]
  tauto

theorem hurwitz_level_support_selected (p : ℕ) :
    hurwitzSelectedRays p (hurwitzLevelSupport p)=hurwitzForwardRays p := by
  exact filter_eq_self.mpr (fun z hz=>mem_image_of_mem _ hz)

theorem hurwitz_log_annulus (p : ℕ) [Fact p.Prime] (D : ℝ) :
    HurwitzInAnnulus p (exp (-D)) (exp D) (hurwitzLogAnnulus p D) := by
  refine ⟨filter_subset ..,?_⟩
  intro a ha
  obtain ⟨hit,band⟩:=mem_filter.mp ha
  obtain ⟨z,hz,ez⟩:=mem_image.mp hit
  have ord:=(support_index hz).1
  rw [ez] at ord
  have pp:=(Fact.out:p.Prime).pos
  have pr:=Nat.cast_pos (α:=ℝ).mpr pp
  have ap : 0<(hurwitzLevelArea a:ℝ):=by dsimp [hurwitzLevelArea];positivity
  have eq : log ((hurwitzLevelArea a:ℝ)/p)=hurwitzLevelLogArea p a := by
    simpa only [hurwitzLevelArea,Nat.cast_pow,Nat.cast_ofNat,pow_add,Nat.cast_mul] using (hurwitz_log_level_coordinates pp a ord).1
  rw [←eq,abs_le] at band
  exact ⟨(le_div_iff₀ pr).mp ((le_log_iff_exp_le (div_pos ap pr)).mp band.1),
    (div_le_iff₀ pr).mp ((log_le_iff_le_exp (div_pos ap pr)).mp band.2)⟩

theorem hurwitz_log_annulus_interior_edge {p : ℕ} {D δ : ℝ} {a : ℕ×ℕ}
    (ha:a∈hurwitzLogAnnulus p D\hurwitzInteriorLevels p D δ) : HurwitzPowerEdge p δ a := by
  obtain ⟨m,out⟩:=mem_sdiff.mp ha
  by_cases lo : (p:ℝ)^δ≤(2:ℝ)^a.2
  · have hi:(p:ℝ)^(1/2-δ)<(2:ℝ)^a.2:=lt_of_not_ge (fun h=>out (mem_filter.mpr ⟨m,lo,h⟩))
    exact Or.inr (by linarith only [hi,show (0:ℝ)≤2^a.2 by positivity])
  · exact Or.inl (le_of_not_ge lo)

theorem hurwitz_central_ray_log_annulus {p : ℕ} [Fact p.Prime] {a z : ℕ×ℕ} (hz:z∈hurwitzForwardRayCell p a)
    {D:ℝ} (lo:hurwitzRadialCut p a (exp (-D))<z.1) (hi:z.1≤hurwitzRadialCut p a (2*exp D)) :
    a∈hurwitzLogAnnulus p (D+log 2) := by
  obtain ⟨u,m⟩:=mem_filter.mp hz
  have sel:=mem_image_of_mem hurwitzOrientedLevel u
  rw [m] at sel
  apply mem_filter.mpr;refine ⟨sel,?_⟩
  have ord:=(support_index u).1
  rw [m] at ord
  have pp:=(Fact.out:p.Prime).pos
  have pr:=Nat.cast_pos (α:=ℝ).mpr pp
  obtain ⟨_,_,_,lower,upper,_,_⟩:=member hz
  let K:ℝ:=2^a.2;let H:ℝ:=2^a.1
  have kp : 0<K:=by dsimp [K];positivity
  have hp : 0<H:=by dsimp [H];positivity
  have low : exp (-D)*((p:ℝ)/K)<z.1:=(Nat.floor_lt' (by positivity)).mp lo
  have high : (z.1:ℝ)≤2*exp D*((p:ℝ)/K):=(Nat.cast_le.mpr hi).trans (Nat.floor_le (by positivity))
  have lh:H≤z.1:=by dsimp only [H];exact_mod_cast lower.le
  have uh:(z.1:ℝ)≤2*H:=by dsimp only [H];exact_mod_cast upper
  rw [←mul_div_assoc] at low high
  have b1:= (div_lt_iff₀ kp).mp (low.trans_le uh)
  have b2:= (le_div_iff₀ kp).mp (lh.trans high)
  have ll : exp (-(D+log 2))≤H*K/p := by
    rw [neg_add,exp_add,exp_neg (log 2),exp_log (by norm_num : (0:ℝ)<2)]
    apply (le_div_iff₀ pr).mpr
    linarith only [b1]
  have uu : H*K/p≤exp (D+log 2) := by
    rw [exp_add,exp_log (by norm_num : (0:ℝ)<2)]
    apply (div_le_iff₀ pr).mpr
    linarith only [b2]
  rw [←(hurwitz_log_level_coordinates pp a ord).1,abs_le]
  exact ⟨(le_log_iff_exp_le (div_pos (mul_pos hp kp) pr)).mpr ll,(log_le_iff_le_exp (div_pos (mul_pos hp kp) pr)).mpr uu⟩

end YoungWu
end

-- ShortAngleSeparation
section
open Real Finset Filter
open scoped Classical
namespace YoungWu


private theorem aspect_id {p:ℕ} {a:ℕ×ℕ} (ha:a.2≤a.1) :
    hurwitzLevelLogAspect a=log (p:ℝ)+hurwitzLevelLogArea p a-2*(a.2:ℝ)*log 2 := by
  dsimp only [hurwitzLevelLogAspect,hurwitzLevelLogArea]
  rw [Nat.cast_sub ha];ring

theorem hurwitz_interior_aspect_lower {p:ℕ} [Fact p.Prime] {R δ:ℝ} {a:ℕ×ℕ} (ha:a∈hurwitzInteriorLevels p R δ) :
    2*δ*log (p:ℝ)-R≤hurwitzLevelLogAspect a := by
  obtain ⟨inside,_,upper⟩:=mem_filter.mp ha
  obtain ⟨support,rad⟩:=mem_filter.mp inside
  obtain ⟨z,hz,e⟩:=mem_image.mp support
  have ord:=(support_index hz).1;rw [e] at ord
  have pr:=Nat.cast_pos (α:=ℝ).mpr (Fact.out:p.Prime).pos
  have ul:=log_le_log (show (0:ℝ)<2^a.2 by positivity) upper
  rw [log_pow,log_rpow pr] at ul
  rw [aspect_id (p:=p) ord]
  linarith only [(abs_le.mp rad).1,ul]

theorem hurwitz_short_angle_uniform_far {p:ℕ} [Fact p.Prime] {R D δ:ℝ} {a b:ℕ×ℕ}
    (ha:a∈hurwitzInteriorLevels p R δ) (hb:b∈hurwitzInteriorLevels p R δ)
    (long : D≤2*δ*log (p:ℝ)-R)
    (gap : D≤|(a.2:ℝ)-b.2| * log 2) : HurwitzFarLevelPair p D a b := by
  by_cases h:D≤|hurwitzLevelLogArea p a|+|hurwitzLevelLogArea p b|
  · exact Or.inl h
  refine Or.inr ⟨?_,long.trans (hurwitz_interior_aspect_lower ha),long.trans (hurwitz_interior_aspect_lower hb)⟩
  have ord {v : ℕ×ℕ} (m:v∈hurwitzInteriorLevels p R δ) : v.2≤v.1 := by
    obtain ⟨w,hw,e⟩:=mem_image.mp (mem_filter.mp (mem_filter.mp m).1).1
    simpa only [e] using (support_index hw).1
  have radial:=lt_of_not_ge h
  have ra:=le_abs_self (hurwitzLevelLogArea p a);have rb:=neg_le_abs (hurwitzLevelLogArea p b)
  have sa:=neg_le_abs (hurwitzLevelLogArea p a);have sb:=le_abs_self (hurwitzLevelLogArea p b)
  rw [aspect_id (p:=p) (ord ha),aspect_id (p:=p) (ord hb)]
  by_cases v:(b.2:ℝ)≤a.2
  · rw [abs_of_nonneg (sub_nonneg.mpr v)] at gap
    apply le_trans _ (neg_le_abs _)
    linarith only [gap,radial,ra,rb]
  · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge v))] at gap
    apply le_trans _ (le_abs_self _)
    linarith only [gap,radial,sa,sb]

end YoungWu
end

-- RadialTailSupport
section
open Real Finset
open scoped Classical
namespace YoungWu

theorem hurwitz_clipped_tail_on_support {J:ℝ} (jp:0≤J) :
    ∃ C:ℝ,0≤C ∧ ∀ (p:ℕ) [Fact p.Prime] (D:ℝ) (T:Finset HurwitzRayLevelPair),
    let S:=(hurwitzForwardRays p).image hurwitzOrientedLevel
    T⊆S×ˢS → ∀ (s t:Bool) (u U v V:HurwitzRayLevelPair→ℕ→ℕ),
    (∀ z∈hurwitzClippedLevelPairs p T u U v V,HurwitzFarLevelPair p D (hurwitzOrientedLevel z.1) (hurwitzOrientedLevel z.2)) →
    ‖hurwitzDistinctPhysicalDiscrepancy p (hurwitzClippedLevelPairs p T u U v V) s t (hurwitzSignedRayWeight p (p^2))‖
      ≤ C*(exp (-D/32)*(1+log p)+(p:ℝ)^(-J)) := by
  obtain ⟨C,c0,F⟩:=hurwitz_clipped_finite_forward_tail jp
  refine ⟨C,c0,?_⟩
  intro p _ D T S sub s t u U v V hz
  let Q:=T.filter (fun e=>HurwitzFarLevelPair p D e.1 e.2)
  have eq : hurwitzClippedLevelPairs p T u U v V=hurwitzClippedLevelPairs p Q u U v V := by
    ext z
    constructor
    · intro h
      have far:=hz z h
      obtain ⟨⟨z1,z2⟩,ends⟩:=And.intro (mem_filter.mp (mem_filter.mp h).1) (mem_filter.mp h).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨z1,mem_filter.mpr ⟨z2,far⟩⟩,ends⟩
    · intro h
      obtain ⟨z1,z2⟩:=mem_filter.mp (mem_filter.mp h).1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨z1,(mem_filter.mp z2).1⟩,(mem_filter.mp h).2⟩
  rw [eq]
  exact F p D Q ((filter_subset ..).trans sub) (fun e he=>(mem_filter.mp he).2) s t u U v V

theorem hurwitz_clipped_ray_facts {p : ℕ} [Fact p.Prime] {T : Finset HurwitzRayLevelPair}
    {u U v V : HurwitzRayLevelPair→ℕ→ℕ} {z : HurwitzRayLevelPair} (h : z∈hurwitzClippedLevelPairs p T u U v V) :
    let e:=hurwitzOrientedIndex z
    z.1∈hurwitzForwardRayCell p e.1 ∧ z.2∈hurwitzForwardRayCell p e.2 ∧
    (u e z.1.2<z.1.1 ∧ z.1.1≤U e z.1.2) ∧ (v e z.2.2<z.2.1 ∧ z.2.1≤V e z.2.2) := by
  obtain ⟨m,c⟩:=mem_filter.mp h
  obtain ⟨a,b⟩:=mem_product.mp (mem_filter.mp m).1
  exact ⟨mem_filter.mpr ⟨a,rfl⟩,mem_filter.mpr ⟨b,rfl⟩,c⟩

end YoungWu
end

-- RadialParts
section
open Finset Real
open scoped Classical
namespace YoungWu

inductive HurwitzRadialPart where | all | low | central | high deriving DecidableEq

noncomputable def hurwitzRadialPartLower (p : ℕ) (D : ℝ) (k : HurwitzRadialPart) (a : ℕ×ℕ) : ℕ :=
  match k with
  | .all | .low => 0
  | .central => hurwitzRadialCut p a (exp (-D))
  | .high => hurwitzRadialCut p a (2*exp D)

noncomputable def hurwitzRadialPartUpper (p : ℕ) (D : ℝ) (k : HurwitzRadialPart) (a : ℕ×ℕ) : ℕ :=
  match k with
  | .all | .high => p^2
  | .low => hurwitzRadialCut p a (exp (-D))
  | .central => hurwitzRadialCut p a (2*exp D)

noncomputable def hurwitzRadialPartPairs (p : ℕ) (D : ℝ) (T : Finset HurwitzRayLevelPair) (i j : HurwitzRadialPart) :=
  hurwitzClippedLevelPairs p T (fun e _=>hurwitzRadialPartLower p D i e.1) (fun e _=>hurwitzRadialPartUpper p D i e.1)
    (fun e _=>hurwitzRadialPartLower p D j e.2) (fun e _=>hurwitzRadialPartUpper p D j e.2)

private theorem ray_limits {p : ℕ} {z : ℕ×ℕ} (m : z∈hurwitzForwardRays p) : 0<z.1 ∧ z.1≤p^2 := by
  obtain ⟨hp,kp,_,vol⟩:=hurwitz_second_ray_facts (mem_filter.mp (mem_filter.mp m).1).1
  exact ⟨hp,(Nat.le_mul_of_pos_right _ kp).trans vol⟩

private theorem cut_order (p : ℕ) {D : ℝ} (d0 : 0≤D) (a : ℕ×ℕ) :
    hurwitzRadialCut p a (exp (-D))≤hurwitzRadialCut p a (2*exp D) := by
  apply Nat.floor_mono
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (exp_le_exp.mpr (by linarith only [d0])).trans (by linarith only [exp_pos D])

theorem hurwitz_radial_parts_decompose (p : ℕ) [Fact p.Prime] {D : ℝ} (d0 : 0≤D) (T : Finset HurwitzRayLevelPair)
    (s t : Bool) (W : HurwitzSignedRay→ℂ) :
    let A:=fun i j=>hurwitzDistinctPhysicalDiscrepancy p (hurwitzRadialPartPairs p D T i j) s t W
    hurwitzDistinctPhysicalDiscrepancy p (hurwitzForwardLevelPairs p T) s t W -
      A .central .central = A .low .all + A .high .all + A .central .low + A .central .high := by
  intro A
  unfold A hurwitzDistinctPhysicalDiscrepancy hurwitzRadialPartPairs hurwitzClippedLevelPairs
  simp only [sum_filter]
  rw [←sum_sub_distrib,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl;intro z hz
  obtain ⟨l,r⟩:=mem_product.mp (mem_filter.mp hz).1
  have ⟨lpos,lcap⟩:=ray_limits l
  have ⟨rpos,rcap⟩:=ray_limits r
  let e:=hurwitzOrientedIndex z
  have le₁:=cut_order p d0 e.1;have le₂:=cut_order p d0 e.2
  simp only [hurwitzRadialPartLower,hurwitzRadialPartUpper,lpos,rpos,lcap,rcap,true_and,and_true]
  dsimp only [e] at le₁ le₂
  simp only [lt_iff_not_ge]
  by_cases l1:z.1.1≤hurwitzRadialCut p (hurwitzOrientedIndex z).1 (exp (-D))
  · simp [l1,l1.trans le₁]
  · by_cases l2:z.1.1≤hurwitzRadialCut p (hurwitzOrientedIndex z).1 (2*exp D)
    · by_cases r1:z.2.1≤hurwitzRadialCut p (hurwitzOrientedIndex z).2 (exp (-D))
      · simp [l1,l2,r1,r1.trans le₂]
      · by_cases r2:z.2.1≤hurwitzRadialCut p (hurwitzOrientedIndex z).2 (2*exp D) <;> simp [l1,l2,r1,r2]
    · simp [l1,l2]

end YoungWu
end

-- PhysicalRadialTail
section
open Finset Real
open scoped Classical
namespace YoungWu

private theorem left_far (p : ℕ) (D : ℝ) (a b : ℕ×ℕ) (h : D≤|hurwitzLevelLogArea p a|) :
    HurwitzFarLevelPair p D a b:=Or.inl (h.trans (le_add_of_nonneg_right (abs_nonneg _)))
private theorem right_far (p : ℕ) (D : ℝ) (a b : ℕ×ℕ) (h : D≤|hurwitzLevelLogArea p b|) :
    HurwitzFarLevelPair p D a b:=Or.inl (h.trans (le_add_of_nonneg_left (abs_nonneg _)))

theorem hurwitz_physical_radial_tail {J : ℝ} (jp : 0≤J) :
    ∃ C : ℝ,0≤C ∧ ∀ (p:ℕ) [Fact p.Prime] {D:ℝ},0≤D → ∀ (T:Finset HurwitzRayLevelPair),
    let S:=(hurwitzForwardRays p).image hurwitzOrientedLevel
    T⊆S×ˢS → ∀ s t : Bool,
    ‖hurwitzDistinctPhysicalDiscrepancy p (hurwitzForwardLevelPairs p T) s t (hurwitzSignedRayWeight p (p^2))-
      hurwitzDistinctPhysicalDiscrepancy p (hurwitzRadialPartPairs p D T .central .central) s t (hurwitzSignedRayWeight p (p^2))‖
      ≤ C*(exp (-D/32)*(1+log p)+(p:ℝ)^(-J)) := by
  obtain ⟨A,a0,F⟩:=hurwitz_clipped_tail_on_support jp
  refine ⟨4*A,by positivity,?_⟩
  intro p _ D dp T S sub s t
  let B:=exp (-D/32)*(1+log p)+(p:ℝ)^(-J)
  let M (i j:HurwitzRadialPart):=hurwitzDistinctPhysicalDiscrepancy p (hurwitzRadialPartPairs p D T i j) s t (hurwitzSignedRayWeight p (p^2))
  have get (i j : HurwitzRadialPart) (coverage : ∀ z∈hurwitzRadialPartPairs p D T i j,
      HurwitzFarLevelPair p D (hurwitzOrientedLevel z.1) (hurwitzOrientedLevel z.2)) : ‖M i j‖≤A*B:=
    F p D T sub s t _ _ _ _ coverage
  have l1 : ‖M .low .all‖≤A*B:=by
    apply get;intro z hz
    obtain ⟨ha,_,c,_⟩:=hurwitz_clipped_ray_facts hz
    exact left_far p D _ _ ((hurwitz_scaled_radial_low ha c.2).trans (neg_le_abs _))
  have l2 : ‖M .high .all‖≤A*B:=by
    apply get;intro z hz
    obtain ⟨ha,_,c,_⟩:=hurwitz_clipped_ray_facts hz
    exact left_far p D _ _ ((hurwitz_scaled_radial_high ha c.1).trans (le_abs_self _))
  have r1 : ‖M .central .low‖≤A*B:=by
    apply get;intro z hz
    obtain ⟨_,hb,_,c⟩:=hurwitz_clipped_ray_facts hz
    exact right_far p D _ _ ((hurwitz_scaled_radial_low hb c.2).trans (neg_le_abs _))
  have r2 : ‖M .central .high‖≤A*B:=by
    apply get;intro z hz
    obtain ⟨_,hb,_,c⟩:=hurwitz_clipped_ray_facts hz
    exact right_far p D _ _ ((hurwitz_scaled_radial_high hb c.1).trans (le_abs_self _))
  rw [hurwitz_radial_parts_decompose p dp T s t]
  change ‖M .low .all+M .high .all+M .central .low+M .central .high‖≤4*A*B
  exact (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans
    (add_le_add ((norm_add_le ..).trans (add_le_add l1 l2)) r1)) r2).trans_eq (by ring))
end YoungWu
end
