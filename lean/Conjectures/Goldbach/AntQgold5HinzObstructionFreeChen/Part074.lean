import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part073
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part005
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part040

section
namespace GoldbachDot.HinzWeightedFinalBridge
open GoldenTypeI GoldenDirectSieve HinzSwitch HinzDirectEligibleBox
  HinzVaughan HinzDivisorMoment Filter
open HinzMitsuiAngle
open scoped Classical BigOperators Topology

 

def BalancedDirectWeightedLower {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) : Prop :=
  ∃ ε X : ℝ, 0<ε ∧ 1<X ∧ ∀ (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ),
    let x := σ r ξ*σ s ξ
    let S := directComplementSifted ht hn ξ hr hs (lemma2PaperZ x)
    X≤x → σ r ξ+σ s ξ≤4*Real.sqrt x → (1+ε)*finalScale r s ξ x ≤
      (S.card:ℝ) - (∑ p∈lemma2PaperPrimes ξ x,(((S.filter (fun β=>p∣prin β)).card):ℝ))/2

theorem balanced_directGood_eventually_of_lower {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (hr1 : 1<r) (hl : BalancedDirectWeightedLower ht hn) :
    ∃ X : ℝ, 1<X ∧ ∀ (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ), X≤σ r ξ*σ s ξ → σ r ξ+σ s ξ≤4*Real.sqrt (σ r ξ*σ s ξ) →
      (directGoodComplement ht hn ξ hr hs).Nonempty := by
  obtain ⟨ε,X₀,hε,hX₀,hLower⟩ := hl
  let a : ℝ := 1/2000
  have ha : 0<a := by norm_num [a]
  have ha' : a≤1/2000 := le_rfl
  obtain ⟨C,X₁,hC,hX₁,hFinal⟩ := direct_count_from_switched_bound ht hn hr1 ha ha'
  obtain ⟨X₂,hPenalty⟩ := eventually_atTop.1
    (final_penalty_eventual (C:=C) (ε:=ε/2) hn hr1 hC.le (by positivity))
  have hA : 0<1/4-a/2 := by norm_num [a]
  obtain ⟨X₃,hScale⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop hA).eventually (eventually_ge_atTop (3/2:ℝ)))
  let X := max X₀ (max X₁ (max X₂ X₃))
  refine ⟨X,hX₀.trans_le (le_max_left _ _),?_⟩
  intro ξ hr hs hx hbal
  let x := σ r ξ*σ s ξ
  have hx₀ : X₀≤x := (le_max_left _ _).trans hx
  have hx₁ : X₁≤x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx₂ : X₂≤x := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  have hx₃ : X₃≤x := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  have hx1 : 1<x := hX₀.trans_le hx₀
  obtain ⟨u,hu,hun,huu,huI,_,_,_⟩ := exists_paperSwitchThreshold hx1 ha.le (hScale x hx₃)
  have hD := hFinal ξ hr hs hx₁ u hu hun huu huI
  have hL := hLower ξ hr hs hx₀ hbal
  have hP := hPenalty x hx₂ ξ
  have hF := mul_pos (show 0<ε/2 by positivity) (finalScale_pos hn hr1 ξ hx1)
  have hg : 0<((directGoodComplement ht hn ξ hr hs).card:ℝ) := by
    linarith only [hD,hL,hP,hF]
  exact Finset.card_pos.mp (by exact_mod_cast hg)

theorem analyticRepresentation_of_balanced_direct_lower {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (hr1 : 1<r) (hl : BalancedDirectWeightedLower ht hn) : HinzBridge.AnalyticRepresentation := by
  obtain ⟨X,hX,hGood⟩ := balanced_directGood_eventually_of_lower ht hn hr1 hl
  refine ⟨⌈X⌉₊,?_⟩
  intro ξ hξ hN
  change 0<2*ξ.re+ξ.im ∧ 0<QuadraticAlgebra.norm ξ at hξ
  have htrace : σ r ξ+σ s ξ=((2*ξ.re+ξ.im:ℤ):ℝ) := by
    push_cast
    unfold σ
    linear_combination (ξ.im:ℝ)*ht
  have hnorm : σ r ξ*σ s ξ=((QuadraticAlgebra.norm ξ:ℤ):ℝ) := (σ_norm ht hn ξ).symm
  have ht0 : 0<σ r ξ+σ s ξ := by rw [htrace]; exact_mod_cast hξ.1
  have hn0 : 0<σ r ξ*σ s ξ := by rw [hnorm]; exact_mod_cast hξ.2
  obtain ⟨hr,hs⟩ := HinzBridge.positive_trace_norm_iff.mp ⟨ht0,hn0⟩
  have hξ0 : ξ≠0 := by intro h; rw [h] at hr; simp [σ] at hr
  obtain ⟨ζ,hζ,hζr,hζs,hζR,hζS⟩ :=
    positive_balanced_ideal_generator ht hn hr1 (prin ξ) (prin_ne hξ0)
  have hζN : σ r ζ*σ s ζ=σ r ξ*σ s ξ := by
    rw [←norm_prin ht hn hζr.le hζs.le,←norm_prin ht hn hr.le hs.le]
    exact congrArg normI hζ
  have hBal : σ r ζ+σ s ζ≤4*Real.sqrt (σ r ζ*σ s ζ) := by
    rw [←norm_prin ht hn hζr.le hζs.le,show prin ζ=prin ξ from hζ]
    linarith only [hζR,hζS]
  have hx : X≤σ r ζ*σ s ζ := by
    rw [hζN,hnorm]
    exact (Nat.le_ceil X).trans (by exact_mod_cast hN)
  obtain ⟨p,q,hp,hq,hpi,hqi,hpq⟩ :=
    good_box_gives_representation ht hn ζ hζr hζs (hGood ζ hζr hζs hx hBal)
  obtain ⟨j,hj,_⟩ := positive_generators_related ht hn hr1 ⟨hζr,hζs⟩ ⟨hr,hs⟩ hζ
  let u : GZ := ↑(periodUnit^j)
  have hU : IsUnit u := (periodUnit^j).isUnit
  have hUp := period_power_pos ht hn (r:=r) (s:=s) j
  have ht_mul (z : GZ) (hz : positiveTraceNorm z) : positiveTraceNorm (z*u) := by
    have hztr : σ r z+σ s z=((2*z.re+z.im:ℤ):ℝ) := by
      push_cast
      unfold σ
      linear_combination (z.im:ℝ)*ht
    have hzn : σ r z*σ s z=((QuadraticAlgebra.norm z:ℤ):ℝ) := (σ_norm ht hn z).symm
    have htr : 0<σ r z+σ s z := by rw [hztr]; exact_mod_cast hz.1
    have hnr : 0<σ r z*σ s z := by rw [hzn]; exact_mod_cast hz.2
    have hpz := mul_pos_both ht hn (HinzBridge.positive_trace_norm_iff.mp ⟨htr,hnr⟩) hUp
    have hpT := HinzBridge.positive_trace_norm_iff.mpr hpz
    have hpTr : σ r (z*u)+σ s (z*u)=((2*(z*u).re+(z*u).im:ℤ):ℝ) := by
      push_cast
      unfold σ
      linear_combination ((z*u).im:ℝ)*ht
    have hpN : σ r (z*u)*σ s (z*u)=((QuadraticAlgebra.norm (z*u):ℤ):ℝ) :=
      (σ_norm ht hn (z*u)).symm
    exact ⟨by exact_mod_cast (hpTr ▸ hpT.1),by exact_mod_cast (hpN ▸ hpT.2)⟩
  have hEq (z : GZ) : prin (z*u)=prin z := Ideal.span_singleton_mul_right_unit hU z
  refine ⟨p*u,q*u,ht_mul p hp,ht_mul q hq,?_,?_,?_⟩
  · change (prin (p*u)).IsPrime
    rw [hEq]
    exact hpi
  · change (prin (q*u)).IsPrime ∨ ∃ a b : Id,a.IsPrime ∧ a≠⊥ ∧ b.IsPrime ∧ b≠⊥ ∧ prin (q*u)=a*b
    rw [hEq]
    exact hqi
  · rw [←add_mul,hpq]
    exact hj.symm

end GoldbachDot.HinzWeightedFinalBridge

end

section
namespace GoldbachDot.HinzUnweightCube
open Real Set MeasureTheory
open scoped Interval

noncomputable def layer (t u : ℝ):=t^(Real.log u-(1/2:ℝ))
noncomputable def limit (t v : ℝ):=Real.exp ((1/2:ℝ)+Real.log v/Real.log t)
noncomputable def bit (t v u : ℝ) : ℝ := if u≤limit t v then 1 else 0

theorem log_half {u : ℝ} (hu : 2≤u) : (1/2:ℝ)≤Real.log u := by
  have hh:=Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
  rw [Real.log_inv] at hh
  linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hu]

theorem layer_mem {t u : ℝ} (ht : t∈Icc 0 1) (hu : 2≤u) : layer t u∈Icc 0 1 :=
  ⟨Real.rpow_nonneg ht.1 _,Real.rpow_le_one ht.1 ht.2 (sub_nonneg.mpr (log_half hu))⟩

 

theorem cutoff_iff {t v u : ℝ} (ht : t∈Ioo 0 1) (hv : 0<v) (hu : 0<u) :
    v≤layer t u ↔ u≤limit t v := by
  unfold layer limit
  rw [← Real.log_le_log_iff hv (Real.rpow_pos_of_pos ht.1 _),Real.log_rpow ht.1,
    ←Real.log_le_log_iff hu (Real.exp_pos _),Real.log_exp]
  have hlog:=Real.log_neg ht.1 ht.2
  constructor
  · intro h; have h':= (le_div_iff_of_neg hlog).mpr h; linarith
  · intro h; apply (le_div_iff_of_neg hlog).mp; linarith

theorem slice_mass {t u : ℝ} (ht : t∈Ioo 0 1) (hu : 2≤u) :
    ∫ v in (0:ℝ)..1,bit t v u=layer t u := by
  let h:=layer_mem ⟨ht.1.le,ht.2.le⟩ hu
  calc
    _ = ∫ v in (0:ℝ)..1,({v:ℝ|v≤layer t u}.indicator (fun _=> (1:ℝ))) v :=
      intervalIntegral.integral_congr_Ioo_of_le zero_le_one (by
        intro v hv; change (if u≤limit t v then (1:ℝ) else 0) = (if v≤layer t u then 1 else 0)
        simp only [cutoff_iff ht hv.1 (by linarith : 0<u)])
    _ = _ := by rw [intervalIntegral.integral_indicator h,intervalIntegral.integral_const]; simp

theorem log_reciprocal {u v : ℝ} (hu : 2≤u) (hv : 2≤v) :
    (Real.log (u*v))⁻¹ = ∫ t in (0:ℝ)..1,layer t u*layer t v := by
  have hpu : 0<u := by linarith
  have hpv : 0<v := by linarith
  have hu' := log_half hu; have hv':=log_half hv
  let a:=Real.log u+Real.log v-1
  have ha : -1<a := by dsimp [a]; linarith
  have ha' : 0<a+1 := by linarith
  have hit : (∫ t in (0:ℝ)..1,layer t u*layer t v) = ∫ t in (0:ℝ)..1,t^a :=
    intervalIntegral.integral_congr_Ioo_of_le zero_le_one (by
      intro t ht; dsimp [layer,a]; rw [←Real.rpow_add ht.1]; congr 1; ring)
  rw [hit,integral_rpow (Or.inl ha),Real.one_rpow,Real.zero_rpow ha'.ne',sub_zero,one_div,Real.log_mul hpu.ne' hpv.ne']
  dsimp [a]; ring_nf

 
theorem cube_kernel {u v : ℝ} (hu : 2≤u) (hv : 2≤v) :
    (Real.log (u*v))⁻¹ = ∫ t in (0:ℝ)..1, ∫ a in (0:ℝ)..1, ∫ b in (0:ℝ)..1,
      bit t a u*bit t b v := by
  rw [log_reciprocal hu hv]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro t ht
  simp_rw [intervalIntegral.integral_const_mul,slice_mass ht hv,intervalIntegral.integral_mul_const,slice_mass ht hu]
end GoldbachDot.HinzUnweightCube

end

section
namespace GoldbachDot.HinzRectangleTransfer
open Real Set MeasureTheory HinzUnweightCube
open scoped Interval ENNReal

abbrev Plane:=ℝ×ℝ
abbrev Cube:=ℝ×(ℝ×ℝ)
noncomputable def unitM : Measure ℝ := volume.restrict (Ioc 0 1)
noncomputable instance unit_probability : IsProbabilityMeasure unitM := by
  apply isProbabilityMeasure_iff.mpr; simp [unitM,Real.volume_Ioc]
noncomputable def cubeM : Measure Cube := unitM.prod (unitM.prod unitM)
noncomputable instance cube_probability : IsProbabilityMeasure cubeM := by unfold cubeM; infer_instance

noncomputable def threshold (θ : Cube): Plane := (limit θ.1 θ.2.1,limit θ.1 θ.2.2)
noncomputable def box (p z : Plane) : ℝ := if z.1≤p.1 ∧ z.2≤p.2 then 1 else 0
noncomputable def mask (θ : Cube) (z : Plane) := box (threshold θ) z

theorem box_measurable {α : Type*} [MeasurableSpace α] {p z : α→Plane}
    (hp : Measurable p) (hz : Measurable z) : Measurable (fun a=>box (p a) (z a)) := by
  apply Measurable.ite _ measurable_const measurable_const
  exact (measurableSet_le (measurable_fst.comp hz) (measurable_fst.comp hp)).inter
    (measurableSet_le (measurable_snd.comp hz) (measurable_snd.comp hp))
theorem threshold_measurable : Measurable threshold := by unfold threshold limit; fun_prop
theorem mask_measurable {α : Type*} [MeasurableSpace α] {p : α→Cube} {z : α→Plane}
    (hp : Measurable p) (hz : Measurable z) : Measurable (fun a=>mask (p a) (z a)) :=
  box_measurable (threshold_measurable.comp hp) hz
theorem mask_integrable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {p : α→Cube} {z : α→Plane} (hp : Measurable p) (hz : Measurable z) :
    Integrable (fun a=>mask (p a) (z a)) μ :=
  (integrable_const (μ:=μ) (1:ℝ)).mono' (mask_measurable hp hz).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun a=>by unfold mask box; split <;> norm_num))

theorem box_bits (θ : Cube) (z : Plane) : mask θ z=bit θ.1 θ.2.1 z.1*bit θ.1 θ.2.2 z.2 := by
  unfold mask box threshold bit; split_ifs <;> simp_all
theorem cube_mass (z : Plane) (hx : 2≤z.1) (hy : 2≤z.2) :
    ∫ θ,mask θ z ∂cubeM=(Real.log (z.1*z.2))⁻¹ := by
  rw [cube_kernel hx hy]
  simp_rw [intervalIntegral.integral_of_le (zero_le_one : (0:ℝ)≤1)]
  rw [cubeM,integral_prod (fun θ:Cube=>mask θ z) (mask_integrable _ (p:=id) (z:=fun _=>z) measurable_id measurable_const)]
  apply integral_congr_ae; filter_upwards with t
  rw [integral_prod (fun ab:Plane=>mask (t,ab) z) (mask_integrable _ (p:=fun ab:Plane=>(t,ab)) (z:=fun _=>z) (measurable_const.prodMk measurable_id) measurable_const)]
  apply integral_congr_ae; filter_upwards with a; apply integral_congr_ae; filter_upwards with b
  exact box_bits (t,a,b) z

noncomputable def boxMass (μ : Measure Plane) (p : Plane) := ∫ z,box p z ∂μ
noncomputable def charge (μ : Measure Plane) := ∫ z,(Real.log (z.1*z.2))⁻¹ ∂μ

theorem charge_eq (μ : Measure Plane) [IsFiniteMeasure μ] (hμ : ∀ᵐ z ∂μ,2≤z.1 ∧ 2≤z.2) :
    charge μ = ∫ θ,boxMass μ (threshold θ) ∂cubeM := by
  have hF:=mask_integrable (μ.prod cubeM) (p:=Prod.snd) (z:=Prod.fst) measurable_snd measurable_fst
  change (∫ z,(Real.log (z.1*z.2))⁻¹ ∂μ) = ∫ θ,∫ z,mask θ z ∂μ ∂cubeM
  rw [←integral_integral_swap (f:=fun z θ=>mask θ z) hF]
  apply integral_congr_ae
  filter_upwards [hμ] with z hz; exact (cube_mass z hz.1 hz.2).symm

 

theorem rectangle_transfer (μ ν : Measure Plane) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ z ∂μ,2≤z.1 ∧ 2≤z.2) (hν : ∀ᵐ z ∂ν,2≤z.1 ∧ 2≤z.2)
    {D : ℝ} (hD : ∀ p,|boxMass μ p-boxMass ν p|≤D) : |charge μ-charge ν|≤D := by
  have hi (ρ : Measure Plane) [IsFiniteMeasure ρ] : Integrable (fun θ=>boxMass ρ (threshold θ)) cubeM :=
    (mask_integrable (cubeM.prod ρ) (p:=Prod.fst) (z:=Prod.snd) measurable_fst measurable_snd).integral_prod_left
  rw [charge_eq μ hμ,charge_eq ν hν,←integral_sub (hi μ) (hi ν)]
  have hb:=norm_integral_le_of_norm_le_const (μ:=cubeM) (C:=D) (f:=fun θ=>boxMass μ (threshold θ)-boxMass ν (threshold θ))
    (Filter.Eventually.of_forall (fun θ=>by simpa only [Real.norm_eq_abs] using hD (threshold θ)))
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using hb
end GoldbachDot.HinzRectangleTransfer

end

section
namespace GoldbachDot.HinzDeweightMeasures
open Real Set MeasureTheory MeasureTheory.Measure HinzRectangleTransfer
open scoped NNReal ENNReal Interval BigOperators

noncomputable def atoms {ι : Type*} (S : Finset ι) (xy : ι→Plane) (w : ι→ℝ) : Measure Plane :=
  ∑ n∈S,(w n).toNNReal • Measure.dirac (xy n)

noncomputable instance atoms_finite {ι : Type*} (S : Finset ι) (xy : ι→Plane) (w : ι→ℝ) :
    IsFiniteMeasure (atoms S xy w) := by unfold atoms; infer_instance

theorem atoms_integral {ι : Type*} (S : Finset ι) (xy : ι→Plane) (w : ι→ℝ) (hw : ∀ n∈S,0≤w n) (f : Plane→ℝ) :
    ∫ z,f z ∂atoms S xy w=∑ n∈S,w n*f (xy n) := by
  unfold atoms
  rw [integral_finsetSum_measure (fun n _=>(integrable_dirac (f:=f) (a:=xy n) (by finiteness)).smul_measure_nnreal)]
  apply Finset.sum_congr rfl; intro n hn
  rw [integral_smul_nnreal_measure,integral_dirac]; change ((w n).toNNReal:ℝ)*_ = _
  rw [Real.toNNReal_of_nonneg (hw n hn)]; rfl

theorem atoms_support {ι : Type*} (S : Finset ι) (xy : ι→Plane) (w : ι→ℝ)
    (hx : ∀ n∈S,2≤(xy n).1 ∧ 2≤(xy n).2) : ∀ᵐ z ∂atoms S xy w,2≤z.1 ∧ 2≤z.2 := by
  unfold atoms
  rw [ae_finsetSum_measure_iff]
  intro n hn; apply ae_smul_measure; apply (ae_dirac_iff (p:=fun z:Plane=>2≤z.1 ∧ 2≤z.2) _).mpr (hx n hn)
  exact (measurableSet_le measurable_const measurable_fst).inter (measurableSet_le measurable_const measurable_snd)

noncomputable def sides (W H : ℝ):Measure Plane := (volume.restrict (Ioc 2 W)).prod (volume.restrict (Ioc 2 H))
noncomputable instance sides_finite (W H : ℝ) : IsFiniteMeasure (sides W H) := by unfold sides; infer_instance

theorem sides_support (W H : ℝ) : ∀ᵐ z ∂sides W H, 2≤z.1 ∧ 2≤z.2 := by
  unfold sides
  apply (ae_prod_iff_ae_ae ((measurableSet_le measurable_const measurable_fst).inter (measurableSet_le measurable_const measurable_snd))).mpr
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc 2 W) measurableSet_Ioc] with u hu
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc 2 H) measurableSet_Ioc] with v hv
  exact ⟨hu.1.le,hv.1.le⟩

noncomputable def length (W p : ℝ):=max (min W p-2) 0

theorem side_mass (W H : ℝ) (p : Plane) : boxMass (sides W H) p=length W p.1*length H p.2 := by
  let B:=Iic p.1 ×ˢ Iic p.2
  have f : box p=B.indicator (fun _=>(1:ℝ)) := by
    funext z; by_cases hz : z∈B
    · rw [Set.indicator_of_mem hz]; exact if_pos hz
    · rw [Set.indicator_of_notMem hz]; exact if_neg hz
  unfold boxMass
  rw [f,integral_indicator (measurableSet_Iic.prod measurableSet_Iic),setIntegral_const,smul_eq_mul,mul_one]
  change ((volume.restrict (Ioc 2 W)).prod (volume.restrict (Ioc 2 H))).real (Iic p.1×ˢIic p.2)=_
  rw [measureReal_prod_prod,measureReal_restrict_apply measurableSet_Iic, measureReal_restrict_apply measurableSet_Iic,
    Set.inter_comm (Iic p.1),Set.inter_comm (Iic p.2),Set.Ioc_inter_Iic,Set.Ioc_inter_Iic,Real.volume_real_Ioc,Real.volume_real_Ioc]; rfl

 
noncomputable def paperIntegral (W H : ℝ) := ∫ u in (2:ℝ)..W,∫ v in (2:ℝ)..H,(Real.log (u*v))⁻¹

theorem side_charge {W H : ℝ} (hw : 2≤W) (hh : 2≤H) : charge (sides W H)=paperIntegral W H := by
  have hf : Integrable (fun z:Plane=>(Real.log (z.1*z.2))⁻¹) (sides W H) := by
    apply (integrable_const (μ:=sides W H) (1:ℝ)).mono' ((Real.measurable_log.comp (measurable_fst.mul measurable_snd)).inv.aestronglyMeasurable)
    filter_upwards [sides_support W H] with z hz
    have hlog : 1≤Real.log (z.1*z.2) := by
      rw [Real.log_mul (by linarith [hz.1]) (by linarith [hz.2])]
      linarith [HinzUnweightCube.log_half hz.1,HinzUnweightCube.log_half hz.2]
    change ‖(Real.log (z.1*z.2))⁻¹‖≤1
    rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hlog))]
    exact inv_le_one_of_one_le₀ hlog
  unfold charge sides paperIntegral
  rw [integral_prod _ hf,intervalIntegral.integral_of_le hw]; simp_rw [intervalIntegral.integral_of_le hh]
end GoldbachDot.HinzDeweightMeasures

end

section
namespace GoldbachDot.HinzCoreUnweight
open Real Set MeasureTheory HinzRectangleTransfer HinzDeweightMeasures HinzScalarPrimeInputs
open scoped Classical BigOperators NNReal

noncomputable def prefixMass {ι : Type*} (S : Finset ι) (xy : ι→Plane) (w : ι→ℝ) (p : Plane) :=
  ∑ n∈S,w n*box p (xy n)
noncomputable def core {ι : Type*} (S : Finset ι) (xy : ι→Plane) := S.filter fun n=>2<(xy n).1 ∧ 2<(xy n).2
def delta (f : Plane→ℝ) (p : Plane) := f p-f (2,p.2)-f (p.1,2)+f (2,2)

theorem core_prefix {ι : Type*} (S : Finset ι) (xy : ι→Plane) (w : ι→ℝ) (p : Plane)
    (hp : 2≤p.1 ∧ 2≤p.2) :
    prefixMass (core S xy) xy w p=delta (prefixMass S xy w) p := by
  unfold prefixMass core delta
  rw [Finset.sum_filter,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro n _
  unfold box
  by_cases ha : (xy n).1≤2 <;> by_cases hb : (xy n).2≤2 <;>
    by_cases hc : (xy n).1≤p.1 <;> by_cases hd : (xy n).2≤p.2 <;>
    simp [ha,hb,hc,hd,lt_iff_not_ge] <;> first | exact (hc (ha.trans hp.1)).elim | exact (hd (hb.trans hp.2)).elim | ring

theorem delta_area {W H : ℝ} (hw : 2≤W) (hh : 2≤H) (p : Plane) (hp : 2≤p.1 ∧ 2≤p.2) :
    delta (clippedArea W H) p=length W p.1*length H p.2 := by
  have ha : 2≤min W p.1:=le_min hw hp.1; have hb : 2≤min H p.2:=le_min hh hp.2
  unfold delta clippedArea length
  simp only [min_eq_right hw,min_eq_right hh,max_eq_right (by linarith : (0:ℝ)≤2),
    max_eq_right (by linarith : 0≤min W p.1),max_eq_right (by linarith : 0≤min H p.2),
    max_eq_left (by linarith : 0≤min W p.1-2),max_eq_left (by linarith : 0≤min H p.2-2)]
  ring

theorem delta_bound {f g : Plane→ℝ} {c D : ℝ} (h : ∀p,|f p-c*g p|≤D) (p : Plane) :
    |delta f p-c*delta g p|≤4*D := by
  obtain ⟨h1,h2⟩:=abs_le.mp (h p); obtain ⟨h3,h4⟩:=abs_le.mp (h (2,p.2))
  obtain ⟨h5,h6⟩:=abs_le.mp (h (p.1,2)); obtain ⟨h7,h8⟩:=abs_le.mp (h (2,2))
  unfold delta; apply abs_le.mpr; constructor <;> linarith

 


theorem unweight_core {ι : Type*} {W H c D : ℝ} (hw : 2≤W) (hh : 2≤H) (hc : 0≤c)
    (S : Finset ι) (xy : ι→Plane) (w : ι→ℝ)
    (hweight : ∀ n∈core S xy,w n=Real.log ((xy n).1*(xy n).2))
    (hprefix : ∀p,|prefixMass S xy w p-c*clippedArea W H p|≤D) :
    |((core S xy).card:ℝ)-c*paperIntegral W H|≤4*D := by
  let T:=core S xy
  let μ:=atoms T xy w
  let ν:=c.toNNReal • sides W H
  letI : IsFiniteMeasure μ := atoms_finite T xy w
  letI : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
  have hxy (n) (hn : n∈T) : 2<(xy n).1 ∧ 2<(xy n).2 := (Finset.mem_filter.mp hn).2
  have hwpos (n) (hn : n∈T) : 0<w n := by
    rw [hweight n hn]; apply Real.log_pos
    have hx:=hxy n hn
    nlinarith [mul_pos (by linarith : 0<(xy n).1-2) (by linarith : 0<(xy n).2)]
  have hμ : ∀ᵐ z ∂μ,2≤z.1 ∧ 2≤z.2 := atoms_support T xy w (fun n hn=>⟨(hxy n hn).1.le,(hxy n hn).2.le⟩)
  have hν : ∀ᵐ z ∂ν,2≤z.1 ∧ 2≤z.2 := Measure.ae_smul_measure (sides_support W H) _
  have mμ (p) : boxMass μ p=prefixMass T xy w p := atoms_integral T xy w (fun n hn=>(hwpos n hn).le) _
  have mν (p) : boxMass ν p=c*(length W p.1*length H p.2) := by
    change (∫ z,box p z ∂c.toNNReal • sides W H)=_
    rw [integral_smul_nnreal_measure]
    change ((c.toNNReal:ℝ)*boxMass (sides W H) p)=_
    rw [Real.coe_toNNReal _ hc,side_mass]
  have cu : charge μ=(T.card:ℝ) := by
    rw [charge,atoms_integral T xy w (fun n hn=>(hwpos n hn).le)]
    calc
      _ = ∑ _n∈T,(1:ℝ) := Finset.sum_congr rfl (fun n hn=>by rw [←hweight n hn]; exact mul_inv_cancel₀ (hwpos n hn).ne')
      _ = _ := by simp
  have cv : charge ν=c*paperIntegral W H := by
    change (∫ z,(Real.log (z.1*z.2))⁻¹ ∂c.toNNReal • sides W H)=_
    rw [integral_smul_nnreal_measure]; change ((c.toNNReal:ℝ)*charge (sides W H))=_
    rw [Real.coe_toNNReal _ hc,side_charge hw hh]
  have hbound (p : Plane) : |boxMass μ p-boxMass ν p|≤4*D := by
    rw [mμ,mν]
    by_cases hp : 2≤p.1 ∧ 2≤p.2
    · rw [←delta_area hw hh p hp,core_prefix S xy w p hp]; exact delta_bound hprefix p
    · have h0 : prefixMass T xy w p=0 := Finset.sum_eq_zero (fun n hn=>by
        have hnot : ¬((xy n).1≤p.1 ∧ (xy n).2≤p.2) := fun h=>hp ⟨(hxy n hn).1.le.trans h.1,(hxy n hn).2.le.trans h.2⟩
        simp [box,hnot])
      have hx : length W p.1*length H p.2=0 := by
        rcases not_and_or.mp hp with ha|hb
        · have hh' : min W p.1-2≤0:=by linarith [min_le_right W p.1,lt_of_not_ge ha]
          simp [length,max_eq_right hh']
        · have hh' : min H p.2-2≤0:=by linarith [min_le_right H p.2,lt_of_not_ge hb]
          simp [length,max_eq_right hh']
      rw [h0,hx,mul_zero,sub_zero,abs_zero]
      linarith [(abs_nonneg _).trans (hprefix p)]
  simpa only [cu,cv] using rectangle_transfer μ ν hμ hν hbound
end GoldbachDot.HinzCoreUnweight

end
