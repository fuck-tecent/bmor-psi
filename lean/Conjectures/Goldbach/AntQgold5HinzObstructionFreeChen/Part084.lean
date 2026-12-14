import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part016
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part026
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part018
import Mathlib.Analysis.Normed.Group.Tannery
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part017

section
namespace GoldbachDot.HinzMitsuiMertens
open HinzGoldenSlope HinzGoldenEuler HinzVaughan HinzDivisorMoment HinzMertensSecond
open HinzMitsuiPrincipalDeletion HinzMitsuiNormGrouping
open scoped NumberField Classical BigOperators Topology
open Filter Set
noncomputable section
set_option maxHeartbeats 1300000 in
local instance : Fact (¬IsSquare (QuadraticAlgebra.discr (1:ℚ) 1)) :=
  ⟨fun h => HinzBridge.discr_not_square (Rat.isSquare_intCast_iff.mp (by convert h using 1; norm_num
    [QuadraticAlgebra.discr_def]))⟩
set_option maxHeartbeats 1300000 in
local instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

set_option maxHeartbeats 1300000 in
abbrev PrimeIndex := HinzGoldenSlope.PS

set_option maxHeartbeats 1300000 in
theorem height_norm (p : PrimeIndex) : normI (fromHeight p)=N p := by
  rw [normI_eq_absNorm]
  change (Ideal.absNorm (toGoldenIdeals p.asIdeal):ℝ)=_
  rw [transport_absNorm]
  rfl

set_option maxHeartbeats 1300000 in
theorem fromHeight_exists {q : Ideal GI} (hq : Prime q) : ∃ p : PrimeIndex, fromHeight p=q := by
  let A := toGoldenIdeals.symm q
  have hA : A≠⊥ := by
    intro h
    have h' := congrArg toGoldenIdeals h
    rw [show toGoldenIdeals A=q from toGoldenIdeals.apply_symm_apply q,show
      toGoldenIdeals (⊥ : Ideal (𝓞 K))=⊥ from Ideal.map_bot] at h'
    exact hq.ne_zero h'
  letI : q.IsPrime := Ideal.isPrime_of_prime hq
  have hp : A.IsPrime := Ideal.map_isPrime_of_equiv ringTransport
  exact ⟨⟨A,hp,hA⟩,toGoldenIdeals.apply_symm_apply q⟩

 

set_option maxHeartbeats 1300000 in
def primeCut (x : ℝ) : Finset PrimeIndex :=
  ((bounded x).filter Prime).preimage fromHeight fromHeight.injective.injOn

set_option maxHeartbeats 1300000 in
theorem mem_primeCut {x : ℝ} (hx : 0≤x) (p : PrimeIndex) :
    p∈primeCut x ↔ N p≤x := by
  rw [primeCut,Finset.mem_preimage,Finset.mem_filter,mem_bounded hx,height_norm]
  have hp := fromHeight_prime p
  have hn : fromHeight p≠⊥ := hp.ne_zero
  simp [hp,hn]

set_option maxHeartbeats 1300000 in
theorem primeCut_eventual (p : PrimeIndex) : ∀ᶠ x in atTop, p∈primeCut x := by
  filter_upwards [eventually_ge_atTop (N p)] with x hx
  exact (mem_primeCut (by linarith [N_ge_two p]) p).2 hx

set_option maxHeartbeats 1300000 in
theorem primeCut_map (x : ℝ) :
    (primeCut x).map fromHeight = (bounded x).filter Prime := by
  ext q
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp h
    exact Finset.mem_preimage.mp hp
  · intro h
    obtain ⟨p,hp⟩ := fromHeight_exists (Finset.mem_filter.mp h).2
    exact Finset.mem_map.mpr ⟨p,Finset.mem_preimage.mpr (hp.symm ▸ h),hp⟩

set_option maxHeartbeats 1300000 in
theorem primeReciprocal_eq_primeCut (x : ℝ) :
    primeReciprocal x=∑ p∈primeCut x,(N p)⁻¹ := by
  rw [primeReciprocal,←primeCut_map,Finset.sum_map]
  simp only [height_norm]

set_option maxHeartbeats 1300000 in
theorem primeReciprocal_tsum {x : ℝ} (hx : 0≤x) :
    primeReciprocal x=∑' p : PrimeIndex, if N p≤x then (N p)⁻¹ else 0 := by
  rw [primeReciprocal_eq_primeCut]
  rw [tsum_eq_sum (s:=primeCut x) (fun p hp=>if_neg (fun hh=>hp ((mem_primeCut hx p).2 hh)))]
  exact Finset.sum_congr rfl (fun p hp=>(if_pos ((mem_primeCut hx p).1 hp)).symm)

set_option maxHeartbeats 1300000 in
instance primeIndex_countable : Countable PrimeIndex := by
  let h : PrimeIndex→Σ n : ℕ, {p : PrimeIndex // p∈primeCut n} :=
    fun p=>⟨⌈N p⌉₊,p,(mem_primeCut (Nat.cast_nonneg _) p).2 (Nat.le_ceil _)⟩
  letI (n : ℕ) : Fintype {p : PrimeIndex // p∈primeCut n} := Finset.fintypeCoeSort _
  apply Function.Injective.countable (f:=h)
  intro a b h'
  have e := congrArg (fun v : Σ n : ℕ,{p : PrimeIndex // p∈primeCut n}=>v.2.1) h'
  exact e

 
set_option maxHeartbeats 1300000 in
def mertensProduct (x : ℝ) : ℝ :=
  ∏ q∈(bounded x).filter Prime, (1-(normI q)⁻¹)

set_option maxHeartbeats 1300000 in
theorem mertensProduct_eq_primeCut (x : ℝ) :
    mertensProduct x=∏ p∈primeCut x,(1-(N p)⁻¹) := by
  rw [mertensProduct,←primeCut_map,Finset.prod_map]
  simp only [height_norm]

end
end GoldbachDot.HinzMitsuiMertens

end

section
namespace GoldbachDot.HinzMitsuiMertens
open Real Set Filter MeasureTheory
open HinzMertensSecond
open scoped Topology

 

set_option maxHeartbeats 1200000 in
theorem reciprocal_mertens_constant_exists {r s : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    ∃ C : ℝ, Tendsto (fun x=>primeReciprocal x-Real.log (Real.log x)) atTop (𝓝 C) := by
  let F := fun x : ℝ=>primeReciprocal x-Real.log (Real.log x)
  let K := mertensC r s
  have hK : 0≤K := mertensC_nonneg ht hr
  refine cauchy_map_iff_exists_tendsto.mp (Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩)
  intro ε hε
  let R := Real.exp (1+2*K/ε)
  have hR : 1<R := by
    apply Real.one_lt_exp_iff.mpr
    positivity
  let A := F '' Ici R
  have hA : A∈Filter.map F atTop := by
    change F ⁻¹' A ∈ atTop
    exact (eventually_ge_atTop R).mono (fun x hx=>⟨x,hx,rfl⟩)
  refine ⟨A,hA,?_⟩
  have hdist (x y : ℝ) (hx : R≤x) (hy : R≤y) (hyx : y≤x) :
      dist (F x) (F y)<ε := by
    have hY : 1<y := hR.trans_le hy
    have hlog : 1+2*K/ε≤Real.log y := by
      have hh := Real.log_le_log (zero_lt_one.trans hR) hy
      rwa [show Real.log R=1+2*K/ε from Real.log_exp _] at hh
    have hi := reciprocal_interval_mertens ht hn hr hY hyx
    have hb : 2*K/Real.log y<ε := by
      apply (div_lt_iff₀ (Real.log_pos hY)).mpr
      have hp := mul_le_mul_of_nonneg_right hlog hε.le
      have he : (2*K/ε)*ε=2*K := div_mul_cancel₀ _ hε.ne'
      rw [add_mul,he] at hp
      linarith
    rw [Real.dist_eq,show F x-F y=(primeReciprocal x-primeReciprocal y)-
      (Real.log (Real.log x)-Real.log (Real.log y)) by unfold F; ring]
    exact hi.trans_lt hb
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  rcases le_total v u with hvu | huv
  · exact hdist u v hu hv hvu
  · rw [dist_comm]
    exact hdist v u hv hu huv

set_option maxHeartbeats 1200000 in
theorem abel_kernel_mass {u : ℝ} (hu : 0<u) :
    (∫ x in Ioi (1:ℝ), x^(-(1+u)))=1/u := by
  rw [integral_Ioi_rpow_of_lt (by linarith : -(1+u)< -1) zero_lt_one,Real.one_rpow,
    show -(1+u)+1= -u by ring,div_neg,neg_div,neg_neg]

 



set_option maxHeartbeats 1200000 in
theorem abel_error_tends_zero {g : ℝ→ℝ} (hg : Measurable g)
    (hf : Tendsto g atTop (𝓝 0))
    (hI : IntegrableOn (fun x=>g x*x^(-(2:ℝ))) (Ioi (1:ℝ))) :
    Tendsto (fun u : ℝ=>u*∫ x in Ioi (1:ℝ),g x*x^(-(1+u))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hf) (ε/2) (by positivity))
  let H := max R 2
  have hH1 : 1≤H := (by norm_num : (1:ℝ)≤2).trans (le_max_right _ _)
  have hH : 0<H := zero_lt_one.trans_le hH1
  let f (x : ℝ) := |g x| *x^(-(2:ℝ))
  let D := H^2*(∫ x in Ioi (1:ℝ),f x)
  have hfI : IntegrableOn f (Ioi (1:ℝ)) := by
    apply Integrable.congr hI.abs
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro x hx
    dsimp [f]
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans hx).le _)]
  have hD : 0≤D := by
    unfold D
    refine mul_nonneg (sq_nonneg _) (integral_nonneg_of_ae ?_)
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro x hx
    exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (zero_lt_one.trans hx).le _)
  have huEv : ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ), 0<u := self_mem_nhdsWithin
  have hδ : 0<ε/(2*(D+1)) := div_pos hε (by positivity)
  have huSmall : ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ), u<ε/(2*(D+1)) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)
  filter_upwards [huEv,huSmall] with u hu hu'
  let w (x : ℝ) := x^(-(1+u))
  let G (x : ℝ) := H^2*f x+(ε/2)*w x
  have hW : IntegrableOn w (Ioi (1:ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith : -(1+u)< -1) zero_lt_one
  have hG : IntegrableOn G (Ioi (1:ℝ)) := (hfI.const_mul _).add (hW.const_mul _)
  have hdom (x : ℝ) (hx : x∈Ioi (1:ℝ)) : ‖g x*w x‖≤G x := by
    have hx0 : 0<x := zero_lt_one.trans hx
    have hw : 0≤w x := Real.rpow_nonneg hx0.le _
    have hf₀ : 0≤f x := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hx0.le _)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hw]
    by_cases hxH : x≤H
    · have hW1 : w x≤1 := Real.rpow_le_one_of_one_le_of_nonpos hx.le (by linarith)
      have hHW : 1≤H^2*x^(-(2:ℝ)) := by
        rw [Real.rpow_neg hx0.le,show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast,←div_eq_mul_inv]
        exact (one_le_div (by positivity)).mpr (pow_le_pow_left₀ hx0.le hxH _)
      calc
        _ ≤ |g x| := mul_le_of_le_one_right (abs_nonneg _) hW1
        _ ≤ H^2*f x := by
          have hh := le_mul_of_one_le_right (abs_nonneg (g x)) hHW
          convert hh using 1 <;> unfold f <;> ring
        _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (by positivity) hw)
    · have hxR : R≤x := (le_max_left _ _).trans (le_of_lt (lt_of_not_ge hxH))
      have hh := hR x hxR
      rw [Real.dist_eq,sub_zero] at hh
      exact (mul_le_mul_of_nonneg_right hh.le hw).trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) hf₀))
  have hGI : (∫ x in Ioi (1:ℝ),G x)=D+(ε/2)/u := by
    unfold G D
    rw [integral_add (hfI.const_mul _) (hW.const_mul _),integral_const_mul,integral_const_mul]
    change _=_+ ε/2/u
    rw [show (∫ x in Ioi (1:ℝ),w x)=1/u from abel_kernel_mass hu]
    ring
  have hbound := norm_integral_le_of_norm_le hG (ae_restrict_of_forall_mem measurableSet_Ioi hdom)
  rw [hGI] at hbound
  have hE : u*D<ε/2 := by
    have hh := (lt_div_iff₀ (by positivity : 0<2*(D+1))).mp hu'
    nlinarith
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos hu]
  have hh := mul_le_mul_of_nonneg_left hbound hu.le
  rw [Real.norm_eq_abs] at hh
  have hc : u*(D+ε/2/u)=u*D+ε/2 := by field_simp [hu.ne']
  rw [hc] at hh
  linarith

set_option maxHeartbeats 1200000 in
theorem abel_loglog_gamma {u : ℝ} (hu : 0<u) :
    u*(∫ x in Ioi (1:ℝ),Real.log (Real.log x)*x^(-(1+u)))+Real.log u =
      -Real.eulerMascheroniConstant := by
  have h := Real.eulerMascheroniConstant_eq_neg_integral_log_log (s:=1+u) (by linarith)
  rw [add_sub_cancel_left] at h
  linarith

end GoldbachDot.HinzMitsuiMertens

end

section
namespace GoldbachDot.HinzMitsuiMertens
open Filter Set MeasureTheory HinzGoldenSlope HinzMertensSecond
open scoped Topology BigOperators Classical
noncomputable section

set_option maxHeartbeats 1400000 in
private def primeKernel (u : ℝ) (p : PrimeIndex) (x : ℝ) : ℝ :=
  (Ici (N p)).indicator (fun x=>(N p)⁻¹*x^(-(1+u))) x

set_option maxHeartbeats 1400000 in
private theorem primeKernel_nonneg (u : ℝ) (p : PrimeIndex) (x : ℝ) :
    0≤primeKernel u p x := by
  by_cases hx : x∈Ici (N p)
  · rw [primeKernel,indicator_of_mem hx]
    have he : N p≤x := hx
    have hn := N_ge_two p
    exact mul_nonneg (inv_nonneg.mpr (by linarith)) (Real.rpow_nonneg (by linarith) _)
  · simp [primeKernel,hx]

set_option maxHeartbeats 1400000 in
private theorem primeKernel_restrict (p : PrimeIndex) :
    (volume.restrict (Ioi (1:ℝ))).restrict (Ici (N p)) = volume.restrict (Ici (N p)) := by
  apply Measure.restrict_restrict_of_subset
  intro x hx
  change 1<x
  exact (show 1<N p by linarith [N_ge_two p]).trans_le hx

set_option maxHeartbeats 1400000 in
private theorem primeKernel_integrable {u : ℝ} (hu : 0<u) (p : PrimeIndex) :
    IntegrableOn (primeKernel u p) (Ioi (1:ℝ)) := by
  unfold primeKernel IntegrableOn
  rw [integrable_indicator_iff measurableSet_Ici,IntegrableOn,primeKernel_restrict]
  change IntegrableOn (fun x=>(N p)⁻¹*x^(-(1+u))) (Ici (N p))
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact (integrableOn_Ioi_rpow_of_lt (by linarith : -(1+u)< -1)
    (by linarith [N_ge_two p] : 0<N p)).const_mul _

set_option maxHeartbeats 1400000 in
private theorem integral_primeKernel {u : ℝ} (hu : 0<u) (p : PrimeIndex) :
    (∫ x in Ioi (1:ℝ),primeKernel u p x)=((N p)^(-(1+u)))/u := by
  have hN : 0<N p := by linarith [N_ge_two p]
  unfold primeKernel
  rw [integral_indicator measurableSet_Ici,primeKernel_restrict,
    integral_const_mul,integral_Ici_eq_integral_Ioi,
    integral_Ioi_rpow_of_lt (by linarith : -(1+u)< -1) hN,
    show -(1+u)+1= -u by ring,div_neg,neg_div,neg_neg,
    ←mul_div_assoc,←Real.rpow_neg_one,←Real.rpow_add hN]
  congr 2
  ring

set_option maxHeartbeats 1400000 in
private theorem primeKernel_tsum {u x : ℝ} (hx : 0≤x) :
    (∑' p : PrimeIndex, primeKernel u p x)=primeReciprocal x*x^(-(1+u)) := by
  rw [primeReciprocal_tsum hx,←tsum_mul_right]
  refine tsum_congr (fun p=>?_ )
  by_cases hp : N p≤x
  · rw [primeKernel,indicator_of_mem (show x∈Ici (N p) from hp),ite_eq_left hp]
  · rw [primeKernel,indicator_of_notMem (show x∉Ici (N p) from hp),ite_eq_right hp,zero_mul]

 
set_option maxHeartbeats 1400000 in
theorem primeReciprocal_integral {r s u : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (hu : 0<u) :
    (∑' p : PrimeIndex, (N p)^(-(1+u))) =
      u*(∫ x in Ioi (1:ℝ),primeReciprocal x*x^(-(1+u))) := by
  have hterm (p : PrimeIndex) :
      (∫ x in Ioi (1:ℝ),‖primeKernel u p x‖)=((N p)^(-(1+u)))/u := by
    rw [←integral_primeKernel hu]
    exact setIntegral_congr_fun measurableSet_Ioi (fun x _=>Real.norm_of_nonneg (primeKernel_nonneg _ _ _))
  have hsum : Summable (fun p : PrimeIndex=>∫ x in Ioi (1:ℝ),‖primeKernel u p x‖) := by
    simp_rw [hterm]
    exact (N_summable ht hn hr (1+u) (by linarith)).div_const _
  have hmain := integral_tsum_of_summable_integral_norm
    (fun p : PrimeIndex=>primeKernel_integrable hu p) hsum
  have hleft : (∑' p : PrimeIndex,∫ x in Ioi (1:ℝ),primeKernel u p x) =
       (∑' p : PrimeIndex,(N p)^(-(1+u)))/u := by
    simp_rw [integral_primeKernel hu,div_eq_mul_inv]
    rw [tsum_mul_right]
  have hright : (∫ x in Ioi (1:ℝ),∑' p : PrimeIndex,primeKernel u p x)=
      ∫ x in Ioi (1:ℝ),primeReciprocal x*x^(-(1+u)) :=
    setIntegral_congr_fun measurableSet_Ioi (fun x hx=>primeKernel_tsum (zero_le_one.trans hx.le))
  rw [hleft,hright] at hmain
  rw [←hmain]
  field_simp

set_option maxHeartbeats 1400000 in
theorem primeReciprocal_measurable : Measurable primeReciprocal := by
  have hF (p : PrimeIndex) : Measurable ((Ici (N p)).indicator (fun _ : ℝ=>(N p)⁻¹)) :=
    measurable_const.indicator measurableSet_Ici
  have hT : Measurable (fun x : ℝ=>∑' p : PrimeIndex,(Ici (N p)).indicator (fun _ : ℝ=>(N p)⁻¹) x) :=
    Measurable.tsum hF
  have h := hT.indicator (measurableSet_Ici (a:=(0:ℝ)))
  convert h using 1
  funext x
  symm
  by_cases hx : 0≤x
  · rw [indicator_of_mem (show x∈Ici (0:ℝ) from hx),primeReciprocal_tsum hx]
    apply tsum_congr
    intro p
    by_cases hp : N p≤x <;> simp [hp]
  · rw [indicator_of_notMem (show x∉Ici (0:ℝ) from hx),primeReciprocal_eq_primeCut]
    have h' : primeCut x=primeCut 0 := by
      ext p
      simp only [primeCut,Finset.mem_preimage,Finset.mem_filter,HinzDivisorMoment.bounded,
        Set.Finite.mem_toFinset,Set.mem_setOf_eq,Nat.floor_of_nonpos (le_of_not_ge hx),Nat.floor_zero]
    rw [h']
    have he : primeCut 0=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun p hp=>by
      have hh := (mem_primeCut le_rfl p).1 hp
      linarith [N_ge_two p])
    simp [he]

set_option maxHeartbeats 1400000 in
theorem primeReciprocal_integrable {r s u : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (hu : 0<u) :
    IntegrableOn (fun x=>primeReciprocal x*x^(-(1+u))) (Ioi (1:ℝ)) := by
  let D := ∑' p : PrimeIndex,(N p)^(-(1+u/2))
  have hD0 : 0≤D := tsum_nonneg (fun p=>Real.rpow_nonneg (by linarith [N_ge_two p]) _)
  have hDS := N_summable ht hn hr (1+u/2) (by linarith)
  have hIntegrable : IntegrableOn (fun x : ℝ=> D*x^(-(1+u/2))) (Ioi (1:ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(1+u/2)< -1) zero_lt_one).const_mul _
  have hm : Measurable (fun x : ℝ=>x^(-(1+u))) := by fun_prop
  apply hIntegrable.mono'
    (primeReciprocal_measurable.mul hm).aestronglyMeasurable
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro x hx
  have hx0 : 0<x := zero_lt_one.trans hx
  have hS0 : 0≤primeReciprocal x := by
    rw [primeReciprocal_eq_primeCut]
    exact Finset.sum_nonneg (fun p _=>inv_nonneg.mpr (by linarith [N_ge_two p]))
  have hB : primeReciprocal x≤D*x^(u/2) := by
    rw [primeReciprocal_eq_primeCut]
    calc
      _ ≤ ∑ p∈primeCut x,(N p)^(-(1+u/2))*x^(u/2) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp0 : 0<N p := by linarith [N_ge_two p]
        have hpx := (mem_primeCut hx0.le p).1 hp
        rw [←Real.rpow_neg_one,show (-1:ℝ)= -(1+u/2)+u/2 by ring,Real.rpow_add hp0]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp0.le hpx (by positivity))
          (Real.rpow_nonneg hp0.le _)
      _ = (∑ p∈primeCut x,(N p)^(-(1+u/2)))*x^(u/2) := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (hDS.sum_le_tsum _ (fun p _=>Real.rpow_nonneg (by linarith [N_ge_two p]) _))
        (Real.rpow_nonneg hx0.le _)
  change ‖primeReciprocal x*x^(-(1+u))‖ ≤ D*x^(-(1+u/2))
  rw [Real.norm_of_nonneg (mul_nonneg hS0 (Real.rpow_nonneg hx0.le _))]
  calc
    _ ≤ (D*x^(u/2))*x^(-(1+u)) := mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hx0.le _)
    _ = _ := by rw [mul_assoc,←Real.rpow_add hx0]; congr 2; ring

end
end GoldbachDot.HinzMitsuiMertens

end

section
namespace GoldbachDot.HinzMitsuiMertens
open Filter Set HinzGoldenSlope
open scoped Topology BigOperators Classical
noncomputable section

 
set_option maxHeartbeats 1000000 in
def logR (v : ℝ) : ℝ := -Real.log (1-v)-v

set_option maxHeartbeats 1000000 in
theorem logR_bounds {v : ℝ} (h0 : 0≤v) (h1 : v≤1/2) :
    0≤logR v ∧ logR v≤2*v^2 := by
  have hp : 0<1-v := by linarith
  constructor
  · have h := Real.log_le_sub_one_of_pos hp
    dsimp [logR]
    linarith
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at h
    have h' : (1-v)⁻¹-1-v=v^2/(1-v) := by field_simp; ring
    calc
      logR v ≤ (1-v)⁻¹-1-v := sub_le_sub_right h _
      _ = v^2/(1-v) := h'
      _ ≤ 2*v^2 := (div_le_iff₀ hp).mpr (by nlinarith [mul_nonneg (sq_nonneg v) (show 0≤1-2*v by linarith)])

set_option maxHeartbeats 1000000 in
theorem logR_continuousAt {v : ℝ} (hv : v<1) : ContinuousAt logR v :=
  (((Real.continuousAt_log (sub_ne_zero.mpr hv.ne')).comp (continuousAt_const.sub continuousAt_id)).neg).sub continuousAt_id

set_option maxHeartbeats 1000000 in
theorem N_inv_small (p : PS) : 0≤(N p)⁻¹ ∧ (N p)⁻¹≤1/2 := by
  have hp := N_ge_two p
  exact ⟨inv_nonneg.mpr (by linarith),by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hp⟩

set_option maxHeartbeats 1000000 in
theorem logR_power_bound (p : PS) {u : ℝ} (hu : 0≤u) :
    ‖logR ((N p)^(-(1+u)))‖≤2*(N p)^(-(2:ℝ)) := by
  have hp : 0<N p := by linarith [N_ge_two p]
  have hN : 1≤N p := by linarith [N_ge_two p]
  have hv := Real.rpow_nonneg hp.le (-(1+u))
  have hle : (N p)^(-(1+u)) ≤ (N p)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hb := logR_bounds hv (hle.trans (N_inv_small p).2)
  rw [Real.norm_eq_abs,abs_of_nonneg hb.1]
  refine hb.2.trans ?_
  have hsq := pow_le_pow_left₀ hv hle 2
  have he : (N p)⁻¹^2 = (N p)^(-(2:ℝ)) := by
    rw [←Real.rpow_neg_one, ←Real.rpow_mul_natCast hp.le]
    norm_num
  rw [he] at hsq
  exact mul_le_mul_of_nonneg_left hsq (by norm_num)

set_option maxHeartbeats 1000000 in
theorem logR_majorant_summable {r s : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    Summable (fun p : PS => 2*(N p)^(-(2:ℝ))) :=
  (N_summable ht hn hr 2 (by norm_num)).mul_left 2

set_option maxHeartbeats 1000000 in
theorem logR_summable {r s u : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (hu : 0≤u) :
    Summable (fun p : PS => logR ((N p)^(-(1+u)))) := by
  exact (Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun p=>logR_power_bound p hu)
    (logR_majorant_summable ht hn hr)).of_norm

set_option maxHeartbeats 1000000 in
theorem logR_adjusted_power_limit {r s : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    Tendsto (fun u : ℝ => ∑' p : PS, logR ((N p)^(-(1+u)))) (𝓝[>] (0:ℝ))
      (𝓝 (∑' p : PS, logR ((N p)⁻¹))) := by
  apply tendsto_tsum_of_dominated_convergence (logR_majorant_summable ht hn hr)
  · intro p
    have hp : 0<N p := by linarith [N_ge_two p]
    have hc : Continuous (fun u : ℝ=>(N p)^(-(1+u))) :=
      (Real.continuous_const_rpow hp.ne').comp (by fun_prop)
    have he : (N p)^(-(1+(0:ℝ)))=(N p)⁻¹ := by simp [Real.rpow_neg_one]
    apply (logR_continuousAt ((N_inv_small p).2.trans_lt (by norm_num))).tendsto.comp
    rw [←he]
    exact hc.continuousAt.continuousWithinAt
  · filter_upwards [show ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ),0<u from self_mem_nhdsWithin]
    exact fun u hu p=>logR_power_bound p hu.le

set_option maxHeartbeats 1000000 in
theorem logR_truncated_limit {r s : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (cut : ℝ→Finset PS)
    (hcut : ∀ p : PS, ∀ᶠ x in atTop, p∈cut x) :
    Tendsto (fun x : ℝ=>∑ p∈cut x,logR ((N p)⁻¹)) atTop
      (𝓝 (∑' p : PS,logR ((N p)⁻¹))) := by
  have hsum : Summable (fun p : PS=>logR ((N p)⁻¹)) := by simpa [Real.rpow_neg_one] using logR_summable ht hn hr (u:=0) le_rfl
  apply hsum.hasSum.comp
  apply tendsto_atTop.2
  intro a
  refine (a.eventually_all).2 (fun p _=>hcut p) |>.mono ?_
  intro x hx
  exact hx

end
end GoldbachDot.HinzMitsuiMertens

end

section
namespace GoldbachDot.HinzMitsuiMertens
open Filter Set MeasureTheory HinzGoldenSlope HinzMertensSecond
open HinzEulerDerivative HinzGoldenEuler HinzGoldenEulerBoundary
open HinzPrincipalPole HinzMitsuiUnweightedSector HinzMitsuiModes
open scoped Topology BigOperators Classical
noncomputable section

 
set_option maxHeartbeats 1800000 in
theorem principal_logEuler_split {r s u : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (hu : 0<u) :
    Real.log ‖angularL ht hn hr 0 ((1+u:ℝ):ℂ)‖ =
      (∑' p : PrimeIndex,(N p)^(-(1+u))) +
      (∑' p : PrimeIndex,logR ((N p)^(-(1+u)))) := by
  let v (p : PrimeIndex) := (N p)^(-(1+u))
  have hV (p : PrimeIndex) : 0≤v p ∧ v p≤1/2 := by
    have hp : 0<N p := by linarith [N_ge_two p]
    refine ⟨Real.rpow_nonneg hp.le _,?_⟩
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith [N_ge_two p])
      (show -(1+u)≤ -1 by linarith)).trans (by rw [Real.rpow_neg_one]; exact (N_inv_small p).2)
  have he (p : PrimeIndex) : localLog (N p) (W ht hn hr 0 p) ((1+u:ℝ):ℂ) =
      ((v p+logR (v p):ℝ):ℂ) := by
    have hP : localPower (N p) (W ht hn hr 0 p) ((1+u:ℝ):ℂ) = (v p:ℂ) := by
      rw [show W ht hn hr 0 p=1 from mode_zero ht hn hr (hj p),localPower,one_mul]
      have hn0 : 0<N p := by linarith [N_ge_two p]
      rw [show v p=Real.exp (Real.log (N p)* (-(1+u))) from Real.rpow_def_of_pos hn0 _,Complex.ofReal_exp]
      push_cast
      congr 1
      ring
    rw [localLog,hP,←Complex.ofReal_one,←Complex.ofReal_sub,
      ←Complex.ofReal_log (by linarith [(hV p).2]),←Complex.ofReal_neg]
    congr 1
    unfold logR
    ring
  rw [angularL_logEuler_eq ht hn hr 0 (by simp; linarith),Complex.norm_exp,Real.log_exp]
  simp_rw [he,←Complex.ofReal_tsum,Complex.ofReal_re]
  exact (N_summable ht hn hr _ (by linarith)).tsum_add (logR_summable ht hn hr hu.le)

set_option maxHeartbeats 1800000 in
theorem principal_log_residue_limit {r s : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    Tendsto (fun u : ℝ=>Real.log ‖angularL ht hn hr 0 ((1+u:ℝ):ℂ)‖+Real.log u)
      (𝓝[>] (0:ℝ)) (𝓝 (Real.log (idealDensity r s))) := by
  let R := regularPrincipal ht hn hr
  have hreg : ContinuousAt R (1:ℂ) :=
    ((regularPrincipal_holomorphic ht hn hr).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num))).continuousAt
  have hval : R 1=(idealDensity r s:ℂ) := by simp [R,regularPrincipal,regularZeta_one]
  have hp : 0 < idealDensity r s := by
    unfold idealDensity
    exact div_pos (Real.log_pos (by nlinarith)) (by linarith)
  have hvaln : ‖R 1‖=idealDensity r s := by rw [hval,Complex.norm_real,Real.norm_of_nonneg hp.le]
  have hline : Tendsto (fun u : ℝ=>((1+u:ℝ):ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (1:ℂ)) := by
    have hc : Continuous (fun u : ℝ=>((1+u:ℝ):ℂ)) := by fun_prop
    simpa [ContinuousWithinAt] using hc.continuousAt.continuousWithinAt (s:=Ioi (0:ℝ)) (x:=0)
  have hlim := ((Real.continuousAt_log hp.ne').tendsto).comp
    (hvaln ▸ (hreg.tendsto.comp hline).norm)
  apply hlim.congr'
  filter_upwards [show ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ),0<u from self_mem_nhdsWithin] with u hu
  have hz : 1<(((1+u:ℝ):ℂ)).re := by simp; linarith
  have hnz : ‖angularL ht hn hr 0 ((1+u:ℝ):ℂ)‖≠0 := by
    rw [angularL_logEuler_eq ht hn hr 0 hz,Complex.norm_exp]
    exact (Real.exp_pos _).ne'
  have he : ((1+u:ℝ):ℂ)-1=(u:ℂ) := by push_cast; ring
  change Real.log ‖R ((1+u:ℝ):ℂ)‖=_
  unfold R
  rw [regularPrincipal_agrees ht hn hr hz,he,norm_mul,Complex.norm_real,Real.norm_of_nonneg hu.le,
    Real.log_mul hu.ne' hnz,add_comm]

 
set_option maxHeartbeats 1800000 in
theorem first_power_logLimit {r s C : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hC : Tendsto (fun x=>primeReciprocal x-Real.log (Real.log x)) atTop (𝓝 C)) :
    Tendsto (fun u : ℝ=>(∑' p : PrimeIndex,(N p)^(-(1+u)))+Real.log u)
      (𝓝[>] (0:ℝ)) (𝓝 (C-Real.eulerMascheroniConstant)) := by
  let g (x : ℝ) := primeReciprocal x-Real.log (Real.log x)-C
  have h0 : Tendsto g atTop (𝓝 0) := by simpa [g] using hC.sub (tendsto_const_nhds (x:=C))
  have hm : Measurable g := (primeReciprocal_measurable.sub
    (Real.measurable_log.comp Real.measurable_log)).sub measurable_const
  have hInt (u : ℝ) (hu : 0<u) :
      IntegrableOn (fun x=>g x*x^(-(1+u))) (Ioi (1:ℝ)) := by
    have h1 := primeReciprocal_integrable ht hn hr hu
    have h2 := Real.integrableOn_log_log_mul_rpow (s:=1+u) (by linarith)
    have h3 := (integrableOn_Ioi_rpow_of_lt (by linarith : -(1+u)< -1) zero_lt_one).const_mul C
    convert ((h1.sub h2).sub h3) using 1
    funext x
    dsimp [g]
    ring
  have hI2 : IntegrableOn (fun x=>g x*x^(-(2:ℝ))) (Ioi (1:ℝ)) := by
    simpa only [show -(1+(1:ℝ))= -(2:ℝ) by norm_num] using hInt 1 (by norm_num)
  have hlim := (abel_error_tends_zero hm h0 hI2).add_const (C-Real.eulerMascheroniConstant)
  rw [zero_add] at hlim
  apply hlim.congr'
  filter_upwards [show ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ),0<u from self_mem_nhdsWithin] with u hu
  have h1 := primeReciprocal_integrable ht hn hr hu
  have h2 := Real.integrableOn_log_log_mul_rpow (s:=1+u) (by linarith)
  have h3 := (integrableOn_Ioi_rpow_of_lt (by linarith : -(1+u)< -1) zero_lt_one).const_mul C
  have he : (∫ x in Ioi (1:ℝ),g x*x^(-(1+u))) =
      (∫ x in Ioi (1:ℝ),primeReciprocal x*x^(-(1+u))) -
       (∫ x in Ioi (1:ℝ),Real.log (Real.log x)*x^(-(1+u))) - C*(1/u) := by
    have hf (x : ℝ) : g x*x^(-(1+u)) =
        (primeReciprocal x*x^(-(1+u)) - Real.log (Real.log x)*x^(-(1+u))) - C*x^(-(1+u)) := by
      dsimp [g]; ring
    simp_rw [hf]
    have h12 : IntegrableOn (fun x=>primeReciprocal x*x^(-(1+u))-Real.log (Real.log x)*x^(-(1+u)))
        (Ioi (1:ℝ)) := h1.sub h2
    rw [integral_sub h12 h3,integral_sub h1 h2,integral_const_mul,abel_kernel_mass hu]
  have hγ := abel_loglog_gamma hu
  have hc : u*(C*(1/u))=C := by field_simp
  rw [primeReciprocal_integral ht hn hr hu,he,mul_sub,mul_sub,hc]
  linarith

set_option maxHeartbeats 1800000 in
theorem mertensProduct_positive (x : ℝ) : 0<mertensProduct x := by
  rw [mertensProduct_eq_primeCut]
  exact Finset.prod_pos (fun p _=>by linarith [(N_inv_small p).2])

set_option maxHeartbeats 1800000 in
theorem log_mertensProduct (x : ℝ) :
    -Real.log (mertensProduct x) =
      primeReciprocal x+∑ p∈primeCut x,logR ((N p)⁻¹) := by
  rw [mertensProduct_eq_primeCut,Real.log_prod (fun p _=>(show 0<1-(N p)⁻¹ by
    linarith [(N_inv_small p).2]).ne'),←Finset.sum_neg_distrib,primeReciprocal_eq_primeCut,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun p _=>by unfold logR; ring)

 

set_option maxHeartbeats 1800000 in
theorem golden_mertens_product_limit {r s : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    Tendsto (fun x : ℝ=>Real.log x*mertensProduct x) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant)/idealDensity r s)) := by
  obtain ⟨C,hC⟩ := reciprocal_mertens_constant_exists ht hn hr
  let H := ∑' p : PrimeIndex,logR ((N p)⁻¹)
  have hp : 0 < idealDensity r s := by
    unfold idealDensity
    exact div_pos (Real.log_pos (by nlinarith)) (by linarith)
  have h1 := first_power_logLimit ht hn hr hC
  have h2 := logR_adjusted_power_limit ht hn hr
  have h3 : Tendsto (fun u : ℝ=>Real.log ‖angularL ht hn hr 0 ((1+u:ℝ):ℂ)‖+Real.log u)
      (𝓝[>] (0:ℝ)) (𝓝 (C-Real.eulerMascheroniConstant+H)) := by
    apply (h1.add h2).congr'
    filter_upwards [show ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ),0<u from self_mem_nhdsWithin] with u hu
    rw [principal_logEuler_split ht hn hr hu]
    ring
  have he := tendsto_nhds_unique h3 (principal_log_residue_limit ht hn hr)
  have h4 := hC.add (logR_truncated_limit ht hn hr primeCut primeCut_eventual)
  have h5 : Tendsto (fun x : ℝ=> -Real.log (mertensProduct x)-Real.log (Real.log x))
      atTop (𝓝 (C+H)) := by
    apply h4.congr'
    filter_upwards with x
    rw [log_mertensProduct]
    ring
  have h6 := Real.continuous_exp.continuousAt.tendsto.comp h5.neg
  have hv : Real.exp (-(C+H))= Real.exp (-Real.eulerMascheroniConstant)/idealDensity r s := by
    rw [show -(C+H)= -Real.eulerMascheroniConstant-Real.log (idealDensity r s) by linarith,
      Real.exp_sub,Real.exp_log hp]
  rw [hv] at h6
  apply h6.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have hxlog := Real.log_pos hx
  change Real.exp (-(-Real.log (mertensProduct x)-Real.log (Real.log x)))=_
  rw [show -(-Real.log (mertensProduct x)-Real.log (Real.log x))=
    Real.log (Real.log x)+Real.log (mertensProduct x) by ring,Real.exp_add,
    Real.exp_log hxlog,Real.exp_log (mertensProduct_positive x)]

end
end GoldbachDot.HinzMitsuiMertens

end
