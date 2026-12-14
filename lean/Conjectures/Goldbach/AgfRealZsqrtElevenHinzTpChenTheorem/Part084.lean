import Mathlib.Analysis.Normed.Group.Tannery
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part015
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part026
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part019
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part022
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part036
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part028
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part025

-- Adapted from AntZsqrt3HinzTotallyPositiveChenV2/Part084.lean (hengbote, 3b82b896a, Apache-2.0).
-- The discriminant-44 version uses new arithmetic and compatible estimates.
section
namespace Zsqrt3Chen.HinzMitsuiMertens
open HinzGoldenSlope HinzGoldenEuler HinzVaughan HinzDivisorMoment HinzMertensSecond
open HinzMitsuiPrincipalDeletion HinzMitsuiNormGrouping
open scoped NumberField Classical BigOperators Topology
open Filter Set
noncomputable section
set_option maxHeartbeats 1300000 in
local instance : Fact (¬IsSquare (QuadraticAlgebra.discr (2:ℚ) 6)) :=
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
theorem mem_primeCut {x : ℝ} (hx : 0≤ x) (p : PrimeIndex) :
    p∈primeCut x ↔ N p≤ x := by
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
theorem primeReciprocal_tsum {x : ℝ} (hx : 0≤ x) :
    primeReciprocal x=∑' p : PrimeIndex, if N p≤ x then (N p)⁻¹ else 0 := by
  rw [primeReciprocal_eq_primeCut]
  rw [tsum_eq_sum (s:=primeCut x) (fun p hp=> if_neg (fun hh=> hp ((mem_primeCut hx p).2 hh)))]
  exact Finset.sum_congr rfl (fun p hp=>(if_pos ((mem_primeCut hx p).1 hp)).symm)

set_option maxHeartbeats 1300000 in
instance primeIndex_countable : Countable PrimeIndex := by
  let h : PrimeIndex→Σ n : ℕ, {p : PrimeIndex // p∈primeCut n} :=
    fun p=>⟨⌈N p⌉₊,p,(mem_primeCut (Nat.cast_nonneg _) p).2 (Nat.le_ceil _)⟩
  letI (n : ℕ) : Fintype {p : PrimeIndex // p∈primeCut n} := Finset.fintypeCoeSort _
  apply Function.Injective.countable (f:=h)
  intro a b h'
  have e := congrArg (fun v : Σ n : ℕ,{p : PrimeIndex // p∈primeCut n}=> v.2.1) h'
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
end Zsqrt3Chen.HinzMitsuiMertens

end

section
namespace Zsqrt3Chen.HinzMitsuiMertens
open Real Set Filter MeasureTheory
open HinzMertensSecond
open scoped Topology


set_option maxHeartbeats 1200000 in
theorem reciprocal_mertens_constant_exists {r s : ℝ}
    (ht : r+s=6) (hn : r*s= -2) (hr : 3<r) :
    ∃ C : ℝ, Tendsto (fun x=> primeReciprocal x-Real.log (Real.log x)) atTop (𝓝 C) := by
  let F := fun x : ℝ=> primeReciprocal x-Real.log (Real.log x)
  let K := mertensC r s
  have hK : 0≤ K := mertensC_nonneg ht hr
  refine cauchy_map_iff_exists_tendsto.mp (Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩)
  intro ε hε
  let R := Real.exp (1+2*K/ε)
  have hR : 1< R := by
    apply Real.one_lt_exp_iff.mpr
    positivity
  let A := F '' Ici R
  have hA : A∈Filter.map F atTop := by
    change F ⁻¹' A ∈ atTop
    exact (eventually_ge_atTop R).mono (fun x hx=>⟨x,hx,rfl⟩)
  refine ⟨A,hA,?_⟩
  have hdist (x y : ℝ) (hx : R≤ x) (hy : R≤ y) (hyx : y≤ x) :
      dist (F x) (F y)<ε := by
    have hY : 1< y := hR.trans_le hy
    have hlog : 1+2*K/ε≤ Real.log y := by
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
theorem abel_kernel_mass {u : ℝ} (hu : 0< u) :
    (∫ x in Ioi (1:ℝ), x^(-(1+u)))=1/u := by
  rw [integral_Ioi_rpow_of_lt (by linarith : -(1+u)< -1) zero_lt_one,Real.one_rpow,
    show -(1+u)+1= -u by ring,div_neg,neg_div,neg_neg]


set_option maxHeartbeats 1200000 in
theorem abel_error_tends_zero {g : ℝ→ℝ} (hg : Measurable g)
    (hf : Tendsto g atTop (𝓝 0))
    (hI : IntegrableOn (fun x=> g x*x^(-(2:ℝ))) (Ioi (1:ℝ))) :
    Tendsto (fun u : ℝ=> u*∫ x in Ioi (1:ℝ),g x*x^(-(1+u))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hf) (ε/2) (by positivity))
  let H := max R 2
  have hH1 : 1≤ H := (by norm_num : (1:ℝ)≤2).trans (le_max_right _ _)
  have hH : 0< H := zero_lt_one.trans_le hH1
  let f (x : ℝ) := |g x| *x^(-(2:ℝ))
  let D := H^2*(∫ x in Ioi (1:ℝ),f x)
  have hfI : IntegrableOn f (Ioi (1:ℝ)) := by
    apply Integrable.congr hI.abs
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro x hx
    dsimp [f]
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans hx).le _)]
  have hD : 0≤ D := by
    unfold D
    refine mul_nonneg (sq_nonneg _) (integral_nonneg_of_ae ?_)
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro x hx
    exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (zero_lt_one.trans hx).le _)
  have huEv : ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ), 0< u := self_mem_nhdsWithin
  have hδ : 0<ε/(2*(D+1)) := div_pos hε (by positivity)
  have huSmall : ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ), u<ε/(2*(D+1)) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)
  filter_upwards [huEv,huSmall] with u hu hu'
  let w (x : ℝ) := x^(-(1+u))
  let G (x : ℝ) := H^2*f x+(ε/2)*w x
  have hW : IntegrableOn w (Ioi (1:ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith : -(1+u)< -1) zero_lt_one
  have hG : IntegrableOn G (Ioi (1:ℝ)) := (hfI.const_mul _).add (hW.const_mul _)
  have hdom (x : ℝ) (hx : x∈Ioi (1:ℝ)) : ‖g x*w x‖≤ G x := by
    have hx0 : 0< x := zero_lt_one.trans hx
    have hw : 0≤ w x := Real.rpow_nonneg hx0.le _
    have hf₀ : 0≤ f x := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hx0.le _)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hw]
    by_cases hxH : x≤ H
    · have hW1 : w x≤1 := Real.rpow_le_one_of_one_le_of_nonpos hx.le (by linarith)
      have hHW : 1≤ H^2*x^(-(2:ℝ)) := by
        rw [Real.rpow_neg hx0.le,show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast,←div_eq_mul_inv]
        exact (one_le_div (by positivity)).mpr (pow_le_pow_left₀ hx0.le hxH _)
      calc
        _ ≤ |g x| := mul_le_of_le_one_right (abs_nonneg _) hW1
        _ ≤ H^2*f x := by
          have hh := le_mul_of_one_le_right (abs_nonneg (g x)) hHW
          convert hh using 1 <;> unfold f <;> ring
        _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (by positivity) hw)
    · have hxR : R≤ x := (le_max_left _ _).trans (le_of_lt (lt_of_not_ge hxH))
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
theorem abel_loglog_gamma {u : ℝ} (hu : 0< u) :
    u*(∫ x in Ioi (1:ℝ),Real.log (Real.log x)*x^(-(1+u)))+Real.log u =
      -Real.eulerMascheroniConstant := by
  have h := Real.eulerMascheroniConstant_eq_neg_integral_log_log (s:=1+u) (by linarith)
  rw [add_sub_cancel_left] at h
  linarith

end Zsqrt3Chen.HinzMitsuiMertens

end

section
namespace Zsqrt3Chen.HinzMitsuiMertens
open Filter Set MeasureTheory HinzGoldenSlope HinzMertensSecond
open scoped Topology BigOperators Classical
noncomputable section

set_option maxHeartbeats 1400000 in
private def primeKernel (u : ℝ) (p : PrimeIndex) (x : ℝ) : ℝ :=
  (Ici (N p)).indicator (fun x=>(N p)⁻¹*x^(-(1+u))) x

set_option maxHeartbeats 1400000 in
private theorem primeKernel_nonneg (u : ℝ) (p : PrimeIndex) (x : ℝ) :
    0≤ primeKernel u p x := by
  by_cases hx : x∈Ici (N p)
  · rw [primeKernel,indicator_of_mem hx]
    have he : N p≤ x := hx
    have hn := N_ge_two p
    exact mul_nonneg (inv_nonneg.mpr (by linarith)) (Real.rpow_nonneg (by linarith) _)
  · simp [primeKernel,hx]

set_option maxHeartbeats 1400000 in
private theorem primeKernel_restrict (p : PrimeIndex) :
    (volume.restrict (Ioi (1:ℝ))).restrict (Ici (N p)) = volume.restrict (Ici (N p)) := by
  apply Measure.restrict_restrict_of_subset
  intro x hx
  change 1< x
  exact (show 1< N p by linarith [N_ge_two p]).trans_le hx

set_option maxHeartbeats 1400000 in
private theorem primeKernel_integrable {u : ℝ} (hu : 0< u) (p : PrimeIndex) :
    IntegrableOn (primeKernel u p) (Ioi (1:ℝ)) := by
  unfold primeKernel IntegrableOn
  rw [integrable_indicator_iff measurableSet_Ici,IntegrableOn,primeKernel_restrict]
  change IntegrableOn (fun x=>(N p)⁻¹*x^(-(1+u))) (Ici (N p))
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact (integrableOn_Ioi_rpow_of_lt (by linarith : -(1+u)< -1)
    (by linarith [N_ge_two p] : 0< N p)).const_mul _

set_option maxHeartbeats 1400000 in
private theorem integral_primeKernel {u : ℝ} (hu : 0< u) (p : PrimeIndex) :
    (∫ x in Ioi (1:ℝ),primeKernel u p x)=((N p)^(-(1+u)))/u := by
  have hN : 0< N p := by linarith [N_ge_two p]
  unfold primeKernel
  rw [integral_indicator measurableSet_Ici,primeKernel_restrict,
    integral_const_mul,integral_Ici_eq_integral_Ioi,
    integral_Ioi_rpow_of_lt (by linarith : -(1+u)< -1) hN,
    show -(1+u)+1= -u by ring,div_neg,neg_div,neg_neg,
    ←mul_div_assoc,←Real.rpow_neg_one,←Real.rpow_add hN]
  congr 2
  ring

set_option maxHeartbeats 1400000 in
private theorem primeKernel_tsum {u x : ℝ} (hx : 0≤ x) :
    (∑' p : PrimeIndex, primeKernel u p x)=primeReciprocal x*x^(-(1+u)) := by
  rw [primeReciprocal_tsum hx,←tsum_mul_right]
  refine tsum_congr (fun p=>?_ )
  by_cases hp : N p≤ x
  · rw [primeKernel,indicator_of_mem (show x∈Ici (N p) from hp),ite_eq_left hp]
  · rw [primeKernel,indicator_of_notMem (show x∉Ici (N p) from hp),ite_eq_right hp,zero_mul]


set_option maxHeartbeats 1400000 in
theorem primeReciprocal_integral {r s u : ℝ}
    (ht : r+s=6) (hn : r*s= -2) (hr : 3<r) (hu : 0< u) :
    (∑' p : PrimeIndex, (N p)^(-(1+u))) =
      u*(∫ x in Ioi (1:ℝ),primeReciprocal x*x^(-(1+u))) := by
  have hterm (p : PrimeIndex) :
      (∫ x in Ioi (1:ℝ),‖primeKernel u p x‖)=((N p)^(-(1+u)))/u := by
    rw [←integral_primeKernel hu]
    exact setIntegral_congr_fun measurableSet_Ioi (fun x _=> Real.norm_of_nonneg (primeKernel_nonneg _ _ _))
  have hsum : Summable (fun p : PrimeIndex=>∫ x in Ioi (1:ℝ),‖primeKernel u p x‖) := by
    simp_rw [hterm]
    exact (N_summable ht hn hr (1+u) (by linarith)).div_const _
  have hmain := integral_tsum_of_summable_integral_norm
    (fun p : PrimeIndex=> primeKernel_integrable hu p) hsum
  have hleft : (∑' p : PrimeIndex,∫ x in Ioi (1:ℝ),primeKernel u p x) =
       (∑' p : PrimeIndex,(N p)^(-(1+u)))/u := by
    simp_rw [integral_primeKernel hu,div_eq_mul_inv]
    rw [tsum_mul_right]
  have hright : (∫ x in Ioi (1:ℝ),∑' p : PrimeIndex,primeKernel u p x)=
      ∫ x in Ioi (1:ℝ),primeReciprocal x*x^(-(1+u)) :=
    setIntegral_congr_fun measurableSet_Ioi (fun x hx=> primeKernel_tsum (zero_le_one.trans hx.le))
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
  by_cases hx : 0≤ x
  · rw [indicator_of_mem (show x∈Ici (0:ℝ) from hx),primeReciprocal_tsum hx]
    apply tsum_congr
    intro p
    by_cases hp : N p≤ x <;> simp [hp]
  · rw [indicator_of_notMem (show x∉Ici (0:ℝ) from hx),primeReciprocal_eq_primeCut]
    have h' : primeCut x=primeCut 0 := by
      ext p
      simp only [primeCut,Finset.mem_preimage,Finset.mem_filter,HinzDivisorMoment.bounded,
        Set.Finite.mem_toFinset,Set.mem_setOf_eq,Nat.floor_of_nonpos (le_of_not_ge hx),Nat.floor_zero]
    rw [h']
    have he : primeCut 0=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun p hp=> by
      have hh := (mem_primeCut le_rfl p).1 hp
      linarith [N_ge_two p])
    simp [he]

set_option maxHeartbeats 1400000 in
theorem primeReciprocal_integrable {r s u : ℝ}
    (ht : r+s=6) (hn : r*s= -2) (hr : 3<r) (hu : 0< u) :
    IntegrableOn (fun x=> primeReciprocal x*x^(-(1+u))) (Ioi (1:ℝ)) := by
  let D := ∑' p : PrimeIndex,(N p)^(-(1+u/2))
  have hD0 : 0≤ D := tsum_nonneg (fun p=> Real.rpow_nonneg (by linarith [N_ge_two p]) _)
  have hDS := N_summable ht hn hr (1+u/2) (by linarith)
  have hIntegrable : IntegrableOn (fun x : ℝ=> D*x^(-(1+u/2))) (Ioi (1:ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(1+u/2)< -1) zero_lt_one).const_mul _
  have hm : Measurable (fun x : ℝ=> x^(-(1+u))) := by fun_prop
  apply hIntegrable.mono'
    (primeReciprocal_measurable.mul hm).aestronglyMeasurable
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro x hx
  have hx0 : 0< x := zero_lt_one.trans hx
  have hS0 : 0≤ primeReciprocal x := by
    rw [primeReciprocal_eq_primeCut]
    exact Finset.sum_nonneg (fun p _=> inv_nonneg.mpr (by linarith [N_ge_two p]))
  have hB : primeReciprocal x≤ D*x^(u/2) := by
    rw [primeReciprocal_eq_primeCut]
    calc
      _ ≤ ∑ p∈primeCut x,(N p)^(-(1+u/2))*x^(u/2) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp0 : 0< N p := by linarith [N_ge_two p]
        have hpx := (mem_primeCut hx0.le p).1 hp
        rw [←Real.rpow_neg_one,show (-1:ℝ)= -(1+u/2)+u/2 by ring,Real.rpow_add hp0]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp0.le hpx (by positivity))
          (Real.rpow_nonneg hp0.le _)
      _ = (∑ p∈primeCut x,(N p)^(-(1+u/2)))*x^(u/2) := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (hDS.sum_le_tsum _ (fun p _=> Real.rpow_nonneg (by linarith [N_ge_two p]) _))
        (Real.rpow_nonneg hx0.le _)
  change ‖primeReciprocal x*x^(-(1+u))‖ ≤ D*x^(-(1+u/2))
  rw [Real.norm_of_nonneg (mul_nonneg hS0 (Real.rpow_nonneg hx0.le _))]
  calc
    _ ≤ (D*x^(u/2))*x^(-(1+u)) := mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hx0.le _)
    _ = _ := by rw [mul_assoc,←Real.rpow_add hx0]; congr 2; ring

end
end Zsqrt3Chen.HinzMitsuiMertens

end

section
namespace Zsqrt3Chen.HinzMitsuiMertens
open Filter Set HinzGoldenSlope
open scoped Topology BigOperators Classical
noncomputable section


set_option maxHeartbeats 1000000 in
def logR (v : ℝ) : ℝ := -Real.log (1-v)-v

set_option maxHeartbeats 1000000 in
theorem logR_bounds {v : ℝ} (h0 : 0≤ v) (h1 : v≤1/2) :
    0≤ logR v ∧ logR v≤2*v^2 := by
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
theorem logR_power_bound (p : PS) {u : ℝ} (hu : 0≤ u) :
    ‖logR ((N p)^(-(1+u)))‖≤2*(N p)^(-(2:ℝ)) := by
  have hp : 0< N p := by linarith [N_ge_two p]
  have hN : 1≤ N p := by linarith [N_ge_two p]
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
    (ht : r+s=6) (hn : r*s= -2) (hr : 3<r) :
    Summable (fun p : PS => 2*(N p)^(-(2:ℝ))) :=
  (N_summable ht hn hr 2 (by norm_num)).mul_left 2

set_option maxHeartbeats 1000000 in
theorem logR_summable {r s u : ℝ}
    (ht : r+s=6) (hn : r*s= -2) (hr : 3<r) (hu : 0≤ u) :
    Summable (fun p : PS => logR ((N p)^(-(1+u)))) := by
  exact (Summable.of_nonneg_of_le (fun _=> norm_nonneg _) (fun p=> logR_power_bound p hu)
    (logR_majorant_summable ht hn hr)).of_norm

set_option maxHeartbeats 1000000 in
theorem logR_adjusted_power_limit {r s : ℝ}
    (ht : r+s=6) (hn : r*s= -2) (hr : 3<r) :
    Tendsto (fun u : ℝ => ∑' p : PS, logR ((N p)^(-(1+u)))) (𝓝[>] (0:ℝ))
      (𝓝 (∑' p : PS, logR ((N p)⁻¹))) := by
  apply tendsto_tsum_of_dominated_convergence (logR_majorant_summable ht hn hr)
  · intro p
    have hp : 0< N p := by linarith [N_ge_two p]
    have hc : Continuous (fun u : ℝ=>(N p)^(-(1+u))) :=
      (Real.continuous_const_rpow hp.ne').comp (by fun_prop)
    have he : (N p)^(-(1+(0:ℝ)))=(N p)⁻¹ := by simp [Real.rpow_neg_one]
    apply (logR_continuousAt ((N_inv_small p).2.trans_lt (by norm_num))).tendsto.comp
    rw [←he]
    exact hc.continuousAt.continuousWithinAt
  · filter_upwards [show ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ),0< u from self_mem_nhdsWithin]
    exact fun u hu p=> logR_power_bound p hu.le

set_option maxHeartbeats 1000000 in
theorem logR_truncated_limit {r s : ℝ}
    (ht : r+s=6) (hn : r*s= -2) (hr : 3<r) (cut : ℝ→Finset PS)
    (hcut : ∀ p : PS, ∀ᶠ x in atTop, p∈cut x) :
    Tendsto (fun x : ℝ=>∑ p∈cut x,logR ((N p)⁻¹)) atTop
      (𝓝 (∑' p : PS,logR ((N p)⁻¹))) := by
  have hsum : Summable (fun p : PS=> logR ((N p)⁻¹)) := by simpa [Real.rpow_neg_one] using logR_summable ht hn hr (u:=0) le_rfl
  apply hsum.hasSum.comp
  apply tendsto_atTop.2
  intro a
  refine (a.eventually_all).2 (fun p _=> hcut p) |>.mono ?_
  intro x hx
  exact hx

end
end Zsqrt3Chen.HinzMitsuiMertens

end

section
namespace Zsqrt3Chen.HinzMitsuiMertens
open Filter Set MeasureTheory HinzGoldenSlope HinzMertensSecond
open HinzEulerDerivative HinzGoldenEuler HinzGoldenEulerBoundary
open HinzPrincipalPole HinzMitsuiUnweightedSector HinzMitsuiModes
open scoped Topology BigOperators Classical
noncomputable section


set_option maxHeartbeats 1800000 in
theorem principal_logEuler_split {r s u : ℝ}
    (ht : r+s=6) (hn : r*s= -2) (hr : 3<r) (hu : 0< u) :
    Real.log ‖principalL ht hn hr ((1+u:ℝ):ℂ)‖ =
      (∑' p : PrimeIndex,(N p)^(-(1+u))) +
      (∑' p : PrimeIndex,logR ((N p)^(-(1+u)))) := by
  let v (p : PrimeIndex) := (N p)^(-(1+u))
  have hV (p : PrimeIndex) : 0≤ v p ∧ v p≤1/2 := by
    have hp : 0< N p := by linarith [N_ge_two p]
    refine ⟨Real.rpow_nonneg hp.le _,?_⟩
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith [N_ge_two p])
      (show -(1+u)≤ -1 by linarith)).trans (by rw [Real.rpow_neg_one]; exact (N_inv_small p).2)
  have he (p : PrimeIndex) : localLog (N p) (W ht hn hr p) ((1+u:ℝ):ℂ) =
      ((v p+logR (v p):ℝ):ℂ) := by
    have hP : localPower (N p) (W ht hn hr p) ((1+u:ℝ):ℂ) = (v p:ℂ) := by
      rw [show W ht hn hr p=1 from mode_zero ht hn hr (hj p),localPower,one_mul]
      have hn0 : 0< N p := by linarith [N_ge_two p]
      rw [show v p=Real.exp (Real.log (N p)* (-(1+u))) from Real.rpow_def_of_pos hn0 _,Complex.ofReal_exp]
      push_cast
      congr 1
      ring
    rw [localLog,hP,←Complex.ofReal_one,←Complex.ofReal_sub,
      ←Complex.ofReal_log (by linarith [(hV p).2]),←Complex.ofReal_neg]
    congr 1
    unfold logR
    ring
  rw [principalL_logEuler_eq ht hn hr (by simp; linarith),Complex.norm_exp,Real.log_exp]
  simp_rw [he,←Complex.ofReal_tsum,Complex.ofReal_re]
  exact (N_summable ht hn hr _ (by linarith)).tsum_add (logR_summable ht hn hr hu.le)

set_option maxHeartbeats 1800000 in
theorem principal_log_residue_limit {r s : ℝ}
    (ht : r+s=6) (hn : r*s= -2) (hr : 3<r) :
    Tendsto (fun u : ℝ=> Real.log ‖principalL ht hn hr ((1+u:ℝ):ℂ)‖+Real.log u)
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
  filter_upwards [show ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ),0< u from self_mem_nhdsWithin] with u hu
  have hz : 1<(((1+u:ℝ):ℂ)).re := by simp; linarith
  have hnz : ‖principalL ht hn hr ((1+u:ℝ):ℂ)‖≠0 := by
    rw [principalL_logEuler_eq ht hn hr hz,Complex.norm_exp]
    exact (Real.exp_pos _).ne'
  have he : ((1+u:ℝ):ℂ)-1=(u:ℂ) := by push_cast; ring
  change Real.log ‖R ((1+u:ℝ):ℂ)‖=_
  unfold R
  rw [regularPrincipal_agrees ht hn hr hz,he,norm_mul,Complex.norm_real,Real.norm_of_nonneg hu.le,
    Real.log_mul hu.ne' hnz,add_comm]


set_option maxHeartbeats 1800000 in
theorem first_power_logLimit {r s C : ℝ}
    (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (hC : Tendsto (fun x=> primeReciprocal x-Real.log (Real.log x)) atTop (𝓝 C)) :
    Tendsto (fun u : ℝ=>(∑' p : PrimeIndex,(N p)^(-(1+u)))+Real.log u)
      (𝓝[>] (0:ℝ)) (𝓝 (C-Real.eulerMascheroniConstant)) := by
  let g (x : ℝ) := primeReciprocal x-Real.log (Real.log x)-C
  have h0 : Tendsto g atTop (𝓝 0) := by simpa [g] using hC.sub (tendsto_const_nhds (x:=C))
  have hm : Measurable g := (primeReciprocal_measurable.sub
    (Real.measurable_log.comp Real.measurable_log)).sub measurable_const
  have hInt (u : ℝ) (hu : 0< u) :
      IntegrableOn (fun x=> g x*x^(-(1+u))) (Ioi (1:ℝ)) := by
    have h1 := primeReciprocal_integrable ht hn hr hu
    have h2 := Real.integrableOn_log_log_mul_rpow (s:=1+u) (by linarith)
    have h3 := (integrableOn_Ioi_rpow_of_lt (by linarith : -(1+u)< -1) zero_lt_one).const_mul C
    convert ((h1.sub h2).sub h3) using 1
    funext x
    dsimp [g]
    ring
  have hI2 : IntegrableOn (fun x=> g x*x^(-(2:ℝ))) (Ioi (1:ℝ)) := by
    simpa only [show -(1+(1:ℝ))= -(2:ℝ) by norm_num] using hInt 1 (by norm_num)
  have hlim := (abel_error_tends_zero hm h0 hI2).add_const (C-Real.eulerMascheroniConstant)
  rw [zero_add] at hlim
  apply hlim.congr'
  filter_upwards [show ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ),0< u from self_mem_nhdsWithin] with u hu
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
    have h12 : IntegrableOn (fun x=> primeReciprocal x*x^(-(1+u))-Real.log (Real.log x)*x^(-(1+u)))
        (Ioi (1:ℝ)) := h1.sub h2
    rw [integral_sub h12 h3,integral_sub h1 h2,integral_const_mul,abel_kernel_mass hu]
  have hγ := abel_loglog_gamma hu
  have hc : u*(C*(1/u))=C := by field_simp
  rw [primeReciprocal_integral ht hn hr hu,he,mul_sub,mul_sub,hc]
  linarith

set_option maxHeartbeats 1800000 in
theorem mertensProduct_positive (x : ℝ) : 0< mertensProduct x := by
  rw [mertensProduct_eq_primeCut]
  exact Finset.prod_pos (fun p _=> by linarith [(N_inv_small p).2])

set_option maxHeartbeats 1800000 in
theorem log_mertensProduct (x : ℝ) :
    -Real.log (mertensProduct x) =
      primeReciprocal x+∑ p∈primeCut x,logR ((N p)⁻¹) := by
  rw [mertensProduct_eq_primeCut,Real.log_prod (fun p _=>(show 0<1-(N p)⁻¹ by
    linarith [(N_inv_small p).2]).ne'),←Finset.sum_neg_distrib,primeReciprocal_eq_primeCut,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun p _=> by unfold logR; ring)


set_option maxHeartbeats 1800000 in
theorem golden_mertens_product_limit {r s : ℝ}
    (ht : r+s=6) (hn : r*s= -2) (hr : 3<r) :
    Tendsto (fun x : ℝ=> Real.log x*mertensProduct x) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant)/idealDensity r s)) := by
  obtain ⟨C,hC⟩ := reciprocal_mertens_constant_exists ht hn hr
  let H := ∑' p : PrimeIndex,logR ((N p)⁻¹)
  have hp : 0 < idealDensity r s := by
    unfold idealDensity
    exact div_pos (Real.log_pos (by nlinarith)) (by linarith)
  have h1 := first_power_logLimit ht hn hr hC
  have h2 := logR_adjusted_power_limit ht hn hr
  have h3 : Tendsto (fun u : ℝ=> Real.log ‖principalL ht hn hr ((1+u:ℝ):ℂ)‖+Real.log u)
      (𝓝[>] (0:ℝ)) (𝓝 (C-Real.eulerMascheroniConstant+H)) := by
    apply (h1.add h2).congr'
    filter_upwards [show ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ),0< u from self_mem_nhdsWithin] with u hu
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
end Zsqrt3Chen.HinzMitsuiMertens

end

section
namespace Zsqrt3Chen.HinzMitsuiMertens
open Filter Set HinzDivisorMoment HinzVaughan GoldenDirectSieve HinzMitsuiUnweightedSector
open scoped Topology BigOperators Classical
noncomputable section

private theorem tendsto_half : Tendsto (fun x : ℝ=> x/2) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (2*b)] with x hx
  change b≤ x/2
  linarith

private theorem tendsto_log_ratio_half :
    Tendsto (fun x : ℝ=> Real.log x/Real.log (x/2)) atTop (𝓝 1) := by
  have h0 := tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_half)
  have hl : Tendsto (fun x : ℝ=>1+Real.log 2*(Real.log (x/2))⁻¹) atTop (𝓝 1) := by
    simpa using (h0.const_mul (Real.log 2)).const_add 1
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (2:ℝ)] with x hx
  have hx0 : 0< x := by linarith
  have hL : 0< Real.log (x/2) := Real.log_pos (by linarith)
  rw [Real.log_div hx0.ne' (by norm_num)] at hL ⊢
  field_simp [hL.ne']
  ring

private theorem golden_local_factor_range {p : Id} (hp : Prime p) :
    0≤1-(normI p)⁻¹ ∧ 1-(normI p)⁻¹≤1 := by
  have hN := HinzBadPrimePowers.two_le_prime_norm hp
  have hi : 0≤(normI p)⁻¹ := inv_nonneg.mpr (by linarith)
  have hle : (normI p)⁻¹ ≤ 1/2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hN
  constructor <;> linarith

theorem strictProduct_sandwich {x : ℝ} (hx : 0< x) :
    mertensProduct x ≤ (∏ p∈lemma2SmallPrimes x,(1-(normI p)⁻¹)) ∧
    (∏ p∈lemma2SmallPrimes x,(1-(normI p)⁻¹))≤ mertensProduct (x/2) := by
  unfold mertensProduct
  constructor
  · apply Finset.prod_le_prod_of_subset_of_le_one₀
    · intro p hp
      have h := (mem_lemma2SmallPrimes hx.le).1 hp
      exact Finset.mem_filter.mpr ⟨(mem_bounded hx.le).2 ⟨h.1.ne_zero,h.2.le⟩,h.1⟩
    · exact fun p hp=>(golden_local_factor_range ((Finset.mem_filter.mp hp).2)).1
    · exact fun p hp _=>(golden_local_factor_range ((Finset.mem_filter.mp hp).2)).2
  · apply Finset.prod_le_prod_of_subset_of_le_one₀
    · intro p hp
      obtain ⟨hpB,hpP⟩ := Finset.mem_filter.mp hp
      refine (mem_lemma2SmallPrimes hx.le).2 ⟨hpP,?_⟩
      exact ((mem_bounded (by positivity : 0≤ x/2)).1 hpB).2.trans_lt (by linarith)
    · exact fun p hp=>(golden_local_factor_range ((mem_lemma2SmallPrimes hx.le).1 hp).1).1
    · exact fun p hp _=>(golden_local_factor_range ((mem_lemma2SmallPrimes hx.le).1 hp).1).2


theorem golden_mertens_product_lemma2 {r s : ℝ}
    (ht : r+s=6) (hn : r*s= -2) (hr : 3<r) :
    Tendsto (fun x : ℝ=> Real.log x * ∏ p∈lemma2SmallPrimes x,(1-(normI p)⁻¹)) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant)/idealDensity r s)) := by
  have hM := golden_mertens_product_limit ht hn hr
  have hhalf := tendsto_log_ratio_half.mul (hM.comp tendsto_half)
  have hU : Tendsto (fun x : ℝ=> Real.log x*mertensProduct (x/2)) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant)/idealDensity r s)) := by
    rw [one_mul] at hhalf
    apply hhalf.congr'
    filter_upwards [eventually_gt_atTop (2:ℝ)] with x hx
    have hL : 0< Real.log (x/2) := Real.log_pos (by linarith)
    change (Real.log x/Real.log (x/2))*(Real.log (x/2)*mertensProduct (x/2))=_
    field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hM hU
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact mul_le_mul_of_nonneg_left (strictProduct_sandwich (zero_lt_one.trans hx)).1
      (Real.log_pos hx).le
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact mul_le_mul_of_nonneg_left (strictProduct_sandwich (zero_lt_one.trans hx)).2
      (Real.log_pos hx).le

end
end Zsqrt3Chen.HinzMitsuiMertens

end

section
namespace Zsqrt3Chen.HinzMitsuiMertens
open Filter Set HinzDivisorMoment HinzVaughan GoldenDirectSieve HinzMitsuiUnweightedSector
open HinzSwitch UniqueFactorizationMonoid GoldenTypeI HinzDivisorEnergy
open scoped Topology BigOperators Classical
noncomputable section


set_option maxHeartbeats 1800000 in
def directSieveDensity (ξ : GZ) (z : ℝ) : ℝ :=
  ∏ p∈(lemma2SmallPrimes z).filter (fun p=> IsCoprime p (prin ξ)),badEulerFactor p

set_option maxHeartbeats 1800000 in
private theorem local_euler_identity (p : Id) (hp : Prime p) :
    badEulerFactor p * neutralEulerFactor p = 1-(normI p)⁻¹ := by
  by_cases he : normI p = 2
  · norm_num [badEulerFactor,sieveN_at_two he,neutralEulerFactor,hp,he]
  have h := ge_three_norm hp he
  rw [badEulerFactor,neutralEulerFactor,ite_eq_left hp,if_neg he,sieveN_eq hp he]
  have h0 : normI p≠0 := by linarith
  have h1 : normI p-1≠0 := by linarith
  have h2 : normI p-2≠0 := by linarith
  have h3 : 1-((normI p-1)^2)⁻¹≠0 := by
    have hs : 4≤(normI p-1)^2 := by nlinarith [sq_nonneg (normI p-3)]
    have hle := inv_anti₀ (by norm_num : (0:ℝ)<4) hs
    linarith
  rw [←div_eq_mul_inv]
  apply (div_eq_iff h3).2
  field_simp [h0,h1]
  ring

set_option maxHeartbeats 1800000 in
theorem density_exact_factorization {ξ : GZ} (hξ : ξ≠0) {z : ℝ} (hz : 0≤ z) :
    directSieveDensity ξ z *
      (∏ p∈lemma2SmallPrimes z,neutralEulerFactor p) *
      (∏ p∈lemma2SmallPrimes z∩excludedPrimeIdeals ξ,badEulerFactor p) =
      ∏ p∈lemma2SmallPrimes z,(1-(normI p)⁻¹) := by
  let S := lemma2SmallPrimes z
  have hP (p : Id) (hp : p∈S) : Prime p := ((mem_lemma2SmallPrimes hz).1 hp).1
  have hB : S∩excludedPrimeIdeals ξ=S.filter (fun p=>¬IsCoprime p (prin ξ)) := by
    ext p
    simp only [Finset.mem_inter,Finset.mem_filter]
    exact ⟨fun h=>⟨h.1,(mem_excludedPrimeIdeals hξ (hP p h.1)).1 h.2⟩,fun h=>
      ⟨h.1,(mem_excludedPrimeIdeals hξ (hP p h.1)).2 h.2⟩⟩
  change ((∏ p∈S.filter (fun p=> IsCoprime p (prin ξ)),badEulerFactor p) *
    (∏ p∈S,neutralEulerFactor p) *
    (∏ p∈S∩excludedPrimeIdeals ξ,badEulerFactor p))=_
  rw [hB,mul_right_comm,Finset.prod_filter_mul_prod_filter_not,←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun p hp=> local_euler_identity p (hP p hp))

set_option maxHeartbeats 1800000 in
private theorem neutral_prefix_le {r s : ℝ}
    (ht : r+s=6) (hn : r*s= -2) (hr : 3<r) (S : Finset Id) :
    (∏ p∈S,neutralEulerFactor p)≤ neutralEulerConstant := by
  have he : Real.exp (∑ p∈S,Real.log (neutralEulerFactor p))=∏ p∈S,neutralEulerFactor p := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl (fun p _=> Real.exp_log (zero_lt_one.trans_le (one_le_neutralEulerFactor p)))
  rw [neutralEulerConstant,←he]
  exact Real.exp_le_exp.mpr ((neutralEuler_log_summable ht hn hr).sum_le_tsum S
    (fun p _=> Real.log_nonneg (one_le_neutralEulerFactor p)))

set_option maxHeartbeats 1800000 in
theorem absent_bad_term_bound {ξ : GZ} (hξ : ξ≠0) {z x : ℝ}
    (hz : 0< z) (hNx : normI (prin ξ)≤ x) :
    (∑ p∈excludedPrimeIdeals ξ\(lemma2SmallPrimes z∩excludedPrimeIdeals ξ),(normI p)⁻¹)
      ≤ Real.log x/(Real.log 2*z) := by
  let S := excludedPrimeIdeals ξ
  let D := S\(lemma2SmallPrimes z∩S)
  have h3 : 0< Real.log 2 := Real.log_pos (by norm_num)
  have hp (p : Id) (hp : p∈S) : Prime p :=
    prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
  have hx0 : 0< normI (prin ξ) := zero_lt_one.trans_le (normI_ge_one (prin_ne hξ))
  have hcard : (S.card:ℝ)≤ Real.log x/Real.log 2 := by
    apply (le_div_iff₀ h3).mpr
    exact (excludedPrimeIdeals_card hξ).trans (Real.log_le_log hx0 hNx)
  calc
    _ ≤ ∑ _p∈D,z⁻¹ := by
      apply Finset.sum_le_sum
      intro p hmem
      obtain ⟨hmemS,hmemD⟩ := Finset.mem_sdiff.mp hmem
      have hn : z≤ normI p := le_of_not_gt (fun h=> hmemD (Finset.mem_inter.mpr
        ⟨(mem_lemma2SmallPrimes hz.le).2 ⟨hp p hmemS,h⟩,hmemS⟩))
      exact inv_anti₀ hz hn
    _ = (D.card:ℝ)*z⁻¹ := by simp
    _ ≤ (S.card:ℝ)*z⁻¹ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card (Finset.sdiff_subset : D⊆S)) (inv_nonneg.mpr hz.le)
    _ ≤ (Real.log x/Real.log 2)*z⁻¹ := mul_le_mul_of_nonneg_right hcard (inv_nonneg.mpr hz.le)
    _ = _ := by ring

set_option maxHeartbeats 1800000 in
private theorem absent_bad_product_lower {ξ : GZ} (hξ : ξ≠0) {z x : ℝ}
    (hz : 0< z) (hNx : normI (prin ξ)≤ x) :
    Real.exp (-3*(Real.log x/(Real.log 2*z))) ≤
      ∏ p∈excludedPrimeIdeals ξ\(lemma2SmallPrimes z∩excludedPrimeIdeals ξ),badEulerFactor p := by
  let D := excludedPrimeIdeals ξ\(lemma2SmallPrimes z∩excludedPrimeIdeals ξ)
  have hP (p : Id) (hp : p∈D) : Prime p :=
    prime_of_normalized_factor p (Multiset.mem_toFinset.mp (Finset.mem_sdiff.mp hp).1)
  let P := ∏ p∈D,badEulerFactor p
  have hPos : 0< P := Finset.prod_pos (fun p hp=> badEulerFactor_pos (hP p hp))
  change _≤ P
  rw [←Real.exp_log hPos]
  apply Real.exp_le_exp.mpr
  unfold P
  rw [Real.log_prod (fun p hp=>(badEulerFactor_pos (hP p hp)).ne')]
  calc
    _ ≤ -3*(∑ p∈D,(normI p)⁻¹) := by linarith [absent_bad_term_bound hξ hz hNx]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun p hp=> by
        simpa only [neg_mul,div_eq_mul_inv] using log_badEulerFactor_lower (hP p hp))


set_option maxHeartbeats 1800000 in
theorem direct_density_lower {r s x z : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (hr : 3<r) {ξ : GZ} (hξ : ξ≠0) (hz : 0< z) (hNx : normI (prin ξ)≤ x) :
    Real.exp (-3*(Real.log x/(Real.log 2*z))) *
      (∏ p∈lemma2SmallPrimes z,(1-(normI p)⁻¹)) * paperSwitchSingularFactor ξ
        ≤ directSieveDensity ξ z := by
  let S := lemma2SmallPrimes z
  let B := S∩excludedPrimeIdeals ξ
  let D := excludedPrimeIdeals ξ\B
  let T := ∏ p∈S,neutralEulerFactor p
  let E := ∏ p∈B,badEulerFactor p
  let M := ∏ p∈D,badEulerFactor p
  let V := ∏ p∈S,(1-(normI p)⁻¹)
  let F := directSieveDensity ξ z
  let e := Real.exp (-3*(Real.log x/(Real.log 2*z)))
  let C := neutralEulerConstant
  have h1 : F*T*E=V := density_exact_factorization hξ hz.le
  have h2 : T≤ C := neutral_prefix_le ht hn hr S
  have h3 : e≤ M := absent_bad_product_lower hξ hz hNx
  have h4 : M*E=badEulerProduct ξ := Finset.prod_sdiff (Finset.inter_subset_right :
    S∩excludedPrimeIdeals ξ ⊆ excludedPrimeIdeals ξ)
  have hE : 0≤ E := by
    unfold E
    exact Finset.prod_nonneg (fun p hp=>(badEulerFactor_pos
      (((mem_lemma2SmallPrimes hz.le).1 (Finset.mem_inter.mp hp).1).1)).le)
  have hF : 0≤ F := by
    unfold F directSieveDensity
    exact Finset.prod_nonneg (fun p hp=>(badEulerFactor_pos
      (((mem_lemma2SmallPrimes hz.le).1 (Finset.mem_filter.mp hp).1).1)).le)
  have hp : 0< C*badEulerProduct ξ :=
    mul_pos neutralEulerConstant_pos ((Real.exp_pos _).trans_le (badEulerProduct_lower ξ))
  change e*V*(C*badEulerProduct ξ)⁻¹≤ F
  rw [←div_eq_mul_inv]
  apply (div_le_iff₀ hp).mpr
  rw [←h1,←h4]
  have hte : e*T≤ M*C := mul_le_mul h3 h2 (by
    unfold T
    exact Finset.prod_nonneg (fun p _=> zero_le_one.trans (one_le_neutralEulerFactor p)))
    ((Real.exp_pos _).trans_le h3).le
  calc
    _ = e*T*(F*E) := by ring
    _ ≤ M*C*(F*E) := mul_le_mul_of_nonneg_right hte (mul_nonneg hF hE)
    _ = _ := by ring

end
end Zsqrt3Chen.HinzMitsuiMertens

end

section
namespace Zsqrt3Chen.HinzMitsuiMertens
open Filter Set HinzDivisorMoment HinzVaughan GoldenDirectSieve HinzMitsuiUnweightedSector
open HinzSwitch GoldenTypeI
open scoped Topology BigOperators Classical
noncomputable section


theorem direct_density_power_uniform {r s a ε : ℝ}
    (ht : r+s=6) (hn : r*s= -2) (hr : 3<r) (ha : 0< a) (hε : 0<ε) :
    ∃ X₀ : ℝ, 1< X₀ ∧ ∀ x≥ X₀, ∀ ξ : GZ, ξ≠0 → normI (prin ξ)≤ x →
      (1-ε)*(Real.exp (-Real.eulerMascheroniConstant)/idealDensity r s)*
        paperSwitchSingularFactor ξ ≤ Real.log (x^a)*directSieveDensity ξ (x^a) := by
  let K := Real.exp (-Real.eulerMascheroniConstant)/idealDensity r s
  have hK : 0< K := div_pos (Real.exp_pos _) (switch_idealDensity_pos hn hr)
  have hR := (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero
  have hR' : Tendsto (fun x : ℝ=> -(3/Real.log 2)*(Real.log x/x^a)) atTop (𝓝 0) := by
    simpa using hR.const_mul (-(3/Real.log 2))
  have hE : Tendsto (fun x : ℝ=> Real.exp (-3*(Real.log x/(Real.log 2*x^a)))) atTop (𝓝 1) := by
    have h := Real.continuous_exp.continuousAt.tendsto.comp hR'
    rw [Real.exp_zero] at h
    apply h.congr
    intro x
    simp only [Function.comp_apply]
    congr 1
    ring
  have hV := (golden_mertens_product_lemma2 ht hn hr).comp (tendsto_rpow_atTop ha)
  have h := hE.mul hV
  rw [one_mul] at h
  change Tendsto (fun x : ℝ=> Real.exp (-3*(Real.log x/(Real.log 2*x^a)))*
    (Real.log (x^a)*(∏ p∈lemma2SmallPrimes (x^a),(1-(normI p)⁻¹)))) atTop (𝓝 K) at h
  have hsm : (1-ε)*K< K := by nlinarith [mul_pos hε hK]
  obtain ⟨A,hA⟩ := eventually_atTop.1 (h.eventually (Ioi_mem_nhds hsm))
  refine ⟨max A 2,(by norm_num : (1:ℝ)<2).trans_le (le_max_right _ _),?_⟩
  intro x hx ξ hξ hxN
  have hx' : 1< x := (by norm_num : (1:ℝ)<2).trans_le ((le_max_right A 2).trans hx)
  have hZ : 1< x^a := Real.one_lt_rpow hx' ha
  have hlog : 0< Real.log (x^a) := Real.log_pos hZ
  have hB := hA x ((le_max_left A 2).trans hx)
  have hD := direct_density_lower ht hn hr hξ (zero_lt_one.trans hZ) hxN
  have hS := paperSwitchSingularFactor_pos ξ
  calc
    _ ≤ (Real.exp (-3*(Real.log x/(Real.log 2*x^a)))*
      (Real.log (x^a)*(∏ p∈lemma2SmallPrimes (x^a),(1-(normI p)⁻¹))))*
      paperSwitchSingularFactor ξ := mul_le_mul_of_nonneg_right
        (show (1-ε)*K≤_ from le_of_lt hB) hS.le
    _ = Real.log (x^a)*(Real.exp (-3*(Real.log x/(Real.log 2*x^a)))*
      (∏ p∈lemma2SmallPrimes (x^a),(1-(normI p)⁻¹))*paperSwitchSingularFactor ξ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD hlog.le

end
end Zsqrt3Chen.HinzMitsuiMertens

end

section
namespace Zsqrt3Chen.HinzSieveWeightedTail
open MeasureTheory HinzIdealMertens
open scoped Classical BigOperators Interval


theorem abel_upper_tail {a : ℕ→ℝ} {y x : ℝ} (hy : 0≤ y) (hyx : y≤ x)
    {f : ℝ→ℝ} (hd : ∀ t∈Set.Icc y x,HasDerivAt f (deriv f t) t)
    (hc : ContinuousOn (deriv f) (Set.Icc y x)) :
    (∑ n∈Finset.Ioc ⌊y⌋₊ ⌊x⌋₊,f n*a n) =
      f y*(realPrefix a x-realPrefix a y) +
        ∫ t in y..x, deriv f t*(realPrefix a x-realPrefix a t) := by
  have hI : IntervalIntegrable (deriv f) volume y x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hyx).mpr hc.integrableOn_Icc
  have hp : IntervalIntegrable (fun t => deriv f t * realPrefix a t) volume y x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hyx).mpr
      (integrableOn_mul_sum_Icc (m:=0) a hy hc.integrableOn_Icc)
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht=> hd t (by rwa [Set.uIcc_of_le hyx] at ht)) hI
  have ha := sum_mul_eq_sub_sub_integral_mul (f:=f) a hy hyx
    (fun t ht => (hd t ht).differentiableAt) hc.integrableOn_Icc
  rw [←intervalIntegral.integral_of_le hyx] at ha
  change _ = f x*realPrefix a x-f y*realPrefix a y-
    (∫ t in y..x,deriv f t * realPrefix a t) at ha
  rw [ha]
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub (hI.mul_const _) hp,intervalIntegral.integral_mul_const,hf]
  ring

theorem weighted_upper_from_tails {a : ℕ→ℝ} {y x : ℝ} (hy : 0≤ y) (hyx : y≤ x)
    {f U : ℝ→ℝ} (hd : ∀ t∈Set.Icc y x,HasDerivAt f (deriv f t) t)
    (hc : ContinuousOn (deriv f) (Set.Icc y x))
    (hf : 0≤ f y) (hg : ∀ t∈Set.Icc y x,0≤ deriv f t)
    (hU : ContinuousOn U (Set.Icc y x))
    (hbound : ∀ t∈Set.Icc y x,realPrefix a x-realPrefix a t≤ U t) :
    (∑ n∈Finset.Ioc ⌊y⌋₊ ⌊x⌋₊,f n*a n) ≤
      f y*U y + ∫ t in y..x,deriv f t*U t := by
  rw [abel_upper_tail hy hyx hd hc]
  apply add_le_add (mul_le_mul_of_nonneg_left (hbound y ⟨le_rfl,hyx⟩) hf)
  refine intervalIntegral.integral_mono_on hyx ?_ ?_ (fun t ht => mul_le_mul_of_nonneg_left (hbound t ht) (hg t ht))
  · have hI : IntervalIntegrable (deriv f) volume y x :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hyx).mpr hc.integrableOn_Icc
    have hp : IntervalIntegrable (fun t => deriv f t*realPrefix a t) volume y x :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hyx).mpr
        (integrableOn_mul_sum_Icc (m:=0) a hy hc.integrableOn_Icc)
    simpa only [mul_sub] using (hI.mul_const (realPrefix a x)).sub hp
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hyx).mpr (hc.mul hU).integrableOn_Icc

end Zsqrt3Chen.HinzSieveWeightedTail

end

section
namespace Zsqrt3Chen.HinzSieveColemanIntegral
open MeasureTheory Set HinzSieveWeightedTail HinzIdealMertens
open scoped Classical Interval BigOperators

noncomputable def test (B : ℝ→ℝ) (x t : ℝ) := Real.log t/Real.log x * B t
noncomputable def tail (C x t : ℝ) := Real.log x/Real.log t - 1 + C*Real.log x/(Real.log t)^2

theorem tail_hasDerivAt {C x t : ℝ} (ht : 1< t) :
    HasDerivAt (tail C x) (-Real.log x/(t*(Real.log t)^2)-
      2*C*Real.log x/(t*(Real.log t)^3)) t := by
  have h0 := (zero_lt_one.trans ht).ne'
  have hl := (Real.log_pos ht).ne'
  have hh := Real.hasDerivAt_log h0
  unfold tail
  convert (((hasDerivAt_const t (Real.log x)).div hh hl).sub_const 1).add
    ((hasDerivAt_const t (C*Real.log x)).div (hh.pow 2) (pow_ne_zero _ hl)) using 1
  simp only [zero_mul,zero_sub,Pi.pow_apply]
  field_simp
  ring

private theorem test_hasDerivAt {B : ℝ→ℝ} {x t b : ℝ} (ht : 1< t) (hB : HasDerivAt B b t) :
    HasDerivAt (test B x) (t⁻¹/Real.log x*B t + Real.log t/Real.log x*b) t := by
  unfold test
  convert ((Real.hasDerivAt_log (zero_lt_one.trans ht).ne').div_const (Real.log x)).mul hB using 1


theorem coleman_tail_integral {B : ℝ→ℝ} {C x y : ℝ}
    (hy : 1< y) (hyx : y≤ x) (hC : 0≤ C)
    (hB : ∀ t∈Icc y x,DifferentiableAt ℝ B t)
    (hBc : ContinuousOn (deriv B) (Icc y x))
    (hB0 : 0≤ B x) (hBx : ∀ t∈Icc y x,B t≤ B x) :
    test B x y*tail C x y + (∫ t in y..x,deriv (test B x) t*tail C x t) ≤
      (∫ t in y..x,B t/(t*Real.log t)) + 2*C*B x/Real.log y := by
  let F := test B x
  let U := tail C x
  let F' (t : ℝ) := t⁻¹/Real.log x*B t + Real.log t/Real.log x*deriv B t
  let U' (t : ℝ) := -Real.log x/(t*(Real.log t)^2)-2*C*Real.log x/(t*(Real.log t)^3)
  let A (t : ℝ) := B t/(t*Real.log t)
  let E (t : ℝ) := B t/(t*(Real.log t)^2)
  let K (t : ℝ) := 1/(t*(Real.log t)^2)
  have hx := hy.trans_le hyx
  have hpos (t : ℝ) (h : t∈Icc y x) : 0< t ∧ 0< Real.log t :=
    ⟨zero_lt_one.trans (hy.trans_le h.1),Real.log_pos (hy.trans_le h.1)⟩
  have hL : ContinuousOn Real.log (Icc y x) := fun t ht =>
    (Real.continuousAt_log (hpos t ht).1.ne').continuousWithinAt
  have hBco : ContinuousOn B (Icc y x) := fun t ht => (hB t ht).continuousAt.continuousWithinAt
  have hFC : ContinuousOn F (Icc y x) := (hL.div_const _).mul hBco
  have hUC : ContinuousOn U (Icc y x) := by
    unfold U tail
    have hL2 : ContinuousOn (fun t => (Real.log t)^2) (Icc y x) := hL.pow (2:ℕ)
    exact ((continuousOn_const.div hL (fun t ht=>(hpos t ht).2.ne')).sub continuousOn_const).add
      (continuousOn_const.div hL2 (fun t ht=> pow_ne_zero 2 (hpos t ht).2.ne'))
  have hFd (t : ℝ) (ht : t∈Icc y x) : HasDerivAt F (F' t) t :=
    test_hasDerivAt (hy.trans_le ht.1) (hB t ht).hasDerivAt
  have hUd (t : ℝ) (ht : t∈Icc y x) : HasDerivAt U (U' t) t :=
    tail_hasDerivAt (hy.trans_le ht.1)
  have int_co : ∀ {f : ℝ→ℝ}, ContinuousOn f (Icc y x) → IntervalIntegrable f volume y x :=
    fun h => (intervalIntegrable_iff_integrableOn_Icc_of_le hyx).mpr h.integrableOn_Icc
  have hInv : ContinuousOn (fun t : ℝ=> t⁻¹) (Icc y x) :=
    continuousOn_id.inv₀ (fun t ht=>(hpos t ht).1.ne')
  have hF' : IntervalIntegrable F' volume y x := by
    apply int_co
    exact ((hInv.div_const _).mul hBco).add ((hL.div_const _).mul hBc)
  have hDen (n : ℕ) : ContinuousOn (fun t : ℝ=> t*(Real.log t)^n) (Icc y x) :=
    continuousOn_id.mul (hL.pow n)
  have hDen0 (n : ℕ) (t : ℝ) (ht : t∈Icc y x) : t*(Real.log t)^n≠0 :=
    mul_ne_zero (hpos t ht).1.ne' (pow_ne_zero n (hpos t ht).2.ne')
  have hU' : IntervalIntegrable U' volume y x := by
    apply int_co
    exact (continuousOn_const.div (hDen 2) (hDen0 2)).sub
      (continuousOn_const.div (hDen 3) (hDen0 3))
  have hI' := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    (by simpa only [uIcc_of_le hyx] using hFC) (by simpa only [uIcc_of_le hyx] using hUC)
    (fun t ht=> hFd t (Ioo_subset_Icc_self (by simpa [min_eq_left hyx,max_eq_right hyx] using ht)))
    (fun t ht=> hUd t (Ioo_subset_Icc_self (by simpa [min_eq_left hyx,max_eq_right hyx] using ht))) hF' hU'
  have hInt₁ : IntervalIntegrable (fun t => F' t*U t) volume y x :=
    hF'.mul_continuousOn (by simpa only [uIcc_of_le hyx] using hUC)
  have hInt₂ : IntervalIntegrable (fun t => F t*U' t) volume y x :=
    hU'.continuousOn_mul (by simpa only [uIcc_of_le hyx] using hFC)
  rw [intervalIntegral.integral_add hInt₁ hInt₂] at hI'
  have hD : (∫ t in y..x, deriv F t*U t) = ∫ t in y..x,F' t*U t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hyx] at ht
    change deriv F t*U t=_
    rw [(hFd t ht).deriv]
  have hAi : IntervalIntegrable A volume y x :=
    int_co (hBco.div (continuousOn_id.mul hL) (fun t ht=> mul_ne_zero (hpos t ht).1.ne' (hpos t ht).2.ne'))
  have hEi : IntervalIntegrable E volume y x := int_co (hBco.div (hDen 2) (hDen0 2))
  have hKi : IntervalIntegrable K volume y x := int_co (continuousOn_const.div (hDen 2) (hDen0 2))
  have hFU : (∫ t in y..x,F t*U' t) = -(∫ t in y..x,A t)-2*C*(∫ t in y..x,E t) := by
    calc
      _ = ∫ t in y..x, -A t-2*C*E t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hyx] at ht
        unfold F U' test A E
        field_simp [(Real.log_pos hx).ne',(hpos t ht).1.ne',(hpos t ht).2.ne'] <;> ring
      _ = _ := by
        have hi := intervalIntegral.integral_sub hAi.neg (hEi.const_mul (2*C))
        change (∫ t in y..x, -A t-2*C*E t) =
          (∫ t in y..x,-A t) - (∫ t in y..x,2*C*E t) at hi
        rw [hi,intervalIntegral.integral_neg,intervalIntegral.integral_const_mul]
  have hEnd : F x*U x=C*B x/Real.log x := by
    unfold F U test tail
    field_simp [(Real.log_pos hx).ne']
    ring
  have hKI : (∫ t in y..x,K t)=(Real.log y)⁻¹-(Real.log x)⁻¹ := by
    rw [←integral_inv_div_log_sq hy hx]
    apply intervalIntegral.integral_congr
    intro t ht
    unfold K
    ring
  have hEI : (∫ t in y..x,E t)≤ B x*((Real.log y)⁻¹-(Real.log x)⁻¹) := by
    rw [←hKI,←intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hyx hEi (hKi.const_mul _) (fun t ht=>?_ )
    unfold E K
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (hBx t ht) (mul_nonneg (hpos t ht).1.le (sq_nonneg _))
  change F y*U y + (∫ t in y..x,deriv F t*U t) ≤ (∫ t in y..x,A t)+_
  rw [hD]
  rw [hFU,hEnd] at hI'
  have hPos : 0≤ C*B x/Real.log x := div_nonneg (mul_nonneg hC hB0) (Real.log_pos hx).le
  have hP : 2*C*(∫ t in y..x,E t)≤2*(C*B x/Real.log y)-2*(C*B x/Real.log x) := by
    refine (mul_le_mul_of_nonneg_left hEI (by positivity : 0≤2*C)).trans_eq ?_
    ring
  have hend (t : ℝ) : 2*(C*B x/Real.log t)=2*C*B x/Real.log t := by ring
  rw [hend y] at hP
  linarith only [hI',hP,hPos]

theorem coleman_weighted_discrete {a : ℕ→ℝ} {B : ℝ→ℝ} {C x y : ℝ}
    (hy : 1< y) (hyx : y≤ x) (hC : 0≤ C)
    (hB : ∀ t∈Icc y x,DifferentiableAt ℝ B t)
    (hBc : ContinuousOn (deriv B) (Icc y x))
    (hB0 : ∀ t∈Icc y x,0≤ B t) (hBx : ∀ t∈Icc y x,B t≤ B x)
    (hBd : ∀ t∈Icc y x,0≤ deriv B t)
    (hbound : ∀ t∈Icc y x,realPrefix a x-realPrefix a t≤ tail C x t) :
    (∑ n∈Finset.Ioc ⌊y⌋₊ ⌊x⌋₊,test B x n*a n) ≤
      (∫ t in y..x,B t/(t*Real.log t)) + 2*C*B x/Real.log y := by
  have hx := hy.trans_le hyx
  have hpos (t : ℝ) (h : t∈Icc y x) : 0< t ∧ 0< Real.log t :=
    ⟨zero_lt_one.trans (hy.trans_le h.1),Real.log_pos (hy.trans_le h.1)⟩
  have hD (t : ℝ) (ht : t∈Icc y x) :=
    test_hasDerivAt (hy.trans_le ht.1) (hB t ht).hasDerivAt (x:=x)
  have hL : ContinuousOn Real.log (Icc y x) := fun t ht =>
    (Real.continuousAt_log (hpos t ht).1.ne').continuousWithinAt
  have hBco : ContinuousOn B (Icc y x) := fun t ht => (hB t ht).continuousAt.continuousWithinAt
  have hInv : ContinuousOn (fun t : ℝ=> t⁻¹) (Icc y x) :=
    continuousOn_id.inv₀ (fun t ht=>(hpos t ht).1.ne')
  have hDco : ContinuousOn (deriv (test B x)) (Icc y x) :=
    (((hInv.div_const _).mul hBco).add ((hL.div_const _).mul hBc)).congr
      (fun t ht=>(hD t ht).deriv)
  have hTco : ContinuousOn (tail C x) (Icc y x) := by
    unfold tail
    have hL2 : ContinuousOn (fun t => (Real.log t)^2) (Icc y x) := hL.pow (2:ℕ)
    exact ((continuousOn_const.div hL (fun t ht=>(hpos t ht).2.ne')).sub continuousOn_const).add
      (continuousOn_const.div hL2 (fun t ht=> pow_ne_zero 2 (hpos t ht).2.ne'))
  have hFy : 0≤ test B x y := by
    unfold test
    exact mul_nonneg (div_nonneg (Real.log_pos hy).le (Real.log_pos hx).le) (hB0 _ ⟨le_rfl,hyx⟩)
  have hF' (t : ℝ) (ht : t∈Icc y x) : 0≤ deriv (test B x) t := by
    rw [(hD t ht).deriv]
    exact add_nonneg (mul_nonneg (div_nonneg (inv_nonneg.mpr (hpos t ht).1.le) (Real.log_pos hx).le)
      (hB0 t ht)) (mul_nonneg (div_nonneg (hpos t ht).2.le (Real.log_pos hx).le) (hBd t ht))
  exact (weighted_upper_from_tails (zero_lt_one.trans hy).le hyx (fun t ht=>(hD t ht).differentiableAt.hasDerivAt)
    hDco hFy hF' hTco hbound).trans (coleman_tail_integral hy hyx hC hB hBc (hB0 _ ⟨hyx,le_rfl⟩) hBx)

end Zsqrt3Chen.HinzSieveColemanIntegral

end
