import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part084
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part023
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part036
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part028
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part025
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

section
namespace GoldbachDot.HinzMitsuiMertens
open Filter Set HinzDivisorMoment HinzVaughan GoldenDirectSieve HinzMitsuiUnweightedSector
open scoped Topology BigOperators Classical
noncomputable section

private theorem tendsto_half : Tendsto (fun x : ℝ=>x/2) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (2*b)] with x hx
  change b≤x/2
  linarith

private theorem tendsto_log_ratio_half :
    Tendsto (fun x : ℝ=>Real.log x/Real.log (x/2)) atTop (𝓝 1) := by
  have h0 := tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_half)
  have hl : Tendsto (fun x : ℝ=>1+Real.log 2*(Real.log (x/2))⁻¹) atTop (𝓝 1) := by
    simpa using (h0.const_mul (Real.log 2)).const_add 1
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (2:ℝ)] with x hx
  have hx0 : 0<x := by linarith
  have hL : 0<Real.log (x/2) := Real.log_pos (by linarith)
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

theorem strictProduct_sandwich {x : ℝ} (hx : 0<x) :
    mertensProduct x ≤ (∏ p∈lemma2SmallPrimes x,(1-(normI p)⁻¹)) ∧
    (∏ p∈lemma2SmallPrimes x,(1-(normI p)⁻¹))≤mertensProduct (x/2) := by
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
      exact ((mem_bounded (by positivity : 0≤x/2)).1 hpB).2.trans_lt (by linarith)
    · exact fun p hp=>(golden_local_factor_range ((mem_lemma2SmallPrimes hx.le).1 hp).1).1
    · exact fun p hp _=>(golden_local_factor_range ((mem_lemma2SmallPrimes hx.le).1 hp).1).2

 
theorem golden_mertens_product_lemma2 {r s : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    Tendsto (fun x : ℝ=>Real.log x * ∏ p∈lemma2SmallPrimes x,(1-(normI p)⁻¹)) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant)/idealDensity r s)) := by
  have hM := golden_mertens_product_limit ht hn hr
  have hhalf := tendsto_log_ratio_half.mul (hM.comp tendsto_half)
  have hU : Tendsto (fun x : ℝ=>Real.log x*mertensProduct (x/2)) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant)/idealDensity r s)) := by
    rw [one_mul] at hhalf
    apply hhalf.congr'
    filter_upwards [eventually_gt_atTop (2:ℝ)] with x hx
    have hL : 0<Real.log (x/2) := Real.log_pos (by linarith)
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
end GoldbachDot.HinzMitsuiMertens

end

section
namespace GoldbachDot.HinzMitsuiMertens
open Filter Set HinzDivisorMoment HinzVaughan GoldenDirectSieve HinzMitsuiUnweightedSector
open HinzSwitch UniqueFactorizationMonoid GoldenTypeI HinzDivisorEnergy
open scoped Topology BigOperators Classical
noncomputable section

 
set_option maxHeartbeats 1800000 in
def directSieveDensity (ξ : GZ) (z : ℝ) : ℝ :=
  ∏ p∈(lemma2SmallPrimes z).filter (fun p=>IsCoprime p (prin ξ)),badEulerFactor p

set_option maxHeartbeats 1800000 in
private theorem local_euler_identity (p : Id) (hp : Prime p) :
    badEulerFactor p * neutralEulerFactor p = 1-(normI p)⁻¹ := by
  have h := HinzTotientCharge.three_le_norm hp
  rw [badEulerFactor,neutralEulerFactor,ite_eq_left hp]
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
theorem density_exact_factorization {ξ : GZ} (hξ : ξ≠0) {z : ℝ} (hz : 0≤z) :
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
  change ((∏ p∈S.filter (fun p=>IsCoprime p (prin ξ)),badEulerFactor p) *
    (∏ p∈S,neutralEulerFactor p) *
    (∏ p∈S∩excludedPrimeIdeals ξ,badEulerFactor p))=_
  rw [hB,mul_right_comm,Finset.prod_filter_mul_prod_filter_not,←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun p hp=>local_euler_identity p (hP p hp))

set_option maxHeartbeats 1800000 in
private theorem neutral_prefix_le {r s : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (S : Finset Id) :
    (∏ p∈S,neutralEulerFactor p)≤neutralEulerConstant := by
  have he : Real.exp (∑ p∈S,Real.log (neutralEulerFactor p))=∏ p∈S,neutralEulerFactor p := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl (fun p _=>Real.exp_log (zero_lt_one.trans_le (one_le_neutralEulerFactor p)))
  rw [neutralEulerConstant,←he]
  exact Real.exp_le_exp.mpr ((neutralEuler_log_summable ht hn hr).sum_le_tsum S
    (fun p _=>Real.log_nonneg (one_le_neutralEulerFactor p)))

set_option maxHeartbeats 1800000 in
theorem absent_bad_term_bound {ξ : GZ} (hξ : ξ≠0) {z x : ℝ}
    (hz : 0<z) (hNx : normI (prin ξ)≤x) :
    (∑ p∈excludedPrimeIdeals ξ\(lemma2SmallPrimes z∩excludedPrimeIdeals ξ),(normI p)⁻¹)
      ≤ Real.log x/(Real.log 3*z) := by
  let S := excludedPrimeIdeals ξ
  let D := S\(lemma2SmallPrimes z∩S)
  have h3 : 0<Real.log 3 := Real.log_pos (by norm_num)
  have hp (p : Id) (hp : p∈S) : Prime p :=
    prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
  have hx0 : 0<normI (prin ξ) := zero_lt_one.trans_le (normI_ge_one (prin_ne hξ))
  have hcard : (S.card:ℝ)≤Real.log x/Real.log 3 := by
    apply (le_div_iff₀ h3).mpr
    exact (excludedPrimeIdeals_card hξ).trans (Real.log_le_log hx0 hNx)
  calc
    _ ≤ ∑ _p∈D,z⁻¹ := by
      apply Finset.sum_le_sum
      intro p hmem
      obtain ⟨hmemS,hmemD⟩ := Finset.mem_sdiff.mp hmem
      have hn : z≤normI p := le_of_not_gt (fun h=>hmemD (Finset.mem_inter.mpr
        ⟨(mem_lemma2SmallPrimes hz.le).2 ⟨hp p hmemS,h⟩,hmemS⟩))
      exact inv_anti₀ hz hn
    _ = (D.card:ℝ)*z⁻¹ := by simp
    _ ≤ (S.card:ℝ)*z⁻¹ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card (Finset.sdiff_subset : D⊆S)) (inv_nonneg.mpr hz.le)
    _ ≤ (Real.log x/Real.log 3)*z⁻¹ := mul_le_mul_of_nonneg_right hcard (inv_nonneg.mpr hz.le)
    _ = _ := by ring

set_option maxHeartbeats 1800000 in
private theorem absent_bad_product_lower {ξ : GZ} (hξ : ξ≠0) {z x : ℝ}
    (hz : 0<z) (hNx : normI (prin ξ)≤x) :
    Real.exp (-3*(Real.log x/(Real.log 3*z))) ≤
      ∏ p∈excludedPrimeIdeals ξ\(lemma2SmallPrimes z∩excludedPrimeIdeals ξ),badEulerFactor p := by
  let D := excludedPrimeIdeals ξ\(lemma2SmallPrimes z∩excludedPrimeIdeals ξ)
  have hP (p : Id) (hp : p∈D) : Prime p :=
    prime_of_normalized_factor p (Multiset.mem_toFinset.mp (Finset.mem_sdiff.mp hp).1)
  let P := ∏ p∈D,badEulerFactor p
  have hPos : 0<P := Finset.prod_pos (fun p hp=>badEulerFactor_pos (hP p hp))
  change _≤P
  rw [←Real.exp_log hPos]
  apply Real.exp_le_exp.mpr
  unfold P
  rw [Real.log_prod (fun p hp=>(badEulerFactor_pos (hP p hp)).ne')]
  calc
    _ ≤ -3*(∑ p∈D,(normI p)⁻¹) := by linarith [absent_bad_term_bound hξ hz hNx]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun p hp=>by
        simpa only [neg_mul,div_eq_mul_inv] using log_badEulerFactor_lower (hP p hp))

 


set_option maxHeartbeats 1800000 in
theorem direct_density_lower {r s x z : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (hr : 1<r) {ξ : GZ} (hξ : ξ≠0) (hz : 0<z) (hNx : normI (prin ξ)≤x) :
    Real.exp (-3*(Real.log x/(Real.log 3*z))) *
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
  let e := Real.exp (-3*(Real.log x/(Real.log 3*z)))
  let C := neutralEulerConstant
  have h1 : F*T*E=V := density_exact_factorization hξ hz.le
  have h2 : T≤C := neutral_prefix_le ht hn hr S
  have h3 : e≤M := absent_bad_product_lower hξ hz hNx
  have h4 : M*E=badEulerProduct ξ := Finset.prod_sdiff (Finset.inter_subset_right :
    S∩excludedPrimeIdeals ξ ⊆ excludedPrimeIdeals ξ)
  have hE : 0≤E := by
    unfold E
    exact Finset.prod_nonneg (fun p hp=>(badEulerFactor_pos
      (((mem_lemma2SmallPrimes hz.le).1 (Finset.mem_inter.mp hp).1).1)).le)
  have hF : 0≤F := by
    unfold F directSieveDensity
    exact Finset.prod_nonneg (fun p hp=>(badEulerFactor_pos
      (((mem_lemma2SmallPrimes hz.le).1 (Finset.mem_filter.mp hp).1).1)).le)
  have hp : 0<C*badEulerProduct ξ :=
    mul_pos neutralEulerConstant_pos ((Real.exp_pos _).trans_le (badEulerProduct_lower ξ))
  change e*V*(C*badEulerProduct ξ)⁻¹≤F
  rw [←div_eq_mul_inv]
  apply (div_le_iff₀ hp).mpr
  rw [←h1,←h4]
  have hte : e*T≤M*C := mul_le_mul h3 h2 (by
    unfold T
    exact Finset.prod_nonneg (fun p _=>zero_le_one.trans (one_le_neutralEulerFactor p)))
    ((Real.exp_pos _).trans_le h3).le
  calc
    _ = e*T*(F*E) := by ring
    _ ≤ M*C*(F*E) := mul_le_mul_of_nonneg_right hte (mul_nonneg hF hE)
    _ = _ := by ring

end
end GoldbachDot.HinzMitsuiMertens

end

section
namespace GoldbachDot.HinzMitsuiMertens
open Filter Set HinzDivisorMoment HinzVaughan GoldenDirectSieve HinzMitsuiUnweightedSector
open HinzSwitch GoldenTypeI
open scoped Topology BigOperators Classical
noncomputable section

 


theorem direct_density_power_uniform {r s a ε : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (ha : 0<a) (hε : 0<ε) :
    ∃ X₀ : ℝ, 1<X₀ ∧ ∀ x≥X₀, ∀ ξ : GZ, ξ≠0 → normI (prin ξ)≤x →
      (1-ε)*(Real.exp (-Real.eulerMascheroniConstant)/idealDensity r s)*
        paperSwitchSingularFactor ξ ≤ Real.log (x^a)*directSieveDensity ξ (x^a) := by
  let K := Real.exp (-Real.eulerMascheroniConstant)/idealDensity r s
  have hK : 0<K := div_pos (Real.exp_pos _) (switch_idealDensity_pos hn hr)
  have hR := (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero
  have hR' : Tendsto (fun x : ℝ=> -(3/Real.log 3)*(Real.log x/x^a)) atTop (𝓝 0) := by
    simpa using hR.const_mul (-(3/Real.log 3))
  have hE : Tendsto (fun x : ℝ=>Real.exp (-3*(Real.log x/(Real.log 3*x^a)))) atTop (𝓝 1) := by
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
  change Tendsto (fun x : ℝ=>Real.exp (-3*(Real.log x/(Real.log 3*x^a)))*
    (Real.log (x^a)*(∏ p∈lemma2SmallPrimes (x^a),(1-(normI p)⁻¹)))) atTop (𝓝 K) at h
  have hsm : (1-ε)*K<K := by nlinarith [mul_pos hε hK]
  obtain ⟨A,hA⟩ := eventually_atTop.1 (h.eventually (Ioi_mem_nhds hsm))
  refine ⟨max A 2,(by norm_num : (1:ℝ)<2).trans_le (le_max_right _ _),?_⟩
  intro x hx ξ hξ hxN
  have hx' : 1<x := (by norm_num : (1:ℝ)<2).trans_le ((le_max_right A 2).trans hx)
  have hZ : 1<x^a := Real.one_lt_rpow hx' ha
  have hlog : 0<Real.log (x^a) := Real.log_pos hZ
  have hB := hA x ((le_max_left A 2).trans hx)
  have hD := direct_density_lower ht hn hr hξ (zero_lt_one.trans hZ) hxN
  have hS := paperSwitchSingularFactor_pos ξ
  calc
    _ ≤ (Real.exp (-3*(Real.log x/(Real.log 3*x^a)))*
      (Real.log (x^a)*(∏ p∈lemma2SmallPrimes (x^a),(1-(normI p)⁻¹))))*
      paperSwitchSingularFactor ξ := mul_le_mul_of_nonneg_right
        (show (1-ε)*K≤_ from le_of_lt hB) hS.le
    _ = Real.log (x^a)*(Real.exp (-3*(Real.log x/(Real.log 3*x^a)))*
      (∏ p∈lemma2SmallPrimes (x^a),(1-(normI p)⁻¹))*paperSwitchSingularFactor ξ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD hlog.le

end
end GoldbachDot.HinzMitsuiMertens

end

section
namespace GoldbachDot.HinzSieveWeightedTail
open MeasureTheory HinzIdealMertens
open scoped Classical BigOperators Interval

 
theorem abel_upper_tail {a : ℕ→ℝ} {y x : ℝ} (hy : 0≤y) (hyx : y≤x)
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
    (fun t ht=>hd t (by rwa [Set.uIcc_of_le hyx] at ht)) hI
  have ha := sum_mul_eq_sub_sub_integral_mul (f:=f) a hy hyx
    (fun t ht => (hd t ht).differentiableAt) hc.integrableOn_Icc
  rw [←intervalIntegral.integral_of_le hyx] at ha
  change _ = f x*realPrefix a x-f y*realPrefix a y-
    (∫ t in y..x,deriv f t * realPrefix a t) at ha
  rw [ha]
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub (hI.mul_const _) hp,intervalIntegral.integral_mul_const,hf]
  ring

theorem weighted_upper_from_tails {a : ℕ→ℝ} {y x : ℝ} (hy : 0≤y) (hyx : y≤x)
    {f U : ℝ→ℝ} (hd : ∀ t∈Set.Icc y x,HasDerivAt f (deriv f t) t)
    (hc : ContinuousOn (deriv f) (Set.Icc y x))
    (hf : 0≤f y) (hg : ∀ t∈Set.Icc y x,0≤deriv f t)
    (hU : ContinuousOn U (Set.Icc y x))
    (hbound : ∀ t∈Set.Icc y x,realPrefix a x-realPrefix a t≤U t) :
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

end GoldbachDot.HinzSieveWeightedTail

end

section
namespace GoldbachDot.HinzSieveColemanIntegral
open MeasureTheory Set HinzSieveWeightedTail HinzIdealMertens
open scoped Classical Interval BigOperators

noncomputable def test (B : ℝ→ℝ) (x t : ℝ) := Real.log t/Real.log x * B t
noncomputable def tail (C x t : ℝ) := Real.log x/Real.log t - 1 + C*Real.log x/(Real.log t)^2

theorem tail_hasDerivAt {C x t : ℝ} (ht : 1<t) :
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

private theorem test_hasDerivAt {B : ℝ→ℝ} {x t b : ℝ} (ht : 1<t) (hB : HasDerivAt B b t) :
    HasDerivAt (test B x) (t⁻¹/Real.log x*B t + Real.log t/Real.log x*b) t := by
  unfold test
  convert ((Real.hasDerivAt_log (zero_lt_one.trans ht).ne').div_const (Real.log x)).mul hB using 1

 

theorem coleman_tail_integral {B : ℝ→ℝ} {C x y : ℝ}
    (hy : 1<y) (hyx : y≤x) (hC : 0≤C)
    (hB : ∀ t∈Icc y x,DifferentiableAt ℝ B t)
    (hBc : ContinuousOn (deriv B) (Icc y x))
    (hB0 : 0≤B x) (hBx : ∀ t∈Icc y x,B t≤B x) :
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
  have hpos (t : ℝ) (h : t∈Icc y x) : 0<t ∧ 0<Real.log t :=
    ⟨zero_lt_one.trans (hy.trans_le h.1),Real.log_pos (hy.trans_le h.1)⟩
  have hL : ContinuousOn Real.log (Icc y x) := fun t ht =>
    (Real.continuousAt_log (hpos t ht).1.ne').continuousWithinAt
  have hBco : ContinuousOn B (Icc y x) := fun t ht => (hB t ht).continuousAt.continuousWithinAt
  have hFC : ContinuousOn F (Icc y x) := (hL.div_const _).mul hBco
  have hUC : ContinuousOn U (Icc y x) := by
    unfold U tail
    have hL2 : ContinuousOn (fun t => (Real.log t)^2) (Icc y x) := hL.pow (2:ℕ)
    exact ((continuousOn_const.div hL (fun t ht=>(hpos t ht).2.ne')).sub continuousOn_const).add
      (continuousOn_const.div hL2 (fun t ht=>pow_ne_zero 2 (hpos t ht).2.ne'))
  have hFd (t : ℝ) (ht : t∈Icc y x) : HasDerivAt F (F' t) t :=
    test_hasDerivAt (hy.trans_le ht.1) (hB t ht).hasDerivAt
  have hUd (t : ℝ) (ht : t∈Icc y x) : HasDerivAt U (U' t) t :=
    tail_hasDerivAt (hy.trans_le ht.1)
  have int_co : ∀ {f : ℝ→ℝ}, ContinuousOn f (Icc y x) → IntervalIntegrable f volume y x :=
    fun h => (intervalIntegrable_iff_integrableOn_Icc_of_le hyx).mpr h.integrableOn_Icc
  have hInv : ContinuousOn (fun t : ℝ=>t⁻¹) (Icc y x) :=
    continuousOn_id.inv₀ (fun t ht=>(hpos t ht).1.ne')
  have hF' : IntervalIntegrable F' volume y x := by
    apply int_co
    exact ((hInv.div_const _).mul hBco).add ((hL.div_const _).mul hBc)
  have hDen (n : ℕ) : ContinuousOn (fun t : ℝ=>t*(Real.log t)^n) (Icc y x) :=
    continuousOn_id.mul (hL.pow n)
  have hDen0 (n : ℕ) (t : ℝ) (ht : t∈Icc y x) : t*(Real.log t)^n≠0 :=
    mul_ne_zero (hpos t ht).1.ne' (pow_ne_zero n (hpos t ht).2.ne')
  have hU' : IntervalIntegrable U' volume y x := by
    apply int_co
    exact (continuousOn_const.div (hDen 2) (hDen0 2)).sub
      (continuousOn_const.div (hDen 3) (hDen0 3))
  have hI' := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    (by simpa only [uIcc_of_le hyx] using hFC) (by simpa only [uIcc_of_le hyx] using hUC)
    (fun t ht=>hFd t (Ioo_subset_Icc_self (by simpa [min_eq_left hyx,max_eq_right hyx] using ht)))
    (fun t ht=>hUd t (Ioo_subset_Icc_self (by simpa [min_eq_left hyx,max_eq_right hyx] using ht))) hF' hU'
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
    int_co (hBco.div (continuousOn_id.mul hL) (fun t ht=>mul_ne_zero (hpos t ht).1.ne' (hpos t ht).2.ne'))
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
  have hEI : (∫ t in y..x,E t)≤B x*((Real.log y)⁻¹-(Real.log x)⁻¹) := by
    rw [←hKI,←intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hyx hEi (hKi.const_mul _) (fun t ht=>?_ )
    unfold E K
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (hBx t ht) (mul_nonneg (hpos t ht).1.le (sq_nonneg _))
  change F y*U y + (∫ t in y..x,deriv F t*U t) ≤ (∫ t in y..x,A t)+_
  rw [hD]
  rw [hFU,hEnd] at hI'
  have hPos : 0≤C*B x/Real.log x := div_nonneg (mul_nonneg hC hB0) (Real.log_pos hx).le
  have hP : 2*C*(∫ t in y..x,E t)≤2*(C*B x/Real.log y)-2*(C*B x/Real.log x) := by
    refine (mul_le_mul_of_nonneg_left hEI (by positivity : 0≤2*C)).trans_eq ?_
    ring
  have hend (t : ℝ) : 2*(C*B x/Real.log t)=2*C*B x/Real.log t := by ring
  rw [hend y] at hP
  linarith only [hI',hP,hPos]

theorem coleman_weighted_discrete {a : ℕ→ℝ} {B : ℝ→ℝ} {C x y : ℝ}
    (hy : 1<y) (hyx : y≤x) (hC : 0≤C)
    (hB : ∀ t∈Icc y x,DifferentiableAt ℝ B t)
    (hBc : ContinuousOn (deriv B) (Icc y x))
    (hB0 : ∀ t∈Icc y x,0≤B t) (hBx : ∀ t∈Icc y x,B t≤B x)
    (hBd : ∀ t∈Icc y x,0≤deriv B t)
    (hbound : ∀ t∈Icc y x,realPrefix a x-realPrefix a t≤tail C x t) :
    (∑ n∈Finset.Ioc ⌊y⌋₊ ⌊x⌋₊,test B x n*a n) ≤
      (∫ t in y..x,B t/(t*Real.log t)) + 2*C*B x/Real.log y := by
  have hx := hy.trans_le hyx
  have hpos (t : ℝ) (h : t∈Icc y x) : 0<t ∧ 0<Real.log t :=
    ⟨zero_lt_one.trans (hy.trans_le h.1),Real.log_pos (hy.trans_le h.1)⟩
  have hD (t : ℝ) (ht : t∈Icc y x) :=
    test_hasDerivAt (hy.trans_le ht.1) (hB t ht).hasDerivAt (x:=x)
  have hL : ContinuousOn Real.log (Icc y x) := fun t ht =>
    (Real.continuousAt_log (hpos t ht).1.ne').continuousWithinAt
  have hBco : ContinuousOn B (Icc y x) := fun t ht => (hB t ht).continuousAt.continuousWithinAt
  have hInv : ContinuousOn (fun t : ℝ=>t⁻¹) (Icc y x) :=
    continuousOn_id.inv₀ (fun t ht=>(hpos t ht).1.ne')
  have hDco : ContinuousOn (deriv (test B x)) (Icc y x) :=
    (((hInv.div_const _).mul hBco).add ((hL.div_const _).mul hBc)).congr
      (fun t ht=>(hD t ht).deriv)
  have hTco : ContinuousOn (tail C x) (Icc y x) := by
    unfold tail
    have hL2 : ContinuousOn (fun t => (Real.log t)^2) (Icc y x) := hL.pow (2:ℕ)
    exact ((continuousOn_const.div hL (fun t ht=>(hpos t ht).2.ne')).sub continuousOn_const).add
      (continuousOn_const.div hL2 (fun t ht=>pow_ne_zero 2 (hpos t ht).2.ne'))
  have hFy : 0≤test B x y := by
    unfold test
    exact mul_nonneg (div_nonneg (Real.log_pos hy).le (Real.log_pos hx).le) (hB0 _ ⟨le_rfl,hyx⟩)
  have hF' (t : ℝ) (ht : t∈Icc y x) : 0≤deriv (test B x) t := by
    rw [(hD t ht).deriv]
    exact add_nonneg (mul_nonneg (div_nonneg (inv_nonneg.mpr (hpos t ht).1.le) (Real.log_pos hx).le)
      (hB0 t ht)) (mul_nonneg (div_nonneg (hpos t ht).2.le (Real.log_pos hx).le) (hBd t ht))
  exact (weighted_upper_from_tails (zero_lt_one.trans hy).le hyx (fun t ht=>(hD t ht).differentiableAt.hasDerivAt)
    hDco hFy hF' hTco hbound).trans (coleman_tail_integral hy hyx hC hB hBc (hB0 _ ⟨hyx,le_rfl⟩) hBx)

end GoldbachDot.HinzSieveColemanIntegral

end
