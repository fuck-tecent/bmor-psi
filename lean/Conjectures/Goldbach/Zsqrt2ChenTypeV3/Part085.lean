import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part084
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part023
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part036
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part028
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part025
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

section
namespace RootTwoDot.HinzMitsuiMertens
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
    (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) :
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
end RootTwoDot.HinzMitsuiMertens

end

section
namespace RootTwoDot.HinzMitsuiMertens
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
  exact bad_mul_neutral hp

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
    (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) (S : Finset Id) :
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
      ≤ Real.log x/(Real.log 2*z) := by
  let S := excludedPrimeIdeals ξ
  let D := S\(lemma2SmallPrimes z∩S)
  have h3 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hp (p : Id) (hp : p∈S) : Prime p :=
    prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
  have hx0 : 0<normI (prin ξ) := zero_lt_one.trans_le (normI_ge_one (prin_ne hξ))
  have hcard : (S.card:ℝ)≤Real.log x/Real.log 2 := by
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
    _ ≤ (Real.log x/Real.log 2)*z⁻¹ := mul_le_mul_of_nonneg_right hcard (inv_nonneg.mpr hz.le)
    _ = _ := by ring

set_option maxHeartbeats 1800000 in
private theorem absent_bad_product_lower {ξ : GZ} (hξ : ξ≠0) {z x : ℝ}
    (hz : 0<z) (hNx : normI (prin ξ)≤x) :
    Real.exp (-3*(Real.log x/(Real.log 2*z))) ≤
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
theorem direct_density_lower {r s x z : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (hr : 1<r) {ξ : GZ} (hξ : ξ≠0) (hz : 0<z) (hNx : normI (prin ξ)≤x) :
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
end RootTwoDot.HinzMitsuiMertens

end

section
namespace RootTwoDot.HinzMitsuiMertens
open Filter Set HinzDivisorMoment HinzVaughan GoldenDirectSieve HinzMitsuiUnweightedSector
open HinzSwitch GoldenTypeI
open scoped Topology BigOperators Classical
noncomputable section




theorem direct_density_power_uniform {r s a ε : ℝ}
    (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) (ha : 0<a) (hε : 0<ε) :
    ∃ X₀ : ℝ, 1<X₀ ∧ ∀ x≥X₀, ∀ ξ : GZ, ξ≠0 → normI (prin ξ)≤x →
      (1-ε)*(Real.exp (-Real.eulerMascheroniConstant)/idealDensity r s)*
        paperSwitchSingularFactor ξ ≤ Real.log (x^a)*directSieveDensity ξ (x^a) := by
  let K := Real.exp (-Real.eulerMascheroniConstant)/idealDensity r s
  have hK : 0<K := div_pos (Real.exp_pos _) (switch_idealDensity_pos hn hr)
  have hR := (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero
  have hR' : Tendsto (fun x : ℝ=> -(3/Real.log 2)*(Real.log x/x^a)) atTop (𝓝 0) := by
    simpa using hR.const_mul (-(3/Real.log 2))
  have hE : Tendsto (fun x : ℝ=>Real.exp (-3*(Real.log x/(Real.log 2*x^a)))) atTop (𝓝 1) := by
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
  change Tendsto (fun x : ℝ=>Real.exp (-3*(Real.log x/(Real.log 2*x^a)))*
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
    _ ≤ (Real.exp (-3*(Real.log x/(Real.log 2*x^a)))*
      (Real.log (x^a)*(∏ p∈lemma2SmallPrimes (x^a),(1-(normI p)⁻¹))))*
      paperSwitchSingularFactor ξ := mul_le_mul_of_nonneg_right
        (show (1-ε)*K≤_ from le_of_lt hB) hS.le
    _ = Real.log (x^a)*(Real.exp (-3*(Real.log x/(Real.log 2*x^a)))*
      (∏ p∈lemma2SmallPrimes (x^a),(1-(normI p)⁻¹))*paperSwitchSingularFactor ξ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD hlog.le

end
end RootTwoDot.HinzMitsuiMertens

end
