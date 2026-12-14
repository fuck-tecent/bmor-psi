import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part073
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part074
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part076
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part081
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part082
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part069

/-! Combine the raw score, progression remainders and switched estimate. -/

section
namespace RootTwoDot.HinzWeightedFinalBridge
open GoldenTypeI GoldenDirectSieve HinzDeweightMeasures HinzScalarPrimeInputs
  HinzVaughan HinzDivisorMoment
open scoped Classical BigOperators

theorem balanced_direct_AP_remainders (pnt : UnitPrimePNT) :
    ∃ X₀ : ℝ, 1<X₀ ∧ ∀ {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (_hr1 : 1<r)
      (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ),
      let W := σ r ξ
      let H := σ s ξ
      let x := W*H
      let Iξ := paperIntegral W H/(2*Real.log r)
      X₀≤x → W+H≤4*Real.sqrt x →
      lemma2R₀ ht hn ξ hr hs Iξ 147 (lemma2PaperZ x) ⊤ +
        (∑ p∈lemma2PaperPrimes ξ x,lemma2R₀ ht hn ξ hr hs Iξ 147 (lemma2PaperZ x) p) ≤
          lemmaOneConstant*x/(lemma2L x)^3 :=
  balanced_direct_AP_remainders_of_primeSW HinzPerronBoxCoordinates.nonprincipalPrimeSW_verified pnt

theorem balanced_direct_AP_remainders_verified :
    ∃ X₀ : ℝ, 1<X₀ ∧ ∀ {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (_hr1 : 1<r)
      (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ),
      let W := σ r ξ
      let H := σ s ξ
      let x := W*H
      let Iξ := paperIntegral W H/(2*Real.log r)
      X₀≤x → W+H≤4*Real.sqrt x →
      lemma2R₀ ht hn ξ hr hs Iξ 147 (lemma2PaperZ x) ⊤ +
        (∑ p∈lemma2PaperPrimes ξ x,lemma2R₀ ht hn ξ hr hs Iξ 147 (lemma2PaperZ x) p) ≤
          lemmaOneConstant*x/(lemma2L x)^3 := balanced_direct_AP_remainders HinzPerronBoxCoordinates.unitPrimePNT_verified

end RootTwoDot.HinzWeightedFinalBridge

end

section
namespace RootTwoDot.HinzWeightedFinalBridge
open GoldenTypeI GoldenDirectSieve HinzSwitch HinzDirectEligibleBox HinzDeweightMeasures
  HinzVaughan HinzDivisorMoment HinzDivisorEnergy HinzMitsuiUnweightedSector Filter
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 1800000 in
def BalancedRawRosserRow {r s : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (raw : GZ→ℝ→ℝ) : Prop :=
  ∃ X₀ : ℝ, 1<X₀ ∧ ∀ (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (_hSafe : Safe ξ),
    let W := σ r ξ
    let H := σ s ξ
    let x := W*H
    let I := paperIntegral W H/(2*Real.log r)
    let z := lemma2PaperZ x
    let S := directComplementSifted ht hn ξ hr hs z
    X₀≤x → W+H≤4*Real.sqrt x →
      I*raw ξ x -
        (lemma2R₀ ht hn ξ hr hs I 147 z ⊤+
          (∑ p∈lemma2PaperPrimes ξ x,lemma2R₀ ht hn ξ hr hs I 147 z p)/2) ≤
        (S.card:ℝ) - (∑ p∈lemma2PaperPrimes ξ x,(((S.filter (fun β=>p∣prin β)).card):ℝ))/2

set_option maxHeartbeats 1800000 in
theorem direct_R₀_nonneg {r s : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (I z A : ℝ) (q : Id) :
    0≤lemma2R₀ ht hn ξ hr hs I A z q := by
  unfold lemma2R₀
  exact Finset.sum_nonneg (fun a _=>mul_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤3) _) (abs_nonneg _))



set_option maxHeartbeats 1800000 in
theorem direct_AP_relative_eventually {r s C δ : ℝ} (hn : r*s= -1) (hr : 1<r)
    (hC : 0≤C) (hδ : 0<δ) :
    ∀ᶠ x : ℝ in atTop, ∀ ξ : GZ,
      C*x/(lemma2L x)^3≤δ*finalScale r s ξ x := by
  let K := neutralEulerConstant⁻¹/(idealDensity r s*Real.log (r^2))
  have hP : 0<Real.log (r^2) := Real.log_pos (by nlinarith)
  have hκ := switch_idealDensity_pos hn hr
  have hK : 0<K := div_pos (inv_pos.mpr neutralEulerConstant_pos) (mul_pos hκ hP)
  have hδK := mul_pos hδ hK
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (C/(δ*K))),
    eventually_gt_atTop (1:ℝ)] with x hx hx1 ξ
  let g := x/(Real.log x)^2
  have hx0 := zero_lt_one.trans hx1
  have hL := Real.log_pos hx1
  have hg : 0≤g := div_nonneg hx0.le (sq_nonneg _)
  have hLog : C/(Real.log x)≤δ*K := by
    apply (div_le_iff₀ hL).mpr
    exact ((div_le_iff₀ hδK).mp hx).trans_eq (mul_comm _ _)
  have hTK : K*g≤finalScale r s ξ x := by
    unfold finalScale K
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (singularFactor_uniform_lower ξ) (mul_pos hκ hP).le) hg
  calc
    _ ≤ C*x/(Real.log x)^3 := by
      unfold lemma2L
      apply div_le_div_of_nonneg_left (mul_nonneg hC hx0.le) (pow_pos hL _)
      exact pow_le_pow_left₀ hL.le (by linarith) _
    _ = (C/(Real.log x))*g := by unfold g; field_simp [hL.ne']
    _ ≤ (δ*K)*g := mul_le_mul_of_nonneg_right hLog hg
    _ = δ*(K*g) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hTK hδ.le




set_option maxHeartbeats 1800000 in
theorem balancedWeightedLower_of_raw {r s : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (hr : 1<r) {raw : GZ→ℝ→ℝ}
    (hraw : BalancedRawRosserLower r s raw)
    (hrow : BalancedRawRosserRow ht hn raw) :
    BalancedDirectWeightedLower ht hn := by
  obtain ⟨Xr,hXr,hr'⟩ := hraw
  obtain ⟨Xrow,hXrow,hrow'⟩ := hrow
  obtain ⟨Xi,hXi,hi⟩ := balanced_direct_integral_eventual ht hn hr (ε:=1/200) (by norm_num)
  obtain ⟨Xa,hXa,hap⟩ := balanced_direct_AP_remainders_verified
  have hC : 0≤lemmaOneConstant := by
    unfold lemmaOneConstant
    positivity [Real.log_pos (by norm_num : (1:ℝ)<2)]
  obtain ⟨Xe,he⟩ := eventually_atTop.1
    (direct_AP_relative_eventually hn hr hC (δ:=1/400) (by norm_num))
  let X := max (max Xr Xrow) (max Xi (max Xa Xe))
  refine ⟨1/100,X,by norm_num,hXr.trans_le ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro ξ hξr hξs hSafe x S hx hbal
  let W := σ r ξ
  let H := σ s ξ
  let I := paperIntegral W H/(2*Real.log r)
  let z := lemma2PaperZ x
  let L := Real.log x
  let P := 2*Real.log r
  let K := idealDensity r s
  let B := paperSwitchSingularFactor ξ
  let T := finalScale r s ξ x
  let E₀ := lemma2R₀ ht hn ξ hξr hξs I 147 z ⊤
  let E₁ := ∑ p∈lemma2PaperPrimes ξ x,lemma2R₀ ht hn ξ hξr hξs I 147 z p
  have hXr' : Xr≤x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hXrow' : Xrow≤x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hXi' : Xi≤x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hXa' : Xa≤x := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  have hXe' : Xe≤x := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  have hx1 := hXr.trans_le hXr'
  have hL : 0<L := Real.log_pos hx1
  have hP : 0<P := by unfold P; positivity [Real.log_pos hr]
  have hK : 0<K := switch_idealDensity_pos hn hr
  have hB : 0<B := paperSwitchSingularFactor_pos ξ
  have hT : 0<T := finalScale_pos hn hr ξ hx1
  have hrawLo : (51/50:ℝ)*B/(K*L)≤raw ξ x := hr' ξ hξr hξs hXr' hbal
  have hILo : (1-1/200:ℝ)*(x/(P*L))≤I := hi W H hξr hξs hXi' hbal
  have hI : 0≤I := (mul_nonneg (by norm_num : (0:ℝ)≤1-1/200)
    (div_nonneg (zero_le_one.trans hx1.le) (mul_pos hP hL).le)).trans hILo
  have hxP : Real.log (r^2)=P := by unfold P; rw [Real.log_pow]; norm_num
  have hMul : (51/50:ℝ)*(1-1/200)*T≤I*raw ξ x := by
    calc
      _ = ((1-1/200:ℝ)*(x/(P*L)))*((51/50:ℝ)*B/(K*L)) := by
        unfold T finalScale
        rw [hxP]
        change _ * (B/(K*P)*(x/L^2))=_
        field_simp [hP.ne',hK.ne',hL.ne']
      _ ≤ _ := mul_le_mul hILo hrawLo
        (div_nonneg (mul_nonneg (by norm_num) hB.le) (mul_pos hK hL).le) hI
  have happ : E₀+E₁≤lemmaOneConstant*x/(lemma2L x)^3 := hap ht hn hr ξ hξr hξs hXa' hbal
  have hE₁ : 0≤E₁ := Finset.sum_nonneg (fun p _=>direct_R₀_nonneg ht hn ξ hξr hξs I z 147 p)
  have hErr : E₀+E₁/2≤(1/400:ℝ)*T :=
    (show E₀+E₁/2≤E₀+E₁ by linarith).trans (happ.trans (he x hXe' ξ))
  have hRow := hrow' ξ hξr hξs hSafe hXrow' hbal
  change (1+1/100:ℝ)*T≤_
  have hMargin : (1+1/100:ℝ)*T≤((51/50)*(1-1/200)-1/400:ℝ)*T := by
    apply mul_le_mul_of_nonneg_right _ hT.le
    norm_num
  exact hMargin.trans ((by linarith only [hMul,hErr] :
    ((51/50)*(1-1/200)-1/400:ℝ)*T≤I*raw ξ x-(E₀+E₁/2)).trans hRow)

end
end RootTwoDot.HinzWeightedFinalBridge

end

section
namespace RootTwoDot.HinzWeightedFinalBridge
open Filter GoldenTypeI GoldenDirectSieve HinzVaughan HinzDivisorMoment
open scoped Topology

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem sieve_root_cutoff_eventual :
    ∀ᶠ x : ℝ in atTop, lemma2PaperZ x≤lemma2Cutoff x 147 (⊤:Id) := by
  have ht := HinzDirectErrorsAsymptotic.log_pow_mul_x_rpow_tends_zero 294
    (by norm_num : (3/5:ℝ)<1)
  filter_upwards [ht.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1)),
    eventually_gt_atTop (1:ℝ)] with x h hx
  have hx0 := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hs : 0<Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hL : Real.log (Real.sqrt x)=(Real.log x)/2 := by
    rw [Real.sqrt_eq_rpow,Real.log_rpow hx0]
    ring
  have hL0 : 0<Real.log (Real.sqrt x) := by rw [hL]; positivity
  have hE : (1+Real.log x)^294≤x^(2/5:ℝ) := by
    have he : (1+Real.log x)^294/x*x^(3/5:ℝ)=(1+Real.log x)^294/x^(2/5:ℝ) := by
      rw [show (2/5:ℝ)=1-3/5 by norm_num,Real.rpow_sub hx0,Real.rpow_one]
      field_simp [hx0.ne', (Real.rpow_pos_of_pos hx0 (3/5:ℝ)).ne']
    rw [he] at h
    exact ((div_lt_iff₀ (Real.rpow_pos_of_pos hx0 _)).mp h).le.trans_eq (one_mul _)
  have hPow : (Real.log (Real.sqrt x))^294≤(1+Real.log x)^294 := by
    apply pow_le_pow_left₀ hL0.le
    rw [hL]
    linarith
  have hN : normI (⊤:Id)=1 := by
    unfold normI
    rw [←Ideal.absNorm_eq_natCard,Ideal.absNorm_top, Nat.cast_one]
  unfold lemma2Cutoff
  rw [hN,div_one]
  apply le_max_of_le_right
  rw [show (-(2*(147:ℝ)))= -((294:ℕ):ℝ) by norm_num,Real.rpow_neg hL0.le,Real.rpow_natCast,
    ←div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos hL0 _)).mpr
  calc
    _ ≤ lemma2PaperZ x*x^(2/5:ℝ) := mul_le_mul_of_nonneg_left (hPow.trans hE) (by
      unfold lemma2PaperZ; exact Real.rpow_nonneg hx0.le _)
    _ = _ := by unfold lemma2PaperZ; rw [←Real.rpow_add hx0,Real.sqrt_eq_rpow]; congr 1; norm_num

end RootTwoDot.HinzWeightedFinalBridge

end

section
namespace RootTwoDot.HinzWeightedFinalBridge
open GoldenTypeI GoldenDirectSieve HinzSwitch HinzDirectEligibleBox HinzDeweightMeasures
  HinzVaughan HinzDivisorMoment HinzMitsuiUnweightedSector Filter
open scoped Classical BigOperators Topology
noncomputable section

theorem actual_raw_rosser_row {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) :
    BalancedRawRosserRow ht hn (fun ξ x=>rawWeightedRosserMain ξ x 147) := by
  obtain ⟨Y,hY⟩ := eventually_atTop.1 sieve_root_cutoff_eventual
  refine ⟨max 2 Y,(by norm_num : (1:ℝ)<2).trans_le (le_max_left _ _),?_⟩
  intro ξ hr hs hSafe W H x I z S hx _
  have hD := hY x ((le_max_right _ _).trans hx)
  exact actual_weighted_direct_rosser ht hn ξ hr hs hSafe I 147 hD



theorem balancedWeightedLower_of_actual_raw {r s : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (hr : 1<r) (h : ActualRawRosserLower r s) : BalancedDirectWeightedLower ht hn :=
  balancedWeightedLower_of_raw ht hn hr h (actual_raw_rosser_row ht hn)



theorem analyticRepresentation_of_actual_raw {r s : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (hr : 1<r) (h : ActualRawRosserLower r s) : HinzBridge.AnalyticRepresentation :=
  analyticRepresentation_of_balanced_direct_lower ht hn hr
    (balancedWeightedLower_of_actual_raw ht hn hr h)

end
end RootTwoDot.HinzWeightedFinalBridge

end

section
namespace RootTwoDot.HinzWeightedFinalBridge



theorem frozen_hinz_of_actual_raw {r s : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (hr : 1<r) (h : ActualRawRosserLower r s) :
    (by
  classical
  exact ∃ N : ℕ, ∀ z : QuadraticAlgebra ℤ 1 2,
    0 < 2 * z.re + 2 * z.im → 0 < QuadraticAlgebra.norm z →
    (N : ℤ) ≤ QuadraticAlgebra.norm z → (⟨-1,1⟩ : QuadraticAlgebra ℤ 1 2) ∣ z →
    ∃ p q : QuadraticAlgebra ℤ 1 2,
      Prime p ∧ 0 < 2 * p.re + 2 * p.im ∧ 0 < QuadraticAlgebra.norm p ∧
      0 < 2 * q.re + 2 * q.im ∧ 0 < QuadraticAlgebra.norm q ∧
      (Prime q ∨ ∃ a b : QuadraticAlgebra ℤ 1 2,
        Prime a ∧ Prime b ∧
        0 < 2 * a.re + 2 * a.im ∧ 0 < QuadraticAlgebra.norm a ∧
        0 < 2 * b.re + 2 * b.im ∧ 0 < QuadraticAlgebra.norm b ∧ q = a * b) ∧
      p + q = z) :=
  HinzBridge.frozen_hinz_of_analytic_representation
    (analyticRepresentation_of_actual_raw ht hn hr h)

end RootTwoDot.HinzWeightedFinalBridge

end
