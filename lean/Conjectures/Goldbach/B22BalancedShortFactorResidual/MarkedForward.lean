import Conjectures.Goldbach.B22BalancedShortFactorResidual.PhysicalBoxBudgets

section

open Finset Filter
open scoped Classical Topology

namespace B22BalancedActualBoxCharts

noncomputable section

open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux
open B22BalancedActualBoxEnergy B22BalancedBoxMainIdentity B22BalancedWideSumScales
open B22BalancedWidePairing B22BalancedWideBoxes B22BalancedWideEndpoint
open B22BalancedExactChartBoxes B22BalancedPhysicalBoxBudgets B22BalancedPhysicalBoxPolynomial
open B22BalancedChartPairing B22BalancedChartShortKernel B22BalancedTotalBoxEnergy
open B22BalancedPhysicalEnergy B22BalancedArcCharts

set_option maxHeartbeats 3200000 in
theorem active_box_chart_budgets :
    ∃ U > (0:ℝ), ∃ V > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ (j : ℕ × ℕ),
      let δ := (n:ℝ)^(-1/1000 : ℝ)
      activeWideBox n δ j →
      ∀ u : ℕ → ℂ, (∀ a, ‖u a‖=1) →
      let D := chartShortRow (wideShortBox n j.1) (shortDiscreteAtom n δ ((2:ℝ)^j.2)) u
      let M := chartShortRow (wideShortBox n j.1) (shortPrincipalAtom n δ ((2:ℝ)^j.2)) u
      chartEnergy n D≤ V*(n:ℝ)^(1+1/100 : ℝ) ∧
        chartEnergy n (fun q c β => D q c β-M q c β)≤ U*(n:ℝ)^(3/4 : ℝ) := by
  obtain ⟨U,hU,hErr⟩ := total_box_error_energy_bound
  obtain ⟨V,hV,hUnit⟩ := wide_box_unit_energy
  refine ⟨U,hU,V,hV,?_⟩
  filter_upwards [hErr,wide_arcs_eventually_disjoint,height_eventually_le_target,
    active_long_scale_eventually,eventually_ge_atTop (2:ℕ)] with n hErr hSep hH hLong hn
  intro j δ hAct u hu
  have hn₁ : 1≤n := by omega
  have hn₀ : 0<n := by omega
  have hδ : 0<δ := by dsimp only [δ]; positivity
  have hδ' : δ<1 := Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (show 1<n by omega)) (by norm_num)
  have hQn := shortUpper_le_target hn₁
  have hRange (a : ℕ) (ha : a∈wideShortBox n j.1) :
      (2:ℕ)^j.1≤ a ∧ a≤2*(2:ℕ)^j.1 ∧ a≤ n := by
    obtain ⟨h₁,h₂,h₃⟩ := wideShortBox_range ha
    exact ⟨h₁.le,h₂,h₃.trans hQn⟩
  intro D M
  obtain ⟨hA,hZ,hZ',_⟩ := activeWideBox_info hn₁ hδ hδ' hAct
  have hpos : 0<(2:ℕ)^j.1 := by positivity
  obtain ⟨hP,hPlog,hPQ,hAP⟩ := hLong (2^j.1) ((2:ℝ)^j.2) hpos hA hZ
  have hPc : (cutoff n:ℝ)<(2:ℝ)^j.2 :=
    (show (cutoff n:ℝ)≤ shortUpper n by exact_mod_cast cutoff_le_shortUpper hn₁).trans_lt hPQ
  have hD (q c : ℕ) (β : ℝ) := shortDiscreteAtom_sum n δ ((2:ℝ)^j.2) (wideShortBox n j.1) u q c β
  have hD' (q c : ℕ) (β : ℝ) := physicalBox_eq_polynomial hn₀ hδ hδ' j.1 j.2 q c u hPc β
  have hM (q c : ℕ) (β : ℝ) := shortPrincipalAtom_sum n δ ((2:ℝ)^j.2) (wideShortBox n j.1) u q c β
  constructor
  · let w (p : ProductRow) := u p.1*weightedBoxRow n δ j p
    have he : D = (fun (q c : ℕ) (β : ℝ) => polynomial (primeProducts n) w ((c:ℝ)/q+β)) :=
      funext fun q => funext fun c => funext fun β => (hD q c β).trans (hD' q c β)
    rw [he]
    exact (chartEnergy_from_unit_interval hn₀ hH hSep (polynomial_continuous _ _) (polynomial_periodic _ _)).trans
      (hUnit n hn₁ δ j u hu)
  · have he : (fun q c β => D q c β-M q c β) = (fun q c β =>
        physicalBoxDiscrete q c (wideShortBox n j.1) (fun a => u a*(shortWeight n a:ℂ)) δ ((2:ℝ)^j.2) n β-
        physicalBoxPrincipal q (wideShortBox n j.1) (fun a => u a*(shortWeight n a:ℂ)) δ ((2:ℝ)^j.2) n β) :=
      funext fun q => funext fun c => funext fun β => congrArg₂ (·-·) (hD q c β) (hM q c β)
    rw [he]
    exact hErr (2^j.1) ((2:ℝ)^j.2) hpos hA hP hPlog hPQ hAP hZ' _ _ (fun a ha => hRange a ha)
      (fun a _ => by rw [norm_mul,hu,one_mul,Complex.norm_real])

end
end B22BalancedActualBoxCharts

end

section

open Finset Filter
open scoped Classical Topology

namespace B22BalancedWideFinalBudget

noncomputable section

open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux
open B22BalancedWideBoxes B22BalancedWideEndpoint B22BalancedWideReduction B22BalancedWideSumScales
open B22BalancedSharpRatio

theorem logScale_power_duration {ε : ℝ} (hε : 0<ε) {n : ℕ} (hn : 1≤ n) :
    logScale n≤(1+ε⁻¹)*(n:ℝ)^ε := by
  have hx : (1:ℝ)≤ n := by exact_mod_cast hn
  have h := Real.log_le_rpow_div (show (0:ℝ)≤ n by positivity) hε
  have hp := Real.one_le_rpow hx hε.le
  change 1+Real.log (n:ℝ) ≤ _
  rw [div_eq_mul_inv] at h
  nlinarith only [h,hp]

theorem wide_ratio_cost_le {n : ℕ} (hn : 1≤ n) :
    5+2*Real.log (ratioModulus (shortUpper n):ℝ)≤9*logScale n := by
  have hx : (1:ℝ)≤ n := by exact_mod_cast hn
  have hx' := zero_lt_one.trans_le hx
  have hm : (ratioModulus (shortUpper n):ℝ)≤3*(n:ℝ) := by
    unfold ratioModulus
    push_cast
    linarith only [hx,show (shortUpper n:ℝ)≤ n by exact_mod_cast shortUpper_le_target hn]
  have h := Real.log_le_log (show (0:ℝ)<ratioModulus (shortUpper n) by unfold ratioModulus; positivity) hm
  rw [Real.log_mul (by norm_num) hx'.ne'] at h
  have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
  change _≤9*(1+Real.log (n:ℝ))
  linarith only [h,h3,Real.log_nonneg hx]

theorem boxIndex_abs_bound :
    ∃ C > (0:ℝ), ∀ n : ℕ, 1≤ n → ((boxIndices n).card:ℝ)^2≤ C*(logScale n)^4 := by
  let K := 1+(Real.log 2)⁻¹
  have h₂ : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0<K := by dsimp only [K]; positivity
  refine ⟨K^4,by positivity,fun n hn => ?_⟩
  have hPow : (2:ℝ)^Nat.log 2 n≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (show n≠0 by omega)
  have hlog := Real.log_le_log (by positivity) hPow
  rw [Real.log_pow] at hlog
  have hlin := (le_div_iff₀ h₂).mpr hlog
  have hx : 1≤ logScale n := one_le_logScale n
  have h : ((Nat.log 2 n+1:ℕ):ℝ)≤ K*logScale n := by
    push_cast
    dsimp only [K,logScale]
    rw [div_eq_mul_inv] at hlin
    nlinarith only [hlin,Real.log_natCast_nonneg n,inv_nonneg.mpr h₂.le]
  rw [boxIndices_card,Nat.cast_pow,← pow_mul]
  norm_num only [show (2:ℕ)*2=4 by decide]
  exact (pow_le_pow_left₀ (by positivity) h 4).trans_eq (mul_pow _ _ _)

theorem vanishesEven_of_eventual_power {f : ℕ → ℂ} {C ε : ℝ} (hε : 0<ε)
    (h : ∀ᶠ n : ℕ in atTop, ‖f n‖≤ C*(n:ℝ)^(1-ε)) : VanishesEven f := by
  intro e he
  have hlim := (tendsto_rpow_neg_atTop hε).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hk : Tendsto (fun n : ℕ => C*(n:ℝ)^(-ε)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using hlim.const_mul C
  have hh := hk.eventually_lt_const he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and (hh.and (eventually_ge_atTop (1:ℕ))))
  refine ⟨N,fun n hn _ => ?_⟩
  obtain ⟨hB,he',hn'⟩ := hN n hn
  have hx : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  refine hB.trans ?_
  calc
    _ = (C*(n:ℝ)^(-ε))*(n:ℝ) := by
      rw [mul_assoc,show (1-ε : ℝ) = -ε+1 by ring,Real.rpow_add hx,Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right he'.le hx.le

theorem cutoffWide_vanishes_from_box_bound
    (h : ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ ij kl : ℕ × ℕ,
      let δ := (n:ℝ)^(-1/1000 : ℝ)
      ‖weightedWideRows n (primeProducts n) (primeProducts n) (weightedBoxRow n δ ij)
          (weightedBoxRow n δ kl)‖ ≤ C*(n:ℝ)^(1-1/50000 : ℝ)) :
    VanishesEven (fun n => weightedWideRows n (primeProducts n) (primeProducts n)
      (cutoffRow n ((n:ℝ)^(-1/1000 : ℝ))) (cutoffRow n ((n:ℝ)^(-1/1000 : ℝ)))) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,hBox⟩ := boxIndex_abs_bound
  let K : ℝ := 400001
  apply vanishesEven_of_eventual_power (C := C*D*K^4) (ε := 1/100000) (by norm_num)
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with n h hn
  let x : ℝ := n
  have hx : 0<x := by dsimp only [x]; exact_mod_cast (show 0<n by omega)
  have hL : logScale n≤ K*x^(1/400000 : ℝ) := by
    have hh := logScale_power_duration (show (0:ℝ)<1/400000 by norm_num) hn
    convert hh using 1 <;> norm_num [K,x]
  rw [cutoffWide_eq_boxPairs]
  calc
    _ ≤ ∑ ij ∈ boxIndices n, ∑ kl ∈ boxIndices n, C*x^(1-1/50000 : ℝ) :=
      (norm_sum_le _ _).trans (sum_le_sum fun ij _ =>
        (norm_sum_le _ _).trans (sum_le_sum fun kl _ => h ij kl))
    _ = ((boxIndices n).card:ℝ)^2*(C*x^(1-1/50000 : ℝ)) := by
      rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul,pow_two]
      ring
    _ ≤ D*(K*x^(1/400000 : ℝ))^4*(C*x^(1-1/50000 : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (hBox n hn).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans (one_le_logScale n)) hL _) hD.le)
    _ = _ := by
      rw [mul_pow,← Real.rpow_mul_natCast hx.le]
      rw [show D*(K^4*x^((1/400000:ℝ)*(4:ℕ)))*(C*x^(1-1/50000 : ℝ)) =
        (C*D*K^4)*(x^((1/400000:ℝ)*(4:ℕ))*x^(1-1/50000 : ℝ)) by ring,← Real.rpow_add hx]
      norm_num [x]

theorem original_wide_endpoint_vanishes :
    VanishesEven (fun n => wideRows n (primeProducts n) (primeProducts n) -
      weightedWideRows n (primeProducts n) (primeProducts n)
        (cutoffRow n ((n:ℝ)^(-1/1000 : ℝ))) (cutoffRow n ((n:ℝ)^(-1/1000 : ℝ)))) := by
  let ε : ℝ := 1/100000
  obtain ⟨D,hD,hτ⟩ := card_divisors_le_rpow (show 0<ε by norm_num [ε])
  let K : ℝ := 100001
  let C := 108*D^4*K^3
  apply vanishesEven_of_eventual_power (C := C) (ε := 1/4000) (by norm_num)
  have hz := (tendsto_rpow_neg_atTop (show (0:ℝ)<1/1000 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hδe := hz.eventually_le_const (show (0:ℝ)<1/4 by norm_num)
  filter_upwards [hδe,eventually_ge_atTop (1:ℕ)] with n hδe hn
  let x : ℝ := n
  let δ := x^(-1/1000 : ℝ)
  let B := D*x^ε
  let L := logScale n
  have hL₀ : 0 ≤ L := zero_le_one.trans (one_le_logScale n)
  have hx : 1≤ x := by dsimp only [x]; exact_mod_cast hn
  have hx' := zero_lt_one.trans_le hx
  have hδ : 0<δ := by dsimp only [δ]; positivity
  have hδ' : δ≤1/4 := by
    simpa only [Function.comp_apply,show (-(1/1000):ℝ)= -1/1000 by ring] using hδe
  have hB : 0≤ B := by dsimp only [B]; positivity
  have hSub : primeProducts n⊆products n := filter_subset _ _
  have hdiv (a : ℕ) (ha : a≤ n) (ha' : 0<a) : (a.divisors.card:ℝ)≤ B :=
    (hτ a ha'.ne').trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _)
        (show (a:ℝ)≤ x by dsimp only [x]; exact_mod_cast ha) (by positivity [ε])) hD.le)
  have h := weightedWide_endpoint_error hn hδ hδ' hSub hSub hB hdiv
  have hrs : Real.sqrt (4*δ*x+2)*Real.sqrt (x+1) ≤ 6*x^(1-1/2000 : ℝ) := by
    have hδx : δ*x = x^(1-1/1000 : ℝ) := by
      dsimp only [δ]
      rw [show (1-1/1000 : ℝ) = (-1/1000)+1 by ring,Real.rpow_add hx',Real.rpow_one]
    have h₁ : 1≤ δ*x := by rw [hδx]; exact Real.one_le_rpow hx (by norm_num)
    have hr1 : Real.sqrt (4*δ*x+2) ≤ 3*x^(1/2-1/2000 : ℝ) := by
      rw [Real.sqrt_le_left (by positivity),mul_pow,← Real.rpow_mul_natCast hx'.le,
        show (1/2-1/2000 : ℝ)*(2:ℕ)=1-1/1000 by norm_num,← hδx]
      linarith only [h₁]
    have hr2 : Real.sqrt (x+1) ≤ 2*x^(1/2 : ℝ) := by
      rw [Real.sqrt_le_left (by positivity),mul_pow,← Real.rpow_mul_natCast hx'.le,
        show (1/2 : ℝ)*(2:ℕ)=1 by norm_num,Real.rpow_one]
      linarith only [hx]
    refine (mul_le_mul hr1 hr2 (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
    rw [show 3*x^(1/2-1/2000 : ℝ)*(2*x^(1/2 : ℝ)) =
      6*(x^(1/2-1/2000 : ℝ)*x^(1/2 : ℝ)) by ring,← Real.rpow_add hx']
    congr 1
    ring
  have hL : L≤ K*x^ε := by
    have hh := logScale_power_duration (show 0<ε by norm_num [ε]) hn
    convert hh using 1 <;> norm_num [K,ε,x]
  refine h.trans ?_
  calc
    _ ≤ 2*(9*L)*(6*x^(1-1/2000 : ℝ))*(B^2*L)^2 := by
      have hLog : Real.log x≤ L := by dsimp only [L,logScale,x]; linarith
      have hCost := wide_ratio_cost_le hn
      gcongr
    _ = 108*B^4*x^(1-1/2000 : ℝ)*L^3 := by ring
    _ ≤ 108*B^4*x^(1-1/2000 : ℝ)*(K*x^ε)^3 := by gcongr
    _ = C*x^(1-1/2000+7*ε : ℝ) := by
      rw [show 108*B^4*x^(1-1/2000 : ℝ)*(K*x^ε)^3 =
        C*(x^(1-1/2000 : ℝ)*(x^ε)^7) by dsimp only [C,B]; ring,
        ← Real.rpow_mul_natCast hx'.le,← Real.rpow_add hx']
      congr 2 <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by norm_num [ε])) (by dsimp only [C]; positivity)

end
end B22BalancedWideFinalBudget

end

/-! ## The estimate on the full original wide arcs -/

section

open Finset Filter MeasureTheory
open scoped Classical Topology

namespace B22BalancedWideGlobal

noncomputable section

open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux
open B22BalancedActualBoxEnergy B22BalancedBoxMainIdentity B22BalancedWideSumScales
open B22BalancedWidePairing B22BalancedWideBoxes B22BalancedWideEndpoint B22BalancedWideReduction
open B22BalancedExactChartBoxes B22BalancedPhysicalBoxBudgets B22BalancedPhysicalBoxPolynomial
open B22BalancedChartPairing B22BalancedChartShortKernel B22BalancedPrincipalAssembly B22BalancedTotalBoxEnergy
open B22BalancedPrincipalBox B22BalancedMainSharpCharts B22BalancedMarked B22BalancedWideFinalBudget
open B22BalancedActualBoxCharts

private theorem rpow_sqrt_majorize {x D a b : ℝ} (hx : 1≤ x) (hD : 0≤ D) (hab : a≤2*b) :
    Real.sqrt (D*x^a) ≤ Real.sqrt D*x^b := by
  rw [Real.sqrt_mul hD,Real.sqrt_eq_rpow (x^a)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [← Real.rpow_mul (zero_le_one.trans hx)]
  exact Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hab])

private theorem pair_energy_power (n : ℕ) (hn : 1≤ n) {U V : ℝ} (hU : 0<U) (hV : 0<V) :
    let x : ℝ := n
    let E := U*x^(3/4 : ℝ)
    let F := V*x^(1+1/100 : ℝ)
    (5+2*Real.log (B22BalancedSharpRatio.ratioModulus (shortUpper n):ℝ))*
      (Real.sqrt E*Real.sqrt F + Real.sqrt (2*(F+E))*Real.sqrt E) ≤
      (9009*Real.sqrt U*(Real.sqrt V + Real.sqrt (2*(V+U))))*x^(1-1/50000 : ℝ) := by
  intro x E F
  have hx : 1≤ x := by dsimp only [x]; exact_mod_cast hn
  have hx₀ := zero_lt_one.trans_le hx
  have hA : Real.sqrt E ≤ Real.sqrt U*x^(2/5 : ℝ) := rpow_sqrt_majorize hx hU.le (by norm_num)
  have hB : Real.sqrt F ≤ Real.sqrt V*x^(13/25 : ℝ) := rpow_sqrt_majorize hx hV.le (by norm_num)
  have hTot : Real.sqrt (2*(F+E)) ≤ Real.sqrt (2*(V+U))*x^(13/25 : ℝ) := by
    have hp : x^(3/4 : ℝ)≤ x^(1+1/100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    have hm : 2*(F+E)≤(2*(V+U))*x^(1+1/100 : ℝ) := by
      dsimp only [E,F]
      calc
        _ ≤ 2*(V*x^(1+1/100 : ℝ)+U*x^(1+1/100 : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hp hU.le) _) (by norm_num)
        _ = _ := by ring
    exact (Real.sqrt_le_sqrt hm).trans (rpow_sqrt_majorize hx (by positivity) (by norm_num))
  have hL := (wide_ratio_cost_le hn).trans (mul_le_mul_of_nonneg_left (logScale_one_thousandth hn) (by norm_num : (0:ℝ)≤9))
  calc
    _ ≤ (9*(1001*x^(1/1000 : ℝ)))*
        ((Real.sqrt U*x^(2/5 : ℝ))*(Real.sqrt V*x^(13/25 : ℝ))+
          (Real.sqrt (2*(V+U))*x^(13/25 : ℝ))*(Real.sqrt U*x^(2/5 : ℝ))) := by
      exact mul_le_mul hL (add_le_add (mul_le_mul hA hB (Real.sqrt_nonneg _) (by positivity))
        (mul_le_mul hTot hA (Real.sqrt_nonneg _) (by positivity))) (by positivity) (by positivity)
    _ = (9009*Real.sqrt U*(Real.sqrt V+Real.sqrt (2*(V+U))))*x^(921/1000 : ℝ) := by
      rw [show (9*(1001*x^(1/1000 : ℝ)))*
        ((Real.sqrt U*x^(2/5 : ℝ))*(Real.sqrt V*x^(13/25 : ℝ))+
          (Real.sqrt (2*(V+U))*x^(13/25 : ℝ))*(Real.sqrt U*x^(2/5 : ℝ))) =
        (9009*Real.sqrt U*(Real.sqrt V+Real.sqrt (2*(V+U))))*
          (x^(1/1000 : ℝ)*x^(2/5 : ℝ)*x^(13/25 : ℝ)) by ring,
        ← Real.rpow_add hx₀,← Real.rpow_add hx₀]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)) (by positivity)

private theorem weighted_pair_degenerate_left (n : ℕ) (δ : ℝ) (ij kl : ℕ × ℕ)
    (h : ¬activeWideBox n δ ij) :
    weightedWideRows n (primeProducts n) (primeProducts n) (weightedBoxRow n δ ij) (weightedBoxRow n δ kl)=0 := by
  unfold weightedWideRows weightedWidePair
  refine sum_eq_zero fun p hp => ?_
  have hz : weightedBoxRow n δ ij p.1=0 := by
    by_contra hz
    exact h ⟨p.1,(mem_product.mp hp).1,hz⟩
  simp [hz]

private theorem weighted_pair_degenerate_right (n : ℕ) (δ : ℝ) (ij kl : ℕ × ℕ)
    (h : ¬activeWideBox n δ kl) :
    weightedWideRows n (primeProducts n) (primeProducts n) (weightedBoxRow n δ ij) (weightedBoxRow n δ kl)=0 := by
  unfold weightedWideRows weightedWidePair
  refine sum_eq_zero fun p hp => ?_
  have hz : weightedBoxRow n δ kl p.2=0 := by
    by_contra hz
    exact h ⟨p.2,(mem_product.mp hp).2,hz⟩
  simp [hz]

set_option maxHeartbeats 3600000 in
theorem original_wide_box_pair_power :
    ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ ij kl : ℕ × ℕ,
      let δ := (n:ℝ)^(-1/1000 : ℝ)
      ‖weightedWideRows n (primeProducts n) (primeProducts n)
          (weightedBoxRow n δ ij) (weightedBoxRow n δ kl)‖ ≤ C*(n:ℝ)^(1-1/50000 : ℝ) := by
  obtain ⟨U,hU,V,hV,hBudget⟩ := active_box_chart_budgets
  obtain ⟨J,hJ,hPrincipal⟩ := fixed_target_principal_sum_power_saving
  obtain ⟨K,hK,hKB,hKD⟩ := markBump_principal_bound
  let C₀ := 9009*Real.sqrt U*(Real.sqrt V+Real.sqrt (2*(V+U)))
  have hC₀ : 0<C₀ := by dsimp only [C₀]; positivity
  refine ⟨C₀+J*K^2,by positivity,?_⟩
  filter_upwards [hBudget,hPrincipal,wide_arcs_eventually_disjoint,height_eventually_le_target,
    active_long_scale_eventually,eventually_ge_atTop (2:ℕ)] with n hBudget hPrincipal hSep hH hLong hn
  intro ij kl δ
  have hn₁ : 1≤ n := by omega
  have hn₀ : 0<n := by omega
  have hδ : 0<δ := by dsimp only [δ]; positivity
  have hδ' : δ<1 := Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (show 1<n by omega)) (by norm_num)
  by_cases hL : activeWideBox n δ ij
  · by_cases hR : activeWideBox n δ kl
    · let S := wideShortBox n ij.1
      let T := wideShortBox n kl.1
      let A : ℕ := 2^ij.1
      let B : ℕ := 2^kl.1
      let P : ℝ := 2^ij.2
      let R : ℝ := 2^kl.2
      obtain ⟨hAQ,hZ,hZ',hS⟩ := activeWideBox_info hn₁ hδ hδ' hL
      obtain ⟨hBQ,hZR,hZR',hT⟩ := activeWideBox_info hn₁ hδ hδ' hR
      obtain ⟨hP,hPlog,hPQ,hAP⟩ := hLong A P (by dsimp only [A]; positivity) hAQ hZ
      obtain ⟨hR',hRlog,hRQ,hBR⟩ := hLong B R (by dsimp only [B]; positivity) hBQ hZR
      have hPcut : (cutoff n:ℝ)<P := (show (cutoff n:ℝ)≤ shortUpper n by exact_mod_cast cutoff_le_shortUpper hn₁).trans_lt hPQ
      have hRcut : (cutoff n:ℝ)<R := (show (cutoff n:ℝ)≤ shortUpper n by exact_mod_cast cutoff_le_shortUpper hn₁).trans_lt hRQ
      have hQn := shortUpper_le_target hn₁
      let D₁ := shortDiscreteAtom n δ P
      let D₂ := shortDiscreteAtom n δ R
      let M₁ := shortPrincipalAtom n δ P
      let M₂ := shortPrincipalAtom n δ R
      let E := U*(n:ℝ)^(3/4 : ℝ)
      let F := V*(n:ℝ)^(1+1/100 : ℝ)
      let DS := sharpChartKernel n S T id id D₁ D₂
      let MS := sharpChartKernel n S T id id M₁ M₂
      have hDS : weightedWideRows n (primeProducts n) (primeProducts n)
          (weightedBoxRow n δ ij) (weightedBoxRow n δ kl)=DS :=
        weightedBoxPair_eq_sharpChart hn₀ hH hSep hδ hδ' ij kl hPcut hRcut
      have hE : 0≤ E := by dsimp only [E]; positivity
      have hF : 0≤ F := by dsimp only [F]; positivity
      have hDif : ‖DS-MS‖≤ C₀*(n:ℝ)^(1-1/50000 : ℝ) :=
        (sharp_chart_error_bound n S T id id D₁ M₁ D₂ M₂
          (fun a ha => (wideShortBox_range ha).2.2) (fun a ha => (wideShortBox_range ha).2.2)
          (fun a _ => shortDiscreteAtom_continuous n δ P a) (fun a _ => shortDiscreteAtom_continuous n δ R a)
          (fun a _ => shortPrincipalAtom_continuous hn₀ hδ hδ' P K hKB hKD a)
          (fun a _ => shortPrincipalAtom_continuous hn₀ hδ hδ' R K hKB hKD a)
          hE hF (hBudget ij hL) (hBudget kl hR)).trans (pair_energy_power n hn₁ hU hV)
      let lo := wideBoxLo n ij.1
      let hi := wideBoxHi n ij.1
      let A' := max (A:ℝ) ((n:ℝ)^(1/4 : ℝ))
      let X := physicalScaleWindow hn₀ hδ hδ' P K hKB hKD
      let Y := physicalScaleWindow hn₀ hδ hδ' R K hKB hKD
      have hhi : hi≤ n := (min_le_left _ _).trans hQn
      have hLoHi : lo≤ hi := by
        obtain ⟨a,ha⟩ := hS
        exact (mem_Ioc.mp ha).1.le.trans (mem_Ioc.mp ha).2
      have hLoA : (A:ℝ)≤ lo := by exact_mod_cast (le_max_right (shortLower n) A)
      have hHiA : (hi:ℝ)≤2*(A:ℝ) := by
        have ho : hi≤2*A := by
          dsimp only [hi,wideBoxHi,A]
          rw [mul_comm (2:ℕ),← pow_succ]
          exact min_le_right _ _
        exact_mod_cast ho
      have hLength : (hi:ℝ)-lo≤ A' := (show (hi:ℝ)-lo≤(A:ℝ) by linarith only [hHiA,hLoA]).trans (le_max_left _ _)
      have hA' : A'≤(lo+1:ℕ) := by
        apply max_le
        · exact hLoA.trans (by exact_mod_cast Nat.le_succ lo)
        · have hp := Nat.lt_floor_add_one ((n:ℝ)^(1/4 : ℝ))
          change (n:ℝ)^(1/4 : ℝ) < (shortLower n:ℝ)+1 at hp
          have hL' : (shortLower n:ℝ)≤ lo := by exact_mod_cast (le_max_left (shortLower n) A)
          push_cast
          linarith only [hp,hL']
      have hTSub : T⊆ Ioc 0 n := fun a ha =>
        mem_Ioc.mpr ⟨(show 0<(2:ℕ)^kl.1 by positivity).trans (wideShortBox_range ha).1,
          (wideShortBox_range ha).2.2.trans hQn⟩
      have hMS : ‖MS‖ ≤ J*K^2*(n:ℝ)^(1-1/50000 : ℝ) := by
        dsimp only [MS,M₁,M₂]
        rw [principalAtoms_eq_mainSharp hn₀ hδ hδ' ij.1 kl.1 P R K hKB hKD,
          mainSharpCharts_eq_principalSum]
        have h := hPrincipal (shortUpper n) lo hi A' hQn hhi hLoHi hLength hA' (le_max_right _ _)
          X Y T hTSub (chartInterval n) (fun β => phase (-(n:ℤ)) (-β)) (fun β => phase_unit _ _)
        simpa only [X,Y,physicalScaleWindow,pow_two,mul_assoc] using h
      rw [hDS,show DS = (DS-MS)+MS by ring]
      exact (norm_add_le _ _).trans ((add_le_add hDif hMS).trans_eq (by ring))
    · rw [weighted_pair_degenerate_right n δ ij kl hR,norm_zero]
      positivity
  · rw [weighted_pair_degenerate_left n δ ij kl hL,norm_zero]
    positivity

theorem verified_wide_global : VanishesEven wideValue := by
  have h₁ := wide_prime_power_vanishes
  have h₂ := original_wide_endpoint_vanishes
  have h₃ := cutoffWide_vanishes_from_box_bound original_wide_box_pair_power
  intro e he
  obtain ⟨N,hN⟩ := h₁ (e/3) (by positivity)
  obtain ⟨M,hM⟩ := h₂ (e/3) (by positivity)
  obtain ⟨K,hK⟩ := h₃ (e/3) (by positivity)
  refine ⟨max N (max M K),fun n hn heven => ?_⟩
  have hN' := hN n ((le_max_left _ _).trans hn) heven
  have hM' := hM n ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) heven
  have hK' := hK n ((le_max_right _ _).trans ((le_max_right _ _).trans hn)) heven
  let A := wideRows n (primeProducts n) (primeProducts n)
  let B := weightedWideRows n (primeProducts n) (primeProducts n)
    (cutoffRow n ((n:ℝ)^(-1/1000 : ℝ))) (cutoffRow n ((n:ℝ)^(-1/1000 : ℝ)))
  rw [show wideValue n=(wideValue n-A)+(A-B)+B by ring]
  calc
    _ ≤ (‖wideValue n-A‖+‖A-B‖)+‖B‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ _ := (add_le_add (add_le_add hN' hM') hK').trans_eq (by ring)

end
end B22BalancedWideGlobal

end

section

open scoped Classical
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux
open B22BalancedExactBlocks B22BalancedUnmarkedPrimeCover B22BalancedUnmarkedShortMass

/-- Both the original wide arc and the double-unmarked global estimate have
been discharged. The hypothesis covers the two original marked deletions. -/
theorem frozen_from_marked_only
    (hMarked : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ k : ℕ,
      uniformBlockBound (-2) (leftMarkedBlock (shortUnmarked ε k)) ∧
      uniformBlockBound (-2) (rightMarkedBlock (shortUnmarked ε k)))
    :
(by
  classical
  exact
    let E := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let B₃ := fun n : ℕ => ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊
    let H : ℕ → ℕ := fun n => 256 * B₂ n * (Nat.log 2 (n + 2)) ^ 2
    let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B₂ n ∧ a ≤ q ∧
      Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}
    let Λ := fun k : ℕ => ArithmeticFunction.vonMangoldt k
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let A := fun (n lo hi : ℕ) => (Finset.range (n + 1)).sigma fun m =>
      (m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a)).sigma fun a =>
        a.divisors.filter fun d => d ≤ U n
    let I := fun (n : ℕ) (h : ℤ) =>
      intervalIntegral (fun t => (W n)ᶜ.indicator (fun x => E ((h : ℝ) * x)) t)
        (0 : ℝ) 1 MeasureTheory.volume
    let weight := fun (r : Σ _ : ℕ, Σ _ : ℕ, ℕ) => -μ r.2.2 * Λ (r.1 / r.2.1)
    let selected := fun (n : ℕ) (r t : Σ _ : ℕ, Σ _ : ℕ, ℕ) => (max r.2.1 t.2.1 : ℝ) ≤ Real.exp ((1 + Real.log n) ^ (3 / 50 : ℝ)) * (min r.2.1 t.2.1 : ℝ)
    let F := fun n : ℕ =>
      ∑ r ∈ A n (B₁ n) (B₂ n), ∑ t ∈ A n (B₁ n) (B₂ n),
        if selected n r t then
          (weight r : ℂ) * (weight t : ℂ) * I n ((r.1 : ℤ) + t.1 - n)
        else 0
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖F n‖ ≤ e * (n : ℝ)) := by
  exact frozen_from_marked_and_wide hMarked B22BalancedWideGlobal.verified_wide_global

end

section

open Finset
open scoped Classical

namespace B22BalancedMarkedBlockReduction

noncomputable section

open B22BalancedExactBlocks
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

def originalMarkedBlock (ε : ℝ) (k : ℕ) (restrictOpposite : Bool) (n : ℕ) (i : ℕ × ℕ) : ℂ :=
  exactMasked n (primeProducts n) (primeProducts n) (fun a b =>
    blockMask n i a b ∧ ¬shortUnmarked ε k n a.1 ∧
      (restrictOpposite=true → shortUnmarked ε k n b.1))

theorem leftMarked_is_original_block (ε : ℝ) (k n : ℕ) (i : ℕ × ℕ) :
    leftMarkedBlock (shortUnmarked ε k) n i = originalMarkedBlock ε k false n i := by
  unfold leftMarkedBlock originalMarkedBlock exactMasked
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  split_ifs <;> simp_all

theorem exactMasked_swap (n : ℕ) (s t : Finset ProductRow) (P : ProductRow → ProductRow → Prop) :
    exactMasked n s t P = exactMasked n t s (fun a b => P b a) := by
  unfold exactMasked
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  simp only [add_comm (physical a) (physical b),mul_comm (rowWeight n a) (rowWeight n b)]

theorem blockMask_swap (n : ℕ) (i : ℕ × ℕ) (a b : ProductRow) :
    blockMask n (i.2,i.1) a b ↔ blockMask n i b a := by
  have hC : comparable n a.1 b.1 ↔ comparable n b.1 a.1 := by
    unfold comparable
    rw [max_comm,min_comm]
  rcases i with ⟨i₁,i₂⟩
  simp only [blockMask,hC,Prod.mk.injEq]
  tauto

theorem rightMarked_is_original_block (ε : ℝ) (k n : ℕ) (i : ℕ × ℕ) :
    rightMarkedBlock (shortUnmarked ε k) n i = originalMarkedBlock ε k true n (i.2,i.1) := by
  unfold rightMarkedBlock originalMarkedBlock
  rw [exactMasked_swap]
  unfold exactMasked
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [blockMask_swap,true_implies]
  have he : (blockMask n i b a ∧ shortUnmarked ε k n b.1 ∧ ¬shortUnmarked ε k n a.1) =
      (blockMask n i b a ∧ ¬shortUnmarked ε k n a.1 ∧ shortUnmarked ε k n b.1) := propext (by tauto)
  simp only [he]

/-- A single uniform statement for the original marked side, with the optional
opposite restriction, discharges both deletions at the same marking size. -/
theorem marked_estimates_of_original_blocks {ε : ℝ} {k : ℕ}
    (h : ∀ b : Bool, uniformBlockBound (-2) (originalMarkedBlock ε k b)) :
    uniformBlockBound (-2) (leftMarkedBlock (shortUnmarked ε k)) ∧
      uniformBlockBound (-2) (rightMarkedBlock (shortUnmarked ε k)) := by
  constructor
  · obtain ⟨C,hC,N,hN⟩ := h false
    exact ⟨C,hC,N,fun n hn hEven i hi => by rw [leftMarked_is_original_block]; exact hN n hn hEven i hi⟩
  · obtain ⟨C,hC,N,hN⟩ := h true
    refine ⟨C,hC,N,fun n hn hEven i hi => ?_⟩
    rw [rightMarked_is_original_block]
    apply hN n hn hEven
    unfold indexBand at hi ⊢
    simp only [product_eq_sprod,mem_filter,mem_product] at hi ⊢
    tauto

end
end B22BalancedMarkedBlockReduction

end

section

open Finset
open scoped Classical

namespace B22BalancedMarkChoices

noncomputable section

open B22BalancedMarkReading B22BalancedMarkExpansion
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

abbrev MarkChoice (ε : ℝ) (n a : ℕ) (J : Finset ℕ) :=
  (j : {j : ℕ // j ∈ J}) → {p : ℕ // p ∈ markingPrimes ε n j.1 a}

def chosenPrimes {ε : ℝ} {n a : ℕ} {J : Finset ℕ}
    (f : MarkChoice ε n a J) : Finset ℕ :=
  univ.image (fun j : {j : ℕ // j ∈ J} => (f j).1)

theorem markChoice_card (ε : ℝ) (n a : ℕ) (J : Finset ℕ) :
    Fintype.card (MarkChoice ε n a J) =
      ∏ j : {j : ℕ // j ∈ J}, (markingPrimes ε n j.1 a).card := by
  simp [MarkChoice]

private theorem markingPrimes_nonempty_of_hit {ε : ℝ} {n a j : ℕ} (ha : a ≠ 0)
    (hj : j ∈ shortMarkIndices ε n a) : (markingPrimes ε n j a).Nonempty := by
  obtain ⟨_,p,hp,hpn,hpa,hl,hu⟩ := mem_filter.mp hj
  exact ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpa,ha⟩,hp,hpn,hl,hu⟩⟩

/-- The product of the actual mark counts is the normalization for the
expansion of the original short weight over all eligible prime choices. -/
theorem marked_choice_weight_exact (ε : ℝ) (n a : ℕ) (ha : 0 < a) (J : Finset ℕ)
    (hJ : J ⊆ shortMarkIndices ε n a)
    (hsq : ∀ j ∈ J, ∀ p ∈ markingPrimes ε n j a, ¬p^2 ∣ a) :
    shortWeight n a = ∑ f : MarkChoice ε n a J,
      ((∏ j : {j : ℕ // j ∈ J}, (markingPrimes ε n j.1 a).card : ℕ) : ℝ)⁻¹ *
        ∑ I ∈ (chosenPrimes f).powerset, (-1 : ℝ)^I.card *
          cutoffMoebius (cutoff n / markProduct I) (a / markProduct (chosenPrimes f)) := by
  have hNE : Nonempty (MarkChoice ε n a J) := by
    classical
    exact ⟨fun j => ⟨(markingPrimes_nonempty_of_hit ha.ne' (hJ j.2)).choose,
      (markingPrimes_nonempty_of_hit ha.ne' (hJ j.2)).choose_spec⟩⟩
  have hCard : (Fintype.card (MarkChoice ε n a J) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr hNE).ne'
  have hx (f : MarkChoice ε n a J) :
      (∑ I ∈ (chosenPrimes f).powerset, (-1 : ℝ)^I.card *
          cutoffMoebius (cutoff n / markProduct I) (a / markProduct (chosenPrimes f))) = shortWeight n a := by
    have hs : chosenPrimes f ⊆ a.primeFactors := by
      intro p hp
      obtain ⟨j,_,rfl⟩ := mem_image.mp hp
      exact (mem_filter.mp (f j).2).1
    have ht : ∀ p ∈ chosenPrimes f, ¬p^2 ∣ a := by
      intro p hp
      obtain ⟨j,_,rfl⟩ := mem_image.mp hp
      exact hsq j.1 j.2 _ (f j).2
    exact (marked_shortWeight_expansion n ha hs ht).symm
  simp_rw [hx,← markChoice_card ε n a J]
  rw [sum_const,nsmul_eq_mul,card_univ,← mul_assoc,mul_inv_cancel₀ hCard,one_mul]

end
end B22BalancedMarkChoices

end

section

open Finset
open scoped Classical

namespace B22BalancedMarkedBulkCells

noncomputable section

open B22BalancedMarked B22BalancedMarkedGrid

private theorem endpoint_lower (η : ℝ) (j : ℕ) :
    Real.exp ((j : ℝ)*η) ≤ (logCellEndpoint η j : ℝ)+1 := by
  have hceil : 0 < ⌈Real.exp ((j : ℝ)*η)⌉₊ := Nat.lt_ceil.mpr (by simpa using Real.exp_pos _)
  unfold logCellEndpoint
  rw [Nat.cast_sub hceil,Nat.cast_one,sub_add_cancel]
  exact Nat.le_ceil _

private theorem endpoint_upper (η : ℝ) (j : ℕ) :
    (logCellEndpoint η (j+1) : ℝ) < Real.exp ((j : ℝ)*η)*Real.exp η := by
  have hctl : 0 < ⌈Real.exp ((j+1 : ℕ)*η)⌉₊ := Nat.lt_ceil.mpr (by simpa using Real.exp_pos _)
  have h := Nat.ceil_lt_add_one (Real.exp_nonneg (((j+1 : ℕ) : ℝ)*η))
  have he : ((j+1 : ℕ) : ℝ)*η = (j : ℝ)*η+η := by push_cast; ring
  unfold logCellEndpoint
  rw [Nat.cast_sub hctl,Nat.cast_one,← Real.exp_add,← he]
  linarith

/-- Rounding the logarithmic cell to natural endpoints preserves the required
relative thickness once its lower endpoint lies above the reciprocal scale. -/
theorem cell_relative_width {η σ : ℝ} (hσ : 0 ≤ σ) (hσ' : σ ≤ 1)
    (he : Real.exp η ≤ 1+σ/2) (j : ℕ)
    (hJ : 4 ≤ σ*(logCellEndpoint η j : ℝ)) :
    (logCellEndpoint η (j+1) : ℝ) ≤ (1+σ)*(logCellEndpoint η j : ℝ) := by
  let M : ℝ := logCellEndpoint η j
  calc
    _ ≤ Real.exp ((j : ℝ)*η)*Real.exp η := (endpoint_upper η j).le
    _ ≤ (M+1)*(1+σ/2) :=
      mul_le_mul (endpoint_lower η j) he (Real.exp_nonneg _) (by dsimp only [M]; positivity)
    _ ≤ _ := by
      change (M+1)*(1+σ/2) ≤ (1+σ)*M
      change 4 ≤ σ*M at hJ
      nlinarith

/-- Logarithmic cells meeting the actual bulk of the target qualify for the
Chowla rectangle. Every point in such a rectangle has enough remaining
physical length to read the log of the active short product. -/
theorem bulk_cells_target_geometry {n m v Y : ℕ} {η δ σ : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hv : 0 < v) (hη : 0 < η)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hσ : 0 ≤ σ) (hσ' : σ ≤ δ/20)
    (he : Real.exp η ≤ 1+σ/2)
    (hm' : 4 ≤ σ*(logCellEndpoint η (logCell η m) : ℝ))
    (hv' : 4 ≤ σ*(logCellEndpoint η (logCell η v) : ℝ))
    (hlo : δ*(n : ℝ) ≤ (m : ℝ)*v) (hhi : (m : ℝ)*v ≤ (1-δ)*(n : ℝ))
    (hY : 2/δ ≤ (Y : ℝ)) :
    let M := logCellEndpoint η (logCell η m)
    let M₂ := logCellEndpoint η (logCell η m+1)
    let V := logCellEndpoint η (logCell η v)
    let V₂ := logCellEndpoint η (logCell η v+1)
    m ∈ Ioc M M₂ ∧ v ∈ Ioc V V₂ ∧ M₂ ≤ 2*M ∧ V₂ ≤ 2*V ∧
      M₂*V₂<n ∧ (n : ℝ) ≤ (Y : ℝ)*M*V ∧
      ∀ m' ∈ Ioc M M₂, ∀ v' ∈ Ioc V V₂,
        δ*(n : ℝ)/2 ≤ (n : ℝ)-(m' : ℝ)*v' ∧
          |(m' : ℝ)*v'-(M : ℝ)*V| ≤ 3*σ*(n : ℝ) := by
  intro M M₂ V V₂
  have hmI : m ∈ Ioc M M₂ := (logCell_spec hη hm).mp rfl
  have hvI : v ∈ Ioc V V₂ := (logCell_spec hη hv).mp rfl
  have hs : σ ≤ 1 := by linarith
  have hM₂ : (M₂ : ℝ) ≤ (1+σ)*M := cell_relative_width hσ hs he _ hm'
  have hV₂ : (V₂ : ℝ) ≤ (1+σ)*V := cell_relative_width hσ hs he _ hv'
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hV : (0 : ℝ) ≤ V := Nat.cast_nonneg _
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hBulk := product_box_inside_target hn₀ hδ hδ' hσ hσ' hM hV
    (by exact_mod_cast (mem_Ioc.mp hmI).1.le) (by exact_mod_cast (mem_Ioc.mp hmI).2)
    (by exact_mod_cast (mem_Ioc.mp hvI).1.le) (by exact_mod_cast (mem_Ioc.mp hvI).2)
    hM₂ hV₂ hlo hhi
  have hTarget := target_rectangle_hypotheses hn hδ hBulk.1 hBulk.2 hY
  have h₂ (j j' : ℕ) (h : (j' : ℝ) ≤ (1+σ)*j) : j' ≤ 2*j := by
    have hj := mul_le_mul_of_nonneg_right (show 1+σ ≤ 2 by linarith) (Nat.cast_nonneg (α := ℝ) j)
    exact_mod_cast h.trans hj
  refine ⟨hmI,hvI,h₂ M M₂ hM₂,h₂ V V₂ hV₂,hTarget.1,hTarget.2,?_⟩
  intro m' hm' v' hv'
  have hm'₀ : (M : ℝ) ≤ m' := by exact_mod_cast (mem_Ioc.mp hm').1.le
  have hm'₁ : (m' : ℝ) ≤ M₂ := by exact_mod_cast (mem_Ioc.mp hm').2
  have hv'₀ : (V : ℝ) ≤ v' := by exact_mod_cast (mem_Ioc.mp hv').1.le
  have hv'₁ : (v' : ℝ) ≤ V₂ := by exact_mod_cast (mem_Ioc.mp hv').2
  have hprod := mul_le_mul hm'₁ hv'₁ (Nat.cast_nonneg (α := ℝ) v') (Nat.cast_nonneg (α := ℝ) M₂)
  have hmin := mul_le_mul hm'₀ hv'₀ hV (Nat.cast_nonneg (α := ℝ) m')
  have hmax : (m' : ℝ)*v' ≤ (1+σ)^2*((M : ℝ)*V) := by
    refine (mul_le_mul (hm'₁.trans hM₂) (hv'₁.trans hV₂)
      (Nat.cast_nonneg (α := ℝ) v') (by positivity)).trans_eq ?_
    ring
  have hMV : (M : ℝ)*V ≤ n := by
    refine hmin.trans (hprod.trans (hBulk.2.trans ?_))
    exact mul_le_of_le_one_left hn₀.le (by linarith)
  have hσsq : (1+σ)^2-1 ≤ 3*σ := by
    nlinarith only [mul_nonneg hσ (sub_nonneg.mpr hs)]
  refine ⟨by linarith [hprod.trans hBulk.2],?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hmin)]
  have hb := mul_le_mul_of_nonneg_right hσsq (mul_nonneg hM hV)
  have hc := mul_le_mul_of_nonneg_left hMV (show 0 ≤ 3*σ by positivity)
  nlinarith only [hmax,hb,hc]

end
end B22BalancedMarkedBulkCells

end

section

open Finset
open scoped Classical

namespace B22BalancedMarkedFreeze

noncomputable section

open B22BalancedMarkedGrid B22BalancedMarkedBulkCells

def frozenLog (η : ℝ) (x : ℕ) : ℝ := (logCell η x : ℝ)*η

theorem frozenLog_error {η : ℝ} (hη : 0 < η) {x : ℕ} (hx : 0 < x) :
    |Real.log (x : ℝ)-frozenLog η x| ≤ η := by
  obtain ⟨hlo,hhi⟩ := logCell_approx hη hx
  change frozenLog η x ≤ Real.log (x : ℝ) at hlo
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  dsimp only [frozenLog]
  linarith

theorem logCell_count (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ x ∈ Ioc 0 n, logCell η x ∈ range (⌊Real.log (n : ℝ)/η⌋₊+1) := by
  intro x hx
  have hx₀ := (mem_Ioc.mp hx).1
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < x)
    (show (x : ℝ) ≤ n by exact_mod_cast (mem_Ioc.mp hx).2)
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hl hη.le)))

/-- The active product need not be separately cut inside the accepted
Chowla row. Its logarithm can be frozen using just the three other cells. -/
theorem frozen_active_log {n a q m v : ℕ} {η δ σ : ℝ}
    (hn : 0 < n) (ha : 0 < a) (hq : 0 < q) (hη : 0 < η) (hδ : 0 < δ)
    (hEq : a*q+m*v=n)
    (M V : ℕ)
    (hx₀ : δ*(n : ℝ)/2 ≤ (n : ℝ)-(M : ℝ)*V)
    (hx : δ*(n : ℝ)/2 ≤ (n : ℝ)-(m : ℝ)*v)
    (hxy : |(m : ℝ)*v-(M : ℝ)*V| ≤ 3*σ*(n : ℝ)) :
    |Real.log (a : ℝ)-(Real.log ((n : ℝ)-(M : ℝ)*V)-frozenLog η q)| ≤
      6*σ/δ+η := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hδ' : 0 < δ*(n : ℝ)/2 := by positivity
  have he := active_log_from_cell (u := (a : ℝ)) (q := (q : ℝ)) (q₀ := Real.exp (frozenLog η q))
    (m := (m : ℝ)) (v := (v : ℝ)) (n := (n : ℝ)) (x₀ := (M : ℝ)*V)
    (by positivity) (by positivity) hδ' (by exact_mod_cast hEq) hx hx₀
  rw [Real.log_exp] at he
  refine he.trans (add_le_add ?_ (frozenLog_error hη hq))
  refine (div_le_div_of_nonneg_right hxy hδ'.le).trans_eq ?_
  field_simp <;> ring

private theorem error_add {a b a₀ b₀ R S : ℝ}
    (hA : |a-a₀| ≤ R) (hB : |b-b₀| ≤ S) : |(a+b)-(a₀+b₀)| ≤ R+S := by
  rw [show a+b-(a₀+b₀) = (a-a₀)+(b-b₀) by ring]
  exact (abs_add_le _ _).trans (add_le_add hA hB)

private theorem error_sub {a b a₀ b₀ R S : ℝ}
    (hA : |a-a₀| ≤ R) (hB : |b-b₀| ≤ S) : |(a-b)-(a₀-b₀)| ≤ R+S := by
  rw [show a-b-(a₀-b₀) = (a-a₀)-(b-b₀) by ring]
  exact (abs_sub _ _).trans (add_le_add hA hB)

/-- All original sharp comparisons in a marked rectangle have controlled
error when frozen in the component cells. The same statement covers the
two possible appearances of the active product in the truncated divisor. -/
theorem frozen_readings {a₀ u dₛ b₀ m h P : ℕ} {η A E : ℝ}
    (hη : 0 < η) (hE : 0 ≤ E)
    (ha : 0 < a₀) (hu : 0 < u) (hd : 0 < dₛ) (hb : 0 < b₀) (hm : 0 < m) (hh : 0 < h) (hP : 0 < P)
    (hU : |Real.log (u : ℝ)-A| ≤ E) (active : Bool) :
    let L := frozenLog η a₀+A
    let R := frozenLog η dₛ+frozenLog η b₀+frozenLog η m
    let D := (if active then A else 0)+frozenLog η P+frozenLog η h
    let C := frozenLog η dₛ+frozenLog η m
    |Real.log ((a₀*u : ℕ) : ℝ)-L| ≤ η+E ∧
      |Real.log ((dₛ*b₀*m : ℕ) : ℝ)-R| ≤ 3*η ∧
      |(Real.log ((a₀*u : ℕ) : ℝ)-Real.log ((dₛ*b₀*m : ℕ) : ℝ))-(L-R)| ≤ 4*η+E ∧
      |Real.log (((if active then u else 1)*P*h : ℕ) : ℝ)-D| ≤ 2*η+E ∧
      |Real.log ((dₛ*m : ℕ) : ℝ)-C| ≤ 2*η := by
  intro L R D C
  have ha' : (a₀ : ℝ) ≠ 0 := by positivity
  have hu' : (u : ℝ) ≠ 0 := by positivity
  have hd' : (dₛ : ℝ) ≠ 0 := by positivity
  have hb' : (b₀ : ℝ) ≠ 0 := by positivity
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hh' : (h : ℝ) ≠ 0 := by positivity
  have hP' : (P : ℝ) ≠ 0 := by positivity
  have hleft : |Real.log ((a₀*u : ℕ) : ℝ)-L| ≤ η+E := by
    rw [Nat.cast_mul,Real.log_mul ha' hu']
    exact error_add (frozenLog_error hη ha) hU
  have hright : |Real.log ((dₛ*b₀*m : ℕ) : ℝ)-R| ≤ 3*η := by
    rw [Nat.cast_mul,Nat.cast_mul,Real.log_mul (mul_ne_zero hd' hb') hm',Real.log_mul hd' hb']
    exact (error_add (error_add (frozenLog_error hη hd) (frozenLog_error hη hb)) (frozenLog_error hη hm)).trans_eq
      (by ring)
  refine ⟨hleft,hright,(error_sub hleft hright).trans_eq (by ring),?_,?_⟩
  · have hp := frozenLog_error hη hP
    have hh := frozenLog_error hη hh
    cases active
    · simp only [D,Bool.false_eq_true,if_false,one_mul,zero_add,Nat.cast_mul,Real.log_mul hP' hh']
      exact (error_add hp hh).trans (by linarith)
    · change |Real.log ((u*P*h : ℕ) : ℝ)-(A+frozenLog η P+frozenLog η h)| ≤ _
      rw [Nat.cast_mul,Nat.cast_mul,Real.log_mul (mul_ne_zero hu' hP') hh',Real.log_mul hu' hP']
      exact (error_add (error_add hU hp) hh).trans_eq (by ring)
  · rw [Nat.cast_mul,Real.log_mul hd' hm']
    exact (error_add (frozenLog_error hη hd) (frozenLog_error hη hm)).trans_eq (by ring)

end
end B22BalancedMarkedFreeze

end

section

open Finset
open scoped Classical

namespace B22BalancedActiveSelection

noncomputable section

open B22BalancedMarkReading B22BalancedMarkChoices B22BalancedMarkExpansion B22BalancedMarked
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

def markAt {ε : ℝ} {n a : ℕ} {J : Finset ℕ} (f : MarkChoice ε n a J) (j : ℕ) : ℕ :=
  if h : j ∈ J then (f ⟨j,h⟩).1 else 1

theorem markAt_on {ε : ℝ} {n a : ℕ} {J : Finset ℕ} (f : MarkChoice ε n a J) {j : ℕ} (hj : j ∈ J) :
    eligibleMark ε n j (markAt f j) := by
  rw [markAt,dite_eq_left hj]
  exact (mem_filter.mp (f ⟨j,hj⟩).2).2

theorem markAt_injective_on {ε : ℝ} {n a : ℕ} {J : Finset ℕ} (f : MarkChoice ε n a J) :
    Set.InjOn (markAt f) J := by
  intro i hi j hj h
  exact mark_separated (markAt_on f hi) (h ▸ markAt_on f hj)

theorem chosenPrimes_eq_image {ε : ℝ} {n a : ℕ} {J : Finset ℕ} (f : MarkChoice ε n a J) :
    chosenPrimes f = J.image (markAt f) := by
  ext p
  constructor
  · intro hp
    obtain ⟨⟨j,hj⟩,_,he⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨j,hj,by rw [markAt,dite_eq_left hj]; exact he⟩
  · intro hp
    obtain ⟨j,hj,he⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨⟨j,hj⟩,mem_univ _,by rw [markAt,dite_eq_left hj] at he; exact he⟩

/-- The active group is chosen entirely from the index pattern. Its choice
does not depend on the values of the active mark primes. -/
def activeMarkIndices (J I : Finset ℕ) (k : ℕ) : Finset ℕ :=
  if h : 2*k ≤ J.card then (choose_active_mark_class J I k h).choose else ∅

theorem activeMarkIndices_spec (J I : Finset ℕ) (k : ℕ) (hJ : 2*k ≤ J.card) :
    let K := activeMarkIndices J I k
    K ⊆ J ∧ K.card = k ∧ (K ⊆ I ∨ Disjoint K I) := by
  dsimp only [activeMarkIndices]
  rw [dite_eq_left hJ]
  exact (choose_active_mark_class J I k hJ).choose_spec

def cutoffIndices {ε : ℝ} {n a : ℕ} {J : Finset ℕ}
    (f : MarkChoice ε n a J) (I : Finset ℕ) : Finset ℕ :=
  J.filter (fun j => markAt f j ∈ I)

/-- Moving the active group through the actual marked prime assignment keeps
its size and separated interval indices. The original truncated divisor
takes the active product either once or zero times. -/
theorem chosen_active_mark_factorization {ε : ℝ} {n a k : ℕ} {J : Finset ℕ}
    (f : MarkChoice ε n a J) (I : Finset ℕ) (hJ : 2*k ≤ J.card)
    (hSep : ∀ i ∈ J, ∀ j ∈ J, i < j → i+3 ≤ j) :
    let J₀ := activeMarkIndices J (cutoffIndices f I) k
    let K := J₀.image (markAt f)
    J₀ ⊆ J ∧ J₀.card=k ∧ K.card=k ∧ K ⊆ chosenPrimes f ∧
      (∀ i ∈ J₀, ∀ j ∈ J₀, i < j → i+3 ≤ j) ∧ (K ⊆ I ∨ Disjoint K I) ∧
      markProduct K = (∏ j ∈ J₀, markAt f j) ∧
      markProduct I = (if K ⊆ I then markProduct K else 1)*markProduct (I \ K) := by
  intro J₀ K
  obtain ⟨hJ₀,hJc,hclasses⟩ := activeMarkIndices_spec J (cutoffIndices f I) k hJ
  have hJ₀' : J₀ ⊆ J := hJ₀
  have hInj := (markAt_injective_on f).mono hJ₀'
  have hKc : K.card=k := by
    change (J₀.image (markAt f)).card=k
    rw [card_image_of_injOn hInj,hJc]
  have hKs : K ⊆ chosenPrimes f := by
    rw [chosenPrimes_eq_image]
    exact image_subset_image hJ₀
  have hKI : K ⊆ I ∨ Disjoint K I := by
    rcases hclasses with h | h
    · apply Or.inl
      intro p hp
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
      exact (mem_filter.mp (h hj)).2
    · apply Or.inr
      refine disjoint_left.mpr ?_
      intro p hp hpI
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
      exact disjoint_left.mp h hj (mem_filter.mpr ⟨hJ₀ hj,hpI⟩)
  refine ⟨hJ₀,hJc,hKc,hKs,fun i hi j hj h => hSep i (hJ₀ hi) j (hJ₀ hj) h,hKI,?_,
    marked_active_cutoff hKI⟩
  exact prod_image hInj

/-- The two original short weights after the normalized marked expansion and
the actual complementary cutoff on the opposite side. -/
theorem marked_pair_short_weights {ε : ℝ} {n a b : ℕ} (ha : 0 < a) (hb : b ≠ 1)
    (J : Finset ℕ) (hJ : J ⊆ shortMarkIndices ε n a)
    (hsq : ∀ j ∈ J, ∀ p ∈ markingPrimes ε n j a, ¬p^2 ∣ a) :
    shortWeight n a*shortWeight n b =
      ∑ f : MarkChoice ε n a J,
        ((∏ j : {j : ℕ // j ∈ J}, (markingPrimes ε n j.1 a).card : ℕ) : ℝ)⁻¹ *
          ∑ I ∈ (chosenPrimes f).powerset, (-1 : ℝ)^I.card *
            cutoffMoebius (cutoff n/markProduct I) (a/markProduct (chosenPrimes f)) *
            ∑ d ∈ b.divisors.filter (fun d => cutoff n < d), (ArithmeticFunction.moebius d : ℝ) := by
  rw [marked_choice_weight_exact ε n a ha J hJ hsq,shortWeight_eq_complement n b hb,sum_mul]
  refine sum_congr rfl fun f _ => ?_
  rw [mul_assoc,sum_mul]

end
end B22BalancedActiveSelection

end

section

open Finset
open scoped Classical

namespace B22BalancedMarkSelectionReading

noncomputable section

open B22BalancedMarkReading B22BalancedActiveSelection
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

def admissibleMarkGroup (I : Finset ℕ) (k : ℕ) (J : Finset ℕ) : Prop :=
  J ⊆ I ∧ J.card=2*k ∧ ∀ i ∈ J, ∀ j ∈ J, i<j → i+3≤j

def chosenMarkGroup (I : Finset ℕ) (k : ℕ) : Finset ℕ :=
  if h : ∃ J, admissibleMarkGroup I k J then h.choose else ∅

theorem chosenMarkGroup_spec {I : Finset ℕ} {k : ℕ}
    (h : ∃ J, admissibleMarkGroup I k J) :
    admissibleMarkGroup I k (chosenMarkGroup I k) := by
  rw [chosenMarkGroup,dite_eq_left h]
  exact h.choose_spec

theorem has_admissibleGroup {ε : ℝ} {n a k : ℕ} (h : ¬shortUnmarked ε k n a) :
    ∃ J, admissibleMarkGroup (shortMarkIndices ε n a) k J := by
  simpa only [shortUnmarked,not_not,admissibleMarkGroup] using h

private theorem markedIndex_iff {ε : ℝ} {n a j : ℕ} (ha : 0 < a) :
    j ∈ shortMarkIndices ε n a ↔
      j ∈ range (markIndexCount (Real.log (n : ℝ)) ε) ∧ (markingPrimes ε n j a).Nonempty := by
  constructor
  · rintro h
    obtain ⟨hJ,p,hp,hpn,hpa,hl,hu⟩ := mem_filter.mp h
    exact ⟨hJ,p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpa,ha.ne'⟩,hp,hpn,hl,hu⟩⟩
  · rintro ⟨hJ,p,hp⟩
    obtain ⟨hpf,hE⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hJ,p,hE.1,hE.2.1,Nat.dvd_of_mem_primeFactors hpf,hE.2.2.1,hE.2.2.2⟩

/-- The actual choice of the marked group can be frozen before reading the
active prime values. A collision can occur only at an omitted square. -/
theorem markIndex_reads_on_remainder {ε : ℝ} {n a : ℕ} (ha : 0 < a)
    (K : Finset ℕ) (hK : K ⊆ range (markIndexCount (Real.log (n : ℝ)) ε))
    (p : ℕ → ℕ) (hp : ∀ j ∈ K, eligibleMark ε n j (p j))
    (hnew : ∀ j ∈ K, ¬p j ∣ a) :
    shortMarkIndices ε n ((∏ j ∈ K, p j)*a) = shortMarkIndices ε n a ∪ K := by
  have hprod : 0 < ∏ j ∈ K, p j := prod_pos (fun j hj => (hp j hj).1.pos)
  ext j
  rw [markedIndex_iff (Nat.mul_pos hprod ha),mem_union,markedIndex_iff ha,← card_pos,
    mark_count_reads_on_remainder ha K p hp hnew]
  by_cases h : j ∈ K
  · simp [h,hK h]
  · simp only [h,ite_false,add_zero,or_false,card_pos]

theorem markChoice_from_index_assignment {ε : ℝ} {n a : ℕ} {J : Finset ℕ}
    (ha : 0 < a) (f : ℕ → ℕ) (hf : ∀ j ∈ J, eligibleMark ε n j (f j) ∧ f j ∣ a) :
    ∃ g : B22BalancedMarkChoices.MarkChoice ε n a J, ∀ j ∈ J, markAt g j = f j := by
  let g : B22BalancedMarkChoices.MarkChoice ε n a J := fun j =>
    ⟨f j.1,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(hf j.1 j.2).1.1,(hf j.1 j.2).2,ha.ne'⟩,
      (hf j.1 j.2).1⟩⟩
  exact ⟨g,fun j hj => by simp [markAt,hj,g]⟩

private theorem prime_dvd_prod_marks {r : ℕ} (hr : r.Prime) (K : Finset ℕ) (p : ℕ → ℕ) :
    r ∣ ∏ j ∈ K, p j ↔ ∃ j ∈ K, r ∣ p j := by
  induction K using Finset.induction with
  | empty => simp [hr.ne_one]
  | insert i s hi ih => simp only [prod_insert hi,hr.dvd_mul,ih,mem_insert,exists_eq_or_imp]

/-- A product of one prime from each of the prescribed disjoint intervals
determines those primes individually. -/
theorem mark_values_from_product {ε : ℝ} {n : ℕ} (K : Finset ℕ) (p t : ℕ → ℕ)
    (hp : ∀ j ∈ K, eligibleMark ε n j (p j))
    (ht : ∀ j ∈ K, eligibleMark ε n j (t j))
    (hEq : (∏ j ∈ K, p j) = ∏ j ∈ K, t j) :
    ∀ j ∈ K, p j = t j := by
  intro j hj
  have hd : p j ∣ ∏ i ∈ K, p i := (prime_dvd_prod_marks (hp j hj).1 K p).mpr ⟨j,hj,dvd_refl _⟩
  rw [hEq] at hd
  obtain ⟨i,hi,hiD⟩ := (prime_dvd_prod_marks (hp j hj).1 K t).mp hd
  have he := (Nat.prime_dvd_prime_iff_eq (hp j hj).1 (ht i hi).1).mp hiD
  have H : j=i := mark_separated (he ▸ hp j hj) (ht i hi)
  exact H ▸ he

/-- The index subset and the prime subset used in the original Möbius
expansion are in bijection. This retains the sign in every summand. -/
theorem sum_cutoffs_by_index {ε : ℝ} {n a : ℕ} {J : Finset ℕ}
    (f : B22BalancedMarkChoices.MarkChoice ε n a J) (w : Finset ℕ → ℝ) :
    (∑ I ∈ (B22BalancedMarkChoices.chosenPrimes f).powerset, (-1 : ℝ)^I.card*w I) =
      ∑ T ∈ J.powerset, (-1 : ℝ)^T.card*w (T.image (markAt f)) := by
  rw [chosenPrimes_eq_image]
  symm
  apply Finset.sum_nbij (fun T => T.image (markAt f))
  · intro T hT
    exact mem_powerset.mpr (image_subset_image (mem_powerset.mp hT))
  · intro T hT U hU he
    change T.image (markAt f) = U.image (markAt f) at he
    ext j
    constructor <;> intro hj
    · have hx : markAt f j ∈ U.image (markAt f) := he ▸ mem_image_of_mem _ hj
      obtain ⟨i,hi,hij⟩ := mem_image.mp hx
      have H := markAt_injective_on f (mem_powerset.mp hU hi) (mem_powerset.mp hT hj) hij
      exact H ▸ hi
    · have hx : markAt f j ∈ T.image (markAt f) := he.symm ▸ mem_image_of_mem _ hj
      obtain ⟨i,hi,hij⟩ := mem_image.mp hx
      have H := markAt_injective_on f (mem_powerset.mp hT hi) (mem_powerset.mp hU hj) hij
      exact H ▸ hi
  · intro I hI
    let T := J.filter (fun j => markAt f j ∈ I)
    refine ⟨T,mem_powerset.mpr (filter_subset _ _),?_⟩
    ext p
    constructor
    · rintro hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      exact (mem_filter.mp hi).2
    · rintro hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_powerset.mp hI hp)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hi,hp⟩)
  · intro T hT
    rw [card_image_of_injOn ((markAt_injective_on f).mono (mem_powerset.mp hT))]

end
end B22BalancedMarkSelectionReading

end

section

open Finset
open scoped Classical

namespace B22BalancedMarkedLeftExpansion

noncomputable section

open B22BalancedMarkChoices B22BalancedMarkExpansion B22BalancedMarkReading B22BalancedActiveSelection
open B22BalancedMarkSelectionReading
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

def markIndexProduct {ε : ℝ} {n a : ℕ} {J : Finset ℕ}
    (f : MarkChoice ε n a J) (T : Finset ℕ) : ℕ :=
  ∏ j ∈ T, markAt f j

theorem markIndexProduct_pos {ε : ℝ} {n a : ℕ} {J : Finset ℕ}
    (f : MarkChoice ε n a J) {T : Finset ℕ} (hT : T⊆ J) : 0 < markIndexProduct f T :=
  prod_pos fun j hj => (markAt_on f (hT hj)).1.pos

theorem markIndexProduct_eq_image {ε : ℝ} {n a : ℕ} {J : Finset ℕ}
    (f : MarkChoice ε n a J) {T : Finset ℕ} (hT : T⊆ J) :
    markIndexProduct f T = markProduct (T.image (markAt f)) := by
  exact (prod_image (f := fun p : ℕ => p) ((markAt_injective_on f).mono hT)).symm

theorem cutoff_prod_active {ε : ℝ} {n a k : ℕ} {J T : Finset ℕ}
    (f : MarkChoice ε n a J) (hT : T⊆ J) (hJ : 2*k≤ J.card) :
    let K := activeMarkIndices J T k
    markIndexProduct f T =
      (if K⊆ T then markIndexProduct f K else 1)*markIndexProduct f (T \ K) := by
  intro K
  obtain ⟨hK,_,h⟩ := activeMarkIndices_spec J T k hJ
  change K⊆ J at hK
  change K⊆ T ∨ Disjoint K T at h
  rcases h with h | h
  · rw [ite_eq_left h,mul_comm]
    exact (prod_sdiff (f := markAt f) h).symm
  · by_cases h' : K⊆ T
    · rw [ite_eq_left h',mul_comm]
      exact (prod_sdiff (f := markAt f) h').symm
    · rw [ite_eq_right h',one_mul,sdiff_eq_self_of_disjoint h.symm]

def selectedActiveTerm {ε : ℝ} {n a : ℕ} {J : Finset ℕ}
    (f : MarkChoice ε n a J) (T : Finset ℕ) (k : ℕ) : ℝ :=
  let K := activeMarkIndices J T k
  let u := markIndexProduct f K
  let a₀ := a/u
  let P₀ := markIndexProduct f (J \ K)
  let P₁ := markIndexProduct f (T \ K)
  (-1 : ℝ)^T.card*∑ h ∈ (a₀/P₀).divisors,
    if (if K⊆ T then u else 1)*P₁*h ≤ cutoff n then -(ArithmeticFunction.moebius h:ℝ) else 0

/-- The normalized original left Möbius weight in variables adapted to the
determinant, with the active product occurring only in the displayed sharp
inequality. The divisor support depends on the inactive variables. -/
theorem original_marked_left_expansion {ε : ℝ} {n a k : ℕ} (ha : 0<a)
    (J : Finset ℕ) (hJ : J⊆ shortMarkIndices ε n a) (hk : 2*k ≤ J.card)
    (hsq : ∀ j ∈ J, ∀ p ∈ markingPrimes ε n j a, ¬p^2 ∣ a) :
    shortWeight n a = ∑ f : MarkChoice ε n a J,
      ((∏ j : {j : ℕ // j∈J}, (markingPrimes ε n j.1 a).card : ℕ) : ℝ)⁻¹*
        ∑ T ∈ J.powerset, selectedActiveTerm f T k := by
  rw [marked_choice_weight_exact ε n a ha J hJ hsq]
  refine sum_congr rfl fun f _ => ?_
  congr 1
  rw [sum_cutoffs_by_index f]
  refine sum_congr rfl fun T hT => ?_
  have hTJ := mem_powerset.mp hT
  let K := activeMarkIndices J T k
  have hK : K⊆ J := (activeMarkIndices_spec J T k hk).1
  have hP := markIndexProduct_pos f hTJ
  have hAll :
      markProduct (chosenPrimes f)=markIndexProduct f K*markIndexProduct f (J \ K) := by
    rw [chosenPrimes_eq_image,← markIndexProduct_eq_image f (Subset.rfl : J⊆ J),mul_comm]
    exact (prod_sdiff (f := markAt f) hK).symm
  have hDiv : a/markProduct (chosenPrimes f)=(a/markIndexProduct f K)/markIndexProduct f (J \ K) := by
    rw [hAll,Nat.div_div_eq_div_mul]
  have hCut := cutoff_prod_active f hTJ hk
  change markIndexProduct f T =
    (if K⊆ T then markIndexProduct f K else 1)*markIndexProduct f (T \ K) at hCut
  simp only [selectedActiveTerm]
  rw [← markIndexProduct_eq_image f hTJ,hDiv,cutoffMoebius,sum_filter]
  congr 1
  refine sum_congr rfl fun h _ => ?_
  have he : h ≤ cutoff n/markIndexProduct f T ↔
    (if K⊆ T then markIndexProduct f K else 1)*markIndexProduct f (T \ K)*h ≤ cutoff n := by
    rw [Nat.le_div_iff_mul_le hP,← hCut,mul_comm]
  simpa only [he,K]

end
end B22BalancedMarkedLeftExpansion

end

section

open Finset
open scoped Classical

namespace B22BalancedMarkedGrouping

noncomputable section

open B22BalancedMarked

def boxActive (H Y : ℕ) (ε : ℝ) (J : Finset ℕ) : Finset ℕ :=
  let L := Real.log (H : ℝ)
  (Icc Y (4*Y)).filter fun a =>
    ∃ f : ℕ → ℕ, (∀ j ∈ J, (f j).Prime ∧ ¬ f j ∣ H ∧
      Real.exp ((2 : ℝ)^j*L^(ε/8)) < (f j : ℝ) ∧
      (f j : ℝ) ≤ Real.exp (2*((2 : ℝ)^j*L^(ε/8)))) ∧ a = ∏ j ∈ J, f j

def boxRough (H M₁ M₂ : ℕ) : Finset ℕ :=
  let z := Real.exp ((Real.log (H : ℝ))^(3/4 : ℝ))
  (Ioc M₁ M₂).filter (fun m => (m=1 ∨ z < (m.minFac : ℝ)) ∧ m.Coprime H)

def combinedCoefficient {ι : Type*} (s : Finset ι) (f : ι → ℕ) (w : ι → ℂ) (x : ℕ) : ℂ :=
  ∑ a ∈ s.filter (fun a => f a = x), w a

private def determinantWeight (Y a m : ℕ) : ℂ :=
  ((markBump ((a : ℝ)/Y)*(ArithmeticFunction.moebius m : ℝ)) : ℂ)

/-- Exact grouping of the separated product decompositions into the real
Chowla row on one admissible box. Both decompositions retain their signs. -/
theorem marked_box_grouping {ι κ : Type*}
    (H Y M₁ M₂ V₁ V₂ : ℕ) (ε : ℝ) (J : Finset ℕ) (hMV : M₂*V₂ < H)
    (s : Finset ι) (t : Finset κ) (q : ι → ℕ) (v : κ → ℕ)
    (w : ι → ℂ) (γ : κ → ℂ)
    (hq : ∀ i ∈ s, q i ∈ Icc 1 H) (hv : ∀ i ∈ t, v i ∈ Ioc V₁ V₂) :
    (∑ i ∈ s, ∑ a ∈ boxActive H Y ε J, ∑ m ∈ boxRough H M₁ M₂, ∑ l ∈ t,
      if a*q i+m*v l=H then w i*determinantWeight Y a m*γ l else 0) =
      ∑ Q ∈ Icc 1 H, combinedCoefficient s q w Q *
        markedRow H Y M₁ M₂ V₁ V₂ ε J (combinedCoefficient t v γ) Q := by
  let A := boxActive H Y ε J
  let M := boxRough H M₁ M₂
  let V := Ioc V₁ V₂
  let h (a m Q z : ℕ) : Prop := a*Q+m*z=H
  have hdet (a m : ℕ) (hm : m ∈ M) (Q z : ℕ) (hz : z ∈ V) :
      h a m Q z ↔ H-m*z=a*Q := by
    have hm₂ : m ≤ M₂ := (mem_Ioc.mp (mem_filter.mp hm).1).2
    have hz₂ : z ≤ V₂ := (mem_Ioc.mp hz).2
    have hle : m*z ≤ H := ((Nat.mul_le_mul hm₂ hz₂).trans_lt hMV).le
    dsimp [h]
    omega
  have hRight (a m Q : ℕ) (hm : m ∈ M) :
      (∑ l ∈ t, if h a m Q (v l) then determinantWeight Y a m*γ l else 0) =
        ∑ z ∈ V.filter (fun z => H-m*z=a*Q), determinantWeight Y a m*combinedCoefficient t v γ z := by
    rw [← sum_fiberwise_of_maps_to hv (fun l => if h a m Q (v l) then determinantWeight Y a m*γ l else 0),
      sum_filter]
    refine sum_congr rfl fun z hz => ?_
    have he (l : κ) (hl : l ∈ t.filter (fun l => v l=z)) : v l = z := (mem_filter.mp hl).2
    by_cases hZ : H-m*z=a*Q
    · rw [ite_eq_left hZ,combinedCoefficient,mul_sum]
      exact sum_congr rfl fun l hl => ite_eq_left (show h a m Q (v l) by rw [he l hl]; exact (hdet a m hm Q z hz).mpr hZ)
    · rw [ite_eq_right hZ]
      exact sum_eq_zero fun l hl => ite_eq_right (show ¬h a m Q (v l) by
        rw [he l hl]; exact fun H' => hZ ((hdet a m hm Q z hz).mp H'))
  have hInside (i : ι) :
      (∑ a ∈ A, ∑ m ∈ M, ∑ l ∈ t,
        if h a m (q i) (v l) then w i*determinantWeight Y a m*γ l else 0) =
        w i*markedRow H Y M₁ M₂ V₁ V₂ ε J (combinedCoefficient t v γ) (q i) := by
    calc
      _ = ∑ a ∈ A, ∑ m ∈ M, w i *
          ∑ l ∈ t, if h a m (q i) (v l) then determinantWeight Y a m*γ l else 0 := by
        refine sum_congr rfl fun a _ => sum_congr rfl fun m _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun l _ => ?_
        by_cases hh : h a m (q i) (v l) <;> simp [hh,mul_assoc]
      _ = ∑ a ∈ A, ∑ m ∈ M, w i *
          ∑ z ∈ V.filter (fun z => H-m*z=a*q i), determinantWeight Y a m*combinedCoefficient t v γ z := by
        exact sum_congr rfl fun a _ => sum_congr rfl fun m hm => congrArg (w i * ·) (hRight a m (q i) hm)
      _ = _ := by unfold markedRow; simp only [mul_sum]; rfl
  let F := markedRow H Y M₁ M₂ V₁ V₂ ε J (combinedCoefficient t v γ)
  calc
    _ = ∑ i ∈ s, w i * F (q i) := sum_congr rfl fun i _ => hInside i
    _ = ∑ Q ∈ Icc 1 H, ∑ i ∈ s.filter (fun i => q i=Q), w i*F (q i) :=
      (sum_fiberwise_of_maps_to hq (fun i => w i*F (q i))).symm
    _ = _ := by
      refine sum_congr rfl fun Q _ => ?_
      rw [combinedCoefficient,sum_mul]
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

end
end B22BalancedMarkedGrouping

end

section

open Finset
open scoped Classical

namespace B22BalancedMarkedBudget

noncomputable section

open B22BalancedMarked B22BalancedDivisorMoments

/-- A fixed divisor bound on the combined q coefficient pays its complete
Chowla pairing norm, including the actual support q ≤ H/Y. -/
theorem short_support_coefficient_l2 :
    ∃ C > (0 : ℝ), ∃ J : ℝ, ∀ H Y : ℕ, 4 ≤ H → 0 < Y →
      ∀ B : ℕ → ℂ,
        (∀ q ∈ Icc 1 H, H/Y < q → B q = 0) →
        (∀ q ∈ Icc 1 H, ‖B q‖ ≤ Real.log (H : ℝ)*(q.divisors.card : ℝ)^3) →
        (∑ q ∈ Icc 1 H, ‖B q‖^2) ≤ C*((H : ℝ)/(Y : ℝ))*(Real.log (H : ℝ))^J := by
  obtain ⟨C,hC,K,hτ⟩ := divisor_moment_bound 6
  let C' := max 1 C
  refine ⟨C'*(2 : ℝ)^K,by dsimp [C']; positivity,(K : ℝ)+2,?_⟩
  intro H Y hH hY B hz hb
  let N := H/Y
  let L := Real.log (H : ℝ)
  have hN : N ≤ H := Nat.div_le_self _ _
  have hHreal : (4 : ℝ) ≤ H := by exact_mod_cast hH
  have hL1 : 1 ≤ L := by
    have h := Real.log_two_gt_d9
    have h4 := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hHreal
    rw [show (4 : ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at h4
    dsimp [L]
    linarith
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hYr : (0 : ℝ) < Y := by positivity
  have hNF : (N : ℝ) ≤ (H : ℝ)/(Y : ℝ) :=
    (le_div_iff₀ hYr).mpr (by exact_mod_cast Nat.div_mul_le_self H Y)
  have hsum : (∑ q ∈ Ioc 0 N, (q.divisors.card : ℝ)^6) ≤ C'*(N : ℝ)*(2*L)^K := by
    by_cases h2 : 2 ≤ N
    · have hlog : Real.log (N : ℝ) ≤ L := Real.log_le_log (by exact_mod_cast (show 0 < N by omega))
        (by exact_mod_cast hN)
      have hL' : 1 + Real.log (N : ℝ) ≤ 2*L := by linarith
      exact (hτ N h2).trans (mul_le_mul
        (mul_le_mul_of_nonneg_right (le_max_right 1 C) (Nat.cast_nonneg _))
        (pow_le_pow_left₀ (by linarith [Real.log_natCast_nonneg N]) hL' K) (by positivity) (by positivity))
    · have hN' : N = 0 ∨ N = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ (not_le.mp h2))
      rcases hN' with h | h
      · simp [h,Ioc_eq_empty_of_le]
      · rw [h]
        have hI : Ioc 0 1 = ({1} : Finset ℕ) := by ext x; simp
        rw [hI]
        norm_num
        have h2L : (1 : ℝ) ≤ 2*L := by linarith
        exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ h2L)
  have hsupp : (Icc 1 H).filter (fun q => q ≤ N) = Ioc 0 N := by
    ext q
    simp only [mem_Ioc,mem_filter,mem_Icc]
    omega
  have he : (∑ q ∈ Icc 1 H, ‖B q‖^2) = ∑ q ∈ Ioc 0 N, ‖B q‖^2 := by
    rw [← hsupp,sum_filter]
    refine sum_congr rfl fun q hq => ?_
    by_cases hqN : q ≤ N
    · simp [hqN]
    · simp [hqN,hz q hq (not_le.mp hqN)]
  rw [he]
  calc
    _ ≤ ∑ q ∈ Ioc 0 N, L^2*(q.divisors.card : ℝ)^6 := by
      refine sum_le_sum fun q hq => ?_
      have hq' := mem_Ioc.mp hq
      have hB := hb q (mem_Icc.mpr ⟨hq'.1,hq'.2.trans hN⟩)
      calc
        _ ≤ (L*(q.divisors.card : ℝ)^3)^2 := pow_le_pow_left₀ (norm_nonneg _) hB _
        _ = _ := by ring
    _ ≤ L^2*(C'*(N : ℝ)*(2*L)^K) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ ≤ L^2*(C'*((H : ℝ)/(Y : ℝ))*(2*L)^K) := by
      have hC' : 0 ≤ C' := by dsimp [C']; positivity
      gcongr
    _ = _ := by
      rw [mul_pow,Real.rpow_add hL0,Real.rpow_natCast,Real.rpow_two]
      ring

/-- Cutting exceptional v coefficients by their fixed divisor envelope gives
exactly the pointwise bound required by the accepted Chowla estimate. -/
def boundedOppositeCoefficient (H : ℕ) (Cβ : ℝ) (γ : ℕ → ℂ) (v : ℕ) : ℂ :=
  if Real.log (H : ℝ)*(v.divisors.card : ℝ)^2 ≤ (Real.log (H : ℝ))^Cβ then γ v else 0

theorem boundedOppositeCoefficient_bound (H : ℕ) (Cβ : ℝ) {γ : ℕ → ℂ}
    (hγ : ∀ v, ‖γ v‖ ≤ Real.log (H : ℝ)*(v.divisors.card : ℝ)^2) (v : ℕ) :
    ‖boundedOppositeCoefficient H Cβ γ v‖ ≤ (Real.log (H : ℝ))^Cβ := by
  unfold boundedOppositeCoefficient
  split_ifs with h
  · exact (hγ v).trans h
  · rw [norm_zero]
    exact Real.rpow_nonneg (Real.log_natCast_nonneg _) _

end
end B22BalancedMarkedBudget

end

section

open Finset
open scoped Classical

namespace B22BalancedMarkedCoefficients

noncomputable section

open B22BalancedMarkedGrouping

structure LeftFactors where
  shortRemainder : ℕ
  longPrime : ℕ
  inactiveProduct : ℕ
  cutoffDivisor : ℕ

structure RightFactors where
  smoothDivisor : ℕ
  complementaryRemainder : ℕ
  longPrime : ℕ

def leftKey (r : LeftFactors) : ℕ := r.shortRemainder*r.longPrime

def rightKey (r : RightFactors) : ℕ := r.smoothDivisor*r.complementaryRemainder*r.longPrime

private theorem left_card {s : Finset LeftFactors}
    (hs : ∀ r ∈ s, 0 < r.longPrime ∧ r.inactiveProduct ∣ r.shortRemainder ∧
      r.cutoffDivisor ∣ r.shortRemainder) {q : ℕ} (hq : q ≠ 0) :
    (s.filter (fun r => leftKey r = q)).card ≤ q.divisors.card^3 := by
  let F := s.filter (fun r => leftKey r = q)
  have hcard : F.card ≤ (q.divisors ×ˢ (q.divisors ×ˢ q.divisors)).card := by
    apply card_le_card_of_injOn (fun r : LeftFactors => (r.longPrime,r.inactiveProduct,r.cutoffDivisor))
    · intro r hr
      change r ∈ F at hr
      obtain ⟨hr,hkey⟩ := mem_filter.mp hr
      have hd : r.shortRemainder ∣ q := hkey ▸ dvd_mul_right _ _
      have hp : r.longPrime ∣ q := hkey ▸ dvd_mul_left _ _
      obtain ⟨_,hd',hh⟩ := hs r hr
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hp,hq⟩,
        mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd'.trans hd,hq⟩,Nat.mem_divisors.mpr ⟨hh.trans hd,hq⟩⟩⟩
    · intro a ha b hb h
      have hEq : a.longPrime=b.longPrime ∧ a.inactiveProduct=b.inactiveProduct ∧ a.cutoffDivisor=b.cutoffDivisor := by
        simpa using h
      have hkA := (mem_filter.mp (show a ∈ F from ha)).2
      have hkB := (mem_filter.mp (show b ∈ F from hb)).2
      change a.shortRemainder*a.longPrime=q at hkA
      change b.shortRemainder*b.longPrime=q at hkB
      have hbPos := (hs b (mem_filter.mp (show b ∈ F from hb)).1).1
      rw [hEq.1] at hkA
      have he := Nat.eq_of_mul_eq_mul_right hbPos (hkA.trans hkB.symm)
      cases a
      cases b
      simp_all
  rw [card_product,card_product] at hcard
  exact hcard.trans_eq (by ring)

private theorem right_card {s : Finset RightFactors}
    (hs : ∀ r ∈ s, 0 < r.smoothDivisor ∧ 0 < r.complementaryRemainder)
    {v : ℕ} (hv : v ≠ 0) :
    (s.filter (fun r => rightKey r = v)).card ≤ v.divisors.card^2 := by
  let F := s.filter (fun r => rightKey r = v)
  have hcard : F.card ≤ (v.divisors ×ˢ v.divisors).card := by
    apply card_le_card_of_injOn (fun r : RightFactors => (r.smoothDivisor,r.complementaryRemainder))
    · intro r hr
      change r ∈ F at hr
      have hk := (mem_filter.mp hr).2
      have hd : r.smoothDivisor ∣ v := hk ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      have hp : r.complementaryRemainder ∣ v := hk ▸ dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hv⟩,Nat.mem_divisors.mpr ⟨hp,hv⟩⟩
    · intro a ha b hb h
      have hEq : a.smoothDivisor=b.smoothDivisor ∧ a.complementaryRemainder=b.complementaryRemainder := by simpa using h
      have hkA := (mem_filter.mp (show a ∈ F from ha)).2
      have hkB := (mem_filter.mp (show b ∈ F from hb)).2
      change a.smoothDivisor*a.complementaryRemainder*a.longPrime=v at hkA
      change b.smoothDivisor*b.complementaryRemainder*b.longPrime=v at hkB
      obtain ⟨hp,hl⟩ := hs b (mem_filter.mp (show b ∈ F from hb)).1
      rw [hEq.1,hEq.2] at hkA
      have he := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp hl) (hkA.trans hkB.symm)
      cases a
      cases b
      simp_all
  simpa only [pow_two,card_product] using hcard

/-- Combining the left factors on a fixed q costs three divisor choices.
All normalized marking factors and local signs can be kept in the weight. -/
theorem left_coefficient_bound {s : Finset LeftFactors}
    (hs : ∀ r ∈ s, 0 < r.longPrime ∧ r.inactiveProduct ∣ r.shortRemainder ∧
      r.cutoffDivisor ∣ r.shortRemainder) (w : LeftFactors → ℂ)
    {L : ℝ} (hL : 0 ≤ L) (hw : ∀ r ∈ s, ‖w r‖ ≤ L) (q : ℕ) (hq : q ≠ 0) :
    ‖combinedCoefficient s leftKey w q‖ ≤ L*(q.divisors.card : ℝ)^3 := by
  unfold combinedCoefficient
  calc
    _ ≤ ∑ r ∈ s.filter (fun r => leftKey r=q), ‖w r‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ s.filter (fun r => leftKey r=q), L := sum_le_sum fun r hr => hw r (mem_filter.mp hr).1
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast left_card hs hq) hL

/-- Combining the right factorization on a fixed v costs two divisor choices
and leaves no dependence on the rough divisor. -/
theorem right_coefficient_bound {s : Finset RightFactors}
    (hs : ∀ r ∈ s, 0 < r.smoothDivisor ∧ 0 < r.complementaryRemainder) (w : RightFactors → ℂ)
    {L : ℝ} (hL : 0 ≤ L) (hw : ∀ r ∈ s, ‖w r‖ ≤ L) (v : ℕ) (hv : v ≠ 0) :
    ‖combinedCoefficient s rightKey w v‖ ≤ L*(v.divisors.card : ℝ)^2 := by
  unfold combinedCoefficient
  calc
    _ ≤ ∑ r ∈ s.filter (fun r => rightKey r=v), ‖w r‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ s.filter (fun r => rightKey r=v), L := sum_le_sum fun r hr => hw r (mem_filter.mp hr).1
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast right_card hs hv) hL

end
end B22BalancedMarkedCoefficients

end

section

open Finset
open scoped Classical

namespace B22BalancedMarkedLeftRecords

noncomputable section

open B22BalancedMarkChoices B22BalancedMarkExpansion B22BalancedMarkReading B22BalancedActiveSelection
open B22BalancedMarkSelectionReading B22BalancedMarkedLeftExpansion B22BalancedMarkedCoefficients
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

def containsMarkProduct (ε : ℝ) (n : ℕ) (J : Finset ℕ) (v : ℕ) : Prop :=
  ∃ p : ℕ → ℕ, (∀ j ∈ J, eligibleMark ε n j (p j)) ∧ v=∏ j ∈ J, p j

def remainderChoiceCount (ε : ℝ) (n : ℕ) (J K : Finset ℕ) (a₀ : ℕ) : ℕ :=
  ∏ j : {j : ℕ // j∈J}, ((markingPrimes ε n j.1 a₀).card + if j.1∈K then 1 else 0)

private theorem mark_product_dvd_original {ε : ℝ} {n a : ℕ} {J : Finset ℕ}
    (f : MarkChoice ε n a J) {T : Finset ℕ} (hT : T⊆ J) :
    markIndexProduct f T ∣ a := by
  rw [markIndexProduct_eq_image f hT]
  have hsubset : T.image (markAt f) ⊆ a.primeFactors := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    rw [markAt,dite_eq_left (hT hj)]
    exact (mem_filter.mp (f ⟨j,hT hj⟩).2).1
  exact (prod_dvd_prod_of_subset _ _ _ hsubset).trans (Nat.prod_primeFactors_dvd a)

private theorem mark_product_subsets {ε : ℝ} {n a : ℕ} {J : Finset ℕ}
    (f : MarkChoice ε n a J) {K T : Finset ℕ} (hK : K⊆ T) :
    markIndexProduct f T = markIndexProduct f K * markIndexProduct f (T \ K) := by
  rw [mul_comm]
  exact (prod_sdiff (f := markAt f) hK).symm

theorem left_mark_record_forward {ε : ℝ} {n a p k : ℕ} (ha : 0<a) (hp : 0<p)
    {J T : Finset ℕ} (f : MarkChoice ε n a J)
    (hJ : J⊆ shortMarkIndices ε n a) (hT : T⊆ J) (hk : 2*k ≤ J.card)
    (hChosen : chosenMarkGroup (shortMarkIndices ε n a) k = J)
    (hSquare : ∀ j ∈ J, ∀ d ∈ markingPrimes ε n j a, ¬d^2∣a) :
    let K := activeMarkIndices J T k
    let u := markIndexProduct f K
    let a₀ := a/u
    let P₀ := markIndexProduct f (J \ K)
    let P₁ := markIndexProduct f (T \ K)
    let q := a₀*p
    0<a₀ ∧ a=u*a₀ ∧ a*p=u*q ∧ P₀∣a₀ ∧
      containsMarkProduct ε n K u ∧ containsMarkProduct ε n (J \ K) P₀ ∧
      containsMarkProduct ε n (T \ K) P₁ ∧
      chosenMarkGroup (shortMarkIndices ε n a₀ ∪ K) k=J ∧
      (∏ j : {j : ℕ // j∈J}, (markingPrimes ε n j.1 a).card) = remainderChoiceCount ε n J K a₀ := by
  intro K u a₀ P₀ P₁ q
  have hK : K⊆ J := (activeMarkIndices_spec J T k hk).1
  have hU := markIndexProduct_pos f hK
  have hUd := mark_product_dvd_original f hK
  have hEq : u*a₀=a := Nat.mul_div_cancel' hUd
  have ha₀ : 0<a₀ := Nat.div_pos (Nat.le_of_dvd ha hUd) hU
  have hP₀d : P₀∣a₀ := by
    have h := mark_product_dvd_original f (Subset.rfl : J⊆ J)
    rw [mark_product_subsets f hK] at h
    exact Nat.dvd_of_mul_dvd_mul_left hU ((congrArg (fun m => u*P₀∣m) hEq.symm).mp h)
  have hDistinct (j : ℕ) (hj : j∈K) : ¬markAt f j∣a₀ := by
    intro hD
    have hDiv : markAt f j∣u := Finset.dvd_prod_of_mem (markAt f) hj
    have hSq : markAt f j^2∣a := by
      apply (congrArg (fun m => markAt f j^2∣m) hEq).mp
      rw [pow_two]
      exact mul_dvd_mul hDiv hD
    have hmark : markAt f j∈markingPrimes ε n j a := by
      rw [markAt,dite_eq_left (hK hj)]
      exact (f ⟨j,hK hj⟩).2
    exact hSquare j (hK hj) _ hmark hSq
  have hI : K⊆ range (markIndexCount (Real.log (n:ℝ)) ε) := fun j hj =>
    (mem_filter.mp (hJ (hK hj))).1
  have hMarks : shortMarkIndices ε n a = shortMarkIndices ε n a₀ ∪ K := by
    conv_lhs => rw [← hEq]
    exact markIndex_reads_on_remainder ha₀ K hI (markAt f) (fun j hj => markAt_on f (hK hj)) hDistinct
  have hCount :
      (∏ j : {j : ℕ // j∈J}, (markingPrimes ε n j.1 a).card) = remainderChoiceCount ε n J K a₀ := by
    unfold remainderChoiceCount
    refine prod_congr rfl fun j _ => ?_
    conv_lhs => rw [← hEq]
    exact mark_count_reads_on_remainder ha₀ K (markAt f) (fun i hi => markAt_on f (hK hi)) hDistinct j.1
  refine ⟨ha₀,hEq.symm,?_,hP₀d,⟨markAt f,fun j hj => markAt_on f (hK hj),rfl⟩,
    ⟨markAt f,fun j hj => markAt_on f (mem_sdiff.mp hj).1,rfl⟩,
    ⟨markAt f,fun j hj => markAt_on f (hT (mem_sdiff.mp hj).1),rfl⟩,
    hMarks ▸ hChosen,hCount⟩
  dsimp only [q]
  rw [← hEq,mul_assoc]

def inactiveCutoffProduct (ε : ℝ) (n P₀ : ℕ) (I : Finset ℕ) : ℕ :=
  ∏ p ∈ P₀.primeFactors.filter (fun p => ∃ j ∈ I, eligibleMark ε n j p), p

/-- Once the inactive mark product is fixed, the portion read by the left
Möbius cutoff is determined for the entire rectangle. -/
theorem inactive_cutoff_product_reading {ε : ℝ} {n : ℕ} {J I : Finset ℕ} (hI : I ⊆ J)
    (p : ℕ → ℕ) (hp : ∀ j ∈ J, eligibleMark ε n j (p j)) :
    inactiveCutoffProduct ε n (∏ j ∈ J, p j) I = ∏ j ∈ I, p j := by
  have hInj : Set.InjOn p J := fun i hi j hj he => mark_separated (hp i hi) (he ▸ hp j hj)
  have he₁ : (∏ j ∈ J, p j).primeFactors = J.image p := by
    rw [← prod_image (f := fun x : ℕ => x) hInj]
    exact Nat.primeFactors_prod fun x hx => by
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact (hp j hj).1
  have he₂ : (J.image p).filter (fun x => ∃ j ∈ I, eligibleMark ε n j x) = I.image p := by
    ext x
    constructor
    · rintro hx
      obtain ⟨hx,⟨i,hi,hes⟩⟩ := mem_filter.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      have hij := mark_separated (hp j hj) hes
      exact mem_image_of_mem p (hij.symm ▸ hi)
    · rintro hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨mem_image_of_mem p (hI hj),⟨j,hj,hp j (hI hj)⟩⟩
  rw [inactiveCutoffProduct,he₁,he₂,prod_image (f := fun x : ℕ => x) (hInj.mono hI)]

end
end B22BalancedMarkedLeftRecords

end

section

open Finset
open scoped Classical

namespace B22BalancedMarkedRightExpansion

noncomputable section

open B22BalancedSmoothFactorSplit B22BalancedMarkReading
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

def smoothPart (Z a : ℕ) : Prop := ∀ p ∈ a.primeFactors, p≤ Z
def roughPart (Z a : ℕ) : Prop := ∀ p ∈ a.primeFactors, Z<p

theorem smooth_rough_coprime {Z a b : ℕ} (ha : 0<a) (hb : 0<b)
    (hs : smoothPart Z a) (hr : roughPart Z b) : a.Coprime b := by
  apply Nat.coprime_of_dvd
  intro p hp hpa hpb
  exact not_lt_of_ge (hs p (Nat.mem_primeFactors.mpr ⟨hp,hpa,ha.ne'⟩))
    (hr p (Nat.mem_primeFactors.mpr ⟨hp,hpb,hb.ne'⟩))

theorem smooth_rough_product_injective {Z a b x y : ℕ}
    (ha : 0<a) (hb : 0<b) (hx : 0<x) (hy : 0<y)
    (haS : smoothPart Z a) (hbR : roughPart Z b)
    (hxS : smoothPart Z x) (hyR : roughPart Z y) (he : a*b=x*y) : a=x ∧ b=y := by
  have ha_d : a∣x := (smooth_rough_coprime ha hy haS hyR).dvd_of_dvd_mul_right
    (he ▸ dvd_mul_right a b)
  have hx_d : x∣a := (smooth_rough_coprime hx hb hxS hbR).dvd_of_dvd_mul_right
    (he.symm ▸ dvd_mul_right x y)
  have h := Nat.dvd_antisymm ha_d hx_d
  refine ⟨h,?_⟩
  rw [← h] at he
  exact Nat.eq_of_mul_eq_mul_left ha he

def rightComplementFactors (Z U b : ℕ) : Finset (ℕ × ℕ) :=
  (b.divisors ×ˢ b.divisors).filter fun s =>
    smoothPart Z s.1 ∧ roughPart Z s.2 ∧ (s.1*s.2)∣b ∧ U<s.1*s.2

theorem rightComplementFactors_description {Z U b : ℕ} {s : ℕ × ℕ}
    (hs : s∈rightComplementFactors Z U b) :
    0<s.1 ∧ 0<s.2 ∧ smoothPart Z s.1 ∧ roughPart Z s.2 ∧ (s.1*s.2)∣b ∧ U<s.1*s.2 := by
  obtain ⟨h₀,hS,hR,hD,hU⟩ := mem_filter.mp hs
  obtain ⟨h₁,h₂⟩ := mem_product.mp h₀
  exact ⟨Nat.pos_of_mem_divisors h₁,Nat.pos_of_mem_divisors h₂,hS,hR,hD,hU⟩

/-- The original complementary cutoff splits exactly into smooth and
rough divisors. Both factors retain their Möbius signs. -/
theorem original_marked_right_expansion (n Z b : ℕ) (hb₀ : 0<b) (hb : b≠1) :
    shortWeight n b = ∑ s ∈ rightComplementFactors Z (cutoff n) b,
      (ArithmeticFunction.moebius s.1:ℝ)*(ArithmeticFunction.moebius s.2:ℝ) := by
  rw [shortWeight_eq_complement n b hb]
  symm
  apply sum_nbij (fun s : ℕ × ℕ => s.1*s.2)
  · intro s hs
    obtain ⟨_,_,_,_,hd,hu⟩ := rightComplementFactors_description hs
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hb₀.ne'⟩,hu⟩
  · intro s hs t ht he
    obtain ⟨hs₁,hs₂,hS₁,hS₂,_,_⟩ := rightComplementFactors_description hs
    obtain ⟨ht₁,ht₂,hT₁,hT₂,_,_⟩ := rightComplementFactors_description ht
    exact Prod.ext (smooth_rough_product_injective hs₁ hs₂ ht₁ ht₂ hS₁ hS₂ hT₁ hT₂ he).1
      (smooth_rough_product_injective hs₁ hs₂ ht₁ ht₂ hS₁ hS₂ hT₁ hT₂ he).2
  · intro d hd
    obtain ⟨⟨hdb,_⟩,hcut⟩ := (mem_filter.mp hd).imp_left Nat.mem_divisors.mp
    obtain ⟨f,y,hf,hy,hd',hfs,hys⟩ :=
      smooth_rough_factorization Z (Nat.pos_of_mem_divisors (mem_filter.mp hd).1)
    have hfy : f*y∣b := hd' ▸ hdb
    refine ⟨(f,y),mem_filter.mpr ⟨mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right f y).trans hfy,hb₀.ne'⟩,
        Nat.mem_divisors.mpr ⟨(dvd_mul_left y f).trans hfy,hb₀.ne'⟩⟩,
      hfs,hys,hfy,hd' ▸ hcut⟩,hd'.symm⟩
  · intro s hs
    obtain ⟨hs₁,hs₂,hS₁,hS₂,_,_⟩ := rightComplementFactors_description hs
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (smooth_rough_coprime hs₁ hs₂ hS₁ hS₂),
      Int.cast_mul]

/-- The residual rough variable is removed from the opposite marking test,
and the original physical product becomes the exact determinant variable. -/
theorem opposite_rough_reads_on_factor {ε : ℝ} {n k b Z p : ℕ} {s : ℕ × ℕ}
    (hL : 1≤ Real.log (n:ℝ)) (hε : 0<ε) (hε' : ε<1)
    (hZ : Real.exp ((Real.log (n:ℝ))^(3/4 : ℝ)) < (Z:ℝ)+1)
    (hs : s∈rightComplementFactors Z (cutoff n) b) :
    let b₀ := b/(s.1*s.2)
    let v := s.1*b₀*p
    b*p=s.2*v ∧ (shortUnmarked ε k n b ↔ shortUnmarked ε k n (s.1*b₀)) := by
  intro b₀ v
  obtain ⟨hs₁,hs₂,_,hR,hD,_⟩ := rightComplementFactors_description hs
  have hZ' (r : ℕ) (hr : r.Prime) (hD' : r∣s.2) :
      Real.exp ((Real.log (n:ℝ))^(3/4 : ℝ)) < (r:ℝ) := by
    have h := hR r (Nat.mem_primeFactors.mpr ⟨hr,hD',hs₂.ne'⟩)
    exact hZ.trans_le (by exact_mod_cast (show Z+1≤ r from h))
  have hB : b=(s.1*b₀)*s.2 := by
    have h := Nat.mul_div_cancel' hD
    change (s.1*s.2)*b₀=b at h
    rw [← h]
    ring
  constructor
  · rw [hB]
    unfold v
    ring
  · conv_lhs => rw [hB]
    exact opposite_unmarked_reads_on_remainder hL hε hε' hZ'

end
end B22BalancedMarkedRightExpansion

end

section

open Finset Filter
open scoped Classical Topology

namespace B22BalancedMarkedRanges

noncomputable section

open B22BalancedMarkedGrid B22BalancedMarkedBulkCells B22BalancedMarkedRightExpansion
open B22BalancedMarkedLeftRecords
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

theorem complement_rough_power_margin :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ dₛ m : ℕ,
      (dₛ : ℝ) ≤ Real.exp (Real.log (n : ℝ) ^ (9 / 10 : ℝ)) →
      cutoff n < dₛ * m → (n : ℝ) ^ (1 / 32 : ℝ) < (m : ℝ) := by
  have ht : Filter.Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ (1 / 10 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [ht.eventually_ge_atTop (32 : ℝ), Filter.eventually_ge_atTop (2 : ℕ)]
    with n hlarge hn
  intro dₛ m hd hcut
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn₀ := zero_lt_one.trans hn₁
  let L := Real.log (n : ℝ)
  have hL : 0 < L := Real.log_pos hn₁
  have hcombine : L ^ (9 / 10 : ℝ) * L ^ (1 / 10 : ℝ) = L := by
    rw [← Real.rpow_add hL]
    norm_num
  have hscale : L ^ (9 / 10 : ℝ) ≤ (1 / 32 : ℝ) * L := by
    have hmul := mul_le_mul_of_nonneg_left hlarge (Real.rpow_nonneg hL.le (9 / 10 : ℝ))
    linarith only [hcombine, hmul]
  have hs : (dₛ : ℝ) ≤ (n : ℝ) ^ (1 / 32 : ℝ) :=
    hd.trans (by rw [Real.rpow_def_of_pos hn₀]; exact Real.exp_le_exp.mpr (by simpa [mul_comm] using hscale))
  change ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊ < dₛ * m at hcut
  have hc : (n : ℝ) ^ (1 / 16 : ℝ) < (dₛ : ℝ) * m := by
    simpa only [Nat.cast_mul] using (Nat.floor_lt (by positivity)).mp hcut
  by_contra! hm
  refine (not_le_of_gt hc) ?_
  calc
    (dₛ : ℝ) * m ≤ (n : ℝ) ^ (1 / 32 : ℝ) * (n : ℝ) ^ (1 / 32 : ℝ) :=
      mul_le_mul hs hm (Nat.cast_nonneg m) (by positivity)
    _ ≤ (n : ℝ) ^ (1 / 16 : ℝ) := by
      rw [← Real.rpow_add hn₀]
      exact Real.rpow_le_rpow_of_exponent_le hn₁.le (by norm_num)

/-- Rounding the logarithmic cell's left endpoint costs at most a factor
two and one integer, leaving a power margin for the original Chowla scale. -/
theorem logCell_left_endpoint_scale {η : ℝ} (hη : 0< η) (he : Real.exp η≤2)
    {m : ℕ} (hm : 0< m) :
    (m:ℝ) < 2*((logCellEndpoint η (logCell η m):ℝ)+1) := by
  let j := logCell η m
  have hceil : 0<⌈Real.exp ((j:ℝ)*η)⌉₊ := Nat.lt_ceil.mpr (by simpa using Real.exp_pos _)
  have hLo : Real.exp ((j:ℝ)*η) ≤ (logCellEndpoint η j:ℝ)+1 := by
    unfold logCellEndpoint
    rw [Nat.cast_sub hceil,Nat.cast_one,sub_add_cancel]
    exact Nat.le_ceil _
  have h := (logCell_approx hη hm).2
  have hm' : (0:ℝ)< m := by exact_mod_cast hm
  have hJi : ((j+1:ℕ):ℝ)*η = (j:ℝ)*η+η := by push_cast; ring
  calc
    _ < Real.exp (((j+1:ℕ):ℝ)*η) := by
      rw [← Real.exp_log hm']
      apply Real.exp_lt_exp.mpr
      simpa only [Nat.cast_add,Nat.cast_one,j] using h
    _ = Real.exp ((j:ℝ)*η)*Real.exp η := by rw [hJi,Real.exp_add]
    _ ≤ _ := by
      rw [mul_comm (2:ℝ)]
      exact mul_le_mul hLo he (Real.exp_nonneg _) (by positivity)

theorem logarithmicCell_lower_height {η X : ℝ} (hη : 0< η) (he : Real.exp η≤2)
    {m : ℕ} (hm : 0< m) (hM : 2*(X+1)≤(m:ℝ)) :
    X≤(logCellEndpoint η (logCell η m):ℝ) := by
  linarith only [logCell_left_endpoint_scale hη he hm,hM]

def markShortLo (n i : ℕ) : ℕ := max (shortLower n) (2^i-1)
def markShortHi (n i : ℕ) : ℕ := min (shortUpper n) (2^(i+1)-1)
def markedShortWindow (n i : ℕ) : Finset ℕ := Ioc (markShortLo n i) (markShortHi n i)

theorem logIndex_eq_pow_window {a : ℕ} (ha : 0< a) (i : ℕ) :
    logIndex a=i ↔ (2:ℕ)^i≤ a ∧ a<2^(i+1) := by
  have h₂ : 0< Real.log 2 := Real.log_pos (by norm_num)
  let x := Real.log (a:ℝ)/Real.log 2
  have hx : 0≤ x := div_nonneg (Real.log_natCast_nonneg _) h₂.le
  have ha' : (0:ℝ)< a := by exact_mod_cast ha
  have hOne (j : ℕ) : (j:ℝ)≤ x ↔ (2:ℕ)^j≤ a := by
    rw [le_div_iff₀ h₂,← Real.log_pow,Real.log_le_log_iff (by positivity) ha']
    exact_mod_cast Iff.rfl
  have hTwo (j : ℕ) : x<(j:ℝ) ↔ a<(2:ℕ)^j := by
    rw [div_lt_iff₀ h₂,← Real.log_pow,Real.log_lt_log_iff ha' (by positivity)]
    exact_mod_cast Iff.rfl
  change ⌊x⌋₊=i ↔ _
  constructor
  · intro h
    refine ⟨(hOne i).mp ?_,(hTwo (i+1)).mp ?_⟩
    · rw [← h]
      exact Nat.floor_le hx
    · rw [← h,Nat.cast_add,Nat.cast_one]
      exact Nat.lt_floor_add_one _
  · rintro ⟨h₁,h₂'⟩
    apply Nat.le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.floor_lt hx).mpr ((hTwo (i+1)).mpr h₂'))
    · exact (Nat.le_floor_iff hx).mpr ((hOne i).mpr h₁)

theorem markedShortWindow_iff {n i a : ℕ} (ha : 0< a) :
    a∈markedShortWindow n i ↔ a∈Ioc (shortLower n) (shortUpper n) ∧ logIndex a=i := by
  rw [markedShortWindow,mem_Ioc,markShortLo,markShortHi,max_lt_iff,le_min_iff,mem_Ioc,logIndex_eq_pow_window ha]
  have h₁ : 0<(2:ℕ)^i := by positivity
  have h₂ : 0<(2:ℕ)^(i+1) := by positivity
  omega

end
end B22BalancedMarkedRanges

end

section

open scoped Classical

namespace B22BalancedMarkedCutoffGuards

noncomputable section

/-- One-sided freezing preserves an upper cutoff and charges omissions only
to the original threshold strip. -/
theorem guarded_upper {x y b e : ℝ} (h : |x-y|≤e) :
    (y≤b-e → x≤b) ∧ (x≤b → ¬ y≤b-e → |x-b|≤2*e) := by
  have h' := abs_le.mp h
  constructor
  · intro hy
    linarith
  · intro hx hy
    exact abs_le.mpr ⟨by linarith [lt_of_not_ge hy],by linarith⟩

/-- The strict original lower cutoff is preserved by the shifted frozen
comparison, including the treatment of equality and the omitted strip. -/
theorem guarded_lower {x y b e : ℝ} (h : |x-y|≤e) :
    (b+e<y → b<x) ∧ (b<x → ¬ b+e<y → |x-b|≤2*e) := by
  have h' := abs_le.mp h
  constructor
  · intro hy
    linarith
  · intro hx hy
    exact abs_le.mpr ⟨by linarith,by linarith [le_of_not_gt hy]⟩

theorem guarded_abs {x y b e : ℝ} (h : |x-y|≤e) :
    (|y|≤b-e → |x|≤b) ∧ (|x|≤b → ¬ |y|≤b-e → |(|x|)-b|≤2*e) := by
  have hs : |(|x|)-(|y|)| ≤ e := (abs_abs_sub_abs_le_abs_sub _ _).trans h
  exact guarded_upper hs

structure MarkedReadings where
  leftShort : ℝ
  rightShort : ℝ
  truncatedDivisor : ℝ
  oppositeDivisor : ℝ

structure MarkedBounds where
  leftLower : ℝ
  leftUpper : ℝ
  rightLower : ℝ
  rightUpper : ℝ
  ratioUpper : ℝ
  originalCutoff : ℝ

def sharpMarkedComparisons (t : MarkedBounds) (r : MarkedReadings) : Prop :=
  t.leftLower < r.leftShort ∧ r.leftShort ≤ t.leftUpper ∧
  t.rightLower < r.rightShort ∧ r.rightShort ≤ t.rightUpper ∧
  |r.leftShort-r.rightShort| ≤ t.ratioUpper ∧
  r.truncatedDivisor ≤ t.originalCutoff ∧ t.originalCutoff < r.oppositeDivisor

def frozenMarkedComparisons (t : MarkedBounds) (r : MarkedReadings) (e : ℝ) : Prop :=
  t.leftLower+e < r.leftShort ∧ r.leftShort ≤ t.leftUpper-e ∧
  t.rightLower+e < r.rightShort ∧ r.rightShort ≤ t.rightUpper-e ∧
  |r.leftShort-r.rightShort| ≤ t.ratioUpper-e ∧
  r.truncatedDivisor ≤ t.originalCutoff-e ∧ t.originalCutoff+e < r.oppositeDivisor

def markedThresholdStrip (t : MarkedBounds) (r : MarkedReadings) (e : ℝ) : Prop :=
  |r.leftShort-t.leftLower|≤e ∨ |r.leftShort-t.leftUpper|≤e ∨
  |r.rightShort-t.rightLower|≤e ∨ |r.rightShort-t.rightUpper|≤e ∨
  |(|r.leftShort-r.rightShort|)-t.ratioUpper|≤e ∨
  |r.truncatedDivisor-t.originalCutoff|≤e ∨ |r.oppositeDivisor-t.originalCutoff|≤e

/-- An accepted frozen rectangle has all the original sharp inequalities.
Every lost original record is in one of the seven original physical strips. -/
theorem frozenMarkedComparisons_correct (t : MarkedBounds) (r f : MarkedReadings) (e : ℝ)
    (hl : |r.leftShort-f.leftShort|≤e) (hr : |r.rightShort-f.rightShort|≤e)
    (hRatio : |(r.leftShort-r.rightShort)-(f.leftShort-f.rightShort)|≤e)
    (hd : |r.truncatedDivisor-f.truncatedDivisor|≤e)
    (hc : |r.oppositeDivisor-f.oppositeDivisor|≤e) :
    (frozenMarkedComparisons t f e → sharpMarkedComparisons t r) ∧
    (sharpMarkedComparisons t r → ¬frozenMarkedComparisons t f e → markedThresholdStrip t r (2*e)) := by
  unfold frozenMarkedComparisons sharpMarkedComparisons markedThresholdStrip
  constructor
  · rintro ⟨hL,hL',hR,hR',hRat,hD,hC⟩
    exact ⟨(guarded_lower hl).1 hL,(guarded_upper hl).1 hL',
      (guarded_lower hr).1 hR,(guarded_upper hr).1 hR',(guarded_abs hRatio).1 hRat,
      (guarded_upper hd).1 hD,(guarded_lower hc).1 hC⟩
  · rintro ⟨hL,hL',hR,hR',hRat,hD,hC⟩ hfail
    by_contra h
    simp only [not_or] at h
    exact hfail ⟨by by_contra hn; exact h.1 ((guarded_lower hl).2 hL hn),
      by by_contra hn; exact h.2.1 ((guarded_upper hl).2 hL' hn),
      by by_contra hn; exact h.2.2.1 ((guarded_lower hr).2 hR hn),
      by by_contra hn; exact h.2.2.2.1 ((guarded_upper hr).2 hR' hn),
      by by_contra hn; exact h.2.2.2.2.1 ((guarded_abs hRatio).2 hRat hn),
      by by_contra hn; exact h.2.2.2.2.2.1 ((guarded_upper hd).2 hD hn),
      by by_contra hn; exact h.2.2.2.2.2.2 ((guarded_lower hc).2 hC hn)⟩

theorem log_ratio_eq_sharp {a b κ : ℝ} (ha : 0<a) (hb : 0<b) :
    |Real.log a-Real.log b|≤κ ↔ max a b ≤ Real.exp κ * min a b := by
  rw [abs_le]
  have hL (x y : ℝ) (hx : 0<x) (hy : 0<y) :
      Real.log x-Real.log y≤κ ↔ x≤Real.exp κ*y := by
    rw [← Real.log_div hx.ne' hy.ne',← Real.exp_le_exp,Real.exp_log (div_pos hx hy),div_le_iff₀ hy]
  constructor
  · rintro ⟨h₁,h₂⟩
    have h₁' : Real.log b-Real.log a≤κ := by linarith
    by_cases h : a≤b
    · rw [max_eq_right h,min_eq_left h]
      exact (hL b a hb ha).mp h₁'
    · rw [max_eq_left (le_of_not_ge h),min_eq_right (le_of_not_ge h)]
      exact (hL a b ha hb).mp h₂
  · intro h
    have h₁ := (hL b a hb ha).mpr ((le_max_right _ _).trans (h.trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_nonneg _))))
    have h₂ := (hL a b ha hb).mpr ((le_max_left _ _).trans (h.trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_nonneg _))))
    exact ⟨by linarith,h₂⟩

end
end B22BalancedMarkedCutoffGuards

end

section

open Finset
open scoped Classical

namespace B22BalancedMarkedRecordInverse

noncomputable section

open B22BalancedMarkChoices B22BalancedMarkReading B22BalancedActiveSelection
open B22BalancedMarkSelectionReading B22BalancedMarkedLeftExpansion B22BalancedMarkedLeftRecords
open B22BalancedMarkedRightExpansion B22BalancedMarkedGrouping
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

/-- The active and inactive products reconstruct the original prime choice
uniquely. This permits a finite reindexing with no multiplicity factor per
marked interval. -/
theorem choice_eq_of_active_inactive_products {ε : ℝ} {n a : ℕ} {J K : Finset ℕ}
    (hK : K⊆ J) (f g : MarkChoice ε n a J)
    (he : markIndexProduct f K = markIndexProduct g K)
    (he' : markIndexProduct f (J \ K) = markIndexProduct g (J \ K)) : f=g := by
  have hA := mark_values_from_product K (markAt f) (markAt g)
    (fun j hj => markAt_on f (hK hj)) (fun j hj => markAt_on g (hK hj)) he
  have hI := mark_values_from_product (J \ K) (markAt f) (markAt g)
    (fun j hj => markAt_on f (mem_sdiff.mp hj).1) (fun j hj => markAt_on g (mem_sdiff.mp hj).1) he'
  funext j
  apply Subtype.ext
  have h (i : ℕ) (hi : i∈J) : markAt f i=markAt g i := by
    by_cases H : i∈K
    · exact hA i H
    · exact hI i (mem_sdiff.mpr ⟨hi,H⟩)
  have h' := h j.1 j.2
  simpa only [markAt,dite_eq_left j.2,Subtype.eta] using h'

theorem reconstruct_mark_choice {ε : ℝ} {n a₀ u P₀ : ℕ} {J K : Finset ℕ}
    (ha₀ : 0< a₀) (hK : K⊆ J) (hD : P₀∣a₀)
    (hU : containsMarkProduct ε n K u) (hP : containsMarkProduct ε n (J \ K) P₀) :
    ∃ f : MarkChoice ε n (u*a₀) J,
      markIndexProduct f K=u ∧ markIndexProduct f (J \ K)=P₀ := by
  obtain ⟨p,hp,hpu⟩ := hU
  obtain ⟨t,ht,htP⟩ := hP
  have hu : 0< u := by
    rw [hpu]
    exact prod_pos fun j hj => (hp j hj).1.pos
  let z (j : ℕ) := if j∈K then p j else t j
  have hz (j : ℕ) (hj : j∈J) : eligibleMark ε n j (z j) ∧ z j ∣ u*a₀ := by
    by_cases h : j∈K
    · rw [show z j=p j from ite_eq_left h]
      have hpD : p j∣u := hpu.symm ▸ Finset.dvd_prod_of_mem p h
      exact ⟨hp j h,dvd_mul_of_dvd_left hpD a₀⟩
    · rw [show z j=t j from ite_eq_right h]
      have hj' := mem_sdiff.mpr ⟨hj,h⟩
      have htD : t j∣P₀ := htP.symm ▸ Finset.dvd_prod_of_mem t hj'
      exact ⟨ht j hj',dvd_mul_of_dvd_right (htD.trans hD) u⟩
  obtain ⟨f,hf⟩ := markChoice_from_index_assignment (Nat.mul_pos hu ha₀) z hz
  refine ⟨f,?_,?_⟩
  · exact (show markIndexProduct f K = ∏ j ∈ K, p j from
      prod_congr rfl fun j hj => (hf j (hK hj)).trans (ite_eq_left hj)).trans hpu.symm
  · rw [htP]
    exact prod_congr rfl fun j hj => (hf j (mem_sdiff.mp hj).1).trans (ite_eq_right (mem_sdiff.mp hj).2)

theorem roughPart_minFac_iff {n m : ℕ} (hm : 0< m) :
    roughPart ⌊Real.exp ((Real.log (n:ℝ))^(3/4 : ℝ))⌋₊ m ↔
      m=1 ∨ Real.exp ((Real.log (n:ℝ))^(3/4 : ℝ))<(m.minFac:ℝ) := by
  let Z := Real.exp ((Real.log (n:ℝ))^(3/4 : ℝ))
  have hZ : 0≤Z := Real.exp_nonneg _
  by_cases h : m=1
  · subst m
    simp [roughPart]
  · simp only [h,false_or]
    constructor
    · intro hR
      have hmin := Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime h,Nat.minFac_dvd m,hm.ne'⟩
      exact (Nat.floor_lt hZ).mp (hR m.minFac hmin)
    · intro hR r hr
      have hmin := Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hr).two_le (Nat.dvd_of_mem_primeFactors hr)
      exact (Nat.floor_lt hZ).mpr (hR.trans_le (by exact_mod_cast hmin))

end
end B22BalancedMarkedRecordInverse

end

section

open Finset
open scoped Classical

namespace B22BalancedMarkedRecordPool

noncomputable section

open B22BalancedMarkSelectionReading B22BalancedMarkReading B22BalancedActiveSelection
open B22BalancedMarkedLeftRecords B22BalancedMarkedRightExpansion B22BalancedMarkedCoefficients
open B22BalancedMarkedRanges B22BalancedMarkedCutoffGuards B22BalancedMarkedBlockReduction
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

def boundedLeftFactors (n : ℕ) : Finset LeftFactors :=
  let N := Ioc 0 n
  (N ×ˢ (N ×ˢ (N ×ˢ N))).image fun r => ⟨r.1,r.2.1,r.2.2.1,r.2.2.2⟩

def boundedRightFactors (n : ℕ) : Finset RightFactors :=
  let N := Ioc 0 n
  (N ×ˢ (N ×ˢ N)).image fun r => ⟨r.1,r.2.1,r.2.2⟩

theorem boundedLeftFactors_iff (n : ℕ) (l : LeftFactors) :
    l∈boundedLeftFactors n ↔ l.shortRemainder∈Ioc 0 n ∧ l.longPrime∈Ioc 0 n ∧
      l.inactiveProduct∈Ioc 0 n ∧ l.cutoffDivisor∈Ioc 0 n := by
  cases l
  constructor
  · intro hl
    obtain ⟨⟨a,p,P,h⟩,hr,he⟩ := mem_image.mp hl
    cases he
    simpa only [mem_product] using hr
  · rintro ⟨ha,hp,hP,hh⟩
    exact mem_image.mpr ⟨⟨_,_,_,_⟩,mem_product.mpr ⟨ha,mem_product.mpr ⟨hp,mem_product.mpr ⟨hP,hh⟩⟩⟩,rfl⟩

theorem boundedRightFactors_iff (n : ℕ) (r : RightFactors) :
    r∈boundedRightFactors n ↔ r.smoothDivisor∈Ioc 0 n ∧ r.complementaryRemainder∈Ioc 0 n ∧ r.longPrime∈Ioc 0 n := by
  cases r
  constructor
  · intro hr
    obtain ⟨⟨a,b,p⟩,hl,he⟩ := mem_image.mp hr
    cases he
    simpa only [mem_product] using hl
  · rintro ⟨ha,hb,hp⟩
    exact mem_image.mpr ⟨⟨_,_,_⟩,mem_product.mpr ⟨ha,mem_product.mpr ⟨hb,hp⟩⟩,rfl⟩

structure MarkPattern (ε : ℝ) (k n : ℕ) where
  selected : Finset ℕ
  cutoffPart : Finset ℕ
  set_size : selected.card=2*k
  cutoff_subset : cutoffPart⊆ selected
  in_intervals : selected⊆ range (markIndexCount (Real.log (n:ℝ)) ε)
  separated : ∀ i ∈ selected, ∀ j ∈ selected, i< j → i+3≤ j

def MarkPattern.active {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) : Finset ℕ :=
  activeMarkIndices J.selected J.cutoffPart k

theorem MarkPattern.active_valid {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) :
    J.active⊆ J.selected ∧ J.active.card=k ∧ (J.active⊆ J.cutoffPart ∨ Disjoint J.active J.cutoffPart) :=
  activeMarkIndices_spec J.selected J.cutoffPart k J.set_size.ge

def markedLeftPool {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) : Finset LeftFactors :=
  (boundedLeftFactors n).filter (fun l =>
    leftKey l∈Icc 1 n ∧ l.longPrime.Prime ∧ cutoff n< l.longPrime ∧
    containsMarkProduct ε n (J.selected \ J.active) l.inactiveProduct ∧ l.inactiveProduct∣l.shortRemainder ∧
    l.cutoffDivisor∣l.shortRemainder/l.inactiveProduct ∧
    chosenMarkGroup (shortMarkIndices ε n l.shortRemainder ∪ J.active) k=J.selected)

def markedRightPool (ε : ℝ) (k n : ℕ) (restrictOpposite : Bool) : Finset RightFactors :=
  let Z := ⌊Real.exp ((Real.log (n:ℝ))^(3/4 : ℝ))⌋₊
  (boundedRightFactors n).filter (fun r =>
    rightKey r∈Icc 1 n ∧ r.longPrime.Prime ∧ cutoff n< r.longPrime ∧ smoothPart Z r.smoothDivisor ∧
    (restrictOpposite=true → shortUnmarked ε k n (r.smoothDivisor*r.complementaryRemainder)))

def markedLeftCoefficient {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (l : LeftFactors) : ℂ :=
  (((remainderChoiceCount ε n J.selected J.active l.shortRemainder:ℝ)⁻¹ *
    ((-1:ℝ)^J.cutoffPart.card * -(ArithmeticFunction.moebius l.cutoffDivisor:ℝ)) *
    Real.log (l.longPrime:ℝ) : ℝ):ℂ)

def markedRightCoefficient (r : RightFactors) : ℂ :=
  (((ArithmeticFunction.moebius r.smoothDivisor:ℝ)*Real.log (r.longPrime:ℝ):ℝ):ℂ)

def leftShortProduct (u : ℕ) (l : LeftFactors) : ℕ := u*l.shortRemainder
def rightShortProduct (m : ℕ) (r : RightFactors) : ℕ := r.smoothDivisor*r.complementaryRemainder*m

def leftTruncatedDivisor {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (u : ℕ) (l : LeftFactors) : ℕ :=
  (if J.active⊆ J.cutoffPart then u else 1)*
    inactiveCutoffProduct ε n l.inactiveProduct (J.cutoffPart \ J.active)*l.cutoffDivisor

def rightComplementDivisor (m : ℕ) (r : RightFactors) : ℕ := r.smoothDivisor*m

def recordSharp {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (i : ℕ × ℕ)
    (u m : ℕ) (l : LeftFactors) (r : RightFactors) : Prop :=
  leftShortProduct u l∈markedShortWindow n i.1 ∧ rightShortProduct m r∈markedShortWindow n i.2 ∧
  comparable n (leftShortProduct u l) (rightShortProduct m r) ∧
  leftTruncatedDivisor J u l≤ cutoff n ∧ cutoff n< rightComplementDivisor m r

def recordBoundaries (n : ℕ) (i : ℕ × ℕ) : MarkedBounds :=
  ⟨Real.log (markShortLo n i.1:ℝ),Real.log (markShortHi n i.1:ℝ),
    Real.log (markShortLo n i.2:ℝ),Real.log (markShortHi n i.2:ℝ),
    (logScale n)^(3/50 : ℝ),Real.log (cutoff n:ℝ)⟩

def exactRecordReadings {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (u m : ℕ)
    (l : LeftFactors) (r : RightFactors) : MarkedReadings :=
  ⟨Real.log (leftShortProduct u l:ℝ),Real.log (rightShortProduct m r:ℝ),
    Real.log (leftTruncatedDivisor J u l:ℝ),Real.log (rightComplementDivisor m r:ℝ)⟩

theorem recordSharp_log_iff {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (i : ℕ × ℕ)
    (u m : ℕ) (l : LeftFactors) (r : RightFactors)
    (hl₀ : 0< markShortLo n i.1) (hl₁ : 0< markShortHi n i.1)
    (hr₀ : 0< markShortLo n i.2) (hr₁ : 0< markShortHi n i.2)
    (hU : 0< cutoff n) (ha : 0< leftShortProduct u l) (hb : 0< rightShortProduct m r)
    (hd : 0< leftTruncatedDivisor J u l) (he : 0< rightComplementDivisor m r) :
    recordSharp J i u m l r ↔ sharpMarkedComparisons (recordBoundaries n i) (exactRecordReadings J u m l r) := by
  have hlt {a b : ℕ} (ha : 0< a) (hb : 0< b) :
      Real.log (a:ℝ)< Real.log (b:ℝ) ↔ a< b := by
    rw [Real.log_lt_log_iff (by positivity) (by positivity)]
    exact_mod_cast Iff.rfl
  have hle {a b : ℕ} (ha : 0< a) (hb : 0< b) :
      Real.log (a:ℝ)≤ Real.log (b:ℝ) ↔ a≤ b := by
    rw [Real.log_le_log_iff (by positivity) (by positivity)]
    exact_mod_cast Iff.rfl
  unfold recordSharp sharpMarkedComparisons recordBoundaries exactRecordReadings markedShortWindow
  simp only [mem_Ioc, hlt hl₀ ha, hle ha hl₁, hlt hr₀ hb, hle hb hr₁, hle hd hU, hlt hU he]
  rw [log_ratio_eq_sharp (by exact_mod_cast ha) (by exact_mod_cast hb)]
  change _ ∧ _ ∧ comparable n _ _ ∧ _ ↔ _ ∧ _ ∧ _ ∧ _ ∧ comparable n _ _ ∧ _
  tauto

end
end B22BalancedMarkedRecordPool

end

/-! ## The exact signed expansion of the marked block -/

section

open Finset
open scoped Classical

namespace B22BalancedMarkedOriginalRecords

noncomputable section

open B22BalancedMarkChoices B22BalancedMarkReading B22BalancedActiveSelection
open B22BalancedMarkSelectionReading B22BalancedMarkedLeftExpansion B22BalancedMarkedLeftRecords
open B22BalancedMarkedRightExpansion B22BalancedMarkedRecordInverse B22BalancedMarkedCoefficients
open B22BalancedMarkedRecordPool B22BalancedMarkedRanges
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

abbrev OriginalLeftRecord (ε : ℝ) (n : ℕ) (J : Finset ℕ) :=
  Σ p : ProductRow, Σ _ : MarkChoice ε n p.1 J, ℕ

abbrev OriginalRightRecord := Σ _ : ProductRow, ℕ × ℕ

def originalLeftRecords {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) : Finset (OriginalLeftRecord ε n J.selected) :=
  ((primeProducts n).filter (fun p => ¬shortUnmarked ε k n p.1 ∧ chosenMarkGroup (shortMarkIndices ε n p.1) k=J.selected)).sigma
    (fun p => (univ : Finset (MarkChoice ε n p.1 J.selected)).sigma fun f =>
      (p.1/markIndexProduct f J.selected).divisors)

def originalRightRecords (n : ℕ) : Finset OriginalRightRecord :=
  let Z := ⌊Real.exp ((Real.log (n:ℝ))^(3/4 : ℝ))⌋₊
  (primeProducts n).sigma fun p => rightComplementFactors Z (cutoff n) p.1

def decodeOriginalLeft {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n)
    (x : OriginalLeftRecord ε n J.selected) : ℕ × LeftFactors :=
  let u := markIndexProduct x.2.1 J.active
  (u,⟨x.1.1/u,x.1.2,markIndexProduct x.2.1 (J.selected \ J.active),x.2.2⟩)

def decodeOriginalRight (x : OriginalRightRecord) : ℕ × RightFactors :=
  (x.2.2,⟨x.2.1,x.1.1/(x.2.1*x.2.2),x.1.2⟩)

theorem index_product_dvd_short_factor {ε : ℝ} {n a : ℕ} {J K : Finset ℕ}
    (f : MarkChoice ε n a J) (hK : K⊆ J) :
    markIndexProduct f K∣a := by
  rw [markIndexProduct_eq_image f hK]
  have hsub : K.image (markAt f) ⊆ a.primeFactors := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    rw [markAt,dite_eq_left (hK hj)]
    exact (mem_filter.mp (f ⟨j,hK hj⟩).2).1
  exact (prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd a)

theorem decodeLeft_reconstructs_original {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n)
    (x : OriginalLeftRecord ε n J.selected) :
    let u := (decodeOriginalLeft J x).1
    let l := (decodeOriginalLeft J x).2
    leftShortProduct u l=x.1.1 ∧ l.longPrime=x.1.2 ∧ u*leftKey l=physical x.1 := by
  intro u l
  have hUd := index_product_dvd_short_factor x.2.1 J.active_valid.1
  have he : u*l.shortRemainder=x.1.1 := Nat.mul_div_cancel' hUd
  refine ⟨he,rfl,?_⟩
  change u*(l.shortRemainder*x.1.2)=x.1.1*x.1.2
  rw [← mul_assoc,he]

theorem decodeRight_reconstructs_original (n : ℕ) {x : OriginalRightRecord} (hx : x∈originalRightRecords n) :
    let m := (decodeOriginalRight x).1
    let r := (decodeOriginalRight x).2
    rightShortProduct m r=x.1.1 ∧ r.longPrime=x.1.2 ∧ m*rightKey r=physical x.1 := by
  intro m r
  have hd := (rightComplementFactors_description (mem_sigma.mp hx).2).2.2.2.2.1
  have he : (r.smoothDivisor*m)*r.complementaryRemainder=x.1.1 := Nat.mul_div_cancel' hd
  have he' : rightShortProduct m r=x.1.1 := by
    unfold rightShortProduct
    rw [mul_right_comm,he]
  refine ⟨he',rfl,?_⟩
  change m*(r.smoothDivisor*r.complementaryRemainder*x.1.2)=x.1.1*x.1.2
  rw [← mul_assoc,mul_comm m]
  exact congrArg (·*x.1.2) he'

theorem decodeLeft_injective {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) :
    Function.Injective (decodeOriginalLeft J) := by
  rintro ⟨x,f,h⟩ ⟨y,g,j⟩ he
  have hx₁ := (decodeLeft_reconstructs_original J ⟨x,f,h⟩).1
  have hy₁ := (decodeLeft_reconstructs_original J ⟨y,g,j⟩).1
  have hx₂ := (decodeLeft_reconstructs_original J ⟨x,f,h⟩).2.1
  have hy₂ := (decodeLeft_reconstructs_original J ⟨y,g,j⟩).2.1
  have hrow : x=y := Sigma.ext
    (hx₁.symm.trans ((congrArg (fun z => leftShortProduct z.1 z.2) he).trans hy₁))
    (heq_of_eq (hx₂.symm.trans ((congrArg (fun z => z.2.longPrime) he).trans hy₂)))
  cases hrow
  have he₁ := congrArg Prod.fst he
  have he₂ := congrArg (fun z => z.2.inactiveProduct) he
  have he₃ := congrArg (fun z => z.2.cutoffDivisor) he
  have hfg : f=g := choice_eq_of_active_inactive_products J.active_valid.1 f g he₁ he₂
  change h=j at he₃
  simp [hfg,he₃]

theorem decodeRight_injective_on (n : ℕ) :
    Set.InjOn decodeOriginalRight (originalRightRecords n) := by
  rintro ⟨x,s⟩ hx ⟨y,t⟩ hy he
  have hx₁ := (decodeRight_reconstructs_original n hx).1
  have hy₁ := (decodeRight_reconstructs_original n hy).1
  have hx₂ := (decodeRight_reconstructs_original n hx).2.1
  have hy₂ := (decodeRight_reconstructs_original n hy).2.1
  have hrow : x=y := Sigma.ext
    (hx₁.symm.trans ((congrArg (fun z => rightShortProduct z.1 z.2) he).trans hy₁))
    (heq_of_eq (hx₂.symm.trans ((congrArg (fun z => z.2.longPrime) he).trans hy₂)))
  have hs : s=t := Prod.ext (congrArg (fun z => z.2.smoothDivisor) he) (congrArg Prod.fst he)
  simp [hrow,hs]

/-- Removing squares above the first marking threshold is enough to make the
choice normalization and original chosen group readable on the remainder. -/
def noLargePrimeSquare (ε : ℝ) (n a : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → Real.exp ((Real.log (n:ℝ))^(ε/8))<(p:ℝ) → ¬p^2∣a

theorem noLargePrimeSquare_marks {ε : ℝ} {n a : ℕ} {J : Finset ℕ}
    (h : noLargePrimeSquare ε n a) :
    ∀ j ∈ J, ∀ p ∈ markingPrimes ε n j a, ¬p^2∣a := by
  intro j _ p hp
  have ht := (mem_filter.mp hp).2
  have hscale : Real.exp ((Real.log (n:ℝ))^(ε/8)) ≤
      Real.exp ((2:ℝ)^j*(Real.log (n:ℝ))^(ε/8)) :=
    Real.exp_le_exp.mpr (le_mul_of_one_le_left (Real.rpow_nonneg (Real.log_natCast_nonneg _) _)
      (one_le_pow₀ (by norm_num)))
  exact h p ht.1 (hscale.trans_lt ht.2.2.1)

end
end B22BalancedMarkedOriginalRecords

end

section

open Finset
open scoped Classical

namespace B22BalancedMarkedForward

noncomputable section

open B22BalancedMarkChoices B22BalancedMarkReading B22BalancedActiveSelection
open B22BalancedMarkSelectionReading B22BalancedMarkedLeftExpansion B22BalancedMarkedLeftRecords
open B22BalancedMarkedRightExpansion B22BalancedMarkedRecordInverse B22BalancedMarkedCoefficients
open B22BalancedMarkedRecordPool B22BalancedMarkedRanges B22BalancedMarkedOriginalRecords
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

def originalLeftRecordWeight {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n)
    (x : OriginalLeftRecord ε n J.selected) : ℂ :=
  (((((∏ j : {j : ℕ // j∈J.selected}, (markingPrimes ε n j.1 x.1.1).card : ℕ):ℝ)⁻¹) *
    ((-1:ℝ)^J.cutoffPart.card * -(ArithmeticFunction.moebius x.2.2:ℝ)) * Real.log (x.1.2:ℝ):ℝ):ℂ)

def originalRightRecordWeight (x : OriginalRightRecord) : ℂ :=
  (((ArithmeticFunction.moebius x.2.1:ℝ)*(ArithmeticFunction.moebius x.2.2:ℝ) *
    Real.log (x.1.2:ℝ):ℝ):ℂ)

theorem decodeLeft_preserves_original_cutoff_and_weight {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n)
    (x : OriginalLeftRecord ε n J.selected)
    (hx : x∈originalLeftRecords J) (hsq : noLargePrimeSquare ε n x.1.1) :
    let u := (decodeOriginalLeft J x).1
    let l := (decodeOriginalLeft J x).2
    leftTruncatedDivisor J u l=markIndexProduct x.2.1 J.cutoffPart*x.2.2 ∧
      originalLeftRecordWeight J x=markedLeftCoefficient J l := by
  intro u l
  obtain ⟨hp,_,hgroup⟩ := mem_filter.mp (mem_sigma.mp hx).1
  have hmark := has_admissibleGroup (mem_filter.mp (mem_sigma.mp hx).1).2.1
  have hJ : J.selected⊆ shortMarkIndices ε n x.1.1 := by
    exact (congrArg (fun S : Finset ℕ => S⊆shortMarkIndices ε n x.1.1) hgroup).mp
      (chosenMarkGroup_spec hmark).1
  have hpp := products_info (mem_filter.mp hp).1
  have hRecord := left_mark_record_forward hpp.1 hpp.2.1 x.2.1 hJ J.cutoff_subset J.set_size.ge hgroup
    (noLargePrimeSquare_marks hsq)
  have hCut :=
    inactive_cutoff_product_reading (J := J.selected \ J.active) (I := J.cutoffPart \ J.active)
      (fun j hj => mem_sdiff.mpr ⟨J.cutoff_subset (mem_sdiff.mp hj).1,(mem_sdiff.mp hj).2⟩)
      (markAt x.2.1) (fun j hj => markAt_on x.2.1 (mem_sdiff.mp hj).1)
  have hC := cutoff_prod_active x.2.1 J.cutoff_subset J.set_size.ge
  constructor
  · unfold leftTruncatedDivisor
    change (if J.active⊆ J.cutoffPart then markIndexProduct x.2.1 J.active else 1)*
        inactiveCutoffProduct ε n (markIndexProduct x.2.1 (J.selected \ J.active))
          (J.cutoffPart \ J.active)*x.2.2 = markIndexProduct x.2.1 J.cutoffPart*x.2.2
    rw [show inactiveCutoffProduct ε n (markIndexProduct x.2.1 (J.selected \ J.active)) (J.cutoffPart \ J.active)=
      markIndexProduct x.2.1 (J.cutoffPart \ J.active) from hCut]
    exact congrArg (·*x.2.2) hC.symm
  · unfold originalLeftRecordWeight markedLeftCoefficient
    have he : (∏ j : {j : ℕ // j∈J.selected}, (markingPrimes ε n j.1 x.1.1).card) =
        remainderChoiceCount ε n J.selected J.active l.shortRemainder := hRecord.2.2.2.2.2.2.2.2
    rw [he]
    rfl

set_option maxHeartbeats 2000000 in
theorem decodeLeft_mem_pool {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n)
    {x : OriginalLeftRecord ε n J.selected}
    (hx : x∈originalLeftRecords J) (hsq : noLargePrimeSquare ε n x.1.1) :
    let u := (decodeOriginalLeft J x).1
    let l := (decodeOriginalLeft J x).2
    u∈Ioc 0 n ∧ containsMarkProduct ε n J.active u ∧ l∈markedLeftPool J := by
  intro u l
  obtain ⟨hp,hmarked,hgroup⟩ := mem_filter.mp (mem_sigma.mp hx).1
  obtain ⟨hprod,hprime⟩ := mem_filter.mp hp
  have hJ : J.selected⊆ shortMarkIndices ε n x.1.1 := by
    exact (congrArg (fun S : Finset ℕ => S⊆shortMarkIndices ε n x.1.1) hgroup).mp
      (chosenMarkGroup_spec (has_admissibleGroup hmarked)).1
  obtain ⟨ha₀,hEq,_,hP₀,hAct,hP,_,hRead,_⟩ :=
    left_mark_record_forward (products_info hprod).1 hprime.pos x.2.1 hJ J.cutoff_subset J.set_size.ge
      hgroup (noLargePrimeSquare_marks hsq)
  have hU : 0< u := markIndexProduct_pos x.2.1 J.active_valid.1
  have hUd : u∣x.1.1 := index_product_dvd_short_factor x.2.1 J.active_valid.1
  have hinfo := products_info hprod
  have huN := (Nat.le_of_dvd hinfo.1 hUd).trans hinfo.2.2.2.2.1
  have haN : l.shortRemainder≤ n := (Nat.div_le_self _ _).trans hinfo.2.2.2.2.1
  have hP₀p : 0< l.inactiveProduct := markIndexProduct_pos x.2.1 (sdiff_subset)
  have hP₀n : l.inactiveProduct≤ n := (Nat.le_of_dvd ha₀ hP₀).trans haN
  have hh₀ := (mem_sigma.mp (mem_sigma.mp hx).2).2
  have hh₁ : l.cutoffDivisor∈(l.shortRemainder/l.inactiveProduct).divisors := by
    have hAll : markIndexProduct x.2.1 J.selected=u*l.inactiveProduct := by
      rw [mul_comm]
      exact (prod_sdiff (f := markAt x.2.1) J.active_valid.1).symm
    have he : x.1.1/markIndexProduct x.2.1 J.selected=l.shortRemainder/l.inactiveProduct := by
      rw [hAll,← Nat.div_div_eq_div_mul] <;> rfl
    change x.2.2∈(x.1.1/markIndexProduct x.2.1 J.selected).divisors at hh₀
    exact he ▸ hh₀
  have hhN := (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hh₁).2)
    (Nat.dvd_of_mem_divisors hh₁)).trans ((Nat.div_le_self _ _).trans haN)
  have hq₀ : 0< leftKey l := Nat.mul_pos ha₀ hprime.pos
  have hqN : leftKey l≤ n := (Nat.le_mul_of_pos_left _ hU).trans
    ((decodeLeft_reconstructs_original J x).2.2.symm ▸ hinfo.2.2.1)
  have hpCut : cutoff n< l.longPrime := (mem_Ioc.mp (mem_sigma.mp hprod).2).1
  refine ⟨mem_Ioc.mpr ⟨hU,huN⟩,hAct, mem_filter.mpr ⟨?_,?_⟩⟩
  · exact (boundedLeftFactors_iff n l).mpr
      ⟨mem_Ioc.mpr ⟨ha₀,haN⟩,mem_Ioc.mpr ⟨hprime.pos,hinfo.2.2.2.2.2⟩,
        mem_Ioc.mpr ⟨hP₀p,hP₀n⟩,mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hh₁,hhN⟩⟩
  · exact ⟨mem_Icc.mpr ⟨hq₀,hqN⟩,hprime,hpCut,hP,hP₀,Nat.dvd_of_mem_divisors hh₁,hRead⟩

theorem decodeRight_mem_pool {ε : ℝ} {k n : ℕ} (restrict : Bool)
    (hL : 1≤ Real.log (n:ℝ)) (hε : 0< ε) (hε' : ε<1)
    {x : OriginalRightRecord} (hx : x∈originalRightRecords n)
    (hOpp : restrict=true → shortUnmarked ε k n x.1.1) :
    let m := (decodeOriginalRight x).1
    let r := (decodeOriginalRight x).2
    let Z := ⌊Real.exp ((Real.log (n:ℝ))^(3/4 : ℝ))⌋₊
    m∈Ioc 0 n ∧ roughPart Z m ∧ r∈markedRightPool ε k n restrict := by
  intro m r Z
  obtain ⟨hp,hFactors⟩ := mem_sigma.mp hx
  obtain ⟨hProd,hPrime⟩ := mem_filter.mp hp
  have hinfo := products_info hProd
  obtain ⟨hD₀,hm₀,hS,hR,hd,_⟩ := rightComplementFactors_description hFactors
  have hmN : m≤ n := (Nat.le_of_dvd hinfo.1 ((dvd_mul_left _ _).trans hd)).trans hinfo.2.2.2.2.1
  have hDₙ : r.smoothDivisor≤ n := (Nat.le_of_dvd hinfo.1 ((dvd_mul_right _ _).trans hd)).trans hinfo.2.2.2.2.1
  have hb₀ : 0< r.complementaryRemainder :=
    Nat.div_pos (Nat.le_of_dvd hinfo.1 hd) (Nat.mul_pos hD₀ hm₀)
  have hbN : r.complementaryRemainder≤ n := (Nat.div_le_self _ _).trans hinfo.2.2.2.2.1
  have hv₀ : 0< rightKey r := Nat.mul_pos (Nat.mul_pos hD₀ hb₀) hPrime.pos
  have hvN : rightKey r≤ n := (Nat.le_mul_of_pos_left _ hm₀).trans
    ((decodeRight_reconstructs_original n hx).2.2.symm ▸ hinfo.2.2.1)
  have hpr : cutoff n< r.longPrime := (mem_Ioc.mp (mem_sigma.mp hProd).2).1
  have hread := opposite_rough_reads_on_factor (p := x.1.2) (k := k) hL hε hε'
    (Nat.lt_floor_add_one (Real.exp ((Real.log (n:ℝ))^(3/4 : ℝ)))) hFactors
  refine ⟨mem_Ioc.mpr ⟨hm₀,hmN⟩,hR, mem_filter.mpr
    ⟨(boundedRightFactors_iff n r).mpr
      ⟨mem_Ioc.mpr ⟨hD₀,hDₙ⟩,mem_Ioc.mpr ⟨hb₀,hbN⟩,mem_Ioc.mpr ⟨hPrime.pos,hinfo.2.2.2.2.2⟩⟩,
      mem_Icc.mpr ⟨hv₀,hvN⟩,hPrime,hpr,hS,fun h => hread.2.mp (hOpp h)⟩⟩

theorem decodeRight_preserves_weight (x : OriginalRightRecord) :
    originalRightRecordWeight x =
      (ArithmeticFunction.moebius (decodeOriginalRight x).1:ℂ)*markedRightCoefficient (decodeOriginalRight x).2 := by
  unfold originalRightRecordWeight markedRightCoefficient decodeOriginalRight
  push_cast
  ring

end
end B22BalancedMarkedForward

end
