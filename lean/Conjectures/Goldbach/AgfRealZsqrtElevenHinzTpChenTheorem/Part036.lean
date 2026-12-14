import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part030
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part034
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part024
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part025
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part028
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part015

-- Adapted from AntZsqrt3HinzTotallyPositiveChenV2/Part036.lean (hengbote, 3b82b896a, Apache-2.0).
-- The discriminant-44 version uses new arithmetic and compatible estimates.
section
namespace Zsqrt3Chen.HinzSwitch
open HinzVaughan HinzDivisorEnergy HinzDivisorMoment

noncomputable def paperSwitchThreshold (x a : ℝ) : ℝ := x^(1/4-a/2)

theorem paperSwitchThreshold_sq {x a : ℝ} (hx : 0 ≤ x) :
    (paperSwitchThreshold x a)^2 = x^(1/2-a) := by
  unfold paperSwitchThreshold
  rw [←Real.rpow_natCast,←Real.rpow_mul hx]
  congr 1
  push_cast
  ring

theorem paperSwitchThreshold_log {x a : ℝ} (hx : 0 < x) :
    Real.log (paperSwitchThreshold x a) = (1/4-a/2)*Real.log x := by
  exact Real.log_rpow hx _

theorem paperSwitchThreshold_lt_cube {x a : ℝ} (hx : 1 < x) (ha : 0 ≤ a) :
    paperSwitchThreshold x a < x^(1/3:ℝ) := by
  exact Real.rpow_lt_rpow_of_exponent_lt hx (by linarith)

theorem paperSwitchThreshold_sq_le_sqrt {x a z : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a)
    (hz₀ : 0 ≤ z) (hz : z ≤ paperSwitchThreshold x a) :
    z^2 ≤ x^(1/2-a) ∧ z^2 ≤ Real.sqrt x := by
  have hsq : z^2 ≤ (paperSwitchThreshold x a)^2 :=
    pow_le_pow_left₀ hz₀ hz 2
  rw [paperSwitchThreshold_sq (zero_le_one.trans hx)] at hsq
  refine ⟨hsq,hsq.trans ?_⟩
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)

theorem exists_paperSwitchThreshold {x a : ℝ} (hx : 1 < x) (ha : 0 ≤ a)
    (hscale : (3/2:ℝ) ≤ paperSwitchThreshold x a) :
    ∃ z : ℝ, 1 ≤ z ∧ paperSwitchThreshold x a - 1 < z ∧ z ≤ paperSwitchThreshold x a ∧
      (∀ I : Id, normI I ≠ z) ∧ z^2 ≤ x^(1/2-a) ∧ z^2 ≤ Real.sqrt x ∧ z < x^(1/3:ℝ) := by
  obtain ⟨z,hz₁,hnear,hz,hzN⟩ := exists_nonintegral_switch_cutoff _ hscale
  obtain ⟨hsq,hsqrt⟩ := paperSwitchThreshold_sq_le_sqrt hx.le ha (zero_le_one.trans hz₁) hz
  exact ⟨z,hz₁,hnear,hz,hzN,hsq,hsqrt,hz.trans_lt (paperSwitchThreshold_lt_cube hx ha)⟩

end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open HinzMitsuiUnweightedSector HinzMobius GoldenDirectSieve UniqueFactorizationMonoid Filter
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

set_option maxHeartbeats 900000 in
theorem switch_idealDensity_pos {r s : ℝ} (hn : r*s= -2) (hr : 3<r) :
    0 < idealDensity r s := by
  have hr0 : 0 < r := by linarith only [hr]
  have hs : s<0 := by
    by_contra! h
    linarith [mul_nonneg hr0.le h]
  exact div_pos (Real.log_pos (one_lt_pow₀ (by linarith : 1 < 1+3*r) (by decide : (2:ℕ)≠0))) (by linarith)

set_option maxHeartbeats 900000 in
noncomputable def exclusionBudget (C t : ℝ) : ℝ :=
  Real.exp 1*(C+2*Real.log (2*t)+1/Real.log 2)

set_option maxHeartbeats 900000 in
theorem switch_tilt_uniform {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r) :
    ∃ C : ℝ, 0≤ C ∧ ∀ t≥2, ∀ ξ : GZ, ξ≠0 →
      normI (prin ξ)≤ Real.exp (Real.exp t) →
      (∀ S : Finset Id, (∀ p∈S, Prime p) →
        (∑ p∈S,localAbsTilt ξ ((2*t)⁻¹) p)≤270+exclusionBudget C t) ∧
      Real.exp (-3*exclusionBudget C t)≤ badEulerProduct ξ := by
  obtain ⟨C,hC,h⟩ := golden_prime_reciprocal_upper ht hn hr
  refine ⟨C,hC,?_⟩
  intro t ht2 ξ hξ hN
  let B := Real.exp (2*t)
  let δ := (2*t)⁻¹
  have hB : Real.exp 4≤ B := Real.exp_le_exp.mpr (by linarith)
  have hB' : Real.exp 1≤ B := Real.exp_le_exp.mpr (by linarith)
  have hδ : δ≤1/4 := by
    simpa only [δ,one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) (show 4≤2*t by linarith)
  have hδ₀ : 0≤δ := inv_nonneg.mpr (by linarith)
  have h3 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have he : Real.log (normI (prin ξ))≤ Real.exp t :=
    (Real.log_le_log (zero_lt_one.trans_le (normI_ge_one (prin_ne hξ))) hN).trans_eq (Real.log_exp _)
  have hEB : Real.exp t≤ B := Real.exp_le_exp.mpr (by linarith)
  have hRat : Real.log (normI (prin ξ))/(Real.log 2*B)≤1/Real.log 2 := by
    apply (div_le_div_iff₀ (mul_pos h3 (Real.exp_pos _)) h3).mpr
    have hm := mul_le_mul_of_nonneg_left (he.trans hEB) h3.le
    linarith only [hm, show Real.log (normI (prin ξ))*Real.log 2=Real.log 2*Real.log (normI (prin ξ)) by ring]
  have hBad (S : Finset Id) (hS : ∀ p∈S, Prime p ∧ ¬IsCoprime p (prin ξ)) :
      (∑ p∈S,localAbsTilt ξ δ p)≤ exclusionBudget C t := by
    have hb := bad_prime_tilt_sum hξ hB S hS
    dsimp only at hb
    rw [show Real.log B=2*t from Real.log_exp _] at hb
    refine hb.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ hRat) (Real.exp_pos _).le)
    have hh := h B hB'
    rw [show Real.log B=2*t from Real.log_exp _] at hh
    exact hh
  constructor
  · intro S hS
    rw [←Finset.sum_filter_add_sum_filter_not S (fun p=> IsCoprime p (prin ξ))]
    exact add_le_add (correction_good_tilt_total ht hn hr ξ hδ _ (fun p hp=>
      ⟨hS p (Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2⟩))
      (hBad _ (fun p hp=>⟨hS p (Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2⟩))
  · refine (Real.exp_le_exp.mpr ?_).trans (badEulerProduct_lower ξ)
    let S := excludedPrimeIdeals ξ
    have hS (p : Id) (hp : p∈S) : Prime p ∧ ¬IsCoprime p (prin ξ) := by
      have h := prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
      exact ⟨h,(mem_excludedPrimeIdeals hξ h).mp hp⟩
    have hsum : (∑ p∈S,(normI p)⁻¹)≤ exclusionBudget C t := by
      refine (Finset.sum_le_sum (fun p hp=>?_)).trans (hBad S hS)
      obtain ⟨hP,hb⟩ := hS p hp
      rw [localAbsTilt_bad ξ δ hP hb,←Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (normI_ge_one hP.ne_zero) (by linarith)
    linarith

set_option maxHeartbeats 900000 in
theorem switch_double_log_error_growth {C κ η : ℝ} (hη : 0<η) :
    ∀ᶠ t : ℝ in atTop,
    (306+6*κ*t)*Real.exp (270+4*exclusionBudget C t)≤η*Real.exp t := by
  let a := 8*Real.exp 1
  let A := (306+6*κ)*Real.exp (270+4*Real.exp 1*(C+1/Real.log 2))*(2:ℝ)^a
  have hT : Tendsto (fun t : ℝ => A*(t^(1+a)/Real.exp t)) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=A)).mul
      ((isLittleO_rpow_exp_atTop (1+a)).tendsto_div_nhds_zero)
  have he : ∀ᶠ t : ℝ in atTop, A*(t^(1+a)/Real.exp t)<η :=
    hT.eventually (gt_mem_nhds hη)
  filter_upwards [he,eventually_ge_atTop (1:ℝ)] with t ht ht1
  have ht0 := zero_lt_one.trans_le ht1
  have hB : 0<2*t := by linarith
  have hx : Real.exp (270+4*exclusionBudget C t) =
      Real.exp (270+4*Real.exp 1*(C+1/Real.log 2))*(2:ℝ)^a*t^a := by
    rw [exclusionBudget,show 270+4*(Real.exp 1*(C+2*Real.log (2*t)+1/Real.log 2)) =
      (270+4*Real.exp 1*(C+1/Real.log 2)) + Real.log (2*t)*a by dsimp [a]; ring,
      Real.exp_add,←Real.rpow_def_of_pos hB,Real.mul_rpow (by norm_num : 0≤(2:ℝ)) ht0.le]
    ring
  have hh : 306+6*κ*t≤(306+6*κ)*t := by linarith
  calc
    _ ≤ ((306+6*κ)*t)*Real.exp (270+4*exclusionBudget C t) :=
      mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le
    _ = A*t^(1+a) := by
      rw [hx,Real.rpow_add ht0,Real.rpow_one]
      dsimp [A]
      ring
    _ ≤ _ := by
      rw [←mul_div_assoc] at ht
      exact ((div_lt_iff₀ (Real.exp_pos t)).mp ht).le


set_option maxHeartbeats 900000 in
theorem paperG_uniform_lower {r s c ε : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (hc : 0< c) (hε : 0<ε) :
    ∃ X : ℝ, 1< X ∧ ∀ x≥ X, ∀ ξ : GZ, ξ≠0 → normI (prin ξ)≤ x →
      ∀ y : ℝ, 1≤ y → c*Real.log x≤ Real.log y →
        (1-ε)*idealDensity r s*Real.log y*(neutralEulerConstant*badEulerProduct ξ)≤ paperG ξ ⊤ y := by
  let κ := idealDensity r s
  let K := neutralEulerConstant
  have hκ : 0<κ := switch_idealDensity_pos hn hr
  have hK : 0< K := neutralEulerConstant_pos
  let η := ε*K/2
  have hη : 0<η := by dsimp [η]; positivity
  obtain ⟨C,hC,hUniform⟩ := switch_tilt_uniform ht hn hr
  obtain ⟨T₀,hGrowth⟩ := Filter.eventually_atTop.1
    (switch_double_log_error_growth (C:=C) (show 0<η*κ*c by positivity))
  obtain ⟨Y,hProd⟩ := Filter.eventually_atTop.1
    ((Metric.tendsto_nhds.mp (neutralEuler_tendsto_norm ht hn hr)) η hη)
  let W := max (Real.exp 1) Y
  have hW : Real.exp 1≤ W := le_max_left _ _
  have hW0 : 0< W := (Real.exp_pos 1).trans_le hW
  have hLW : 1≤ Real.log W := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hW
  have hCW : 0< Real.log W/c := div_pos (zero_lt_one.trans_le hLW) hc
  let T := max 2 (max T₀ (Real.log (Real.log W/c)))
  let X := Real.exp (Real.exp T)
  have hX : 1< X := Real.one_lt_exp_iff.mpr (Real.exp_pos T)
  refine ⟨X,hX,?_⟩
  intro x hx ξ hξ hξN y hy hxy
  have hx1 := hX.trans_le hx
  have hx0 := zero_lt_one.trans hx1
  have hLx := Real.log_pos hx1
  let t := Real.log (Real.log x)
  let L := Real.log y
  let S := primesThrough y
  let D := exclusionBudget C t
  let R := signedEulerFinite ξ S
  let P := badEulerProduct ξ
  have hLt : Real.exp t=Real.log x := Real.exp_log hLx
  have htx : Real.exp (Real.exp t)=x := by rw [hLt,Real.exp_log hx0]
  have hXT : T≤ t := by
    have h₁ := Real.log_le_log (Real.exp_pos (Real.exp T)) hx
    change Real.log (Real.exp (Real.exp T))≤_ at h₁
    rw [Real.log_exp] at h₁
    have h₂ := Real.log_le_log (Real.exp_pos T) h₁
    rwa [Real.log_exp] at h₂
  have ht2 : 2≤ t := (le_max_left _ _).trans hXT
  have ht0 := zero_lt_two.trans_le ht2
  have hGap : Real.log W≤ L := by
    have hlog : Real.log (Real.log W/c)≤ t :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hXT
    have hL' := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hCW,hLt] at hL'
    have h := (div_le_iff₀ hc).mp hL'
    rw [mul_comm] at h
    exact h.trans hxy
  have hy0 := zero_lt_one.trans_le hy
  have hyW : W≤ y := by
    have he := Real.exp_le_exp.mpr hGap
    rwa [Real.exp_log hW0,show L=Real.log y from rfl,Real.exp_log hy0] at he
  have hYe : Real.exp 1≤ y := hW.trans hyW
  have hL : 1≤ L := hLW.trans hGap
  have hS (p : Id) (hp : p∈S) : Prime p := (Finset.mem_filter.mp hp).2
  obtain ⟨hTilt,hBad⟩ := hUniform t ht2 ξ hξ (htx ▸ hξN)
  have hBP : 0< P := (Real.exp_pos _).trans_le hBad
  have hFinite := paperG_finite_euler_error ht hn hr ξ hYe
    (show 0<(2*t)⁻¹ from inv_pos.mpr (by positivity))
  change |paperG ξ ⊤ y-κ*(1+L)*R|≤
    (306+3*|κ|/(2*t)⁻¹)*Real.exp (∑ p∈S,localAbsTilt ξ ((2*t)⁻¹) p) at hFinite
  rw [abs_of_pos hκ,div_inv_eq_mul,show 3*κ*(2*t)=6*κ*t from by ring] at hFinite
  have hErrBound : |paperG ξ ⊤ y-κ*(1+L)*R|≤(306+6*κ*t)*Real.exp (270+D) :=
    hFinite.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hTilt S hS)) (by positivity))
  have hg := hGrowth t (((le_max_left _ _).trans (le_max_right _ _)).trans hXT)
  change (306+6*κ*t)*Real.exp (270+4*D)≤η*κ*c*Real.exp t at hg
  have hGrow : (306+6*κ*t)*Real.exp (270+D)≤η*κ*L*P := by
    have he : (306+6*κ*t)*Real.exp (270+D) =
        ((306+6*κ*t)*Real.exp (270+4*D))*Real.exp (-3*D) := by
      have hExpo : Real.exp (270+D) = Real.exp (270+4*D)*Real.exp (-3*D) := by
        rw [←Real.exp_add]
        congr 1
        ring
      rw [hExpo]
      ring
    have hLx' : c*Real.exp t≤ L := by rw [hLt]; exact hxy
    rw [he]
    calc
      _ ≤ (η*κ*c*Real.exp t)*Real.exp (-3*D) :=
        mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le
      _ = (η*κ*(c*Real.exp t))*Real.exp (-3*D) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hLx' (by positivity)) hBad
        (Real.exp_nonneg _) (by positivity)
  have hErr := hErrBound.trans hGrow
  have hVal := hProd y ((le_max_right _ _).trans hyW)
  rw [Real.dist_eq] at hVal
  have hShort : K-η≤∏ p∈S,neutralEulerFactor p := by
    change |(∏ p∈S,neutralEulerFactor p)-K|<η at hVal
    have hnV := neg_abs_le ((∏ p∈S,neutralEulerFactor p)-K)
    linarith
  have hR := signedEulerFinite_lower hξ S hS
  have hR0 : 0≤ R := (mul_nonneg
    (Finset.prod_nonneg (fun p _=> zero_le_one.trans (one_le_neutralEulerFactor p))) hBP.le).trans hR
  have hR' : (K-η)*P≤ R :=
    (mul_le_mul_of_nonneg_right hShort hBP.le).trans hR
  have hMain : κ*L*((K-η)*P)≤κ*(1+L)*R := calc
    _ ≤ κ*L*R := mul_le_mul_of_nonneg_left hR' (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hκ.le) hR0
  have habs := neg_abs_le (paperG ξ ⊤ y-κ*(1+L)*R)
  change (1-ε)*κ*L*(K*P)≤ paperG ξ ⊤ y
  have hex : (1-ε)*κ*L*(K*P)=κ*L*((K-η)*P)-η*κ*L*P := by
    dsimp [η]; ring
  rw [hex]
  linarith only [hMain,hErr,habs]


set_option maxHeartbeats 900000 in
theorem paperSwitchThreshold_repair_log {x a z : ℝ} (hx : 0< x)
    (h₂ : 2≤ paperSwitchThreshold x a) (hz : paperSwitchThreshold x a - 1 < z) :
    (1/4-a/2)*Real.log x-Real.log 2≤ Real.log z := by
  have hhalf : paperSwitchThreshold x a/2≤ z := by linarith
  have hpos : 0< paperSwitchThreshold x a := by linarith
  have h := Real.log_le_log (div_pos hpos (by norm_num : (0:ℝ)<2)) hhalf
  rwa [Real.log_div hpos.ne' (by norm_num),paperSwitchThreshold_log hx] at h


set_option maxHeartbeats 900000 in
theorem paperG_uniform_switch_cutoff_lower {r s ε : ℝ}
    (ht : r+s=6) (hn : r*s= -2) (hr : 3<r) (hε : 0<ε) :
    ∃ X : ℝ, 1< X ∧ ∀ x≥ X, ∀ ξ : GZ, ξ≠0 → normI (prin ξ)≤ x →
      ∀ a z : ℝ, a≤1/8 → paperSwitchThreshold x a-1< z →
        (1-ε)*idealDensity r s*Real.log z*(neutralEulerConstant*badEulerProduct ξ)≤ paperG ξ ⊤ z := by
  obtain ⟨Y,hY,h⟩ := paperG_uniform_lower ht hn hr (show (0:ℝ)<1/8 by norm_num) hε
  let W := Real.exp (16*Real.log 2)
  refine ⟨max Y W,hY.trans_le (le_max_left _ _),?_⟩
  intro x hx ξ hξ hN a z ha hz
  have hYY : Y≤ x := (le_max_left _ _).trans hx
  have hx1 := hY.trans_le hYY
  have hx0 := zero_lt_one.trans hx1
  have hL : 16*Real.log 2≤ Real.log x := by
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos _) ((le_max_right Y W).trans hx)
  have hL2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hR : (3/16:ℝ)≤1/4-a/2 := by linarith
  have hR2 : 2≤ paperSwitchThreshold x a := by
    rw [←Real.exp_log (by norm_num : (0:ℝ)<2),paperSwitchThreshold,Real.rpow_def_of_pos hx0]
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_left hR (Real.log_nonneg hx1.le)
    linarith
  have hz1 : 1≤ z := by linarith
  have hzL := paperSwitchThreshold_repair_log hx0 hR2 hz
  have hm := mul_le_mul_of_nonneg_right hR (Real.log_nonneg hx1.le)
  exact h x hYY ξ hξ hN z hz1 (by linarith)


end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open HinzMitsuiUnweightedSector HinzMobius GoldenDirectSieve UniqueFactorizationMonoid Filter
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

set_option maxHeartbeats 900000 in
noncomputable def paperSwitchSingularFactor (ξ : GZ) : ℝ :=
  (neutralEulerConstant*badEulerProduct ξ)⁻¹

set_option maxHeartbeats 900000 in
theorem paperSwitchSingularFactor_pos (ξ : GZ) : 0< paperSwitchSingularFactor ξ :=
  inv_pos.mpr (mul_pos neutralEulerConstant_pos ((Real.exp_pos _).trans_le (badEulerProduct_lower ξ)))

set_option maxHeartbeats 900000 in
theorem paperSwitch_neutral_hasProd {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r) :
    HasProd (fun p : Id => if Prime p then (if normI p = 2 then 1 else 1-((normI p-1)^2)⁻¹) else 1) neutralEulerConstant⁻¹ := by
  have h := neutralEuler_hasProd ht hn hr
  unfold HasProd at h ⊢
  exact (h.inv₀ neutralEulerConstant_pos.ne').congr (fun S=> by
    rw [←Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl (fun p _=>?_ )
    by_cases hp : Prime p <;> simp [neutralEulerFactor,hp])

set_option maxHeartbeats 900000 in
theorem paperSwitchSingularFactor_printed (ξ : GZ) :
    paperSwitchSingularFactor ξ =
      (∏' p : Id, if Prime p then (if normI p = 2 then 1 else 1-((normI p-1)^2)⁻¹) else 1)*
        (∏ p∈excludedPrimeIdeals ξ,(sieveN p-1)/(sieveN p-2)) := by
  let r := (3+Real.sqrt 11)
  let s := (3-Real.sqrt 11)
  have hs : Real.sqrt 11^2=11 := Real.sq_sqrt (by norm_num)
  have htr : r+s=6 := by dsimp [r,s]; ring
  have hnm : r*s= -2 := by dsimp [r,s]; nlinarith
  have hr1 : 3<r := by
    have hh := @Real.lt_sqrt 1 11 (by norm_num : (0:ℝ)≤1)
    have he : 1< Real.sqrt 11 := hh.mpr (by norm_num)
    dsimp [r]; linarith
  rw [paperSwitchSingularFactor,mul_inv,(paperSwitch_neutral_hasProd htr hnm hr1).tprod_eq,
    badEulerProduct,←Finset.prod_inv_distrib]
  refine congrArg _ (Finset.prod_congr rfl (fun p _=>?_))
  rw [badEulerFactor,inv_div]


set_option maxHeartbeats 900000 in
theorem paperG_inv_uniform_upper {r s c ε : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (hc : 0< c) (hε : 0<ε) :
    ∃ X : ℝ, 1< X ∧ ∀ x≥ X, ∀ ξ : GZ, ξ≠0 → normI (prin ξ)≤ x →
      ∀ y : ℝ, 1≤ y → c*Real.log x≤ Real.log y →
        (paperG ξ ⊤ y)⁻¹≤(1+ε)*paperSwitchSingularFactor ξ/(idealDensity r s*Real.log y) := by
  let δ := ε/(1+ε)
  have hε1 : 0<1+ε := by linarith
  have hδ : 0<δ := div_pos hε hε1
  have he : 1-δ=(1+ε)⁻¹ := by
    dsimp [δ]
    field_simp [hε1.ne']; ring
  obtain ⟨X,hX,hh⟩ := paperG_uniform_lower ht hn hr hc hδ
  refine ⟨X,hX,?_⟩
  intro x hx ξ hξ hN y hy hxy
  have hL : 0< Real.log y := (mul_pos hc (Real.log_pos (hX.trans_le hx))).trans_le hxy
  have hκ := switch_idealDensity_pos hn hr
  have hB : 0< badEulerProduct ξ := (Real.exp_pos _).trans_le (badEulerProduct_lower ξ)
  have h := hh x hx ξ hξ hN y hy hxy
  rw [he] at h
  have hhpos : 0<(1+ε)⁻¹*idealDensity r s*Real.log y*(neutralEulerConstant*badEulerProduct ξ) :=
    mul_pos (mul_pos (mul_pos (inv_pos.mpr hε1) hκ) hL) (mul_pos neutralEulerConstant_pos hB)
  refine (inv_anti₀ hhpos h).trans_eq ?_
  rw [paperSwitchSingularFactor,mul_inv,mul_inv,mul_inv,inv_inv,div_eq_mul_inv]
  ring

end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open MeasureTheory intervalIntegral
open scoped Interval

set_option maxHeartbeats 3000000 in
noncomputable def paperPairIntegral : ℝ :=
  ∫ u in (1/10:ℝ)..(1/3:ℝ), Real.log (2-3*u)/(u*(1-u))

set_option maxHeartbeats 3000000 in
private noncomputable def pairKernel (v : ℝ) : ℝ := 3/((1-v)*(2+v))
set_option maxHeartbeats 3000000 in
private noncomputable def pairLogPoly (v : ℝ) : ℝ := v - v^2/2 + v^3/3 - v^4/4 + v^5/5 - v^6/6 + v^7/7 - v^8/8 + v^9/9
set_option maxHeartbeats 3000000 in
private noncomputable def pairLogSlope (v : ℝ) : ℝ := 1-v+v^2-v^3+v^4-v^5+v^6-v^7+v^8
set_option maxHeartbeats 3000000 in
private noncomputable def pairRecipA (v : ℝ) : ℝ :=
  1+v+v^2+v^3+v^4+v^5+v^6+v^7+v^8+v^9+(10/3)*v^10
set_option maxHeartbeats 3000000 in
private noncomputable def pairRecipB (v : ℝ) : ℝ :=
  1/2-v/4+v^2/8-v^3/16+v^4/32
set_option maxHeartbeats 3000000 in
private noncomputable def pairPolyPrimitive (v : ℝ) : ℝ :=
  3* v^2/4 + 5* v^4/16 + v^5/20 + 7* v^6/40 + 19* v^7/320 + 2069* v^8/17920 + 1331* v^9/24192 + 971* v^10/11200 + 289* v^11/4620 + 4637* v^12/17920 - 38489* v^13/349440 + 10351* v^14/141120 - 1691* v^15/37800 + 317* v^16/8064 - 215* v^17/8568 + 233* v^18/9072 - 11* v^19/684 + v^20/54

set_option maxHeartbeats 3000000 in
private theorem pairLog_le_poly {v : ℝ} (hv : 0≤ v) :
    Real.log (1+v) ≤ pairLogPoly v := by
  have hc : ContinuousOn (fun y : ℝ => (1+y)⁻¹) (Set.uIcc 0 v) := by
    intro y hy
    rw [Set.uIcc_of_le hv] at hy
    have h : (1:ℝ)+y ≠ 0 := by linarith [hy.1]
    exact ((continuousAt_const.add continuousAt_id).inv₀ h).continuousWithinAt
  have hp : Continuous pairLogSlope := by unfold pairLogSlope; fun_prop
  have hI : (∫ y in (0:ℝ)..v, (1+y)⁻¹) = Real.log (1+v) := by
    rw [show (∫ y in (0:ℝ)..v, (1+y)⁻¹) = ∫ y in (1:ℝ)..(1+v), y⁻¹ from by simp]
    rw [integral_inv,div_one]
    rw [Set.uIcc_of_le (by linarith)]
    simp
  have hI' : (∫ y in (0:ℝ)..v, pairLogSlope y) = pairLogPoly v := by
    have h' (y : ℝ) (_ : y∈Set.uIcc (0:ℝ) v) : HasDerivAt pairLogPoly (pairLogSlope y) y := by
      have hd := hasDerivAt_id y
      unfold pairLogPoly pairLogSlope
      convert ((((((((hd.sub ((hd.pow 2).div_const 2)).add ((hd.pow 3).div_const 3)).sub ((hd.pow 4).div_const 4)).add ((hd.pow 5).div_const 5)).sub ((hd.pow 6).div_const 6)).add ((hd.pow 7).div_const 7)).sub ((hd.pow 8).div_const 8)).add ((hd.pow 9).div_const 9)) using 1 <;> norm_num <;>
        first | (funext u <;> simp only [Pi.add_apply,Pi.sub_apply,id_eq] <;> ring) | ring
    simpa [pairLogPoly] using intervalIntegral.integral_eq_sub_of_hasDerivAt h' (hp.intervalIntegrable _ _)
  rw [←hI,←hI']
  refine intervalIntegral.integral_mono_on hv hc.intervalIntegrable (hp.intervalIntegrable _ _) (fun y hy => ?_)
  rw [inv_eq_one_div,div_le_iff₀ (by linarith [hy.1])]
  unfold pairLogSlope
  nlinarith only [pow_nonneg hy.1 9]

set_option maxHeartbeats 3000000 in
private theorem pairKernel_le_poly {v : ℝ} (hv : v∈Set.Icc (0:ℝ) (7/10)) :
    pairKernel v ≤ pairRecipA v+pairRecipB v := by
  have ha : 0<1-v := by linarith [hv.2]
  have hb : 0<2+v := by linarith [hv.1]
  have hA : (1-v)⁻¹ ≤ pairRecipA v := by
    rw [inv_eq_one_div,div_le_iff₀ ha]
    unfold pairRecipA
    have hh := mul_nonneg (pow_nonneg hv.1 10) (show 0≤(10/3:ℝ)*(1-v)-1 by linarith [hv.2])
    nlinarith only [hh]
  have hB : (2+v)⁻¹ ≤ pairRecipB v := by
    rw [inv_eq_one_div,div_le_iff₀ hb]
    unfold pairRecipB
    nlinarith only [pow_nonneg hv.1 5]
  rw [show pairKernel v=(1-v)⁻¹+(2+v)⁻¹ by unfold pairKernel; field_simp [ha.ne',hb.ne']; ring]
  exact add_le_add hA hB

set_option maxHeartbeats 3000000 in
private theorem paperPairIntegral_substitution :
    paperPairIntegral = ∫ v in (0:ℝ)..(7/10), pairKernel v*Real.log (1+v) := by
  let f (v : ℝ) := pairKernel v*Real.log (1+v)
  have h := intervalIntegral.integral_comp_mul_add (a:=1/10) (b:=1/3) f
    (c:=-3) (by norm_num) 1
  rw [show (-3:ℝ)*(1/10)+1=7/10 by norm_num,show (-3:ℝ)*(1/3)+1=0 by norm_num] at h
  calc
    _ = ∫ u in (1/10:ℝ)..(1/3:ℝ), 3*f ((-3)*u+1) := by
      unfold paperPairIntegral
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le (by norm_num)] at hu
      have hu₀ : u≠0 := by linarith [hu.1]
      have hu₁ : 1-u≠0 := by linarith [hu.2]
      dsimp [f,pairKernel]
      rw [show 1+(-3*u+1)=2-3*u by ring, show 1-(-3*u+1)=3*u by ring,
        show 2+(-3*u+1)=3*(1-u) by ring]
      field_simp [hu₀,hu₁]
    _ = 3*(∫ u in (1/10:ℝ)..(1/3:ℝ),f ((-3)*u+1)) := intervalIntegral.integral_const_mul _ _
    _ = 3*((-3:ℝ)⁻¹*(∫ v in (7/10:ℝ)..0,f v)) := by rw [h,smul_eq_mul]
    _ = _ := by rw [integral_symm]; ring


set_option maxHeartbeats 3000000 in
theorem paperPairIntegral_lt : paperPairIntegral < (123/250:ℝ) := by
  let P (v : ℝ) := (pairRecipA v+pairRecipB v)*pairLogPoly v
  have hp : Continuous P := by dsimp [P,pairRecipA,pairRecipB,pairLogPoly]; fun_prop
  have hC : ContinuousOn (fun v => pairKernel v*Real.log (1+v))
      (Set.uIcc (0:ℝ) (7/10)) := by
    intro v hv
    rw [Set.uIcc_of_le (by norm_num)] at hv
    have hA : (1-v)*(2+v)≠0 := mul_ne_zero (by linarith [hv.2]) (by linarith [hv.1])
    have hL : 1+v≠0 := by linarith [hv.1]
    have hd : Continuous (fun y : ℝ => (1-y)*(2+y)) := by fun_prop
    have hk : ContinuousAt pairKernel v := by
      unfold pairKernel
      exact continuousAt_const.div hd.continuousAt hA
    exact (hk.mul ((Real.continuousAt_log hL).comp (continuousAt_const.add continuousAt_id))).continuousWithinAt
  have hPI : (∫ v in (0:ℝ)..(7/10),P v) = pairPolyPrimitive (7/10) := by
    have hd' (y : ℝ) (_ : y ∈ Set.uIcc (0:ℝ) (7/10)) : HasDerivAt pairPolyPrimitive (P y) y := by
      have hd := hasDerivAt_id y
      unfold pairPolyPrimitive P pairRecipA pairRecipB pairLogPoly
      convert ((((((((((((((((((((hd.pow 2).const_mul 3).div_const 4).add (((hd.pow 4).const_mul 5).div_const 16)).add ((hd.pow 5).div_const 20)).add (((hd.pow 6).const_mul 7).div_const 40)).add (((hd.pow 7).const_mul 19).div_const 320)).add (((hd.pow 8).const_mul 2069).div_const 17920)).add (((hd.pow 9).const_mul 1331).div_const 24192)).add (((hd.pow 10).const_mul 971).div_const 11200)).add (((hd.pow 11).const_mul 289).div_const 4620)).add (((hd.pow 12).const_mul 4637).div_const 17920)).sub (((hd.pow 13).const_mul 38489).div_const 349440)).add (((hd.pow 14).const_mul 10351).div_const 141120)).sub (((hd.pow 15).const_mul 1691).div_const 37800)).add (((hd.pow 16).const_mul 317).div_const 8064)).sub (((hd.pow 17).const_mul 215).div_const 8568)).add (((hd.pow 18).const_mul 233).div_const 9072)).sub (((hd.pow 19).const_mul 11).div_const 684)).add ((hd.pow 20).div_const 54)) using 1 <;> norm_num <;>
        first | (funext u <;> simp only [Pi.add_apply,Pi.sub_apply,id_eq] <;> ring) | ring
    simpa [pairPolyPrimitive] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd' (hp.intervalIntegrable _ _)
  rw [paperPairIntegral_substitution]
  refine (intervalIntegral.integral_mono_on (by norm_num) hC.intervalIntegrable (hp.intervalIntegrable _ _) ?_).trans_lt ?_
  · intro v hv
    have hk : 0≤ pairKernel v := by
      unfold pairKernel
      exact div_nonneg (by norm_num) (mul_nonneg (by linarith [hv.2]) (by linarith [hv.1]))
    have hl : 0≤ Real.log (1+v) := Real.log_nonneg (by linarith [hv.1])
    exact mul_le_mul (pairKernel_le_poly hv) (pairLog_le_poly hv.1) hl (hk.trans (pairKernel_le_poly hv))
  · rw [hPI]
    norm_num [pairPolyPrimitive]


set_option maxHeartbeats 3000000 in
theorem paperPairIntegral_switch_constant {a : ℝ} (ha : a≤1/1000) :
    paperPairIntegral/(1/4-a/2) < (1972/1000:ℝ) := by
  apply (div_lt_iff₀ (by linarith)).mpr
  linarith only [paperPairIntegral_lt,ha]


set_option maxHeartbeats 3000000 in
noncomputable def paperPairDoubleIntegral : ℝ :=
  ∫ u in (1/10:ℝ)..(1/3:ℝ),
    ∫ v in (1/3:ℝ)..((1-u)/2), 1/(u*v*(1-u-v))

set_option maxHeartbeats 3000000 in
theorem paperPairDoubleIntegral_eq : paperPairDoubleIntegral = paperPairIntegral := by
  unfold paperPairDoubleIntegral paperPairIntegral
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le (by norm_num)] at hu
  have hu₀ : 0< u := by linarith [hu.1]
  have hu₁ : 0<1-u := by linarith [hu.2]
  have hu₂ : (1/3:ℝ) ≤ (1-u)/2 := by linarith [hu.2]
  let P (v : ℝ) := (Real.log v-Real.log (1-u-v))/(u*(1-u))
  have hp (v : ℝ) (hv : v ∈ Set.uIcc (1/3:ℝ) ((1-u)/2)) :
      0< v ∧ 0<1-u-v := by
    rw [Set.uIcc_of_le hu₂] at hv
    constructor <;> linarith [hv.1,hv.2]
  have hd (v : ℝ) (hv : v ∈ Set.uIcc (1/3:ℝ) ((1-u)/2)) :
      HasDerivAt P (1/(u*v*(1-u-v))) v := by
    have h := hp v hv
    have hA := Real.hasDerivAt_log h.1.ne'
    have hAff := (hasDerivAt_id v).const_sub (1-u)
    have hB := (Real.hasDerivAt_log h.2.ne').comp v hAff
    have hh : HasDerivAt P ((v⁻¹ - (1-u-v)⁻¹*(-1))/(u*(1-u))) v :=
      (hA.sub hB).div_const (u*(1-u))
    convert hh using 1
    field_simp [ne_of_gt hu₀, ne_of_gt hu₁, ne_of_gt h.1, ne_of_gt h.2] <;> ring
  have hC : ContinuousOn (fun v : ℝ => 1/(u*v*(1-u-v)))
      (Set.uIcc (1/3:ℝ) ((1-u)/2)) := by
    intro v hv
    have hd₀ : Continuous (fun v : ℝ => u*v*(1-u-v)) := by fun_prop
    exact (continuousAt_const.div hd₀.continuousAt
      (mul_ne_zero (mul_ne_zero hu₀.ne' (hp v hv).1.ne') (hp v hv).2.ne')).continuousWithinAt
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hC.intervalIntegrable
  change (∫ v in (1/3:ℝ)..((1-u)/2), 1/(u*v*(1-u-v))) = _
  rw [hInt]
  have hTop : P ((1-u)/2)=0 := by
    dsimp [P]
    rw [show 1-u-(1-u)/2=(1-u)/2 by ring,sub_self,zero_div]
  have hBot : P (1/3) = -Real.log (2-3*u)/(u*(1-u)) := by
    have hpos : (0:ℝ)<1-u-1/3 := by linarith [hu.2]
    have h := Real.log_div hpos.ne' (by norm_num : (1/3:ℝ) ≠0)
    rw [show (1-u-1/3)/(1/3)=2-3*u by ring] at h
    dsimp [P]
    rw [h]
    ring
  rw [hTop,hBot]
  ring

set_option maxHeartbeats 3000000 in
theorem paperPairDoubleIntegral_lt : paperPairDoubleIntegral < (123/250:ℝ) :=
  by rw [paperPairDoubleIntegral_eq]; exact paperPairIntegral_lt


end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open Set MeasureTheory
open scoped Classical BigOperators Interval

noncomputable def logAtomicPrefix {α : Type*} (S : Finset α) (r w : α→ℝ) (t : ℝ) : ℝ :=
  ∑ p∈S with r p< t,w p

private theorem log_weighted_tail {a b t : ℝ} (hab : a≤ b) (ht : t∈Icc a b) (F : ℝ→ℝ) :
    (∫ u in a..b, (Ioc t b).indicator F u) = ∫ u in t..b,F u := by
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le ht.2,
    MeasureTheory.integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc_left ht.1)]


theorem log_atom_weighted_compare {α : Type*} (S : Finset α) (r w : α→ℝ)
    {a b δ D : ℝ} (ha : 0< a) (hab : a≤ b) (hδ : 0≤δ)
    (hr : ∀ p∈S,r p∈Ico a b)
    (hdis : ∀ t∈Icc a b, |logAtomicPrefix S r w t-(Real.log t-Real.log a)|≤δ)
    (F F' : ℝ→ℝ) (hd : ∀ t∈Icc a b, HasDerivAt F (F' t) t)
    (hc : ContinuousOn F' (Icc a b)) (hD : ∀ t∈Icc a b, |F' t|≤ D) :
    |(∑ p∈S,w p*F (r p))-(∫ t in a..b,F t/t)|≤δ*(|F b|+D*(b-a)) := by
  let ρ (t : ℝ) := Real.log t-Real.log a
  let H (p : α) := (Ioc (r p) b).indicator (fun t=> w p*F' t)
  let W := ∑ p∈S,w p
  have hFI : IntervalIntegrable F' volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hab]
  have hH (p : α) : IntervalIntegrable (H p) volume a b :=
    intervalIntegrable_iff.mpr ((hFI.const_mul (w p)).def'.indicator measurableSet_Ioc)
  have hSum : IntervalIntegrable (fun t=>∑ p∈S,H p t) volume a b := by
    have he : (fun t => ∑ p∈S,H p t) = (∑ p∈S,H p) := by
      funext; simp only [Finset.sum_apply]
    rw [he]
    exact IntervalIntegrable.sum S (fun p _ => hH p)
  have hTerm (p : α) (hp : p∈S) : (∫ t in a..b,H p t)=w p*(F b-F (r p)) := by
    rw [log_weighted_tail hab (Ico_subset_Icc_self (hr p hp)),intervalIntegral.integral_const_mul]
    have hh := hr p hp
    refine congrArg (w p*·) ?_
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [uIcc_of_le hh.2.le] at ht
      exact hd t ⟨hh.1.trans ht.1,ht.2⟩
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hh.2.le).mpr
        (hc.integrableOn_Icc.mono_set (Icc_subset_Icc_left hh.1))
  have hEval (t : ℝ) (ht : t∈Ioc a b) :
      (∑ p∈S,H p t) = logAtomicPrefix S r w t * F' t := by
    unfold logAtomicPrefix
    rw [Finset.sum_mul,Finset.sum_filter]
    refine Finset.sum_congr rfl (fun p _=>?_); simp [H,Set.indicator,ht.2]
  have hInt : (∫ t in a..b,∑ p∈S,H p t) = W*F b-∑ p∈S,w p*F (r p) := by
    rw [intervalIntegral.integral_finsetSum (fun p _=> hH p)]
    rw [show (∑ p∈S,∫ t in a..b,H p t)=∑ p∈S,w p*(F b-F (r p))
      from Finset.sum_congr rfl hTerm]
    simp only [mul_sub,Finset.sum_sub_distrib,Finset.sum_mul,W]
  have hρ : ContinuousOn ρ (Icc a b) := by
    intro t ht
    exact ((Real.continuousAt_log (ha.trans_le ht.1).ne').sub continuousAt_const).continuousWithinAt
  have hF : ContinuousOn F (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hFdiv : ContinuousOn (fun t=> F t/t) (Icc a b) :=
    hF.div continuousOn_id (fun t ht => (ha.trans_le ht.1).ne')
  have hρI : IntervalIntegrable (fun t=>ρ t*F' t) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hρ.mul hc).integrableOn_Icc
  have hFDI : IntervalIntegrable (fun t=> F t/t) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hFdiv.integrableOn_Icc
  have hparts : (∫ t in a..b,ρ t*F' t) = ρ b * F b-(∫ t in a..b,F t/t) := by
    have h' (t : ℝ) (ht : t∈uIcc a b) :
        HasDerivAt (fun u=>ρ u*F u) (ρ t*F' t+F t/t) t := by
      rw [uIcc_of_le hab] at ht
      have h := (Real.hasDerivAt_log (ha.trans_le ht.1).ne').sub_const (Real.log a)
      have hd' : HasDerivAt ρ t⁻¹ t := h
      convert hd'.mul (hd t ht) using 1
      ring
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt h' (hρI.add hFDI)
    rw [intervalIntegral.integral_add hρI hFDI,show ρ a=0 by simp [ρ],zero_mul,sub_zero] at hh
    exact eq_sub_of_add_eq hh
  let R (t : ℝ) := (∑ p∈S,H p t)-ρ t*F' t
  have hR (t : ℝ) (ht : t∈Ioc a b) : |R t|≤δ*D := by
    have hE : R t = (logAtomicPrefix S r w t-ρ t)*F' t := by
      dsimp only [R]; rw [hEval t ht]; ring
    rw [hE,abs_mul]
    exact mul_le_mul (hdis t (Ioc_subset_Icc_self ht)) (hD t (Ioc_subset_Icc_self ht)) (abs_nonneg _) hδ
  have hRB : |∫ t in a..b,R t|≤(δ*D)*(b-a) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b) (f:=R) (C:=δ*D) (by
      rw [uIoc_of_le hab]
      intro t ht
      simpa only [Real.norm_eq_abs] using hR t ht)
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] using h
  have hRI : (∫ t in a..b,R t) =
      (W-ρ b)*F b - ((∑ p∈S,w p*F (r p))-(∫ t in a..b,F t/t)) := by
    dsimp only [R]
    rw [intervalIntegral.integral_sub hSum hρI,hInt,hparts]
    ring
  have hWd : |W-ρ b|≤δ := by
    have hh := hdis b ⟨hab,le_rfl⟩
    have he : logAtomicPrefix S r w b=W := by
      unfold logAtomicPrefix W
      rw [Finset.filter_eq_self.mpr (fun p hp => (hr p hp).2)]
    rwa [he] at hh
  rw [show (∑ p∈S,w p*F (r p))-(∫ t in a..b,F t/t) =
    (W-ρ b)*F b-(∫ t in a..b,R t) by rw [hRI]; ring]
  have ht := norm_sub_le ((W-ρ b)*F b) (∫ t in a..b,R t)
  simp only [Real.norm_eq_abs,abs_mul] at ht
  refine ht.trans ?_
  have hh := mul_le_mul_of_nonneg_right hWd (abs_nonneg (F b))
  nlinarith only [hh,hRB]

end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open scoped Classical BigOperators Interval
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

noncomputable def logPrimeRows (x a b : ℝ) : Finset Id :=
  (bounded x).filter (fun p => Prime p ∧ a≤ pairLogCoordinate x p ∧ pairLogCoordinate x p< b)

private theorem coord_ge_iff {x a : ℝ} (hx : 1< x) {p : Id} (hp : 0< normI p) :
    a≤ pairLogCoordinate x p ↔ x^a≤ normI p := by
  have hx₀ := zero_lt_one.trans hx
  rw [pairLogCoordinate,le_div_iff₀ (Real.log_pos hx),
    ←Real.log_rpow hx₀,Real.log_le_log_iff (Real.rpow_pos_of_pos hx₀ _) hp]

private theorem coord_lt_iff {x b : ℝ} (hx : 1< x) {p : Id} (hp : 0< normI p) :
    pairLogCoordinate x p< b ↔ normI p< x^b := by
  have hx₀ := zero_lt_one.trans hx
  rw [pairLogCoordinate,div_lt_iff₀ (Real.log_pos hx),
    ←Real.log_rpow hx₀,Real.log_lt_log_iff hp (Real.rpow_pos_of_pos hx₀ _)]

theorem mem_logPrimeRows {x a b : ℝ} (hx : 1< x) (hb : b≤1) {p : Id} :
    p∈logPrimeRows x a b ↔ Prime p ∧ a≤ pairLogCoordinate x p ∧ pairLogCoordinate x p< b := by
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · intro h
    have hp := h.1
    have hp₀ := zero_lt_one.trans_le (normI_ge_one hp.ne_zero)
    have hN := (coord_lt_iff hx hp₀).mp h.2.2
    have hbx : x^b≤ x := by simpa using Real.rpow_le_rpow_of_exponent_le hx.le hb
    exact Finset.mem_filter.mpr ⟨(mem_bounded (zero_lt_one.trans hx).le).mpr ⟨hp.ne_zero,hN.le.trans hbx⟩,h⟩

theorem logPrimeRows_sum_eq {x a b : ℝ} (hx : 1< x) (hb : b≤1) :
    (∑ p∈logPrimeRows x a b,(normI p)⁻¹) = primeIdealHarmonicIco (x^a) (x^b) := by
  have hpX := Real.rpow_pos_of_pos (zero_lt_one.trans hx) b
  unfold primeIdealHarmonicIco
  congr 1
  ext p
  rw [mem_logPrimeRows hx hb,Finset.mem_filter]
  constructor
  · rintro ⟨hp,ha,hb'⟩
    have hp₀ := zero_lt_one.trans_le (normI_ge_one hp.ne_zero)
    have hupper := (coord_lt_iff hx hp₀).mp hb'
    exact ⟨(mem_bounded hpX.le).mpr ⟨hp.ne_zero,hupper.le⟩,hp,(coord_ge_iff hx hp₀).mp ha,hupper⟩
  · rintro ⟨_,hp,ha,hb'⟩
    have hp₀ := zero_lt_one.trans_le (normI_ge_one hp.ne_zero)
    exact ⟨hp,(coord_ge_iff hx hp₀).mpr ha,(coord_lt_iff hx hp₀).mpr hb'⟩

theorem logPrimeRows_prefix_eq {x a b t : ℝ} (hx : 1< x) (ht : t≤ b) (hb : b≤1) :
    logAtomicPrefix (logPrimeRows x a b) (pairLogCoordinate x) (fun p=>(normI p)⁻¹) t =
      primeIdealHarmonicIco (x^a) (x^t) := by
  rw [←logPrimeRows_sum_eq hx (ht.trans hb)]
  unfold logAtomicPrefix
  congr 1
  ext p
  rw [Finset.mem_filter,mem_logPrimeRows hx hb,mem_logPrimeRows hx (ht.trans hb)]
  constructor
  · rintro ⟨⟨hp,ha,_⟩,ht'⟩; exact ⟨hp,ha,ht'⟩
  · rintro ⟨hp,ha,ht'⟩; exact ⟨⟨hp,ha,ht'.trans_le ht⟩,ht'⟩


theorem log_prime_weighted_compare {x a b δ D : ℝ} (hx : 1< x) (ha : 1/10≤ a) (hab : a≤ b)
    (hb : b≤1/2) (hδ : 0≤δ)
    (hu : ∀ a b : ℝ, 1/10≤ a → a≤ b → b≤1/2 →
        |primeIdealHarmonicIco (x^a) (x^b) - Real.log (b/a)|≤δ)
    (F F' : ℝ→ℝ) (hd : ∀ t∈Set.Icc a b, HasDerivAt F (F' t) t)
    (hc : ContinuousOn F' (Set.Icc a b)) (hD : ∀ t∈Set.Icc a b, |F' t|≤ D) :
    |(∑ p∈logPrimeRows x a b,(normI p)⁻¹*F (pairLogCoordinate x p))-(∫ t in a..b,F t/t)|≤
      δ*(|F b|+D*(b-a)) := by
  have ha₀ : 0< a := by linarith
  have hb' : b≤1 := by linarith
  apply log_atom_weighted_compare (logPrimeRows x a b) (pairLogCoordinate x) (fun p=>(normI p)⁻¹)
    ha₀ hab hδ (fun p hp => (mem_logPrimeRows hx hb').mp hp |>.2) _ F F' hd hc hD
  intro t ht
  rw [logPrimeRows_prefix_eq hx ht.2 hb',
    ←Real.log_div (ha₀.trans_le ht.1).ne' ha₀.ne']
  exact hu a t ha ht.1 (ht.2.trans hb)

theorem paperPairNormSum_log_nested {ξ : GZ} {x : ℝ} (hx : 1< x) :
    Real.log x * paperPairNormSum ξ x =
      ∑ p∈logPrimeRows x (1/10) (1/3), (normI p)⁻¹*
        (∑ q∈logPrimeRows x (1/3) ((1-pairLogCoordinate x p)/2),
          (normI q)⁻¹*(1-pairLogCoordinate x p-pairLogCoordinate x q)⁻¹) := by
  let P := logPrimeRows x (1/10) (1/3)
  let Q (p : Id) := logPrimeRows x (1/3) ((1-pairLogCoordinate x p)/2)
  let f (e : (_:Id) × Id) : Pair := (e.1,e.2)
  have hinj : Function.Injective f := by
    intro e e' hh
    exact Sigma.ext (congrArg Prod.fst hh) (heq_of_eq (congrArg Prod.snd hh))
  have hcarrier : (P.sigma Q).image f = paperPairs ξ x := by
    ext m
    rw [Finset.mem_image,mem_paperPairs_log_range hx]
    constructor
    · rintro ⟨⟨p,q⟩,he,rfl⟩
      obtain ⟨hp,hq⟩ := Finset.mem_sigma.mp he
      obtain ⟨hp',ha,hb⟩ := (mem_logPrimeRows hx (by norm_num)).mp hp
      obtain ⟨hq',hc,hd⟩ := (mem_logPrimeRows hx (by linarith)).mp hq
      exact ⟨hp',hq',ha,hb,hc,hd⟩
    · rintro ⟨hp,hq,ha,hb,hc,hd⟩
      refine ⟨⟨m.1,m.2⟩,Finset.mem_sigma.mpr ⟨?_,?_⟩,rfl⟩
      · exact (mem_logPrimeRows hx (by norm_num)).mpr ⟨hp,ha,hb⟩
      · exact (mem_logPrimeRows hx (by linarith)).mpr ⟨hq,hc,hd⟩
  rw [paperPairNormSum_log_eq hx,←hcarrier,Finset.sum_image hinj.injOn,Finset.sum_sigma]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun q _ => by simp [f,mul_assoc])

end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open MeasureTheory
open scoped Classical BigOperators Interval

set_option maxHeartbeats 1700000 in
noncomputable def pairUpper (u : ℝ) : ℝ := (1-u)/2
set_option maxHeartbeats 1700000 in
noncomputable def pairInnerWeight (u v : ℝ) : ℝ := (1-u-v)⁻¹
set_option maxHeartbeats 1700000 in
noncomputable def pairInnerSlope (u v : ℝ) : ℝ := 1/(1-u-v)^2
set_option maxHeartbeats 1700000 in
noncomputable def pairOuterWeight (u : ℝ) : ℝ := Real.log (2-3*u)/(1-u)
set_option maxHeartbeats 1700000 in
noncomputable def pairOuterSlope (u : ℝ) : ℝ :=
  -3/((2-3*u)*(1-u))+Real.log (2-3*u)/(1-u)^2

set_option maxHeartbeats 1700000 in
private theorem pairUpper_bounds {u : ℝ} (hu : u∈Set.Icc (1/10:ℝ) (1/3)) :
    1/3≤ pairUpper u ∧ pairUpper u≤1/2 := by
  unfold pairUpper
  constructor <;> linarith [hu.1,hu.2]

set_option maxHeartbeats 1700000 in
private theorem pairInner_gap {u v : ℝ} (hu : u∈Set.Icc (1/10:ℝ) (1/3))
    (hv : v∈Set.Icc (1/3:ℝ) (pairUpper u)) : (1/3:ℝ)≤1-u-v := by
  have hh := hv.2
  unfold pairUpper at hh
  linarith [hu.2]

set_option maxHeartbeats 1700000 in
theorem pair_inner_weight_bounds {u : ℝ} (hu : u∈Set.Icc (1/10:ℝ) (1/3)) :
    let b := pairUpper u
    (∀ v∈Set.Icc (1/3:ℝ) b, HasDerivAt (pairInnerWeight u) (pairInnerSlope u v) v) ∧
    ContinuousOn (pairInnerSlope u) (Set.Icc (1/3:ℝ) b) ∧
    (∀ v∈Set.Icc (1/3:ℝ) b, |pairInnerSlope u v|≤9) ∧
    |pairInnerWeight u b|≤3 := by
  dsimp only
  have h3 (v : ℝ) (hv : v∈Set.Icc (1/3:ℝ) (pairUpper u)) : 0<1-u-v :=
    (by norm_num : (0:ℝ)<1/3).trans_le (pairInner_gap hu hv)
  refine ⟨?_,?_,?_,?_⟩
  · intro v hv
    have hd0 : HasDerivAt (fun y : ℝ => 1-u-y) (-1) v := (hasDerivAt_id v).const_sub (1-u)
    have hd : HasDerivAt (pairInnerWeight u) (-(-1:ℝ)/(1-u-v)^2) v := hd0.inv (h3 v hv).ne'
    simpa only [pairInnerSlope,neg_neg] using hd
  · intro v hv
    have hC : Continuous (fun y : ℝ => (1-u-y)^2) := by fun_prop
    exact (continuousAt_const.div hC.continuousAt (pow_ne_zero _ (h3 v hv).ne')).continuousWithinAt
  · intro v hv
    unfold pairInnerSlope
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (pow_pos (h3 v hv) _)]
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/3) (pairInner_gap hu hv) 2
    linarith
  · have hv : pairUpper u∈Set.Icc (1/3:ℝ) (pairUpper u) := ⟨(pairUpper_bounds hu).1,le_rfl⟩
    unfold pairInnerWeight
    rw [abs_of_nonneg (inv_nonneg.mpr (h3 _ hv).le),inv_eq_one_div,div_le_iff₀ (h3 _ hv)]
    linarith [pairInner_gap hu hv]

set_option maxHeartbeats 1700000 in
private theorem pairOuter_den {u : ℝ} (hu : u∈Set.Icc (1/10:ℝ) (1/3)) : 0<1-u := by
  linarith [hu.2]

set_option maxHeartbeats 1700000 in
private theorem pairOuter_log {u : ℝ} (hu : u∈Set.Icc (1/10:ℝ) (1/3)) : 0<2-3*u := by
  linarith [hu.2]

set_option maxHeartbeats 1700000 in
private theorem pairOuter_deriv {u : ℝ} (hu : u∈Set.Icc (1/10:ℝ) (1/3)) :
    HasDerivAt pairOuterWeight (pairOuterSlope u) u := by
  have hd0 : HasDerivAt (fun y : ℝ=>2-3*y) (-3) u := by
    have hh := ((hasDerivAt_id u).const_mul (3:ℝ)).const_sub 2
    change HasDerivAt (fun y : ℝ=>2-3*y) (-(3*1)) u at hh
    simpa only [mul_one] using hh
  have hN := (Real.hasDerivAt_log (pairOuter_log hu).ne').comp u hd0
  have hD : HasDerivAt (fun y : ℝ=>1-y) (-1) u := (hasDerivAt_id u).const_sub 1
  have hd : HasDerivAt pairOuterWeight
      (((2-3*u)⁻¹*(-3)*(1-u)-Real.log (2-3*u)*(-1))/(1-u)^2) u :=
    hN.div hD (pairOuter_den hu).ne'
  convert hd using 1
  unfold pairOuterSlope
  field_simp [(pairOuter_den hu).ne',(pairOuter_log hu).ne']; ring

set_option maxHeartbeats 1700000 in
theorem pair_outer_weight_bounds :
    (∀ u∈Set.Icc (1/10:ℝ) (1/3), HasDerivAt pairOuterWeight (pairOuterSlope u) u) ∧
    ContinuousOn pairOuterSlope (Set.Icc (1/10:ℝ) (1/3)) ∧
    (∀ u∈Set.Icc (1/10:ℝ) (1/3), |pairOuterSlope u|≤9) ∧
    |pairOuterWeight (1/3)|≤2 := by
  refine ⟨fun u hu => pairOuter_deriv hu,?_,?_,?_⟩
  · intro u hu
    have h₁ : Continuous (fun t : ℝ=>(2-3*t)*(1-t)) := by fun_prop
    have h₂ : Continuous (fun t : ℝ=>(1-t)^2) := by fun_prop
    have h₃ : Continuous (fun t : ℝ=>2-3*t) := by fun_prop
    have hlog : ContinuousAt (fun t : ℝ => Real.log (2-3*t)) u :=
      (Real.continuousAt_log (pairOuter_log hu).ne').comp (f:=fun t : ℝ => 2-3*t) h₃.continuousAt
    have ha : ContinuousAt (fun t : ℝ=> -3/((2-3*t)*(1-t))) u :=
      continuousAt_const.div h₁.continuousAt (mul_ne_zero (pairOuter_log hu).ne' (pairOuter_den hu).ne')
    have hb : ContinuousAt (fun t : ℝ=> Real.log (2-3*t)/(1-t)^2) u :=
      hlog.div h₂.continuousAt (pow_ne_zero _ (pairOuter_den hu).ne')
    exact (ha.add hb).continuousWithinAt
  · intro u hu
    have hd : (2/3:ℝ)≤1-u := by linarith [hu.2]
    have hg : (1:ℝ)≤2-3*u := by linarith [hu.2]
    have hl : Real.log (2-3*u)≤1 := by
      have hh := Real.log_le_sub_one_of_pos (pairOuter_log hu)
      linarith [hu.1]
    have hl₀ := Real.log_nonneg hg
    have hA : |-3/((2-3*u)*(1-u))|≤ (9/2:ℝ) := by
      rw [abs_div,abs_of_pos (mul_pos (pairOuter_log hu) (pairOuter_den hu))]
      norm_num
      apply (div_le_iff₀ (mul_pos (pairOuter_log hu) (pairOuter_den hu))).mpr
      have hm := mul_le_mul hg hd (by norm_num : (0:ℝ)≤2/3) (zero_le_one.trans hg)
      linarith
    have hB : |Real.log (2-3*u)/(1-u)^2|≤ (9/4:ℝ) := by
      rw [abs_of_nonneg (div_nonneg hl₀ (sq_nonneg _)),div_le_iff₀ (sq_pos_of_pos (pairOuter_den hu))]
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2/3) hd 2
      linarith
    unfold pairOuterSlope
    exact (abs_add_le _ _).trans (by linarith)
  · norm_num [pairOuterWeight]

set_option maxHeartbeats 1700000 in
theorem pair_inner_integral_eq_outer {u : ℝ} (hu : u∈Set.Icc (1/10:ℝ) (1/3)) :
    (∫ v in (1/3:ℝ)..pairUpper u,pairInnerWeight u v/v)=pairOuterWeight u := by
  let b := pairUpper u
  have hab := (pairUpper_bounds hu).1
  let P (v : ℝ) := (Real.log v-Real.log (1-u-v))/(1-u)
  have hp (v : ℝ) (hv : v∈Set.uIcc (1/3:ℝ) b) : 0< v ∧ 0<1-u-v := by
    rw [Set.uIcc_of_le hab] at hv
    exact ⟨(by norm_num : (0:ℝ)<1/3).trans_le hv.1, (by norm_num : (0:ℝ)<1/3).trans_le (pairInner_gap hu hv)⟩
  have hd (v : ℝ) (hv : v∈Set.uIcc (1/3:ℝ) b) :
      HasDerivAt P (pairInnerWeight u v/v) v := by
    have h := hp v hv
    have hA := Real.hasDerivAt_log h.1.ne'
    have hAff := (hasDerivAt_id v).const_sub (1-u)
    have hB := (Real.hasDerivAt_log h.2.ne').comp v hAff
    have hh : HasDerivAt P ((v⁻¹ - (1-u-v)⁻¹*(-1))/(1-u)) v :=
      (hA.sub hB).div_const (1-u)
    convert hh using 1
    unfold pairInnerWeight
    field_simp [h.1.ne', h.2.ne',(pairOuter_den hu).ne']; ring
  have hC : ContinuousOn (fun v : ℝ=> pairInnerWeight u v/v) (Set.uIcc (1/3:ℝ) b) := by
    intro v hv
    have hl : Continuous (fun y : ℝ => 1-u-y) := by fun_prop
    have h0 : ContinuousAt (pairInnerWeight u) v := hl.continuousAt.inv₀ (hp v hv).2.ne'
    exact (h0.div continuousAt_id (hp v hv).1.ne').continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hC.intervalIntegrable]
  have hTop : P b=0 := by
    dsimp only [P,b,pairUpper]
    rw [show 1-u-(1-u)/2=(1-u)/2 by ring,sub_self,zero_div]
  have hBot : P (1/3) = -pairOuterWeight u := by
    have hpos : (0:ℝ)<1-u-1/3 := by linarith [hu.2]
    have h := Real.log_div hpos.ne' (by norm_num : (1/3:ℝ) ≠0)
    rw [show (1-u-1/3)/(1/3)=2-3*u by ring] at h
    dsimp [P,pairOuterWeight]
    rw [h]
    ring
  rw [hTop,hBot,zero_sub,neg_neg]

set_option maxHeartbeats 1700000 in
theorem pair_outer_integral_eq :
    (∫ u in (1/10:ℝ)..(1/3:ℝ),pairOuterWeight u/u) = paperPairIntegral := by
  unfold paperPairIntegral pairOuterWeight
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le (by norm_num)] at hu
  change Real.log (2-3*u)/(1-u)/u=Real.log (2-3*u)/(u*(1-u))
  rw [div_div,mul_comm (1-u) u]

end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open scoped Classical BigOperators Interval
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ


theorem paper_pair_log_error_of_intervals {ξ : GZ} {x δ : ℝ} (hx : 1< x)
    (hδ : 0≤δ) (hδ₁ : δ≤1)
    (hu : ∀ a b : ℝ, 1/10≤ a → a≤ b → b≤1/2 →
      |primeIdealHarmonicIco (x^a) (x^b)-Real.log (b/a)|≤δ) :
    |Real.log x*paperPairNormSum ξ x-paperPairIntegral|≤72*δ := by
  let P := logPrimeRows x (1/10) (1/3)
  let r := pairLogCoordinate x
  let S (u : ℝ) := ∑ q∈logPrimeRows x (1/3) (pairUpper u),
      (normI q)⁻¹ * pairInnerWeight u (r q)
  let A := ∑ p∈P,(normI p)⁻¹*S (r p)
  let B := ∑ p∈P,(normI p)⁻¹*pairOuterWeight (r p)
  have hmass : (∑ p∈P,(normI p)⁻¹)≤5 := by
    change (∑ p∈logPrimeRows x (1/10) (1/3),(normI p)⁻¹)≤5
    rw [logPrimeRows_sum_eq hx (by norm_num)]
    have h := (le_abs_self _).trans (hu (1/10) (1/3) (by norm_num) (by norm_num) (by norm_num))
    have hg := Real.log_le_sub_one_of_pos (show 0<(1/3:ℝ)/(1/10) by norm_num)
    linarith only [h,hδ₁,hg]
  have hpnon (p : Id) (hp : p∈P) : 0≤(normI p)⁻¹ := by
    have hp' := ((mem_logPrimeRows hx (by norm_num)).mp hp).1
    exact inv_nonneg.mpr (zero_le_one.trans (normI_ge_one hp'.ne_zero))
  have hInner (p : Id) (hp : p∈P) : |S (r p)-pairOuterWeight (r p)|≤12*δ := by
    obtain ⟨_,hl,hh⟩ := (mem_logPrimeRows hx (by norm_num)).mp hp
    have hpI : r p∈Set.Icc (1/10:ℝ) (1/3) := ⟨hl,hh.le⟩
    have hu₀ : 1/3≤ pairUpper (r p) := by dsimp [pairUpper]; linarith
    have hu₁ : pairUpper (r p)≤1/2 := by dsimp [pairUpper]; linarith
    obtain ⟨hd,hc,hD,hend⟩ := pair_inner_weight_bounds hpI
    have h := log_prime_weighted_compare hx (a:=1/3) (D:=9) (by norm_num) hu₀ hu₁ hδ hu
      (pairInnerWeight (r p)) (pairInnerSlope (r p)) hd hc hD
    rw [pair_inner_integral_eq_outer hpI] at h
    exact h.trans (by
      rw [mul_comm (12:ℝ) δ]
      apply mul_le_mul_of_nonneg_left _ hδ
      linarith only [hend,hu₁])
  have hOuter : |B-paperPairIntegral|≤12*δ := by
    obtain ⟨hd,hc,hD,hend⟩ := pair_outer_weight_bounds
    have h := log_prime_weighted_compare hx (a:=1/10) (b:=1/3) (D:=9)
      (by norm_num) (by norm_num) (by norm_num) hδ hu pairOuterWeight pairOuterSlope hd hc hD
    rw [pair_outer_integral_eq] at h
    exact h.trans (by
      rw [mul_comm (12:ℝ) δ]
      apply mul_le_mul_of_nonneg_left _ hδ
      linarith only [hend])
  have hStep : |A-B|≤60*δ := by
    have hAB : A-B = ∑ p∈P,(normI p)⁻¹*(S (r p)-pairOuterWeight (r p)) := by
      unfold A B
      simp only [mul_sub,Finset.sum_sub_distrib]
    rw [hAB]
    calc
      _ ≤ ∑ p∈P,|(normI p)⁻¹*(S (r p)-pairOuterWeight (r p))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p∈P,(normI p)⁻¹*(12*δ) := Finset.sum_le_sum (fun p hp => by
        rw [abs_mul,abs_of_nonneg (hpnon p hp)]
        exact mul_le_mul_of_nonneg_left (hInner p hp) (hpnon p hp))
      _ = (∑ p∈P,(normI p)⁻¹)*(12*δ) := (Finset.sum_mul ..).symm
      _ ≤ 5*(12*δ) := mul_le_mul_of_nonneg_right hmass (by positivity)
      _ = _ := by ring
  rw [paperPairNormSum_log_nested hx]
  change |A-paperPairIntegral|≤_
  rw [show A-paperPairIntegral = (A-B)+(B-paperPairIntegral) by ring]
  exact (abs_add_le _ _).trans (by linarith only [hStep,hOuter])

theorem paper_pair_norm_limit_of_PNT (hPNT : PrimeIdealThetaPNT) :
    ∀ η>0, ∃ X : ℝ, 1< X ∧ ∀ x≥ X, ∀ ξ : GZ,
      |Real.log x*paperPairNormSum ξ x-paperPairIntegral|≤η := by
  intro η hη
  let δ := min 1 (η/72)
  have hδ : 0<δ := lt_min zero_lt_one (by positivity)
  obtain ⟨X,hX,h⟩ := prime_ideal_harmonic_Ico_uniform_of_PNT hPNT δ hδ
  have hX₁ : 1< X := (Real.one_lt_exp_iff.mpr (by norm_num)).trans_le hX
  refine ⟨X,hX₁,?_⟩
  intro x hx ξ
  apply (paper_pair_log_error_of_intervals (ξ:=ξ) (hX₁.trans_le hx) hδ.le (min_le_left _ _) (h x hx)).trans
  have hδ' : δ≤η/72 := min_le_right _ _
  linarith


theorem paper_lemma_five_tight {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r) :
    ∃ X : ℝ, 1< X ∧ ∀ x≥ X, ∀ ξ : GZ,
      paperPairNormSum ξ x < (49201/100000:ℝ)/Real.log x := by
  obtain ⟨X,hX,h⟩ := paper_pair_norm_limit_of_PNT
    (HinzPrimePsiBridge.golden_primeIdealThetaPNT htr hnm hr1) (1/100000) (by norm_num)
  refine ⟨X,hX,?_⟩
  intro x hx ξ
  apply (lt_div_iff₀ (Real.log_pos (hX.trans_le hx))).mpr
  rw [mul_comm]
  have he := (le_abs_self _).trans (h x hx ξ)
  linarith only [he,paperPairIntegral_lt]

theorem paper_lemma_five {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r) :
    ∃ X : ℝ, 1< X ∧ ∀ x≥ X, ∀ ξ : GZ,
      paperPairNormSum ξ x < (493/1000:ℝ)/Real.log x := by
  obtain ⟨X,hX,h⟩ := paper_lemma_five_tight htr hnm hr1
  refine ⟨X,hX,?_⟩
  intro x hx ξ
  exact (h x hx ξ).trans (div_lt_div_of_pos_right (by norm_num) (Real.log_pos (hX.trans_le hx)))

end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open HinzAssociateBound HinzBadPrimePowers
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

private theorem strict_box_weak {r s W H : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hW : 0< W) (hH : 0< H) {b : GZ} (hb : b∈strictBox htr hnm hW hH) :
    0<σ r b ∧ σ r b≤ W ∧ 0<σ s b ∧ σ s b≤ H := by
  obtain ⟨h1,h2,h3,h4⟩ := (mem_strictBox htr hnm hW hH).mp hb
  exact ⟨h1,h2.le,h3,h4.le⟩

private theorem strict_box_ideal_norm {r s W H : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hW : 0< W) (hH : 0< H) {b : GZ} (hb : b∈strictBox htr hnm hW hH) :
    prin b ≠ ⊥ ∧ normI (prin b) ≤ W*H := by
  obtain ⟨h1,h2,h3,h4⟩ := strict_box_weak htr hnm hW hH hb
  have h0 : b≠0 := by rintro rfl; simp [σ] at h1
  refine ⟨prin_ne h0,?_⟩
  rw [norm_prin htr hnm h1.le h3.le]
  exact mul_le_mul h2 h4 h3.le hW.le

private theorem rowQuotient_norm_le {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    {ξ b : GZ} (hr : 0<σ r ξ) (hs : 0<σ s ξ)
    (hb : b∈strictBox htr hnm hr hs) {m : Pair}
    (hI : pairIdeal m ≠ ⊥) (hd : pairIdeal m ∣ prin b) :
    let x := σ r ξ*σ s ξ
    quotI (prin b) (pairIdeal m) ≠ ⊥ ∧
    normI (quotI (prin b) (pairIdeal m)) ≤ x/normI (pairIdeal m) := by
  obtain ⟨hb0,hbN⟩ := strict_box_ideal_norm htr hnm hr hs hb
  have he := quotI_spec (Ideal.dvd_iff_le.mp hd)
  refine ⟨fun h => hb0 (he.trans (by rw [h,←Ideal.zero_eq_bot,mul_zero])),?_⟩
  apply (le_div_iff₀ (zero_lt_one.trans_le (normI_ge_one hI))).mpr
  rw [mul_comm,←normI_mul,←he]
  exact hbN

theorem rowWeight_le_one_in_box {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    {ξ b : GZ} (hr : 0<σ r ξ) (hs : 0<σ s ξ)
    (hx : 1<σ r ξ*σ s ξ) {m : Pair} (hm : m∈paperPairs ξ (σ r ξ*σ s ξ))
    (hb : b∈strictBox htr hnm hr hs) :
    rowWeight (σ r ξ*σ s ξ) m b ≤ 1 := by
  unfold rowWeight
  split_ifs with h
  · have hJ := rowQuotient_norm_le htr hnm hr hs hb (pair_norm_lt hx hm).1 h
    apply (div_le_iff₀ (pair_log_pos hx hm)).mpr
    rw [one_mul]
    apply (le_abs_self _).trans ((abs_lambdaI_le_log hJ.1).trans ?_)
    exact Real.log_le_log (zero_lt_one.trans_le (normI_ge_one hJ.1)) hJ.2
  · norm_num

private theorem ratio_gt_one {ξ : GZ} {x : ℝ} (hx : 1< x) {m : Pair}
    (hm : m∈paperPairs ξ x) : 1 < x/normI (pairIdeal m) := by
  obtain ⟨h0,hN⟩ := pair_norm_lt hx hm
  exact (lt_div_iff₀ (zero_lt_one.trans_le (normI_ge_one h0))).mpr (by simpa using hN)


theorem rowWeight_sum_box_le {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r)
    {ξ : GZ} (hr : 0<σ r ξ) (hs : 0<σ s ξ)
    (hx : 1<σ r ξ*σ s ξ) {m : Pair} (hm : m∈paperPairs ξ (σ r ξ*σ s ξ))
    (S : Finset GZ) (hS : S ⊆ strictBox htr hnm hr hs) :
    let x := σ r ξ*σ s ξ
    (∑ b∈S, rowWeight x m b) ≤ 2*(x/normI (pairIdeal m)) := by
  let x := σ r ξ*σ s ξ
  let Y := x/normI (pairIdeal m)
  let A := S.filter (fun b => pairIdeal m ∣ prin b)
  have hY : 1≤ Y := (ratio_gt_one hx hm).le
  have hcard := ideal_box_pack false htr hnm hr1 hr hs (pairIdeal m) (pair_norm_lt hx hm).1 A (by
    intro b hb
    obtain ⟨hbS,hD⟩ := Finset.mem_filter.mp hb
    obtain ⟨h1,h2,h3,h4⟩ := strict_box_weak htr hnm hr hs (hS hbS)
    exact ⟨(Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hD),h1.le,h2,h3.le,h4⟩)
  have hEq : ∑ b∈A,rowWeight x m b = ∑ b∈S,rowWeight x m b :=
    Finset.sum_subset (Finset.filter_subset _ _) (by
      intro b hb hnb
      have hd : ¬pairIdeal m ∣ prin b := fun h => hnb (Finset.mem_filter.mpr ⟨hb,h⟩)
      rw [rowWeight,ite_eq_right hd])
  have hcast : (A.card:ℝ) ≤ (⌊Y⌋₊:ℝ)+1 := by exact_mod_cast hcard
  change _ ≤ 2*Y
  rw [←hEq]
  calc
    _ ≤ ∑ _b∈A,(1:ℝ) := Finset.sum_le_sum (fun b hb =>
      rowWeight_le_one_in_box htr hnm hr hs hx hm (hS (Finset.mem_filter.mp hb).1))
    _ = (A.card:ℝ) := by simp
    _ ≤ _ := by linarith [Nat.floor_le (zero_le_one.trans hY)]

private theorem prime_eq_of_dvd_prime {p q : Id} (hp : Prime p) (hq : Prime q) (h : p∣q) :
    p=q := associated_iff_eq.mp (hp.irreducible.associated_of_dvd hq.irreducible h)


theorem rowWeight_prime_dvd_le_depth {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    {ξ : GZ} (hr : 0<σ r ξ) (hs : 0<σ s ξ)
    (hx : 1<σ r ξ*σ s ξ) (K : ℕ) (hK : σ r ξ*σ s ξ<(2:ℝ)^K)
    {m : Pair} (hm : m∈paperPairs ξ (σ r ξ*σ s ξ))
    {p : Id} (hp : Prime p) (hp1 : p≠m.1) (hp2 : p≠m.2) :
    let x := σ r ξ*σ s ξ
    (∑ b∈strictBox htr hnm hr hs with p∣prin b, rowWeight x m b) ≤ (K:ℝ) := by
  let x := σ r ξ*σ s ξ
  let I := pairIdeal m
  let Y := x/normI I
  let B := (strictBox htr hnm hr hs).filter (fun b => p∣prin b)
  let L := Real.log (normI p)
  let D := Real.log Y
  let E := Finset.range ⌊D/L⌋₊
  let cost (k : ℕ) (b : GZ) : ℝ := if prin b=I*p^(k+1) then L/D else 0
  have hL : 0< L := Real.log_pos (lt_of_lt_of_le (by norm_num) (two_le_prime_norm hp))
  have hD : 0< D := pair_log_pos hx hm
  have hLD : 0≤ L/D := div_nonneg hL.le hD.le
  have hcost (k : ℕ) (b : GZ) : 0≤ cost k b := by
    unfold cost
    split
    · exact hLD
    · exact le_rfl
  obtain ⟨h₁,h₂,_,_,_,_⟩ := (mem_paperPairs hx).mp hm
  have hpoint (b : GZ) (hb : b∈B) : rowWeight x m b ≤ ∑ k∈E,cost k b := by
    obtain ⟨hbB,hpb⟩ := Finset.mem_filter.mp hb
    unfold rowWeight
    split_ifs with hd
    · let J := quotI (prin b) I
      have he : prin b=I*J := quotI_spec (Ideal.dvd_iff_le.mp hd)
      by_cases hpow : ∃ q : Id, Prime q ∧ ∃ k : ℕ, J=q^(k+1)
      · obtain ⟨q,hq,k,hk⟩ := hpow
        have hdJ : p∣J := by
          have hpI : ¬p∣I := by
            intro h
            obtain h|h := hp.dvd_mul.mp h
            · exact hp1 (prime_eq_of_dvd_prime hp h₁ h)
            · exact hp2 (prime_eq_of_dvd_prime hp h₂ h)
          exact (hp.dvd_mul.mp (he ▸ hpb)).resolve_left hpI
        have hpq : p=q := prime_eq_of_dvd_prime hp hq (hp.dvd_of_dvd_pow (hk ▸ hdJ))
        subst q
        have hNJ := (rowQuotient_norm_le htr hnm hr hs hbB (pair_norm_lt hx hm).1 hd).2
        change normI J ≤ Y at hNJ
        rw [hk,normI_pow] at hNJ
        have hLp := Real.log_le_log (pow_pos (zero_lt_one.trans_le (normI_ge_one hp.ne_zero)) _) hNJ
        rw [Real.log_pow] at hLp
        have hindex : k+1 ≤ ⌊D/L⌋₊ := (Nat.le_floor_iff (div_nonneg hD.le hL.le)).mpr
          ((le_div_iff₀ hL).mpr hLp)
        have hmem : k∈E := Finset.mem_range.mpr (by omega)
        have hval : cost k b = L/D := ite_eq_left (he.trans (congrArg (I*·) hk))
        have hh := Finset.single_le_sum (f:=fun j => cost j b) (fun j _ => hcost j b) hmem
        rw [hval] at hh
        change lambdaI J / D ≤ _
        rwa [hk,lambdaI_power p hp k]
      · change lambdaI J / D ≤ _
        rw [lambdaI,dite_eq_right hpow,zero_div]
        exact Finset.sum_nonneg (fun k _ => hcost k b)
    · exact Finset.sum_nonneg (fun k _ => hcost k b)
  have hrow (k : ℕ) : ∑ b∈B,cost k b ≤ (K:ℝ)*(L/D) := by
    let A := B.filter (fun b => prin b=I*p^(k+1))
    have hc := equal_ideal_box_count htr hnm hs K hK A (I*p^(k+1)) (by
      intro b hb
      obtain ⟨hbB,hbe⟩ := Finset.mem_filter.mp hb
      exact ⟨hbe,strict_box_weak htr hnm hr hs (Finset.mem_filter.mp hbB).1⟩)
    calc
      _ = ∑ _b∈A,L/D := (Finset.sum_filter _ _).symm
      _ = (A.card:ℝ)*(L/D) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hLD
  change ∑ b∈B,rowWeight x m b ≤ _
  calc
    _ ≤ ∑ b∈B,∑ k∈E,cost k b := Finset.sum_le_sum hpoint
    _ = ∑ k∈E,∑ b∈B,cost k b := Finset.sum_comm
    _ ≤ ∑ _∈E,(K:ℝ)*(L/D) := Finset.sum_le_sum (fun k _ => hrow k)
    _ = (⌊D/L⌋₊:ℝ)*((K:ℝ)*(L/D)) := by simp [E]
    _ ≤ (D/L)*((K:ℝ)*(L/D)) :=
      mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hD.le hL.le)) (by positivity)
    _ = _ := by field_simp

end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment GoldenDirectSieve UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

private theorem prime_ideal_eq {p q : Id} (hp : Prime p) (hq : Prime q) (h : p∣q) :
    p=q := associated_iff_eq.mp (hp.irreducible.associated_of_dvd hq.irreducible h)

theorem paperPairs_card_le {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r)
    {ξ : GZ} {x : ℝ} (hx : 1< x) :
    ((paperPairs ξ x).card:ℝ) ≤ 3*x^(2/3:ℝ)+1 := by
  let P := paperPairs ξ x
  have hinj : Set.InjOn pairIdeal P := by
    intro a ha b hb he
    obtain ⟨ha₁,ha₂,_,haN,_,_⟩ := (mem_paperPairs hx).mp ha
    obtain ⟨hb₁,hb₂,_,_,hbN,_⟩ := (mem_paperPairs hx).mp hb
    have hd' : a.1 ∣ b.1*b.2 := by
      change a.1 ∣ pairIdeal b
      rw [←he]
      exact ⟨a.2,rfl⟩
    have h1 : a.1=b.1 := by
      obtain ha' | ha' := ha₁.dvd_mul.mp hd'
      · exact prime_ideal_eq ha₁ hb₁ ha'
      · exact False.elim ((not_lt_of_ge ((prime_ideal_eq ha₁ hb₂ ha').symm ▸ hbN)) haN)
    have h2 : a.2=b.2 :=
      mul_left_cancel₀ ha₁.ne_zero (by simpa only [pairIdeal,←h1] using he)
    exact Prod.ext h1 h2
  have hcard := card_real htr hnm hr1 (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _)
    (P.image pairIdeal) (by
      intro i hi
      obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hi
      exact ⟨(pair_norm_lt hx hm).1,(pair_norm_lt_two_thirds hx hm).le⟩)
  rwa [Finset.card_image_of_injOn hinj] at hcard

noncomputable def primeSwitchedMass {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x : ℝ) (p : Id) : ℝ :=
  ∑ β ∈ strictBox htr hnm hr hs with p∣prin β, paperA₀ ξ x β


theorem primeSwitchedMass_le {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hx : 1<σ r ξ*σ s ξ)
    {p : Id} (hp : Prime p) (hpN : normI p < (σ r ξ*σ s ξ)^(1/3:ℝ)) :
    let x := σ r ξ*σ s ξ
    primeSwitchedMass htr hnm ξ hr hs x p ≤ 20*(3+1/Real.log 2)*(1+Real.log x)*x^(9/10:ℝ) := by
  let x := σ r ξ*σ s ξ
  let H := (3+1/Real.log 2)*(1+Real.log x)
  let B := (strictBox htr hnm hr hs).filter (fun b => p∣prin b)
  let P := paperPairs ξ x
  let F := P.filter (fun m => m.1=p)
  let G := P.filter (fun m => m.1≠p)
  let R (m : Pair) := ∑ b∈B,rowWeight x m b
  have hx₀ := zero_lt_one.trans hx
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hxlog := Real.log_nonneg hx.le
  have hH : 0≤ H := by dsimp [H]; positivity
  obtain ⟨K,hK,hK'⟩ := choose_dyadic_depth x hx.le
  have hk : (K:ℝ) ≤ H := by change (K:ℝ)+1 ≤ H at hK'; linarith
  have hP₂ {m : Pair} (hm : m∈P) : m.2∈bounded x :=
    (Finset.mem_product.mp (Finset.mem_filter.mp hm).1).2
  have hFinj : Set.InjOn Prod.snd (F:Set Pair) := by
    intro a ha b hb he
    exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) he
  have hHarm : (∑ m∈F,(normI m.2)⁻¹) ≤ 8*H := by
    have hsub : F.image Prod.snd ⊆ bounded x := by
      intro q hq
      obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hq
      exact hP₂ (Finset.mem_filter.mp hm).1
    have hm := harmonic_ideal htr hnm hr1 hx.le (bounded x) (fun q hq => (mem_bounded hx₀.le).mp hq)
    calc
      _ = ∑ a∈F.image Prod.snd,(normI a)⁻¹ := (Finset.sum_image hFinj).symm
      _ ≤ ∑ a∈bounded x,(normI a)⁻¹ := Finset.sum_le_sum_of_subset_of_nonneg hsub (by
        intro q hq _
        exact inv_nonneg.mpr (zero_le_one.trans (normI_ge_one ((mem_bounded hx₀.le).mp hq).1)))
      _ ≤ _ := by dsimp [H]; linarith
  have hF : (∑ m∈F,R m) ≤ 16*H*x^(9/10:ℝ) := by
    have hrow (m) (hm : m∈F) : R m ≤ (2*x^(9/10:ℝ))*(normI m.2)⁻¹ := by
      have hm' := (Finset.mem_filter.mp hm).1
      obtain ⟨ha,hb,haN,_,_,_⟩ := (mem_paperPairs hx).mp hm'
      have hM := rowWeight_sum_box_le htr hnm hr1 hr hs hx hm' B (Finset.filter_subset _ _)
      apply hM.trans
      have hD : x/normI m.1 ≤ x^(9/10:ℝ) := calc
        _ ≤ x/(x^(1/10:ℝ)) := div_le_div_of_nonneg_left hx₀.le (Real.rpow_pos_of_pos hx₀ _) haN
        _ = _ := by rw [show (9/10:ℝ) = 1-1/10 by norm_num,Real.rpow_sub hx₀,Real.rpow_one]
      rw [pairIdeal,normI_mul,←div_div,div_eq_mul_inv (x/normI m.1),mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD
        (inv_nonneg.mpr (zero_le_one.trans (normI_ge_one hb.ne_zero)))) (by norm_num)
    calc
      _ ≤ ∑ m∈F, (2*x^(9/10:ℝ))*(normI m.2)⁻¹ := Finset.sum_le_sum hrow
      _ = (2*x^(9/10:ℝ))*(∑ m∈F,(normI m.2)⁻¹) := (Finset.mul_sum ..).symm
      _ ≤ (2*x^(9/10:ℝ))*(8*H) := mul_le_mul_of_nonneg_left hHarm (by positivity)
      _ = _ := by ring
  have hG : (∑ m∈G,R m) ≤ 4*H*x^(9/10:ℝ) := by
    have hcard : (G.card:ℝ) ≤ 4*x^(9/10:ℝ) := calc
      _ ≤ (P.card:ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      _ ≤ 3*x^(2/3:ℝ)+1 := paperPairs_card_le htr hnm hr1 hx
      _ ≤ 4*x^(2/3:ℝ) := by linarith [Real.one_le_rpow hx.le (show (0:ℝ)≤2/3 by norm_num)]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)) (by norm_num)
    calc
      _ ≤ ∑ _m∈G,(K:ℝ) := Finset.sum_le_sum (by
        intro m hm
        obtain ⟨hm',hm₁⟩ := Finset.mem_filter.mp hm
        have hm₂ := ((mem_paperPairs hx).mp hm').2.2.2.2.1
        have hne₂ : p≠m.2 := by intro he; exact (not_lt_of_ge (he.symm ▸ hm₂)) hpN
        exact rowWeight_prime_dvd_le_depth htr hnm hr hs hx K hK hm' (show Prime p from hp)
          (Ne.symm hm₁) hne₂)
      _ = (G.card:ℝ)*(K:ℝ) := by simp
      _ ≤ (4*x^(9/10:ℝ))*H := mul_le_mul hcard hk (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  calc
    _ = ∑ m∈P,R m := by unfold primeSwitchedMass paperA₀ R B P; exact Finset.sum_comm
    _ = (∑ m∈F,R m)+(∑ m∈G,R m) := (Finset.sum_filter_add_sum_filter_not P (fun m=> m.1=p) _).symm
    _ ≤ 20*H*x^(9/10:ℝ) := by linarith only [hF,hG]
    _ = _ := by dsimp [H]; ring


theorem selberg_big_prime_norm_lt {ξ : GZ} {q p : Id} {z : ℝ}
    (hq : q ∈ selbergBigLevel ξ z) (hp : Prime p) (hpd : p∣q) : normI p < z := by
  have hV : p∣paperPrimorial ξ z := hpd.trans (mem_selbergBigLevel.mp hq).1
  have hf : normalizedFactors (paperPrimorial ξ z) = (paperSmallPrimes ξ z).val :=
    normalizedFactors_prod_of_prime (fun p hp' => (Finset.mem_filter.mp (Finset.mem_filter.mp
      (show p ∈ paperSmallPrimes ξ z from hp')).1).2.1)
  have hmem := (Ideal.mem_normalizedFactors_iff (paperPrimorial_ne (ξ:=ξ) (z:=z))).mpr
    ⟨Ideal.isPrime_of_prime hp,Ideal.dvd_iff_le.mp hV⟩
  rw [hf] at hmem
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp
    (show p∈paperSmallPrimes ξ z from hmem)).1).2.2

noncomputable def principalNonunitMass {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x : ℝ) (q : Id) : ℝ :=
  ∑ β ∈ strictBox htr hnm hr hs with ¬IsCoprime (prin β) q, paperA₀ ξ x β

private theorem exists_prime_of_not_ideal_coprime {q I : Id} (hQ : q≠⊥)
    (h : ¬IsCoprime I q) : ∃ p∈(normalizedFactors q).toFinset, p∣I := by
  have hs := mt Ideal.isCoprime_iff_sup_eq.mpr h
  obtain ⟨p,hp,hle⟩ := Ideal.exists_le_maximal _ hs
  have hq : q≤ p := le_sup_right.trans hle
  exact ⟨p,Multiset.mem_toFinset.mpr ((Ideal.mem_normalizedFactors_iff hQ).mpr ⟨hp.isPrime,hq⟩),
    Ideal.dvd_iff_le.mpr (le_sup_left.trans hle)⟩

theorem principalNonunitMass_le {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hx : 1<σ r ξ*σ s ξ)
    {z : ℝ} (hz : z≤(σ r ξ*σ s ξ)^(1/3:ℝ)) {q : Id} (hq : q∈selbergBigLevel ξ z) :
    let x := σ r ξ*σ s ξ
    principalNonunitMass htr hnm ξ hr hs x q ≤
      (20*(3+1/Real.log 2)*(1+Real.log x)*x^(9/10:ℝ))*(omegaI q:ℝ) := by
  let x := σ r ξ*σ s ξ
  let B := strictBox htr hnm hr hs
  let U := (normalizedFactors q).toFinset
  let A := paperA₀ ξ x
  let C := 20*(3+1/Real.log 2)*(1+Real.log x)*x^(9/10:ℝ)
  have hq' := selberg_big_squarefree hq
  have hA (b : GZ) : 0≤ A b := Finset.sum_nonneg (fun m hm => rowWeight_nonneg hx hm b)
  have hpoint (b : GZ) :
      (if ¬IsCoprime (prin b) q then A b else 0) ≤
        ∑ p∈U, if p∣prin b then A b else 0 := by
    by_cases h : IsCoprime (prin b) q
    · rw [ite_eq_right (not_not_intro h)]
      exact Finset.sum_nonneg (fun p _ => by split <;> simp [hA b])
    · rw [ite_eq_left h]
      obtain ⟨p,hp,hpd⟩ := exists_prime_of_not_ideal_coprime hq'.1 h
      have hp' : p∈U := hp
      calc
        _ = (if p∣prin b then A b else 0) := (ite_eq_left hpd).symm
        _ ≤ _ := Finset.single_le_sum (f:=fun t : Id => if t∣prin b then A b else 0)
          (fun t _ => by split <;> simp [hA b]) hp'
  have hp (p : Id) (h : p∈U) : Prime p := prime_of_normalized_factor p (Multiset.mem_toFinset.mp h)
  have hpk (p : Id) (h : p∈U) : p∣q :=
    Ideal.dvd_iff_le.mpr ((Ideal.mem_normalizedFactors_iff hq'.1).mp (Multiset.mem_toFinset.mp h)).2
  have hcard : U.card=omegaI q := Multiset.toFinset_card_of_nodup hq'.2
  change _ ≤ C*(omegaI q:ℝ)
  calc
    _ = ∑ b∈B, if ¬IsCoprime (prin b) q then A b else 0 := Finset.sum_filter _ _
    _ ≤ ∑ b∈B,∑ p∈U,if p∣prin b then A b else 0 := Finset.sum_le_sum (fun b _ => hpoint b)
    _ = ∑ p∈U,∑ b∈B,if p∣prin b then A b else 0 := Finset.sum_comm
    _ ≤ ∑ _p∈U,C := Finset.sum_le_sum (by
      intro p hpU
      rw [←Finset.sum_filter]
      exact primeSwitchedMass_le htr hnm hr1 ξ hr hs hx (hp p hpU)
        ((selberg_big_prime_norm_lt hq (hp p hpU) (hpk p hpU)).trans_le hz))
    _ = _ := by simp [hcard,mul_comm]

end Zsqrt3Chen.HinzSwitch

end
