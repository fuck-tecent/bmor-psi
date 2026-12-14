import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part030
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part035
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

section
namespace RootTwoDot.HinzSwitch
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

end RootTwoDot.HinzSwitch

end

section
namespace RootTwoDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open HinzMitsuiUnweightedSector HinzMobius GoldenDirectSieve UniqueFactorizationMonoid Filter
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

set_option maxHeartbeats 900000 in
theorem switch_idealDensity_pos {r s : ℝ} (hn : r*s= -1) (hr : 1<r) :
    0 < idealDensity r s := by
  have hr0 := zero_lt_one.trans hr
  have hs : s<0 := by
    by_contra! h
    linarith [mul_nonneg hr0.le h]
  exact div_pos (Real.log_pos (one_lt_pow₀ hr (by decide : (2:ℕ)≠0))) (by linarith)

set_option maxHeartbeats 900000 in
noncomputable def exclusionBudget (C t : ℝ) : ℝ :=
  Real.exp 1*(C+2*Real.log (2*t)+1/Real.log 2)

set_option maxHeartbeats 900000 in
theorem switch_tilt_uniform {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) :
    ∃ C : ℝ, 0≤C ∧ ∀ t≥2, ∀ ξ : GZ, ξ≠0 →
      normI (prin ξ)≤Real.exp (Real.exp t) →
      (∀ S : Finset Id, (∀ p∈S, Prime p) →
        (∑ p∈S,localAbsTilt ξ ((2*t)⁻¹) p)≤270+exclusionBudget C t) ∧
      Real.exp (-3*exclusionBudget C t)≤badEulerProduct ξ := by
  obtain ⟨C,hC,h⟩ := golden_prime_reciprocal_upper ht hn hr
  refine ⟨C,hC,?_⟩
  intro t ht2 ξ hξ hN
  let B := Real.exp (2*t)
  let δ := (2*t)⁻¹
  have hB : Real.exp 4≤B := Real.exp_le_exp.mpr (by linarith)
  have hB' : Real.exp 1≤B := Real.exp_le_exp.mpr (by linarith)
  have hδ : δ≤1/4 := by
    simpa only [δ,one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) (show 4≤2*t by linarith)
  have hδ₀ : 0≤δ := inv_nonneg.mpr (by linarith)
  have hLog2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have he : Real.log (normI (prin ξ))≤Real.exp t :=
    (Real.log_le_log (zero_lt_one.trans_le (normI_ge_one (prin_ne hξ))) hN).trans_eq (Real.log_exp _)
  have hEB : Real.exp t≤B := Real.exp_le_exp.mpr (by linarith)
  have hRat : Real.log (normI (prin ξ))/(Real.log 2*B)≤1/Real.log 2 := by
    apply (div_le_div_iff₀ (mul_pos hLog2 (Real.exp_pos _)) hLog2).mpr
    have hm := mul_le_mul_of_nonneg_left (he.trans hEB) hLog2.le
    linarith only [hm, show Real.log (normI (prin ξ))*Real.log 2=Real.log 2*Real.log (normI (prin ξ)) by ring]
  have hBad (S : Finset Id) (hS : ∀ p∈S, Prime p ∧ ¬IsCoprime p (prin ξ)) :
      (∑ p∈S,localAbsTilt ξ δ p)≤exclusionBudget C t := by
    have hb := bad_prime_tilt_sum hξ hB S hS
    dsimp only at hb
    rw [show Real.log B=2*t from Real.log_exp _] at hb
    refine hb.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ hRat) (Real.exp_pos _).le)
    have hh := h B hB'
    rw [show Real.log B=2*t from Real.log_exp _] at hh
    exact hh
  constructor
  · intro S hS
    rw [←Finset.sum_filter_add_sum_filter_not S (fun p=>IsCoprime p (prin ξ))]
    exact add_le_add (correction_good_tilt_total ht hn hr ξ hδ _ (fun p hp=>
      ⟨hS p (Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2⟩))
      (hBad _ (fun p hp=>⟨hS p (Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2⟩))
  · refine (Real.exp_le_exp.mpr ?_).trans (badEulerProduct_lower ξ)
    let S := excludedPrimeIdeals ξ
    have hS (p : Id) (hp : p∈S) : Prime p ∧ ¬IsCoprime p (prin ξ) := by
      have h := prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
      exact ⟨h,(mem_excludedPrimeIdeals hξ h).mp hp⟩
    have hsum : (∑ p∈S,(normI p)⁻¹)≤exclusionBudget C t := by
      refine (Finset.sum_le_sum (fun p hp=>?_)).trans (hBad S hS)
      obtain ⟨hP,hb⟩ := hS p hp
      rw [localAbsTilt_bad ξ δ hP hb,←Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (normI_ge_one hP.ne_zero) (by linarith)
    linarith

set_option maxHeartbeats 900000 in
theorem switch_double_log_error_growth {C κ η : ℝ} (hη : 0<η) :
    ∀ᶠ t : ℝ in atTop,
    (51+6*κ*t)*Real.exp (270+4*exclusionBudget C t)≤η*Real.exp t := by
  let a := 8*Real.exp 1
  let A := (51+6*κ)*Real.exp (270+4*Real.exp 1*(C+1/Real.log 2))*(2:ℝ)^a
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
  have hh : 51+6*κ*t≤(51+6*κ)*t := by linarith
  calc
    _ ≤ ((51+6*κ)*t)*Real.exp (270+4*exclusionBudget C t) :=
      mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le
    _ = A*t^(1+a) := by
      rw [hx,Real.rpow_add ht0,Real.rpow_one]
      dsimp [A]
      ring
    _ ≤ _ := by
      rw [←mul_div_assoc] at ht
      exact ((div_lt_iff₀ (Real.exp_pos t)).mp ht).le





set_option maxHeartbeats 900000 in
theorem paperG_uniform_lower {r s c ε : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    (hc : 0<c) (hε : 0<ε) :
    ∃ X : ℝ, 1<X ∧ ∀ x≥X, ∀ ξ : GZ, ξ≠0 → normI (prin ξ)≤x →
      ∀ y : ℝ, 1≤y → c*Real.log x≤Real.log y →
        (1-ε)*idealDensity r s*Real.log y*(neutralEulerConstant*badEulerProduct ξ)≤paperG ξ ⊤ y := by
  let κ := idealDensity r s
  let K := neutralEulerConstant
  have hκ : 0<κ := switch_idealDensity_pos hn hr
  have hK : 0<K := neutralEulerConstant_pos
  let η := ε*K/2
  have hη : 0<η := by dsimp [η]; positivity
  obtain ⟨C,hC,hUniform⟩ := switch_tilt_uniform ht hn hr
  obtain ⟨T₀,hGrowth⟩ := Filter.eventually_atTop.1
    (switch_double_log_error_growth (C:=C) (show 0<η*κ*c by positivity))
  obtain ⟨Y,hProd⟩ := Filter.eventually_atTop.1
    ((Metric.tendsto_nhds.mp (neutralEuler_tendsto_norm ht hn hr)) η hη)
  let W := max (Real.exp 1) Y
  have hW : Real.exp 1≤W := le_max_left _ _
  have hW0 : 0<W := (Real.exp_pos 1).trans_le hW
  have hLW : 1≤Real.log W := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hW
  have hCW : 0<Real.log W/c := div_pos (zero_lt_one.trans_le hLW) hc
  let T := max 2 (max T₀ (Real.log (Real.log W/c)))
  let X := Real.exp (Real.exp T)
  have hX : 1<X := Real.one_lt_exp_iff.mpr (Real.exp_pos T)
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
  have hXT : T≤t := by
    have h₁ := Real.log_le_log (Real.exp_pos (Real.exp T)) hx
    change Real.log (Real.exp (Real.exp T))≤_ at h₁
    rw [Real.log_exp] at h₁
    have h₂ := Real.log_le_log (Real.exp_pos T) h₁
    rwa [Real.log_exp] at h₂
  have ht2 : 2≤t := (le_max_left _ _).trans hXT
  have ht0 := zero_lt_two.trans_le ht2
  have hGap : Real.log W≤L := by
    have hlog : Real.log (Real.log W/c)≤t :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hXT
    have hL' := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hCW,hLt] at hL'
    have h := (div_le_iff₀ hc).mp hL'
    rw [mul_comm] at h
    exact h.trans hxy
  have hy0 := zero_lt_one.trans_le hy
  have hyW : W≤y := by
    have he := Real.exp_le_exp.mpr hGap
    rwa [Real.exp_log hW0,show L=Real.log y from rfl,Real.exp_log hy0] at he
  have hYe : Real.exp 1≤y := hW.trans hyW
  have hL : 1≤L := hLW.trans hGap
  have hS (p : Id) (hp : p∈S) : Prime p := (Finset.mem_filter.mp hp).2
  obtain ⟨hTilt,hBad⟩ := hUniform t ht2 ξ hξ (htx ▸ hξN)
  have hBP : 0<P := (Real.exp_pos _).trans_le hBad
  have hFinite := paperG_finite_euler_error ht hn hr ξ hYe
    (show 0<(2*t)⁻¹ from inv_pos.mpr (by positivity))
  change |paperG ξ ⊤ y-κ*(1+L)*R|≤
    (51+3*|κ|/(2*t)⁻¹)*Real.exp (∑ p∈S,localAbsTilt ξ ((2*t)⁻¹) p) at hFinite
  rw [abs_of_pos hκ,div_inv_eq_mul,show 3*κ*(2*t)=6*κ*t from by ring] at hFinite
  have hErrBound : |paperG ξ ⊤ y-κ*(1+L)*R|≤(51+6*κ*t)*Real.exp (270+D) :=
    hFinite.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hTilt S hS)) (by positivity))
  have hg := hGrowth t (((le_max_left _ _).trans (le_max_right _ _)).trans hXT)
  change (51+6*κ*t)*Real.exp (270+4*D)≤η*κ*c*Real.exp t at hg
  have hGrow : (51+6*κ*t)*Real.exp (270+D)≤η*κ*L*P := by
    have he : (51+6*κ*t)*Real.exp (270+D) =
        ((51+6*κ*t)*Real.exp (270+4*D))*Real.exp (-3*D) := by
      have hExpo : Real.exp (270+D) = Real.exp (270+4*D)*Real.exp (-3*D) := by
        rw [←Real.exp_add]
        congr 1
        ring
      rw [hExpo]
      ring
    have hLx' : c*Real.exp t≤L := by rw [hLt]; exact hxy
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
  have hR0 : 0≤R := (mul_nonneg
    (Finset.prod_nonneg (fun p _=>zero_le_one.trans (one_le_neutralEulerFactor p))) hBP.le).trans hR
  have hR' : (K-η)*P≤R :=
    (mul_le_mul_of_nonneg_right hShort hBP.le).trans hR
  have hMain : κ*L*((K-η)*P)≤κ*(1+L)*R := calc
    _ ≤ κ*L*R := mul_le_mul_of_nonneg_left hR' (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hκ.le) hR0
  have habs := neg_abs_le (paperG ξ ⊤ y-κ*(1+L)*R)
  change (1-ε)*κ*L*(K*P)≤paperG ξ ⊤ y
  have hex : (1-ε)*κ*L*(K*P)=κ*L*((K-η)*P)-η*κ*L*P := by
    dsimp [η]; ring
  rw [hex]
  linarith only [hMain,hErr,habs]





set_option maxHeartbeats 900000 in
theorem paperSwitchThreshold_repair_log {x a z : ℝ} (hx : 0<x)
    (h₂ : 2≤paperSwitchThreshold x a) (hz : paperSwitchThreshold x a - 1 < z) :
    (1/4-a/2)*Real.log x-Real.log 2≤Real.log z := by
  have hhalf : paperSwitchThreshold x a/2≤z := by linarith
  have hpos : 0<paperSwitchThreshold x a := by linarith
  have h := Real.log_le_log (div_pos hpos (by norm_num : (0:ℝ)<2)) hhalf
  rwa [Real.log_div hpos.ne' (by norm_num),paperSwitchThreshold_log hx] at h



set_option maxHeartbeats 900000 in
theorem paperG_uniform_switch_cutoff_lower {r s ε : ℝ}
    (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) (hε : 0<ε) :
    ∃ X : ℝ, 1<X ∧ ∀ x≥X, ∀ ξ : GZ, ξ≠0 → normI (prin ξ)≤x →
      ∀ a z : ℝ, a≤1/8 → paperSwitchThreshold x a-1<z →
        (1-ε)*idealDensity r s*Real.log z*(neutralEulerConstant*badEulerProduct ξ)≤paperG ξ ⊤ z := by
  obtain ⟨Y,hY,h⟩ := paperG_uniform_lower ht hn hr (show (0:ℝ)<1/8 by norm_num) hε
  let W := Real.exp (16*Real.log 2)
  refine ⟨max Y W,hY.trans_le (le_max_left _ _),?_⟩
  intro x hx ξ hξ hN a z ha hz
  have hYY : Y≤x := (le_max_left _ _).trans hx
  have hx1 := hY.trans_le hYY
  have hx0 := zero_lt_one.trans hx1
  have hL : 16*Real.log 2≤Real.log x := by
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos _) ((le_max_right Y W).trans hx)
  have hL2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hR : (3/16:ℝ)≤1/4-a/2 := by linarith
  have hR2 : 2≤paperSwitchThreshold x a := by
    rw [←Real.exp_log (by norm_num : (0:ℝ)<2),paperSwitchThreshold,Real.rpow_def_of_pos hx0]
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_left hR (Real.log_nonneg hx1.le)
    linarith
  have hz1 : 1≤z := by linarith
  have hzL := paperSwitchThreshold_repair_log hx0 hR2 hz
  have hm := mul_le_mul_of_nonneg_right hR (Real.log_nonneg hx1.le)
  exact h x hYY ξ hξ hN z hz1 (by linarith)


end RootTwoDot.HinzSwitch

end

section
namespace RootTwoDot.HinzSwitch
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
theorem paperSwitchSingularFactor_pos (ξ : GZ) : 0<paperSwitchSingularFactor ξ :=
  inv_pos.mpr (mul_pos neutralEulerConstant_pos ((Real.exp_pos _).trans_le (badEulerProduct_lower ξ)))

set_option maxHeartbeats 900000 in
theorem paperSwitch_neutral_hasProd {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) :
    HasProd (fun p : Id => if Prime p then (1-(sieveNorm p-1)⁻¹)/(1-(normI p)⁻¹) else 1)
      neutralEulerConstant⁻¹ := by
  have h := neutralEuler_hasProd ht hn hr
  unfold HasProd at h ⊢
  exact (h.inv₀ neutralEulerConstant_pos.ne').congr (fun S=>by
    rw [←Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl (fun p _=>?_ )
    by_cases hp : Prime p <;> simp [neutralEulerFactor,badEulerFactor,hp,inv_div])

set_option maxHeartbeats 900000 in
theorem paperSwitchSingularFactor_printed (ξ : GZ) :
    paperSwitchSingularFactor ξ =
      (∏' p : Id, if Prime p then (1-(sieveNorm p-1)⁻¹)/(1-(normI p)⁻¹) else 1)*
        (∏ p∈excludedPrimeIdeals ξ,(sieveNorm p-1)/(sieveNorm p-2)) := by
  let r := 1+Real.sqrt 2
  let s := 1-Real.sqrt 2
  have hs : Real.sqrt 2^2=2 := Real.sq_sqrt (by norm_num)
  have htr : r+s=2 := by dsimp [r,s]; ring
  have hnm : r*s= -1 := by dsimp [r,s]; nlinarith
  have hr1 : 1<r := lt_add_of_pos_right _ (by positivity)
  rw [paperSwitchSingularFactor,mul_inv,(paperSwitch_neutral_hasProd htr hnm hr1).tprod_eq,
    badEulerProduct,←Finset.prod_inv_distrib]
  refine congrArg _ (Finset.prod_congr rfl (fun p _=>?_))
  rw [badEulerFactor_eq,inv_div]

set_option maxHeartbeats 900000 in
theorem paperG_inv_uniform_upper {r s c ε : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    (hc : 0<c) (hε : 0<ε) :
    ∃ X : ℝ, 1<X ∧ ∀ x≥X, ∀ ξ : GZ, ξ≠0 → normI (prin ξ)≤x →
      ∀ y : ℝ, 1≤y → c*Real.log x≤Real.log y →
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
  have hL : 0<Real.log y := (mul_pos hc (Real.log_pos (hX.trans_le hx))).trans_le hxy
  have hκ := switch_idealDensity_pos hn hr
  have hB : 0<badEulerProduct ξ := (Real.exp_pos _).trans_le (badEulerProduct_lower ξ)
  have h := hh x hx ξ hξ hN y hy hxy
  rw [he] at h
  have hhpos : 0<(1+ε)⁻¹*idealDensity r s*Real.log y*(neutralEulerConstant*badEulerProduct ξ) :=
    mul_pos (mul_pos (mul_pos (inv_pos.mpr hε1) hκ) hL) (mul_pos neutralEulerConstant_pos hB)
  refine (inv_anti₀ hhpos h).trans_eq ?_
  rw [paperSwitchSingularFactor,mul_inv,mul_inv,mul_inv,inv_inv,div_eq_mul_inv]
  ring

end RootTwoDot.HinzSwitch

end
