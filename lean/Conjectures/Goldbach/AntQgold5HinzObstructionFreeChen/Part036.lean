import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part030
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part035
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

section
namespace GoldbachDot.HinzSwitch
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

end GoldbachDot.HinzSwitch

end

section
namespace GoldbachDot.HinzSwitch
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
  Real.exp 1*(C+2*Real.log (2*t)+1/Real.log 3)

set_option maxHeartbeats 900000 in
theorem switch_tilt_uniform {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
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
  have h3 := Real.log_pos (by norm_num : (1:ℝ)<3)
  have he : Real.log (normI (prin ξ))≤Real.exp t :=
    (Real.log_le_log (zero_lt_one.trans_le (normI_ge_one (prin_ne hξ))) hN).trans_eq (Real.log_exp _)
  have hEB : Real.exp t≤B := Real.exp_le_exp.mpr (by linarith)
  have hRat : Real.log (normI (prin ξ))/(Real.log 3*B)≤1/Real.log 3 := by
    apply (div_le_div_iff₀ (mul_pos h3 (Real.exp_pos _)) h3).mpr
    have hm := mul_le_mul_of_nonneg_left (he.trans hEB) h3.le
    linarith only [hm, show Real.log (normI (prin ξ))*Real.log 3=Real.log 3*Real.log (normI (prin ξ)) by ring]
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
  let A := (51+6*κ)*Real.exp (270+4*Real.exp 1*(C+1/Real.log 3))*(2:ℝ)^a
  have hT : Tendsto (fun t : ℝ => A*(t^(1+a)/Real.exp t)) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=A)).mul
      ((isLittleO_rpow_exp_atTop (1+a)).tendsto_div_nhds_zero)
  have he : ∀ᶠ t : ℝ in atTop, A*(t^(1+a)/Real.exp t)<η :=
    hT.eventually (gt_mem_nhds hη)
  filter_upwards [he,eventually_ge_atTop (1:ℝ)] with t ht ht1
  have ht0 := zero_lt_one.trans_le ht1
  have hB : 0<2*t := by linarith
  have hx : Real.exp (270+4*exclusionBudget C t) =
      Real.exp (270+4*Real.exp 1*(C+1/Real.log 3))*(2:ℝ)^a*t^a := by
    rw [exclusionBudget,show 270+4*(Real.exp 1*(C+2*Real.log (2*t)+1/Real.log 3)) =
      (270+4*Real.exp 1*(C+1/Real.log 3)) + Real.log (2*t)*a by dsimp [a]; ring,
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
theorem paperG_uniform_lower {r s c ε : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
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
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (hε : 0<ε) :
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


end GoldbachDot.HinzSwitch

end

section
namespace GoldbachDot.HinzSwitch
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
theorem paperSwitch_neutral_hasProd {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    HasProd (fun p : Id => if Prime p then 1-((normI p-1)^2)⁻¹ else 1) neutralEulerConstant⁻¹ := by
  have h := neutralEuler_hasProd ht hn hr
  unfold HasProd at h ⊢
  exact (h.inv₀ neutralEulerConstant_pos.ne').congr (fun S=>by
    rw [←Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl (fun p _=>?_ )
    by_cases hp : Prime p <;> simp [neutralEulerFactor,hp])

set_option maxHeartbeats 900000 in
theorem paperSwitchSingularFactor_printed (ξ : GZ) :
    paperSwitchSingularFactor ξ =
      (∏' p : Id, if Prime p then 1-((normI p-1)^2)⁻¹ else 1)*
        (∏ p∈excludedPrimeIdeals ξ,(normI p-1)/(normI p-2)) := by
  let r := (1+Real.sqrt 5)/2
  let s := (1-Real.sqrt 5)/2
  have hs : Real.sqrt 5^2=5 := Real.sq_sqrt (by norm_num)
  have htr : r+s=1 := by dsimp [r,s]; ring
  have hnm : r*s= -1 := by dsimp [r,s]; nlinarith
  have hr1 : 1<r := by
    have hh := @Real.lt_sqrt 1 5 (by norm_num : (0:ℝ)≤1)
    have he : 1<Real.sqrt 5 := hh.mpr (by norm_num)
    dsimp [r]; linarith
  rw [paperSwitchSingularFactor,mul_inv,(paperSwitch_neutral_hasProd htr hnm hr1).tprod_eq,
    badEulerProduct,←Finset.prod_inv_distrib]
  refine congrArg _ (Finset.prod_congr rfl (fun p _=>?_))
  rw [badEulerFactor,inv_div]

 

set_option maxHeartbeats 900000 in
theorem paperG_inv_uniform_upper {r s c ε : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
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

end GoldbachDot.HinzSwitch

end

section
namespace GoldbachDot.HinzSwitch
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
private theorem pairLog_le_poly {v : ℝ} (hv : 0≤v) :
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
    have hk : 0≤pairKernel v := by
      unfold pairKernel
      exact div_nonneg (by norm_num) (mul_nonneg (by linarith [hv.2]) (by linarith [hv.1]))
    have hl : 0≤Real.log (1+v) := Real.log_nonneg (by linarith [hv.1])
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
  have hu₀ : 0<u := by linarith [hu.1]
  have hu₁ : 0<1-u := by linarith [hu.2]
  have hu₂ : (1/3:ℝ) ≤ (1-u)/2 := by linarith [hu.2]
  let P (v : ℝ) := (Real.log v-Real.log (1-u-v))/(u*(1-u))
  have hp (v : ℝ) (hv : v ∈ Set.uIcc (1/3:ℝ) ((1-u)/2)) :
      0<v ∧ 0<1-u-v := by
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


end GoldbachDot.HinzSwitch

end

section
namespace GoldbachDot.HinzSwitch
open Set MeasureTheory
open scoped Classical BigOperators Interval

noncomputable def logAtomicPrefix {α : Type*} (S : Finset α) (r w : α→ℝ) (t : ℝ) : ℝ :=
  ∑ p∈S with r p<t,w p

private theorem log_weighted_tail {a b t : ℝ} (hab : a≤b) (ht : t∈Icc a b) (F : ℝ→ℝ) :
    (∫ u in a..b, (Ioc t b).indicator F u) = ∫ u in t..b,F u := by
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le ht.2,
    MeasureTheory.integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc_left ht.1)]

 


theorem log_atom_weighted_compare {α : Type*} (S : Finset α) (r w : α→ℝ)
    {a b δ D : ℝ} (ha : 0<a) (hab : a≤b) (hδ : 0≤δ)
    (hr : ∀ p∈S,r p∈Ico a b)
    (hdis : ∀ t∈Icc a b, |logAtomicPrefix S r w t-(Real.log t-Real.log a)|≤δ)
    (F F' : ℝ→ℝ) (hd : ∀ t∈Icc a b, HasDerivAt F (F' t) t)
    (hc : ContinuousOn F' (Icc a b)) (hD : ∀ t∈Icc a b, |F' t|≤D) :
    |(∑ p∈S,w p*F (r p))-(∫ t in a..b,F t/t)|≤δ*(|F b|+D*(b-a)) := by
  let ρ (t : ℝ) := Real.log t-Real.log a
  let H (p : α) := (Ioc (r p) b).indicator (fun t=>w p*F' t)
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
    rw [intervalIntegral.integral_finsetSum (fun p _=>hH p)]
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
  have hFDI : IntervalIntegrable (fun t=>F t/t) volume a b :=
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

end GoldbachDot.HinzSwitch

end
