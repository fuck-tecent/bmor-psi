import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part072
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part041
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part042
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part069
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part005

section
namespace RootTwoDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment HinzConductorGrouping
open HinzScalarPrimeInputs
open Filter
open scoped Classical BigOperators Topology
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 3500 in
theorem switchLowLambdaInput_of_primeSW (sw : NonprincipalPrimeSW) : SwitchLowLambdaInput := by
  obtain ⟨C,Y,hC,hY,hSW⟩ := sw 65 80
  obtain ⟨X,hX⟩ := eventually_atTop.mp (switch_eventually_log_pow_le 83 (by norm_num : (0:ℝ)<1/2))
  let D := 1+1/Real.log 2
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hD : 0<D := by dsimp [D]; positivity
  refine ⟨C+4*D^2,max X Y,by positivity,hY.trans (le_max_right _ _),?_⟩
  intro r s W H ht hn hr1 hW hH hx _ q χ hq0 hq1 hqN hprim
  let x := W*H
  let L := 1+Real.log x
  have hY' : Y≤x := (le_max_right _ _).trans hx
  have hx1 := hY.trans hY'
  have hx0 := zero_lt_one.trans_le hx1
  have hL0 : 0<L := by dsimp [L]; linarith [Real.log_nonneg hx1]
  have hDX := hX x ((le_max_left _ _).trans hx)
  have hχ : χ≠1 := by
    intro h
    have hq := (HinzConductorCases.primitive_principal_iff_top hprim).mp h
    rw [hq,normI,←Ideal.absNorm_eq_natCard,Ideal.absNorm_top,Nat.cast_one] at hq1
    exact (lt_irrefl _ hq1)
  obtain ⟨u,v,_,_,hUV⟩ := strictBox_closed_cutoff ht hn hW hH
  have hPrime := hSW ht hn hr1 hW hH hY' q χ hq0 hq1 hqN hχ hprim (u,v)
  rw [primeSum,←hUV] at hPrime
  let K := ⌊Real.log x/Real.log 2⌋₊+1
  have hK : x<(2:ℝ)^K := by
    rw [←Real.exp_log hx0,←Real.rpow_natCast]
    conv_rhs => rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    apply Real.exp_lt_exp.mpr
    have h := Nat.lt_floor_add_one (Real.log x/Real.log 2)
    have hh := (div_lt_iff₀ h2).mp h
    simpa only [K,Nat.cast_add,Nat.cast_one,mul_comm (Real.log 2)] using hh
  have hK' : (K:ℝ)≤D*L := by
    have hh := Nat.floor_le (div_nonneg (Real.log_nonneg hx1) h2.le)
    dsimp [K,D,L]
    rw [Nat.cast_add,Nat.cast_one]
    have h : 0≤Real.log x := Real.log_nonneg hx1
    have hb : 0≤(Real.log 2)⁻¹ := by positivity
    calc
      _ ≤ Real.log x/Real.log 2+1 := add_le_add hh le_rfl
      _ ≤ _ := by rw [div_eq_mul_inv,one_div]; nlinarith only [h,hb,mul_nonneg h hb]
  let A := strictBox ht hn hW hH
  let c (b : GI) := χ (Ideal.Quotient.mk q b)
  let U := ∑ b∈A,(lambdaI (prin b):ℂ)*c b
  let V := ∑ b∈A,(primeWeight b:ℂ)*c b
  let : Finite (GI ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hq0
  have hDiff : ‖U-V‖≤(3*Real.sqrt x+1)*(K:ℝ)^2*Real.log x :=
    HinzHigherPrimePowers.remove_higher_powers ht hn hr1 hW hH hx1 K hK A
      (fun b hb=>by
        obtain ⟨h1,h2,h3,h4⟩ := (mem_strictBox ht hn hW hH).mp hb
        exact ⟨h1,h2.le,h3,h4.le⟩)
      c (fun b _=>HinzImprimitiveError.norm_char_le_one χ _)
  have hBound : (3*Real.sqrt x+1)*(K:ℝ)^2*Real.log x≤4*D^2*x/L^80 := by
    have hS : 1≤Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx1
    calc
      _ ≤ (4*Real.sqrt x)*(D*L)^2*L := by
        exact mul_le_mul
          (mul_le_mul (by linarith) (pow_le_pow_left₀ (Nat.cast_nonneg _) hK' _)
            (sq_nonneg _) (by positivity))
          (by dsimp [L]; linarith) (Real.log_nonneg hx1) (by positivity)
      _ = 4*D^2*Real.sqrt x*L^3 := by ring
      _ ≤ _ := by
        apply (le_div_iff₀ (pow_pos hL0 _)).mpr
        have hs : L^83≤Real.sqrt x := by rwa [Real.sqrt_eq_rpow]
        calc
          _ = 4*D^2*Real.sqrt x*L^83 := by ring
          _ ≤ 4*D^2*Real.sqrt x*Real.sqrt x := mul_le_mul_of_nonneg_left hs (by positivity)
          _ = _ := by rw [mul_assoc (4*D^2),←pow_two,Real.sq_sqrt hx0.le]
  change ‖U‖≤_
  calc
    _ = ‖(U-V)+V‖ := by rw [sub_add_cancel]
    _ ≤ ‖U-V‖+‖V‖ := norm_add_le _ _
    _ ≤ 4*D^2*x/L^80+C*x/L^80 := add_le_add (hDiff.trans hBound) hPrime
    _ = _ := by ring


set_option maxHeartbeats 1000000 in
set_option maxRecDepth 3500 in
theorem switched_formula_thirteen_of_primeSW {r s a : ℝ}
    (sw : NonprincipalPrimeSW) (ht : r+s=2) (hn : r*s= -1) (hr1 : 1<r)
    (ha : 0<a) (ha' : a≤1/2000) :
    ∃ C X : ℝ, 0<C ∧ 1<X ∧ ∀ (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (_hSafe : Safe ξ),
      let x := σ r ξ*σ s ξ
      X≤x → ∀ z : ℝ,1≤z → paperSwitchThreshold x a-1<z →
      z≤paperSwitchThreshold x a → (∀ I : HinzDivisorMoment.Id, normI I≠z) →
      (∑ β∈switchedSet ht hn ξ hr hs z,paperA₀ ξ x β)≤
        switchPrincipalCap r s ξ x + C*x/(1+Real.log x)^4 :=
  switched_formula_thirteen_uniform (switchLowLambdaInput_of_primeSW sw) ht hn hr1 ha ha'

end RootTwoDot.HinzSwitch

end

section
namespace RootTwoDot.HinzWeightedFinalBridge
open HinzDirectSwitchLink HinzDirectEligibleBox HinzDirectChenExactWeight
open HinzDirectIdealWeight HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open GoldenTypeI GoldenDirectSieve HinzSwitch UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

theorem direct_count_from_switched_bound {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr1 : 1<r)
    {a : ℝ} (ha : 0<a) (ha' : a≤1/2000) :
    ∃ C X : ℝ, 0<C ∧ 1<X ∧ ∀ (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (_hSafe : Safe ξ),
      let x := σ r ξ*σ s ξ
      let z := lemma2PaperZ x
      let S := directComplementSifted ht hn ξ hr hs z
      let δ := paperThirdSlack x
      X≤x → ∀ u : ℝ, 1≤u → paperSwitchThreshold x a-1<u →
        u≤paperSwitchThreshold x a → (∀ I : Id,normI I≠u) →
      (S.card:ℝ) - (∑ p∈lemma2PaperPrimes ξ x,(((S.filter (fun β=>p∣prin β)).card):ℝ))/2
      - ((1+2*δ)*(switchPrincipalCap r s ξ x + C*x/(1+Real.log x)^4)+2*x^(1-δ/4))/2
      - directExceptionBudget x z (Real.sqrt x) ≤ (directGoodComplement ht hn ξ hr hs).card := by
  obtain ⟨C,X,hC,hX,hSwitch⟩ := HinzSwitch.switched_formula_thirteen_of_primeSW
    HinzPerronBoxCoordinates.nonprincipalPrimeSW_verified ht hn hr1 ha ha'
  obtain ⟨Y,hY,hSigma⟩ := paper_sigma_one_full_eventual ht hn hr1
  refine ⟨C,max X Y,hC,hX.trans_le (le_max_left _ _),?_⟩
  intro ξ hr hs hSafe x z S δ hx u hu hul huu huN
  have hX' := (le_max_left X Y).trans hx
  have hY' := (le_max_right X Y).trans hx
  have hx₁ := hX.trans_le hX'
  have hU := huu.trans (paperSwitchThreshold_lt_cube hx₁ ha.le).le
  have h₁ := direct_box_weighted_bound ht hn hr1 ξ hr hs hx₁
  dsimp only at h₁
  rw [small_rows_transpose] at h₁
  have h₂ := triple_rows_le_sigma_one ht hn ξ hr hs (z:=z) hx₁
  have h₃ := hSigma ξ hr hs u hY' hu hU
  have h₄ := hSwitch ξ hr hs hSafe hX' u hu hul huu huN
  have hδ : 0≤δ := by dsimp [δ,paperThirdSlack]; positivity
  have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0≤1+2*δ by linarith)
  dsimp [x,z,S,δ] at *
  linarith only [h₁,h₂,h₃,h₅]


end RootTwoDot.HinzWeightedFinalBridge

end

section
namespace RootTwoDot.HinzWeightedFinalBridge
open Filter Asymptotics GoldenTypeI GoldenDirectSieve HinzSwitch HinzDirectEligibleBox
open scoped Topology

theorem direct_exception_power {x : ℝ} (hx : 1≤x) :
    directExceptionBudget x (lemma2PaperZ x) (Real.sqrt x) ≤
      (4*(3+1/Real.log 2)+38)*(1+Real.log x)*x^(19/20:ℝ) := by
  have hx0 := zero_lt_one.trans_le hx
  have hxL : 1≤1+Real.log x := by linarith [Real.log_nonneg hx]
  have hM : 0≤3+1/Real.log 2 := by positivity [Real.log_pos (by norm_num : (1:ℝ)<2)]
  let V := x^(19/20:ℝ)
  have hV : 1≤V := Real.one_le_rpow hx (by norm_num)
  have hS : Real.sqrt x≤V := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hZ : x/lemma2PaperZ x≤V := by
    unfold lemma2PaperZ
    calc
      _ = x^(1:ℝ)/x^(1/10:ℝ) := by rw [Real.rpow_one]
      _ = x^((1:ℝ)-1/10) := (Real.rpow_sub hx0 _ _).symm
      _ ≤ V := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hZS : x/Real.sqrt (lemma2PaperZ x)=V := by
    unfold lemma2PaperZ V
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hx0.le]
    calc
      _ = x^(1:ℝ)/x^((1/10:ℝ)*(1/2)) := by rw [Real.rpow_one]
      _ = x^((1:ℝ)-(1/10)*(1/2)) := (Real.rpow_sub hx0 _ _).symm
      _ = _ := by congr 1; norm_num
  unfold directExceptionBudget
  rw [mul_div_assoc 30 x _,hZS]
  change _ ≤ (4*(3+1/Real.log 2)+38)*(1+Real.log x)*V
  have hBound := mul_le_mul_of_nonneg_left (show Real.sqrt x+1≤2*V by linarith)
    (show 0≤2*(3+1/Real.log 2)*(1+Real.log x) by positivity)
  have hBV := mul_le_mul_of_nonneg_left hxL (show 0≤38*V by positivity)
  nlinarith only [hBound,hBV,hZ,hV,hS]

theorem direct_exception_relative_tiny {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ x : ℝ in atTop, directExceptionBudget x (lemma2PaperZ x) (Real.sqrt x) ≤
      ε*(x/(Real.log x)^2) := by
  let A := 4*(3+1/Real.log 2)+38
  have hA : 0<A := by unfold A; positivity [Real.log_pos (by norm_num : (1:ℝ)<2)]
  have h := HinzDirectErrorsAsymptotic.log_pow_mul_x_rpow_tends_zero 3
    (by norm_num : (19/20:ℝ)<1)
  filter_upwards [(h.const_mul A).eventually (eventually_lt_nhds (by simpa using hε)),
    eventually_gt_atTop (1:ℝ)] with x he hx
  let L := 1+Real.log x
  have hx0 := zero_lt_one.trans hx
  have hl0 := (Real.log_pos hx)
  have hL : 0<L := by unfold L; linarith
  have hp : A*L*x^(19/20:ℝ)≤ε*(x/L^2) := by
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (pow_pos hL 2)).mpr
    have h' : A*(L^3/x*x^(19/20:ℝ))*x≤ε*x :=
      mul_le_mul_of_nonneg_right (show A*(L^3/x*x^(19/20:ℝ))≤ε from he.le) hx0.le
    have hEq : A*(L^3/x*x^(19/20:ℝ))*x=A*L*x^(19/20:ℝ)*L^2 := by field_simp [hx0.ne']
    rwa [hEq] at h'
  refine (direct_exception_power hx.le).trans (hp.trans ?_)
  have hl : (Real.log x)^2≤L^2 := pow_le_pow_left₀ hl0.le (by unfold L; linarith) _
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hx0.le (sq_pos_of_pos hl0) hl) hε.le

end RootTwoDot.HinzWeightedFinalBridge

end

section
namespace RootTwoDot.HinzWeightedFinalBridge
open GoldenTypeI GoldenDirectSieve HinzSwitch HinzVaughan HinzDivisorMoment
  HinzMitsuiUnweightedSector HinzDirectEligibleBox UniqueFactorizationMonoid Filter
open scoped Classical BigOperators Topology
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

theorem final_switch_additive_tiny {C ε : ℝ} (hC : 0≤C) (hε : 0<ε) :
    ∀ᶠ x : ℝ in atTop,
      C*x/(1+Real.log x)^4+x^(1-paperThirdSlack x/4)+
        directExceptionBudget x (lemma2PaperZ x) (Real.sqrt x) ≤ ε*(x/(Real.log x)^2) := by
  let e := ε/3
  have he : 0<e := by positivity
  have h₁ : ∀ᶠ x : ℝ in atTop,C/(Real.log x)^2≤e := by
    have h := Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (max 1 (Real.sqrt (C/e))))
    filter_upwards [h] with x hx
    have hL : 1≤Real.log x := (le_max_left _ _).trans hx
    have hR : Real.sqrt (C/e)≤Real.log x := (le_max_right _ _).trans hx
    have hCe : 0≤C/e := div_nonneg hC he.le
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg (C/e)) hR 2
    rw [Real.sq_sqrt hCe] at hh
    apply (div_le_iff₀ (by positivity : 0<(Real.log x)^2)).mpr
    have hhc := (div_le_iff₀ he).mp hh
    linarith only [hhc]
  have h₂ := HinzDirectErrorsAsymptotic.switch_third_error_tends_zero.eventually
    (eventually_lt_nhds he)
  filter_upwards [h₁,h₂,direct_exception_relative_tiny he,eventually_gt_atTop (1:ℝ)] with x h₁' h₂' h₃' hx
  let L := Real.log x
  let g := x/L^2
  have hx0 := zero_lt_one.trans hx
  have hL : 0<L := Real.log_pos hx
  have hg : 0<g := by unfold g; positivity
  have hLpow : L^4≤(1+L)^4 := pow_le_pow_left₀ hL.le (by linarith) _
  have h₁'' : C*x/(1+L)^4≤e*g := by
    calc
      _ ≤ C*x/L^4 := div_le_div_of_nonneg_left (mul_nonneg hC hx0.le) (by positivity) hLpow
      _ = (C/L^2)*g := by unfold g; field_simp [hL.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right h₁' hg.le
  have h₂'' : x^(1-paperThirdSlack x/4)≤e*g := by
    have hh : (L^2/x)*x^(1-paperThirdSlack x/4)≤e := h₂'.le
    calc
      _ = g*((L^2/x)*x^(1-paperThirdSlack x/4)) := by unfold g; field_simp [hx0.ne',hL.ne']
      _ ≤ g*e := mul_le_mul_of_nonneg_left hh hg.le
      _ = _ := mul_comm _ _
  change _≤ε*g
  have heq : ε*g=e*g+e*g+e*g := by unfold e; ring
  rw [heq]
  exact add_le_add (add_le_add h₁'' h₂'') h₃'

theorem singularFactor_uniform_lower (ξ : GZ) :
    neutralEulerConstant⁻¹≤paperSwitchSingularFactor ξ := by
  have hB : 0<badEulerProduct ξ := (Real.exp_pos _).trans_le (badEulerProduct_lower ξ)
  have hB' : badEulerProduct ξ≤1 := by
    unfold badEulerProduct
    apply Finset.prod_le_one₀
    · intro p hp
      have hP : Prime p := prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
      exact (badEulerFactor_pos hP).le
    · intro p hp
      have hP : Prime p := prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
      exact badEulerFactor_le_one hP
  unfold paperSwitchSingularFactor
  apply inv_anti₀ (mul_pos neutralEulerConstant_pos hB)
  exact mul_le_of_le_one_right neutralEulerConstant_pos.le hB'

theorem slack_le_one_two_hundredth :
    ∀ᶠ x : ℝ in atTop,paperThirdSlack x≤1/200 := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (40000:ℝ))] with x hx
  have h : (200:ℝ)≤Real.sqrt (Real.log x) := Real.le_sqrt_of_sq_le (by norm_num; exact hx)
  unfold paperThirdSlack
  rw [one_div]
  exact (inv_le_inv₀ (by linarith : 0<Real.sqrt (Real.log x)) (by norm_num : (0:ℝ)<200)).mpr h

noncomputable def finalScale (r s : ℝ) (ξ : GZ) (x : ℝ) : ℝ :=
  (paperSwitchSingularFactor ξ/(idealDensity r s*Real.log (r^2)))*(x/(Real.log x)^2)

theorem finalScale_pos {r s x : ℝ} (hn : r*s= -1) (hr : 1<r)
    (ξ : GZ) (hx : 1<x) : 0<finalScale r s ξ x := by
  have hP : 0<Real.log (r^2) := Real.log_pos (by nlinarith)
  have hd := switch_idealDensity_pos hn hr
  unfold finalScale
  exact mul_pos (div_pos (paperSwitchSingularFactor_pos ξ) (mul_pos hd hP))
    (div_pos (zero_lt_one.trans hx) (sq_pos_of_pos (Real.log_pos hx)))

theorem final_penalty_eventual {r s C ε : ℝ} (hn : r*s= -1) (hr : 1<r) (hC : 0≤C) (hε : 0<ε) :
    ∀ᶠ x : ℝ in atTop, ∀ ξ : GZ,
      ((1+2*paperThirdSlack x)*(switchPrincipalCap r s ξ x+C*x/(1+Real.log x)^4)+
        2*x^(1-paperThirdSlack x/4))/2+directExceptionBudget x (lemma2PaperZ x) (Real.sqrt x) ≤
        (1+ε)*finalScale r s ξ x := by
  let K := neutralEulerConstant⁻¹/(idealDensity r s*Real.log (r^2))
  have hP : 0<Real.log (r^2) := Real.log_pos (by nlinarith)
  have hd := switch_idealDensity_pos hn hr
  have hK : 0<K := div_pos (inv_pos.mpr neutralEulerConstant_pos) (mul_pos hd hP)
  filter_upwards [slack_le_one_two_hundredth,final_switch_additive_tiny (C:=C) hC (mul_pos hε hK),
    eventually_gt_atTop (1:ℝ)] with x hδ hTiny hx ξ
  let g := x/(Real.log x)^2
  let T := finalScale r s ξ x
  have hg : 0<g := div_pos (zero_lt_one.trans hx) (sq_pos_of_pos (Real.log_pos hx))
  have hT := finalScale_pos hn hr ξ hx
  have hTk : K*g≤T := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (singularFactor_uniform_lower ξ) (mul_pos hd hP).le) hg.le
  have hTiny' := hTiny.trans (show (ε*K)*g≤ε*T by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hTk hε.le)
  have hC' : 0≤C*x/(1+Real.log x)^4 := by positivity [Real.log_pos hx]
  have hCap : switchPrincipalCap r s ξ x=(1972/1000:ℝ)*T := by unfold T finalScale switchPrincipalCap; ring
  have hm := mul_le_mul_of_nonneg_right hδ hT.le
  have h₁ : (1+2*paperThirdSlack x)*(1972/1000:ℝ)*T/2≤T := by nlinarith only [hm,hT]
  have h₂ : (1+2*paperThirdSlack x)*(C*x/(1+Real.log x)^4)/2≤C*x/(1+Real.log x)^4 := by
    have h := mul_le_mul_of_nonneg_right hδ hC'
    nlinarith only [h,hC']
  rw [hCap]
  change _≤(1+ε)*T
  linarith only [h₁,h₂,hTiny']

end RootTwoDot.HinzWeightedFinalBridge

end

section
namespace RootTwoDot.HinzWeightedFinalBridge
open GoldenTypeI GoldenDirectSieve HinzSwitch HinzDirectEligibleBox
  HinzVaughan HinzDivisorMoment Filter
open scoped Classical BigOperators Topology



def DirectWeightedLower {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) : Prop :=
  ∃ ε X : ℝ, 0<ε ∧ 1<X ∧ ∀ (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (_hSafe : Safe ξ),
    let x := σ r ξ*σ s ξ
    let S := directComplementSifted ht hn ξ hr hs (lemma2PaperZ x)
    X≤x → (1+ε)*finalScale r s ξ x ≤
      (S.card:ℝ) - (∑ p∈lemma2PaperPrimes ξ x,(((S.filter (fun β=>p∣prin β)).card):ℝ))/2

theorem directGood_eventually_of_lower {r s : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (hr1 : 1<r) (hl : DirectWeightedLower ht hn) :
    ∃ X : ℝ, 1<X ∧ ∀ (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (_hSafe : Safe ξ), X≤σ r ξ*σ s ξ →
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
  intro ξ hr hs hSafe hx
  let x := σ r ξ*σ s ξ
  have hx₀ : X₀≤x := (le_max_left _ _).trans hx
  have hx₁ : X₁≤x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx₂ : X₂≤x := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  have hx₃ : X₃≤x := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  have hx1 : 1<x := hX₀.trans_le hx₀
  obtain ⟨u,hu,hun,huu,huI,_,_,_⟩ := exists_paperSwitchThreshold hx1 ha.le (hScale x hx₃)
  have hD := hFinal ξ hr hs hSafe hx₁ u hu hun huu huI
  have hL := hLower ξ hr hs hSafe hx₀
  have hP := hPenalty x hx₂ ξ
  have hF := mul_pos (show 0<ε/2 by positivity) (finalScale_pos hn hr1 ξ hx1)
  have hg : 0<((directGoodComplement ht hn ξ hr hs).card:ℝ) := by
    linarith only [hD,hL,hP,hF]
  exact Finset.card_pos.mp (by exact_mod_cast hg)

theorem analyticRepresentation_of_direct_lower {r s : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (hr1 : 1<r) (hl : DirectWeightedLower ht hn) : HinzBridge.AnalyticRepresentation := by
  obtain ⟨X,hX,hGood⟩ := directGood_eventually_of_lower ht hn hr1 hl
  refine ⟨⌈X⌉₊,?_⟩
  intro ξ hξ hN hπ
  obtain ⟨hr,hs⟩ : 0<σ r ξ ∧ 0<σ s ξ := (HinzBridge.tp_iff_roots r s ht hn ξ).mp hξ
  have hx : X≤σ r ξ*σ s ξ := by
    rw [←σ_norm ht hn]
    exact (Nat.le_ceil X).trans (by exact_mod_cast hN)
  exact good_box_gives_representation ht hn ξ hr hs (hGood ξ hr hs (safe_of_dvd hπ) hx)

end RootTwoDot.HinzWeightedFinalBridge

end

section
namespace RootTwoDot.HinzWeightedFinalBridge
open GoldenTypeI GoldenDirectSieve HinzSwitch HinzDirectEligibleBox
  HinzVaughan HinzDivisorMoment Filter
open HinzMitsuiAngle
open scoped Classical BigOperators Topology



def BalancedDirectWeightedLower {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) : Prop :=
  ∃ ε X : ℝ, 0<ε ∧ 1<X ∧ ∀ (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (_hSafe : Safe ξ),
    let x := σ r ξ*σ s ξ
    let S := directComplementSifted ht hn ξ hr hs (lemma2PaperZ x)
    X≤x → σ r ξ+σ s ξ≤4*Real.sqrt x → (1+ε)*finalScale r s ξ x ≤
      (S.card:ℝ) - (∑ p∈lemma2PaperPrimes ξ x,(((S.filter (fun β=>p∣prin β)).card):ℝ))/2

theorem balanced_directGood_eventually_of_lower {r s : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (hr1 : 1<r) (hl : BalancedDirectWeightedLower ht hn) :
    ∃ X : ℝ, 1<X ∧ ∀ (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (_hSafe : Safe ξ), X≤σ r ξ*σ s ξ → σ r ξ+σ s ξ≤4*Real.sqrt (σ r ξ*σ s ξ) →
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
  intro ξ hr hs hSafe hx hbal
  let x := σ r ξ*σ s ξ
  have hx₀ : X₀≤x := (le_max_left _ _).trans hx
  have hx₁ : X₁≤x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx₂ : X₂≤x := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  have hx₃ : X₃≤x := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  have hx1 : 1<x := hX₀.trans_le hx₀
  obtain ⟨u,hu,hun,huu,huI,_,_,_⟩ := exists_paperSwitchThreshold hx1 ha.le (hScale x hx₃)
  have hD := hFinal ξ hr hs hSafe hx₁ u hu hun huu huI
  have hL := hLower ξ hr hs hSafe hx₀ hbal
  have hP := hPenalty x hx₂ ξ
  have hF := mul_pos (show 0<ε/2 by positivity) (finalScale_pos hn hr1 ξ hx1)
  have hg : 0<((directGoodComplement ht hn ξ hr hs).card:ℝ) := by
    linarith only [hD,hL,hP,hF]
  exact Finset.card_pos.mp (by exact_mod_cast hg)

theorem analyticRepresentation_of_balanced_direct_lower {r s : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (hr1 : 1<r) (hl : BalancedDirectWeightedLower ht hn) : HinzBridge.AnalyticRepresentation := by
  obtain ⟨X,hX,hGood⟩ := balanced_directGood_eventually_of_lower ht hn hr1 hl
  refine ⟨⌈X⌉₊,?_⟩
  intro ξ hξ hN hπ
  obtain ⟨hr,hs⟩ : 0<σ r ξ ∧ 0<σ s ξ := (HinzBridge.tp_iff_roots r s ht hn ξ).mp hξ
  have hξ0 : ξ≠0 := by intro h; rw [h] at hr; simp [σ] at hr
  obtain ⟨ζ,hζ,hζr,hζs,_,_,hζsum⟩ :=
    balanced_ideal_generator ht hn hr1 (prin ξ) (prin_ne hξ0)
  have hζN : σ r ζ*σ s ζ=σ r ξ*σ s ξ := by
    rw [←norm_prin ht hn hζr.le hζs.le,←norm_prin ht hn hr.le hs.le]
    exact congrArg normI hζ
  have hBal : σ r ζ+σ s ζ≤4*Real.sqrt (σ r ζ*σ s ζ) := by
    rw [←norm_prin ht hn hζr.le hζs.le,show prin ζ=prin ξ from hζ]
    exact hζsum.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
  have hx : X≤σ r ζ*σ s ζ := by
    rw [hζN,←σ_norm ht hn]
    exact (Nat.le_ceil X).trans (by exact_mod_cast hN)
  obtain ⟨p,q,hp,hq,hpi,hqi,hpq⟩ :=
    good_box_gives_representation ht hn ζ hζr hζs (hGood ζ hζr hζs ((safe_of_dvd hπ).congr hζ) hx hBal)
  obtain ⟨j,hj,_⟩ := positive_generators_related ht hn hr1 ⟨hζr,hζs⟩ ⟨hr,hs⟩ hζ
  let u : GZ := ↑(periodUnit^j)
  have hU : IsUnit u := (periodUnit^j).isUnit
  have hUp := period_power_pos ht hn (r:=r) (s:=s) j
  have ht_mul (z : GZ) (hz : positiveTraceNorm z) : positiveTraceNorm (z*u) :=
    (HinzBridge.tp_iff_roots r s ht hn (z*u)).mpr
      (mul_pos_both ht hn ((HinzBridge.tp_iff_roots r s ht hn z).mp hz) hUp)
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

end RootTwoDot.HinzWeightedFinalBridge

end
