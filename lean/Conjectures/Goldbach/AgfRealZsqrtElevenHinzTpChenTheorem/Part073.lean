import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part071
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Transfer

-- Adapted from AntZsqrt3HinzTotallyPositiveChenV2/Part073.lean (hengbote, 3b82b896a, Apache-2.0).
-- The discriminant-44 version uses new arithmetic and compatible estimates.

section
namespace Zsqrt3Chen.HinzWeightedFinalBridge
open HinzDirectSwitchLink HinzDirectEligibleBox HinzDirectChenExactWeight
open HinzDirectIdealWeight HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open GoldenTypeI GoldenDirectSieve HinzSwitch UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

theorem direct_count_from_switched_bound {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr1 : 3<r)
    {a : ℝ} (ha : 0< a) (ha' : a≤1/2000) :
    ∃ C X : ℝ, 0< C ∧ 1< X ∧ ∀ (ξ : GZ) (hParity : (⟨0,1⟩ : GZ) ∣ ξ) (hr : 0<σ r ξ) (hs : 0<σ s ξ),
      let x := σ r ξ*σ s ξ
      let z := lemma2PaperZ x
      let S := directComplementSifted ht hn ξ hr hs z
      let δ := paperThirdSlack x
      X≤ x → ∀ u : ℝ, 1≤ u → paperSwitchThreshold x a-1< u →
        u≤ paperSwitchThreshold x a → (∀ I : Id,normI I≠u) →
      (S.card:ℝ) - (∑ p∈lemma2PaperPrimes ξ x,(((S.filter (fun β=> p∣prin β)).card):ℝ))/2
      - ((1+2*δ)*(switchPrincipalCap r s ξ x + C*x/(1+Real.log x)^4)+2*x^(1-δ/4))/2
      - directExceptionBudget x z (Real.sqrt x) ≤ (directGoodComplement ht hn ξ hr hs).card := by
  obtain ⟨C,X,hC,hX,hSwitch⟩ := HinzSwitch.switched_formula_thirteen_of_primeSW
    ht hn hr1 ha ha'
  obtain ⟨Y,hY,hSigma⟩ := paper_sigma_one_full_eventual ht hn hr1
  refine ⟨C,max X Y,hC,hX.trans_le (le_max_left _ _),?_⟩
  intro ξ hParity hr hs x z S δ hx u hu hul huu huN
  have hX' := (le_max_left X Y).trans hx
  have hY' := (le_max_right X Y).trans hx
  have hx₁ := hX.trans_le hX'
  have hU := huu.trans (paperSwitchThreshold_lt_cube hx₁ ha.le).le
  have h₁ := direct_box_weighted_bound ht hn hr1 ξ hr hs hx₁
  dsimp only at h₁
  rw [small_rows_transpose] at h₁
  have h₂ := triple_rows_le_sigma_one ht hn ξ hr hs (z:=z) hx₁
  have h₃ := hSigma ξ hr hs u hY' hu hU
  have h₄ := hSwitch ξ hParity hr hs hX' u hu hul huu huN
  have hδ : 0≤δ := by dsimp [δ,paperThirdSlack]; positivity
  have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0≤1+2*δ by linarith)
  dsimp [x,z,S,δ] at *
  linarith only [h₁,h₂,h₃,h₅]

end Zsqrt3Chen.HinzWeightedFinalBridge

end

section
namespace Zsqrt3Chen.HinzWeightedFinalBridge
open Filter Asymptotics GoldenTypeI GoldenDirectSieve HinzSwitch HinzDirectEligibleBox
open scoped Topology

theorem direct_exception_power {x : ℝ} (hx : 1≤ x) :
    directExceptionBudget x (lemma2PaperZ x) (Real.sqrt x) ≤
      (4*(3+1/Real.log 2)+38)*(1+Real.log x)*x^(19/20:ℝ) := by
  have hx0 := zero_lt_one.trans_le hx
  have hxL : 1≤1+Real.log x := by linarith [Real.log_nonneg hx]
  have hM : 0≤3+1/Real.log 2 := by positivity [Real.log_pos (by norm_num : (1:ℝ)<2)]
  let V := x^(19/20:ℝ)
  have hV : 1≤ V := Real.one_le_rpow hx (by norm_num)
  have hS : Real.sqrt x≤ V := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hZ : x/lemma2PaperZ x≤ V := by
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
  have hA : 0< A := by unfold A; positivity [Real.log_pos (by norm_num : (1:ℝ)<2)]
  have h := HinzDirectErrorsAsymptotic.log_pow_mul_x_rpow_tends_zero 3
    (by norm_num : (19/20:ℝ)<1)
  filter_upwards [(h.const_mul A).eventually (eventually_lt_nhds (by simpa using hε)),
    eventually_gt_atTop (1:ℝ)] with x he hx
  let L := 1+Real.log x
  have hx0 := zero_lt_one.trans hx
  have hl0 := (Real.log_pos hx)
  have hL : 0< L := by unfold L; linarith
  have hp : A*L*x^(19/20:ℝ)≤ε*(x/L^2) := by
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (pow_pos hL 2)).mpr
    have h' : A*(L^3/x*x^(19/20:ℝ))*x≤ε*x :=
      mul_le_mul_of_nonneg_right (show A*(L^3/x*x^(19/20:ℝ))≤ε from he.le) hx0.le
    have hEq : A*(L^3/x*x^(19/20:ℝ))*x=A*L*x^(19/20:ℝ)*L^2 := by field_simp [hx0.ne'] <;> ring
    rwa [hEq] at h'
  refine (direct_exception_power hx.le).trans (hp.trans ?_)
  have hl : (Real.log x)^2≤ L^2 := pow_le_pow_left₀ hl0.le (by unfold L; linarith) _
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hx0.le (sq_pos_of_pos hl0) hl) hε.le

end Zsqrt3Chen.HinzWeightedFinalBridge

end

section
namespace Zsqrt3Chen.HinzWeightedFinalBridge
open GoldenTypeI GoldenDirectSieve HinzSwitch HinzVaughan HinzDivisorMoment
  HinzMitsuiUnweightedSector HinzDirectEligibleBox UniqueFactorizationMonoid Filter
open scoped Classical BigOperators Topology
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

theorem final_switch_additive_tiny {C ε : ℝ} (hC : 0≤ C) (hε : 0<ε) :
    ∀ᶠ x : ℝ in atTop,
      C*x/(1+Real.log x)^4+x^(1-paperThirdSlack x/4)+
        directExceptionBudget x (lemma2PaperZ x) (Real.sqrt x) ≤ ε*(x/(Real.log x)^2) := by
  let e := ε/3
  have he : 0< e := by positivity
  have h₁ : ∀ᶠ x : ℝ in atTop,C/(Real.log x)^2≤ e := by
    have h := Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (max 1 (Real.sqrt (C/e))))
    filter_upwards [h] with x hx
    have hL : 1≤ Real.log x := (le_max_left _ _).trans hx
    have hR : Real.sqrt (C/e)≤ Real.log x := (le_max_right _ _).trans hx
    have hCe : 0≤ C/e := div_nonneg hC he.le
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
  have hL : 0< L := Real.log_pos hx
  have hg : 0< g := by unfold g; positivity
  have hLpow : L^4≤(1+L)^4 := pow_le_pow_left₀ hL.le (by linarith) _
  have h₁'' : C*x/(1+L)^4≤ e*g := by
    calc
      _ ≤ C*x/L^4 := div_le_div_of_nonneg_left (mul_nonneg hC hx0.le) (by positivity) hLpow
      _ = (C/L^2)*g := by unfold g; field_simp [hL.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₁' hg.le
  have h₂'' : x^(1-paperThirdSlack x/4)≤ e*g := by
    have hh : (L^2/x)*x^(1-paperThirdSlack x/4)≤ e := h₂'.le
    calc
      _ = g*((L^2/x)*x^(1-paperThirdSlack x/4)) := by unfold g; field_simp [hx0.ne',hL.ne']
      _ ≤ g*e := mul_le_mul_of_nonneg_left hh hg.le
      _ = _ := mul_comm _ _
  change _≤ε*g
  have heq : ε*g=e*g+e*g+e*g := by unfold e; ring
  rw [heq]
  exact add_le_add (add_le_add h₁'' h₂'') h₃'

theorem singularFactor_uniform_lower (ξ : GZ) :
    neutralEulerConstant⁻¹≤ paperSwitchSingularFactor ξ := by
  have hB : 0< badEulerProduct ξ := (Real.exp_pos _).trans_le (badEulerProduct_lower ξ)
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
  have h : (200:ℝ)≤ Real.sqrt (Real.log x) := Real.le_sqrt_of_sq_le (by norm_num; exact hx)
  unfold paperThirdSlack
  rw [one_div]
  exact (inv_le_inv₀ (by linarith : 0< Real.sqrt (Real.log x)) (by norm_num : (0:ℝ)<200)).mpr h

noncomputable def finalScale (r s : ℝ) (ξ : GZ) (x : ℝ) : ℝ :=
  (paperSwitchSingularFactor ξ/(idealDensity r s*Real.log ((1+3*r)^2)))*(x/(Real.log x)^2)

theorem finalScale_pos {r s x : ℝ} (hn : r*s= -2) (hr : 3<r)
    (ξ : GZ) (hx : 1< x) : 0< finalScale r s ξ x := by
  have hP : 0< Real.log ((1+3*r)^2) := Real.log_pos (by nlinarith)
  have hd := switch_idealDensity_pos hn hr
  unfold finalScale
  exact mul_pos (div_pos (paperSwitchSingularFactor_pos ξ) (mul_pos hd hP))
    (div_pos (zero_lt_one.trans hx) (sq_pos_of_pos (Real.log_pos hx)))

theorem final_penalty_eventual {r s C ε : ℝ} (hn : r*s= -2) (hr : 3<r) (hC : 0≤ C) (hε : 0<ε) :
    ∀ᶠ x : ℝ in atTop, ∀ ξ : GZ,
      ((1+2*paperThirdSlack x)*(switchPrincipalCap r s ξ x+C*x/(1+Real.log x)^4)+
        2*x^(1-paperThirdSlack x/4))/2+directExceptionBudget x (lemma2PaperZ x) (Real.sqrt x) ≤
        (1+ε)*finalScale r s ξ x := by
  let K := neutralEulerConstant⁻¹/(idealDensity r s*Real.log ((1+3*r)^2))
  have hP : 0< Real.log ((1+3*r)^2) := Real.log_pos (by nlinarith)
  have hd := switch_idealDensity_pos hn hr
  have hK : 0< K := div_pos (inv_pos.mpr neutralEulerConstant_pos) (mul_pos hd hP)
  filter_upwards [slack_le_one_two_hundredth,final_switch_additive_tiny (C:=C) hC (mul_pos hε hK),
    eventually_gt_atTop (1:ℝ)] with x hδ hTiny hx ξ
  let g := x/(Real.log x)^2
  let T := finalScale r s ξ x
  have hg : 0< g := div_pos (zero_lt_one.trans hx) (sq_pos_of_pos (Real.log_pos hx))
  have hT := finalScale_pos hn hr ξ hx
  have hTk : K*g≤ T := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (singularFactor_uniform_lower ξ) (mul_pos hd hP).le) hg.le
  have hTiny' := hTiny.trans (show (ε*K)*g≤ε*T by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hTk hε.le)
  have hC' : 0≤ C*x/(1+Real.log x)^4 := by positivity [Real.log_pos hx]
  have hCap : switchPrincipalCap r s ξ x=(1972/1000:ℝ)*T := by unfold T finalScale switchPrincipalCap; ring
  have hm := mul_le_mul_of_nonneg_right hδ hT.le
  have h₁ : (1+2*paperThirdSlack x)*(1972/1000:ℝ)*T/2≤ T := by nlinarith only [hm,hT]
  have h₂ : (1+2*paperThirdSlack x)*(C*x/(1+Real.log x)^4)/2≤ C*x/(1+Real.log x)^4 := by
    have h := mul_le_mul_of_nonneg_right hδ hC'
    nlinarith only [h,hC']
  rw [hCap]
  change _≤(1+ε)*T
  linarith only [h₁,h₂,hTiny']

end Zsqrt3Chen.HinzWeightedFinalBridge

end

section
namespace Zsqrt3Chen.HinzWeightedFinalBridge
open GoldenTypeI GoldenDirectSieve HinzSwitch HinzDirectEligibleBox
  HinzVaughan HinzDivisorMoment Filter
open scoped Classical BigOperators Topology

def DirectWeightedLower {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) : Prop :=
  ∃ ε X : ℝ, 0<ε ∧ 1< X ∧ ∀ (ξ : GZ) (hParity : (⟨0,1⟩ : GZ) ∣ ξ) (hr : 0<σ r ξ) (hs : 0<σ s ξ),
    let x := σ r ξ*σ s ξ
    let S := directComplementSifted ht hn ξ hr hs (lemma2PaperZ x)
    X≤ x → (1+ε)*finalScale r s ξ x ≤
      (S.card:ℝ) - (∑ p∈lemma2PaperPrimes ξ x,(((S.filter (fun β=> p∣prin β)).card):ℝ))/2

theorem directGood_eventually_of_lower {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (hr1 : 3<r) (hl : DirectWeightedLower ht hn) :
    ∃ X : ℝ, 1< X ∧ ∀ (ξ : GZ) (hParity : (⟨0,1⟩ : GZ) ∣ ξ) (hr : 0<σ r ξ) (hs : 0<σ s ξ), X≤σ r ξ*σ s ξ →
      (directGoodComplement ht hn ξ hr hs).Nonempty := by
  obtain ⟨ε,X₀,hε,hX₀,hLower⟩ := hl
  let a : ℝ := 1/2000
  have ha : 0< a := by norm_num [a]
  have ha' : a≤1/2000 := le_rfl
  obtain ⟨C,X₁,hC,hX₁,hFinal⟩ := direct_count_from_switched_bound ht hn hr1 ha ha'
  obtain ⟨X₂,hPenalty⟩ := eventually_atTop.1
    (final_penalty_eventual (C:=C) (ε:=ε/2) hn hr1 hC.le (by positivity))
  have hA : 0<1/4-a/2 := by norm_num [a]
  obtain ⟨X₃,hScale⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop hA).eventually (eventually_ge_atTop (3/2:ℝ)))
  let X := max X₀ (max X₁ (max X₂ X₃))
  refine ⟨X,hX₀.trans_le (le_max_left _ _),?_⟩
  intro ξ hParity hr hs hx
  let x := σ r ξ*σ s ξ
  have hx₀ : X₀≤ x := (le_max_left _ _).trans hx
  have hx₁ : X₁≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx₂ : X₂≤ x := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  have hx₃ : X₃≤ x := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  have hx1 : 1< x := hX₀.trans_le hx₀
  obtain ⟨u,hu,hun,huu,huI,_,_,_⟩ := exists_paperSwitchThreshold hx1 ha.le (hScale x hx₃)
  have hD := hFinal ξ hParity hr hs hx₁ u hu hun huu huI
  have hL := hLower ξ hParity hr hs hx₀
  have hP := hPenalty x hx₂ ξ
  have hF := mul_pos (show 0<ε/2 by positivity) (finalScale_pos hn hr1 ξ hx1)
  have hg : 0<((directGoodComplement ht hn ξ hr hs).card:ℝ) := by
    linarith only [hD,hL,hP,hF]
  exact Finset.card_pos.mp (by exact_mod_cast hg)

theorem analyticRepresentation_of_direct_lower {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (hr1 : 3<r) (hl : DirectWeightedLower ht hn) : HinzBridge.AnalyticRepresentation := by
  obtain ⟨X,hX,hGood⟩ := directGood_eventually_of_lower ht hn hr1 hl
  refine ⟨⌈X⌉₊,?_⟩
  intro ξ hξ hN hParity
  change 0<2*ξ.re+6 * ξ.im ∧ 0< QuadraticAlgebra.norm ξ at hξ
  have htrace : σ r ξ+σ s ξ=((2*ξ.re+6 * ξ.im:ℤ):ℝ) := by
    push_cast
    unfold σ
    linear_combination (ξ.im:ℝ)*ht
  have hnorm : σ r ξ*σ s ξ=((QuadraticAlgebra.norm ξ:ℤ):ℝ) :=
    (σ_norm ht hn ξ).symm
  have ht0 : 0<σ r ξ+σ s ξ := by rw [htrace]; exact_mod_cast hξ.1
  have hn0 : 0<σ r ξ*σ s ξ := by rw [hnorm]; exact_mod_cast hξ.2
  obtain ⟨hr,hs⟩ := HinzBridge.positive_trace_norm_iff.mp ⟨ht0,hn0⟩
  have hx : X≤σ r ξ*σ s ξ := by
    rw [hnorm]
    exact (Nat.le_ceil X).trans (by exact_mod_cast hN)
  exact good_box_gives_representation ht hn ξ hr hs (hGood ξ hParity hr hs hx)

end Zsqrt3Chen.HinzWeightedFinalBridge

end

section
namespace Zsqrt3Chen.HinzWeightedFinalBridge
open GoldenTypeI GoldenDirectSieve HinzSwitch HinzDirectEligibleBox
  HinzVaughan HinzDivisorMoment Filter
open scoped Classical BigOperators Topology

def BalancedDirectWeightedLower {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) : Prop :=
  ∃ ε X : ℝ, 0<ε ∧ 1< X ∧ ∀ (ξ : GZ) (hParity : (⟨0,1⟩ : GZ) ∣ ξ) (hr : 0<σ r ξ) (hs : 0<σ s ξ),
    let x := σ r ξ*σ s ξ
    let S := directComplementSifted ht hn ξ hr hs (lemma2PaperZ x)
    X≤ x → σ r ξ+σ s ξ≤5*Real.sqrt x → (1+ε)*finalScale r s ξ x ≤
      (S.card:ℝ) - (∑ p∈lemma2PaperPrimes ξ x,(((S.filter (fun β=> p∣prin β)).card):ℝ))/2

theorem balanced_directGood_eventually_of_lower {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (hr1 : 3<r) (hl : BalancedDirectWeightedLower ht hn) :
    ∃ X : ℝ, 1< X ∧ ∀ (ξ : GZ) (hParity : (⟨0,1⟩ : GZ) ∣ ξ) (hr : 0<σ r ξ) (hs : 0<σ s ξ), X≤σ r ξ*σ s ξ → σ r ξ+σ s ξ≤5*Real.sqrt (σ r ξ*σ s ξ) →
      (directGoodComplement ht hn ξ hr hs).Nonempty := by
  obtain ⟨ε,X₀,hε,hX₀,hLower⟩ := hl
  let a : ℝ := 1/2000
  have ha : 0< a := by norm_num [a]
  have ha' : a≤1/2000 := le_rfl
  obtain ⟨C,X₁,hC,hX₁,hFinal⟩ := direct_count_from_switched_bound ht hn hr1 ha ha'
  obtain ⟨X₂,hPenalty⟩ := eventually_atTop.1
    (final_penalty_eventual (C:=C) (ε:=ε/2) hn hr1 hC.le (by positivity))
  have hA : 0<1/4-a/2 := by norm_num [a]
  obtain ⟨X₃,hScale⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop hA).eventually (eventually_ge_atTop (3/2:ℝ)))
  let X := max X₀ (max X₁ (max X₂ X₃))
  refine ⟨X,hX₀.trans_le (le_max_left _ _),?_⟩
  intro ξ hParity hr hs hx hbal
  let x := σ r ξ*σ s ξ
  have hx₀ : X₀≤ x := (le_max_left _ _).trans hx
  have hx₁ : X₁≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx₂ : X₂≤ x := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  have hx₃ : X₃≤ x := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  have hx1 : 1< x := hX₀.trans_le hx₀
  obtain ⟨u,hu,hun,huu,huI,_,_,_⟩ := exists_paperSwitchThreshold hx1 ha.le (hScale x hx₃)
  have hD := hFinal ξ hParity hr hs hx₁ u hu hun huu huI
  have hL := hLower ξ hParity hr hs hx₀ hbal
  have hP := hPenalty x hx₂ ξ
  have hF := mul_pos (show 0<ε/2 by positivity) (finalScale_pos hn hr1 ξ hx1)
  have hg : 0<((directGoodComplement ht hn ξ hr hs).card:ℝ) := by
    linarith only [hD,hL,hP,hF]
  exact Finset.card_pos.mp (by exact_mod_cast hg)

theorem analyticRepresentation_of_balanced_direct_lower {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (hr1 : 3<r) (hl : BalancedDirectWeightedLower ht hn) : HinzBridge.AnalyticRepresentation := by
  obtain ⟨X,hX,hGood⟩ := balanced_directGood_eventually_of_lower ht hn hr1 hl
  refine ⟨⌈X⌉₊,?_⟩
  intro ξ hξ hN hParity
  change 0<2*ξ.re+6 * ξ.im ∧ 0< QuadraticAlgebra.norm ξ at hξ
  have htrace : σ r ξ+σ s ξ=((2*ξ.re+6 * ξ.im:ℤ):ℝ) := by
    push_cast
    unfold σ
    linear_combination (ξ.im:ℝ)*ht
  have hnorm : σ r ξ*σ s ξ=((QuadraticAlgebra.norm ξ:ℤ):ℝ) := (σ_norm ht hn ξ).symm
  have ht0 : 0<σ r ξ+σ s ξ := by rw [htrace]; exact_mod_cast hξ.1
  have hn0 : 0<σ r ξ*σ s ξ := by rw [hnorm]; exact_mod_cast hξ.2
  obtain ⟨hr,hs⟩ := HinzBridge.positive_trace_norm_iff.mp ⟨ht0,hn0⟩
  have hξ0 : ξ≠0 := by intro h; rw [h] at hr; simp [σ] at hr
  letI : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
  obtain ⟨ζ,hζ,hζr,_,_,hζS⟩ := balanced_generator ht hn hr1 (prin ξ) (prin_ne hξ0)
  have hAss : Associated ζ ξ := Ideal.span_singleton_eq_span_singleton.mp hζ
  have hζN : σ r ζ*σ s ζ=σ r ξ*σ s ξ := by
    have h := ZS3Mitsui.norm_eq_of_associated (Associated.map toOrder.symm hAss)
    rw [norm_fromOrder,norm_fromOrder] at h
    rw [←σ_norm ht hn,←σ_norm ht hn,h]
  have hζs : 0<σ s ζ := pos_of_mul_pos_right (by rwa [hζN]) hζr.le
  rw [abs_of_pos hζs] at hζS
  have hBal : σ r ζ+σ s ζ≤5*Real.sqrt (σ r ζ*σ s ζ) := by
    rw [←norm_prin ht hn hζr.le hζs.le,show prin ζ=prin ξ from hζ]
    linarith only [hζS,Real.sqrt_nonneg (normI (prin ξ))]
  have hx : X≤σ r ζ*σ s ζ := by
    rw [hζN,hnorm]
    exact (Nat.le_ceil X).trans (by exact_mod_cast hN)
  have hζParity : (⟨0,1⟩ : GZ) ∣ ζ := by
    have hd : ζ ∈ prin ξ := by rw [←hζ]; exact Ideal.mem_span_singleton_self _
    exact hParity.trans (Ideal.mem_span_singleton.mp hd)
  obtain ⟨p,q,hp,hq,hpi,hqi,hpq⟩ :=
    good_box_gives_representation ht hn ζ hζr hζs (hGood ζ hζParity hζr hζs hx hBal)
  obtain ⟨w,hw⟩ := hAss
  let u : GZ := ↑w
  have hU : IsUnit u := w.isUnit
  have hEqU : ζ*u=ξ := hw
  have hrr : r*r=2+6*r := by linear_combination r*ht-hn
  have hss : s*s=2+6*s := by linear_combination s*ht-hn
  have hUr : 0<σ r u := pos_of_mul_pos_right (by rwa [←σ_mul hrr,hEqU]) hζr.le
  have hUs : 0<σ s u := pos_of_mul_pos_right (by rwa [←σ_mul hss,hEqU]) hζs.le
  have ht_mul (z : GZ) (hz : positiveTraceNorm z) : positiveTraceNorm (z*u) := by
    have hztr : σ r z+σ s z=((2*z.re+6 * z.im:ℤ):ℝ) := by
      push_cast
      unfold σ
      linear_combination (z.im:ℝ)*ht
    have hzn : σ r z*σ s z=((QuadraticAlgebra.norm z:ℤ):ℝ) := (σ_norm ht hn z).symm
    have htr : 0<σ r z+σ s z := by rw [hztr]; exact_mod_cast hz.1
    have hnr : 0<σ r z*σ s z := by rw [hzn]; exact_mod_cast hz.2
    obtain ⟨hzr,hzs⟩ := HinzBridge.positive_trace_norm_iff.mp ⟨htr,hnr⟩
    have hpz : 0<σ r (z*u) ∧ 0<σ s (z*u) := by
      rw [σ_mul hrr, σ_mul hss]
      exact ⟨mul_pos hzr hUr,mul_pos hzs hUs⟩
    have hpT := HinzBridge.positive_trace_norm_iff.mpr hpz
    have hpTr : σ r (z*u)+σ s (z*u)=((2*(z*u).re+6 *(z*u).im:ℤ):ℝ) := by
      push_cast
      unfold σ
      linear_combination ((z*u).im:ℝ)*ht
    have hpN : σ r (z*u)*σ s (z*u)=((QuadraticAlgebra.norm (z*u):ℤ):ℝ) :=
      (σ_norm ht hn (z*u)).symm
    exact ⟨by exact_mod_cast (hpTr ▸ hpT.1),by exact_mod_cast (hpN ▸ hpT.2)⟩
  have hEq (z : GZ) : prin (z*u)=prin z := Ideal.span_singleton_mul_right_unit hU z
  refine ⟨p*u,q*u,ht_mul p hp,ht_mul q hq,?_,?_,?_⟩
  · change (prin (p*u)).IsPrime
    rw [hEq]
    exact hpi
  · change (prin (q*u)).IsPrime ∨ ∃ a b : Id,a.IsPrime ∧ a≠⊥ ∧ b.IsPrime ∧ b≠⊥ ∧ prin (q*u)=a*b
    rw [hEq]
    exact hqi
  · rw [←add_mul,hpq]
    exact hEqU

end Zsqrt3Chen.HinzWeightedFinalBridge

end

section
namespace Zsqrt3Chen.HinzUnweightCube
open Real Set MeasureTheory
open scoped Interval

noncomputable def layer (t u : ℝ):=t^(Real.log u-(1/2:ℝ))
noncomputable def limit (t v : ℝ):=Real.exp ((1/2:ℝ)+Real.log v/Real.log t)
noncomputable def bit (t v u : ℝ) : ℝ := if u≤ limit t v then 1 else 0

theorem log_half {u : ℝ} (hu : 2≤ u) : (1/2:ℝ)≤ Real.log u := by
  have hh:=Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
  rw [Real.log_inv] at hh
  linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hu]

theorem layer_mem {t u : ℝ} (ht : t∈Icc 0 1) (hu : 2≤ u) : layer t u∈Icc 0 1 :=
  ⟨Real.rpow_nonneg ht.1 _,Real.rpow_le_one ht.1 ht.2 (sub_nonneg.mpr (log_half hu))⟩

theorem cutoff_iff {t v u : ℝ} (ht : t∈Ioo 0 1) (hv : 0< v) (hu : 0< u) :
    v≤ layer t u ↔ u≤ limit t v := by
  unfold layer limit
  rw [← Real.log_le_log_iff hv (Real.rpow_pos_of_pos ht.1 _),Real.log_rpow ht.1,
    ←Real.log_le_log_iff hu (Real.exp_pos _),Real.log_exp]
  have hlog:=Real.log_neg ht.1 ht.2
  constructor
  · intro h; have h':= (le_div_iff_of_neg hlog).mpr h; linarith
  · intro h; apply (le_div_iff_of_neg hlog).mp; linarith

theorem slice_mass {t u : ℝ} (ht : t∈Ioo 0 1) (hu : 2≤ u) :
    ∫ v in (0:ℝ)..1,bit t v u=layer t u := by
  let h:=layer_mem ⟨ht.1.le,ht.2.le⟩ hu
  calc
    _ = ∫ v in (0:ℝ)..1,({v:ℝ|v≤ layer t u}.indicator (fun _=> (1:ℝ))) v :=
      intervalIntegral.integral_congr_Ioo_of_le zero_le_one (by
        intro v hv; change (if u≤ limit t v then (1:ℝ) else 0) = (if v≤ layer t u then 1 else 0)
        simp only [cutoff_iff ht hv.1 (by linarith : 0< u)])
    _ = _ := by rw [intervalIntegral.integral_indicator h,intervalIntegral.integral_const]; simp

theorem log_reciprocal {u v : ℝ} (hu : 2≤ u) (hv : 2≤ v) :
    (Real.log (u*v))⁻¹ = ∫ t in (0:ℝ)..1,layer t u*layer t v := by
  have hpu : 0< u := by linarith
  have hpv : 0< v := by linarith
  have hu' := log_half hu; have hv':=log_half hv
  let a:=Real.log u+Real.log v-1
  have ha : -1< a := by dsimp [a]; linarith
  have ha' : 0< a+1 := by linarith
  have hit : (∫ t in (0:ℝ)..1,layer t u*layer t v) = ∫ t in (0:ℝ)..1,t^a :=
    intervalIntegral.integral_congr_Ioo_of_le zero_le_one (by
      intro t ht; dsimp [layer,a]; rw [←Real.rpow_add ht.1]; congr 1; ring)
  rw [hit,integral_rpow (Or.inl ha),Real.one_rpow,Real.zero_rpow ha'.ne',sub_zero,one_div,Real.log_mul hpu.ne' hpv.ne']
  dsimp [a]; ring_nf

theorem cube_kernel {u v : ℝ} (hu : 2≤ u) (hv : 2≤ v) :
    (Real.log (u*v))⁻¹ = ∫ t in (0:ℝ)..1, ∫ a in (0:ℝ)..1, ∫ b in (0:ℝ)..1,
      bit t a u*bit t b v := by
  rw [log_reciprocal hu hv]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro t ht
  simp_rw [intervalIntegral.integral_const_mul,slice_mass ht hv,intervalIntegral.integral_mul_const,slice_mass ht hu]
end Zsqrt3Chen.HinzUnweightCube

end

section
namespace Zsqrt3Chen.HinzRectangleTransfer
open Real Set MeasureTheory HinzUnweightCube
open scoped Interval ENNReal

abbrev Plane:=ℝ×ℝ
abbrev Cube:=ℝ×(ℝ×ℝ)
noncomputable def unitM : Measure ℝ := volume.restrict (Ioc 0 1)
noncomputable instance unit_probability : IsProbabilityMeasure unitM := by
  apply isProbabilityMeasure_iff.mpr; simp [unitM,Real.volume_Ioc]
noncomputable def cubeM : Measure Cube := unitM.prod (unitM.prod unitM)
noncomputable instance cube_probability : IsProbabilityMeasure cubeM := by unfold cubeM; infer_instance

noncomputable def threshold (θ : Cube): Plane := (limit θ.1 θ.2.1,limit θ.1 θ.2.2)
noncomputable def box (p z : Plane) : ℝ := if z.1≤ p.1 ∧ z.2≤ p.2 then 1 else 0
noncomputable def mask (θ : Cube) (z : Plane) := box (threshold θ) z

theorem box_measurable {α : Type*} [MeasurableSpace α] {p z : α→Plane}
    (hp : Measurable p) (hz : Measurable z) : Measurable (fun a=> box (p a) (z a)) := by
  apply Measurable.ite _ measurable_const measurable_const
  exact (measurableSet_le (measurable_fst.comp hz) (measurable_fst.comp hp)).inter
    (measurableSet_le (measurable_snd.comp hz) (measurable_snd.comp hp))
theorem threshold_measurable : Measurable threshold := by unfold threshold limit; fun_prop
theorem mask_measurable {α : Type*} [MeasurableSpace α] {p : α→Cube} {z : α→Plane}
    (hp : Measurable p) (hz : Measurable z) : Measurable (fun a=> mask (p a) (z a)) :=
  box_measurable (threshold_measurable.comp hp) hz
theorem mask_integrable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {p : α→Cube} {z : α→Plane} (hp : Measurable p) (hz : Measurable z) :
    Integrable (fun a=> mask (p a) (z a)) μ :=
  (integrable_const (μ:=μ) (1:ℝ)).mono' (mask_measurable hp hz).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun a=> by unfold mask box; split <;> norm_num))

theorem box_bits (θ : Cube) (z : Plane) : mask θ z=bit θ.1 θ.2.1 z.1*bit θ.1 θ.2.2 z.2 := by
  unfold mask box threshold bit; split_ifs <;> simp_all
theorem cube_mass (z : Plane) (hx : 2≤ z.1) (hy : 2≤ z.2) :
    ∫ θ,mask θ z ∂cubeM=(Real.log (z.1*z.2))⁻¹ := by
  rw [cube_kernel hx hy]
  simp_rw [intervalIntegral.integral_of_le (zero_le_one : (0:ℝ)≤1)]
  rw [cubeM,integral_prod (fun θ:Cube=> mask θ z) (mask_integrable _ (p:=id) (z:=fun _=> z) measurable_id measurable_const)]
  apply integral_congr_ae; filter_upwards with t
  rw [integral_prod (fun ab:Plane=> mask (t,ab) z) (mask_integrable _ (p:=fun ab:Plane=>(t,ab)) (z:=fun _=> z) (measurable_const.prodMk measurable_id) measurable_const)]
  apply integral_congr_ae; filter_upwards with a; apply integral_congr_ae; filter_upwards with b
  exact box_bits (t,a,b) z

noncomputable def boxMass (μ : Measure Plane) (p : Plane) := ∫ z,box p z ∂μ
noncomputable def charge (μ : Measure Plane) := ∫ z,(Real.log (z.1*z.2))⁻¹ ∂μ

theorem charge_eq (μ : Measure Plane) [IsFiniteMeasure μ] (hμ : ∀ᵐ z ∂μ,2≤ z.1 ∧ 2≤ z.2) :
    charge μ = ∫ θ,boxMass μ (threshold θ) ∂cubeM := by
  have hF:=mask_integrable (μ.prod cubeM) (p:=Prod.snd) (z:=Prod.fst) measurable_snd measurable_fst
  change (∫ z,(Real.log (z.1*z.2))⁻¹ ∂μ) = ∫ θ,∫ z,mask θ z ∂μ ∂cubeM
  rw [←integral_integral_swap (f:=fun z θ=> mask θ z) hF]
  apply integral_congr_ae
  filter_upwards [hμ] with z hz; exact (cube_mass z hz.1 hz.2).symm

theorem rectangle_transfer (μ ν : Measure Plane) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ z ∂μ,2≤ z.1 ∧ 2≤ z.2) (hν : ∀ᵐ z ∂ν,2≤ z.1 ∧ 2≤ z.2)
    {D : ℝ} (hD : ∀ p,|boxMass μ p-boxMass ν p|≤ D) : |charge μ-charge ν|≤ D := by
  have hi (ρ : Measure Plane) [IsFiniteMeasure ρ] : Integrable (fun θ=> boxMass ρ (threshold θ)) cubeM :=
    (mask_integrable (cubeM.prod ρ) (p:=Prod.fst) (z:=Prod.snd) measurable_fst measurable_snd).integral_prod_left
  rw [charge_eq μ hμ,charge_eq ν hν,←integral_sub (hi μ) (hi ν)]
  have hb:=norm_integral_le_of_norm_le_const (μ:=cubeM) (C:=D) (f:=fun θ=> boxMass μ (threshold θ)-boxMass ν (threshold θ))
    (Filter.Eventually.of_forall (fun θ=> by simpa only [Real.norm_eq_abs] using hD (threshold θ)))
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using hb
end Zsqrt3Chen.HinzRectangleTransfer

end

section
namespace Zsqrt3Chen.HinzDeweightMeasures
open Real Set MeasureTheory MeasureTheory.Measure HinzRectangleTransfer
open scoped NNReal ENNReal Interval BigOperators

noncomputable def atoms {ι : Type*} (S : Finset ι) (xy : ι→Plane) (w : ι→ℝ) : Measure Plane :=
  ∑ n∈S,(w n).toNNReal • Measure.dirac (xy n)

noncomputable instance atoms_finite {ι : Type*} (S : Finset ι) (xy : ι→Plane) (w : ι→ℝ) :
    IsFiniteMeasure (atoms S xy w) := by unfold atoms; infer_instance

theorem atoms_integral {ι : Type*} (S : Finset ι) (xy : ι→Plane) (w : ι→ℝ) (hw : ∀ n∈S,0≤ w n) (f : Plane→ℝ) :
    ∫ z,f z ∂atoms S xy w=∑ n∈S,w n*f (xy n) := by
  unfold atoms
  rw [integral_finsetSum_measure (fun n _=>(integrable_dirac (f:=f) (a:=xy n) (by finiteness)).smul_measure_nnreal)]
  apply Finset.sum_congr rfl; intro n hn
  rw [integral_smul_nnreal_measure,integral_dirac]; change ((w n).toNNReal:ℝ)*_ = _
  rw [Real.toNNReal_of_nonneg (hw n hn)]; rfl

theorem atoms_support {ι : Type*} (S : Finset ι) (xy : ι→Plane) (w : ι→ℝ)
    (hx : ∀ n∈S,2≤(xy n).1 ∧ 2≤(xy n).2) : ∀ᵐ z ∂atoms S xy w,2≤ z.1 ∧ 2≤ z.2 := by
  unfold atoms
  rw [ae_finsetSum_measure_iff]
  intro n hn; apply ae_smul_measure; apply (ae_dirac_iff (p:=fun z:Plane=>2≤ z.1 ∧ 2≤ z.2) _).mpr (hx n hn)
  exact (measurableSet_le measurable_const measurable_fst).inter (measurableSet_le measurable_const measurable_snd)

noncomputable def sides (W H : ℝ):Measure Plane := (volume.restrict (Ioc 2 W)).prod (volume.restrict (Ioc 2 H))
noncomputable instance sides_finite (W H : ℝ) : IsFiniteMeasure (sides W H) := by unfold sides; infer_instance

theorem sides_support (W H : ℝ) : ∀ᵐ z ∂sides W H, 2≤ z.1 ∧ 2≤ z.2 := by
  unfold sides
  apply (ae_prod_iff_ae_ae ((measurableSet_le measurable_const measurable_fst).inter (measurableSet_le measurable_const measurable_snd))).mpr
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc 2 W) measurableSet_Ioc] with u hu
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc 2 H) measurableSet_Ioc] with v hv
  exact ⟨hu.1.le,hv.1.le⟩

noncomputable def length (W p : ℝ):=max (min W p-2) 0

theorem side_mass (W H : ℝ) (p : Plane) : boxMass (sides W H) p=length W p.1*length H p.2 := by
  let B:=Iic p.1 ×ˢ Iic p.2
  have f : box p=B.indicator (fun _=>(1:ℝ)) := by
    funext z; by_cases hz : z∈B
    · rw [Set.indicator_of_mem hz]; exact if_pos hz
    · rw [Set.indicator_of_notMem hz]; exact if_neg hz
  unfold boxMass
  rw [f,integral_indicator (measurableSet_Iic.prod measurableSet_Iic),setIntegral_const,smul_eq_mul,mul_one]
  change ((volume.restrict (Ioc 2 W)).prod (volume.restrict (Ioc 2 H))).real (Iic p.1×ˢIic p.2)=_
  rw [measureReal_prod_prod,measureReal_restrict_apply measurableSet_Iic, measureReal_restrict_apply measurableSet_Iic,
    Set.inter_comm (Iic p.1),Set.inter_comm (Iic p.2),Set.Ioc_inter_Iic,Set.Ioc_inter_Iic,Real.volume_real_Ioc,Real.volume_real_Ioc]; rfl

noncomputable def paperIntegral (W H : ℝ) := ∫ u in (2:ℝ)..W,∫ v in (2:ℝ)..H,(Real.log (u*v))⁻¹

theorem side_charge {W H : ℝ} (hw : 2≤ W) (hh : 2≤ H) : charge (sides W H)=paperIntegral W H := by
  have hf : Integrable (fun z:Plane=>(Real.log (z.1*z.2))⁻¹) (sides W H) := by
    apply (integrable_const (μ:=sides W H) (1:ℝ)).mono' ((Real.measurable_log.comp (measurable_fst.mul measurable_snd)).inv.aestronglyMeasurable)
    filter_upwards [sides_support W H] with z hz
    have hlog : 1≤ Real.log (z.1*z.2) := by
      rw [Real.log_mul (by linarith [hz.1]) (by linarith [hz.2])]
      linarith [HinzUnweightCube.log_half hz.1,HinzUnweightCube.log_half hz.2]
    change ‖(Real.log (z.1*z.2))⁻¹‖≤1
    rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hlog))]
    exact inv_le_one_of_one_le₀ hlog
  unfold charge sides paperIntegral
  rw [integral_prod _ hf,intervalIntegral.integral_of_le hw]; simp_rw [intervalIntegral.integral_of_le hh]
end Zsqrt3Chen.HinzDeweightMeasures

end

section
namespace Zsqrt3Chen.HinzCoreUnweight
open Real Set MeasureTheory HinzRectangleTransfer HinzDeweightMeasures HinzScalarPrimeInputs
open scoped Classical BigOperators NNReal

noncomputable def prefixMass {ι : Type*} (S : Finset ι) (xy : ι→Plane) (w : ι→ℝ) (p : Plane) :=
  ∑ n∈S,w n*box p (xy n)
noncomputable def core {ι : Type*} (S : Finset ι) (xy : ι→Plane) := S.filter fun n=>2<(xy n).1 ∧ 2<(xy n).2
def delta (f : Plane→ℝ) (p : Plane) := f p-f (2,p.2)-f (p.1,2)+f (2,2)

theorem core_prefix {ι : Type*} (S : Finset ι) (xy : ι→Plane) (w : ι→ℝ) (p : Plane)
    (hp : 2≤ p.1 ∧ 2≤ p.2) :
    prefixMass (core S xy) xy w p=delta (prefixMass S xy w) p := by
  unfold prefixMass core delta
  rw [Finset.sum_filter,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro n _
  unfold box
  by_cases ha : (xy n).1≤2 <;> by_cases hb : (xy n).2≤2 <;>
    by_cases hc : (xy n).1≤ p.1 <;> by_cases hd : (xy n).2≤ p.2 <;>
    simp [ha,hb,hc,hd,lt_iff_not_ge] <;> first | exact (hc (ha.trans hp.1)).elim | exact (hd (hb.trans hp.2)).elim | ring

theorem delta_area {W H : ℝ} (hw : 2≤ W) (hh : 2≤ H) (p : Plane) (hp : 2≤ p.1 ∧ 2≤ p.2) :
    delta (clippedArea W H) p=length W p.1*length H p.2 := by
  have ha : 2≤ min W p.1:=le_min hw hp.1; have hb : 2≤ min H p.2:=le_min hh hp.2
  unfold delta clippedArea length
  simp only [min_eq_right hw,min_eq_right hh,max_eq_right (by linarith : (0:ℝ)≤2),
    max_eq_right (by linarith : 0≤ min W p.1),max_eq_right (by linarith : 0≤ min H p.2),
    max_eq_left (by linarith : 0≤ min W p.1-2),max_eq_left (by linarith : 0≤ min H p.2-2)]
  ring

theorem delta_bound {f g : Plane→ℝ} {c D : ℝ} (h : ∀p,|f p-c*g p|≤ D) (p : Plane) :
    |delta f p-c*delta g p|≤4*D := by
  obtain ⟨h1,h2⟩:=abs_le.mp (h p); obtain ⟨h3,h4⟩:=abs_le.mp (h (2,p.2))
  obtain ⟨h5,h6⟩:=abs_le.mp (h (p.1,2)); obtain ⟨h7,h8⟩:=abs_le.mp (h (2,2))
  unfold delta; apply abs_le.mpr; constructor <;> linarith

theorem unweight_core {ι : Type*} {W H c D : ℝ} (hw : 2≤ W) (hh : 2≤ H) (hc : 0≤ c)
    (S : Finset ι) (xy : ι→Plane) (w : ι→ℝ)
    (hweight : ∀ n∈core S xy,w n=Real.log ((xy n).1*(xy n).2))
    (hprefix : ∀p,|prefixMass S xy w p-c*clippedArea W H p|≤ D) :
    |((core S xy).card:ℝ)-c*paperIntegral W H|≤4*D := by
  let T:=core S xy
  let μ:=atoms T xy w
  let ν:=c.toNNReal • sides W H
  letI : IsFiniteMeasure μ := atoms_finite T xy w
  letI : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
  have hxy (n) (hn : n∈T) : 2<(xy n).1 ∧ 2<(xy n).2 := (Finset.mem_filter.mp hn).2
  have hwpos (n) (hn : n∈T) : 0< w n := by
    rw [hweight n hn]; apply Real.log_pos
    have hx:=hxy n hn
    nlinarith [mul_pos (by linarith : 0<(xy n).1-2) (by linarith : 0<(xy n).2)]
  have hμ : ∀ᵐ z ∂μ,2≤ z.1 ∧ 2≤ z.2 := atoms_support T xy w (fun n hn=>⟨(hxy n hn).1.le,(hxy n hn).2.le⟩)
  have hν : ∀ᵐ z ∂ν,2≤ z.1 ∧ 2≤ z.2 := Measure.ae_smul_measure (sides_support W H) _
  have mμ (p) : boxMass μ p=prefixMass T xy w p := atoms_integral T xy w (fun n hn=>(hwpos n hn).le) _
  have mν (p) : boxMass ν p=c*(length W p.1*length H p.2) := by
    change (∫ z,box p z ∂c.toNNReal • sides W H)=_
    rw [integral_smul_nnreal_measure]
    change ((c.toNNReal:ℝ)*boxMass (sides W H) p)=_
    rw [Real.coe_toNNReal _ hc,side_mass]
  have cu : charge μ=(T.card:ℝ) := by
    rw [charge,atoms_integral T xy w (fun n hn=>(hwpos n hn).le)]
    calc
      _ = ∑ _n∈T,(1:ℝ) := Finset.sum_congr rfl (fun n hn=> by rw [←hweight n hn]; exact mul_inv_cancel₀ (hwpos n hn).ne')
      _ = _ := by simp
  have cv : charge ν=c*paperIntegral W H := by
    change (∫ z,(Real.log (z.1*z.2))⁻¹ ∂c.toNNReal • sides W H)=_
    rw [integral_smul_nnreal_measure]; change ((c.toNNReal:ℝ)*charge (sides W H))=_
    rw [Real.coe_toNNReal _ hc,side_charge hw hh]
  have hbound (p : Plane) : |boxMass μ p-boxMass ν p|≤4*D := by
    rw [mμ,mν]
    by_cases hp : 2≤ p.1 ∧ 2≤ p.2
    · rw [←delta_area hw hh p hp,core_prefix S xy w p hp]; exact delta_bound hprefix p
    · have h0 : prefixMass T xy w p=0 := Finset.sum_eq_zero (fun n hn=> by
        have hnot : ¬((xy n).1≤ p.1 ∧ (xy n).2≤ p.2) := fun h=> hp ⟨(hxy n hn).1.le.trans h.1,(hxy n hn).2.le.trans h.2⟩
        simp [box,hnot])
      have hx : length W p.1*length H p.2=0 := by
        rcases not_and_or.mp hp with ha|hb
        · have hh' : min W p.1-2≤0:=by linarith [min_le_right W p.1,lt_of_not_ge ha]
          simp [length,max_eq_right hh']
        · have hh' : min H p.2-2≤0:=by linarith [min_le_right H p.2,lt_of_not_ge hb]
          simp [length,max_eq_right hh']
      rw [h0,hx,mul_zero,sub_zero,abs_zero]
      linarith [(abs_nonneg _).trans (hprefix p)]
  simpa only [cu,cv] using rectangle_transfer μ ν hμ hν hbound
end Zsqrt3Chen.HinzCoreUnweight

end

section
namespace Zsqrt3Chen.HinzPrimeInduction
open HinzVaughan HinzDivisorMoment HinzScalarPrimeInputs HinzHigherPrimePowers HinzConductorGrouping
open HinzPrimitivePrimeConditional HinzTypeIIBlock HinzFiniteConductor HinzImprimitiveError GoldenTypeI
open GoldenDirectSieve (phi)
open GoldenModulus (GMod)
open scoped Classical BigOperators

noncomputable def peak {r s W H : ℝ} (tr : r+s=6) (nm : r*s= -2) (hw : 0< W) (hh : 0< H)
    (d : Ideal GI) (c : Ch d) := ⨆ z : ℝ×ℝ,‖primeSum tr nm hw hh d c z‖

theorem le_peak {r s W H : ℝ} (tr : r+s=6) (nm : r*s= -2) (hw : 0< W) (hh : 0< H)
    (d : Ideal GI) (c : Ch d) (z : ℝ×ℝ) : ‖primeSum tr nm hw hh d c z‖ ≤ peak tr nm hw hh d c := by
  let S:=cellPoints tr nm 0 0 hw hh
  let f (B : Finset GI):=‖∑ n∈B,(primeWeight n:ℂ)*c (Ideal.Quotient.mk d n)‖
  apply le_ciSup (f:=fun z : ℝ×ℝ=>‖primeSum tr nm hw hh d c z‖) _ z
  apply (S.powerset.finite_toSet.image f).bddAbove.mono
  rintro _ ⟨a,rfl⟩; exact ⟨_,Finset.mem_powerset.mpr (Finset.filter_subset _ _),rfl⟩

theorem cut_mem {r s W H : ℝ} (tr : r+s=6) (nm : r*s= -2) (hw : 0< W) (hh : 0< H)
    (z : ℝ×ℝ) {n : GI} (h : n∈cutoffPoints tr nm 0 0 hw hh z.1 z.2) :
    0<σ r n ∧ σ r n≤ W ∧ 0<σ s n ∧ σ s n≤ H := by
  simpa [inCell] using (mem_cellPoints tr nm hw hh n).mp (Finset.mem_filter.mp h).1

theorem prime_restrict (A : Finset GI) (d : Ideal GI) (c : Ch d) :
    (∑ n∈A,(primeWeight n:ℂ)*c (Ideal.Quotient.mk d n)) =
    ∑ n∈A.filter Prime,(lambdaI (prin n):ℂ)*c (Ideal.Quotient.mk d n) := by
  rw [←Finset.sum_subset (s₁:=A.filter Prime) (Finset.filter_subset _ _) (f:=fun n=>(primeWeight n:ℂ)*c (Ideal.Quotient.mk d n)) (by
    intro n hn hnot; have hh : ¬Prime n:=fun h=> hnot (Finset.mem_filter.mpr ⟨hn,h⟩); simp [primeWeight,hh])]
  exact Finset.sum_congr rfl (fun n hn=> by rw [lambdaI_prime (Finset.mem_filter.mp hn).2])

theorem prime_induction {r s W H : ℝ} (tr : r+s=6) (nm : r*s= -2) (hw : 0< W) (hh : 0< H)
    (K : ℕ) (hK : W*H<(2:ℝ)^K) {q d : Ideal GI} (hq : q≠⊥) (h : q≤ d)
    {c : Ch q} {ψ : Ch d} (hc : Induces h c ψ) (z : ℝ×ℝ) :
    ‖primeSum tr nm hw hh q c z-primeSum tr nm hw hh d ψ z‖≤(K:ℝ)^2*Real.log (normI q) := by
  let S:=cutoffPoints tr nm 0 0 hw hh z.1 z.2
  unfold primeSum; rw [prime_restrict S q c,prime_restrict S d ψ]
  exact imprimitive_error tr nm hh K hK (S.filter Prime) (fun n hn=> cut_mem tr nm hw hh z (Finset.mem_filter.mp hn).1) hq h hc

theorem ideal_primitive_mean (sw : NonprincipalPrimeSW) (A : ℕ) :
    ∃ C X₀ : ℝ, 0< C ∧ 1≤ X₀ ∧
    ∀ {r s W H Q : ℝ} (tr : r+s=6) (nm : r*s= -2), 3<r →
    ∀ (hw : 0< W) (hh : 0< H), X₀≤ W*H → 2≤1+Real.log (W*H) → 1≤ Q →
       Q≤ Real.sqrt (W*H)/(1+Real.log (W*H))^(5*A+37) →
       (∑ d∈conductors Q,(∑ ψ∈prim d,peak tr nm hw hh d ψ)/(phi d:ℝ)) ≤
       C*(W*H)/(1+Real.log (W*H))^A := by
  obtain ⟨C,X₀,hC,hX,hbase⟩:=all_primitive_prime_mean sw A
  refine ⟨C,X₀,hC,hX,?_⟩
  intro r s W H Q tr nm hr hw hh hx hL hQ hQ'
  let B:=conductors Q
  let a:=rep tr nm hr
  let D:=B.image a
  have hs (d) (hm : d∈B) : d≠⊥ ∧ 1< normI d ∧ normI d≤ Q := by
    obtain ⟨hd,hl⟩:=Finset.mem_filter.mp hm; obtain ⟨hn,hu⟩:=(mem_bounded (zero_le_one.trans hQ)).mp hd
    exact ⟨hn,hl,hu⟩
  have he (d) (hm : d∈B) : prin (a d)=d := (rep_spec tr nm hr (hs d hm).1).1
  have inj : Set.InjOn a B := fun d hd e he' h=>(he d hd).symm.trans ((congrArg prin h).trans (he e he'))
  have g {c} (hc : c∈D) : c≠0 ∧ 1< normI (prin c) ∧ normI (prin c)≤ Q := by
    obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hc; rw [he d hd]
    exact ⟨fun hz=>(hs d hd).1 ((he d hd).symm.trans (by rw [hz]; exact Ideal.span_singleton_zero)),(hs d hd).2⟩
  have dist : (D:Set GI).InjOn prin := by
    intro c hc e he' h; obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hc; obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp he'
    rw [he d hd,he j hj] at h; rw [h]
  let J (c : GI) : Finset (MulChar (GMod c) ℂ):=prim (prin c)
  have H:=hbase tr nm hr hw hh hx hL hQ hQ' D (fun _ hc=> g hc) dist J (fun c hc ψ hψ=>
    (mem_prim (prin_ne (g hc).1) _).mp hψ)
  let V (d : Ideal GI):=(∑ ψ∈prim d,peak tr nm hw hh d ψ)/(phi d:ℝ)
  change (∑ c∈D,V (prin c))≤_ at H
  change (∑ d∈B,V d)≤_
  rw [Finset.sum_image inj] at H
  exact (Finset.sum_congr rfl (fun d hd=> congrArg V (he d hd).symm)).le.trans H
end Zsqrt3Chen.HinzPrimeInduction

end

section
namespace Zsqrt3Chen.HinzWeightedAPRow
open HinzVaughan HinzDivisorMoment HinzDivisorEnergy HinzFiniteConductor HinzImprimitiveError
open HinzScalarPrimeInputs HinzPrimeInduction HinzConductorGrouping GoldenTypeI
open GoldenDirectSieve (phi phi_pos)
open scoped Classical BigOperators

noncomputable def apValue {r s W H : ℝ} (tr : r+s=6) (nm : r*s= -2) (hw : 0< W) (hh : 0< H)
    (q : Ideal GI) (a : (GI ⧸ q)ˣ) (z : ℝ×ℝ) : ℂ :=
  ∑ n∈(cutoffPoints tr nm 0 0 hw hh z.1 z.2).filter (fun n=> Ideal.Quotient.mk q n=(a:GI ⧸ q)),(primeWeight n:ℂ)
noncomputable def main (r W H : ℝ) (z : ℝ×ℝ) : ℂ := (clippedArea W H z/(Real.log ((1+3*r)^2)):ℝ)
noncomputable def apMax {r s W H : ℝ} (tr : r+s=6) (nm : r*s= -2) (hw : 0< W) (hh : 0< H)
    (q : Ideal GI) :=
  ⨆ p : (GI ⧸ q)ˣ × (ℝ×ℝ),‖apValue tr nm hw hh q p.1 p.2-main r W H p.2/(phi q:ℂ)‖

theorem induces_trivial (q : Ideal GI) : Induces (show q≤⊤ from le_top) (1:Ch q) (1:Ch ⊤) := by
  unfold Induces; ext u; simp

theorem weighted_ap_row {r s W H Q : ℝ} (tr : r+s=6) (nm : r*s= -2) (hw : 0< W) (hh : 0< H)
    (q : Ideal GI) (hq : q≠⊥) (hQ : 0≤ Q) (hqQ : normI q≤ Q) (K : ℕ) (hK : W*H<(2:ℝ)^K)
    {δ : ℝ} (hmain : ∀ z,‖primeSum tr nm hw hh ⊤ 1 z-main r W H z‖≤δ) :
    apMax tr nm hw hh q ≤
      (∑ d∈conductors Q with d∣q,∑ ψ∈prim d,peak tr nm hw hh d ψ)/(phi q:ℝ)
        + 2*((K:ℝ)^2*Real.log (normI q)) + δ/(phi q:ℝ) := by
  let : Finite (GI ⧸ q):=Ring.HasFiniteQuotients.finiteQuotient hq
  let : Fintype (GI ⧸ q):=Fintype.ofFinite _
  let : Fintype (Ch q):=Fintype.ofFinite _
  let U:=Finset.univ.erase (1:Ch q)
  let e:=(K:ℝ)^2*Real.log (normI q)
  have he : 0≤ e:=mul_nonneg (sq_nonneg _) (Real.log_nonneg (normI_ge_one hq))
  have hphi : 1≤(phi q:ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr (phi_pos hq))
  have hphi₀: 0<(phi q:ℝ) := zero_lt_one.trans_le hphi
  have hG (d) (ψ : Ch d) : 0≤ peak tr nm hw hh d ψ :=
    (norm_nonneg _).trans (le_peak tr nm hw hh d ψ (0,0))
  apply ciSup_le; rintro ⟨a,z⟩
  let S:=cutoffPoints tr nm 0 0 hw hh z.1 z.2
  let F (c : Ch q):=‖primeSum tr nm hw hh q c z‖
  have hrow:=HinzConductorGrouping.row hq hQ hqQ U (fun _ h=> (Finset.mem_erase.mp h).1) F
    (peak tr nm hw hh) hG he (by
      intro c _ d h ψ hc _
      have hind:=prime_induction tr nm hw hh K hK hq h hc z
      calc
        _ = ‖(primeSum tr nm hw hh q c z-primeSum tr nm hw hh d ψ z)+primeSum tr nm hw hh d ψ z‖ := by rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (by linarith [hind,le_peak tr nm hw hh d ψ z]))
  have hzero : ‖primeSum tr nm hw hh q 1 z-main r W H z‖≤ e+δ := by
    have hind:=prime_induction tr nm hw hh K hK hq le_top (induces_trivial q) z
    calc
      _ = ‖(primeSum tr nm hw hh q 1 z-primeSum tr nm hw hh ⊤ 1 z)+(primeSum tr nm hw hh ⊤ 1 z-main r W H z)‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hind (hmain z))
  have hap:=HinzAPOrthogonality.ap_centered S a (Ideal.Quotient.mk q) (fun n=>(primeWeight n:ℂ)) (main r W H z)
  have herase : @Finset.erase (MulChar (GI ⧸ q) ℂ)
      (fun a b => Classical.propDecidable (a = b)) Finset.univ 1 = U := by
    ext χ
    simp only [U, Finset.mem_erase]
  rw [herase] at hap
  change ‖apValue tr nm hw hh q a z-main r W H z/(Fintype.card (GI ⧸ q)ˣ:ℂ)‖ ≤
    (‖primeSum tr nm hw hh q 1 z-main r W H z‖+∑ c∈U,F c)/(Fintype.card (GI ⧸ q)ˣ:ℝ) at hap
  rw [←Nat.card_eq_fintype_card] at hap
  have hcor : e/(phi q:ℝ)≤ e := div_le_self he hphi
  apply hap.trans
  change (‖primeSum tr nm hw hh q 1 z-main r W H z‖+∑ c∈U,F c)/(phi q:ℝ)≤_
  rw [add_div]
  have hh' := div_le_div_of_nonneg_right hzero hphi₀.le
  rw [add_div] at hh'
  linarith
end Zsqrt3Chen.HinzWeightedAPRow

end

section
namespace Zsqrt3Chen.HinzWeightedAPConditional
open HinzVaughan HinzDivisorMoment HinzDivisorEnergy HinzScalarPrimeInputs HinzPrimeInduction
open HinzConductorGrouping HinzConductorMultiplicity HinzWeightedAPRow HinzHighPrimeMean GoldenTypeI
open GoldenDirectSieve (phi)
open scoped Classical BigOperators

theorem weighted_AP (sw : NonprincipalPrimeSW) (pnt : UnitPrimePNT) (A : ℕ) :
    ∃ C X₀ : ℝ, 0< C ∧ 1≤ X₀ ∧
    ∀ {r s W H Q : ℝ} (tr : r+s=6) (nm : r*s= -2), 3<r →
    ∀ (hw : 0< W) (hh : 0< H), X₀≤ W*H → 2≤1+Real.log (W*H) → 1≤ Q →
      Q≤ Real.sqrt (W*H)/(1+Real.log (W*H))^(5*A+42) →
    ∀ (S : Finset (Ideal GI)), (∀ q∈S,q≠⊥ ∧ normI q≤ Q) →
      ∑ q∈S,apMax tr nm hw hh q ≤ C*(W*H)/(1+Real.log (W*H))^A := by
  obtain ⟨P,X₁,hP,hX₁,pS⟩:=ideal_primitive_mean sw (A+1)
  obtain ⟨U,X₂,hU,hX₂,uS⟩:=pnt (A+1)
  have hΦ : 0< CΦ := by dsimp [CΦ]; have h:=Real.log_pos (by norm_num : (1:ℝ)<2); positivity
  have hc₀ : 0≤ c₀ := sq_nonneg _
  refine ⟨CΦ*(P+U)+8*c₀,max X₁ X₂,by positivity,hX₁.trans (le_max_left _ _),?_⟩
  intro r s W H Q tr nm hr hw hh hx hL hQ hQ' S hS
  let x:=W*H
  let L:=1+Real.log x
  have hx₁:= (le_max_left X₁ X₂).trans hx
  have hx₂:= (le_max_right X₁ X₂).trans hx
  have hx1 : 1≤ x:=hX₁.trans hx₁
  have hx0:=zero_lt_one.trans_le hx1
  have hl : 1≤ L := by linarith
  have hp:=zero_lt_one.trans_le hl
  have hQx : Q≤ x := hQ'.trans ((div_le_self (Real.sqrt_nonneg _) (one_le_pow₀ hl)).trans
    (Real.sqrt_le_self_iff.mpr (Or.inr hx1)))
  have hQl:=Real.log_le_log (zero_lt_one.trans_le hQ) hQx
  let G (d : Ideal GI):=∑ ψ∈prim d,peak tr nm hw hh d ψ
  have hG (d) : 0≤ G d := Finset.sum_nonneg fun ψ _=>(norm_nonneg _).trans (le_peak tr nm hw hh d ψ (0,0))
  have hlog : 0≤1+Real.log Q := by linarith [Real.log_nonneg hQ]
  have hfac : CΦ*(1+Real.log Q)≤ CΦ*L := mul_le_mul_of_nonneg_left (by dsimp [L]; linarith) hΦ.le
  let V (q : Ideal GI):=(∑ d∈conductors Q with d∣q,G d)/(phi q:ℝ)
  have hprim : (∑ d∈conductors Q,G d/(phi d:ℝ))≤ P*x/L^(A+1) :=
    pS tr nm hr hw hh hx₁ hL hQ (by simpa only [show 5*(A+1)+37=5*A+42 by omega] using hQ')
  have hV : ∑ q∈S,V q ≤ CΦ*L*(P*x/L^(A+1)) :=
    (exchange_conductors tr nm hr hQ S hS G hG).trans (mul_le_mul hfac hprim
      (Finset.sum_nonneg (fun d _=> div_nonneg (hG d) (Nat.cast_nonneg _))) (mul_nonneg hΦ.le hp.le))
  let δ:=U*x/L^(A+1)
  have hδ : 0≤δ := by dsimp [δ]; positivity
  have hM (z) : ‖primeSum tr nm hw hh ⊤ 1 z-main r W H z‖≤δ:=uS tr nm hr hw hh hx₂ z
  have hU' : (∑ q∈S,δ/(phi q:ℝ))≤δ*(CΦ*L) := by
    calc
      _ = δ*∑ q∈S,(phi q:ℝ)⁻¹ := by simp [Finset.mul_sum,div_eq_mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_left ((harmonic_totient tr nm hr hQ S hS).trans hfac) hδ
  obtain ⟨K,hK,hK'⟩:=choose_dyadic_depth x hx1
  have hk : (K:ℝ)^2≤ c₀*L^2 := by
    rw [c₀,←mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith : (K:ℝ)≤(3+1/Real.log 2)*L) 2
  have hcost (q) (hm : q∈S) : (K:ℝ)^2*Real.log (normI q)≤ c₀*L^3 := by
    have hqN := normI_ge_one (hS q hm).1
    have hqL := Real.log_le_log (zero_lt_one.trans_le hqN) (hS q hm).2
    have hle : Real.log (normI q)≤ L := by dsimp [L]; linarith
    have h := mul_le_mul hk hle (Real.log_nonneg hqN) (mul_nonneg hc₀ (sq_nonneg _))
    exact h.trans_eq (by ring)
  have hcard : (S.card:ℝ)≤4*Q := (card_real tr nm hr (zero_lt_one.trans_le hQ) S hS).trans (by linarith)
  have hQ's : Q≤ x/L^(A+3) := hQ'.trans (div_le_div₀ hx0.le
    (Real.sqrt_le_self_iff.mpr (Or.inr hx1)) (pow_pos hp _) (pow_le_pow_right₀ hl (by omega : A+3≤5*A+42)))
  have hE : ∑ _q∈S,2*(c₀*L^3) ≤ 8*c₀*x/L^A := by
    rw [Finset.sum_const,nsmul_eq_mul]
    calc
      _ ≤ (4*(x/L^(A+3)))*(2*(c₀*L^3)) := mul_le_mul_of_nonneg_right
        (hcard.trans (mul_le_mul_of_nonneg_left hQ's (by norm_num))) (by positivity)
      _ = _ := by rw [pow_add]; field_simp [hp.ne']; ring
  have hpoint (q) (hm : q∈S) : apMax tr nm hw hh q ≤ V q+2*(c₀*L^3)+δ/(phi q:ℝ) :=
    (weighted_ap_row tr nm hw hh q (hS q hm).1 (zero_le_one.trans hQ) (hS q hm).2 K hK hM).trans
      (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hcost q hm) (by norm_num))) le_rfl)
  calc
    _ ≤ ∑ q∈S,(V q+2*(c₀*L^3)+δ/(phi q:ℝ)) := Finset.sum_le_sum hpoint
    _ ≤ CΦ*L*(P*x/L^(A+1))+8*c₀*x/L^A+δ*(CΦ*L) := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib]; exact add_le_add (add_le_add hV hE) hU'
    _ = _ := by
      change _ = (CΦ*(P+U)+8*c₀)*x/L^A
      dsimp [δ]; rw [pow_succ L A]; field_simp [hp.ne']; ring
end Zsqrt3Chen.HinzWeightedAPConditional

end

section
namespace Zsqrt3Chen.HinzUnweightEdges
open GoldenTypeI HinzVaughan
open scoped Classical BigOperators

theorem pack {r s L V W H : ℝ} (tr : r+s=6) (nm : r*s= -2) (hw : 0≤ W) (hh : 0< H)
    (S : Finset GI) (h : ∀ n∈S,L≤σ r n ∧ σ r n≤ L+W ∧ V≤σ s n ∧ σ s n≤ V+H) :
    (S.card:ℝ)≤ W*H+1 := by
  have hc:=rectangle_pack tr nm hw hh S h
  have hc' : (S.card:ℝ)≤(⌊W*H⌋₊:ℝ)+1 := by exact_mod_cast hc
  linarith [Nat.floor_le (mul_nonneg hw hh.le)]

theorem edge_count {r s W H : ℝ} (tr : r+s=6) (nm : r*s= -2) (hw : 0< W) (hh : 0< H)
    (S : Finset GI) (hS : ∀ n∈S,0<σ r n ∧ σ r n≤ W ∧ 0<σ s n ∧ σ s n≤ H) :
    |((S.filter (fun n=>σ r n< W ∧ σ s n< H)).card:ℝ)-
     ((S.filter (fun n=>2<σ r n ∧ 2<σ s n)).card:ℝ)| ≤ 2*(W+H)+2 := by
  let A:=S.filter (fun n=>σ r n< W ∧ σ s n< H)
  let B:=S.filter (fun n=>2<σ r n ∧ 2<σ s n)
  let L:=S.filter (fun n=>σ r n≤2)
  let D:=S.filter (fun n=>σ s n≤2)
  let R:=S.filter (fun n=>σ r n=W)
  let T:=S.filter (fun n=>σ s n=H)
  have hL : (L.card:ℝ)≤2*H+1 := pack (L:=0) (V:=0) tr nm (by norm_num) hh L (by
    intro n hn; obtain ⟨hn,hr⟩:=Finset.mem_filter.mp hn; obtain ⟨hp,_,hs,hsh⟩:=hS n hn
    exact ⟨hp.le,by simpa using hr,hs.le,by simpa using hsh⟩)
  have hD : (D.card:ℝ)≤ W*2+1 := pack (L:=0) (V:=0) tr nm hw.le (by norm_num) D (by
    intro n hn; obtain ⟨hn,hs⟩:=Finset.mem_filter.mp hn; obtain ⟨hp,hr,hs',_⟩:=hS n hn
    exact ⟨hp.le,by simpa using hr,hs'.le,by simpa using hs⟩)
  have hR : (R.card:ℝ)≤1 := by
    have h:=pack (L:=W) (V:=0) tr nm (W:=0) (by norm_num) hh R (by
      intro n hn; obtain ⟨hn,hr⟩:=Finset.mem_filter.mp hn; obtain ⟨_,_,hs,hsh⟩:=hS n hn
      exact ⟨hr.ge,by simpa using hr.le,hs.le,by simpa using hsh⟩)
    simpa using h
  have hT : (T.card:ℝ)≤1 := by
    have h:=pack (L:=H) (V:=0) (r:=s) (s:=r) (by linarith) (by linarith [mul_comm r s]) (W:=0) (by norm_num) hw T (by
      intro n hn; obtain ⟨hn,hs⟩:=Finset.mem_filter.mp hn; obtain ⟨hp,hr,_,_⟩:=hS n hn
      exact ⟨hs.ge,by simpa using hs.le,hp.le,by simpa using hr⟩)
    simpa using h
  have hA : A⊆B∪(L∪D) := by
    intro n hn; have hn':=(Finset.mem_filter.mp hn).1
    by_cases hr : 2<σ r n <;> by_cases hs : 2<σ s n
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn',hr,hs⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn',le_of_not_gt hs⟩))
    all_goals exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn',le_of_not_gt hr⟩))
  have hB : B⊆A∪(R∪T) := by
    intro n hn; have hn':=(Finset.mem_filter.mp hn).1
    by_cases hr : σ r n< W <;> by_cases hs : σ s n< H
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn',hr,hs⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn',le_antisymm (hS n hn').2.2.2 (le_of_not_gt hs)⟩))
    all_goals exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn',le_antisymm (hS n hn').2.1 (le_of_not_gt hr)⟩))
  have bound (a b c e : Finset GI) (h : a⊆b∪(c∪e)) : (a.card:ℝ)≤ b.card+(c.card+e.card) := by
    exact_mod_cast (Finset.card_le_card h).trans ((Finset.card_union_le b (c∪e)).trans (Nat.add_le_add_left (Finset.card_union_le c e) _))
  have h1:=bound A B L D hA; have h2:=bound B A R T hB
  change |(A.card:ℝ)-(B.card:ℝ)|≤_
  apply abs_le.mpr; constructor <;> linarith
end Zsqrt3Chen.HinzUnweightEdges

end

section
namespace Zsqrt3Chen.HinzUnweightAPPoint
open HinzVaughan HinzDivisorMoment HinzHigherPrimePowers HinzScalarPrimeInputs HinzWeightedAPRow
open HinzRectangleTransfer HinzCoreUnweight HinzDeweightMeasures HinzUnweightEdges GoldenTypeI GoldenDirectSieve
open scoped Classical BigOperators

noncomputable def density (r : ℝ) (q : Ideal GI) : ℝ := (Real.log ((1+3*r)^2)*(phi q:ℝ))⁻¹

theorem main_as_real (r W H : ℝ) (q : Ideal GI) (p : Plane) :
    main r W H p/(phi q:ℂ)=((density r q*clippedArea W H p:ℝ):ℂ) := by
  unfold main density; push_cast; ring

theorem discrepancy_le_max {r s W H : ℝ} (tr : r+s=6) (nm : r*s= -2) (hw : 0< W) (hh : 0< H)
    (q : Ideal GI) (a : (GI ⧸ q)ˣ) (p : Plane) :
    ‖apValue tr nm hw hh q a p-main r W H p/(phi q:ℂ)‖≤ apMax tr nm hw hh q := by
  let S:=cellPoints tr nm 0 0 hw hh
  let B:=∑ n∈S,‖(primeWeight n:ℂ)‖
  apply le_ciSup (f:=fun j : (GI ⧸ q)ˣ×Plane=>‖apValue tr nm hw hh q j.1 j.2-main r W H j.2/(phi q:ℂ)‖) _ (a,p)
  refine ⟨B+|density r q| *(W*H),?_⟩
  rintro _ ⟨⟨b,z⟩,rfl⟩
  apply (norm_sub_le _ _).trans; apply add_le_add
  · apply (norm_sum_le _ _).trans
    exact Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) (fun i _ _=> norm_nonneg _)
  · rw [main_as_real,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have h1 : 0≤ clippedArea W H z := mul_nonneg (le_max_left _ _) (le_max_left _ _)
    rw [abs_of_nonneg h1]
    exact mul_le_mul (max_le hw.le (min_le_left _ _)) (max_le hh.le (min_le_left _ _)) (le_max_left _ _) hw.le

noncomputable def pts {r s W H : ℝ} (tr : r+s=6) (nm : r*s= -2) (hw : 0< W) (hh : 0< H)
    (q : Ideal GI) (a : (GI ⧸ q)ˣ) :=
  (cellPoints tr nm 0 0 hw hh).filter (fun n=> Prime n ∧ Ideal.Quotient.mk q n=(a:GI ⧸ q))
noncomputable def emb (r s : ℝ) (n : GI) : Plane := (σ r n,σ s n)
noncomputable def weightN (n : GI) := Real.log (normI (prin n))

theorem prefix_value {r s W H : ℝ} (tr : r+s=6) (nm : r*s= -2) (hw : 0< W) (hh : 0< H)
    (q : Ideal GI) (a : (GI ⧸ q)ˣ) (p : Plane) :
    (prefixMass (pts tr nm hw hh q a) (emb r s) weightN p:ℂ)=apValue tr nm hw hh q a p := by
  unfold prefixMass pts apValue cutoffPoints
  simp only [Finset.sum_filter,Complex.ofReal_sum]
  apply Finset.sum_congr rfl; intro n _
  unfold emb weightN box primeWeight
  by_cases hp : Prime n <;> by_cases hm : Ideal.Quotient.mk q n=(a:GI ⧸ q) <;>
    by_cases hr : σ r n≤ p.1 <;> by_cases hs : σ s n≤ p.2 <;> simp [hp,hm,hr,hs]

theorem paper_point {r s : ℝ} (tr : r+s=6) (nm : r*s= -2) (hr : 3<r) (ξ : GI)
    (hw : 0<σ r ξ) (hh : 0<σ s ξ) (hW : 2≤σ r ξ) (hH : 2≤σ s ξ) (q : Ideal GI) (hq : q≠⊥) (hcop : coprimeResidue ξ q) :
    let W:=σ r ξ; let H:=σ s ξ
    directError tr nm ξ hw hh (paperIntegral W H/(Real.log ((1+3*r)^2))) q ≤
      4*apMax tr nm hw hh q+(2*(W+H)+2) := by
  dsimp only
  let W:=σ r ξ; let H:=σ s ξ
  obtain ⟨a,ha⟩:=hcop
  let S:=pts tr nm hw hh q a
  have hc : 0≤ density r q := by unfold density; have h:=Real.log_pos (show 1<(1+3*r)^2 by nlinarith); positivity
  have hS (n) (hn : n∈S) : 0<σ r n ∧ σ r n≤ W ∧ 0<σ s n ∧ σ s n≤ H := by
    have h:=(mem_cellPoints tr nm hw hh n).mp (Finset.mem_filter.mp hn).1
    simpa only [inCell,zero_add] using h
  have hwt (n) (hn : n∈core S (emb r s)) : weightN n=Real.log ((emb r s n).1*(emb r s n).2) :=
    congrArg Real.log (norm_prin tr nm (hS n (Finset.mem_filter.mp hn).1).1.le (hS n (Finset.mem_filter.mp hn).1).2.2.1.le)
  have hpre (p : Plane) : |prefixMass S (emb r s) weightN p-density r q*clippedArea W H p|≤ apMax tr nm hw hh q := by
    have h:=discrepancy_le_max tr nm hw hh q a p
    rw [←prefix_value tr nm hw hh q a p,main_as_real,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
    exact h
  have hU:=unweight_core hW hH hc S (emb r s) weightN hwt hpre
  have hE:=edge_count tr nm hw hh S hS
  have hs : primeResidueSet tr nm ξ hw hh q=S.filter (fun n=>σ r n< W ∧ σ s n< H) := by
    ext n
    by_cases hn : n∈cellPoints tr nm 0 0 hw hh
    · have hn0 : n≠0 := by
        rintro rfl; have ht:=(mem_cellPoints tr nm hw hh 0).mp hn
        simpa [inCell,σ] using ht.1
      have heq : Prime (Ideal.span ({n}:Set GI)) ↔ Prime n := (prime_iff_prin hn0).symm
      simp only [primeResidueSet,S,pts,Finset.mem_filter,hn,true_and,ha,heq,W,H]
      tauto
    · simp [primeResidueSet,S,pts,hn]
  rw [directError,if_pos (show coprimeResidue ξ q from ⟨a,ha⟩),hs]
  have hterm : paperIntegral W H/(Real.log ((1+3*r)^2))/(phi q:ℝ)=density r q*paperIntegral W H := by dsimp [density]; ring
  rw [hterm]
  calc
    _ ≤ |((S.filter (fun n=>σ r n< W ∧ σ s n< H)).card:ℝ)-((core S (emb r s)).card:ℝ)|+
        |((core S (emb r s)).card:ℝ)-density r q*paperIntegral W H| := abs_sub_le _ _ _
    _ ≤ _ := (add_le_add hE hU).trans_eq (add_comm _ _)
end Zsqrt3Chen.HinzUnweightAPPoint

end
