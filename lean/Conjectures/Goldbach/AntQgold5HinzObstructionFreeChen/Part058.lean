import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part049
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part057
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part017
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part013
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.Calculus.MeanValue

section
namespace GoldbachDot.HinzMitsuiSiegelTaylor
open Set Complex
open scoped Classical NumberField ComplexOrder
open HinzVaughan HinzMitsuiAngle HinzMitsuiFiniteContinuation HinzAbelContinuation
  HinzMitsuiGridResidue HinzMitsuiNormGrouping HinzMitsuiUnweightedSector
  HinzGoldenEuler HinzPrincipalPole

theorem modulusCard_mul_real (I J : Ideal GI) :
    (modulusCard (I*J):ℝ)=(modulusCard I:ℝ)*(modulusCard J:ℝ) :=
  normI_mul I J

theorem finite_zero_mode_circle_box {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (Q : Ideal GI) [Finite (GI⧸Q)] (χ : MulChar (GI⧸Q) ℂ) (hχ : χ≠1)
    {w : ℂ} (hσ : (3/4:ℝ)≤w.re) (hW : ‖w‖≤13/4) :
    ‖continued (twistedCoeff ht hn hr χ 0) w‖≤256*(modulusCard Q:ℝ)^2 := by
  let m : ℝ := modulusCard Q
  have hm : 1≤m := by
    change (1:ℝ)≤(Nat.card (GI⧸Q):ℝ)
    exact_mod_cast (show 1≤Nat.card (GI⧸Q) from Nat.card_pos)
  have hD : finiteConstant Q 0=m^2+17*m := by simp [finiteConstant,m]
  have hDm : m^2+17*m≤18*m^2 := by nlinarith [mul_le_mul_of_nonneg_left hm (show 0≤m by linarith)]
  have hden : 0<w.re-1/2 := by linarith
  have hd : finiteConstant Q 0/(w.re-1/2)≤72*m^2 := by
    rw [hD]
    apply (div_le_iff₀ hden).mpr
    refine hDm.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left (show (1/4:ℝ)≤w.re-1/2 by linarith) (sq_nonneg m)]
  calc
    _ ≤ ‖w‖*(finiteConstant Q 0/(w.re-1/2)) :=
      finite_angular_bound ht hn hr Q χ hχ 0 (by linarith)
    _ ≤ ‖w‖*(72*m^2) := mul_le_mul_of_nonneg_left hd (norm_nonneg _)
    _ ≤ (13/4)*(72*m^2) := mul_le_mul_of_nonneg_right hW (by positivity)
    _ ≤ _ := by change _≤256*m^2; nlinarith [sq_nonneg m]

theorem circle_box_points {w : ℂ} (hw : w∈Metric.closedBall (2:ℂ) (5/4)) :
    (3/4:ℝ)≤w.re ∧ ‖w‖≤13/4 := by
  have hw' : ‖w-2‖≤5/4 := by simpa only [Metric.mem_closedBall,Complex.dist_eq] using hw
  have h1 : (2-w).re≤5/4 := (Complex.re_le_norm _).trans (by rwa [norm_sub_rev])
  simp only [sub_re,re_ofNat] at h1
  refine ⟨by linarith,?_⟩
  calc
    _ = ‖(w-2)+2‖ := by rw [sub_add_cancel]
    _ ≤ ‖w-2‖+‖(2:ℂ)‖ := norm_add_le _ _
    _ ≤ _ := by norm_num at *; linarith

theorem principal_circle_box {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    ∃ C : ℝ, 0<C ∧ ∀ w∈Metric.closedBall (2:ℂ) (5/4),‖regularPrincipal ht hn hr w‖≤C := by
  have hc : ContinuousOn (regularPrincipal ht hn hr) (Metric.closedBall (2:ℂ) (5/4)) :=
    (regularPrincipal_holomorphic ht hn hr).continuousOn.mono
      (fun w hw=>show (1/2:ℝ)<w.re from (by norm_num : (1/2:ℝ)<3/4).trans_le (circle_box_points hw).1)
  have hcompact := (isCompact_closedBall (2:ℂ) (5/4)).image_of_continuousOn
    (continuous_norm.comp_continuousOn hc)
  obtain ⟨C,hC⟩ := hcompact.bddAbove
  refine ⟨max 1 C,(show (0:ℝ)<1 by norm_num).trans_le (le_max_left _ _),?_⟩
  intro w hw
  exact (hC ⟨w,hw,rfl⟩).trans (le_max_right _ _)

noncomputable def fourRegular {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {I J : Ideal GI} (χ : MulChar (GI⧸I) ℂ) (ψ : MulChar (GI⧸J) ℂ) (z : ℂ) : ℂ :=
  (regularPrincipal ht hn hr z*continued (twistedCoeff ht hn hr χ 0) z)*
    (continued (twistedCoeff ht hn hr ψ 0) z*
      continued (twistedCoeff ht hn hr (commonProductChar χ ψ) 0) z)

 


theorem actual_reference_residue {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    ∃ C : ℝ, 0<C ∧ ∀ {I J : Ideal GI} [Finite (GI⧸I)] [Finite (GI⧸J)] [Finite (GI⧸(I*J))]
      (χ : MulChar (GI⧸I) ℂ) (ψ : MulChar (GI⧸J) ℂ)
      (hχ : χ (Ideal.Quotient.mk I (periodUnit:GI))=1)
      (hψ : ψ (Ideal.Quotient.mk J (periodUnit:GI))=1),
      χ^2=1 → ψ^2=1 → χ≠1 → ψ≠1 → commonProductChar χ ψ≠1 →
      ∀ δ : ℝ, 0<δ → δ≤1/8 →
        continued (twistedCoeff ht hn hr ψ 0) ((1-δ:ℝ):ℂ)=0 →
        δ/(2*(Real.exp (2*δ)*(20*(1+C*(modulusCard I:ℝ)^4*(modulusCard J:ℝ)^4))^(10*δ)))
          ≤ (fourRegular ht hn hr χ ψ 1).re := by
  obtain ⟨B,hB₀,hB⟩ := principal_circle_box ht hn hr
  refine ⟨8*B*256^3,by positivity,?_⟩
  intro I J _ _ _ χ ψ hχ hψ hχ₂ hψ₂ hχ0 hψ0 hprod δ hδ hδ' hzero
  let M := 8*B*256^3*(modulusCard I:ℝ)^4*(modulusCard J:ℝ)^4
  let H := fourRegular ht hn hr χ ψ
  have hHb (w : ℂ) (hw : w∈Metric.closedBall (2:ℂ) (5/4)) : ‖H w‖≤M/8 := by
    have ⟨hσ,hW⟩ := circle_box_points hw
    unfold H fourRegular
    simp only [norm_mul]
    calc
      _ ≤ (B*(256*(modulusCard I:ℝ)^2))*
          ((256*(modulusCard J:ℝ)^2)*(256*(modulusCard (I*J):ℝ)^2)) :=
        mul_le_mul
          (mul_le_mul (hB w hw) (finite_zero_mode_circle_box ht hn hr I χ hχ0 hσ hW)
            (norm_nonneg _) hB₀.le)
          (mul_le_mul (finite_zero_mode_circle_box ht hn hr J ψ hψ0 hσ hW)
            (finite_zero_mode_circle_box ht hn hr (I*J) _ hprod hσ hW) (norm_nonneg _) (by positivity))
          (by positivity) (by positivity)
      _ = _ := by rw [modulusCard_mul_real]; unfold M; ring
  have hM : 0≤M := by unfold M; positivity
  have hH : DifferentiableOn ℂ H {z : ℂ | (1/2:ℝ)<z.re} :=
    ((regularPrincipal_holomorphic ht hn hr).mul (finite_angular_holomorphic ht hn hr I χ hχ0 0)).mul
      ((finite_angular_holomorphic ht hn hr J ψ hψ0 0).mul
        (finite_angular_holomorphic ht hn hr (I*J) _ hprod 0))
  obtain ⟨a,ha,ha1,hA⟩ := actual_four_positive_series ht hn hr χ ψ hχ hψ hχ₂ hψ₂
  have hEq (w : ℂ) (hw : 1<w.re) : H w=(w-1)*LSeries a w := by
    unfold H fourRegular
    rw [regularPrincipal_agrees ht hn hr hw,
      finite_angular_agrees ht hn hr I χ hχ0 0 hw,
      finite_angular_agrees ht hn hr J ψ hψ0 0 hw,
      finite_angular_agrees ht hn hr (I*J) _ hprod 0 hw,
      HinzGoldenEulerBoundary.angularL, angularCoeff_tsum_eq ht hn hr 0 w hw, (hA w hw).LSeries_eq]
    ring
  have hCircle (w : ℂ) (hw : w∈Metric.sphere (0:ℂ) (5/4)) :
      ‖H (2-w)-H 1‖≤M/4 := by
    have hw' : ‖w‖=5/4 := by simpa [Metric.mem_sphere] using hw
    have hX : (2-w : ℂ)∈Metric.closedBall (2:ℂ) (5/4) := by
      rw [Metric.mem_closedBall,Complex.dist_eq,show (2-w)-2= -w by ring,norm_neg,hw']
    have hY : (1:ℂ)∈Metric.closedBall (2:ℂ) (5/4) := by
      rw [Metric.mem_closedBall,Complex.dist_eq,show (1:ℂ)-2= -1 by norm_num,norm_neg,norm_one]
      norm_num
    exact (norm_sub_le _ _).trans (by linarith [hHb _ hX,hHb _ hY])
  have hZ : (H (2-((1+δ:ℝ):ℂ))/(1-((1+δ:ℝ):ℂ))).re≤0 := by
    rw [show (2:ℂ)-((1+δ:ℝ):ℂ)=((1-δ:ℝ):ℂ) by push_cast; ring]
    unfold H fourRegular
    rw [hzero,zero_mul,mul_zero,zero_div,zero_re]
  have h := positive_dirichlet_residue_bound ha ha1 (fun w hw=>(hA w hw).LSeriesSummable)
    hH hEq (show 1<1+δ by linarith) (by linarith) hM hCircle hZ
  simpa only [add_sub_cancel_left] using h

end GoldbachDot.HinzMitsuiSiegelTaylor

end

section
namespace GoldbachDot.HinzMitsuiSiegelTaylor
open Set MeasureTheory Real
open HinzAbelContinuation

 



theorem continued_split_bound {a : ℕ→ℂ} {X C D : ℝ} {z : ℂ}
    (hX : 1<X) (hC : 0≤C) (hD : 0≤D)
    (hz : (3/4:ℝ)≤z.re) (hshift : (1-z.re)*log X≤1)
    (hA : ∀ x : ℝ, 1<x → ‖summatory a x‖≤C*x)
    (hB : ∀ x : ℝ, 1<x → ‖summatory a x‖≤D*Real.sqrt x) :
    ‖continued a z‖≤‖z‖*(Real.exp 1*(C*log X+4*D/Real.sqrt X)) := by
  let f (x : ℝ) := summatory a x*(x:ℂ)^(-(z+1))
  let g₁ (x : ℝ) := (C*Real.exp 1)*x⁻¹
  let g₂ (x : ℝ) := D*x^((1/2:ℝ)-z.re-1)
  let I₁ := Ioc (1:ℝ) X
  let I₂ := Ioi X
  let g (x : ℝ) := I₁.indicator g₁ x + I₂.indicator g₂ x
  have hX₀ : 0<X := zero_lt_one.trans hX
  have hlog (x : ℝ) (hx : 1<x) (hxX : x≤X) : x^(1-z.re)≤Real.exp 1 := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hx)]
    apply Real.exp_le_exp.mpr
    by_cases hn : 0≤1-z.re
    · exact (mul_comm (Real.log x) _ ▸ mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hxX) hn).trans hshift
    · nlinarith only [mul_nonpos_of_nonneg_of_nonpos (Real.log_nonneg hx.le) (le_of_not_ge hn)]
  have hg₁ : IntegrableOn g₁ I₁ := by
    have hc : ContinuousOn (fun x : ℝ=>x⁻¹) (Set.uIcc 1 X) :=
      continuousOn_id.inv₀ (by
        intro x hx
        rw [Set.uIcc_of_le hX.le] at hx
        exact (zero_lt_one.trans_le hx.1).ne')
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hX.le).mp
      (hc.intervalIntegrable (μ:=volume))).const_mul (C*Real.exp 1)
  have hg₂ : IntegrableOn g₂ I₂ := by
    exact (integrableOn_Ioi_rpow_of_lt (by linarith : (1/2:ℝ)-z.re-1 < -1) hX₀).const_mul D
  have hg₁' : Integrable (I₁.indicator g₁) := (integrable_indicator_iff measurableSet_Ioc).mpr hg₁
  have hg₂' : Integrable (I₂.indicator g₂) := (integrable_indicator_iff measurableSet_Ioi).mpr hg₂
  have hg : IntegrableOn g (Ioi (1:ℝ)) := (hg₁'.add hg₂').integrableOn
  have hf (x : ℝ) (hx : 1<x) : ‖f x‖≤g x := by
    have hx₀ : 0<x := zero_lt_one.trans hx
    dsimp only [f,g]
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx₀,Complex.neg_re,Complex.add_re,Complex.one_re]
    by_cases hxX : x≤X
    · rw [indicator_of_mem (show x∈I₁ from ⟨hx,hxX⟩),
        indicator_of_notMem (show x∉I₂ from not_lt.mpr hxX),add_zero]
      dsimp only [g₁]
      calc
        _ ≤ (C*x)*x^(-(z.re+1)) := mul_le_mul_of_nonneg_right (hA x hx) (by positivity)
        _ = C*x^(1-z.re)*x⁻¹ := by
          have he : x*x^(-(z.re+1))=x^(1-z.re)*x⁻¹ := calc
            _ = x^(1:ℝ)*x^(-(z.re+1)) := by rw [Real.rpow_one]
            _ = _ := by
              rw [←Real.rpow_neg_one,←Real.rpow_add hx₀,←Real.rpow_add hx₀]
              congr 1
              ring
          rw [mul_assoc,he,←mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hlog x hx hxX) hC) (by positivity)
    · rw [indicator_of_notMem (show x∉I₁ from fun hh=>hxX hh.2),
        indicator_of_mem (show x∈I₂ from lt_of_not_ge hxX),zero_add]
      dsimp only [g₂]
      calc
        _ ≤ (D*Real.sqrt x)*x^(-(z.re+1)) := mul_le_mul_of_nonneg_right (hB x hx) (by positivity)
        _ = _ := by rw [Real.sqrt_eq_rpow,mul_assoc,←Real.rpow_add hx₀]; ring_nf
  have int₁ : (∫ x in I₁,g₁ x) = C*Real.exp 1*Real.log X := by
    dsimp only [I₁,g₁]
    rw [integral_const_mul,←intervalIntegral.integral_of_le hX.le,
      integral_inv_of_pos zero_lt_one hX₀,div_one]
  have int₂ : (∫ x in I₂,g₂ x) = D*X^(1/2-z.re)/(z.re-1/2) := by
    dsimp only [I₂,g₂]
    rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith : (1/2:ℝ)-z.re-1 < -1) hX₀,
      show (1/2:ℝ)-z.re-1+1=1/2-z.re by ring,
      show (1/2:ℝ)-z.re=-(z.re-1/2) by ring, div_neg, neg_div, neg_neg]
    ring
  have intG : (∫ x in Ioi (1:ℝ),g x) = C*Real.exp 1*Real.log X+D*X^(1/2-z.re)/(z.re-1/2) := by
    unfold g
    rw [integral_add hg₁'.integrableOn hg₂'.integrableOn, setIntegral_indicator measurableSet_Ioc,
      setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (show I₁⊆Ioi (1:ℝ) from fun _ h=>h.1),
      inter_eq_right.mpr (show I₂⊆Ioi (1:ℝ) from fun _ h=>hX.trans h),int₁,int₂]
  have hXpow : X^(1/2-z.re)≤Real.exp 1/Real.sqrt X := by
    rw [show (1/2:ℝ)-z.re=1-z.re+(-(1/2)) by ring,
      Real.rpow_add hX₀,Real.rpow_neg hX₀.le,←Real.sqrt_eq_rpow,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hlog X hX le_rfl) (by positivity)
  have hden : 0<z.re-1/2 := by linarith
  have htail : D*X^(1/2-z.re)/(z.re-1/2)≤Real.exp 1*(4*D/Real.sqrt X) := by
    apply (div_le_iff₀ hden).mpr
    calc
      _ ≤ D*(Real.exp 1/Real.sqrt X) := mul_le_mul_of_nonneg_left hXpow hD
      _ = Real.exp 1*(4*D/Real.sqrt X)*(1/4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [continued_as_integral,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  change ‖∫ x in Ioi (1:ℝ),f x‖ ≤ _
  have hh := norm_integral_le_of_norm_le hg (ae_restrict_of_forall_mem measurableSet_Ioi hf)
  rw [intG] at hh
  exact hh.trans (by rw [mul_add]; linarith)

end GoldbachDot.HinzMitsuiSiegelTaylor

end

section
namespace GoldbachDot.HinzMitsuiSiegelTaylor
open Set Complex
open HinzVaughan HinzMitsuiAngle HinzMitsuiShifted HinzMitsuiFiniteContinuation
  HinzMitsuiFiniteEuler HinzMitsuiGridResidue HinzMitsuiNormGrouping
  HinzMitsuiUnweightedSector HinzMitsuiFiniteAngle HinzAbelContinuation HinzDivisorMoment
open scoped Classical BigOperators

theorem summatory_golden_linear {r s x : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hx : 1≤x) {Q : Ideal GI} [Finite (GI⧸Q)] (χ : MulChar (GI⧸Q) ℂ) (t : ℝ) :
    ‖summatory (twistedCoeff ht hn hr χ t) x‖≤(17+|idealDensity r s|)*x := by
  have hx₀ : 0≤x := zero_le_one.trans hx
  have hcount := sector_prefix_count ht hn hr hx (v:=1) zero_le_one le_rfl
  rw [sector_one ht hn hr hx₀,mul_one,abs_le] at hcount
  have hsq : Real.sqrt x≤x := (Real.sqrt_le_iff).mpr ⟨hx₀,by nlinarith⟩
  have habs := mul_le_mul_of_nonneg_right (le_abs_self (idealDensity r s)) hx₀
  rw [summatory_twisted ht hn hr hx₀]
  have hsum := norm_sum_le (bounded x) (twistedIdeal ht hn hr χ t)
  refine hsum.trans ((Finset.sum_le_card_nsmul _ _ _ (fun p _=>twistedIdeal_norm_le ht hn hr χ p)).trans ?_)
  simp only [nsmul_eq_mul,mul_one]
  nlinarith [hcount.2]

noncomputable def modulusLog (Q : Ideal GI) : ℝ :=
  1+Real.log ((modulusCard Q:ℝ)+2)

noncomputable def logNumerator (r s : ℝ) : ℝ :=
  8*Real.exp 1*(17+|idealDensity r s|+18)

theorem modulusLog_ge_one (Q : Ideal GI) : 1≤modulusLog Q := by
  have hn : (0:ℝ)≤modulusCard Q := Nat.cast_nonneg _
  have h:=Real.log_nonneg (by linarith : (1:ℝ)≤(modulusCard Q:ℝ)+2)
  unfold modulusLog
  linarith

theorem logNumerator_nonneg (r s : ℝ) : 0≤logNumerator r s := by
  unfold logNumerator
  positivity

theorem finite_zero_mode_log_bound {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (Q : Ideal GI) [Finite (GI⧸Q)] (χ : MulChar (GI⧸Q) ℂ) (hχ : χ≠1)
    {z : ℂ} (hz : (3/4:ℝ)≤z.re) (hzN : ‖z‖≤2)
    (hshift : 4*(1-z.re)*Real.log ((modulusCard Q:ℝ)+2)≤1) :
    ‖continued (twistedCoeff ht hn hr χ 0) z‖≤logNumerator r s*modulusLog Q := by
  let m : ℝ := modulusCard Q
  let L := Real.log (m+2)
  let C := 17+|idealDensity r s|
  let X := (m+2)^4
  have hm : 1≤m := by
    change (1:ℝ)≤(Nat.card (GI⧸Q):ℝ)
    exact_mod_cast (show 1≤Nat.card (GI⧸Q) from Nat.card_pos)
  have hX : 1<X := by
    dsimp [X]
    have h : 1<m+2 := by linarith
    simpa using pow_lt_pow_left₀ h zero_le_one (by decide : (4:ℕ)≠0)
  have hC : 0≤C := by dsimp [C]; positivity
  have hD : finiteConstant Q 0=m^2+17*m := by simp [finiteConstant,m]
  have hD₀ : 0≤finiteConstant Q 0 := by rw [hD]; positivity
  have hlogX : Real.log X=4*L := by simp [X,L,Real.log_pow]
  have hsq : Real.sqrt X=(m+2)^2 := by
    rw [show X=((m+2)^2)^2 by dsimp [X]; ring,Real.sqrt_sq (by positivity)]
  have hTail : 4*finiteConstant Q 0/Real.sqrt X≤72 := by
    rw [hD,hsq]
    apply (div_le_iff₀ (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_left hm (show 0≤17*m by positivity)
    nlinarith [sq_nonneg m]
  have hInside : 0≤C*Real.log X+4*finiteConstant Q 0/Real.sqrt X := by
    have hLX := Real.log_nonneg hX.le
    positivity
  have hAB := continued_split_bound hX hC hD₀ hz
    (show (1-z.re)*Real.log X≤1 by rw [hlogX]; linarith [hshift])
    (fun x hx=>summatory_golden_linear ht hn hr hx.le χ 0)
    (fun x hx=>twisted_sqrt_bound ht hn hr hx.le Q χ hχ 0)
  have hl : 0≤L := Real.log_nonneg (by linarith)
  refine hAB.trans ?_
  calc
    _ ≤ 2*(Real.exp 1*(C*Real.log X+4*finiteConstant Q 0/Real.sqrt X)) :=
      mul_le_mul_of_nonneg_right hzN (mul_nonneg (Real.exp_nonneg _) hInside)
    _ ≤ 2*(Real.exp 1*(C*(4*L)+72)) := by
      rw [hlogX]
      linarith [mul_le_mul_of_nonneg_left hTail (Real.exp_nonneg 1)]
    _ ≤ _ := by
      change _≤8*Real.exp 1*(C+18)*(1+L)
      have he : 0≤Real.exp 1 := Real.exp_nonneg 1
      nlinarith only [mul_nonneg he hC,mul_nonneg he hl]

theorem finite_zero_mode_value_at_one {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (Q : Ideal GI) [Finite (GI⧸Q)] (χ : MulChar (GI⧸Q) ℂ) (hχ : χ≠1) :
    ‖continued (twistedCoeff ht hn hr χ 0) 1‖≤logNumerator r s*modulusLog Q :=
  finite_zero_mode_log_bound ht hn hr Q χ hχ (by norm_num) (by norm_num) (by simp)

noncomputable def logRadius (Q : Ideal GI) : ℝ := (16*modulusLog Q)⁻¹

theorem logRadius_pos (Q : Ideal GI) : 0<logRadius Q := by
  unfold logRadius
  have := modulusLog_ge_one Q
  positivity

 

theorem finite_zero_mode_log_deriv_bound {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (Q : Ideal GI) [Finite (GI⧸Q)] (χ : MulChar (GI⧸Q) ℂ) (hχ : χ≠1)
    {z : ℂ} (hz : ‖z-1‖≤logRadius Q) :
    ‖deriv (continued (twistedCoeff ht hn hr χ 0)) z‖≤
      16*logNumerator r s*(modulusLog Q)^2 := by
  let R := logRadius Q
  let M := modulusLog Q
  have hM : 1≤M := modulusLog_ge_one Q
  have hM₀ : 0<M := by linarith
  have hR : 0<R := logRadius_pos Q
  have hRM : R*(16*M)=1 := inv_mul_cancel₀ (by positivity)
  have hRsmall : R≤1/16 := by nlinarith only [hRM, mul_le_mul_of_nonneg_left hM hR.le]
  have hnear (w : ℂ) (hw : ‖w-z‖≤R) : ‖w-1‖≤2*R := by
    rw [show w-1=(w-z)+(z-1) by ring]
    exact (norm_add_le _ _).trans (by linarith)
  have hRe (w : ℂ) (hw : ‖w-1‖≤2*R) : 1-w.re≤2*R := by
    have hw' : ‖(1:ℂ)-w‖≤2*R := by rwa [norm_sub_rev]
    simpa only [sub_re,one_re] using (Complex.re_le_norm (1-w)).trans hw' 
  have hSphere (w : ℂ) (hw : w∈Metric.sphere z R) :
      ‖continued (twistedCoeff ht hn hr χ 0) w‖ ≤ logNumerator r s*M := by
    have hw₁ : ‖w-z‖=R := by simpa only [Metric.mem_sphere,Complex.dist_eq] using hw
    have hw₂ := hnear w hw₁.le
    have hwRe := hRe w hw₂
    have hwσ : (3/4:ℝ)≤w.re := by linarith
    have hwN : ‖w‖≤2 := calc
      _ = ‖(w-1)+1‖ := by rw [sub_add_cancel]
      _ ≤ ‖w-1‖+‖(1:ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_one]; linarith
    have hL : 0≤Real.log ((modulusCard Q:ℝ)+2) :=
      Real.log_nonneg (by have h : 0≤(modulusCard Q:ℝ) := Nat.cast_nonneg _; linarith)
    have hLM : Real.log ((modulusCard Q:ℝ)+2)≤M := by
      change _≤1+_; linarith
    have hwshift : 4*(1-w.re)*Real.log ((modulusCard Q:ℝ)+2)≤1 := by
      calc
        _ ≤ 4*(2*R)*Real.log ((modulusCard Q:ℝ)+2) :=
          mul_le_mul_of_nonneg_right (by linarith) hL
        _ ≤ 4*(2*R)*M := mul_le_mul_of_nonneg_left hLM (by positivity)
        _ ≤ _ := by nlinarith
    exact finite_zero_mode_log_bound ht hn hr Q χ hχ hwσ hwN hwshift
  have hc : DiffContOnCl ℂ (continued (twistedCoeff ht hn hr χ 0)) (Metric.ball z R) := by
    apply ((finite_angular_holomorphic ht hn hr Q χ hχ 0).mono ?_).diffContOnCl
    intro w hw
    have hw' := Metric.closure_ball_subset_closedBall hw
    rw [Metric.mem_closedBall,Complex.dist_eq] at hw'
    have hh := hRe w (hnear w hw')
    change (1/2:ℝ)<w.re
    linarith
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hc hSphere
  refine h.trans_eq ?_
  change logNumerator r s*M/(16*M)⁻¹=_
  rw [div_inv_eq_mul]
  ring

end GoldbachDot.HinzMitsuiSiegelTaylor

end

section
namespace GoldbachDot.HinzMitsuiSiegelTaylor
open Set Complex
open scoped Topology
open HinzVaughan HinzMitsuiAngle HinzMitsuiFiniteContinuation HinzAbelContinuation

 

theorem finite_zero_distance_of_value {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (Q : Ideal GI) [Finite (GI⧸Q)] (χ : MulChar (GI⧸Q) ℂ) (hχ : χ≠1)
    {β : ℝ} (hβ : β≤1) (hclose : 1-β≤logRadius Q)
    (hzero : continued (twistedCoeff ht hn hr χ 0) (β:ℂ)=0) :
    ‖continued (twistedCoeff ht hn hr χ 0) 1‖ ≤
      (16*logNumerator r s*(modulusLog Q)^2)*(1-β) := by
  let f := continued (twistedCoeff ht hn hr χ 0)
  let B := Metric.closedBall (1:ℂ) (logRadius Q)
  let C := 16*logNumerator r s*(modulusLog Q)^2
  have hR₀ : 0<logRadius Q := logRadius_pos Q
  have hR : logRadius Q≤1/16 := by
    unfold logRadius
    rw [inv_le_comm₀ (mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (modulusLog_ge_one Q))) (by norm_num : (0:ℝ)<1/16)]
    simp only [inv_div,div_one]
    linarith [modulusLog_ge_one Q]
  have hu : IsOpen {w : ℂ | (1/2:ℝ)<w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hD (w : ℂ) (hw : w∈B) : DifferentiableAt ℂ f w := by
    have hh : ‖w-1‖≤logRadius Q := by simpa only [B,Metric.mem_closedBall,Complex.dist_eq] using hw
    have hrw := (Complex.re_le_norm (1-w)).trans (by rwa [norm_sub_rev] : ‖(1:ℂ)-w‖≤logRadius Q)
    simp only [sub_re,one_re] at hrw
    exact (finite_angular_holomorphic ht hn hr Q χ hχ 0).differentiableAt (hu.mem_nhds (by
      show (1/2:ℝ)<w.re
      linarith))
  have hB (w : ℂ) (hw : w∈B) : ‖deriv f w‖≤C := 
    finite_zero_mode_log_deriv_bound ht hn hr Q χ hχ
      (by simpa only [B,Metric.mem_closedBall,Complex.dist_eq] using hw)
  have hb : (β:ℂ)∈B := by
    dsimp only [B]
    rw [Metric.mem_closedBall,Complex.dist_eq,show (β:ℂ)-1=((β-1:ℝ):ℂ) by push_cast; ring,
      Complex.norm_real,Real.norm_of_nonpos (sub_nonpos.mpr hβ)]
    convert hclose using 1 <;> ring
  have h1 : (1:ℂ)∈B := Metric.mem_closedBall_self hR₀.le
  have hv := (convex_closedBall (1:ℂ) (logRadius Q)).norm_image_sub_le_of_norm_deriv_le hD hB hb h1
  rw [show f (β:ℂ)=0 from hzero,sub_zero,show 1-(β:ℂ)=((1-β:ℝ):ℂ) by push_cast; ring,
    Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hβ)] at hv
  exact hv

end GoldbachDot.HinzMitsuiSiegelTaylor

end

section
namespace GoldbachDot.HinzMitsuiSiegelTaylor
open Real
open HinzVaughan HinzMitsuiGridResidue

 

theorem log_mul_le_rpow {m b a : ℝ} (hm : 1≤m) (hb : 0≤b) (ha : 0<a) :
    1+log (m*b+2) ≤ (1+log (b+2)+a⁻¹)*m^a := by
  have hm₀ : 0<m := zero_lt_one.trans_le hm
  have hb₀ : 0<b+2 := by linarith
  have hp : 1≤m^a := Real.one_le_rpow hm ha.le
  have hlog := Real.log_le_rpow_div hm₀.le ha
  have hL : log (m*b+2)≤log m+log (b+2) := by
    rw [←Real.log_mul hm₀.ne' hb₀.ne']
    exact Real.log_le_log (by positivity) (by nlinarith)
  calc
    _ ≤ (1+log (b+2))+m^a/a := by linarith
    _ ≤ (1+log (b+2))*m^a+m^a/a := by
      have hc : 0≤1+log (b+2) := by
        have := Real.log_nonneg (show 1≤b+2 by linarith)
        linarith
      exact add_le_add (le_mul_of_one_le_right hc hp) le_rfl
    _ = _ := by ring

theorem log_modulus_mul_le_rpow (I J : Ideal GI) {a : ℝ} (ha : 0<a)
    (hI : 1≤(modulusCard I:ℝ)) :
    modulusLog (I*J)≤(1+log ((modulusCard J:ℝ)+2)+a⁻¹)*(modulusCard I:ℝ)^a := by
  unfold modulusLog
  rw [modulusCard_mul_real]
  exact log_mul_le_rpow hI (Nat.cast_nonneg _) ha

 

theorem residue_power_extract {m b δ : ℝ} (hm : 1≤m) (hb : 0≤b) (hδ : 0<δ) :
    (δ/(2*(exp (2*δ)*(20*(1+b))^(10*δ))))*m^(-(40*δ)) ≤
      δ/(2*(exp (2*δ)*(20*(1+b*m^4))^(10*δ))) := by
  have hm₀ : 0<m := zero_lt_one.trans_le hm
  let D := 2*(exp (2*δ)*(20*(1+b))^(10*δ))
  have hD : 0<D := by unfold D; positivity
  have hpow : (20*(1+b*m^4))^(10*δ)≤(20*(1+b))^(10*δ)*m^(40*δ) := by
    have h₄ : 1≤m^4 := one_le_pow₀ hm
    have hA : 20*(1+b*m^4)≤(20*(1+b))*m^4 := by nlinarith
    calc
      _ ≤ ((20*(1+b))*m^4)^(10*δ) := Real.rpow_le_rpow (by positivity) hA (by positivity)
      _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul hm₀.le]; congr 2 <;> ring
  have hden : 2*(exp (2*δ)*(20*(1+b*m^4))^(10*δ))≤D*m^(40*δ) := by
    dsimp only [D]
    have h := mul_le_mul_of_nonneg_left hpow (show 0≤2*exp (2*δ) by positivity)
    linarith
  change (δ/D)*m^(-(40*δ)) ≤ _
  rw [Real.rpow_neg hm₀.le, ← div_eq_mul_inv,div_div]
  exact div_le_div_of_nonneg_left hδ.le (by positivity) hden

 


theorem gap_of_lower_upper_power {m c C u δ a ε y : ℝ}
    (hm : 1≤m) (hc : 0<c) (hC : 0<C) (hy : 0≤y)
    (hε : 40*δ+3*a≤ε)
    (hlo : c*m^(-(40*δ))≤u) (hhi : u≤C*m^(3*a)*y) :
    (c/C)*m^(-ε)≤y := by
  have hm₀ : 0<m := zero_lt_one.trans_le hm
  have h := hlo.trans hhi
  rw [Real.rpow_neg hm₀.le, ←div_eq_mul_inv] at h
  have h1 := (div_le_iff₀ (Real.rpow_pos_of_pos hm₀ (40*δ))).mp h
  have h2 : c≤(C*m^(40*δ+3*a))*y := by
    rw [Real.rpow_add hm₀]
    convert h1 using 1 <;> ring
  rw [Real.rpow_neg hm₀.le,←div_eq_mul_inv,div_div]
  apply (div_le_iff₀ (by positivity)).mpr
  exact h2.trans (by
    have hM := Real.rpow_le_rpow_of_exponent_le hm hε
    convert mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM hy) hC.le using 1
    <;> ring)

end GoldbachDot.HinzMitsuiSiegelTaylor

end
