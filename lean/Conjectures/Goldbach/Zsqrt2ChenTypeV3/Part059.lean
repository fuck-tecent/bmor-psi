import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part058
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part016
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part057
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part017
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part051

section
namespace RootTwoDot.HinzMitsuiSiegelTaylor
open Set Complex
open scoped Classical NumberField ComplexOrder
open HinzVaughan HinzMitsuiAngle HinzMitsuiFiniteContinuation HinzAbelContinuation
  HinzMitsuiGridResidue HinzMitsuiNormGrouping HinzMitsuiUnweightedSector
  HinzGoldenEuler HinzPrincipalPole

theorem actual_reference_residue {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) :
    ∃ C : ℝ, 0<C ∧ ∀ {I J : Ideal GI} [Finite (GI⧸I)] [Finite (GI⧸J)] [Finite (GI⧸(I*J))]
      (χ : MulChar (GI⧸I) ℂ) (ψ : MulChar (GI⧸J) ℂ)
      (_hχ : χ (Ideal.Quotient.mk I (periodUnit:GI))=1)
      (_hψ : ψ (Ideal.Quotient.mk J (periodUnit:GI))=1),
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

end RootTwoDot.HinzMitsuiSiegelTaylor

end

section
namespace RootTwoDot.HinzMitsuiSiegelTaylor
open Real Complex
open HinzVaughan HinzMitsuiAngle HinzMitsuiFiniteContinuation HinzMitsuiGridResidue
  HinzAbelContinuation HinzPrincipalPole

set_option maxHeartbeats 1200000 in
theorem modulusLog_le_rpow (I : Ideal GI) {a : ℝ} (ha : 0<a)
    (hI : 1≤(modulusCard I:ℝ)) :
    modulusLog I≤(1+Real.log 3+a⁻¹)*(modulusCard I:ℝ)^a := by
  unfold modulusLog
  simpa only [mul_one,show (1:ℝ)+2=3 by norm_num] using
    log_mul_le_rpow hI (b:=1) zero_le_one ha

set_option maxHeartbeats 1200000 in
theorem logNumerator_pos (r s : ℝ) : 0<logNumerator r s := by unfold logNumerator; positivity

set_option maxHeartbeats 1200000 in
theorem far_gap {m a y : ℝ} (hm : 1≤m) (ha : 0<a)
    (h : (16*(1+Real.log (m+2)))⁻¹ ≤ y) :
    (16*(1+Real.log 3+a⁻¹))⁻¹ * m^(-a)≤y := by
  have hm₀ : 0<m := zero_lt_one.trans_le hm
  have hh : 1+Real.log (m+2)≤(1+Real.log 3+a⁻¹)*m^a := by
    simpa only [mul_one,show (1:ℝ)+2=3 by norm_num] using
      log_mul_le_rpow hm (b:=1) zero_le_one ha
  have hh₀ : 0<16*(1+Real.log (m+2)) := by
    have := Real.log_nonneg (show 1≤m+2 by linarith)
    linarith
  rw [Real.rpow_neg hm₀.le, ←mul_inv]
  exact (inv_le_inv₀ (by positivity) hh₀).mpr (by nlinarith) |>.trans h



set_option maxHeartbeats 1200000 in
theorem distinct_reference_gap {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    (J : Ideal GI) [Finite (GI⧸J)] (ψ : MulChar (GI⧸J) ℂ)
    (hψ : ψ (Ideal.Quotient.mk J (periodUnit:GI))=1) (hψ₂ : ψ^2=1) (hψ0 : ψ≠1)
    {δ a ε : ℝ} (hδ : 0<δ) (hδ' : δ≤1/8) (ha : 0<a) (hε : 40*δ+3*a≤ε)
    (hψzero : continued (twistedCoeff ht hn hr ψ 0) ((1-δ:ℝ):ℂ)=0) :
    ∃ c : ℝ, 0<c ∧ ∀ (I : Ideal GI) [Finite (GI⧸I)] [Finite (GI⧸(I*J))]
      (χ : MulChar (GI⧸I) ℂ) (_hχ : χ (Ideal.Quotient.mk I (periodUnit:GI))=1),
      χ^2=1 → χ≠1 → commonProductChar χ ψ≠1 →
      ∀ β : ℝ, β≤1 → 1-β≤logRadius I →
        continued (twistedCoeff ht hn hr χ 0) (β:ℂ)=0 →
        c*(modulusCard I:ℝ)^(-ε)≤1-β := by
  obtain ⟨D,hD,hres⟩ := actual_reference_residue ht hn hr
  let b := D*(modulusCard J:ℝ)^4
  have hb : 0≤b := by unfold b; positivity
  let c₀ := δ/(2*(Real.exp (2*δ)*(20*(1+b))^(10*δ)))
  have hc₀ : 0<c₀ := by unfold c₀; positivity
  let A := 1+Real.log 3+a⁻¹
  let B := 1+Real.log ((modulusCard J:ℝ)+2)+a⁻¹
  let N := logNumerator r s
  let P := 1+‖regularPrincipal ht hn hr 1‖
  let S := 1+‖continued (twistedCoeff ht hn hr ψ 0) 1‖
  let C := P*S*16*N^2*A^2*B
  have hA : 0<A := by unfold A; positivity
  have hB : 0<B := by
    unfold B
    have h := Real.log_nonneg (show 1≤(modulusCard J:ℝ)+2 by have hcard : (0:ℝ)≤modulusCard J := Nat.cast_nonneg _; linarith)
    positivity
  have hN : 0<N := logNumerator_pos r s
  have hC : 0<C := by unfold C P S; positivity
  refine ⟨c₀/C,div_pos hc₀ hC,?_⟩
  intro I _ _ χ hχ hχ₂ hχ0 hprod β hβ hclose hzero
  let m : ℝ := modulusCard I
  have hm : 1≤m := by
    change (1:ℝ)≤(Nat.card (GI⧸I):ℝ)
    exact_mod_cast (show 1≤Nat.card (GI⧸I) from Nat.card_pos)
  have hm₀ : 0<m := zero_lt_one.trans_le hm
  have hy : 0≤1-β := by linarith
  have hlo' : c₀*m^(-(40*δ)) ≤ (fourRegular ht hn hr χ ψ 1).re := by
    refine (residue_power_extract hm hb hδ).trans ?_
    unfold b m
    rw [show D*(modulusCard J:ℝ)^4*(modulusCard I:ℝ)^4 =
      D*(modulusCard I:ℝ)^4*(modulusCard J:ℝ)^4 by ring]
    exact hres χ ψ hχ hψ hχ₂ hψ₂ hχ0 hψ0 hprod δ hδ hδ' hψzero
  have hLI := modulusLog_le_rpow I ha hm
  have hLP := log_modulus_mul_le_rpow I J ha hm
  have hder : ‖continued (twistedCoeff ht hn hr χ 0) 1‖≤16*N*(A*m^a)^2*(1-β) := by
    refine (finite_zero_distance_of_value ht hn hr I χ hχ0 hβ hclose hzero).trans ?_
    apply mul_le_mul_of_nonneg_right _ hy
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [modulusLog_ge_one I]) hLI _)
      (by positivity)
  have hval : ‖continued (twistedCoeff ht hn hr (commonProductChar χ ψ) 0) 1‖≤N*(B*m^a) :=
    (finite_zero_mode_value_at_one ht hn hr (I*J) _ hprod).trans
      (mul_le_mul_of_nonneg_left hLP hN.le)
  have hhi : (fourRegular ht hn hr χ ψ 1).re≤C*m^(3*a)*(1-β) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [fourRegular]
    simp only [norm_mul]
    calc
      _ ≤ (P*(16*N*(A*m^a)^2*(1-β)))*(S*(N*(B*m^a))) :=
        mul_le_mul
          (mul_le_mul (by dsimp [P]; linarith) hder (norm_nonneg _) (by unfold P; positivity))
          (mul_le_mul (by dsimp [S]; linarith) hval (norm_nonneg _) (by unfold S; positivity))
          (by positivity) (by positivity)
      _ = _ := by
        unfold C
        have hp2 : m^(2*a)=(m^a)^2 := by
          rw [mul_comm 2 a,Real.rpow_mul hm₀.le]
          exact Real.rpow_natCast _ 2
        rw [show 3*a=2*a+a by ring, Real.rpow_add hm₀, hp2]
        ring
  exact gap_of_lower_upper_power hm hc₀ hC hy hε hlo' hhi

end RootTwoDot.HinzMitsuiSiegelTaylor

end

section
namespace RootTwoDot.HinzMitsuiFiniteLine
open HinzGoldenEulerBoundary HinzGoldenPrincipalGrowth HinzMitsuiUnweightedSector
open HinzVaughan HinzMitsuiShifted HinzAbelContinuation HinzMitsuiFiniteContinuation
open HinzMitsuiSquaredExtension HinzMitsuiFiniteBoundary
open Filter Asymptotics Set Complex
open scoped Topology



theorem finite_mode_ne_zero_on_one {r s t : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    (Q : Ideal GI) [Finite (GI ⧸ Q)] (hQ : Q≠⊥) (ψ : MulChar (GI ⧸ Q) ℂ) (hψ : ψ≠1)
    (hcompat : ψ (Ideal.Quotient.mk Q (HinzMitsuiAngle.periodUnit : GI))*wave t 1=1)
    (ht₀ : t≠0) (y : ℝ) :
    continued (twistedCoeff ht hn hr ψ t) (1+I*(y:ℂ)) ≠ 0 := by
  let F := continued (twistedCoeff ht hn hr ψ t)
  obtain ⟨H,hHhol,hHagree⟩ := squared_series_extension ht hn hr Q hQ ψ hcompat ht₀
  let z (x : ℝ) : ℂ := (x:ℂ)+I*(y:ℂ)
  let w (x : ℝ) : ℂ := (x:ℂ)+2*I*(y:ℂ)
  let L := 𝓝[>] (1:ℝ)
  have hzre (x) : (z x).re = x := by simp [z,Complex.mul_re]
  have hwre (x) : (w x).re = x := by simp [w,Complex.mul_re]
  have hpos : ∀ᶠ x in L, 1 < x := eventually_mem_nhdsWithin
  have hz : Tendsto z L (𝓝 (z 1)) := by
    have hc : Continuous z := by unfold z; fun_prop
    exact hc.continuousAt.continuousWithinAt
  have hw : Tendsto w L (𝓝 (w 1)) := by
    have hc : Continuous w := by unfold w; fun_prop
    exact hc.continuousAt.continuousWithinAt
  have hopen : IsOpen {a : ℂ | (1:ℝ)/2 < a.re} := isOpen_lt continuous_const Complex.continuous_re
  have hFd : DifferentiableAt ℂ F (z 1) :=
    (finite_angular_holomorphic ht hn hr Q ψ hψ t).differentiableAt
      (hopen.mem_nhds (by norm_num [hzre]))
  have hHd : DifferentiableAt ℂ H (w 1) :=
    hHhol.differentiableAt
      (hopen.mem_nhds (by norm_num [hwre]))
  intro hzero
  have hF0 : F (z 1) = 0 := by simpa [F,z] using hzero
  have hF' := hFd.isBigO_sub.comp_tendsto hz
  have hF : (fun x => F (z x)) =O[L] (fun x => x-1) := by
    have hnorm : (fun x => ‖z x-z 1‖) = (fun x => ‖x-1‖) := by
      funext x
      have he : z x-z 1 = ((x-1:ℝ):ℂ) := by unfold z; push_cast; ring
      rw [he,Complex.norm_real,Real.norm_eq_abs]
    rw [← isBigO_norm_right, ← hnorm]
    simpa [Function.comp_def,hF0] using hF'.norm_right
  have hH : (fun x => H (w x)) =O[L] (fun _ => (1:ℝ)) :=
    (hHd.continuousAt.tendsto.comp hw).isBigO_one ℝ
  have hP : (fun x : ℝ => angularL ht hn hr 0 (x:ℂ)) =O[L] (fun x => (x-1)⁻¹) := by
    apply IsBigO.of_bound (2*(17+|idealDensity r s|))
    filter_upwards [hpos,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (1:ℝ)<2))] with x hx hx2
    have hxp : 0 < x-1 := by linarith
    have hpos' : 0 ≤ (17+|idealDensity r s|)/(x-1) := by positivity
    have hxle : x ≤ (2:ℝ) := le_of_lt (mem_Iio.mp hx2)
    have h := (principal_bound ht hn hr hx).trans (mul_le_mul_of_nonneg_right hxle hpos')
    simp only [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hxp.le)]
    convert h using 1; ring
  have hprod := ((hP.pow 3).mul (hF.pow 4)).mul hH
  have hsimple : (fun x : ℝ => ((x-1)⁻¹)^3 * (x-1)^4 * 1) =ᶠ[L] (fun x => x-1) := by
    filter_upwards [hpos] with x hx
    have h : x-1≠0 := sub_ne_zero.mpr hx.ne'
    field_simp
  have hsmall := hprod.congr' (EventuallyEq.rfl) hsimple
  have hlimit : Tendsto (fun x : ℝ => angularL ht hn hr 0 (x:ℂ)^3 * F (z x)^4 * H (w x)) L (𝓝 0) := by
    apply hsmall.trans_tendsto
    have hc : Continuous (fun x : ℝ => x-1) := by fun_prop
    have hh : Tendsto (fun x : ℝ => x-1) L (𝓝 ((1:ℝ)-1)) := hc.continuousAt.continuousWithinAt
    simpa only [sub_self] using hh
  have hnlim := hlimit.norm
  have hlt : ∀ᶠ x : ℝ in L, ‖angularL ht hn hr 0 (x:ℂ)^3 * F (z x)^4 * H (w x)‖ < 1 :=
    hnlim.eventually (Iio_mem_nhds (by norm_num : ‖(0:ℂ)‖ < (1:ℝ)))
  obtain ⟨x,hx,hxs⟩ := (hpos.and hlt).exists
  have h1 : F (z x)=LSeries (twistedCoeff ht hn hr ψ t) (z x) :=
    finite_angular_agrees ht hn hr Q ψ hψ t (by simpa [hzre] using hx)
  have h2 : H (w x)=LSeries (twistedCoeff ht hn hr (ψ^2) (2*t)) (w x) :=
    hHagree (w x) (by simpa [hwre] using hx)
  rw [h1,h2] at hxs
  exact (not_lt_of_ge (finite_boundary_three_four_one ht hn hr Q ψ hcompat hx y)) hxs

end RootTwoDot.HinzMitsuiFiniteLine

end

section
namespace RootTwoDot.HinzMitsuiFiniteBoundaryComplete
open Set Filter Complex
open scoped Topology
open HinzVaughan HinzMitsuiAngle HinzMitsuiShifted HinzAbelContinuation
  HinzMitsuiFiniteContinuation HinzMitsuiHeatContinuation HinzMitsuiGridResidue
  HinzMitsuiRealNonvanishing HinzMitsuiZeroAngleLine HinzMitsuiZeroAnglePrincipal
  HinzMitsuiFiniteLine



theorem zero_mode_heat_eq_abel {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    (Q : Ideal GI) [Finite (GI ⧸ Q)] (ψ : MulChar (GI ⧸ Q) ℂ) (hψ : ψ≠1)
    (hp : ψ (Ideal.Quotient.mk Q (periodUnit:GI))=1) :
    EqOn (mellinContinuation (twistedCoeff ht hn hr ψ 0)) (continued (twistedCoeff ht hn hr ψ 0))
      {z : ℂ | (1:ℝ)/2<z.re} := by
  let : NeZero (modulusCard Q) := ⟨(Nat.card_pos : 0<Nat.card (GI ⧸ Q)).ne'⟩
  let U := {z : ℂ | (1:ℝ)/2<z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ U := convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear _
  have hM : DifferentiableOn ℂ (mellinContinuation (twistedCoeff ht hn hr ψ 0)) U :=
    (zero_frequency_mellin_holomorphic ht hn hr Q ψ hψ hp).mono
      (fun z hz ↦ by exact (by norm_num : (0:ℝ)<1/2).trans hz)
  have hA : DifferentiableOn ℂ (continued (twistedCoeff ht hn hr ψ 0)) U :=
    finite_angular_holomorphic ht hn hr Q ψ hψ 0
  have hV : IsOpen {z : ℂ | 1<z.re} := isOpen_lt continuous_const Complex.continuous_re
  have he : ∀ᶠ z : ℂ in 𝓝 (2:ℂ), z∈{z : ℂ | 1<z.re} :=
    hV.mem_nhds (by norm_num)
  exact (hM.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
    (hA.analyticOnNhd hU) hconv.isPreconnected (z₀:=(2:ℂ)) (by norm_num [U])
    (he.mono fun z hz ↦ (zero_frequency_mellin_agrees ht hn hr ψ hz).trans
      (finite_angular_agrees ht hn hr Q ψ hψ 0 hz).symm)

theorem quadratic_abel_nonzero_at_one {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    (Q : Ideal GI) [Finite (GI ⧸ Q)] (ψ : MulChar (GI ⧸ Q) ℂ)
    (hψ : ψ≠1) (hψ₂ : ψ^2=1) (hp : ψ (Ideal.Quotient.mk Q (periodUnit:GI))=1) :
    continued (twistedCoeff ht hn hr ψ 0) 1≠0 := by
  let : NeZero (modulusCard Q) := ⟨(Nat.card_pos : 0<Nat.card (GI ⧸ Q)).ne'⟩
  rw [← zero_mode_heat_eq_abel ht hn hr Q ψ hψ hp (by norm_num :
    (1:ℂ)∈{z : ℂ | (1:ℝ)/2<z.re})]
  exact quadratic_nonzero_at_one ht hn hr Q ψ hψ hψ₂ hp



theorem finite_mode_ne_zero_on_one_all {r s t : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    (Q : Ideal GI) [Finite (GI ⧸ Q)] (hQ : Q≠⊥) (ψ : MulChar (GI ⧸ Q) ℂ) (hψ : ψ≠1)
    (hcompat : ψ (Ideal.Quotient.mk Q (periodUnit:GI))*wave t 1=1)
    (y : ℝ) : continued (twistedCoeff ht hn hr ψ t) (1+I*(y:ℂ))≠0 := by
  by_cases ht₀ : t=0
  · subst t
    have hp : ψ (Ideal.Quotient.mk Q (periodUnit:GI))=1 := by simpa [wave] using hcompat
    by_cases hψ₂ : ψ^2=1
    · by_cases hy : y=0
      · simpa [hy] using quadratic_abel_nonzero_at_one ht hn hr Q ψ hψ hψ₂ hp
      · exact zero_angular_quadratic_ne_zero_off_real ht hn hr Q hQ ψ hψ hψ₂ hp hy
    · exact zero_angular_ne_zero_on_one_of_square_nonprincipal ht hn hr Q hQ ψ hp hψ₂ y
  · exact finite_mode_ne_zero_on_one ht hn hr Q hQ ψ hψ hcompat ht₀ y

end RootTwoDot.HinzMitsuiFiniteBoundaryComplete

end

section
namespace RootTwoDot.HinzMitsuiSiegelTaylor
open Set Filter
open scoped Classical NumberField Topology BigOperators
open HinzVaughan HinzMitsuiAngle HinzMitsuiShifted HinzMitsuiFiniteContinuation
  HinzAbelContinuation HinzMitsuiFiniteEuler HinzMitsuiPrincipalDeletion
  HinzMitsuiFiniteRemoval HinzMitsuiFiniteBoundaryComplete HinzMitsuiRealLocalPositivity
  HinzGoldenEuler HinzGoldenEulerBoundary HinzMitsuiNormGrouping

local instance : Fact (¬ IsSquare (QuadraticAlgebra.discr (1 : ℚ) 2)) :=
  HinzBridge.ratDiscrFact
local instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

noncomputable def charLocalFactor {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    {I : Ideal GI} (χ : MulChar (GI⧸I) ℂ) (p : PS) (z : ℂ) : ℂ :=
  1-twistedIdeal ht hn hr χ 0 (fromHeight p)*(Ideal.absNorm p.asIdeal:ℂ)^(-z)

noncomputable def charCutoff {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    {I : Ideal GI} (χ : MulChar (GI⧸I) ℂ) (Q : Ideal GI) (z : ℂ) : ℂ :=
  ∏ p∈badHeight Q,charLocalFactor ht hn hr χ p z

theorem charLocalFactor_ne_zero {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    {I : Ideal GI} [Finite (GI⧸I)] (χ : MulChar (GI⧸I) ℂ)
    (p : PS) {z : ℂ} (hz : 0<z.re) :
    charLocalFactor ht hn hr χ p z≠0 := by
  have hp2 := HinzBadPrimePowers.two_le_prime_norm (fromHeight_prime p)
  rw [normI_eq_absNorm] at hp2
  change (2:ℝ)≤Ideal.absNorm (toGoldenIdeals p.asIdeal) at hp2
  rw [transport_absNorm] at hp2
  have hpN : (1:ℝ)<Ideal.absNorm p.asIdeal := by linarith
  have hpow : ‖(Ideal.absNorm p.asIdeal:ℂ)^(-z)‖<1 := by
    rw [←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hpN),Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hpN (neg_neg_of_pos hz)
  have hh : ‖twistedIdeal ht hn hr χ 0 (fromHeight p)*(Ideal.absNorm p.asIdeal:ℂ)^(-z)‖<1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (twistedIdeal_norm_le ht hn hr χ _)).trans_lt hpow
  intro h
  unfold charLocalFactor at h
  have he := congrArg norm (sub_eq_zero.mp h)
  rw [norm_one] at he
  linarith

theorem charCutoff_ne_zero {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    {I : Ideal GI} [Finite (GI⧸I)] (χ : MulChar (GI⧸I) ℂ)
    (Q : Ideal GI) {z : ℂ} (hz : 0<z.re) :
    charCutoff ht hn hr χ Q z≠0 := by
  exact Finset.prod_ne_zero_iff.mpr fun p _=>charLocalFactor_ne_zero ht hn hr χ p hz

theorem charCutoff_differentiable {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    {I : Ideal GI} (χ : MulChar (GI⧸I) ℂ) (Q : Ideal GI) :
    Differentiable ℂ (charCutoff ht hn hr χ Q) := by
  apply Differentiable.fun_finsetProd
  intro p _
  have hp : (Ideal.absNorm p.asIdeal:ℂ)≠0 := by
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr p.ne_bot
  exact (differentiable_const _).sub
    ((differentiable_const _).mul (differentiable_id.neg.const_cpow (Or.inl hp)))

theorem local_values_eq_of_principal_product {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    {I J : Ideal GI} (hIJ : I*J≠⊥) (χ : MulChar (GI⧸I) ℂ) (ψ : MulChar (GI⧸J) ℂ)
    (hχ₂ : χ^2=1) (hprod : commonProductChar χ ψ=1)
    (p : PS) (hp : p∉badHeight (I*J)) :
    twistedIdeal ht hn hr χ 0 (fromHeight p)=twistedIdeal ht hn hr ψ 0 (fromHeight p) := by
  have hp' : ¬(fromHeight p∣I*J) := fun h=>hp ((mem_badHeight hIJ).mpr h)
  have he := twistedIdeal_zero_product ht hn hr χ ψ (fromHeight p)
  rw [hprod,principal_local_twist ht hn hr hIJ (fromHeight_prime p) (k:=0) (by norm_num),
    ite_eq_right hp',mode_zero ht hn hr (fromHeight_prime p).ne_zero] at he
  have hc := quadratic_ideal_value ht hn hr χ hχ₂ (fromHeight p)
  dsimp only at hc
  rcases hc with h | h | h
  · rw [h,zero_mul] at he
    exact (one_ne_zero he).elim
  · rw [h,one_mul] at he
    rw [h,←he]
  · rw [h,neg_one_mul] at he
    rw [h,he,neg_neg]



theorem principal_product_cutoff_euler_eq {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    {I J : Ideal GI} [Finite (GI⧸I)] [Finite (GI⧸J)] (hIJ : I*J≠⊥)
    (χ : MulChar (GI⧸I) ℂ) (ψ : MulChar (GI⧸J) ℂ) (hχ0 : χ≠1) (hψ0 : ψ≠1)
    (hχ : χ (Ideal.Quotient.mk I (periodUnit:GI))=1)
    (hψ : ψ (Ideal.Quotient.mk J (periodUnit:GI))=1)
    (hχ₂ : χ^2=1) (hprod : commonProductChar χ ψ=1) {z : ℂ} (hz : 1<z.re) :
    continued (twistedCoeff ht hn hr χ 0) z*charCutoff ht hn hr χ (I*J) z =
      continued (twistedCoeff ht hn hr ψ 0) z*charCutoff ht hn hr ψ (I*J) z := by
  let cχ (p : PS) := if p∈badHeight (I*J) then charLocalFactor ht hn hr χ p z else 1
  let cψ (p : PS) := if p∈badHeight (I*J) then charLocalFactor ht hn hr ψ p z else 1
  have hCχ : HasProd cχ (charCutoff ht hn hr χ (I*J) z) := by
    have hh : HasProd cχ (∏ p∈badHeight (I*J),cχ p) :=
      hasProd_prod_of_ne_finset_one (fun p hp=>ite_eq_right hp)
    have he : (∏ p∈badHeight (I*J),cχ p)=charCutoff ht hn hr χ (I*J) z :=
      Finset.prod_congr rfl fun p hp=>ite_eq_left hp
    exact he ▸ hh
  have hCψ : HasProd cψ (charCutoff ht hn hr ψ (I*J) z) := by
    have hh : HasProd cψ (∏ p∈badHeight (I*J),cψ p) :=
      hasProd_prod_of_ne_finset_one (fun p hp=>ite_eq_right hp)
    have he : (∏ p∈badHeight (I*J),cψ p)=charCutoff ht hn hr ψ (I*J) z :=
      Finset.prod_congr rfl fun p hp=>ite_eq_left hp
    exact he ▸ hh
  have hLχ := finiteAngular_hasProd ht hn hr I χ hχ0 (t:=0) (by simp [hχ,wave]) z hz
  have hLψ := finiteAngular_hasProd ht hn hr J ψ hψ0 (t:=0) (by simp [hψ,wave]) z hz
  have hLχ' := hLχ.mul hCχ
  have hLψ' := hLψ.mul hCψ
  apply HasProd.unique hLχ'
  refine hLψ'.congr_fun (fun p=>?_ )
  change (charLocalFactor ht hn hr χ p z)⁻¹*cχ p =
    (charLocalFactor ht hn hr ψ p z)⁻¹*cψ p
  by_cases hp : p∈badHeight (I*J)
  · simp only [cχ,cψ,ite_eq_left hp,
      inv_mul_cancel₀ (charLocalFactor_ne_zero ht hn hr χ p (zero_lt_one.trans hz)),
      inv_mul_cancel₀ (charLocalFactor_ne_zero ht hn hr ψ p (zero_lt_one.trans hz))]
  · simp only [cχ,cψ,ite_eq_right hp,mul_one,charLocalFactor,
      local_values_eq_of_principal_product ht hn hr hIJ χ ψ hχ₂ hprod p hp]





theorem principal_product_zero_iff {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    {I J : Ideal GI} [Finite (GI⧸I)] [Finite (GI⧸J)] (hIJ : I*J≠⊥)
    (χ : MulChar (GI⧸I) ℂ) (ψ : MulChar (GI⧸J) ℂ) (hχ0 : χ≠1) (hψ0 : ψ≠1)
    (hχ : χ (Ideal.Quotient.mk I (periodUnit:GI))=1)
    (hψ : ψ (Ideal.Quotient.mk J (periodUnit:GI))=1)
    (hχ₂ : χ^2=1) (hprod : commonProductChar χ ψ=1) {z : ℂ} (hz : (1/2:ℝ)<z.re) :
    continued (twistedCoeff ht hn hr χ 0) z=0 ↔
      continued (twistedCoeff ht hn hr ψ 0) z=0 := by
  let U := {z : ℂ | (1:ℝ)/2<z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ U := convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear _
  have hf := (finite_angular_holomorphic ht hn hr I χ hχ0 0).mul
    (charCutoff_differentiable ht hn hr χ (I*J)).differentiableOn
  have hg := (finite_angular_holomorphic ht hn hr J ψ hψ0 0).mul
    (charCutoff_differentiable ht hn hr ψ (I*J)).differentiableOn
  have hV : IsOpen {z : ℂ | 1<z.re} := isOpen_lt continuous_const Complex.continuous_re
  have he : ∀ᶠ w : ℂ in 𝓝 (2:ℂ), w∈{w : ℂ | 1<w.re} := hV.mem_nhds (by norm_num)
  have hEq := (hf.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd hU) hconv.isPreconnected (z₀:=(2:ℂ)) (by norm_num [U])
    (he.mono fun w hw=>principal_product_cutoff_euler_eq ht hn hr hIJ χ ψ hχ0 hψ0 hχ hψ hχ₂ hprod hw)
  have hE : continued (twistedCoeff ht hn hr χ 0) z*charCutoff ht hn hr χ (I*J) z =
      continued (twistedCoeff ht hn hr ψ 0) z*charCutoff ht hn hr ψ (I*J) z :=
    hEq (show z∈U from hz)
  have hz₀ : 0<z.re := by linarith
  have hzeroχ : continued (twistedCoeff ht hn hr χ 0) z*charCutoff ht hn hr χ (I*J) z=0 ↔
      continued (twistedCoeff ht hn hr χ 0) z=0 := by
    rw [mul_eq_zero]
    simp [charCutoff_ne_zero ht hn hr χ (I*J) hz₀]
  have hzeroψ : continued (twistedCoeff ht hn hr ψ 0) z*charCutoff ht hn hr ψ (I*J) z=0 ↔
      continued (twistedCoeff ht hn hr ψ 0) z=0 := by
    rw [mul_eq_zero]
    simp [charCutoff_ne_zero ht hn hr ψ (I*J) hz₀]
  rw [←hzeroχ,←hzeroψ,hE]




theorem principal_product_fixed_gap {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    (J : Ideal GI) [Finite (GI⧸J)] (ψ : MulChar (GI⧸J) ℂ) (hψ0 : ψ≠1)
    (hψ₂ : ψ^2=1) (hψ : ψ (Ideal.Quotient.mk J (periodUnit:GI))=1) :
    ∃ δ : ℝ, 0<δ ∧ ∀ (I : Ideal GI) [Finite (GI⧸I)] (_hIJ : I*J≠⊥)
      (χ : MulChar (GI⧸I) ℂ) (_hχ0 : χ≠1) (_hχ₂ : χ^2=1)
      (_hχ : χ (Ideal.Quotient.mk I (periodUnit:GI))=1),
      commonProductChar χ ψ=1 → ∀ z : ℂ, (1/2:ℝ)<z.re → ‖z-1‖<δ →
      continued (twistedCoeff ht hn hr χ 0) z≠0 := by
  have hU : IsOpen {z : ℂ | (1/2:ℝ)<z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hCont : ContinuousAt (continued (twistedCoeff ht hn hr ψ 0)) 1 :=
    (finite_angular_holomorphic ht hn hr J ψ hψ0 0).continuousOn.continuousAt
      (hU.mem_nhds (by norm_num))
  obtain ⟨δ,hδ,hNZ⟩ := Metric.eventually_nhds_iff.mp
    (hCont.eventually_ne (quadratic_abel_nonzero_at_one ht hn hr J ψ hψ0 hψ₂ hψ))
  refine ⟨δ,hδ,?_⟩
  intro I _ hIJ χ hχ0 hχ₂ hχ hprod z hz hclose hzero
  apply hNZ (y:=z) (by simpa only [Complex.dist_eq] using hclose)
  exact (principal_product_zero_iff ht hn hr hIJ χ ψ hχ0 hψ0 hχ hψ hχ₂ hprod hz).mp hzero

end RootTwoDot.HinzMitsuiSiegelTaylor

end

section
namespace RootTwoDot.HinzMitsuiSiegelTaylor
open HinzVaughan HinzMitsuiAngle HinzMitsuiFiniteContinuation HinzMitsuiGridResidue
  HinzAbelContinuation






theorem golden_real_siegel_zero_separation {r s : ℝ}
    (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) {ε : ℝ} (hε : 0<ε) :
    ∃ c : ℝ, 0<c ∧ ∀ (Q : Ideal GI) (_hQ : Q≠⊥) [Finite (GI⧸Q)]
      (χ : MulChar (GI⧸Q) ℂ), χ≠1 → χ^2=1 →
      χ (Ideal.Quotient.mk Q (periodUnit:GI))=1 →
      ∀ β : ℝ, (1/2:ℝ)<β → β<1 →
        continued (twistedCoeff ht hn hr χ 0) (β:ℂ)=0 →
        c*(modulusCard Q:ℝ)^(-ε)≤1-β := by
  classical
  let a := ε/6
  let d := min (1/8:ℝ) (ε/80)
  have ha : 0<a := by unfold a; positivity
  have hd : 0<d := lt_min (by norm_num) (by positivity)
  have hdp : d≤1/8 := min_le_left _ _
  have hde : d≤ε/80 := min_le_right _ _
  have hpow (Q : Ideal GI) [Finite (GI⧸Q)] : (1:ℝ)≤modulusCard Q := by
    change (1:ℝ)≤(Nat.card (GI⧸Q):ℝ)
    exact_mod_cast (show 1≤Nat.card (GI⧸Q) from Nat.card_pos)
  have hpow₁ (Q : Ideal GI) [Finite (GI⧸Q)] : (modulusCard Q:ℝ)^(-ε)≤1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (hpow Q) (by linarith)
  have hpow₀ (Q : Ideal GI) : 0≤(modulusCard Q:ℝ)^(-ε) := by positivity
  by_cases href : ∃ (δ : ℝ), 0<δ ∧ δ<d ∧ ∃ (J : Ideal GI), J≠⊥ ∧
      ∃ ψ : MulChar (GI⧸J) ℂ, ψ≠1 ∧ ψ^2=1 ∧
        ψ (Ideal.Quotient.mk J (periodUnit:GI))=1 ∧
        continued (twistedCoeff ht hn hr ψ 0) ((1-δ:ℝ):ℂ)=0
  · obtain ⟨δ,hδ,hδd,J,hJ,ψ,hψ0,hψ₂,hψ,hψzero⟩ := href
    let : Finite (GI⧸J) := Ring.HasFiniteQuotients.finiteQuotient hJ
    obtain ⟨cs,hs,hSame⟩ := principal_product_fixed_gap ht hn hr J ψ hψ0 hψ₂ hψ
    have hδε : 40*δ+3*a≤ε := by unfold a; linarith
    obtain ⟨cd,hcd,hDist⟩ := distinct_reference_gap ht hn hr J ψ hψ hψ₂ hψ0 hδ
      (hδd.le.trans hdp) ha hδε hψzero
    let cf := (16*(1+Real.log 3+ε⁻¹))⁻¹
    have hcf : 0<cf := by unfold cf; positivity
    let c := min cs (min cd cf)
    have hc : 0<c := lt_min hs (lt_min hcd hcf)
    refine ⟨c,hc,?_⟩
    intro Q hQ _ χ hχ0 hχ₂ hχ β hβ₀ hβ hzero
    by_cases hp : commonProductChar χ ψ=1
    · have hsep : cs≤1-β := by
        by_contra! hnear
        apply hSame Q (mul_ne_zero hQ hJ) χ hχ0 hχ₂ hχ hp (β:ℂ) (by simpa using hβ₀) _ hzero
        rw [show (β:ℂ)-1=((β-1:ℝ):ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonpos (sub_nonpos.mpr hβ.le)]
        linarith
      exact (mul_le_of_le_one_right hc.le (hpow₁ Q)).trans ((min_le_left _ _).trans hsep)
    · by_cases hclose : 1-β≤logRadius Q
      · let : Finite (GI⧸(Q*J)) := Ring.HasFiniteQuotients.finiteQuotient (mul_ne_zero hQ hJ)
        have hz := hDist Q χ hχ hχ₂ hχ0 hp β hβ.le hclose hzero
        exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
          (hpow₀ Q)).trans hz
      · have hz := far_gap (hpow Q) hε
          (show logRadius Q≤1-β from (lt_of_not_ge hclose).le)
        exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
          (hpow₀ Q)).trans hz
  · refine ⟨d,hd,?_⟩
    intro Q hQ _ χ hχ0 hχ₂ hχ β hβ₀ hβ hzero
    have hsep : d≤1-β := by
      by_contra! hnear
      apply href
      refine ⟨1-β,by linarith,hnear,Q,hQ,χ,hχ0,hχ₂,hχ,?_⟩
      simpa only [sub_sub_cancel] using hzero
    exact (mul_le_of_le_one_right hd.le (hpow₁ Q)).trans hsep

end RootTwoDot.HinzMitsuiSiegelTaylor

end
