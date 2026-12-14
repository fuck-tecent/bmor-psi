import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part013
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part044
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part020

section
namespace GoldbachDot.HinzMitsuiRealLocalPositivity
open HinzVaughan HinzMitsuiAngle HinzMitsuiModes HinzMitsuiShifted
open scoped Classical BigOperators ComplexOrder

private theorem zero_geom (n : ℕ) : (∑ j∈Finset.range (n+1),(0:ℂ)^j)=1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,zero_pow (Nat.succ_ne_zero n),add_zero]

theorem quadratic_ideal_value {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {Q : Ideal GI} (ψ : MulChar (GI ⧸ Q) ℂ) (hψ : ψ^2=1) (p : Ideal GI) :
    let u:=twistedIdeal ht hn hr ψ 0 p
    u=0 ∨ u=1 ∨ u= -1 := by
  by_cases hp : p=⊥
  · subst p; simp [twistedIdeal]
  · simpa [twistedIdeal,hp,twistedValue,wave] using
      (MulChar.isQuadratic_iff_sq_eq_one.mpr hψ) (Ideal.Quotient.mk Q (canonicalGenerator ht hn hr p hp))

 


theorem quadratic_local_positive {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {Q : Ideal GI} (ψ : MulChar (GI ⧸ Q) ℂ) (hψ : ψ^2=1) (p : Ideal GI) (n : ℕ) :
    (0 ≤ ∑ j∈Finset.range (n+1), (twistedIdeal ht hn hr ψ 0 p)^j) ∧
    (Even n → 1 ≤ ∑ j∈Finset.range (n+1), (twistedIdeal ht hn hr ψ 0 p)^j) := by
  rcases quadratic_ideal_value ht hn hr ψ hψ p with h | h | h
  · rw [h,zero_geom]; exact ⟨zero_le_one,fun _=>le_rfl⟩
  · rw [h]
    simp only [one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    exact ⟨Nat.cast_nonneg _,fun _=>by exact_mod_cast Nat.succ_pos n⟩
  · rw [h,neg_one_geom_sum]
    constructor
    · split_ifs <;> first | exact le_rfl | exact zero_le_one
    · intro hn
      have hn' : ¬Even (n+1) := by
        intro h; obtain ⟨a,ha⟩ := hn; obtain ⟨b,hb⟩ := h; omega
      simp [hn']

end GoldbachDot.HinzMitsuiRealLocalPositivity

end

section
namespace GoldbachDot.HinzMitsuiRealQuadraticStrip
open Complex Set Filter HinzEulerDerivative HinzEulerSlopePositivity
open HinzFiniteSlope HinzGoldenSlope HinzGoldenEuler HinzGoldenEulerBoundary
open HinzVaughan HinzMitsuiAngle HinzMitsuiShifted HinzMitsuiRealLocalPositivity
open scoped Topology NumberField Classical

local instance : Fact (¬ IsSquare (QuadraticAlgebra.discr (1 : ℚ) 1)) :=
  ⟨fun h => HinzBridge.discr_not_square (Rat.isSquare_intCast_iff.mp (by convert h using 1; norm_num
    [QuadraticAlgebra.discr_def]))⟩
local instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

theorem real_localSlope {n x u : ℝ} (hn : 0<n) :
    (localSlope n (u:ℂ) (x:ℂ)).re =
      -(Real.log n)*(u*n^(-x))/(1-u*n^(-x)) := by
  unfold localSlope localPower
  rw [Real.rpow_def_of_pos hn]
  have he : (Real.log n:ℂ)*(-x:ℝ) = -(x:ℂ)*(Real.log n:ℂ) := by push_cast; ring
  rw [←he,←Complex.ofReal_mul,←Complex.ofReal_neg,←Complex.ofReal_exp]
  simp only [←Complex.ofReal_mul,←Complex.ofReal_sub,←Complex.ofReal_neg,←Complex.ofReal_one,
    ←Complex.ofReal_div,Complex.ofReal_re]

theorem signed_local_pair {n x : ℝ} (hn : 2≤n) (hx : 1<x) {u : ℂ}
    (hu : u=0 ∨ u=1 ∨ u= -1) :
    (localSlope n 1 (x:ℂ)).re+(localSlope n u (x:ℂ)).re≤0 := by
  have hn₀ : 0<n := by linarith
  have hn₁ : 1<n := by linarith
  let a := n^(-x)
  have ha : 0≤a := Real.rpow_nonneg hn₀.le _
  have ha' : a<1 := Real.rpow_lt_one_of_one_lt_of_neg hn₁ (by linarith)
  have hlog : 0≤Real.log n := Real.log_nonneg hn₁.le
  have H (v : ℝ) : (localSlope n (v:ℂ) (x:ℂ)).re = -(Real.log n)*(v*a)/(1-v*a) :=
    real_localSlope hn₀
  have h0 : (localSlope n 1 (x:ℂ)).re≤0 := by
    rw [←Complex.ofReal_one,H,one_mul]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlog) ha)
      (by linarith)
  rcases hu with rfl | rfl | rfl
  · rw [←Complex.ofReal_zero,H,zero_mul,mul_zero,zero_div,add_zero]
    exact h0
  · linarith
  · rw [←Complex.ofReal_one,H,←Complex.ofReal_neg,H]
    simp only [one_mul,neg_one_mul,sub_neg_eq_add,neg_mul_neg]
    have hu := div_le_div_of_nonneg_left (mul_nonneg hlog ha) (show 0<1-a by linarith)
      (show 1-a≤1+a by linarith)
    rw [neg_mul,neg_div]
    linarith

theorem weight_logderiv_euler_explicit {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (w : Ideal GI→ℂ) (hm : ∀ I J, w (I*J)=w I*w J) (h1 : w ⊤=1) (h0 : w ⊥=0)
    (hw : ∀ I, ‖w I‖≤1) {z : ℂ} (hz : 1<z.re) :
    logDeriv (idealL w) z = ∑' p : PS, localSlope (N p) (w (toGoldenIdeals p.asIdeal)) z := by
  rw [←logDeriv_euler N (fun p : PS=>w (toGoldenIdeals p.asIdeal)) N_ge_two (fun _=>hw _)
    (N_summable ht hn hr) hz]
  apply Filter.EventuallyEq.eq_of_nhds
  apply logDeriv_congr_nhds
  have hU : IsOpen {s : ℂ | 1<s.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hU.mem_nhds (show z∈{s : ℂ | 1<s.re} from hz)] with a ha
  exact weight_logEuler_eq ht hn hr w hm h1 h0 hw ha

theorem principal_logderiv_euler_explicit {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {z : ℂ} (hz : 1<z.re) :
    logDeriv (angularL ht hn hr 0) z = ∑' p : PS, localSlope (N p) 1 z := by
  rw [←logDeriv_euler N (fun _ : PS=>(1:ℂ)) N_ge_two (by simp) (N_summable ht hn hr) hz]
  apply Filter.EventuallyEq.eq_of_nhds
  apply logDeriv_congr_nhds
  have hU : IsOpen {s : ℂ | 1<s.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hU.mem_nhds (show z∈{s : ℂ | 1<s.re} from hz)] with a ha
  rw [angularL_logEuler_eq ht hn hr 0 ha]
  have h (p : PS) : W ht hn hr 0 p=1 := mode_zero ht hn hr (hj p)
  simp only [h]

 

theorem real_weight_pair_sign {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (w : Ideal GI→ℂ) (hm : ∀ I J, w (I*J)=w I*w J) (h1 : w ⊤=1) (h0 : w ⊥=0)
    (hw : ∀ I, ‖w I‖≤1) (hs : ∀ I, w I=0 ∨ w I=1 ∨ w I= -1) {x : ℝ} (hx : 1<x) :
    (logDeriv (angularL ht hn hr 0) (x:ℂ)).re+
      (logDeriv (idealL w) (x:ℂ)).re≤0 := by
  have hx' : 1<(x:ℂ).re := by simpa using hx
  let V (p : PS) := w (toGoldenIdeals p.asIdeal)
  rw [principal_logderiv_euler_explicit ht hn hr hx',
    weight_logderiv_euler_explicit ht hn hr w hm h1 h0 hw hx']
  have hs0 := (summable_localSlope_norm N (fun _ : PS=>(1:ℂ)) N_ge_two
    (by simp) (N_summable ht hn hr) hx').of_norm
  have hs1 := (summable_localSlope_norm N V N_ge_two (fun _=>hw _)
    (N_summable ht hn hr) hx').of_norm
  rw [re_tsum hs0,re_tsum hs1,←((hasSum_re hs0.hasSum).summable.tsum_add (hasSum_re hs1.hasSum).summable)]
  exact tsum_nonpos (fun p=>signed_local_pair (N_ge_two p) hx (hs _))

end GoldbachDot.HinzMitsuiRealQuadraticStrip

end

section
namespace GoldbachDot.HinzMitsuiRealQuadraticStrip
open Complex Set Filter HinzEulerDerivative HinzEulerSlopePositivity
open HinzFiniteSlope HinzGoldenSlope HinzGoldenEuler HinzGoldenEulerBoundary
open HinzVaughan HinzMitsuiAngle HinzMitsuiShifted HinzMitsuiRealLocalPositivity
open scoped Topology NumberField Classical

set_option maxHeartbeats 1600000 in
local instance : Fact (¬ IsSquare (QuadraticAlgebra.discr (1 : ℚ) 1)) :=
  ⟨fun h => HinzBridge.discr_not_square (Rat.isSquare_intCast_iff.mp (by convert h using 1; norm_num
    [QuadraticAlgebra.discr_def]))⟩
set_option maxHeartbeats 1600000 in
local instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

 


set_option maxHeartbeats 1600000 in
theorem mixed_local_341 {a : ℝ} (ha : 0≤a) (ha' : a<1) {u θ : ℂ}
    (hu : u=0 ∨ u=1 ∨ u= -1) (hθ : ‖θ‖=1) :
    0≤3*((a:ℂ)/(1-a)).re+
      4*((a:ℂ)*(u*θ)/(1-(a:ℂ)*(u*θ))).re+
      ((a:ℂ)*θ^2/(1-(a:ℂ)*θ^2)).re := by
  rcases hu with rfl | rfl | rfl
  · have hp : ‖(a:ℂ)*θ^2‖=a := by
      rw [norm_mul,Complex.norm_of_nonneg ha,norm_pow,hθ,one_pow,mul_one]
    have hden : 1-a≤‖1-(a:ℂ)*θ^2‖ := calc
      _ = ‖(1:ℂ)‖-‖(a:ℂ)*θ^2‖ := by rw [norm_one,hp]
      _ ≤ _ := norm_sub_norm_le _ _
    have hnorm : ‖(a:ℂ)*θ^2/(1-(a:ℂ)*θ^2)‖≤a/(1-a) := by
      rw [norm_div,hp]
      exact div_le_div_of_nonneg_left ha (by linarith) hden
    have hRe : -(((a:ℂ)*θ^2/(1-(a:ℂ)*θ^2)).re)≤a/(1-a) :=
      (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hnorm)
    have hh : ((a:ℂ)/(1-a)).re=a/(1-a) := by
      rw [←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_div,Complex.ofReal_re]
    simp only [zero_mul, mul_zero,zero_div,zero_re,add_zero,hh]
    linarith [div_nonneg ha (show 0≤1-a by linarith)]
  · simpa only [one_mul] using local_geometric_three_four_one ha ha' (hθ.le)
  · simpa only [neg_one_mul,neg_sq] using
      (local_geometric_three_four_one ha ha' (ζ:= -θ) (by rw [norm_neg,hθ]))

 

set_option maxHeartbeats 1600000 in
theorem real_mixed_341 {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (w : Ideal GI→ℂ) (hm : ∀ I J, w (I*J)=w I*w J) (h1 : w ⊤=1) (h0 : w ⊥=0)
    (hw : ∀ I, ‖w I‖≤1) (hs : ∀ I, w I=0 ∨ w I=1 ∨ w I= -1) {x : ℝ} (hx : 1<x) (y : ℝ) :
    3*(logDeriv (angularL ht hn hr 0) (x:ℂ)).re+
      4*(logDeriv (idealL w) ((x:ℂ)+I*(y:ℂ))).re+
      (logDeriv (angularL ht hn hr 0) ((x:ℂ)+2*I*(y:ℂ))).re≤0 := by
  let z₁ : ℂ := (x:ℂ)+I*(y:ℂ)
  let z₂ : ℂ := (x:ℂ)+2*I*(y:ℂ)
  let V (p : PS) := w (toGoldenIdeals p.asIdeal)
  have hx₀ : 1<(x:ℂ).re := by simpa using hx
  have hx₁ : 1<z₁.re := by simpa [z₁,mul_re] using hx
  have hx₂ : 1<z₂.re := by simpa [z₂,mul_re] using hx
  change 3*(logDeriv (angularL ht hn hr 0) (x:ℂ)).re+
      4*(logDeriv (idealL w) z₁).re+(logDeriv (angularL ht hn hr 0) z₂).re≤0
  rw [principal_logderiv_euler_explicit ht hn hr hx₀,
    weight_logderiv_euler_explicit ht hn hr w hm h1 h0 hw hx₁,
    principal_logderiv_euler_explicit ht hn hr hx₂]
  have hs0 := (summable_localSlope_norm N (fun _ : PS=>(1:ℂ)) N_ge_two
    (by simp) (N_summable ht hn hr) hx₀).of_norm
  have hs1 := (summable_localSlope_norm N V N_ge_two (fun _=>hw _)
    (N_summable ht hn hr) hx₁).of_norm
  have hs2 := (summable_localSlope_norm N (fun _ : PS=>(1:ℂ)) N_ge_two
    (by simp) (N_summable ht hn hr) hx₂).of_norm
  rw [re_tsum hs0,re_tsum hs1,re_tsum hs2,←tsum_mul_left,←tsum_mul_left]
  have hs01 := ((hasSum_re hs0.hasSum).summable.mul_left 3)
  have hs11 := ((hasSum_re hs1.hasSum).summable.mul_left 4)
  rw [←hs01.tsum_add hs11,←(hs01.add hs11).tsum_add (hasSum_re hs2.hasSum).summable]
  apply tsum_nonpos
  intro p
  let A := (N p)^(-x)
  let θ := exp (-(I*(y:ℂ))*(Real.log (N p):ℂ))
  let l := Real.log (N p)
  have hp : 1<N p := by linarith [N_ge_two p]
  have hp0 : 0<N p := zero_lt_one.trans hp
  have hθ : ‖θ‖=1 := by simp [θ,norm_exp,mul_re]
  have ha : 0≤A := Real.rpow_nonneg hp0.le _
  have ha' : A<1 := Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith)
  have hl : 0≤l := Real.log_nonneg hp.le
  have u0 : localPower (N p) 1 (x:ℂ)=(A:ℂ) := by
    rw [localPower,one_mul,show A=Real.exp (Real.log (N p)*(-x)) from Real.rpow_def_of_pos hp0 (-x),
      Complex.ofReal_exp]
    congr 1; push_cast; ring
  have u1 : localPower (N p) (V p) z₁=(A:ℂ)*(V p*θ) := by
    have h := u0
    rw [localPower,one_mul] at h
    simp only [localPower,z₁,neg_add,add_mul,exp_add,θ]
    rw [h]
    ring
  have u2 : localPower (N p) 1 z₂=(A:ℂ)*θ^2 := by
    have h := u0
    rw [localPower,one_mul] at h
    simp only [localPower,z₂,neg_add,add_mul,exp_add,one_mul,θ]
    have he : -(2*I*(y:ℂ))*(Real.log (N p):ℂ) =
      (2:ℕ)* (-(I*(y:ℂ))*(Real.log (N p):ℂ)) := by push_cast; ring
    rw [h,he,exp_nat_mul]
  have e0 : (localSlope (N p) 1 (x:ℂ)).re = -l*((A:ℂ)/(1-A)).re := by
    simp [localSlope,u0,l,div_eq_mul_inv,Complex.mul_re]
    ring
  have e1 : (localSlope (N p) (V p) z₁).re =
      -l*((A:ℂ)*(V p*θ)/(1-(A:ℂ)*(V p*θ))).re := by
    simp [localSlope,u1,l,div_eq_mul_inv,Complex.mul_re]
    ring
  have e2 : (localSlope (N p) 1 z₂).re = -l*((A:ℂ)*θ^2/(1-(A:ℂ)*θ^2)).re := by
    simp [localSlope,u2,l,div_eq_mul_inv,Complex.mul_re]
    ring
  change 3*(localSlope _ 1 (x:ℂ)).re+4*(localSlope _ (V p) z₁).re+
    (localSlope _ 1 z₂).re≤0
  rw [e0,e1,e2]
  have h := mul_nonneg hl (mixed_local_341 ha ha' (hs (toGoldenIdeals p.asIdeal)) hθ)
  linarith only [h]

end GoldbachDot.HinzMitsuiRealQuadraticStrip

end

section
namespace GoldbachDot.HinzWeightedDiskData
open Complex Metric Set HinzGoldenSlope HinzFiniteSlope
open scoped Classical
noncomputable section

 

structure Data (w : Ideal HinzVaughan.GI → ℂ) (D : ℝ) where
  F : ℂ → ℂ
  holomorphic : DifferentiableOn ℂ F {z : ℂ | (1:ℝ)/2 < z.re}
  agrees : ∀ z : ℂ, 1<z.re → F z=idealL w z
  growth : ∀ z : ℂ, (1:ℝ)/2<z.re → ‖F z‖≤‖z‖*(D/(z.re-1/2))
  Dpos : 1≤D

noncomputable def disk (F : ℂ → ℂ) (y : ℝ) (w : ℂ) : ℂ := F (w+(2+I*(y:ℂ)))

noncomputable def majorant (D y : ℝ) : ℝ := 10*D*(4+|y|)

noncomputable def error (D y : ℝ) : ℝ :=
  HinzHorizontalZeroBound.diskConstant*(Real.log (majorant D y) +
    (∑' p : PS, (N p)^(-2:ℝ)) + 1)

theorem majorant_ge_one {D y : ℝ} (hD : 1≤D) : 1≤majorant D y := by
  unfold majorant
  have h2 : (4:ℝ)≤4+|y| := by linarith [abs_nonneg y]
  have h := mul_le_mul hD h2 (by norm_num) (by positivity)
  nlinarith

theorem error_nonneg {D y : ℝ} (hD : 1≤D) : 0≤error D y := by
  unfold error
  have hlog := Real.log_nonneg (majorant_ge_one (y:=y) hD)
  have hsum : 0≤(∑' p : PS,(N p)^(-2:ℝ)) :=
    tsum_nonneg fun p => Real.rpow_nonneg (by linarith [N_ge_two p]) _
  exact mul_nonneg HinzHorizontalZeroBound.diskConstant_pos.le (by linarith)

theorem disk_analytic {w : Ideal HinzVaughan.GI → ℂ} {D : ℝ} (E : Data w D) (y : ℝ) :
    AnalyticOnNhd ℂ (disk E.F y) (closedBall 0 (7/5)) := by
  have hcmp (z : ℂ) (hz : ‖z‖ < 3/2) : (1:ℝ)/2 < (z+(2+I*(y:ℂ))).re := by
    have hle := (neg_le_abs z.re).trans (abs_re_le_norm z)
    simp [Complex.mul_re]
    linarith
  have hdf : DifferentiableOn ℂ (disk E.F y) (ball 0 (3/2)) := by
    unfold disk
    apply E.holomorphic.comp ((differentiable_id).add_const _).differentiableOn
    intro z hz
    exact hcmp z (mem_ball_zero_iff.mp hz)
  exact (hdf.analyticOnNhd isOpen_ball).mono (closedBall_subset_ball (by norm_num))

theorem disk_bound {w : Ideal HinzVaughan.GI → ℂ} {D : ℝ} (E : Data w D) (y : ℝ)
    {u : ℂ} (hu : u∈closedBall 0 (7/5)) : ‖disk E.F y u‖ ≤ majorant D y := by
  let z : ℂ := u+(2+I*(y:ℂ))
  have hw : ‖u‖≤7/5 := mem_closedBall_zero_iff.mp hu
  have hzr : z.re = u.re+2 := by simp [z,Complex.mul_re]
  have hre : (1:ℝ)/10 ≤ z.re-1/2 := by
    have hle := (neg_le_abs u.re).trans (abs_re_le_norm u)
    linarith
  have hz : ‖z‖≤4+|y| := by
    have h1 : ‖2+I*(y:ℂ)‖ ≤ 2+|y| := by
      simpa [norm_mul,Complex.norm_real,Real.norm_eq_abs] using norm_add_le (2:ℂ) (I*(y:ℂ))
    have h := (norm_add_le u (2+I*(y:ℂ))).trans (add_le_add hw h1)
    dsimp [z]
    linarith
  have h := E.growth z (by linarith)
  calc
    _ ≤ ‖z‖ *(D/(z.re-1/2)) := h
    _ ≤ (4+|y|)*(D/(1/10:ℝ)) := by
      have hp : 0≤D := by linarith [E.Dpos]
      exact mul_le_mul hz (div_le_div_of_nonneg_left hp (by norm_num) hre)
        (div_nonneg hp (by linarith)) (by positivity)
    _ = _ := by unfold majorant; ring

theorem disk_right_agrees {w : Ideal HinzVaughan.GI → ℂ} {D : ℝ} (E : Data w D)
    (y : ℝ) {z : ℂ} (hz : -1<z.re) :
    disk E.F y z = idealL w (z+(2+I*(y:ℂ))) := by
  apply E.agrees
  simp [Complex.mul_re]
  linarith

end
end GoldbachDot.HinzWeightedDiskData

end

section
namespace GoldbachDot.HinzMitsuiRealQuadraticStrip
open Complex Set Metric MeromorphicOn HinzGoodCircle HinzLocalZeroSum HinzHorizontalZeroBound
open scoped Classical BigOperators

theorem horizontal_logderiv_full_zeros {f : ℂ → ℂ} {B : ℝ}
    (hB : 1≤B) (hf : AnalyticOnNhd ℂ f (closedBall 0 (7/5)))
    (hM : ∀ z∈closedBall (0:ℂ) (7/5), ‖f z‖≤B) (h0 : f 0≠0)
    (hNo : ∀ z∈closedBall (0:ℂ) (7/5), -1<z.re → f z≠0) :
    ∃ S : Finset ℂ, (∀ a∈S, a.re≤ -1 ∧ 0 ≤ divisor f (ball (0:ℂ) (7/5)) a) ∧
      ∃ d : ℂ → ℤ,
      (∀ a∈S, 1≤d a) ∧
      (∀ a : ℂ, ‖a‖≤6/5 → f a=0 → a∈S) ∧
      ∀ x : ℝ, |x|≤1 → -1<x →
        -(logDeriv f (x:ℂ)).re ≤ diskConstant*(Real.log (B/‖f 0‖)+1) -
          ∑ a ∈ S, (d a:ℝ)*(((x:ℂ)-a)⁻¹).re := by
  obtain ⟨R,hRl,hRu,hn⟩ := exists_radius_avoiding_zeros
    (a:=6/5) (b:=13/10) (by norm_num) (by norm_num) (by norm_num) hf h0
  have hfR := hf.mono (closedBall_subset_closedBall (by linarith : R≤(7/5:ℝ)))
  obtain ⟨S,hs,he⟩ := local_log_deriv_decomposition
    (r:=1) (R:=R) (R':=7/5) (by norm_num) (by linarith) (by linarith) hB hf hM h0 hn
  let d := divisor f (ball (0:ℂ) R)
  have hs_ball (a : ℂ) (ha : a∈S) : a∈ball (0:ℂ) R := d.supportWithinDomain ((hs a).mp ha)
  have hsball' (a : ℂ) (ha : a∈S) : a∈closedBall (0:ℂ) (7/5) := by
    exact closedBall_subset_closedBall (by linarith : R≤(7/5:ℝ))
      (ball_subset_closedBall (hs_ball a ha))
  have hzle (a : ℂ) (ha : a∈S) : a.re ≤ -1 := by
    by_contra! h
    have hza := hNo a (hsball' a ha) h
    have hnf := (hfR a (ball_subset_closedBall (hs_ball a ha))).meromorphicNFAt
    have hh := hnf.meromorphicOrderAt_eq_zero_iff.mpr hza
    exact (hs a).mp ha (by
      rw [divisor_apply (hfR.meromorphicOn.mono_set ball_subset_closedBall) (hs_ball a ha),hh]
      simp)
  have hpos (a : ℂ) (ha : a∈S) : 1≤d a := by
    have hn' : d a≠0 := (hs a).mp ha
    have hp : 0≤d a := (hfR.mono ball_subset_closedBall).divisor_nonneg a
    omega
  refine ⟨S,(fun a ha => ⟨hzle a ha,(hf.mono ball_subset_closedBall).divisor_nonneg a⟩),
    d,hpos,?_,?_⟩
  · intro a ha hzero
    have hab : a∈ball 0 R := mem_ball_zero_iff.mpr (ha.trans_lt hRl)
    have ho0 : meromorphicOrderAt f 0 = 0 :=
      (hfR 0 (mem_closedBall_self (by linarith))).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr h0
    have hzB := ball_subset_closedBall hab
    have hb := (mem_closedBall_self (by linarith) : (0:ℂ)∈closedBall 0 R)
    have hh := (hfR.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall_mem
      ⟨⟨0,hb⟩,(convex_closedBall (0:ℂ) R).isPreconnected⟩).mp ⟨0,hb,by simp [ho0]⟩
    apply (hs _).mpr
    rw [divisor_apply (hfR.meromorphicOn.mono_set ball_subset_closedBall) hab]
    intro h
    rw [WithTop.untop₀_eq_zero] at h
    exact ((hfR _ hzB).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp
      (h.resolve_right (hh _ hzB))) hzero
  · intro x hx hxp
    have hz : ‖(x:ℂ)‖≤1 := by simpa [Complex.norm_real,Real.norm_eq_abs] using hx
    have hxin : (x:ℂ)∈closedBall 0 (7/5) := mem_closedBall_zero_iff.mpr (hz.trans (by norm_num))
    have hxn := hNo _ hxin (by simpa using hxp)
    have h := he (x:ℂ) hz hxn
    let A := Real.log (B/‖f 0‖)
    have hA : 0≤A := Real.log_nonneg ((le_div_iff₀ (norm_pos_iff.mpr h0)).mpr
      (by simpa using hM 0 (mem_closedBall_self (by norm_num))))
    have hJ : Real.log (14/13:ℝ) ≤ Real.log ((7/5)/R) := by
      apply Real.log_le_log (by norm_num)
      apply (le_div_iff₀ (by linarith : 0<R)).mpr
      linarith
    have hJpos : 0<Real.log (14/13:ℝ) := Real.log_pos (by norm_num)
    have hδ : (1/5:ℝ) ≤ R-1 := by linarith
    have hn1 : 8*(A+1)*R/(R-1)^2 ≤ 260*(A+1) := by
      have hδ2 : (1/5:ℝ)^2 ≤ (R-1)^2 := pow_le_pow_left₀ (by norm_num) hδ _
      calc
        _ ≤ 8*(A+1)*(13/10)/(1/5:ℝ)^2 :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRu.le (by positivity)) (by positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) (by norm_num) hδ2)
        _ = _ := by ring
    have hn2 : A/Real.log ((7/5)/R)/(R-1) ≤ 5/Real.log (14/13)*(A+1) := by
      have ha1 : A/Real.log ((7/5)/R) ≤ A/Real.log (14/13) :=
        div_le_div_of_nonneg_left hA hJpos hJ
      calc
        _ ≤ (A/Real.log (14/13:ℝ))/(1/5) :=
          (div_le_div_of_nonneg_right ha1 (by linarith)).trans
            (div_le_div_of_nonneg_left (by positivity) (by norm_num) hδ)
        _ ≤ ((A+1)/Real.log (14/13:ℝ))/(1/5) := by gcongr; linarith
        _ = _ := by ring
    have ho := h.trans (add_le_add hn1 hn2)
    have hc : 260*(A+1)+5/Real.log (14/13:ℝ)*(A+1)=diskConstant*(A+1) := by
      unfold diskConstant
      ring
    rw [hc] at ho
    have hre := (neg_le_abs ((logDeriv f (x:ℂ) - ∑ a ∈ S, (d a:ℂ)*((x:ℂ)-a)⁻¹).re)).trans
      ((abs_re_le_norm _).trans ho)
    simp only [Complex.sub_re,Complex.re_sum,Complex.mul_re,Complex.intCast_re,
      Complex.intCast_im,zero_mul,sub_zero] at hre
    linarith only [hre]

end GoldbachDot.HinzMitsuiRealQuadraticStrip

end
