import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series05
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series07
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series21
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series25
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series33
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series42
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series43
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series46
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log

-- Adapted for this bundle from SuperPolyChar2.Part63S86CaseTwoIntegrated. See entry for licenses and changes.
section Part63S86CaseTwoIntegrated
namespace SuperPolyChar2.Part63.S86CaseTwo
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open MeasureTheory
open scoped Classical FourierTransform
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite47x0 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
def spectrum (f : SchwartzMap ℝ ℂ) (x : ℝ) (F : K[X]) (t : ℝ) : ℝ :=
  ‖(𝓕 f : SchwartzMap ℝ ℂ) t‖ * ∏ P∈ irredSuppK F, freqWeight x t P.natDegree

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem spectrum_nonneg (f : SchwartzMap ℝ ℂ) (x : ℝ) (F : K[X]) (t : ℝ) :
    0≤ spectrum f x F t :=
  mul_nonneg (norm_nonneg _) (prod_nonneg (fun P _ => freqWeight_nonneg x t P.natDegree))

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem spectrum_integrable (f : SchwartzMap ℝ ℂ) (x : ℝ) (F : K[X]) :
    Integrable (spectrum f x F) := by
  apply ((𝓕 f : SchwartzMap ℝ ℂ).integrable.norm.const_mul
    ((2:ℝ)^(irredSuppK F).card)).mono'
  · unfold spectrum freqWeight
    fun_prop
  · filter_upwards [] with t
    rw [Real.norm_of_nonneg (spectrum_nonneg f x F t)]
    unfold spectrum
    rw [mul_comm ((2:ℝ)^(irredSuppK F).card)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [←prod_const]
    exact prod_le_prod₀ (fun P _ => freqWeight_nonneg x t P.natDegree)
      (fun P _ => freqWeight_le_two x t P.natDegree)

set_option maxHeartbeats 4000000 in
def FourierMoment (f : SchwartzMap ℝ ℂ) (m : ℕ) : ℝ :=
  ∫ t : ℝ, (1+|t|)^m*‖(𝓕 f : SchwartzMap ℝ ℂ) t‖

set_option maxHeartbeats 4000000 in
theorem actual_heavy_schwartz {n : ℕ} {h : K[X]} {δ : ℝ}
    (hn : 0< n) (hd : 0<δ) (hd1 : δ≤1)
    (hh : h.degree< n) (h0 : h ≠ 0) (hadm : qK K = 2 → X*(X+1)∣h)
    (f g : SchwartzMap ℝ ℂ) (a b : ℝ) :
    (δ*(n:ℝ)^2) *
      ((∑ F : MonicDegK K n, if IsCoprime h F.val ∧ heavySmoothRegion δ n F.val then
        ‖schwartzMu f (δ*n) a F.val‖*‖schwartzMu g n b (F.val+h)‖ else 0) /
        (qK K:ℝ)^n) ≤
      freqDecayConst K * movingSingular h * Real.exp (-(3:ℝ)/(100*δ)) *
        FourierMoment f (FExp+1) * FourierMoment g (YExp+1) := by
  let q : ℝ := qK K
  let c : ℝ := δ*(n:ℝ)^2/q^n
  let E (F : MonicDegK K n) := IsCoprime h F.val ∧ heavySmoothRegion δ n F.val
  let A (F : MonicDegK K n) ξ := spectrum f (δ*n) F.val ξ
  let B (F : MonicDegK K n) t := spectrum g n (F.val+h) t
  let W (F : MonicDegK K n) ξ t := if E F then A F ξ*B F t else 0
  let H (ξ t : ℝ) := c*∑ F : MonicDegK K n, W F ξ t
  let ff (ξ : ℝ) := (1+|ξ|)^(FExp+1)*‖(𝓕 f : SchwartzMap ℝ ℂ) ξ‖
  let gg (t : ℝ) := (1+|t|)^(YExp+1)*‖(𝓕 g : SchwartzMap ℝ ℂ) t‖
  let M := freqDecayConst K*movingSingular h*Real.exp (-(3:ℝ)/(100*δ))
  have q0 : 0< q := by dsimp [q]; exact_mod_cast (qK_pos (K:=K))
  have c0 : 0≤ c := by dsimp [c]; positivity
  have ffI : Integrable ff := schwartz_weighted_L1 (𝓕 f) _
  have ggI : Integrable gg := schwartz_weighted_L1 (𝓕 g) _
  have A0 (F : MonicDegK K n) (ξ : ℝ) : 0≤ A F ξ := spectrum_nonneg _ _ _ _
  have B0 (F : MonicDegK K n) (t : ℝ) : 0≤ B F t := spectrum_nonneg _ _ _ _
  have W0 (F : MonicDegK K n) (ξ t : ℝ) : 0≤ W F ξ t := by
    unfold W
    split
    · exact mul_nonneg (A0 F ξ) (B0 F t)
    · exact le_rfl
  have H0 (ξ t : ℝ) : 0≤ H ξ t := mul_nonneg c0 (sum_nonneg (fun F _ => W0 F ξ t))
  have P (F : MonicDegK K n) :
      (if E F then ‖schwartzMu f (δ*n) a F.val‖*‖schwartzMu g n b (F.val+h)‖ else 0)
        ≤ ∫ ξ : ℝ, ∫ t : ℝ, W F ξ t := by
    by_cases hE : E F
    · simp only [W,hE,ite_true,integral_const_mul,integral_mul_const]
      have fm := Part63.MovingPrimePower.shift_mem hh (Part46h1.mem_monic_layer.mpr F.prop)
      have f1 := schwartz_mobius_majorant F.prop.1 f (δ*n) a
      have g1 := schwartz_mobius_majorant (Part46h1.mem_monic_layer.mp fm).1 g n b
      exact mul_le_mul f1 g1 (norm_nonneg _) (integral_nonneg (A0 F))
    · simp [W,hE]
  have Wi (F : MonicDegK K n) (ξ : ℝ) : Integrable (W F ξ) := by
    by_cases hg : E F
    · simp only [W,hg,ite_true]
      exact (spectrum_integrable g n (F.val+h)).const_mul _
    · simp [W,hg]
  have Wj (F : MonicDegK K n) : Integrable (fun ξ : ℝ => ∫ t : ℝ,W F ξ t) := by
    by_cases hg : E F
    · simp only [W,hg,ite_true,integral_const_mul]
      exact (spectrum_integrable f (δ*n) F.val).mul_const _
    · simp [W,hg]
  have Csum : (∑ F : MonicDegK K n, ∫ ξ : ℝ, ∫ t : ℝ,W F ξ t) =
      ∫ ξ : ℝ, ∫ t : ℝ, ∑ F : MonicDegK K n,W F ξ t := by
    rw [←integral_finsetSum _ (fun F _ => Wj F)]
    simp_rw [integral_finsetSum _ (fun F _ => Wi F _)]
  have Hpoint (ξ t : ℝ) : H ξ t ≤ M * ff ξ * gg t := by
    have J := heavy_frequency_decay hn hd hd1 hh h0 hadm ξ t
    unfold H
    have HT :
        (∑ F : MonicDegK K n, W F ξ t) =
          (‖(𝓕 f : SchwartzMap ℝ ℂ) ξ‖*‖(𝓕 g : SchwartzMap ℝ ℂ) t‖) *
            ∑ F : MonicDegK K n, if E F then
              (∏ P∈ irredSuppK F.val,freqWeight (δ*n) ξ P.natDegree) *
              (∏ P∈ irredSuppK (F.val+h),freqWeight n t P.natDegree) else 0 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro F _
      by_cases hg : E F <;> simp [W,hg,A,B,spectrum]
      ring
    rw [HT]
    have Hn := mul_le_mul_of_nonneg_left J (mul_nonneg
      (norm_nonneg ((𝓕 f : SchwartzMap ℝ ℂ) ξ)) (norm_nonneg ((𝓕 g : SchwartzMap ℝ ℂ) t)))
    apply le_trans _ (Hn.trans_eq _)
    · dsimp only [c,q,E]
      simp only [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm,le_refl]
    · unfold M ff gg
      ring
  have pointInner (ξ : ℝ) : (∫ t : ℝ,H ξ t) ≤ ∫ t : ℝ,M*ff ξ*gg t :=
    integral_mono_of_nonneg (ae_of_all _ (H0 ξ)) (ggI.const_mul _) (ae_of_all _ (Hpoint ξ))
  have ii : Integrable (fun ξ : ℝ => ∫ t : ℝ,M*ff ξ*gg t) := by
    simp_rw [integral_const_mul,mul_assoc]
    exact (ffI.mul_const _).const_mul _
  have pointOuter : (∫ ξ : ℝ, ∫ t : ℝ,H ξ t) ≤ ∫ ξ : ℝ, ∫ t : ℝ,M*ff ξ*gg t :=
    integral_mono_of_nonneg (ae_of_all _ (fun ξ => integral_nonneg (H0 ξ))) ii
      (ae_of_all _ pointInner)
  calc
    _ = c * ∑ F : MonicDegK K n,
      if E F then ‖schwartzMu f (δ*n) a F.val‖*‖schwartzMu g n b (F.val+h)‖ else 0 := by
      unfold c E; ring
    _ ≤ c*∑ F : MonicDegK K n, ∫ ξ : ℝ, ∫ t : ℝ,W F ξ t :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun F _ => P F)) c0
    _ = ∫ ξ : ℝ, ∫ t : ℝ,H ξ t := by
      rw [Csum]
      unfold H
      simp_rw [integral_const_mul]
    _ ≤ _ := pointOuter
    _ = ∫ ξ : ℝ, (M*ff ξ)*(∫ t : ℝ,gg t) := by simp_rw [integral_const_mul]
    _ = (M*(∫ t : ℝ,gg t))*(∫ ξ : ℝ,ff ξ) := by
      rw [←integral_const_mul]
      exact integral_congr_ae (ae_of_all _ (fun _ => by ring))
    _ = _ := by unfold M FourierMoment ff gg; ring

end
end SuperPolyChar2.Part63.S86CaseTwo

end Part63S86CaseTwoIntegrated

-- Adapted for this bundle from SuperPolyChar2.Part63S86CaseTwoActualKernels. See entry for licenses and changes.
section Part63S86CaseTwoActualKernels
namespace SuperPolyChar2.Part63.S86CaseTwo
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part36b1b SuperPolyChar2.Part46h1
open scoped Classical Topology ContDiff
noncomputable section

set_option maxHeartbeats 4000000 in
def collarPsi (s : ℝ) : ℝ := -s*(1-Real.smoothTransition (|s|-1))

set_option maxHeartbeats 4000000 in
theorem collarPsi_compact : HasCompactSupport collarPsi := by
  apply HasCompactSupport.intro (K:=Set.Icc (-2:ℝ) 2) isCompact_Icc
  intro t ht
  have ha : 2 ≤ |t| := by
    by_contra! bad
    have b := abs_lt.mp bad
    exact ht ⟨b.1.le,b.2.le⟩
  unfold collarPsi
  rw [Real.smoothTransition.one_of_one_le (by linarith only [ha]),sub_self,mul_zero]

set_option maxHeartbeats 4000000 in
theorem collarPsi_smooth : ContDiff ℝ ∞ collarPsi := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  by_cases ht : t=0
  · subst t
    have linear : ContDiffAt ℝ ∞ (fun t : ℝ => -t) 0 := by fun_prop
    apply linear.congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (show 0<(1:ℝ) by norm_num)] with t ht
    have h : |t|<1 := by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using ht
    unfold collarPsi
    rw [Real.smoothTransition.zero_of_nonpos (by linarith only [h]),sub_zero,mul_one]
  · unfold collarPsi
    have abs : ContDiffAt ℝ ∞ (fun s : ℝ => |s|) t := contDiffAt_abs ht
    have neg : ContDiffAt ℝ ∞ (fun s : ℝ => -s) t := by fun_prop
    have hsm : ContDiffAt ℝ ∞ (fun s : ℝ => Real.smoothTransition (|s|-1)) t :=
      Real.smoothTransition.contDiffAt.comp t (abs.sub contDiffAt_const)
    exact neg.mul (contDiffAt_const.sub hsm)

set_option maxHeartbeats 4000000 in
private theorem compact_realToComplex {f : ℝ→ℝ} (hc : HasCompactSupport f)
    (hs : ContDiff ℝ ∞ f) :
    ∃ g : SchwartzMap ℝ ℂ, (g : ℝ→ℂ) = fun t => (f t:ℂ) := by
  have hh : HasCompactSupport (fun t => (f t:ℂ)) := by
    unfold HasCompactSupport tsupport Function.support at hc ⊢
    simpa only [Complex.ofReal_ne_zero] using hc
  have hs' : ContDiff ℝ ∞ (fun t => (f t:ℂ)) := Complex.ofRealCLM.contDiff.comp hs
  exact ⟨hh.toSchwartzMap hs',rfl⟩

set_option maxHeartbeats 4000000 in
def collarSchwartz : SchwartzMap ℝ ℂ :=
  (compact_realToComplex collarPsi_compact collarPsi_smooth).choose

set_option maxHeartbeats 4000000 in
theorem collarSchwartz_apply (u : ℝ) : collarSchwartz u = (collarPsi u:ℂ) :=
  congrFun (compact_realToComplex collarPsi_compact collarPsi_smooth).choose_spec u

set_option maxHeartbeats 4000000 in
def splice (u : ℝ) : ℝ :=
  (1/2-u)*Real.smoothTransition (u+1)*
    Real.smoothTransition (((4993:ℝ)/10000-u)*5000)

set_option maxHeartbeats 4000000 in
theorem splice_smooth : ContDiff ℝ ∞ splice := by
  unfold splice
  have c : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact (show ContDiff ℝ ∞ (fun u : ℝ => 1/2-u) by fun_prop).mul
    (c.comp (show ContDiff ℝ ∞ (fun u : ℝ=> u+1) by fun_prop)) |>.mul
      (c.comp (show ContDiff ℝ ∞ (fun u : ℝ => (((4993:ℝ)/10000-u)*5000)) by fun_prop))

set_option maxHeartbeats 4000000 in
theorem splice_compact : HasCompactSupport splice := by
  apply HasCompactSupport.intro (K:=Set.Icc (-1:ℝ) ((4993:ℝ)/10000)) isCompact_Icc
  intro u hu
  unfold splice
  by_cases h : u≤-1
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith only [h]),mul_zero,zero_mul]
  · have ht : (4993:ℝ)/10000 < u := by
      by_contra! H
      exact hu ⟨(lt_of_not_ge h).le,H⟩
    rw [Real.smoothTransition.zero_of_nonpos (x:=((4993:ℝ)/10000-u)*5000) (by linarith only [ht]),mul_zero]

set_option maxHeartbeats 4000000 in
theorem splice_left {u : ℝ} (u0 : 0≤ u) (u1 : u≤(4991:ℝ)/10000) :
    splice u=1/2-u := by
  rw [splice,Real.smoothTransition.one_of_one_le (by linarith only [u0]),
    Real.smoothTransition.one_of_one_le (by linarith only [u1]),mul_one,mul_one]

set_option maxHeartbeats 4000000 in
theorem splice_right {u : ℝ} (u0 : (4993:ℝ)/10000≤ u) :
    splice u=0 := by
  rw [splice,Real.smoothTransition.zero_of_nonpos (x:=((4993:ℝ)/10000-u)*5000) (by linarith only [u0]),mul_zero]

set_option maxHeartbeats 4000000 in
def spliceReverse (t : ℝ) : ℝ := splice (1-t)

set_option maxHeartbeats 4000000 in
theorem spliceReverse_compact : HasCompactSupport spliceReverse := by
  apply HasCompactSupport.intro (K:=Set.Icc (1-(4993:ℝ)/10000) 2) isCompact_Icc
  intro t ht
  unfold spliceReverse splice
  by_cases h : 2≤ t
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith only [h]),mul_zero,zero_mul]
  · have hS : t<1-(4993:ℝ)/10000 := by
      by_contra! H
      exact ht ⟨H,(lt_of_not_ge h).le⟩
    rw [Real.smoothTransition.zero_of_nonpos (x:=((4993:ℝ)/10000-(1-t))*5000) (by linarith only [hS]),mul_zero]

set_option maxHeartbeats 4000000 in
theorem spliceReverse_smooth : ContDiff ℝ ∞ spliceReverse :=
  splice_smooth.comp (show ContDiff ℝ ∞ (fun t : ℝ => 1-t) by fun_prop)

set_option maxHeartbeats 4000000 in
def spliceSchwartz : SchwartzMap ℝ ℂ :=
  (compact_realToComplex spliceReverse_compact spliceReverse_smooth).choose

set_option maxHeartbeats 4000000 in
theorem spliceSchwartz_apply (u : ℝ) : spliceSchwartz u = (splice (1-u):ℂ) :=
  congrFun (compact_realToComplex spliceReverse_compact spliceReverse_smooth).choose_spec u

set_option maxHeartbeats 4000000 in
theorem actual_kernel_eq {n d : ℕ} (hn : 0< n) (hdn : d≤ n) {δ : ℝ} (hd : 0<δ) :
    S86.kernel (1/δ) n d = δ * collarPsi (((d:ℝ)-n/2)/(δ*n)) := by
  let s := ((d:ℝ)-n/2)/(δ*n)
  have nr : 0<(n:ℝ) := by exact_mod_cast hn
  have e1 : (1/2-(d:ℝ)/n)*(1/δ)-1 = -s-1 := by unfold s; field_simp; ring
  have e2 : (1/2-((n-d:ℕ):ℝ)/n)*(1/δ)-1 = s-1 := by
    rw [Nat.cast_sub hdn]; unfold s; field_simp; ring
  have w2 : halfWeight n (n-d) = max 0 ((d:ℝ)-n/2) := by
    unfold halfWeight
    rw [Nat.cast_sub hdn]
    congr 1
    ring
  change S86.kernel (1/δ) n d = δ*collarPsi s
  simp only [S86.kernel,S86.shoulder,s86SmoothDegreeWeight]
  rw [e1,e2,w2]
  unfold halfWeight collarPsi
  by_cases he : (d:ℝ)≤ n/2
  · have hs : s≤0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [he]) (by positivity)
    rw [max_eq_right (by linarith only [he] : (0:ℝ)≤ n/2-d),
      max_eq_left (sub_nonpos.mpr he),abs_of_nonpos hs]
    have hf : -(s:ℝ)*δ = ((n:ℝ)/2-d)/n := by unfold s; field_simp; ring
    rw [←mul_assoc δ (-s), mul_comm δ (-s), hf]
    ring
  · have hg : (n:ℝ)/2≤ d := le_of_not_ge he
    have hs : 0≤ s := div_nonneg (by linarith only [hg]) (by positivity)
    rw [max_eq_left (sub_nonpos.mpr hg),max_eq_right (sub_nonneg.mpr hg),abs_of_nonneg hs]
    have hf : -(s:ℝ)*δ = ((n:ℝ)/2-d)/n := by unfold s; field_simp; ring
    rw [←mul_assoc δ (-s), mul_comm δ (-s), hf]
    ring

end
end SuperPolyChar2.Part63.S86CaseTwo

end Part63S86CaseTwoActualKernels

-- Adapted for this bundle from SuperPolyChar2.Part63S86CaseTwoEndpoint. See entry for licenses and changes.
section Part63S86CaseTwoEndpoint
namespace SuperPolyChar2.Part63.S86CaseTwo
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part36b1b SuperPolyChar2.Part46f SuperPolyChar2.Part46h1
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
theorem normalized_collar_schwartz {n : ℕ} (hn : 0< n) {F : K[X]}
    (fM : F.Monic) (fn : F.natDegree=n) {δ : ℝ} (hδ : 0<δ) :
    ((movingSmoothCollar n (s86SmoothDegreeWeight (1/δ) n) F / (n:ℝ):ℝ):ℂ) =
      (δ:ℂ) * schwartzMu collarSchwartz (δ*n) (n/2) F := by
  have hf : F∈ monics K n := mem_monic_layer.mpr ⟨fM,fn⟩
  have nr : (0:ℝ)< n := by exact_mod_cast hn
  rw [S86.actual_collar _ hn hf,
    show (n:ℝ)*S86.profile (1/δ) n F 0 / n = S86.profile (1/δ) n F 0 by field_simp]
  simp only [S86.profile,zero_add,schwartzMu,Complex.ofReal_sum,mul_sum]
  apply sum_congr rfl
  intro D hD
  have dF := (mem_monicDivisorsK fM.ne_zero).mp hD
  have deg : D.natDegree≤ n := fn ▸ natDegree_le_of_dvd dF.2 fM.ne_zero
  rw [actual_kernel_eq hn deg hδ,collarSchwartz_apply]
  push_cast
  ring

set_option maxHeartbeats 4000000 in
theorem normalized_collar_abs {n : ℕ} (hn : 0< n) {F : K[X]}
    (fM : F.Monic) (fn : F.natDegree=n) {δ : ℝ} (hδ : 0<δ) :
    |movingSmoothCollar n (s86SmoothDegreeWeight (1/δ) n) F / (n:ℝ)| =
      δ*‖schwartzMu collarSchwartz (δ*n) (n/2) F‖ := by
  simpa only [Complex.norm_real,Real.norm_eq_abs,norm_mul,abs_of_pos hδ] using
    congrArg (fun t : ℂ => ‖t‖) (normalized_collar_schwartz hn fM fn hδ)

set_option maxHeartbeats 4000000 in
def fixedGamma (n : ℕ) (F : K[X]) : ℝ :=
  ∑ D∈ monicDivisorsK F, (muK D:ℝ)*splice (1-(D.natDegree:ℝ)/n)

set_option maxHeartbeats 4000000 in
theorem fixedGamma_schwartz (n : ℕ) (F : K[X]) :
    (fixedGamma n F:ℂ) = schwartzMu spliceSchwartz n 0 F := by
  simp only [fixedGamma,schwartzMu,Complex.ofReal_sum,sub_zero,spliceSchwartz_apply]
  apply sum_congr rfl
  intro D _
  push_cast
  rfl

set_option maxHeartbeats 4000000 in
theorem fixedGamma_abs (n : ℕ) (F : K[X]) :
    |fixedGamma n F| = ‖schwartzMu spliceSchwartz n 0 F‖ := by
  simpa only [Complex.norm_real,Real.norm_eq_abs] using
    congrArg (fun t : ℂ => ‖t‖) (fixedGamma_schwartz n F)

variable [CharP K 2]
noncomputable local instance localFinite47x1 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
theorem s86_actual_caseTwo {n : ℕ} {h : K[X]} {δ : ℝ}
    (hn : 0< n) (hd : 0<δ) (hd1 : δ≤1) (hh : h.degree< n) (h0 : h≠0)
    (hadm : qK K = 2 → X*(X+1)∣h) :
    (n:ℝ)^2 *
      ((∑ F : MonicDegK K n, if IsCoprime h F.val ∧ heavySmoothRegion δ n F.val then
        |movingSmoothCollar n (s86SmoothDegreeWeight (1/δ) n) F.val/(n:ℝ)| *
          |fixedGamma n (F.val+h)| else 0) / (qK K:ℝ)^n) ≤
      freqDecayConst K * movingSingular h * Real.exp (-(3:ℝ)/(100*δ)) *
        FourierMoment collarSchwartz (FExp+1) * FourierMoment spliceSchwartz (YExp+1) := by
  have Hfin := actual_heavy_schwartz hn hd hd1 hh h0 hadm collarSchwartz spliceSchwartz (n/2) 0
  have ee (F : MonicDegK K n) :
      (if IsCoprime h F.val ∧ heavySmoothRegion δ n F.val then
        |movingSmoothCollar n (s86SmoothDegreeWeight (1/δ) n) F.val/(n:ℝ)| *
          |fixedGamma n (F.val+h)| else 0) =
      δ*(if IsCoprime h F.val ∧ heavySmoothRegion δ n F.val then
        ‖schwartzMu collarSchwartz (δ*n) (n/2) F.val‖ *
          ‖schwartzMu spliceSchwartz n 0 (F.val+h)‖ else 0) := by
    rw [normalized_collar_abs hn F.prop.1 F.prop.2 hd,fixedGamma_abs]
    split <;> ring
  simp_rw [ee,←mul_sum]
  apply le_trans _ Hfin
  simp only [mul_assoc,mul_comm,mul_left_comm,div_eq_mul_inv,le_refl]

end
end SuperPolyChar2.Part63.S86CaseTwo

end Part63S86CaseTwoEndpoint

-- Adapted for this bundle from SuperPolyChar2.Part63S86CaseTwoExceptional. See entry for licenses and changes.
section Part63S86CaseTwoExceptional
namespace SuperPolyChar2.Part63.S86CaseTwo
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part36b1b SuperPolyChar2.Part46f SuperPolyChar2.Part46h1
open scoped Classical
noncomputable section

variable {K : Type*} [Field K]

set_option maxHeartbeats 4000000 in
theorem repeated_prime_sqfull_bound {F P : K[X]} (f0 : F ≠ 0)
    (pm : P.Monic) (hp : Prime P) (hd : P^2∣F) :
    2*P.natDegree ≤ (sqfullPartK F).natDegree := by
  have hm : 2 ≤ multK F P := (pow_dvd_iff_multK_le pm hp f0 2).mp hd
  have mem : P∈ irredSuppK F :=
    (mem_irredSuppK_iff f0).mpr ⟨pm,hp.irreducible,(dvd_pow_self P (by decide)).trans hd⟩
  have hD : P^2 ∣ sqfullPartK F := by
    refine (pow_dvd_pow P hm).trans ?_
    exact dvd_prod_of_mem (fun Q => Q ^ multK F Q) (mem_filter.mpr ⟨mem,hm⟩)
  have h := natDegree_le_of_dvd hD (sqfullPartK_monic F).ne_zero
  simpa only [pm.natDegree_pow] using h

set_option maxHeartbeats 4000000 in
theorem rough_repeat_exceptional {F P : K[X]} (f0 : F ≠ 0) (pm : P.Monic)
    (hp : Prime P) (hd : P^2∣F) {y : ℝ} (hy : 0 < y) (hdeg : y ≤ P.natDegree) :
    y < ((sqfullPartK F).natDegree:ℝ) := by
  have H : (2:ℝ)*P.natDegree ≤ ((sqfullPartK F).natDegree:ℝ) := by
    exact_mod_cast repeated_prime_sqfull_bound f0 pm hp hd
  linarith only [H,hy,hdeg]

variable [Fintype K] [CharP K 2]
noncomputable local instance localFinite47x2 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
def sqfullExceptional (δ : ℝ) (n : ℕ) : Finset (MonicDegK K n) :=
  univ.filter (fun F => δ*n < ((sqfullPartK F.val).natDegree:ℝ))

set_option maxHeartbeats 4000000 in
theorem exceptional_card {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    ((sqfullExceptional (K:=K) δ n).card:ℝ)/(qK K:ℝ)^n ≤
      (1-(qK K:ℝ)^(-(1/2:ℝ)))⁻¹^2 * (qK K:ℝ) ^ (1/2 - δ*n/2 : ℝ) := by
  have he : sqfullExceptional (K:=K) δ n = univ.filter (fun F : MonicDegK K n =>
      ⌊δ*(n:ℝ)⌋₊ < (sqfullPartK F.val).natDegree) := by
    ext F
    simp only [sqfullExceptional,mem_filter,mem_univ,true_and]
    exact (Nat.floor_lt (by positivity)).symm
  rw [he]
  apply (sqfull_monicDegK_tail n ⌊δ*(n:ℝ)⌋₊).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le
  · have hq := two_le_qK (K:=K)
    exact_mod_cast (show 1 ≤ qK K by omega)
  · have H := Nat.lt_floor_add_one (δ*(n:ℝ))
    linarith only [H]

set_option maxHeartbeats 4000000 in
theorem actual_exceptional_divisor_pair {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (h : K[X]), h.degree < n →
      (∑ F ∈ sqfullExceptional δ n,
        (monicDivisorsK F.val).card*(monicDivisorsK (F.val+h)).card : ℝ) / (qK K:ℝ)^n
      ≤ C*(qK K:ℝ) ^ (-δ*n/4 : ℝ) := by
  obtain ⟨B,hB,Bcap⟩ := tauK_le_const_mul_rpow (K:=K) (ε:=δ/8) (by positivity)
  let q : ℝ := qK K
  have hq : 0 < q := by dsimp [q]; exact_mod_cast qK_pos (K:=K)
  have q1 : 1 < q := by
    dsimp [q]; exact_mod_cast (lt_of_lt_of_le (by decide : 1<2) (two_le_qK (K:=K)))
  let V := (1-q^(-(1/2:ℝ)))⁻¹ ^2
  have hv : 0 < V := by
    unfold V
    have hlt : q^(-(1/2:ℝ)) < 1 := by
      rw [Real.rpow_neg hq.le]
      exact (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow q1 (by norm_num)))
    exact sq_pos_of_pos (inv_pos.mpr (sub_pos.mpr hlt))
  refine ⟨B^2*V*q^(1/2:ℝ),by positivity,?_⟩
  intro n h hh
  let E := sqfullExceptional (K:=K) δ n
  let W : ℝ := B*q^((δ/8)*n)
  have bound (F : MonicDegK K n) :
      ((monicDivisorsK F.val).card:ℝ)*(monicDivisorsK (F.val+h)).card ≤ W^2 := by
    have M := Part63.MovingPrimePower.shift_mem hh (mem_monic_layer.mpr F.prop)
    have H1 := Bcap F.val F.prop.1
    have H2 := Bcap (F.val+h) (mem_monic_layer.mp M).1
    rw [F.prop.2] at H1
    rw [(mem_monic_layer.mp M).2] at H2
    rw [pow_two]
    exact mul_le_mul H1 H2 (by positivity) (by dsimp [W]; positivity)
  change (∑ F ∈ E, (monicDivisorsK F.val).card*(monicDivisorsK (F.val+h)).card : ℝ) /
      q^n ≤ (B^2*V*q^(1/2:ℝ))*q^(-δ*n/4:ℝ)
  have big (F : MonicDegK K n) :
      ((monicDivisorsK F.val).card:ℝ)*(monicDivisorsK (F.val+h)).card ≤ W^2 := bound F
  calc
    _ ≤ (∑ _F ∈ E, W^2)/q^n :=
      div_le_div_of_nonneg_right (sum_le_sum fun F _ => big F) (by positivity)
    _ = ((E.card:ℝ)/q^n)*W^2 := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ (V*q^(1/2-δ*n/2:ℝ))*W^2 := mul_le_mul_of_nonneg_right (exceptional_card hδ.le n) (by positivity)
    _ = _ := by
      unfold W
      rw [mul_pow,←Real.rpow_mul_natCast hq.le]
      norm_num only [Nat.cast_ofNat]
      rw [show V*q^(1/2-δ*n/2:ℝ)*(B^2*q^(((δ/8)*n)*2:ℝ)) =
        B^2*V*(q^(1/2-δ*n/2:ℝ)*q^(((δ/8)*n)*2:ℝ)) by ring,
        ← Real.rpow_add hq,
        show (1:ℝ)/2-δ*n/2+δ/8*n*2 = 1/2+(-δ*n/4) by ring, Real.rpow_add hq]
      ring

end
end SuperPolyChar2.Part63.S86CaseTwo

end Part63S86CaseTwoExceptional

-- Adapted for this bundle from SuperPolyChar2.Part63S86CaseTwoAllHeavy. See entry for licenses and changes.
section Part63S86CaseTwoAllHeavy
namespace SuperPolyChar2.Part63.S86CaseTwo

open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part36b1b
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
def supBound (f : SchwartzMap ℝ ℂ) : ℝ := (SchwartzMap.seminorm ℝ 0 0) f

set_option maxHeartbeats 4000000 in
theorem supBound_nonneg (f : SchwartzMap ℝ ℂ) : 0≤ supBound f := apply_nonneg _ _

set_option maxHeartbeats 4000000 in
theorem schwartzMu_divisor_bound (f : SchwartzMap ℝ ℂ) (x a : ℝ) (F : K[X]) :
    ‖schwartzMu f x a F‖ ≤ supBound f*(monicDivisorsK F).card := by
  unfold schwartzMu
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _D∈ monicDivisorsK F,supBound f := by
      apply sum_le_sum
      intro D _
      rw [norm_mul]
      have m : ‖(muK D:ℂ)‖≤1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast abs_muK_le_one D
      exact (mul_le_mul m (f.norm_le_seminorm ℝ _) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
    _ = _ := by simp [nsmul_eq_mul,mul_comm]

variable [CharP K 2]
noncomputable local instance localFinite47x3 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
theorem s86_actual_caseTwo_all {δ : ℝ} (hd : 0<δ) (hd1 : δ≤1) :
    ∃ C : ℝ, 0≤ C ∧ ∀ (n : ℕ) (h : K[X]), 0< n → h.degree< n → h≠0 →
      (qK K = 2 → X*(X+1)∣h) →
      (n:ℝ)^2 *
        ((∑ F : MonicDegK K n, if IsCoprime h F.val ∧
            (2:ℝ)/5*n < ((smoothPart (δ*n) F.val).natDegree:ℝ) then
          |movingSmoothCollar n (s86SmoothDegreeWeight (1/δ) n) F.val/(n:ℝ)| *
            |fixedGamma n (F.val+h)| else 0) / (qK K:ℝ)^n) ≤
        freqDecayConst K * movingSingular h * Real.exp (-(3:ℝ)/(100*δ)) *
          FourierMoment collarSchwartz (FExp+1) * FourierMoment spliceSchwartz (YExp+1) +
            C*(n:ℝ)^2*(qK K:ℝ)^(-δ*n/4:ℝ) := by
  obtain ⟨CE,hCE,EX⟩ := actual_exceptional_divisor_pair (K:=K) hd
  let A := supBound collarSchwartz
  let B := supBound spliceSchwartz
  have A0 := supBound_nonneg collarSchwartz
  have B0 := supBound_nonneg spliceSchwartz
  refine ⟨A*B*CE,by dsimp [A,B]; positivity,?_⟩
  intro n h hn hh h0 hadm
  let q : ℝ := qK K
  let E := sqfullExceptional (K:=K) δ n
  let normH (F : K[X]) := |movingSmoothCollar n (s86SmoothDegreeWeight (1/δ) n) F/(n:ℝ)|
  let normG (F : K[X]) := |fixedGamma n F|
  let c (F : MonicDegK K n) := normH F.val * normG (F.val+h)
  let w (F : MonicDegK K n) := if IsCoprime h F.val ∧ heavySmoothRegion δ n F.val then c F else 0
  let v (F : MonicDegK K n) := if IsCoprime h F.val ∧
      (2:ℝ)/5*n < ((smoothPart (δ*n) F.val).natDegree:ℝ) then c F else 0
  let tau (F : MonicDegK K n) : ℝ :=
    (monicDivisorsK F.val).card*(monicDivisorsK (F.val+h)).card
  have S (F : MonicDegK K n) : c F≤ A*B*tau F := by
    have hF := normalized_collar_abs hn F.prop.1 F.prop.2 hd
    have hY := fixedGamma_abs n (F.val+h)
    have H := schwartzMu_divisor_bound collarSchwartz (δ*n) (n/2) F.val
    have G := schwartzMu_divisor_bound spliceSchwartz (n:ℝ) 0 (F.val+h)
    have hδ : δ*‖schwartzMu collarSchwartz (δ*n) (n/2) F.val‖ ≤
        ‖schwartzMu collarSchwartz (δ*n) (n/2) F.val‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hd1
    unfold c normH normG
    rw [hF,hY]
    apply (mul_le_mul (hδ.trans H) G (norm_nonneg _) (mul_nonneg A0 (by positivity))).trans_eq
    unfold A B tau
    ring
  have P (F : MonicDegK K n) : v F≤ w F+if F∈ E then A*B*tau F else 0 := by
    by_cases eh : F∈ E
    · have ew : 0≤ w F := by unfold w c normH normG; split_ifs <;> positivity
      by_cases ev : IsCoprime h F.val ∧ (2:ℝ)/5*n < ((smoothPart (δ*n) F.val).natDegree:ℝ)
      · rw [show v F = c F from ite_eq_left ev,ite_eq_left eh]
        exact (S F).trans (le_add_of_nonneg_left ew)
      · rw [show v F = 0 from ite_eq_right ev,ite_eq_left eh]
        exact add_nonneg ew (by unfold tau; positivity)
    · rw [ite_eq_right eh,add_zero]
      have ub : ((sqfullPartK F.val).natDegree:ℝ)≤δ*n := by
        apply le_of_not_gt
        intro H
        exact eh (mem_filter.mpr ⟨mem_univ _,H⟩)
      unfold v w heavySmoothRegion
      simp [ub]
  have c0 : 0≤(n:ℝ)^2/q^n := by dsimp [q]; positivity
  have W := s86_actual_caseTwo hn hd hd1 hh h0 hadm
  have X := EX n h hh
  change (n:ℝ)^2*((∑ F,v F)/q^n) ≤ _
  have L := mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) (fun F _=> P F)) c0
  have LE : (∑ F : MonicDegK K n, if F∈ E then A*B*tau F else 0) =
      A*B*∑ F∈ E,tau F := by
    rw [←sum_filter]
    have s : (univ.filter fun F : MonicDegK K n => F∈ E) = E := by ext F; simp
    rw [s,←mul_sum]
  calc
    _ = ((n:ℝ)^2/q^n)*(∑ F,v F) := by ring
    _ ≤ ((n:ℝ)^2/q^n)*((∑ F,w F)+A*B*∑ F∈ E,tau F) := by
      simpa only [sum_add_distrib,LE] using L
    _ = (n:ℝ)^2*((∑ F,w F)/q^n) + A*B*(n:ℝ)^2*((∑ F∈ E,tau F)/q^n) := by ring
    _ ≤ _ := by
      apply add_le_add W
      convert mul_le_mul_of_nonneg_left X (show 0≤ A*B*(n:ℝ)^2 by positivity) using 1; ring

end
end SuperPolyChar2.Part63.S86CaseTwo

end Part63S86CaseTwoAllHeavy

-- Adapted for this bundle from SuperPolyChar2.Part63S86CaseTwoAsymptotic. See entry for licenses and changes.
section Part63S86CaseTwoAsymptotic
namespace SuperPolyChar2.Part63.S86CaseTwo
open Polynomial Finset Filter GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite47x4 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def caseTwoContribution (δ : ℝ) (n : ℕ) (h : K[X]) : ℝ :=
  (n:ℝ)^2 *
    ((∑ F : MonicDegK K n, if IsCoprime h F.val ∧
        (2:ℝ)/5*n < ((smoothPart (δ*n) F.val).natDegree:ℝ) then
      |movingSmoothCollar n (s86SmoothDegreeWeight (1/δ) n) F.val/(n:ℝ)| *
        |fixedGamma n (F.val+h)| else 0) / (qK K:ℝ)^n)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exceptional_decay (C : ℝ) {δ : ℝ} (hd : 0<δ) :
    Tendsto (fun n : ℕ => C*(n:ℝ)^2*(qK K:ℝ)^(-δ*n/4:ℝ)) atTop (𝓝 0) := by
  let q : ℝ := qK K
  have H : 1< q := by dsimp [q]; exact_mod_cast
    (lt_of_lt_of_le (by decide : 1<2) (two_le_qK (K:=K)))
  let b := δ*Real.log q/4
  have b0 : 0< b := by dsimp [b]; exact div_pos (mul_pos hd (Real.log_pos H)) (by norm_num)
  have N := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 b b0).comp tendsto_natCast_atTop_atTop
  have L := N.const_mul C
  rw [mul_zero] at L
  convert L using 1
  funext n
  have qp : 0< q := lt_trans (by norm_num) H
  change C*(n:ℝ)^2*q^(-δ*n/4:ℝ) = C*((n:ℝ)^(2:ℝ)*Real.exp (-b*n))
  rw [Real.rpow_def_of_pos qp,show ((n:ℝ)^(2:ℝ)) = (n:ℝ)^2 by norm_num]
  unfold b
  rw [show Real.log q*(-δ*(n:ℝ)/4) = -(δ*Real.log q/4)*(n:ℝ) by ring]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem s86_caseTwo_uniform :
    ∃ C : ℝ, 0< C ∧ ∀ (δ : ℝ), 0<δ → δ≤1 →
      ∀ᶠ n : ℕ in atTop, ∀ h : K[X], MovingPrimePower.Admissible n h →
        caseTwoContribution δ n h / movingSingular h ≤ C*Real.exp (-(3:ℝ)/(100*δ)) := by
  obtain ⟨M, Meq⟩ : ∃ M : ℝ, M = freqDecayConst K*FourierMoment collarSchwartz (FExp+1)*
    FourierMoment spliceSchwartz (YExp+1) := ⟨_, rfl⟩
  have M0 : 0≤ M := by
    rw [Meq]
    have f0 : 0≤ FourierMoment collarSchwartz (FExp+1) :=
      MeasureTheory.integral_nonneg (fun _ => by positivity)
    have g0 : 0≤ FourierMoment spliceSchwartz (YExp+1) :=
      MeasureTheory.integral_nonneg (fun _ => by positivity)
    unfold freqDecayConst freqConst Part52JointBinBound.rate
    positivity
  have posInc (z : ℝ) (hz : 0 ≤ z) : 0 < z + 1 := add_pos_of_nonneg_of_pos hz zero_lt_one
  have MP := posInc M M0
  refine ⟨M+1,MP,?_⟩
  intro δ δ0 δ1
  obtain ⟨D,_,hD⟩ := s86_actual_caseTwo_all (K:=K) δ0 δ1
  let J := Real.exp (-(3:ℝ)/(100*δ))
  have J0 : 0< J := by dsimp [J]; positivity
  have hE := exceptional_decay (K:=K) D δ0
  have small := (tendsto_order.1 hE).2 (J/9) (by positivity)
  filter_upwards [small,eventually_ge_atTop (1:ℕ)] with n ns hn
  intro h hh
  have S := movingSingular_ge_ninth (K:=K) hh.2.2
  have S0 : 0< movingSingular h := (by norm_num : (0:ℝ)<1/9).trans_le S
  apply (div_le_iff₀ S0).mpr
  have H := hD n h hn hh.2.1 hh.1 hh.2.2
  change caseTwoContribution δ n h ≤ _ at H
  have E : D*(n:ℝ)^2*(qK K:ℝ)^(-δ*n/4:ℝ) ≤ J*movingSingular h := le_trans ns.le (calc
    J/9 = J*(1/9) := by ring
    _ ≤ J*movingSingular h := mul_le_mul_of_nonneg_left S J0.le)
  apply H.trans
  apply (add_le_add (le_refl _) E).trans_eq
  rw [Meq]
  unfold J
  ring

end
end SuperPolyChar2.Part63.S86CaseTwo

end Part63S86CaseTwoAsymptotic

-- Adapted for this bundle from SuperPolyChar2.Part63S86CaseTwoGatedBridge. See entry for licenses and changes.
section Part63S86CaseTwoGatedBridge
namespace SuperPolyChar2.Part63.S86CaseTwo
open Polynomial Finset Filter GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite47x5 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
def heavyActualCollar (δ : ℝ) (n : ℕ) (F : K[X]) : ℝ :=
  if (2:ℝ)/5*n < ((smoothPart (δ*n) F).natDegree:ℝ) then
    movingSmoothCollar n (s86SmoothDegreeWeight (1/δ) n) F else 0

set_option maxHeartbeats 4000000 in
def fixedGammaUnnormalized (n : ℕ) (F : K[X]) : ℝ := (n:ℝ)*fixedGamma n F

set_option maxHeartbeats 4000000 in
theorem signed_gated_caseTwo_le {n : ℕ} (hn : 0< n) {h : K[X]}
    (ha : MovingPrimePower.Admissible n h) (δ : ℝ) :
    |movingGatedBracket n h (heavyActualCollar δ n) (fixedGammaUnnormalized n)| /
      s86MovingScale n h ≤ caseTwoContribution δ n h / movingSingular h := by
  have n0 : 0<(n:ℝ) := by exact_mod_cast hn
  have S0 : 0< movingSingular h := (by norm_num : (0:ℝ)<1/9).trans_le (movingSingular_ge_ninth ha.2.2)
  let T (F : MonicDegK K n) :=
    if IsCoprime h F.val ∧ (2:ℝ)/5*n < ((smoothPart (δ*n) F.val).natDegree:ℝ) then
      |movingSmoothCollar n (s86SmoothDegreeWeight (1/δ) n) F.val/(n:ℝ)| *
        |fixedGamma n (F.val+h)| else 0
  have sumT (F : MonicDegK K n) :
      |if IsCoprime h F.val then
          heavyActualCollar δ n F.val * fixedGammaUnnormalized n (F.val+h) else 0|
      = (n:ℝ)^2*T F := by
    unfold heavyActualCollar fixedGammaUnnormalized T
    by_cases hg : IsCoprime h F.val <;> by_cases hHeavy : (2:ℝ)/5*n < ((smoothPart (δ*n) F.val).natDegree:ℝ)
    all_goals simp [hg,hHeavy,abs_mul,abs_div,abs_of_pos n0]
    field_simp
  rw [movingGatedBracket,s86MovingScale]
  apply (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (mul_nonneg (by positivity) S0.le)).trans_eq
  simp_rw [sumT,←mul_sum]
  unfold caseTwoContribution T
  ring

set_option maxHeartbeats 4000000 in
theorem s86_caseTwo_signed_uniform :
    ∃ C : ℝ, 0< C ∧ ∀ (δ : ℝ), 0<δ → δ≤1 →
     ∀ᶠ n : ℕ in atTop, ∀ h : K[X], MovingPrimePower.Admissible n h →
      |movingGatedBracket n h (heavyActualCollar δ n) (fixedGammaUnnormalized n)| /
        s86MovingScale n h ≤ C*Real.exp (-(3:ℝ)/(100*δ)) := by
  obtain ⟨C,hC,H⟩ := s86_caseTwo_uniform (K:=K)
  refine ⟨C,hC,?_⟩
  intro δ δ0 δ1
  filter_upwards [H δ δ0 δ1,eventually_ge_atTop (1:ℕ)] with n hN hn
  exact fun h hh => (signed_gated_caseTwo_le hn hh δ).trans (hN h hh)

end
end SuperPolyChar2.Part63.S86CaseTwo

end Part63S86CaseTwoGatedBridge

-- Adapted for this bundle from SuperPolyChar2.Part63S94SmoothVariation. See entry for licenses and changes.
section Part63S94SmoothVariation
namespace SuperPolyChar2.Part63

open Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 4000000 in
theorem s94_smooth_degree_antitone {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Antitone (s86SmoothDegreeWeight x n) := by
  intro d e hde
  have hde' : (d:ℝ) ≤ e := by exact_mod_cast hde
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hq : (d:ℝ)/(n:ℝ) ≤ (e:ℝ)/(n:ℝ) := div_le_div_of_nonneg_right hde' hn
  have hd : (1/2 - (e:ℝ)/n)*x - 1 ≤ (1/2 - (d:ℝ)/n)*x - 1 :=
    sub_le_sub_right (mul_le_mul_of_nonneg_right (sub_le_sub_left hq _) hx) _
  unfold s86SmoothDegreeWeight halfWeight
  exact mul_le_mul
    (max_le_max le_rfl (sub_le_sub_left hde' _))
    (Real.smoothTransition.monotone hd)
    (Real.smoothTransition.nonneg _)
    (le_max_left _ _)

set_option maxHeartbeats 4000000 in
theorem s94_smooth_degree_diff_nonneg {x : ℝ} (hx : 0 ≤ x) (n d : ℕ) :
    0 ≤ s86SmoothDegreeWeight x n d - s86SmoothDegreeWeight x n (d+1) :=
  sub_nonneg.mpr (s94_smooth_degree_antitone hx n (Nat.le_succ d))

set_option maxHeartbeats 4000000 in
theorem s94_smooth_degree_linear_diff {x : ℝ} (hx : 0 ≤ x) {n d : ℕ}
    (hdeg : 2*(d+1) ≤ n) (hfar : 2 ≤ (1/2 - ((d+1 : ℕ):ℝ)/n)*x) :
    s86SmoothDegreeWeight x n d - s86SmoothDegreeWeight x n (d+1) = 1 := by
  have hstep : (d:ℝ) ≤ ((d+1 : ℕ):ℝ) := by exact_mod_cast Nat.le_succ d
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hfar' : 2 ≤ (1/2 - (d:ℝ)/n)*x :=
    hfar.trans (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (div_le_div_of_nonneg_right hstep hn) _) hx)
  have hdeg' : 2*(((d+1 : ℕ):ℝ)) ≤ (n:ℝ) := by exact_mod_cast hdeg
  rw [s86SmoothDegreeWeight_eq_half_of_far x n d hfar',
    s86SmoothDegreeWeight_eq_half_of_far x n (d+1) hfar, halfWeight, halfWeight]
  rw [max_eq_right (by linarith only [hstep, hdeg']),
    max_eq_right (by linarith only [hdeg'])]
  push_cast
  ring

set_option maxHeartbeats 4000000 in
theorem s94_smooth_weight_nonneg (x : ℝ) (n d : ℕ) :
    0 ≤ s86SmoothDegreeWeight x n d := by
  unfold s86SmoothDegreeWeight halfWeight
  exact mul_nonneg (le_max_left _ _) (Real.smoothTransition.nonneg _)

set_option maxHeartbeats 4000000 in
theorem s94_smooth_weight_le_half (x : ℝ) (n d : ℕ) :
    s86SmoothDegreeWeight x n d ≤ (n:ℝ)/2 := by
  unfold s86SmoothDegreeWeight halfWeight
  calc
    _ ≤ max 0 ((n:ℝ)/2-d) :=
      mul_le_of_le_one_right (le_max_left _ _) (Real.smoothTransition.le_one _)
    _ ≤ _ := max_le (by positivity) (sub_le_self _ (Nat.cast_nonneg d))

set_option maxHeartbeats 4000000 in
private theorem s94_sum_range_diff (f : ℕ → ℝ) (m : ℕ) :
    (∑ d ∈ range m, (f d - f (d+1))) = f 0 - f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    ring

set_option maxHeartbeats 4000000 in
theorem s94_smooth_degree_total_variation {x : ℝ} (hx : 4 ≤ x) (n : ℕ) :
    (∑ d ∈ range n, |s86SmoothDegreeWeight x n d - s86SmoothDegreeWeight x n (d+1)|) =
      (n:ℝ)/2 := by
  have hx0 : 0 ≤ x := by linarith only [hx]
  simp_rw [abs_of_nonneg (s94_smooth_degree_diff_nonneg hx0 n _)]
  rw [s94_sum_range_diff, s86SmoothDegreeWeight_eq_half_of_far x n 0 (by
    simp only [Nat.cast_zero, zero_div, sub_zero]
    linarith only [hx])]
  have hn0 : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hzero : s86SmoothDegreeWeight x n n = 0 := by
    unfold s86SmoothDegreeWeight halfWeight
    rw [max_eq_left (by linarith only [hn0]), zero_mul]
  rw [hzero, sub_zero, halfWeight, Nat.cast_zero, sub_zero, max_eq_right (by positivity)]

set_option maxHeartbeats 4000000 in
theorem s94_smooth_outer_shell_margin {δ : ℝ} (hδ : δ < 1/20000) :
    (1:ℝ)/2 + 2*δ + 4993/10000 + 1/2500 < 4999/5000 := by
  linarith only [hδ]

end
end SuperPolyChar2.Part63

end Part63S94SmoothVariation

-- Adapted for this bundle from SuperPolyChar2.Part63CompactBrunLimit. See entry for licenses and changes.
section Part63CompactBrunLimit
namespace SuperPolyChar2.Part63
open Polynomial Finset Filter GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology
noncomputable section

set_option maxHeartbeats 4000000 in
theorem compactBrun_clog_atTop : Tendsto (Nat.clog 2) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (2^b)] with n hn
  exact (Nat.le_log_of_pow_le (by decide) hn).trans (Nat.log_le_clog _ _)

set_option maxHeartbeats 4000000 in
theorem compactBrun_clog_div (k : ℕ) :
    Tendsto (fun n : ℕ => (Nat.clog 2 n : ℝ)^k / (n:ℝ)) atTop (𝓝 0) := by
  have ht := (tendsto_pow_const_mul_const_pow_of_abs_lt_one k
    (by norm_num : |(1/2:ℝ)| < 1)).comp compactBrun_clog_atTop
  have hs := ht.const_mul 2
  rw [mul_zero] at hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
  · exact Eventually.of_forall fun _ => by positivity
  filter_upwards [eventually_gt_atTop 1] with n hn
  let u := Nat.clog 2 n
  have hu : 0 < u := Nat.clog_pos (by decide) hn
  have hp : (2:ℝ)^u ≤ 2*n := by
    have hpred : 2^(u-1) < n := Nat.pow_pred_clog_lt_self 2 hn
    have h : 2^u ≤ 2*n := calc
      _ = 2^(u-1+1) := by rw [Nat.sub_add_cancel hu]
      _ = 2 * 2^(u-1) := pow_succ' _ _
      _ ≤ _ := by omega
    exact_mod_cast h
  change (u:ℝ)^k / n ≤ 2 * ((u:ℝ)^k * (1/2:ℝ)^u)
  rw [one_div_pow, mul_one_div, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ (u:ℝ)^k)).trans
    (le_of_eq (by ring))

set_option maxHeartbeats 4000000 in
theorem compactBrun_clog_budget :
    ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 22 ≤ Nat.clog 2 n ∧ n ≤ 2^(Nat.clog 2 n) ∧
      30*(Nat.clog 2 n)^7 ≤ n := by
  have ht := (compactBrun_clog_div 7).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/30))
  filter_upwards [eventually_ge_atTop 1, compactBrun_clog_atTop.eventually
    (eventually_ge_atTop 22), ht] with n hn hu ht'
  refine ⟨hn, hu, Nat.le_pow_clog (by decide) _, ?_⟩
  have h := (div_lt_iff₀ (by positivity : (0:ℝ) < n)).mp ht'
  exact_mod_cast (show 30*(Nat.clog 2 n:ℝ)^7 ≤ n by linarith)

set_option maxHeartbeats 4000000 in
def compactBrunThinSeam (δ : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range (n+1)) ×ˢ (range (n+1))).filter fun p =>
    n ≤ 10*p.1 ∧ n ≤ 10*p.2 ∧ (p.1:ℝ) ≤ (1/2-δ)*n ∧ (p.2:ℝ) ≤ (1/2-δ)*n ∧
    p.1 ≤ p.2 + 6*(Nat.clog 2 n)^4 ∧ p.2 ≤ p.1 + 6*(Nat.clog 2 n)^4

set_option maxHeartbeats 4000000 in
theorem compactBrunThinSeam_budget {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ compactBrunThinSeam δ n,
      n ≤ 10*p.1 ∧ n ≤ 10*p.2 ∧ p.1+p.2 ≤ n ∧
      p.1 ≤ p.2 + 6*(Nat.clog 2 n)^4 ∧ p.2 ≤ p.1 + 6*(Nat.clog 2 n)^4 ∧
      48*n ≤ (Nat.clog 2 n)^2*(n-p.1-p.2) := by
  obtain ⟨b,hb⟩ := exists_nat_gt (24/δ)
  filter_upwards [compactBrun_clog_budget, compactBrun_clog_atTop.eventually
    (eventually_ge_atTop b)] with n hn hb'
  intro p hp
  obtain ⟨hi,hj,hi',hj',hij,hji⟩ := (mem_filter.mp hp).2
  have hm : 2*δ*n ≤ (n:ℝ)-p.1-p.2 := by linarith
  have hm' : p.1+p.2 ≤ n := by
    have hx : (0:ℝ) ≤ 2*δ*n := by positivity
    exact_mod_cast (show (p.1:ℝ)+p.2 ≤ n by linarith)
  refine ⟨hi,hj,hm',hij,hji,?_⟩
  have hu : 1 ≤ Nat.clog 2 n := le_trans (by decide : 1 ≤ 22) hn.2.1
  have he : (b:ℝ) ≤ (Nat.clog 2 n:ℝ)^2 := by
    exact_mod_cast (show b ≤ (Nat.clog 2 n)^2 from
      hb'.trans (le_self_pow₀ hu (by decide)))
  have hr := (div_lt_iff₀ hδ).mp (hb.trans_le he)
  have h : 48*(n:ℝ) ≤ (Nat.clog 2 n:ℝ)^2 * ((n-p.1-p.2:ℕ):ℝ) := by
    rw [Nat.sub_sub, Nat.cast_sub hm', Nat.cast_add]
    calc
      _ ≤ ((Nat.clog 2 n:ℝ)^2 * (2*δ))*n :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (Nat.clog 2 n:ℝ)^2 * (2*δ*n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  exact_mod_cast h

set_option maxHeartbeats 4000000 in
theorem compactBrunFifth_uniform {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : K[X], h ≠ 0 → h.degree < n →
      ∀ S ⊆ compactBrunThinSeam δ n,
        (n:ℝ)^2 * (∑ p ∈ S, |compactBrunFifth n p.1 p.2 (Nat.clog 2 n)
          (30*(Nat.clog 2 n)^4) (n/(Nat.clog 2 n)^3) h / (qK K:ℝ)^n|) < ε := by
  have ht := (compactBrun_clog_div 32).const_mul (26 * compactBrunFifthConstant)
  rw [mul_zero] at ht
  filter_upwards [compactBrun_clog_budget, compactBrunThinSeam_budget hδ,
    ht.eventually (gt_mem_nhds hε)] with n hn hs hlim
  intro h hh hd S hS
  obtain ⟨hn,hu,ht',hy⟩ := hn
  rw [degree_eq_natDegree hh] at hd
  have hd' : h.natDegree ≤ n := (WithBot.coe_lt_coe.mp hd).le
  have hb := compactBrunFifth_normalized_seam hh hd' hn hu ht' hy S
    (fun p hp => hs p (hS hp))
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (sq_nonneg _)) ?_
  apply lt_of_eq_of_lt _ hlim
  have hn' : (0:ℝ) < n := by positivity
  field_simp

set_option maxHeartbeats 4000000 in
theorem compactBrunFifth_smooth_uniform {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : K[X], MovingPrimePower.Admissible n h →
      ∀ S ⊆ compactBrunThinSeam δ n, ∀ x : ℝ,
      |(∑ p ∈ S, s86SmoothDegreeWeight x n p.1 * s86SmoothDegreeWeight x n p.2 *
        compactBrunFifth n p.1 p.2 (Nat.clog 2 n) (30*(Nat.clog 2 n)^4)
          (n/(Nat.clog 2 n)^3) h) / ((qK K:ℝ)^n * movingSingular h)| < ε := by
  filter_upwards [compactBrunFifth_uniform (K := K) hδ (by positivity : 0 < ε/9)]
    with n hn
  intro h hh S hS x
  have hb := hn h hh.1 hh.2.1 S hS
  have hl := movingSingular_ge_ninth hh.2.2
  have hp : 0 < movingSingular h := lt_of_lt_of_le (by norm_num) hl
  let A (p : ℕ × ℕ) := compactBrunFifth n p.1 p.2 (Nat.clog 2 n)
    (30*(Nat.clog 2 n)^4) (n/(Nat.clog 2 n)^3) h / (qK K:ℝ)^n
  let w := s86SmoothDegreeWeight x n
  rw [← div_div, abs_div, abs_of_pos hp, div_lt_iff₀ hp, sum_div]
  simp only [mul_div_assoc (_ * _ : ℝ)]
  calc
    _ ≤ ∑ p ∈ S, |w p.1 * w p.2 * A p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S, (n:ℝ)^2 * |A p| := by
      apply sum_le_sum
      intro p _
      have hw (d : ℕ) : w d ≤ n :=
        (s94_smooth_weight_le_half x n d).trans (by linarith [Nat.cast_nonneg (α := ℝ) n])
      rw [abs_mul, abs_of_nonneg (mul_nonneg (s94_smooth_weight_nonneg x n p.1)
        (s94_smooth_weight_nonneg x n p.2)), pow_two]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hw _) (hw _)
        (s94_smooth_weight_nonneg x n p.2) (by positivity)) (abs_nonneg _)
    _ = (n:ℝ)^2 * ∑ p ∈ S, |A p| := (mul_sum ..).symm
    _ < ε/9 := hb
    _ ≤ ε * movingSingular h := by nlinarith

end
end SuperPolyChar2.Part63

end Part63CompactBrunLimit

-- Adapted for this bundle from SuperPolyChar2.Part63S86ThreeSmallest. See entry for licenses and changes.
section Part63S86ThreeSmallest
namespace SuperPolyChar2.Part63.S86.ThreeSmallest

open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part33a SuperPolyChar2.Part36b1a SuperPolyChar2.Part36b1b
open SuperPolyChar2.Part46l5 SuperPolyChar2.Part47e
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
def sieve (U : K[X]) : ℝ :=
  ((qK K:ℝ)^U.natDegree)⁻¹ * ((qK K:ℝ)^U.natDegree / (residueUnitCount U:ℝ))^2

set_option maxHeartbeats 4000000 in
def z (P : K[X]) : ℝ := ((qK K:ℝ)^P.natDegree)⁻¹

set_option maxHeartbeats 4000000 in
def powerWeight (P : K[X]) (e : ℕ) : ℝ := z P ^ e * ((1 - z P)⁻¹)^2

set_option maxHeartbeats 4000000 in
def v (P : K[X]) : ℝ := z P * ((1 - z P)⁻¹)^3

set_option maxHeartbeats 4000000 in
theorem sieve_nonneg (U : K[X]) : 0 ≤ sieve U := by
  unfold sieve
  positivity

set_option maxHeartbeats 4000000 in
theorem z_nonneg (P : K[X]) : 0 ≤ z P := by
  unfold z
  positivity

set_option maxHeartbeats 4000000 in
theorem powerWeight_nonneg (P : K[X]) (e : ℕ) : 0 ≤ powerWeight P e :=
  mul_nonneg (pow_nonneg (z_nonneg P) _) (sq_nonneg _)

variable [CharP K 2]
noncomputable local instance localFinite47x6 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite47x7 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
private theorem z_le_half {P : K[X]} (hi : Irreducible P) :
    z P ≤ 1/2 := by
  have hq : 2 ≤ (qK K:ℝ) := qK_cast_ge_two (K := K)
  have h : 2 ≤ (qK K:ℝ)^P.natDegree :=
    hq.trans ((le_of_eq (pow_one _).symm).trans (pow_le_pow_right₀
      (show 1 ≤ (qK K:ℝ) by linarith) hi.natDegree_pos))
  rw [z, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) h

set_option maxHeartbeats 4000000 in
theorem v_nonneg {P : K[X]} (hi : Irreducible P) : 0 ≤ v P := by
  have h : 0 < 1 - z P := by linarith [z_le_half hi]
  exact mul_nonneg (z_nonneg _) (pow_nonneg (inv_nonneg.mpr h.le) _)

set_option maxHeartbeats 4000000 in
theorem sieve_prime_power {P : K[X]} (hm : P.Monic) (hi : Irreducible P)
    {e : ℕ} (he : 0 < e) : sieve (P^e) = powerWeight P e := by
  have hq := qK_cast_pos (K := K)
  have he' : P.natDegree ≤ e * P.natDegree := Nat.le_mul_of_pos_left _ he
  have monot := Nat.pow_le_pow_right (n:=qK K) Fintype.card_pos
    (show e * P.natDegree - P.natDegree ≤ e * P.natDegree by omega)
  have hj : 0 < 1 - z P := by linarith [z_le_half hi]
  have ht : (residueUnitCount (P^e):ℝ) =
      (qK K:ℝ)^(e * P.natDegree) * (1 - z P) := by
    rw [Part48e.totient_prime_power hm hi he, Nat.cast_sub monot, Nat.cast_pow,
      Nat.cast_pow, mul_sub, mul_one]
    congr 1
    rw [z, ← div_eq_mul_inv, eq_div_iff (pow_pos hq _).ne', ← pow_add,
      Nat.sub_add_cancel he']
  have eq (t : ℝ) (ht : 0 < t) : t / (t * (1 - z P)) = (1 - z P)⁻¹ := by
    field_simp
  rw [sieve, hm.natDegree_pow, ht, eq _ (pow_pos hq _), powerWeight]
  congr 1
  rw [z, inv_pow, ← pow_mul, mul_comm P.natDegree e]

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem sieve_mul {A B : K[X]} (ha : A.Monic) (hb : B.Monic)
    (hc : IsCoprime A B) : sieve (A*B) = sieve A * sieve B := by
  simp only [sieve, ha.natDegree_mul hb, pow_add, residue_unit_mul ha hb hc, Nat.cast_mul,
    mul_inv_rev, mul_div_mul_comm, mul_pow]
  ring

set_option maxHeartbeats 4000000 in
private theorem sieve_product (D : Finset K[X]) (e : K[X] → ℕ)
    (h : ∀ P ∈ D, P.Monic ∧ Irreducible P ∧ 0 < e P) :
    sieve (∏ P ∈ D, P ^ e P) = ∏ P ∈ D, powerWeight P (e P) := by
  induction D using Finset.induction_on with
  | empty =>
    simp only [prod_empty, sieve, natDegree_one, pow_zero]
    rw [residueUnitCount, filter_true_of_mem (fun _ _ => isCoprime_one_right), card_univ,
      card_degreeLTK, natDegree_one, pow_zero]
    norm_num
  | @insert P D hP ih =>
    obtain ⟨pm, pi, pe⟩ := h P (mem_insert_self ..)
    have old Q (hQ : Q ∈ D) := h Q (mem_insert_of_mem hQ)
    have cop : IsCoprime (P ^ e P) (∏ Q ∈ D, Q ^ e Q) :=
      IsCoprime.prod_right (fun Q hQ => IsCoprime.pow_right
        (IsCoprime.pow_left (pi.coprime_iff_not_dvd.mpr (by
          intro dv
          exact hP ((monic_prime_dvd_prime_eq pm (old Q hQ).1 pi.prime
            (old Q hQ).2.1.prime dv) ▸ hQ)))))
    have hm := monic_prod_of_monic D (fun Q => Q ^ e Q)
      (fun Q hQ => (old Q hQ).1.pow _)
    rw [prod_insert hP, prod_insert hP, sieve_mul (pm.pow _) hm cop,
      sieve_prime_power pm pi pe, ih old]

set_option maxHeartbeats 4000000 in
theorem sieve_factor {U : K[X]} (hm : U.Monic) :
    sieve U = ∏ P ∈ irredSuppK U, powerWeight P (multK U P) := by
  have h := sieve_product (irredSuppK U) (multK U) (fun _ hp =>
    ⟨monic_of_mem_irredSuppK hp, irreducible_of_mem_irredSuppK hp,
      multK_pos_of_mem_irredSuppK hp⟩)
  rwa [← monic_eq_prod_irredSuppK hm] at h

set_option maxHeartbeats 4000000 in
theorem powerWeight_sum {P : K[X]} (hi : Irreducible P)
    (E : Finset ℕ) (he : ∀ e ∈ E, 0 < e) : (∑ e ∈ E, powerWeight P e) ≤ v P := by
  have hz := z_nonneg P
  have h1 : z P < 1 := by linarith [z_le_half hi]
  have hsum := (summable_geometric_of_lt_one hz h1).sum_le_tsum
    (insert 0 E) (fun i _ => pow_nonneg hz i)
  rw [tsum_geometric_of_lt_one hz h1, sum_insert (by
    intro h; exact (lt_irrefl 0) (he 0 h)), pow_zero] at hsum
  unfold powerWeight v
  rw [← sum_mul]
  apply (mul_le_mul_of_nonneg_right (show ∑ i ∈ E, z P ^ i ≤ (1 - z P)⁻¹ - 1 by
    linarith) (sq_nonneg ((1 - z P)⁻¹))).trans
  have h : 0 < 1 - z P := by linarith
  apply le_of_eq
  field_simp
  ring

set_option maxHeartbeats 4000000 in
theorem sieve_support_sum (A D : Finset K[X])
    (ha : ∀ U ∈ A, U.Monic ∧ irredSuppK U = D)
    (hd : ∀ P ∈ D, Irreducible P) :
    (∑ U ∈ A, sieve U) ≤ ∏ P ∈ D, v P := by
  let box (P : D) := A.image (fun U => multK U P.val)
  let vec (U : K[X]) (P : D) := multK U P.val
  have ext (U : K[X]) (hu : U ∈ A) : U = ∏ P : D, P.val ^ vec U P := by
    change U = ∏ P : D, P.val ^ multK U P.val
    rw [prod_coe_sort D (fun P => P ^ multK U P)]
    have e := monic_eq_prod_irredSuppK (ha U hu).1
    rwa [(ha U hu).2] at e
  have inj : Set.InjOn vec ↑A := by
    intro U hU V hV h
    exact (ext U hU).trans (by rw [h]; exact (ext V hV).symm)
  have mem : A.image vec ⊆ Fintype.piFinset box := by
    intro w hw
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hw
    exact Fintype.mem_piFinset.mpr (fun _ => mem_image_of_mem _ hU)
  calc
    _ ≤ ∑ w ∈ Fintype.piFinset box, ∏ P : D, powerWeight P.val (w P) := by
      apply sum_le_sum_of_injOn vec inj mem
      · intro U hU
        rw [sieve_factor (ha U hU).1, (ha U hU).2]
        exact le_of_eq (prod_coe_sort D (fun P => powerWeight P (multK U P))).symm
      · intro w _ _
        exact prod_nonneg fun P _ => powerWeight_nonneg P.val (w P)
    _ = ∏ P : D, ∑ e ∈ box P, powerWeight P.val e :=
      (Finset.prod_univ_sum box (fun P e => powerWeight P.val e)).symm
    _ ≤ ∏ P : D, v P.val := by
      apply prod_le_prod₀ (fun P _ => sum_nonneg (fun e _ => powerWeight_nonneg P.val e))
      intro P _
      apply powerWeight_sum (hd P.val P.property)
      intro e he
      obtain ⟨U, hU, rfl⟩ := mem_image.mp he
      exact multK_pos_of_mem_irredSuppK (by rw [(ha U hU).2]; exact P.property)
    _ = _ := prod_coe_sort D v

set_option maxHeartbeats 4000000 in
theorem chord {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) :
    ((1 - s)⁻¹)^3 ≤ 1 + 14 * s := by
  have p : 0 < 1 - s := by linarith
  have h : 0 ≤ s * (1 - 2 * s) * (11 - 17 * s + 7 * s^2) := by
    exact mul_nonneg (mul_nonneg hs (by linarith)) (by nlinarith [sq_nonneg s])
  rw [inv_pow, ← one_div, div_le_iff₀ (pow_pos p _)]
  linarith

set_option maxHeartbeats 4000000 in
theorem v_layer (D : Finset K[X]) {j : ℕ} (hj : 0 < j)
    (hd : ∀ P ∈ D, P.Monic ∧ Irreducible P ∧ P.natDegree = j) :
    (j:ℝ) * (∑ P ∈ D, v P) ≤ 1 + 14 * (1/2:ℝ)^j := by
  have hi : D ⊆ monicIrredFinsetK K j := by
    intro P hP
    exact mem_monicIrredFinsetK.mpr ⟨(hd P hP).1, (hd P hP).2.2, (hd P hP).2.1⟩
  have hc : (j:ℝ) * D.card ≤ (qK K:ℝ)^j := by
    have he : j * D.card ≤ qK K ^ j :=
      (Nat.mul_le_mul_left j (card_le_card hi)).trans (Iq_upper_bound (K := K) hj)
    exact_mod_cast he
  let s := ((qK K:ℝ)^j)⁻¹
  have hq := qK_cast_ge_two (K:=K)
  have hqj := pow_pos (qK_cast_pos (K:=K)) j
  have hs : 0 ≤ s := (inv_pos.mpr hqj).le
  have hh : s ≤ (1/2:ℝ)^j := by
    rw [one_div, inv_pow]
    exact (inv_le_inv₀ hqj (by positivity : 0 < (2:ℝ)^j)).mpr
      (pow_le_pow_left₀ (by norm_num) hq j)
  have hl : (1/2:ℝ)^j ≤ 1/2 :=
    (pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) hj).trans_eq (pow_one _)
  have h : 0 ≤ ((1 - s)⁻¹)^3 := by
    have : 0 < 1 - s := by linarith
    positivity
  have eq (P : K[X]) (hp : P ∈ D) : v P = s * ((1 - s)⁻¹)^3 := by
    simp only [v, z, (hd P hp).2.2, s]
  rw [sum_congr rfl eq, sum_const, nsmul_eq_mul, ← mul_assoc]
  apply (mul_le_mul_of_nonneg_right hc (mul_nonneg hs h)).trans
  rw [← mul_assoc, show (qK K:ℝ)^j * s = 1 from mul_inv_cancel₀ hqj.ne', one_mul]
  exact (chord hs (hh.trans hl)).trans (by linarith)

set_option maxHeartbeats 4000000 in
private theorem half_geo (E : Finset ℕ) (he : ∀ j ∈ E, 0 < j) :
    (∑ j ∈ E, (1/2:ℝ)^j) ≤ 1 := by
  have hz : 0 ≤ (1/2:ℝ) := by norm_num
  have h1 : (1/2:ℝ) < 1 := by norm_num
  have h := (summable_geometric_of_lt_one hz h1).sum_le_tsum
    (insert 0 E) (fun i _ => pow_nonneg hz i)
  rw [tsum_geometric_of_lt_one hz h1, sum_insert (by
    intro h; exact (lt_irrefl 0) (he 0 h)), pow_zero] at h
  linarith

set_option maxHeartbeats 4000000 in
theorem v_tail (D : Finset K[X]) {t L : ℕ} (ht : 0 < t) (htL : t ≤ L)
    {Y : ℝ} (hy : (L:ℝ) ≤ Y)
    (hd : ∀ P ∈ D, P.Monic ∧ Irreducible P ∧ t ≤ P.natDegree ∧ P.natDegree ≤ L) :
    (∑ P ∈ D, v P) ≤ Real.log (Y / t) + 15 := by
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hn : (L:ℝ) ≤ (t:ℝ) * (Y / t) := by rwa [mul_div_cancel₀ _ ht'.ne']
  have hj (j) (hj : j ∈ Ico t (L+1)) : 0 < j := ht.trans_le (mem_Ico.mp hj).1
  have hdeg (P : K[X]) (hp : P ∈ D) : P.natDegree ∈ Ico t (L+1) :=
    mem_Ico.mpr ⟨(hd P hp).2.2.1, (hd P hp).2.2.2.trans_lt (Nat.lt_succ_self _)⟩
  rw [← sum_fiberwise_of_maps_to hdeg v]
  calc
    _ ≤ ∑ j ∈ Ico t (L+1), (1/(j:ℝ) + 14 * (1/2:ℝ)^j) := by
      apply sum_le_sum
      intro j h
      have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj j h
      have lj := v_layer (D.filter (fun P => P.natDegree = j)) (hj j h)
        (fun P hP => ⟨(hd P (mem_filter.mp hP).1).1, (hd P (mem_filter.mp hP).1).2.1,
          (mem_filter.mp hP).2⟩)
      apply le_of_mul_le_mul_left _ (by linarith : 0 < (j:ℝ))
      rw [mul_add, mul_div_cancel₀ _ (by linarith : (j:ℝ) ≠ 0)]
      exact lj.trans (add_le_add le_rfl (le_mul_of_one_le_left (by positivity) hj'))
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      have hh := harmonic_bound ht htL hn
      unfold harmonic at hh
      linarith [half_geo _ hj]

set_option maxHeartbeats 4000000 in
theorem euler_tail (D : Finset K[X]) {t L : ℕ} (ht : 0 < t) (htL : t ≤ L)
    {Y : ℝ} (hy : (L:ℝ) ≤ Y)
    (hd : ∀ P ∈ D, P.Monic ∧ Irreducible P ∧ t ≤ P.natDegree ∧ P.natDegree ≤ L) :
    (∏ P ∈ D, (1 + 2 * v P)) ≤ Real.exp 30 * (Y / t)^2 := by
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hy' : 0 < Y := lt_of_lt_of_le (by exact_mod_cast ht.trans_le htL) hy
  calc
    _ ≤ ∏ P ∈ D, Real.exp (2 * v P) := by
      apply prod_le_prod₀
      · intro P hp
        have := v_nonneg (hd P hp).2.1
        positivity
      · intro P _
        rw [add_comm]
        exact Real.add_one_le_exp _
    _ ≤ Real.exp (30 + 2 * Real.log (Y / t)) := by
      rw [← Real.exp_sum, ← mul_sum, Real.exp_le_exp]
      linarith [v_tail D ht htL hy hd]
    _ = _ := by
      rw [Real.exp_add, two_mul, Real.exp_add, Real.exp_log (by positivity), pow_two]

set_option maxHeartbeats 4000000 in
def first (S : Finset K[X]) : K[X] :=
  if h : S.Nonempty then (S.exists_min_image natDegree h).choose else 0

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem first_spec {S : Finset K[X]} (hs : S.Nonempty) :
    first S ∈ S ∧ ∀ P ∈ S, (first S).natDegree ≤ P.natDegree := by
  rw [first, dite_eq_left hs]
  exact (S.exists_min_image natDegree hs).choose_spec

set_option maxHeartbeats 4000000 in
def budget (Y : ℝ) : ℕ → Finset K[X] → ℝ
  | 0, S => 2 ^ S.card
  | k+1, S => if S = ∅ then 1 else
      (first S).natDegree / Y * budget Y k (S.erase (first S))

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem budget_nonneg {Y : ℝ} (hy : 0 < Y) (k : ℕ) (S : Finset K[X]) :
    0 ≤ budget Y k S := by
  induction k generalizing S with
  | zero => rw [budget]; positivity
  | succ k ih =>
    rw [budget]
    split
    · exact zero_le_one
    · exact mul_nonneg (by positivity) (ih _)

set_option maxHeartbeats 4000000 in
def w (Y : ℝ) (P : K[X]) : ℝ := (P.natDegree:ℝ) / Y * v P

set_option maxHeartbeats 4000000 in
def high (D : Finset K[X]) (P : K[X]) := D.filter (fun Q => P.natDegree ≤ Q.natDegree)

set_option maxHeartbeats 4000000 in
def low (D : Finset K[X]) (P : K[X]) := D.filter (fun Q => Q.natDegree ≤ P.natDegree)

set_option maxHeartbeats 4000000 in
def mass (Y : ℝ) (k : ℕ) (D : Finset K[X]) :=
  ∑ S ∈ D.powerset, budget Y k S * ∏ P ∈ S, v P

set_option maxHeartbeats 4000000 in
private theorem w_nonneg {Y : ℝ} (hy : 0 < Y) {P : K[X]} (hp : Irreducible P) :
    0 ≤ w Y P := mul_nonneg (by positivity) (v_nonneg hp)

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem mass_zero (Y : ℝ) (D : Finset K[X]) :
    mass Y 0 D = ∏ P ∈ D, (1 + 2 * v P) := by
  unfold mass
  rw [prod_one_add]
  apply sum_congr rfl
  intro S _
  rw [budget, prod_mul_distrib, prod_const]

set_option maxHeartbeats 4000000 in
theorem mass_step {Y : ℝ} (hy : 0 < Y) (k : ℕ) {D E : Finset K[X]}
    (hd : ∀ P ∈ D, Irreducible P) (he : E ⊆ D) :
    mass Y (k+1) E ≤ 1 + ∑ P ∈ E, w Y P * mass Y k (high D P) := by
  have h0 : (∅ : Finset K[X]) ∈ E.powerset := mem_powerset.mpr (empty_subset _)
  let B := E.powerset.erase ∅
  have hs (S) (h : S ∈ B) : S.Nonempty ∧ S ⊆ E :=
    ⟨nonempty_iff_ne_empty.mpr (mem_erase.mp h).1,
      mem_powerset.mp (mem_erase.mp h).2⟩
  have hm (S) (h : S ∈ B) : first S ∈ E := (hs S h).2 (first_spec (hs S h).1).1
  unfold mass
  rw [← add_sum_erase _ _ h0, budget, ite_eq_left rfl, prod_empty, mul_one,
    ← sum_fiberwise_of_maps_to hm]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro P hp
  rw [mul_sum]
  let A := B.filter (fun S => first S = P)
  have member (S) (h : S ∈ A) : P ∈ S := by
    rw [← (mem_filter.mp h).2]
    exact (first_spec (hs S (mem_filter.mp h).1).1).1
  have inj : Set.InjOn (fun S : Finset K[X] => S.erase P) ↑A := by
    intro S hS R hR h
    exact (insert_erase (member S hS)).symm.trans
      ((congrArg (insert P) h).trans (insert_erase (member R hR)))
  have into : A.image (fun S => S.erase P) ⊆ (high D P).powerset := by
    intro R hR
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hR
    obtain ⟨a,b⟩ := mem_filter.mp hS
    apply mem_powerset.mpr
    intro Q hQ
    have hQS := mem_of_mem_erase hQ
    exact mem_filter.mpr ⟨he ((hs S a).2 hQS), b ▸ (first_spec (hs S a).1).2 Q hQS⟩
  apply sum_le_sum_of_injOn _ inj into
  · intro S h
    have hSP := member S h
    rw [budget, ite_eq_right (hs S (mem_filter.mp h).1).1.ne_empty, (mem_filter.mp h).2,
      ← mul_prod_erase _ _ hSP, w]
    exact le_of_eq (by ring)
  · intro R hR _
    exact mul_nonneg (w_nonneg hy (hd P (he hp)))
      (mul_nonneg (budget_nonneg hy _ _) (prod_nonneg fun Q hQ =>
        v_nonneg (hd Q (mem_filter.mp ((mem_powerset.mp hR) hQ)).1)))

set_option maxHeartbeats 4000000 in
theorem w_low {Y : ℝ} (hy : 0 < Y) (D : Finset K[X]) (L : ℕ)
    (hd : ∀ P ∈ D, P.Monic ∧ Irreducible P ∧ P.natDegree ≤ L) :
    (∑ P ∈ D, w Y P) ≤ 8 * L / Y := by
  have him (P : K[X]) (hp : P ∈ D) : P.natDegree ∈ Ico 1 (L+1) :=
    mem_Ico.mpr ⟨(hd P hp).2.1.natDegree_pos, (hd P hp).2.2.trans_lt (Nat.lt_succ_self _)⟩
  rw [← sum_fiberwise_of_maps_to him]
  calc
    _ ≤ ∑ _j ∈ Ico 1 (L+1), 8 / Y := by
      apply sum_le_sum
      intro j h
      have hj := (mem_Ico.mp h).1
      have hb := v_layer (D.filter (fun P => P.natDegree = j)) hj
        (fun P hp => ⟨(hd P (mem_filter.mp hp).1).1, (hd P (mem_filter.mp hp).1).2.1,
          (mem_filter.mp hp).2⟩)
      have hh : (1/2:ℝ)^j ≤ 1/2 :=
        (pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) hj).trans_eq (pow_one _)
      have eq (P) (hp : P ∈ D.filter (fun P => P.natDegree = j)) :
          w Y P = j / Y * v P := by rw [w, (mem_filter.mp hp).2]
      rw [sum_congr rfl eq, ← mul_sum, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) hy.le
    _ = _ := by rw [sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul]; ring

omit [CharP K 2] [Fintype K] in
set_option maxHeartbeats 4000000 in
private theorem flip_tails (D : Finset K[X]) (f g : K[X] → ℝ) :
    (∑ P ∈ D, f P * ∑ Q ∈ high D P, g Q) =
      ∑ Q ∈ D, (∑ P ∈ low D Q, f P) * g Q := by
  simp only [high, low, sum_filter, mul_sum, sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]
  exact sum_comm

set_option maxHeartbeats 4000000 in
private theorem peel {Y : ℝ} (hy : 0 < Y) (D : Finset K[X]) (k : ℕ)
    (hd : ∀ P ∈ D, Irreducible P) (f : K[X] → ℝ) (hf : ∀ P ∈ D, 0 ≤ f P) :
    (∑ P ∈ D, f P * mass Y (k+1) (high D P)) ≤
      (∑ P ∈ D, f P) + ∑ Q ∈ D, ((∑ P ∈ low D Q, f P) * w Y Q) * mass Y k (high D Q) := by
  calc
    _ ≤ ∑ P ∈ D, f P * (1 + ∑ Q ∈ high D P, w Y Q * mass Y k (high D Q)) :=
      sum_le_sum fun P hp => mul_le_mul_of_nonneg_left
        (mass_step hy k hd (filter_subset _ D)) (hf P hp)
    _ = _ := by
      simp only [mul_add, mul_one, sum_add_distrib, mul_assoc]
      rw [flip_tails]

set_option maxHeartbeats 4000000 in
private theorem low_square {Y : ℝ} (hy : 0 < Y) (D : Finset K[X]) {L : ℕ}
    (hd : ∀ P ∈ D, P.Monic ∧ Irreducible P ∧ P.natDegree ≤ L)
    (E : Finset K[X]) (he : E ⊆ D) (t : ℕ) (ht : ∀ Q ∈ E, Q.natDegree ≤ t) :
    (∑ Q ∈ E, (∑ P ∈ low D Q, w Y P) * w Y Q) ≤ (8 * t / Y)^2 := by
  have h (F : Finset K[X]) (hf : F ⊆ D) (hft : ∀ Q ∈ F, Q.natDegree ≤ t) :
      (∑ Q ∈ F, w Y Q) ≤ 8 * t / Y :=
    w_low hy F t (fun P hp => ⟨(hd P (hf hp)).1, (hd P (hf hp)).2.1, hft P hp⟩)
  calc
    _ ≤ ∑ Q ∈ E, (8 * t / Y) * w Y Q := by
      apply sum_le_sum
      intro Q hQ
      exact mul_le_mul_of_nonneg_right (h _ (filter_subset _ D)
        (fun P hp => (mem_filter.mp hp).2.trans (ht Q hQ)))
        (w_nonneg hy (hd Q (he hQ)).2.1)
    _ ≤ _ := by
      rw [← mul_sum, sq]
      exact mul_le_mul_of_nonneg_left (h E he ht) (by positivity)

set_option maxHeartbeats 4000000 in
theorem mass_three {Y : ℝ} (hy : 0 < Y) (D : Finset K[X]) {L : ℕ} (hl : (L:ℝ) ≤ Y)
    (hd : ∀ P ∈ D, P.Monic ∧ Irreducible P ∧ P.natDegree ≤ L) :
    mass Y 3 D ≤ 73 + 512 * Real.exp 30 := by
  let f (Q : K[X]) := (∑ P ∈ low D Q, w Y P) * w Y Q
  have hi (P) (hp : P ∈ D) := (hd P hp).2.1
  have hw (P) (hp : P ∈ D) := w_nonneg hy (hi P hp)
  have hf (Q) (hq : Q ∈ D) : 0 ≤ f Q :=
    mul_nonneg (sum_nonneg (fun P hp => hw P (mem_filter.mp hp).1)) (hw Q hq)
  have hl' : 8 * (L:ℝ) / Y ≤ 8 := (div_le_iff₀ hy).mpr (by linarith)
  have h1 := (w_low hy D L hd).trans hl'
  have h2 : (∑ Q ∈ D, f Q) ≤ 64 := by
    refine (low_square hy D hd D (Subset.refl _) L (fun Q hq => (hd Q hq).2.2)).trans ?_
    nlinarith [show 0 ≤ 8 * (L:ℝ) / Y by positivity]
  have h3 : (∑ R ∈ D, ((∑ Q ∈ low D R, f Q) * w Y R) * mass Y 0 (high D R)) ≤
      512 * Real.exp 30 := by
    calc
      _ ≤ ∑ R ∈ D, 64 * Real.exp 30 * w Y R := by
        apply sum_le_sum
        intro R hr
        have ht := (hi R hr).natDegree_pos
        have ht' : 0 < (R.natDegree:ℝ) := by exact_mod_cast ht
        have he : mass Y 0 (high D R) ≤ Real.exp 30 * (Y / R.natDegree)^2 := by
          rw [mass_zero]
          apply euler_tail _ ht (hd R hr).2.2 hl
          intro P hp
          obtain ⟨hP,hdeg⟩ := mem_filter.mp hp
          exact ⟨(hd P hP).1, hi P hP, hdeg, (hd P hP).2.2⟩
        have lo : (∑ Q ∈ low D R, f Q) ≤ (8 * R.natDegree / Y)^2 :=
          low_square hy D hd (low D R) (filter_subset _ _) R.natDegree
            (fun Q hq => (mem_filter.mp hq).2)
        have nonneg : 0 ≤ ∑ Q ∈ low D R, f Q :=
          sum_nonneg (fun Q hq => hf Q (mem_filter.mp hq).1)
        calc
          _ ≤ ((∑ Q ∈ low D R, f Q) * w Y R) * (Real.exp 30 * (Y / R.natDegree)^2) :=
            mul_le_mul_of_nonneg_left he (mul_nonneg nonneg (hw R hr))
          _ ≤ ((8 * R.natDegree / Y)^2 * w Y R) * (Real.exp 30 * (Y / R.natDegree)^2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right lo (hw R hr)) (by positivity)
          _ = _ := by field_simp; ring
      _ ≤ _ := by
        rw [← mul_sum]
        apply (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 64 * Real.exp 30)).trans
        exact le_of_eq (by ring)
  have e2 := (peel hy D 0 hi f hf).trans (add_le_add h2 h3)
  have e1 := (peel hy D 1 hi (w Y) hw).trans (add_le_add h1 e2)
  exact (mass_step hy 2 hi (Subset.refl D)).trans ((add_le_add le_rfl e1).trans (by linarith))

set_option maxHeartbeats 4000000 in
theorem sieve_three {Y : ℝ} (hy : 0 < Y) (A : Finset K[X]) {L : ℕ} (hl : (L:ℝ) ≤ Y)
    (hm : ∀ U ∈ A, U.Monic)
    (hs : ∀ U ∈ A, ∀ P ∈ irredSuppK U, P.natDegree ≤ L) :
    (∑ U ∈ A, sieve U * budget Y 3 (irredSuppK U)) ≤ 73 + 512 * Real.exp 30 := by
  let D := A.biUnion irredSuppK
  have hd (P : K[X]) (hp : P ∈ D) : P.Monic ∧ Irreducible P ∧ P.natDegree ≤ L := by
    obtain ⟨U,hU,hP⟩ := mem_biUnion.mp hp
    exact ⟨monic_of_mem_irredSuppK hP, irreducible_of_mem_irredSuppK hP, hs U hU P hP⟩
  have h (U : K[X]) (hu : U ∈ A) : irredSuppK U ∈ D.powerset :=
    mem_powerset.mpr (fun _ hp => mem_biUnion.mpr ⟨U,hu,hp⟩)
  rw [← sum_fiberwise_of_maps_to h]
  refine le_trans ?_ (mass_three hy D hl hd)
  unfold mass
  apply sum_le_sum
  intro S hS
  let B := A.filter (fun U => irredSuppK U = S)
  have hB (U) (hu : U ∈ B) := And.intro (hm U (mem_filter.mp hu).1) (mem_filter.mp hu).2
  have eq (U) (hu : U ∈ B) : sieve U * budget Y 3 (irredSuppK U) =
      budget Y 3 S * sieve U := by rw [(hB U hu).2, mul_comm]
  rw [sum_congr rfl eq, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (sieve_support_sum B S hB
    (fun P hp => (hd P (mem_powerset.mp hS hp)).2.1)) (budget_nonneg hy _ _)

set_option maxHeartbeats 4000000 in
theorem sieve_profiles (Kmax : ℕ) {a n : ℕ} (ha : 0 < a) (han : a ≤ n)
    {x : ℝ} (hx : 20000 < x) (hax : (n:ℝ) ≤ a * x)
    {Y : ℝ} (hy : 0 < Y) (A : Finset K[X]) {L : ℕ} (hl : (L:ℝ) ≤ Y)
    (hm : ∀ U ∈ A, U.Monic) (hu : ∀ U ∈ A, 5 * U.natDegree ≤ 2 * n)
    (hs : ∀ U ∈ A, ∀ P ∈ irredSuppK U, P.natDegree ≤ L)
    {C : ℝ} (hc : 0 ≤ C)
    (henergy : ∀ U ∈ A, (∑ i ∈ range (n - U.natDegree + 1), (profile x n U i)^2) ≤
      (n:ℝ) * (C * budget Y 3 (irredSuppK U))^2 / x^3) :
    (n:ℝ) * (∑ U ∈ A, sieve U * (∑ k ∈ range Kmax,
      exactLayer (Ico a (n+1)) (k+2) (n-U.natDegree) (fun d => |cube univ d (profile x n U) 0|))) ≤
    ((1000/27 * Real.exp (3 * Real.sqrt 2)) * Real.sqrt (1 + Real.log x) * C /
      x ^ smoothCollarExponent) * (73 + 512 * Real.exp 30) := by
  have hx' : 0 < x := by linarith
  have hh : 0 ≤ 1 + Real.log x := by linarith [Real.log_nonneg (by linarith : 1 ≤ x)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (sieve_three hy A hl hm hs) (by positivity))
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro U hU
  have h := profile_normalized Kmax ha han hx hax (hm U hU) (hu U hU) (sq_nonneg _) (henergy U hU)
  rw [Real.sqrt_mul hh, Real.sqrt_sq (mul_nonneg hc (budget_nonneg hy _ _))] at h
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left h (sieve_nonneg U)).trans
  exact le_of_eq (by ring)

end

end SuperPolyChar2.Part63.S86.ThreeSmallest

end Part63S86ThreeSmallest

-- Adapted for this bundle from SuperPolyChar2.Part63S94CompactBridge. See entry for licenses and changes.
section Part63S94CompactBridge
namespace SuperPolyChar2.Part63

open Polynomial Finset Part46f Part46h1
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem s94_smooth_cross_channel {n : ℕ} (hn : 0 < n) {h : K[X]}
    (hd : h.degree < n) (w : ℕ → ℝ) :
    movingGatedBracket n h (movingSmoothDivisor n w) (movingSmoothCofactor n w) =
      movingGatedBracket n h (movingSmoothDivisor n w) (movingSmoothCollar n w) -
      movingGatedBracket n h (movingSmoothDivisor n w) movingLambda +
      movingGatedBracket n h (movingSmoothDivisor n w) (movingSmoothDivisor n w) := by
  unfold movingGatedBracket
  rw [← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro f _
  by_cases hu : IsCoprime h f.val
  · have hg : f.val+h ∈ monics K n :=
      mem_monic_layer.mpr ((monicMovingShift hd) f).property
    have H := movingSmoothWeight_complement hn hg w
    rw [movingSmoothWeight_eq_sub] at H
    simp only [hu, ite_true]
    rw [H]
    ring
  · simp [hu]

set_option maxHeartbeats 4000000 in
theorem s94_smooth_compact_channels (x : ℝ) {n : ℕ} (hn : 0 < n) {h : K[X]}
    (hd : h.degree < n) :
    let w := s86SmoothDegreeWeight x n
    s86MovingCompact x n h =
      2 * movingGatedBracket n h (movingSmoothDivisor n w) movingLambda -
      movingGatedBracket n h (movingSmoothDivisor n w) (movingSmoothDivisor n w) -
      2 * movingGatedBracket n h (movingSmoothDivisor n w) (movingSmoothCollar n w) +
      movingGatedBracket n h (movingSmoothCofactor n w) (movingSmoothCofactor n w) := by
  dsimp only
  rw [s86MovingCompact_three x n hd,
    s94_smooth_cross_channel hn hd (s86SmoothDegreeWeight x n)]
  ring

end
end SuperPolyChar2.Part63

end Part63S94CompactBridge

