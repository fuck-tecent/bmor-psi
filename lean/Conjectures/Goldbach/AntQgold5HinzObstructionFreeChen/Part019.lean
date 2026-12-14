import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.LogDeriv
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part018

section
namespace GoldbachDot.HinzDiskBlaschke
open Complex

 
noncomputable def factor (R : ℝ) (a z : ℂ) : ℂ :=
  (R:ℂ) * (z-a) / ((R:ℂ)^2 - star a*z)

theorem denominator_ne_zero {R : ℝ} {a z : ℂ}
    (hR : 0<R) (ha : ‖a‖<R) (hz : ‖z‖≤R) :
    (R:ℂ)^2 - star a*z ≠ 0 := by
  intro he
  have hn := congrArg norm (sub_eq_zero.mp he)
  rw [norm_pow,Complex.norm_of_nonneg hR.le,norm_mul,norm_star] at hn
  have hh : ‖a‖*‖z‖ < R^2 := calc
    _ ≤ ‖a‖*R := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
    _ < _ := by rw [pow_two]; exact mul_lt_mul_of_pos_right ha hR
  linarith

theorem norm_factor_eq_one_on_sphere {R : ℝ} {a z : ℂ}
    (hR : 0<R) (ha : ‖a‖<R) (hz : ‖z‖=R) :
    ‖factor R a z‖ = 1 := by
  have hx := denominator_ne_zero hR ha hz.le
  have hn : ‖(R:ℂ)^2 - star a*z‖ = R*‖z-a‖ := by
    have hident : (R:ℂ)^2 - star a*z = z*star (z-a) := by
      have hstar : z*star z = (R:ℂ)^2 := by
        change z*(starRingEnd ℂ) z = (R:ℂ)^2
        rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
        push_cast
        rfl
      rw [star_sub,mul_sub,hstar,mul_comm z (star a)]
    rw [hident,norm_mul,norm_star,hz]
  unfold factor
  rw [norm_div,norm_mul,Complex.norm_of_nonneg hR.le,←hn,div_self (norm_ne_zero_iff.mpr hx)]

 

theorem correction_bound {R r : ℝ} {a z : ℂ} (hR : 0<R) (hr : r<R)
    (ha : ‖a‖<R) (hz : ‖z‖≤r) :
    ‖star a / ((R:ℂ)^2 - star a*z)‖ ≤ 1/(R-r) := by
  have hlow : R*(R-r) ≤ ‖(R:ℂ)^2 - star a*z‖ := by
    have hreverse := norm_sub_norm_le ((R:ℂ)^2) (star a*z)
    rw [norm_pow,Complex.norm_of_nonneg hR.le,norm_mul,norm_star] at hreverse
    have hmul : ‖a‖*‖z‖ ≤ R*r := mul_le_mul ha.le hz (norm_nonneg _) hR.le
    nlinarith
  have hpos : 0 < ‖(R:ℂ)^2 - star a*z‖ :=
    (mul_pos hR (sub_pos.mpr hr)).trans_le hlow
  rw [norm_div,norm_star,div_le_div_iff₀ hpos (sub_pos.mpr hr),one_mul]
  exact (mul_le_mul_of_nonneg_right ha.le (sub_nonneg.mpr hr.le)).trans hlow


theorem factor_log_derivative {R : ℝ} {a z : ℂ} (hR : 0<R)
    (ha : ‖a‖<R) (hz : ‖z‖≤R) (hza : z≠a) :
    deriv (factor R a) z / factor R a z =
      (z-a)⁻¹ + star a / ((R:ℂ)^2 - star a*z) := by
  have hn := denominator_ne_zero hR ha hz
  have hR' : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have dnum : HasDerivAt (fun w : ℂ => (R:ℂ)*(w-a)) (R:ℂ) z := by
    simpa using ((hasDerivAt_id z).sub_const a).const_mul (R:ℂ)
  have dden : HasDerivAt (fun w : ℂ => (R:ℂ)^2-star a*w) (-star a) z := by
    change HasDerivAt ((fun _ : ℂ => (R:ℂ)^2) - (fun w => star a*w)) (-star a) z
    simpa only [zero_sub,mul_one,id_eq] using (hasDerivAt_const z ((R:ℂ)^2)).sub ((hasDerivAt_id z).const_mul (star a))
  have hder : HasDerivAt (factor R a)
      (((R:ℂ)*((R:ℂ)^2-star a*z) - (R:ℂ)*(z-a)*(-star a))/((R:ℂ)^2-star a*z)^2) z :=
    dnum.div dden hn
  rw [hder.deriv]
  unfold factor
  field_simp [hn,hR',sub_ne_zero.mpr hza]
  <;> ring

end GoldbachDot.HinzDiskBlaschke

end

section
namespace GoldbachDot.HinzDiskLogBound
open Complex Set Metric

 

theorem normalized_log_deriv_bound {g : ℂ → ℂ} {c z : ℂ} {r R M : ℝ}
    (hr : 0 ≤ r) (hrR : r<R) (hM : 0<M) (hg : DifferentiableOn ℂ g (ball c R))
    (hRe : ∀ w ∈ ball c R, (g w).re ≤ M) (hc : g c=0)
    (hz : z∈closedBall c r) :
    ‖deriv g z‖ ≤ 8*M*R/(R-r)^2 := by
  let δ := (R-r)/2
  have hδ : 0<δ := by dsimp [δ]; linarith
  have hRp : 0<R := hr.trans_lt hrR
  have hδR : r+δ<R := by dsimp [δ]; linarith
  have hsub : closedBall z δ ⊆ ball c R := by
    intro w hw
    rw [mem_closedBall] at hw hz
    exact (dist_triangle w z c).trans_lt ((add_le_add hw hz).trans_lt (by linarith))
  have hdiff : DifferentiableOn ℂ (fun w => g (c+w)) (ball 0 R) := by
    apply hg.comp ((differentiable_const c).add differentiable_id).differentiableOn
    intro w hw
    simpa [mem_ball,dist_eq_norm] using hw
  have hcalc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ
    (hg.diffContOnCl_ball hsub) (C := 2*M*R/δ) (by
      intro w hw
      have hm : w ∈ ball c R := hsub (sphere_subset_closedBall hw)
      have hdist : ‖w-c‖ ≤ r+δ := by
        rw [mem_sphere,dist_eq_norm] at hw
        rw [mem_closedBall,dist_eq_norm] at hz
        have hh := norm_add_le (w-z) (z-c)
        rw [sub_add_sub_cancel] at hh
        rw [hw] at hh
        linarith
      have hb := Complex.borelCaratheodory_zero (f:=fun u => g (c+u)) hM hdiff
        (fun v hv => hRe _ (by simpa [mem_ball,dist_eq_norm] using hv)) hRp
        (z:=w-c) (by simpa [mem_ball,dist_eq_norm] using hm) (by simpa using hc)
      have he : c+(w-c)=w := by ring
      rw [he] at hb
      refine hb.trans ?_
      have hd : δ ≤ R - ‖w-c‖ := by dsimp [δ] at *; linarith
      calc
        _ ≤ (2*M*R)/(R-‖w-c‖) := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hdist.trans hδR.le) (by positivity)) (hδ.le.trans hd)
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hδ hd)
  refine hcalc.trans_eq ?_
  dsimp [δ]
  field_simp
  <;> ring

end GoldbachDot.HinzDiskLogBound

end

section
namespace GoldbachDot.HinzDiskDerivative
open Complex Set Metric HinzDiskBlaschke
open scoped BigOperators

set_option maxHeartbeats 700000 in
theorem factor_ne_zero {R : ℝ} {a z : ℂ} (hR : 0<R) (ha : ‖a‖<R)
    (hz : ‖z‖≤R) (hza : z≠a) : factor R a z ≠ 0 := by
  unfold factor
  exact div_ne_zero (mul_ne_zero (by exact_mod_cast hR.ne') (sub_ne_zero.mpr hza))
    (denominator_ne_zero hR ha hz)

set_option maxHeartbeats 700000 in
theorem diffAt_factor {R : ℝ} {a z : ℂ} (hR : 0<R) (ha : ‖a‖<R) (hz : ‖z‖≤R) :
    DifferentiableAt ℂ (factor R a) z := by
  have hn := denominator_ne_zero hR ha hz
  have dnum : HasDerivAt (fun w : ℂ => (R:ℂ)*(w-a)) (R:ℂ) z := by
    simpa using ((hasDerivAt_id z).sub_const a).const_mul (R:ℂ)
  have dden : HasDerivAt (fun w : ℂ => (R:ℂ)^2-star a*w) (-star a) z := by
    change HasDerivAt ((fun _ : ℂ => (R:ℂ)^2) - (fun w => star a*w)) (-star a) z
    simpa only [zero_sub,mul_one,id_eq] using (hasDerivAt_const z ((R:ℂ)^2)).sub ((hasDerivAt_id z).const_mul (star a))
  exact (dnum.div dden hn).differentiableAt

 

set_option maxHeartbeats 700000 in
theorem finite_blaschke_log_deriv_bound {f g : ℂ → ℂ} {r R M : ℝ} {z C : ℂ}
    (S : Finset ℂ) (m : ℂ → ℕ) (hr : 0≤r) (hR : r<R) (hM : 0<M) (hC : C≠0)
    (ha : ∀ a ∈ S, ‖a‖<R) (hz : ‖z‖≤r) (hza : z∉S)
    (hg : DifferentiableOn ℂ g (ball 0 R))
    (hRe : ∀ w ∈ ball 0 R, (g w).re≤M) (hg0 : g 0=0)
    (he : EqOn f (fun w => (∏ a ∈ S, factor R a w ^ m a) * (exp (g w)*C)) (ball 0 R)) :
    ‖logDeriv f z - ∑ a ∈ S, (m a:ℂ)*(z-a)⁻¹‖ ≤
      8*M*R/(R-r)^2 + (∑ a ∈ S, (m a:ℝ))/(R-r) := by
  classical
  have hRp := hr.trans_lt hR
  have hzR : ‖z‖≤R := hz.trans hR.le
  have hzM : z∈ball (0:ℂ) R := mem_ball_zero_iff.mpr (hz.trans_lt hR)
  have hfd (a) (hma : a ∈ S) : DifferentiableAt ℂ (factor R a) z :=
    diffAt_factor hRp (ha a hma) hzR
  have hfn (a) (hma : a ∈ S) : factor R a z ≠ 0 :=
    factor_ne_zero hRp (ha a hma) hzR (by rintro rfl; exact hza hma)
  have hgd := (hg z hzM).differentiableAt (isOpen_ball.mem_nhds hzM)
  have hP : DifferentiableAt ℂ (∏ a ∈ S, (fun w => factor R a w ^ m a)) z :=
    DifferentiableAt.finsetProd (fun a ha' => (hfd a ha').pow _)
  have hPn : (∏ a ∈ S, (fun w => factor R a w ^ m a)) z ≠ 0 := by
    rw [Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr (fun a ha' => pow_ne_zero _ (hfn a ha'))
  have heq : f =ᶠ[nhds z] (∏ a ∈ S, (fun w => factor R a w ^ m a)) * (fun w => exp (g w)*C) := by
    filter_upwards [isOpen_ball.mem_nhds hzM] with w hw
    simpa [Pi.mul_apply,Finset.prod_apply] using he hw
  have hgc : logDeriv (fun w => exp (g w)*C) z = deriv g z := by
    rw [logDeriv_mul_const z C hC]
    rw [logDeriv_apply,hgd.hasDerivAt.cexp.deriv]
    field_simp [Complex.exp_ne_zero]
  have hEg : (fun w : ℂ => exp (g w)*C) z ≠ 0 := mul_ne_zero (exp_ne_zero _) hC
  have hEd : DifferentiableAt ℂ (fun w : ℂ => exp (g w)*C) z := hgd.cexp.mul_const C
  have hsplit := logDeriv_mul z hPn hEg hP hEd
  have hProdDeriv := logDeriv_prod (s:=S) (f:=fun a (w : ℂ) => factor R a w ^ m a) (x:=z)
    (fun a ha' => pow_ne_zero (m a) (hfn a ha')) (fun a ha' => (hfd a ha').pow (m a))
  rw [(logDeriv_congr_nhds heq).eq_of_nhds, hsplit,hProdDeriv,hgc]
  have hlt :
      (∑ a ∈ S, logDeriv (fun w => factor R a w ^ m a) z) =
        (∑ a ∈ S, (m a:ℂ)*(z-a)⁻¹) +
        ∑ a ∈ S, (m a:ℂ)*(star a / ((R:ℂ)^2-star a*z)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha'
    rw [logDeriv_fun_pow (hfd a ha'), logDeriv_apply, factor_log_derivative hRp (ha a ha') hzR
      (by rintro rfl; exact hza ha'),mul_add]
  rw [hlt,add_assoc,add_sub_cancel_left]
  have hgb := HinzDiskLogBound.normalized_log_deriv_bound hr hR hM hg hRe hg0
    (show z ∈ closedBall (0:ℂ) r by simpa using hz)
  apply (norm_add_le _ _).trans
  rw [add_comm (8*M*R/(R-r)^2)]
  apply add_le_add _ hgb
  calc
    _ ≤ ∑ a ∈ S, ‖(m a:ℂ)*(star a / ((R:ℂ)^2-star a*z))‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ S, (m a:ℝ)*(1/(R-r)) := by
      apply Finset.sum_le_sum
      intro a ha'
      rw [norm_mul,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (correction_bound hRp hR (ha a ha') hz) (Nat.cast_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; simp [div_eq_mul_inv]

end GoldbachDot.HinzDiskDerivative

end

section
namespace GoldbachDot.HinzCanonicalFactors
open Complex Filter Function Metric Set MeromorphicOn
open scoped Classical BigOperators Topology
open HinzDiskBlaschke

set_option maxHeartbeats 850000 in
theorem canonical_ball_exact_factorization {f g : ℂ → ℂ} {R : ℝ} (hR : 0<R)
    (D : Complex.ECanonicalDecomp f g R)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    (hn : ∀ w ∈ sphere (0:ℂ) R, f w≠0) :
    ∃ S : Finset ℂ, (∀ a ∈ S, ‖a‖<R) ∧
      (∀ a : ℂ, a ∈ S ↔ divisor f (ball (0:ℂ) R) a ≠ 0) ∧
      EqOn f (fun z => (∏ a ∈ S, factor R a z ^ (divisor f (ball (0:ℂ) R) a).toNat)*g z)
        (closedBall 0 R) := by
  let d := divisor f (ball (0:ℂ) R)
  let m (a : ℂ) := (d a).toNat
  let S := D.meromorphicOn.divisor_ball_support_finite.toFinset
  have hS (a : ℂ) : a∈S ↔ d a≠0 := by simp [S,d,Function.mem_support]
  have hpos (a : ℂ) : 0≤d a := (hf.mono ball_subset_closedBall).divisor_nonneg a
  have hs (a : ℂ) (ha : a∈S) : ‖a‖<R :=
    mem_ball_zero_iff.mp (d.supportWithinDomain ((hS a).mp ha))
  have hb (a : ℂ) : divisor f (sphere (0:ℂ) R) a = 0 := by
    by_cases ha : a∈sphere (0:ℂ) R
    · have ha' := hf a (sphere_subset_closedBall ha)
      rw [divisor_apply (hf.meromorphicOn.mono_set sphere_subset_closedBall) ha,
        ha'.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (hn a ha)]
      simp
    · exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ ha
  have he (a z : ℂ) :
      (canonicalFactor R a z)^(-d a) = (factor R a z)^(m a) := by
    have hm : (m a : ℤ) = d a := Int.toNat_of_nonneg (hpos a)
    rw [← hm,zpow_neg,zpow_natCast,← inv_pow]
    simp [canonicalFactor_apply,factor,inv_div]
  let P (z : ℂ) := ∏ a ∈ S, factor R a z ^ m a
  have heqprod : (∏ᶠ a, (canonicalFactor R a)^(-d a)) = P := by
    have hsup : Function.mulSupport (fun a => (canonicalFactor R a)^(-d a)) ⊆ ↑S := by
      intro a ha
      by_contra! hcon
      have hz : d a = 0 := by by_contra! hh; exact hcon ((hS a).mpr hh)
      exact ha (by simp [hz])
    rw [finprod_eq_prod_of_mulSupport_subset _ hsup]
    ext z
    rw [Finset.prod_apply]
    exact Finset.prod_congr rfl (fun a ha => he a z)
  have hevent : f =ᶠ[codiscreteWithin (closedBall (0:ℂ) R)] (fun z => P z * g z) := by
    have h := D.eventuallyEq
    simp only [hb,zpow_zero,finprod_one,mul_one] at h
    change f =ᶠ[codiscreteWithin (closedBall (0:ℂ) R)]
      (∏ᶠ a, (canonicalFactor R a)^(-d a)) • g at h
    rw [heqprod] at h
    exact h
  refine ⟨S,hs,hS,?_⟩
  intro z hz
  have hP : AnalyticAt ℂ P z := by
    have ha' (a : ℂ) (ha : a∈S) : AnalyticAt ℂ (fun w => factor R a w ^ m a) z := by
      have h0 := denominator_ne_zero hR (hs a ha) (mem_closedBall_zero_iff.mp hz)
      have h : AnalyticAt ℂ (factor R a) z := by
        have hi : AnalyticAt ℂ (fun w : ℂ => w) z := analyticAt_id
        have hnum : AnalyticAt ℂ (fun w : ℂ => (R:ℂ)*(w-a)) z :=
          analyticAt_const.mul (hi.sub analyticAt_const)
        have hden : AnalyticAt ℂ (fun w : ℂ => (R:ℂ)^2-star a*w) z :=
          analyticAt_const.sub (analyticAt_const.mul hi)
        exact hnum.div hden h0
      exact h.pow _
    have aux (T : Finset ℂ) (hT : T ⊆ S) : AnalyticAt ℂ (fun w => ∏ a∈T, factor R a w ^ m a) z := by
      induction T using Finset.induction_on with
      | empty => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)) z)
      | insert a T haT ih =>
        simp only [Finset.prod_insert haT]
        exact (ha' a (hT (Finset.mem_insert_self a T))).mul (ih (Finset.subset_insert a T |>.trans hT))
    exact aux S (by rfl)
  have hPg : AnalyticAt ℂ (fun z => P z*g z) z := hP.mul (D.analyticOnNhd z hz)
  have hlim := MeromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin_preperfect
       (hf z hz).meromorphicAt hPg.meromorphicAt hz
       (by rw [← closure_ball 0 hR.ne']; exact isOpen_ball.perfect_closure.2)
       hevent
  exact tendsto_nhds_unique_of_eventuallyEq
    ((hf z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hPg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim

end GoldbachDot.HinzCanonicalFactors

end

section
namespace GoldbachDot.HinzLocalZeroSum
open Complex Metric Set MeromorphicOn Function HinzCanonicalResidual HinzCanonicalFactors HinzDiskDerivative HinzDiskBlaschke
open scoped Classical BigOperators

 

theorem local_log_deriv_decomposition {f : ℂ → ℂ} {r R R' B : ℝ}
    (hr : 0≤r) (hrR : r<R) (hRR' : R<R') (hB : 1≤B)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R'))
    (hbound : ∀ z ∈ closedBall (0:ℂ) R', ‖f z‖ ≤ B)
    (h0 : f 0 ≠ 0) (hn : ∀ w ∈ sphere (0:ℂ) R, f w≠0) :
    ∃ S : Finset ℂ, (∀ a : ℂ, a∈S ↔ divisor f (ball (0:ℂ) R) a ≠ 0) ∧
      ∀ z : ℂ, ‖z‖≤r → f z≠0 →
        ‖logDeriv f z - ∑ a ∈ S, (divisor f (ball (0:ℂ) R) a : ℂ)*(z-a)⁻¹‖ ≤
        8*(Real.log (B/‖f 0‖)+1)*R/(R-r)^2 +
          (Real.log (B/‖f 0‖)/Real.log (R'/R))/(R-r) := by
  have hR : 0<R := hr.trans_lt hrR
  have hR'p : 0<R' := hR.trans hRR'
  have hfR := hf.mono (closedBall_subset_closedBall hRR'.le)
  have hb : (0:ℂ)∈closedBall 0 R := mem_closedBall_self hR.le
  have hf0 : meromorphicOrderAt f 0 = 0 :=
    (hfR 0 hb).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr h0
  have ho := (hfR.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall_mem
    ⟨⟨0,hb⟩,(convex_closedBall (0:ℂ) R).isPreconnected⟩).mp ⟨0,hb,by simp [hf0]⟩
  obtain ⟨g,D⟩ := hfR.meromorphicOn.exists_ecanonicalDecomp (fun u => ho u u.2)
  obtain ⟨l,hl,hl0,hlexp,hlRe⟩ := normalized_residual_log hR D hfR hn h0
    (fun z hz => hbound z (closedBall_subset_closedBall hRR'.le (sphere_subset_closedBall hz)))
  obtain ⟨S,hs,hspec,hfactors⟩ := canonical_ball_exact_factorization hR D hfR hn
  use S, hspec
  intro z hz hz0
  let d := divisor f (ball (0:ℂ) R)
  let m (a : ℂ) := (d a).toNat
  have hdz (a : ℂ) : 0 ≤ d a := (hfR.mono ball_subset_closedBall).divisor_nonneg a
  have hm (a : ℂ) : (m a : ℤ) = d a := Int.toNat_of_nonneg (hdz a)
  have hbn : z∈ball (0:ℂ) R := mem_ball_zero_iff.mpr (hz.trans_lt hrR)
  have hzS : z∉S := by
    intro hz'
    have hd := (hspec z).mp hz'
    have hfz : meromorphicOrderAt f z = 0 :=
      (hfR z (ball_subset_closedBall hbn)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hz0
    exact hd (by rw [divisor_apply (hfR.meromorphicOn.mono_set ball_subset_closedBall) hbn,hfz]; simp)
  have hlog : 0 ≤ Real.log (B/‖f 0‖) := Real.log_nonneg <|
    (le_div_iff₀ (norm_pos_iff.mpr h0)).mpr (by simpa using hbound 0 (mem_closedBall_self hR'p.le))
  have hM : 0 < Real.log (B/‖f 0‖)+1 := by linarith
  have he (w : ℂ) (hw : w∈ball 0 R) :
      f w = (∏ a ∈ S, factor R a w ^ m a) * (exp (l w) * g 0) := by
    have ex : exp (l w)*g 0 = g w := hlexp hw
    rw [ex]
    exact hfactors (ball_subset_closedBall hw)
  have ha := finite_blaschke_log_deriv_bound S m hr hrR hM (D.ne_zero 0 hb) hs hz hzS hl
    (fun w hw => (hlRe w hw).trans (by linarith)) hl0 he
  have hSreal : (∑ a ∈ S, (m a:ℝ)) = ∑ᶠ a, (d a:ℝ) := by
    rw [finsum_eq_sum_of_support_subset _ (by
      intro a ha
      exact (hspec a).mpr (by simpa [d,mem_support] using ha))]
    apply Finset.sum_congr rfl
    intro a _
    exact_mod_cast hm a
  have hScomplex (a : ℂ) : (m a:ℂ)=(d a:ℂ) := by exact_mod_cast hm a
  simp_rw [hScomplex,hSreal] at ha
  have hcount : (∑ᶠ a, (d a:ℝ)) ≤ Real.log (B/‖f 0‖)/Real.log (R'/R) := by
    have hj := AnalyticOnNhd.sum_divisor_le (r:=R) (R:=R') (M:=B) (f:=f) (c:=0)
      (by rwa [abs_of_pos hR]) (by rwa [abs_of_pos hR,abs_of_pos hR'p]) hB
      (by simpa only [abs_of_pos hR'p] using hf) h0
      (fun z hz => hbound z (sphere_subset_closedBall (by simpa only [abs_of_pos hR'p] using hz)))
    rw [abs_of_pos hR] at hj
    have hle (a : ℂ) : (d a:ℝ) ≤ (divisor f (closedBall (0:ℂ) R) a:ℝ) := by
      by_cases hi : a ∈ ball (0:ℂ) R
      · have he : d a = divisor f (closedBall (0:ℂ) R) a := by
          dsimp [d]
          rw [divisor_apply (hfR.meromorphicOn.mono_set ball_subset_closedBall) hi,
            divisor_apply hfR.meromorphicOn (ball_subset_closedBall hi)]
        rw [he]
      · have he : d a = 0 := Function.locallyFinsuppWithin.apply_eq_zero_of_notMem d hi
        rw [he]
        exact_mod_cast hfR.divisor_nonneg a
    have hfinite : (divisor f (closedBall (0:ℂ) R)).support.Finite :=
      (divisor f (closedBall (0:ℂ) R)).finiteSupport (isCompact_closedBall _ _)
    have hsum : (∑ᶠ a, (d a:ℝ)) ≤ ∑ᶠ a, (divisor f (closedBall (0:ℂ) R) a:ℝ) :=
      finsum_le_finsum
        (D.meromorphicOn.divisor_ball_support_finite.subset (by simp [d]))
        (hfinite.subset (by simp)) hle
    have hcast : (∑ᶠ a, (divisor f (closedBall (0:ℂ) R) a:ℝ)) =
        ((∑ᶠ a, divisor f (closedBall (0:ℂ) R) a : ℤ):ℝ) := by
      exact (map_finsum (Int.castRingHom ℝ) hfinite).symm
    rw [hcast] at hsum
    exact hsum.trans hj
  exact ha.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hcount (sub_nonneg.mpr hrR.le)))

end GoldbachDot.HinzLocalZeroSum

end
