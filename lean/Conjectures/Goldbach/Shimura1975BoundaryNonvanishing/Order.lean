import Mathlib
open Filter Topology Complex
namespace ShimBoundary

lemma orderLimit {H : ℂ → ℂ} (hH : Differentiable ℂ H) (h1 : H 1 ≠ 0) (z : ℂ) :
    ∃ n : ℕ, (H z = 0 → 1 ≤ n) ∧ (∀ᶠ w in 𝓝[≠] z, H w ≠ 0) ∧
      Tendsto (fun w => (w-z) * logDeriv H w) (𝓝[≠] z) (𝓝 (n:ℂ)) := by
  have h : ¬ ∀ᶠ w in 𝓝 z, H w = 0 := by
    intro he
    have eq : H = fun _ => 0 := (show AnalyticOnNhd ℂ H Set.univ from fun v _ => hH.analyticAt v).eq_of_eventuallyEq
      analyticOnNhd_const (show H =ᶠ[𝓝 z] fun _ => 0 from he)
    exact h1 (congrFun eq 1)
  obtain ⟨n,g,hg,hg0,he⟩ := (hH.analyticAt z).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr h
  refine ⟨n,?_,((hH.analyticAt z).eventually_eq_zero_or_eventually_ne_zero.resolve_left h),?_⟩
  · intro hz
    by_contra! hn
    have e := he.self_of_nhds
    simp [show n = 0 by omega, hz, hg0.symm] at e
  have hge : ContinuousAt (logDeriv g) z :=
    hg.deriv.continuousAt.div hg.continuousAt hg0
  have ht : Tendsto (fun w => (n:ℂ) + (w-z) * logDeriv g w) (𝓝 z) (𝓝 (n:ℂ)) := by
    simpa [Pi.add_def] using ((continuousAt_const (y := (n:ℂ))).add
      ((continuousAt_id.sub continuousAt_const).mul hge) :
        ContinuousAt (fun w => (n:ℂ) + (w-z) * logDeriv g w) z).tendsto
  apply (ht.mono_left nhdsWithin_le_nhds).congr'
  have hlog := logDeriv_congr_nhds
    (show H =ᶠ[𝓝 z] (fun w => (w-z)^n * g w) from he)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds hlog,
    eventually_nhdsWithin_of_eventually_nhds (hg.continuousAt.eventually_ne hg0),
    eventually_nhdsWithin_of_eventually_nhds hg.eventually_analyticAt] with w hw el eg hd
  have hwz := sub_ne_zero.mpr (show w ≠ z from hw)
  have hdw : DifferentiableAt ℂ (fun w => w-z) w := by fun_prop
  rw [el, logDeriv_fun_mul (f := fun v => (v-z)^n) (g := g) w (pow_ne_zero _ hwz) eg (hdw.pow n) hd.differentiableAt,
    logDeriv_fun_pow hdw]
  have e : logDeriv (fun w => w-z) w = 1 / (w-z) := by simp [logDeriv_apply]
  rw [e, mul_add, ← mul_assoc, mul_comm (w-z) (n:ℂ), mul_assoc, mul_one_div, div_self hwz, mul_one]

lemma scaled {H F : ℂ → ℂ} (hH : Differentiable ℂ H) (h1 : H 1 ≠ 0)
    (he : ∀ z, z ≠ 1 → H z = (z-1)*F z) (z : ℂ) :
    ∃ r : ℝ, r ≤ 1 ∧ (z ≠ 1 → r ≤ 0) ∧ (H z = 0 → r ≤ -1) ∧
      Tendsto (fun d : ℝ => d * -(logDeriv F (z + d)).re) (𝓝[>] 0) (𝓝 r) := by
  classical
  obtain ⟨n,hn,hnz,ht⟩ := orderLimit hH h1 z
  let k : ℝ := if z = 1 then 1 else 0
  refine ⟨k-n,?_,?_,?_,?_⟩
  · unfold k; split <;> simp <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  · intro hz; simp [k,hz]
  · intro h0
    have hz : z ≠ 1 := by rintro rfl; contradiction
    have hm : (1:ℝ) ≤ n := by exact_mod_cast hn h0
    simp [k, hz, hn h0]
  have hs : ∀ᶠ w in 𝓝[≠] z, w ≠ 1 := by
    by_cases hz : z = 1
    · subst z; exact self_mem_nhdsWithin
    exact eventually_nhdsWithin_of_eventually_nhds (isOpen_ne.mem_nhds hz)
  have hp : Tendsto (fun w => (w-z) * (1/(w-1))) (𝓝[≠] z) (𝓝 (k:ℂ)) := by
    by_cases hz : z = 1
    · subst z
      apply tendsto_const_nhds.congr'
      filter_upwards [hs] with w hw
      simp [k, sub_ne_zero.mpr hw]
    · have hc : ContinuousAt (fun w => (w-z) * (1/(w-1))) z := by
        have := sub_ne_zero.mpr hz
        fun_prop (disch := assumption)
      simpa [k,hz] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))
  have hf : Tendsto (fun w => (w-z)*logDeriv F w) (𝓝[≠] z) (𝓝 ((n:ℂ)-k)) := by
    apply (ht.sub hp).congr'
    filter_upwards [hs,hnz] with w hw hw'
    have eq : F =ᶠ[𝓝 w] fun v => H v / (v-1) := by
      filter_upwards [isOpen_ne.mem_nhds hw] with v hv
      rw [he _ hv, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hv)]
    rw [(logDeriv_congr_nhds eq).self_of_nhds, logDeriv_fun_div (f := H) (g := fun v => v-1) w hw'
      (sub_ne_zero.mpr hw) (hH w) (by fun_prop), mul_sub]
    simp [logDeriv_apply]
  have hu : Tendsto (fun d : ℝ => z + (d:ℂ)) (𝓝[>] 0) (𝓝[≠] z) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (tendsto_const_nhds (x := z)).add
        (continuous_ofReal.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
    filter_upwards [self_mem_nhdsWithin] with d hd
    have : d ≠ 0 := ne_of_gt hd
    simp [this]
  simpa [Function.comp_def, neg_sub, ← mul_neg] using (continuous_re.continuousAt.tendsto.comp (hf.comp hu)).neg

end ShimBoundary
