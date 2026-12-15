import Mathlib
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.AnalyticTools.EntireFunctions.HadamardFactorization

/- The logarithmic derivative of an entire function of order less than two.
   We compare at reflected arguments to cancel the exponential factor
   of the Hadamard product. -/
noncomputable section
namespace Fermat529.HalfPlane
open Complex Filter Topology
open LixiangAnalyticNumberTheory.AnalyticTools.EntireFunctions

private lemma logDeriv_reflect {H : ℂ → ℂ} (hd : Differentiable ℂ H)
    (hs : ∀ z, ‖H (1-z)‖ = ‖H z‖) {s : ℂ} (hn : H s ≠ 0) :
    logDeriv H (1-s) = -logDeriv H s := by
  let f := fun z : ℂ => H (1-z) / H z
  have hne : H (1-s) ≠ 0 := norm_ne_zero_iff.mp (by rw [hs]; exact norm_ne_zero_iff.mpr hn)
  have ht : ∀ᶠ z in 𝓝 s, H z ≠ 0 := (hd s).continuousAt.eventually_ne hn
  have hd' : ∀ᶠ z in 𝓝 s, DifferentiableAt ℂ f z := by
    filter_upwards [ht] with z hz
    exact (hd.comp (differentiable_const 1 |>.sub differentiable_id) z).div (hd z) hz
  have hm : IsLocalMax (norm ∘ f) s := by
    filter_upwards [ht] with z hz
    simp only [Function.comp_apply, f, norm_div, hs, div_self (norm_ne_zero_iff.mpr hz),
      div_self (norm_ne_zero_iff.mpr hn), le_refl]
  have he : f =ᶠ[𝓝 s] fun _ => f s := eventually_eq_of_isLocalMax_norm hd' hm
  have h0 : deriv f s = 0 := he.deriv_eq.trans (deriv_const _ _)
  have hsub : HasDerivAt (fun z : ℂ => 1-z) (-1) s := (hasDerivAt_id s).const_sub 1
  have hf : HasDerivAt (fun z : ℂ => H (1-z)) (deriv H (1-s) * -1) s :=
    (hd (1-s)).hasDerivAt.comp s hsub
  rw [(hf.fun_div (hd s).hasDerivAt hn).deriv] at h0
  have hh := (div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero _ hn)
  rw [logDeriv_apply, logDeriv_apply]
  field_simp
  linear_combination -hh

private lemma summable_poles {a : ℕ → ℂ} (hne : ∀ n, a n ≠ 0)
    (hsum : Summable (fun n : ℕ => ‖a n‖ ^ (-2 : ℝ))) (z : ℂ) :
    Summable (fun n : ℕ => 1 / (z - a n) + 1 / a n) := by
  have ht := tendsto_norm_atTop_of_summable hne (by norm_num : (0:ℝ) < 2) hsum
  apply Summable.of_norm_bounded_eventually (hsum.mul_left (2 * ‖z‖))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [ht.eventually_ge_atTop (2 * ‖z‖)] with n hn
  have ha := norm_pos_iff.mpr (hne n)
  have hb : ‖a n‖ ≤ 2 * ‖z-a n‖ := by
    rw [norm_sub_rev]; linarith [norm_sub_norm_le (a n) z]
  have hza : 0 < ‖z-a n‖ := by linarith
  have he : 1 / (z - a n) + 1 / a n = z / ((z-a n)*a n) := by
    field_simp [hne n, norm_pos_iff.mp hza]
    ring
  rw [he,norm_div,norm_mul,Real.rpow_neg (by positivity),Real.rpow_two]
  field_simp
  linarith [mul_le_mul_of_nonneg_left hb (norm_nonneg z)]

private lemma pole_le {s a : ℂ} (h : 1/2 < s.re) (ha : a.re = 1/2) :
    (1 / (1-s-a) + 1 / a).re ≤ (1 / (s-a) + 1 / a).re := by
  simp only [add_re,add_le_add_iff_right,one_div,inv_re,sub_re,one_re,ha]
  exact (div_nonpos_of_nonpos_of_nonneg (by linarith) (normSq_nonneg _)).trans
    (div_nonneg (by linarith) (normSq_nonneg _))

private lemma poles_le {s : ℂ} (h : 1/2 < s.re) (l : List ℂ) (hl : ∀ a ∈ l, a.re = 1/2) :
    ((l.map (fun a => 1 / (1-s-a) + 1 / a)).sum).re ≤
    ((l.map (fun a => 1 / (s-a) + 1 / a)).sum).re := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,add_re]
    exact add_le_add (pole_le h (hl a List.mem_cons_self)) (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))

private lemma logDeriv_nonneg_aux {H : ℂ → ℂ} (hd : Differentiable ℂ H)
    (hs : ∀ z, ‖H (1-z)‖ = ‖H z‖) (ho : EntireOrderLe H (3/2))
    (hn : ∀ z : ℂ, 1/2 < z.re → H z ≠ 0)
    {s : ℂ} (h : 1/2 < s.re) (h1 : s ≠ 1) :
    0 ≤ (logDeriv H s).re := by
  have hz : ∀ z, H z = 0 → z.re = 1/2 := by
    intro z hzero
    apply le_antisymm (le_of_not_gt (fun hh => hn z hh hzero))
    have h' : H (1-z) = 0 := norm_eq_zero.mp (by rw [hs,hzero,norm_zero])
    have hh := le_of_not_gt (fun hx => hn (1-z) hx h')
    rw [sub_re,one_re] at hh
    linarith
  have h0 : analyticOrderNatAt H 0 = 0 := by
    by_contra hh
    have := hz 0 (apply_eq_zero_of_analyticOrderNatAt_ne_zero hh)
    norm_num at this
  have hH : H ≠ 0 := by
    intro hh
    exact hn s h (congrFun hh s)
  have hne := hn s h
  have hne' : H (1-s) ≠ 0 := norm_ne_zero_iff.mp (by rw [hs]; exact norm_ne_zero_iff.mpr hne)
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at h
  have hs1 : 1-s ≠ 0 := sub_ne_zero.mpr h1.symm
  suffices hle : (logDeriv H (1-s)).re ≤ (logDeriv H s).re by
    rw [logDeriv_reflect hd hs hne,neg_re] at hle
    linarith
  rw [logDeriv_apply, logDeriv_apply]
  rcases hadamard_logDeriv_genus_one hd hH (by norm_num) ho (by norm_num) with
      ⟨l,_,_,ha,hc,_,hl⟩ | ⟨a,_,_,ha,hf,hc,hu,_,hl⟩
  · rw [hl s hs0 hne, hl (1-s) hs1 hne', h0, Nat.cast_zero,zero_div,zero_div,
      zero_add,add_re,add_re,add_le_add_iff_left]
    apply poles_le h
    intro z hz'
    have hpos : 0 < l.count z := List.count_pos_iff.mpr hz'
    rw [hc z (ha z hz')] at hpos
    exact hz z (apply_eq_zero_of_analyticOrderNatAt_ne_zero hpos.ne')
  · have hline (n : ℕ) : (a n).re = 1/2 := by
      have hfin : ({k | a k = a n} : Set ℕ).Finite :=
        (hf ‖a n‖).subset (fun k hk => by change a k = a n at hk; exact (congrArg norm hk).le)
      have hpos : 0 < ({k | a k = a n} : Set ℕ).ncard := (Set.ncard_pos hfin).mpr ⟨n,rfl⟩
      rw [hc (a n) (ha n)] at hpos
      exact hz _ (apply_eq_zero_of_analyticOrderNatAt_ne_zero hpos.ne')
    rw [hl s hs0 hne, hl (1-s) hs1 hne', h0, Nat.cast_zero,zero_div,zero_div,
      zero_add,add_re,add_re,add_le_add_iff_left, ← sub_nonneg, ← sub_re,
      ← (summable_poles ha hu s).tsum_sub (summable_poles ha hu (1-s)),
      re_tsum ((summable_poles ha hu s).sub (summable_poles ha hu (1-s)))]
    exact tsum_nonneg (fun n => by rw [sub_re]; exact sub_nonneg.mpr (pole_le h (hline n)))

theorem logDeriv_nonneg {H : ℂ → ℂ} (hd : Differentiable ℂ H)
    (hs : ∀ z, ‖H (1-z)‖ = ‖H z‖)
    (hb : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖H z‖ ≤ Real.exp (C * (1 + ‖z‖ ^ (3/2 : ℝ))))
    (hn : ∀ z : ℂ, 1/2 < z.re → H z ≠ 0) {s : ℂ} (h : 1/2 < s.re) :
    0 ≤ (logDeriv H s).re := by
  have ho : EntireOrderLe H (3/2) := by
    obtain ⟨C,R,hb⟩ := hb
    refine entireOrderLe_of_eventually_exp hd (fun δ hδ =>
      ⟨Real.exp C, max C 0, max R 1, le_max_right _ _, fun z hz => ?_⟩)
    obtain ⟨hzR,hz1⟩ := max_le_iff.mp hz
    apply (hb z hzR).trans
    rw [←Real.exp_add,Real.exp_le_exp,mul_add,mul_one]
    exact add_le_add le_rfl (mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_le hz1 (by linarith))
      (Real.rpow_nonneg (norm_nonneg _) _) (le_max_right _ _))
  by_cases h1 : s = 1
  · subst s
    have hcont : ContinuousAt (fun z => (logDeriv H z).re) 1 :=
      continuous_re.continuousAt.comp
        (((hd.analyticAt 1).deriv.continuousAt).div (hd 1).continuousAt (hn _ h))
    apply ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({1}ᶜ : Set ℂ))))
    have ht : ∀ᶠ z : ℂ in 𝓝 1, 1/2 < z.re := continuous_re.continuousAt.eventually (lt_mem_nhds h)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds ht, self_mem_nhdsWithin] with z hz hz1
    exact logDeriv_nonneg_aux hd hs ho hn hz hz1
  exact logDeriv_nonneg_aux hd hs ho hn h h1

end Fermat529.HalfPlane
end
