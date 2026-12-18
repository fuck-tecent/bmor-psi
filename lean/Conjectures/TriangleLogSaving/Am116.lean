import Mathlib
open MeasureTheory Filter Set Real
open scoped Topology
noncomputable section
private def rho (s x : ℝ) : ℝ :=
  Real.exp (-(x^2)/(2*s^2))/(s*Real.sqrt (2*Real.pi))
private def wrapG (s x : ℝ) : ℝ := ∑' k : ℤ, rho s (x+2*Real.pi*k)
private def kernelG (u : ℝ) : ℝ := Real.exp (-u)*Real.log (1+Real.exp (2*u))
private def sideG (s x : ℝ) : ℝ := rho s x * Real.log (1+Real.exp (2*Real.pi*(x-Real.pi)/s^2))
private def scaleG (s : ℝ) : ℝ := s*Real.exp (-Real.pi^2/(2*s^2))
private def lossG (s x : ℝ) : ℝ := rho s x * Real.log (wrapG s x / rho s x)


open ProbabilityTheory in
private lemma rhoFacts (s : ℝ) (hs : 0 < s) :
    Integrable (rho s) ∧ (∫ x : ℝ, rho s x) = 1 ∧
    Integrable (fun x => rho s x * Real.log (2*Real.pi*rho s x)) ∧
    (∫ x : ℝ, rho s x * Real.log (2*Real.pi*rho s x)) =
      Real.log (2*Real.pi)/2 - 1/2 - Real.log s := by
  let v : NNReal := ⟨s^2, sq_nonneg _⟩
  have hv : v ≠ 0 := by
    intro h
    have hh : (v : ℝ) = 0 := congrArg (fun y : NNReal => (y : ℝ)) h
    exact (sq_pos_of_pos hs).ne' hh
  have he : rho s = gaussianPDFReal 0 v := by
    funext x
    change Real.exp (-(x^2)/(2*s^2))/(s*Real.sqrt (2*Real.pi)) =
      (Real.sqrt (2*Real.pi*s^2))⁻¹ * Real.exp (-(x-0)^2/(2*s^2))
    rw [sub_zero, Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi), Real.sqrt_sq hs.le,
      mul_comm (Real.sqrt (2*Real.pi)) s, div_eq_inv_mul]
  have hi : Integrable (rho s) := by rw [he]; exact integrable_gaussianPDFReal 0 v
  have hm : (∫ x : ℝ, rho s x) = 1 := by
    rw [he, integral_gaussianPDFReal_eq_one 0 hv]
  have hq : (∫ x : ℝ, rho s x * x^2) = s^2 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral measurable_id'.aemeasurable] at h
    simp only [integral_id_gaussianReal, sub_zero] at h
    rw [integral_gaussianReal_eq_integral_smul hv] at h
    rw [he]
    exact h
  have hiq : Integrable (fun x => rho s x * x^2) := by
    by_contra hn
    rw [integral_undef hn] at hq
    exact (sq_pos_of_pos hs).ne hq
  let c := Real.log (2*Real.pi)/2 - Real.log s
  have hlog : (fun x => rho s x * Real.log (2*Real.pi*rho s x)) =
      fun x => rho s x * c - rho s x * x^2 / (2*s^2) := by
    funext x
    have hr : 0 < rho s x := by unfold rho; positivity
    rw [Real.log_mul (by positivity) hr.ne']
    unfold rho c
    rw [Real.log_div (by positivity) (by positivity), Real.log_exp,
      Real.log_mul hs.ne' (by positivity), Real.log_sqrt (by positivity)]
    ring
  refine ⟨hi, hm, ?_⟩
  rw [hlog]
  have h1 := hi.mul_const c
  have h2 := hiq.div_const (2*s^2)
  refine ⟨h1.sub h2, ?_⟩
  rw [integral_sub h1 h2, integral_mul_const, integral_div, hm, hq]
  unfold c
  field_simp
  ring


private lemma kg_nonneg (x : ℝ) : 0 ≤ kernelG x := by
  exact mul_nonneg (Real.exp_pos _).le
    (Real.log_nonneg (le_add_of_nonneg_right (Real.exp_pos _).le))

private lemma kg_left (x : ℝ) : kernelG x ≤ Real.exp x := by
  have h : Real.log (1 + Real.exp (2*x)) ≤ Real.exp (2*x) :=
    (Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + Real.exp (2*x))).trans
      (by linarith)
  calc
    kernelG x ≤ Real.exp (-x) * Real.exp (2*x) :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = Real.exp x := by rw [← Real.exp_add]; congr 1; ring

private lemma kg_top : Tendsto kernelG atTop (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ => Real.log 2 * Real.exp (-x) +
      2 * (x * Real.exp (-x))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (Real.log 2)).add
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
    (Eventually.of_forall kg_nonneg) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have he : 1 ≤ Real.exp (2*x) := Real.one_le_exp (by positivity)
  have hl : Real.log (1 + Real.exp (2*x)) ≤ Real.log 2 + 2*x := by
    calc
      _ ≤ Real.log (2 * Real.exp (2*x)) :=
        Real.log_le_log (by positivity) (by linarith)
      _ = _ := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  refine (mul_le_mul_of_nonneg_left hl (Real.exp_pos (-x)).le).trans ?_
  exact le_of_eq (by ring)

private def kgPrimitive (x : ℝ) := 2 * Real.arctan (Real.exp x) - kernelG x

private lemma kg_deriv (x : ℝ) : HasDerivAt kgPrimitive (kernelG x) x := by
  have he : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_id' x).neg.exp
  have hl : HasDerivAt (fun y : ℝ => Real.log (1 + Real.exp (2*y)))
      (Real.exp (2*x) * 2 / (1 + Real.exp (2*x))) x := by
    have ht := (((hasDerivAt_id' x).const_mul 2).exp.const_add 1).log
      (by change 1 + Real.exp (2*x) ≠ 0; positivity)
    simpa only [mul_one] using ht
  have h := ((Real.hasDerivAt_exp x).arctan.const_mul 2).sub (he.mul hl)
  convert h using 1
  · rfl
  unfold kernelG
  have h2 : Real.exp (2*x) = Real.exp x ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  rw [h2, Real.exp_neg]
  have hx := Real.exp_pos x
  have hx2 : 0 < 1 + Real.exp x ^ 2 := by positivity
  field_simp
  ring

private lemma kernIntegral : Integrable kernelG ∧ (∫ x : ℝ, kernelG x) = Real.pi := by
  have hb : Tendsto kernelG atBot (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds Real.tendsto_exp_atBot
      kg_nonneg kg_left
  have h0 : Tendsto kgPrimitive atBot (𝓝 0) := by
    have ha := (Real.continuous_arctan.tendsto 0).comp Real.tendsto_exp_atBot
    simpa [kgPrimitive, Function.comp_def] using! (ha.const_mul 2).sub hb
  have h1 : Tendsto kgPrimitive atTop (𝓝 Real.pi) := by
    have ha := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      Real.tendsto_exp_atTop
    have ht := (ha.const_mul 2).sub kg_top
    rw [show 2 * (Real.pi / 2) - 0 = Real.pi by ring] at ht
    exact ht
  have hc : Continuous kernelG := by
    unfold kernelG
    fun_prop (disch := intros; positivity)
  have il : IntegrableOn kernelG (Iic 0) := by
    refine (integrableOn_exp_Iic 0).mono' hc.aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (kg_nonneg x)]
      exact kg_left x
  have ir : IntegrableOn kernelG (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ => kg_deriv x) (fun x _ => kg_nonneg x) h1
  have hi : Integrable kernelG := by
    have h := il.union ir
    rwa [Iic_union_Ioi, integrableOn_univ] at h
  exact ⟨hi, by simpa only [sub_zero] using integral_of_hasDerivAt_of_tendsto kg_deriv hi h0 h1⟩



private lemma wrapBounds (s : ℝ) (hs : 0 < s) (R : ℝ) :
    ∃ B : ℤ → ℝ, Summable B ∧ ∀ k : ℤ, ∀ x ∈ Set.Icc (-R) R,
      ‖rho s (x + 2*Real.pi*k)‖ ≤ B k := by
  have ht : Summable (fun k : ℤ => Real.exp (-|(k:ℝ)|)) := by
    apply Summable.of_nat_of_neg <;>
      simpa only [Int.cast_neg, abs_neg, Int.cast_natCast, Nat.abs_cast] using
        Real.summable_exp_neg_nat
  let C := Real.exp (R+s^2/2)/(s*Real.sqrt (2*Real.pi))
  refine ⟨_, ht.mul_left C, ?_⟩
  intro k x hx
  let y := x + 2*Real.pi*k
  have hy : |(k:ℝ)| ≤ |y| + R := by
    have he : 2*Real.pi*(k:ℝ) = y-x := by unfold y; ring
    calc
      _ ≤ |2*Real.pi*(k:ℝ)| := by
        rw [abs_mul, abs_of_pos (show 0 < 2*Real.pi by positivity)]
        exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])
      _ ≤ _ := by
        rw [he]
        apply abs_le.mpr
        constructor <;> linarith [hx.1,hx.2,neg_abs_le y,le_abs_self y]
  have hsq := sq_nonneg (|y| - s^2)
  rw [sub_sq, sq_abs] at hsq
  have hle : -(y^2)/(2*s^2) ≤ R+s^2/2 + -|(k:ℝ)| := by
    apply (div_le_iff₀ (by positivity : 0 < 2*s^2)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hy (sq_nonneg s)]
  change ‖Real.exp (-(y^2)/(2*s^2))/(s*Real.sqrt (2*Real.pi))‖ ≤
    C * Real.exp (-|(k:ℝ)|)
  unfold C
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_eq_mul_div, ← Real.exp_add]
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hle) (by positivity)

private lemma wrapFacts (s : ℝ) (hs : 0 < s) :
    (∀ t : ℝ, Summable (fun k : ℤ => rho s (t+2*Real.pi*k))) ∧ Continuous (wrapG s) ∧
      Function.Periodic (wrapG s) (2*Real.pi) := by
  refine ⟨?_, continuous_iff_continuousAt.mpr ?_, ?_⟩
  · intro t
    obtain ⟨B,hB,hu⟩ := wrapBounds s hs |t|
    exact hB.of_norm_bounded fun k => hu k t (abs_le.mp le_rfl)
  · intro t
    obtain ⟨B,hB,hu⟩ := wrapBounds s hs (|t|+1)
    have hc : ContinuousOn (wrapG s) (Set.Icc (-(|t|+1)) (|t|+1)) :=
      continuousOn_tsum (f := fun (k : ℤ) (x : ℝ) => rho s (x+2*Real.pi*k))
        (fun _ => by unfold rho; fun_prop) hB hu
    exact hc.continuousAt (Icc_mem_nhds (by linarith [neg_abs_le t]) (by linarith [le_abs_self t]))
  · intro x
    unfold wrapG
    refine Eq.trans ?_ ((Equiv.addRight (1 : ℤ)).tsum_eq
      (fun k : ℤ => rho s (x + 2*Real.pi*k)))
    apply tsum_congr
    intro k
    change rho s (x + 2*Real.pi + 2*Real.pi*k) = rho s (x+2*Real.pi*((k+1:ℤ):ℝ))
    rw [Int.cast_add, Int.cast_one]
    congr 1
    ring

open scoped ENNReal in
private lemma wrapIntegral (s : ℝ) (hs : 0 < s) (w : ℝ → ℝ) (hw : Continuous w)
    (hp : Function.Periodic w (2*Real.pi)) (hi : Integrable (rho s)) :
    (∫ x in Set.Icc (-Real.pi) Real.pi, wrapG s x * w x) = ∫ x : ℝ, rho s x * w x := by
  have hT : 0 < 2*Real.pi := by positivity
  obtain ⟨M,hM⟩ := (hp.isBounded_of_continuous hT.ne' hw).exists_norm_le
  let f := fun x => rho s x * w x
  have hf : Integrable f := hi.mul_bdd (c := M) hw.aestronglyMeasurable
    (.of_forall fun x => hM _ (Set.mem_range_self x))
  have hd := isAddFundamentalDomain_Ioc hT (-Real.pi) volume
  rw [show -Real.pi + 2*Real.pi = Real.pi by ring] at hd
  have heq (x : ℝ) : wrapG s x * w x =
      ∑' a : AddSubgroup.zmultiples (2*Real.pi), f (a +ᵥ x) := by
    rw [← (AddSubgroup.zmultiplesEquivInt hT.ne').symm.toEquiv.tsum_eq
      (fun a : AddSubgroup.zmultiples (2*Real.pi) => f (a +ᵥ x))]
    unfold wrapG
    rw [← ((wrapFacts s hs).1 x).tsum_mul_right]
    apply tsum_congr
    intro k
    let a := (AddSubgroup.zmultiplesEquivInt hT.ne').symm k
    change rho s (x+2*Real.pi*k) * w x = rho s (a +ᵥ x) * w (a +ᵥ x)
    rw [hp.map_vadd_zmultiples]
    have ha : a +ᵥ x = x + 2*Real.pi*k := by
      change (a : ℝ) + x = _
      unfold a
      rw [AddSubgroup.coe_zmultiplesEquivInt_symm_apply, zsmul_eq_mul]
      ring
    rw [ha]
  rw [← restrict_Ioc_eq_restrict_Icc]
  calc
    _ = ∫ x in Set.Ioc (-Real.pi) Real.pi,
        ∑' a : AddSubgroup.zmultiples (2*Real.pi), f (a +ᵥ x) := by
      exact integral_congr_ae (.of_forall heq)
    _ = ∑' a : AddSubgroup.zmultiples (2*Real.pi),
        ∫ x in Set.Ioc (-Real.pi) Real.pi, f (a +ᵥ x) := by
      rw [integral_tsum]
      · exact fun a => (hf.1.comp_quasiMeasurePreserving
          (measurePreserving_vadd a volume).quasiMeasurePreserving).restrict
      · rw [← hd.lintegral_eq_tsum'' (‖f ·‖ₑ)]
        exact ne_of_lt hf.2
    _ = _ := (hd.integral_eq_tsum'' f hf).symm



private lemma rhoPos {s : ℝ} (hs : 0 < s) (x : ℝ) : 0 < rho s x := by
  unfold rho
  positivity

private lemma scalePos {s : ℝ} (hs : 0 < s) : 0 < scaleG s := by
  unfold scaleG
  positivity

private def dampG (s u : ℝ) := exp (-((s*u)^2)/(2*π^2))*kernelG u

private lemma dampLimit :
    Tendsto (fun s => ∫ u, dampG s u) (𝓝[>] 0) (𝓝 π) := by
  obtain ⟨hi, he⟩ := kernIntegral
  rw [← he]
  apply tendsto_integral_filter_of_dominated_convergence kernelG _ _ hi
  · filter_upwards with u
    have hc : Continuous (fun s => dampG s u) := by unfold dampG; fun_prop
    simpa [dampG] using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  · filter_upwards with s
    apply Continuous.aestronglyMeasurable
    unfold dampG kernelG
    fun_prop (disch := intros; positivity)
  · filter_upwards with s
    filter_upwards with u
    have hu : 0 ≤ kernelG u := mul_nonneg (exp_pos _).le (Real.log_nonneg (by linarith [exp_pos (2*u)]))
    unfold dampG
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le hu)]
    exact mul_le_of_le_one_left hu (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

private lemma sideChange (s : ℝ) (hs : 0 < s) (u : ℝ) :
    sideG s (π+s^2/π*u) =
    (exp (-π^2/(2*s^2))/(s*√(2*π))) * dampG s u := by
  unfold sideG rho dampG kernelG
  rw [show 2*π*(π+s^2/π*u-π)/s^2 = 2*u by field_simp; ring,
      show -((π+s^2/π*u)^2)/(2*s^2) =
        -π^2/(2*s^2) + -((s*u)^2)/(2*π^2) + -u by field_simp; ring,
      exp_add, exp_add]
  ring

private lemma sideIntegral (s : ℝ) (hs : 0 < s) :
    (∫ x, sideG s x) / scaleG s = (∫ u, dampG s u) / (π * √(2*π)) := by
  have H := integral_congr_ae (μ := volume) (Eventually.of_forall (sideChange s hs))
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun x => sideG s (π+x)),
    integral_add_left_eq_self, smul_eq_mul, abs_of_pos (by positivity)] at H
  apply (mul_left_cancel₀ (show (s^2/π)⁻¹ ≠ 0 by positivity))
  rw [← mul_div_assoc, H]
  unfold scaleG
  field_simp

private lemma sideLimit :
    Tendsto (fun s => (∫ x, sideG s x) / scaleG s) (𝓝[>] 0) (𝓝 (1 / √(2*π))) := by
  have h := dampLimit.div_const (π * √(2*π))
  rw [show π / (π*√(2*π)) = 1 / √(2*π) by field_simp] at h
  exact h.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs using (sideIntegral s hs).symm)

private def remG (s : ℝ) := exp (-π^2/s^2)

private lemma remLimit :
    Tendsto (fun s => remG s / scaleG s) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun s : ℝ => 2*s/π^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using! (((continuous_const.mul continuous_id').div_const (π^2) :
      Continuous (fun s : ℝ => 2*s/π^2)).continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply squeeze_zero' _ _ h
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact div_nonneg (exp_pos _).le (scalePos hs).le
  · filter_upwards [self_mem_nhdsWithin] with s hs
    change 0 < s at hs
    unfold remG scaleG
    rw [show -π^2/s^2 = -π^2/(2*s^2) + -π^2/(2*s^2) by ring, exp_add,
        mul_div_mul_right _ _ (exp_pos _).ne', neg_div, exp_neg]
    have ha : π^2/(2*s^2) ≤ exp (π^2/(2*s^2)) := by linarith [add_one_le_exp (π^2/(2*s^2))]
    field_simp
    field_simp at ha
    linarith

private lemma pairG (s x : ℝ) (hs : 0 < s) (h1 : s ≤ 1)
    (k : ℤ) (hk : 4 ≤ (k : ℝ)^2) :
    rho s x * rho s (x+2*π*k) ≤
      (2*remG s*rho (2*s) x)^2 * (4*√(2*π) * rho 4 (0+2*π*k)) := by
  have hs2 : s^2 ≤ 1 := by nlinarith
  have hb : 4 * π^2 ≤ π^2 * (k : ℝ)^2 := by
    rw [mul_comm 4]
    exact mul_le_mul_of_nonneg_left hk (sq_nonneg π)
  have hc : s^2 * (π^2 * (k : ℝ)^2) ≤ π^2 * (k : ℝ)^2 :=
    mul_le_of_le_one_left (by positivity) hs2
  have he : -(x^2)/(2*s^2) + -((x+2*π*k)^2)/(2*s^2) ≤
      ((-π^2/s^2 + -(x^2)/(2*(2*s)^2)) + (-π^2/s^2 + -(x^2)/(2*(2*s)^2))) +
      -((0+2*π*k)^2)/(2*(4:ℝ)^2) := by
    field_simp
    linarith only [sq_nonneg (3*x + 4*π*k), hb, hc, sq_nonneg π]
  have hex : exp (-(x^2)/(2*s^2)) * exp (-((x+2*π*k)^2)/(2*s^2)) ≤
      (exp (-π^2/s^2) * exp (-(x^2)/(2*(2*s)^2)))^2 *
      exp (-((0+2*π*k)^2)/(2*(4:ℝ)^2)) := by
    simpa only [Real.exp_add, pow_two] using Real.exp_le_exp.mpr he
  have hr : 0 < √(2*π) := by positivity
  have h := div_le_div_of_nonneg_right hex (sq_nonneg (s * √(2*π)))
  unfold rho remG
  calc
    _ = (exp (-(x^2)/(2*s^2)) * exp (-((x+2*π*k)^2)/(2*s^2))) /
          (s * √(2*π))^2 := by rw [div_mul_div_comm, sq (s * √(2*π))]
    _ ≤ _ := h
    _ = _ := by field_simp



private lemma logCompare (p W a b r M : ℝ) (hp : 0 < p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 ≤ r) (hM : 0 ≤ M) (hab : a*b ≤ r) (hl : p*(1+a+b) ≤ W)
    (hu : p*W ≤ p^2*(1+a+b)+M^2) :
    p*Real.log (1+a)+p*Real.log (1+b)-r*p ≤ p*Real.log (W/p) ∧
    p*Real.log (W/p) ≤ p*Real.log (1+a)+p*Real.log (1+b)+2*M := by
  have hl' : 1+a+b ≤ W/p := (le_div_iff₀ hp).mpr ((mul_comm _ p).trans_le hl)
  have hw : 0 < W/p := lt_of_lt_of_le (by positivity) hl'
  have hprod : 1+a+b ≤ (1+a)*(1+b) := by nlinarith only [mul_nonneg ha hb]
  constructor
  · have h : (1+a)*(1+b) ≤ W/p * Real.exp r := by
      calc
        _ ≤ (1+a+b)*(r+1) := by nlinarith only [hab, mul_nonneg ha hr, mul_nonneg hb hr]
        _ ≤ _ := mul_le_mul hl' (Real.add_one_le_exp r) (by positivity) hw.le
    have hlog := Real.log_le_log (by positivity) h
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hw.ne'
      (Real.exp_pos r).ne', Real.log_exp] at hlog
    linarith only [mul_le_mul_of_nonneg_left hlog hp.le]
  · have hu' : W/p ≤ 1+a+b+(M/p)^2 := by
      field_simp
      nlinarith only [hu]
    have ht : 0 ≤ M/p := div_nonneg hM hp.le
    have h1 : 1 ≤ (1+a)*(1+b) := le_trans (by linarith) hprod
    have h : W/p ≤ (1+a)*(1+b)*(Real.exp (M/p))^2 := by
      calc
        _ ≤ 1+a+b+(M/p)^2 := hu'
        _ ≤ (1+a)*(1+b)*(1+(M/p)^2) := by
          nlinarith only [hprod, mul_le_mul_of_nonneg_right h1 (sq_nonneg (M/p))]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact le_trans (show 1+(M/p)^2 ≤ (M/p+1)^2 by nlinarith only [ht])
            (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) 2)
    have hlog := Real.log_le_log hw h
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_pow, Real.log_exp, Nat.cast_ofNat] at hlog
    have hmono := mul_le_mul_of_nonneg_left hlog hp.le
    rw [mul_add, mul_add, ← mul_assoc p 2, mul_comm p 2, mul_assoc,
      mul_div_cancel₀ M hp.ne'] at hmono
    exact hmono



private def bigG := 1 + 4*√(2*π)*wrapG 4 0

private lemma bigGpos : 0 < bigG := by
  have h : 0 ≤ wrapG 4 0 := tsum_nonneg fun k => (rhoPos (by norm_num) _).le
  unfold bigG
  positivity

private def ratioG (s x : ℝ) := exp (2*π*(x-π)/s^2)

private lemma rhoStep (s x : ℝ) : rho s (x-2*π) = rho s x * ratioG s x := by
  unfold rho ratioG
  rw [div_mul_eq_mul_div, ← exp_add]
  congr 2
  ring

set_option maxHeartbeats 650000 in
private lemma tailG (s x : ℝ) (hs : 0 < s) (h1 : s ≤ 1) :
    rho s x * (1+ratioG s x+ratioG s (-x)) ≤ wrapG s x ∧
    rho s x * wrapG s x ≤ rho s x ^ 2 * (1+ratioG s x+ratioG s (-x)) +
      (bigG*(2*remG s*rho (2*s) x))^2 := by
  let T : Finset ℤ := {0,-1,1}
  let f := fun k : ℤ => rho s (x+2*π*k)
  let w := fun k : ℤ => rho 4 (0+2*π*k)
  let B := 2*remG s*rho (2*s) x
  have hf : Summable f := (wrapFacts s hs).1 x
  have hw : Summable w := (wrapFacts 4 (by norm_num)).1 0
  have hplus : rho s (x+2*π) = rho s x * ratioG s (-x) := by
    have h := rhoStep s (-x)
    rw [show -x-2*π = -(x+2*π) by ring] at h
    simpa only [rho, neg_sq] using h
  have hsum : ∑ k ∈ T, f k = rho s x * (1+ratioG s x+ratioG s (-x)) := by
    norm_num [T, f, ← sub_eq_add_neg, rhoStep, hplus]
    ring
  have hbase : 0 ≤ wrapG 4 0 := tsum_nonneg fun k => (rhoPos (by norm_num) _).le
  have htail :
      rho s x * (∑' k : ↥((↑T : Set ℤ)ᶜ), f k) ≤ (bigG*B)^2 := by
    rw [← tsum_mul_left]
    calc
      _ ≤ ∑' k : ↥((↑T : Set ℤ)ᶜ), B^2 * (4*√(2*π)*w k) := by
        refine ((hf.subtype _).mul_left _).tsum_le_tsum ?_ (((hw.subtype _).mul_left _).mul_left _)
        intro k
        refine pairG s x hs h1 k.val ?_
        have hn : k.val ∉ T := k.property
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hn
        rcases (show k.val ≤ -2 ∨ 2 ≤ k.val by omega) with h | h
        · have hh : (k.val : ℝ) ≤ -2 := by exact_mod_cast h
          nlinarith
        · have hh : (2:ℝ) ≤ k.val := by exact_mod_cast h
          nlinarith
      _ ≤ B^2 * (4*√(2*π)*wrapG 4 0) := by
        rw [tsum_mul_left, tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hw.tsum_subtype_le w _ fun _ => (rhoPos (by norm_num) _).le) (by positivity)) (sq_nonneg B)
      _ ≤ (bigG*B)^2 := by
        rw [mul_pow bigG B, mul_comm (bigG^2)]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg B)
        unfold bigG
        nlinarith [sq_nonneg (4*√(2*π)*wrapG 4 0)]
  have hdecomp : wrapG s x = rho s x * (1+ratioG s x+ratioG s (-x)) +
      ∑' k : ↥((↑T : Set ℤ)ᶜ), f k := by
    rw [← hsum]
    exact (hf.sum_add_tsum_compl (s := T)).symm
  rw [hdecomp]
  refine ⟨le_add_of_nonneg_right (tsum_nonneg fun k => (rhoPos hs _).le), ?_⟩
  rw [mul_add (rho s x) (rho s x * _), ← mul_assoc, ← sq]
  exact add_le_add le_rfl htail

private lemma boundsG (s x : ℝ) (hs : 0 < s) (h1 : s ≤ 1) :
    sideG s x + sideG s (-x) - remG s * rho s x ≤ lossG s x ∧
    lossG s x ≤ sideG s x + sideG s (-x) + 2*(bigG*(2*remG s*rho (2*s) x)) := by
  have h := tailG s x hs h1
  have hb : ratioG s x * ratioG s (-x) ≤ remG s := by
    unfold ratioG remG
    rw [← Real.exp_add, exp_le_exp, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [sq_nonneg π]
  have h0 : 0 ≤ bigG*(2*remG s*rho (2*s) x) :=
    mul_nonneg bigGpos.le (mul_nonneg (mul_nonneg (by norm_num) (exp_pos _).le)
      (rhoPos (by positivity) _).le)
  have ha := logCompare (rho s x) (wrapG s x) (ratioG s x) (ratioG s (-x)) (remG s) _ (rhoPos hs x) (exp_pos _).le (exp_pos _).le
    (exp_pos _).le h0 hb h.1 h.2
  unfold sideG
  rw [show rho s (-x) = rho s x by simp [rho]]
  exact ha


private lemma lossFacts (s : ℝ) (hs : 0 < s) :
    IntegrableOn (wrapG s) (Icc (-π) π) ∧
    (∫ t in Icc (-π) π, wrapG s t) = 1 ∧
    IntegrableOn (fun t => wrapG s t * log (2*π*wrapG s t)) (Icc (-π) π) ∧
    Integrable (lossG s) ∧
    (∫ t in Icc (-π) π, wrapG s t * log (2*π*wrapG s t)) -
      (log (2*π)/2-1/2-log s) = ∫ x, lossG s x ∧ 0 < (∫ x, lossG s x) := by
  obtain ⟨hr,hm,hi,he⟩ := rhoFacts s hs
  obtain ⟨ht,hc,hp⟩ := wrapFacts s hs
  have hgt (x : ℝ) : rho s x < wrapG s x := by
    have h := (ht x).sum_le_tsum ({0,1} : Finset ℤ) (fun k _ => (rhoPos hs _).le)
    have htwo : rho s x + rho s (x+2*π) ≤ wrapG s x := by
      simpa [wrapG] using h
    exact (lt_add_of_pos_right _ (rhoPos hs _)).trans_le htwo
  have hw (x : ℝ) := (rhoPos hs x).trans (hgt x)
  have hT : 0 < 2*π := by positivity
  let w := fun x => log (2*π*wrapG s x)
  have cw : Continuous w :=
    (continuous_const.mul hc).log (fun x => (mul_pos hT (hw x)).ne')
  have pw : Function.Periodic w (2*π) := by
    intro x
    unfold w
    rw [hp x]
  obtain ⟨M,hM⟩ := (pw.isBounded_of_continuous hT.ne' cw).exists_norm_le
  have hwint : Integrable (fun x => rho s x * w x) := hr.mul_bdd (c := M)
    cw.aestronglyMeasurable (.of_forall fun x => hM _ (Set.mem_range_self x))
  have hid : lossG s =
      (fun x => rho s x * w x) - (fun x => rho s x * log (2*π*rho s x)) := by
    funext x
    rw [Pi.sub_apply]
    unfold lossG w
    rw [Real.log_div (hw x).ne' (rhoPos hs x).ne',
      Real.log_mul hT.ne' (hw x).ne', Real.log_mul hT.ne' (rhoPos hs x).ne']
    ring
  have hl : Integrable (lossG s) := by rw [hid]; exact hwint.sub hi
  refine ⟨hc.integrableOn_Icc, ?_, (hc.mul cw).integrableOn_Icc, hl, ?_, ?_⟩
  · simpa only [mul_one, hm] using
      wrapIntegral s hs (fun _ => 1) continuous_const (fun _ => rfl) hr
  · change (∫ x in Icc (-π) π, wrapG s x * w x) - _ = _
    rw [wrapIntegral s hs w cw pw hr, hid, integral_sub' hwint hi, he]
  · have hpos (x : ℝ) : 0 < lossG s x :=
      mul_pos (rhoPos hs x) (Real.log_pos ((one_lt_div (rhoPos hs x)).mpr (hgt x)))
    have hsup : Function.support (lossG s) = Set.univ :=
      Set.eq_univ_of_forall fun x => (hpos x).ne'
    apply (integral_pos_iff_support_of_nonneg (f := lossG s) (fun x => (hpos x).le) hl).mpr
    rw [hsup, Real.volume_univ]
    exact ENNReal.zero_lt_top



private lemma integralBounds (s : ℝ) (hs : 0 < s) (h1 : s ≤ 1) :
    2*(∫ x, sideG s x) - remG s ≤ (∫ x, lossG s x) ∧
    (∫ x, lossG s x) ≤ 2*(∫ x, sideG s x) + (4*bigG)*remG s := by
  have hr := rhoFacts s hs
  have hr' := rhoFacts (2*s) (by positivity)
  have hi := (lossFacts s hs).2.2.2.1
  have hj : Integrable (sideG s) := by
    have hc : Continuous (sideG s) := by
      unfold sideG rho
      fun_prop (disch := intros; positivity)
    refine hi.mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have hl : 1+ratioG s x ≤ wrapG s x/rho s x := by
      rw [le_div_iff₀ (rhoPos hs x), mul_comm]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (show 0 ≤ ratioG s (-x) from (exp_pos _).le)) (rhoPos hs x).le).trans (tailG s x hs h1).1
    have hx : 0 ≤ ratioG s x := (exp_pos _).le
    have h0 : 0 ≤ sideG s x :=
      mul_nonneg (rhoPos hs x).le (log_nonneg (le_add_of_nonneg_right hx))
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hl) (rhoPos hs x).le
  have hj' : Integrable (fun x => sideG s (-x)) := hj.comp_neg
  have hL := integral_mono ((hj.add hj').sub (hr.1.const_mul (remG s))) hi
    (fun x => (boundsG s x hs h1).1)
  have hR := integral_mono hi ((hj.add hj').add
    (((hr'.1.const_mul (2*remG s)).const_mul bigG).const_mul 2))
    (fun x => (boundsG s x hs h1).2)
  rw [integral_sub' (hj.add hj') (hr.1.const_mul _), integral_add' hj hj',
    integral_neg_eq_self, integral_const_mul, hr.2.1] at hL
  rw [integral_add' (hj.add hj') (((hr'.1.const_mul _).const_mul _).const_mul _),
    integral_add' hj hj', integral_neg_eq_self, integral_const_mul, integral_const_mul,
    integral_const_mul, hr'.2.1] at hR
  constructor <;> linarith only [hL,hR]

private lemma lossLimit :
    Tendsto (fun s => (∫ x, lossG s x)/scaleG s) (𝓝[>] 0) (𝓝 (√(2/π))) := by
  have hv : 2*(1/√(2*π)) = √(2/π) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2*(1/√(2*π))), mul_pow, div_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 2*π)]
    congr 1
    field_simp

  have hl := (sideLimit.const_mul 2).sub remLimit
  have hr := (sideLimit.const_mul 2).add (remLimit.const_mul (4*bigG))
  rw [sub_zero, hv] at hl
  rw [mul_zero, add_zero, hv] at hr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr
  · filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with s hs h
    have he := div_le_div_of_nonneg_right (integralBounds s hs h.2).1 (scalePos hs).le
    rwa [sub_div, mul_div_assoc] at he
  · filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with s hs h
    have he := div_le_div_of_nonneg_right (integralBounds s hs h.2).2 (scalePos hs).le
    rwa [add_div, mul_div_assoc, mul_div_assoc (4*bigG)] at he


theorem Conjectures.TriangleLogSaving.Am116 : (open MeasureTheory in
open scoped Classical in
let I := Set.Icc (-Real.pi) Real.pi
let g := fun (s t : ℝ) (k : ℤ) =>
 Real.exp (-((t+2*Real.pi*k)^2)/(2*s^2))/(s*Real.sqrt (2*Real.pi))
let f := fun s t : ℝ => ∑' k, g s t k
let L := fun s t : ℝ => f s t*Real.log (2*Real.pi*f s t)
let D := fun s : ℝ => (∫ t in I, L s t) -
 (Real.log (2*Real.pi)/2 - 1/2 - Real.log s)
(∀ s : ℝ, 0 < s → (∀ t : ℝ, Summable (g s t)) ∧
 IntegrableOn (f s) I ∧ (∫ t in I, f s t) = 1 ∧ IntegrableOn (L s) I ∧ 0 < D s) ∧
Filter.Tendsto (fun s : ℝ => D s/(s*Real.exp (-Real.pi^2/(2*s^2))))
 (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt (2/Real.pi)))) := by
  intro I g f L D
  have he (s : ℝ) (hs : 0 < s) : D s = ∫ x, lossG s x :=
    (lossFacts s hs).2.2.2.2.1
  constructor
  · intro s hs
    obtain ⟨hi, hm, hl, _, _, hp⟩ := lossFacts s hs
    exact ⟨(wrapFacts s hs).1, hi, hm, hl, (he s hs).symm ▸ hp⟩
  · apply lossLimit.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [he s hs]
    rfl
