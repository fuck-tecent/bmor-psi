import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
open Metric Complex Set Filter Topology
open scoped Classical

private lemma mtenFactor {G : ℂ → ℂ} {a : ℂ} (ha : AnalyticAt ℂ G a)
    (hn : analyticOrderAt G a ≠ ⊤) :
    ∃ g : ℂ → ℂ, g a ≠ 0 ∧ (∀ z, AnalyticAt ℂ G z → AnalyticAt ℂ g z) ∧
    G = (fun z => (z-a)^analyticOrderNatAt G a) * g := by
  obtain ⟨h,hh,hne,he⟩ := ha.analyticOrderAt_ne_top.mp hn
  let p := fun z => (z-a)^analyticOrderNatAt G a
  let g := fun z => if z = a then h a else G z / p z
  have hp : ∀ z, AnalyticAt ℂ p z := fun z =>
    (analyticAt_id.sub analyticAt_const).pow _
  have hnz (z : ℂ) (hz : z ≠ a) : p z ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz)
  refine ⟨g,by simpa [g] using hne,?_,?_⟩
  · intro z hz
    by_cases e : z = a
    · subst z
      apply hh.congr
      filter_upwards [he] with x hx
      change G x = p x * h x at hx
      by_cases eq : x = a
      · simp [g,eq]
      · simp [g,eq,hx,mul_div_cancel_left₀ _ (hnz _ eq)]
    · apply (hz.div (hp z) (hnz z e)).congr
      filter_upwards [eventually_ne_nhds e] with x hx
      simp [g,hx]
  · ext1 z
    change G z = p z * g z
    by_cases e : z = a
    · subst z
      simpa only [g,ite_true,p,smul_eq_mul] using he.eq_of_nhds
    · simp [g,e,mul_div_cancel₀ _ (hnz z e)]

private lemma mtenLog {G f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ G z) (hn : G z ≠ 0) :
    AnalyticAt ℂ (fun x => f x * logDeriv G x) z :=
  hf.mul (hg.deriv.div hg hn)

private lemma mtenSphere {c : ℂ} {r : ℝ} (hr : 0 < r) :
    (sphere c r).Nonempty := by
  exact ⟨c+(r:ℂ),by simp [abs_of_pos hr]⟩

private lemma mtenNotZero {c : ℂ} {r : ℝ} (hr : 0 < r) {G : ℂ → ℂ}
    (_hG : AnalyticOnNhd ℂ G (closedBall c r)) (hn : ∀ z ∈ sphere c r, G z ≠ 0) :
    ¬ EqOn G 0 (closedBall c r) := by
  obtain ⟨x,hx⟩ := mtenSphere (c := c) hr
  exact fun h => hn x hx (h (sphere_subset_closedBall hx))

private lemma mtenStep {f g : ℂ → ℂ} {a c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall c r)) (hg : AnalyticOnNhd ℂ g (closedBall c r))
    (hn : ∀ z ∈ sphere c r, g z ≠ 0) (ha : a ∈ ball c r) (n : ℕ) :
    (∮ z in C(c,r), f z * logDeriv ((fun y => (y-a)^n) * g) z) =
      (n:ℂ) * ((2 * (Real.pi:ℂ) * Complex.I) * f a) +
      (∮ z in C(c,r), f z * logDeriv g z) := by
  have ne (z : ℂ) (hz : z ∈ sphere c r) : z - a ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    subst z
    exact (mem_ball.mp ha).ne (mem_sphere.mp hz)
  have hi : CircleIntegrable (fun z => (n:ℂ) * ((z-a)⁻¹ • f z)) c r := by
    apply ContinuousOn.circleIntegrable hr.le
    intro z hz
    exact (continuousAt_const.mul (((continuousAt_id.sub continuousAt_const).inv₀
      (ne z hz)).smul (hf z (sphere_subset_closedBall hz)).continuousAt)).continuousWithinAt
  have hj : CircleIntegrable (fun z => f z * logDeriv g z) c r := by
    apply ContinuousOn.circleIntegrable hr.le
    intro z hz
    have h := sphere_subset_closedBall hz
    exact (mtenLog (hf z h) (hg z h) (hn z hz)).continuousAt.continuousWithinAt
  have hc := (hf.differentiableOn.diffContOnCl_ball (Subset.refl _)).circleIntegral_sub_inv_smul ha
  rw [← smul_eq_mul (2 * (Real.pi:ℂ) * Complex.I) (f a), ← hc,
    ← circleIntegral.integral_const_mul, ← circleIntegral.integral_add hi hj]
  apply circleIntegral.integral_congr hr.le
  intro z hz
  have h : HasDerivAt (fun y : ℂ => y-a) 1 z := (hasDerivAt_id' z).sub_const a
  dsimp only
  rw [logDeriv_mul (f := fun y => (y-a)^n) (g := g) z (pow_ne_zero n (ne z hz)) (hn z hz) (h.differentiableAt.pow n)
    (hg z (sphere_subset_closedBall hz)).differentiableAt,
    logDeriv_fun_pow (f := fun y => y-a) h.differentiableAt]
  simp only [logDeriv,Pi.div_apply,h.deriv,smul_eq_mul,one_div]
  ring

set_option maxHeartbeats 1200000 in
private lemma mtenInd {c : ℂ} {r : ℝ} (hr : 0 < r) {G f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall c r)) (hG : AnalyticOnNhd ℂ G (closedBall c r))
    (hn : ∀ z ∈ sphere c r, G z ≠ 0) (s : Finset ℂ)
    (hs : ∀ z, z ∈ s ↔ z ∈ closedBall c r ∧ G z = 0) :
    (∮ z in C(c,r), f z * logDeriv G z) =
    (2 * (Real.pi:ℂ) * Complex.I) * ∑ z ∈ s, (analyticOrderNatAt G z:ℂ)*f z := by
  induction s using Finset.induction_on generalizing G with
  | empty =>
    have h : AnalyticOnNhd ℂ (fun z => f z * logDeriv G z) (closedBall c r) :=
      fun z hz => mtenLog (hf z hz) (hG z hz) (fun e => Finset.notMem_empty z ((hs z).mpr ⟨hz,e⟩))
    rw [Finset.sum_empty,mul_zero]
    exact (h.differentiableOn.diffContOnCl_ball (Subset.refl _)).circleIntegral_eq_zero hr.le
  | @insert a s ha ih =>
    have hx := (hs a).mp (Finset.mem_insert_self a s)
    have hi : a ∈ ball c r := mem_ball.mpr ((mem_closedBall.mp hx.1).lt_of_ne
      (fun he => hn a (mem_sphere.mpr he) hx.2))
    have htop : analyticOrderAt G a ≠ ⊤ := by
      intro he
      exact mtenNotZero hr hG hn (hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_closedBall c r).isPreconnected hx.1 (analyticOrderAt_eq_top.mp he))
    obtain ⟨g,hga,hg,he⟩ := mtenFactor (hG a hx.1) htop
    let n := analyticOrderNatAt G a
    let p := fun z => (z-a)^n
    have eq (z : ℂ) : G z = p z * g z := congrFun he z
    have hp (z : ℂ) (hz : z ≠ a) : p z ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz)
    have hg' : AnalyticOnNhd ℂ g (closedBall c r) := fun x h => hg x (hG x h)
    have hn' : ∀ z ∈ sphere c r, g z ≠ 0 := fun z hz e =>
      hn z hz ((eq z).trans (by rw [e,mul_zero]))
    have hs' (z : ℂ) : z ∈ s ↔ z ∈ closedBall c r ∧ g z = 0 := by
      by_cases h : z = a
      · simp [h,ha,hga]
      · simpa only [Finset.mem_insert,h,false_or,eq z,mul_eq_zero,hp z h] using hs z
    have hsum : (∑ z ∈ s, (analyticOrderNatAt G z:ℂ)*f z) =
        ∑ z ∈ s, (analyticOrderNatAt g z:ℂ)*f z := by
      refine Finset.sum_congr rfl ?_
      intro z hz
      have hpa : AnalyticAt ℂ p z := (analyticAt_id.sub analyticAt_const).pow _
      have hh : analyticOrderAt G z = analyticOrderAt g z := by
        calc
          _ = analyticOrderAt (p * g) z := congrArg (fun F => analyticOrderAt F z) he
          _ = _ := by
            rw [analyticOrderAt_mul hpa (hg' _ ((hs' z).mp hz).1),
              analyticOrderAt_eq_zero.mpr (Or.inr (hp z (fun e => ha (e ▸ hz)))),zero_add]
      simp only [analyticOrderNatAt,hh]
    rw [Finset.sum_insert ha,hsum]
    have H := mtenStep hr hf hg' hn' hi n
    change (∮ z in C(c,r), f z * logDeriv (p * g) z) = _ at H
    rw [show p*g = G from he.symm, ih hg' hn' hs'] at H
    rw [H]
    unfold n
    ring

private lemma mtenArg {c : ℂ} {r : ℝ} (hr : 0 < r) {G f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall c r)) (hG : AnalyticOnNhd ℂ G (closedBall c r))
    (hn : ∀ z ∈ sphere c r, G z ≠ 0) :
    (∮ z in C(c,r), f z * logDeriv G z) =
    (2 * (Real.pi:ℂ) * Complex.I) * ∑ᶠ z : ℂ, if ‖z-c‖ < r then
      (analyticOrderNatAt G z:ℂ)*f z else 0 := by
  have he := (hG.eqOn_zero_or_eventually_ne_zero_of_preconnected
    (convex_closedBall c r).isPreconnected).resolve_left (mtenNotZero hr hG hn)
  have hfin := (isCompact_closedBall c r).finite_sdiff_of_mem_codiscreteWithin he
  have hs (z : ℂ) : z ∈ hfin.toFinset ↔ z ∈ closedBall c r ∧ G z = 0 := by
    simp
  rw [mtenInd hr hf hG hn hfin.toFinset hs, finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by
    intro z hz
    apply (hs z).mpr
    simp only [Function.mem_support] at hz
    split_ifs at hz with h
    · exact ⟨ball_subset_closedBall (mem_ball_iff_norm.mpr h),
        apply_eq_zero_of_analyticOrderNatAt_ne_zero (fun e => hz (by simp [e]))⟩
    · exact (hz rfl).elim)]
  congr 1
  refine Finset.sum_congr rfl fun z hz => ?_
  have hx := (hs z).mp hz
  have h : z ∈ ball c r := mem_ball.mpr ((mem_closedBall.mp hx.1).lt_of_ne
    (fun e => hn z (mem_sphere.mpr e) hx.2))
  simp [mem_ball_iff_norm.mp h]

private lemma mtenParts {f G Z : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall c r)) (hG : AnalyticOnNhd ℂ G (closedBall c r))
    (hZ : AnalyticOnNhd ℂ Z (closedBall c r))
    (hn : ∀ z ∈ sphere c r, Z z ≠ 0 ∧ G z ≠ 0 ∧ G z / Z z ∈ slitPlane) :
    (∮ z in C(c,r), deriv f z * Complex.log (G z/Z z)) +
      ((∮ z in C(c,r), f z * logDeriv G z) - (∮ z in C(c,r), f z * logDeriv Z z)) = 0 := by
  have H (z : ℂ) (hz : z ∈ sphere c r) := sphere_subset_closedBall hz
  have L (z : ℂ) (hz : z ∈ sphere c r) := (((hG z (H z hz)).differentiableAt.hasDerivAt.div
    (hZ z (H z hz)).differentiableAt.hasDerivAt (hn z hz).1).clog (hn z hz).2.2)
  have ia : CircleIntegrable (fun z => deriv f z * Complex.log (G z / Z z)) c r :=
    ContinuousOn.circleIntegrable hr.le fun z hz =>
      ((hf z (H z hz)).deriv.continuousAt.mul (L z hz).continuousAt).continuousWithinAt
  have ib : CircleIntegrable (fun z => f z * logDeriv G z) c r :=
    ContinuousOn.circleIntegrable hr.le fun z hz =>
      (mtenLog (hf z (H z hz)) (hG z (H z hz)) (hn z hz).2.1).continuousAt.continuousWithinAt
  have ic : CircleIntegrable (fun z => f z * logDeriv Z z) c r :=
    ContinuousOn.circleIntegrable hr.le fun z hz =>
      (mtenLog (hf z (H z hz)) (hZ z (H z hz)) (hn z hz).1).continuousAt.continuousWithinAt
  rw [← circleIntegral.integral_sub ib ic, ← circleIntegral.integral_add (g := fun z => f z * logDeriv G z - f z * logDeriv Z z) ia (ib.sub ic)]
  apply circleIntegral.integral_eq_zero_of_hasDerivWithinAt (f := fun z => f z * Complex.log (G z/Z z)) hr.le
  intro z hz
  apply HasDerivAt.hasDerivWithinAt
  convert ((hf z (H z hz)).differentiableAt.hasDerivAt.mul (L z hz)) using 1
  simp only [logDeriv,Pi.div_apply]
  have h₁ := (hn z hz).1
  have h₂ := (hn z hz).2.1
  field_simp

private lemma mtenSlit {x : ℂ} (h : ‖x‖ ≤ 1/2) : 1+x ∈ slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  rw [add_re,one_re]
  linarith [(abs_le.mp (Complex.abs_re_le_norm x)).1]

private lemma mtenSmall {u x : ℂ} (hu : ‖u‖ ≤ 1) (hx : ‖x‖ ≤ 1/2) :
    ‖u*x‖ ≤ 1/2 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans hx

private lemma mtenErr {u x : ℂ} (hu : ‖u‖ ≤ 1) (hx : ‖x‖ ≤ 1/2) :
    ‖Complex.log (1+u*x)-u*x‖ ≤ ‖u‖^2 := by
  have h := mtenSmall hu hx
  have hi : (1-‖u*x‖)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-‖u*x‖)]
    linarith
  refine (Complex.norm_log_one_add_sub_self_le (by linarith : ‖u*x‖ < 1)).trans ?_
  have hn : ‖u*x‖ ≤ ‖u‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (by linarith)
  calc
    _ ≤ ‖u‖^2 * 2 / 2 := by gcongr; exact inv_nonneg.mpr (by linarith)
    _ = _ := by ring

private noncomputable def mtenC : ℂ := 2 * (Real.pi:ℂ) * Complex.I

private lemma mtenCne : mtenC ≠ 0 := by
  unfold mtenC
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

private lemma mtenDiff {Z H f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall c r)) (hZ : AnalyticOnNhd ℂ Z (closedBall c r))
    (hH : AnalyticOnNhd ℂ H (closedBall c r))
    (hn : ∀ z ∈ sphere c r, Z z ≠ 0 ∧ ‖H z / Z z‖ ≤ 1/2)
    {u : ℂ} (hu : ‖u‖ ≤ 1) :
    let S := fun u : ℂ => ∑ᶠ z : ℂ, if ‖z-c‖ < r then
      (analyticOrderNatAt (fun y => Z y+u*H y) z:ℂ)*f z else 0
    S u - S 0 = -(∮ z in C(c,r), deriv f z * Complex.log (1+u*(H z/Z z))) / mtenC := by
  let G := fun z => Z z+u*H z
  have hg : AnalyticOnNhd ℂ G (closedBall c r) := fun z hz =>
    (hZ z hz).add (analyticAt_const.mul (hH z hz))
  have eq (z : ℂ) (hz : z ∈ sphere c r) : G z / Z z = 1 + u * (H z / Z z) := by
    unfold G
    rw [add_div,div_self (hn z hz).1,mul_div_assoc]
  have h (z : ℂ) (hz : z ∈ sphere c r) : Z z ≠ 0 ∧ G z ≠ 0 ∧ G z / Z z ∈ slitPlane := by
    have hs := mtenSlit (mtenSmall hu (hn z hz).2)
    rw [← eq z hz] at hs
    refine ⟨(hn z hz).1, fun e => ?_,hs⟩
    simp [e] at hs
  have base := mtenParts hr hf hg hZ h
  have he : (∮ z in C(c,r), deriv f z * Complex.log (G z / Z z)) =
      ∮ z in C(c,r), deriv f z * Complex.log (1 + u * (H z / Z z)) :=
    circleIntegral.integral_congr hr.le fun z hz => by rw [eq z hz]
  rw [he,mtenArg hr hf hg (fun z hz => (h z hz).2.1),
    mtenArg hr hf hZ (fun z hz => (hn z hz).1)] at base
  dsimp only
  simp only [zero_mul,add_zero]
  apply (eq_div_iff mtenCne).mpr
  rw [mul_comm, mul_sub]
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans base)

private lemma mtenNorm {F : ℂ → ℂ} {c : ℂ} {r A : ℝ} (hr : 0 < r)
    (h : ∀ z ∈ sphere c r, ‖F z‖ ≤ A) :
    ‖-(∮ z in C(c,r), F z) / mtenC‖ ≤ r*A := by
  rw [neg_div,norm_neg,div_eq_inv_mul]
  exact circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le h

private lemma mtenDeriv {S : ℂ → ℂ} {d : ℂ} {A : ℝ}
    (h : ∀ u : ℂ, ‖u‖ ≤ 1 → ‖S u - S 0 - u*d‖ ≤ A*‖u‖^2) : HasDerivAt S d 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun u : ℂ => A * ‖u‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := A)).mul
      (tendsto_nhdsWithin_of_tendsto_nhds (s := ({0} : Set ℂ)ᶜ)
        (continuous_norm.tendsto (0:ℂ))))
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds (0:ℂ) zero_lt_one)] with u hu hb
  have hn : u ≠ 0 := hu
  have hpos := norm_pos_iff.mpr hn
  have hle : ‖u‖ ≤ 1 := by simpa using (mem_ball.mp hb).le
  rw [zero_add,smul_eq_mul, show u⁻¹*(S u-S 0)-d = u⁻¹*(S u-S 0-u*d) by field_simp,
    norm_mul,norm_inv,inv_mul_le_iff₀ hpos]
  exact (h u hle).trans_eq (by ring)

set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.SM10 : (∀ (Z H f : ℂ → ℂ) (c : ℂ) (r ε M : ℝ), 0 < r → 0 ≤ ε → ε ≤ 1/2 → 0 ≤ M →
 (∀ z ∈ Metric.closedBall c r, AnalyticAt ℂ Z z ∧ AnalyticAt ℂ H z ∧ AnalyticAt ℂ f z) →
 (∀ z ∈ Metric.sphere c r, Z z ≠ 0 ∧ ‖H z‖ ≤ ε*‖Z z‖ ∧ ‖deriv f z‖ ≤ M) →
 let S : ℂ → ℂ := fun u => ∑ᶠ z : ℂ, if ‖z-c‖ < r then
   (analyticOrderNatAt (fun y => Z y+u*H y) z:ℂ)*f z else 0
 HasDerivAt S (-(circleIntegral (fun z => deriv f z*H z/Z z) c r)/(2*(Real.pi:ℂ)*Complex.I)) 0 ∧
 ‖S 1-S 0‖ ≤ 2*r*ε*M) := by
  intro Z H f c r ε M hr hε hhalf hM hA hB S
  have hf : AnalyticOnNhd ℂ f (closedBall c r) := fun z hz => (hA z hz).2.2
  have hZ : AnalyticOnNhd ℂ Z (closedBall c r) := fun z hz => (hA z hz).1
  have hH : AnalyticOnNhd ℂ H (closedBall c r) := fun z hz => (hA z hz).2.1
  have he (z : ℂ) (hz : z ∈ sphere c r) : ‖H z / Z z‖ ≤ ε := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (hB z hz).1)]
    exact (hB z hz).2.1
  have hn (z : ℂ) (hz : z ∈ sphere c r) : Z z ≠ 0 ∧ ‖H z / Z z‖ ≤ 1/2 :=
    ⟨(hB z hz).1,(he z hz).trans hhalf⟩
  let B := fun z => deriv f z * H z / Z z
  let L := fun (u z : ℂ) => deriv f z * Complex.log (1 + u*(H z/Z z))
  have hd (u : ℂ) (hu : ‖u‖ ≤ 1) : S u - S 0 = -(∮ z in C(c,r), L u z) / mtenC := by
    exact mtenDiff hr hf hZ hH hn hu
  constructor
  · apply mtenDeriv (A := r*M)
    intro u hu
    have hi : CircleIntegrable (L u) c r := by
      apply ContinuousOn.circleIntegrable hr.le
      intro z hz
      have hx := sphere_subset_closedBall hz
      have hq : ContinuousAt (fun y => H y / Z y) z :=
        (hH z hx).continuousAt.div (hZ z hx).continuousAt (hn z hz).1
      exact ((hf z hx).deriv.continuousAt.mul
        ((continuousAt_const.add (continuousAt_const.mul hq)).clog
        (mtenSlit (mtenSmall hu (hn z hz).2)))).continuousWithinAt
    have hj : CircleIntegrable (fun z => u * B z) c r := by
      apply ContinuousOn.circleIntegrable hr.le
      intro z hz
      have hx := sphere_subset_closedBall hz
      exact (continuousAt_const.mul (((hf z hx).deriv.continuousAt.mul
        (hH z hx).continuousAt).div (hZ z hx).continuousAt (hn z hz).1)).continuousWithinAt
    have bound (z : ℂ) (hz : z ∈ sphere c r) :
        ‖L u z - u * B z‖ ≤ M * ‖u‖^2 := by
      rw [show L u z - u * B z = deriv f z * (Complex.log (1 + u*(H z/Z z)) - u*(H z/Z z)) by
        unfold L B
        ring, norm_mul]
      exact mul_le_mul (hB z hz).2.2 (mtenErr hu (hn z hz).2) (norm_nonneg _) hM
    have hh := mtenNorm (F := fun z => L u z - u * B z) hr bound
    rw [circleIntegral.integral_sub hi hj, circleIntegral.integral_const_mul, ← mul_assoc] at hh
    rw [hd u hu]
    change ‖_ - u * (-(∮ z in C(c,r), B z) / mtenC)‖ ≤ _
    convert hh using 2
    ring
  · rw [hd 1 (by simp)]
    refine (mtenNorm (F := L 1) (A := M * (2*ε)) hr ?_).trans_eq (by ring)
    intro z hz
    unfold L
    rw [one_mul,norm_mul]
    exact mul_le_mul (hB z hz).2.2
      ((Complex.norm_log_one_add_half_le_self (hn z hz).2).trans (by linarith [he z hz]))
      (norm_nonneg _) hM
