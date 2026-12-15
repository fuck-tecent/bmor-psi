import Conjectures.Goldbach.Ogp01Maass.CuspDerivative

namespace MaassReduction

noncomputable section
open Filter Topology Metric Set

namespace Interior

-- Record a derivative on a neighborhood and its derivative at the origin.
def Second {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (d : E) : Prop :=
  ∃ g' : ℝ → E, (∀ᶠ t in 𝓝 0, HasDerivAt g (g' t) t) ∧ HasDerivAt g' d 0

variable {g h : ℝ → ℝ} {d e : ℝ}

lemma Second.sub (hg : Second g d) (hh : Second h e) :
    Second (fun t => g t - h t) (d - e) := by
  obtain ⟨g',hg,hg'⟩ := hg
  obtain ⟨h',hh,hh'⟩ := hh
  refine ⟨fun t => g' t - h' t, ?_, hg'.fun_sub hh'⟩
  filter_upwards [hg,hh] with t a b using a.fun_sub b

lemma Second.add (hg : Second g d) (hh : Second h e) :
    Second (fun t => g t + h t) (d + e) := by
  obtain ⟨g',hg,hg'⟩ := hg
  obtain ⟨h',hh,hh'⟩ := hh
  refine ⟨fun t => g' t + h' t, ?_, hg'.fun_add hh'⟩
  filter_upwards [hg,hh] with t a b using a.fun_add b

lemma Second.scale (hg : Second g d) (c : ℝ) :
    Second (fun t => c * g t) (c * d) := by
  obtain ⟨g',hg,hg'⟩ := hg
  refine ⟨fun t => c * g' t, ?_, hg'.const_mul c⟩
  filter_upwards [hg] with t a using a.const_mul c

lemma Second.nonpos (hg : Second g d) (hm : IsLocalMax g 0) : d ≤ 0 := by
  obtain ⟨g',hg,hg'⟩ := hg
  have h0 : g' 0 = 0 := hg.self_of_nhds.deriv.symm.trans hm.deriv_eq_zero
  by_contra! hd
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), HasDerivAt g (g' t) t ∧ g t ≤ g 0 ∧ 0 < g' t := by
    filter_upwards [hg.filter_mono nhdsWithin_le_nhds,
      (show ∀ᶠ t in 𝓝 (0:ℝ), g t ≤ g 0 from hm).filter_mono nhdsWithin_le_nhds,
      hg'.tendsto_slope_zero_right.eventually (lt_mem_nhds hd),
      self_mem_nhdsWithin] with t ht hle hp ht0
    simp only [zero_add, h0, sub_zero, smul_eq_mul] at hp
    exact ⟨ht, hle, pos_of_mul_pos_right hp (inv_nonneg.mpr (le_of_lt ht0))⟩
  obtain ⟨b,hb,hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp he
  have hc : ContinuousOn g (Icc 0 b) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht'
    · exact hg.self_of_nhds.continuousAt.continuousWithinAt
    exact (hs ⟨ht',ht.2⟩).1.continuousAt.continuousWithinAt
  obtain ⟨c,hc',heq⟩ := exists_hasDerivAt_eq_slope g g' hb hc
    (fun _ ht => (hs (Ioo_subset_Ioc_self ht)).1)
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hs (right_mem_Ioc.mpr hb)).2.1) (sub_nonneg.mpr hb.le)))
    (heq ▸ (hs (Ioo_subset_Ioc_self hc')).2.2)

def path (x v : ℂ) (t : ℝ) := x + t • v

lemma path_deriv (x v : ℂ) (t : ℝ) : HasDerivAt (path x v) v t := by
  simpa only [one_smul] using! (((hasDerivAt_id' t).smul_const v).const_add x)

lemma path_zero (x v : ℂ) : path x v 0 = x := by simp [path]

def Hess (f : ℂ → ℂ) (x : ℂ) := fderiv ℝ (fderiv ℝ f) x

lemma second_path {f : ℂ → ℂ} {x : ℂ} (hf : ContDiffAt ℝ 2 f x) (v : ℂ) :
    Second (fun t => f (path x v t)) (Hess f x v v) := by
  refine ⟨fun t => fderiv ℝ f (path x v t) v, ?_, ?_⟩
  · have ht : Tendsto (path x v) (𝓝 0) (𝓝 x) := by
      simpa only [path_zero] using (path_deriv x v 0).continuousAt.tendsto
    filter_upwards [ht.eventually (hf.eventually (by norm_num))] with t h
    exact (h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (path_deriv x v t)
  · have hh : DifferentiableAt ℝ (fderiv ℝ f) (path x v 0) := by
      rw [path_zero]
      exact (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have ha := (hh.hasFDerivAt.comp_hasDerivAt 0 (path_deriv x v 0)).clm_apply
      (hasDerivAt_const (0:ℝ) v)
    simpa only [Function.comp_apply, path_zero, map_zero, add_zero, Hess] using ha

lemma Second.project {p : ℝ → ℂ} {w : ℂ} (hp : Second p w) (l : ℂ →L[ℝ] ℝ) :
    Second (fun t => l (p t)) (l w) := by
  obtain ⟨p',hp,hp'⟩ := hp
  refine ⟨fun t => l (p' t), ?_, l.hasFDerivAt.comp_hasDerivAt 0 hp'⟩
  filter_upwards [hp] with t h using l.hasFDerivAt.comp_hasDerivAt t h

lemma Second.iter {p : ℝ → ℂ} {w : ℂ} (hp : Second p w) :
    iteratedDeriv 2 p 0 = w := by
  obtain ⟨p',hp,hp'⟩ := hp
  have he : deriv p =ᶠ[𝓝 0] p' := hp.mono fun _ h => h.deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hp'.congr_of_eventuallyEq he).deriv

def traceH (f : ℂ → ℂ) (x : ℂ) := Hess f x 1 1 + Hess f x Complex.I Complex.I

lemma trace_axes {f : ℂ → ℂ} {x : ℂ} (hf : ContDiffAt ℝ 2 f x) :
    iteratedDeriv 2 (fun s : ℝ => f (x+s)) 0 +
      iteratedDeriv 2 (fun s : ℝ => f (x+Complex.I*s)) 0 = traceH f x := by
  unfold traceH
  congr 1
  · simpa only [path, Complex.real_smul, mul_one] using (second_path hf 1).iter
  · simpa only [path, Complex.real_smul, mul_comm Complex.I] using (second_path hf Complex.I).iter

lemma trace_rotate (f : ℂ → ℂ) (x v : ℂ) :
    Hess f x v v + Hess f x (Complex.I*v) (Complex.I*v) = ‖v‖^2 • traceH f x := by
  let A := Hess f x
  have aux (a b : ℝ) :
      A (a • (1:ℂ) + b • Complex.I) (a • (1:ℂ) + b • Complex.I) +
      A ((-b) • (1:ℂ) + a • Complex.I) ((-b) • (1:ℂ) + a • Complex.I) =
        (a*a+b*b) • (A 1 1 + A Complex.I Complex.I) := by
    simp only [map_add, map_smul, add_apply, smul_apply]
    module
  have h1 : v.re • (1:ℂ) + v.im • Complex.I = v := by
    simpa only [Complex.real_smul, mul_one] using Complex.re_add_im v
  have h2 : (-v.im) • (1:ℂ) + v.re • Complex.I = Complex.I*v := by
    apply Complex.ext <;> simp [Complex.real_smul]
  simpa only [h1,h2,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,A,traceH] using aux v.re v.im

lemma second_sq (a b : ℝ) : Second (fun t => (a + t*b)^2) (2*b^2) := by
  refine ⟨fun t => 2 * (a + t*b) * b, Eventually.of_forall fun t => ?_, ?_⟩
  · convert (((hasDerivAt_id' t).mul_const b).const_add a).pow 2 using 1
    norm_num
  · convert ((((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a).const_mul 2).mul_const b using 1
    ring

lemma second_dist (x y v w : ℂ) :
    Second (fun t => ‖path x v t - path y w t‖^2) (2 * ‖v-w‖^2) := by
  have aux (t : ℝ) : path x v t - path y w t = (x-y) + t • (v-w) := by
    unfold path
    module
  simp only [aux, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  convert (second_sq (x-y).re (v-w).re).add (second_sq (x-y).im (v-w).im) using 1
  · funext t
    ring
  · ring

lemma second_center (x z v : ℂ) :
    Second (fun t => ‖path x v t - z‖^2) (2 * ‖v‖^2) := by
  simpa only [show path z 0 = fun _ => z by funext t; simp [path], sub_zero]
    using second_dist x z v 0

lemma second_linear (a b : ℝ) : Second (fun t => a + t*b) 0 := by
  refine ⟨fun _ => b, Eventually.of_forall fun t => ?_, hasDerivAt_const _ _⟩
  simpa only [one_mul] using ((hasDerivAt_id' t).mul_const b).const_add a

lemma Second.congr (hg : Second g d) (he : h =ᶠ[𝓝 0] g) : Second h d := by
  obtain ⟨g',hg,hg'⟩ := hg
  refine ⟨g',?_,hg'⟩
  filter_upwards [hg,eventually_eventually_nhds.mpr he] with t h₁ h₂
  exact h₁.congr_of_eventuallyEq h₂

lemma second_radial (x y : ℂ) :
    Second (fun t => ‖path x (x-y) t - path y (-(x-y)) t‖) 0 := by
  apply (second_linear ‖x-y‖ (2*‖x-y‖)).congr
  filter_upwards [lt_mem_nhds (show (-1/2:ℝ) < 0 by norm_num)] with t ht
  have h : path x (x-y) t - path y (-(x-y)) t = (1+2*t) • (x-y) := by
    unfold path
    module
  change (-1/2:ℝ) < t at ht
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < 1+2*t by linarith)]
  ring

lemma second_transverse (x y v : ℂ) :
    Second (fun t => ‖path x v t - path y v t‖) 0 := by
  simpa only [path, add_sub_add_right_eq_sub, mul_zero, add_zero] using
    second_linear ‖x-y‖ 0

-- Double the variables. The two center terms keep a positive maximum away
-- from the boundary. The concavity in the separation controls the trace.
def comparison (f : ℂ → ℂ) (l : ℂ →L[ℝ] ℝ) (z : ℂ) (R K : ℝ) (x y : ℂ) : ℝ :=
  R^2 * (l (f x) - l (f y)) -
    K * (‖x-z‖^2 + ‖y-z‖^2 + (8*R * ‖x-y‖ - 2 * ‖x-y‖^2))

variable {f : ℂ → ℂ} {l : ℂ →L[ℝ] ℝ} {z x y : ℂ} {R K : ℝ}

lemma comparison_test (hx : ContDiffAt ℝ 2 f x) (hy : ContDiffAt ℝ 2 f y)
    (hi : x ∈ ball z R) (hj : y ∈ ball z R)
    (hm : ∀ a ∈ closedBall z R, ∀ b ∈ closedBall z R,
      comparison f l z R K a b ≤ comparison f l z R K x y)
    (v w : ℂ) (hd : Second (fun t => ‖path x v t - path y w t‖) 0) :
    R^2 * (l (Hess f x v v) - l (Hess f y w w)) -
      K * (2 * ‖v‖^2 + 2 * ‖w‖^2 + (8*R * 0 - 2 * (2 * ‖v-w‖^2))) ≤ 0 := by
  have he := ((((second_path hx v).project l).sub ((second_path hy w).project l)).scale (R^2)).sub
    ((((second_center x z v).add (second_center y z w)).add
      ((hd.scale (8*R)).sub ((second_dist x y v w).scale 2))).scale K)
  apply he.nonpos
  have ha (u q : ℂ) (hu : u ∈ ball z R) : ∀ᶠ t in 𝓝 0, path u q t ∈ closedBall z R := by
    have hu' : path u q 0 ∈ ball z R := by rwa [path_zero]
    exact (path_deriv u q 0).continuousAt.eventually
      (mem_of_superset (isOpen_ball.mem_nhds hu') ball_subset_closedBall)
  change ∀ᶠ t in 𝓝 0, comparison f l z R K (path x v t) (path y w t) ≤
    comparison f l z R K (path x v 0) (path y w 0)
  rw [path_zero,path_zero]
  filter_upwards [ha x v hi,ha y w hj] with t ht ht' using hm _ ht _ ht'

set_option maxHeartbeats 600000 in
lemma comparison_trace (hx : ContDiffAt ℝ 2 f x) (hy : ContDiffAt ℝ 2 f y)
    (hi : x ∈ ball z R) (hj : y ∈ ball z R)
    (hm : ∀ a ∈ closedBall z R, ∀ b ∈ closedBall z R,
      comparison f l z R K a b ≤ comparison f l z R K x y)
    (hne : x ≠ y) :
    R^2 * (l (traceH f x) - l (traceH f y)) + 8*K ≤ 0 := by
  let v := x-y
  have hv : 0 < ‖v‖^2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) _
  have ha := comparison_test hx hy hi hj hm v (-v) (second_radial x y)
  have hb := comparison_test hx hy hi hj hm _ _ (second_transverse x y (Complex.I*v))
  have h2 : ‖v - -v‖ = 2 * ‖v‖ := by
    rw [sub_neg_eq_add, ← two_smul ℝ v, norm_smul]
    norm_num
  simp only [h2, norm_neg, map_neg, neg_apply, neg_neg] at ha
  rw [sub_self, norm_zero, norm_mul, Complex.norm_I, one_mul] at hb
  have ht (u : ℂ) : l (Hess f u v v) + l (Hess f u (Complex.I*v) (Complex.I*v)) =
      ‖v‖^2 * l (traceH f u) := by
    rw [← map_add, trace_rotate, map_smul, smul_eq_mul]
  apply nonpos_of_mul_nonpos_right _ hv
  linarith only [ha, hb, congrArg (fun a => R^2 * a) (ht x),
    congrArg (fun a => R^2 * a) (ht y)]

lemma comparison_inside (hK : 0 < K) (hl : ‖l‖ = 1)
    (hx : x ∈ closedBall z R) (hy : y ∈ closedBall z R)
    (bx : ‖f x‖ ≤ K/2) (by' : ‖f y‖ ≤ K/2)
    (hp : 0 < comparison f l z R K x y) :
    x ∈ ball z R ∧ y ∈ ball z R ∧ x ≠ y := by
  rw [mem_closedBall,dist_eq_norm] at hx hy
  have hR := (norm_nonneg _).trans hx
  have hd : ‖x-y‖ ≤ 2*R := by
    have h := dist_triangle x z y
    rw [dist_comm z y,dist_eq_norm,dist_eq_norm,dist_eq_norm] at h
    linarith
  have hd' : 0 ≤ 8*R * ‖x-y‖ - 2 * ‖x-y‖^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ 8*R-2*‖x-y‖ by linarith) (norm_nonneg (x-y))]
  have hb : l (f x) - l (f y) ≤ K := by
    rw [← map_sub]
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    apply (l.le_opNorm _).trans
    rw [hl,one_mul]
    exact (norm_sub_le _ _).trans (by linarith)
  unfold comparison at hp
  have hs : ‖x-z‖^2 + ‖y-z‖^2 + (8*R * ‖x-y‖ - 2 * ‖x-y‖^2) < R^2 := by
    apply lt_of_mul_lt_mul_left _ hK.le
    linarith only [hp, mul_le_mul_of_nonneg_left hb (sq_nonneg R)]
  rw [mem_ball,mem_ball,dist_eq_norm,dist_eq_norm]
  refine ⟨?_,?_,?_⟩
  · nlinarith only [hs,hd',hR,sq_nonneg ‖y-z‖]
  · nlinarith only [hs,hd',hR,sq_nonneg ‖x-z‖]
  · rintro rfl
    simp only [sub_self,norm_zero,mul_zero,zero_pow (by decide : 2 ≠ 0), add_zero,
      zero_sub,neg_pos] at hp
    exact (not_lt_of_ge (by positivity)) hp

lemma pair_max {S : Set ℂ} (hs : IsCompact S) (ha : x ∈ S) (hb : y ∈ S)
    (g : ℂ → ℂ → ℝ) (hc : ContinuousOn (fun p : ℂ × ℂ => g p.1 p.2) (S ×ˢ S)) :
    ∃ u ∈ S, ∃ v ∈ S, ∀ a ∈ S, ∀ b ∈ S, g a b ≤ g u v := by
  obtain ⟨p,hp,hm⟩ := (hs.prod hs).exists_isMaxOn ⟨(x,y),ha,hb⟩ hc
  refine ⟨p.1,hp.1,p.2,hp.2,fun a h b h' => ?_⟩
  exact hm (show (a,b) ∈ S ×ˢ S from ⟨h,h'⟩)

lemma comparison_cont (hf : ∀ u ∈ closedBall z R, ContDiffAt ℝ 2 f u) :
    ContinuousOn (fun p : ℂ × ℂ => comparison f l z R K p.1 p.2)
      (closedBall z R ×ˢ closedBall z R) := by
  have hc : ContinuousOn (fun x => l (f x)) (closedBall z R) :=
    fun x hx => (l.continuous.continuousAt.comp (hf x hx).continuousAt).continuousWithinAt
  have ha : ContinuousOn (fun p : ℂ × ℂ => l (f p.1)) (closedBall z R ×ˢ closedBall z R) :=
    hc.comp continuous_fst.continuousOn (fun _ h => h.1)
  have hb : ContinuousOn (fun p : ℂ × ℂ => l (f p.2)) (closedBall z R ×ˢ closedBall z R) :=
    hc.comp continuous_snd.continuousOn (fun _ h => h.2)
  have hp : Continuous (fun p : ℂ × ℂ =>
      K * (‖p.1-z‖^2 + ‖p.2-z‖^2 + (8*R * ‖p.1-p.2‖ - 2 * ‖p.1-p.2‖^2))) := by
    have a : Continuous (fun p : ℂ × ℂ => ‖p.1-z‖) := (continuous_fst.sub continuous_const).norm
    have b : Continuous (fun p : ℂ × ℂ => ‖p.2-z‖) := (continuous_snd.sub continuous_const).norm
    have c : Continuous (fun p : ℂ × ℂ => ‖p.1-p.2‖) := (continuous_fst.sub continuous_snd).norm
    exact continuous_const.mul (((a.pow 2).add (b.pow 2)).add
      ((continuous_const.mul c).sub (continuous_const.mul (c.pow 2))))
  exact (continuousOn_const.mul (ha.sub hb)).sub hp.continuousOn

lemma comparison_nonpos (hK : 0 < K) (hl : ‖l‖ = 1)
    (hf : ∀ u ∈ closedBall z R, ContDiffAt ℝ 2 f u)
    (hb : ∀ u ∈ closedBall z R, ‖f u‖ ≤ K/2)
    (ht : ∀ u ∈ closedBall z R, R^2 * ‖traceH f u‖ ≤ K)
    (ha : x ∈ closedBall z R) (hb' : y ∈ closedBall z R) :
    comparison f l z R K x y ≤ 0 := by
  obtain ⟨u,hu,v,hv,hmax⟩ := pair_max (isCompact_closedBall z R) ha hb'
    (comparison f l z R K) (comparison_cont hf)
  apply (hmax _ ha _ hb').trans
  by_contra! hp
  obtain ⟨hi,hj,hne⟩ := comparison_inside hK hl hu hv (hb u hu) (hb v hv) hp
  have bad := comparison_trace (hf u hu) (hf v hv) hi hj hmax hne
  have bound (a : ℂ) (h : a ∈ closedBall z R) : |R^2 * l (traceH f a)| ≤ K := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), ← Real.norm_eq_abs]
    apply le_trans _ (ht a h)
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    simpa only [hl, one_mul] using l.le_opNorm (traceH f a)
  linarith only [bad, (abs_le.mp (bound u hu)).1, (abs_le.mp (bound v hv)).2, hK]

lemma center_estimate (hR : 0 < R) (hK : 0 < K)
    (hf : ∀ u ∈ closedBall z R, ContDiffAt ℝ 2 f u)
    (hb : ∀ u ∈ closedBall z R, ‖f u‖ ≤ K/2)
    (ht : ∀ u ∈ closedBall z R, R^2 * ‖traceH f u‖ ≤ K) :
    ‖fderiv ℝ f z‖ ≤ 8*K/R := by
  apply norm_fderiv_le_of_lip' ℝ (by positivity)
  filter_upwards [closedBall_mem_nhds z hR] with u hu
  obtain ⟨L,hL,he⟩ := exists_dual_vector' ℝ (f u - f z)
  change L (f u - f z) = ‖f u - f z‖ at he
  have h := comparison_nonpos hK hL hf hb ht hu (mem_closedBall_self hR.le)
  simp only [comparison, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero,
    ← map_sub, he] at h
  apply le_of_mul_le_mul_left _ (show 0 < R^2 by positivity)
  rw [show R^2 * (8*K/R * ‖u-z‖) = K * (8*R * ‖u-z‖) by field_simp]
  linarith only [h, mul_nonneg hK.le (sq_nonneg ‖u-z‖)]

end Interior
end

theorem interior_estimate {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ}
    (H : Form χ f a) : Harcos.Gradient f := by
  obtain ⟨M,hM⟩ := MaassMode.globalBound H.level H.smooth.continuousOn H.modular
  obtain ⟨t,ht⟩ := H.laplace
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM Complex.I (by simp))
  let K := 2*M + |t| * M + 1
  have hK : 0 < K := by unfold K; positivity
  refine ⟨16*K, by positivity, fun z hz => ?_⟩
  let R := z.im / 2
  have hR : 0 < R := by unfold R; positivity
  have lower (u : ℂ) (hu : u ∈ Metric.closedBall z R) : R ≤ u.im := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    have h := (abs_le.mp ((Complex.abs_im_le_norm (u-z)).trans hu)).1
    rw [Complex.sub_im] at h
    unfold R at *
    linarith
  have hf (u : ℂ) (hu : u ∈ Metric.closedBall z R) : ContDiffAt ℝ 2 f u := by
    have ho : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
    exact H.smooth.contDiffAt (ho.mem_nhds (hR.trans_le (lower u hu)))
  rw [show 16*K / z.im = 8*K/R by unfold R; ring]
  refine Interior.center_estimate hR hK hf (fun u hu => ?_) (fun u hu => ?_)
  · apply (hM u (hR.trans_le (lower u hu))).trans
    unfold K
    linarith [mul_nonneg (abs_nonneg t) hM0]
  · have hi := hR.trans_le (lower u hu)
    have he := ht u hi
    rw [Interior.trace_axes (hf u hu)] at he
    have hnorm := congrArg norm he
    rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hi, norm_mul, Complex.norm_real, Real.norm_eq_abs] at hnorm
    calc
      _ ≤ u.im^2 * ‖Interior.traceH f u‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le (lower u hu) 2) (norm_nonneg _)
      _ = |t| * ‖f u‖ := hnorm
      _ ≤ |t| * M := mul_le_mul_of_nonneg_left (hM u hi) (abs_nonneg _)
      _ ≤ K := by unfold K; linarith

end MaassReduction
