import Conjectures.TriangleLogSaving.SM12.Defs

noncomputable section
namespace Mesh12
open Set Filter

private def clip (lo hi x : ℝ) := max lo (min hi x)

private theorem clip_mem {lo hi : ℝ} (h : lo ≤ hi) (x : ℝ) :
    clip lo hi x ∈ Icc lo hi := by
  exact ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

private theorem clip_eq {lo hi x : ℝ} (hx : x ∈ Icc lo hi) : clip lo hi x = x := by
  simp [clip, min_eq_right hx.2, max_eq_right hx.1]

private theorem clip_lo {lo hi x : ℝ} (h : lo ≤ hi) (hx : x ≤ lo) : clip lo hi x = lo := by
  simp [clip, min_eq_right (hx.trans h), max_eq_left hx]

private theorem clip_hi {lo hi x : ℝ} (h : lo ≤ hi) (hx : hi ≤ x) : clip lo hi x = hi := by
  simp [clip, min_eq_left hx, max_eq_right h]

private theorem clip_lip (lo hi : ℝ) : LipschitzWith 1 (clip lo hi) := by
  exact ((LipschitzWith.id.const_min hi).const_max lo)

private theorem clip_deriv {lo hi : ℝ} (hlt : lo < hi) {F F' : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (F' x) x) (hlo : F' lo = 0) (hhi : F' hi = 0) (x : ℝ) :
    HasDerivAt (fun y => F (clip lo hi y)) (F' (clip lo hi x)) x := by
  rcases lt_trichotomy x lo with hx | he | hx
  · rw [clip_lo hlt.le hx.le, hlo]
    apply (hasDerivAt_const x (F lo)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with y hy
    rw [clip_lo hlt.le (mem_Iio.mp hy).le]
  · subst x
    rw [clip_lo hlt.le le_rfl, hlo]
    have h₁ : HasDerivWithinAt (fun y => F (clip lo hi y)) 0 (Iic lo) lo := by
      apply (hasDerivAt_const lo (F lo)).hasDerivWithinAt.congr
      · intro y hy
        rw [clip_lo hlt.le (mem_Iic.mp hy)]
      · rw [clip_lo hlt.le le_rfl]
    have h₂ : HasDerivWithinAt (fun y => F (clip lo hi y)) 0 (Icc lo hi) lo := by
      have hf := hF lo
      rw [hlo] at hf
      apply hf.hasDerivWithinAt.congr
      · intro y hy
        rw [clip_eq hy]
      · rw [clip_lo hlt.le le_rfl]
    exact (h₁.union h₂).hasDerivAt (by
      rw [show Iic lo ∪ Icc lo hi = Iic hi by
        ext y; simp only [mem_union, mem_Icc, mem_Iic]; constructor
        · rintro (hy | hy)
          · exact hy.trans hlt.le
          · exact hy.2
        · intro hy
          rcases le_total y lo with hy' | hy'
          · exact Or.inl hy'
          · exact Or.inr ⟨hy', hy⟩]
      exact Iic_mem_nhds hlt)
  · rcases lt_trichotomy x hi with hx' | he | hx'
    · rw [clip_eq ⟨hx.le, hx'.le⟩]
      apply (hF x).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hx hx'] with y hy
      rw [clip_eq ⟨hy.1.le, hy.2.le⟩]
    · subst x
      rw [clip_hi hlt.le le_rfl, hhi]
      have h₁ : HasDerivWithinAt (fun y => F (clip lo hi y)) 0 (Ici hi) hi := by
        apply (hasDerivAt_const hi (F hi)).hasDerivWithinAt.congr
        · intro y hy
          rw [clip_hi hlt.le (mem_Ici.mp hy)]
        · rw [clip_hi hlt.le le_rfl]
      have h₂ : HasDerivWithinAt (fun y => F (clip lo hi y)) 0 (Icc lo hi) hi := by
        have hf := hF hi
        rw [hhi] at hf
        apply hf.hasDerivWithinAt.congr
        · intro y hy
          rw [clip_eq hy]
        · rw [clip_hi hlt.le le_rfl]
      exact (h₁.union h₂).hasDerivAt (by
        rw [show Ici hi ∪ Icc lo hi = Ici lo by
          ext y; simp only [mem_union, mem_Icc, mem_Ici]; constructor
          · rintro (hy | hy)
            · exact hlt.le.trans hy
            · exact hy.1
          · intro hy
            rcases le_total hi y with hy' | hy'
            · exact Or.inl hy'
            · exact Or.inr ⟨hy, hy'⟩]
        exact Ici_mem_nhds hlt)
    · rw [clip_hi hlt.le hx'.le, hhi]
      apply (hasDerivAt_const x (F hi)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hx'] with y hy
      rw [clip_hi hlt.le (mem_Ioi.mp hy).le]

private def trig (x : ℝ) := (Real.cos (Real.pi*x/2))^2
private def dtrig (x : ℝ) :=
  2 * Real.cos (Real.pi*x/2) * (-Real.sin (Real.pi*x/2) * (Real.pi/2))

private theorem trig_deriv (x : ℝ) : HasDerivAt trig (dtrig x) x := by
  have h₀ : HasDerivAt (fun t : ℝ => Real.pi*t/2) (Real.pi/2) x := by
    simpa using (((hasDerivAt_id x).const_mul Real.pi).div_const 2)
  have hc : HasDerivAt (fun t : ℝ => Real.cos (Real.pi*t/2))
      (-Real.sin (Real.pi*x/2) * (Real.pi/2)) x :=
    by simpa only [Function.comp_def] using (Real.hasDerivAt_cos (Real.pi*x/2)).comp x h₀
  convert hc.pow 2 using 1
  · rfl
  · simp [dtrig]

private theorem trig_zero_neg : trig (-1) = 0 := by
  unfold trig
  rw [show Real.pi * (-1)/2 = -(Real.pi/2) by ring, Real.cos_neg, Real.cos_pi_div_two]
  norm_num

private theorem trig_zero_pos : trig 1 = 0 := by simp [trig]

private theorem g_eq (x : ℝ) : g x = trig (clip (-1) 1 x) := by
  by_cases hx : |x| ≤ 1
  · obtain ⟨hl, hh⟩ := abs_le.mp hx
    rw [clip_eq ⟨hl, hh⟩]
    simp [g, hx, trig]
  · rw [g, ite_eq_right hx]
    rcases lt_or_ge x (-1) with h | h
    · rw [clip_lo (by norm_num) h.le, trig_zero_neg]
    · have hr : 1 ≤ x := by
        by_contra hn
        exact hx (abs_le.mpr ⟨h, le_of_lt (lt_of_not_ge hn)⟩)
      rw [clip_hi (by norm_num) hr, trig_zero_pos]

private def cut (x : ℝ) := trig (clip 0 1 x)

private theorem cut_eq (x : ℝ) : cut x = g (max 0 x) := by
  rw [g_eq]
  rcases le_total x 0 with hx | hx
  · rw [max_eq_left hx, cut, clip_lo (by norm_num) hx,
      clip_eq (by norm_num : (0:ℝ) ∈ Icc (-1:ℝ) 1)]
  · rw [max_eq_right hx, cut]
    rcases le_total x 1 with hx' | hx'
    · rw [clip_eq ⟨hx, hx'⟩, clip_eq ⟨by linarith, hx'⟩]
    · rw [clip_hi (by norm_num) hx', clip_hi (by norm_num) hx']

private theorem dtrig_neg : dtrig (-1) = 0 := by
  unfold dtrig
  rw [show Real.pi * (-1)/2 = -(Real.pi/2) by ring, Real.cos_neg, Real.cos_pi_div_two]
  ring

private theorem dtrig_zero : dtrig 0 = 0 := by simp [dtrig]
private theorem dtrig_one : dtrig 1 = 0 := by simp [dtrig]

private theorem g_deriv (x : ℝ) :
    HasDerivAt g (dtrig (clip (-1) 1 x)) x := by
  rw [show g = fun y => trig (clip (-1) 1 y) from funext g_eq]
  exact clip_deriv (by norm_num) trig_deriv dtrig_neg dtrig_one x

private theorem cut_deriv (x : ℝ) :
    HasDerivAt cut (dtrig (clip 0 1 x)) x :=
  clip_deriv (by norm_num) trig_deriv dtrig_zero dtrig_one x

private theorem cut_neg {x : ℝ} (hx : x ≤ 0) : cut x = 1 := by
  rw [cut, clip_lo (by norm_num) hx]
  simp [trig]

private theorem h_eq (y : ℝ) :
    h y = Real.cosh y * (cut (2*y-1) * cut (-2*y-1)) := by
  unfold h
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy, cut_eq (2*y-1), cut_neg (by linarith), mul_one]
  · rw [abs_of_nonpos hy, cut_eq (-2*y-1), cut_neg (by linarith), one_mul]
    ring_nf

private def Dreg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ (∀ x, DifferentiableAt ℝ f x) ∧
    (∀ x, ‖f x‖ ≤ K) ∧ (∀ x, ‖deriv f x‖ ≤ K) ∧
    ∀ x y, ‖deriv f x - deriv f y‖ ≤ K * |x-y|

private theorem Dreg.lip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {K : ℝ}
    (hf : ∀ x, DifferentiableAt ℝ f x) (hK : ∀ x, ‖deriv f x‖ ≤ K) (x y : ℝ) :
    ‖f x - f y‖ ≤ K * |x-y| := by
  simpa only [Real.norm_eq_abs] using
    (Convex.norm_image_sub_le_of_norm_deriv_le (s := (univ : Set ℝ))
      (fun z _ => hf z) (fun z _ => hK z) (convex_univ : Convex ℝ (univ : Set ℝ))
      (mem_univ y) (mem_univ x))

private theorem Dreg.affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Dreg f) (s a : ℝ) :
    Dreg (fun t => f (a+s*t)) := by
  rcases hf with ⟨K,hK,hd,hb,hb',hl⟩
  have hder (x : ℝ) :
      HasDerivAt (fun t => f (a+s*t)) (s • deriv f (a+s*x)) x := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      (hd (a+s*x)).hasDerivAt.scomp x (((hasDerivAt_id x).const_mul s).const_add a)
  have h₁ := mul_nonneg hK (abs_nonneg s)
  have h₂ := mul_nonneg hK (sq_nonneg (|s|))
  refine ⟨K*(1+|s|)^2, by positivity, fun x => (hder x).differentiableAt,
    ?_, ?_, ?_⟩
  · intro x
    exact (hb _).trans (by nlinarith)
  · intro x
    rw [(hder x).deriv, norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ |s| *K := mul_le_mul_of_nonneg_left (hb' _) (abs_nonneg _)
      _ ≤ _ := by nlinarith
  · intro x y
    rw [(hder x).deriv, (hder y).deriv, ← smul_sub, norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ |s| *(K* |(a+s*x)-(a+s*y)|) :=
        mul_le_mul_of_nonneg_left (hl _ _) (abs_nonneg _)
      _ = (K* |s| ^2)* |x-y| := by
        rw [show a+s*x-(a+s*y) = s*(x-y) by ring, abs_mul]
        ring
      _ ≤ _ := by
        gcongr
        nlinarith [abs_nonneg s, mul_nonneg hK (abs_nonneg s)]

private theorem Dreg.mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {f g₀ : ℝ → A} (hf : Dreg f) (hg : Dreg g₀) :
    Dreg (fun t => f t * g₀ t) := by
  rcases hf with ⟨K,hK,hdf,hf₀,hf₁,hf₂⟩
  rcases hg with ⟨J,hJ,hdg,hg₀,hg₁,hg₂⟩
  have hder (x : ℝ) :
      HasDerivAt (fun t => f t * g₀ t) (deriv f x * g₀ x + f x * deriv g₀ x) x :=
    (hdf x).hasDerivAt.mul (hdg x).hasDerivAt
  refine ⟨4*K*J, by positivity, fun x => (hder x).differentiableAt, ?_, ?_, ?_⟩
  · intro x
    exact ((norm_mul_le _ _).trans (mul_le_mul (hf₀ x) (hg₀ x) (norm_nonneg _) hK)).trans
      (by nlinarith [mul_nonneg hK hJ])
  · intro x
    rw [(hder x).deriv]
    have hfirst := (norm_mul_le (deriv f x) (g₀ x)).trans
      (mul_le_mul (hf₁ x) (hg₀ x) (norm_nonneg _) hK)
    have hsecond := (norm_mul_le (f x) (deriv g₀ x)).trans
      (mul_le_mul (hf₀ x) (hg₁ x) (norm_nonneg _) hK)
    exact (norm_add_le _ _).trans (by nlinarith)
  · intro x y
    rw [(hder x).deriv, (hder y).deriv]
    have h₁ : ‖deriv f x * g₀ x - deriv f y * g₀ y‖ ≤ 2*K*J* |x-y| := by
      rw [show deriv f x * g₀ x - deriv f y * g₀ y =
        (deriv f x - deriv f y)*g₀ x + deriv f y*(g₀ x-g₀ y) by noncomm_ring]
      have hA := (norm_mul_le (deriv f x - deriv f y) (g₀ x)).trans
        (mul_le_mul (hf₂ x y) (hg₀ x) (norm_nonneg _) (by positivity))
      have hB := (norm_mul_le (deriv f y) (g₀ x-g₀ y)).trans
        (mul_le_mul (hf₁ y) (Dreg.lip hdg hg₁ x y) (norm_nonneg _) hK)
      exact (norm_add_le _ _).trans (by linarith)
    have h₂ : ‖f x * deriv g₀ x - f y * deriv g₀ y‖ ≤ 2*K*J* |x-y| := by
      rw [show f x * deriv g₀ x - f y * deriv g₀ y =
        (f x-f y)*deriv g₀ x + f y*(deriv g₀ x-deriv g₀ y) by noncomm_ring]
      have hA := (norm_mul_le (f x-f y) (deriv g₀ x)).trans
        (mul_le_mul (Dreg.lip hdf hf₁ x y) (hg₁ x) (norm_nonneg _) (by positivity))
      have hB := (norm_mul_le (f y) (deriv g₀ x-deriv g₀ y)).trans
        (mul_le_mul (hf₀ y) (hg₂ x y) (norm_nonneg _) hK)
      exact (norm_add_le _ _).trans (by linarith)
    rw [show deriv f x * g₀ x + f x * deriv g₀ x -
      (deriv f y * g₀ y + f y * deriv g₀ y) =
      (deriv f x * g₀ x - deriv f y * g₀ y) +
        (f x * deriv g₀ x - f y * deriv g₀ y) by noncomm_ring]
    exact (norm_add_le _ _).trans (by linarith)


private theorem dtrig_eq (x : ℝ) : dtrig x = -(Real.pi/2)*Real.sin (Real.pi*x) := by
  rw [show Real.pi*x = 2*(Real.pi*x/2) by ring, Real.sin_two_mul]
  unfold dtrig
  ring

private theorem Dreg.trigClip {lo hi : ℝ} (hlt : lo < hi)
    (hlo : dtrig lo = 0) (hhi : dtrig hi = 0) :
    Dreg (fun x => trig (clip lo hi x)) := by
  have hd := clip_deriv hlt trig_deriv hlo hhi
  refine ⟨16, by norm_num, fun x => (hd x).differentiableAt, ?_, ?_, ?_⟩
  · intro x
    change ‖Real.cos (Real.pi*clip lo hi x/2)^2‖ ≤ 16
    rw [Real.norm_eq_abs, abs_pow]
    have hc := Real.abs_cos_le_one (Real.pi*clip lo hi x/2)
    nlinarith [abs_nonneg (Real.cos (Real.pi*clip lo hi x/2))]
  · intro x
    rw [(hd x).deriv, dtrig_eq, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ Real.pi/2)]
    have hs := Real.abs_sin_le_one (Real.pi*clip lo hi x)
    nlinarith [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ Real.pi/2), Real.pi_lt_four]
  · intro x y
    rw [(hd x).deriv, (hd y).deriv, dtrig_eq, dtrig_eq, ← mul_sub, Real.norm_eq_abs,
      abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ Real.pi/2)]
    have hc : |clip lo hi x - clip lo hi y| ≤ |x-y| := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using (clip_lip lo hi).dist_le_mul x y
    calc
      _ ≤ (Real.pi/2)* |Real.pi*clip lo hi x - Real.pi*clip lo hi y| :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) (by positivity)
      _ = (Real.pi^2/2)* |clip lo hi x-clip lo hi y| := by
        rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos]
        ring
      _ ≤ 16* |x-y| := by
        exact mul_le_mul (by nlinarith [Real.pi_lt_four, Real.pi_pos]) hc (abs_nonneg _) (by norm_num)

private theorem Dreg.ofG : Dreg g := by
  rw [show g = fun y => trig (clip (-1) 1 y) from funext g_eq]
  exact Dreg.trigClip (by norm_num) dtrig_neg dtrig_one

private theorem Dreg.ofCut : Dreg cut := Dreg.trigClip (by norm_num) dtrig_zero dtrig_one

private theorem Dreg.smoothCompact {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hs : HasCompactSupport f) : Dreg f := by
  have hd : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hdd : ContDiff ℝ 0 (deriv (deriv f)) := hd.deriv'
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hf.continuous
  obtain ⟨D, hD⟩ := hs.deriv.exists_bound_of_continuous hd.continuous
  obtain ⟨E, hE⟩ := hs.deriv.deriv.exists_bound_of_continuous hdd.continuous
  have hC₀ := (norm_nonneg (f 0)).trans (hC 0)
  have hD₀ := (norm_nonneg (deriv f 0)).trans (hD 0)
  have hE₀ := (norm_nonneg (deriv (deriv f) 0)).trans (hE 0)
  have hdiff := hf.differentiable (by norm_num)
  have hdiff' := hd.differentiable (by norm_num)
  refine ⟨C+D+E, by positivity, hdiff, fun x => (hC x).trans (by linarith),
    fun x => (hD x).trans (by linarith), fun x y => ?_⟩
  exact (Dreg.lip hdiff' hE x y).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))

private theorem h_zero {y : ℝ} (hy : 1 < |y|) : h y = 0 := by
  have hp : 1 < max 0 (2* |y|-1) := by
    linarith [le_max_right 0 (2* |y|-1)]
  have hn : ¬ |max 0 (2* |y|-1)| ≤ 1 := by
    rw [abs_of_nonneg (le_max_left _ _)]
    linarith
  simp only [h, g, ite_eq_right hn, mul_zero]

private theorem Dreg.ofH : Dreg h := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let f : ℝ → ℝ := fun y => Real.cosh y * b y
  have hf : Dreg f :=
    Dreg.smoothCompact (Real.contDiff_cosh.mul b.contDiff) b.hasCompactSupport.mul_left
  have hcut := (Dreg.ofCut.affine 2 (-1)).mul (Dreg.ofCut.affine (-2) (-1))
  have hr : h = fun y => f y * (cut (-1+2*y)*cut (-1+(-2)*y)) := by
    funext y
    rw [show -1+2*y = 2*y-1 by ring, show -1+(-2)*y = -2*y-1 by ring]
    by_cases hy : |y| ≤ 1
    · have hb : b y = 1 := b.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq, b] using hy)
      simp only [f, hb, mul_one, h_eq]
    · rw [h_eq]
      have hh := h_zero (lt_of_not_ge hy)
      rw [h_eq] at hh
      unfold f
      calc
        _ = 0 := hh
        _ = _ := by
          rw [show Real.cosh y * b y * (cut (2*y-1)*cut (-2*y-1)) =
            (Real.cosh y * (cut (2*y-1)*cut (-2*y-1)))*b y by ring, hh, zero_mul]
  rw [hr]
  exact hf.mul hcut

private theorem Dreg.ofReal {f : ℝ → ℝ} (hf : Dreg f) :
    Dreg (fun x => (f x : ℂ)) := by
  rcases hf with ⟨K,hK,hd,hb,hb',hl⟩
  have hder (x : ℝ) :
      HasDerivAt (fun t => (f t : ℂ)) ((deriv f x : ℝ) : ℂ) x :=
    (hd x).hasDerivAt.ofReal_comp
  refine ⟨K,hK,fun x => (hder x).differentiableAt, ?_, ?_, ?_⟩
  · intro x
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hb x
  · intro x
    rw [(hder x).deriv, Complex.norm_real]
    exact hb' x
  · intro x y
    rw [(hder x).deriv, (hder y).deriv, ← Complex.ofReal_sub, Complex.norm_real]
    exact hl x y

private theorem Dreg.phase : Dreg (fun x : ℝ => Complex.exp (Complex.I*(x:ℂ))) := by
  let E := fun x : ℝ => Complex.exp (Complex.I*(x:ℂ))
  have hd (x : ℝ) : HasDerivAt E (E x * Complex.I) x := by
    simpa [E] using (((hasDerivAt_id x).ofReal_comp.const_mul Complex.I).cexp)
  have hb (x : ℝ) : ‖E x‖ = 1 := Complex.norm_exp_I_mul_ofReal x
  have hb' (x : ℝ) : ‖deriv E x‖ ≤ 1 := by
    rw [(hd x).deriv, norm_mul, hb, Complex.norm_I, one_mul]
  refine ⟨1,zero_le_one,fun x => (hd x).differentiableAt,fun x => (hb x).le,hb',fun x y => ?_⟩
  rw [(hd x).deriv, (hd y).deriv, ← sub_mul, norm_mul, Complex.norm_I, mul_one]
  exact Dreg.lip (fun x => (hd x).differentiableAt) hb' x y


private theorem central_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ x, DifferentiableAt ℝ f x)
    (hl : ∀ x y, ‖deriv f x - deriv f y‖ ≤ K * |x-y|) (x d : ℝ) :
    ‖f (x+d) + f (x-d) - (2:ℝ) • f x‖ ≤ 2*K* |d| ^2 := by
  let F : ℝ → E := fun t => f (x+d*t) + f (x+(-d)*t)
  have hder (t : ℝ) :
      HasDerivAt F (d • (deriv f (x+d*t) - deriv f (x+(-d)*t))) t := by
    have hp := (hd (x+d*t)).hasDerivAt.scomp t (((hasDerivAt_id t).const_mul d).const_add x)
    have hm := (hd (x+(-d)*t)).hasDerivAt.scomp t
      (((hasDerivAt_id t).const_mul (-d)).const_add x)
    rw [smul_sub, sub_eq_add_neg]
    simpa only [F, Function.comp_def, id_eq, mul_one, neg_smul, Pi.add_def] using hp.add hm
  have hf := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hder t).hasDerivWithinAt)
    (C := 2*K* |d| ^2) (by
      intro t ht
      rw [norm_smul, Real.norm_eq_abs]
      have ht₀ := ht.1
      have ht₁ := ht.2
      calc
        _ ≤ |d| *(K* |(x+d*t)-(x+(-d)*t)|) :=
          mul_le_mul_of_nonneg_left (hl _ _) (abs_nonneg _)
        _ = (2*K* |d| ^2)*t := by
          rw [show x+d*t-(x+(-d)*t) = 2*d*t by ring, abs_mul, abs_mul, abs_of_nonneg ht₀,
            abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
          ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) ht₁.le)
  simpa [F, sub_eq_add_neg, two_smul] using hf

private theorem product_central {f f' : ℝ → ℂ} (hf : Dreg f) (hg : Dreg f') :
    ∃ C : ℝ, 0 < C ∧ ∀ z u : ℂ,
    ‖f (z+u).re*f' (z+u).im + f (z-u).re*f' (z-u).im -
      2*(f z.re*f' z.im)‖ ≤ C*‖u‖^2 := by
  rcases hf with ⟨K,hK,hdf,hf₀,hf₁,hf₂⟩
  rcases hg with ⟨J,hJ,hdg,hg₀,hg₁,hg₂⟩
  refine ⟨1+6*K*J, by positivity, ?_⟩
  intro z u
  let x := z.re
  let y := z.im
  let d := u.re
  let e := u.im
  change ‖f (x+d)*f' (y+e) + f (x-d)*f' (y-e) -
      2*(f x*f' y)‖ ≤ _
  let A := (f (x+d)+f (x-d)-2*f x)*f' y
  let B := f x*(f' (y+e)+f' (y-e)-2*f' y)
  let D := (f (x+d)-f x)*(f' (y+e)-f' y)
  let E := (f (x-d)-f x)*(f' (y-e)-f' y)
  rw [show f (x+d)*f' (y+e) + f (x-d)*f' (y-e) - 2*(f x*f' y) =
      A+B+D+E by dsimp [A,B,D,E]; ring]
  have hd : |d| ≤ ‖u‖ := Complex.abs_re_le_norm _
  have he : |e| ≤ ‖u‖ := Complex.abs_im_le_norm _
  have hA : ‖A‖ ≤ 2*K*J*‖u‖^2 := by
    have h₀ : ‖f (x+d)+f (x-d)-2*f x‖ ≤ 2*K* |d| ^2 := by
      simpa [two_smul, two_mul] using central_bound hK hdf hf₂ x d
    dsimp only [A]
    rw [norm_mul]
    calc
      _ ≤ (2*K* |d| ^2)*J := mul_le_mul h₀ (hg₀ _) (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [show 2*K*J*‖u‖^2 = (2*K*‖u‖^2)*J by ring]
        gcongr
  have hB : ‖B‖ ≤ 2*K*J*‖u‖^2 := by
    have h₀ : ‖f' (y+e)+f' (y-e)-2*f' y‖ ≤ 2*J* |e| ^2 := by
      simpa [two_smul, two_mul] using central_bound hJ hdg hg₂ y e
    dsimp only [B]
    rw [norm_mul]
    calc
      _ ≤ K*(2*J* |e| ^2) := mul_le_mul (hf₀ _) h₀ (norm_nonneg _) hK
      _ ≤ _ := by
        rw [show 2*K*J*‖u‖^2 = K*(2*J*‖u‖^2) by ring]
        gcongr
  have hD : ‖D‖ ≤ K*J*‖u‖^2 := by
    dsimp only [D]
    rw [norm_mul]
    have h₁ : ‖f (x+d)-f x‖ ≤ K*‖u‖ := by
      have hh := Dreg.lip hdf hf₁ (x+d) x
      rw [add_sub_cancel_left] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left hd hK)
    have h₂ : ‖f' (y+e)-f' y‖ ≤ J*‖u‖ := by
      have hh := Dreg.lip hdg hg₁ (y+e) y
      rw [add_sub_cancel_left] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left he hJ)
    calc
      _ ≤ (K*‖u‖)*(J*‖u‖) := mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hE : ‖E‖ ≤ K*J*‖u‖^2 := by
    dsimp only [E]
    rw [norm_mul]
    have h₁ : ‖f (x-d)-f x‖ ≤ K*‖u‖ := by
      have hh := Dreg.lip hdf hf₁ (x-d) x
      rw [show x-d-x = -d by ring, abs_neg] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left hd hK)
    have h₂ : ‖f' (y-e)-f' y‖ ≤ J*‖u‖ := by
      have hh := Dreg.lip hdg hg₁ (y-e) y
      rw [show y-e-y = -e by ring, abs_neg] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left he hJ)
    calc
      _ ≤ (K*‖u‖)*(J*‖u‖) := mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ‖A‖+‖B‖+‖D‖+‖E‖ := by
      exact (norm_add_le _ _).trans (by
        linarith [norm_add_le A B, norm_add_le (A+B) D])
    _ ≤ _ := by nlinarith [sq_nonneg ‖u‖]

theorem weight (a c L : ℝ) (ha : 0 < a) (hL : 0 < L) :
    Continuous (w a c L) ∧
    (∀ z : ℂ, a < |z.re-c| ∨ 1/L < |z.im| → w a c L z = 0) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ z u : ℂ, ‖u‖ ≤ 1 →
      ‖w a c L (z+u)+w a c L (z-u)-2*w a c L z‖ ≤ C * ‖u‖^2 := by
  let f : ℝ → ℂ := fun x => ((g ((x-c)/a) : ℝ) : ℂ) * Complex.exp (Complex.I*((L*x:ℝ):ℂ))
  let f' : ℝ → ℂ := fun y => (h (L*y):ℂ)
  have hf : Dreg f := by
    have hg := (Dreg.ofG.affine a⁻¹ (-c/a)).ofReal
    have hp := Dreg.phase.affine L 0
    have he (x : ℝ) : -c/a+a⁻¹*x = (x-c)/a := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
    simpa only [f,he,zero_add] using hg.mul hp
  have hg : Dreg f' := by
    simpa only [f',zero_add] using (Dreg.ofH.affine L 0).ofReal
  have hw (z : ℂ) : w a c L z = f z.re*f' z.im := by
    simp only [w,f,f',Complex.ofReal_mul]
    ring
  refine ⟨?_, ?_, ?_⟩
  · have hf' : Continuous f := by
      obtain ⟨_,_,hd,_⟩ := hf
      exact continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
    have hg' : Continuous f' := by
      obtain ⟨_,_,hd,_⟩ := hg
      exact continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
    rw [show w a c L = fun z => f z.re*f' z.im from funext hw]
    exact (hf'.comp Complex.continuous_re).mul (hg'.comp Complex.continuous_im)
  · intro z hz
    rcases hz with hz | hz
    · have hh : ¬ |(z.re-c)/a| ≤ 1 := by
        rw [abs_div, abs_of_pos ha, div_le_iff₀ ha, one_mul]
        exact not_le.mpr hz
      simp [w,g,hh]
    · have hh : 1 < |L*z.im| := by
        rw [abs_mul, abs_of_pos hL]
        have hh := (div_lt_iff₀ hL).mp hz
        simpa [mul_comm] using hh
      simp [w,h_zero hh]
  · obtain ⟨C,hC,H⟩ := product_central hf hg
    exact ⟨C,hC,fun z u _ => by simpa only [hw] using H z u⟩

end Mesh12
