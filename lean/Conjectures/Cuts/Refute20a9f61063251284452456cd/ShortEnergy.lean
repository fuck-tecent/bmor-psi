import Conjectures.Cuts.Refute20a9f61063251284452456cd.SmoothMean
import Conjectures.Cuts.Refute20a9f61063251284452456cd.OscShort
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.LogGamma

/-! Projection onto a short Dirichlet polynomial and its Hardy reflection. -/
noncomputable section
namespace Shift20
open MeasureTheory Filter Set Shift18
open Complex (I)

private def W (G : ℂ → ℂ) (t : ℝ) := Complex.exp (2*I*SM23.th G t)

private theorem W_cont {G : ℂ → ℂ} (hG : SM23.IsLogGamma G) : Continuous (W G) := by
  have hc : Continuous (fun t : ℝ => SM23.th G t) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (theta_hasDeriv G hG t (by simp)).continuousAt.comp Complex.continuous_ofReal.continuousAt
  unfold W
  exact (continuous_const.mul hc).cexp

private theorem W_norm {G : ℂ → ℂ} (hG : SM23.IsLogGamma G) (t : ℝ) :
    ‖W G t‖ = 1 := by
  simp [W,Complex.norm_exp,SM23.th_ofReal_im G hG]

private theorem reflect_small {G : ℂ → ℂ} (hG : SM23.IsLogGamma G)
    (α : ℝ) (ha : 0 < α) :
    ∀ᶠ K : ℕ in atTop, ∀ t : ℝ, -627/100*K ≤ t → t ≤ -613/100*K →
      ‖star (F K t) - W G t * F K t‖ ≤ α := by
  obtain ⟨B,hB,h⟩ := zeta_approx_neg 6 (627/100) (by norm_num) (by norm_num)
    (by linarith [Real.pi_gt_d2])
  have ht := (tendsto_rpow_neg_atTop (show (0:ℝ)<3/8 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (1:ℕ), ht.eventually (gt_mem_nhds (show 0 < α/(2*B) by positivity))]
    with K hk hp
  change (K:ℝ)^(-(3/8:ℝ)) < α/(2*B) at hp
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hk
  intro t ht₁ ht₂
  have hh := h K (t:ℂ) hk (by simp;linarith) (by simp;linarith) (by simp;linarith) (by simp)
  have hr : star (Z t) = W G t * Z t := by
    have hz := zeta_reflect_neg hG (z:=(t:ℂ)) (by simp; linarith) (by simp)
    simpa [W] using hz
  calc
    _ = ‖star (F K t - Z t) - W G t * (F K t - Z t)‖ := by
      rw [star_sub,hr]
      congr 1
      ring
    _ ≤ _ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_star,norm_mul,W_norm hG,one_mul]
      rw [neg_div] at hh
      linarith only [hh,(lt_div_iff₀ (by positivity : 0 < 2*B)).mp hp]

private def loss (f e z : ℂ) : ℝ := 2*‖star f - (star e + z*e)‖^2

private theorem projection (f e z : ℂ) (hz : ‖z‖ = 1) :
    ‖f‖^2 ≤ 8 * ‖e‖^2 + loss f e z := by
  have h₁ := norm_add_le (star e) (z*e)
  have h₂ := norm_le_norm_sub_add (star f) (star e+z*e)
  rw [norm_star,norm_mul,hz,one_mul] at h₁
  rw [norm_star] at h₂
  have h₃ : ‖f‖ ≤ ‖star f - (star e + z*e)‖ + 2*‖e‖ := by linarith
  unfold loss
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h₃ 2,sq_nonneg (‖star f - (star e + z*e)‖ - 2*‖e‖)]

private theorem loss_bound (f e z : ℂ) (hz : ‖z‖ = 1)
    {α : ℝ} (ha : 0 < α) (h : ‖star f - z * f‖ ≤ α) :
    loss f e z ≤ (4+4*α)*‖f-e‖^2 + (4*α-2)*‖f‖^2 + 2*α + 4*(z * e^2).re := by
  have he :
      loss f e z = 4*‖f-e‖^2 - 2*‖f‖^2 + 4*(z*e^2).re + 4*((star f-z*f)*e).re := by
    have hz' : z.re^2+z.im^2=1 := by
      have hzz := Complex.normSq_eq_norm_sq z
      rw [hz] at hzz
      simp only [Complex.normSq_apply] at hzz
      nlinarith
    simp only [loss,←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp only [Complex.star_def,
      pow_two,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.conj_re,
      Complex.conj_im,Complex.mul_re,Complex.mul_im]
    linarith only [congrArg (fun x => x*(e.re^2+e.im^2)) hz']
  have herr := (Complex.re_le_norm ((star f-z*f)*e)).trans (show ‖(star f-z*f)*e‖ ≤ α*‖e‖ by
    rw [norm_mul]
    gcongr)
  have he' : ‖e‖^2 ≤ 2*‖f-e‖^2 + 2*‖f‖^2 := by
    have h' := norm_le_norm_sub_add e f
    rw [norm_sub_rev] at h'
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h' 2, sq_nonneg (‖f-e‖-‖f‖)]
  linarith only [he,herr,mul_le_mul_of_nonneg_left he' ha.le,mul_nonneg ha.le (sq_nonneg (‖e‖-1))]

private def cut (D : ℕ) (n : ℕ) : ℂ := if n ≤ D then 0 else 1

private theorem cut_eq (K D : ℕ) (h : D ≤ K) (t : ℝ) :
    poly K (cut D) t = F K t - F D t := by
  let f := fun n : ℕ => (n:ℂ)^(-(1:ℂ)/2-I*(t:ℂ))
  have hS : (Finset.Icc 1 K).filter (fun n => n ≤ D) = Finset.Icc 1 D := by
    ext
    simp
    omega
  change _ = (∑ n ∈ Finset.Icc 1 K, f n) - ∑ n ∈ Finset.Icc 1 D, f n
  rw [←hS,Finset.sum_filter,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cut,f]
  split <;> simp

private theorem cut_norm (K D : ℕ) (h : D ≤ K) :
    (∑ n ∈ Finset.Icc 1 K, ‖cut D n‖^2/(n:ℝ)) = (harmonic K:ℝ) - (harmonic D:ℝ) := by
  have hS : (Finset.Icc 1 K).filter (fun n => n ≤ D) = Finset.Icc 1 D := by
    ext
    simp
    omega
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
  conv_rhs => rhs; rw [←hS,Finset.sum_filter]
  rw [←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cut]
  split <;> simp [one_div]

private def avg (c l : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in Icc (-l) l, ∫ y in Icc (-l) l, f (c+x+y)

private theorem avg_cont {f : ℝ → ℝ} (hf : Continuous f) (c l : ℝ) :
    Continuous (fun x => ∫ y in Icc (-l) l, f (c+x+y)) := by
  apply continuous_parametric_integral_of_continuous _ isCompact_Icc
  unfold Function.uncurry
  exact hf.comp ((continuous_const.add continuous_fst).add continuous_snd)

private theorem avg_add (c l : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg c l (fun t => f t + g t) = avg c l f + avg c l g := by
  have H (x : ℝ) :
      (∫ y in Icc (-l) l, (f (c+x+y) + g (c+x+y))) =
        (∫ y in Icc (-l) l, f (c+x+y)) + (∫ y in Icc (-l) l, g (c+x+y)) :=
    integral_add (hf.comp (continuous_const.add continuous_id)).integrableOn_Icc
      (hg.comp (continuous_const.add continuous_id)).integrableOn_Icc
  unfold avg
  simp only [H]
  exact integral_add (avg_cont hf c l).integrableOn_Icc (avg_cont hg c l).integrableOn_Icc

private theorem avg_mul (c l b : ℝ) (f : ℝ → ℝ) :
    avg c l (fun t => b * f t) = b * avg c l f := by
  simp only [avg,integral_const_mul]

private theorem avg_const (c l b : ℝ) (hl : 0 < l) :
    avg c l (fun _ => b) = (2*l)^2*b := by
  simp only [avg,setIntegral_const,Real.volume_real_Icc,max_eq_left (by linarith : 0 ≤ l - -l),
    smul_eq_mul]
  ring

private theorem avg_le (c l : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Icc (-l) l, ∀ y ∈ Icc (-l) l, f (c+x+y) ≤ g (c+x+y)) :
    avg c l f ≤ avg c l g := by
  refine setIntegral_mono_on (avg_cont hf c l).integrableOn_Icc
    (avg_cont hg c l).integrableOn_Icc measurableSet_Icc ?_
  intro x hx
  exact setIntegral_mono_on (hf.comp (continuous_const.add continuous_id)).integrableOn_Icc
    (hg.comp (continuous_const.add continuous_id)).integrableOn_Icc measurableSet_Icc (h x hx)

private def sqF (K : ℕ) (t : ℝ) : ℝ := ‖F K t‖^2
private def sqDiff (K D : ℕ) (t : ℝ) : ℝ := ‖F K t - F D t‖^2
private def osSq (G : ℂ → ℂ) (D : ℕ) (t : ℝ) : ℝ := (W G t * F D t ^2).re
private def lossF (G : ℂ → ℂ) (K D : ℕ) (t : ℝ) : ℝ := loss (F K t) (F D t) (W G t)

private theorem F_cont' (D : ℕ) : Continuous (fun t : ℝ => F D t) :=
  (F_cont D).comp Complex.continuous_ofReal

private theorem lossF_cont {G : ℂ → ℂ} (hG : SM23.IsLogGamma G) (K D : ℕ) :
    Continuous (lossF G K D) :=
  continuous_const.mul (((F_cont' K).star.sub ((F_cont' D).star.add
    ((W_cont hG).mul (F_cont' D)))).norm.pow 2)

private theorem sqF_mean (K : ℕ) (c l : ℝ) (hl : 0 < l) :
    (2*l)^2*(harmonic K : ℝ)-100*(K:ℝ)^2 ≤ avg c l (sqF K) := by
  have h := (abs_le.mp (smooth_mean K (fun _ => 1) 1 c l hl (by simp))).1
  have he (t : ℝ) : poly K (fun _ => 1) t = F K t := by simp only [poly,F,one_mul]
  simp only [he,norm_one,one_pow,one_div,mul_one] at h
  simp only [avg,sqF,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
  linarith only [h]

private theorem sqDiff_mean (K D : ℕ) (h : D ≤ K) (c l : ℝ) (hl : 0 < l) :
    avg c l (sqDiff K D) ≤ (2*l)^2*((harmonic K : ℝ) - harmonic D) + 100*(K:ℝ)^2 := by
  have hd : ∀ n ∈ Finset.Icc 1 K, ‖cut D n‖ ≤ 1 := by
    intro n _
    unfold cut
    split <;> simp
  have hb := (abs_le.mp (smooth_mean K (cut D) 1 c l hl hd)).2
  simp only [cut_eq K D h,cut_norm K D h,one_pow,mul_one] at hb
  unfold avg sqDiff
  linarith only [hb]

private theorem osSq_cont {G : ℂ → ℂ} (hG : SM23.IsLogGamma G) (D : ℕ) :
    Continuous (osSq G D) :=
  Complex.continuous_re.comp ((W_cont hG).mul ((F_cont' D).pow 2))

private theorem osSq_mean {K D : ℕ} {G : ℂ → ℂ} (hG : SM23.IsLogGamma G)
    {c l : ℝ} (hl : 0 < l) (h₁ : -627/100*K ≤ c-2*l) (h₂ : c+2*l ≤ -613/100*K)
    (h : ∀ u v : ℝ, -627/100*K ≤ u → u ≤ v → v ≤ -613/100*K →
        ‖∫ t in Icc u v, W G t * F D t ^2‖ ≤ (K:ℝ)) :
    avg c l (osSq G D) ≤ 2*l*K := by
  have h₃ (x : ℝ) (hx : x ∈ Icc (-l) l) :
      (∫ y in Icc (-l) l, osSq G D (c+x+y)) ≤ (K:ℝ) := by
    have ha : c+x+ -l ≤ c+x+l := by linarith
    rw [integral_Icc_eq_integral_Ioc, ←intervalIntegral.integral_of_le (by linarith : -l ≤ l),
      intervalIntegral.integral_comp_add_left (osSq G D) (c+x),intervalIntegral.integral_of_le ha,
      ←integral_Icc_eq_integral_Ioc]
    have hi : IntegrableOn (fun t : ℝ => W G t * F D t ^2) (Icc (c+x+ -l) (c+x+l)) :=
      ((W_cont hG).mul ((F_cont' D).pow 2)).integrableOn_Icc
    have he : (∫ t in Icc (c+x+ -l) (c+x+l), osSq G D t) =
        (∫ t in Icc (c+x+ -l) (c+x+l), W G t * F D t ^2).re := integral_re hi
    rw [he]
    exact (Complex.re_le_norm _).trans (h _ _ (by linarith [hx.1]) ha (by linarith [hx.2]))
  refine (setIntegral_mono_on (avg_cont (osSq_cont hG D) c l).integrableOn_Icc
    (integrableOn_const (measure_Icc_lt_top.ne)) measurableSet_Icc h₃).trans ?_
  rw [setIntegral_const,Real.volume_real_Icc,max_eq_left (by linarith), smul_eq_mul]
  exact le_of_eq (by ring)

private theorem lossF_mean {G : ℂ → ℂ} (hG : SM23.IsLogGamma G)
    {α : ℝ} (ha : 0 < α) (ha' : α < 1/10) (K D : ℕ) (hD : D ≤ K)
    {c l : ℝ} (hl : 0 < l)
    (hs : ∀ t : ℝ, c-2*l ≤ t → t ≤ c+2*l → ‖star (F K t) - W G t * F K t‖ ≤ α)
    (ho : avg c l (osSq G D) ≤ 2*l*K) :
    avg c l (lossF G K D) ≤
      (2*l)^2*((2+8*α)*(harmonic K:ℝ) - (4+4*α)*(harmonic D:ℝ) + 2*α)
        + 600*(K:ℝ)^2 + 8*l*K := by
  have hf : Continuous (sqF K) := (F_cont' K).norm.pow 2
  have hg : Continuous (sqDiff K D) := ((F_cont' K).sub (F_cont' D)).norm.pow 2
  have hh := osSq_cont hG D
  have h₁ : Continuous (fun t => (4+4*α)*sqDiff K D t) := continuous_const.mul hg
  have h₂ : Continuous (fun t => (4*α-2)*sqF K t) := continuous_const.mul hf
  have h₃ : Continuous (fun _ : ℝ => 2*α) := continuous_const
  have h₄ : Continuous (fun t => 4*osSq G D t) := continuous_const.mul hh
  refine (avg_le c l (lossF_cont hG K D) (((h₁.add h₂).add h₃).add h₄) ?_).trans ?_
  · intro x hx y hy
    exact loss_bound _ _ _ (W_norm hG _) ha (hs (c+x+y) (by linarith [hx.1,hy.1])
      (by linarith [hx.2,hy.2]))
  · change avg c l (fun t => (4+4*α)*sqDiff K D t + (4*α-2)*sqF K t + 2*α +
      4*osSq G D t) ≤ _
    have h₅ : Continuous (fun t => (4+4*α)*sqDiff K D t + (4*α-2)*sqF K t) := h₁.add h₂
    have h₆ : Continuous (fun t => (4+4*α)*sqDiff K D t + (4*α-2)*sqF K t + 2*α) :=
      h₅.add h₃
    rw [avg_add c l h₆ h₄,avg_add c l h₅ h₃,
      avg_add c l h₁ h₂,avg_mul,avg_mul,avg_const _ _ _ hl,avg_mul]
    have H₁ := mul_le_mul_of_nonneg_left (sqDiff_mean K D hD c l hl)
      (by linarith : 0 ≤ 4+4*α)
    have H₂ := mul_le_mul_of_nonpos_left (sqF_mean K c l hl)
      (by linarith : 4*α-2 ≤ 0)
    linarith only [H₁,H₂,ho]

private theorem harmonic_margin {K : ℕ} {α : ℝ} (ha : 0 < α) (ha' : α < 1/10)
    (hk : 0 < (K:ℝ)) (hl : 1 ≤ α*Real.log K) :
    (2+8*α)*(harmonic K:ℝ) - (4+4*α)*(harmonic ⌊(K:ℝ)^(1/2-α)⌋₊:ℝ) + 2*α ≤
      14 * (α * Real.log K) := by
  have hD := log_le_harmonic_floor ((K:ℝ)^(1/2-α)) (by positivity)
  rw [Real.log_rpow hk] at hD
  have h₁ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log K)
    (by linarith : 0 ≤ 2+8*α)
  have h₂ := mul_le_mul_of_nonneg_left hD (by linarith : 0 ≤ 4+4*α)
  have h₃ := mul_le_mul_of_nonneg_right (show 4*α ≤ 1 by linarith)
    (by linarith : 0 ≤ α*Real.log K)
  linarith only [h₁,h₂,h₃,hl,ha']

/-- Approximate the original field by the short field and its Hardy reflection.
The lost mass is proportional to the shortening exponent. -/
theorem short_energy : ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 0 < α → α < 1/10 →
    ∀ᶠ K : ℕ in atTop, ∃ V : ℝ → ℝ, Continuous V ∧ (∀ t, 0 ≤ V t) ∧
    (∀ t ∈ box K, ‖Shift18.F K t‖^2 ≤
      8 * ‖Shift18.F ⌊(K:ℝ)^(1/2-α)⌋₊ t‖^2 + V t) ∧
    (∫ y in box K, V y) ≤ C*α*K*Real.log K := by
  obtain ⟨G,hG⟩ := existsG
  refine ⟨22 * 130000, by norm_num,fun α ha ha' => ?_⟩
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (1:ℕ),hlog.eventually_ge_atTop (1/α),
    reflect_small hG α ha,osc_short G hG α ha ha'] with K hK hl hsmall hosc
  have hk : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  have hk' : 0 < (K:ℝ) := by linarith
  have hl' : 1 ≤ α * Real.log K := (div_le_iff₀' ha).mp hl
  let D := ⌊(K:ℝ)^(1/2-α)⌋₊
  have hD : D ≤ K := by
    apply (Nat.cast_le (α := ℝ)).mp
    refine (Nat.floor_le (by positivity : (0:ℝ) ≤ (K:ℝ)^(1/2-α))).trans ?_
    exact (Real.rpow_le_rpow_of_exponent_le hk (by linarith : 1/2-α ≤ 1)).trans_eq
      (Real.rpow_one _)
  let V := lossF G K D
  have hc : Continuous V := lossF_cont hG K D
  have hn (t) : 0 ≤ V t := mul_nonneg (by norm_num) (sq_nonneg _)
  refine ⟨V,hc,hn,fun t _ => projection _ _ _ (W_norm hG t),?_⟩
  let l := (K:ℝ)/200
  have hℓ : 0 < l := by dsimp [l]; positivity
  let a := fun i : ℕ => -625/100*(K:ℝ) + i*l
  have haj (i : ℕ) : a (i+1) = a i + l := by dsimp [a]; push_cast; ring
  have hi (i : ℕ) (h : i < 22) :
      (∫ t in a i..a (i+1), V t) ≤ 130000*α*K*Real.log K := by
    let c := a i + l/2
    have hil : 0 ≤ (i:ℝ) * l := by positivity
    have hiu := mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ 21 by exact_mod_cast (by omega : i ≤ 21))
      hℓ.le
    have h₁ : -627/100*K ≤ c-2*l := by dsimp [c,a,l] at *; linarith only [hk',hil]
    have h₂ : c+2*l ≤ -613/100*K := by dsimp [c,a,l] at *; linarith only [hk',hiu]
    have ho := osSq_mean (D:=D) hG hℓ h₁ h₂
      (fun u v hu huv hv => hosc u v (by linarith) huv (by linarith))
    have hloss := lossF_mean hG ha ha' K D hD hℓ
      (fun t ht₁ ht₂ => hsmall t (h₁.trans ht₁) (ht₂.trans h₂)) ho
    rw [intervalIntegral.integral_of_le (by rw [haj]; linarith),← integral_Icc_eq_integral_Ioc]
    apply le_of_mul_le_mul_left _ hℓ
    refine (smooth_covers V hc hn c l _ _ hℓ (by dsimp [c]; linarith)
      (by rw [haj]; dsimp [c]; linarith)).trans (hloss.trans ?_)
    have hm := harmonic_margin ha ha' hk' hl'
    change (2+8*α)*(harmonic K:ℝ) - (4+4*α)*(harmonic D:ℝ) + 2*α ≤ _ at hm
    have h₃ := mul_le_mul_of_nonneg_left hm (sq_nonneg (2*l))
    have h₄ := mul_le_mul_of_nonneg_left hl' (sq_nonneg (K:ℝ))
    dsimp only [l] at *
    linarith only [h₃,h₄,sq_nonneg (K:ℝ)]
  have hb := Finset.sum_le_sum (s:=Finset.range 22) fun i h => hi i (Finset.mem_range.mp h)
  rw [intervalIntegral.sum_integral_adjacent_intervals (a:=a) (f:=V)
    (fun i _ => hc.intervalIntegrable ..),Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,show a 0 = -625/100*(K:ℝ) by simp [a],
    show a 22 = -614/100*(K:ℝ) by dsimp [a,l];norm_num;ring,
    intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc] at hb
  unfold box
  exact hb.trans_eq (by push_cast; ring)

end Shift20
