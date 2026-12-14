import Mathlib

open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ContDiff FourierTransform RealInnerProductSpace

noncomputable section

namespace SmoothMovingPhase

abbrev E := EuclideanSpace ℝ (Fin 5)
abbrev D := ℝ × E

/-- On a region where the argument controls the size of the input, a tempered
pullback of a Schwartz function still decays rapidly, with all derivatives. -/
private lemma pull_decay (u : 𝓢(ℝ, ℂ)) {g : D → ℝ} (hg : g.HasTemperateGrowth)
    (A : ℝ) (hA : 0 < A) (k n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : D, 1 + ‖z‖ ≤ A * (1 + ‖g z‖) →
      (1 + ‖z‖)^k * ‖iteratedFDeriv ℝ n (u ∘ g) z‖ ≤ B := by
  obtain ⟨l,C,hC,hg'⟩ := hg.norm_iteratedFDeriv_le_uniform n
  let r := k + l * n
  let b := 2^r * ((Finset.Iic (r,n)).sup (schwartzSeminormFamily ℂ ℝ ℂ)) u
  have hb : 0 ≤ b := by
    unfold b
    exact mul_nonneg (by positivity) (apply_nonneg _ _)
  refine ⟨A^r * (n.factorial * b * (C+1)^n), by positivity, ?_⟩
  intro z hz
  have h₁ (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDeriv ℝ i u (g z)‖ ≤ b / (1 + ‖g z‖)^r := by
    rw [le_div_iff₀' (by positivity)]
    exact SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℂ) (m:=(r,n)) le_rfl hi u (g z)
  have h₂ (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      ‖iteratedFDeriv ℝ i g z‖ ≤ ((C+1) * (1 + ‖z‖)^l)^i := by
    have hpos : 1 ≤ (C+1) * (1 + ‖z‖)^l :=
      one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by simp))
    exact (hg' i hin z).trans ((mul_le_mul_of_nonneg_right (by linarith : C ≤ C+1)
      (by positivity)).trans (le_self_pow₀ hpos (by omega)))
  refine (mul_le_mul_of_nonneg_left
    (norm_iteratedFDeriv_comp_le (u.smooth ⊤) hg.1 (by exact_mod_cast le_top)
      z h₁ h₂) (by positivity : 0 ≤ (1+‖z‖)^k)).trans ?_
  have hq : (1+‖z‖)^r / (1+‖g z‖)^r ≤ A^r := by
    rw [div_le_iff₀ (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hz _
  calc
    _ = (1+‖z‖)^r / (1+‖g z‖)^r * (n.factorial * b * (C+1)^n) := by
      simp only [r, pow_add, pow_mul, mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hq (by positivity)

/-- The prefactor is allowed arbitrary polynomial derivative growth. -/
private lemma product_decay (u : 𝓢(ℝ, ℂ)) {g : D → ℝ} {p : D → ℂ}
    (hg : g.HasTemperateGrowth) (hp : p.HasTemperateGrowth)
    (M A : ℝ) (hA : 0 < A)
    (hs : ∀ z : D, |z.1| ≤ M → z ∈ tsupport p → 1 + ‖z‖ ≤ A * (1 + ‖g z‖))
    (k n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : D, |z.1| ≤ M →
      ‖z‖^k * ‖iteratedFDeriv ℝ n (fun y => u (g y) * p y) z‖ ≤ C := by
  obtain ⟨l,C,hC,hp'⟩ := hp.norm_iteratedFDeriv_le_uniform n
  choose b hb hu using pull_decay u hg A hA (k+l)
  refine ⟨∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * b i * C,
    Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (by positivity) (hb i)) hC), ?_⟩
  intro z hz
  have hder := norm_iteratedFDeriv_mul_le ((u.smooth ⊤).comp hg.1)
    hp.1 z (n:=n) (by exact_mod_cast le_top)
  refine (mul_le_mul_of_nonneg_left hder (pow_nonneg (norm_nonneg z) k)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  by_cases h : z ∈ tsupport p
  · calc
      _ ≤ (1+‖z‖)^k * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (u ∘ g) z‖ *
          (C * (1+‖z‖)^l)) := by
            gcongr
            · simp
            · exact hp' (n-i) (Nat.sub_le _ _) z
      _ = (n.choose i : ℝ) * ((1+‖z‖)^(k+l) * ‖iteratedFDeriv ℝ i (u ∘ g) z‖) * C := by
        rw [pow_add]; ring
      _ ≤ _ := by gcongr; exact hu i z (hs z hz h)
  · have he : iteratedFDeriv ℝ (n-i) p z = 0 := by
      by_contra hn
      exact h (support_iteratedFDeriv_subset (𝕜:=ℝ) (f:=p) (n-i) hn)
    rw [he, norm_zero, mul_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (hb i)) hC


private lemma slice_decay {M : ℝ} {F : D → ℂ} (hF : ContDiff ℝ ∞ F)
    (hb : ∀ k n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : D, |z.1| ≤ M →
      ‖z‖^k * ‖iteratedFDeriv ℝ n F z‖ ≤ C) (k n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ κ : ℝ, |κ| ≤ M → ∀ x : E,
      ‖x‖^k * ‖iteratedFDeriv ℝ n (fun y : E => F (κ,y)) x‖ ≤ C := by
  let L := ContinuousLinearMap.inr ℝ ℝ E
  obtain ⟨C,hC,h⟩ := hb k n
  refine ⟨C * ‖L‖^n, by positivity, ?_⟩
  intro κ hκ x
  let t : D := (κ,0)
  have he : (fun y : E => F (κ,y)) = (fun z : D => F (t+z)) ∘ L := by
    ext1 y
    simp [L,t]
  have hc : ContDiff ℝ ∞ (fun z : D => F (t+z)) := hF.comp (contDiff_const.add contDiff_id)
  rw [he,L.iteratedFDeriv_comp_right hc x (by exact_mod_cast le_top),
    iteratedFDeriv_comp_add_left]
  refine (mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
    (pow_nonneg (norm_nonneg x) k)).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have ht : t + L x = (κ,x) := by simp [t,L]
  rw [ht]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg x)
    (show ‖x‖ ≤ ‖(κ,x)‖ by rw [Prod.norm_def]; exact le_max_right _ _) k)
    (norm_nonneg _)).trans (h (κ,x) hκ)

private lemma fourier_bounds {M : ℝ} {F : D → ℂ} (hF : ContDiff ℝ ∞ F)
    (hb : ∀ k n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : D, |z.1| ≤ M →
      ‖z‖^k * ‖iteratedFDeriv ℝ n F z‖ ≤ C) :
    ∃ C : ℝ, 0 < C ∧ ∀ κ : ℝ, |κ| ≤ M →
      Integrable (fun x : E => F (κ,x)) ∧
      Integrable (𝓕 (fun x : E => F (κ,x))) ∧
      (∫ ξ : E, ‖𝓕 (fun x : E => F (κ,x)) ξ‖) ≤ C := by
  choose b hb' hu using slice_decay hF hb
  let S := {κ : ℝ // |κ| ≤ M}
  let f : S → 𝓢(E,ℂ) := fun κ =>
    ⟨fun x => F (κ.val,x), hF.comp (contDiff_const.prodMk contDiff_id),
      fun k n => ⟨b k n, hu k n κ.val κ.property⟩⟩
  have hbounded : Bornology.IsVonNBounded ℂ (f '' Set.univ) := by
    apply ((schwartz_withSeminorms ℂ E ℂ).image_isVonNBounded_iff_seminorm_bounded f).mpr
    rintro ⟨k,n⟩
    refine ⟨b k n + 1, by linarith [hb' k n], ?_⟩
    intro κ _
    exact lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℂ k n (f κ) (hb' k n)
      (hu k n κ.val κ.property)) (by linarith)
  let L := (SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure E)).comp
    (SchwartzMap.fourierTransformCLM ℂ)
  have hL := hbounded.image L
  rw [Set.image_image] at hL
  obtain ⟨C,hC⟩ := (NormedSpace.image_isVonNBounded_iff ℂ).mp hL
  refine ⟨max C 1, by positivity, ?_⟩
  intro κ hκ
  let t : S := ⟨κ,hκ⟩
  refine ⟨(f t).integrable, (𝓕 (f t)).integrable, ?_⟩
  have h := hC t (Set.mem_univ t)
  change ‖(𝓕 (f t)).toLp 1 volume‖ ≤ C at h
  rw [SchwartzMap.norm_toLp_one] at h
  exact h.trans (le_max_left _ _)


private lemma reciprocal_extension :
    ∃ r : ℝ → ℝ, r.HasTemperateGrowth ∧
      ∀ x : ℝ, 1/2 ≤ x → x ≤ 5/2 → r x = x⁻¹ := by
  let b : ContDiffBump (3/2 : ℝ) := ⟨1, 5/4, by norm_num, by norm_num⟩
  let r : ℝ → ℝ := fun x => b x * x⁻¹
  have hr : ContDiff ℝ ∞ r := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · subst x
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num)] with y hy
      have hb : b y = 0 := b.zero_of_le_dist (by
        rw [Real.dist_eq]
        change 5/4 ≤ _
        linarith [neg_le_abs (y-3/2)])
      simp [r,hb]
    · exact b.contDiff.contDiffAt.mul (contDiffAt_id.inv hx)
  have hk : HasCompactSupport r := b.hasCompactSupport.mul_right (f':=fun x : ℝ => x⁻¹)
  refine ⟨r,hk.hasTemperateGrowth hr,?_⟩
  intro x hx hx'
  have hb : b x = 1 := b.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
    change -1 ≤ _ ∧ _ ≤ 1
    constructor <;> linarith)
  simp [r,hb]

private def e (y : ℝ) := Complex.exp (2*(Real.pi : ℂ)*Complex.I*(y : ℂ))

private lemma e_tempered : e.HasTemperateGrowth := by
  have h : (fun x : ℝ => 2 * Real.pi * x).HasTemperateGrowth := by fun_prop
  convert Complex.hasTemperateGrowth_exp_mul_I.comp h using 1
  funext x
  simp [e]
  congr 1
  ring

private lemma fourier_U (U : ℝ → ℂ) (hu : ContDiff ℝ ∞ U)
    (h : ∀ y : ℝ, 3 < |y| → U y = 0) :
    ∃ u : 𝓢(ℝ, ℂ), ∀ w : ℝ, u w = ∫ y : ℝ, U y * e (-w*y) := by
  have hc : HasCompactSupport U :=
    HasCompactSupport.intro (isCompact_Icc (a:=(-3:ℝ)) (b:=3)) (fun y hy =>
      h y (lt_of_not_ge (fun hy' => hy (abs_le.mp hy'))))
  refine ⟨𝓕 (hc.toSchwartzMap hu),?_⟩
  intro w
  rw [SchwartzMap.fourier_coe,Real.fourier_real_eq]
  apply integral_congr_ae
  filter_upwards with y
  rw [Circle.smul_def,Real.fourierChar_apply,smul_eq_mul,mul_comm]
  change U y * _ = _
  congr 1
  unfold e
  push_cast
  congr 1
  ring


private def box (x : E) : Prop :=
  x 0 ∈ Set.Icc (1/2:ℝ) (5/2) ∧ x 1 ∈ Set.Icc (1/2:ℝ) (5/2) ∧
  x 2 ∈ Set.Icc (1/2:ℝ) (5/2) ∧ x 3 ∈ Set.Icc (1/2:ℝ) (5/2)

private def scale (x : E) := x 0 * x 2 * x 3
private def coord (i : Fin 5) (z : D) := z.2 i
private def cuts (χ : Fin 4 → ℝ → ℂ) (x : E) :=
  χ 0 (x 0) * χ 1 (x 1) * χ 2 (x 2) * χ 3 (x 3)
private def rinv (r : ℝ → ℝ) (x : E) := r (x 0) * r (x 2) * r (x 3)
private def arg (r : ℝ → ℝ) (z : D) := z.2 4 * rinv r z.2
private def pref (r : ℝ → ℝ) (χ : Fin 4 → ℝ → ℂ) (z : D) :=
  cuts χ z.2 * e (z.1 * arg r z * r (z.2 1)) * (rinv r z.2 : ℂ)

private lemma arg_pref_tempered {r : ℝ → ℝ} (hr : r.HasTemperateGrowth)
    {χ : Fin 4 → ℝ → ℂ} (hχ : ∀ j, (χ j).HasTemperateGrowth) :
    (arg r).HasTemperateGrowth ∧ (pref r χ).HasTemperateGrowth := by
  have h (i : Fin 5) : (coord i).HasTemperateGrowth :=
    (EuclideanSpace.proj (𝕜:=ℝ) i).hasTemperateGrowth.comp
      (ContinuousLinearMap.snd ℝ ℝ E).hasTemperateGrowth
  have hr' : (fun z : D => rinv r z.2).HasTemperateGrowth :=
    ((hr.comp (h 0)).mul (hr.comp (h 2))).mul (hr.comp (h 3))
  have hc : (fun z : D => cuts χ z.2).HasTemperateGrowth :=
    ((((hχ 0).comp (h 0)).mul ((hχ 1).comp (h 1))).mul
      ((hχ 2).comp (h 2))).mul ((hχ 3).comp (h 3))
  have ha : (arg r).HasTemperateGrowth := (h 4).mul hr'
  have ht := ((ContinuousLinearMap.fst ℝ ℝ E).hasTemperateGrowth.mul ha).mul (hr.comp (h 1))
  exact ⟨ha, (hc.mul (e_tempered.comp ht)).mul (Complex.hasTemperateGrowth_ofReal.comp hr')⟩

private lemma in_box {χ : Fin 4 → ℝ → ℂ}
    (hχ : ∀ j, ∀ y : ℝ, y < 1/2 ∨ 5/2 < y → χ j y = 0)
    {x : E} (hx : cuts χ x ≠ 0) : box x := by
  have hi (j : Fin 4) (y : ℝ) (h : χ j y ≠ 0) : y ∈ Set.Icc (1/2:ℝ) (5/2) :=
    ⟨le_of_not_gt (fun hy => h (hχ j y (.inl hy))), le_of_not_gt (fun hy => h (hχ j y (.inr hy)))⟩
  simp only [cuts, ne_eq, mul_eq_zero, not_or] at hx
  exact ⟨hi _ _ hx.1.1.1,hi _ _ hx.1.1.2,hi _ _ hx.1.2,hi _ _ hx.2⟩

private lemma box_closed : IsClosed {z : D | box z.2} := by
  have hh (i : Fin 5) : IsClosed {z : D | z.2 i ∈ Set.Icc (1/2:ℝ) (5/2)} :=
    isClosed_Icc.preimage (show Continuous (coord i) from
      (EuclideanSpace.proj (𝕜:=ℝ) i).continuous.comp continuous_snd)
  exact (hh 0).inter ((hh 1).inter ((hh 2).inter (hh 3)))

private lemma rinv_box {r : ℝ → ℝ} (hr : ∀ x : ℝ, 1/2 ≤ x → x ≤ 5/2 → r x = x⁻¹)
    {x : E} (h : box x) : rinv r x = (scale x)⁻¹ := by
  unfold rinv scale
  rw [hr _ h.1.1 h.1.2, hr _ h.2.2.1.1 h.2.2.1.2, hr _ h.2.2.2.1 h.2.2.2.2]
  simp only [mul_inv]

private lemma box_bound (M : ℝ) (hM : 0 ≤ M) (z : D) (hz : |z.1| ≤ M)
    (hx : box z.2) (v : ℝ) (hv : v = z.2 4 / scale z.2) :
    1 + ‖z‖ ≤ (M+100) * (1 + ‖v‖) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hx
  have hab {u : ℝ} (h : u ∈ Set.Icc (1/2:ℝ) (5/2)) : ‖u‖ ≤ 5/2 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by linarith [h.1] : 0 ≤ u)]; exact h.2
  have hpos : 0 < scale z.2 := by
    unfold scale
    exact mul_pos (mul_pos (by linarith [h₀.1]) (by linarith [h₂.1])) (by linarith [h₃.1])
  have hv' : ‖z.2 4‖ ≤ 16 * ‖v‖ := by
    have hs : ‖scale z.2‖ ≤ 16 := by
      simp only [scale,norm_mul]
      refine le_trans ?_ (by norm_num : (5/2:ℝ)*(5/2)*(5/2) ≤ 16)
      gcongr
      · exact hab h₀
      · exact hab h₂
      · exact hab h₃
    calc
      ‖z.2 4‖ = ‖scale z.2 * v‖ := congrArg norm (by rw [hv, mul_div_cancel₀ _ hpos.ne'])
      _ ≤ _ := by rw [norm_mul]; gcongr
  have hi (i : Fin 5) : ‖z.2 i‖ ≤ 16*(1+‖v‖) := by
    have ht : (5:ℝ)/2 ≤ 16*(1+‖v‖) := by linarith [norm_nonneg v]
    fin_cases i
    · exact (hab h₀).trans ht
    · exact (hab h₁).trans ht
    · exact (hab h₂).trans ht
    · exact (hab h₃).trans ht
    · exact hv'.trans (by linarith)
  have he : ‖z.2‖ ≤ 80*(1+‖v‖) := by
    rw [EuclideanSpace.norm_eq,Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ ∑ _i : Fin 5, (16*(1+‖v‖))^2 :=
        Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hi i) _)
      _ ≤ _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        norm_num
        nlinarith [sq_nonneg (1+‖v‖)]
  rw [Prod.norm_def,Real.norm_eq_abs (z.1),← max_add_add_left,max_le_iff]
  constructor <;> nlinarith [norm_nonneg v, mul_nonneg hM (norm_nonneg v)]


private lemma transport (F : (Fin 5 → ℝ) → ℂ) (C : ℝ)
    (h : Integrable (fun x : E => F x.ofLp) ∧
      Integrable (𝓕 (fun x : E => F x.ofLp)) ∧
      (∫ ξ : E, ‖𝓕 (fun x : E => F x.ofLp) ξ‖) ≤ C) :
    let G := fun ξ : Fin 5 → ℝ => ∫ x : (Fin 5 → ℝ), F x * e (-(∑ i : Fin 5, x i * ξ i))
    Integrable F ∧ Integrable G ∧ (∫ ξ, ‖G ξ‖) ≤ C := by
  intro G
  have hm := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 5)
  have hg : G = (𝓕 (fun x : E => F x.ofLp)) ∘ (WithLp.toLp 2) := by
    funext ξ
    dsimp only [G, Function.comp_apply]
    rw [← hm.integral_comp',Real.fourier_eq]
    apply integral_congr_ae
    filter_upwards with x
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul,mul_comm]
    simp only [PiLp.inner_apply, Real.inner_apply, WithLp.ofLp_toLp]
    change e (-(∑ i : Fin 5, x i * ξ i)) * F x.ofLp = _ * F x.ofLp
    congr 1
    unfold e
    push_cast
    congr 1
    ring
  rw [hg]
  have hm' := PiLp.volume_preserving_toLp (Fin 5)
  refine ⟨hm'.integrable_comp_of_integrable h.1, hm'.integrable_comp_of_integrable h.2.1,?_⟩
  exact (hm.symm.integral_comp' (fun ξ : E => ‖𝓕 (fun x : E => F x.ofLp) ξ‖)).le.trans h.2.2

private lemma fit (M : ℝ) (U : ℝ → ℂ) (χ : Fin 4 → ℝ → ℂ)
    (hM : 0 ≤ M) (hU : ContDiff ℝ ∞ U) (hs : ∀ y : ℝ, 3 < |y| → U y = 0)
    (hχ : ∀ j, ContDiff ℝ ∞ (χ j) ∧ ∀ y : ℝ, y < 1/2 ∨ 5/2 < y → χ j y = 0) :
    let Uhat := fun w : ℝ => ∫ y : ℝ, U y * e (-w*y)
    let F := fun (κ : ℝ) (x : Fin 5 → ℝ) =>
      let a := x 0*x 2*x 3
      (χ 0 (x 0)*χ 1 (x 1)*χ 2 (x 2)*χ 3 (x 3))*Uhat (x 4/a)*
        e (κ*x 4/(a*x 1))/(a : ℂ)
    ∃ C : ℝ, 0 < C ∧ ∀ κ : ℝ, |κ| ≤ M →
      Integrable (fun x : E => F κ x.ofLp) ∧
      Integrable (𝓕 (fun x : E => F κ x.ofLp)) ∧
      (∫ ξ : E, ‖𝓕 (fun x : E => F κ x.ofLp) ξ‖) ≤ C := by
  intro Uhat F
  obtain ⟨u,hu⟩ := fourier_U U hU hs
  obtain ⟨r,hr,hr'⟩ := reciprocal_extension
  have hχ' (j : Fin 4) : (χ j).HasTemperateGrowth := by
    have hc : HasCompactSupport (χ j) := by
      apply HasCompactSupport.intro (isCompact_Icc (a:=(1/2:ℝ)) (b:=5/2))
      intro x hx
      apply (hχ j).2
      simp only [Set.mem_Icc] at hx
      exact or_iff_not_imp_left.mpr (fun hh => lt_of_not_ge (fun hg => hx ⟨le_of_not_gt hh,hg⟩))
    exact hc.hasTemperateGrowth (hχ j).1
  obtain ⟨ha,hp⟩ := arg_pref_tempered hr hχ'
  have hbox : tsupport (pref r χ) ⊆ {z : D | box z.2} := by
    refine closure_minimal ?_ box_closed
    intro z hz
    apply in_box (fun j => (hχ j).2)
    intro hc
    exact hz (by simp [pref,hc])
  have hb : ∀ z : D, |z.1| ≤ M → z ∈ tsupport (pref r χ) →
      1 + ‖z‖ ≤ (M+100)*(1+‖arg r z‖) := by
    intro z hz ht
    apply box_bound M hM z hz (hbox ht)
    rw [arg,rinv_box hr' (hbox ht),div_eq_mul_inv]
  have hF : (fun z : D => F z.1 z.2.ofLp) = fun z : D => u (arg r z) * pref r χ z := by
    funext z
    change cuts χ z.2 * Uhat (z.2 4 / scale z.2) *
      e (z.1 * z.2 4 / (scale z.2 * z.2 1)) / (scale z.2 : ℂ) = _
    by_cases hc : cuts χ z.2 = 0
    · simp [hc,pref]
    have hx := in_box (fun j => (hχ j).2) hc
    have he : arg r z = z.2 4 / scale z.2 := by
      rw [arg,rinv_box hr' hx,div_eq_mul_inv]
    have het : z.1 * arg r z * r (z.2 1) = z.1 * z.2 4 / (scale z.2 * z.2 1) := by
      rw [he,hr' _ hx.2.1.1 hx.2.1.2]
      simp only [div_eq_mul_inv,mul_inv]; ring
    rw [pref,het,he,rinv_box hr' hx,Complex.ofReal_inv,← show u (z.2 4 / scale z.2) =
      Uhat (z.2 4 / scale z.2) from hu _]
    rw [div_eq_mul_inv]; ring
  have hG : ContDiff ℝ ∞ (fun z : D => F z.1 z.2.ofLp) := by
    rw [hF]
    exact ((u.smooth ⊤).comp ha.1).mul hp.1
  apply fourier_bounds hG
  rw [hF]
  exact product_decay u ha hp M (M+100) (by positivity) hb

end SmoothMovingPhase


end


theorem Conjectures.Goldbach.SmoothMovingPhaseLone : (by
  classical
  exact ∀ (M : ℝ) (U : ℝ → ℂ) (χ : Fin 4 → ℝ → ℂ), 0 ≤ M →
    ContDiff ℝ (↑(⊤ : ENat)) U → (∀ y : ℝ, 3 < |y| → U y = 0) →
    (∀ j, ContDiff ℝ (↑(⊤ : ENat)) (χ j) ∧
      ∀ y : ℝ, (y < 1/2 ∨ 5/2 < y) → χ j y = 0) →
    let e := fun y : ℝ => Complex.exp (2*(Real.pi : ℂ)*Complex.I*(y : ℂ))
    let Uhat := fun w : ℝ => ∫ y : ℝ, U y*e (-w*y)
    let F := fun (κ : ℝ) (x : Fin 5 → ℝ) =>
      let a := x 0*x 2*x 3
      (χ 0 (x 0)*χ 1 (x 1)*χ 2 (x 2)*χ 3 (x 3))*Uhat (x 4/a)*
        e (κ*x 4/(a*x 1))/(a : ℂ)
    let G := fun (κ : ℝ) (ξ : Fin 5 → ℝ) =>
      ∫ x : (Fin 5 → ℝ), F κ x*e (-(∑ i : Fin 5, x i*ξ i))
    ∃ C : ℝ, 0 < C ∧ ∀ κ : ℝ, |κ| ≤ M →
      MeasureTheory.Integrable (F κ) ∧ MeasureTheory.Integrable (G κ) ∧
        (∫ ξ : (Fin 5 → ℝ), ‖G κ ξ‖) ≤ C) := by
  intro M U χ hM hU hs hχ e Uhat F G
  obtain ⟨C,hC,h⟩ := SmoothMovingPhase.fit M U χ hM hU hs hχ
  exact ⟨C,hC,fun κ hκ => SmoothMovingPhase.transport (F κ) C (h κ hκ)⟩

