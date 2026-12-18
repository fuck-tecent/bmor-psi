import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Defs

open Filter MeasureTheory Set

noncomputable section

namespace Shift18

def density (μ : ℝ → ℝ) (c x : ℝ) : ℝ := g (x-c) * μ x

def band (μ : ℝ → ℝ) (c y r : ℝ) : ℝ :=
  ∫ x in Icc (y-r) (y+r), density μ c x

private def clamp (A B z : ℝ) : ℝ := max A (min B z)

private theorem clamp_cont (A B : ℝ) : Continuous (clamp A B) := by
  unfold clamp
  fun_prop

private theorem clamp_le {A B u v : ℝ} (h : u ≤ v) :
    clamp A B u ≤ clamp A B v :=
  max_le_max_left _ (min_le_min_left _ h)

theorem density_integrable (hg : Continuous g) (hgz : ∀ u, a ≤ |u| → g u = 0)
    {μ : ℝ → ℝ} (hμ : Continuous μ) (c : ℝ) :
    Integrable (density μ c) := by
  have hn : Continuous (density μ c) := (hg.comp (continuous_id.sub continuous_const)).mul hμ
  apply hn.integrable_of_hasCompactSupport
  have hi : Function.support (density μ c) ⊆ Icc (c-a) (c+a) := by
    intro x hx
    have hh := Function.mem_support.mp hx
    have ha : |x-c| ≤ a := le_of_not_gt (fun h => hh (by rw [density,hgz _ h.le,zero_mul]))
    obtain ⟨h₁,h₂⟩ := abs_le.mp ha
    exact ⟨by linarith,by linarith⟩
  exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal hi isClosed_Icc)

theorem sliding_cont (f : ℝ → ℝ) (hf : Continuous f) (r : ℝ) :
    Continuous (fun y : ℝ => ∫ x in Icc (y-r) (y+r), f x) := by
  by_cases hr : 0 ≤ r
  · have hf' : Continuous (Function.uncurry (fun (y x : ℝ) => f (x+y))) := by
      unfold Function.uncurry
      fun_prop
    have hh := continuous_parametric_integral_of_continuous hf'
      (isCompact_Icc (a := -r) (b := r)) (μ := volume)
    convert hh using 1
    ext y
    simp only [integral_Icc_eq_integral_Ioc]
    rw [← intervalIntegral.integral_of_le (by linarith : -r ≤ r),
      ← intervalIntegral.integral_of_le (by linarith : y-r ≤ y+r)]
    simpa only [sub_eq_add_neg, add_comm] using
      (intervalIntegral.integral_comp_add_right f (a := -r) (b := r) y).symm
  · have he (y : ℝ) : Icc (y-r) (y+r) = ∅ := Icc_eq_empty_of_lt (by linarith)
    simpa [he] using (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))

private theorem threshold_le {A B lo hi : ℝ} (hA : A ≤ lo) (hlo : lo ≤ hi) (hB : hi ≤ B)
    (G : ℝ→ℝ) (hGc : Continuous G)
    (hbound : ∀ z, 0 ≤ G z ∧ G z ≤ 1)
    (hleft : ∀ z ≤ lo, G z = 1) (hright : ∀ z ≥ hi, G z = 0) :
    lo ≤ A+∫ z in Icc A B, G z ∧ A+∫ z in Icc A B, G z ≤ hi := by
  have hlb : (∫ z in Icc A lo, G z) ≤ ∫ z in Icc A B, G z :=
    setIntegral_mono_set hGc.integrableOn_Icc
      (Eventually.of_forall (fun z => (hbound z).1))
      (Eventually.of_forall (Icc_subset_Icc_right (hlo.trans hB)))
  rw [setIntegral_congr_fun measurableSet_Icc (fun z hz => hleft z hz.2),
    setIntegral_const] at hlb
  have hh : (∫ z in Icc hi B, G z) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero (fun z hz => hright z hz.1)
  have he : (∫ z in Icc A B, G z) = ∫ z in Icc A hi, G z := by
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (hA.trans (hlo.trans hB)),
      ← intervalIntegral.integral_of_le (hA.trans hlo),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hGc.intervalIntegrable A hi) (hGc.intervalIntegrable hi B),
      intervalIntegral.integral_of_le hB, ← integral_Icc_eq_integral_Ioc, hh, add_zero]
  have hub : (∫ z in Icc A hi, G z) ≤ ∫ _ in Icc A hi, (1:ℝ) :=
    setIntegral_mono_on hGc.integrableOn_Icc
      (integrableOn_const (by simp)) measurableSet_Icc (fun z _ => (hbound z).2)
  rw [setIntegral_const] at hub
  simp only [Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hA), smul_eq_mul, mul_one] at hlb
  simp only [Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr (hA.trans hlo)), smul_eq_mul, mul_one] at hub
  exact ⟨by linarith,by linarith⟩

private theorem clamp_interval_mass {f : ℝ→ℝ} {A B u v : ℝ}
    (hu : u ≤ B) (hv : A ≤ v)
    (hf : ∀ x ∉ Icc A B, f x = 0) :
    (∫ x in Icc u v, f x) = ∫ x in Icc (clamp A B u) (clamp A B v), f x := by
  have hlo : u ≤ clamp A B u := by unfold clamp; rw [min_eq_right hu]; exact le_max_right _ _
  have hhi : clamp A B v ≤ v := max_le hv (min_le_right _ _)
  have hs (x : ℝ) (hx : x ∈ Icc u v) (hx' : x ∈ Icc A B) :
      x ∈ Icc (clamp A B u) (clamp A B v) :=
    ⟨max_le hx'.1 ((min_le_right _ _).trans hx.1),
      (le_min hx'.2 hx.2).trans (le_max_right _ _)⟩
  have hzero (x : ℝ) (hx : x ∉ Icc (clamp A B u) (clamp A B v)) :
      (Icc u v).indicator f x = 0 := by
    by_cases hy : x ∈ Icc u v
    · rw [Set.indicator_of_mem hy]
      exact hf x (fun h => hx (hs x hy h))
    · exact Set.indicator_of_notMem hy _
  rw [← integral_indicator measurableSet_Icc,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  have hmem : x ∈ Icc u v := ⟨hlo.trans hx.1,hx.2.trans hhi⟩
  exact Set.indicator_of_mem hmem _

private theorem split_integral {f : ℝ→ℝ} (hf : Continuous f) {A B lo hi : ℝ}
    (hA : A ≤ lo) (hlh : lo ≤ hi) (hB : hi ≤ B) :
    (∫ z in Icc A lo, f z) + (∫ z in Icc lo hi, f z) +
      (∫ z in Icc hi B, f z) = ∫ z in Icc A B, f z := by
  simp only [integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le hA, ← intervalIntegral.integral_of_le hlh,
    ← intervalIntegral.integral_of_le hB,
    ← intervalIntegral.integral_of_le (hA.trans (hlh.trans hB)),
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _),
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]

private theorem centering {f G : ℝ→ℝ} {A B u v mass : ℝ}
    (hf : Continuous f) (hint : Integrable f) (hfpos : ∀ x, 0 ≤ f x)
    (hfzero : ∀ x ∉ Icc A B, f x = 0)
    (hAB : A ≤ B) (huv : u ≤ v) (hmassp : 0 < mass)
    (hmass : (∫ x in Icc A B, f x) = mass)
    (hy : (78/100:ℝ) * mass < ∫ x in Icc u v, f x)
    (hGc : Continuous G) (hrange : ∀ z, 0 ≤ G z ∧ G z ≤ 1)
    (hformula : ∀ z, G z = max 0 (min 1 (3/2 - 2*((∫ x in Icc A (clamp A B z), f x)/mass)))) :
    u ≤ A+∫ z in Icc A B, G z ∧ A+∫ z in Icc A B, G z ≤ v := by
  let lo := clamp A B u
  let hi := clamp A B v
  have hlohi : lo ≤ hi := clamp_le huv
  have hloA : A ≤ lo := le_max_left _ _
  have hhiB : hi ≤ B := max_le hAB (min_le_left _ _)
  have hpos : 0 < ∫ x in Icc u v, f x := (mul_pos (by norm_num) hmassp).trans hy
  have hcL : u ≤ B := by
    by_contra! hn'
    have hzero : (∫ x in Icc u v, f x) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero (fun z hz => hfzero z
        (fun h => (not_le_of_gt hn') (hz.1.trans h.2)))
    linarith
  have hcR : A ≤ v := by
    by_contra! hn'
    have hzero : (∫ x in Icc u v, f x) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero (fun z hz => hfzero z
        (fun h => (not_le_of_gt hn') (h.1.trans hz.2)))
    linarith
  have hlo' : u ≤ lo := by dsimp [lo,clamp]; rw [min_eq_right hcL]; exact le_max_right _ _
  have hhi' : hi ≤ v := max_le hcR (min_le_right _ _)
  have hband : (∫ x in Icc u v, f x) = ∫ x in Icc lo hi, f x :=
    clamp_interval_mass hcL hcR hfzero
  have hsum : (∫ z in Icc A lo, f z) + (∫ x in Icc u v, f x) +
      (∫ z in Icc hi B, f z) = mass := by
    rw [hband, ← hmass]
    exact split_integral hf hloA hlohi hhiB
  have hleft (z : ℝ) (hz : z ≤ lo) : G z = 1 := by
    rw [hformula]
    have hh : clamp A B z ≤ lo := max_le hloA ((min_le_right _ _).trans hz)
    have hmono := setIntegral_mono_set (hint.integrableOn (s := Icc A lo))
      (Eventually.of_forall hfpos) (Eventually.of_forall (Icc_subset_Icc_right hh))
    have hr' : 0 ≤ ∫ z in Icc hi B, f z :=
      setIntegral_nonneg measurableSet_Icc (fun z _ => hfpos z)
    have hdiv : (∫ x in Icc A (clamp A B z), f x)/mass ≤ 1/4 :=
      (div_le_iff₀ hmassp).2 (by linarith only [hmono,hr',hsum,hy,hmassp])
    rw [min_eq_left (by linarith),max_eq_right (by norm_num)]
  have hright (z : ℝ) (hz : hi ≤ z) : G z = 0 := by
    rw [hformula]
    have hh : hi ≤ clamp A B z := (le_min hhiB hz).trans (le_max_right _ _)
    have hmono := setIntegral_mono_set (hint.integrableOn (s := Icc A (clamp A B z)))
      (Eventually.of_forall hfpos) (Eventually.of_forall (Icc_subset_Icc hloA hh))
    rw [← hband] at hmono
    have hdiv : (3/4:ℝ) ≤ (∫ x in Icc A (clamp A B z), f x)/mass :=
      (le_div_iff₀ hmassp).2 (by linarith only [hmono,hy,hmassp])
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have h := threshold_le hloA hlohi hhiB G hGc hrange hleft hright
  exact ⟨hlo'.trans h.1,h.2.trans hhi'⟩

private def cdf (f : ℝ→ℝ→ℝ) (A B c z : ℝ) := (∫ u in Icc (0 : ℝ) 1,
      f c (A+(clamp A B z - A)*u)) * (clamp A B z - A)

private theorem cdf_cont (f : ℝ→ℝ→ℝ) (hf : Continuous f.uncurry) (A B : ℝ) :
    Continuous (cdf f A B).uncurry := by
  have hi : Continuous (Function.uncurry (fun (p : ℝ × ℝ) (u : ℝ) =>
      f p.1 (A+(clamp A B p.2 - A)*u))) := by
    unfold Function.uncurry
    have h₀ : Continuous (fun p : (ℝ×ℝ)×ℝ => clamp A B p.1.2) :=
      (clamp_cont A B).comp (continuous_snd.comp continuous_fst)
    change Continuous (fun p : (ℝ × ℝ) × ℝ =>
      f.uncurry (p.1.1,A+(clamp A B p.1.2 - A)*p.2))
    apply hf.comp
    exact (continuous_fst.comp continuous_fst).prodMk
      (continuous_const.add ((h₀.sub continuous_const).mul continuous_snd))
  exact (continuous_parametric_integral_of_continuous hi isCompact_Icc).mul
    (((clamp_cont A B).comp continuous_snd).sub continuous_const)
private theorem cdf_val (f : ℝ→ℝ→ℝ) (A B c z : ℝ) :
    cdf f A B c z = ∫ x in Icc A (clamp A B z), f c x := by
  have hcl : A ≤ clamp A B z := le_max_left _ _
  by_cases he : clamp A B z = A
  · simp [cdf,he]
  have hp : 0 < clamp A B z - A := sub_pos.mpr (lt_of_le_of_ne hcl (Ne.symm he))
  unfold cdf
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le hcl]
  simp_rw [add_comm A]
  rw [intervalIntegral.integral_comp_mul_add (f := f c) hp.ne' A]
  simp only [mul_one, smul_eq_mul, sub_add_cancel]
  field_simp
  rw [mul_zero,zero_add]

private def centerWeight (f : ℝ→ℝ→ℝ) (A B m : ℝ) (c z : ℝ) : ℝ :=
  max 0 (min 1 (3/2 - 2 * (cdf f A B c z / max m (∫ x in Icc A B, f c x))))

private theorem centerWeight_cont (f : ℝ→ℝ→ℝ) (hf : Continuous f.uncurry)
    (A B : ℝ) {m : ℝ} (hm : 0 < m) : Continuous (centerWeight f A B m).uncurry := by
  have hc := continuous_parametric_integral_of_continuous (μ := volume) hf (isCompact_Icc (a := A) (b := B))
  have hd : Continuous (fun p : ℝ×ℝ => max m (∫ x in Icc A B, f p.1 x)) :=
    continuous_const.max (hc.comp continuous_fst)
  have hq := (cdf_cont f hf A B).div hd (fun p => (hm.trans_le (le_max_left _ _)).ne')
  have hh : Continuous (fun q : ℝ => max 0 (min 1 (3/2-2*q))) := by fun_prop
  exact hh.comp hq

private theorem centerWeight_slice (f : ℝ→ℝ→ℝ) (A B m c : ℝ)
    (h : Continuous (centerWeight f A B m).uncurry) :
    Continuous (centerWeight f A B m c) := by
  have hh : Continuous (fun z : ℝ => (c,z)) := continuous_const.prodMk continuous_id
  have h' : Continuous ((centerWeight f A B m).uncurry ∘ fun z : ℝ => (c,z)) := h.comp hh
  simpa only [Function.comp_def,Function.uncurry] using h'

set_option maxHeartbeats 300000 in
theorem median_exists (hg : Continuous g) (hgz : ∀ u, a ≤ |u| → g u = 0)
    (hn : ∀ u, 0 ≤ g u) {μ : ℝ → ℝ} (hμ : Continuous μ) (hpos : ∀ x, 0 ≤ μ x)
    {t T m : ℝ} (ht : t ≤ T) (ha : 0 ≤ a) (hm : 0 < m)
    (hM : ∀ c ∈ Icc t T, m ≤ M μ c) (r : ℝ) (hr : 0 ≤ r) :
    ∃ mid : ℝ → ℝ, Continuous mid ∧ ∀ c ∈ Icc t T, ∀ y,
      (78/100 : ℝ) * M μ c < band μ c y r → |mid c - y| ≤ r := by
  let A := t-a
  let B := T+a
  have hAB : A ≤ B := by dsimp [A,B]; linarith only [ht,ha]
  let f := density μ
  have hf : Continuous f.uncurry := by unfold f density Function.uncurry; fun_prop
  have hfc (c : ℝ) : Continuous (f c) := (hg.comp (continuous_id.sub continuous_const)).mul hμ
  have hfpos (c x : ℝ) : 0 ≤ f c x := mul_nonneg (hn _) (hpos _)
  have hfint (c : ℝ) : Integrable (f c) := density_integrable hg hgz hμ _
  have hfzero (c : ℝ) (hc : c ∈ Icc t T) (x : ℝ) (hx : x ∉ Icc A B) : f c x = 0 := by
    by_contra hz
    have hab : |x-c| ≤ a := le_of_not_gt (fun h => hz (by change g (x-c)*μ x = 0; rw [hgz _ h.le,zero_mul]))
    obtain ⟨h₁,h₂⟩ := abs_le.mp hab
    exact hx ⟨by dsimp [A]; linarith [hc.1],by dsimp [B]; linarith [hc.2]⟩
  let mass : ℝ → ℝ := fun c => ∫ x in Icc A B, f c x
  have hmass (c : ℝ) (hc : c ∈ Icc t T) : mass c = M μ c :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (hfzero c hc)
  let G := centerWeight f A B m
  have hG : Continuous G.uncurry := centerWeight_cont f hf A B hm
  let mid (c : ℝ) : ℝ := A+∫ z in Icc A B, G c z
  have hmc : Continuous mid :=
    continuous_const.add (continuous_parametric_integral_of_continuous hG isCompact_Icc)
  refine ⟨mid,hmc,?_⟩
  intro c hc y hy
  have hMpos : 0 < M μ c := hm.trans_le (hM c hc)
  have hclip : max m (mass c) = M μ c := by rw [hmass c hc,max_eq_right (hM c hc)]
  have hGc : Continuous (G c) := centerWeight_slice f A B m c hG
  have h := centering (f := f c) (G := G c) (hfc c) (hfint c) (hfpos c) (hfzero c hc) hAB
    (show y-r ≤ y+r by linarith only [hr]) hMpos (hmass c hc) hy hGc
    (fun _ => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)
    (fun z => by
      change max 0 (min 1 (3/2-2*(cdf f A B c z / max m (mass c)))) = _
      rw [hclip,cdf_val])
  change y-r ≤ mid c ∧ mid c ≤ y+r at h
  exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩

end Shift18
