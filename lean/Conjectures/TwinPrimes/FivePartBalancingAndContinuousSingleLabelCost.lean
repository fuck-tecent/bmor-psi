import Mathlib

namespace FiveBalance

def balanced (T : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ x : Fin 5 → ℝ, (∀ i, 0 ≤ x i) → (∑ i, x i) = T →
    (∑ A ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3, g (∑ i ∈ A, x i)) = 0

theorem sum_triples (x : Fin 5 → ℝ) (g : ℝ → ℝ) :
    (∑ A ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3, g (∑ i ∈ A, x i)) =
      g (x 0 + (x 1 + x 2)) + (g (x 0 + (x 1 + x 3)) + (g (x 0 + (x 1 + x 4)) +
      (g (x 0 + (x 2 + x 3)) + (g (x 0 + (x 2 + x 4)) + (g (x 0 + (x 3 + x 4)) +
      (g (x 1 + (x 2 + x 3)) + (g (x 1 + (x 2 + x 4)) + (g (x 1 + (x 3 + x 4)) +
      g (x 2 + (x 3 + x 4)))))))))) := by
  have enum : (Finset.univ : Finset (Fin 5)).powersetCard 3 =
      {{0,1,2}, {0,1,3}, {0,1,4}, {0,2,3}, {0,2,4}, {0,3,4},
       {1,2,3}, {1,2,4}, {1,3,4}, {2,3,4}} := by decide
  rw [enum]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]

theorem split_eq (T : ℝ) (g : ℝ → ℝ) (hT : 0 ≤ T) (h : balanced T g) :
    6 * g T + 4 * g 0 = 0 ∧
      ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u + v ≤ T → g (u+v) + g 0 = g u + g v := by
  have three (u v w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
      (hs : u + (v + w) = T) :
      g T + 2 * (g (u+v) + g (u+w) + g (v+w)) + (g u + g v + g w) = 0 := by
    have hz := h ![u,v,w,0,0] (by intro i; fin_cases i <;> simp [hu,hv,hw])
      (by simpa [Fin.sum_univ_succ] using hs)
    rw [sum_triples] at hz
    simp [hs] at hz
    linarith only [hz]
  have one : 6 * g T + 4 * g 0 = 0 := by
    have hz := three T 0 0 hT le_rfl le_rfl (by simp)
    simp only [add_zero] at hz
    linarith only [hz]
  have two (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = T) :
      g u + g v = g T + g 0 := by
    have hz := three u v 0 hu hv le_rfl (by simpa using hs)
    simp only [add_zero, hs] at hz
    linarith only [one, hz]
  refine ⟨one, ?_⟩
  intro u v hu hv huv
  let w := T - (u + v)
  have hw : 0 ≤ w := sub_nonneg.mpr huv
  have hsum : u + (v + w) = T := by unfold w; ring
  have h₁ := two u (v+w) hu (add_nonneg hv hw) hsum
  have h₂ := two v (u+w) hv (add_nonneg hu hw) (by linarith only [hsum])
  have h₃ := two w (u+v) hw (add_nonneg hu hv) (by linarith only [hsum])
  linarith only [one, h₁, h₂, h₃, three u v w hu hv hw hsum]

theorem affine_balanced (T c : ℝ) : balanced T (fun t => c * (2*t - 6*T/5)) := by
  intro x _ hx
  simp [Fin.sum_univ_succ] at hx
  rw [sum_triples x (fun t => c * (2*t - 6*T/5)), ← hx]
  ring

def domain : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1+z.1}

noncomputable def row (c : ℝ) (z : ℝ × ℝ) := c * (z.2 - 6*z.1/5)

def eligible (f : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn f domain ∧ (∀ z ∈ domain, -1 ≤ f z) ∧
    ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1,
      balanced (a+b) (fun t => f (a,t) + f (b,t))


theorem outer_cont (w : ℝ × ℝ → ℝ)
    (hw : ContinuousOn w {z : ℝ × ℝ | 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1+z.1}) :
    ContinuousOn (fun a : ℝ => ∫ t in (0:ℝ)..(1+a), w (a,t)*t^2*(t-6*a/5))
      (Set.Icc (0:ℝ) 1) := by
  let c := fun a : ℝ => min 1 (max 0 a)
  let P := fun z : ℝ × ℝ => (c z.1, min (1 + c z.1) (max 0 z.2))
  have hc : Continuous (w ∘ P) := by
    apply hw.comp_continuous (by unfold P c; fun_prop)
    intro z
    have h : 0 ≤ c z.1 := le_min zero_le_one (le_max_left _ _)
    exact ⟨h, min_le_left _ _, le_min (add_nonneg zero_le_one h) (le_max_left _ _),
      min_le_left _ _⟩
  let f := fun a t : ℝ => (w ∘ P) (a,t) * t^2 * (t-6*a/5)
  have hf : Continuous (Function.uncurry f) := by
    change Continuous (fun z : ℝ × ℝ => (w ∘ P) z * z.2^2 * (z.2-6*z.1/5))
    exact (hc.mul (continuous_snd.pow 2)).mul (by fun_prop)
  have hi : Continuous (fun a : ℝ => ∫ t in (0:ℝ)..(1+a), f a t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (s := fun a : ℝ => 1+a) hf (by fun_prop)
  apply hi.continuousOn.congr
  intro a ha
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (add_nonneg zero_le_one ha.1)] at ht
  have he : P (a,t) = (a,t) := by
    simp only [P, c, max_eq_right ha.1, min_eq_right ha.2, max_eq_right ht.1,
      min_eq_right ht.2]
  simp only [f, Function.comp_apply, he]

theorem inner_bound (w : ℝ × ℝ → ℝ)
    (hw : ContinuousOn w {z : ℝ × ℝ | 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1+z.1})
    (hb : ∀ z ∈ {z : ℝ × ℝ | 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1+z.1},
      1 ≤ w z ∧ w z ≤ 5/4)
    (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    (1-a)/4 ≤ ∫ t in (0:ℝ)..(1+a), w (a,t)*t^2*(t-6*a/5) := by
  have ha0 : 0 ≤ a := ha.1
  have h1 : 1 ≤ 1+a := le_add_of_nonneg_right ha0
  have h0 : 0 ≤ 1+a := zero_le_one.trans h1
  have hc : ContinuousOn (fun t : ℝ => w (a,t)) (Set.Icc 0 (1+a)) := by
    exact hw.comp (f := fun t : ℝ => (a,t)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨ha.1, ha.2, ht.1, ht.2⟩)
  have h3 : IntervalIntegrable (fun t : ℝ => t^3) MeasureTheory.volume 0 (1+a) :=
    (continuous_id.pow 3).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun t : ℝ => (3*a/2) * t^2) MeasureTheory.volume 0 (1+a) :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _
  calc
    (1-a)/4 ≤ (1+a)^3 * ((1-a)/4) :=
      le_mul_of_one_le_left (div_nonneg (sub_nonneg.mpr ha.2) (by norm_num)) (one_le_pow₀ h1)
    _ = ∫ t in (0:ℝ)..(1+a), t^3 - (3*a/2) * t^2 := by
      rw [intervalIntegral.integral_sub h3 h2, intervalIntegral.integral_const_mul,
        integral_pow, integral_pow]
      norm_num
      ring
    _ ≤ _ := by
      refine intervalIntegral.integral_mono_on h0 (h3.sub h2) ?_ ?_
      · apply ContinuousOn.intervalIntegrable_of_Icc h0
        exact (hc.mul (continuousOn_id.pow 2)).mul (continuousOn_id.sub continuousOn_const)
      · intro t ht
        obtain ⟨hl, hu⟩ := hb (a,t) ⟨ha.1, ha.2, ht.1, ht.2⟩
        have ht0 : 0 ≤ t := ht.1
        have ht3 := mul_le_mul_of_nonneg_right hl (pow_nonneg ht0 3)
        have ht2 := mul_le_mul_of_nonneg_right hu (show 0 ≤ a*t^2 by positivity)
        linarith only [ht3, ht2]

-- An additive residual vanishing at both ends doubles under doubling modulo T.
theorem line_on_interval (T : ℝ) (g : ℝ → ℝ) (hT : 0 < T)
    (hc : ContinuousOn g (Set.Icc 0 T)) (h : balanced T g) :
    ∃ s : ℝ, ∀ t ∈ Set.Icc (0:ℝ) T, g t = s * (t - 3*T/5) := by
  obtain ⟨hp, hsum⟩ := split_eq T g hT.le h
  let s := (g T - g 0) / T
  have hs : s * T = g T - g 0 := div_mul_cancel₀ _ hT.ne'
  let R := fun t => g t - g 0 - s*t
  have hadd : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u+v ≤ T → R (u+v) = R u + R v := by
    intro u v hu hv huv
    dsimp only [R]
    linarith only [hsum u v hu hv huv]
  have hRT : R T = 0 := by dsimp only [R]; linarith only [hs]
  have hrc : ContinuousOn R (Set.Icc 0 T) :=
    (hc.sub continuousOn_const).sub (continuousOn_const.mul continuousOn_id)
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT.le) hrc.abs
  have hpoint : ∃ y ∈ Set.Icc (0:ℝ) T, R y = 2 * R x := by
    rcases le_total (x+x) T with hxx | hxx
    · exact ⟨x+x, ⟨add_nonneg hx.1 hx.1,hxx⟩, by rw [hadd x x hx.1 hx.1 hxx, two_mul]⟩
    · have hl : 0 ≤ T - x := sub_nonneg.mpr hx.2
      have hr : 0 ≤ x + x - T := sub_nonneg.mpr hxx
      refine ⟨x+x-T, ⟨hr,by linarith [hx.2]⟩, ?_⟩
      have h₁ := hadd x (T-x) hx.1 hl (by linarith)
      have h₂ := hadd (x+x-T) (T-x) hr hl (by linarith [hx.2])
      rw [show x+(T-x) = T by ring, hRT] at h₁
      rw [show x+x-T+(T-x) = x by ring] at h₂
      linarith only [h₁,h₂]
  obtain ⟨y,hy,he⟩ := hpoint
  have hm : |R y| ≤ |R x| := hmax hy
  rw [he, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)] at hm
  refine ⟨s, ?_⟩
  intro t ht
  have ht' : |R t| ≤ |R x| := hmax ht
  have hz : R t = 0 := abs_eq_zero.mp (by linarith only [hm,ht',abs_nonneg (R t)])
  dsimp only [R] at hz
  linarith only [hp,hs,hz]

theorem rigid (f : ℝ × ℝ → ℝ) (hf : eligible f) :
    ∃ c ∈ Set.Icc (-1:ℝ) (5/6), Set.EqOn f (row c) domain := by
  obtain ⟨hcont,hbound,hbal⟩ := hf
  have h1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have pair : ∀ a ∈ Set.Icc (0:ℝ) 1, ∃ s : ℝ, ∀ t ∈ Set.Icc (0:ℝ) (a+1),
      f (a,t) + f (1,t) = s * (t - 3*(a+1)/5) := by
    intro a ha
    have hleft : ContinuousOn (fun t => f (a,t)) (Set.Icc (0:ℝ) (a+1)) := by
      apply hcont.comp' (continuousOn_const.prodMk continuousOn_id)
      exact fun t ht => ⟨ha.1,ha.2,ht.1,by dsimp; linarith [ht.2]⟩
    have hright : ContinuousOn (fun t => f (1,t)) (Set.Icc (0:ℝ) (a+1)) := by
      apply hcont.comp' (continuousOn_const.prodMk continuousOn_id)
      exact fun t ht => ⟨h1.1,h1.2,ht.1,by dsimp; linarith [ht.2,ha.2]⟩
    exact line_on_interval (a+1) _ (by linarith [ha.1]) (hleft.add hright) (hbal a ha 1 h1)
  obtain ⟨s₀, hs₀⟩ := pair 1 h1
  let c := s₀/2
  have hrow : ∀ t ∈ Set.Icc (0:ℝ) (1+1), f (1,t) = c*(t-6*1/5) := by
    intro t ht
    dsimp only [c]
    linarith only [hs₀ t ht]
  have he : Set.EqOn f (row c) domain := by
    rintro ⟨a,t⟩ ⟨ha0,ha1,ht0,ht1⟩
    change f (a,t) = c * (t - 6*a/5)
    change 0 ≤ a at ha0
    change a ≤ 1 at ha1
    change 0 ≤ t at ht0
    change t ≤ 1+a at ht1
    by_cases ha : a = 1
    · subst a
      exact hrow t ⟨ht0,ht1⟩
    obtain ⟨s,hs⟩ := pair a ⟨ha0,ha1⟩
    have hdiag := (split_eq (a+a) _ (add_nonneg ha0 ha0)
      (hbal a ⟨ha0,ha1⟩ a ⟨ha0,ha1⟩)).1
    have hzero : (a-1)*(s-2*c) = 0 := by
      linarith only [hdiag, hs (a+a) ⟨by linarith,by linarith⟩, hs 0 ⟨le_rfl,by linarith⟩,
        hrow (a+a) ⟨by linarith,by linarith⟩, hrow 0 ⟨le_rfl,by norm_num⟩]
    have hsc : s = 2*c := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr ha))
    rw [hsc] at hs
    linarith only [hs t ⟨ht0,by linarith⟩, hrow t ⟨ht0,by linarith⟩]
  refine ⟨c, ?_, he⟩
  have hlo : (0,1) ∈ domain := by norm_num [domain]
  have hhi : (1,0) ∈ domain := by norm_num [domain]
  have hl := (hbound _ hlo).trans_eq (he hlo)
  have hh := (hbound _ hhi).trans_eq (he hhi)
  dsimp only [row] at hl hh
  exact ⟨by linarith, by linarith⟩

theorem realize (f : ℝ × ℝ → ℝ) (c : ℝ) (hc : c ∈ Set.Icc (-1:ℝ) (5/6))
    (he : Set.EqOn f (row c) domain) : eligible f := by
  classical
  have hcont : Continuous (row c) := by unfold row; fun_prop
  refine ⟨hcont.continuousOn.congr he, ?_, ?_⟩
  · intro z hz
    rw [he hz]
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hz
    have hi : z.2 - 6*z.1/5 ≤ 1 := by linarith
    have hl : -(6/5 : ℝ) ≤ z.2 - 6*z.1/5 := by linarith
    unfold row
    rcases le_total c 0 with h | h
    · have hu := mul_le_mul_of_nonpos_left hi h
      linarith only [hu,hc.1]
    · have hu := mul_le_mul_of_nonneg_left hl h
      linarith only [hu,hc.2]
  · intro a ha b hb x hx hs
    have hsum := affine_balanced (a+b) c x hx hs
    refine Eq.trans (Finset.sum_congr rfl ?_) hsum
    intro A _
    have h0 : 0 ≤ ∑ i ∈ A, x i := Finset.sum_nonneg fun i _ => hx i
    have ht : (∑ i ∈ A, x i) ≤ a+b := by
      rw [← hs]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun i _ _ => hx i
    have hda : (a, ∑ i ∈ A, x i) ∈ domain :=
      ⟨ha.1,ha.2,h0,by dsimp; linarith [hb.2]⟩
    have hdb : (b, ∑ i ∈ A, x i) ∈ domain :=
      ⟨hb.1,hb.2,h0,by dsimp; linarith [ha.2]⟩
    dsimp only
    rw [he hda,he hdb]
    dsimp only [row]
    ring

noncomputable def fee (w f : ℝ × ℝ → ℝ) :=
  ∫ a in (0:ℝ)..1, ∫ t in (0:ℝ)..(1+a), w (a,t)*t^2*f (a,t)

noncomputable def baseCost (w : ℝ × ℝ → ℝ) :=
  ∫ a in (0:ℝ)..1, ∫ t in (0:ℝ)..(1+a), w (a,t)*t^2*(t-6*a/5)

theorem fee_formula (w f : ℝ × ℝ → ℝ) (c : ℝ) (he : Set.EqOn f (row c) domain) :
    fee w f = c * baseCost w := by
  unfold fee baseCost
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro a ha
  rw [Set.uIcc_of_le zero_le_one] at ha
  change (∫ t in (0:ℝ)..(1+a), w (a,t)*t^2*f (a,t)) =
    c * ∫ t in (0:ℝ)..(1+a), w (a,t)*t^2*(t-6*a/5)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (add_nonneg zero_le_one ha.1)] at ht
  have hm : (a,t) ∈ domain := ⟨ha.1,ha.2,ht.1,ht.2⟩
  dsimp only
  rw [he hm]
  dsimp only [row]
  ring

theorem cost_pos (w : ℝ × ℝ → ℝ) (hw : ContinuousOn w domain)
    (hb : ∀ z ∈ domain, 1 ≤ w z ∧ w z ≤ 5/4) : 0 < baseCost w := by
  apply intervalIntegral.integral_pos zero_lt_one (outer_cont w hw)
  · intro a ha
    exact le_trans (div_nonneg (sub_nonneg.mpr ha.2) (by norm_num))
      (inner_bound w hw hb a ⟨ha.1.le,ha.2⟩)
  · refine ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
    exact lt_of_lt_of_le (by norm_num : (0:ℝ) < (1-0)/4)
      (inner_bound w hw hb 0 ⟨le_rfl,zero_le_one⟩)

theorem optimal (w : ℝ × ℝ → ℝ) (hw : ContinuousOn w domain)
    (hb : ∀ z ∈ domain, 1 ≤ w z ∧ w z ≤ 5/4) :
    eligible (row (-1)) ∧ ∀ f, eligible f →
      fee w (row (-1)) ≤ fee w f ∧ (fee w (row (-1)) = fee w f ↔ Set.EqOn f (row (-1)) domain) := by
  have hr : Set.EqOn (row (-1)) (row (-1)) domain := fun _ _ => rfl
  refine ⟨realize _ (-1) (by norm_num) hr, ?_⟩
  intro f hf
  obtain ⟨c,hc,he⟩ := rigid _ hf
  have hp := cost_pos w hw hb
  rw [fee_formula w _ _ hr]
  constructor
  · rw [fee_formula w _ c he]
    exact mul_le_mul_of_nonneg_right hc.1 hp.le
  constructor
  · intro h
    rw [fee_formula w _ c he] at h
    have heq : -1 = c := mul_right_cancel₀ hp.ne' h
    rw [heq]
    exact he
  · intro heq
    exact (fee_formula w f (-1) heq).symm

end FiveBalance

open FiveBalance

theorem Conjectures.TwinPrimes.FivePartBalancingAndContinuousSingleLabelCost : (by
  classical
  exact
    let D := {z : ℝ × ℝ | 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1+z.1}
    let ok := fun f : ℝ × ℝ → ℝ =>
     ContinuousOn f D ∧ (∀ z ∈ D, -1 ≤ f z) ∧
     ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1, ∀ x : Fin 5 → ℝ, (∀ i, 0 ≤ x i) → (∑ i, x i) = a+b →
     (∑ A ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3, (f (a,∑ i ∈ A, x i)+f (b,∑ i ∈ A, x i)))=0
    let F := fun (c : ℝ) (z : ℝ × ℝ) => c*(z.2-6*z.1/5)
    let cost := fun w f : ℝ × ℝ → ℝ => ∫ a in (0:ℝ)..1, ∫ t in (0:ℝ)..(1+a), w (a,t)*t^2*f (a,t)
    (∀ f, ok f ↔ ∃ c ∈ Set.Icc (-1:ℝ) (5/6), Set.EqOn f (F c) D) ∧
    ∀ w : ℝ × ℝ → ℝ, ContinuousOn w D → (∀ z ∈ D, 1 ≤ w z ∧ w z ≤ 5/4) →
    ok (F (-1)) ∧ ∀ f, ok f → cost w (F (-1)) ≤ cost w f ∧ (cost w (F (-1)) = cost w f ↔ Set.EqOn f (F (-1)) D)) := by
  classical
  intro D ok F cost
  change (∀ f, eligible f ↔ ∃ c ∈ Set.Icc (-1:ℝ) (5/6), Set.EqOn f (row c) domain) ∧ _
  constructor
  · exact fun f => ⟨rigid f, fun ⟨c,hc,he⟩ => realize f c hc he⟩
  · exact optimal
