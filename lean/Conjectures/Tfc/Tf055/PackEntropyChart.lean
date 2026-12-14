import Conjectures.Tfc.Tf051.Variational

-- Conjectures.Tfc.Tf055.LocalChart
section UnitConjecturesTfcTf055LocalChart
open MeasureTheory Set Filter Topology TfcTf000 Tf051Proof
namespace TF55

variable {N : ℕ} {p t₀ : ℝ} {f : Profile N} {T : ℝ → ℝ} {F : ℝ → Profile N}

def LocalChart (p t₀ : ℝ) (f : Profile N) (T : ℝ → ℝ) (F : ℝ → Profile N) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ e d : ℝ, 0 < e ∧ 0 < d ∧ ∀ t : ℝ, 0 < t → |t-t₀| < d →
    ∀ g : Profile N, Champion p t g → massL2 (g-f) < e →
      ∃ s : ℝ, |s| < r ∧ T s = t ∧ g =ᵐ[volume] F s

def ChartUnique (p t₀ : ℝ) (f : Profile N) : Prop :=
  ∃ e d : ℝ, 0 < e ∧ 0 < d ∧ ∀ t : ℝ, 0 < t → |t-t₀| < d →
    ∀ g h : Profile N, Champion p t g → Champion p t h → massL2 (g-f) < e →
      massL2 (h-f) < e → g =ᵐ[volume] h

private theorem interval {P : ℝ → Prop} (h : ∀ᶠ s in 𝓝 0, P s) :
    ∃ r : ℝ, 0 < r ∧ ∀ s ∈ Ioo (-r) r, P s := by
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨r,hr,fun s hsr => hs ?_⟩
  rw [Real.dist_eq,sub_zero]
  exact abs_lt.mpr hsr

-- Equality at two points forces an interval of constancy, hence by the
-- analytic identity theorem constancy near the origin.
theorem chartStrict (ha : AnalyticAt ℝ T 0) (hd : ∀ᶠ s in 𝓝 0, deriv T s ≤ 0)
    (hn : ¬ ∀ᶠ s in 𝓝 0, T s = T 0) : ∃ r : ℝ, 0 < r ∧ StrictAntiOn T (Ioo (-r) r) := by
  obtain ⟨r,hr,h⟩ := interval (ha.eventually_analyticAt.and hd)
  have ht : AnalyticOnNhd ℝ T (Ioo (-r) r) := fun s hs => (h s hs).1
  have hm : AntitoneOn T (Ioo (-r) r) :=
    antitoneOn_of_deriv_nonpos (convex_Ioo _ _) ht.differentiableOn.continuousOn
      (ht.differentiableOn.mono interior_subset) (fun s hs => (h s (interior_subset hs)).2)
  refine ⟨r,hr,?_⟩
  intro x hx y hy hxy
  apply lt_of_le_of_ne (hm hx hy hxy.le)
  intro he
  obtain ⟨z,hxz,hzy⟩ := exists_between hxy
  have hz : z ∈ Ioo (-r) r := ⟨hx.1.trans hxz,hzy.trans hy.2⟩
  have hc : T =ᶠ[𝓝 z] fun _ => T x := by
    filter_upwards [Ioo_mem_nhds hxz hzy] with w hw
    have hw' : w ∈ Ioo (-r) r := ⟨hx.1.trans hw.1,hw.2.trans hy.2⟩
    exact le_antisymm (hm hx hw' hw.1.le) (he.symm.le.trans (hm hw' hy hw.2.le))
  have hall := ht.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_Ioo hz hc
  apply hn
  have h0 : (0:ℝ) ∈ Ioo (-r) r := ⟨neg_neg_of_pos hr,hr⟩
  filter_upwards [Ioo_mem_nhds h0.1 h0.2] with w hw
  exact (hall hw).trans (hall h0).symm

theorem LocalChart.unique (hc : LocalChart p t₀ f T F) {r : ℝ} (hr : 0 < r)
    (he : ∀ s ∈ Ioo (-r) r, ∀ u ∈ Ioo (-r) r, T s = T u → F s =ᵐ[volume] F u) :
    ChartUnique p t₀ f := by
  obtain ⟨e,d,he',hd,h⟩ := hc r hr
  refine ⟨e,d,he',hd,?_⟩
  intro t ht ht' g k hg hk eg ek
  obtain ⟨s,hs,ts,gs⟩ := h t ht ht' g hg eg
  obtain ⟨u,hu,tu,ku⟩ := h t ht ht' k hk ek
  exact gs.trans ((he s (abs_lt.mp hs) u (abs_lt.mp hu) (ts.trans tu.symm)).trans ku.symm)

theorem chartMonotone (hc : LocalChart p t₀ f T F) {r : ℝ} (hr : 0 < r)
    (hm : StrictMonoOn T (Ioo (-r) r) ∨ StrictAntiOn T (Ioo (-r) r)) :
    ChartUnique p t₀ f := by
  have hi : InjOn T (Ioo (-r) r) := hm.elim (fun h => h.injOn) (fun h => h.injOn)
  refine hc.unique hr ?_
  intro s hs u hu e
  exact Filter.EventuallyEq.of_eq (congrArg F (hi hs hu e))

theorem chartIsolate (hc : LocalChart p t₀ f T F) (ha : AnalyticAt ℝ T 0)
    (hd : ∀ᶠ s in 𝓝 0, deriv T s ≤ 0)
    (hconst : (∀ᶠ s in 𝓝 0, T s = T 0) → ∀ᶠ s in 𝓝 0, F s =ᵐ[volume] f) :
    ChartUnique p t₀ f := by
  by_cases hn : ∀ᶠ s in 𝓝 0, T s = T 0
  · obtain ⟨r,hr,he⟩ := interval (hconst hn)
    exact hc.unique hr fun s hs u hu _ => (he s hs).trans (he u hu).symm
  obtain ⟨r,hr,hm⟩ := chartStrict ha hd hn
  exact chartMonotone hc hr (.inr hm)

end TF55
end UnitConjecturesTfcTf055LocalChart

-- Conjectures.Tfc.Tf055.BadSeq
section UnitConjecturesTfcTf055BadSeq
open MeasureTheory Set Filter Topology TfcTf000 Tf051Proof
namespace TF55

theorem badSeq {N : ℕ} {p t : ℝ} {f : Profile N} (h : ¬ ChartUnique p t f) :
    ∃ (u : ℕ → ℝ) (g : Bool → ℕ → Profile N), (∀ i, 0 < u i) ∧ Tendsto u atTop (𝓝 t) ∧
      (∀ b i, Champion p (u i) (g b i)) ∧ (∀ i, ¬ g false i =ᵐ[volume] g true i) ∧
      ∀ b, Tendsto (fun i => massL2 (g b i-f)) atTop (𝓝 0) := by
  classical
  let e := fun i : ℕ => 1/((i:ℝ)+1)
  have ep (i : ℕ) : 0 < e i := by unfold e; positivity
  have te : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pick (i : ℕ) : ∃ (a : ℝ) (g : Bool → Profile N),
      0 < a ∧ |a-t| < e i ∧ (∀ b, Champion p a (g b)) ∧
      (¬ g false =ᵐ[volume] g true) ∧ ∀ b, massL2 (g b-f) < e i := by
    by_contra hn
    apply h
    refine ⟨e i,e i,ep i,ep i,?_⟩
    intro a ha da v w hv hw iv iw
    by_contra ne
    exact hn ⟨a,(fun b => if b then w else v),ha,da,
      (by intro b;cases b;exact hv;exact hw),ne,(by intro b;cases b;exact iv;exact iw)⟩
  choose u g hup hud hchamp hne hmass using pick
  refine ⟨u,fun b i => g i b,hup,?_,fun b i => hchamp i b,hne,?_⟩
  · refine Metric.tendsto_nhds.mpr fun δ hd => ?_
    filter_upwards [te.eventually_lt_const hd] with i hi
    rw [Real.dist_eq]
    exact (hud i).trans hi
  intro b
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds te
    (fun _ => massL2_nonneg _) (fun i => (hmass i b).le)

variable {T : ℝ → ℝ}

-- One-sided order separates the two sides of a nonconstant analytic germ.
-- Adapted from Tf055.EntropyChart.orderedInj.
private theorem germInj (ha : AnalyticAt ℝ T 0)
    (hn : ¬ ∀ᶠ s in 𝓝 0, T s = T 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y : ℝ, |x| < r → |y| < r →
      (T x - T 0)*x ≤ 0 → (T y - T 0)*y ≤ 0 → T x = T y → x = y := by
  rcases ha.deriv.eventually_eq_zero_or_eventually_ne_zero with hd|hd
  · obtain ⟨r,hr,hm⟩ := chartStrict ha (hd.mono fun _ hx => hx.le) hn
    exact ⟨r,hr,fun _ _ hx hy _ _ he => hm.injOn (abs_lt.mp hx) (abs_lt.mp hy) he⟩
  have hne : ∀ᶠ s in 𝓝[≠] (0:ℝ), T s ≠ T 0 :=
    (ha.eventually_eq_or_eventually_ne (analyticAt_const (v := T 0))).resolve_left hn
  have he := ha.eventually_continuousAt.and (eventually_nhdsWithin_iff.mp (hd.and hne))
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff.mp he
  have hs' (x : ℝ) (hx : x ∈ Ioo (-r) r) := hs (y := x) (by
    rw [Real.dist_eq,sub_zero]
    exact abs_lt.mpr hx)
  have aux (x y : ℝ) (hx : |x| < r) (hy : |y| < r)
      (ax : (T x - T 0)*x ≤ 0) (ay : (T y - T 0)*y ≤ 0)
      (heq : T x = T y) (hxy : x < y) : False := by
    have hsub : Icc x y ⊆ Ioo (-r) r := fun _ h =>
      ⟨(abs_lt.mp hx).1.trans_le h.1,h.2.trans_lt (abs_lt.mp hy).2⟩
    have hct : ContinuousOn T (Icc x y) := fun z hz => (hs' z (hsub hz)).1.continuousWithinAt
    obtain ⟨z,hz,hzero⟩ := exists_deriv_eq_zero hxy hct heq
    have hz' : z = 0 := by
      by_contra h
      exact ((hs' z (hsub (Ioo_subset_Icc_self hz))).2 h).1 hzero
    rw [hz'] at hz
    have tx : T x - T 0 ≠ 0 := sub_ne_zero.mpr
      ((hs' x (abs_lt.mp hx)).2 hz.1.ne).2
    rw [← heq] at ay
    rcases tx.lt_or_gt with h|h
    · exact (mul_pos_of_neg_of_neg h hz.1).not_ge ax
    · exact (mul_pos h hz.2).not_ge ay
  refine ⟨r,hr,?_⟩
  intro x y hx hy ax ay h
  exact le_antisymm (le_of_not_gt (aux y x hy hx ay ax h.symm))
    (le_of_not_gt (aux x y hx hy ax ay h))

theorem analyticZero {s u : ℕ → ℝ} (ha : AnalyticAt ℝ T 0) (h0 : T 0 = 0)
    (ts : Tendsto s atTop (𝓝 0)) (tu : Tendsto u atTop (𝓝 0))
    (he : ∀ᶠ i in atTop, s i ≠ u i ∧ T (s i)=T (u i) ∧ T (s i)*s i≤0 ∧ T (u i)*u i≤0) :
    ∀ᶠ a in 𝓝 0, T a = 0 := by
  by_contra hn
  obtain ⟨r,hr,hi⟩ := germInj ha (by simpa only [h0] using hn)
  have ht : (0:ℝ) ∈ Ioo (-r) r := ⟨neg_neg_of_pos hr,hr⟩
  obtain ⟨i,⟨hne,heq,hx,hy⟩,hs,hu⟩ :=
    (he.and ((ts.eventually (Ioo_mem_nhds ht.1 ht.2)).and
      (tu.eventually (Ioo_mem_nhds ht.1 ht.2)))).exists
  exact hne (hi _ _ (abs_lt.mpr hs) (abs_lt.mpr hu)
    (by simpa only [h0,sub_zero] using hx) (by simpa only [h0,sub_zero] using hy) heq)

end TF55
end UnitConjecturesTfcTf055BadSeq

-- Conjectures.Tfc.Tf055.EntropyChart
section UnitConjecturesTfcTf055EntropyChart
open MeasureTheory Set Filter Topology TfcTf000 Tf051Proof
namespace TF55

variable {N : ℕ} {p t₀ : ℝ} {f : Profile N} {T : ℝ → ℝ}

def EntropyChart (p t₀ : ℝ) (f : Profile N) (T : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ e d : ℝ, 0 < e ∧ 0 < d ∧ ∀ t : ℝ, 0 < t → |t-t₀| < d →
    (∀ g : Profile N, Champion p t g → massL2 (g-f) < e →
      |entropy g - entropy f| < r ∧ T (entropy g - entropy f) = t) ∧
    (∀ g h : Profile N, Champion p t g → Champion p t h → massL2 (g-f) < e →
      massL2 (h-f) < e → entropy g = entropy h → g =ᵐ[volume] h)

theorem entropyOrder {t : ℝ} {g : Profile N} (hp : 1 < p) (ht₀ : 0 < t₀) (ht : 0 < t)
    (hf : Champion p t₀ f) (hg : Champion p t g) :
    (t-t₀)*(entropy g-entropy f) ≤ 0 := by
  have a := hf.win g (hg.toBase.raw hp) (fun _ => hg.proper ht.ne')
  have b := hg.win f (hf.toBase.raw hp) (fun _ => hf.proper ht₀.ne')
  rw [hg.toBase.objective_unit hg.mass] at a
  rw [hf.toBase.objective_unit hf.mass] at b
  unfold J at a b
  linarith only [a,b]

private theorem orderedInj (ha : AnalyticAt ℝ T 0)
    (hn : ¬ ∀ᶠ s in 𝓝 0, T s = T 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y : ℝ, |x| < r → |y| < r →
      (T x - T 0)*x ≤ 0 → (T y - T 0)*y ≤ 0 → T x = T y → x = y := by
  rcases ha.deriv.eventually_eq_zero_or_eventually_ne_zero with hd|hd
  · obtain ⟨r,hr,hm⟩ := chartStrict ha (hd.mono fun _ hx => hx.le) hn
    exact ⟨r,hr,fun _ _ hx hy _ _ he => hm.injOn (abs_lt.mp hx) (abs_lt.mp hy) he⟩
  have hne : ∀ᶠ s in 𝓝[≠] (0:ℝ), T s ≠ T 0 :=
    (ha.eventually_eq_or_eventually_ne (analyticAt_const (v := T 0))).resolve_left hn
  have he := ha.eventually_continuousAt.and (eventually_nhdsWithin_iff.mp (hd.and hne))
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff.mp he
  have hs' (x : ℝ) (hx : x ∈ Ioo (-r) r) := hs (y := x) (by
    rw [Real.dist_eq,sub_zero]
    exact abs_lt.mpr hx)
  have aux (x y : ℝ) (hx : |x| < r) (hy : |y| < r)
      (ax : (T x - T 0)*x ≤ 0) (ay : (T y - T 0)*y ≤ 0)
      (heq : T x = T y) (hxy : x < y) : False := by
    have hsub : Icc x y ⊆ Ioo (-r) r := fun _ h =>
      ⟨(abs_lt.mp hx).1.trans_le h.1,h.2.trans_lt (abs_lt.mp hy).2⟩
    have hct : ContinuousOn T (Icc x y) := fun z hz => (hs' z (hsub hz)).1.continuousWithinAt
    obtain ⟨z,hz,hzero⟩ := exists_deriv_eq_zero hxy hct heq
    have hz' : z = 0 := by
      by_contra h
      exact ((hs' z (hsub (Ioo_subset_Icc_self hz))).2 h).1 hzero
    rw [hz'] at hz
    have tx : T x - T 0 ≠ 0 := sub_ne_zero.mpr
      ((hs' x (abs_lt.mp hx)).2 hz.1.ne).2
    rw [← heq] at ay
    rcases tx.lt_or_gt with h|h
    · exact (mul_pos_of_neg_of_neg h hz.1).not_ge ax
    · exact (mul_pos h hz.2).not_ge ay
  refine ⟨r,hr,?_⟩
  intro x y hx hy ax ay h
  exact le_antisymm (le_of_not_gt (aux y x hy hx ay ax h.symm))
    (le_of_not_gt (aux x y hx hy ax ay h))

theorem entropyUnique (hp : 1 < p) (ht : 0 < t₀) (hf : Champion p t₀ f)
    (hc : EntropyChart p t₀ f T) (ha : AnalyticAt ℝ T 0) (h0 : T 0 = t₀)
    (hn : ¬ ∀ᶠ s in 𝓝 0, T s = T 0) : ChartUnique p t₀ f := by
  obtain ⟨r,hr,hi⟩ := orderedInj ha hn
  obtain ⟨e,d,he,hd,hw⟩ := hc r hr
  refine ⟨e,d,he,hd,?_⟩
  intro t ht' hdt g h hg hh eg eh
  obtain ⟨hb,hu⟩ := hw t ht' hdt
  obtain ⟨ag,tg⟩ := hb g hg eg
  obtain ⟨ah,th⟩ := hb h hh eh
  apply hu g h hg hh eg eh
  apply sub_left_inj.mp
  exact hi _ _ ag ah (by rw [tg,h0]; exact entropyOrder hp ht ht' hf hg)
    (by rw [th,h0]; exact entropyOrder hp ht ht' hf hh) (tg.trans th.symm)

end TF55
end UnitConjecturesTfcTf055EntropyChart
