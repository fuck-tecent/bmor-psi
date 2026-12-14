import Conjectures.Tfc.Tf039.CriticalAlphaZeroFullM1FinitePart20261013
import Conjectures.Tfc.Tf039.P2MassHeightBasics
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.TF039RoughHeightInverse20261016

theorem heightMass_strict_below_one {N : ℕ} {rho : Profile N}
    (hrho : CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity rho)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (haOne : P2Mass.heightMass rho a < 1) :
    P2Mass.heightMass rho a < P2Mass.heightMass rho b := by
  have hInt : Integrable rho (lebesgue N) := memLp_one_iff_integrable.mp hrho.memLp_one
  have hb : 0 ≤ b := ha.trans hab.le
  have hMono : P2Mass.heightMass rho a ≤ P2Mass.heightMass rho b :=
    (P2Mass.heightMass_monoOn hInt) ha hb hab.le
  by_contra hnot
  have hEqMass : P2Mass.heightMass rho a = P2Mass.heightMass rho b :=
    le_antisymm hMono (le_of_not_gt hnot)
  have hEqAE : P2Mass.clippedDensity rho a =ᵐ[lebesgue N]
      P2Mass.clippedDensity rho b := by
    apply (integral_eq_iff_of_ae_le
      (P2Mass.clippedDensity_integrable hInt ha)
      (P2Mass.clippedDensity_integrable hInt hb) ?_).mp
    · exact hEqMass
    · exact Eventually.of_forall fun x => min_le_min_left (rho x) hab.le
  have hLe : ∀ᵐ x ∂lebesgue N, rho x ≤ a := by
    filter_upwards [hEqAE] with x hx
    by_contra hnotLe
    have hax : a < rho x := lt_of_not_ge hnotLe
    have haxEq : min (rho x) a = a := min_eq_right hax.le
    have hStrict : a < min (rho x) b := lt_min hax hab
    exact (ne_of_lt hStrict) (haxEq.symm.trans hx)
  have hClipAE : P2Mass.clippedDensity rho a =ᵐ[lebesgue N] rho := by
    filter_upwards [hLe] with x hx
    exact min_eq_left hx
  have hOne : P2Mass.heightMass rho a = 1 := by
    calc
      P2Mass.heightMass rho a = ∫ x, rho x ∂lebesgue N :=
        integral_congr_ae hClipAE
      _ = 1 := hrho.mass
  exact (ne_of_lt haOne) hOne

theorem heightMass_tendsto_one_atTop {N : ℕ} {rho : Profile N}
    (hrho : CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity rho) :
    Filter.Tendsto (P2Mass.heightMass rho) Filter.atTop (nhds 1) := by
  have hInt : Integrable rho (lebesgue N) := memLp_one_iff_integrable.mp hrho.memLp_one
  have hMeas : ∀ᶠ h : ℝ in atTop,
      AEStronglyMeasurable (P2Mass.clippedDensity rho h) (lebesgue N) :=
    Eventually.of_forall fun h => P2Mass.clippedDensity_measurable hInt.1 h
  have hBound : ∀ᶠ h : ℝ in atTop, ∀ᵐ x ∂lebesgue N,
      ‖P2Mass.clippedDensity rho h x‖ ≤ ‖rho x‖ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with h hh
    exact Eventually.of_forall fun x => P2Mass.norm_min_le hh
  have hPoint : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun h : ℝ => P2Mass.clippedDensity rho h x) atTop (𝓝 (rho x)) := by
    apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (rho x)] with h hh
    exact (min_eq_left hh).symm
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    (l := (atTop : Filter ℝ)) (μ := lebesgue N) (fun x => ‖rho x‖)
    hMeas hBound hInt.norm hPoint
  change Tendsto (fun h : ℝ => ∫ x, P2Mass.clippedDensity rho h x ∂lebesgue N)
    atTop (𝓝 1)
  simpa only [hrho.mass] using hDCT

theorem exists_unique_height_of_unitDensity {N : ℕ} {rho : Profile N}
    (hrho : CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity rho)
    {s : ℝ} (hs : s ∈ Set.Ico 0 1) :
    ∃! h : ℝ, 0 ≤ h ∧ P2Mass.heightMass rho h = s := by
  have hInt : Integrable rho (lebesgue N) := memLp_one_iff_integrable.mp hrho.memLp_one
  have hZero : P2Mass.heightMass rho 0 = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hrho.nonnegative] with x hx
    exact min_eq_right hx
  have hEventually : ∀ᶠ b : ℝ in atTop, 0 ≤ b ∧ s < P2Mass.heightMass rho b := by
    filter_upwards [eventually_ge_atTop (0 : ℝ),
      (heightMass_tendsto_one_atTop hrho).eventually (Ioi_mem_nhds hs.2)]
      with b hb hbs
    exact ⟨hb, hbs⟩
  obtain ⟨b, hb, hbs⟩ := hEventually.exists
  have hCont : ContinuousOn (P2Mass.heightMass rho) (Icc 0 b) :=
    (P2Mass.heightMass_continuousOn hInt).mono (fun _ hx => hx.1)
  have hIV := intermediate_value_Icc hb hCont
  rw [hZero] at hIV
  obtain ⟨h, hh, hValue⟩ := hIV ⟨hs.1, hbs.le⟩
  refine ⟨h, ⟨hh.1, hValue⟩, ?_⟩
  intro h' hh'
  rcases lt_trichotomy h h' with hlt | heq | hgt
  · have hStrict := heightMass_strict_below_one hrho hh.1 hlt (by rw [hValue]; exact hs.2)
    exact False.elim ((not_lt_of_ge (by rw [hValue, hh'.2])) hStrict)
  · exact heq.symm
  · have hStrict := heightMass_strict_below_one hrho hh'.1 hgt (by rw [hh'.2]; exact hs.2)
    exact False.elim ((not_lt_of_ge (by rw [hValue, hh'.2])) hStrict)



/- Append inside TfcTf000.TF039RoughHeightInverse20261016 after the first three heads. -/

def roughHeight {N : ℕ} (rho : Profile N) (s : ℝ) : ℝ :=
  Function.invFunOn (P2Mass.heightMass rho) (Set.Ici 0) s

theorem roughHeight_spec {N : ℕ} {rho : Profile N}
    (hrho : CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity rho)
    {s : ℝ} (hs : s ∈ Set.Ico 0 1) :
    0 ≤ roughHeight rho s ∧ P2Mass.heightMass rho (roughHeight rho s) = s := by
  obtain ⟨h, hh, _⟩ := exists_unique_height_of_unitDensity hrho hs
  have hw : ∃ h ∈ Set.Ici (0 : ℝ), P2Mass.heightMass rho h = s :=
    ⟨h, hh.1, hh.2⟩
  exact ⟨Function.invFunOn_mem hw, Function.invFunOn_eq hw⟩

theorem roughHeight_zero {N : ℕ} {rho : Profile N}
    (hrho : CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity rho) :
    roughHeight rho 0 = 0 := by
  have hs0 : (0 : ℝ) ∈ Set.Ico 0 1 := by norm_num
  obtain ⟨h, _, hunique⟩ := exists_unique_height_of_unitDensity hrho hs0
  have hzero : P2Mass.heightMass rho 0 = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hrho.nonnegative] with x hx
    exact min_eq_right hx
  exact (hunique _ (roughHeight_spec hrho hs0)).trans
    (hunique 0 ⟨le_rfl, hzero⟩).symm

theorem roughHeight_strictMonoOn {N : ℕ} {rho : Profile N}
    (hrho : CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity rho) :
    StrictMonoOn (roughHeight rho) (Set.Ico 0 1) := by
  have hInt : Integrable rho (lebesgue N) := memLp_one_iff_integrable.mp hrho.memLp_one
  intro s hs t ht hst
  obtain ⟨hsNonneg, hsValue⟩ := roughHeight_spec hrho hs
  obtain ⟨htNonneg, htValue⟩ := roughHeight_spec hrho ht
  by_contra hnot
  have hrev : roughHeight rho t ≤ roughHeight rho s := le_of_not_gt hnot
  have hle := (P2Mass.heightMass_monoOn hInt) htNonneg hsNonneg hrev
  rw [htValue, hsValue] at hle
  exact (not_le_of_gt hst) hle



private theorem heightMass_concaveOn {N : ℕ} {rho : Profile N}
    (hInt : Integrable rho (lebesgue N)) :
    ConcaveOn ℝ (Set.Ici 0) (P2Mass.heightMass rho) := by
  refine ⟨convex_Ici (0 : ℝ), ?_⟩
  intro u hu v hv p q hp hq hpq
  have hmix : 0 ≤ p * u + q * v := by
    exact add_nonneg (mul_nonneg hp hu) (mul_nonneg hq hv)
  have hIu := P2Mass.clippedDensity_integrable hInt hu
  have hIv := P2Mass.clippedDensity_integrable hInt hv
  have hImix := P2Mass.clippedDensity_integrable hInt hmix
  have hIleft : Integrable
      (fun x => p * min (rho x) u + q * min (rho x) v) (lebesgue N) :=
    (hIu.const_mul p).add (hIv.const_mul q)
  have hpoint (x : Space N) :
      p * min (rho x) u + q * min (rho x) v ≤
        min (rho x) (p * u + q * v) := by
    apply le_min
    · calc
        p * min (rho x) u + q * min (rho x) v ≤
            p * rho x + q * rho x := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left (min_le_left _ _) hp)
            (mul_le_mul_of_nonneg_left (min_le_left _ _) hq)
        _ = rho x := by rw [← add_mul, hpq, one_mul]
    · exact add_le_add
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hp)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hq)
  have hle := integral_mono hIleft hImix hpoint
  change (∫ x, p * P2Mass.clippedDensity rho u x +
      q * P2Mass.clippedDensity rho v x ∂lebesgue N) ≤
    (∫ x, P2Mass.clippedDensity rho (p * u + q * v) x ∂lebesgue N) at hle
  rw [integral_add (hIu.const_mul p) (hIv.const_mul q),
    integral_const_mul, integral_const_mul] at hle
  simpa only [P2Mass.heightMass, P2Mass.clippedDensity, smul_eq_mul] using hle

theorem roughHeight_convexOn {N : ℕ} {rho : Profile N}
    (hrho : CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity rho) :
    ConvexOn ℝ (Set.Ico 0 1) (roughHeight rho) := by
  have hInt : Integrable rho (lebesgue N) := memLp_one_iff_integrable.mp hrho.memLp_one
  have hConc := heightMass_concaveOn hInt
  refine ⟨convex_Ico (0 : ℝ) 1, ?_⟩
  intro s hs t ht p q hp hq hpq
  have hst : p • s + q • t ∈ Set.Ico (0 : ℝ) 1 :=
    (convex_Ico (0 : ℝ) 1) hs ht hp hq hpq
  obtain ⟨hs0, hsA⟩ := roughHeight_spec hrho hs
  obtain ⟨ht0, htA⟩ := roughHeight_spec hrho ht
  obtain ⟨hst0, hstA⟩ := roughHeight_spec hrho hst
  have hz0 : 0 ≤ p * roughHeight rho s + q * roughHeight rho t := by
    exact add_nonneg (mul_nonneg hp hs0) (mul_nonneg hq ht0)
  have hconcRaw := hConc.2 hs0 ht0 hp hq hpq
  have hconcBound : p * s + q * t ≤
      P2Mass.heightMass rho (p * roughHeight rho s + q * roughHeight rho t) := by
    simpa only [smul_eq_mul, hsA, htA] using hconcRaw
  have hzMax : p * roughHeight rho s + q * roughHeight rho t ≤
      max (roughHeight rho s) (roughHeight rho t) := by
    calc
      p * roughHeight rho s + q * roughHeight rho t ≤
          p * max (roughHeight rho s) (roughHeight rho t) +
            q * max (roughHeight rho s) (roughHeight rho t) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hp)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hq)
      _ = max (roughHeight rho s) (roughHeight rho t) := by
        rw [← add_mul, hpq, one_mul]
  have hMax0 : 0 ≤ max (roughHeight rho s) (roughHeight rho t) :=
    hs0.trans (le_max_left _ _)
  have hMaxOne : P2Mass.heightMass rho
      (max (roughHeight rho s) (roughHeight rho t)) < 1 := by
    rcases le_total (roughHeight rho s) (roughHeight rho t) with hle | hle
    · rw [max_eq_right hle, htA]
      exact ht.2
    · rw [max_eq_left hle, hsA]
      exact hs.2
  have hzOne : P2Mass.heightMass rho
      (p * roughHeight rho s + q * roughHeight rho t) < 1 :=
    ((P2Mass.heightMass_monoOn hInt) hz0 hMax0 hzMax).trans_lt hMaxOne
  have hdesired : roughHeight rho (p * s + q * t) ≤
      p * roughHeight rho s + q * roughHeight rho t := by
    by_contra hnot
    have hlt : p * roughHeight rho s + q * roughHeight rho t <
        roughHeight rho (p * s + q * t) := lt_of_not_ge hnot
    have hstrict := heightMass_strict_below_one hrho hz0 hlt hzOne
    have hstA' : P2Mass.heightMass rho (roughHeight rho (p * s + q * t)) =
        p * s + q * t := by simpa only [smul_eq_mul] using hstA
    rw [hstA'] at hstrict
    exact (not_lt_of_ge hconcBound) hstrict
  simpa only [smul_eq_mul] using hdesired

/- Append after convex-fragment-v1.lean, inside frozen namespace. -/

theorem roughHeight_continuousOn {N : ℕ} {rho : Profile N}
    (hrho : CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity rho) :
    ContinuousOn (roughHeight rho) (Set.Ico 0 1) := by
  have hInt : Integrable rho (lebesgue N) := memLp_one_iff_integrable.mp hrho.memLp_one
  have hConv := roughHeight_convexOn hrho
  intro s hs
  by_cases hs0 : s = 0
  · subst s
    have hzero := roughHeight_zero hrho
    have hsZero : (0 : ℝ) ∈ Set.Ico 0 1 := by norm_num
    have hAZero : P2Mass.heightMass rho 0 = 0 := by
      simpa only [hzero] using (roughHeight_spec hrho hsZero).2
    change Tendsto (roughHeight rho)
      (𝓝[Set.Ico (0 : ℝ) 1] 0) (𝓝 (roughHeight rho 0))
    rw [hzero]
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro b hb
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hb.trans_le (roughHeight_spec hrho ht).1
    · intro b hb
      have hAbPos : 0 < P2Mass.heightMass rho b := by
        have hstrict := heightMass_strict_below_one hrho le_rfl hb (by rw [hAZero]; norm_num)
        simpa only [hAZero] using hstrict
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hAbPos),
        self_mem_nhdsWithin] with t htAb ht
      have htSpec := roughHeight_spec hrho ht
      by_contra hnot
      have hble : b ≤ roughHeight rho t := le_of_not_gt hnot
      have hle := (P2Mass.heightMass_monoOn hInt) hb.le htSpec.1 hble
      rw [htSpec.2] at hle
      exact (not_le_of_gt htAb) hle
  · have hsPos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
    have hsInterior : s ∈ interior (Set.Ico (0 : ℝ) 1) := by
      rw [interior_Ico]
      exact ⟨hsPos, hs.2⟩
    exact ((hConv.continuousOn_interior s hsInterior).continuousAt
      (isOpen_interior.mem_nhds hsInterior)).continuousWithinAt

end TfcTf000.TF039RoughHeightInverse20261016
