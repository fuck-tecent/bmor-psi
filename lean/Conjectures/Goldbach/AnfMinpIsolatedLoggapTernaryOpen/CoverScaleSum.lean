import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.ModFourScale
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.AnchorConcentration
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

open Filter Finset
open scoped BigOperators Topology

namespace Goldbach.IsolatedLoggap


noncomputable def coverScaleY (δ x : ℝ) : ℝ :=
  (⌈x * (Real.log x) ^ δ⌉₊ : ℕ)


noncomputable def coverScaleZ (δ x : ℝ) : ℝ :=
  coverScaleY δ x * Real.log (Real.log x) / Real.sqrt (Real.log x)

noncomputable def coverScaleLower (δ ξ x : ℝ) : ℝ :=
  Real.log (2 * coverScaleY δ x / x) / Real.log ξ

noncomputable def coverScaleUpper (δ ξ x : ℝ) : ℝ :=
  Real.log (coverScaleY δ x / (ξ * coverScaleZ δ x)) / Real.log ξ


noncomputable def coverScaleIndices (δ ξ x : ℝ) : Finset ℕ :=
  Icc ⌈coverScaleLower δ ξ x⌉₊ ⌊coverScaleUpper δ ξ x⌋₊

theorem eventually_coverScaleY_between {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, x * Real.log x ^ δ ≤ coverScaleY δ x ∧
      coverScaleY δ x ≤ 2 * (x * Real.log x ^ δ) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with x hx hxlog
  have hp := Real.one_le_rpow hxlog hδ.le
  have hlarge : 1 ≤ x * Real.log x ^ δ := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hp)]
  exact ⟨Nat.le_ceil _, by
    have h := Nat.ceil_lt_add_one (hlarge.trans' zero_le_one)
    dsimp [coverScaleY]
    linarith⟩

theorem tendsto_coverScaleLower_div_loglog {δ ξ : ℝ} (hδ : 0 < δ) (hξ : 1 < ξ) :
    Tendsto (fun x => coverScaleLower δ ξ x / Real.log (Real.log x))
      atTop (𝓝 (δ / Real.log ξ)) := by
  let t : ℝ → ℝ := fun x => Real.log (Real.log x)
  let e : ℝ → ℝ := fun x => Real.log (2 * coverScaleY δ x / x) - δ * t x
  have ht : Tendsto t atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hξlog : 0 < Real.log ξ := Real.log_pos hξ
  have hbounds : ∀ᶠ x : ℝ in atTop, Real.log 2 ≤ e x ∧ e x ≤ Real.log 4 := by
    filter_upwards [eventually_coverScaleY_between hδ, eventually_gt_atTop (0 : ℝ),
      Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hy hx hlog
    let m := Real.log x ^ δ
    have hm : 0 < m := Real.rpow_pos_of_pos hlog _
    have hl : 2 * m ≤ 2 * coverScaleY δ x / x := by
      apply (le_div_iff₀ hx).2
      nlinarith only [hy.1, show (2*m)*x = 2*(x*m) by ring]
    have hu : 2 * coverScaleY δ x / x ≤ 4 * m := by
      apply (div_le_iff₀ hx).2
      nlinarith only [hy.2, show (4*m)*x = 4*(x*m) by ring]
    have hl' := Real.log_le_log (show 0 < 2*m by positivity) hl
    have hu' := Real.log_le_log ((show 0 < 2*m by positivity).trans_le hl) hu
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hm.ne'] at hl'
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hm.ne'] at hu'
    have hmlog : Real.log m = δ * t x := Real.log_rpow hlog δ
    rw [hmlog] at hl' hu'
    exact ⟨le_sub_iff_add_le.mpr hl', sub_le_iff_le_add.mpr (by linarith)⟩
  have he := tendsto_bdd_div_atTop_nhds_zero (hb := hbounds.mono fun _ h => h.1)
    (hB := hbounds.mono fun _ h => h.2) ht
  have hmain : Tendsto (fun x => δ / Real.log ξ + (e x / t x) / Real.log ξ)
      atTop (𝓝 (δ / Real.log ξ)) := by
    simpa using tendsto_const_nhds.add (he.div_const (Real.log ξ))
  apply hmain.congr'
  filter_upwards [ht.eventually_gt_atTop 0] with x htx
  change 0 < t x at htx
  dsimp only [coverScaleLower, e]
  change δ / Real.log ξ + ((Real.log (2 * coverScaleY δ x / x) - δ*t x) / t x) /
    Real.log ξ = (Real.log (2 * coverScaleY δ x / x) / Real.log ξ) / t x
  field_simp [htx.ne', hξlog.ne']; ring

theorem tendsto_coverScaleUpper_div_loglog {δ ξ : ℝ} (hδ : 0 < δ) (hξ : 1 < ξ) :
    Tendsto (fun x => coverScaleUpper δ ξ x / Real.log (Real.log x))
      atTop (𝓝 ((1/2) / Real.log ξ)) := by
  let t : ℝ → ℝ := fun x => Real.log (Real.log x)
  have ht : Tendsto t atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hξ0 : 0 < ξ := by linarith
  have hξlog : 0 < Real.log ξ := Real.log_pos hξ
  have he := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp ht
  have hc := ht.const_div_atTop (Real.log ξ)
  have hmain : Tendsto (fun x => ((1/2 : ℝ) - Real.log ξ / t x - Real.log (t x) / t x) /
      Real.log ξ) atTop (𝓝 ((1/2) / Real.log ξ)) := by
    simpa using ((tendsto_const_nhds.sub hc).sub he).div_const (Real.log ξ)
  apply hmain.congr'
  filter_upwards [ht.eventually_gt_atTop 0, Real.tendsto_log_atTop.eventually_gt_atTop 0,
    eventually_gt_atTop (0 : ℝ), eventually_coverScaleY_between hδ] with x htpos hlog hx hy
  change 0 < t x at htpos
  have hypos : 0 < coverScaleY δ x := (mul_pos hx (Real.rpow_pos_of_pos hlog δ)).trans_le hy.1
  have hs : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.2 hlog
  have harg : coverScaleY δ x / (ξ * coverScaleZ δ x) = Real.sqrt (Real.log x) / (ξ * t x) := by
    dsimp only [coverScaleZ]
    change coverScaleY δ x / (ξ * (coverScaleY δ x * t x / Real.sqrt (Real.log x))) = _
    field_simp [hξ0.ne', htpos.ne', hypos.ne', hs.ne']
  have hlogarg : Real.log (coverScaleY δ x / (ξ * coverScaleZ δ x)) =
      t x / 2 - Real.log ξ - Real.log (t x) := by
    rw [harg, Real.log_div hs.ne' (mul_pos hξ0 htpos).ne',
      Real.log_mul hξ0.ne' htpos.ne', Real.log_sqrt hlog.le]
    dsimp only [t]
    ring
  rw [coverScaleUpper, hlogarg]
  change _ = ((t x / 2 - Real.log ξ - Real.log (t x)) / Real.log ξ) / t x
  field_simp [htpos.ne', hξlog.ne']

private theorem tendsto_atTop_of_div_loglog {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun x => f x / Real.log (Real.log x)) atTop (𝓝 c)) :
    Tendsto f atTop atTop := by
  have ht := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  apply (ht.atTop_mul_pos hc h).congr'
  filter_upwards [ht.eventually_gt_atTop 0] with x hx
  change 0 < Real.log (Real.log x) at hx
  change Real.log (Real.log x) * (f x / Real.log (Real.log x)) = f x
  field_simp [hx.ne']

theorem tendsto_coverScaleLower {δ ξ : ℝ} (hδ : 0 < δ) (hξ : 1 < ξ) :
    Tendsto (coverScaleLower δ ξ) atTop atTop :=
  tendsto_atTop_of_div_loglog (div_pos hδ (Real.log_pos hξ))
    (tendsto_coverScaleLower_div_loglog hδ hξ)

theorem tendsto_coverScaleUpper {δ ξ : ℝ} (hδ : 0 < δ) (hξ : 1 < ξ) :
    Tendsto (coverScaleUpper δ ξ) atTop atTop :=
  tendsto_atTop_of_div_loglog (div_pos (by norm_num) (Real.log_pos hξ))
    (tendsto_coverScaleUpper_div_loglog hδ hξ)


theorem eventually_mem_coverScaleIndices {δ ξ : ℝ} (hδ : 0 < δ) (hξ : 1 < ξ) :
    ∀ᶠ x : ℝ in atTop, ∀ j : ℕ, j ∈ coverScaleIndices δ ξ x ↔
      2 * coverScaleY δ x / x ≤ ξ ^ j ∧ ξ ^ j ≤ coverScaleY δ x / (ξ * coverScaleZ δ x) := by
  have hξpos : 0 < ξ := by linarith
  have hlogξ := Real.log_pos hξ
  have hll := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [(tendsto_coverScaleUpper hδ hξ).eventually_ge_atTop 0,
    eventually_coverScaleY_between hδ, eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually_gt_atTop 0, hll.eventually_gt_atTop 0]
    with x hu hy hx hl hllx
  change 0 < Real.log (Real.log x) at hllx
  have hypos : 0 < coverScaleY δ x := (mul_pos hx (Real.rpow_pos_of_pos hl δ)).trans_le hy.1
  have hzpos : 0 < coverScaleZ δ x := by
    exact div_pos (mul_pos hypos hllx) (Real.sqrt_pos.2 hl)
  intro j
  have hjpos : 0 < ξ ^ j := pow_pos hξpos _
  have hleft : 0 < 2 * coverScaleY δ x / x := by positivity
  have hright : 0 < coverScaleY δ x / (ξ * coverScaleZ δ x) := by positivity
  have hlogpow : Real.log (ξ ^ j) = (j : ℝ) * Real.log ξ := Real.log_pow _ _
  rw [coverScaleIndices, mem_Icc, Nat.ceil_le, Nat.le_floor_iff hu]
  dsimp only [coverScaleLower, coverScaleUpper]
  rw [div_le_iff₀ hlogξ, le_div_iff₀ hlogξ, ← hlogpow,
    Real.log_le_log_iff hleft hjpos, Real.log_le_log_iff hjpos hright]

private theorem tendsto_rounded_div_loglog {f g : ℝ → ℝ} {c : ℝ}
    (h : Tendsto (fun x => f x / Real.log (Real.log x)) atTop (𝓝 c))
    (hround : ∀ᶠ x in atTop, -1 ≤ g x - f x ∧ g x - f x ≤ 1) :
    Tendsto (fun x => g x / Real.log (Real.log x)) atTop (𝓝 c) := by
  have ht := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have he := tendsto_bdd_div_atTop_nhds_zero (hround.mono fun _ hi => hi.1)
    (hround.mono fun _ hi => hi.2) ht
  simpa only [Function.comp_apply, ← add_div, add_sub_cancel, add_zero] using h.add he

private theorem sum_Icc_inv_eq_harmonic_sub {a b : ℕ} (ha : 1 ≤ a) (hab : a - 1 ≤ b) :
    (∑ j ∈ Icc a b, (j : ℝ)⁻¹) = (harmonic b : ℝ) - (harmonic (a - 1) : ℝ) := by
  have ha' : a - 1 + 1 = a := Nat.sub_add_cancel ha
  have hab' : a ≤ b + 1 := by omega
  have hsplit := sum_Ico_consecutive (fun j : ℕ => (j : ℝ)⁻¹) ha hab'
  rw [Ico_add_one_right_eq_Icc, Ico_add_one_right_eq_Icc] at hsplit
  have hfirst : Ico 1 a = Icc 1 (a - 1) := by
    rw [← Ico_add_one_right_eq_Icc, ha']
  rw [hfirst] at hsplit
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  linarith only [hsplit]

private theorem tendsto_coverScaleIndexHarmonic {δ ξ : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1/2) (hξ : 1 < ξ) :
    Tendsto (fun x => ∑ j ∈ coverScaleIndices δ ξ x, (j : ℝ)⁻¹) atTop
      (𝓝 (Real.log (1/(2*δ)))) := by
  let a : ℝ → ℕ := fun x => ⌈coverScaleLower δ ξ x⌉₊
  let b : ℝ → ℕ := fun x => ⌊coverScaleUpper δ ξ x⌋₊
  let t : ℝ → ℝ := fun x => Real.log (Real.log x)
  have ht : Tendsto t atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hξl := Real.log_pos hξ
  have hrounda : ∀ᶠ x : ℝ in atTop,
      -1 ≤ ((a x - 1 : ℕ) : ℝ) - coverScaleLower δ ξ x ∧
      ((a x - 1 : ℕ) : ℝ) - coverScaleLower δ ξ x ≤ 1 := by
    filter_upwards [(tendsto_coverScaleLower hδ hξ).eventually_gt_atTop 0] with x hx
    have ha : 1 ≤ a x := Nat.one_le_ceil_iff.2 hx
    have hlo : coverScaleLower δ ξ x ≤ (a x : ℝ) := Nat.le_ceil _
    have hhi : (a x : ℝ) < coverScaleLower δ ξ x + 1 := Nat.ceil_lt_add_one hx.le
    rw [Nat.cast_sub ha, Nat.cast_one]
    constructor <;> linarith
  have hroundb : ∀ᶠ x : ℝ in atTop,
      -1 ≤ (b x : ℝ) - coverScaleUpper δ ξ x ∧
      (b x : ℝ) - coverScaleUpper δ ξ x ≤ 1 := by
    filter_upwards [(tendsto_coverScaleUpper hδ hξ).eventually_ge_atTop 0] with x hx
    have hlo : coverScaleUpper δ ξ x < (b x : ℝ) + 1 := Nat.lt_floor_add_one _
    have hhi : (b x : ℝ) ≤ coverScaleUpper δ ξ x := Nat.floor_le hx
    constructor <;> linarith
  have ha := tendsto_rounded_div_loglog (tendsto_coverScaleLower_div_loglog hδ hξ) hrounda
  have hb := tendsto_rounded_div_loglog (tendsto_coverScaleUpper_div_loglog hδ hξ) hroundb
  have haTop := tendsto_atTop_of_div_loglog (div_pos hδ hξl) ha
  have hbTop := tendsto_atTop_of_div_loglog (div_pos (by norm_num) hξl) hb
  have haNat : Tendsto (fun x => a x - 1) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [haTop.eventually_ge_atTop (n : ℝ)] with x h
    exact_mod_cast h
  have hbNat : Tendsto b atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [hbTop.eventually_ge_atTop (n : ℝ)] with x h
    exact_mod_cast h
  have hquot : Tendsto (fun x => (b x : ℝ) / ((a x - 1 : ℕ) : ℝ))
      atTop (𝓝 (1 / (2*δ))) := by
    have h := hb.div ha (div_pos hδ hξl).ne'
    have heq : (1/2 / Real.log ξ) / (δ / Real.log ξ) = 1 / (2*δ) := by
      field_simp [hξl.ne', hδ.ne']
    rw [heq] at h
    apply h.congr'
    filter_upwards [ht.eventually_gt_atTop 0] with x hx
    change 0 < t x at hx
    change ((b x : ℝ) / t x) / (((a x - 1 : ℕ) : ℝ) / t x) = _
    rw [div_div_div_cancel_right₀ hx.ne']
  have hlog := hquot.log (by positivity : 1 / (2*δ) ≠ 0)
  have hd := (Real.tendsto_harmonic_sub_log.comp hbNat).sub
    (Real.tendsto_harmonic_sub_log.comp haNat)
  have hall := hd.add hlog
  rw [sub_self, zero_add] at hall
  apply hall.congr'
  have hlarge : 1 < 1 / (2*δ) := by
    apply (lt_div_iff₀ (by positivity : 0 < 2*δ)).2
    linarith
  filter_upwards [haTop.eventually_gt_atTop 0, hbTop.eventually_gt_atTop 0,
    hquot.eventually (lt_mem_nhds hlarge)] with x hax hbx hr
  change 0 < ((a x - 1 : ℕ) : ℝ) at hax
  change 0 < (b x : ℝ) at hbx
  have halow : 1 ≤ a x := by
    have hnat : 0 < a x - 1 := by exact_mod_cast hax
    omega
  have hab : a x - 1 ≤ b x := by
    have h := (lt_div_iff₀ hax).1 hr
    simp only [one_mul] at h
    exact_mod_cast h.le
  change (↑(harmonic (b x)) - Real.log (b x) - (↑(harmonic (a x - 1)) -
    Real.log ((a x - 1 : ℕ) : ℝ))) + Real.log ((b x : ℝ) / ((a x - 1 : ℕ) : ℝ)) =
      ∑ j ∈ Icc (a x) (b x), (j : ℝ)⁻¹
  rw [sum_Icc_inv_eq_harmonic_sub halow hab, Real.log_div hbx.ne' hax.ne']
  ring

noncomputable def coverScaleHarmonic (δ ξ x : ℝ) : ℝ :=
  ∑ j ∈ coverScaleIndices δ ξ x, (Real.log (ξ ^ j))⁻¹



theorem tendsto_coverScaleHarmonic {δ ξ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (hξ : 1 < ξ) :
    Tendsto (coverScaleHarmonic δ ξ) atTop (𝓝 (Real.log (1/(2*δ)) / Real.log ξ)) := by
  apply ((tendsto_coverScaleIndexHarmonic hδ hδ' hξ).div_const (Real.log ξ)).congr
  intro x
  rw [coverScaleHarmonic, div_eq_mul_inv, Finset.sum_mul]
  exact sum_congr rfl fun j _ => by rw [Real.log_pow, mul_inv]


noncomputable def coverWindowPrimes (ξ y H : ℝ) (i : ℕ) : Finset ℕ :=
  primeClass 4 i ⌊(y/H)/ξ⌋₊ ⌊y/H⌋₊

theorem mem_coverWindowPrimes {ξ y H : ℝ} {i q : ℕ} (hξ : 0 < ξ) (hy : 0 ≤ y)
    (hH : 0 < H) :
    q ∈ coverWindowPrimes ξ y H i ↔
      (y/H)/ξ < (q : ℝ) ∧ (q : ℝ) ≤ y/H ∧ q % 4 = i % 4 ∧ q.Prime := by
  have hw : 0 ≤ y/H := div_nonneg hy hH.le
  simp only [coverWindowPrimes, primeClass, mem_filter, mem_Ioc,
    Nat.floor_lt (div_nonneg hw hξ.le), Nat.le_floor_iff hw, and_assoc]

theorem coverWindowPrimes_disjoint_of_lt {ξ y : ℝ} {j k i i' : ℕ} (hξ : 1 < ξ) (hy : 0 ≤ y)
    (hjk : j < k) :
    Disjoint (coverWindowPrimes ξ y (ξ^j) i) (coverWindowPrimes ξ y (ξ^k) i') := by
  have hξpos : 0 < ξ := by linarith
  rw [Finset.disjoint_left]
  intro q hq hq'
  have hqj := (mem_coverWindowPrimes hξpos hy (pow_pos hξpos j)).1 hq
  have hqk := (mem_coverWindowPrimes hξpos hy (pow_pos hξpos k)).1 hq'
  have hpow : ξ^j * ξ ≤ ξ^k := by
    rw [← pow_succ]
    exact pow_right_mono₀ hξ.le hjk
  have hbounds : y / ξ^k ≤ (y / ξ^j) / ξ := by
    rw [div_div]
    exact div_le_div_of_nonneg_left hy (by positivity) hpow
  exact (not_lt_of_ge (hqk.2.1.trans hbounds)) hqj.1


noncomputable def coverSievePrimes (H z M : ℝ) : Finset ℕ :=
  ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊z⌋₊ \
    ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊H^M⌋₊

theorem mem_coverSievePrimes {H z M : ℝ} {p : ℕ} (hz : 0 ≤ z) (hH : 0 ≤ H) :
    p ∈ coverSievePrimes H z M ↔ p.Prime ∧ H^M < (p : ℝ) ∧ (p : ℝ) ≤ z := by
  rw [coverSievePrimes, Finset.mem_sdiff,
    ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo,
    ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo,
    Nat.le_floor_iff hz, Nat.le_floor_iff (Real.rpow_nonneg hH _), ← not_le]
  tauto


noncomputable def coverScaleSum (δ ξ M K x : ℝ) (i : ℕ) : ℝ :=
  (∑ j ∈ coverScaleIndices δ ξ x,
    let H := ξ^j
    (coverWindowPrimes ξ (coverScaleY δ x) H i).card * (⌊K*H⌋₊ : ℕ) /
      sieveDensity (coverSievePrimes H (coverScaleZ δ x) M)) / ((K+2) * coverScaleY δ x)



theorem coverScaleSum_eq_sum_anchorCenter (δ ξ M K x : ℝ) (i : ℕ) :
    coverScaleSum δ ξ M K x i =
      ∑ j ∈ coverScaleIndices δ ξ x,
        anchorCenter (coverSievePrimes (ξ^j) (coverScaleZ δ x) M)
          (coverWindowPrimes ξ (coverScaleY δ x) (ξ^j) i) ⌊K*ξ^j⌋₊ /
          ((K+2) * coverScaleY δ x) := by
  simp only [coverScaleSum, anchorCenter, sum_div]
  exact sum_congr rfl fun _ _ => by rw [mul_comm]

private theorem eventually_coverScale_large {δ ξ : ℝ} (hδ : 0 < δ) (hξ : 1 < ξ) (T : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ j ∈ coverScaleIndices δ ξ x, T ≤ ξ^j := by
  have hpow := (tendsto_rpow_atTop hδ).comp Real.tendsto_log_atTop
  filter_upwards [eventually_mem_coverScaleIndices hδ hξ, eventually_coverScaleY_between hδ,
    eventually_gt_atTop (0 : ℝ), hpow.eventually_ge_atTop (T/2)] with x hm hy hx hp
  intro j hj
  calc
    T ≤ 2 * (Real.log x)^δ := by
      change T / 2 ≤ Real.log x ^ δ at hp
      linarith
    _ ≤ 2 * coverScaleY δ x / x := by
      apply (le_div_iff₀ hx).2
      calc
        2 * Real.log x ^ δ * x = 2 * (x * Real.log x ^ δ) := by ring
        _ ≤ 2 * coverScaleY δ x := by linarith only [hy.1]
    _ ≤ ξ^j := ((hm j).1 hj).1

private theorem eventually_coverScale_floor {δ ξ K : ℝ} (hδ : 0 < δ) (hξ : 1 < ξ)
    (hK : 0 < K) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∀ j ∈ coverScaleIndices δ ξ x,
      |(⌊K*ξ^j⌋₊ : ℝ) / ξ^j - K| ≤ η := by
  filter_upwards [eventually_coverScale_large hδ hξ (1/η)] with x hlarge
  intro j hj
  let H := ξ^j
  have hp : 0 < H := (one_div_pos.mpr hη).trans_le (hlarge j hj)
  have hf := Nat.floor_le (mul_pos hK hp).le
  have hlt := Nat.lt_floor_add_one (K*H)
  have hηH : 1 ≤ η*H := by
    have h := (div_le_iff₀ hη).1 (hlarge j hj)
    linarith
  apply abs_le.mpr
  constructor
  · apply le_sub_iff_add_le.mpr
    apply (le_div_iff₀ hp).mpr
    calc
      (-η + K) * H = K*H - η*H := by ring
      _ ≤ (⌊K*H⌋₊ : ℝ) := by linarith
  · have := (div_le_iff₀ hp).2 hf
    linarith

private theorem scale_product_error {a b d A K η : ℝ} (hA₀ : 0 ≤ A) (hA₁ : A ≤ 1)
    (hK : 0 ≤ K) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (ha : |a - A| ≤ η) (hb : |b - 1| ≤ η) (hd : |d - K| ≤ η) :
    |a*b*d - A*K| ≤ (3*K + 4)*η := by
  have hbabs : |b| ≤ 2 := by
    have h := abs_le.mp hb
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hdabs : |d| ≤ K+1 := by
    have h := abs_le.mp hd
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h1 : |(a-A)*b*d| ≤ η*2*(K+1) := by
    simp only [abs_mul]
    exact mul_le_mul (mul_le_mul ha hbabs (abs_nonneg b) hη₀) hdabs
      (abs_nonneg d) (mul_nonneg hη₀ (by norm_num))
  have h2 : |A*(b-1)*d| ≤ 1*η*(K+1) := by
    simp only [abs_mul, abs_of_nonneg hA₀]
    exact mul_le_mul (mul_le_mul hA₁ hb (abs_nonneg (b-1)) zero_le_one) hdabs
      (abs_nonneg d) (mul_nonneg zero_le_one hη₀)
  have h3 : |A*(d-K)| ≤ 1*η := by
    rw [abs_mul, abs_of_nonneg hA₀]
    exact mul_le_mul hA₁ hd (abs_nonneg (d-K)) zero_le_one
  let u := (a-A)*b*d
  let v := A*(b-1)*d
  let w := A*(d-K)
  have heq : a*b*d - A*K = (u+v)+w := by dsimp [u, v, w]; ring
  rw [heq]
  have htri : |(u+v)+w| ≤ (|u|+|v|)+|w| :=
    (abs_add_le (u+v) w).trans (add_le_add (abs_add_le u v) le_rfl)
  have hbound : (|u|+|v|)+|w| ≤ (η*2*(K+1) + 1*η*(K+1)) + 1*η := by
    exact add_le_add (add_le_add h1 h2) h3
  have hs : (η*2*(K+1) + 1*η*(K+1)) + 1*η = (3*K+4)*η := by ring
  exact htri.trans (hs ▸ hbound)




theorem tendsto_coverScaleSum {δ ξ M K : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2)
    (hξ : 1 < ξ) (hM : 0 < M) (hK : 0 < K) (i : ℕ)
    (hclass : ∀ η : ℝ, 0 < η → ∀ᶠ x : ℝ in atTop, ∀ j ∈ coverScaleIndices δ ξ x,
      let H := ξ^j
      |(coverWindowPrimes ξ (coverScaleY δ x) H i).card * H * Real.log x /
        coverScaleY δ x - (1-1/ξ)/2| ≤ η)
    (hsieve : ∀ η : ℝ, 0 < η → ∀ᶠ x : ℝ in atTop, ∀ j ∈ coverScaleIndices δ ξ x,
      let H := ξ^j
      |(sieveDensity (coverSievePrimes H (coverScaleZ δ x) M))⁻¹ *
        (M * Real.log H) / Real.log x - 1| ≤ η) :
    Tendsto (fun x => coverScaleSum δ ξ M K x i) atTop
      (𝓝 (K*(1-1/ξ)/(2*M*(K+2)*Real.log ξ) * Real.log (1/(2*δ)))) := by
  let A : ℝ := (1-1/ξ)/2
  let y := coverScaleY δ
  let z := coverScaleZ δ
  let classTerm (x : ℝ) (j : ℕ) :=
    (coverWindowPrimes ξ (y x) (ξ^j) i).card * ξ^j * Real.log x / y x
  let sieveTerm (x : ℝ) (j : ℕ) :=
    (sieveDensity (coverSievePrimes (ξ^j) (z x) M))⁻¹ * (M * Real.log (ξ^j)) / Real.log x
  let floorTerm (j : ℕ) := (⌊K*ξ^j⌋₊ : ℝ) / ξ^j
  let weight (j : ℕ) := (Real.log (ξ^j))⁻¹
  let W := Real.log (1/(2*δ)) / Real.log ξ
  let errorSum (x : ℝ) := ∑ j ∈ coverScaleIndices δ ξ x,
    (classTerm x j * sieveTerm x j * floorTerm j - A*K) * weight j
  have hξpos : 0 < ξ := by linarith
  have hA₀ : 0 ≤ A := by
    have h : 1 / ξ ≤ 1 := (div_le_iff₀ hξpos).mpr (by simpa using hξ.le)
    dsimp [A]
    linarith
  have hA₁ : A ≤ 1 := by
    dsimp [A]
    linarith [one_div_pos.mpr hξpos]
  have hW₀ : 0 < W := by
    refine div_pos (Real.log_pos ((lt_div_iff₀ (by positivity)).2 ?_)) (Real.log_pos hξ)
    linarith
  have hW := tendsto_coverScaleHarmonic hδ hδ' hξ
  have hw₀ (j : ℕ) : 0 ≤ weight j := by
    exact inv_nonneg.mpr (Real.log_nonneg (one_le_pow₀ hξ.le))
  have herror : Tendsto errorSum atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    let η := min 1 (ε / (2*(3*K+4)*(W+1)))
    have hη₀ : 0 < η := lt_min (by norm_num) (by positivity)
    have hη₁ : η ≤ 1 := min_le_left _ _
    filter_upwards [hclass η hη₀, hsieve η hη₀, eventually_coverScale_floor hδ hξ hK hη₀,
      hW.eventually (gt_mem_nhds (show W < W+1 by linarith))]
      with x hc hs hf hwx
    rw [Real.dist_eq, sub_zero]
    have hbnd (j : ℕ) (hj : j ∈ coverScaleIndices δ ξ x) :
        |classTerm x j * sieveTerm x j * floorTerm j - A*K| ≤ (3*K+4)*η :=
      scale_product_error hA₀ hA₁ hK.le hη₀.le hη₁ (hc j hj) (hs j hj) (hf j hj)
    calc
      |errorSum x| ≤ ∑ j ∈ coverScaleIndices δ ξ x,
          |(classTerm x j * sieveTerm x j * floorTerm j - A*K) * weight j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ coverScaleIndices δ ξ x, ((3*K+4)*η)*weight j := by
        refine sum_le_sum fun j hj => ?_
        rw [abs_mul, abs_of_nonneg (hw₀ j)]
        exact mul_le_mul_of_nonneg_right (hbnd j hj) (hw₀ j)
      _ = (3*K+4)*η * coverScaleHarmonic δ ξ x := by rw [coverScaleHarmonic, mul_sum]
      _ ≤ (3*K+4)*η * (W+1) := mul_le_mul_of_nonneg_left hwx.le (by positivity)
      _ ≤ (3*K+4) * (ε / (2*(3*K+4)*(W+1))) * (W+1) := by
        have hbound : η ≤ ε / (2*(3*K+4)*(W+1)) := min_le_right _ _
        gcongr
      _ = ε/2 := by field_simp [show 0 < 3*K+4 by positivity, show 0 < W+1 by positivity]
      _ < ε := by linarith
  have hlim := (herror.add (hW.const_mul (A*K))).div_const (M*(K+2))
  have hlim' : (0 + A*K*(Real.log (1/(2*δ)) / Real.log ξ)) / (M*(K+2)) =
      K*(1-1/ξ)/(2*M*(K+2)*Real.log ξ) * Real.log (1/(2*δ)) := by
    dsimp [A]
    field_simp [(Real.log_pos hξ).ne', hM.ne', show 0 < K+2 by positivity]; ring
  rw [hlim'] at hlim
  apply hlim.congr'
  filter_upwards [eventually_coverScale_large hδ hξ 2, eventually_coverScaleY_between hδ,
    eventually_gt_atTop (0 : ℝ), Real.tendsto_log_atTop.eventually_gt_atTop 0]
    with x hlarge hy hx hlogx
  have hyp : 0 < y x := (mul_pos hx (Real.rpow_pos_of_pos hlogx δ)).trans_le hy.1
  rw [coverScaleSum]
  change (errorSum x + (A*K) * coverScaleHarmonic δ ξ x) / (M*(K+2)) = _
  unfold errorSum coverScaleHarmonic
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have hh : 0 < ξ^j := (by norm_num : (0 : ℝ) < 2).trans_le (hlarge j hj)
  have hlogh : 0 < Real.log (ξ^j) := Real.log_pos (lt_of_lt_of_le (by norm_num) (hlarge j hj))
  dsimp only [classTerm, sieveTerm, floorTerm, weight, y, z]
  field_simp [hh.ne', hlogh.ne', hlogx.ne', hyp.ne', hM.ne', show 0 < K+2 by positivity]; ring

end Goldbach.IsolatedLoggap
