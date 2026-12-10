import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith

/-! Logarithmic divisor intervals in Kevin Ford, Integers with a divisor in (y, 2y]. -/

namespace Conjectures.Goldbach.Ford

open Finset MeasureTheory

noncomputable def divisorWindow (d : ℕ) : Set ℝ :=
  Set.Ico (Real.log d - Real.log 2) (Real.log d)

noncomputable def divisorWindows (a : ℕ) : Set ℝ :=
  ⋃ d ∈ a.divisors, divisorWindow d

noncomputable def windowLength (a : ℕ) : ℝ := volume.real (divisorWindows a)

theorem log_quotient_mem_window {y p d : ℕ} (hy : 0 < y) (hp : 0 < p) (hd : 0 < d) :
    Real.log ((y : ℝ) / p) ∈ divisorWindow d ↔ y < d * p ∧ d * p ≤ 2 * y := by
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdp := mul_pos hd' hp'
  have h2y := mul_pos (show (0 : ℝ) < 2 by norm_num) hy'
  change Real.log d - Real.log 2 ≤ Real.log ((y : ℝ)/p) ∧ Real.log ((y : ℝ)/p) < Real.log d ↔ _
  rw [Real.log_div hy'.ne' hp'.ne']
  have h1 := Real.log_lt_log_iff hy' hdp
  have h2 := Real.log_le_log_iff hdp h2y
  rw [Real.log_mul hd'.ne' hp'.ne'] at h1 h2
  rw [Real.log_mul (by norm_num) hy'.ne'] at h2
  constructor
  · rintro ⟨hlo, hhi⟩
    exact ⟨by exact_mod_cast h1.mp (by linarith), by exact_mod_cast h2.mp (by linarith)⟩
  · rintro ⟨hlo, hhi⟩
    have hlow := h1.mpr (by exact_mod_cast hlo)
    have hhigh := h2.mpr (by exact_mod_cast hhi)
    constructor <;> linarith

theorem log_quotient_mem_windows {y p a : ℕ} (hy : 0 < y) (hp : 0 < p) :
    Real.log ((y : ℝ) / p) ∈ divisorWindows a ↔
      ∃ d ∈ a.divisors, y < d * p ∧ d * p ≤ 2 * y := by
  simp only [divisorWindows, Set.mem_iUnion, exists_prop]
  exact exists_congr fun d => and_congr_right fun hd =>
    log_quotient_mem_window hy hp (Nat.pos_of_mem_divisors hd)

noncomputable def enlargedWindow (d : ℕ) : Set ℝ :=
  Set.Ico (Real.log d - 2 * Real.log 2) (Real.log d + Real.log 2)

private theorem windowLength_single (d : ℕ) :
    volume.real (divisorWindow d) = Real.log 2 := by
  rw [divisorWindow, Real.volume_real_Ico_of_le (by linarith [Real.log_pos (by norm_num : (1:ℝ) < 2)])]
  ring

/-- The disjoint selection and its enlarged cover control the divisor-window length from both sides. -/
theorem divisor_window_packing (a : ℕ) :
    ∃ D ⊆ a.divisors, (D : Set ℕ).PairwiseDisjoint divisorWindow ∧
      (divisorWindows a ⊆ ⋃ d ∈ D, enlargedWindow d) ∧
      D.card * Real.log 2 ≤ windowLength a ∧ windowLength a ≤ D.card * (3 * Real.log 2) := by
  classical
  let choices := a.divisors.powerset.filter
    (fun s : Finset ℕ => (s : Set ℕ).PairwiseDisjoint divisorWindow)
  have hempty : ∅ ∈ choices := by simp [choices]
  obtain ⟨D, hD, hmax⟩ := exists_max_image choices Finset.card ⟨∅, hempty⟩
  obtain ⟨hsub, hdisj⟩ := mem_filter.mp hD
  have hDA := mem_powerset.mp hsub
  refine ⟨D, hDA, hdisj, ?_⟩
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have cover : divisorWindows a ⊆ ⋃ d ∈ D, enlargedWindow d := by
    intro x hx
    obtain ⟨e, he, hx⟩ := Set.mem_iUnion₂.mp hx
    by_cases hin : e ∈ D
    · exact Set.mem_iUnion₂.mpr ⟨e, hin, by
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
    have hover : ∃ d ∈ D, ¬ Disjoint (divisorWindow e) (divisorWindow d) := by
      by_contra! h
      have hnew : insert e D ∈ choices := by
        apply mem_filter.mpr
        refine ⟨mem_powerset.mpr (insert_subset he hDA), ?_⟩
        rw [coe_insert]
        exact hdisj.insert fun d hd _ => h d hd
      have hc := hmax _ hnew
      simp [card_insert_of_notMem hin] at hc
    obtain ⟨d, hd, h⟩ := hover
    obtain ⟨z, hz, hz'⟩ := Set.not_disjoint_iff.mp h
    refine Set.mem_iUnion₂.mpr ⟨d, hd, ?_⟩
    exact ⟨by linarith [hz.1, hz.2, hz'.1, hx.1], by linarith [hz.1, hz'.2, hx.2]⟩
  refine ⟨cover, ?_, ?_⟩
  · have hsub : (⋃ d ∈ D, divisorWindow d) ⊆ divisorWindows a := by
      intro x hx
      obtain ⟨d, hd, hx⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion₂.mpr ⟨d, hDA hd, hx⟩
    have hf : volume (divisorWindows a) < ⊤ :=
      measure_biUnion_lt_top a.divisors.finite_toSet (fun _ _ => measure_Ico_lt_top)
    calc
      _ = ∑ d ∈ D, volume.real (divisorWindow d) := by simp [windowLength_single]
      _ = volume.real (⋃ d ∈ D, divisorWindow d) := by
        simp only [measureReal_def, measure_biUnion_finset hdisj (fun _ _ => measurableSet_Ico)]
        exact (ENNReal.toReal_sum (fun _ _ => measure_Ico_lt_top.ne)).symm
      _ ≤ _ := measureReal_mono hsub hf.ne
  have hfin : volume (⋃ d ∈ D, enlargedWindow d) < ⊤ :=
    measure_biUnion_lt_top D.finite_toSet (fun _ _ => measure_Ico_lt_top)
  have hlen (d : ℕ) : volume.real (enlargedWindow d) = 3 * Real.log 2 := by
    dsimp only [enlargedWindow]
    rw [Real.volume_real_Ico_of_le (by linarith)]
    ring
  calc
    windowLength a ≤ volume.real (⋃ d ∈ D, enlargedWindow d) := measureReal_mono cover hfin.ne
    _ ≤ ∑ d ∈ D, volume.real (enlargedWindow d) := measureReal_biUnion_finset_le _ _
    _ = _ := by simp [hlen]

theorem exists_disjoint_divisor_windows (a : ℕ) :
    ∃ D ⊆ a.divisors, (D : Set ℕ).PairwiseDisjoint divisorWindow ∧
      windowLength a ≤ D.card * (3 * Real.log 2) := by
  obtain ⟨D, hD, hd, _, _, h⟩ := divisor_window_packing a
  exact ⟨D, hD, hd, h⟩

private theorem windows_subset_interval (a : ℕ) :
    divisorWindows a ⊆ Set.Ico (-Real.log 2) (Real.log a) := by
  intro u hu
  obtain ⟨d, hd, hud⟩ := Set.mem_iUnion₂.mp hu
  have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
  have hda := Nat.divisor_le hd
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast hd1)
  have hlog' := Real.log_le_log (by exact_mod_cast hd1 : (0:ℝ) < d)
    (by exact_mod_cast hda : (d:ℝ) ≤ a)
  exact ⟨by linarith [hud.1], lt_of_lt_of_le hud.2 hlog'⟩

theorem windowLength_le_min {a : ℕ} (ha : 0 < a) :
    windowLength a ≤ min (a.divisors.card * Real.log 2) (Real.log 2 + Real.log a) := by
  apply le_min
  · calc
      windowLength a ≤ ∑ d ∈ a.divisors, volume.real (divisorWindow d) :=
        measureReal_biUnion_finset_le _ _
      _ = _ := by simp [windowLength_single]
  · have h := measureReal_mono (μ := volume) (windows_subset_interval a) measure_Ico_lt_top.ne
    have hlog := Real.log_nonneg (show (1:ℝ) ≤ a by exact_mod_cast ha)
    rw [Real.volume_real_Ico_of_le (by linarith [Real.log_pos (by norm_num : (1:ℝ) < 2)])] at h
    simpa [windowLength, sub_neg_eq_add, add_comm] using h

private theorem windows_mul_subset {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    divisorWindows (a * b) ⊆ ⋃ e ∈ b.divisors,
      (fun u : ℝ => -(Real.log e) + u) ⁻¹' divisorWindows a := by
  intro u hu
  obtain ⟨d, hd, hu⟩ := Set.mem_iUnion₂.mp hu
  obtain ⟨c, e, hc, he, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.dvd_of_mem_divisors hd)
  have hca := Nat.mem_divisors.mpr ⟨hc, ha.ne'⟩
  have heb := Nat.mem_divisors.mpr ⟨he, hb.ne'⟩
  refine Set.mem_iUnion₂.mpr ⟨e, heb, Set.mem_iUnion₂.mpr ⟨c, hca, ?_⟩⟩
  have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hca).ne'
  have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors heb).ne'
  change Real.log ((c*e : ℕ) : ℝ) - Real.log 2 ≤ u ∧ u < Real.log ((c*e : ℕ) : ℝ) at hu
  rw [Nat.cast_mul, Real.log_mul hc0 he0] at hu
  change Real.log c - Real.log 2 ≤ -Real.log e + u ∧ -Real.log e + u < Real.log c
  constructor <;> linarith [hu.1, hu.2]

theorem windowLength_mul_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    windowLength (a*b) ≤ b.divisors.card * windowLength a := by
  let S := fun e : ℕ => (fun u : ℝ => -(Real.log e) + u) ⁻¹' divisorWindows a
  have hshift (e : ℕ) : volume (S e) = volume (divisorWindows a) :=
    measure_preimage_add _ _ _
  have hfinite : volume (divisorWindows a) < ⊤ :=
    lt_of_le_of_lt (measure_mono (windows_subset_interval a)) measure_Ico_lt_top
  have hUnion : volume (⋃ e ∈ b.divisors, S e) < ⊤ := by
    apply lt_of_le_of_lt (measure_biUnion_finset_le _ _)
    exact ENNReal.sum_lt_top.mpr fun e _ => (hshift e).symm ▸ hfinite
  calc
    windowLength (a*b) ≤ volume.real (⋃ e ∈ b.divisors, S e) :=
      measureReal_mono (windows_mul_subset ha hb) hUnion.ne
    _ ≤ ∑ e ∈ b.divisors, volume.real (S e) := measureReal_biUnion_finset_le _ _
    _ = _ := by simp [measureReal_def, hshift, windowLength]

/-- Each additional prime factor contributes a factor of at most two to the length. -/
theorem windowLength_prime_tail (ps : List ℕ) (a : ℕ) (ha : 0 < a)
    (hp : ∀ p ∈ ps, Nat.Prime p) :
    windowLength (a * ps.prod) ≤ (2 : ℝ) ^ ps.length * (Real.log 2 + Real.log a) := by
  induction ps with
  | nil => simpa using (windowLength_le_min ha).trans (min_le_right _ _)
  | cons p ps ih =>
    have hp' : Nat.Prime p := hp p (by simp)
    have hps : ∀ q ∈ ps, Nat.Prime q := fun q hq => hp q (by simp [hq])
    have hprod : 0 < ps.prod := List.prod_pos (fun q hq => (hps q hq).pos)
    have hm := windowLength_mul_le (Nat.mul_pos ha hprod) hp'.pos
    rw [hp'.divisors] at hm
    simp [Ne.symm hp'.ne_one] at hm
    calc
      windowLength (a * (p :: ps).prod) = windowLength ((a * ps.prod) * p) := by
        simp [List.prod_cons, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ _ := hm
      _ ≤ _ := by
        simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using
          (mul_le_mul_of_nonneg_left (ih hps) (by norm_num : 0 ≤ (2:ℝ)))

/-- Ordered pairs of divisors whose logarithms differ by at most log 2. -/
noncomputable def closePairs (a : ℕ) : ℕ :=
  ∑ d ∈ a.divisors, (a.divisors.filter (fun e : ℕ => |Real.log d - Real.log e| ≤ Real.log 2)).card

private noncomputable def ind (s : Set ℝ) : ℝ → ℝ := s.indicator 1

private theorem integrable_ind {s : Set ℝ} (hm : MeasurableSet s) (hf : volume s < ⊤) :
    Integrable (ind s) := (integrable_indicator_iff hm).mpr (integrableOn_const hf.ne)

private theorem window_inter_le (d e : ℕ) :
    volume.real (divisorWindow d ∩ divisorWindow e) ≤
      (if |Real.log d - Real.log e| ≤ Real.log 2 then (1 : ℝ) else 0) * Real.log 2 := by
  split_ifs with h
  · rw [one_mul, ← windowLength_single d]
    exact measureReal_mono Set.inter_subset_left measure_Ico_lt_top.ne
  · have hempty : divisorWindow d ∩ divisorWindow e = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro u hu
      apply h
      exact abs_le.mpr ⟨by linarith [hu.2.1, hu.1.2], by linarith [hu.1.1, hu.2.2]⟩
    simp [hempty]

private noncomputable def coverage (a : ℕ) (u : ℝ) :=
  ∑ d ∈ a.divisors, ind (divisorWindow d) u

private noncomputable def pairCoverage (a : ℕ) (u : ℝ) :=
  ∑ d ∈ a.divisors, ∑ e ∈ a.divisors,
    ind (divisorWindow d ∩ divisorWindow e) u

private theorem ind_window_integrable (d : ℕ) : Integrable (ind (divisorWindow d)) :=
  integrable_ind measurableSet_Ico measure_Ico_lt_top

private theorem ind_inter_integrable (d e : ℕ) : Integrable (ind (divisorWindow d ∩ divisorWindow e)) :=
  integrable_ind (measurableSet_Ico.inter measurableSet_Ico)
    (lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_Ico_lt_top)

private theorem pairCoverage_eq_sq (a : ℕ) (u : ℝ) : pairCoverage a u = coverage a u ^ 2 := by
    classical
    dsimp only [pairCoverage, coverage]
    rw [pow_two, sum_mul_sum]
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro e _
    by_cases hd : u ∈ divisorWindow d <;> by_cases he : u ∈ divisorWindow e <;>
      simp [ind, hd, he]
private theorem window_pointwise (a : ℕ) (t u : ℝ) :
    2*t*coverage a u ≤ t^2 * ind (divisorWindows a) u + pairCoverage a u := by
    classical
    rw [pairCoverage_eq_sq]
    by_cases hu : u ∈ divisorWindows a
    · simp only [ind, Set.indicator_of_mem hu, Pi.one_apply, mul_one]
      nlinarith [sq_nonneg (coverage a u - t)]
    · have hz : coverage a u = 0 := by
        apply sum_eq_zero
        intro d hd
        exact Set.indicator_of_notMem (fun h => hu (Set.mem_iUnion₂.mpr ⟨d, hd, h⟩)) _
      simp [hz, ind, hu]

private theorem integral_coverage (a : ℕ) :
    ∫ u, coverage a u = a.divisors.card * Real.log 2 := by
    change (∫ u, ∑ d ∈ a.divisors, ind (divisorWindow d) u) = _
    rw [integral_finsetSum _ (fun d _ => ind_window_integrable d)]
    have hval (d : ℕ) : ∫ u, ind (divisorWindow d) u = Real.log 2 :=
      (integral_indicator_one (show MeasurableSet (divisorWindow d) from measurableSet_Ico)).trans
        (windowLength_single d)
    simp [hval]
private theorem integral_pairCoverage (a : ℕ) :
    ∫ u, pairCoverage a u ≤ (closePairs a : ℝ) * Real.log 2 := by
    classical
    dsimp only [pairCoverage]
    rw [integral_finsetSum _ (fun d _ => integrable_finsetSum _ (fun e _ => ind_inter_integrable d e))]
    calc
      _ = ∑ d ∈ a.divisors, ∑ e ∈ a.divisors,
          volume.real (divisorWindow d ∩ divisorWindow e) := by
        apply sum_congr rfl
        intro d _
        rw [integral_finsetSum _ (fun e _ => ind_inter_integrable d e)]
        exact sum_congr rfl (fun _ _ => integral_indicator_one (measurableSet_Ico.inter measurableSet_Ico))
      _ ≤ ∑ d ∈ a.divisors, ∑ e ∈ a.divisors,
          (if |Real.log d - Real.log e| ≤ Real.log 2 then (1 : ℝ) else 0) * Real.log 2 :=
        sum_le_sum (fun d _ => sum_le_sum (fun e _ => window_inter_le d e))
      _ = _ := by simp only [← sum_mul, sum_boole, closePairs, Nat.cast_sum]

private theorem integrated_quadratic {f g h : ℝ → ℝ} (s t : ℝ)
    (hf : Integrable f) (hg : Integrable g) (hh : Integrable h)
    (hp : ∀ u, s * f u ≤ t * g u + h u) :
    s * (∫ u, f u) ≤ t * (∫ u, g u) + ∫ u, h u := by
  calc
    _ = ∫ u, s * f u := (integral_const_mul s f).symm
    _ ≤ ∫ u, t * g u + h u := integral_mono (hf.const_mul s) ((hg.const_mul t).add hh) hp
    _ = _ := (integral_add (hg.const_mul t) hh).trans
      (congrArg (fun z : ℝ => z + ∫ u, h u) (integral_const_mul t g))

private theorem windows_measurable (a : ℕ) : MeasurableSet (divisorWindows a) :=
  MeasurableSet.biUnion a.divisors.countable_toSet (fun _ _ => measurableSet_Ico)

private theorem integral_windows (a : ℕ) : ∫ u, ind (divisorWindows a) u = windowLength a :=
  integral_indicator_one (windows_measurable a)

private theorem window_quadratic (a : ℕ) (t : ℝ) :
    2*t*((a.divisors.card : ℝ)*Real.log 2) ≤
      t^2 * windowLength a + (closePairs a : ℝ)*Real.log 2 := by
  have hU := integrable_ind (windows_measurable a)
    (lt_of_le_of_lt (measure_mono (windows_subset_interval a)) measure_Ico_lt_top)
  have hF : Integrable (coverage a) := integrable_finsetSum _ (fun d _ => ind_window_integrable d)
  have hG : Integrable (pairCoverage a) := integrable_finsetSum _ (fun d _ =>
    integrable_finsetSum _ (fun e _ => ind_inter_integrable d e))
  have h := integrated_quadratic (2*t) (t^2) hF hU hG (window_pointwise a t)
  rw [integral_coverage, integral_windows] at h
  exact h.trans (add_le_add (le_refl _) (integral_pairCoverage a))

theorem windowLength_closePairs {a : ℕ} (ha : 0 < a) :
    (a.divisors.card : ℝ)^2 * Real.log 2 ≤ windowLength a * (closePairs a : ℝ) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfinite := lt_of_le_of_lt (measure_mono (μ := volume) (windows_subset_interval a)) measure_Ico_lt_top
  have hL : 0 < windowLength a := by
    apply hl.trans_le
    rw [← windowLength_single 1]
    exact measureReal_mono (fun u (hu : u ∈ divisorWindow 1) =>
      Set.mem_iUnion₂.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, ha.ne'⟩, hu⟩) hfinite.ne
  have h := window_quadratic a ((a.divisors.card : ℝ)*Real.log 2 / windowLength a)
  field_simp [hL.ne'] at h
  nlinarith only [h]

/-- Ford's weighted close-divisor inequality, Lemma 2.2. -/
theorem weighted_close_divisor_bound (s : Finset ℕ) (hs : ∀ a ∈ s, 0 < a) :
    (∑ a ∈ s, (a.divisors.card : ℝ) / a)^2 /
      (6 * ∑ a ∈ s, (closePairs a : ℝ) / a) ≤ ∑ a ∈ s, windowLength a / a := by
  let L (a : ℕ) := windowLength a / (a : ℝ)
  let W (a : ℕ) := (closePairs a : ℝ) / (a : ℝ)
  have hL (a : ℕ) : 0 ≤ L a := div_nonneg measureReal_nonneg (Nat.cast_nonneg _)
  have hW (a : ℕ) : 0 ≤ W a := by dsimp [W]; positivity
  have hsingle (a : ℕ) (ha : a ∈ s) : ((a.divisors.card : ℝ) / a)^2 ≤ L a * (6 * W a) := by
    have ha0 : (0 : ℝ) < a := by exact_mod_cast hs a ha
    have hm := windowLength_closePairs (hs a ha)
    have hlog : 1 ≤ 6 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    have ht := mul_le_mul_of_nonneg_left hlog (sq_nonneg (a.divisors.card : ℝ))
    dsimp [L, W]
    field_simp
    nlinarith only [hm, ht]
  have hsum := sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun a _ => hL a)
    (fun a _ => mul_nonneg (by norm_num : 0 ≤ (6:ℝ)) (hW a)) hsingle
  rw [← mul_sum] at hsum
  have hwn : 0 ≤ ∑ a ∈ s, W a := sum_nonneg (fun a _ => hW a)
  change _ / (6 * ∑ a ∈ s, W a) ≤ ∑ a ∈ s, L a
  rcases eq_or_lt_of_le hwn with hz | hp
  · rw [← hz, mul_zero, div_zero]
    exact sum_nonneg (fun a _ => hL a)
  · exact (div_le_iff₀ (by positivity)).mpr hsum

end Conjectures.Goldbach.Ford
