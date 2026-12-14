import Conjectures.Erdos.P1017.Part014
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.Monotone.Union

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- MultipartiteSelectedExcess
section
noncomputable section
namespace Erdos1017.MultipartiteCountableDual
open scoped BigOperators
theorem moment_maximum_of_density_maximum {L ε : ℝ} {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.densityFiber L ε)
    (hmax : ∀ y ∈ MultipartiteProfiles.densityFiber L ε,
      MultipartiteProfiles.normalizedValue y ≤ MultipartiteProfiles.normalizedValue x) :
    ∀ y ∈ MultipartiteProfiles.momentFiber L x.1 (∑' k, (x.2 k) ^ 2),
      MultipartiteProfiles.limitValue y ≤ MultipartiteProfiles.limitValue x := by
  intro y hy
  have hyε : y ∈ MultipartiteProfiles.densityFiber L ε := by
    refine ⟨hy.1, ?_⟩
    change 1 + (∑' k, (y.2 k) ^ 2) = 2 * ε * (1 + y.1) ^ 2
    rw [hy.2.1, hy.2.2]
    exact hx.2
  have h := hmax y hyε
  change MultipartiteProfiles.limitValue y / (1 + y.1) ^ 2 ≤
    MultipartiteProfiles.limitValue x / (1 + x.1) ^ 2 at h
  rw [hy.2.1] at h
  exact (div_le_div_iff_of_pos_right (by have := hx.1.1.1.1; positivity)).mp h
theorem zero_after_two_of_card_le_two {L : ℝ} {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.space L) [Finite {k // 0 < x.2 k}]
    (hcard : Nat.card {k // 0 < x.2 k} ≤ 2) : ∀ k, 2 ≤ k → x.2 k = 0 := by
  intro k hk
  by_contra hzero
  have hpos : 0 < x.2 k := lt_of_le_of_ne (hx.1.1.2 k) (Ne.symm hzero)
  let f : Fin 3 → {i // 0 < x.2 i} := fun i =>
    ⟨i.val, hpos.trans_le (hx.2.1 (by omega : i.val ≤ k))⟩
  have hf : Function.Injective f := by
    intro i j hij
    exact Fin.ext (congrArg Subtype.val hij)
  have hle := Nat.card_le_card_of_injective f hf
  have hthree : 3 ≤ Nat.card {k // 0 < x.2 k} := by simpa using hle
  omega
theorem middle_selected_excess_impossible {L ε : ℝ} (hε : 0 < ε)
    {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.densityWindow L (3 / 8) (153 / 338))
    (hxε : x ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε)
    (hRL : 1 / Real.sqrt ε - 1 ≤ L)
    (hd : MultipartiteProfiles.density x ∈ Set.Ioo (3 / 8 : ℝ) (21 / 50))
    (hmax : ∀ y ∈ MultipartiteProfiles.densityWindow L (3 / 8) (153 / 338),
      MultipartiteProfiles.benchmarkExcess y ≤ MultipartiteProfiles.benchmarkExcess x)
    (hdust : ∀ y ∈ MultipartiteProfiles.densityWindow L (3 / 8) (153 / 338),
      MultipartiteProfiles.benchmarkExcess y = MultipartiteProfiles.benchmarkExcess x →
        MultipartiteProfiles.dust y ≤ MultipartiteProfiles.dust x)
    (hvalue : benchmark (MultipartiteProfiles.density x) < MultipartiteProfiles.normalizedValue x)
    (h₀ : 0 < x.2 0) (h₁ : 0 < x.2 1) : False := by
  have hsub : MultipartiteProfiles.densityWindow L (3 / 8) (21 / 50) ⊆
      MultipartiteProfiles.densityWindow L (3 / 8) (153 / 338) := by
    intro y hy
    exact ⟨hy.1, hy.2.1, by linarith [hy.2.2]⟩
  have hxmid : x ∈ MultipartiteProfiles.densityWindow L (3 / 8) (21 / 50) :=
    ⟨hx.1, hd.1.le, hd.2.le⟩
  have hmaxmid := fun y hy => hmax y (hsub hy)
  have hdustmid := fun y hy => hdust y (hsub hy)
  obtain ⟨D, hD, hopt⟩ := exists_profile_optimal hxε.1
  obtain ⟨hs, hfinite, hcard⟩ := head_count_le_two_at_excess_maximum hε hxmid hxε hRL hd
    hmaxmid hdustmid hvalue hD hopt.symm 0 1 (by omega) h₀ h₁
  let _ := hfinite
  have hzero := zero_after_two_of_card_le_two hx.1 hcard
  have hmaxDensity := MultipartiteProfiles.density_maximum_of_excess_maximum hx hxε hRL hmax
  have hdustMoment := MultipartiteProfiles.greatest_dust_moment_of_excess_maximum hx hRL hdust
  obtain ⟨B, hB, hBhalf, _, hbaseline, _⟩ := Benchmark.benchmark_head_count_guards hd
  have heq : 1 / 2 - MultipartiteProfiles.density x = ε := by
    rw [MultipartiteProfiles.density_eq_of_mem_densityFiber hxε]
    ring
  rw [heq] at hbaseline
  have hεvalue := hbaseline.trans hvalue
  apply TwoHeadProfileBridge.two_positive_heads_positive_dust_impossible hε hxε
    hmaxDensity hdustMoment hεvalue h₀ h₁ hzero hs
  intro E hE hEopt ℓ hrows
  have hT : x.1 < L := (MultipartiteProfiles.total_lt_cutoff_of_above_missing hxε hε hεvalue).trans_le hRL
  have hQ := (MultipartiteProfiles.above_missing_density_bounds hxε hε hεvalue).1
  have hBℓ := benchmark_slope_le_multiplier hx.1 hT hQ
    (show MultipartiteProfiles.density x ∈ Set.Ioo (3 / 8 : ℝ) (153 / 338) from
      ⟨hd.1, by linarith [hd.2]⟩) hmax hE hEopt 0 ℓ B (hrows 0 h₀) hB
  exact hBhalf.trans_le hBℓ
theorem dense_selected_excess_impossible {L ε : ℝ} (hε : 0 < ε)
    {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.densityWindow L (3 / 8) (153 / 338))
    (hxε : x ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε)
    (hRL : 1 / Real.sqrt ε - 1 ≤ L)
    (hd : MultipartiteProfiles.density x ∈ Set.Ico (21 / 50 : ℝ) (153 / 338))
    (hmax : ∀ y ∈ MultipartiteProfiles.densityWindow L (3 / 8) (153 / 338),
      MultipartiteProfiles.benchmarkExcess y ≤ MultipartiteProfiles.benchmarkExcess x)
    (hdust : ∀ y ∈ MultipartiteProfiles.densityWindow L (3 / 8) (153 / 338),
      MultipartiteProfiles.benchmarkExcess y = MultipartiteProfiles.benchmarkExcess x →
        MultipartiteProfiles.dust y ≤ MultipartiteProfiles.dust x)
    (hvalue : benchmark (MultipartiteProfiles.density x) < MultipartiteProfiles.normalizedValue x)
    (h₀ : 0 < x.2 0) (h₁ : 0 < x.2 1) : False := by
  obtain ⟨B, hB, hBhalf, hbaseline, hphi⟩ :=
    Benchmark.benchmark_dense_head_count_own_multiplier_guards ⟨hd.1, hd.2.le⟩
  have heq : 1 / 2 - MultipartiteProfiles.density x = ε := by
    rw [MultipartiteProfiles.density_eq_of_mem_densityFiber hxε]
    ring
  have hroot : 1 - 2 * MultipartiteProfiles.density x = 2 * ε := by linarith
  rw [heq] at hbaseline
  have hεvalue := hbaseline.trans hvalue
  have hmaxDensity := MultipartiteProfiles.density_maximum_of_excess_maximum hx hxε hRL hmax
  have hdustMoment := MultipartiteProfiles.greatest_dust_moment_of_excess_maximum hx hRL hdust
  have hmaxMoment := moment_maximum_of_density_maximum hxε hmaxDensity
  obtain ⟨D, hD, hopt⟩ := exists_profile_optimal hxε.1
  obtain ⟨ℓ, hrows, _, _⟩ := exists_unique_head_multiplier hε hxε hmaxDensity hεvalue hD hopt.symm 0 h₀
  have hT : x.1 < L := (MultipartiteProfiles.total_lt_cutoff_of_above_missing hxε hε hεvalue).trans_le hRL
  have hQ := (MultipartiteProfiles.above_missing_density_bounds hxε hε hεvalue).1
  have hBℓ := benchmark_slope_le_multiplier hx.1 hT hQ
    (show MultipartiteProfiles.density x ∈ Set.Ioo (3 / 8 : ℝ) (153 / 338) from
      ⟨by linarith [hd.1], hd.2⟩) hmax hD hopt.symm 0 ℓ B (hrows 0 h₀) hB
  have hℓ : 1 / 2 < ℓ := by linarith
  have hti := head_lt_one_at_greatest_dust hxε.1 hmaxMoment hdustMoment hD hopt.symm 0 1 (by omega) h₀ h₁
  have hℓ1 := (twoRepeat_bounds_of_half_lt_multiplier hε hxε hmaxDensity hεvalue hD hopt.symm
    ℓ hℓ 0 h₀ hti (hrows 0 h₀)).2.2
  have hphiℓ := hphi ℓ hBℓ hℓ1
  rw [hroot, heq] at hphiℓ
  have hcutoff := atom_cutoff_lt_benchmark_cutoff (anchor_le_sqrt_missing hxε hε)
    (Real.sqrt_pos.mpr (by positivity : 0 < 2 * ε)) hε hbaseline hvalue hℓ1 le_rfl hℓ1
  have hcutoff1 : (1 / (1 + x.1)) * (1 - ℓ) /
      (2 * (MultipartiteProfiles.normalizedValue x - ℓ * ε)) < 1 := hcutoff.trans_le hphiℓ
  obtain ⟨_, hfinite, hcard⟩ := head_count_of_half_lt_multiplier hε hxε hmaxDensity hdustMoment
    hεvalue hD hopt.symm ℓ hℓ hrows 0 1 (by omega) h₀ h₁
  let _ := hfinite
  have hcard1 : Nat.card {k // 0 < x.2 k} ≤ 1 := hcard.trans (Nat.ceil_le.mpr (by simpa only [Nat.cast_one] using hcutoff1.le))
  let f : Fin 2 → {k // 0 < x.2 k} := fun k =>
    ⟨k.val, h₁.trans_le (hx.1.2.1 (by omega : k.val ≤ 1))⟩
  have hf : Function.Injective f := by
    intro i j hij
    exact Fin.ext (congrArg Subtype.val hij)
  have hle := Nat.card_le_card_of_injective f hf
  have htwo : 2 ≤ Nat.card {k // 0 < x.2 k} := by simpa using hle
  omega
theorem selected_excess_second_head_zero {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.densityWindow (1 / Real.sqrt (8 / 169 : ℝ) - 1)
      (3 / 8) (153 / 338))
    (hd : MultipartiteProfiles.density x ∈ Set.Ioo (3 / 8 : ℝ) (153 / 338))
    (hmax : ∀ y ∈ MultipartiteProfiles.densityWindow (1 / Real.sqrt (8 / 169 : ℝ) - 1)
        (3 / 8) (153 / 338),
      MultipartiteProfiles.benchmarkExcess y ≤ MultipartiteProfiles.benchmarkExcess x)
    (hdust : ∀ y ∈ MultipartiteProfiles.densityWindow (1 / Real.sqrt (8 / 169 : ℝ) - 1)
        (3 / 8) (153 / 338),
      MultipartiteProfiles.benchmarkExcess y = MultipartiteProfiles.benchmarkExcess x →
        MultipartiteProfiles.dust y ≤ MultipartiteProfiles.dust x)
    (hvalue : benchmark (MultipartiteProfiles.density x) < MultipartiteProfiles.normalizedValue x) :
    x.2 1 = 0 := by
  have hbase : 1 / 2 - MultipartiteProfiles.density x < benchmark (MultipartiteProfiles.density x) := by
    by_cases hmid : MultipartiteProfiles.density x < 21 / 50
    · obtain ⟨_, _, _, _, hb, _⟩ := Benchmark.benchmark_head_count_guards ⟨hd.1, hmid⟩
      exact hb
    · obtain ⟨_, _, _, hb, _⟩ := Benchmark.benchmark_dense_head_count_guards
        ⟨le_of_not_gt hmid, hd.2.le⟩
      exact hb
  let ε := MultipartiteProfiles.missingDensity x
  have heq : 1 / 2 - MultipartiteProfiles.density x = ε := by
    dsimp [ε, MultipartiteProfiles.density]
    ring
  have hεlower : (8 / 169 : ℝ) < ε := by linarith [hd.2]
  have hε : 0 < ε := by linarith
  have hεvalue : ε < MultipartiteProfiles.normalizedValue x := by rw [heq] at hbase; exact hbase.trans hvalue
  have hxε := (MultipartiteProfiles.mem_canonical_densityFiber_of_above_missing
    (MultipartiteProfiles.mem_densityFiber_missingDensity hx.1) hε hεvalue).1
  have hRL := MultipartiteProfiles.canonical_cutoff_antitone (by norm_num : (0 : ℝ) < 8 / 169) hεlower.le
  by_contra hzero
  have h₁ : 0 < x.2 1 := lt_of_le_of_ne (hx.1.1.1.2 1) (Ne.symm hzero)
  have h₀ : 0 < x.2 0 := h₁.trans_le (hx.1.2.1 (by omega : 0 ≤ 1))
  by_cases hmid : MultipartiteProfiles.density x < 21 / 50
  · exact middle_selected_excess_impossible hε hx hxε hRL ⟨hd.1, hmid⟩ hmax hdust hvalue h₀ h₁
  · exact dense_selected_excess_impossible hε hx hxε hRL ⟨le_of_not_gt hmid, hd.2⟩
      hmax hdust hvalue h₀ h₁
end Erdos1017.MultipartiteCountableDual
end
end
-- MultipartiteWindowComparison
section
noncomputable section
namespace Erdos1017.MultipartiteProfiles
open scoped BigOperators
def comparisonCutoff : ℝ := 1 / Real.sqrt (8 / 169 : ℝ) - 1
theorem benchmark_gt_missing_on_comparison_window {x : Profile}
    (hd : density x ∈ Set.Ioo (3 / 8 : ℝ) (153 / 338)) :
    missingDensity x < benchmark (density x) := by
  have heq : 1 / 2 - density x = missingDensity x := by unfold density; ring
  by_cases hmid : density x < 21 / 50
  · obtain ⟨_, _, _, _, hb, _⟩ := Benchmark.benchmark_head_count_guards ⟨hd.1, hmid⟩
    rwa [heq] at hb
  · obtain ⟨_, _, _, hb, _⟩ := Benchmark.benchmark_dense_head_count_guards
      ⟨le_of_not_gt hmid, hd.2.le⟩
    rwa [heq] at hb
theorem mem_comparisonCutoff_of_counterexample {L : ℝ} {x : Profile}
    (hx : x ∈ space L) (hd : density x ∈ Set.Ioo (3 / 8 : ℝ) (153 / 338))
    (hvalue : benchmark (density x) < normalizedValue x) : x ∈ space comparisonCutoff := by
  have hεlower : (8 / 169 : ℝ) < missingDensity x := by
    unfold density at hd
    linarith [hd.2]
  have hε : 0 < missingDensity x := by linarith
  have hεvalue := (benchmark_gt_missing_on_comparison_window hd).trans hvalue
  have hcanonical := (mem_canonical_densityFiber_of_above_missing
    (mem_densityFiber_missingDensity hx) hε hεvalue).1
  exact space_mono (canonical_cutoff_antitone (by norm_num : (0 : ℝ) < 8 / 169) hεlower.le)
    hcanonical.1
theorem normalizedValue_le_benchmark_on_comparison_window
    (hlow : ∀ L y, y ∈ space L → density y = 3 / 8 → normalizedValue y ≤ benchmark (density y))
    (hhigh : ∀ L y, y ∈ space L → density y = 153 / 338 → normalizedValue y ≤ benchmark (density y))
    (hfamily : ∀ y ∈ densityWindow comparisonCutoff (3 / 8) (153 / 338),
      y.2 1 = 0 → normalizedValue y ≤ benchmark (density y))
    {L : ℝ} {x : Profile} (hx : x ∈ space L)
    (hd : density x ∈ Set.Icc (3 / 8 : ℝ) (153 / 338)) :
    normalizedValue x ≤ benchmark (density x) := by
  by_contra hbound
  have hvalue : benchmark (density x) < normalizedValue x := lt_of_not_ge hbound
  by_cases hloweq : density x = 3 / 8
  · exact (not_lt_of_ge (hlow L x hx hloweq)) hvalue
  by_cases hhigheq : density x = 153 / 338
  · exact (not_lt_of_ge (hhigh L x hx hhigheq)) hvalue
  have hdi : density x ∈ Set.Ioo (3 / 8 : ℝ) (153 / 338) :=
    ⟨lt_of_le_of_ne hd.1 (Ne.symm hloweq), lt_of_le_of_ne hd.2 hhigheq⟩
  have hcanonical := mem_comparisonCutoff_of_counterexample hx hdi hvalue
  have hxwindow : x ∈ densityWindow comparisonCutoff (3 / 8) (153 / 338) := ⟨hcanonical, hd⟩
  have hxpositive : 0 < benchmarkExcess x := sub_pos.mpr hvalue
  obtain ⟨z, hz, hzd, hzpositive, hzmax, hzdust⟩ := exists_interior_positive_excess_maximum
    hxwindow hxpositive
    (fun y hy heq => sub_nonpos.mpr (hlow comparisonCutoff y hy.1 heq))
    (fun y hy heq => sub_nonpos.mpr (hhigh comparisonCutoff y hy.1 heq))
  have hzvalue : benchmark (density z) < normalizedValue z := sub_pos.mp hzpositive
  have hzero := MultipartiteCountableDual.selected_excess_second_head_zero hz hzd hzmax hzdust hzvalue
  exact (not_lt_of_ge (hfamily z hz hzero)) hzvalue
end Erdos1017.MultipartiteProfiles
end
end
-- MultipartiteTrivialBound
section
noncomputable section
namespace Erdos1017.MultipartiteCountableDual
open scoped BigOperators
theorem objective_le_total {D : Coefficients} (hD : D ∈ feasible)
    (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : Summable p) (s : ℝ) (hs : 0 ≤ s) :
    objective p s D ≤ s + ∑' i, p i := by
  have hheads : Summable (fun i => head D i * p i) :=
    hsum.of_nonneg_of_le (fun i => mul_nonneg (hD.1.1 _) (hp i))
      (fun i => mul_le_of_le_one_left (hp i) (hD.1.2 _))
  have hheadsum : (∑' i, head D i * p i) ≤ ∑' i, p i :=
    hheads.tsum_le_tsum (fun i => mul_le_of_le_one_left (hp i) (hD.1.2 _)) hsum
  have hlinear : linear D * s ≤ s := mul_le_of_le_one_left hs (hD.1.2 _)
  have hpairs : 0 ≤ ∑' z : ℕ × ℕ,
      if z.1 < z.2 then pair D z.1 z.2 * p z.1 * p z.2 else 0 := by
    apply tsum_nonneg
    intro z
    split_ifs
    · exact mul_nonneg (mul_nonneg (hD.1.1 _) (hp _)) (hp _)
    · rfl
  have hincidents : 0 ≤ ∑' i, incident D i * p i * s :=
    tsum_nonneg fun i => mul_nonneg (mul_nonneg (hD.1.1 _) (hp i)) hs
  have hpenalty : 0 ≤ penalty D * s ^ 2 / 2 := by
    exact div_nonneg (mul_nonneg (hD.1.1 _) (sq_nonneg _)) (by norm_num)
  unfold objective
  linarith
end Erdos1017.MultipartiteCountableDual
namespace Erdos1017.MultipartiteProfiles
open scoped BigOperators
theorem limitValue_le_total {L : ℝ} {x : Profile} (hx : x ∈ space L) : limitValue x ≤ x.1 := by
  obtain ⟨D, hD, hopt⟩ := MultipartiteCountableDual.exists_profile_optimal hx
  rw [hopt]
  have h := MultipartiteCountableDual.objective_le_total hD x.2 hx.1.1.2 (atoms_summable hx)
    (dust x) (dust_nonneg hx)
  exact h.trans (by rw [dust_eq_sub_tsum hx]; linarith)
theorem squareMoment_le_total_sq {L : ℝ} {x : Profile} (hx : x ∈ space L) :
    (∑' i, (x.2 i) ^ 2) ≤ x.1 ^ 2 := by
  have hp : ∀ i, 0 ≤ x.2 i := hx.1.1.2
  have hsum := atoms_summable hx
  have hsumT : (∑' i, x.2 i) ≤ x.1 := by
    have h := dust_nonneg hx
    rw [dust_eq_sub_tsum hx] at h
    linarith
  have hpoint (i : ℕ) : (x.2 i) ^ 2 ≤ x.1 * x.2 i := by
    have hi := (hsum.le_tsum i (fun _ _ => hp _)).trans hsumT
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (hp i)]
  have h := (squares_summable hx).tsum_le_tsum hpoint (hsum.mul_left x.1)
  rw [tsum_mul_left] at h
  have htotal := mul_le_mul_of_nonneg_left hsumT hx.1.1.1
  nlinarith
theorem normalizedValue_le_density {L : ℝ} {x : Profile} (hx : x ∈ space L) :
    normalizedValue x ≤ density x := by
  have hM : 0 < 1 + x.1 := by linarith [hx.1.1.1]
  have hC := limitValue_le_total hx
  have hQ := squareMoment_le_total_sq hx
  have hdensity : density x = (x.1 + (x.1 ^ 2 - ∑' i, (x.2 i) ^ 2) / 2) / (1 + x.1) ^ 2 := by
    unfold density missingDensity
    field_simp
    ring
  rw [hdensity]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
theorem normalizedValue_le_benchmark_of_le_quarter {L : ℝ} {x : Profile}
    (hx : x ∈ space L) (hd : density x ≤ 1 / 4) : normalizedValue x ≤ benchmark (density x) := by
  rw [benchmark_of_le_quarter hd]
  exact normalizedValue_le_density hx
end Erdos1017.MultipartiteProfiles
end
end
-- Anchoring
section
noncomputable section
namespace Erdos1017.Multipartite
theorem anchoring_of_primal_dual {m : ℕ} (p : Fin m → ℝ)
    (w : Selector.Selection m → ℝ) (D : Selector.Dual m)
    (hw : Selector.PrimalFeasible p w) (hD : Selector.DualFeasible D)
    (hbeta : ∀ i j, D.beta i j ≤ 0) (heq : Selector.objective p D = Selector.cost w)
    (t : ℝ) : value (fun i => t * anchorMasses p i) = t ^ 2 * Selector.value p := by
  have hprimal := scale_feasible (anchorMasses p) (anchorWeight w) (anchor_feasible p w hw) t
  have hdual := anchor_dual_feasible D hD hbeta
  have hvalue := Selector.value_eq_cost p w D hw hD heq
  apply le_antisymm
  · calc
      value (fun i => t * anchorMasses p i) ≤ cost (fun X => t ^ 2 * anchorWeight w X) :=
        value_le_cost _ _ hprimal
      _ = t ^ 2 * Selector.value p := by rw [scale_cost, anchor_cost, hvalue]
  · calc
      t ^ 2 * Selector.value p = t ^ 2 * Selector.objective p D := by rw [hvalue, heq]
      _ = objective (fun i => t * anchorMasses p i) (anchorDual D) := by
        rw [scale_objective, anchor_objective]
      _ ≤ value (fun i => t * anchorMasses p i) := objective_le_value _ _ hdual ⟨_, hprimal⟩
theorem interior_anchoring {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) (t : ℝ) :
    value (fun i => t * anchorMasses p i) = t ^ 2 * Selector.value p := by
  obtain ⟨w, hw, D, hD, heq⟩ := SelectorLinearProgram.exists_primal_dual p hp
  exact anchoring_of_primal_dual p w D hw hD.1
    (Selector.interior_optimal_signs p D hp hD).2 heq t
end Erdos1017.Multipartite
end
end
-- ClosedAnchoring
section
namespace Erdos1017.Multipartite
theorem closed_anchoring {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (t : ℝ) :
    value (fun i => t * anchorMasses p i) = t ^ 2 * Selector.value p := by
  obtain ⟨w, hw, D, hD, heq, _, hbeta⟩ := Selector.exists_signed_primal_dual p hp
  exact anchoring_of_primal_dual p w D hw hD.1 hbeta heq t
theorem largest_part_anchoring {m : ℕ} (a : Option (Fin m) → ℝ)
    (ha : 0 < a none) (hsecondary : ∀ i, 0 ≤ a (some i) ∧ a (some i) ≤ a none) :
    value a = a none ^ 2 * Selector.value (fun i => a (some i) / a none) := by
  let p : Fin m → ℝ := fun i => a (some i) / a none
  have hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := by
    intro i
    exact ⟨div_nonneg (hsecondary i).1 ha.le,
      (div_le_one ha).mpr (hsecondary i).2⟩
  have heq : (fun i => a none * anchorMasses p i) = a := by
    funext i
    cases i with
    | none => simp [anchorMasses, Option.elim']
    | some i => simp [anchorMasses, Option.elim', p, mul_div_cancel₀, ha.ne']
  simpa only [heq] using closed_anchoring p hp (a none)
theorem value_le_largest_part_sq {m : ℕ} (a : Option (Fin m) → ℝ)
    (ha : 0 < a none) (hsecondary : ∀ i, 0 ≤ a (some i) ∧ a (some i) ≤ a none) :
    value a ≤ a none ^ 2 := by
  rw [largest_part_anchoring a ha hsecondary]
  have hp : ∀ i, 0 ≤ a (some i) / a none ∧ a (some i) / a none ≤ 1 := by
    intro i
    exact ⟨div_nonneg (hsecondary i).1 ha.le, (div_le_one ha).mpr (hsecondary i).2⟩
  simpa using mul_le_mul_of_nonneg_left (Selector.value_le_one _ hp) (sq_nonneg (a none))
end Erdos1017.Multipartite
end
-- DenseMultipartite
section
noncomputable section
namespace Erdos1017.DenseMultipartite
open Benchmark Set
def adjustedSplit (r : ℝ) : ℝ := splitValue r - r ^ 2 / 2
theorem polynomial_difference (j : ℕ) (hj : 0 < j) (a r : ℝ) :
    (splitPolynomial j r - r ^ 2 / 2) - (splitPolynomial j a - a ^ 2 / 2) =
      (r - a) * (2 * ((j : ℝ) + 1) -
        (2 * (j : ℝ) + 1 + (j : ℝ) * ((j : ℝ) + 1) / 2) * (r + a)) /
        ((j : ℝ) * ((j : ℝ) + 1)) := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  unfold splitPolynomial
  field_simp
  ring
theorem polynomial_monotone (j : ℕ) (hj : 4 ≤ j) :
    MonotoneOn (fun r => splitPolynomial j r - r ^ 2 / 2)
      (Icc (1 / ((j : ℝ) + 1)) (1 / (j : ℝ))) := by
  intro a ha r hr har
  have hj' : (4 : ℝ) ≤ j := by exact_mod_cast hj
  have hj₀ : (0 : ℝ) < j := by linarith
  have ha' := (le_div_iff₀ hj₀).mp ha.2
  have hr' := (le_div_iff₀ hj₀).mp hr.2
  let A : ℝ := 2 * (j : ℝ) + 1 + (j : ℝ) * ((j : ℝ) + 1) / 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hbound := mul_nonneg hA (show 0 ≤ 2 - (j : ℝ) * (r + a) by nlinarith)
  have hquad := mul_nonneg (show 0 ≤ (j : ℝ) - 4 by linarith)
    (show 0 ≤ (j : ℝ) + 1 by linarith)
  have hfactor : 0 ≤ 2 * ((j : ℝ) + 1) - A * (r + a) := by
    dsimp [A] at hbound ⊢
    by_contra hn
    have hneg := mul_neg_of_pos_of_neg hj₀ (lt_of_not_ge hn)
    nlinarith
  have hnonneg : 0 ≤ (splitPolynomial j r - r ^ 2 / 2) -
      (splitPolynomial j a - a ^ 2 / 2) := by
    rw [polynomial_difference j (by omega)]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr har) hfactor) (by positivity)
  linarith
theorem top_cell_monotone : MonotoneOn adjustedSplit (Icc (1 / 4 : ℝ) (4 / 13)) := by
  intro a ha r hr har
  have ha' : a ∈ Icc (1 / ((2 : ℝ) + 2)) (1 / ((2 : ℝ) + 1)) := by
    norm_num
    constructor <;> linarith [ha.1, ha.2]
  have hr' : r ∈ Icc (1 / ((2 : ℝ) + 2)) (1 / ((2 : ℝ) + 1)) := by
    norm_num
    constructor <;> linarith [hr.1, hr.2]
  unfold adjustedSplit
  rw [splitValue_on_cell 2 ha', splitValue_on_cell 2 hr']
  norm_num [splitPolynomial]
  have hprod := mul_nonneg (sub_nonneg.mpr har)
    (show 0 ≤ 8 - 13 * (r + a) by linarith [ha.2, hr.2])
  nlinarith
theorem adjustedSplit_monotone_above (n : ℕ) :
    MonotoneOn adjustedSplit (Icc (1 / ((n : ℝ) + 4)) (4 / 13)) := by
  induction n with
  | zero => simpa using top_cell_monotone
  | succ n ih =>
    have hcell : MonotoneOn adjustedSplit
        (Icc (1 / ((n : ℝ) + 5)) (1 / ((n : ℝ) + 4))) := by
      intro a ha r hr har
      have ha' : a ∈ Icc (1 / (((n + 3 : ℕ) : ℝ) + 2))
          (1 / (((n + 3 : ℕ) : ℝ) + 1)) := by
        convert ha using 1
        norm_num [Nat.cast_add, add_assoc]
      have hr' : r ∈ Icc (1 / (((n + 3 : ℕ) : ℝ) + 2))
          (1 / (((n + 3 : ℕ) : ℝ) + 1)) := by
        convert hr using 1
        norm_num [Nat.cast_add, add_assoc]
      unfold adjustedSplit
      rw [splitValue_on_cell (n + 3) ha', splitValue_on_cell (n + 3) hr']
      apply polynomial_monotone (n + 3 + 1) (by omega) _ _ har
      · convert ha using 1
        norm_num [Nat.cast_add, add_assoc]
      · convert hr using 1
        norm_num [Nat.cast_add, add_assoc]
    have hlo : 1 / ((n : ℝ) + 5) ≤ 1 / ((n : ℝ) + 4) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    have hhi : 1 / ((n : ℝ) + 4) ≤ (4 / 13 : ℝ) := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hmono := hcell.union_right ih (isGreatest_Icc hlo) (isLeast_Icc hhi)
    rw [Icc_union_Icc_eq_Icc hlo hhi] at hmono
    convert hmono using 1
    norm_num [Nat.cast_add, add_assoc]
theorem split_difference_bound {a r : ℝ} (ha : 0 < a) (har : a ≤ r) (hr : r ≤ 4 / 13) :
    (r ^ 2 - a ^ 2) / 2 ≤ splitValue r - splitValue a := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt ha
  have hlo : 1 / ((n : ℝ) + 4) ≤ a := by
    apply le_trans _ hn.le
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  have h := adjustedSplit_monotone_above n ⟨hlo, har.trans hr⟩ ⟨hlo.trans har, hr⟩ har
  unfold adjustedSplit at h
  linarith
theorem collision_bound_le_split {a r q C : ℝ} (ha : 0 < a) (har : a ≤ r)
    (hr : r ≤ 4 / 13) (hq : r ^ 2 = a ^ 2 + q)
    (hC : C ≤ splitValue a + q / 2) : C ≤ splitValue r := by
  have h := split_difference_bound ha har hr
  linarith
theorem split_le_benchmark_dense {d : ℝ} (hd : 153 / 338 ≤ d) (hhalf : d ≤ 1 / 2) :
    splitValue (Real.sqrt (1 - 2 * d)) ≤ benchmark d := by
  by_cases heq : d = 1 / 2
  · subst d
    norm_num [splitValue]
  have hd' : 1 / 4 < d := by linarith
  have hhalf' : d < 1 / 2 := lt_of_le_of_ne hhalf heq
  have hsqrt : Real.sqrt 21 < 5 := by
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)
    have hn := Real.sqrt_nonneg (21 : ℝ)
    nlinarith
  have he : 1 / 2 - d ≤ epsilonStar := by
    unfold epsilonStar
    linarith
  unfold benchmark
  rw [ite_eq_right (not_le.mpr hd'), ite_eq_left hhalf']
  have hm : mixedCurve (1 / 2 - d) = splitValue (Real.sqrt (1 - 2 * d)) := by
    unfold mixedCurve
    rw [ite_eq_left he]
    congr 2
    ring
  rw [hm]
  exact le_max_left _ _
theorem collision_bound_le_benchmark {a r q C : ℝ} (ha : 0 < a) (har : a ≤ r)
    (hr : r ≤ 4 / 13) (hq : r ^ 2 = a ^ 2 + q)
    (hC : C ≤ splitValue a + q / 2) : C ≤ benchmark ((1 - r ^ 2) / 2) := by
  have hr₀ : 0 < r := ha.trans_le har
  have hd : 153 / 338 ≤ (1 - r ^ 2) / 2 := by nlinarith
  have hhalf : (1 - r ^ 2) / 2 ≤ 1 / 2 := by nlinarith [sq_nonneg r]
  have h := split_le_benchmark_dense hd hhalf
  have heq : Real.sqrt (1 - 2 * ((1 - r ^ 2) / 2)) = r := by
    rw [show 1 - 2 * ((1 - r ^ 2) / 2) = r ^ 2 by ring, Real.sqrt_sq hr₀.le]
  rw [heq] at h
  exact (collision_bound_le_split ha har hr hq hC).trans h
end Erdos1017.DenseMultipartite
end
end
-- MultipartiteCollision
section
noncomputable section
namespace Erdos1017.Multipartite
open scoped BigOperators
theorem collision_curve_normalization {a : ℝ} (ha : 0 < a) :
    a ^ 2 * Selector.Collision.collisionCurve ((1 - a) / a) = Benchmark.splitValue a := by
  by_cases h : a = 1
  · subst a
    norm_num [Selector.Collision.collisionCurve, Benchmark.splitValue, Benchmark.splitIndex]
  have hT : (1 - a) / a ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm h)) ha.ne'
  have hj : (0 : ℝ) < Benchmark.splitIndex a := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
  simp only [Selector.Collision.collisionCurve, hT, ↓reduceIte, Selector.Collision.drawIndex,
    Benchmark.splitValue, ha.ne', Benchmark.splitIndex]
  field_simp
  ring
theorem value_le_split_add_collision {m : ℕ} (a : Option (Fin m) → ℝ)
    (ha : 0 < a none) (hsecondary : ∀ i, 0 ≤ a (some i) ∧ a (some i) ≤ a none)
    (hsum : ∑ i, a i = 1) :
    value a ≤ Benchmark.splitValue (a none) + (∑ i, a (some i) ^ 2) / 2 := by
  let p : Fin m → ℝ := fun i => a (some i) / a none
  have hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := by
    intro i
    exact ⟨div_nonneg (hsecondary i).1 ha.le, (div_le_one ha).mpr (hsecondary i).2⟩
  have hT : ∑ i, p i = (1 - a none) / a none := by
    dsimp [p]
    rw [← Finset.sum_div]
    congr 1
    simp only [Fintype.sum_option] at hsum
    linarith
  have hQ : a none ^ 2 * ∑ i, p i ^ 2 = ∑ i, a (some i) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [p]
    field_simp
  have hbound := (Selector.Collision.value_le_collision_bound p hp).trans (min_le_right _ _)
  rw [largest_part_anchoring a ha hsecondary]
  calc
    a none ^ 2 * Selector.value p ≤ a none ^ 2 *
        (Selector.Collision.collisionCurve (∑ i, p i) + (∑ i, p i ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left hbound (sq_nonneg (a none))
    _ = Benchmark.splitValue (a none) + (∑ i, a (some i) ^ 2) / 2 := by
      rw [mul_add, hT, collision_curve_normalization ha, ← mul_div_assoc, hQ]
theorem dense_value_le_benchmark {m : ℕ} (a : Option (Fin m) → ℝ)
    (ha : 0 < a none) (hsecondary : ∀ i, 0 ≤ a (some i) ∧ a (some i) ≤ a none)
    (hsum : ∑ i, a i = 1) (hsquares : ∑ i, a i ^ 2 ≤ (4 / 13 : ℝ) ^ 2) :
    value a ≤ benchmark ((1 - ∑ i, a i ^ 2) / 2) := by
  let r : ℝ := Real.sqrt (∑ i, a i ^ 2)
  have hsum_nonneg : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (a i))
  have hr_sq : r ^ 2 = ∑ i, a i ^ 2 := Real.sq_sqrt hsum_nonneg
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hq : r ^ 2 = a none ^ 2 + ∑ i, a (some i) ^ 2 := by
    rw [hr_sq, Fintype.sum_option]
  have har : a none ≤ r := by
    have htail : 0 ≤ ∑ i, a (some i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (a (some i)))
    nlinarith
  have hr : r ≤ 4 / 13 := by nlinarith
  have h := DenseMultipartite.collision_bound_le_benchmark ha har hr hq
    (value_le_split_add_collision a ha hsecondary hsum)
  simpa only [hr_sq] using h
end Erdos1017.Multipartite
end
end
-- MultipartiteProfileCollision
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.MultipartiteDust
theorem value_le_split_add_square_error {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (s : ℝ) (hs : 0 ≤ s)
    (n : ℕ) (hn : 0 < n) (hsn : s ≤ n) :
    value p s ≤ (1 + (∑ i, p i) + s) ^ 2 *
        Benchmark.splitValue (1 / (1 + (∑ i, p i) + s)) +
      (∑ i, p i ^ 2) / 2 + s ^ 2 / (2 * n) := by
  let q := DustPaddedCells.target p s n
  let M := 1 + (∑ i, p i) + s
  have hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1 := DustPaddedCells.target_cube p hp s hs n hn hsn
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have hM : 0 < M := by
    dsimp [M]
    have hpnonneg : 0 ≤ ∑ i, p i := Finset.sum_nonneg (fun i _ => (hp i).1)
    linarith
  have hsumq : (∑ i, q i) = (∑ i, p i) + s := by
    dsimp [q]
    rw [Fin.sum_univ_add]
    simp only [DustPaddedCells.target_head, DustPaddedCells.target_cell,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp
  have hsquareq : (∑ i, q i ^ 2) = (∑ i, p i ^ 2) + s ^ 2 / n := by
    dsimp [q]
    rw [Fin.sum_univ_add]
    simp only [DustPaddedCells.target_head, DustPaddedCells.target_cell,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp
  let a : Option (Fin (m + n)) → ℝ :=
    fun i => (1 / M) * Multipartite.anchorMasses q i
  have ha : 0 < a none := by simp [a, Multipartite.anchorMasses, hM]
  have hsecondary : ∀ i, 0 ≤ a (some i) ∧ a (some i) ≤ a none := by
    intro i
    simp only [a, Multipartite.anchorMasses, Option.elim']
    constructor
    · exact mul_nonneg (by positivity) (hq i).1
    · exact mul_le_mul_of_nonneg_left (hq i).2 (by positivity)
  have hasum : ∑ i, a i = 1 := by
    calc
      ∑ i, a i = (1 + ∑ i, q i) / M := by
        simp only [Fintype.sum_option, a, Multipartite.anchorMasses, Option.elim',
          ← Finset.mul_sum]
        ring
      _ = 1 := by
        rw [hsumq]
        rw [show 1 + ((∑ i, p i) + s) = M by dsimp [M]; ring]
        exact div_self hM.ne'
  have htail : (∑ i, a (some i) ^ 2) = (∑ i, q i ^ 2) / M ^ 2 := by
    simp only [a, Multipartite.anchorMasses, Option.elim', mul_pow,
      ← Finset.mul_sum]
    field_simp
  have hcollision := Multipartite.value_le_split_add_collision a ha hsecondary hasum
  have hanchor := Multipartite.closed_anchoring q hq (1 / M)
  change Multipartite.value a = (1 / M) ^ 2 * Selector.value q at hanchor
  rw [hanchor, show a none = 1 / M by simp [a, Multipartite.anchorMasses], htail] at hcollision
  have hcell := (DustPaddedCells.finite_cell_value_error p hp s hs n hn hsn).1
  have hbound : Selector.value q ≤ M ^ 2 * Benchmark.splitValue (1 / M) +
      (∑ i, q i ^ 2) / 2 := by
    have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM
    have hinv : M ^ 2 * (1 / M) ^ 2 = 1 := by field_simp
    calc
      Selector.value q = M ^ 2 * ((1 / M) ^ 2 * Selector.value q) := by
        rw [← mul_assoc, hinv, one_mul]
      _ ≤ M ^ 2 * (Benchmark.splitValue (1 / M) +
          (∑ i, q i ^ 2) / M ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hcollision hM2.le
      _ = M ^ 2 * Benchmark.splitValue (1 / M) + (∑ i, q i ^ 2) / 2 := by
        field_simp
  rw [hsquareq] at hbound
  change 0 ≤ Selector.value q - value p s at hcell
  dsimp only [M] at hbound
  have hsplit : ((∑ i, p i ^ 2) + s ^ 2 / n) / 2 =
      (∑ i, p i ^ 2) / 2 + s ^ 2 / (2 * n) := by
    field_simp [hnreal.ne']
  rw [hsplit] at hbound
  linarith
theorem value_le_split_add_square {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (s : ℝ) (hs : 0 ≤ s) :
    value p s ≤ (1 + (∑ i, p i) + s) ^ 2 *
        Benchmark.splitValue (1 / (1 + (∑ i, p i) + s)) +
      (∑ i, p i ^ 2) / 2 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (max s (s ^ 2 / (2 * ε)))
  have hnreal : (0 : ℝ) < n := by
    exact lt_of_le_of_lt hs ((le_max_left _ _).trans_lt hn)
  have hn0 : 0 < n := by exact_mod_cast hnreal
  have hsn : s ≤ n := (le_max_left _ _).trans hn.le
  have hsmall : s ^ 2 / (2 * (n : ℝ)) < ε := by
    have h := (le_max_right s (s ^ 2 / (2 * ε))).trans_lt hn
    have h' := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp h
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * n)).mpr
    nlinarith [sq_nonneg s]
  linarith [value_le_split_add_square_error p hp s hs n hn0 hsn]
end Erdos1017.MultipartiteDust
namespace Erdos1017.MultipartiteProfiles
theorem normalizedValue_le_split_add_square {L : ℝ} {x : Profile}
    (hx : x ∈ space L) :
    normalizedValue x ≤ Benchmark.splitValue (1 / (1 + x.1)) +
      (∑' i, (x.2 i) ^ 2) / (2 * (1 + x.1) ^ 2) := by
  have hM : 0 < 1 + x.1 := by linarith [hx.1.1.1]
  have hM2 : 0 < (1 + x.1) ^ 2 := sq_pos_of_pos hM
  have hraw : limitValue x ≤ (1 + x.1) ^ 2 * Benchmark.splitValue (1 / (1 + x.1)) +
      (∑' i, (x.2 i) ^ 2) / 2 := by
    unfold limitValue
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨n, rfl⟩
    have hp : ∀ i : Fin n, 0 ≤ x.2 i.val ∧ x.2 i.val ≤ 1 :=
      fun i => ⟨hx.1.1.2 i.val, hx.1.2.2 i.val⟩
    have hsum : (∑ i : Fin n, x.2 i.val) + residual n x = x.1 := by
      rw [Fin.sum_univ_eq_sum_range]
      unfold residual
      ring
    have hsquares : (∑ i : Fin n, (x.2 i.val) ^ 2) ≤ ∑' i, (x.2 i) ^ 2 := by
      simpa only [← Fin.sum_univ_eq_sum_range] using
        Summable.sum_le_tsum (Finset.range n) (fun i _ => sq_nonneg (x.2 i))
          (squares_summable hx)
    have h := MultipartiteDust.value_le_split_add_square
      (fun i : Fin n => x.2 i.val) hp (residual n x) (residual_nonneg hx n)
    unfold finiteValue
    rw [add_assoc, hsum] at h
    linarith
  unfold normalizedValue
  apply (div_le_iff₀ hM2).mpr
  calc
    limitValue x ≤ (1 + x.1) ^ 2 * Benchmark.splitValue (1 / (1 + x.1)) +
        (∑' i, (x.2 i) ^ 2) / 2 := hraw
    _ = (Benchmark.splitValue (1 / (1 + x.1)) +
        (∑' i, (x.2 i) ^ 2) / (2 * (1 + x.1) ^ 2)) * (1 + x.1) ^ 2 := by
      field_simp
end Erdos1017.MultipartiteProfiles
end
end
-- MultipartiteDenseComparison
section
noncomputable section
namespace Erdos1017.MultipartiteProfiles
open scoped BigOperators
theorem missingDensity_pos {L : ℝ} {x : Profile} (hx : x ∈ space L) : 0 < missingDensity x := by
  have hM : 0 < 1 + x.1 := by linarith [hx.1.1.1]
  have hQ : 0 ≤ ∑' i, (x.2 i) ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  unfold missingDensity
  positivity
theorem normalizedValue_le_benchmark_of_dense {L : ℝ} {x : Profile}
    (hx : x ∈ space L) (hd : 153 / 338 ≤ density x) :
    normalizedValue x ≤ benchmark (density x) := by
  let a := 1 / (1 + x.1)
  let r := Real.sqrt (2 * missingDensity x)
  let q := (∑' i, (x.2 i) ^ 2) / (1 + x.1) ^ 2
  have hM : 0 < 1 + x.1 := by linarith [hx.1.1.1]
  have ha : 0 < a := by dsimp [a]; positivity
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 2 * missingDensity x :=
    Real.sq_sqrt (by have := missingDensity_pos hx; positivity)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hmoment : r ^ 2 = a ^ 2 + q := by
    rw [hr2]
    dsimp [a, q, missingDensity]
    field_simp
  have har : a ≤ r := by nlinarith
  have hdensity : density x = (1 - r ^ 2) / 2 := by
    unfold density
    rw [hr2]
    ring
  have hrhi : r ≤ 4 / 13 := by rw [hdensity] at hd; nlinarith
  have hcollision : normalizedValue x ≤ Benchmark.splitValue a + q / 2 := by
    have h := normalizedValue_le_split_add_square hx
    dsimp only [a, q]
    convert h using 1
    field_simp
  rw [hdensity]
  exact DenseMultipartite.collision_bound_le_benchmark ha har hrhi hmoment hcollision
end Erdos1017.MultipartiteProfiles
end
end
-- DustPointPromotion
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.MultipartiteDust
def prependDustPoint {m : ℕ} (C : Coefficients m) : Coefficients (m + 1)
  | .inl j => Fin.cases (linear C) (head C) j
  | .inr (.inl (j, k)) => Fin.cases (Fin.cases 0 (incident C) k)
      (fun j => Fin.cases (incident C j) (fun k => pair C j k) k) j
  | .inr (.inr (.inl j)) => Fin.cases (penalty C) (incident C) j
  | .inr (.inr (.inr b)) => C (.inr (.inr (.inr b)))
theorem prependDustPoint_objective {m : ℕ} (C : Coefficients m)
    (p : Fin m → ℝ) (z s : ℝ) :
    objective (Fin.cons z p) s (prependDustPoint C) = objective p s C +
      z * (linear C - (∑ j, incident C j * p j) - penalty C * s) := by
  simp only [objective, head, pair, incident, linear, penalty, prependDustPoint,
    Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.cases_zero, Fin.cases_succ,
    Fin.succ_pos, Fin.succ_lt_succ_iff, Fin.not_lt_zero, ↓reduceIte,
    zero_mul, mul_zero, zero_add, mul_one]
  have hrow : (∑ j, C (.inr (.inr (.inl j))) * z * p j) =
      z * ∑ j, C (.inr (.inr (.inl j))) * p j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hrow]
  ring
theorem prependDustPoint_gain {m : ℕ} (C : Coefficients m)
    (p : Fin m → ℝ) (z s : ℝ) :
    objective (Fin.cons z p) (s - z) (prependDustPoint C) =
      objective p s C + penalty C * z ^ 2 / 2 := by
  rw [prependDustPoint_objective, objective_dust_split, objective_dust_split]
  ring
theorem prependDustPoint_charge {m : ℕ} (C : Coefficients m)
    (X : Selector.Selection (m + 1)) (k : ℕ) :
    charge (prependDustPoint C) X k =
      charge C (fun j => X j.succ) (k + if X 0 then 1 else 0) := by
  have hbits : (fun j => Selector.bit (X j)) =
      Fin.cons (Selector.bit (X 0)) (fun j => Selector.bit (X j.succ)) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> rfl
  rw [DustCellBridge.charge_eq_objective, hbits, prependDustPoint_objective,
    DustCellBridge.charge_eq_objective]
  simp only [penalty, prependDustPoint]
  cases hX : X 0
  · simp [Selector.bit]
  · simp only [↓reduceIte, Selector.bit]
    rw [objective_dust_split, objective_dust_split]
    push_cast
    unfold penalty
    ring
theorem prependDustPoint_feasible {m : ℕ} {C : Coefficients m}
    (hC : C ∈ feasible m) : prependDustPoint C ∈ feasible (m + 1) := by
  have hb (c : Coordinate (m + 1)) :
      0 ≤ prependDustPoint C c ∧ prependDustPoint C c ≤ 1 := by
    rcases c with j | (⟨j, k⟩ | (j | b))
    · refine Fin.cases ?_ (fun j => ?_) j
      · exact ⟨hC.1.1 _, hC.1.2 _⟩
      · exact ⟨hC.1.1 _, hC.1.2 _⟩
    · refine Fin.cases ?_ (fun j => ?_) j
      · refine Fin.cases ?_ (fun k => ?_) k
        · exact ⟨le_rfl, zero_le_one⟩
        · exact ⟨hC.1.1 _, hC.1.2 _⟩
      · refine Fin.cases ?_ (fun k => ?_) k
        · exact ⟨hC.1.1 _, hC.1.2 _⟩
        · exact ⟨hC.1.1 _, hC.1.2 _⟩
    · refine Fin.cases ?_ (fun j => ?_) j
      · exact ⟨hC.1.1 _, hC.1.2 _⟩
      · exact ⟨hC.1.1 _, hC.1.2 _⟩
    · exact ⟨hC.1.1 _, hC.1.2 _⟩
  refine ⟨⟨fun c => (hb c).1, fun c => (hb c).2⟩, ?_⟩
  intro X k
  rw [prependDustPoint_charge]
  exact hC.2 _ _
end Erdos1017.MultipartiteDust
namespace Erdos1017.MultipartiteCountableDual
def prependDustPoint (D : Coefficients) : Coefficients
  | .inl 0 => linear D
  | .inl (j + 1) => head D j
  | .inr (.inl (0, 0)) => 0
  | .inr (.inl (0, k + 1)) => incident D k
  | .inr (.inl (j + 1, 0)) => incident D j
  | .inr (.inl (j + 1, k + 1)) => pair D j k
  | .inr (.inr (.inl 0)) => penalty D
  | .inr (.inr (.inl (j + 1))) => incident D j
  | .inr (.inr (.inr b)) => D (.inr (.inr (.inr b)))
theorem restrict_prependDustPoint (D : Coefficients) (n : ℕ) :
    restrict (n + 1) (prependDustPoint D) =
      MultipartiteDust.prependDustPoint (restrict n D) := by
  funext c
  rcases c with j | (⟨j, k⟩ | (j | b))
  · refine Fin.cases ?_ (fun j => ?_) j <;> rfl
  · refine Fin.cases ?_ (fun j => ?_) j
    · refine Fin.cases ?_ (fun k => ?_) k <;> rfl
    · refine Fin.cases ?_ (fun k => ?_) k <;> rfl
  · refine Fin.cases ?_ (fun j => ?_) j <;> rfl
  · rfl
theorem prependDustPoint_feasible {D : Coefficients} (hD : D ∈ feasible) :
    prependDustPoint D ∈ feasible := by
  apply feasible_of_all_restrict
  intro n
  cases n with
  | zero =>
    have heq : restrict 0 (prependDustPoint D) = restrict 0 D := by
      funext c
      rcases c with j | (⟨j, k⟩ | (j | b))
      · exact Fin.elim0 j
      · exact Fin.elim0 j
      · exact Fin.elim0 j
      · rfl
    rw [heq]
    exact restrict_mem_feasible hD 0
  | succ n =>
    rw [restrict_prependDustPoint]
    exact MultipartiteDust.prependDustPoint_feasible (restrict_mem_feasible hD n)
theorem prependDustPoint_gain {D : Coefficients} (hD : D ∈ feasible)
    (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j) (hsum : Summable p)
    (z s : ℝ) (hz : 0 ≤ z) :
    objective (prependMass z p) (s - z) (prependDustPoint D) =
      objective p s D + penalty D * z ^ 2 / 2 := by
  have hleft := (objective_restrict_tendsto (prependMass z p)
    (prependMass_nonneg p hp z hz) (prependMass_summable p hsum z) (s - z)
    (prependDustPoint_feasible hD).1).comp (Filter.tendsto_add_atTop_nat 1)
  have hright := (objective_restrict_tendsto p hp hsum s hD.1).add_const
    (penalty D * z ^ 2 / 2)
  apply tendsto_nhds_unique hleft
  apply Filter.Tendsto.congr' _ hright
  apply Filter.Eventually.of_forall
  intro n
  have hmass : (fun j : Fin (n + 1) => prependMass z p j.val) =
      Fin.cons z (fun j : Fin n => p j.val) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> rfl
  dsimp only [Function.comp_def]
  rw [restrict_prependDustPoint, hmass, MultipartiteDust.prependDustPoint_gain]
  rfl
end Erdos1017.MultipartiteCountableDual
end
end
-- MultipartiteCountableIntegral
section
noncomputable section
namespace Erdos1017.MultipartiteCountableMeasure
open MeasureTheory
open scoped BigOperators
local instance : MeasurableSpace Label := ⊤
local instance (n : ℕ) : MeasurableSpace (Option (Fin n)) := ⊤
local instance (n : ℕ) : MeasurableSpace (DustCommonRealization.Label n) := ⊤
variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableEq Ω]
theorem integral_prefix_kernel (ν : Measure Ω) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (s : ℝ) (hs : 0 ≤ s) (D : MultipartiteCountableDual.Coefficients) (n : ℕ) :
    (∫ z, physicalKernel D z ∂PhysicalPrimal.graphDemand (prefixMeasure ν p s n) edgeSet) / 2 =
      MultipartiteDust.objective (fun i : Fin n => p i.val) s
        (MultipartiteCountableDual.restrict n D) := by
  have hm := (embedVertex_measurable (Ω := Ω) n).prodMap (embedVertex_measurable (Ω := Ω) n)
  change (∫ z, physicalKernel D z ∂PhysicalPrimal.graphDemand (prefixMeasure ν p s n)
    (PhysicalCellLift.edgeSet ({.inr ()} : Finset Label))) / 2 = _
  rw [← map_finite_graphDemand ν p s n,
    integral_map hm.aemeasurable (physicalKernel_measurable D).aestronglyMeasurable]
  have heq : (fun z => physicalKernel (Ω := Ω) D
      (Prod.map (embedVertex n) (embedVertex n) z)) =
      DustCommonRealization.physicalKernel (MultipartiteCountableDual.restrict n D) := by
    funext z
    exact kernel_embed D n z.1.1 z.2.1
  rw [heq, PhysicalPrimal.graphDemand]
  have ha (i : DustCommonRealization.Label n) :
      0 ≤ DustCommonRealization.masses (fun i : Fin n => p i.val) s i := by
    cases i with
    | inl i => cases i <;>
        simp [DustCommonRealization.masses, Multipartite.anchorMasses, Option.elim', hp]
    | inr i => exact hs
  rw [← PhysicalCellLift.demand_eq_restrict_product (fun _ => ν) _ ha]
  exact (DustCommonRealization.integral_physicalKernel ν (fun i : Fin n => p i.val)
    (fun i => hp i.val) s hs (MultipartiteCountableDual.restrict n D)).2
omit [MeasurableEq Ω] in
theorem integral_prefix_error (ν : Measure Ω) [IsProbabilityMeasure ν]
    (p : ℕ → ℝ) (hsum : Summable p) (s : ℝ)
    {D : MultipartiteCountableDual.Coefficients} (hD : D ∈ MultipartiteCountableDual.feasible)
    (n : ℕ) :
    |(∫ z, physicalKernel D z ∂PhysicalPrimal.graphDemand (vertexMeasure ν p s) edgeSet) / 2 -
      (∫ z, physicalKernel D z ∂PhysicalPrimal.graphDemand (prefixMeasure ν p s n) edgeSet) / 2| ≤
      ((prefixMeasure ν p s n).real Set.univ + (tailMeasure ν p n).real Set.univ) *
        (tailMeasure ν p n).real Set.univ := by
  have := prefixMeasure_finite ν p hsum s n
  have := tailMeasure_finite ν p hsum n
  have : IsFiniteMeasure (PhysicalPrimal.graphDemand (prefixMeasure ν p s n) edgeSet) := by
    unfold PhysicalPrimal.graphDemand
    infer_instance
  have : IsFiniteMeasure (PhysicalPrimal.tailDemand
      (prefixMeasure ν p s n) (tailMeasure ν p n) edgeSet) := by
    unfold PhysicalPrimal.tailDemand
    infer_instance
  rw [vertexMeasure_eq_prefix_add_tail ν p s n, PhysicalPrimal.graphDemand_add,
    integral_add_measure (physicalKernel_integrable hD _) (physicalKernel_integrable hD _)]
  have heq (a b : ℝ) : (a + b) / 2 - a / 2 = b / 2 := by ring
  rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hb : |∫ z, physicalKernel D z ∂PhysicalPrimal.tailDemand
      (prefixMeasure ν p s n) (tailMeasure ν p n) edgeSet| ≤
      (PhysicalPrimal.tailDemand (prefixMeasure ν p s n) (tailMeasure ν p n) edgeSet).real
        Set.univ := by
    simpa only [Real.norm_eq_abs, one_mul] using
      (norm_integral_le_of_norm_le_const (μ := PhysicalPrimal.tailDemand
        (prefixMeasure ν p s n) (tailMeasure ν p n) edgeSet)
        (f := physicalKernel D) (C := 1)
        (Filter.Eventually.of_forall (fun z => norm_kernel_le_one hD z.1.1 z.2.1)))
  exact (div_le_div_of_nonneg_right hb (by norm_num)).trans
    (PhysicalPrimal.tailDemand_mass_bound (prefixMeasure ν p s n) (tailMeasure ν p n) edgeSet)
theorem integral_kernel (ν : Measure Ω) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : Summable p) (s : ℝ) (hs : 0 ≤ s)
    {D : MultipartiteCountableDual.Coefficients} (hD : D ∈ MultipartiteCountableDual.feasible) :
    (∫ z, physicalKernel D z ∂PhysicalPrimal.graphDemand (vertexMeasure ν p s) edgeSet) / 2 =
      MultipartiteCountableDual.objective p s D := by
  let I := (∫ z, physicalKernel D z ∂PhysicalPrimal.graphDemand (vertexMeasure ν p s) edgeSet) / 2
  let a (n : ℕ) := (∫ z, physicalKernel D z ∂PhysicalPrimal.graphDemand
    (prefixMeasure ν p s n) edgeSet) / 2
  have hmass (n : ℕ) : (prefixMeasure ν p s n).real Set.univ +
      (tailMeasure ν p n).real Set.univ = 1 + s + ∑' i, p i := by
    rw [prefixMeasure_mass ν p hp s hs, tailMeasure_mass ν p hp hsum]
    ring
  have hzero : Filter.Tendsto (fun n => I - a n) Filter.atTop (nhds 0) := by
    apply squeeze_zero_norm (fun n => ?_)
      (show Filter.Tendsto (fun n => (1 + s + ∑' i, p i) *
          (tailMeasure ν p n).real Set.univ) Filter.atTop (nhds 0) from by
        simpa using (tailMeasure_mass_tendsto_zero ν p hp hsum).const_mul
          (1 + s + ∑' i, p i))
    simpa only [Real.norm_eq_abs, hmass] using integral_prefix_error ν p hsum s hD n
  have hI : Filter.Tendsto a Filter.atTop (nhds I) := by
    simpa only [sub_sub_cancel, sub_zero] using
      (tendsto_const_nhds (x := I)).sub hzero
  have hobj : Filter.Tendsto a Filter.atTop
      (nhds (MultipartiteCountableDual.objective p s D)) := by
    dsimp only [a]
    simp_rw [integral_prefix_kernel ν p hp s hs]
    exact MultipartiteCountableDual.objective_restrict_tendsto p hp hsum s hD.1
  exact tendsto_nhds_unique hI hobj
end Erdos1017.MultipartiteCountableMeasure
end
end
-- MultipartiteLowDensity
section
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace Erdos1017.PhysicalPrimal
variable {V : Type*} [MeasurableSpace V]
theorem orderOccupation_mass (n : ℕ) (μ : Measure (Fin n → V))
    [IsFiniteMeasure μ] :
    (orderOccupation n μ).real Set.univ =
      (Fintype.card (PairIndex n) : ℝ) * μ.real Set.univ := by
  classical
  have hm (ij : PairIndex n) : Measurable (fun v : Fin n → V =>
      (v ij.val.1, v ij.val.2)) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  unfold orderOccupation
  simp only [measureReal_def]
  rw [Measure.finsetSum_apply]
  simp only [Measure.map_apply (hm _) MeasurableSet.univ, Set.preimage_univ,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [ENNReal.toReal_mul]
  simp only [ENNReal.toReal_natCast]
private theorem six_le_card_pairIndex {n : ℕ} (hn : 3 ≤ n) :
    6 ≤ Fintype.card (PairIndex n) := by
  let f : PairIndex 3 → PairIndex n := fun ij =>
    ⟨(Fin.castLE hn ij.val.1, Fin.castLE hn ij.val.2), by
      intro h
      exact ij.property (Fin.castLE_injective hn h)⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    apply Prod.ext
    · exact Fin.castLE_injective hn (congrArg (fun k : PairIndex n => k.val.1) hij)
    · exact Fin.castLE_injective hn (congrArg (fun k : PairIndex n => k.val.2) hij)
  exact (show Fintype.card (PairIndex 3) = 6 by decide) ▸ Fintype.card_le_of_injective f hf
theorem three_cost_le_pair_mass (μ : Laws V) [∀ n, IsFiniteMeasure (μ n)]
    (Λ : Measure (V × V)) [IsFiniteMeasure Λ]
    (hzero : μ 0 = 0) (hone : μ 1 = 0) (hbalance : occupation μ = Λ) :
    3 * cost μ ≤ Λ.real Set.univ / 2 + 2 * (μ 2).real Set.univ := by
  have hi : Integrable (fun _ : V × V => (1 : ℝ))
      (Measure.sum (fun n => orderOccupation n (μ n))) := by
    change Integrable _ (occupation μ)
    rw [hbalance]
    exact integrable_const 1
  have hs : Summable (fun n => (orderOccupation n (μ n)).real Set.univ) := by
    simpa using hi.summable_integral
  have hc := summable_mass_of_balance μ Λ hzero hone hbalance
  have hm : Λ.real Set.univ = ∑' n, (orderOccupation n (μ n)).real Set.univ := by
    simpa only [integral_const, smul_eq_mul, mul_one, ← hbalance, occupation] using
      integral_sum_measure hi
  have htwo : Summable (fun n : ℕ => if n = 2 then 2 * (μ 2).real Set.univ else 0) :=
    summable_of_ne_finset_zero (s := {2}) (by intro n hn; simp_all)
  have hle (n : ℕ) :
      3 * (μ n).real Set.univ ≤ (orderOccupation n (μ n)).real Set.univ / 2 +
        (if n = 2 then 2 * (μ 2).real Set.univ else 0) := by
    by_cases hn0 : n = 0
    · subst n
      simp [hzero]
    by_cases hn1 : n = 1
    · subst n
      simp [hone]
    by_cases hn2 : n = 2
    · subst n
      rw [orderOccupation_mass]
      norm_num [show Fintype.card (PairIndex 2) = 2 by decide]
      linarith
    have hn : 3 ≤ n := by omega
    have hcard : (6 : ℝ) ≤ Fintype.card (PairIndex n) := by
      exact_mod_cast six_le_card_pairIndex hn
    rw [orderOccupation_mass, ite_eq_right hn2]
    have hm0 : 0 ≤ (μ n).real Set.univ := ENNReal.toReal_nonneg
    nlinarith [mul_le_mul_of_nonneg_right hcard hm0]
  have hsum := (hc.mul_left 3).tsum_le_tsum hle ((hs.div_const 2).add htwo)
  rw [(hs.div_const 2).tsum_add htwo, tsum_div_const, tsum_ite_eq,
    ← hm, tsum_mul_left] at hsum
  exact hsum
theorem integral_slack_le_gap (μ : Laws V) [∀ n, IsFiniteMeasure (μ n)]
    (Λ : Measure (V × V)) [IsFiniteMeasure Λ] (Y : V × V → ℝ)
    (hzero : μ 0 = 0) (hone : μ 1 = 0) (hbalance : occupation μ = Λ)
    (hY : Integrable Y Λ) (htest : ∀ n, ∀ᵐ v ∂μ n, charge Y v ≤ 1) (n : ℕ) :
    (μ n).real Set.univ - (∫ z, Y z ∂orderOccupation n (μ n)) / 2 ≤
      cost μ - (∫ z, Y z ∂Λ) / 2 := by
  have hi : Integrable Y (Measure.sum (fun n => orderOccupation n (μ n))) := by
    change Integrable Y (occupation μ)
    rw [hbalance]
    exact hY
  have horder (k : ℕ) : Integrable Y (orderOccupation k (μ k)) :=
    hi.mono_measure (Measure.le_sum (fun n => orderOccupation n (μ n)) k)
  have hcharge (k : ℕ) := integral_charge k (μ k) Y (horder k)
  have hc := summable_mass_of_balance μ Λ hzero hone hbalance
  have hq : Summable (fun k => ∫ v, charge Y v ∂μ k) := by
    convert (hasSum_integral_measure hi).summable.div_const 2 using 1
    funext k
    exact (hcharge k).2
  have hnonneg (k : ℕ) : 0 ≤ (μ k).real Set.univ - ∫ v, charge Y v ∂μ k := by
    have h := integral_mono_ae (hcharge k).1 (integrable_const (1 : ℝ)) (htest k)
    simpa only [integral_const, smul_eq_mul, mul_one] using sub_nonneg.mpr h
  have hsum : (∑' k, ((μ k).real Set.univ - ∫ v, charge Y v ∂μ k)) =
      cost μ - (∫ z, Y z ∂Λ) / 2 := by
    rw [hc.tsum_sub hq]
    unfold cost
    congr 1
    calc
      (∑' k, ∫ v, charge Y v ∂μ k) =
          ∑' k, (∫ z, Y z ∂orderOccupation k (μ k)) / 2 :=
        tsum_congr (fun k => (hcharge k).2)
      _ = (∫ z, Y z ∂Λ) / 2 := by
        rw [tsum_div_const, ← integral_sum_measure hi]
        change (∫ z, Y z ∂occupation μ) / 2 = _
        rw [hbalance]
  have hsingle := (hc.sub hq).le_tsum n (fun k _ => hnonneg k)
  rw [hsum] at hsingle
  rw [(hcharge n).2] at hsingle
  exact hsingle
theorem threshold_mass_lower_bound_of_balance (μ : Laws V)
    [∀ n, IsFiniteMeasure (μ n)] (Λ : Measure (V × V)) [IsFiniteMeasure Λ]
    (Y : V × V → ℝ) (hYm : Measurable Y) (hY : Integrable Y Λ)
    (hcap : ∀ z, Y z ≤ 1) (hzero : μ 0 = 0) (hone : μ 1 = 0)
    (hbalance : occupation μ = Λ) (htest : ∀ n, ∀ᵐ v ∂μ n, charge Y v ≤ 1)
    (ζ : ℝ) (hζ : 0 < ζ) :
    3 * cost μ - Λ.real Set.univ / 2 -
        2 * (cost μ - (∫ z, Y z ∂Λ) / 2) / ζ ≤
      Λ.real {z | 1 - ζ < Y z} := by
  let ρ := orderOccupation 2 (μ 2)
  have hρ : ρ ≤ Λ := by
    rw [← hbalance]
    exact Measure.le_sum (fun n => orderOccupation n (μ n)) 2
  have : IsFiniteMeasure ρ := isFiniteMeasure_of_le Λ hρ
  have hi := hY.mono_measure hρ
  have hs : Integrable (fun z => 1 - Y z) ρ := (integrable_const 1).sub hi
  have hb : MeasurableSet {z | Y z ≤ 1 - ζ} := measurableSet_le hYm measurable_const
  have hmarkov := setIntegral_ge_of_const_le_real (μ := ρ) hb (measure_ne_top _ _)
    (f := fun z => 1 - Y z) (c := ζ) (by intro z hz; dsimp at hz ⊢; linarith)
    hs.integrableOn
  have hnonneg : 0 ≤ᵐ[ρ] (fun z => 1 - Y z) :=
    Filter.Eventually.of_forall (fun z => sub_nonneg.mpr (hcap z))
  have hrestrict := setIntegral_le_integral (s := {z | Y z ≤ 1 - ζ}) hs hnonneg
  have hslack := integral_slack_le_gap μ Λ Y hzero hone hbalance hY htest 2
  have hm : ρ.real Set.univ = 2 * (μ 2).real Set.univ := by
    rw [show ρ = orderOccupation 2 (μ 2) from rfl, orderOccupation_mass]
    norm_num [show Fintype.card (PairIndex 2) = 2 by decide]
  have hslack' : (∫ z, 1 - Y z ∂ρ) ≤
      2 * (cost μ - (∫ z, Y z ∂Λ) / 2) := by
    rw [integral_sub (integrable_const 1) hi, integral_const, smul_eq_mul, mul_one, hm]
    change (μ 2).real Set.univ - (∫ z, Y z ∂ρ) / 2 ≤ _ at hslack
    linarith
  have hbad : ρ.real {z | Y z ≤ 1 - ζ} ≤
      2 * (cost μ - (∫ z, Y z ∂Λ) / 2) / ζ := by
    apply (le_div_iff₀ hζ).mpr
    nlinarith
  have hgood : ρ.real {z | 1 - ζ < Y z} =
      ρ.real Set.univ - ρ.real {z | Y z ≤ 1 - ζ} := by
    simpa only [Set.compl_ofPred, not_le] using measureReal_compl (μ := ρ) hb
  have hle : ρ.real {z | 1 - ζ < Y z} ≤ Λ.real {z | 1 - ζ < Y z} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (hρ _)
  rw [hgood, hm] at hle
  have hmass := three_cost_le_pair_mass μ Λ hzero hone hbalance
  linarith
theorem threshold_mass_lower_bound_of_near_optimal (A : V → V → Prop)
    (Λ : Measure (V × V)) [IsFiniteMeasure Λ] (Y : V × V → ℝ)
    (hYm : Measurable Y) (hY : Integrable Y Λ) (hcap : ∀ z, Y z ≤ 1)
    (htest : ∀ n (v : Fin n → V),
      (∀ i j, i ≠ j → A (v i) (v j)) → charge Y v ≤ 1)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ μ : Laws V,
      (∀ n, IsFiniteMeasure (μ n)) ∧ Feasible A Λ μ ∧
        cost μ < (∫ z, Y z ∂Λ) / 2 + ε)
    (ζ : ℝ) (hζ : 0 < ζ) :
    3 * ((∫ z, Y z ∂Λ) / 2) - Λ.real Set.univ / 2 ≤
      Λ.real {z | 1 - ζ < Y z} := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨μ, hf, hμ, hc⟩ := happrox (ε * ζ / 2) (by positivity)
  let (n : ℕ) : IsFiniteMeasure (μ n) := hf n
  have ht (n : ℕ) : ∀ᵐ v ∂μ n, charge Y v ≤ 1 := by
    filter_upwards [hμ.2.2.1 n] with v hv
    exact htest n v hv
  have hweak := weak_duality μ Y Λ hμ.2.2.2 hY
    (summable_mass_of_balance μ Λ hμ.1 hμ.2.1 hμ.2.2.2) ht
  have hthreshold := threshold_mass_lower_bound_of_balance μ Λ Y hYm hY hcap
    hμ.1 hμ.2.1 hμ.2.2.2 ht ζ hζ
  have hgap : 2 * (cost μ - (∫ z, Y z ∂Λ) / 2) / ζ < ε := by
    apply (div_lt_iff₀ hζ).mpr
    nlinarith
  linarith
theorem unit_edge_mass_lower_bound (A : V → V → Prop)
    (Λ : Measure (V × V)) [IsFiniteMeasure Λ] (Y : V × V → ℝ)
    (hYm : Measurable Y) (hY : Integrable Y Λ) (hcap : ∀ z, Y z ≤ 1)
    (htest : ∀ n (v : Fin n → V),
      (∀ i j, i ≠ j → A (v i) (v j)) → charge Y v ≤ 1)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ μ : Laws V,
      (∀ n, IsFiniteMeasure (μ n)) ∧ Feasible A Λ μ ∧
        cost μ < (∫ z, Y z ∂Λ) / 2 + ε) :
    3 * ((∫ z, Y z ∂Λ) / 2) - Λ.real Set.univ / 2 ≤
      Λ.real {z | Y z = 1} := by
  let S : ℕ → Set (V × V) := fun n => {z | 1 - 1 / ((n : ℝ) + 1) < Y z}
  have hSm (n : ℕ) : MeasurableSet (S n) :=
    measurableSet_lt measurable_const hYm
  have hSanti : Antitone S := by
    intro i j hij z hz
    have hrecip : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    change 1 - 1 / ((j : ℝ) + 1) < Y z at hz
    change 1 - 1 / ((i : ℝ) + 1) < Y z
    linarith
  have hinter : (⋂ n, S n) = {z | Y z = 1} := by
    ext z
    constructor
    · intro hz
      have hz' : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 1) ≤ Y z := by
        intro n
        exact (Set.mem_iInter.mp hz n).le
      have hlim : Filter.Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1))
          Filter.atTop (nhds (1 : ℝ)) := by
        simpa using tendsto_const_nhds.sub
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact le_antisymm (hcap z) (le_of_tendsto hlim (Filter.Eventually.of_forall hz'))
    · intro hz
      apply Set.mem_iInter.mpr
      intro n
      change 1 - 1 / ((n : ℝ) + 1) < Y z
      rw [hz]
      have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hlim := tendsto_measure_iInter_atTop (μ := Λ)
    (fun n => (hSm n).nullMeasurableSet) hSanti ⟨0, measure_ne_top _ _⟩
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top Λ (⋂ n, S n))).comp hlim
  rw [hinter] at hreal
  apply ge_of_tendsto hreal
  exact Filter.Eventually.of_forall fun n =>
    threshold_mass_lower_bound_of_near_optimal A Λ Y hYm hY hcap htest happrox
      (1 / ((n : ℝ) + 1)) (by positivity)
end Erdos1017.PhysicalPrimal
namespace Erdos1017.MultipartiteCountableMeasure
local instance : MeasurableSpace Label := ⊤
variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableEq Ω]
theorem unit_edge_mass_lower_bound (ν : Measure Ω) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] {L : ℝ} {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.space L) {D : MultipartiteCountableDual.Coefficients}
    (hD : D ∈ MultipartiteCountableDual.feasible)
    (hopt : MultipartiteCountableDual.objective x.2 (MultipartiteProfiles.dust x) D =
      MultipartiteProfiles.limitValue x) :
    let Λ := PhysicalPrimal.graphDemand
      (vertexMeasure ν x.2 (MultipartiteProfiles.dust x)) edgeSet
    3 * MultipartiteProfiles.limitValue x - Λ.real Set.univ / 2 ≤
      Λ.real {z | physicalKernel D z = 1} := by
  let Λ := PhysicalPrimal.graphDemand
    (vertexMeasure ν x.2 (MultipartiteProfiles.dust x)) edgeSet
  have := vertexMeasure_finite ν x.2 (MultipartiteProfiles.atoms_summable hx)
    (MultipartiteProfiles.dust x)
  have : IsFiniteMeasure Λ := by dsimp only [Λ, PhysicalPrimal.graphDemand]; infer_instance
  have hobj : (∫ z, physicalKernel D z ∂Λ) / 2 = MultipartiteProfiles.limitValue x := by
    rw [show Λ = PhysicalPrimal.graphDemand
      (vertexMeasure ν x.2 (MultipartiteProfiles.dust x)) edgeSet from rfl,
      integral_kernel ν x.2 hx.1.1.2 (MultipartiteProfiles.atoms_summable hx)
        (MultipartiteProfiles.dust x) (MultipartiteProfiles.dust_nonneg hx) hD, hopt]
  have hcap (z : (Label × Ω) × (Label × Ω)) : physicalKernel D z ≤ 1 :=
    (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs, physicalKernel] using norm_kernel_le_one hD z.1.1 z.2.1)
  have happrox (ε : ℝ) (hε : 0 < ε) : ∃ μ : PhysicalPrimal.Laws (Label × Ω),
      (∀ n, IsFiniteMeasure (μ n)) ∧
        PhysicalPrimal.Feasible (fun a b => (a, b) ∈ edgeSet) Λ μ ∧
          PhysicalPrimal.cost μ < (∫ z, physicalKernel D z ∂Λ) / 2 + ε := by
    obtain ⟨μ, hf, hμ, hc⟩ := exists_partition_near_limit ν hx ε hε
    exact ⟨μ, hf, hμ, by simpa only [hobj] using hc⟩
  have h := PhysicalPrimal.unit_edge_mass_lower_bound
    (fun a b => (a, b) ∈ edgeSet) Λ (physicalKernel D)
    (physicalKernel_measurable D) (physicalKernel_integrable hD Λ) hcap
    (fun _ v hv => physical_clique_test hD v hv) happrox
  simpa only [hobj] using h
end Erdos1017.MultipartiteCountableMeasure
end
end
-- MultipartiteCarrierMass
section
noncomputable section
namespace Erdos1017.MultipartiteCountableMeasure
open MeasureTheory
open scoped BigOperators ENNReal
local instance carrierMassMeasurableSpaceLabel : MeasurableSpace Label := ⊤
variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableEq Ω]
private def unitEdgeCoefficients : MultipartiteCountableDual.Coefficients
  | .inl _ => 1
  | .inr (.inl _) => -1
  | .inr (.inr (.inl _)) => -1
  | .inr (.inr (.inr b)) => if b then -1 else 1
private theorem unitEdge_kernel {a b : Label} (hab : a ≠ b ∨ a = .inr ()) :
    kernel unitEdgeCoefficients a b = 1 := by
  rcases a with a | a <;> rcases b with b | b
  · cases a with
    | none =>
      cases b with
      | none => simp at hab
      | some j => rfl
    | some i =>
      cases b with
      | none => rfl
      | some j =>
        have hij : i ≠ j := by simpa using hab
        simp only [kernel]
        split_ifs with h₁ h₂
        · norm_num [MultipartiteCountableDual.pair, unitEdgeCoefficients]
        · norm_num [MultipartiteCountableDual.pair, unitEdgeCoefficients]
        · exact False.elim (hij (by omega))
  · cases a <;> norm_num [kernel, MultipartiteCountableDual.linear,
      MultipartiteCountableDual.incident, unitEdgeCoefficients]
  · cases b <;> norm_num [kernel, MultipartiteCountableDual.linear,
      MultipartiteCountableDual.incident, unitEdgeCoefficients]
  · norm_num [kernel, MultipartiteCountableDual.penalty, unitEdgeCoefficients]
private theorem integral_unitEdge (η : Measure (Label × Ω)) [IsFiniteMeasure η] :
    (∫ z, physicalKernel unitEdgeCoefficients z ∂PhysicalPrimal.graphDemand η edgeSet) =
      (PhysicalPrimal.graphDemand η edgeSet).real Set.univ := by
  have heq : physicalKernel (Ω := Ω) unitEdgeCoefficients =ᵐ[
      PhysicalPrimal.graphDemand η edgeSet] (fun _ => (1 : ℝ)) := by
    filter_upwards [ae_restrict_mem (edgeSet_measurable (Ω := Ω))] with z hz
    apply unitEdge_kernel
    simpa only [Finset.mem_singleton] using hz.2
  rw [integral_congr_ae heq]
  simp only [integral_const, smul_eq_mul, mul_one]
private theorem finite_pair_sum {n : ℕ} (p : Fin n → ℝ) :
    2 * (∑ i, ∑ j, if i < j then p i * p j else 0) =
      (∑ i, p i) ^ 2 - ∑ i, (p i) ^ 2 := by
  have hswap : (∑ i, ∑ j, if j < i then p i * p j else 0) =
      ∑ i, ∑ j, if i < j then p i * p j else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> ring
  have hterm (i j : Fin n) : p i * p j =
      (if i = j then (p i) ^ 2 else 0) + (if i < j then p i * p j else 0) +
        (if j < i then p i * p j else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, ne_of_lt h, not_lt.mpr h.le]
    · simp [pow_two]
    · simp [h, ne_of_gt h, not_lt.mpr h.le]
  have hsq : (∑ i, p i) ^ 2 = (∑ i, (p i) ^ 2) +
      (∑ i, ∑ j, if i < j then p i * p j else 0) +
        (∑ i, ∑ j, if j < i then p i * p j else 0) := by
    rw [pow_two, Fintype.sum_mul_sum]
    have heq : (∑ i, ∑ j, p i * p j) = ∑ i, ∑ j,
        ((if i = j then (p i) ^ 2 else 0) + (if i < j then p i * p j else 0) +
          (if j < i then p i * p j else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact hterm i j
    rw [heq]
    simp only [Finset.sum_add_distrib]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    simp
  rw [hswap] at hsq
  linarith
private theorem unitEdge_objective {n : ℕ} (p : Fin n → ℝ) (s : ℝ) :
    MultipartiteDust.objective p s (MultipartiteCountableDual.restrict n unitEdgeCoefficients) =
      (s + ∑ i, p i) + ((s + ∑ i, p i) ^ 2 - ∑ i, (p i) ^ 2) / 2 := by
  have hp := finite_pair_sum p
  simp only [MultipartiteDust.objective, MultipartiteDust.head, MultipartiteDust.pair,
    MultipartiteDust.incident, MultipartiteDust.linear, MultipartiteDust.penalty,
    MultipartiteCountableDual.restrict, MultipartiteCountableDual.head,
    MultipartiteCountableDual.pair, MultipartiteCountableDual.incident,
    unitEdgeCoefficients, Bool.false_eq_true, ite_false, ite_true,
    one_mul, neg_one_mul]
  have hpair : (∑ i, ∑ j, -(if i < j then 1 else 0) * p i * p j) =
      -(∑ i, ∑ j, if i < j then p i * p j else 0) := by
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> ring
  rw [hpair]
  simp only [sub_neg_eq_add, ← Finset.sum_mul, Finset.sum_neg_distrib]
  nlinarith
theorem prefix_graphDemand_mass (ν : Measure Ω) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : Summable p) (s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    (PhysicalPrimal.graphDemand (prefixMeasure ν p s n) edgeSet).real Set.univ / 2 =
      (s + ∑ i ∈ Finset.range n, p i) +
        ((s + ∑ i ∈ Finset.range n, p i) ^ 2 - ∑ i ∈ Finset.range n, (p i) ^ 2) / 2 := by
  have := prefixMeasure_finite ν p hsum s n
  have h := integral_prefix_kernel ν p hp s hs unitEdgeCoefficients n
  rw [integral_unitEdge, unitEdge_objective] at h
  have hsq : (∑ i : Fin n, (p i) ^ 2) = ∑ i ∈ Finset.range n, (p i) ^ 2 :=
    Fin.sum_univ_eq_sum_range (fun i => (p i) ^ 2) n
  simpa only [Fin.sum_univ_eq_sum_range, hsq] using h
theorem graphDemand_mass (ν : Measure Ω) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : Summable p) (hsquares : Summable (fun i => (p i) ^ 2))
    (s : ℝ) (hs : 0 ≤ s) :
    (PhysicalPrimal.graphDemand (vertexMeasure ν p s) edgeSet).real Set.univ / 2 =
      (s + ∑' i, p i) + ((s + ∑' i, p i) ^ 2 - ∑' i, (p i) ^ 2) / 2 := by
  have := vertexMeasure_finite ν p hsum s
  let I := (PhysicalPrimal.graphDemand (vertexMeasure ν p s) edgeSet).real Set.univ / 2
  let a (n : ℕ) := (PhysicalPrimal.graphDemand (prefixMeasure ν p s n) edgeSet).real Set.univ / 2
  have herror (n : ℕ) : I - a n =
      (PhysicalPrimal.tailDemand (prefixMeasure ν p s n) (tailMeasure ν p n) edgeSet).real
        Set.univ / 2 := by
    have := prefixMeasure_finite ν p hsum s n
    have := tailMeasure_finite ν p hsum n
    have : IsFiniteMeasure (PhysicalPrimal.graphDemand (prefixMeasure ν p s n) edgeSet) := by
      unfold PhysicalPrimal.graphDemand
      infer_instance
    have : IsFiniteMeasure (PhysicalPrimal.tailDemand
        (prefixMeasure ν p s n) (tailMeasure ν p n) edgeSet) := by
      unfold PhysicalPrimal.tailDemand
      infer_instance
    dsimp only [I, a]
    rw [vertexMeasure_eq_prefix_add_tail ν p s n, PhysicalPrimal.graphDemand_add,
      measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _)]
    ring
  have hmass (n : ℕ) : (prefixMeasure ν p s n).real Set.univ +
      (tailMeasure ν p n).real Set.univ = 1 + s + ∑' i, p i := by
    rw [prefixMeasure_mass ν p hp s hs, tailMeasure_mass ν p hp hsum]
    ring
  have hzero : Filter.Tendsto (fun n => I - a n) Filter.atTop (nhds 0) := by
    apply squeeze_zero' (f := fun n => I - a n)
      (g := fun n => (1 + s + ∑' i, p i) * (tailMeasure ν p n).real Set.univ)
    · exact Filter.Eventually.of_forall fun n => by rw [herror]; positivity
    · exact Filter.Eventually.of_forall fun n => by
        have := prefixMeasure_finite ν p hsum s n
        have := tailMeasure_finite ν p hsum n
        rw [herror]
        simpa only [hmass] using PhysicalPrimal.tailDemand_mass_bound
          (prefixMeasure ν p s n) (tailMeasure ν p n) edgeSet
    · simpa using (tailMeasure_mass_tendsto_zero ν p hp hsum).const_mul
        (1 + s + ∑' i, p i)
  have hI : Filter.Tendsto a Filter.atTop (nhds I) := by
    simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := I)).sub hzero
  have htotal : Filter.Tendsto (fun n => s + ∑ i ∈ Finset.range n, p i) Filter.atTop
      (nhds (s + ∑' i, p i)) := tendsto_const_nhds.add hsum.hasSum.tendsto_sum_nat
  have hformula : Filter.Tendsto a Filter.atTop
      (nhds ((s + ∑' i, p i) + ((s + ∑' i, p i) ^ 2 - ∑' i, (p i) ^ 2) / 2)) := by
    have h := htotal.add (((htotal.pow 2).sub hsquares.hasSum.tendsto_sum_nat).div_const 2)
    simpa only [a, prefix_graphDemand_mass ν p hp hsum s hs] using h
  exact tendsto_nhds_unique hI hformula
theorem profile_graphDemand_mass (ν : Measure Ω) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] {L : ℝ} {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.space L) :
    (PhysicalPrimal.graphDemand
      (vertexMeasure ν x.2 (MultipartiteProfiles.dust x)) edgeSet).real Set.univ / 2 =
        x.1 + (x.1 ^ 2 - ∑' i, (x.2 i) ^ 2) / 2 := by
  have h := graphDemand_mass ν x.2 hx.1.1.2 (MultipartiteProfiles.atoms_summable hx)
    (MultipartiteProfiles.squares_summable hx) (MultipartiteProfiles.dust x)
    (MultipartiteProfiles.dust_nonneg hx)
  convert h using 1
  rw [MultipartiteProfiles.dust_eq_sub_tsum hx]
  ring
end Erdos1017.MultipartiteCountableMeasure
end
end
-- MultipartiteLowDensityCarrier
section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Erdos1017.MultipartiteCountableMeasure
local instance lowDensityCarrierMeasurableSpaceLabel : MeasurableSpace Label := ⊤
variable {Ω : Type*} [MeasurableSpace Ω]
private def positiveLabel (p : ℕ → ℝ) (s : ℝ) : Label → Prop
  | .inl none => True
  | .inl (some i) => 0 < p i
  | .inr _ => 0 < s
private theorem ae_positive_label (ν : Measure Ω) (p : ℕ → ℝ)
    (hp : ∀ i, 0 ≤ p i) (s : ℝ) (hs : 0 ≤ s) :
    ∀ᵐ v ∂vertexMeasure ν p s, positiveLabel p s v.1 := by
  have hm : MeasurableSet {v : Label × Ω | positiveLabel p s v.1} :=
    (Set.to_countable {i : Label | positiveLabel p s i}).measurableSet.preimage measurable_fst
  have hc (i : Label) (hi : positiveLabel p s i) :
      ∀ᵐ v ∂component ν i, positiveLabel p s v.1 := by
    apply (ae_map_iff (measurable_const.prodMk measurable_id).aemeasurable hm).mpr
    exact Filter.Eventually.of_forall (fun _ => hi)
  rw [vertexMeasure, ae_add_measure_iff, ae_add_measure_iff]
  refine ⟨⟨hc (.inl none) trivial, ?_⟩, ?_⟩
  · by_cases hs0 : 0 < s
    · rw [Measure.ae_ennreal_smul_measure_iff (ne_of_gt (ENNReal.ofReal_pos.mpr hs0))]
      exact hc (.inr ()) hs0
    · have heq : s = 0 := le_antisymm (le_of_not_gt hs0) hs
      simp [heq]
  · apply Measure.ae_sum_iff.mpr
    intro i
    by_cases hpi : 0 < p i
    · unfold headMeasure
      rw [Measure.ae_ennreal_smul_measure_iff (ne_of_gt (ENNReal.ofReal_pos.mpr hpi))]
      exact hc (.inl (some i)) hpi
    · have heq : p i = 0 := le_antisymm (le_of_not_gt hpi) (hp i)
      simp [headMeasure, heq]
private theorem unit_kernel_forces_dust {p : ℕ → ℝ} {s : ℝ}
    {D : MultipartiteCountableDual.Coefficients} (hD : D ∈ MultipartiteCountableDual.feasible)
    (hhead : ∀ i, 0 < p i → MultipartiteCountableDual.head D i < 1)
    (a b : Label) (ha : positiveLabel p s a) (hb : positiveLabel p s b)
    (hunit : kernel D a b = 1) :
    0 < s ∧ MultipartiteCountableDual.linear D = 1 := by
  rcases a with a | ⟨⟩ <;> rcases b with b | ⟨⟩
  · cases a with
    | none =>
      cases b with
      | none => norm_num [kernel] at hunit
      | some j => exact False.elim ((ne_of_lt (hhead j hb)) hunit)
    | some i =>
      cases b with
      | none => exact False.elim ((ne_of_lt (hhead i ha)) hunit)
      | some j =>
        have hnonneg : 0 ≤ if i < j then MultipartiteCountableDual.pair D i j
            else if j < i then MultipartiteCountableDual.pair D j i else 0 := by
          split_ifs <;> first | exact hD.1.1 _ | exact le_rfl
        dsimp only [kernel] at hunit
        linarith
  · cases a with
    | none => exact ⟨hb, hunit⟩
    | some i =>
      have hnonneg := hD.1.1 (.inr (.inr (.inl i)))
      change 0 ≤ D (.inr (.inr (.inl i))) at hnonneg
      change -D (.inr (.inr (.inl i))) = 1 at hunit
      linarith
  · cases b with
    | none => exact ⟨ha, hunit⟩
    | some i =>
      have hnonneg := hD.1.1 (.inr (.inr (.inl i)))
      change 0 ≤ D (.inr (.inr (.inl i))) at hnonneg
      change -D (.inr (.inr (.inl i))) = 1 at hunit
      linarith
  · have hnonneg := hD.1.1 (.inr (.inr (.inr true)))
    change 0 ≤ D (.inr (.inr (.inr true))) at hnonneg
    change -D (.inr (.inr (.inr true))) = 1 at hunit
    linarith
theorem unit_dust_of_unit_mass (ν : Measure Ω) [IsProbabilityMeasure ν]
    [MeasurableEq Ω] (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : Summable p)
    (s : ℝ) (hs : 0 ≤ s) {D : MultipartiteCountableDual.Coefficients}
    (hD : D ∈ MultipartiteCountableDual.feasible)
    (hhead : ∀ i, 0 < p i → MultipartiteCountableDual.head D i < 1)
    (hunit : 0 < (PhysicalPrimal.graphDemand (vertexMeasure ν p s) edgeSet).real
      {z | physicalKernel D z = 1}) :
    0 < s ∧ MultipartiteCountableDual.linear D = 1 := by
  have := vertexMeasure_finite ν p hsum s
  have hP := ae_positive_label ν p hp s hs
  have hm : MeasurableSet {z : (Label × Ω) × (Label × Ω) |
      positiveLabel p s z.1.1 ∧ positiveLabel p s z.2.1} := by
    have hlabel : MeasurableSet {v : Label × Ω | positiveLabel p s v.1} :=
      (Set.to_countable {i : Label | positiveLabel p s i}).measurableSet.preimage measurable_fst
    exact (hlabel.preimage measurable_fst).inter (hlabel.preimage measurable_snd)
  have hprod : ∀ᵐ z ∂(vertexMeasure ν p s).prod (vertexMeasure ν p s),
      positiveLabel p s z.1.1 ∧ positiveLabel p s z.2.1 := by
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    filter_upwards [hP] with v hv
    filter_upwards [hP] with w hw
    exact ⟨hv, hw⟩
  have hpair : ∀ᵐ z ∂PhysicalPrimal.graphDemand (vertexMeasure ν p s) edgeSet,
      positiveLabel p s z.1.1 ∧ positiveLabel p s z.2.1 :=
    ae_mono (Measure.restrict_le_self) hprod
  by_contra hfail
  have hn : ∀ᵐ z ∂PhysicalPrimal.graphDemand (vertexMeasure ν p s) edgeSet,
      physicalKernel D z ≠ 1 := by
    filter_upwards [hpair] with z hz
    change ¬physicalKernel D z = 1
    intro h
    exact hfail (unit_kernel_forces_dust hD hhead z.1.1 z.2.1 hz.1 hz.2 h)
  have hzero : (PhysicalPrimal.graphDemand (vertexMeasure ν p s) edgeSet)
      {z | physicalKernel D z = 1} = 0 := by
    simpa only [not_not] using ae_iff.mp hn
  rw [measureReal_def, hzero, ENNReal.toReal_zero] at hunit
  exact (lt_irrefl 0) hunit
end Erdos1017.MultipartiteCountableMeasure
namespace Erdos1017.MultipartiteCountableDual
local instance unitDustLabelMeasurableSpace : MeasurableSpace MultipartiteCountableMeasure.Label := ⊤
theorem penalty_eq_one_of_linear_eq_one {D : Coefficients} (hD : D ∈ feasible)
    (hlinear : linear D = 1) : penalty D = 1 := by
  have ht := hD.2 0 (fun _ => false) 2
  norm_num [MultipartiteDust.charge, MultipartiteDust.linear, MultipartiteDust.penalty,
    restrict] at ht
  change 2 * linear D ≤ 1 + penalty D at ht
  rw [hlinear] at ht
  have hupper : penalty D ≤ 1 := hD.1.2 _
  linarith
theorem unit_dust_of_value_gt_third {L : ℝ} {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.space L) {D : Coefficients} (hD : D ∈ feasible)
    (hopt : objective x.2 (MultipartiteProfiles.dust x) D = MultipartiteProfiles.limitValue x)
    (hhead : ∀ i, 0 < x.2 i → head D i < 1)
    (hlarge : (x.1 + (x.1 ^ 2 - ∑' i, (x.2 i) ^ 2) / 2) / 3 <
      MultipartiteProfiles.limitValue x) :
    0 < MultipartiteProfiles.dust x ∧ linear D = 1 ∧ penalty D = 1 := by
  let ν : Measure ℝ := volume.restrict (Set.Icc 0 1)
  have : IsProbabilityMeasure ν := by
    constructor
    simp [ν, Real.volume_Icc]
  have hbound := MultipartiteCountableMeasure.unit_edge_mass_lower_bound ν hx hD hopt
  dsimp only at hbound
  rw [MultipartiteCountableMeasure.profile_graphDemand_mass ν hx] at hbound
  have hpositive : 0 < (PhysicalPrimal.graphDemand
      (MultipartiteCountableMeasure.vertexMeasure ν x.2 (MultipartiteProfiles.dust x))
        MultipartiteCountableMeasure.edgeSet).real
          {z | MultipartiteCountableMeasure.physicalKernel D z = 1} := by
    linarith
  obtain ⟨hs, hlinear⟩ := MultipartiteCountableMeasure.unit_dust_of_unit_mass ν x.2 hx.1.1.2
    (MultipartiteProfiles.atoms_summable hx) (MultipartiteProfiles.dust x)
    (MultipartiteProfiles.dust_nonneg hx) hD hhead hpositive
  exact ⟨hs, hlinear, penalty_eq_one_of_linear_eq_one hD hlinear⟩
end Erdos1017.MultipartiteCountableDual
end
end
-- MultipartiteLowDensityComparison
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.MultipartiteCountableDual
theorem exists_moment_improvement_of_unit_dust {D : Coefficients} (hD : D ∈ feasible)
    (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1) (hsum : Summable p)
    (s : ℝ) (hs : 0 < s) (hpen : penalty D = 1)
    (i : ℕ) (hi : 0 < p i) (hti : head D i < 1) :
    ∃ q : ℕ → ℝ, (∀ k, 0 ≤ q k) ∧ (∀ k, q k ≤ 1) ∧ Summable q ∧
      ∃ t : ℝ, 0 ≤ t ∧ t + (∑' k, q k) = s + (∑' k, p k) ∧
        (∑' k, (q k) ^ 2) = (∑' k, (p k) ^ 2) ∧ objective p s D < value q t := by
  let η := min s (p i) / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hηs : η < s := by dsimp [η]; linarith [min_le_left s (p i)]
  have hηi : η < p i := by dsimp [η]; linarith [min_le_right s (p i)]
  have hη1 : η ≤ 1 := hηi.le.trans (hp1 i)
  let u := Real.sqrt ((p i) ^ 2 - η ^ 2)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = (p i) ^ 2 - η ^ 2 := Real.sq_sqrt (by nlinarith)
  have hui : u < p i := by nlinarith [sq_pos_of_pos hη]
  let δ := p i - u
  have hδ : 0 < δ := sub_pos.mpr hui
  have hδeq : p i - δ = u := by dsimp [δ]; ring
  let r := prependMass η p
  have hr : ∀ k, 0 ≤ r k := prependMass_nonneg p hp η hη.le
  have hrsum : Summable r := prependMass_summable p hsum η
  have hr1 (k : ℕ) : r k ≤ 1 := by
    cases k with
    | zero => exact hη1
    | succ k => exact hp1 k
  have hri : r (i + 1) = p i := rfl
  let q := Function.update r (i + 1) u
  have hq (k : ℕ) : 0 ≤ q k := by
    by_cases hk : k = i + 1
    · subst k
      simpa [q] using hu
    · simpa [q, Function.update_of_ne, hk] using hr k
  have hq1 (k : ℕ) : q k ≤ 1 := by
    by_cases hk : k = i + 1
    · subst k
      simpa [q] using hui.le.trans (hp1 i)
    · simpa [q, Function.update_of_ne, hk] using hr1 k
  have hqsum : Summable q := hrsum.update (i + 1) u
  let t := s - η + δ
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have htotal : t + (∑' k, q k) = s + (∑' k, p k) := by
    rw [show q = Function.update r (i + 1) u from rfl,
      (hrsum.hasSum.update (i + 1) u).tsum_eq, hri,
      show r = prependMass η p from rfl, prependMass_tsum p hsum η]
    dsimp only [t, δ]
    ring
  have hsqsum : Summable (fun k => (p k) ^ 2) := by
    apply hsum.of_norm_bounded
    intro k
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [hp k, hp1 k]
  have hrsqsum : Summable (fun k => (r k) ^ 2) := by
    have heq : (fun k => (r k) ^ 2) = prependMass (η ^ 2) (fun k => (p k) ^ 2) := by
      funext k
      cases k <;> rfl
    rw [heq]
    exact prependMass_summable _ hsqsum _
  have hqmoment : (∑' k, (q k) ^ 2) = (∑' k, (p k) ^ 2) := by
    have heq : (fun k => (q k) ^ 2) =
        Function.update (fun k => (r k) ^ 2) (i + 1) (u ^ 2) := by
      funext k
      by_cases hk : k = i + 1 <;> simp [q, Function.update_of_ne, hk]
    rw [heq, (hrsqsum.hasSum.update (i + 1) (u ^ 2)).tsum_eq, hri,
      show r = prependMass η p from rfl, prependMass_square_tsum p hsqsum η, hu2]
    ring
  let F := prependDustPoint D
  have hF : F ∈ feasible := prependDustPoint_feasible hD
  obtain ⟨E, hE, hEobj⟩ := exists_completed_head_objective hF r hr hrsum
    (s - η) (by linarith) (i + 1) 1 0 δ hδ (by rw [hri, sub_zero, hδeq]; exact hu)
  have hqdef : Function.update r (i + 1) (r (i + 1) - 0 - δ) = q := by
    rw [hri, sub_zero, hδeq]
  have hobj : objective q t E = objective r (s - η) F -
      repeatPenalty F (i + 1) * (p i * δ - δ ^ 2 / 2) := by
    simp only [physicalObjective_eq_objective, sub_self, zero_mul, add_zero] at hEobj
    rw [hqdef, sub_zero, Function.update_eq_self, hri] at hEobj
    exact hEobj
  have hK : repeatPenalty F (i + 1) < 1 :=
    (repeatPenalty_le_head hF (i + 1)).trans_lt hti
  have hcorrection : p i * δ - δ ^ 2 / 2 = η ^ 2 / 2 := by
    dsimp only [δ]
    nlinarith [hu2]
  have hgain : objective p s D < objective q t E := by
    rw [hobj, show F = prependDustPoint D from rfl,
      show r = prependMass η p from rfl, prependDustPoint_gain hD p hp hsum η s hη.le,
      hpen, hcorrection]
    nlinarith [mul_pos (sub_pos.mpr hK) (sq_pos_of_pos hη)]
  exact ⟨q, hq, hq1, hqsum, t, ht, htotal, hqmoment,
    hgain.trans_le (objective_le_value q hq hqsum t hE)⟩
end Erdos1017.MultipartiteCountableDual
namespace Erdos1017.MultipartiteProfiles
def oneHeadValue (T Q : ℝ) : ℝ :=
  MultipartiteCountableDual.value (fun k => if k = 0 then Real.sqrt Q else 0)
    (T - Real.sqrt Q)
theorem oneHead_mass_bounds {L : ℝ} {x : Profile} (hx : x ∈ space L) :
    0 ≤ Real.sqrt (∑' i, (x.2 i) ^ 2) ∧
      Real.sqrt (∑' i, (x.2 i) ^ 2) ≤ 1 ∧
      0 ≤ x.1 - Real.sqrt (∑' i, (x.2 i) ^ 2) := by
  have hQ : (∑' i, (x.2 i) ^ 2) ≤ 1 := by
    apply le_of_tendsto (squares_summable hx).hasSum.tendsto_sum_nat
    exact Filter.Eventually.of_forall fun n => hx.2.2.2 n
  have hQT : (∑' i, (x.2 i) ^ 2) ≤ x.1 ^ 2 := by
    apply le_of_tendsto (squares_summable hx).hasSum.tendsto_sum_nat
    apply Filter.Eventually.of_forall
    intro n
    have hs : 0 ≤ ∑ i ∈ Finset.range n, x.2 i :=
      Finset.sum_nonneg (fun i _ => hx.1.1.2 i)
    have hsum := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.range n)
      (fun i _ => hx.1.1.2 i)
    exact hsum.trans (by nlinarith [hx.2.2.1 n, hx.1.1.1])
  refine ⟨Real.sqrt_nonneg _, ?_, ?_⟩
  · exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by simpa using hQ⟩
  · exact sub_nonneg.mpr ((Real.sqrt_le_iff).mpr ⟨hx.1.1.1, hQT⟩)
theorem oneHeadValue_eq_finite (T Q : ℝ) :
    oneHeadValue T Q =
      MultipartiteDust.value (fun _ : Fin 1 => Real.sqrt Q) (T - Real.sqrt Q) := by
  let p : ℕ → ℝ := fun k => if k = 0 then Real.sqrt Q else 0
  have hp (k : ℕ) : 0 ≤ p k := by dsimp only [p]; split_ifs <;> positivity
  have hsum : Summable p := summable_of_ne_finset_zero (s := {0}) (by
    intro k hk
    simp only [Finset.mem_singleton] at hk
    simp [p, hk])
  have hobj (D : MultipartiteCountableDual.Coefficients) :
      MultipartiteCountableDual.objective p (T - Real.sqrt Q) D =
        MultipartiteDust.objective (fun _ : Fin 1 => Real.sqrt Q) (T - Real.sqrt Q)
          (MultipartiteCountableDual.restrict 1 D) := by
    have hpair : (∑' z : ℕ × ℕ, if z.1 < z.2 then
        MultipartiteCountableDual.pair D z.1 z.2 * p z.1 * p z.2 else 0) = 0 := by
      have hz (z : ℕ × ℕ) : (if z.1 < z.2 then
          MultipartiteCountableDual.pair D z.1 z.2 * p z.1 * p z.2 else 0) = 0 := by
        by_cases hz0 : z.1 = 0 <;> by_cases hz1 : z.2 = 0 <;> simp [p, hz0, hz1]
      simpa only [tsum_zero] using tsum_congr hz
    unfold MultipartiteCountableDual.objective
    rw [hpair]
    have hh : (∑' k, MultipartiteCountableDual.head D k * p k) =
        MultipartiteCountableDual.head D 0 * Real.sqrt Q := by
      rw [tsum_eq_single 0 (by intro k hk; simp [p, hk])]
      simp [p]
    have hi : (∑' k, MultipartiteCountableDual.incident D k * p k * (T - Real.sqrt Q)) =
        MultipartiteCountableDual.incident D 0 * Real.sqrt Q * (T - Real.sqrt Q) := by
      rw [tsum_eq_single 0 (by intro k hk; simp [p, hk])]
      simp [p]
    rw [hh, hi]
    simp [MultipartiteDust.objective, MultipartiteCountableDual.restrict,
      MultipartiteDust.head, MultipartiteDust.linear, MultipartiteDust.pair,
      MultipartiteDust.incident, MultipartiteDust.penalty, MultipartiteCountableDual.head,
      MultipartiteCountableDual.linear, MultipartiteCountableDual.incident,
      MultipartiteCountableDual.penalty]
  change MultipartiteCountableDual.value p (T - Real.sqrt Q) = _
  apply le_antisymm
  · obtain ⟨D, hD, heq⟩ := MultipartiteCountableDual.exists_value_eq p hp hsum (T - Real.sqrt Q)
    rw [heq, hobj]
    exact MultipartiteDust.objective_le_value _ _ _
      (MultipartiteCountableDual.restrict_mem_feasible hD 1)
  · have h := MultipartiteCountableDual.finite_value_le_value p hp hsum (T - Real.sqrt Q) 1
    have hprefix : (fun k : Fin 1 => p k.val) = fun _ : Fin 1 => Real.sqrt Q := by
      funext k
      simp [p, Fin.eq_zero k]
    rwa [hprefix] at h
theorem limitValue_eq_oneHeadValue_of_second_zero {L : ℝ} {x : Profile}
    (hx : x ∈ space L) (hsecond : x.2 1 = 0) :
    limitValue x = oneHeadValue x.1 (∑' k, (x.2 k) ^ 2) := by
  have htail (k : ℕ) (hk : k ≠ 0) : x.2 k = 0 := by
    have hle := hx.2.1 (by omega : 1 ≤ k)
    rw [hsecond] at hle
    exact le_antisymm hle (hx.1.1.2 k)
  have hsum : (∑' k, x.2 k) = x.2 0 := tsum_eq_single 0 (by intro k hk; exact htail k hk)
  have hsq : (∑' k, (x.2 k) ^ 2) = (x.2 0) ^ 2 :=
    tsum_eq_single 0 (by intro k hk; rw [htail k hk]; norm_num)
  have hsqrt : Real.sqrt (∑' k, (x.2 k) ^ 2) = x.2 0 := by
    rw [hsq, Real.sqrt_sq (hx.1.1.2 0)]
  have hheads : (fun k => if k = 0 then Real.sqrt (∑' j, (x.2 j) ^ 2) else 0) = x.2 := by
    funext k
    by_cases hk : k = 0
    · simp [hk, hsqrt]
    · simp [hk, htail k hk]
  rw [oneHeadValue, hheads, hsqrt, ← hsum, ← dust_eq_sub_tsum hx,
    MultipartiteCountableDual.value_eq_profile_limit hx]
theorem limitValue_le_max_oneHead {L : ℝ} {x : Profile} (hx : x ∈ space L) :
    limitValue x ≤ max (oneHeadValue x.1 (∑' i, (x.2 i) ^ 2))
      ((x.1 + (x.1 ^ 2 - ∑' i, (x.2 i) ^ 2) / 2) / 3) := by
  by_contra h
  have hgt := lt_of_not_ge h
  obtain ⟨y, hy, hymax, hydust, D, hD, hopt, hstrict⟩ :=
    MultipartiteCountableDual.exists_greatest_dust_strict_optimum L x.1
      (∑' i, (x.2 i) ^ 2) ⟨x, hx, rfl, rfl⟩
  have hxy := hymax x ⟨hx, rfl, rfl⟩
  have hone : oneHeadValue x.1 (∑' i, (x.2 i) ^ 2) < limitValue y :=
    (le_max_left _ _).trans_lt (hgt.trans_le hxy)
  have hlarge : (y.1 + (y.1 ^ 2 - ∑' i, (y.2 i) ^ 2) / 2) / 3 < limitValue y := by
    rw [hy.2.1, hy.2.2]
    exact (le_max_right _ _).trans_lt (hgt.trans_le hxy)
  have h1 : 0 < y.2 1 := by
    by_contra h1
    have hz : y.2 1 = 0 := le_antisymm (le_of_not_gt h1) (hy.1.1.1.2 1)
    have heq := limitValue_eq_oneHeadValue_of_second_zero hy.1 hz
    rw [hy.2.1, hy.2.2] at heq
    linarith
  have h0 : 0 < y.2 0 := h1.trans_le (hy.1.2.1 (by omega : 0 ≤ 1))
  have hhead (i : ℕ) (hi : 0 < y.2 i) : MultipartiteCountableDual.head D i < 1 := by
    by_cases hi0 : i = 0
    · subst i
      exact (hstrict 0 1 (by omega) h0 h1).2
    · exact (hstrict i 0 hi0 hi h0).2
  have hunit := MultipartiteCountableDual.unit_dust_of_value_gt_third
    hy.1 hD hopt hhead hlarge
  obtain ⟨q, hq, hq1, hqsum, t, ht, htotal, hmoment, hgain⟩ :=
    MultipartiteCountableDual.exists_moment_improvement_of_unit_dust hD y.2
      hy.1.1.1.2 hy.1.1.2.2 (atoms_summable hy.1) (dust y)
      hunit.1 hunit.2.2 0 h0 (hhead 0 h0)
  have hT : t + (∑' k, q k) = y.1 := by
    rw [htotal, dust_eq_sub_tsum hy.1]
    ring
  have hQ : (∑' k, (q k) ^ 2) ≤ 1 := by
    rw [hmoment]
    apply le_of_tendsto (squares_summable hy.1).hasSum.tendsto_sum_nat
    exact Filter.Eventually.of_forall fun n => hy.1.2.2.2 n
  obtain ⟨w, hw, hwT, hwdust, hwQ, hwvalue⟩ := exists_sorted_representative
    q hq hq1 hqsum t ht L (hT.le.trans hy.1.1.2.1) hQ
  have hwmoment : w ∈ momentFiber L x.1 (∑' i, (x.2 i) ^ 2) := by
    refine ⟨hw, ?_, ?_⟩
    · rw [hwT, hT, hy.2.1]
    · rw [hwQ, hmoment, hy.2.2]
  rw [hopt, hwvalue] at hgain
  exact (not_lt_of_ge (hymax w hwmoment)) hgain
end Erdos1017.MultipartiteProfiles
namespace Erdos1017.MultipartiteCountableDual
theorem value_le_max_oneHead (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∀ i, p i ≤ 1) (hsum : Summable p) (s : ℝ) (hs : 0 ≤ s)
    (hQ : (∑' i, (p i) ^ 2) ≤ 1) :
    value p s ≤ max
      (MultipartiteProfiles.oneHeadValue (s + ∑' i, p i) (∑' i, (p i) ^ 2))
      (((s + ∑' i, p i) + ((s + ∑' i, p i) ^ 2 - ∑' i, (p i) ^ 2) / 2) / 3) := by
  obtain ⟨x, hx, hxT, hxdust, hxQ, hxvalue⟩ :=
    MultipartiteProfiles.exists_sorted_representative p hp hp1 hsum s hs
      (s + ∑' i, p i) le_rfl hQ
  have h := MultipartiteProfiles.limitValue_le_max_oneHead hx
  rwa [hxT, hxQ, ← hxvalue] at h
end Erdos1017.MultipartiteCountableDual
namespace Erdos1017.MultipartiteDust
theorem value_le_max_oneHead {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (s : ℝ) (hs : 0 ≤ s)
    (hQ : (∑ i, (p i) ^ 2) ≤ 1) :
    value p s ≤ max
      (MultipartiteProfiles.oneHeadValue (s + ∑ i, p i) (∑ i, (p i) ^ 2))
      (((s + ∑ i, p i) + ((s + ∑ i, p i) ^ 2 - ∑ i, (p i) ^ 2) / 2) / 3) := by
  let q : ℕ → ℝ := fun k => if hk : k < m then p ⟨k, hk⟩ else 0
  have hq (k : ℕ) : 0 ≤ q k := by
    dsimp only [q]
    split_ifs with hk
    · exact (hp ⟨k, hk⟩).1
    · exact le_rfl
  have hq1 (k : ℕ) : q k ≤ 1 := by
    dsimp only [q]
    split_ifs with hk
    · exact (hp ⟨k, hk⟩).2
    · exact zero_le_one
  have hqsum : Summable q := summable_of_ne_finset_zero (s := Finset.range m) (by
    intro k hk
    simp only [Finset.mem_range] at hk
    simp [q, hk])
  have htotal : (∑' k, q k) = ∑ i, p i := by
    rw [tsum_eq_sum (s := Finset.range m) (by
      intro k hk
      simp only [Finset.mem_range] at hk
      simp [q, hk]), ← Fin.sum_univ_eq_sum_range]
    simp [q]
  have hmoment : (∑' k, (q k) ^ 2) = ∑ i, (p i) ^ 2 := by
    rw [tsum_eq_sum (s := Finset.range m) (by
      intro k hk
      simp only [Finset.mem_range] at hk
      simp [q, hk]), ← Fin.sum_univ_eq_sum_range]
    simp [q]
  have hbound := MultipartiteCountableDual.value_le_max_oneHead q hq hq1 hqsum s hs
    (by rwa [hmoment])
  rw [htotal, hmoment] at hbound
  have hfinite := MultipartiteCountableDual.finite_value_le_value q hq hqsum s m
  have hprefix : (fun i : Fin m => q i.val) = p := by
    funext i
    simp [q]
  rw [hprefix] at hfinite
  exact hfinite.trans hbound
end Erdos1017.MultipartiteDust
end
end
-- BenchmarkLowDensityGuards
section
namespace Erdos1017.Benchmark
theorem twoHeadValue_ge_density {z : ℝ} (hz : z ∈ Set.Icc (2 / 3 : ℝ) (4 / 5)) :
    twoHeadDensity z ≤ twoHeadValue z := by
  have hgap : 0 ≤ (3 * z - 2) ^ 2 * (1 - z) * (3 * z - 1) /
      (24 * twoHeadDenominator z ^ 2) :=
    div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith [hz.2]))
      (by linarith [hz.1])) (by positivity)
  unfold twoHeadValue
  linarith
theorem twoHeadCurve_ge_epsilon_of_eighth_le {ε : ℝ}
    (hε : ε ∈ Set.Icc (1 / 8 : ℝ) (1 / 4)) : ε ≤ twoHeadCurve ε := by
  have hεC : epsilonC < ε := by linarith [epsilonC_lt_nine_eightieths, hε.1]
  obtain ⟨hz, heq⟩ := twoHeadInverse_spec ⟨hεC.le, hε.2⟩
  have hε0 : ε ≠ 0 := by linarith [hε.1]
  simp only [twoHeadCurve, hε0, ite_false, not_le.mpr hεC]
  exact heq.symm.le.trans (twoHeadValue_ge_density ⟨hz.1, hz.2.trans (le_of_lt zC_lt_four_fifths)⟩)
theorem benchmark_ge_missing_of_low {d : ℝ} (hd : d ∈ Set.Icc (1 / 4 : ℝ) (3 / 8)) :
    1 / 2 - d ≤ benchmark d := by
  by_cases hquarter : d ≤ 1 / 4
  · rw [benchmark_of_le_quarter hquarter]
    linarith [hd.1]
  have hhalf : d < 1 / 2 := by linarith [hd.2]
  have hε : 1 / 2 - d ∈ Set.Icc (1 / 8 : ℝ) (1 / 4) := by constructor <;> linarith [hd.1, hd.2]
  simp only [benchmark, hquarter, ite_false, hhalf, ite_true]
  exact (twoHeadCurve_ge_epsilon_of_eighth_le hε).trans (le_max_right _ _)
theorem benchmark_ge_third_of_low {d : ℝ} (hd : d ∈ Set.Icc (1 / 4 : ℝ) (3 / 8)) :
    d / 3 ≤ benchmark d := by
  have h : d / 3 ≤ 1 / 2 - d := by linarith [hd.2]
  exact h.trans (benchmark_ge_missing_of_low hd)
end Erdos1017.Benchmark
end
-- MultipartiteBenchmarkApplication
section
noncomputable section
namespace Erdos1017.MultipartiteProfiles
open scoped BigOperators
theorem density_eq_normalized_edge_mass {L : ℝ} {x : Profile} (hx : x ∈ space L) :
    density x = (x.1 + (x.1 ^ 2 - ∑' i, (x.2 i) ^ 2) / 2) / (1 + x.1) ^ 2 := by
  have hM : 0 < 1 + x.1 := by linarith [hx.1.1.1]
  unfold density missingDensity
  field_simp
  ring
theorem normalizedValue_le_benchmark_of_low_of_oneHead_bound
    {L : ℝ} {x : Profile} (hx : x ∈ space L)
    (hd : density x ∈ Set.Icc (1 / 4 : ℝ) (3 / 8))
    (hone : oneHeadValue x.1 (∑' i, (x.2 i) ^ 2) / (1 + x.1) ^ 2 ≤ benchmark (density x)) :
    normalizedValue x ≤ benchmark (density x) := by
  have hM : 0 < (1 + x.1) ^ 2 := by have := hx.1.1.1; positivity
  have hthird := Benchmark.benchmark_ge_third_of_low hd
  conv_lhs at hthird => rw [density_eq_normalized_edge_mass hx]
  have hthird' : ((x.1 + (x.1 ^ 2 - ∑' i, (x.2 i) ^ 2) / 2) / 3) / (1 + x.1) ^ 2 ≤
      benchmark (density x) := by
    convert hthird using 1
    ring
  apply (div_le_iff₀ hM).mpr
  exact (limitValue_le_max_oneHead hx).trans (max_le ((div_le_iff₀ hM).mp hone)
    ((div_le_iff₀ hM).mp hthird'))
theorem normalizedValue_le_benchmark_of_oneHead_family_bound
    (hfamily : ∀ L x, x ∈ space L → density x ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) →
      oneHeadValue x.1 (∑' i, (x.2 i) ^ 2) / (1 + x.1) ^ 2 ≤ benchmark (density x))
    {L : ℝ} {x : Profile} (hx : x ∈ space L) :
    normalizedValue x ≤ benchmark (density x) := by
  have hhalf : density x ≤ 1 / 2 := (density_mem_Icc hx).2
  by_cases hquarter : density x ≤ 1 / 4
  · exact normalizedValue_le_benchmark_of_le_quarter hx hquarter
  have hquarter' : 1 / 4 ≤ density x := (lt_of_not_ge hquarter).le
  by_cases hlow : density x ≤ 3 / 8
  · exact normalizedValue_le_benchmark_of_low_of_oneHead_bound hx ⟨hquarter', hlow⟩
      (hfamily L x hx ⟨hquarter', hhalf⟩)
  by_cases hdense : 153 / 338 ≤ density x
  · exact normalizedValue_le_benchmark_of_dense hx hdense
  apply normalizedValue_le_benchmark_on_comparison_window ?_ ?_ ?_ hx
    ⟨(lt_of_not_ge hlow).le, (lt_of_not_ge hdense).le⟩
  · intro R y hy hdy
    apply normalizedValue_le_benchmark_of_low_of_oneHead_bound hy
      (by rw [hdy]; norm_num)
    exact hfamily R y hy ⟨by rw [hdy]; norm_num, (density_mem_Icc hy).2⟩
  · intro R y hy hdy
    exact normalizedValue_le_benchmark_of_dense hy (by rw [hdy])
  · intro y hy hzero
    have hone := hfamily comparisonCutoff y hy.1
      ⟨by linarith [hy.2.1], (density_mem_Icc hy.1).2⟩
    change limitValue y / (1 + y.1) ^ 2 ≤ benchmark (density y)
    rw [limitValue_eq_oneHeadValue_of_second_zero hy.1 hzero]
    exact hone
end Erdos1017.MultipartiteProfiles
end
end
-- TwoHeadFamilyCertificates
section
noncomputable section
open scoped BigOperators unitInterval
namespace Erdos1017.TwoHeadFamilyCertificates
def gapPolynomial (S x : ℝ) : ℝ :=
  12 * (1 + x ^ 2) * (x + S - x ^ 2 / 2) -
    (1 + x + S) * (10 * x + (6 - 4 * x) * S - S ^ 2)
def branchValue (S x : ℝ) : ℝ := (10 * x + (6 - 4 * x) * S - S ^ 2) / 12
def rationalLower (S x : ℝ) : ℝ :=
  (1 + x ^ 2) * (x + S - x ^ 2 / 2) / (1 + x + S)
def splitLower (S x : ℝ) : ℝ :=
  (1 + x ^ 2) * (1 - Real.sqrt (1 + x ^ 2) / (1 + x + S))
private theorem tensor_bernstein_lower (n m : ℕ) (c : Fin (n + 1) → Fin (m + 1) → ℝ)
    (b : ℝ) (hc : ∀ i j, b ≤ c i j) (u v : I) :
    b ≤ ∑ i, ∑ j, c i j * bernstein n i u * bernstein m j v := by
  have hsum : (∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
      b * bernstein n i u * bernstein m j v) ≤
      ∑ i : Fin (n + 1), ∑ j : Fin (m + 1), c i j * bernstein n i u * bernstein m j v :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hc i j) bernstein_nonneg)
        bernstein_nonneg))
  simp only [← Finset.mul_sum, bernstein.probability, mul_one] at hsum
  exact hsum
theorem gap_lower_left {S x : ℝ} (hS : S ∈ Set.Icc (1 : ℝ) (4 / 3))
    (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    (23 / 54 : ℝ) ≤ gapPolynomial S x := by
  let u : I := ⟨3 * (S - 1), by constructor <;> nlinarith [hS.1, hS.2]⟩
  let v : I := ⟨2 * x, by constructor <;> nlinarith [hx.1, hx.2]⟩
  have hcert := tensor_bernstein_lower 3 4
    (fun i j => ![
      ![2, 11 / 8, 3 / 4, 1 / 2, 5 / 8],
      ![17 / 9, 89 / 72, 71 / 108, 19 / 36, 61 / 72],
      ![46 / 27, 113 / 108, 29 / 54, 119 / 216, 235 / 216],
      ![40 / 27, 91 / 108, 23 / 54, 131 / 216, 299 / 216]] i j) (23 / 54)
    (by
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num) u v
  convert hcert using 1
  norm_num [gapPolynomial, Fin.sum_univ_succ, bernstein_apply, Nat.choose, u, v]
  ring
theorem gap_lower_right {S x : ℝ} (hS : S ∈ Set.Icc (1 : ℝ) (4 / 3))
    (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) :
    (5 / 8 : ℝ) ≤ gapPolynomial S x := by
  let u : I := ⟨3 * (S - 1), by constructor <;> nlinarith [hS.1, hS.2]⟩
  let v : I := ⟨2 * x - 1, by constructor <;> nlinarith [hx.1, hx.2]⟩
  have hcert := tensor_bernstein_lower 3 4
    (fun i j => ![
      ![5 / 8, 3 / 4, 5 / 4, 17 / 8, 3],
      ![61 / 72, 7 / 6, 209 / 108, 227 / 72, 40 / 9],
      ![235 / 216, 13 / 8, 145 / 54, 461 / 108, 6],
      ![299 / 216, 467 / 216, 191 / 54, 595 / 108, 208 / 27]] i j) (5 / 8)
    (by
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num) u v
  convert hcert using 1
  norm_num [gapPolynomial, Fin.sum_univ_succ, bernstein_apply, Nat.choose, u, v]
  ring
theorem gap_upper_left {S x : ℝ} (hS : S ∈ Set.Icc (4 / 3 : ℝ) (5 / 3))
    (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    (17 / 108 : ℝ) ≤ gapPolynomial S x := by
  let u : I := ⟨3 * S - 4, by constructor <;> nlinarith [hS.1, hS.2]⟩
  let v : I := ⟨2 * x, by constructor <;> nlinarith [hx.1, hx.2]⟩
  have hcert := tensor_bernstein_lower 3 4
    (fun i j => ![
      ![40 / 27, 91 / 108, 23 / 54, 131 / 216, 299 / 216],
      ![34 / 27, 23 / 36, 17 / 54, 143 / 216, 121 / 72],
      ![1, 91 / 216, 23 / 108, 3 / 4, 439 / 216],
      ![20 / 27, 49 / 216, 17 / 108, 49 / 54, 535 / 216]] i j) (17 / 108)
    (by
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num) u v
  convert hcert using 1
  norm_num [gapPolynomial, Fin.sum_univ_succ, bernstein_apply, Nat.choose, u, v]
  ring
theorem gap_upper_right {S x : ℝ} (hS : S ∈ Set.Icc (4 / 3 : ℝ) (5 / 3))
    (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) :
    (299 / 216 : ℝ) ≤ gapPolynomial S x := by
  let u : I := ⟨3 * S - 4, by constructor <;> nlinarith [hS.1, hS.2]⟩
  let v : I := ⟨2 * x - 1, by constructor <;> nlinarith [hx.1, hx.2]⟩
  have hcert := tensor_bernstein_lower 3 4
    (fun i j => ![
      ![299 / 216, 467 / 216, 191 / 54, 595 / 108, 208 / 27],
      ![121 / 72, 583 / 216, 79 / 18, 27 / 4, 254 / 27],
      ![439 / 216, 179 / 54, 577 / 108, 1753 / 216, 304 / 27],
      ![535 / 216, 437 / 108, 695 / 108, 2083 / 216, 359 / 27]] i j) (299 / 216)
    (by
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num) u v
  convert hcert using 1
  norm_num [gapPolynomial, Fin.sum_univ_succ, bernstein_apply, Nat.choose, u, v]
  ring
theorem gapPolynomial_pos {S x : ℝ} (hS : S ∈ Set.Icc (1 : ℝ) (5 / 3))
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 < gapPolynomial S x := by
  by_cases hS' : S ≤ 4 / 3
  · by_cases hx' : x ≤ 1 / 2
    · exact (by norm_num : (0 : ℝ) < 23 / 54).trans_le
        (gap_lower_left ⟨hS.1, hS'⟩ ⟨hx.1, hx'⟩)
    · exact (by norm_num : (0 : ℝ) < 5 / 8).trans_le
        (gap_lower_right ⟨hS.1, hS'⟩ ⟨le_of_not_ge hx', hx.2⟩)
  · by_cases hx' : x ≤ 1 / 2
    · exact (by norm_num : (0 : ℝ) < 17 / 108).trans_le
        (gap_upper_left ⟨le_of_not_ge hS', hS.2⟩ ⟨hx.1, hx'⟩)
    · exact (by norm_num : (0 : ℝ) < 299 / 216).trans_le
        (gap_upper_right ⟨le_of_not_ge hS', hS.2⟩ ⟨le_of_not_ge hx', hx.2⟩)
theorem cleared_gap_identity (S x : ℝ) (hden : 1 + x + S ≠ 0) :
    12 * (1 + x + S) * (rationalLower S x - branchValue S x) = gapPolynomial S x := by
  unfold rationalLower branchValue gapPolynomial
  field_simp
theorem branchValue_lt_rationalLower {S x : ℝ} (hS : S ∈ Set.Icc (1 : ℝ) (5 / 3))
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : branchValue S x < rationalLower S x := by
  have hden : 0 < 1 + x + S := by linarith [hS.1, hx.1]
  have hpos := gapPolynomial_pos hS hx
  rw [← cleared_gap_identity S x hden.ne'] at hpos
  exact sub_pos.mp ((mul_pos_iff_of_pos_left (by positivity : 0 < 12 * (1 + x + S))).mp hpos)
theorem sqrt_one_add_sq_le (x : ℝ) : Real.sqrt (1 + x ^ 2) ≤ 1 + x ^ 2 / 2 := by
  apply (Real.sqrt_le_iff).mpr
  constructor
  · positivity
  · nlinarith [sq_nonneg (x ^ 2)]
theorem rationalLower_le_splitLower {S x : ℝ} (hS : 1 ≤ S) (hx : 0 ≤ x) :
    rationalLower S x ≤ splitLower S x := by
  have hden : 0 < 1 + x + S := by linarith
  have hroot := sqrt_one_add_sq_le x
  unfold rationalLower splitLower
  apply (div_le_iff₀ hden).mpr
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ 1 + x ^ 2 by positivity)
    (sub_nonneg.mpr hroot)]
theorem branchValue_lt_splitLower {S x : ℝ} (hS : S ∈ Set.Icc (1 : ℝ) (5 / 3))
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : branchValue S x < splitLower S x :=
  (branchValue_lt_rationalLower hS hx).trans_le (rationalLower_le_splitLower hS.1 hx.1)
end Erdos1017.TwoHeadFamilyCertificates
end
end
-- TwoHeadCountLaw
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.TwoHeadCountLaw
def cellValue (j t : ℕ) (x S : ℝ) : ℝ :=
  let J : ℝ := (j : ℝ) * ((j : ℝ) + 1)
  x * (1 - (t : ℝ) * ((t : ℝ) + 1) / J) +
    (2 * (j : ℝ) - 2 * ((j : ℝ) - (t : ℝ)) * x) * S / J - S ^ 2 / J
def floorMoment (t : ℕ) (S : ℝ) : ℝ := (t : ℝ) * (2 * S - (t : ℝ) - 1)
def conditionalMoment (x S : ℝ) (t : ℕ) : ℝ :=
  (S ^ 2 - x * floorMoment t S) / (1 - x)
def dual (j t : ℕ) : MultipartiteDust.Coefficients 1
  | .inl _ => 1 - (t : ℝ) * ((t : ℝ) + 1) / ((j : ℝ) * ((j : ℝ) + 1))
  | .inr (.inl _) => 0
  | .inr (.inr (.inl _)) =>
      2 * ((j : ℝ) - (t : ℝ)) / ((j : ℝ) * ((j : ℝ) + 1))
  | .inr (.inr (.inr false)) => 2 * (j : ℝ) / ((j : ℝ) * ((j : ℝ) + 1))
  | .inr (.inr (.inr true)) => 2 / ((j : ℝ) * ((j : ℝ) + 1))
theorem dual_feasible (j t : ℕ) (hj : 0 < j) (htj : t ≤ j) :
    dual j t ∈ MultipartiteDust.feasible 1 := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have htj' : (t : ℝ) ≤ j := by exact_mod_cast htj
  have hJ : 0 < (j : ℝ) * ((j : ℝ) + 1) := by positivity
  have hprod : (t : ℝ) * ((t : ℝ) + 1) ≤ (j : ℝ) * ((j : ℝ) + 1) := by
    nlinarith
  have hbox (c : MultipartiteDust.Coordinate 1) : 0 ≤ dual j t c ∧ dual j t c ≤ 1 := by
    rcases c with i | (ij | (i | b))
    · change 0 ≤ 1 - (t : ℝ) * ((t : ℝ) + 1) / ((j : ℝ) * ((j : ℝ) + 1)) ∧
        1 - (t : ℝ) * ((t : ℝ) + 1) / ((j : ℝ) * ((j : ℝ) + 1)) ≤ 1
      have hr0 : 0 ≤ (t : ℝ) * ((t : ℝ) + 1) / ((j : ℝ) * ((j : ℝ) + 1)) := by positivity
      have hr1 := (div_le_one hJ).mpr hprod
      constructor <;> linarith
    · exact ⟨le_rfl, zero_le_one⟩
    · change 0 ≤ 2 * ((j : ℝ) - (t : ℝ)) / ((j : ℝ) * ((j : ℝ) + 1)) ∧ _
      constructor
      · exact div_nonneg (by linarith) hJ.le
      · apply (div_le_one hJ).mpr
        nlinarith
    · cases b
      · change 0 ≤ 2 * (j : ℝ) / ((j : ℝ) * ((j : ℝ) + 1)) ∧ _
        constructor
        · positivity
        · apply (div_le_one hJ).mpr
          nlinarith
      · change 0 ≤ 2 / ((j : ℝ) * ((j : ℝ) + 1)) ∧ _
        constructor
        · positivity
        · apply (div_le_one hJ).mpr
          nlinarith
  refine ⟨⟨fun c => (hbox c).1, fun c => (hbox c).2⟩, ?_⟩
  intro X k
  have heq : MultipartiteDust.charge (dual j t) X k =
      if X 0 then
        1 + ((k : ℝ) * (2 * (t : ℝ) + 1 - (k : ℝ)) -
          (t : ℝ) * ((t : ℝ) + 1)) / ((j : ℝ) * ((j : ℝ) + 1))
      else (k : ℝ) * (2 * (j : ℝ) + 1 - (k : ℝ)) /
        ((j : ℝ) * ((j : ℝ) + 1)) := by
    cases hX : X 0 <;>
      simp [MultipartiteDust.charge, MultipartiteDust.head, MultipartiteDust.pair,
        MultipartiteDust.linear, MultipartiteDust.incident, MultipartiteDust.penalty,
        dual, Selector.bit, hX] <;> ring
  rw [heq]
  split_ifs
  · have h := Repeat.discrete_quadratic_bound t k
    have hd : ((k : ℝ) * (2 * (t : ℝ) + 1 - (k : ℝ)) -
        (t : ℝ) * ((t : ℝ) + 1)) / ((j : ℝ) * ((j : ℝ) + 1)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hJ.le
    linarith
  · exact (div_le_one hJ).mpr (Repeat.discrete_quadratic_bound j k)
theorem dual_objective (j t : ℕ) (x S : ℝ) :
    MultipartiteDust.objective (fun _ : Fin 1 => x) S (dual j t) = cellValue j t x S := by
  simp [MultipartiteDust.objective, MultipartiteDust.head, MultipartiteDust.pair,
    MultipartiteDust.linear, MultipartiteDust.incident, MultipartiteDust.penalty, dual, cellValue]
  ring
theorem cellValue_le_value (j t : ℕ) (hj : 0 < j) (htj : t ≤ j) (x S : ℝ) :
    cellValue j t x S ≤ MultipartiteDust.value (fun _ : Fin 1 => x) S := by
  rw [← dual_objective]
  exact MultipartiteDust.objective_le_value _ _ _ (dual_feasible j t hj htj)
theorem value_le_count_law {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (b : Ω → Bool) (k : Ω → ℕ) (hw : ∀ ω, 0 ≤ w ω)
    (x S : ℝ) (hx : (∑ ω, w ω * Selector.bit (b ω)) = x)
    (hS : (∑ ω, w ω * (k ω : ℝ)) = S)
    (hcross : (∑ ω, w ω * Selector.bit (b ω) * (k ω : ℝ)) = x * S)
    (hfactor : (∑ ω, w ω * (k ω : ℝ) * ((k ω : ℝ) - 1)) = S ^ 2) :
    MultipartiteDust.value (fun _ : Fin 1 => x) S ≤ ∑ ω, w ω := by
  obtain ⟨C, hC, heq⟩ := MultipartiteDust.exists_value_eq (fun _ : Fin 1 => x) S
  have hcharge (ω : Ω) : w ω * MultipartiteDust.charge C (fun _ : Fin 1 => b ω) (k ω) =
      MultipartiteDust.head C 0 * (w ω * Selector.bit (b ω)) +
        MultipartiteDust.linear C * (w ω * (k ω : ℝ)) -
        MultipartiteDust.incident C 0 * (w ω * Selector.bit (b ω) * (k ω : ℝ)) -
        (MultipartiteDust.penalty C / 2) *
          (w ω * (k ω : ℝ) * ((k ω : ℝ) - 1)) := by
    simp [MultipartiteDust.charge]
    ring
  have hmoment : (∑ ω, w ω * MultipartiteDust.charge C (fun _ : Fin 1 => b ω) (k ω)) =
      MultipartiteDust.objective (fun _ : Fin 1 => x) S C := by
    rw [Finset.sum_congr rfl (fun ω _ => hcharge ω)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hx, hS, hcross, hfactor]
    simp [MultipartiteDust.objective]
    ring
  rw [heq, ← hmoment]
  exact Finset.sum_le_sum (fun ω _ => by
    simpa using mul_le_mul_of_nonneg_left (hC.2 (fun _ => b ω) (k ω)) (hw ω))
def headSelection : Fin 4 → Bool := ![true, true, false, false]
def dustCount (j t : ℕ) : Fin 4 → ℕ := ![t, t + 1, j, j + 1]
def weight (j t : ℕ) (x S : ℝ) : Fin 4 → ℝ :=
  ![x * ((t : ℝ) + 1 - S), x * (S - (t : ℝ)),
    (1 - x) * ((j : ℝ) * S - conditionalMoment x S t) / (j : ℝ),
    (1 - x) * (conditionalMoment x S t - ((j : ℝ) - 1) * S) / ((j : ℝ) + 1)]
theorem weight_nonneg (j t : ℕ) {x S : ℝ} (hx : 0 ≤ x) (hx1 : x < 1)
    (hj : 0 < j) (htlo : (t : ℝ) ≤ S) (hthi : S ≤ (t : ℝ) + 1)
    (hjlo : ((j : ℝ) - 1) * S ≤ conditionalMoment x S t)
    (hjhi : conditionalMoment x S t ≤ (j : ℝ) * S) :
    ∀ ω, 0 ≤ weight j t x S ω := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  intro ω
  fin_cases ω
  · change 0 ≤ x * ((t : ℝ) + 1 - S)
    exact mul_nonneg hx (by linarith)
  · change 0 ≤ x * (S - (t : ℝ))
    exact mul_nonneg hx (by linarith)
  · change 0 ≤ (1 - x) * ((j : ℝ) * S - conditionalMoment x S t) / (j : ℝ)
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hj0.le
  · change 0 ≤ (1 - x) * (conditionalMoment x S t - ((j : ℝ) - 1) * S) / ((j : ℝ) + 1)
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
theorem weight_moments (j t : ℕ) {x S : ℝ} (hx1 : x < 1) (hj : 0 < j) :
    (∑ ω, weight j t x S ω * Selector.bit (headSelection ω)) = x ∧
      (∑ ω, weight j t x S ω * (dustCount j t ω : ℝ)) = S ∧
      (∑ ω, weight j t x S ω * Selector.bit (headSelection ω) * (dustCount j t ω : ℝ)) = x * S ∧
      (∑ ω, weight j t x S ω * (dustCount j t ω : ℝ) * ((dustCount j t ω : ℝ) - 1)) = S ^ 2 := by
  have hj0 : (j : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hj)
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have hx' : 1 - x ≠ 0 := by linarith
  norm_num [Fin.sum_univ_succ, weight, headSelection, dustCount, Selector.bit,
    conditionalMoment, floorMoment]
  constructor
  · ring
  constructor
  · field_simp
    ring
  constructor
  · ring
  · field_simp
    ring
theorem weight_sum (j t : ℕ) {x S : ℝ} (hx1 : x < 1) (hj : 0 < j) :
    (∑ ω, weight j t x S ω) = cellValue j t x S := by
  have hj0 : (j : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hj)
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have hx' : 1 - x ≠ 0 := by linarith
  norm_num [Fin.sum_univ_succ, weight, conditionalMoment, floorMoment, cellValue]
  field_simp
  ring
theorem value_eq_cell (j t : ℕ) {x S : ℝ} (hx : 0 ≤ x) (hx1 : x < 1)
    (hj : 0 < j) (htj : t ≤ j) (htlo : (t : ℝ) ≤ S) (hthi : S ≤ (t : ℝ) + 1)
    (hjlo : ((j : ℝ) - 1) * S ≤ conditionalMoment x S t)
    (hjhi : conditionalMoment x S t ≤ (j : ℝ) * S) :
    MultipartiteDust.value (fun _ : Fin 1 => x) S = cellValue j t x S := by
  have hm := weight_moments j t (S := S) hx1 hj
  apply le_antisymm
  · have h := value_le_count_law (weight j t x S) headSelection (dustCount j t)
      (weight_nonneg j t hx hx1 hj htlo hthi hjlo hjhi) x S
      hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
    rwa [weight_sum j t hx1 hj] at h
  · exact cellValue_le_value j t hj htj x S
def selectedIndex (x S : ℝ) : ℕ :=
  ⌈conditionalMoment x S ⌊S⌋₊ / S⌉₊
theorem conditionalMoment_ge_sq (t : ℕ) {x S : ℝ} (hx : 0 ≤ x) (hx1 : x < 1)
    (hS : 0 ≤ S) (htlo : (t : ℝ) ≤ S) (hthi : S ≤ (t : ℝ) + 1) :
    S ^ 2 ≤ conditionalMoment x S t := by
  have hdiff : 0 ≤ S ^ 2 - floorMoment t S := by
    have hp := mul_nonneg (sub_nonneg.mpr htlo) (show 0 ≤ (t : ℝ) + 1 - S by linarith)
    unfold floorMoment
    nlinarith
  unfold conditionalMoment
  apply (le_div_iff₀ (by linarith : 0 < 1 - x)).mpr
  nlinarith [mul_nonneg hx hdiff]
theorem selectedIndex_spec {x S : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (hS : 0 < S) :
    0 < selectedIndex x S ∧ ⌊S⌋₊ ≤ selectedIndex x S ∧
      ((selectedIndex x S : ℝ) - 1) * S < conditionalMoment x S ⌊S⌋₊ ∧
      conditionalMoment x S ⌊S⌋₊ ≤ (selectedIndex x S : ℝ) * S := by
  have hR := conditionalMoment_ge_sq ⌊S⌋₊ hx hx1 hS.le
    (Nat.floor_le hS.le) (Nat.lt_floor_add_one S).le
  have hRpos : 0 < conditionalMoment x S ⌊S⌋₊ := (sq_pos_of_pos hS).trans_le hR
  have hratio : 0 < conditionalMoment x S ⌊S⌋₊ / S := div_pos hRpos hS
  have hjlo := Nat.ceil_lt_add_one hratio.le
  have hjhi := Nat.le_ceil (conditionalMoment x S ⌊S⌋₊ / S)
  have hSratio : S ≤ conditionalMoment x S ⌊S⌋₊ / S :=
    (le_div_iff₀ hS).mpr (by simpa only [pow_two] using hR)
  refine ⟨Nat.ceil_pos.mpr hratio, ?_, ?_, ?_⟩
  · have h := (Nat.floor_le hS.le).trans (hSratio.trans hjhi)
    exact_mod_cast h
  · apply (lt_div_iff₀ hS).mp
    change (⌈conditionalMoment x S ⌊S⌋₊ / S⌉₊ : ℝ) - 1 < _
    linarith
  · exact (div_le_iff₀ hS).mp hjhi
theorem value_eq_selected {x S : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (hS : 0 < S) :
    MultipartiteDust.value (fun _ : Fin 1 => x) S =
      cellValue (selectedIndex x S) ⌊S⌋₊ x S := by
  have hj := selectedIndex_spec hx hx1 hS
  exact value_eq_cell _ _ hx hx1 hj.1 hj.2.1 (Nat.floor_le hS.le)
    (Nat.lt_floor_add_one S).le hj.2.2.1.le hj.2.2.2
theorem weight_sum_le_one (j t : ℕ) {x S : ℝ} (hx : 0 ≤ x) (hx1 : x < 1)
    (hj : 0 < j) (htj : t ≤ j) (htlo : (t : ℝ) ≤ S) (hthi : S ≤ (t : ℝ) + 1)
    (hjlo : ((j : ℝ) - 1) * S ≤ conditionalMoment x S t)
    (hjhi : conditionalMoment x S t ≤ (j : ℝ) * S) :
    (∑ ω, weight j t x S ω) ≤ 1 := by
  rw [weight_sum j t hx1 hj, ← value_eq_cell j t hx hx1 hj htj htlo hthi hjlo hjhi]
  exact MultipartiteDust.value_le_one _ (fun _ => ⟨hx, hx1.le⟩) S
    (by linarith [show (0 : ℝ) ≤ t from Nat.cast_nonneg t])
theorem value_zero_dust {x : ℝ} (hx : 0 ≤ x) :
    MultipartiteDust.value (fun _ : Fin 1 => x) 0 = x := by
  apply le_antisymm
  · obtain ⟨C, hC, heq⟩ := MultipartiteDust.exists_value_eq (fun _ : Fin 1 => x) 0
    rw [heq]
    simp only [MultipartiteDust.objective, Fin.sum_univ_one, zero_mul,
      mul_zero, sub_zero, add_zero, zero_pow (by decide : 2 ≠ 0), zero_div,
      lt_self_iff_false, ↓reduceIte]
    exact mul_le_of_le_one_left hx (hC.1.2 _)
  · have h := cellValue_le_value 1 0 (by decide) (by decide) x 0
    simpa [cellValue] using h
theorem value_unit_head {S : ℝ} (hS : 0 ≤ S) :
    MultipartiteDust.value (fun _ : Fin 1 => (1 : ℝ)) S = 1 := by
  apply le_antisymm
  · exact MultipartiteDust.value_le_one _ (fun _ => ⟨by norm_num, le_rfl⟩) S hS
  · let C : MultipartiteDust.Coefficients 1 := fun c => match c with
      | .inl _ => 1
      | _ => 0
    have hbox (c : MultipartiteDust.Coordinate 1) : 0 ≤ C c ∧ C c ≤ 1 := by
      rcases c with i | (ij | (i | b)) <;> simp [C]
    have hC : C ∈ MultipartiteDust.feasible 1 := by
      refine ⟨⟨fun c => (hbox c).1, fun c => (hbox c).2⟩, ?_⟩
      intro X k
      have heq : MultipartiteDust.charge C X k = Selector.bit (X 0) := by
        simp only [MultipartiteDust.charge, Fin.sum_univ_one, MultipartiteDust.head,
          MultipartiteDust.pair, MultipartiteDust.linear, MultipartiteDust.incident,
          MultipartiteDust.penalty, C, one_mul, zero_mul, mul_zero, sub_zero, add_zero,
          zero_div]
      rw [heq]
      cases hX : X 0 <;>
        simp [Selector.bit]
    have h := MultipartiteDust.objective_le_value (fun _ : Fin 1 => (1 : ℝ)) S C hC
    simpa [MultipartiteDust.objective, MultipartiteDust.head, MultipartiteDust.pair,
      MultipartiteDust.linear, MultipartiteDust.incident, MultipartiteDust.penalty, C] using h
theorem cellValue_three_one (x S : ℝ) :
    cellValue 3 1 x S = (10 * x + (6 - 4 * x) * S - S ^ 2) / 12 := by
  norm_num [cellValue]
  ring
end Erdos1017.TwoHeadCountLaw
end
end
-- OneHeadLowDensityScalar
section
noncomputable section
namespace Erdos1017.MultipartiteProfiles
open scoped BigOperators
private def lowerCoefficients (r : ℝ) : MultipartiteDust.Coefficients 1
  | .inl _ => 1
  | .inr (.inl _) => 0
  | .inr (.inr (.inl _)) => 2 * r - r ^ 2
  | .inr (.inr (.inr false)) => 2 * r - r ^ 2
  | .inr (.inr (.inr true)) => 2 * r ^ 2
private theorem lowerCoefficients_tests (r : ℝ) :
    ∀ X n, MultipartiteDust.charge (lowerCoefficients r) X n ≤ 1 := by
  intro X n
  have hp : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
    rcases n with _ | n
    · norm_num
    · push_cast
      have hn := Nat.cast_nonneg (α := ℝ) n
      exact mul_nonneg (by linarith) (by linarith)
  simp only [MultipartiteDust.charge, MultipartiteDust.head, MultipartiteDust.pair,
    MultipartiteDust.incident, MultipartiteDust.linear, MultipartiteDust.penalty,
    lowerCoefficients, Fin.sum_univ_one]
  cases hX : X 0 <;> norm_num [Selector.bit, hX]
  · nlinarith [sq_nonneg (r * n - 1)]
  · nlinarith [mul_nonneg (sq_nonneg r) hp]
private theorem lowerCoefficients_objective (r x S : ℝ) :
    MultipartiteDust.objective (fun _ : Fin 1 => x) S (lowerCoefficients r) =
      x + (1 - x) * (2 * r - r ^ 2) * S - r ^ 2 * S ^ 2 := by
  simp [MultipartiteDust.objective, MultipartiteDust.head, MultipartiteDust.pair,
    MultipartiteDust.incident, MultipartiteDust.linear, MultipartiteDust.penalty,
    lowerCoefficients]
  ring
theorem oneHeadValue_lower_bound {x S : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (hS : 0 ≤ S) :
    x + (1 - x) ^ 2 * S / (1 - x + S) ≤ oneHeadValue (x + S) (x ^ 2) := by
  let r := (1 - x) / (1 - x + S)
  have hd : 0 < 1 - x + S := by linarith [hx.2]
  have h := MultipartiteDust.objective_le_value_of_tests (lowerCoefficients r)
    (lowerCoefficients_tests r) (by change 0 ≤ 2 * r ^ 2; positivity)
    (fun _ : Fin 1 => x) (fun _ => ⟨hx.1, hx.2.le⟩) S hS
  rw [lowerCoefficients_objective] at h
  have hobj : x + (1 - x) * (2 * r - r ^ 2) * S - r ^ 2 * S ^ 2 =
      x + (1 - x) ^ 2 * S / (1 - x + S) := by
    dsimp only [r]
    field_simp
    ring
  rw [hobj] at h
  rw [oneHeadValue_eq_finite, Real.sqrt_sq hx.1, add_sub_cancel_left]
  exact h
private def lowDensityCubic (x S : ℝ) : ℝ :=
  4 * x * (1 - x) + 4 * S * (1 - 2 * x + 2 * x ^ 2) - (3 + x) * S ^ 2 - S ^ 3
private theorem lowDensityCubic_nonneg {x S : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hS : 0 ≤ S) (hShi : S ≤ 2 * Real.sqrt (1 + x ^ 2) - 1 - x) :
    0 ≤ lowDensityCubic x S := by
  let q := Real.sqrt (1 + x ^ 2)
  let U := 2 * q - 1 - x
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq : q ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hq1 : 1 ≤ q := by nlinarith [sq_nonneg x]
  have hU : 0 < U := by dsimp only [U]; linarith [hx.2]
  have hSU : S ≤ U := hShi
  have hN0 : 0 ≤ lowDensityCubic x 0 := by
    dsimp only [lowDensityCubic]
    nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2.le)]
  have hNU : lowDensityCubic x U = 6 * (1 - x) ^ 2 * (q - 1) := by
    calc
      lowDensityCubic x U = 6 * (1 - x) ^ 2 * (q - 1) +
          8 * (x - q) * (q ^ 2 - 1 - x ^ 2) := by
            dsimp only [lowDensityCubic, U]
            ring
      _ = 6 * (1 - x) ^ 2 * (q - 1) := by rw [hq]; ring
  have hNU0 : 0 ≤ lowDensityCubic x U := by
    rw [hNU]
    have hgap : 0 ≤ q - 1 := sub_nonneg.mpr hq1
    positivity
  have hchord : U * lowDensityCubic x S =
      (U - S) * lowDensityCubic x 0 + S * lowDensityCubic x U +
        U * S * (U - S) * (3 + x + U + S) := by
    dsimp only [lowDensityCubic]
    ring
  have hnonneg : 0 ≤ U * lowDensityCubic x S := by
    rw [hchord]
    have hUS : 0 ≤ U - S := sub_nonneg.mpr hSU
    have hx0 : 0 ≤ x := hx.1
    positivity
  nlinarith
private theorem lower_bound_ge_third {x S : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hS : 0 ≤ S)
    (hdensity : ((x + S) + ((x + S) ^ 2 - x ^ 2) / 2) / (1 + (x + S)) ^ 2 ≤ 3 / 8) :
    ((x + S) + ((x + S) ^ 2 - x ^ 2) / 2) / 3 ≤
      x + (1 - x) ^ 2 * S / (1 - x + S) := by
  have hden : 0 < 1 - x + S := by linarith [hx.2]
  have htotal : 0 < 1 + (x + S) := by linarith [hx.1]
  have hd := (div_le_iff₀ (sq_pos_of_pos htotal)).mp hdensity
  have hq := Real.sq_sqrt (show 0 ≤ 1 + x ^ 2 by positivity)
  have hq0 := Real.sqrt_nonneg (1 + x ^ 2)
  have hShi : S ≤ 2 * Real.sqrt (1 + x ^ 2) - 1 - x := by nlinarith
  have hN := lowDensityCubic_nonneg hx hS hShi
  have hid : 2 * (1 - x + S) *
      (3 * (x + (1 - x) ^ 2 * S / (1 - x + S)) -
        ((x + S) + ((x + S) ^ 2 - x ^ 2) / 2)) = lowDensityCubic x S := by
    dsimp only [lowDensityCubic]
    field_simp
    ring
  nlinarith
private theorem oneHeadValue_ge_head {T x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hT : x ≤ T) :
    x ≤ oneHeadValue T (x ^ 2) := by
  have h := MultipartiteDust.objective_le_value_of_tests (lowerCoefficients 0)
    (lowerCoefficients_tests 0) (by norm_num [MultipartiteDust.penalty, lowerCoefficients])
    (fun _ : Fin 1 => x) (fun _ => hx) (T - x) (sub_nonneg.mpr hT)
  rw [lowerCoefficients_objective] at h
  norm_num only [zero_mul, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, add_zero] at h
  rw [oneHeadValue_eq_finite, Real.sqrt_sq hx.1]
  exact h
theorem oneHeadValue_ge_third_edge_mass {T x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hT : x ≤ T) (hdensity : (T + (T ^ 2 - x ^ 2) / 2) / (1 + T) ^ 2 ≤ 3 / 8) :
    (T + (T ^ 2 - x ^ 2) / 2) / 3 ≤ oneHeadValue T (x ^ 2) := by
  by_cases hx1 : x = 1
  · subst x
    have hden : 0 < 1 + T := by linarith
    have hd := (div_le_iff₀ (sq_pos_of_pos hden)).mp hdensity
    have hE : T + (T ^ 2 - 1 ^ 2) / 2 ≤ 3 := by nlinarith
    exact (by linarith : (T + (T ^ 2 - (1 : ℝ) ^ 2) / 2) / 3 ≤ 1).trans
      (oneHeadValue_ge_head (by norm_num) hT)
  · have hx' : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
    have hS : 0 ≤ T - x := sub_nonneg.mpr hT
    have hscalar := lower_bound_ge_third hx' hS (by simpa only [add_sub_cancel] using hdensity)
    have hactual := oneHeadValue_lower_bound hx' hS
    simpa only [add_sub_cancel] using hscalar.trans hactual
end Erdos1017.MultipartiteProfiles
end
end
