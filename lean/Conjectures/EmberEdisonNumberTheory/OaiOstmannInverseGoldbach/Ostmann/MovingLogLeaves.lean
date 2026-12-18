import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WeightedIntegerIntervals
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WholeShellGeometry
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RootCellPrimeComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MatchedPriorCorrelation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingSignedSpectator
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPeriodBound

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/IntegerIntervalVariation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped BigOperators

noncomputable def complexIntegerInterval (q a : ℕ) (u v G : ℝ) (w : ℝ → ℂ) : ℂ :=
  ∑ n ∈ Finset.Ioc ⌊Real.exp u⌋₊ ⌊Real.exp v⌋₊,
    w (Real.log n) * (integerResidueAtom q a G n : ℂ)

theorem complexIntegerInterval_add (q a : ℕ) (u v t G : ℝ) (w : ℝ → ℂ)
    (huv : u ≤ v) (hvt : v ≤ t) :
    complexIntegerInterval q a u v G w + complexIntegerInterval q a v t G w =
      complexIntegerInterval q a u t G w :=
  Finset.sum_Ioc_consecutive _ (Nat.floor_le_floor (Real.exp_le_exp.mpr huv))
    (Nat.floor_le_floor (Real.exp_le_exp.mpr hvt))

theorem integerLogCellMass_add (q a : ℕ) (u v t G : ℝ) (huv : u ≤ v) (hvt : v ≤ t) :
    integerLogCellMass q a u v G + integerLogCellMass q a v t G =
      integerLogCellMass q a u t G :=
  Finset.sum_Ioc_consecutive _ (Nat.floor_le_floor (Real.exp_le_exp.mpr huv))
    (Nat.floor_le_floor (Real.exp_le_exp.mpr hvt))

theorem integerResidueAtom_nonneg (q a : ℕ) (G : ℝ) (n : ℕ) :
    0 ≤ integerResidueAtom q a G n := by
  unfold integerResidueAtom
  split_ifs <;> positivity

theorem integerLogCellMass_nonneg (q a : ℕ) (u v G : ℝ) :
    0 ≤ integerLogCellMass q a u v G :=
  Finset.sum_nonneg (fun _ _ => integerResidueAtom_nonneg _ _ _ _)

theorem continuous_integerLogDensity (q : ℕ) (G : ℝ) : Continuous (integerLogDensity q G) :=
  (Real.continuous_exp.comp (continuous_id.sub continuous_const)).div_const q

theorem complexIntegerInterval_freeze (q a : ℕ) (u v G : ℝ)
    (w : ℝ → ℂ) (c : ℂ) (η : ℝ)
    (hw : ∀ y ∈ Set.Ioc u v, ‖w y - c‖ ≤ η) :
    ‖complexIntegerInterval q a u v G w - c * (integerLogCellMass q a u v G : ℂ)‖ ≤
      η * integerLogCellMass q a u v G := by
  have heq : complexIntegerInterval q a u v G w - c * (integerLogCellMass q a u v G : ℂ) =
      ∑ n ∈ Finset.Ioc ⌊Real.exp u⌋₊ ⌊Real.exp v⌋₊,
        (w (Real.log n) - c) * (integerResidueAtom q a G n : ℂ) := by
    unfold complexIntegerInterval integerLogCellMass
    rw [Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [heq]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ n ∈ Finset.Ioc ⌊Real.exp u⌋₊ ⌊Real.exp v⌋₊, η * integerResidueAtom q a G n := by
      apply Finset.sum_le_sum
      intro n hn
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (integerResidueAtom_nonneg q a G n)]
      exact mul_le_mul_of_nonneg_right (hw _ (log_mem_of_mem_exp_interval hn))
        (integerResidueAtom_nonneg q a G n)
    _ = _ := by rw [← Finset.mul_sum]; rfl

theorem integerLogCellMass_partition (q a : ℕ) (G : ℝ) (s : ℕ → ℝ)
    (hs : Monotone s) (N : ℕ) :
    (∑ j ∈ Finset.range N, integerLogCellMass q a (s j) (s (j + 1)) G) =
      integerLogCellMass q a (s 0) (s N) G := by
  induction N with
  | zero => simp [integerLogCellMass]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    exact integerLogCellMass_add q a _ _ _ G (hs (Nat.zero_le _)) (hs (Nat.le_succ _))

theorem complexIntegerInterval_partition (q a : ℕ) (G : ℝ) (s : ℕ → ℝ)
    (hs : Monotone s) (w : ℝ → ℂ) (N : ℕ) :
    (∑ j ∈ Finset.range N, complexIntegerInterval q a (s j) (s (j + 1)) G w) =
      complexIntegerInterval q a (s 0) (s N) G w := by
  induction N with
  | zero => simp [complexIntegerInterval]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    exact complexIntegerInterval_add q a _ _ _ G w (hs (Nat.zero_le _)) (hs (Nat.le_succ _))


theorem weighted_integer_interval_variation (q a : ℕ) (hq : 0 < q) (G : ℝ)
    (s : ℕ → ℝ) (hs : Monotone s) (N : ℕ) (w : ℕ → ℂ) :
    ‖∑ j ∈ Finset.range N, w j *
      ((integerLogCellMass q a (s j) (s (j + 1)) G -
        ∫ y in Set.Ioc (s j) (s (j + 1)), integerLogDensity q G y : ℝ) : ℂ)‖ ≤
      discreteVariation w N * (2 * Real.exp (-G)) := by
  apply weighted_sum_le_variation
  intro k _
  rw [← Complex.ofReal_sum, Finset.sum_sub_distrib, integerLogCellMass_partition q a G s hs k,
    integral_Ioc_partition s hs k _ (continuous_integerLogDensity q G).continuousOn,
    Complex.norm_real, Real.norm_eq_abs]
  exact integerLogCellMass_error q a hq _ _ G (hs (Nat.zero_le _))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ContinuousIntegerComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped BigOperators

theorem complex_integer_density_freeze (q : ℕ) (hq : 0 < q) (u v G : ℝ) (huv : u ≤ v)
    (w : ℝ → ℂ) (hwc : ContinuousOn w (Set.Icc u v)) (c : ℂ) (η : ℝ) (hη : 0 ≤ η)
    (hw : ∀ y ∈ Set.Ioc u v, ‖w y - c‖ ≤ η) :
    ‖(∫ y in Set.Ioc u v, w y * (integerLogDensity q G y : ℂ)) -
      c * (∫ y in Set.Ioc u v, integerLogDensity q G y : ℝ)‖ ≤
        η * Real.exp (v - G) * (v - u) := by
  have hc := (continuous_integerLogDensity q G).continuousOn (s := Set.Icc u v)
  have hiw : IntegrableOn (fun y => w y * (integerLogDensity q G y : ℂ)) (Set.Ioc u v) :=
    (hwc.mul (Complex.continuous_ofReal.comp_continuousOn hc)).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hic : IntegrableOn (fun y => c * (integerLogDensity q G y : ℂ)) (Set.Ioc u v) :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hc)).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have heq : (∫ y in Set.Ioc u v, w y * (integerLogDensity q G y : ℂ)) -
      c * (∫ y in Set.Ioc u v, integerLogDensity q G y : ℝ) =
      ∫ y in Set.Ioc u v, (w y - c) * (integerLogDensity q G y : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_const_mul, ← integral_sub hiw hic]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro y _
    ring
  rw [heq]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := u) (b := v) (C := η * Real.exp (v - G))
    (f := fun y => (w y - c) * (integerLogDensity q G y : ℂ))
    (fun y hy => by
      have hy' := (Set.uIoc_of_le huv) ▸ hy
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hw y hy') (integerLogDensity_abs_le q hq G hy'.2) (abs_nonneg _) hη)
  rwa [intervalIntegral.integral_of_le huv, abs_of_nonneg (sub_nonneg.mpr huv)] at hi


theorem integer_partition_variation (q a : ℕ) (hq : 0 < q) (G : ℝ)
    (s : ℕ → ℝ) (hs : Monotone s) (N : ℕ)
    (w : ℝ → ℂ) (hwc : ContinuousOn w (Set.Icc (s 0) (s N))) (η : ℝ) (hη : 0 ≤ η)
    (hw : ∀ j < N, ∀ y ∈ Set.Ioc (s j) (s (j + 1)), ‖w y - w (s j)‖ ≤ η) :
    ‖complexIntegerInterval q a (s 0) (s N) G w -
        ∫ y in Set.Ioc (s 0) (s N), w y * (integerLogDensity q G y : ℂ)‖ ≤
      discreteVariation (fun j => w (s j)) N * (2 * Real.exp (-G)) +
      η * (integerLogCellMass q a (s 0) (s N) G + Real.exp (s N - G) * (s N - s 0)) := by
  let A (j : ℕ) := complexIntegerInterval q a (s j) (s (j + 1)) G w
  let B (j : ℕ) := w (s j) * (integerLogCellMass q a (s j) (s (j + 1)) G : ℂ)
  let C (j : ℕ) := w (s j) * (∫ y in Set.Ioc (s j) (s (j + 1)), integerLogDensity q G y : ℝ)
  let D (j : ℕ) := ∫ y in Set.Ioc (s j) (s (j + 1)), w y * (integerLogDensity q G y : ℂ)
  have hA : ‖∑ j ∈ Finset.range N, (A j - B j)‖ ≤
      η * integerLogCellMass q a (s 0) (s N) G := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ j ∈ Finset.range N, η * integerLogCellMass q a (s j) (s (j + 1)) G := by
        apply Finset.sum_le_sum
        intro j hj
        exact complexIntegerInterval_freeze q a _ _ G w _ η (hw j (Finset.mem_range.mp hj))
      _ = _ := by rw [← Finset.mul_sum, integerLogCellMass_partition q a G s hs N]
  have hD : ‖∑ j ∈ Finset.range N, (C j - D j)‖ ≤
      η * Real.exp (s N - G) * (s N - s 0) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ j ∈ Finset.range N, η * Real.exp (s N - G) * (s (j + 1) - s j) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_sub_rev]
        apply (complex_integer_density_freeze q hq _ _ G (hs (Nat.le_succ _)) w
          (hwc.mono (by
            intro y hy
            exact ⟨(hs (Nat.zero_le _)).trans hy.1,
              hy.2.trans (hs (by have := Finset.mem_range.mp hj; omega))⟩))
          _ η hη (hw j (Finset.mem_range.mp hj))).trans
        apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (hs (Nat.le_succ _)))
        apply mul_le_mul_of_nonneg_left _ hη
        apply Real.exp_le_exp.mpr
        exact sub_le_sub_right (hs (by have := Finset.mem_range.mp hj; omega)) G
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_range_sub s]
  have hBC : ‖∑ j ∈ Finset.range N, (B j - C j)‖ ≤
      discreteVariation (fun j => w (s j)) N * (2 * Real.exp (-G)) := by
    simpa only [B, C, ← mul_sub, ← Complex.ofReal_sub] using
      weighted_integer_interval_variation q a hq G s hs N (fun j => w (s j))
  have hid : complexIntegerInterval q a (s 0) (s N) G w -
        (∫ y in Set.Ioc (s 0) (s N), w y * (integerLogDensity q G y : ℂ)) =
      (∑ j ∈ Finset.range N, (A j - B j)) +
        (∑ j ∈ Finset.range N, (B j - C j)) + (∑ j ∈ Finset.range N, (C j - D j)) := by
    have hcont : ContinuousOn (fun y => w y * (integerLogDensity q G y : ℂ))
        (Set.Icc (s 0) (s N)) :=
      hwc.mul (Complex.continuous_ofReal.comp_continuousOn (continuous_integerLogDensity q G).continuousOn)
    rw [← complexIntegerInterval_partition q a G s hs w N,
      ← integral_Ioc_partition s hs N (fun y => w y * (integerLogDensity q G y : ℂ)) hcont]
    simp only [Finset.sum_sub_distrib, A, D]
    ring
  rw [hid]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (by linarith [add_le_add (add_le_add hA hBC) hD])


theorem continuous_integer_comparison (q a : ℕ) (hq : 0 < q) (u v G : ℝ) (huv : u ≤ v)
    (w : ℝ → ℂ) (hwc : ContinuousOn w (Set.Icc u v)) (V : ℝ)
    (hV : ∀ (s : ℕ → ℝ), Monotone s → ∀ N, s 0 = u → s N = v →
      discreteVariation (fun j => w (s j)) N ≤ V) :
    ‖complexIntegerInterval q a u v G w -
        ∫ y in Set.Ioc u v, w y * (integerLogDensity q G y : ℂ)‖ ≤
      V * (2 * Real.exp (-G)) := by
  let M := integerLogCellMass q a u v G + Real.exp (v - G) * (v - u)
  have hM : 0 ≤ M := add_nonneg (integerLogCellMass_nonneg q a u v G)
    (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr huv))
  have hM1 : 0 < M + 1 := by linarith
  apply le_of_forall_pos_le_add
  intro ε hε
  let η := ε / (M + 1)
  have hη : 0 < η := div_pos hε hM1
  obtain ⟨s, N, _hN, hs, hs0, hsN, hosc⟩ := continuous_interval_mesh u v huv w hwc η hη
  have hc : ContinuousOn w (Set.Icc (s 0) (s N)) := by simpa only [hs0, hsN] using hwc
  have hb := integer_partition_variation q a hq G s hs N w hc η hη.le hosc
  rw [hs0, hsN] at hb
  apply hb.trans
  have hvar := mul_le_mul_of_nonneg_right (hV s hs N hs0 hsN) (by positivity : 0 ≤ 2 * Real.exp (-G))
  have hsmall : η * M ≤ ε := by
    have hid : η * (M + 1) = ε := by dsimp [η]; field_simp
    nlinarith
  exact add_le_add hvar hsmall

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/OpenCellIntegerComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped BigOperators Classical

theorem complexIntegerInterval_open_cell_bound (q a : ℕ) (u v G : ℝ)
    (W w : ℝ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ y ∈ Set.Ioc u v, ‖W y - w y‖ ≤ B)
    (heq : ∀ y ∈ Set.Ioo u v, W y = w y) :
    ‖complexIntegerInterval q a u v G W - complexIntegerInterval q a u v G w‖ ≤
      B * Real.exp (-G) := by
  let T := Finset.Ioc ⌊Real.exp u⌋₊ ⌊Real.exp v⌋₊
  let S : Finset ℕ := {⌊Real.exp v⌋₊}
  have hC : 0 ≤ B * Real.exp (-G) := mul_nonneg hB (Real.exp_pos _).le
  have hatom (n : ℕ) : ‖(integerResidueAtom q a G n : ℂ)‖ ≤ Real.exp (-G) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (integerResidueAtom_nonneg q a G n)]
    unfold integerResidueAtom
    split_ifs
    · exact le_rfl
    · exact (Real.exp_pos _).le
  have hpoint (n : ℕ) (hn : n ∈ T) :
      ‖(W (Real.log n) - w (Real.log n)) * (integerResidueAtom q a G n : ℂ)‖ ≤
        if n ∈ S then B * Real.exp (-G) else 0 := by
    by_cases hS : n ∈ S
    · rw [ite_eq_left hS, norm_mul]
      exact mul_le_mul (hbound _ (log_mem_of_mem_exp_interval hn)) (hatom n) (norm_nonneg _) hB
    · rw [ite_eq_right hS]
      have hlog := log_mem_of_mem_exp_interval hn
      have hn0 : (0 : ℝ) < n := by
        have : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hn).1
        exact_mod_cast this
      have hne : Real.log n ≠ v := by
        intro hv
        apply hS
        simp only [S, Finset.mem_singleton]
        rw [← hv, Real.exp_log hn0, Nat.floor_natCast]
      rw [heq _ ⟨hlog.1, lt_of_le_of_ne hlog.2 hne⟩, sub_self, zero_mul, norm_zero]
  have he : complexIntegerInterval q a u v G W - complexIntegerInterval q a u v G w =
      ∑ n ∈ T, (W (Real.log n) - w (Real.log n)) * (integerResidueAtom q a G n : ℂ) := by
    simp only [complexIntegerInterval, ← Finset.sum_sub_distrib, T, sub_mul]
  rw [he]
  calc
    _ ≤ ∑ n ∈ T, ‖(W (Real.log n) - w (Real.log n)) * (integerResidueAtom q a G n : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ n ∈ T, if n ∈ S then B * Real.exp (-G) else 0 := Finset.sum_le_sum hpoint
    _ = ((T.filter (· ∈ S)).card : ℝ) * (B * Real.exp (-G)) := by
      rw [← Finset.sum_filter]
      simp
    _ ≤ (S.card : ℝ) * (B * Real.exp (-G)) := by
      apply mul_le_mul_of_nonneg_right _ hC
      exact_mod_cast Finset.card_le_card (show T.filter (· ∈ S) ⊆ S from
        fun _ h => (Finset.mem_filter.mp h).2)
    _ = _ := by simp [S]

theorem open_cell_integer_comparison (q a : ℕ) (hq : 0 < q) (u v G : ℝ) (huv : u ≤ v)
    (W w : ℝ → ℂ) (hwc : ContinuousOn w (Set.Icc u v)) (V B : ℝ)
    (hV : ∀ s : ℕ → ℝ, Monotone s → ∀ N, s 0 = u → s N = v →
      discreteVariation (fun j => w (s j)) N ≤ V)
    (hB : 0 ≤ B) (hbound : ∀ y ∈ Set.Ioc u v, ‖W y - w y‖ ≤ B)
    (heq : ∀ y ∈ Set.Ioo u v, W y = w y) :
    ‖complexIntegerInterval q a u v G W -
      ∫ y in Set.Ioc u v, w y * (integerLogDensity q G y : ℂ)‖ ≤
        V * (2 * Real.exp (-G)) + B * Real.exp (-G) := by
  have h1 := complexIntegerInterval_open_cell_bound q a u v G W w B hB hbound heq
  have h2 := continuous_integer_comparison q a hq u v G huv w hwc V hV
  exact (norm_sub_le_norm_sub_add_norm_sub _ (complexIntegerInterval q a u v G w) _).trans
    (by linarith)

theorem piecewise_integer_comparison (q a : ℕ) (hq : 0 < q) (G : ℝ)
    (s : ℕ → ℝ) (hs : Monotone s) (N : ℕ)
    (W : ℝ → ℂ) (w : ℕ → ℝ → ℂ) (V B : ℕ → ℝ)
    (hwc : ∀ j < N, ContinuousOn (w j) (Set.Icc (s j) (s (j + 1))))
    (hV : ∀ j < N, ∀ r : ℕ → ℝ, Monotone r → ∀ M,
      r 0 = s j → r M = s (j + 1) → discreteVariation (fun k => w j (r k)) M ≤ V j)
    (hB : ∀ j < N, 0 ≤ B j)
    (hbound : ∀ j < N, ∀ y ∈ Set.Ioc (s j) (s (j + 1)), ‖W y - w j y‖ ≤ B j)
    (heq : ∀ j < N, ∀ y ∈ Set.Ioo (s j) (s (j + 1)), W y = w j y) :
    ‖complexIntegerInterval q a (s 0) (s N) G W -
      ∑ j ∈ Finset.range N, ∫ y in Set.Ioc (s j) (s (j + 1)),
        w j y * (integerLogDensity q G y : ℂ)‖ ≤
      ∑ j ∈ Finset.range N, (V j * (2 * Real.exp (-G)) + B j * Real.exp (-G)) := by
  rw [← complexIntegerInterval_partition q a G s hs W N, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  have hjN : j < N := Finset.mem_range.mp hj
  exact open_cell_integer_comparison q a hq _ _ G (hs (Nat.le_succ _))
    W (w j) (hwc j hjN) (V j) (B j) (hV j hjN) (hB j hjN) (hbound j hjN) (heq j hjN)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/RootCellIntegerComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical
open MeasureTheory

theorem root_cell_integer_comparison {q a : ℕ} (hq : 0 < q)
    (u v G : ℝ) (huv : u ≤ v) {k : ℕ} (F : Fin k → ClippedPolynomialFactor)
    (S : Finset ℝ) (hroots : ∀ i r, r ∈ (F i).polynomial.derivative.roots → r ∈ S)
    (c : (S → Ordering) → ℂ) (C : ℝ) (hC : 0 ≤ C) (hc : ∀ code, ‖c code‖ ≤ C) :
    ∃ (s : ℕ → ℝ) (N : ℕ) (d : ℕ → ℂ),
      Monotone s ∧ s 0 = u ∧ s N = v ∧ N ≤ S.card + 1 ∧ (∀ j, ‖d j‖ ≤ C) ∧
      ‖complexIntegerInterval q a u v G
          (fun y => c (rootCellCode S (Real.exp y)) * smoothPolynomialWeight F (Real.exp y)) -
        ∑ j ∈ Finset.range N, ∫ y in Set.Ioc (s j) (s (j + 1)),
          d j * smoothPolynomialWeight F (Real.exp y) * (integerLogDensity q G y : ℂ)‖ ≤
        4 * ((S.card + 1 : ℕ) : ℝ) * C * smoothPolynomialBudget F * Real.exp (-G) := by
  obtain ⟨s, N, hs, hs0, hsN, hN, hfree⟩ := finite_log_root_mesh S u v huv
  let d := fun j => c (rootCellCode S (Real.exp ((s j + s (j + 1)) / 2)))
  have hd (j : ℕ) : ‖d j‖ ≤ C := hc _
  refine ⟨s, N, d, hs, hs0, hsN, hN, hd, ?_⟩
  have herr : ‖complexIntegerInterval q a (s 0) (s N) G
        (fun y => c (rootCellCode S (Real.exp y)) * smoothPolynomialWeight F (Real.exp y)) -
      ∑ j ∈ Finset.range N, ∫ y in Set.Ioc (s j) (s (j + 1)),
        d j * smoothPolynomialWeight F (Real.exp y) * (integerLogDensity q G y : ℂ)‖ ≤
      ∑ j ∈ Finset.range N,
        (‖d j‖ * smoothPolynomialBudget F * (2 * Real.exp (-G)) +
          (2 * C * smoothPolynomialBudget F) * Real.exp (-G)) := by
    apply piecewise_integer_comparison q a hq G s hs N
      _ (fun j y => d j * smoothPolynomialWeight F (Real.exp y))
      (fun j => ‖d j‖ * smoothPolynomialBudget F) (fun _ => 2 * C * smoothPolynomialBudget F)
    · intro j hj
      exact continuousOn_const.mul
        (((continuous_smoothPolynomialWeight F).comp Real.continuous_exp).continuousOn)
    · intro j hj r hr M hr0 hrM
      rw [discreteVariation_const_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply smoothPolynomialWeight_variation_no_roots F (fun k => Real.exp (r k))
        (Real.exp_monotone.comp hr) M
      intro i x hx hxin
      apply hfree j hj x (hroots i x hx)
      refine ⟨?_, ?_⟩
      · simpa only [hr0] using hxin.1
      · have hlast : Real.exp (r (M - 1)) ≤ Real.exp (s (j + 1)) := by
          rw [← hrM]
          exact Real.exp_le_exp.mpr (hr (Nat.sub_le M 1))
        exact hxin.2.trans_le hlast
    · intro j hj
      exact mul_nonneg (mul_nonneg (by positivity) hC) (smoothPolynomialBudget_nonneg F)
    · intro j hj y hy
      calc
        _ ≤ ‖c (rootCellCode S (Real.exp y)) * smoothPolynomialWeight F (Real.exp y)‖ +
            ‖d j * smoothPolynomialWeight F (Real.exp y)‖ := norm_sub_le _ _
        _ ≤ C * smoothPolynomialBudget F + C * smoothPolynomialBudget F := by
          simp only [norm_mul]
          exact add_le_add
            (mul_le_mul (hc _) (smoothPolynomialWeight_norm F _) (norm_nonneg _) hC)
            (mul_le_mul (hd _) (smoothPolynomialWeight_norm F _) (norm_nonneg _) hC)
        _ = _ := by ring
    · intro j hj y hy
      congr 2
      apply rootCellCode_eq_of_root_free S (Real.exp (s j)) (Real.exp (s (j + 1)))
        (Real.exp y) (Real.exp ((s j + s (j + 1)) / 2)) (hfree j hj)
      · exact ⟨Real.exp_lt_exp.mpr hy.1, Real.exp_lt_exp.mpr hy.2⟩
      · constructor <;> apply Real.exp_lt_exp.mpr <;> linarith [hy.1, hy.2]
  rw [hs0, hsN] at herr
  apply herr.trans
  calc
    _ ≤ ∑ _j ∈ Finset.range N, 4 * C * smoothPolynomialBudget F * Real.exp (-G) := by
      apply Finset.sum_le_sum
      intro j hj
      have hb := mul_le_mul_of_nonneg_right (hd j) (smoothPolynomialBudget_nonneg F)
      have he := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 2 * Real.exp (-G))
      nlinarith
    _ = (N : ℝ) * (4 * C * smoothPolynomialBudget F * Real.exp (-G)) := by simp
    _ ≤ ((S.card + 1 : ℕ) : ℝ) * (4 * C * smoothPolynomialBudget F * Real.exp (-G)) := by
      apply mul_le_mul_of_nonneg_right (by exact_mod_cast hN)
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hC)
        (smoothPolynomialBudget_nonneg F)) (Real.exp_pos _).le
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/CommonRootMesh.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical
open MeasureTheory

noncomputable def rootMeshWeight {k : ℕ} (F : Fin k → ClippedPolynomialFactor)
    (w : ℝ → ℂ) (s : ℕ → ℝ) (j : ℕ) (y : ℝ) : ℂ :=
  w (Real.exp ((s j + s (j + 1)) / 2)) * smoothPolynomialWeight F (Real.exp y)

theorem rootMeshWeight_continuous {k : ℕ} (F : Fin k → ClippedPolynomialFactor)
    (w : ℝ → ℂ) (s : ℕ → ℝ) (j : ℕ) : Continuous (rootMeshWeight F w s j) :=
  continuous_const.mul ((continuous_smoothPolynomialWeight F).comp Real.continuous_exp)

theorem rootMeshWeight_variation {k : ℕ} (F : Fin k → ClippedPolynomialFactor)
    (w : ℝ → ℂ) (S : Finset ℝ)
    (hroots : ∀ i r, r ∈ (F i).polynomial.derivative.roots → r ∈ S)
    (s : ℕ → ℝ) (N : ℕ)
    (hfree : ∀ j < N, ∀ r ∈ S, r ∉ Set.Ioo (Real.exp (s j)) (Real.exp (s (j + 1))))
    (j : ℕ) (hj : j < N) (r : ℕ → ℝ) (hr : Monotone r) (M : ℕ)
    (hr0 : r 0 = s j) (hrM : r M = s (j + 1)) :
    discreteVariation (fun l => rootMeshWeight F w s j (r l)) M ≤
      ‖w (Real.exp ((s j + s (j + 1)) / 2))‖ * smoothPolynomialBudget F := by
  unfold rootMeshWeight
  rw [discreteVariation_const_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply smoothPolynomialWeight_variation_no_roots F (fun l => Real.exp (r l))
    (Real.exp_monotone.comp hr) M
  intro i x hx hxin
  apply hfree j hj x (hroots i x hx)
  refine ⟨?_, ?_⟩
  · simpa only [hr0] using hxin.1
  · have hlast : Real.exp (r (M - 1)) ≤ Real.exp (s (j + 1)) := by
      rw [← hrM]
      exact Real.exp_le_exp.mpr (hr (Nat.sub_le M 1))
    exact hxin.2.trans_le hlast

theorem rootMeshWeight_bound {k : ℕ} (F : Fin k → ClippedPolynomialFactor)
    (w : ℝ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ x, ‖w x‖ ≤ C)
    (s : ℕ → ℝ) (j : ℕ) (y : ℝ) :
    ‖w (Real.exp y) * smoothPolynomialWeight F (Real.exp y) - rootMeshWeight F w s j y‖ ≤
      2 * C * smoothPolynomialBudget F := by
  calc
    _ ≤ ‖w (Real.exp y) * smoothPolynomialWeight F (Real.exp y)‖ +
        ‖rootMeshWeight F w s j y‖ := norm_sub_le _ _
    _ ≤ C * smoothPolynomialBudget F + C * smoothPolynomialBudget F := by
      simp only [rootMeshWeight, norm_mul]
      exact add_le_add
        (mul_le_mul (hw _) (smoothPolynomialWeight_norm F _) (norm_nonneg _) hC)
        (mul_le_mul (hw _) (smoothPolynomialWeight_norm F _) (norm_nonneg _) hC)
    _ = _ := by ring

theorem rootMeshWeight_eq {k : ℕ} (F : Fin k → ClippedPolynomialFactor)
    (w : ℝ → ℂ) (S : Finset ℝ)
    (hconst : ∀ x y, rootCellCode S x = rootCellCode S y → w x = w y)
    (s : ℕ → ℝ) (N : ℕ)
    (hfree : ∀ j < N, ∀ r ∈ S, r ∉ Set.Ioo (Real.exp (s j)) (Real.exp (s (j + 1))))
    (j : ℕ) (hj : j < N) (y : ℝ) (hy : y ∈ Set.Ioo (s j) (s (j + 1))) :
    w (Real.exp y) * smoothPolynomialWeight F (Real.exp y) = rootMeshWeight F w s j y := by
  unfold rootMeshWeight
  congr 1
  apply hconst
  apply rootCellCode_eq_of_root_free S (Real.exp (s j)) (Real.exp (s (j + 1)))
    (Real.exp y) (Real.exp ((s j + s (j + 1)) / 2)) (hfree j hj)
  · exact ⟨Real.exp_lt_exp.mpr hy.1, Real.exp_lt_exp.mpr hy.2⟩
  · constructor <;> apply Real.exp_lt_exp.mpr <;> linarith [hy.1, hy.2]

theorem PublishedProgressionInput.common_root_mesh_prime_comparison (P : PublishedProgressionInput)
    (S : Finset ℝ) (s : ℕ → ℝ) (hs : Monotone s) (N : ℕ)
    (hfree : ∀ j < N, ∀ r ∈ S, r ∉ Set.Ioo (Real.exp (s j)) (Real.exp (s (j + 1))))
    {Q q a : ℕ} (hQ : 2 ≤ Q) (hq : 1 ≤ q) (hqQ : q ≤ Q) (ha : a.Coprime q)
    (hu : 1 ≤ s 0) (hshort : s N ≤ s 0 + 1)
    {k : ℕ} (F : Fin k → ClippedPolynomialFactor)
    (hroots : ∀ i r, r ∈ (F i).polynomial.derivative.roots → r ∈ S)
    (w : ℝ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ x, ‖w x‖ ≤ C)
    (hconst : ∀ x y, rootCellCode S x = rootCellCode S y → w x = w y) :
    ‖complexPrimeInterval q a (s 0) (s N)
        (fun y => w (Real.exp y) * smoothPolynomialWeight F (Real.exp y)) -
      ∑ j ∈ Finset.range N, ∫ y in Set.Ioc (s j) (s (j + 1)),
        rootMeshWeight F w s j y * (selectedPrimeLogDensity P Q q a y : ℂ)‖ ≤
      ∑ j ∈ Finset.range N,
        (‖w (Real.exp ((s j + s (j + 1)) / 2))‖ * smoothPolynomialBudget F *
          (18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt (s j)) +
            Real.exp (-P.kappa * s j / Real.log (4 * (Q : ℝ)))) +
          2 * C * smoothPolynomialBudget F * Real.exp (-(s j))) := by
  apply P.piecewise_prime_comparison hQ hq hqQ ha s hs N hu hshort
    _ (rootMeshWeight F w s) _ _
  · exact fun j _ => (rootMeshWeight_continuous F w s j).continuousOn
  · exact fun j hj r hr M hr0 hrM => rootMeshWeight_variation F w S hroots s N hfree j hj r hr M hr0 hrM
  · exact fun _ _ => mul_nonneg (mul_nonneg (by positivity) hC) (smoothPolynomialBudget_nonneg F)
  · exact fun j _ y _ => rootMeshWeight_bound F w C hC hw s j y
  · exact fun j hj y hy => rootMeshWeight_eq F w S hconst s N hfree j hj y hy

theorem common_root_mesh_integer_comparison
    (S : Finset ℝ) (s : ℕ → ℝ) (hs : Monotone s) (N : ℕ)
    (hfree : ∀ j < N, ∀ r ∈ S, r ∉ Set.Ioo (Real.exp (s j)) (Real.exp (s (j + 1))))
    (q a : ℕ) (hq : 0 < q) (G : ℝ)
    {k : ℕ} (F : Fin k → ClippedPolynomialFactor)
    (hroots : ∀ i r, r ∈ (F i).polynomial.derivative.roots → r ∈ S)
    (w : ℝ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ x, ‖w x‖ ≤ C)
    (hconst : ∀ x y, rootCellCode S x = rootCellCode S y → w x = w y) :
    ‖complexIntegerInterval q a (s 0) (s N) G
        (fun y => w (Real.exp y) * smoothPolynomialWeight F (Real.exp y)) -
      ∑ j ∈ Finset.range N, ∫ y in Set.Ioc (s j) (s (j + 1)),
        rootMeshWeight F w s j y * (integerLogDensity q G y : ℂ)‖ ≤
      ∑ j ∈ Finset.range N,
        (‖w (Real.exp ((s j + s (j + 1)) / 2))‖ * smoothPolynomialBudget F *
          (2 * Real.exp (-G)) + 2 * C * smoothPolynomialBudget F * Real.exp (-G)) := by
  apply piecewise_integer_comparison q a hq G s hs N
    _ (rootMeshWeight F w s) _ _
  · exact fun j _ => (rootMeshWeight_continuous F w s j).continuousOn
  · exact fun j hj r hr M hr0 hrM => rootMeshWeight_variation F w S hroots s N hfree j hj r hr M hr0 hrM
  · exact fun _ _ => mul_nonneg (mul_nonneg (by positivity) hC) (smoothPolynomialBudget_nonneg F)
  · exact fun j _ y _ => rootMeshWeight_bound F w C hC hw s j y
  · exact fun j hj y hy => rootMeshWeight_eq F w S hconst s N hfree j hj y hy

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/RootMeshIntegral.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical
open MeasureTheory

theorem rootMeshWeight_integral {k : ℕ} (F : Fin k → ClippedPolynomialFactor)
    (w : ℝ → ℂ) (S : Finset ℝ)
    (hconst : ∀ x y, rootCellCode S x = rootCellCode S y → w x = w y)
    (s : ℕ → ℝ) (hs : Monotone s) (N : ℕ)
    (hfree : ∀ j < N, ∀ r ∈ S, r ∉ Set.Ioo (Real.exp (s j)) (Real.exp (s (j + 1))))
    (ρ : ℝ → ℂ) (hρ : ContinuousOn ρ (Set.Icc (s 0) (s N))) :
    IntervalIntegrable (fun y => w (Real.exp y) * smoothPolynomialWeight F (Real.exp y) * ρ y)
      volume (s 0) (s N) ∧
    (∑ j ∈ Finset.range N, ∫ y in Set.Ioc (s j) (s (j + 1)),
      rootMeshWeight F w s j y * ρ y) =
      ∫ y in Set.Ioc (s 0) (s N),
        w (Real.exp y) * smoothPolynomialWeight F (Real.exp y) * ρ y := by
  let f := fun y => w (Real.exp y) * smoothPolynomialWeight F (Real.exp y) * ρ y
  have heq (j : ℕ) (hj : j < N) (y : ℝ) (hy : y ∈ Set.Ioo (s j) (s (j + 1))) :
      rootMeshWeight F w s j y * ρ y = f y := by
    rw [← rootMeshWeight_eq F w S hconst s N hfree j hj y hy]
  have hc (j : ℕ) (hj : j < N) :
      IntervalIntegrable (fun y => rootMeshWeight F w s j y * ρ y) volume (s j) (s (j + 1)) := by
    apply ((rootMeshWeight_continuous F w s j).continuousOn.mul (hρ.mono ?_)).intervalIntegrable_of_Icc
      (hs (Nat.le_succ _))
    intro y hy
    exact ⟨(hs (Nat.zero_le _)).trans hy.1, hy.2.trans (hs (by omega))⟩
  have hf (j : ℕ) (hj : j < N) : IntervalIntegrable f volume (s j) (s (j + 1)) := by
    apply (hc j hj).congr_uIoo
    rw [Set.uIoo_of_le (hs (Nat.le_succ _))]
    exact heq j hj
  refine ⟨IntervalIntegrable.trans_iterate hf, ?_⟩
  have heqI (j : ℕ) (hj : j < N) :
      (∫ y in Set.Ioc (s j) (s (j + 1)), rootMeshWeight F w s j y * ρ y) =
        ∫ y in (s j)..(s (j + 1)), f y := by
    rw [← intervalIntegral.integral_of_le (hs (Nat.le_succ _))]
    exact intervalIntegral.integral_congr_Ioo_of_le (hs (Nat.le_succ _)) (heq j hj)
  calc
    _ = ∑ j ∈ Finset.range N, ∫ y in (s j)..(s (j + 1)), f y := by
      apply Finset.sum_congr rfl
      intro j hj
      exact heqI j (Finset.mem_range.mp hj)
    _ = ∫ y in (s 0)..(s N), f y := intervalIntegral.sum_integral_adjacent_intervals hf
    _ = _ := intervalIntegral.integral_of_le (hs (Nat.zero_le _))


theorem PublishedProgressionInput.common_root_prime_integral (P : PublishedProgressionInput)
    (S : Finset ℝ) (s : ℕ → ℝ) (hs : Monotone s) (N : ℕ)
    (hfree : ∀ j < N, ∀ r ∈ S, r ∉ Set.Ioo (Real.exp (s j)) (Real.exp (s (j + 1))))
    {Q q a : ℕ} (hQ : 2 ≤ Q) (hq : 1 ≤ q) (hqQ : q ≤ Q) (ha : a.Coprime q)
    (hu : 1 ≤ s 0) (hshort : s N ≤ s 0 + 1)
    {k : ℕ} (F : Fin k → ClippedPolynomialFactor)
    (hroots : ∀ i r, r ∈ (F i).polynomial.derivative.roots → r ∈ S)
    (w : ℝ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ x, ‖w x‖ ≤ C)
    (hconst : ∀ x y, rootCellCode S x = rootCellCode S y → w x = w y) :
    ‖complexPrimeInterval q a (s 0) (s N)
        (fun y => w (Real.exp y) * smoothPolynomialWeight F (Real.exp y)) -
      ∫ y in Set.Ioc (s 0) (s N), w (Real.exp y) * smoothPolynomialWeight F (Real.exp y) *
        (selectedPrimeLogDensity P Q q a y : ℂ)‖ ≤
      ∑ j ∈ Finset.range N,
        (‖w (Real.exp ((s j + s (j + 1)) / 2))‖ * smoothPolynomialBudget F *
          (18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt (s j)) +
            Real.exp (-P.kappa * s j / Real.log (4 * (Q : ℝ)))) +
          2 * C * smoothPolynomialBudget F * Real.exp (-(s j))) := by
  have h := P.common_root_mesh_prime_comparison S s hs N hfree hQ hq hqQ ha hu hshort F hroots
    w C hC hw hconst
  have hρ : ContinuousOn (fun y => (selectedPrimeLogDensity P Q q a y : ℂ)) (Set.Icc (s 0) (s N)) :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_primeLogDensity _ _ _ (by linarith))
  rwa [(rootMeshWeight_integral F w S hconst s hs N hfree _ hρ).2] at h

theorem common_root_integer_integral
    (S : Finset ℝ) (s : ℕ → ℝ) (hs : Monotone s) (N : ℕ)
    (hfree : ∀ j < N, ∀ r ∈ S, r ∉ Set.Ioo (Real.exp (s j)) (Real.exp (s (j + 1))))
    (q a : ℕ) (hq : 0 < q) (G : ℝ) {k : ℕ} (F : Fin k → ClippedPolynomialFactor)
    (hroots : ∀ i r, r ∈ (F i).polynomial.derivative.roots → r ∈ S)
    (w : ℝ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ x, ‖w x‖ ≤ C)
    (hconst : ∀ x y, rootCellCode S x = rootCellCode S y → w x = w y) :
    ‖complexIntegerInterval q a (s 0) (s N) G
        (fun y => w (Real.exp y) * smoothPolynomialWeight F (Real.exp y)) -
      ∫ y in Set.Ioc (s 0) (s N), w (Real.exp y) * smoothPolynomialWeight F (Real.exp y) *
        (integerLogDensity q G y : ℂ)‖ ≤
      ∑ j ∈ Finset.range N,
        (‖w (Real.exp ((s j + s (j + 1)) / 2))‖ * smoothPolynomialBudget F *
          (2 * Real.exp (-G)) + 2 * C * smoothPolynomialBudget F * Real.exp (-G)) := by
  have h := common_root_mesh_integer_comparison S s hs N hfree q a hq G F hroots w C hC hw hconst
  have hρ : ContinuousOn (fun y => (integerLogDensity q G y : ℂ)) (Set.Icc (s 0) (s N)) :=
    (Complex.continuous_ofReal.comp (continuous_integerLogDensity q G)).continuousOn
  rwa [(rootMeshWeight_integral F w S hconst s hs N hfree _ hρ).2] at h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/RootIntegralRates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter MeasureTheory
open scoped BigOperators

theorem PublishedProgressionInput.root_integral_prime_rate (P : PublishedProgressionInput)
    (C : ℝ) (d K : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ Q q a : ℕ, 2 ≤ Q → 1 ≤ q → q ≤ Q → a.Coprime q →
      Real.log (4 * (Q : ℝ)) ≤ 2 * Real.exp ((12 / 1000 : ℝ) * L) →
      ∀ u v : ℝ, Real.exp ((49 / 1000 : ℝ) * L) ≤ u → u ≤ v → v ≤ u + 1 →
      ∀ (k : ℕ) (F : Fin k → ClippedPolynomialFactor) (S : Finset ℝ), S.card + 1 ≤ K →
      (∀ i r, r ∈ (F i).polynomial.derivative.roots → r ∈ S) →
      ∀ (w : ℝ → ℂ) (B : ℝ), 0 ≤ B → (∀ x, ‖w x‖ ≤ B) →
      (∀ x y, rootCellCode S x = rootCellCode S y → w x = w y) →
      2 * B * smoothPolynomialBudget F ≤
        Real.exp (C * L ^ d + C * L * Real.exp ((12 / 1000 : ℝ) * L)) →
      ‖complexPrimeInterval q a u v (fun y => w (Real.exp y) * smoothPolynomialWeight F (Real.exp y)) -
        ∫ y in Set.Ioc u v, w (Real.exp y) * smoothPolynomialWeight F (Real.exp y) *
          (selectedPrimeLogDensity P Q q a y : ℂ)‖ ≤
        Real.exp (-Real.exp ((125 / 10000 : ℝ) * L)) := by
  filter_upwards [P.root_cell_error_rate C d K, eventually_ge_atTop (0 : ℝ)] with L hL hL0
  intro Q q a hQ hq hqQ ha hlog u v hu huv hshort k F S hSK hroots w B hB hw hconst hbudget
  obtain ⟨s, N, hs, hs0, hsN, hN, hfree⟩ := finite_log_root_mesh S u v huv
  have hu1 : 1 ≤ s 0 := by rw [hs0]; exact (Real.one_le_exp (by positivity)).trans hu
  have h := P.common_root_prime_integral S s hs N hfree hQ hq hqQ ha hu1
    (by simpa only [hs0, hsN] using hshort) F hroots w B hB hw hconst
  rw [hs0, hsN] at h
  apply h.trans
  apply hL Q hQ hlog N (hN.trans hSK) s
    (fun j => ‖w (Real.exp ((s j + s (j + 1)) / 2))‖ * smoothPolynomialBudget F)
    (fun _ => 2 * B * smoothPolynomialBudget F)
  · intro j _
    exact hu.trans (by rw [← hs0]; exact hs (Nat.zero_le _))
  · intro j _
    have hbF := mul_le_mul_of_nonneg_right (hw (Real.exp ((s j + s (j + 1)) / 2)))
      (smoothPolynomialBudget_nonneg F)
    have hBF : 0 ≤ B * smoothPolynomialBudget F := mul_nonneg hB (smoothPolynomialBudget_nonneg F)
    nlinarith
  · intro j _
    exact hbudget

theorem root_integral_integer_bound (q a : ℕ) (hq : 0 < q) (u v G : ℝ) (huv : u ≤ v)
    {k : ℕ} (F : Fin k → ClippedPolynomialFactor) (S : Finset ℝ)
    (hroots : ∀ i r, r ∈ (F i).polynomial.derivative.roots → r ∈ S)
    (w : ℝ → ℂ) (B : ℝ) (hB : 0 ≤ B) (hw : ∀ x, ‖w x‖ ≤ B)
    (hconst : ∀ x y, rootCellCode S x = rootCellCode S y → w x = w y) :
    ‖complexIntegerInterval q a u v G (fun y => w (Real.exp y) * smoothPolynomialWeight F (Real.exp y)) -
      ∫ y in Set.Ioc u v, w (Real.exp y) * smoothPolynomialWeight F (Real.exp y) *
        (integerLogDensity q G y : ℂ)‖ ≤
      4 * ((S.card + 1 : ℕ) : ℝ) * B * smoothPolynomialBudget F * Real.exp (-G) := by
  obtain ⟨s, N, hs, hs0, hsN, hN, hfree⟩ := finite_log_root_mesh S u v huv
  have h := common_root_integer_integral S s hs N hfree q a hq G F hroots w B hB hw hconst
  rw [hs0, hsN] at h
  apply h.trans
  calc
    _ ≤ ∑ _j ∈ Finset.range N, 4 * B * smoothPolynomialBudget F * Real.exp (-G) := by
      apply Finset.sum_le_sum
      intro j _
      have hbF := mul_le_mul_of_nonneg_right (hw (Real.exp ((s j + s (j + 1)) / 2)))
        (smoothPolynomialBudget_nonneg F)
      have he := mul_le_mul_of_nonneg_right hbF (by positivity : 0 ≤ 2 * Real.exp (-G))
      nlinarith
    _ = (N : ℝ) * (4 * B * smoothPolynomialBudget F * Real.exp (-G)) := by simp
    _ ≤ ((S.card + 1 : ℕ) : ℝ) * (4 * B * smoothPolynomialBudget F * Real.exp (-G)) := by
      apply mul_le_mul_of_nonneg_right (by exact_mod_cast hN)
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hB)
        (smoothPolynomialBudget_nonneg F)) (Real.exp_pos _).le
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSupportedCells.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators
open MeasureTheory

noncomputable def movingSupportedCellValue {σ : Type*} (value : σ → ℕ)
    (childBound pivotBound : ℕ → ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (XR a M : ℕ) (S : Finset ℝ) (w : ℕ → ℂ) (code : S → Ordering) : ℂ :=
  if h : ∃ XL : ℕ, (XL : ℤ) ≡ (a : ℤ) [ZMOD M] ∧
      rootCellCode S (XL : ℝ) = code ∧ T.ArithmeticSupport value childBound pivotBound XL XR
  then w (Classical.choose h) else 0

theorem movingSupportedCellValue_norm {σ : Type*} (value : σ → ℕ)
    (childBound pivotBound : ℕ → ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (XR a M : ℕ) (S : Finset ℝ) (w : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hw : ∀ XL, T.ArithmeticSupport value childBound pivotBound XL XR → ‖w XL‖ ≤ B)
    (code : S → Ordering) :
    ‖movingSupportedCellValue value childBound pivotBound T XR a M S w code‖ ≤ B := by
  unfold movingSupportedCellValue
  split_ifs with h
  · exact hw _ (Classical.choose_spec h).2.2
  · simpa only [norm_zero] using hB


theorem movingSupportedCellValue_eq {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (XR a M : ℕ)
    (S : Finset ℝ) (hM : movingTopPeriod value hvalue childBound pivotBound T hf ∣ M)
    (hS : movingTopRootCuts value hvalue childBound pivotBound T hf XR ⊆ S)
    (w : ℕ → ℂ)
    (hw : ∀ XL YL, T.ArithmeticSupport value childBound pivotBound XL XR →
      T.ArithmeticSupport value childBound pivotBound YL XR →
      (XL : ℤ) ≡ (YL : ℤ) [ZMOD M] →
      rootCellCode S (XL : ℝ) = rootCellCode S (YL : ℝ) → w XL = w YL)
    (XL : ℕ) (hres : (XL : ℤ) ≡ (a : ℤ) [ZMOD M]) :
    movingArithmeticIndicator value childBound pivotBound T XL XR * w XL =
      movingSupportedCellValue value childBound pivotBound T XR a M S w
        (rootCellCode S (XL : ℝ)) := by
  unfold movingSupportedCellValue movingArithmeticIndicator
  by_cases hX : T.ArithmeticSupport value childBound pivotBound XL XR
  · have hE : ∃ YL : ℕ, (YL : ℤ) ≡ (a : ℤ) [ZMOD M] ∧
        rootCellCode S (YL : ℝ) = rootCellCode S (XL : ℝ) ∧
        T.ArithmeticSupport value childBound pivotBound YL XR := ⟨XL, hres, rfl, hX⟩
    rw [ite_eq_left hX, dite_eq_left hE, one_mul]
    have hc := Classical.choose_spec hE
    exact hw XL _ hX hc.2.2 (hres.trans hc.1.symm) hc.2.1.symm
  · have hE : ¬ ∃ YL : ℕ, (YL : ℤ) ≡ (a : ℤ) [ZMOD M] ∧
        rootCellCode S (YL : ℝ) = rootCellCode S (XL : ℝ) ∧
        T.ArithmeticSupport value childBound pivotBound YL XR := by
      rintro ⟨YL, hresY, hcode, hY⟩
      have ht := moving_top_support_cells value hvalue childBound pivotBound T hf YL XL XR
        ((hresY.trans hres.symm).of_dvd (by exact_mod_cast hM))
        (rootCellCode_eq_of_subset _ S hS _ _ hcode)
      exact hX (ht.mp hY)
    rw [ite_eq_right hX, dite_eq_right hE, zero_mul]

theorem movingSupportedPrimeInterval_cells {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (XR a M : ℕ)
    (S : Finset ℝ) (hM : movingTopPeriod value hvalue childBound pivotBound T hf ∣ M)
    (hS : movingTopRootCuts value hvalue childBound pivotBound T hf XR ⊆ S)
    (w : ℕ → ℂ)
    (hw : ∀ XL YL, T.ArithmeticSupport value childBound pivotBound XL XR →
      T.ArithmeticSupport value childBound pivotBound YL XR →
      (XL : ℤ) ≡ (YL : ℤ) [ZMOD M] →
      rootCellCode S (XL : ℝ) = rootCellCode S (YL : ℝ) → w XL = w YL)
    (u v : ℝ) (f : ℝ → ℂ) :
    complexPrimeInterval M a u v (fun y =>
      (movingArithmeticIndicator value childBound pivotBound T ⌊Real.exp y⌋₊ XR *
        w ⌊Real.exp y⌋₊) * f y) =
    complexPrimeInterval M a u v (fun y =>
      movingSupportedCellValue value childBound pivotBound T XR a M S w
        (rootCellCode S (Real.exp y)) * f y) := by
  apply complexPrimeInterval_congr
  intro p hp hprime hpa
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  rw [Real.exp_log hp0, Nat.floor_natCast]
  rw [movingSupportedCellValue_eq value hvalue childBound pivotBound T hf XR a M S hM hS
    w hw p (Int.natCast_modEq_iff.mpr hpa)]


theorem PublishedProgressionInput.moving_supported_prime_comparison
    (P : PublishedProgressionInput) {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (XR a M Q : ℕ)
    (hM : movingTopPeriod value hvalue childBound pivotBound T hf ∣ M)
    (hQ : 2 ≤ Q) (hq : 1 ≤ M) (hqQ : M ≤ Q) (ha : a.Coprime M)
    (u v : ℝ) (hu : 1 ≤ u) (huv : u ≤ v) (hshort : v ≤ u + 1)
    {k : ℕ} (F : Fin k → ClippedPolynomialFactor) (S : Finset ℝ)
    (hS : movingTopRootCuts value hvalue childBound pivotBound T hf XR ⊆ S)
    (hroots : ∀ i r, r ∈ (F i).polynomial.derivative.roots → r ∈ S)
    (w : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hwB : ∀ XL, T.ArithmeticSupport value childBound pivotBound XL XR → ‖w XL‖ ≤ B)
    (hw : ∀ XL YL, T.ArithmeticSupport value childBound pivotBound XL XR →
      T.ArithmeticSupport value childBound pivotBound YL XR →
      (XL : ℤ) ≡ (YL : ℤ) [ZMOD M] →
      rootCellCode S (XL : ℝ) = rootCellCode S (YL : ℝ) → w XL = w YL) :
    ∃ (s : ℕ → ℝ) (N : ℕ) (d : ℕ → ℂ),
      Monotone s ∧ s 0 = u ∧ s N = v ∧ N ≤ S.card + 1 ∧ (∀ j, ‖d j‖ ≤ B) ∧
      ‖complexPrimeInterval M a u v (fun y =>
          (movingArithmeticIndicator value childBound pivotBound T ⌊Real.exp y⌋₊ XR *
            w ⌊Real.exp y⌋₊) * smoothPolynomialWeight F (Real.exp y)) -
        ∑ j ∈ Finset.range N, ∫ y in Set.Ioc (s j) (s (j + 1)),
          d j * smoothPolynomialWeight F (Real.exp y) *
            (selectedPrimeLogDensity P Q M a y : ℂ)‖ ≤
        ∑ j ∈ Finset.range N,
          (‖d j‖ * smoothPolynomialBudget F *
            (18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt (s j)) +
              Real.exp (-P.kappa * s j / Real.log (4 * (Q : ℝ)))) +
            2 * B * smoothPolynomialBudget F * Real.exp (-(s j))) := by
  obtain ⟨s, N, d, hs, hs0, hsN, hN, hd, herr⟩ := P.root_cell_prime_comparison hQ hq hqQ ha
    u v hu huv hshort F S hroots
    (movingSupportedCellValue value childBound pivotBound T XR a M S w) B hB
    (movingSupportedCellValue_norm value childBound pivotBound T XR a M S w B hB hwB)
  refine ⟨s, N, d, hs, hs0, hsN, hN, hd, ?_⟩
  rw [movingSupportedPrimeInterval_cells value hvalue childBound pivotBound T hf XR a M S
    hM hS w hw]
  exact herr

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSpectatorCells.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators
open MeasureTheory

theorem movingSpectatorProduct_modEq {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0)
    (g : ∀ i, ZMod (q i) → ℂ) (D : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    {n : ℕ} (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0))
    (M XL XR YL : ℕ)
    (hM : ∀ i ∈ S, (q i : ℤ) * movingSpectatorDenominator value T ∣ (M : ℤ))
    (hX : T.Integral value XL XR) (hY : T.Integral value YL XR)
    (hres : (XL : ℤ) ≡ (YL : ℤ) [ZMOD M]) :
    (∏ i ∈ S, movingSlotSpectator value (g i) (D i) T XL XR) =
      ∏ i ∈ S, movingSlotSpectator value (g i) (D i) T YL XR := by
  apply Finset.prod_congr rfl
  intro i hi
  exact movingSlotSpectator_modEq value hvalue (g i) (D i) T hf XL XR YL XR hX hY
    (hres.of_dvd (hM i hi)) (Int.ModEq.refl _)

theorem movingSpectatorProduct_norm {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (value : σ → ℕ)
    (g : ∀ i, ZMod (q i) → ℂ) (D : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (B : I → ℝ) (hB : ∀ i ∈ S, 0 ≤ B i)
    (hg : ∀ i ∈ S, ∀ z, ‖g i z‖ ≤ B i)
    {n : ℕ} (T : MovingSlotData σ n) (XL XR : ℕ) :
    ‖∏ i ∈ S, movingSlotSpectator value (g i) (D i) T XL XR‖ ≤
      ∏ i ∈ S, B i ^ (2 ^ n) := by
  rw [norm_prod]
  apply Finset.prod_le_prod₀
  · intro i hi
    exact norm_nonneg _
  · intro i hi
    exact movingSlotSpectator_norm value (g i) (D i) (B i) (hB i hi) (hg i hi) T XL XR


theorem PublishedProgressionInput.moving_spectator_prime_comparison
    (P : PublishedProgressionInput) {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0)
    (childBound pivotBound : ℕ → ℕ)
    (g : ∀ i, ZMod (q i) → ℂ) (D : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (B : I → ℝ) (hB : ∀ i ∈ S, 0 ≤ B i) (hg : ∀ i ∈ S, ∀ z, ‖g i z‖ ≤ B i)
    {n : ℕ} (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (XR a M Q : ℕ)
    (hM : movingTopPeriod value hvalue childBound pivotBound T hf ∣ M)
    (hMq : ∀ i ∈ S, (q i : ℤ) * movingSpectatorDenominator value T ∣ (M : ℤ))
    (hQ : 2 ≤ Q) (hq : 1 ≤ M) (hqQ : M ≤ Q) (ha : a.Coprime M)
    (u v : ℝ) (hu : 1 ≤ u) (huv : u ≤ v) (hshort : v ≤ u + 1)
    {k : ℕ} (F : Fin k → ClippedPolynomialFactor) :
    ∃ (s : ℕ → ℝ) (N : ℕ) (d : ℕ → ℂ),
      Monotone s ∧ s 0 = u ∧ s N = v ∧
      N ≤ (movingTopRootCuts value hvalue childBound pivotBound T hf XR).card +
        (∑ i, (F i).polynomial.derivative.natDegree) + 1 ∧
      (∀ j, ‖d j‖ ≤ ∏ i ∈ S, B i ^ (2 ^ n)) ∧
      ‖complexPrimeInterval M a u v (fun y =>
          (movingArithmeticIndicator value childBound pivotBound T ⌊Real.exp y⌋₊ XR *
            ∏ i ∈ S, movingSlotSpectator value (g i) (D i) T ⌊Real.exp y⌋₊ XR) *
              smoothPolynomialWeight F (Real.exp y)) -
        ∑ j ∈ Finset.range N, ∫ y in Set.Ioc (s j) (s (j + 1)),
          d j * smoothPolynomialWeight F (Real.exp y) *
            (selectedPrimeLogDensity P Q M a y : ℂ)‖ ≤
        ∑ j ∈ Finset.range N,
          (‖d j‖ * smoothPolynomialBudget F *
            (18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt (s j)) +
              Real.exp (-P.kappa * s j / Real.log (4 * (Q : ℝ)))) +
            2 * (∏ i ∈ S, B i ^ (2 ^ n)) * smoothPolynomialBudget F * Real.exp (-(s j))) := by
  let roots := movingPrimeRootCuts value hvalue childBound pivotBound T hf XR F
  have hS : movingTopRootCuts value hvalue childBound pivotBound T hf XR ⊆ roots :=
    Finset.subset_union_left
  have hroots : ∀ i r, r ∈ (F i).polynomial.derivative.roots → r ∈ roots := by
    intro i r hr
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, Multiset.mem_toFinset.mpr hr⟩)
  have hprod : 0 ≤ ∏ i ∈ S, B i ^ (2 ^ n) := by
    apply Finset.prod_nonneg
    intro i hi
    exact pow_nonneg (hB i hi) _
  obtain ⟨s, N, d, hs, hs0, hsN, hN, hd, herr⟩ := P.moving_supported_prime_comparison
    value hvalue childBound pivotBound T hf XR a M Q hM hQ hq hqQ ha u v hu huv hshort
    F roots hS hroots (fun XL => ∏ i ∈ S, movingSlotSpectator value (g i) (D i) T XL XR)
    (∏ i ∈ S, B i ^ (2 ^ n)) hprod
    (fun XL _ => movingSpectatorProduct_norm q value g D S B hB hg T XL XR)
    (fun XL YL hX hY hres _ => movingSpectatorProduct_modEq q value hvalue g D S T hf
      M XL XR YL hMq (hX.integral value hvalue childBound pivotBound T XL XR)
      (hY.integral value hvalue childBound pivotBound T YL XR) hres)
  exact ⟨s, N, d, hs, hs0, hsN, hN.trans
    (Nat.add_le_add_right (movingPrimeRootCuts_card value hvalue childBound pivotBound T hf XR F) 1),
    hd, herr⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingIntegerCells.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical
open MeasureTheory

theorem complexIntegerInterval_congr (q a : ℕ) (u v G : ℝ) (w g : ℝ → ℂ)
    (h : ∀ n ∈ Finset.Ioc ⌊Real.exp u⌋₊ ⌊Real.exp v⌋₊,
      Nat.ModEq q n a → w (Real.log n) = g (Real.log n)) :
    complexIntegerInterval q a u v G w = complexIntegerInterval q a u v G g := by
  unfold complexIntegerInterval
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hc : Nat.ModEq q n a
  · rw [h n hn hc]
  · simp only [integerResidueAtom, ite_eq_right hc, Complex.ofReal_zero, mul_zero]

theorem movingSupportedIntegerInterval_cells {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (XR a M : ℕ)
    (S : Finset ℝ) (hM : movingTopPeriod value hvalue childBound pivotBound T hf ∣ M)
    (hS : movingTopRootCuts value hvalue childBound pivotBound T hf XR ⊆ S)
    (w : ℕ → ℂ)
    (hw : ∀ XL YL, T.ArithmeticSupport value childBound pivotBound XL XR →
      T.ArithmeticSupport value childBound pivotBound YL XR →
      (XL : ℤ) ≡ (YL : ℤ) [ZMOD M] →
      rootCellCode S (XL : ℝ) = rootCellCode S (YL : ℝ) → w XL = w YL)
    (u v G : ℝ) (f : ℝ → ℂ) :
    complexIntegerInterval M a u v G (fun y =>
      (movingArithmeticIndicator value childBound pivotBound T ⌊Real.exp y⌋₊ XR *
        w ⌊Real.exp y⌋₊) * f y) =
    complexIntegerInterval M a u v G (fun y =>
      movingSupportedCellValue value childBound pivotBound T XR a M S w
        (rootCellCode S (Real.exp y)) * f y) := by
  apply complexIntegerInterval_congr
  intro p hp hpa
  have hp0 : (0 : ℝ) < p := by
    have : 0 < p := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hp).1
    exact_mod_cast this
  rw [Real.exp_log hp0, Nat.floor_natCast]
  rw [movingSupportedCellValue_eq value hvalue childBound pivotBound T hf XR a M S hM hS
    w hw p (Int.natCast_modEq_iff.mpr hpa)]

theorem moving_supported_integer_comparison {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (XR a M : ℕ)
    (hM : movingTopPeriod value hvalue childBound pivotBound T hf ∣ M)
    (hM0 : 0 < M) (u v G : ℝ) (huv : u ≤ v)
    {k : ℕ} (F : Fin k → ClippedPolynomialFactor) (S : Finset ℝ)
    (hS : movingTopRootCuts value hvalue childBound pivotBound T hf XR ⊆ S)
    (hroots : ∀ i r, r ∈ (F i).polynomial.derivative.roots → r ∈ S)
    (w : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hwB : ∀ XL, T.ArithmeticSupport value childBound pivotBound XL XR → ‖w XL‖ ≤ B)
    (hw : ∀ XL YL, T.ArithmeticSupport value childBound pivotBound XL XR →
      T.ArithmeticSupport value childBound pivotBound YL XR →
      (XL : ℤ) ≡ (YL : ℤ) [ZMOD M] →
      rootCellCode S (XL : ℝ) = rootCellCode S (YL : ℝ) → w XL = w YL) :
    ∃ (s : ℕ → ℝ) (N : ℕ) (d : ℕ → ℂ),
      Monotone s ∧ s 0 = u ∧ s N = v ∧ N ≤ S.card + 1 ∧ (∀ j, ‖d j‖ ≤ B) ∧
      ‖complexIntegerInterval M a u v G (fun y =>
          (movingArithmeticIndicator value childBound pivotBound T ⌊Real.exp y⌋₊ XR *
            w ⌊Real.exp y⌋₊) * smoothPolynomialWeight F (Real.exp y)) -
        ∑ j ∈ Finset.range N, ∫ y in Set.Ioc (s j) (s (j + 1)),
          d j * smoothPolynomialWeight F (Real.exp y) * (integerLogDensity M G y : ℂ)‖ ≤
        4 * ((S.card + 1 : ℕ) : ℝ) * B * smoothPolynomialBudget F * Real.exp (-G) := by
  obtain ⟨s, N, d, hs, hs0, hsN, hN, hd, herr⟩ := root_cell_integer_comparison hM0 u v G huv F S hroots
    (movingSupportedCellValue value childBound pivotBound T XR a M S w) B hB
    (movingSupportedCellValue_norm value childBound pivotBound T XR a M S w B hB hwB)
  refine ⟨s, N, d, hs, hs0, hsN, hN, hd, ?_⟩
  rw [movingSupportedIntegerInterval_cells value hvalue childBound pivotBound T hf XR a M S hM hS w hw]
  exact herr

theorem moving_spectator_integer_comparison {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0)
    (childBound pivotBound : ℕ → ℕ)
    (g : ∀ i, ZMod (q i) → ℂ) (D : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (B : I → ℝ) (hB : ∀ i ∈ S, 0 ≤ B i) (hg : ∀ i ∈ S, ∀ z, ‖g i z‖ ≤ B i)
    {n : ℕ} (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (XR a M : ℕ)
    (hM : movingTopPeriod value hvalue childBound pivotBound T hf ∣ M)
    (hMq : ∀ i ∈ S, (q i : ℤ) * movingSpectatorDenominator value T ∣ (M : ℤ))
    (hM0 : 0 < M) (u v G : ℝ) (huv : u ≤ v) {k : ℕ} (F : Fin k → ClippedPolynomialFactor) :
    ∃ (s : ℕ → ℝ) (N : ℕ) (d : ℕ → ℂ),
      Monotone s ∧ s 0 = u ∧ s N = v ∧
      N ≤ (movingTopRootCuts value hvalue childBound pivotBound T hf XR).card +
        (∑ i, (F i).polynomial.derivative.natDegree) + 1 ∧
      (∀ j, ‖d j‖ ≤ ∏ i ∈ S, B i ^ (2 ^ n)) ∧
      ‖complexIntegerInterval M a u v G (fun y =>
          (movingArithmeticIndicator value childBound pivotBound T ⌊Real.exp y⌋₊ XR *
            ∏ i ∈ S, movingSlotSpectator value (g i) (D i) T ⌊Real.exp y⌋₊ XR) *
              smoothPolynomialWeight F (Real.exp y)) -
        ∑ j ∈ Finset.range N, ∫ y in Set.Ioc (s j) (s (j + 1)),
          d j * smoothPolynomialWeight F (Real.exp y) * (integerLogDensity M G y : ℂ)‖ ≤
        4 * (((movingTopRootCuts value hvalue childBound pivotBound T hf XR).card +
          (∑ i, (F i).polynomial.derivative.natDegree) + 1 : ℕ) : ℝ) *
          (∏ i ∈ S, B i ^ (2 ^ n)) * smoothPolynomialBudget F * Real.exp (-G) := by
  let roots := movingPrimeRootCuts value hvalue childBound pivotBound T hf XR F
  let w := fun XL => ∏ i ∈ S, movingSlotSpectator value (g i) (D i) T XL XR
  have hS : movingTopRootCuts value hvalue childBound pivotBound T hf XR ⊆ roots :=
    Finset.subset_union_left
  have hroots : ∀ i r, r ∈ (F i).polynomial.derivative.roots → r ∈ roots := by
    intro i r hr
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, Multiset.mem_toFinset.mpr hr⟩)
  have hprod : 0 ≤ ∏ i ∈ S, B i ^ (2 ^ n) := by
    apply Finset.prod_nonneg
    intro i hi
    exact pow_nonneg (hB i hi) _
  have hw : ∀ XL YL, T.ArithmeticSupport value childBound pivotBound XL XR →
      T.ArithmeticSupport value childBound pivotBound YL XR →
      (XL : ℤ) ≡ (YL : ℤ) [ZMOD M] →
      rootCellCode roots (XL : ℝ) = rootCellCode roots (YL : ℝ) → w XL = w YL := by
    intro XL YL hX hY hres _
    exact movingSpectatorProduct_modEq q value hvalue g D S T hf M XL XR YL hMq
      (hX.integral value hvalue childBound pivotBound T XL XR)
      (hY.integral value hvalue childBound pivotBound T YL XR) hres
  obtain ⟨s, N, d, hs, hs0, hsN, hN, hd, herr⟩ := root_cell_integer_comparison hM0 u v G huv F
    roots hroots (movingSupportedCellValue value childBound pivotBound T XR a M roots w)
    (∏ i ∈ S, B i ^ (2 ^ n)) hprod
    (movingSupportedCellValue_norm value childBound pivotBound T XR a M roots w _ hprod
      (fun XL _ => movingSpectatorProduct_norm q value g D S B hB hg T XL XR))
  have hcard := Nat.add_le_add_right (movingPrimeRootCuts_card value hvalue childBound pivotBound T hf XR F) 1
  refine ⟨s, N, d, hs, hs0, hsN, hN.trans hcard, hd, ?_⟩
  rw [movingSupportedIntegerInterval_cells value hvalue childBound pivotBound T hf XR a M roots hM hS w hw]
  apply herr.trans
  gcongr
  exact smoothPolynomialBudget_nonneg F

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPivotDerivative.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann


theorem moving_pivot_cancellation_budget (v w HL HR d p T Δ E C : ℝ)
    (hv : |v| ≤ Real.exp E) (hw : |w| ≤ Real.exp E)
    (hHL : |HL| ≤ Real.exp (T + C)) (hHR : |HR| ≤ Real.exp (T + C))
    (hden : Real.exp (T - Δ - C) ≤ |d| * p) :
    |v * HR| + |w * HL| ≤ Real.exp (Real.log 2 + E + Δ + 2 * C) * (|d| * p) := by
  calc
    _ ≤ Real.exp E * Real.exp (T + C) + Real.exp E * Real.exp (T + C) := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul hv hHR (abs_nonneg _) (Real.exp_pos _).le)
        (mul_le_mul hw hHL (abs_nonneg _) (Real.exp_pos _).le)
    _ = Real.exp (Real.log 2 + E + Δ + 2 * C) * Real.exp (T - Δ - C) := by
      symm
      rw [← Real.exp_add, show Real.log 2 + E + Δ + 2 * C + (T - Δ - C) =
        Real.log 2 + (E + (T + C)) by ring, Real.exp_add, Real.exp_add,
        Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (Real.exp_pos _).le


theorem moving_pivot_relative_derivative (a b d X Y dX dY p A D : ℝ)
    (hd : d ≠ 0) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hD : 0 ≤ D)
    (hDX : |dX| ≤ D * X) (hDY : |dY| ≤ D * Y)
    (hcancel : |a * Y| + |b * X| ≤ A * |d| * p) :
    |(a * dY - b * dX) / d| ≤ A * D * p := by
  have hleft : |a * dY| ≤ D * |a * Y| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hY]
    calc
      _ ≤ |a| * (D * Y) := mul_le_mul_of_nonneg_left hDY (abs_nonneg _)
      _ = _ := by ring
  have hright : |b * dX| ≤ D * |b * X| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hX]
    calc
      _ ≤ |b| * (D * X) := mul_le_mul_of_nonneg_left hDX (abs_nonneg _)
      _ = _ := by ring
  rw [abs_div]
  apply (div_le_iff₀ (abs_pos.mpr hd)).mpr
  calc
    _ ≤ |a * dY| + |b * dX| := by
      simpa only [sub_eq_add_neg, abs_neg] using (abs_add_le (a * dY) (-(b * dX)))
    _ ≤ D * (|a * Y| + |b * X|) := by nlinarith only [hleft, hright]
    _ ≤ D * (A * |d| * p) := mul_le_mul_of_nonneg_left hcancel hD
    _ = _ := by ring

theorem MovingSlotReversal.realPivot_hasDerivAt {σ : Type*}
    (step : MovingSlotReversal σ) (value : σ → ℕ)
    {L R : ℝ → ℝ} {x dL dR : ℝ} (hL : HasDerivAt L dL x) (hR : HasDerivAt R dR x) :
    HasDerivAt (fun z => step.realPivot value (L z) (R z))
      (step.realPivot value dL dR) x := by
  exact ((hR.const_mul ((step.leftFrequency : ℝ) *
      (MovingSlotReversal.naturalProduct value step.rightSlots : ℝ))).sub
    (hL.const_mul ((step.rightFrequency : ℝ) *
      (MovingSlotReversal.naturalProduct value step.leftSlots : ℝ)))).div_const _


theorem MovingSlotReversal.log_realPivot_derivative {σ : Type*}
    (step : MovingSlotReversal σ) (value : σ → ℕ)
    {L R : ℝ → ℝ} {x dL dR : ℝ} (hL : HasDerivAt L dL x) (hR : HasDerivAt R dR x)
    (hp : 0 < step.realPivot value (L x) (R x)) :
    HasDerivAt (fun z => Real.log (step.realPivot value (L z) (R z)))
      (step.realPivot value dL dR / step.realPivot value (L x) (R x)) x :=
  (step.realPivot_hasDerivAt value hL hR).log (ne_of_gt hp)


theorem MovingSlotReversal.log_realPivot_derivative_bound {σ : Type*}
    (step : MovingSlotReversal σ) (value : σ → ℕ)
    (X Y dX dY A D : ℝ) (hs : step.rootFrequency ≠ 0)
    (hu : MovingSlotReversal.naturalProduct value step.compensationSlots ≠ 0)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hD : 0 ≤ D)
    (hDX : |dX| ≤ D * X) (hDY : |dY| ≤ D * Y)
    (hp : 0 < step.realPivot value X Y)
    (hcancel : |(step.leftFrequency : ℝ) *
        (MovingSlotReversal.naturalProduct value step.rightSlots : ℝ) * Y| +
      |(step.rightFrequency : ℝ) *
        (MovingSlotReversal.naturalProduct value step.leftSlots : ℝ) * X| ≤
      A * |(step.rootFrequency : ℝ) *
        (MovingSlotReversal.naturalProduct value step.compensationSlots : ℝ)| *
          step.realPivot value X Y) :
    |step.realPivot value dX dY / step.realPivot value X Y| ≤ A * D := by
  have hd : (step.rootFrequency : ℝ) *
      (MovingSlotReversal.naturalProduct value step.compensationSlots : ℝ) ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hs) (Nat.cast_ne_zero.mpr hu)
  have h := moving_pivot_relative_derivative _ _ _ X Y dX dY
    (step.realPivot value X Y) A D hd hX hY hD hDX hDY hcancel
  rw [abs_div, abs_of_pos hp]
  exact (div_le_iff₀ hp).mpr h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingLogLeaves.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

noncomputable def MovingSlotData.realLeafModuli {σ : Type*} (value : σ → ℕ) :
    {n : ℕ} → MovingSlotData σ n → ℝ → ℝ → TreeLeafIndex n → ℝ
  | _, .leaf _ regular, L, R, _ => L * R * MovingSlotReversal.naturalProduct value regular
  | _, .node s CL CR u left right, L, R, i =>
      let p := (MovingSlotData.step s CL CR u left right false).realPivot value L R
      match i with
      | .inl i => left.realLeafModuli value p L i
      | .inr i => right.realLeafModuli value p R i

def MovingSlotData.PivotControl {σ : Type*} (value : σ → ℕ) (A : ℝ) :
    {n : ℕ} → MovingSlotData σ n → ℝ → ℝ → Prop
  | _, .leaf _ _, _, _ => True
  | _, .node s CL CR u left right, L, R =>
      let step := MovingSlotData.step s CL CR u left right false
      let p := step.realPivot value L R
      0 < p ∧
        |(left.frequency : ℝ) * (MovingSlotReversal.naturalProduct value CR : ℝ) * R| +
          |(right.frequency : ℝ) * (MovingSlotReversal.naturalProduct value CL : ℝ) * L| ≤
          A * |(s : ℝ) * (MovingSlotReversal.naturalProduct value u : ℝ)| * p ∧
        left.PivotControl value A p L ∧ right.PivotControl value A p R

theorem positive_product_relative_derivative (X Y C dX dY D : ℝ)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hC : 0 ≤ C)
    (hDX : |dX| ≤ D * X) (hDY : |dY| ≤ D * Y) :
    |(dX * Y + X * dY) * C| ≤ 2 * D * (X * Y * C) := by
  rw [abs_mul, abs_of_nonneg hC]
  calc
    _ ≤ (|dX * Y| + |X * dY|) * C :=
      mul_le_mul_of_nonneg_right (abs_add_le _ _) hC
    _ = (|dX| * Y + X * |dY|) * C := by
      rw [abs_mul, abs_mul, abs_of_nonneg hX, abs_of_nonneg hY]
    _ ≤ (D * X * Y + X * (D * Y)) * C := by gcongr
    _ = _ := by ring


theorem MovingSlotData.realLeafModuli_derivative {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) {n : ℕ} (T : MovingSlotData σ n)
    (hf : T.Frequencies (· ≠ 0)) (A D : ℝ) (hA : 1 ≤ A) (hD : 0 ≤ D)
    {L R : ℝ → ℝ} {x dL dR : ℝ} (hL : HasDerivAt L dL x) (hR : HasDerivAt R dR x)
    (hL0 : 0 < L x) (hR0 : 0 < R x) (hdL : |dL| ≤ D * L x) (hdR : |dR| ≤ D * R x)
    (hcontrol : T.PivotControl value A (L x) (R x)) (i : TreeLeafIndex n) :
    ∃ dM : ℝ,
      HasDerivAt (fun z => T.realLeafModuli value (L z) (R z) i) dM x ∧
      0 < T.realLeafModuli value (L x) (R x) i ∧
      |dM| ≤ 2 * A ^ n * D * T.realLeafModuli value (L x) (R x) i := by
  induction T generalizing D L R dL dR with
  | leaf s regular =>
    let C : ℝ := MovingSlotReversal.naturalProduct value regular
    have hC : 0 < C := by
      dsimp only [C]
      exact_mod_cast Nat.pos_of_ne_zero (MovingSlotReversal.naturalProduct_ne_zero value hvalue regular)
    refine ⟨(dL * R x + L x * dR) * C, (hL.mul hR).mul_const C, ?_, ?_⟩
    · change 0 < L x * R x * C
      positivity
    · simpa only [realLeafModuli, pow_zero, mul_one, mul_assoc] using
        positive_product_relative_derivative (L x) (R x) C dL dR D hL0.le hR0.le hC.le hdL hdR
  | @node n s CL CR u left right ihL ihR =>
    let step := MovingSlotData.step s CL CR u left right false
    let P : ℝ → ℝ := fun z => step.realPivot value (L z) (R z)
    let dP := step.realPivot value dL dR
    have hp : HasDerivAt P dP x := step.realPivot_hasDerivAt value hL hR
    have hp0 : 0 < P x := hcontrol.1
    have hdP : |dP| ≤ (A * D) * P x :=
      moving_pivot_relative_derivative _ _ _ (L x) (R x) dL dR (P x) A D
        (mul_ne_zero (Int.cast_ne_zero.mpr hf.1)
          (Nat.cast_ne_zero.mpr (MovingSlotReversal.naturalProduct_ne_zero value hvalue u)))
        hL0.le hR0.le hD hdL hdR hcontrol.2.1
    have hAD : 0 ≤ A * D := mul_nonneg (by linarith) hD
    have hDAD : D ≤ A * D := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hA hD
    have hdL' : |dL| ≤ (A * D) * L x := hdL.trans (mul_le_mul_of_nonneg_right hDAD hL0.le)
    have hdR' : |dR| ≤ (A * D) * R x := hdR.trans (mul_le_mul_of_nonneg_right hDAD hR0.le)
    cases i with
    | inl i =>
      obtain ⟨dM, hM, hM0, hdM⟩ := ihL hf.2.1 (A * D) hAD hp hL hp0 hL0 hdP hdL' hcontrol.2.2.1 i
      refine ⟨dM, hM, hM0, ?_⟩
      change |dM| ≤ 2 * A ^ (n + 1) * D * left.realLeafModuli value (P x) (L x) i
      convert hdM using 1; ring
    | inr i =>
      obtain ⟨dM, hM, hM0, hdM⟩ := ihR hf.2.2 (A * D) hAD hp hR hp0 hR0 hdP hdR' hcontrol.2.2.2 i
      refine ⟨dM, hM, hM0, ?_⟩
      change |dM| ≤ 2 * A ^ (n + 1) * D * right.realLeafModuli value (P x) (R x) i
      convert hdM using 1; ring


theorem MovingSlotData.log_realLeafModuli_derivative {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) {n : ℕ} (T : MovingSlotData σ n)
    (hf : T.Frequencies (· ≠ 0)) (A D : ℝ) (hA : 1 ≤ A) (hD : 0 ≤ D)
    {L R : ℝ → ℝ} {x dL dR : ℝ} (hL : HasDerivAt L dL x) (hR : HasDerivAt R dR x)
    (hL0 : 0 < L x) (hR0 : 0 < R x) (hdL : |dL| ≤ D * L x) (hdR : |dR| ≤ D * R x)
    (hcontrol : T.PivotControl value A (L x) (R x)) (i : TreeLeafIndex n) :
    ∃ d : ℝ, HasDerivAt (fun z => Real.log (T.realLeafModuli value (L z) (R z) i)) d x ∧
      |d| ≤ 2 * A ^ n * D := by
  obtain ⟨dM, hM, hM0, hdM⟩ := T.realLeafModuli_derivative value hvalue hf A D hA hD
    hL hR hL0 hR0 hdL hdR hcontrol i
  refine ⟨_, hM.log (ne_of_gt hM0), ?_⟩
  rw [abs_div, abs_of_pos hM0]
  exact (div_le_iff₀ hM0).mpr hdM

end Ostmann

end OAI

end
