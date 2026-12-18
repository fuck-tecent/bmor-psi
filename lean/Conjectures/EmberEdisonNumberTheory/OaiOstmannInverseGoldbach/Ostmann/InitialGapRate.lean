import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothGiantMassEstimate
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Int.Interval
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DiagonalTransfer
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotRatioPair
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeProductParameterBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteMatchedWindow
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RepeatRemovalAsymptotics
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotTopSupport
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicInitialAmplitude

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SmoothLogCellProfile.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical

noncomputable def logCellProfile (x : ℝ) : ℝ :=
  Real.smoothTransition (x + 1) - Real.smoothTransition x

noncomputable def logCellCentralLower : ℝ :=
  min (Real.smoothTransition (1 / 2)) (1 - Real.smoothTransition (1 / 2))

theorem logCellCentralLower_pos : 0 < logCellCentralLower := by
  exact lt_min (Real.smoothTransition.pos_of_pos (by norm_num))
    (sub_pos.mpr (Real.smoothTransition.lt_one_of_lt_one (by norm_num)))

theorem logCellProfile_nonneg (x : ℝ) : 0 ≤ logCellProfile x :=
  sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith))

theorem logCellProfile_le_one (x : ℝ) : logCellProfile x ≤ 1 := by
  unfold logCellProfile
  linarith [Real.smoothTransition.le_one (x + 1), Real.smoothTransition.nonneg x]

theorem logCellProfile_zero_outside (x : ℝ) (hx : 1 ≤ |x|) : logCellProfile x = 0 := by
  unfold logCellProfile
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx
    rw [Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.one_of_one_le hx]
    norm_num
  · rw [abs_of_nonpos h] at hx
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), Real.smoothTransition.zero_of_nonpos h]
    norm_num

theorem logCellProfile_central (x : ℝ) (hx : |x| ≤ 1 / 2) :
    logCellCentralLower ≤ logCellProfile x := by
  have hh := abs_le.mp hx
  unfold logCellCentralLower logCellProfile
  by_cases h : 0 ≤ x
  · rw [Real.smoothTransition.one_of_one_le (x := x + 1) (by linarith)]
    have ht := Real.smoothTransition.monotone hh.2
    exact (min_le_right _ _).trans (sub_le_sub_left ht 1)
  · rw [Real.smoothTransition.zero_of_nonpos (le_of_not_ge h), sub_zero]
    exact (min_le_left _ _).trans (Real.smoothTransition.monotone (by linarith))

theorem logCellProfile_contDiff {n : ℕ∞} : ContDiff ℝ n logCellProfile :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
    Real.smoothTransition.contDiff

theorem logCellProfile_partition (x : ℝ) (hlo : 0 ≤ x) (hhi : x ≤ 1) :
    logCellProfile x + logCellProfile (x - 1) = 1 := by
  unfold logCellProfile
  rw [Real.smoothTransition.one_of_one_le (x := x + 1) (by linarith),
    Real.smoothTransition.zero_of_nonpos (x := x - 1) (by linarith), sub_add_cancel]
  ring


theorem logCellProfile_partition_unity (x : ℝ) :
    (∑' n : ℤ, logCellProfile (x - n)) = 1 := by
  let z := ⌊x⌋
  have hzlo : (z : ℝ) ≤ x := Int.floor_le x
  have hzhi : x < (z : ℝ) + 1 := Int.lt_floor_add_one x
  have hzero (n : ℤ) (hn : n ∉ ({z, z + 1} : Finset ℤ)) :
      logCellProfile (x - n) = 0 := by
    have hne : n ≠ z ∧ n ≠ z + 1 := by simpa only [Finset.mem_insert,
      Finset.mem_singleton, not_or] using hn
    apply logCellProfile_zero_outside
    by_cases hle : n ≤ z
    · have hi : n + 1 ≤ z := by omega
      have hr : (n : ℝ) + 1 ≤ z := by exact_mod_cast hi
      exact (show (1 : ℝ) ≤ x - n by linarith).trans (le_abs_self _)
    · have hi : z + 2 ≤ n := by omega
      have hr : (z : ℝ) + 2 ≤ n := by exact_mod_cast hi
      exact (show (1 : ℝ) ≤ -(x - n) by linarith).trans (neg_le_abs _)
  rw [tsum_eq_sum hzero, Finset.sum_pair (by omega : z ≠ z + 1)]
  have hp := logCellProfile_partition (x - z) (by linarith) (by linarith)
  convert hp using 1
  rw [Int.cast_add, Int.cast_one]
  congr 2
  ring

theorem logCellProfile_compactSupport : HasCompactSupport logCellProfile := by
  apply HasCompactSupport.intro (K := Set.Icc (-1 : ℝ) 1) isCompact_Icc
  intro x hx
  apply logCellProfile_zero_outside
  by_contra h
  have hh := abs_lt.mp (lt_of_not_ge h)
  exact hx ⟨by linarith, by linarith⟩

theorem logCellProfile_lipschitz : ∃ D : ℝ, 0 ≤ D ∧
    ∀ x y, |logCellProfile x - logCellProfile y| ≤ D * |x - y| := by
  obtain ⟨D, hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (𝕂 := ℝ) logCellProfile_compactSupport
    (logCellProfile_contDiff (n := 1)) (by norm_num)
  refine ⟨D, D.coe_nonneg, ?_⟩
  intro x y
  simpa only [Real.dist_eq] using hD.dist_le_mul x y


theorem PublishedProgressionInput.logCellProfile_normalizer_rate
    (P : PublishedProgressionInput) (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ G : ℝ,
      2 ≤ G → Real.exp ((39 / 10000 : ℝ) * L) ≤ G - 1 / 2 →
      G ≤ Real.exp (C * L) →
      Real.exp (-(C + 1 / 10) * L) ≤
        smoothGiantMass (smoothGiantPrimeRange G) logCellProfile G ∧
      smoothGiantLogNormalizer (smoothGiantPrimeRange G) logCellProfile G ≤ (C + 1 / 10) * L ∧
      (∑ p : smoothGiantPrimeRange G,
        smoothGiantPrior (smoothGiantPrimeRange G) logCellProfile G p) = 1 :=
  P.smoothGiant_normalizer_rate C logCellCentralLower logCellCentralLower_pos
    logCellProfile logCellProfile_nonneg logCellProfile_central

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SmoothPrimeMeanTest.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped BigOperators

noncomputable def primeMeanTest (t : ℝ) : ℝ := logCellProfile (8 * (t - 3 / 4))

theorem primeMeanTest_nonneg (t : ℝ) : 0 ≤ primeMeanTest t := logCellProfile_nonneg _

theorem primeMeanTest_le_one (t : ℝ) : primeMeanTest t ≤ 1 := logCellProfile_le_one _

theorem primeMeanTest_contDiff {n : ℕ∞} : ContDiff ℝ n primeMeanTest :=
  logCellProfile_contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

theorem primeMeanTest_zero_outside (t : ℝ) (ht : t ∉ Set.Icc (5 / 8 : ℝ) (7 / 8)) :
    primeMeanTest t = 0 := by
  apply logCellProfile_zero_outside
  by_contra h
  have hh := abs_lt.mp (lt_of_not_ge h)
  exact ht ⟨by linarith, by linarith⟩

theorem primeMeanTest_compactSupport : HasCompactSupport primeMeanTest :=
  HasCompactSupport.intro isCompact_Icc primeMeanTest_zero_outside

theorem primeMeanTest_center : primeMeanTest (3 / 4) = 1 := by
  norm_num [primeMeanTest, logCellProfile, Real.smoothTransition.zero,
    Real.smoothTransition.one]

theorem primeMeanTest_integral_pos : 0 < ∫ t : ℝ, primeMeanTest t := by
  apply (primeMeanTest_contDiff (n := 0)).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (x := (3 / 4 : ℝ)) primeMeanTest_compactSupport primeMeanTest_nonneg
  rw [primeMeanTest_center]
  norm_num

noncomputable def primeMeanMellin (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), (primeMeanTest t : ℂ) *
    Complex.exp ((s - 1) * (Real.log t : ℂ))

noncomputable def smoothMangoldtMean (q : ℕ) (χ : DirichletCharacter ℂ q) (X : ℝ) : ℂ :=
  ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) * primeMeanTest (n / X)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialLogSumBins.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem logCellProfile_sum_centers (N : ℕ) (x : ℝ) (hx : 0 ≤ x) (hN : x ≤ N) :
    (∑ c ∈ Finset.Icc (0 : ℤ) N, logCellProfile (x - c)) = 1 := by
  have h := logCellProfile_partition_unity x
  rw [tsum_eq_sum (s := Finset.Icc (0 : ℤ) N) (fun c hc => ?_)] at h
  · exact h
  · apply logCellProfile_zero_outside
    have hc' : c < 0 ∨ (N : ℤ) < c := by
      simpa only [Finset.mem_Icc, not_and_or, not_le] using hc
    rcases hc' with hc' | hc'
    · have hi : c ≤ -1 := by omega
      have hr : (c : ℝ) ≤ -1 := by exact_mod_cast hi
      exact (show (1 : ℝ) ≤ x - c by linarith).trans (le_abs_self _)
    · have hi : (N : ℤ) + 1 ≤ c := by omega
      have hr : (N : ℝ) + 1 ≤ c := by exact_mod_cast hi
      exact (show (1 : ℝ) ≤ -(x - c) by linarith).trans (neg_le_abs _)

theorem exists_weighted_log_sum_center {A : Type*} [Fintype A]
    (weight score : A → ℝ) (N : ℕ) (β : ℝ)
    (hmass : β ≤ ∑ a, weight a)
    (hscore : ∀ a, 0 ≤ score a ∧ score a ≤ N) :
    ∃ c ∈ Finset.Icc (0 : ℤ) N,
      β / (N + 1) ≤ ∑ a, weight a * logCellProfile (score a - c) := by
  have hcard : ((Finset.Icc (0 : ℤ) N).card : ℝ) = N + 1 := by
    simp
  have hsum : (∑ c ∈ Finset.Icc (0 : ℤ) N,
      ∑ a, weight a * logCellProfile (score a - c)) = ∑ a, weight a := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.mul_sum, logCellProfile_sum_centers N (score a)
      (hscore a).1 (hscore a).2, mul_one]
  apply Finset.exists_le_of_sum_le (s := Finset.Icc (0 : ℤ) N)
    (Finset.nonempty_Icc.mpr (by omega))
  rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_div_cancel₀ _ (by positivity), hsum]
  exact hmass

noncomputable def balancedTupleSet {A : Type*} [Fintype A] (n : ℕ)
    (good : Fin n → A → Prop) : Finset (Fin n → A) :=
  Finset.univ.filter (fun x => ∀ i, good i (x i))

theorem balancedTupleSet_mass {A : Type*} [Fintype A] (n : ℕ)
    (μ : Fin n → A → ℝ) (good : Fin n → A → Prop)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hmass : ∀ i, δ ≤ ∑ a, if good i a then μ i a else 0) :
    δ ^ n ≤ ∑ x ∈ balancedTupleSet n good, productPrior μ x := by
  have he (x : Fin n → A) :
      (∏ i, if good i (x i) then μ i (x i) else 0) =
        if ∀ i, good i (x i) then productPrior μ x else 0 := by
    by_cases h : ∀ i, good i (x i)
    · simp [h, productPrior]
    · rw [ite_eq_right h]
      obtain ⟨i, hi⟩ := not_forall.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  have hs : (∑ x ∈ balancedTupleSet n good, productPrior μ x) =
      ∏ i, ∑ a, if good i a then μ i a else 0 := by
    simp only [balancedTupleSet, Finset.sum_filter]
    simp_rw [← he]
    exact (Fintype.prod_sum (fun i a => if good i a then μ i a else 0)).symm
  rw [hs]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin n)))
      (fun _ _ => hδ) (fun i _ => hmass i))

theorem exists_balanced_log_sum_center {A : Type*} [Fintype A] (n : ℕ)
    (μ : Fin n → A → ℝ) (good : Fin n → A → Prop) (score : (Fin n → A) → ℝ)
    (N : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hmass : ∀ i, δ ≤ ∑ a, if good i a then μ i a else 0)
    (hscore : ∀ x, 0 ≤ score x ∧ score x ≤ N) :
    ∃ c ∈ Finset.Icc (0 : ℤ) N,
      δ ^ n / (N + 1) ≤ ∑ x ∈ balancedTupleSet n good,
        productPrior μ x * logCellProfile (score x - c) := by
  have hs := balancedTupleSet_mass n μ good δ hδ hmass
  have hm : δ ^ n ≤ ∑ x, if ∀ i, good i (x i) then productPrior μ x else 0 := by
    simpa only [balancedTupleSet, Finset.sum_filter] using hs
  obtain ⟨c, hc, h⟩ := exists_weighted_log_sum_center
    (fun x => if ∀ i, good i (x i) then productPrior μ x else 0) score N (δ ^ n) hm hscore
  refine ⟨c, hc, ?_⟩
  simpa only [balancedTupleSet, Finset.sum_filter, ite_mul, zero_mul] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialLogSumRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem logSumCenter_count_bound (n m : ℕ) (T : ℝ)
    (hm : 1 ≤ m) (hn : n ≤ m) (hT : T ≤ m) :
    (⌈(n : ℝ) * Real.exp T⌉₊ : ℝ) + 1 ≤ Real.exp (2 * m) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (n : ℝ) ≤ m := by exact_mod_cast hn
  have he : (m : ℝ) + 1 ≤ Real.exp m := by
    linarith [Real.add_one_le_exp (m : ℝ)]
  have he2 : (2 : ℝ) ≤ Real.exp m := by linarith
  calc
    _ ≤ (n : ℝ) * Real.exp T + 2 := by
      have h := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) * Real.exp T by positivity)
      linarith
    _ ≤ (m : ℝ) * Real.exp m + 2 := by gcongr
    _ ≤ ((m : ℝ) + 1) * Real.exp m := by nlinarith
    _ ≤ Real.exp m * Real.exp m := mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem halfPower_div_logSumCenters (n m : ℕ) (T : ℝ)
    (hm : 1 ≤ m) (hn : n ≤ m) (hT : T ≤ m) :
    Real.exp (-(Real.log 2 + 2) * m) ≤
      (1 / 2 : ℝ) ^ n / ((⌈(n : ℝ) * Real.exp T⌉₊ : ℝ) + 1) := by
  have hcount := logSumCenter_count_bound n m T hm hn hT
  have hpow : Real.exp (-(Real.log 2) * m) ≤ (1 / 2 : ℝ) ^ n := by
    have he : Real.exp (-(Real.log 2) * n) = (1 / 2 : ℝ) ^ n := by
      rw [neg_mul, Real.exp_neg, mul_comm, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      simp only [one_div, inv_pow]
    rw [← he]
    apply Real.exp_le_exp.mpr
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hn' : (n : ℝ) ≤ m := by exact_mod_cast hn
    nlinarith
  have hform : Real.exp (-(Real.log 2 + 2) * m) =
      Real.exp (-(Real.log 2) * m) / Real.exp (2 * m) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hform]
  exact div_le_div₀ (by positivity) hpow (by positivity) hcount


theorem exists_balanced_prime_log_sum_center (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (n m : ℕ) (T : ℝ)
    (μ : Fin n → P → ℝ) (good : Fin n → P → Prop)
    (hm : 1 ≤ m) (hn : n ≤ m) (hT : T ≤ m)
    (hlog : ∀ p : P, Real.log (p : ℝ) ≤ Real.exp T)
    (hmass : ∀ i, (1 / 2 : ℝ) ≤ ∑ p, if good i p then μ i p else 0) :
    ∃ c ∈ Finset.Icc (0 : ℤ) ⌈(n : ℝ) * Real.exp T⌉₊,
      Real.exp (-(Real.log 2 + 2) * m) ≤
        ∑ x ∈ balancedTupleSet n good, productPrior μ x *
          logCellProfile ((∑ i, Real.log (x i : ℝ)) - c) := by
  have hscore (x : Fin n → P) : 0 ≤ ∑ i, Real.log (x i : ℝ) ∧
      (∑ i, Real.log (x i : ℝ)) ≤ (⌈(n : ℝ) * Real.exp T⌉₊ : ℝ) := by
    constructor
    · exact Finset.sum_nonneg (fun i _ => Real.log_nonneg
        (by exact_mod_cast (hP (x i) (x i).property).one_lt.le))
    · calc
        _ ≤ ∑ _i : Fin n, Real.exp T := Finset.sum_le_sum (fun i _ => hlog (x i))
        _ = (n : ℝ) * Real.exp T := by simp
        _ ≤ _ := Nat.le_ceil _
  obtain ⟨c, hc, h⟩ := exists_balanced_log_sum_center n μ good
    (fun x => ∑ i, Real.log (x i : ℝ)) ⌈(n : ℝ) * Real.exp T⌉₊
    (1 / 2) (by norm_num) hmass hscore
  exact ⟨c, hc, (halfPower_div_logSumCenters n m T hm hn hT).trans h⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialHalfListWeights.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def initialLogSumWeight {A : Type*} {n : ℕ}
    (value : A → ℕ) (c : ℝ) (x : Fin n → A) : ℝ :=
  logCellProfile ((∑ i, Real.log (value (x i) : ℝ)) - c)

theorem initialLogSumWeight_nonneg {A : Type*} {n : ℕ}
    (value : A → ℕ) (c : ℝ) (x : Fin n → A) :
    0 ≤ initialLogSumWeight value c x := logCellProfile_nonneg _

theorem initialLogSumWeight_le_one {A : Type*} {n : ℕ}
    (value : A → ℕ) (c : ℝ) (x : Fin n → A) :
    initialLogSumWeight value c x ≤ 1 := logCellProfile_le_one _


theorem balancedHalfMass_append {A : Type*} [Fintype A] (b d : ℕ)
    (μ : Fin b → A → ℝ) (ν : Fin d → A → ℝ)
    (goodB : Fin b → A → Prop) (goodD : Fin d → A → Prop)
    (wB : (Fin b → A) → ℝ) (wD : (Fin d → A) → ℝ) :
    (∑ x ∈ balancedTupleSet (b + d) (Fin.append goodB goodD),
      productPrior (Fin.append μ ν) x *
        (wB (fun i => x (i.castAdd d)) * wD (fun i => x (i.natAdd b)))) =
      (∑ x ∈ balancedTupleSet b goodB, productPrior μ x * wB x) *
        ∑ x ∈ balancedTupleSet d goodD, productPrior ν x * wD x := by
  simp only [balancedTupleSet, Finset.sum_filter]
  let e : (Fin b → A) × (Fin d → A) ≃ (Fin (b + d) → A) := Fin.appendEquiv b d
  rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  change (if ∀ i, Fin.append goodB goodD i (Fin.append x y i) then
      productPrior (Fin.append μ ν) (Fin.append x y) *
        (wB (fun i => Fin.append x y (i.castAdd d)) * wD (fun i => Fin.append x y (i.natAdd b)))
      else 0) = _
  simp only [Fin.forall_fin_add, Fin.append_left, Fin.append_right, productPrior_append]
  by_cases hB : ∀ i, goodB i (x i) <;> by_cases hD : ∀ i, goodD i (y i) <;>
    simp [hB, hD]
  ring


theorem balancedHalfMass_log_weights_lower {A : Type*} [Fintype A] (b d m : ℕ)
    (value : A → ℕ) (μ : Fin b → A → ℝ) (ν : Fin d → A → ℝ)
    (goodB : Fin b → A → Prop) (goodD : Fin d → A → Prop)
    (cb cd C : ℝ)
    (hB : Real.exp (-C * m) ≤
      ∑ x ∈ balancedTupleSet b goodB, productPrior μ x * initialLogSumWeight value cb x)
    (hD : Real.exp (-C * m) ≤
      ∑ x ∈ balancedTupleSet d goodD, productPrior ν x * initialLogSumWeight value cd x) :
    Real.exp (-(2 * C) * m) ≤
      ∑ x ∈ balancedTupleSet (b + d) (Fin.append goodB goodD),
        productPrior (Fin.append μ ν) x *
          (initialLogSumWeight value cb (fun i => x (i.castAdd d)) *
            initialLogSumWeight value cd (fun i => x (i.natAdd b))) := by
  rw [balancedHalfMass_append]
  have h := mul_le_mul hB hD (Real.exp_nonneg _) ((Real.exp_nonneg _).trans hB)
  apply le_trans _ h
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  ring_nf
  exact le_refl _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialMixedNormalizer.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

noncomputable def initialHalfNormalizer (b d r : ℕ) (a L g : ℝ) :
    Fin ((b + (d + r)) + 1) → ℝ :=
  Fin.cons (Real.exp (g * L))
    (Fin.append (fun _ : Fin b => (a * L)⁻¹)
      (Fin.append (fun _ : Fin d => (a * L)⁻¹) (fun _ : Fin r => Real.exp (2 * L))))

theorem initialHalfNormalizer_nonneg (b d r : ℕ) (a L g : ℝ)
    (ha : 0 ≤ a) (hL : 0 ≤ L) : ∀ i, 0 ≤ initialHalfNormalizer b d r a L g i := by
  intro i
  refine Fin.cases (Real.exp_nonneg _) (fun j => ?_) i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simpa only [initialHalfNormalizer, Fin.cons_succ, Fin.append_left] using
      inv_nonneg.mpr (mul_nonneg ha hL)
  · refine Fin.addCases (fun t => ?_) (fun t => ?_) j
    · simpa only [initialHalfNormalizer, Fin.cons_succ, Fin.append_right, Fin.append_left] using
        inv_nonneg.mpr (mul_nonneg ha hL)
    · simpa only [initialHalfNormalizer, Fin.cons_succ, Fin.append_right] using
        Real.exp_nonneg (2 * L)

theorem initialHalfNormalizer_prime_bound (P : Finset ℕ) (b d r : ℕ) (a L g : ℝ)
    (μ₀ : P → ℝ) (μb : Fin b → P → ℝ) (μd : Fin d → P → ℝ) (μc : Fin r → P → ℝ)
    (h₀ : ∀ q : P, (q : ℝ) * μ₀ q ≤ Real.exp (g * L))
    (hb : ∀ i (q : P), (q : ℝ) * μb i q ≤ (a * L)⁻¹)
    (hd : ∀ i (q : P), (q : ℝ) * μd i q ≤ (a * L)⁻¹)
    (hc : ∀ i (q : P), (q : ℝ) * μc i q ≤ Real.exp (2 * L)) :
    ∀ i (q : P), (q : ℝ) *
      (Fin.cons μ₀ (Fin.append μb (Fin.append μd μc)) :
        Fin ((b + (d + r)) + 1) → P → ℝ) i q ≤ initialHalfNormalizer b d r a L g i := by
  intro i q
  refine Fin.cases (h₀ q) (fun j => ?_) i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simpa only [initialHalfNormalizer, Fin.cons_succ, Fin.append_left] using hb j q
  · refine Fin.addCases (fun t => ?_) (fun t => ?_) j
    · simpa only [initialHalfNormalizer, Fin.cons_succ, Fin.append_right, Fin.append_left] using hd t q
    · simpa only [initialHalfNormalizer, Fin.cons_succ, Fin.append_right] using hc t q

theorem initialHalfNormalizer_prod (b d r : ℕ) (a L g : ℝ) :
    (∏ i, initialHalfNormalizer b d r a L g i) =
      Real.exp (g * L) * ((a * L)⁻¹) ^ (b + d) * (Real.exp (2 * L)) ^ r := by
  simp only [initialHalfNormalizer, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.prod_univ_add, Fin.append_left, Fin.append_right, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, pow_add]
  ring

theorem initial_mixed_normalizer_identity (b d r : ℕ) (a L g : ℝ)
    (ha : 0 < a) (hL : 0 < L) :
    let C := initialHalfNormalizer b d r a L g
    (∏ i, Fin.append C C i) * (a * L) ^ (2 * (b + d)) =
      Real.exp ((2 * g + 4 * r) * L) := by
  intro C
  have hC : (∏ i, C i) = Real.exp (g * L) * ((a * L)⁻¹) ^ (b + d) *
      (Real.exp (2 * L)) ^ r := initialHalfNormalizer_prod b d r a L g
  have hcancel : ((a * L)⁻¹) ^ (b + d) * (a * L) ^ (b + d) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (mul_pos ha hL).ne', one_pow]
  have hhalf : (∏ i, C i) * (a * L) ^ (b + d) =
      Real.exp (g * L) * (Real.exp (2 * L)) ^ r := by
    rw [hC]
    calc
      _ = (Real.exp (g * L) * (Real.exp (2 * L)) ^ r) *
          (((a * L)⁻¹) ^ (b + d) * (a * L) ^ (b + d)) := by ring
      _ = _ := by rw [hcancel, mul_one]
  calc
    _ = ((∏ i, C i) * (a * L) ^ (b + d)) ^ 2 := by
      rw [Fin.prod_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      rw [show 2 * (b + d) = (b + d) * 2 by omega, pow_mul]
      ring
    _ = (Real.exp (g * L) * (Real.exp (2 * L)) ^ r) ^ 2 := by rw [hhalf]
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring

theorem initial_mixed_normalizer_bound (b d r : ℕ) (a L g : ℝ)
    (ha : 0 < a) (hL : 0 < L) (hcell : (2 * g + 4 * r) * L ≤ 4 * (b + d : ℕ)) :
    let C := initialHalfNormalizer b d r a L g
    (∏ i, Fin.append C C i) * L ^ (2 * (b + d)) ≤
      Real.exp ((4 - 2 * Real.log a) * (b + d : ℕ)) := by
  intro C
  have hid := initial_mixed_normalizer_identity b d r a L g ha hL
  have hpow : a ^ (2 * (b + d)) = Real.exp (((2 * (b + d) : ℕ) : ℝ) * Real.log a) := by
    rw [Real.exp_nat_mul, Real.exp_log ha]
  apply (mul_le_mul_iff_left₀ (pow_pos ha (2 * (b + d)))).mp
  calc
    _ = (∏ i, Fin.append C C i) * (a * L) ^ (2 * (b + d)) := by rw [mul_pow]; ring
    _ = Real.exp ((2 * g + 4 * r) * L) := hid
    _ ≤ Real.exp (4 * (b + d : ℕ)) := Real.exp_le_exp.mpr hcell
    _ = Real.exp ((4 - 2 * Real.log a) * (b + d : ℕ)) * a ^ (2 * (b + d)) := by
      rw [hpow, ← Real.exp_add]
      congr 1
      push_cast
      ring

theorem initial_cell_normalizer_budget (k : ℕ) (hk : 2 ≤ k) (L g : ℝ)
    (hL : 0 ≤ L) (hg : g ≤ 1) (hscale : 4 ≤ (k : ℝ) ^ 4 * L) :
    (2 * g + 4 * (3 + 2 * k : ℕ)) * L ≤ 4 * (spectatorBulkCount k L : ℝ) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk3 : (8 : ℝ) ≤ (k : ℝ) ^ 3 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hk2 3
    norm_num at hh
    exact hh
  have hk4 : 8 * (k : ℝ) ≤ (k : ℝ) ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_right hk3 (show 0 ≤ (k : ℝ) by positivity)]
  have hcoef : 2 * g + 4 * (3 + 2 * k : ℕ) ≤ 2 * (k : ℝ) ^ 4 := by
    push_cast
    nlinarith
  have hprod := mul_le_mul_of_nonneg_right hcoef hL
  have hm := spectatorBulkCount_half k L hscale
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SupportedInitialLogSum.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem exists_supported_log_sum_center {A : Type*} [Fintype A]
    (weight score : A → ℝ) (N : ℕ) (β : ℝ)
    (hmass : β ≤ ∑ a, weight a)
    (hscore : ∀ a, weight a ≠ 0 → 0 ≤ score a ∧ score a ≤ N) :
    ∃ c ∈ Finset.Icc (0 : ℤ) N,
      β / (N + 1) ≤ ∑ a, weight a * logCellProfile (score a - c) := by
  let score' : A → ℝ := fun a => if weight a = 0 then 0 else score a
  have hs (a : A) : 0 ≤ score' a ∧ score' a ≤ N := by
    by_cases ha : weight a = 0
    · simp only [score', ite_eq_left ha]
      exact ⟨le_rfl, Nat.cast_nonneg _⟩
    · simpa only [score', ite_eq_right ha] using hscore a ha
  obtain ⟨c, hc, h⟩ := exists_weighted_log_sum_center weight score' N β hmass hs
  refine ⟨c, hc, ?_⟩
  convert h using 1
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : weight a = 0
  · simp only [ha, zero_mul]
  · simp only [score', ite_eq_right ha]

theorem exists_supported_balanced_log_sum_center {A : Type*} [Fintype A]
    (n : ℕ) (μ : Fin n → A → ℝ) (good : Fin n → A → Prop)
    (score : (Fin n → A) → ℝ) (N : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hmass : ∀ i, δ ≤ ∑ a, if good i a then μ i a else 0)
    (hscore : ∀ x, productPrior μ x ≠ 0 → 0 ≤ score x ∧ score x ≤ N) :
    ∃ c ∈ Finset.Icc (0 : ℤ) N,
      δ ^ n / (N + 1) ≤ ∑ x ∈ balancedTupleSet n good,
        productPrior μ x * logCellProfile (score x - c) := by
  have hb := balancedTupleSet_mass n μ good δ hδ hmass
  have hm : δ ^ n ≤ ∑ x, if ∀ i, good i (x i) then productPrior μ x else 0 := by
    simpa only [balancedTupleSet, Finset.sum_filter] using hb
  obtain ⟨c, hc, h⟩ := exists_supported_log_sum_center
    (fun x => if ∀ i, good i (x i) then productPrior μ x else 0) score N (δ ^ n) hm (by
      intro x hx
      have hprod : productPrior μ x ≠ 0 := by
        intro he
        by_cases hg : ∀ i, good i (x i) <;> simp [hg, he] at hx
      exact hscore x hprod)
  refine ⟨c, hc, ?_⟩
  simpa only [balancedTupleSet, Finset.sum_filter, ite_mul, zero_mul] using h


theorem exists_supported_prime_log_sum_center (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (n m : ℕ) (T : ℝ)
    (μ : Fin n → P → ℝ) (good : Fin n → P → Prop)
    (hm : 1 ≤ m) (hn : n ≤ m) (hT : T ≤ m)
    (hlog : ∀ i (p : P), μ i p ≠ 0 → Real.log (p : ℝ) ≤ Real.exp T)
    (hmass : ∀ i, (1 / 2 : ℝ) ≤ ∑ p, if good i p then μ i p else 0) :
    ∃ c ∈ Finset.Icc (0 : ℤ) ⌈(n : ℝ) * Real.exp T⌉₊,
      Real.exp (-(Real.log 2 + 2) * m) ≤
        ∑ x ∈ balancedTupleSet n good, productPrior μ x *
          logCellProfile ((∑ i, Real.log (x i : ℝ)) - c) := by
  have hscore (x : Fin n → P) (hx : productPrior μ x ≠ 0) :
      0 ≤ ∑ i, Real.log (x i : ℝ) ∧
        (∑ i, Real.log (x i : ℝ)) ≤ (⌈(n : ℝ) * Real.exp T⌉₊ : ℝ) := by
    constructor
    · exact Finset.sum_nonneg fun i _ => Real.log_nonneg
        (by exact_mod_cast (hP (x i) (x i).property).one_lt.le)
    · calc
        _ ≤ ∑ _i : Fin n, Real.exp T := by
          apply Finset.sum_le_sum
          intro i hi
          apply hlog i (x i)
          intro hz
          apply hx
          exact Finset.prod_eq_zero hi hz
        _ = (n : ℝ) * Real.exp T := by simp
        _ ≤ _ := Nat.le_ceil _
  obtain ⟨c, hc, h⟩ := exists_supported_balanced_log_sum_center n μ good
    (fun x => ∑ i, Real.log (x i : ℝ)) ⌈(n : ℝ) * Real.exp T⌉₊
    (1 / 2) (by norm_num) hmass hscore
  exact ⟨c, hc, (halfPower_div_logSumCenters n m T hm hn hT).trans h⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialBalancedCellWeights.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem balancedTupleSet_mass_one {A : Type*} [Fintype A] (n : ℕ)
    (μ : Fin n → A → ℝ) (good : Fin n → A → Prop)
    (hmass : ∀ i, ∑ p, μ i p = 1)
    (hgood : ∀ i p, μ i p ≠ 0 → good i p) :
    1 ≤ ∑ x ∈ balancedTupleSet n good, productPrior μ x := by
  have hi (i : Fin n) : (∑ p, if good i p then μ i p else 0) = 1 := by
    rw [← hmass i]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hg : good i p
    · simp only [ite_eq_left hg]
    · have hz : μ i p = 0 := by contrapose! hg; exact hgood i p hg
      simp only [ite_eq_right hg, hz]
  simpa only [one_pow] using balancedTupleSet_mass n μ good 1 (by norm_num) (fun i => (hi i).ge)


theorem exists_initial_balanced_cell_weights (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (b d r m : ℕ) (Tb Td : ℝ)
    (μb : Fin b → P → ℝ) (μd : Fin d → P → ℝ) (μc : Fin r → P → ℝ)
    (gb : Fin b → P → Prop) (gd : Fin d → P → Prop) (gc : Fin r → P → Prop)
    (hm : 1 ≤ m) (hb : b ≤ m) (hd : d ≤ m) (hTb : Tb ≤ m) (hTd : Td ≤ m)
    (hlogb : ∀ i (p : P), μb i p ≠ 0 → Real.log (p : ℝ) ≤ Real.exp Tb)
    (hlogd : ∀ i (p : P), μd i p ≠ 0 → Real.log (p : ℝ) ≤ Real.exp Td)
    (hmb : ∀ i, (1 / 2 : ℝ) ≤ ∑ p, if gb i p then μb i p else 0)
    (hmd : ∀ i, (1 / 2 : ℝ) ≤ ∑ p, if gd i p then μd i p else 0)
    (hmc : ∀ i, ∑ p, μc i p = 1)
    (hgc : ∀ i p, μc i p ≠ 0 → gc i p) :
    ∃ cb ∈ Finset.Icc (0 : ℤ) ⌈(b : ℝ) * Real.exp Tb⌉₊,
    ∃ cd ∈ Finset.Icc (0 : ℤ) ⌈(d : ℝ) * Real.exp Td⌉₊,
      Real.exp (-(2 * (Real.log 2 + 2)) * m) ≤
        ∑ x ∈ balancedTupleSet (b + (d + r)) (Fin.append gb (Fin.append gd gc)),
          productPrior (Fin.append μb (Fin.append μd μc)) x *
            (initialLogSumWeight (fun p : P => (p : ℕ)) cb (fun i => x (i.castAdd (d + r))) *
              initialLogSumWeight (fun p : P => (p : ℕ)) cd
                (fun i => x ((i.castAdd r).natAdd b))) := by
  obtain ⟨cb, hcb, hbmass⟩ := exists_supported_prime_log_sum_center P hP b m Tb μb gb
    hm hb hTb hlogb hmb
  obtain ⟨cd, hcd, hdmass⟩ := exists_supported_prime_log_sum_center P hP d m Td μd gd
    hm hd hTd hlogd hmd
  refine ⟨cb, hcb, cd, hcd, ?_⟩
  have hcmass := balancedTupleSet_mass_one r μc gc hmc hgc
  let Bmass := ∑ x ∈ balancedTupleSet b gb, productPrior μb x *
    initialLogSumWeight (fun p : P => (p : ℕ)) cb x
  let Dmass := ∑ x ∈ balancedTupleSet d gd, productPrior μd x *
    initialLogSumWeight (fun p : P => (p : ℕ)) cd x
  let Cmass := ∑ x ∈ balancedTupleSet r gc, productPrior μc x
  change Real.exp (-(Real.log 2 + 2) * m) ≤ Bmass at hbmass
  change Real.exp (-(Real.log 2 + 2) * m) ≤ Dmass at hdmass
  change 1 ≤ Cmass at hcmass
  have hCD := balancedHalfMass_append d r μd μc gd gc
    (initialLogSumWeight (fun p : P => (p : ℕ)) cd) (fun _ => 1)
  simp only [mul_one] at hCD
  have hfull := balancedHalfMass_append b (d + r) μb (Fin.append μd μc) gb (Fin.append gd gc)
    (initialLogSumWeight (fun p : P => (p : ℕ)) cb)
    (fun y => initialLogSumWeight (fun p : P => (p : ℕ)) cd (fun i => y (i.castAdd r)))
  rw [hCD] at hfull
  rw [hfull]
  change Real.exp (-(2 * (Real.log 2 + 2)) * m) ≤ Bmass * (Dmass * Cmass)
  have hb0 : 0 ≤ Bmass := (Real.exp_nonneg _).trans hbmass
  have hd0 : 0 ≤ Dmass := (Real.exp_nonneg _).trans hdmass
  calc
    _ = Real.exp (-(Real.log 2 + 2) * m) * Real.exp (-(Real.log 2 + 2) * m) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ Bmass * Dmass := mul_le_mul hbmass hdmass (Real.exp_nonneg _) hb0
    _ ≤ Bmass * (Dmass * Cmass) := by nlinarith [mul_nonneg hb0 hd0]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FixedInitialCutoffMass.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators


theorem initial_balanced_cell_mass_at (P : Finset ℕ) (b d r m : ℕ)
    (μb : Fin b → P → ℝ) (μd : Fin d → P → ℝ) (μc : Fin r → P → ℝ)
    (gb : Fin b → P → Prop) (gd : Fin d → P → Prop) (gc : Fin r → P → Prop)
    (cb cd : ℝ)
    (hB : Real.exp (-(Real.log 2 + 2) * m) ≤
      ∑ x ∈ balancedTupleSet b gb, productPrior μb x *
        initialLogSumWeight (fun p : P => (p : ℕ)) cb x)
    (hD : Real.exp (-(Real.log 2 + 2) * m) ≤
      ∑ x ∈ balancedTupleSet d gd, productPrior μd x *
        initialLogSumWeight (fun p : P => (p : ℕ)) cd x)
    (hmc : ∀ i, ∑ p, μc i p = 1)
    (hgc : ∀ i p, μc i p ≠ 0 → gc i p) :
    Real.exp (-(2 * (Real.log 2 + 2)) * m) ≤
      ∑ x ∈ balancedTupleSet (b + (d + r)) (Fin.append gb (Fin.append gd gc)),
        productPrior (Fin.append μb (Fin.append μd μc)) x *
          (initialLogSumWeight (fun p : P => (p : ℕ)) cb (fun i => x (i.castAdd (d + r))) *
            initialLogSumWeight (fun p : P => (p : ℕ)) cd
              (fun i => x ((i.castAdd r).natAdd b))) := by
  have hcmass := balancedTupleSet_mass_one r μc gc hmc hgc
  let Bmass := ∑ x ∈ balancedTupleSet b gb, productPrior μb x *
    initialLogSumWeight (fun p : P => (p : ℕ)) cb x
  let Dmass := ∑ x ∈ balancedTupleSet d gd, productPrior μd x *
    initialLogSumWeight (fun p : P => (p : ℕ)) cd x
  let Cmass := ∑ x ∈ balancedTupleSet r gc, productPrior μc x
  change Real.exp (-(Real.log 2 + 2) * m) ≤ Bmass at hB
  change Real.exp (-(Real.log 2 + 2) * m) ≤ Dmass at hD
  change 1 ≤ Cmass at hcmass
  have hCD := balancedHalfMass_append d r μd μc gd gc
    (initialLogSumWeight (fun p : P => (p : ℕ)) cd) (fun _ => 1)
  simp only [mul_one] at hCD
  have hfull := balancedHalfMass_append b (d + r) μb (Fin.append μd μc) gb (Fin.append gd gc)
    (initialLogSumWeight (fun p : P => (p : ℕ)) cb)
    (fun y => initialLogSumWeight (fun p : P => (p : ℕ)) cd (fun i => y (i.castAdd r)))
  rw [hCD] at hfull
  rw [hfull]
  change Real.exp (-(2 * (Real.log 2 + 2)) * m) ≤ Bmass * (Dmass * Cmass)
  have hb0 : 0 ≤ Bmass := (Real.exp_nonneg _).trans hB
  have hd0 : 0 ≤ Dmass := (Real.exp_nonneg _).trans hD
  calc
    _ = Real.exp (-(Real.log 2 + 2) * m) * Real.exp (-(Real.log 2 + 2) * m) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ Bmass * Dmass := mul_le_mul hB hD (Real.exp_nonneg _) hb0
    _ ≤ Bmass * (Dmass * Cmass) := by nlinarith [mul_nonneg hb0 hd0]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/HarmonicPriorAtomDecay.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter


theorem eventual_primeSubsetPrior_atom_decay (H z α c : ℝ)
    (hH : 0 ≤ H) (hz : 0 ≤ z) (hα : 0 < α) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (m : ℝ) (P Q : Finset ℕ),
      0 ≤ m → m ≤ z * L →
      (∑ q ∈ Q, (q : ℝ)⁻¹)⁻¹ ≤ Real.exp (H * (1 + m)) →
      (∀ q ∈ Q, Real.exp (c * Real.exp (α * L)) ≤ (q : ℝ)) →
      ∀ p : P, primeSubsetPrior P Q p ≤ Real.exp (-(c / 2) * Real.exp (α * L)) := by
  filter_upwards [eventual_polynomial_log_budget H z α (c / 2) 1 hH hz hα (by positivity)]
    with L hL m P Q hm hmL hmass hmin p
  have hh := primeSubsetPrior_le_lower_endpoint P Q (Real.exp (c * Real.exp (α * L)))
    (Real.exp_pos _) hmin p
  apply hh.trans
  calc
    _ ≤ Real.exp (H * (1 + m)) * (Real.exp (c * Real.exp (α * L)))⁻¹ :=
      mul_le_mul_of_nonneg_right hmass (by positivity)
    _ = Real.exp (H * (1 + m) - c * Real.exp (α * L)) := by
      rw [Real.exp_sub, div_eq_mul_inv]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have he := hL m hm hmL
      simp only [pow_one] at he
      linarith


theorem eventual_prime_prior_guard_decay (H z α c : ℝ)
    (hH : 0 ≤ H) (hz : 0 ≤ z) (hα : 0 < α) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ m atom ratio : ℝ,
      0 ≤ m → m ≤ z * L → 0 ≤ atom →
      atom ≤ Real.exp (-c * Real.exp (α * L)) →
      ratio ≤ Real.exp (H * (1 + m)) →
      atom + ratio * atom ≤ Real.exp (-(c / 2) * Real.exp (α * L)) := by
  filter_upwards [eventual_diagonal_atom_error H z α c 1 hH hz hα hc]
    with L hL m atom ratio hm hmL hatom hatomhi hratio
  have he : 1 ≤ Real.exp (H * (1 + m)) := Real.one_le_exp (by positivity)
  calc
    atom + ratio * atom ≤
        Real.exp (H * (1 + m)) * atom + Real.exp (H * (1 + m)) * atom :=
      (add_le_add) (le_mul_of_one_le_left hatom he) (mul_le_mul_of_nonneg_right hratio hatom)
    _ ≤ 2 * (Real.exp (H * (1 + m)) * Real.exp (-c * Real.exp (α * L))) := by
      have hh := mul_le_mul_of_nonneg_left hatomhi (Real.exp_nonneg (H * (1 + m)))
      linarith
    _ = 2 * Real.exp (H * (1 + m) - c * Real.exp (α * L)) := by
      rw [← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := by simpa only [pow_one] using hL m hm hmL

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledMatchedCodeSplit.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical


theorem scheduledMatchedGraph_changed_code_split {I : Type*} (role : I → CopyScheduleRole)
    (pivot : ℕ → I) (n : ℕ) (e : Equiv.Perm (CopyScheduleH role (n + 1)))
    (small large : Fin (n + 1) → I)
    (hsmall : ∀ j, role (small j) = .anchor j) (hlarge : ∀ j, role (large j) = .anchor j)
    (hp : ∀ k < n + 1, role (pivot k) = .pivot k)
    (i i' : I) (hi : role i = .word) (hi' : role i' = .word)
    (t t' : Fin (n + 1) → Bool) (h : CopyScheduleH role (n + 1))
    (hh : h.val = copySchedulePath (n + 1) t i)
    (hh' : (e.symm h).val = copySchedulePath (n + 1) t' i')
    (hcode : finiteAnchorCode (fun _ => 1) t ≠ finiteAnchorCode (fun _ => 1) t') :
    ∃ (j : Fin (n + 1)) (b : Bool),
      let a := scheduledPastAnchor role n (small j) j (hsmall j) b
      let a' := scheduledPastAnchor role n (large j) j (hlarge j) b
      let G := scheduledMatchedGraph role pivot (n + 1) e
      ((G (.inr a) (.inl h) = 2 ∨ G (.inr a) (.inl h) = -2) ∧ G (.inl h) (.inr a) = 0) ∨
      ((G (.inl h) (.inr a') = 2 ∨ G (.inl h) (.inr a') = -2) ∧ G (.inr a') (.inl h) = 0) := by
  obtain ⟨j, b, hj⟩ := distinct_anchor_code_entry (fun _ => 1) t t' hcode
  have hs (u : Fin (n + 1) → Bool) : finalCopyParity u = 1 ∨ finalCopyParity u = -1 :=
    copyPathParity_sign (finiteCopyPath u) (n + 1)
  have hsign (u : Fin (n + 1) → Bool) :
      anchorCodeEntry (fun _ => 1) u j b = 1 ∨ anchorCodeEntry (fun _ => 1) u j b = -1 :=
    anchorCodeEntry_sign (fun _ => 1) (fun _ => Or.inl rfl) u j b
  have hsep (a : I) (ha : role a = .anchor j) :
      (∀ k < n + 1, a ≠ pivot k) ∧ a ≠ i ∧ a ≠ i' := by
    constructor
    · intro k hk he
      have he' := congrArg role he
      rw [ha, hp k hk] at he'
      cases he'
    · constructor
      · intro he
        have he' := congrArg role he
        rw [ha, hi] at he'
        cases he'
      · intro he
        have he' := congrArg role he
        rw [ha, hi'] at he'
        cases he'
  have hip : ∀ k < n + 1, i ≠ pivot k := by
    intro k hk he
    have he' := congrArg role he
    rw [hi, hp k hk] at he'
    cases he'
  have hi'p : ∀ k < n + 1, i' ≠ pivot k := by
    intro k hk he
    have he' := congrArg role he
    rw [hi', hp k hk] at he'
    cases he'
  have hsf := scheduledMatchedGraph_anchor_word role pivot n e (small j) i i' j (hsmall j) b
    (hsep _ (hsmall j)).1 (hsep _ (hsmall j)).2.1 (hsep _ (hsmall j)).2.2 t t' h hh hh'
  have hsr := scheduledMatchedGraph_word_anchor role pivot n e (small j) i i' j (hsmall j) b
    hip hi'p (hsep _ (hsmall j)).2.1.symm (hsep _ (hsmall j)).2.2.symm t t' h hh hh'
  have hlf := scheduledMatchedGraph_anchor_word role pivot n e (large j) i i' j (hlarge j) b
    (hsep _ (hlarge j)).1 (hsep _ (hlarge j)).2.1 (hsep _ (hlarge j)).2.2 t t' h hh hh'
  have hlr := scheduledMatchedGraph_word_anchor role pivot n e (large j) i i' j (hlarge j) b
    hip hi'p (hsep _ (hlarge j)).2.1.symm (hsep _ (hlarge j)).2.2.symm t t' h hh hh'
  refine ⟨j, b, ?_⟩
  dsimp only
  rcases changed_anchor_code_one_sided _ _ _ _ (hs t) (hs t') (hsign t) (hsign t') hj with hf | hr
  · apply Or.inl
    rw [hsf, hsr]
    exact hf
  · apply Or.inr
    rw [hlr, hlf]
    exact ⟨hr.2, hr.1⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialLogSumScale.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter

theorem eventually_logSumCenter_negligible (k : ℕ) (a b ε : ℝ)
    (ha : 0 ≤ a) (hab : a < b) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, n ≤ spectatorBulkCount k L →
      (⌈(n : ℝ) * Real.exp (a * L)⌉₊ : ℝ) ≤ ε * Real.exp (b * L) := by
  filter_upwards [eventual_polynomial_log_budget 1 ((k : ℝ) ^ 4) (b - a) ε 1
    (by norm_num) (by positivity) (sub_pos.mpr hab) hε,
    eventually_ge_atTop (0 : ℝ)] with L hp hL n hn
  have hm : (spectatorBulkCount k L : ℝ) ≤ (k : ℝ) ^ 4 * L :=
    spectatorBulkCount_upper k L hL
  have hn' : (n : ℝ) ≤ spectatorBulkCount k L := by exact_mod_cast hn
  have he : 1 ≤ Real.exp (a * L) := Real.one_le_exp (mul_nonneg ha hL)
  have hc := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) * Real.exp (a * L) by positivity)
  have hp' : 1 + (spectatorBulkCount k L : ℝ) ≤ ε * Real.exp ((b - a) * L) := by
    simpa only [pow_one, one_mul] using hp (spectatorBulkCount k L) (by positivity) hm
  calc
    _ ≤ (n : ℝ) * Real.exp (a * L) + 1 := hc.le
    _ ≤ (1 + (spectatorBulkCount k L : ℝ)) * Real.exp (a * L) := by
      nlinarith [mul_le_mul_of_nonneg_right hn' (Real.exp_nonneg (a * L))]
    _ ≤ (ε * Real.exp ((b - a) * L)) * Real.exp (a * L) :=
      mul_le_mul_of_nonneg_right hp' (Real.exp_nonneg _)
    _ = ε * Real.exp (b * L) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

theorem initialLogSumWeight_support {A : Type*} {n : ℕ}
    (value : A → ℕ) (c : ℝ) (x : Fin n → A)
    (h : initialLogSumWeight value c x ≠ 0) :
    |(∑ i, Real.log (value (x i) : ℝ)) - c| < 1 := by
  by_contra hn
  exact h (logCellProfile_zero_outside _ (le_of_not_gt hn))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/RepeatFactorBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators Classical

theorem doubledRole_normalizers {k m : ℕ} (Q : Fin k → Finset ℕ) (R : Fin m → Finset ℕ) :
    (∏ i, (∑ p ∈ Fin.append (Fin.append Q R) (Fin.append Q R) i, (p : ℝ)⁻¹)⁻¹) =
      (∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) ^ 2 *
        (∏ i, (∑ p ∈ R i, (p : ℝ)⁻¹)⁻¹) ^ 2 := by
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  ring

theorem bulk_top_normalizers {m c : ℕ} (B T : Finset ℕ) (R : Fin c → Finset ℕ) :
    (∏ i, (∑ p ∈ Fin.append
      (Fin.append (Fin.append (fun _ : Fin m => B) (fun _ : Fin 1 => T)) R)
      (Fin.append (Fin.append (fun _ : Fin m => B) (fun _ : Fin 1 => T)) R) i,
        (p : ℝ)⁻¹)⁻¹) =
      ((∑ p ∈ B, (p : ℝ)⁻¹)⁻¹) ^ (2 * m) *
        ((∑ p ∈ T, (p : ℝ)⁻¹)⁻¹) ^ 2 *
        (∏ i, (∑ p ∈ R i, (p : ℝ)⁻¹)⁻¹) ^ 2 := by
  rw [doubledRole_normalizers]
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, pow_one]
  ring

theorem bulk_top_normalizers_le {m c : ℕ} (B T : Finset ℕ) (R : Fin c → Finset ℕ)
    (L a b J : ℝ) (hL : 0 < L) (ha : 0 < a) (hb : 0 < b)
    (hB : a * L ≤ ∑ p ∈ B, (p : ℝ)⁻¹)
    (hT : b ≤ ∑ p ∈ T, (p : ℝ)⁻¹)
    (hR : ∀ i, Real.exp (-J) ≤ ∑ p ∈ R i, (p : ℝ)⁻¹) :
    (∏ i, (∑ p ∈ Fin.append
      (Fin.append (Fin.append (fun _ : Fin m => B) (fun _ : Fin 1 => T)) R)
      (Fin.append (Fin.append (fun _ : Fin m => B) (fun _ : Fin 1 => T)) R) i,
        (p : ℝ)⁻¹)⁻¹) ≤
      (a * L)⁻¹ ^ (2 * m) * b⁻¹ ^ 2 * Real.exp (2 * c * J) := by
  rw [bulk_top_normalizers]
  have hbi : (∑ p ∈ B, (p : ℝ)⁻¹)⁻¹ ≤ (a * L)⁻¹ :=
    inv_anti₀ (mul_pos ha hL) hB
  have hti : (∑ p ∈ T, (p : ℝ)⁻¹)⁻¹ ≤ b⁻¹ := inv_anti₀ hb hT
  have hri : (∏ i, (∑ p ∈ R i, (p : ℝ)⁻¹)⁻¹) ≤ Real.exp (c * J) := by
    calc
      _ ≤ ∏ _i : Fin c, Real.exp J := by
        apply Finset.prod_le_prod₀ (fun i _ => by positivity)
        intro i _
        have h := inv_anti₀ (Real.exp_pos (-J)) (hR i)
        simpa only [Real.exp_neg, inv_inv] using h
      _ = _ := by simp [← Real.exp_nat_mul, mul_comm]
  have hn : 0 ≤ ∏ i, (∑ p ∈ R i, (p : ℝ)⁻¹)⁻¹ := by positivity
  calc
    _ ≤ (a * L)⁻¹ ^ (2 * m) * b⁻¹ ^ 2 * (Real.exp (c * J)) ^ 2 := by
      gcongr
    _ = _ := by rw [← Real.exp_nat_mul]; congr 2; ring

theorem repeated_positions_power (m b : ℕ) (L z : ℝ) (hL : 0 < L)
    (hn : ((2 * m + b : ℕ) : ℝ) ≤ z * L) :
    L⁻¹ ^ (2 * m) * ((2 * m + b : ℕ) : ℝ) ^ (2 * m + b) ≤
      z ^ (2 * m) * ((2 * m + b : ℕ) : ℝ) ^ b := by
  have hn0 : (0 : ℝ) ≤ (2 * m + b : ℕ) := Nat.cast_nonneg _
  have hz : 0 ≤ z := by nlinarith
  have hr : ((2 * m + b : ℕ) : ℝ) / L ≤ z := (div_le_iff₀ hL).mpr hn
  calc
    _ = (((2 * m + b : ℕ) : ℝ) / L) ^ (2 * m) * ((2 * m + b : ℕ) : ℝ) ^ b := by
      rw [pow_add, div_pow, div_eq_mul_inv]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr _) (by positivity)

theorem eventual_fixed_role_cost (b : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ((2 * m + b : ℕ) : ℝ) ^ b ≤ Real.exp (ε * m) := by
  have ht : Tendsto (fun x : ℝ => (2 * x + b) ^ b / Real.exp (ε * x)) atTop (nhds 0) := by
    have hp := (isLittleO_pow_exp_pos_mul_atTop b (div_pos hε (by norm_num : (0 : ℝ) < 2))).tendsto_div_nhds_zero
    have hc := hp.comp (tendsto_atTop_add_const_right _ (b : ℝ) (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
    have he : ∀ x : ℝ, (2 * x + b) ^ b / Real.exp (ε * x) =
        Real.exp (ε / 2 * b) * ((2 * x + b) ^ b / Real.exp (ε / 2 * (2 * x + b))) := by
      intro x
      rw [show ε / 2 * (2 * x + b) = ε * x + ε / 2 * b by ring, Real.exp_add]
      field_simp
    simpa only [he, mul_zero, Function.comp_apply, id_eq] using hc.const_mul (Real.exp (ε / 2 * b))
  have hn := ht.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hn.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with m hm
  have h := (div_le_iff₀ (Real.exp_pos (ε * m))).mp hm
  simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, one_mul] using h

theorem eventual_repeat_multiplicity_cost (b : ℕ) (a z : ℝ) (ha : 0 < a) (hz : 0 < z) :
    ∀ᶠ m : ℕ in atTop, ∀ L : ℝ, 0 < L → (m : ℝ) ≤ z * L → b ≤ m →
      (a * L)⁻¹ ^ (2 * m) * ((2 * m + b : ℕ) : ℝ) ^ (2 * m + b) ≤
        Real.exp ((2 * Real.log (3 * z / a) + 1) * m) := by
  filter_upwards [eventual_fixed_role_cost b 1 (by norm_num)] with m hm L hL hmL hbm
  have hnr : ((2 * m + b : ℕ) : ℝ) ≤ 3 * z * L := by
    have hb : (b : ℝ) ≤ m := by exact_mod_cast hbm
    push_cast
    nlinarith
  have hp := repeated_positions_power m b L (3 * z) hL hnr
  have hb := mul_le_mul_of_nonneg_left hp (show 0 ≤ (a⁻¹ : ℝ) ^ (2 * m) by positivity)
  have hpow : (3 * z / a) ^ (2 * m) = Real.exp (((2 * m : ℕ) : ℝ) * Real.log (3 * z / a)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
  calc
    _ = a⁻¹ ^ (2 * m) * (L⁻¹ ^ (2 * m) * ((2 * m + b : ℕ) : ℝ) ^ (2 * m + b)) := by
      rw [mul_inv, mul_pow]
      ring
    _ ≤ a⁻¹ ^ (2 * m) * ((3 * z) ^ (2 * m) * ((2 * m + b : ℕ) : ℝ) ^ b) := hb
    _ = (3 * z / a) ^ (2 * m) * ((2 * m + b : ℕ) : ℝ) ^ b := by
      rw [div_eq_mul_inv, mul_pow]
      ring
    _ ≤ (3 * z / a) ^ (2 * m) * Real.exp (1 * m) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by rw [hpow, ← Real.exp_add]; congr 1; push_cast; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialRepeatRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators FourierTransform SchwartzMap Classical

theorem eventual_wordRepeatFactor_bound (c : ℕ) (a b z A C : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (ψ : 𝓢(ℝ, ℂ)) :
    ∀ᶠ m : ℕ in atTop, ∀ (L J D : ℝ), 0 < L →
      (m : ℝ) ≤ z * L → z * L ≤ 2 * m →
      ∀ (P B T : Finset ℕ) (R : Fin c → Finset ℕ),
      a * L ≤ ∑ p ∈ B, (p : ℝ)⁻¹ → b ≤ ∑ p ∈ T, (p : ℝ)⁻¹ →
      (∀ i, Real.exp (-J) ≤ ∑ p ∈ R i, (p : ℝ)⁻¹) → J ≤ A * L →
      (∑ p : P, (p : ℝ)⁻¹) ≤ C * L →
      wordRepeatFactor P (Fin.append (fun _ : Fin m => B) (fun _ : Fin 1 => T)) R ψ D ≤
        Real.exp ((2 * Real.log (3 * z / a) + 2 + (4 * c * A + 2 * C) / z) * m - D / 2) := by
  have hcst := (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
    (‖𝓕 ψ 0‖ * b⁻¹ ^ 2)
  filter_upwards [eventual_repeat_multiplicity_cost (2 + 2 * c) a z ha hz,
    eventually_ge_atTop (2 + 2 * c), hcst] with m hm hmc hconst L J D hL hmL hLm P B T R hB hT hR hJ hP
  change ‖𝓕 ψ 0‖ * b⁻¹ ^ 2 ≤ Real.exp (m : ℝ) at hconst
  have hnorm := bulk_top_normalizers_le (m := m) B T R L a b J hL ha hb hB hT hR
  have hmult := hm L hL hmL hmc
  have hn : (m + 1 + c) + (m + 1 + c) = 2 * m + (2 + 2 * c) := by omega
  have hmass : 2 * c * J + (∑ p : P, (p : ℝ)⁻¹) ≤ ((4 * c * A + 2 * C) / z) * m := by
    have h₁ := mul_le_mul_of_nonneg_left hJ (show 0 ≤ (2 : ℝ) * c by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hLm (show 0 ≤ 2 * c * A + C by positivity)
    have hz' : (2 * c * A + C) * L ≤ ((4 * c * A + 2 * C) * m) / z := by
      apply (le_div_iff₀ hz).mpr
      nlinarith
    rw [div_mul_eq_mul_div]
    linarith
  unfold wordRepeatFactor
  have hpow : (((m + 1 + c) + (m + 1 + c) : ℕ) : ℝ) ^ ((m + 1 + c) + (m + 1 + c)) =
      ((2 * m + (2 + 2 * c) : ℕ) : ℝ) ^ (2 * m + (2 + 2 * c)) := by rw [hn]
  rw [hpow]
  calc
    _ ≤ ‖𝓕 ψ 0‖ * ((a * L)⁻¹ ^ (2 * m) * b⁻¹ ^ 2 * Real.exp (2 * c * J)) *
        ((2 * m + (2 + 2 * c) : ℕ) : ℝ) ^ (2 * m + (2 + 2 * c)) *
        Real.exp ((∑ p : P, (p : ℝ)⁻¹) - D / 2) := by
      gcongr
    _ = (‖𝓕 ψ 0‖ * b⁻¹ ^ 2) *
        ((a * L)⁻¹ ^ (2 * m) * ((2 * m + (2 + 2 * c) : ℕ) : ℝ) ^ (2 * m + (2 + 2 * c))) *
        Real.exp (2 * c * J + (∑ p : P, (p : ℝ)⁻¹) - D / 2) := by
      simp only [Real.exp_sub, Real.exp_add]
      ring
    _ ≤ Real.exp (m : ℝ) * Real.exp ((2 * Real.log (3 * z / a) + 1) * m) *
        Real.exp (((4 * c * A + 2 * C) / z) * m - D / 2) := by
      gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialEndpointRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter

theorem eventual_endpoint_statistic_rate (r : ℕ) (c δ γ A B : ℝ)
    (hc : 0 < c) (hδ : 0 < δ) (hγ : 0 < γ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∀ᶠ m : ℕ in atTop, ∀ (L u K : ℝ), L ≤ 2 * m → 0 < K →
      Real.exp (-A * L) ≤ u → K ≤ Real.exp (B * L) →
      Real.exp (-(2 * (A + 3 * B) - 2 * Real.log δ + 1) * m) ≤
        u / K * (c * (δ ^ (m + 1) / K) ^ 2 * γ ^ (2 * r)) := by
  have hfixed : 0 < c * δ ^ 2 * γ ^ (2 * r) := by positivity
  have hp := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_le_const hfixed
  filter_upwards [hp] with m hm L u K hL hK hu hbin
  change Real.exp (-(m : ℝ)) ≤ c * δ ^ 2 * γ ^ (2 * r) at hm
  have hu0 : 0 < u := (Real.exp_pos _).trans_le hu
  have hki : Real.exp (-B * L) ≤ K⁻¹ := by
    have h := inv_anti₀ hK hbin
    simpa only [Real.exp_neg, neg_mul] using h
  have hδpow : δ ^ (2 * m) = Real.exp (((2 * m : ℕ) : ℝ) * Real.log δ) := by
    rw [Real.exp_nat_mul, Real.exp_log hδ]
  have hform : u / K * (c * (δ ^ (m + 1) / K) ^ 2 * γ ^ (2 * r)) =
      u * (K⁻¹) ^ 3 * (c * δ ^ 2 * γ ^ (2 * r)) * δ ^ (2 * m) := by
    rw [pow_add, pow_one, show 2 * m = m * 2 by omega, pow_mul]
    simp only [div_eq_mul_inv]
    ring
  rw [hform, hδpow]
  calc
    _ ≤ Real.exp (-A * L) * (Real.exp (-B * L)) ^ 3 *
        Real.exp (-(m : ℝ)) * Real.exp (((2 * m : ℕ) : ℝ) * Real.log δ) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith
    _ ≤ u * (K⁻¹) ^ 3 * (c * δ ^ 2 * γ ^ (2 * r)) *
        Real.exp (((2 * m : ℕ) : ℝ) * Real.log δ) := by
      gcongr

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialGapRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators

theorem initial_repeat_coefficient (a z A C : ℝ) (c : ℕ)
    (ha : 0 < a) (hz : 1 ≤ z) (hC : 0 ≤ C) (hc : 4 * c * A ≤ z) :
    2 * Real.log (3 * z / a) + 2 + (4 * c * A + 2 * C) / z ≤
      2 * Real.log z + (2 * Real.log (3 / a) + 3 + 2 * C) := by
  have hz0 : 0 < z := by linarith
  have hr : (4 * c * A + 2 * C) / z ≤ 1 + 2 * C := by
    apply (div_le_iff₀ hz0).mpr
    nlinarith
  have he : 3 * z / a = (3 / a) * z := by ring
  rw [he, Real.log_mul (by positivity) hz0.ne']
  linarith

theorem initial_gap_rate (r K B₀ B_D z E : ℝ) (m : ℕ)
    (hz : 1 ≤ z) (hr : r ≤ 2 * Real.log z + K)
    (hE : E / 2 ≤ m) (hB : 2 * (K + B₀ + 2) ≤ B_D) :
    Real.exp (r * m - ((B_D + 20 * Real.log z) * m - E) / 2) ≤
      Real.exp (-(B₀ + 1) * m) := by
  apply Real.exp_le_exp.mpr
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hlog : 0 ≤ Real.log z := Real.log_nonneg hz
  have h₁ := mul_le_mul_of_nonneg_right hr hm0
  have h₂ := mul_le_mul_of_nonneg_right hB hm0
  nlinarith [mul_nonneg hlog hm0]

theorem exp_extra_unit_le_half (B : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    Real.exp (-(B + 1) * m) ≤ Real.exp (-B * m) / 2 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have he : (2 : ℝ) ≤ Real.exp (m : ℝ) := by
    linarith [Real.add_one_le_exp (m : ℝ)]
  have hi : (Real.exp (m : ℝ))⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he
  calc
    _ = Real.exp (-B * m) * (Real.exp (m : ℝ))⁻¹ := by
      rw [show -(B + 1) * (m : ℝ) = -B * m + -(m : ℝ) by ring, Real.exp_add, Real.exp_neg]
    _ ≤ Real.exp (-B * m) * (2 : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le
    _ = _ := by ring

theorem initial_amplitude_uniform_lower (η : ℂ) (S R B : ℝ) (m : ℕ)
    (hm : 1 ≤ m) (hmain : Real.exp (-B * m) ≤ S)
    (herr : R ≤ Real.exp (-(B + 1) * m)) (hη : S - R ≤ ‖η‖) :
    Real.exp (-(B + 1) * m) ≤ ‖η‖ := by
  have hh := exp_extra_unit_le_half B m hm
  linarith

theorem eventually_bulkCount (z : ℝ) (hz : 0 < z) (F : ℕ → Prop)
    (hF : ∀ᶠ m : ℕ in atTop, F m) :
    ∀ᶠ L : ℝ in atTop, F ⌊z * L⌋₊ := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp hF
  filter_upwards [eventually_ge_atTop ((M : ℝ) / z)] with L hL
  apply hM
  apply Nat.le_floor
  simpa only [mul_comm] using (div_le_iff₀ hz).mp hL

theorem eventually_bulkCount_bounds (z : ℝ) (hz : 0 < z) :
    ∀ᶠ L : ℝ in atTop, 0 < L ∧ 1 ≤ ⌊z * L⌋₊ ∧
      (⌊z * L⌋₊ : ℝ) ≤ z * L ∧ z * L ≤ 2 * ⌊z * L⌋₊ := by
  filter_upwards [eventually_ge_atTop (2 / z)] with L hL
  have h₂ : (2 : ℝ) ≤ z * L := by simpa only [mul_comm] using (div_le_iff₀ hz).mp hL
  have hLp : 0 < L := (div_pos (by norm_num : (0 : ℝ) < 2) hz).trans_le hL
  have hm : 1 ≤ ⌊z * L⌋₊ := (Nat.one_le_floor_iff (z * L)).mpr (by linarith)
  have hm' : (1 : ℝ) ≤ ⌊z * L⌋₊ := by exact_mod_cast hm
  exact ⟨hLp, hm, Nat.floor_le (by positivity), by linarith [Nat.lt_floor_add_one (z * L)]⟩

end Ostmann

end OAI

end
