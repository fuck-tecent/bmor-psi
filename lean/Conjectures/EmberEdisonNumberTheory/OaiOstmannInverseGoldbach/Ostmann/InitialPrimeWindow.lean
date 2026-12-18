import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ClosedQuadraticBand
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MertensShortBlockMass
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TailBroadPriorBalance
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialSelectedPrior
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOriginalPrimeStatisticBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BalancedHalfInitialStatistic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternLogPrimeObservableCost
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TailPairDeletion
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicRepeatedMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RangedComplexityBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedFinalComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LeafFrequencyBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialGapRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotRatioPair
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingTemplateSymmetrizedDiagonal
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeProductParameterBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothGiantLiveSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RepeatRemovalAsymptotics
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedAnchorBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PivotLossBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseIntegerExpansion

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/DyadicHarmonicBias.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators Classical

noncomputable def harmonicQuadraticBias (A : Set ℕ) (N p : ℕ) : ℝ :=
  maximalQuadraticBias (tailSupport A N p) p / p

noncomputable def iteratedLogPrimeBand (α β L : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊Real.exp (Real.exp (β * L))⌋₊).filter
    (fun p => Real.exp (α * L) ≤ Real.log (p : ℝ))

noncomputable def harmonicQuadraticBandMass (A : Set ℕ) (N : ℕ) (α β L : ℝ) : ℝ :=
  ∑ p ∈ iteratedLogPrimeBand α β L, harmonicQuadraticBias A N p

theorem harmonicQuadraticBias_nonneg (A : Set ℕ) (N p : ℕ) :
    0 ≤ harmonicQuadraticBias A N p := div_nonneg (maximalQuadraticBias_nonneg _ _) (Nat.cast_nonneg _)

theorem harmonicQuadratic_closedBand_le (A : Set ℕ) (N : ℕ) (T ε : ℝ)
    (hT : 0 < T) (hbound : closedQuadraticBandMass A N T ≤ ε * T) :
    (∑ p ∈ closedLogPrimeBand T, harmonicQuadraticBias A N p) ≤ ε := by
  have hterm (p : ℕ) (hp : p ∈ closedLogPrimeBand T) :
      harmonicQuadraticBias A N p ≤
        ((Real.log (p : ℝ) / p) * maximalQuadraticBias (tailSupport A N p) p) / T := by
    apply (le_div_iff₀ hT).mpr
    have hh := (mem_closedLogPrimeBand_iff T p).mp hp
    have hb := mul_le_mul_of_nonneg_right hh.2.1
      (harmonicQuadraticBias_nonneg A N p)
    dsimp [harmonicQuadraticBias] at *
    convert hb using 1 <;> ring
  calc
    _ ≤ ∑ p ∈ closedLogPrimeBand T,
        ((Real.log (p : ℝ) / p) * maximalQuadraticBias (tailSupport A N p) p) / T :=
      Finset.sum_le_sum hterm
    _ = closedQuadraticBandMass A N T / T := by rw [← Finset.sum_div]; rfl
    _ ≤ (ε * T) / T := div_le_div_of_nonneg_right hbound hT.le
    _ = ε := mul_div_cancel_right₀ ε hT.ne'

theorem exists_dyadic_cover (X u : ℝ) (n : ℕ) (hX : 0 < X) (hlo : X ≤ u)
    (hhi : u ≤ (2 : ℝ) ^ n * X) :
    ∃ j ≤ n, (2 : ℝ) ^ j * X ≤ u ∧ u ≤ 2 * ((2 : ℝ) ^ j * X) := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, by simpa using hlo, ?_⟩
    simp only [pow_zero, one_mul] at hhi ⊢
    linarith
  | succ n ih =>
    by_cases hh : u ≤ (2 : ℝ) ^ n * X
    · obtain ⟨j, hj, hju, huj⟩ := ih hh
      exact ⟨j, Nat.le_succ_of_le hj, hju, huj⟩
    · refine ⟨n, Nat.le_succ n, (not_le.mp hh).le, ?_⟩
      simpa only [pow_succ, mul_comm, mul_left_comm, mul_assoc] using hhi

theorem harmonicQuadraticBandMass_dyadic_bound (A : Set ℕ) (N n : ℕ)
    (α β L ε : ℝ) (hcover : Real.exp (β * L) ≤ (2 : ℝ) ^ n * Real.exp (α * L))
    (hlocal : ∀ j ≤ n,
      closedQuadraticBandMass A N ((2 : ℝ) ^ j * Real.exp (α * L)) ≤
        ε * ((2 : ℝ) ^ j * Real.exp (α * L))) :
    harmonicQuadraticBandMass A N α β L ≤ ((n : ℝ) + 1) * ε := by
  let H := iteratedLogPrimeBand α β L
  let P := fun j : ℕ => closedLogPrimeBand ((2 : ℝ) ^ j * Real.exp (α * L))
  have hsub (p : ℕ) (hp : p ∈ H) : ∃ j ∈ Finset.range (n + 1), p ∈ P j := by
    obtain ⟨hpprime, hplo⟩ := Finset.mem_filter.mp hp
    have hprime := Nat.prime_of_mem_primesLE hpprime
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hpu : Real.log (p : ℝ) ≤ Real.exp (β * L) :=
      (Real.log_le_iff_le_exp hp0).mpr
        ((by exact_mod_cast Nat.le_of_mem_primesLE hpprime :
          (p : ℝ) ≤ ⌊Real.exp (Real.exp (β * L))⌋₊).trans (Nat.floor_le (Real.exp_nonneg _)))
    obtain ⟨j, hj, hjlo, hjhi⟩ := exists_dyadic_cover (Real.exp (α * L)) (Real.log (p : ℝ)) n
      (Real.exp_pos _) hplo (hpu.trans hcover)
    exact ⟨j, Finset.mem_range.mpr (by omega),
      (mem_closedLogPrimeBand_iff _ p).mpr ⟨hprime, hjlo, hjhi⟩⟩
  have hterm (p : ℕ) (hp : p ∈ H) : harmonicQuadraticBias A N p ≤
      ∑ j ∈ Finset.range (n + 1), if p ∈ P j then harmonicQuadraticBias A N p else 0 := by
    obtain ⟨j, hj, hpj⟩ := hsub p hp
    have hh := Finset.single_le_sum (s := Finset.range (n + 1))
      (f := fun j => if p ∈ P j then harmonicQuadraticBias A N p else 0)
      (fun i _ => by split <;> simp [harmonicQuadraticBias_nonneg]) hj
    simpa only [ite_eq_left hpj] using hh
  calc
    _ ≤ ∑ p ∈ H, ∑ j ∈ Finset.range (n + 1),
        if p ∈ P j then harmonicQuadraticBias A N p else 0 := Finset.sum_le_sum hterm
    _ = ∑ j ∈ Finset.range (n + 1), ∑ p ∈ H,
        if p ∈ P j then harmonicQuadraticBias A N p else 0 := Finset.sum_comm
    _ ≤ ∑ _j ∈ Finset.range (n + 1), ε := by
      apply Finset.sum_le_sum
      intro j hj
      have hsplit : (∑ p ∈ H, if p ∈ P j then harmonicQuadraticBias A N p else 0) =
          ∑ p ∈ H.filter (fun p => p ∈ P j), harmonicQuadraticBias A N p := by rw [Finset.sum_filter]
      rw [hsplit]
      apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg
        (fun p hp => (Finset.mem_filter.mp hp).2)
        (fun p _ _ => harmonicQuadraticBias_nonneg A N p))
      exact harmonicQuadratic_closedBand_le A N _ ε (by positivity) (hlocal j (by simpa using hj))
    _ = _ := by simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FiniteIntervalPacking.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

 theorem finite_interval_sum {A : Type*} [AddCommMonoid A]
    (S : Finset ℕ) (J M : ℕ) (hS : ∀ n ∈ S, J ≤ n ∧ n < J + M) (f : ℕ → A) :
    (∑ n ∈ S, f n) = ∑ j : Fin M, if J + j.val ∈ S then f (J + j.val) else 0 := by
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun n hn =>
    (⟨n - J, by have hh := hS n hn; omega⟩ : Fin M))
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hnJ := (hS n hn).1
    simpa only [Nat.add_sub_of_le hnJ] using hn
  · intro n hn m hm he
    have hval := congrArg Fin.val he
    have hnJ := (hS n hn).1
    have hmJ := (hS m hm).1
    dsimp at hval
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨J + j.val, hj, ?_⟩
    apply Fin.ext
    simp
  · intro n hn
    have hnJ := (hS n hn).1
    simp only [Nat.add_sub_of_le hnJ]

 theorem finite_support_multiplicative_sieve (S : Finset ℕ) (J M Q : ℕ)
    (hM : 1 ≤ M) (hQ : 1 ≤ Q) (hS : ∀ n ∈ S, J ≤ n ∧ n < J + M)
    (c : ℕ → ℂ) (F : (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (hF : ∀ q ∈ Finset.Icc 1 Q, ∀ χ ∈ F q, χ.IsPrimitive) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ χ ∈ F q,
      ‖∑ n ∈ S, c n * χ (n : ZMod q)‖ ^ 2) ≤
      ((M : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ S, ‖c n‖ ^ 2 := by
  let b : Fin M → ℂ := fun j => if J + j.val ∈ S then c (J + j.val) else 0
  have hs (q : ℕ) (χ : DirichletCharacter ℂ q) :
      (∑ n ∈ S, c n * χ (n : ZMod q)) =
        ∑ j : Fin M, b j * χ (((J : ℤ) + (j.val : ℤ) : ℤ) : ZMod q) := by
    rw [finite_interval_sum S J M hS]
    apply Finset.sum_congr rfl
    intro j _
    simp only [b, Int.cast_add, Int.cast_natCast]
    split_ifs <;> simp [Nat.cast_add]
  have he : (∑ n ∈ S, ‖c n‖ ^ 2) = ∑ j : Fin M, ‖b j‖ ^ 2 := by
    rw [finite_interval_sum S J M hS]
    apply Finset.sum_congr rfl
    intro j _
    simp only [b]
    split_ifs <;> simp
  simp_rw [hs]
  rw [he]
  exact primitive_multiplicative_large_sieve M Q hM hQ J b F hF

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/LogWindowDiameter.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

 theorem sub_le_mul_log_sub {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y - x ≤ y * (Real.log y - Real.log x) := by
  have h := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos hx hy)) hy.le
  rw [Real.log_div hx.ne' hy.ne'] at h
  field_simp at h
  nlinarith

 theorem log_window_diameter {n m N : ℕ} {x h : ℝ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hnN : n ≤ N) (hmN : m ≤ N) (hh : 0 ≤ h)
    (hln : |Real.log n - x| ≤ h) (hlm : |Real.log m - x| ≤ h) :
    |(n : ℝ) - m| ≤ 2 * N * h := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hnR : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hmR : (m : ℝ) ≤ N := by exact_mod_cast hmN
  have hdn := abs_le.mp hln
  have hdm := abs_le.mp hlm
  rcases le_total (m : ℝ) n with hmn | hnm
  · rw [abs_of_nonneg (sub_nonneg.mpr hmn)]
    have hlog : Real.log n - Real.log m ≤ 2 * h := by linarith
    have hl := sub_le_mul_log_sub hmpos hnpos
    have hprod := mul_le_mul_of_nonneg_left hlog hnpos.le
    have hsize := mul_le_mul_of_nonneg_right hnR (by linarith : 0 ≤ 2 * h)
    nlinarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hnm)]
    have hlog : Real.log m - Real.log n ≤ 2 * h := by linarith
    have hl := sub_le_mul_log_sub hnpos hmpos
    have hprod := mul_le_mul_of_nonneg_left hlog hmpos.le
    have hsize := mul_le_mul_of_nonneg_right hmR (by linarith : 0 ≤ 2 * h)
    nlinarith

 theorem log_window_integer_interval (S : Finset ℕ) (N : ℕ) (x h : ℝ)
    (hh : 0 ≤ h)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N ∧ |Real.log n - x| ≤ h) :
    ∃ J : ℕ, ∀ n ∈ S, J ≤ n ∧ n < J + (⌈2 * N * h⌉₊ + 1) := by
  by_cases hne : S.Nonempty
  · refine ⟨S.min' hne, ?_⟩
    intro n hn
    have hm := hS (S.min' hne) (Finset.min'_mem S hne)
    have hnn := hS n hn
    have hmin := Finset.min'_le S n hn
    refine ⟨hmin, ?_⟩
    have hd := log_window_diameter hnn.1 hm.1 hnn.2.1 hm.2.1 hh hnn.2.2 hm.2.2
    have hc := Nat.le_ceil (2 * (N : ℝ) * h)
    have hb : (n : ℝ) - S.min' hne ≤ ⌈2 * (N : ℝ) * h⌉₊ := (le_abs_self _).trans (hd.trans hc)
    have hi : n ≤ S.min' hne + ⌈2 * (N : ℝ) * h⌉₊ := by exact_mod_cast (by linarith : (n : ℝ) ≤ (S.min' hne : ℝ) + ⌈2 * (N : ℝ) * h⌉₊)
    omega
  · exact ⟨0, by simp [Finset.not_nonempty_iff_eq_empty.mp hne]⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialMovingLogCorrelation.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem movingTemplate_initial_log_correlation_eq
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (n a b d r : ℕ)
    (hlen : a + 4 * n = r + r) (cb cd : ℝ) (sl sr : Fin d → P) (fallback : P)
    (outside : List ℕ) (μ : ℕ → P → ℝ) (ν : MovingRegularSlot n a (b + b) → P → ℝ)
    (q : Fin (b + b) → ℕ) [∀ i, Fact (q i).Prime]
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ)
    (childBound pivotBound V : ℕ → ℕ) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (active : MovingRegularSlot n a (b + b) → Bool)
    (greg : ∀ p : ℕ, ZMod p → ℂ) (Jleft Jright : ℝ) (diagonal : Bool)
    (u v w z center : ℝ) (perm : Equiv.Perm (TreeLeafIndex n × Fin (b + b))) :
    let slot := movingTemplateBulk n a (b + b)
    let bulk := movingPatternBulkLeaves n (b + b) slot perm
    let slots := fun side => if side then slot ∘ perm.symm else (slot : _ → _)
    let logSlots := initialPairedHalfLogSlots n b slots
    let leaf := movingOriginalLeaf Subtype.val q
      (initialMovingDataCutoff Subtype.val b d r cb cd sl sr fallback) g Dq Finset.univ ψ X lo hi
    let coeff := fun s y x z => movingTemplateCoefficient Subtype.val outside μ childBound pivotBound V
      leaf φ G n a (b + b) s y ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊
    let W := fun s => movingTemplateExternalMultiplier P hP n a (b + b) active outside greg s φ
      Jleft Jright diagonal
    let wgt := fun (y : MovingRegularSlot n a (b + b) → P) =>
      ((∏ j, bulkLogCutoffWeight (fun i => ((y i : ℕ) : ℝ)) cb (logSlots j) : ℝ) : ℂ)
    mixedExternalAverage ν (V n) u v w z center (fun s y x z =>
      (coeff s y x z * star (coeff s (selectedBulkSample slot perm y) x z)) * W s y x z) =
    ((initialLogSumWeight Subtype.val cd sl * initialLogSumWeight Subtype.val cd sr) ^
      (2 ^ n + 2 ^ n) : ℝ) *
      movingWeightedMatchedCorrelation q Subtype.val outside μ ν childBound pivotBound V
        (fun s => if s = 0 then 0 else 1) g Dq Finset.univ ψ X lo hi φ G n
        (movingTemplateSmall n a (b + b)) bulk (fun s y x z => wgt y * W s y x z) u v w z center := by
  intro slot bulk slots logSlots leaf coeff W wgt
  let plain := fun side (s : ℤ) (y : MovingRegularSlot n a (b + b) → P) (x z : ℝ) =>
    movingFrequencyCoefficient Subtype.val outside μ childBound pivotBound V
      (movingOriginalLeaf Subtype.val q (fun _ s => if s = 0 then 0 else 1)
        g Dq Finset.univ ψ X lo hi) φ G n s
      (treeLeafMap (List.map y) n (movingTemplateSmall n a (b + b)))
      (treeLeafMap (List.map y) n (bulk side)) ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊
  change mixedExternalAverage ν (V n) u v w z center _ = _ *
    mixedExternalAverage ν (V n) u v w z center
      (fun s y x z => (plain false s y x z * star (plain true s y x z)) * (wgt y * W s y x z))
  apply mixedExternalAverage_support_const_mul
  intro y _ s x z
  have hp := movingOriginalCoefficientPair_initial_halves Subtype.val
    (fun p : P => (hP _ p.property).pos) b d r cb cd sl sr fallback q g Dq Finset.univ
    ψ X lo hi outside μ childBound pivotBound V φ G n a s
    (treeLeafMap (List.map y) n (movingTemplateSmall n a (b + b)))
    (fun side => y ∘ slots side)
    (movingLeafLengthEq_map y n _ a (bulkSlotLeaves_length_eq n a _)) hlen
    ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊
  dsimp only [coeff, leaf, plain, W, wgt, slot, bulk]
  unfold movingTemplateCoefficient
  rw [movingFrequencyCoefficient_bulk_action Subtype.val outside μ childBound pivotBound V _ φ G
    n (b + b) s (movingTemplateSmall n a (b + b)) (movingTemplateBulk n a (b + b)) perm y
    ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊ (movingTemplateSmall_not_bulk n a (b + b))]
  simp only [movingPatternBulkLeaves, Bool.false_eq_true, ite_false, ite_true, bulkSlotLeaves_map]
  have hlogs (j) : initialPairedHalfLogSlots n b (fun side => y ∘ slots side) j =
      (logSlots j).map y := initialPairedHalfLogSlots_map y n b slots j
  dsimp only [slots, slot] at hp hlogs
  simp only [Bool.false_eq_true, ite_false, ite_true] at hp
  rw [hp]
  simp_rw [hlogs]
  simp only [bulkLogCutoffWeight_map, Function.comp_def]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialMovingSymmetrizedEnergy.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem movingTemplate_initial_symmetrized_energy_bound
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (n a b d r : ℕ)
    (hm : 1 ≤ b + b) (hlen : a + 4 * n = r + r)
    (cb cd : ℝ) (sl sr : Fin d → P) (fallback : P) (outside : List ℕ)
    (μ : ℕ → P → ℝ) (ν : MovingRegularSlot n a (b + b) → P → ℝ)
    (hν : ∀ j p, 0 ≤ ν j p)
    (hidentical : ∀ j l, ν (movingTemplateBulk n a (b + b) j) =
      ν (movingTemplateBulk n a (b + b) l))
    (q : Fin (b + b) → ℕ) [∀ i, Fact (q i).Prime]
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ)
    (childBound pivotBound V : ℕ → ℕ) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (φ : ℝ → ℝ) (hφ : ∀ x, 0 ≤ φ x) (G : ℕ → ℝ)
    (active : MovingRegularSlot n a (b + b) → Bool)
    (hactive : ∀ j, active (movingTemplateBulk n a (b + b) j) = true)
    (greg : ∀ p : ℕ, ZMod p → ℂ) (Jleft Jright : ℝ) (diagonal : Bool)
    (u v w z center D E : ℝ) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hdiag : ‖mixedExternalAverage ν (V n) u v w z center (fun s y x z =>
      (‖movingTemplateCoefficient Subtype.val outside μ childBound pivotBound V
        (movingOriginalLeaf Subtype.val q (fun _ s => if s = 0 then 0 else 1)
          g Dq Finset.univ ψ X lo hi) φ G n a (b + b) s y ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊‖ ^ 2 : ℂ) *
      movingTemplateExternalMultiplier P hP n a (b + b) active outside greg s φ
        Jleft Jright diagonal y x z)‖ ≤ D)
    (hgood : ∀ perm : Equiv.Perm (TreeLeafIndex n × Fin (b + b)),
      4 * Fintype.card (arrangementGraph (b + b) perm).ConnectedComponent ≤
        3 * Fintype.card (TreeLeafIndex n) →
      let slot := movingTemplateBulk n a (b + b)
      let bulk := movingPatternBulkLeaves n (b + b) slot perm
      let slots := fun side => if side then slot ∘ perm.symm else (slot : _ → _)
      let logSlots := initialPairedHalfLogSlots n b slots
      let wgt := fun (y : MovingRegularSlot n a (b + b) → P) =>
        ((∏ j, bulkLogCutoffWeight (fun i => ((y i : ℕ) : ℝ)) cb (logSlots j) : ℝ) : ℂ)
      ‖movingWeightedMatchedCorrelation q Subtype.val outside μ ν childBound pivotBound V
        (fun s => if s = 0 then 0 else 1) g Dq Finset.univ ψ X lo hi φ G n
        (movingTemplateSmall n a (b + b)) bulk (fun s y x z => wgt y *
          movingTemplateExternalMultiplier P hP n a (b + b) active outside greg s φ
            Jleft Jright diagonal y x z) u v w z center‖ ≤ E) :
    ‖movingTemplateMaskedSymmetrizedEnergy P hP outside μ childBound pivotBound V
      (movingOriginalLeaf Subtype.val q
        (initialMovingDataCutoff Subtype.val b d r cb cd sl sr fallback)
        g Dq Finset.univ ψ X lo hi) φ G n a (b + b) ν active greg
      Jleft Jright diagonal u v w z center‖ ≤
    (((2 ^ n + 1) * (2 ^ n) ^ (2 * 2 ^ n) : ℕ) : ℝ) *
      Real.exp ((2 ^ n : ℝ) * ((b + b : ℕ) : ℝ) * (-(3 / 4 : ℝ) * Real.log (2 ^ n : ℕ) + 5 / 4)) * D + E := by
  let F : MovingSlotState P → ℤ → ℂ := movingOriginalLeaf Subtype.val q (fun _ s => if s = 0 then 0 else 1)
    g Dq Finset.univ ψ X lo hi
  let Fw : MovingSlotState P → ℤ → ℂ := movingOriginalLeaf Subtype.val q
    (initialMovingDataCutoff Subtype.val b d r cb cd sl sr fallback) g Dq Finset.univ ψ X lo hi
  rw [movingTemplateMaskedSymmetrizedEnergy_norm_eq_re P hP outside μ childBound pivotBound V
    Fw φ hφ G n a (b + b) ν hν active greg Jleft Jright diagonal u v w z center]
  apply movingTemplateMaskedSymmetrizedEnergy_bound P hP outside μ childBound pivotBound V Fw
    φ hφ G n a (b + b) hm ν hν hidentical active hactive greg
    Jleft Jright diagonal u v w z center D E hD hE
  · have hw (s : ℤ) (y : MovingRegularSlot n a (b + b) → P) (x z : ℝ) :
        ((movingTemplateExternalMultiplier P hP n a (b + b) active outside greg s φ
          Jleft Jright diagonal y x z).re : ℂ) =
        movingTemplateExternalMultiplier P hP n a (b + b) active outside greg s φ
          Jleft Jright diagonal y x z :=
      (movingTemplateExternalMultiplier_nonneg P hP n a (b + b) active outside greg s φ hφ
        Jleft Jright diagonal y x z).2
    have h := mixedExternalAverage_square_mono_support ν hν (V n) u v w z center
      (fun s y x z => movingTemplateCoefficient Subtype.val outside μ childBound pivotBound V Fw
        φ G n a (b + b) s y ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊)
      (fun s y x z => movingTemplateCoefficient Subtype.val outside μ childBound pivotBound V F
        φ G n a (b + b) s y ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊)
      (fun s y x z => (movingTemplateExternalMultiplier P hP n a (b + b) active outside greg s φ
        Jleft Jright diagonal y x z).re)
      (fun s y x z => (movingTemplateExternalMultiplier_nonneg P hP n a (b + b) active outside greg s φ hφ
        Jleft Jright diagonal y x z).1)
      (fun y _ s x z => movingTemplateCoefficient_original_initial_norm_le Subtype.val b d r cb cd
        sl sr fallback q g Dq Finset.univ ψ X lo hi outside μ childBound pivotBound V φ G n a s y
        hlen ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊)
    simp only [hw] at h
    exact h.trans ((Complex.re_le_norm _).trans hdiag)
  · intro perm hperm
    have he := movingTemplate_initial_log_correlation_eq P hP n a b d r hlen cb cd sl sr fallback
      outside μ ν q g Dq childBound pivotBound V ψ X lo hi φ G active greg Jleft Jright diagonal
      u v w z center perm
    rw [he, norm_mul]
    have h0 := mul_nonneg (initialLogSumWeight_nonneg Subtype.val cd sl)
      (initialLogSumWeight_nonneg Subtype.val cd sr)
    have h1 : initialLogSumWeight Subtype.val cd sl * initialLogSumWeight Subtype.val cd sr ≤ 1 :=
      (mul_le_mul (initialLogSumWeight_le_one Subtype.val cd sl)
        (initialLogSumWeight_le_one Subtype.val cd sr)
        (initialLogSumWeight_nonneg Subtype.val cd sr) zero_le_one).trans_eq (one_mul 1)
    have hfac : ‖((initialLogSumWeight Subtype.val cd sl * initialLogSumWeight Subtype.val cd sr) ^
        (2 ^ n + 2 ^ n) : ℝ)‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (pow_nonneg h0 _)]
      exact pow_le_one₀ h0 h1
    rw [Complex.norm_real]
    exact (mul_le_of_le_one_left (norm_nonneg _) hfac).trans (hgood perm hperm)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedBadDiagonalRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem selected_prime_mass_exp_lower (c K L : ℝ) (hc : 0 < c)
    (hL : max 1 (-Real.log c) ≤ L) (Q : Finset ℕ)
    (hmass : c / Real.exp (K * L) ≤ ∑ q ∈ Q, (q : ℝ)⁻¹) :
    Real.exp (-(K + 1) * L) ≤ ∑ q ∈ Q, (q : ℝ)⁻¹ := by
  obtain ⟨hp, hi⟩ := selected_cell_normalizer c K L _ hc hL hmass
  have h := inv_anti₀ (inv_pos.mpr hp) hi
  simpa only [inv_inv, ← Real.exp_neg, neg_mul] using h

theorem selected_bad_diagonal_rate {CM : ℝ} (hM : MertensEstimate CM)
    (n s k : ℕ) (hk : 0 < k) (c K Bs BD Bz B ε εdiag : ℝ)
    (hc : 0 < c) (hK : 0 ≤ K) (hε : 0 < ε) (hεdiag : 0 ≤ εdiag)
    (hbudget : 4 * (K + 1) * s ≤ ε * (k : ℝ) ^ 4) (hBz : 9 ≤ Bz)
    (hBD : Bs + 2 * B +
      (Real.log 2 - Real.log (1 / 16000 : ℝ) + 5 / 4 + ε + Real.log 12 + 1 + εdiag) + 6 ≤ BD) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      let z := (k : ℝ) ^ 4
      let r : ℝ := (2 ^ n : ℕ)
      let Δ := spectatorBaseGap Bs z m
      ∀ (global : Finset ℕ) (Q : MovingRegularSlot n s m → Finset ℕ),
      (global.card : ℝ) ≤ Real.exp ((K + 1) * L) →
      (∀ j, Q (movingTemplateBulk n s m j) =
        primeLogCellSet 1 0 (Real.exp ((4 / 1000 : ℝ) * L))
          (Real.exp ((6 / 1000 : ℝ) * L)) \ global) →
      (∀ j, c / Real.exp (K * L) ≤ ∑ q ∈ Q j, (q : ℝ)⁻¹) →
      ∀ arch : ℝ, arch ≤ Real.exp (-spectatorStepGap BD Bz z r m) →
      arch *
        (((((2 ^ n + 1) * (2 ^ n) ^ (2 * 2 ^ n) : ℕ) : ℝ) *
          Real.exp (r * m * (-(3 / 4 : ℝ) * Real.log r + 5 / 4))) *
            (((Fintype.card (MovingRegularSlot n s m)).factorial : ℝ) *
              (∏ i, (∑ q ∈ Q i, (q : ℝ)⁻¹)⁻¹))) *
        Real.exp (r * Δ + (Real.log 12 + 1) * r * m + εdiag * m) ≤
          Real.exp (-(2 * B + 6) * r * m) := by
  filter_upwards [eventual_moving_bad_diagonal_rate n s k hk Bs BD Bz B (K + 1)
    (1 / 16000) ε εdiag (by norm_num) hε hεdiag hbudget hBz hBD,
    whole_shell_retained_linear_mass hM (K + 1) (by linarith),
    eventually_ge_atTop (max 1 (-Real.log c))] with L hbad hbulk hL
  dsimp only at hbad ⊢
  intro global Q hglobal hQ hmass arch harch
  apply hbad (fun i => ∑ q ∈ Q i, (q : ℝ)⁻¹)
  · intro j
    exact selected_prime_mass_exp_lower c K L hc hL _ (hmass _)
  · intro j
    change (1 / 16000 : ℝ) * L ≤ ∑ q ∈ Q (movingTemplateBulk n s (spectatorBulkCount k L) j), (q : ℝ)⁻¹
    rw [hQ j]
    convert hbulk global hglobal using 1; ring
  · exact harch

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/GiantMeanGap.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem giant_mean_numeric_gap (M B F h G γ c : ℝ)
    (hM0 : 0 ≤ M) (hB0 : 0 ≤ B) (hh : 0 < h) (hG : 0 < G)
    (hγ : 0 < γ) (hc : 0 < c)
    (hM : M ≤ 2 * h / G) (hB : B ≤ γ ^ 2 * c ^ 2 * h / 512)
    (hF : c * h / (2 * G) ≤ F) :
    (γ * c / 32) * M + Real.sqrt M * Real.sqrt (B / G) < (γ / 2) * F := by
  have hroot0 : 0 ≤ Real.sqrt M * Real.sqrt (B / G) := by positivity
  have hrootSq : (Real.sqrt M * Real.sqrt (B / G)) ^ 2 = M * (B / G) := by
    rw [mul_pow, Real.sq_sqrt hM0, Real.sq_sqrt (div_nonneg hB0 hG.le)]
  have hb' : B / G ≤ (γ ^ 2 * c ^ 2 * h / 512) / G :=
    div_le_div_of_nonneg_right hB hG.le
  have hs : M * (B / G) ≤ (γ * c * h / (16 * G)) ^ 2 := by
    apply (mul_le_mul hM hb' (div_nonneg hB0 hG.le) (by positivity)).trans_eq
    field_simp
    ring
  have hr : Real.sqrt M * Real.sqrt (B / G) ≤ γ * c * h / (16 * G) := by
    have hpos : 0 < γ * c * h / (16 * G) := by positivity
    rw [← hrootSq] at hs
    nlinarith
  have hm : (γ * c / 32) * M ≤ γ * c * h / (16 * G) := by
    apply (mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ γ * c / 32)).trans_eq
    field_simp
    ring
  have hf : γ * c * h / (4 * G) ≤ (γ / 2) * F := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ γ / 2))
    field_simp
    ring_nf
    exact le_refl _
  have hpos : 0 < γ * c * h / G := by positivity
  have hid : γ * c * h / (4 * G) = 4 * (γ * c * h / (16 * G)) := by ring
  have hid' : γ * c * h / G = 16 * (γ * c * h / (16 * G)) := by ring
  rw [hid] at hf
  rw [hid'] at hpos
  linarith

theorem favorable_block_harmonic_lower (F : Finset ℕ) (G c h : ℝ)
    (hG : 0 < G) (hlog : ∀ p ∈ F, Real.log (p : ℝ) ≤ 2 * G)
    (hmass : c * h ≤ ∑ p ∈ F, Real.log (p : ℝ) / p) :
    c * h / (2 * G) ≤ ∑ p ∈ F, (p : ℝ)⁻¹ := by
  apply (div_le_iff₀ (by positivity : 0 < 2 * G)).mpr
  apply hmass.trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p hp
  simpa only [div_eq_mul_inv, mul_comm] using
    mul_le_mul_of_nonneg_right (hlog p hp) (by positivity : 0 ≤ (p : ℝ)⁻¹)

theorem logBlock_giant_mean_gap {C : ℝ} (hMertens : MertensEstimate C)
    (P F : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (lo h γ c B : ℝ)
    (hlo : 5 ≤ lo) (hh : 0 < h) (hγ : 0 < γ) (hc : 0 < c) (hB0 : 0 ≤ B)
    (hwidth : 8 + Real.log 2 + 2 * C ≤ h)
    (hupper : lo + h ≤ 2 * (lo - 4))
    (hFlog : ∀ p ∈ F, Real.log (p : ℝ) ≤ lo + h)
    (hFmass : c * h ≤ ∑ p ∈ F, Real.log (p : ℝ) / p)
    (hB : B ≤ γ ^ 2 * c ^ 2 * h / 512) :
    (γ * c / 32) *
        (∑ p ∈ P, (p : ℝ)⁻¹ * logCellFamilyWeight (logBlockCenters lo (lo + h)) p) +
      Real.sqrt (∑ p ∈ P, (p : ℝ)⁻¹ * logCellFamilyWeight (logBlockCenters lo (lo + h)) p) *
        Real.sqrt (B / (lo - 4)) < (γ / 2) * ∑ p ∈ F, (p : ℝ)⁻¹ := by
  apply giant_mean_numeric_gap _ B _ h (lo - 4) γ c
    (Finset.sum_nonneg fun p _ => mul_nonneg (by positivity) (logCellFamilyWeight_nonneg _ _))
    hB0 hh (by linarith) hγ hc
  · apply (logBlock_family_mass_upper hMertens P hP lo (lo + h) hlo (by linarith)).trans
    apply div_le_div_of_nonneg_right _ (by linarith : 0 ≤ lo - 4)
    linarith
  · exact hB
  · exact favorable_block_harmonic_lower F (lo - 4) c h (by linarith)
      (fun p hp => (hFlog p hp).trans hupper) hFmass

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/CompensationCellSeparation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem movingCompensationTargets_upper (J B : ℝ) (ds : List ℝ)
    (hJ : 0 ≤ J) (hd : ∀ d ∈ ds, 0 ≤ d ∧ d ≤ B) :
    ∀ w ∈ movingCompensationTargets J ds, w ≤ 2 ^ ds.length * J / 2 := by
  induction ds with
  | nil => simp [movingCompensationTargets]
  | cons d ds ih =>
    have hd0 := hd d (by simp)
    have hds : ∀ e ∈ ds, 0 ≤ e ∧ e ≤ B := fun e he => hd e (by simp [he])
    have herr := (movingCompensationTargetError_bounds B ds hds).1
    have hsum := movingCompensationTargets_sum J ds
    have hpJ : 0 ≤ (2 : ℝ) ^ ds.length * J := by positivity
    intro w hw
    simp only [movingCompensationTargets, List.mem_cons] at hw
    simp only [List.length_cons, pow_succ]
    rcases hw with rfl | hw
    · linarith
    · have hh := ih hds w hw
      linarith

theorem movingCompensationTargets_separated (J B : ℝ) (ds : List ℝ)
    (hJ : 0 ≤ J) (hB : B ≤ J / 4)
    (hd : ∀ d ∈ ds, 0 ≤ d ∧ d ≤ B) :
    (movingCompensationTargets J ds).Pairwise (fun x y => y + J / 4 ≤ x) := by
  induction ds with
  | nil => simp [movingCompensationTargets]
  | cons d ds ih =>
    have hd0 := hd d (by simp)
    have hds : ∀ e ∈ ds, 0 ≤ e ∧ e ≤ B := fun e he => hd e (by simp [he])
    have herr := (movingCompensationTargetError_bounds B ds hds).2
    have hsum := movingCompensationTargets_sum J ds
    change ((J + (movingCompensationTargets J ds).sum - d) ::
      movingCompensationTargets J ds).Pairwise _
    apply List.pairwise_cons.mpr
    refine ⟨?_, ih hds⟩
    intro w hw
    have hu := movingCompensationTargets_upper J B ds hJ hds w hw
    have hp : (1 : ℝ) ≤ 2 ^ ds.length := one_le_pow₀ (by norm_num)
    have hpB := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ (2 : ℝ) ^ ds.length)
    have hpJ := mul_le_mul_of_nonneg_right hp hJ
    nlinarith only [hu, herr, hsum, hpB, hpJ, hd0.2]

theorem compensation_cell_separation (J E w v c d : ℝ)
    (hgap : v + J / 4 ≤ w) (hbudget : 16 * (E + 1) ≤ J)
    (hc : w / 4 ≤ c) (hd : d ≤ v / 4 + E) :
    d + 1 ≤ c := by linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/GiantBlockScales.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter

theorem eventual_giant_block_scales (a C γ c : ℝ) (hγ : 0 < γ) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ lo X : ℝ,
      Real.exp ((5 / 100 : ℝ) * L) ≤ lo → lo ≤ Real.exp ((9 / 10 : ℝ) * L) →
      0 < X → X ≤ Real.exp L →
      5 ≤ lo ∧
      8 + Real.log 2 + 2 * C ≤ 10 * Real.exp ((1 / 100 : ℝ) * L) ∧
      lo + 10 * Real.exp ((1 / 100 : ℝ) * L) ≤ 2 * (lo - 4) ∧
      tailDefectBudget a C X ≤ γ ^ 2 * c ^ 2 * (10 * Real.exp ((1 / 100 : ℝ) * L)) / 512 ∧
      (∀ G : ℝ, lo - 2 ≤ G → G ≤ lo + 10 * Real.exp ((1 / 100 : ℝ) * L) + 2 →
        G ≤ (lo - 2) + 12 * Real.exp ((1 / 100 : ℝ) * L) ∧
        2 ≤ G ∧ Real.exp ((39 / 10000 : ℝ) * L) ≤ G - 1 / 2 ∧
        G ≤ Real.exp ((905 / 1000 : ℝ) * L)) := by
  let ε := γ ^ 2 * c ^ 2 * 10 / 512
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hlim : Tendsto (fun L : ℝ => tailCellLinearRate a C *
      (L / Real.exp ((1 / 100 : ℝ) * L))) atTop (nhds 0) := by
    simpa only [pow_one, mul_zero] using
      (isLittleO_pow_exp_pos_mul_atTop 1
        (by norm_num : (0 : ℝ) < 1 / 100)).tendsto_div_nhds_zero.const_mul
          (tailCellLinearRate a C)
  have hratio := hlim.eventually_le_const hε
  have hexp : Tendsto (fun L : ℝ => Real.exp ((1 / 100 : ℝ) * L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))
  filter_upwards [hratio,
    arithmetic_exponent_absorption (1 / 100) (5 / 100) 0 20 1 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    arithmetic_exponent_absorption (39 / 10000) (5 / 100) 0 4 1 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    arithmetic_exponent_absorption (9 / 10) (905 / 1000) 0 12 1 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hexp.eventually (eventually_ge_atTop (max 2 ((8 + Real.log 2 + 2 * C) / 10))),
    eventually_ge_atTop (1 : ℝ)] with L hratio hlow hgap hupp he2 hL
  simp only [pow_one, zero_mul, Real.exp_zero] at hlow hgap hupp hratio
  have hratio' : tailCellLinearRate a C * L ≤ ε * Real.exp ((1 / 100 : ℝ) * L) := by
    rwa [← mul_div_assoc, div_le_iff₀ (Real.exp_pos _)] at hratio
  have he2' : 2 ≤ Real.exp ((1 / 100 : ℝ) * L) := (le_max_left _ _).trans he2
  have heC : (8 + Real.log 2 + 2 * C) / 10 ≤ Real.exp ((1 / 100 : ℝ) * L) :=
    (le_max_right _ _).trans he2
  have hsmallExp : Real.exp ((1 / 100 : ℝ) * L) ≤ Real.exp ((9 / 10 : ℝ) * L) :=
    Real.exp_le_exp.mpr (by nlinarith only [hL])
  have hlow' : 10 * Real.exp ((1 / 100 : ℝ) * L) + 8 ≤
      Real.exp ((5 / 100 : ℝ) * L) := by
    have h := mul_le_mul_of_nonneg_right hL (Real.exp_nonneg ((1 / 100 : ℝ) * L))
    nlinarith only [hlow, h, hL, Real.exp_nonneg ((1 / 100 : ℝ) * L)]
  have hgap' : Real.exp ((39 / 10000 : ℝ) * L) + 5 / 2 ≤
      Real.exp ((5 / 100 : ℝ) * L) := by
    have h := mul_le_mul_of_nonneg_right hL (Real.exp_nonneg ((39 / 10000 : ℝ) * L))
    nlinarith only [hgap, h, hL, Real.exp_nonneg ((39 / 10000 : ℝ) * L)]
  have hupp' : Real.exp ((9 / 10 : ℝ) * L) +
      10 * Real.exp ((1 / 100 : ℝ) * L) + 2 ≤ Real.exp ((905 / 1000 : ℝ) * L) := by
    have h := mul_le_mul_of_nonneg_right hL (Real.exp_nonneg ((9 / 10 : ℝ) * L))
    nlinarith only [hupp, h, hL, hsmallExp, Real.exp_nonneg ((9 / 10 : ℝ) * L)]
  intro lo X hlo hhi hX hXhi
  refine ⟨by nlinarith only [hlo, hlow', he2'], by linarith only [heC],
    by linarith only [hlo, hlow'], ?_, ?_⟩
  · apply (tailDefectBudget_linear a C L X hL hX hXhi).trans
    calc
      _ ≤ ε * Real.exp ((1 / 100 : ℝ) * L) := hratio'
      _ = _ := by dsimp [ε]; ring
  · intro G hGlo hGhi
    refine ⟨by linarith only [hGhi, he2'], ?_, ?_, by linarith only [hGhi, hhi, hupp']⟩
    · linarith only [hGlo, hlo, hlow', he2']
    · linarith only [hGlo, hlo, hgap']

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/GiantNormalizerSharp.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem PublishedProgressionInput.giant_normalizer_sharp (P : PublishedProgressionInput) :
    ∀ᶠ L : ℝ in atTop, ∀ G : ℝ,
      2 ≤ G → Real.exp ((39 / 10000 : ℝ) * L) ≤ G - 1 / 2 →
      G ≤ Real.exp ((905 / 1000 : ℝ) * L) →
      Real.exp (-(91 / 100 : ℝ) * L) ≤
        smoothGiantMass (smoothGiantPrimeRange G) logCellProfile G ∧
      smoothGiantLogNormalizer (smoothGiantPrimeRange G) logCellProfile G ≤
        (91 / 100 : ℝ) * L := by
  have ht : Tendsto (fun L : ℝ => Real.exp ((1 / 200 : ℝ) * L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))
  filter_upwards [P.short_cell_mass_error_relative (905 / 1000),
    ht.eventually (eventually_ge_atTop (4 / logCellCentralLower)),
    eventually_ge_atTop (4000 : ℝ)] with L herrate hsmall hL
  intro G hG hlo hhi
  have hlog : Real.log (4 * (2 : ℝ)) ≤ 2 * Real.exp ((12 / 10000 : ℝ) * L) := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 * 2)
    have h2 := Real.add_one_le_exp ((12 / 10000 : ℝ) * L)
    norm_num at h1 ⊢
    nlinarith
  have hcard : (Fintype.card Unit : ℝ) ≤ Real.exp (Real.exp ((14 / 10000 : ℝ) * L)) := by
    simpa only [Fintype.card_unique, Nat.cast_one] using
      (Real.one_le_exp (Real.exp_nonneg ((14 / 10000 : ℝ) * L)))
  have herr := herrate Unit 2 (by omega) hlog hcard (fun _ => G - 1 / 2) (fun _ => hlo)
  simp only [Fintype.sum_unique] at herr
  have hinv : Real.exp (-(905 / 1000 : ℝ) * L) ≤ G⁻¹ := by
    rw [neg_mul, Real.exp_neg]
    exact inv_anti₀ (by linarith : 0 < G) hhi
  have herr' : bulkPrimeErrorFactor P 2 (G - 1 / 2) ≤ (4 * G)⁻¹ := by
    apply herr.trans
    calc
      Real.exp (-(905 / 1000 : ℝ) * L) / 4 ≤ G⁻¹ / 4 :=
        div_le_div_of_nonneg_right hinv (by norm_num)
      _ = _ := by ring
  have hm := P.smoothGiantMass_lower logCellProfile G logCellCentralLower hG
    logCellCentralLower_pos logCellProfile_nonneg logCellProfile_central herr'
  have hb : Real.exp (-(1 / 200 : ℝ) * L) ≤ logCellCentralLower / 4 := by
    have hi := inv_anti₀ (div_pos (by norm_num) logCellCentralLower_pos) hsmall
    simpa only [neg_mul, Real.exp_neg, one_div, inv_div, inv_inv] using hi
  have hmass : Real.exp (-(91 / 100 : ℝ) * L) ≤
      smoothGiantMass (smoothGiantPrimeRange G) logCellProfile G := by
    apply le_trans _ hm
    calc
      Real.exp (-(91 / 100 : ℝ) * L) =
          Real.exp (-(1 / 200 : ℝ) * L) * Real.exp (-(905 / 1000 : ℝ) * L) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ (logCellCentralLower / 4) * G⁻¹ :=
        mul_le_mul hb hinv (Real.exp_nonneg _) (div_nonneg logCellCentralLower_pos.le (by norm_num))
      _ = _ := by ring
  refine ⟨hmass, ?_⟩
  have hlogmass := Real.log_le_log (Real.exp_pos _) hmass
  rw [Real.log_exp] at hlogmass
  change -Real.log (smoothGiantMass (smoothGiantPrimeRange G) logCellProfile G) ≤ _
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SupportedRegularInitialAmplitude.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap FourierTransform

noncomputable def priorSupportedWeight {A : Type*} {n : ℕ}
    (μ : Fin n → A → ℝ) (w : (Fin n → A) → ℂ) (x : Fin n → A) : ℂ :=
  if productPrior μ x = 0 then 0 else w x

theorem priorSupportedWeight_support {A : Type*} {n : ℕ}
    (μ : Fin n → A → ℝ) (w : (Fin n → A) → ℂ) (x : Fin n → A)
    (hx : priorSupportedWeight μ w x ≠ 0) : productPrior μ x ≠ 0 ∧ w x ≠ 0 := by
  by_cases hp : productPrior μ x = 0
  · simp only [priorSupportedWeight, hp, ite_true, ne_eq, not_true_eq_false] at hx
  · exact ⟨hp, by simpa only [priorSupportedWeight, hp, ite_false] using hx⟩

theorem priorSupportedWeight_sum {A : Type*} [Fintype A] {n : ℕ}
    (μ : Fin n → A → ℝ) (w F : (Fin n → A) → ℂ) :
    (∑ x, (productPrior μ x : ℂ) * priorSupportedWeight μ w x * F x) =
      ∑ x, (productPrior μ x : ℂ) * w x * F x := by
  apply Finset.sum_congr rfl
  intro x _
  by_cases hp : productPrior μ x = 0 <;> simp only [priorSupportedWeight, hp, ite_true,
    ite_false, Complex.ofReal_zero, zero_mul, mul_zero]

theorem regularInitialAmplitude_priorSupportedWeight {n : ℕ}
    (P : Finset ℕ) [∀ q : P, NeZero (q : ℕ)] (μ : Fin n → P → ℝ)
    (F : Fin n → (q : P) → ZMod (q : ℕ) → ℂ)
    (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (N : ℕ) (w : (Fin n → P) → ℂ) :
    regularInitialAmplitude P μ F ψ X N (priorSupportedWeight μ w) =
      regularInitialAmplitude P μ F ψ X N w :=
  priorSupportedWeight_sum μ w _


theorem regularInitialAmplitude_lower_on_support {n : ℕ}
    (P : Finset ℕ) [∀ q : P, NeZero (q : ℕ)] (hP : ∀ q ∈ P, q.Prime)
    (μ : Fin n → P → ℝ) (C : Fin n → ℝ)
    (hμ : ∀ i p, 0 ≤ μ i p) (hC : ∀ i, 0 ≤ C i)
    (hbound : ∀ i (p : P), (p : ℝ) * μ i p ≤ C i)
    (F : Fin n → (q : P) → ZMod (q : ℕ) → ℂ)
    (hzero : ∀ i q, (∑ a, F i q a) = 0)
    (henergy : ∀ i q, (∑ a, ‖F i q a‖ ^ 2) ≤ q)
    (ψ : 𝓢(ℝ, ℂ)) (X H R Δ δ : ℝ) (hX : 0 < X) (hR : 0 < R) (N : ℕ)
    (w : (Fin n → P) → ℂ) (hw : ∀ x, ‖w x‖ ≤ 1)
    (hcut : ∀ x, productPrior μ x ≠ 0 → w x ≠ 0 → H * (∏ i, (x i : ℕ)) ≤ N * X)
    (hsupp : ∀ t : ℝ, H < |t| → 𝓕 ψ t = 0)
    (hsmall : ∀ i (p : P), μ i p ≠ 0 → H * R < (p : ℝ))
    (hlower : ∀ x, productPrior μ x ≠ 0 → w x ≠ 0 → X * Real.exp Δ ≤ ∏ i, (x i : ℝ))
    (hupper : ∀ x, productPrior μ x ≠ 0 → w x ≠ 0 → (∏ i, (x i : ℝ)) ≤ X * R)
    (hpositive : Real.sqrt X * (δ +
      ‖𝓕 ψ 0‖ * (∏ i, C i) * (n : ℝ) ^ n *
        Real.exp ((∑ p : P, (p : ℝ)⁻¹) - Δ / 2)) ≤
      ‖∑ x : Fin n → P, (productPrior μ x : ℂ) * w x * physicalTupleSum P x F ψ X‖) :
    δ ≤ ‖regularInitialAmplitude P μ F ψ X N w‖ := by
  have hnorm (x) : ‖priorSupportedWeight μ w x‖ ≤ 1 := by
    by_cases hp : productPrior μ x = 0
    · simp only [priorSupportedWeight, hp, ite_true, norm_zero, zero_le_one]
    · simpa only [priorSupportedWeight, hp, ite_false] using hw x
  have hpos := hpositive
  rw [← priorSupportedWeight_sum μ w (fun x => physicalTupleSum P x F ψ X)] at hpos
  let E := Finset.univ.filter (fun x : Fin n → P =>
    ¬ Function.Injective x ∧ productPrior μ x ≠ 0 ∧ w x ≠ 0)
  have hEsupport (x) (hx : x ∈ E) : ¬ Function.Injective x ∧ productPrior μ x ≠ 0 ∧ w x ≠ 0 :=
    (Finset.mem_filter.mp hx).2
  have herr := repeated_physical_prior_bound_at P hP μ C hμ hC hbound F hzero henergy
    ψ X H R Δ hX hR hsupp E (fun x hx => (hEsupport x hx).1)
    (fun x hx i => hsmall i (x i)
      ((Finset.prod_ne_zero_iff.mp (hEsupport x hx).2.1) i (Finset.mem_univ i)))
    (fun x hx => hlower x (hEsupport x hx).2.1 (hEsupport x hx).2.2)
    (fun x hx => hupper x (hEsupport x hx).2.1 (hEsupport x hx).2.2)
    w (fun x _ => hw x)
  have heq : (∑ x ∈ Finset.univ.filter (fun x : Fin n → P => ¬ Function.Injective x),
      (productPrior μ x : ℂ) * priorSupportedWeight μ w x * physicalTupleSum P x F ψ X) =
      ∑ x ∈ E, (productPrior μ x : ℂ) * w x * physicalTupleSum P x F ψ X := by
    simp only [E, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hi : Function.Injective x <;> by_cases hp : productPrior μ x = 0 <;>
      by_cases hz : w x = 0 <;> simp [priorSupportedWeight, hi, hp, hz]
  have hresult := regularInitialAmplitude_lower P hP μ F ψ X H hX N
    (priorSupportedWeight μ w)
    (fun x hx => hcut x (priorSupportedWeight_support μ w x hx).1
      (priorSupportedWeight_support μ w x hx).2) hsupp δ
    (‖𝓕 ψ 0‖ * (∏ i, C i) * (n : ℝ) ^ n *
      Real.exp ((∑ p : P, (p : ℝ)⁻¹) - Δ / 2)) hpos (by rw [heq]; exact herr)
  rwa [regularInitialAmplitude_priorSupportedWeight] at hresult

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SupportedHalfInitialAmplitude.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap FourierTransform

theorem primeHalfTests_initialAmplitude_lower_on_support {n : ℕ}
    (P : Finset ℕ) [∀ q : P, NeZero (q : ℕ)] (hP : ∀ q ∈ P, q.Prime)
    (S : (q : P) → Finset (ZMod (q : ℕ))) (favorable : P → Bool)
    (ν : Fin (n + 1) → P → ℝ) (C : Fin (n + 1) → ℝ)
    (hν : ∀ i q, 0 ≤ ν i q) (hC : ∀ i, 0 ≤ C i)
    (hbound : ∀ i (q : P), (q : ℝ) * ν i q ≤ C i)
    (w : (Fin n → P) → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1)
    (E : Finset ℤ) (B : Finset (Fin n → P)) (β δ c : ℝ)
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hc : 0 ≤ c)
    (hmass : β ≤ ∑ x ∈ B, productPrior (Fin.tail ν) x * w x)
    (hbalance : ∀ x ∈ B, ∀ i, (1 / 3 : ℝ) ≤ residueDensity (S (x i)) ∧
      residueDensity (S (x i)) ≤ 2 / 3)
    (hendpoint : ∀ a ∈ E, ∀ q : P, (a : ZMod (q : ℕ)) ∈ S q)
    (hmean : (E.card : ℝ) * δ ≤ ∑ a ∈ E,
      (∑ q : P, (ν 0 q : ℂ) * primePhysicalTest (S q) true (favorable q)
        (a : ZMod (q : ℕ))).re)
    (ψ : 𝓢(ℝ, ℂ)) (X H R Δ η : ℝ) (hX : 0 < X) (hR : 0 < R) (N : ℕ)
    (hψ : ∀ x, 0 ≤ (ψ x).re) (hcE : ∀ a ∈ E, c ≤ (ψ ((a : ℝ) / X)).re) :
    let F : Fin (n + 1) → (q : P) → ZMod (q : ℕ) → ℂ := primeHalfTests P S favorable
    let W := doubledHalfWeight (fun y : Fin (n + 1) → P => (w (Fin.tail y) : ℂ))
    (∀ x, productPrior (Fin.append ν ν) x ≠ 0 → W x ≠ 0 → H * (∏ i, (x i : ℕ)) ≤ N * X) →
    (∀ t : ℝ, H < |t| → 𝓕 ψ t = 0) →
    (∀ i (p : P), ν i p ≠ 0 → H * R < (p : ℝ)) →
    (∀ x, productPrior (Fin.append ν ν) x ≠ 0 → W x ≠ 0 → X * Real.exp Δ ≤ ∏ i, (x i : ℝ)) →
    (∀ x, productPrior (Fin.append ν ν) x ≠ 0 → W x ≠ 0 → (∏ i, (x i : ℝ)) ≤ X * R) →
    Real.sqrt X * (η + ‖𝓕 ψ 0‖ * (∏ i, Fin.append C C i) *
      (((n + 1) + (n + 1) : ℕ) : ℝ) ^ ((n + 1) + (n + 1)) *
        Real.exp ((∑ p : P, (p : ℝ)⁻¹) - Δ / 2)) ≤
      (E.card : ℝ) * (c * (β * (1 / 2 : ℝ) ^ n * δ) ^ 2) →
    η ≤ ‖regularInitialAmplitude P (Fin.append ν ν) (Fin.append F F) ψ X N W‖ := by
  intro F W hcut hsupp hsmall hlower hupper hscale
  have hpositive := primeHalfTests_statistic_lower P hP S favorable (ν 0) (Fin.tail ν) w
    (fun i q => hν i.succ q) hw E B β δ c hβ hδ hc hmass hbalance hendpoint hmean
    ψ X hX hψ hcE
  simp only [Fin.cons_self_tail] at hpositive
  have hW (x : Fin ((n + 1) + (n + 1)) → P) : ‖W x‖ ≤ 1 := by
    have hh (y : Fin (n + 1) → P) : ‖(w (Fin.tail y) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (hw _)]
      exact hw1 _
    change ‖(w (Fin.tail (fun i => x (i.castAdd (n + 1)))) : ℂ) *
      (w (Fin.tail (fun i => x (i.natAdd (n + 1)))) : ℂ)‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_mul (hh _) (hh _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  exact regularInitialAmplitude_lower_on_support P hP (Fin.append ν ν) (Fin.append C C)
    (fun i q => Fin.addCases (fun j => by simpa only [Fin.append_left] using hν j q)
      (fun j => by simpa only [Fin.append_right] using hν j q) i)
    (fun i => Fin.addCases (fun j => by simpa only [Fin.append_left] using hC j)
      (fun j => by simpa only [Fin.append_right] using hC j) i)
    (fun i q => Fin.addCases (fun j => by simpa only [Fin.append_left] using hbound j q)
      (fun j => by simpa only [Fin.append_right] using hbound j q) i)
    (Fin.append F F)
    (fun i q => Fin.addCases (fun j => by simpa only [Fin.append_left, F] using (primeHalfTests_sum (n := n) P S favorable j q))
      (fun j => by simpa only [Fin.append_right, F] using (primeHalfTests_sum (n := n) P S favorable j q)) i)
    (fun i q => Fin.addCases (fun j => by simpa only [Fin.append_left, F] using (primeHalfTests_energy (n := n) P S favorable j q))
      (fun j => by simpa only [Fin.append_right, F] using (primeHalfTests_energy (n := n) P S favorable j q)) i)
    ψ X H R Δ η hX hR N W hW hcut hsupp
    (fun i q => Fin.addCases
      (fun j hj => hsmall j q (by simpa only [Fin.append_left] using hj))
      (fun j hj => hsmall j q (by simpa only [Fin.append_right] using hj)) i) hlower hupper (hscale.trans hpositive)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/UniformSupportedInitialAmplitude.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators SchwartzMap FourierTransform


theorem uniform_supported_initial_amplitude (r : ℕ) (z A B Bs a c δ : ℝ)
    (hz : 1 ≤ z) (ha : 0 < a) (hc : 0 < c) (hδ : 0 < δ)
    (hBs : 2 * (A + B + 2 * Real.log 4 +
      (4 * (Real.log 2 + 2) + 2 * Real.log 2 + 4) + 3) ≤ Bs)
    (ψ : 𝓢(ℝ, ℂ)) (T : ℝ)
    (hψ : ∀ x, 0 ≤ (ψ x).re) (hsupp : ∀ t : ℝ, T < |t| → 𝓕 ψ t = 0) :
    ∀ᶠ m : ℕ in atTop, ∀ (L Y X Δ R : ℝ),
      0 < L → L ≤ m → (m : ℝ) ≤ z * L →
      0 < Y → Y ≤ Real.exp L → 0 < X → 0 < R →
      (Bs + 8 * Real.log z) * m ≤ Δ →
      ∀ (P : Finset ℕ) [∀ q : P, NeZero (q : ℕ)] (_hP : ∀ q ∈ P, q.Prime),
      ∀ (S : (q : P) → Finset (ZMod (q : ℕ))) (favorable : P → Bool)
        (ν : Fin ((m + r) + 1) → P → ℝ) (C : Fin ((m + r) + 1) → ℝ),
      (∀ i q, 0 ≤ ν i q) → (∀ i, 0 ≤ C i) →
      (∀ i (q : P), (q : ℝ) * ν i q ≤ C i) →
      (∏ i, Fin.append C C i) * L ^ (2 * m) ≤ Real.exp (A * m) →
      (∑ p : P, (p : ℝ)⁻¹) ≤ B * m →
      ∀ (w : (Fin (m + r) → P) → ℝ) (E : Finset ℤ)
        (balanced : Finset (Fin (m + r) → P)),
      (∀ x, 0 ≤ w x) → (∀ x, w x ≤ 1) →
      Real.exp (-(2 * (Real.log 2 + 2)) * m) ≤
        ∑ x ∈ balanced, productPrior (Fin.tail ν) x * w x →
      (∀ x ∈ balanced, ∀ i, (1 / 3 : ℝ) ≤ residueDensity (S (x i)) ∧
        residueDensity (S (x i)) ≤ 2 / 3) →
      a * Real.sqrt X / Y ^ 3 ≤ (E.card : ℝ) →
      (∀ e ∈ E, c ≤ (ψ ((e : ℝ) / X)).re) →
      (∀ e ∈ E, ∀ q : P, (e : ZMod (q : ℕ)) ∈ S q) →
      (E.card : ℝ) * δ ≤ ∑ e ∈ E,
        (∑ q : P, (ν 0 q : ℂ) * primePhysicalTest (S q) true (favorable q)
          (e : ZMod (q : ℕ))).re →
      (∀ i (q : P), ν i q ≠ 0 → T * R < (q : ℝ)) →
      ∀ N : ℕ,
      let W := doubledHalfWeight (fun y : Fin ((m + r) + 1) → P => (w (Fin.tail y) : ℂ))
      (∀ x, productPrior (Fin.append ν ν) x ≠ 0 → W x ≠ 0 →
        T * (∏ i, (x i : ℕ)) ≤ N * X) →
      (∀ x, productPrior (Fin.append ν ν) x ≠ 0 → W x ≠ 0 →
        X * Real.exp Δ ≤ ∏ i, (x i : ℝ)) →
      (∀ x, productPrior (Fin.append ν ν) x ≠ 0 → W x ≠ 0 →
        (∏ i, (x i : ℝ)) ≤ X * R) →
      let F : Fin ((m + r) + 1) → (q : P) → ZMod (q : ℕ) → ℂ := primeHalfTests P S favorable
      Real.exp (-(6 * Real.log 2 + 13) * m) ≤
        ‖regularInitialAmplitude P (Fin.append ν ν) (Fin.append F F) ψ X N W‖ := by
  have hbudget := eventual_initial_amplitude_error_budget r z ‖𝓕 ψ 0‖ A B Bs a c δ
    (2 * (Real.log 2 + 2)) hz ha hc hδ (by nlinarith only [hBs])
  filter_upwards [hbudget] with m hbudget
  intro L Y X Δ R hL hLm hmL hY hYL hX hR hgap P _ hP S favorable ν C
    hν hC hbound hnorm hmass w E balanced hw hw1 hbalanced hbalance hE hcE hendpoint hmean
    hsmall N W hcut hlower hupper F
  have hprod : 0 ≤ ∏ i, Fin.append C C i := Finset.prod_nonneg (fun i _ => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using hC j
    · simpa only [Fin.append_right] using hC j)
  have hs := hbudget L Y X (E.card : ℝ) (∏ i, Fin.append C C i)
    (∑ p : P, (p : ℝ)⁻¹) Δ (m + r) hL hLm hmL hY hYL hX.le le_rfl
    hE hprod hnorm hmass hgap
  have hrate : 2 * (2 * (Real.log 2 + 2)) + 2 * Real.log 2 + 5 =
      6 * Real.log 2 + 13 := by ring
  rw [hrate] at hs
  have hcount : ((m + r) + 1) + ((m + r) + 1) = 2 * (m + (r + 1)) := by omega
  exact primeHalfTests_initialAmplitude_lower_on_support P hP S favorable ν C
    hν hC hbound w hw hw1 E balanced (Real.exp (-(2 * (Real.log 2 + 2)) * m)) δ c
    (Real.exp_nonneg _) hδ.le hc.le hbalanced hbalance hendpoint hmean
    ψ X T R Δ (Real.exp (-(6 * Real.log 2 + 13) * m)) hX hR N hψ hcE
    hcut hsupp hsmall hlower hupper (by simpa only [hcount] using hs)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialMovingFrequency.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical

theorem eventual_initial_giant_frequency (k : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ L : ℝ in atTop, ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
      ∀ (T : ℕ → ℝ) (W Y G : ℝ),
      W - Y ≤ A * spectatorBulkCount k L →
      Real.exp ((1 / 20 : ℝ) * L) - 2 ≤ G →
      ∀ p : P, smoothGiantPrior P logCellProfile G p ≠ 0 →
        movingProductNaturalCutoff T W Y ((spectatorBulkCount k L : ℝ) / 4) 0 < (p : ℕ) := by
  have hlarge := (Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 20))).eventually
      (eventually_ge_atTop (8 : ℝ))
  filter_upwards [eventual_polynomial_log_budget (A + 2) ((k : ℝ) ^ 4) (1 / 20) (1 / 2) 1
      (by linarith) (by positivity) (by norm_num) (by norm_num),
    hlarge, eventually_ge_atTop (0 : ℝ)] with L hbudget hlarge hL
  intro P hP T W Y G hW hG p hp
  let m : ℝ := spectatorBulkCount k L
  change W - Y ≤ A * m at hW
  change 8 ≤ Real.exp ((1 / 20 : ℝ) * L) at hlarge
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hroot : Real.sqrt m ≤ m + 1 := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · linarith
    · nlinarith [sq_nonneg m]
  have hb := hbudget m hm (spectatorBulkCount_upper k L hL)
  simp only [pow_one] at hb
  have he : movingProductFrequencyExponent T W Y (m / 4) 0 < G - 1 := by
    simp only [movingProductFrequencyExponent, movingProductExponent, pow_zero, one_mul]
    rw [show 4 * (m / 4) = m by ring]
    have ha := mul_nonneg hA hm
    nlinarith only [hW, hG, hlarge, hroot, hb, hm, hA]
  have hbound : (movingProductNaturalCutoff T W Y (m / 4) 0 : ℝ) < (p : ℝ) := by
    apply (Nat.floor_le (Real.exp_pos _).le).trans_lt
    apply (Real.exp_lt_exp.mpr he).trans
    exact (smoothGiantPrior_active_bounds P hP logCellProfile G logCellProfile_zero_outside p hp).1
  exact_mod_cast hbound

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeMaskExtension.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical

noncomputable def primeMaskExtension (P : Finset ℕ)
    (sets : ∀ p : ℕ, Finset (ZMod p)) (p : ℕ) : Finset (ZMod p) :=
  if p ∈ P then sets p else {0}

theorem primeMaskExtension_eq (P : Finset ℕ) (sets : ∀ p : ℕ, Finset (ZMod p))
    (p : ℕ) (hp : p ∈ P) : primeMaskExtension P sets p = sets p := by
  simp only [primeMaskExtension, ite_eq_left hp]

theorem primeMaskExtension_data (P : Finset ℕ) (sets : ∀ p : ℕ, Finset (ZMod p))
    (hsets : ∀ p ∈ P, (sets p).Nonempty ∧ (sets p).card < p)
    (p : ℕ) (hp : p.Prime) :
    (primeMaskExtension P sets p).Nonempty ∧ (primeMaskExtension P sets p).card < p := by
  by_cases hmem : p ∈ P
  · rw [primeMaskExtension_eq P sets p hmem]
    exact hsets p hmem
  · simp only [primeMaskExtension, ite_eq_right hmem, Finset.singleton_nonempty,
      Finset.card_singleton, true_and]
    exact hp.one_lt

theorem tailPrimeMaskExtension_data {A B : Set ℕ} (hA : A.Infinite) (hB : B.Infinite)
    (N : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hdis : ∀ p ∈ P, Disjoint (tailResidues A N p) (negTailResidues B N p)) :
    ∀ p, p.Prime →
      (primeMaskExtension P (tailDensityMask A N) p).Nonempty ∧
      (primeMaskExtension P (tailDensityMask A N) p).card < p := by
  apply primeMaskExtension_data P (tailDensityMask A N)
  intro p hp
  let : NeZero p := ⟨(hP p hp).ne_zero⟩
  exact ⟨tailDensityMask_nonempty hA N p (hP p hp).pos,
    tailDensityMask_card_lt hB N p (hP p hp).pos (hdis p hp)⟩

theorem normalizedResidueFamily_primeMaskExtension (P : Finset ℕ)
    (sets : ∀ p : ℕ, Finset (ZMod p)) (p : ℕ) (hp : p ∈ P) :
    normalizedResidueFamily (primeMaskExtension P sets) p = normalizedResidueFamily sets p := by
  unfold normalizedResidueFamily
  split
  · rfl
  · rw [primeMaskExtension_eq P sets p hp]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialPrimeWindow.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter

theorem eventual_linear_product_prime_window (H C z α : ℝ) (hC : 0 ≤ C) (hα : 0 < α) :
    ∀ᶠ L : ℝ in atTop, ∀ m : ℕ, (m : ℝ) ≤ z * L →
      ∀ D : ℝ, D ≤ C * m → ∀ p : ℕ,
        Real.exp (Real.exp (α * L)) ≤ (p : ℝ) → H * Real.exp D < (p : ℝ) := by
  have hlinear := ((isLittleO_pow_exp_pos_mul_atTop 1 hα).const_mul_left (C * z)).bound
    (show (0 : ℝ) < 1 / 4 by norm_num)
  have hconstant := (Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop hα)).eventually (eventually_ge_atTop (4 * H))
  filter_upwards [hlinear, hconstant] with L hlinear hconstant m hm D hD p hp
  simp only [Function.comp_apply, id_eq] at hconstant
  have hl : C * z * L ≤ (1 / 4 : ℝ) * Real.exp (α * L) := by
    apply (le_abs_self _).trans
    simpa only [Real.norm_eq_abs, pow_one, abs_of_pos (Real.exp_pos _)] using hlinear
  have hd : D ≤ C * z * L := by
    have hh := mul_le_mul_of_nonneg_left hm hC
    linarith
  calc
    H * Real.exp D ≤ Real.exp H * Real.exp D :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp H]) (Real.exp_nonneg _)
    _ = Real.exp (H + D) := (Real.exp_add _ _).symm
    _ < Real.exp (Real.exp (α * L)) := Real.exp_lt_exp.mpr (by
      nlinarith only [hl, hd, hconstant, Real.exp_pos (α * L)])
    _ ≤ _ := hp

end Ostmann

end OAI

end
