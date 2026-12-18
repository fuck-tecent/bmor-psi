import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteQuadraticScale
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WholePrimeGrid
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternBulkKernel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOccurrenceRelabel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicRepeatedMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkBoxReassembly
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingLeafAmplitude
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ScheduledHistoryEmbedding
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteReconstructedCoprimality
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LeafFrequencyBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotTwoCoordinates
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.OriginalAveragedTransfer

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/DyadicShellBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter Asymptotics

theorem dyadic_shell_count_bound (C T : ℝ) (hC : 0 ≤ C) (hT : 1 ≤ T)
    (M : ℕ) (hM : (M : ℝ) ≤ Real.exp (C * T)) :
    (Nat.log 2 M + 1 : ℝ) ≤ (2 + C / Real.log 2) * T := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hM0 : M = 0
  · subst M
    simp only [Nat.log_zero_right, Nat.cast_zero, zero_add]
    have hdiv : 0 ≤ C / Real.log 2 := div_nonneg hC hl2.le
    nlinarith
  · have hp : (2 : ℝ) ^ (Nat.log 2 M) ≤ M := by exact_mod_cast Nat.pow_log_le_self 2 hM0
    have hlog : (Nat.log 2 M : ℝ) * Real.log 2 ≤ C * T := by
      calc
        _ = Real.log ((2 : ℝ) ^ (Nat.log 2 M)) := (Real.log_pow _ _).symm
        _ ≤ Real.log M := Real.log_le_log (by positivity) hp
        _ ≤ C * T := (Real.log_le_iff_le_exp (by exact_mod_cast Nat.pos_of_ne_zero hM0)).mpr hM
    have hh : (Nat.log 2 M : ℝ) ≤ (C / Real.log 2) * T := by
      apply (le_div_iff₀ hl2).mpr at hlog
      convert hlog using 1
      ring
    linarith

theorem eventual_dyadic_shell_budget (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ M : ℕ, (M : ℝ) ≤ Real.exp (C * T) →
      (Nat.log 2 M + 1 : ℝ) ≤ Real.exp (ε * T ^ (9999999 / 10000000 : ℝ)) := by
  let D := 2 + C / Real.log 2
  have hD : 1 ≤ D := by
    have : 0 ≤ C / Real.log 2 := div_nonneg hC (Real.log_pos (by norm_num)).le
    dsimp [D]
    linarith
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hκ : (0 : ℝ) < 9999999 / 10000000 := by norm_num
  have hl := (isLittleO_log_rpow_atTop hκ).bound (show 0 < ε / 2 by positivity)
  have hp := (tendsto_rpow_atTop hκ).eventually_ge_atTop (2 * Real.log D / ε)
  filter_upwards [hl, hp, eventually_ge_atTop (1 : ℝ)] with T hlog hpow hT M hM
  apply (dyadic_shell_count_bound C T hC hT M hM).trans
  apply (Real.log_le_iff_le_exp (mul_pos hD0 (by linarith))).mp
  rw [Real.log_mul hD0.ne' (by linarith : T ≠ 0)]
  have hh : Real.log T ≤ ε / 2 * T ^ (9999999 / 10000000 : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hT),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ T) _)] using hlog
  have hc := (div_le_iff₀ hε).mp hpow
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeGridResidueLift.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem primeGridLabel_lift {N q : ℕ} [NeZero q] (s h : ℝ)
    (c₀ : Fin N × (ZMod q)ˣ) (p : ℕ)
    (hp : p ∈ primeCellSupport q (gridResidue (N := N) (q := q)) (gridLower s h) (gridUpper s h)) :
    (p : ZMod q) =
      ((primeCellLabel q gridResidue (gridLower s h) (gridUpper s h) c₀ p).2 : ZMod q) := by
  have hc := primeCellLabel_mem q gridResidue (gridLower s h) (gridUpper s h) c₀ p hp
  have hr := (mem_primeLogCellSet_iff.mp hc).2.1
  have he := (ZMod.natCast_eq_natCast_iff _ _ q).mpr hr
  simpa only [gridResidue, ZMod.natCast_zmod_val] using he

theorem bulkResidueEquiv_spectator_lift {I J : Type*} [Fintype I]
    (r : ℕ) (p : I → ℕ)
    (hc : Pairwise (fun i j => (bulkResidueModuli r p i).Coprime (bulkResidueModuli r p j)))
    (value : J → ℕ) (z : J → (ZMod (∏ i, bulkResidueModuli r p i))ˣ)
    (hz : ∀ j, (value j : ZMod (∏ i, bulkResidueModuli r p i)) = (z j : ZMod _))
    (i : I) (j : J) :
    (value j : ZMod (p i)) = ((bulkResidueEquiv r p hc z).2 i j : ZMod (p i)) := by
  have he := congrArg (ZMod.castHom
    (Finset.dvd_prod_of_mem (bulkResidueModuli r p) (Finset.mem_univ (Sum.inr i : Unit ⊕ I)))
    (ZMod (p i))) (hz j)
  rw [map_natCast] at he
  change (value j : ZMod (p i)) =
    ((show (ZMod (p i))ˣ from crtUnitEquiv (bulkResidueModuli r p) hc (z j) (.inr i)) : ZMod (p i))
  rw [crtUnitEquiv_apply]
  exact he

theorem bulkResidueEquiv_frequency_lift {I J : Type*} [Fintype I]
    (r : ℕ) (p : I → ℕ)
    (hc : Pairwise (fun i j => (bulkResidueModuli r p i).Coprime (bulkResidueModuli r p j)))
    (value : J → ℕ) (z : J → (ZMod (∏ i, bulkResidueModuli r p i))ˣ)
    (hz : ∀ j, (value j : ZMod (∏ i, bulkResidueModuli r p i)) = (z j : ZMod _))
    (j : J) :
    (value j : ZMod r) = ((bulkResidueEquiv r p hc z).1 j : ZMod r) := by
  have he := congrArg (ZMod.castHom
    (Finset.dvd_prod_of_mem (bulkResidueModuli r p) (Finset.mem_univ (Sum.inl () : Unit ⊕ I)))
    (ZMod r)) (hz j)
  rw [map_natCast] at he
  change (value j : ZMod r) =
    ((show (ZMod r)ˣ from crtUnitEquiv (bulkResidueModuli r p) hc (z j) (.inl ())) : ZMod r)
  rw [crtUnitEquiv_apply]
  exact he

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeSubsetLogMeasure.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators

noncomputable def primeSubsetLogMeasure (S : Finset ℕ) (Z : ℝ) : Measure ℝ :=
  ENNReal.ofReal Z • ∑ p ∈ S, ENNReal.ofReal ((p : ℝ)⁻¹) • Measure.dirac (Real.log p)

instance finite_primeSubsetLogMeasure (S : Finset ℕ) (Z : ℝ) :
    IsFiniteMeasure (primeSubsetLogMeasure S Z) := by
  unfold primeSubsetLogMeasure
  exact (∑ p ∈ S, ENNReal.ofReal ((p : ℝ)⁻¹) • Measure.dirac (Real.log p)).smul_finite
    ENNReal.ofReal_ne_top

theorem BulkIntegrand.average_primeSubset {σ : Type*} [Fintype σ]
    (f : BulkIntegrand σ) (S : Finset ℕ) (Z : ℝ) (hZ : 0 ≤ Z) (i : σ) (x : σ → ℝ) :
    f.average (primeSubsetLogMeasure S Z) i x =
      (Z : ℂ) * ∑ p ∈ S, f (Function.update x i (Real.log p)) * ((p : ℝ)⁻¹ : ℂ) := by
  change (∫ t, f (Function.update x i t) ∂primeSubsetLogMeasure S Z) = _
  rw [primeSubsetLogMeasure, integral_smul_measure, ENNReal.toReal_ofReal hZ,
    integral_finsetSum_measure]
  · congr 1
    apply Finset.sum_congr rfl
    intro p _
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity),
      Complex.real_smul, mul_comm]
    simp only [Complex.ofReal_inv, Complex.ofReal_natCast]
  · intro p _
    exact f.slice_integrable _ i x


theorem BulkIntegrand.average_originalPrimePrior {σ : Type*} [Fintype σ]
    (f : BulkIntegrand σ) (P S : Finset ℕ) (hSP : S ⊆ P) (i : σ) (x : σ → ℝ) :
    f.average (primeSubsetLogMeasure S (∑ p ∈ S, (p : ℝ)⁻¹)⁻¹) i x =
      ∑ p : P, (primeSubsetPrior P S p : ℂ) * f (Function.update x i (Real.log (p : ℕ))) := by
  rw [f.average_primeSubset S _ (inv_nonneg.mpr (Finset.sum_nonneg fun p _ => by positivity)),
    primeSubsetPrior_mean P S hSP (fun p => f (Function.update x i (Real.log p)))]
  simp only [Complex.ofReal_inv]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  exact mul_comm _ _


theorem BulkIntegrand.primeSubset_deletion_bound {σ : Type*} [Fintype σ]
    (f : BulkIntegrand σ) (S D : Finset ℕ) (Z C : ℝ) (hZ : 0 ≤ Z)
    (hF : ∀ x, ‖f x‖ ≤ C) (i : σ) (x : σ → ℝ) :
    ‖f.average (primeSubsetLogMeasure S Z) i x -
      f.average (primeSubsetLogMeasure (S \ D) Z) i x‖ ≤
        Z * C * ∑ p ∈ S ∩ D, (p : ℝ)⁻¹ := by
  let g := fun p : ℕ => f (Function.update x i (Real.log p)) * ((p : ℝ)⁻¹ : ℂ)
  have he : (∑ p ∈ S, g p) - (∑ p ∈ S \ D, g p) = ∑ p ∈ S ∩ D, g p := by
    have h := Finset.sum_inter_add_sum_sdiff S D g
    exact sub_eq_iff_eq_add.mpr h.symm
  rw [f.average_primeSubset S Z hZ, f.average_primeSubset (S \ D) Z hZ, ← mul_sub, he,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg hZ]
  calc
    _ ≤ Z * ∑ p ∈ S ∩ D, C * (p : ℝ)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ hZ
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro p _
      change ‖f _ * _‖ ≤ _
      rw [norm_mul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ (p : ℝ)⁻¹)]
      exact mul_le_mul_of_nonneg_right (hF _) (by positivity)
    _ = _ := by rw [← Finset.mul_sum]; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeSubsetCellMixture.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators

theorem primeSubsetLogMeasure_cells {C : Type*} [Fintype C]
    (q : ℕ) (a : C → ℕ) (u v : C → ℝ) (Z : ℝ)
    (hsep : ∀ c d, c ≠ d → ¬Nat.ModEq q (a c) (a d) ∨ v c ≤ u d ∨ v d ≤ u c) :
    primeSubsetLogMeasure (primeCellSupport q a u v) Z =
      bulkCellMixture Z (fun c => primeLogCellMeasure q (a c) (u c) (v c)) := by
  unfold primeSubsetLogMeasure primeCellSupport bulkCellMixture primeLogCellMeasure
  congr 1
  apply Finset.sum_biUnion
  intro c _ d _ hcd
  exact primeLogCellSet_disjoint q (a c) (a d) (u c) (v c) (u d) (v d) (hsep c d hcd)


theorem BulkIntegrand.average_originalPrimeCells {σ C : Type*} [Fintype σ] [Fintype C]
    (f : BulkIntegrand σ) (P : Finset ℕ) (q : ℕ) (a : C → ℕ) (u v : C → ℝ)
    (hSP : primeCellSupport q a u v ⊆ P)
    (hsep : ∀ c d, c ≠ d → ¬Nat.ModEq q (a c) (a d) ∨ v c ≤ u d ∨ v d ≤ u c)
    (i : σ) (x : σ → ℝ) :
    let S := primeCellSupport q a u v
    f.average (bulkCellMixture (∑ p ∈ S, (p : ℝ)⁻¹)⁻¹
      (fun c => primeLogCellMeasure q (a c) (u c) (v c))) i x =
      ∑ p : P, (primeSubsetPrior P S p : ℂ) * f (Function.update x i (Real.log (p : ℕ))) := by
  dsimp only
  have h := f.average_originalPrimePrior P (primeCellSupport q a u v) hSP i x
  simpa only [primeSubsetLogMeasure_cells q a u v _ hsep] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PairedScheduledHistory.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

def pairFrequencyTrees (S : Finset ℤ) : (n : ℕ) →
    FrequencyTree S n → FrequencyTree S n → FrequencyTree (S × S) n
  | 0, a, b => (a, b)
  | n + 1, a, b => ((a.1, b.1), pairFrequencyTrees S n a.2.1 b.2.1,
      pairFrequencyTrees S n a.2.2 b.2.2)

theorem frequencyPairProjection_pair (S : Finset ℤ) (n : ℕ)
    (a b : FrequencyTree S n) (side : Bool) :
    frequencyPairProjection S n side (pairFrequencyTrees S n a b) = if side then b else a := by
  induction n with
  | zero => cases side <;> rfl
  | succ n ih =>
    change ((if side then b.1 else a.1),
      frequencyPairProjection S n side (pairFrequencyTrees S n a.2.1 b.2.1),
      frequencyPairProjection S n side (pairFrequencyTrees S n a.2.2 b.2.2)) = _
    rw [ih, ih]
    cases side <;> rfl

theorem pairFrequencyTrees_projections (S : Finset ℤ) (n : ℕ)
    (t : FrequencyTree (S × S) n) :
    pairFrequencyTrees S n (frequencyPairProjection S n false t)
      (frequencyPairProjection S n true t) = t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (t.1,
      pairFrequencyTrees S n (frequencyPairProjection S n false t.2.1)
        (frequencyPairProjection S n true t.2.1),
      pairFrequencyTrees S n (frequencyPairProjection S n false t.2.2)
        (frequencyPairProjection S n true t.2.2)) = t
    rw [ih, ih]


def pairedFrequencyEquiv (S : Finset ℤ) (n : ℕ) :
    (FrequencyTree S n × FrequencyTree S n) ≃ FrequencyTree (S × S) n where
  toFun t := pairFrequencyTrees S n t.1 t.2
  invFun t := (frequencyPairProjection S n false t, frequencyPairProjection S n true t)
  left_inv t := by simp only [frequencyPairProjection_pair, Bool.false_eq_true, ite_false, ite_true]
  right_inv := pairFrequencyTrees_projections S n

noncomputable def pairedScheduledHistoryEmbedding (V : ℕ → ℕ) (hV : Monotone V) (n : ℕ) :
    (NonzeroScheduledHistory V n × NonzeroScheduledHistory V n) ↪
      FrequencyTree (((transferFrequencyRange (V n)).erase 0) ×
        ((transferFrequencyRange (V n)).erase 0)) n :=
  (Function.Embedding.prodMap (scheduledHistoryEmbedding V hV n) (scheduledHistoryEmbedding V hV n)).trans
    (pairedFrequencyEquiv ((transferFrequencyRange (V n)).erase 0) n).toEmbedding

theorem pairedScheduledHistoryEmbedding_projection (V : ℕ → ℕ) (hV : Monotone V) (n : ℕ)
    (a : NonzeroScheduledHistory V n × NonzeroScheduledHistory V n) (side : Bool) :
    frequencyTreeMap Subtype.val n
      (frequencyPairProjection ((transferFrequencyRange (V n)).erase 0) n side
        (pairedScheduledHistoryEmbedding V hV n a)) =
      scheduledFrequencyHistory V n (if side then a.2.val else a.1.val) := by
  change frequencyTreeMap Subtype.val n (frequencyPairProjection _ n side
    (pairFrequencyTrees _ n (scheduledHistoryEmbedding V hV n a.1)
      (scheduledHistoryEmbedding V hV n a.2))) = _
  rw [frequencyPairProjection_pair]
  cases side <;> exact scheduledHistoryEmbedding_map V hV n _


theorem pairedScheduledHistoryEmbedding_leaf (V : ℕ → ℕ) (hV : Monotone V) (n : ℕ)
    (a : NonzeroScheduledHistory V n × NonzeroScheduledHistory V n) :
    frequencyLeafWeight (pairedFrequencyLeaf ((transferFrequencyRange (V n)).erase 0) (V 0)) n
      (pairedScheduledHistoryEmbedding V hV n a) = 1 := by
  rw [← frequencyLeafWeight_pair_projection]
  change frequencyLeafWeight _ n
      (frequencyPairProjection _ n false (pairFrequencyTrees _ n (scheduledHistoryEmbedding V hV n a.1)
        (scheduledHistoryEmbedding V hV n a.2))) *
    frequencyLeafWeight _ n
      (frequencyPairProjection _ n true (pairFrequencyTrees _ n (scheduledHistoryEmbedding V hV n a.1)
        (scheduledHistoryEmbedding V hV n a.2))) = 1
  simp only [frequencyPairProjection_pair, Bool.false_eq_true, ite_false, ite_true,
    scheduledHistoryEmbedding_leaf_cutoff, one_mul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentInitialAmplitude.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

theorem initial_constituent_word_prod {I : Type*} (role : I → CopyScheduleRole)
    (size : I → ℕ) (x : (Σ i, Fin (size i)) → ℕ) (a : CopyScheduleAtoms role 0) :
    ((scheduleConstituentWord role size 0 a).map (fun i => x i.val)).prod =
      ∏ k, x ⟨a.val, k⟩ := by
  rw [scheduleConstituentWord_prod]
  rfl

theorem initial_constituent_pairwise {I : Type*} (role : I → CopyScheduleRole)
    (size : I → ℕ) (x : (Σ i, Fin (size i)) → ℕ) :
    Pairwise (fun i j : SurvivingConstituent role size 0 => (x i.val).Coprime (x j.val)) ↔
      Pairwise (fun i j => (x i).Coprime (x j)) := by
  constructor
  · intro h i j hij
    exact h (show (⟨i, trivial⟩ : SurvivingConstituent role size 0) ≠ ⟨j, trivial⟩ from
      fun he => hij (congrArg Subtype.val he))
  · intro h i j hij
    exact h (fun he => hij (Subtype.ext he))

noncomputable def sampledTuplePhase {I : Type*} [Fintype I]
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (center : ∀ p : ℕ, ZMod p) (v : ℤ) (x : I → P) : ℂ := by
  letI : ∀ i, NeZero (x i : ℕ) := fun i => ⟨(hP _ (x i).property).ne_zero⟩
  exact tupleGraphPhase (fun i => (x i : ℕ)) (fun i => χ i (x i))
    (fun i => center (x i)) v

theorem scheduledSamplePhase_zero {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : I → ℕ → ℂ) (pivot : ℕ → I) (v : ℤ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (x : I → P)
    (hκ : ∀ i (p : P), κ i p =
      @primitiveGaussPhase p.val ⟨(hP p p.property).ne_zero⟩ (χ i p))
    (center : ∀ p : ℕ, ZMod p) :
    scheduledSamplePhase role χ κ pivot 0 v P hP (fun i => x i.val) center =
      sampledTuplePhase P hP χ center v x := by
  let : ∀ i, Fact (x i : ℕ).Prime := fun i => ⟨hP _ (x i).property⟩
  exact (tupleGraphPhase_eq_scheduled role χ κ pivot (fun i => (x i : ℕ)) center
    (fun i => hκ i (x i)) v).symm


theorem constituentPrimeGuardedAmplitude_zero {I D : Type*} [Fintype I] [Fintype D]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (hκ : ∀ i (p : P), κ i p =
      @primitiveGaussPhase p.val ⟨(hP p p.property).ne_zero⟩ (χ i p))
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → ℤ)
    (center : ∀ p : ℕ, ZMod p) :
    constituentPrimeGuardedAmplitude role size χ κ pivot 0 P hP Q
      childBound pivotBound ranges leaf hist center =
    ∑ x : (Σ i, Fin (size i)) → P,
      ((∏ i, primeSubsetPrior P (Q i) (x i) : ℝ) : ℂ) *
      ∑ d, fullAtomTransferWeight role childBound pivotBound ranges leaf 0
        (fun a => ∏ k, (x ⟨a.val, k⟩ : ℕ)) (hist d) *
        (if Pairwise (fun i j => (x i : ℕ).Coprime (x j : ℕ)) then
          sampledTuplePhase P hP χ center (hist d) x else 0) := by
  let ρ := fun i : Σ j, Fin (size j) => role i.1
  let e : ((Σ i, Fin (size i)) → P) ≃ (SurvivingConstituent role size 0 → P) :=
    Equiv.arrowCongr (initialSurvivorEquiv ρ) (Equiv.refl P)
  unfold constituentPrimeGuardedAmplitude
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro x _
  have hprior : (∏ i : SurvivingConstituent role size 0,
      scheduledRolePrior ρ (fun j => primeSubsetPrior P (Q j)) 0 i (e x i)) =
      ∏ i, primeSubsetPrior P (Q i) (x i) :=
    (initialSurvivorEquiv ρ).prod_comp (fun i : SurvivingConstituent role size 0 =>
      primeSubsetPrior P (Q i.val) (x i.val)) |>.symm
  apply congrArg₂ (fun a b : ℂ => a * b)
  · exact congrArg (fun r : ℝ => (r : ℂ)) hprior
  apply Finset.sum_congr rfl
  intro d _
  have hword : (fun v => ((scheduleConstituentWord role size 0 v).map
      (fun i => (e x i : ℕ))).prod) = (fun a => ∏ k, (x ⟨a.val, k⟩ : ℕ)) := by
    funext a
    exact initial_constituent_word_prod role size (fun i => (x i : ℕ)) a
  rw [hword]
  congr 1
  have hpair := initial_constituent_pairwise role size (fun i => (x i : ℕ))
  change (if Pairwise (fun i j : SurvivingConstituent role size 0 =>
      (x i.val : ℕ).Coprime (x j.val : ℕ)) then _ else 0) = _
  rw [hpair]
  split_ifs
  · exact scheduledSamplePhase_zero ρ χ κ pivot (hist d) P hP x hκ center
  · rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledPhaseNorm.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem initialRegularUnary_norm_le_one {I : Type*}
    (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p) (κ : I → ℕ → ℂ)
    (hκ : ∀ i p, ‖κ i p‖ ≤ 1) (i : I) (v : ℤ) (p : ℕ) :
    ‖initialRegularUnary χ κ i v p‖ ≤ 1 := by
  unfold initialRegularUnary regularUnary
  rw [norm_mul]
  exact (mul_le_mul (hκ i p) (character_zpow_norm_le_one _ _ _)
    (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem scheduledPrimePhase_norm_le_one {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : I → ℕ → ℂ) (hκ : ∀ i p, ‖κ i p‖ ≤ 1) (pivot : ℕ → I)
    (n : ℕ) (t : FrequencyTree ℤ n) (p : CopyScheduleAtoms role n → ℕ)
    [∀ i, Fact (p i).Prime] (center : ∀ p : ℕ, ZMod p) :
    ‖scheduledPrimePhase role χ initialCompleteGraph pivot (initialRegularUnary χ κ)
      n t p center‖ ≤ 1 := by
  apply directedPrimePhase_norm_le_one
  intro i
  exact copyScheduleUnary_norm_le_one χ initialCompleteGraph pivot
    (initialRegularUnary χ κ) (initialRegularUnary_norm_le_one χ κ hκ) n t i.val (p i)

theorem scheduledSamplePhase_norm_le_one {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : I → ℕ → ℂ) (hκ : ∀ i p, ‖κ i p‖ ≤ 1) (pivot : ℕ → I)
    (n : ℕ) (t : FrequencyTree ℤ n) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (q : CopyScheduleAtoms role n → P) (center : ∀ p : ℕ, ZMod p) :
    ‖scheduledSamplePhase role χ κ pivot n t P hP q center‖ ≤ 1 := by
  let : ∀ i, Fact (q i : ℕ).Prime := fun i => ⟨hP _ (q i).property⟩
  exact scheduledPrimePhase_norm_le_one role χ κ hκ pivot n t (fun i => (q i : ℕ)) center

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/RoundedEnergyCutoffs.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter

theorem card_transferFrequencyRange (V : ℕ) : (transferFrequencyRange V).card = 2 * V + 1 := by
  simp only [transferFrequencyRange, Int.card_Icc]
  omega


theorem eventual_rounded_frequency_card (n : ℕ) (d : ℝ) (hd : 0 ≤ d) :
    ∀ᶠ m : ℝ in atTop, ∀ j ≤ n,
      ((transferFrequencyRange (naturalTransferCutoff (d * m) m j)).card : ℝ) ≤
        Real.exp (((2 : ℝ) ^ n * d + 1) * m) := by
  obtain ⟨M, hM⟩ := sqrt_cost_sublinear (2 * (4 : ℝ) ^ n) (Real.log 3) 1
    (by positivity) (by norm_num)
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop (0 : ℝ)] with m hm hm0 j hj
  have hb := hM m hm
  have h2 : (2 : ℝ) ^ j ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hj
  have h4 : (4 : ℝ) ^ j ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) hj
  have he : 0 ≤ transferErrorScale (d * m) m j := by unfold transferErrorScale; positivity
  have hfloor : (naturalTransferCutoff (d * m) m j : ℝ) ≤
      Real.exp (transferErrorScale (d * m) m j) := Nat.floor_le (Real.exp_pos _).le
  have hone : 1 ≤ Real.exp (transferErrorScale (d * m) m j) := Real.one_le_exp he
  rw [card_transferFrequencyRange]
  push_cast
  calc
    _ ≤ 3 * Real.exp (transferErrorScale (d * m) m j) := by linarith
    _ = Real.exp (Real.log 3 + transferErrorScale (d * m) m j) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      unfold transferErrorScale
      have ha := mul_le_mul_of_nonneg_right h2 (mul_nonneg hd hm0)
      have hc := mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg m)
      nlinarith


theorem rounded_bottom_frequency_bound (Δ m : ℝ) :
    (naturalTransferCutoff Δ m 0 : ℝ) ≤ Real.exp (Δ + Real.sqrt (4 * m)) := by
  have h := Nat.floor_le (Real.exp_pos (transferErrorScale Δ m 0)).le
  change (naturalTransferCutoff Δ m 0 : ℝ) ≤ _
  apply h.trans_eq
  congr 1
  simp only [transferErrorScale, pow_zero, one_mul]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentDiagonal.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def constituentRetainedCoefficient {I D : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (n : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)
    (center : ∀ p : ℕ, ZMod p)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P) (M : ℕ)
    (a : (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P) × D) : ℂ := by
  let ρ := fun i : Σ a, Fin (size a) => role i.1
  letI : ∀ h, Fact (a.1 h : ℕ).Prime := fun h => ⟨hP _ (a.1 h).property⟩
  letI : ∀ y, Fact (u y : ℕ).Prime := fun y => ⟨hP _ (u y).property⟩
  exact constituentTransferWeight role size n P Q childBound pivotBound ranges leaf hist u M a *
    retainedPrimePhase (fun h => (a.1 h : ℕ)) (fun y => (u y : ℕ)) center
      (fun h => χ (copyScheduleOrigin n h.val)) (fun y => χ (copyScheduleOrigin n y.val))
      (scheduledRetainedGraph ρ initialCompleteGraph pivot n)
      (fun h => copyScheduleUnary χ initialCompleteGraph pivot (initialRegularUnary χ κ)
        n (hist a.2) h.val (a.1 h))
      (fun y => copyScheduleUnary χ initialCompleteGraph pivot (initialRegularUnary χ κ)
        n (hist a.2) y.val (u y)) M (frequencyRoot n (hist a.2))

noncomputable def constituentPivotDiagonal {I D : Type*} [Fintype I] [Fintype D]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (n : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)
    (center : ∀ p : ℕ, ZMod p)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P) (M : ℕ) : ℂ :=
  pivotDiagonal (fun a => ∏ h, (a.1 h : ℕ)) (fun a => frequencyRoot n (hist a.2))
    (constituentRetainedCoefficient role size χ κ pivot n P hP Q
      childBound pivotBound ranges leaf hist center u M)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentFrequencySupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem constituentTransferWeight_full_ne_zero {I D : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ)
    (P : Finset ℕ) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P) (M : ℕ)
    (a : (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P) × D)
    (hw : constituentTransferWeight role size n P Q childBound pivotBound ranges leaf hist u M a ≠ 0) :
    fullAtomTransferWeight role childBound pivotBound ranges leaf n
      (scheduledInsertedAtoms role n M
        (fun h => ∏ k, (a.1 (constituentH role size n h k) : ℕ))
        (fun y => ∏ k, (u (constituentY role size n y k) : ℕ))) (hist a.2) ≠ 0 := by
  unfold constituentTransferWeight at hw
  split_ifs at hw
  · exact (mul_ne_zero_iff.mp hw).2
  · exact False.elim (hw rfl)

theorem constituentTransferWeight_frequency_unit {I D : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ)
    (P : Finset ℕ) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)
    (hzero : ∀ x, fullAtomTransferWeight role childBound pivotBound ranges leaf 0 x (0 : ℤ) = 0)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P) (M : ℕ)
    (a : (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P) × D)
    (hw : constituentTransferWeight role size n P Q childBound pivotBound ranges leaf hist u M a ≠ 0)
    (p : ℕ) [Fact p.Prime] (s : ℤ) (hs : s ∈ allFrequencyList n (hist a.2))
    (hsmall : s.natAbs < p) : (s : ZMod p) ≠ 0 := by
  have hf := constituentTransferWeight_full_ne_zero role size n P Q childBound pivotBound ranges leaf hist u M a hw
  have hn := fullAtomTransferWeight_all_frequencies_ne_zero role childBound pivotBound ranges leaf
    hzero n _ (hist a.2) hf s hs
  exact isUnit_iff_ne_zero.mp (prime_large_frequency_unit s hn hsmall)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentDiagonalMatching.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical ComplexConjugate

section

variable {I D : Type*} [Fintype I]
variable (role : I → CopyScheduleRole) (size : I → ℕ)
variable (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
variable (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
variable (n : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
variable (Q : (Σ i, Fin (size i)) → Finset ℕ)
variable (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
variable (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)
variable (center : ∀ p : ℕ, ZMod p)
variable (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P) (M : ℕ)

theorem constituentRetainedCoefficient_weight_ne_zero
    (a : (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P) × D)
    (ha : constituentRetainedCoefficient role size χ κ pivot n P hP Q
      childBound pivotBound ranges leaf hist center u M a ≠ 0) :
    constituentTransferWeight role size n P Q childBound pivotBound ranges leaf hist u M a ≠ 0 := by
  unfold constituentRetainedCoefficient at ha
  exact (mul_ne_zero_iff.mp ha).1

include hP in
theorem constituentTransferWeight_prime_injective
    (a : (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P) × D)
    (ha : constituentTransferWeight role size n P Q childBound pivotBound ranges leaf hist u M a ≠ 0) :
    Function.Injective (fun h => (a.1 h : ℕ)) := by
  unfold constituentTransferWeight at ha
  split_ifs at ha with hg
  · intro h k he
    dsimp only at he
    by_contra hne
    have hc := hg (show Sum.inl h ≠ Sum.inl k from fun hh => hne (Sum.inl.inj hh))
    change (a.1 h : ℕ).Coprime (a.1 k : ℕ) at hc
    rw [he] at hc
    exact (hP _ (a.1 k).property).ne_one (by simpa only [Nat.coprime_self] using hc)
  · exact False.elim (ha rfl)

theorem constituentRetainedCoefficient_prime_injective
    (a : (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P) × D)
    (ha : constituentRetainedCoefficient role size χ κ pivot n P hP Q
      childBound pivotBound ranges leaf hist center u M a ≠ 0) :
    Function.Injective (fun h => (a.1 h : ℕ)) := by
  exact constituentTransferWeight_prime_injective role size n P hP Q childBound pivotBound ranges
    leaf hist u M a (constituentRetainedCoefficient_weight_ne_zero role size χ κ pivot n P hP Q
      childBound pivotBound ranges leaf hist center u M a ha)

theorem constituentRetainedCoefficient_root_ne_zero
    (hzero : ∀ x, fullAtomTransferWeight role childBound pivotBound ranges leaf 0 x (0 : ℤ) = 0)
    (a : (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P) × D)
    (ha : constituentRetainedCoefficient role size χ κ pivot n P hP Q
      childBound pivotBound ranges leaf hist center u M a ≠ 0) :
    frequencyRoot n (hist a.2) ≠ 0 := by
  have hw := constituentTransferWeight_full_ne_zero role size n P Q childBound pivotBound ranges
    leaf hist u M a (constituentRetainedCoefficient_weight_ne_zero role size χ κ pivot n P hP Q
      childBound pivotBound ranges leaf hist center u M a ha)
  exact fullAtomTransferWeight_all_frequencies_ne_zero role childBound pivotBound ranges leaf hzero
    n _ (hist a.2) hw _ (frequencyRoot_mem_allFrequencyList n (hist a.2))

theorem constituentPivotDiagonal_permutations [Fintype D]
    (hzero : ∀ x, fullAtomTransferWeight role childBound pivotBound ranges leaf 0 x (0 : ℤ) = 0)
    (hsmall : ∀ d p, p ∈ P → (frequencyRoot n (hist d)).natAbs < p) :
    constituentPivotDiagonal role size χ κ pivot n P hP Q childBound pivotBound ranges leaf hist center u M =
      primePermutationCorrelation P (fun d => frequencyRoot n (hist d))
        (constituentRetainedCoefficient role size χ κ pivot n P hP Q
          childBound pivotBound ranges leaf hist center u M) := by
  unfold constituentPivotDiagonal
  have ht := @prime_pivotDiagonal_eq_correlation
    (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n) D inferInstance inferInstance
    P hP (fun d => frequencyRoot n (hist d))
    (constituentRetainedCoefficient role size χ κ pivot n P hP Q
      childBound pivotBound ranges leaf hist center u M)
    (constituentRetainedCoefficient_prime_injective role size χ κ pivot n P hP Q
      childBound pivotBound ranges leaf hist center u M)
    (constituentRetainedCoefficient_root_ne_zero role size χ κ pivot n P hP Q
      childBound pivotBound ranges leaf hist center u M hzero)
    (fun a _ h => hsmall a.2 _ (a.1 h).property)
  convert ht using 1
  with_reducible exact pivotDiagonal_fintype_eq _ _ _ _ _

end

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentCharacterCoefficient.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical ComplexConjugate

noncomputable def constituentCharacterCoefficient {I D : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (n : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P) (M : ℕ)
    (a : (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P) × D) : ℂ := by
  let ρ := fun i : Σ a, Fin (size a) => role i.1
  letI : ∀ h, Fact (a.1 h : ℕ).Prime := fun h => ⟨hP _ (a.1 h).property⟩
  letI : ∀ y, Fact (u y : ℕ).Prime := fun y => ⟨hP _ (u y).property⟩
  exact constituentTransferWeight role size n P Q childBound pivotBound ranges leaf hist u M a *
    retainedCharacterBranch (fun h => (a.1 h : ℕ)) (fun y => (u y : ℕ))
      (fun h => χ (copyScheduleOrigin n h.val)) (fun y => χ (copyScheduleOrigin n y.val))
      (scheduledRetainedGraph ρ initialCompleteGraph pivot n)
      (fun h => copyScheduleUnary χ initialCompleteGraph pivot (initialRegularUnary χ κ)
        n (hist a.2) h.val (a.1 h))
      (fun y => copyScheduleUnary χ initialCompleteGraph pivot (initialRegularUnary χ κ)
        n (hist a.2) y.val (u y)) M

section

variable {I D : Type*} [Fintype I]
variable (role : I → CopyScheduleRole) (size : I → ℕ)
variable (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
variable (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
variable (n : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
variable (Q : (Σ i, Fin (size i)) → Finset ℕ)
variable (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
variable (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)
variable (center : ∀ p : ℕ, ZMod p)
variable (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P) (M : ℕ)

theorem constituentRetainedCoefficient_matching
    (e : Equiv.Perm (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n))
    (l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P) (d d' : D)
    (hv : frequencyRoot n (hist d) = frequencyRoot n (hist d')) :
    constituentRetainedCoefficient role size χ κ pivot n P hP Q
        childBound pivotBound ranges leaf hist center u M (l, d) *
      conj (constituentRetainedCoefficient role size χ κ pivot n P hP Q
        childBound pivotBound ranges leaf hist center u M (l ∘ e.symm, d')) =
    constituentCharacterCoefficient role size χ κ pivot n P hP Q
        childBound pivotBound ranges leaf hist u M (l, d) *
      conj (constituentCharacterCoefficient role size χ κ pivot n P hP Q
        childBound pivotBound ranges leaf hist u M (l ∘ e.symm, d')) := by
  let : ∀ h, Fact (l h : ℕ).Prime := fun h => ⟨hP _ (l h).property⟩
  let : ∀ h, Fact ((l ∘ e.symm) h : ℕ).Prime := fun h => ⟨hP _ ((l ∘ e.symm) h).property⟩
  let : ∀ y, Fact (u y : ℕ).Prime := fun y => ⟨hP _ (u y).property⟩
  unfold constituentRetainedCoefficient constituentCharacterCoefficient
  dsimp only
  rw [← hv]
  exact retainedPrimePhase_matching (fun h => (l h : ℕ)) (fun y => (u y : ℕ))
    e.symm center _ _ _ _ _ _ _ _ _ _ M _ _ _

theorem constituentPivotDiagonal_characters [Fintype D]
    (hzero : ∀ x, fullAtomTransferWeight role childBound pivotBound ranges leaf 0 x (0 : ℤ) = 0)
    (hsmall : ∀ d p, p ∈ P → (frequencyRoot n (hist d)).natAbs < p) :
    constituentPivotDiagonal role size χ κ pivot n P hP Q childBound pivotBound ranges leaf hist center u M =
      primePermutationCorrelation P (fun d => frequencyRoot n (hist d))
        (constituentCharacterCoefficient role size χ κ pivot n P hP Q
          childBound pivotBound ranges leaf hist u M) := by
  apply Eq.trans (constituentPivotDiagonal_permutations role size χ κ pivot n P hP Q
    childBound pivotBound ranges leaf hist center u M hzero hsmall)
  exact primePermutationCorrelation_congr P (fun d => frequencyRoot n (hist d)) _ _
    (constituentRetainedCoefficient_matching role size χ κ pivot n P hP Q
      childBound pivotBound ranges leaf hist center u M)

end

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentUnweighted.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def constituentUnweightedTransferWeight {I D : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ) (P : Finset ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P) (M : ℕ)
    (a : (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P) × D) : ℂ :=
  if Pairwise (fun i j =>
      (Sum.elim (fun h => (a.1 h : ℕ)) (fun y => (u y : ℕ)) i).Coprime
        (Sum.elim (fun h => (a.1 h : ℕ)) (fun y => (u y : ℕ)) j)) then
    fullAtomTransferWeight role childBound pivotBound ranges leaf n
      (scheduledInsertedAtoms role n M
        (fun h => ∏ k, (a.1 (constituentH role size n h k) : ℕ))
        (fun y => ∏ k, (u (constituentY role size n y k) : ℕ))) (hist a.2)
  else 0

theorem constituentTransferWeight_eq_prior_mul {I D : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ)
    (P : Finset ℕ) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P) (M : ℕ)
    (a : (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P) × D) :
    constituentTransferWeight role size n P Q childBound pivotBound ranges leaf hist u M a =
      ((∏ h, primeSubsetPrior P (Q (copyScheduleOrigin n h.val)) (a.1 h) : ℝ) : ℂ) *
        constituentUnweightedTransferWeight role size n P childBound pivotBound ranges leaf hist u M a := by
  unfold constituentTransferWeight constituentCurrentWeight constituentUnweightedTransferWeight
  split_ifs
  · rfl
  · exact (mul_zero _).symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentCharacterCore.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical ComplexConjugate

noncomputable def constituentCharacterCore {I D : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (n : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P) (M : ℕ)
    (a : (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P) × D) : ℂ := by
  let ρ := fun i : Σ a, Fin (size a) => role i.1
  letI : ∀ h, Fact (a.1 h : ℕ).Prime := fun h => ⟨hP _ (a.1 h).property⟩
  letI : ∀ y, Fact (u y : ℕ).Prime := fun y => ⟨hP _ (u y).property⟩
  exact constituentUnweightedTransferWeight role size n P childBound pivotBound ranges leaf hist u M a *
    retainedCharacterBranch (fun h => (a.1 h : ℕ)) (fun y => (u y : ℕ))
      (fun h => χ (copyScheduleOrigin n h.val)) (fun y => χ (copyScheduleOrigin n y.val))
      (scheduledRetainedGraph ρ initialCompleteGraph pivot n)
      (fun h => copyScheduleUnary χ initialCompleteGraph pivot (initialRegularUnary χ κ)
        n (hist a.2) h.val (a.1 h))
      (fun y => copyScheduleUnary χ initialCompleteGraph pivot (initialRegularUnary χ κ)
        n (hist a.2) y.val (u y)) M

section

variable {I D : Type*} [Fintype I]
variable (role : I → CopyScheduleRole) (size : I → ℕ)
variable (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
variable (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
variable (n : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
variable (Q : (Σ i, Fin (size i)) → Finset ℕ)
variable (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
variable (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)
variable (center : ∀ p : ℕ, ZMod p)
variable (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P) (M : ℕ)

theorem constituentCharacterCoefficient_factor
    (a : (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P) × D) :
    constituentCharacterCoefficient role size χ κ pivot n P hP Q
      childBound pivotBound ranges leaf hist u M a =
    ((∏ h, primeSubsetPrior P (Q (copyScheduleOrigin n h.val)) (a.1 h) : ℝ) : ℂ) *
      constituentCharacterCore role size χ κ pivot n P hP childBound pivotBound ranges leaf hist u M a := by
  unfold constituentCharacterCoefficient constituentCharacterCore
  rw [constituentTransferWeight_eq_prior_mul]
  ring

theorem constituent_matched_character_normalization
    (e : Equiv.Perm (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n))
    (d d' : D) (X : ℝ) (hX : X ≠ 0) :
    let μ := fun l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P =>
      ∏ h, primeSubsetPrior P (Q (copyScheduleOrigin n h.val)) (l h)
    let G := fun l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P =>
      constituentCharacterCore role size χ κ pivot n P hP childBound pivotBound ranges leaf hist u M (l, d) *
        conj (constituentCharacterCore role size χ κ pivot n P hP
          childBound pivotBound ranges leaf hist u M (l ∘ e.symm, d'))
    (∑ l, constituentCharacterCoefficient role size χ κ pivot n P hP Q
        childBound pivotBound ranges leaf hist u M (l, d) *
      conj (constituentCharacterCoefficient role size χ κ pivot n P hP Q
        childBound pivotBound ranges leaf hist u M (l ∘ e.symm, d'))) =
      (((∏ h : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n,
        (∑ p ∈ Q (copyScheduleOrigin n h.val), (p : ℝ)⁻¹)⁻¹) * X⁻¹ : ℝ) : ℂ) *
      ∑ l, (μ l : ℂ) * ((X / (∏ h, (l h : ℝ)) : ℝ) : ℂ) *
        ((∏ h, if (l h : ℕ) ∈ Q (copyScheduleOrigin n (e h).val) then (1 : ℝ) else 0) : ℂ) * G l := by
  dsimp only
  let μ := fun l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P =>
    ∏ h, primeSubsetPrior P (Q (copyScheduleOrigin n h.val)) (l h)
  let G := fun l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P =>
    constituentCharacterCore role size χ κ pivot n P hP childBound pivotBound ranges leaf hist u M (l, d) *
      conj (constituentCharacterCore role size χ κ pivot n P hP
        childBound pivotBound ranges leaf hist u M (l ∘ e.symm, d'))
  calc
    _ = ∑ l, (μ l : ℂ) *
        (∏ h, primeSubsetPrior P (Q (copyScheduleOrigin n h.val)) (l (e.symm h)) : ℝ) * G l := by
      apply Finset.sum_congr rfl
      intro l _
      rw [constituentCharacterCoefficient_factor, constituentCharacterCoefficient_factor]
      simp only [map_mul, Complex.conj_ofReal, Function.comp_apply]
      dsimp only [μ, G]
      ring
    _ = _ := by
      have ht := finite_matched_harmonic_correlation_eq
        P (fun h => Q (copyScheduleOrigin n h.val)) e.symm μ G X hX
      simp only [Equiv.symm_symm] at ht
      convert ht using 1
      · with_reducible exact finite_enumeration_sum _ _ _
      · congr 1
        with_reducible exact finite_enumeration_sum _ _ _

end

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentMatchedCharacter.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical ComplexConjugate

noncomputable def scheduledRetainedUnary {I : Type*} (role : I → CopyScheduleRole)
    (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p) (κ : I → ℕ → ℂ) (pivot : ℕ → I)
    (n : ℕ) (t : FrequencyTree ℤ n) : CopyScheduleH role n ⊕ CopyScheduleY role n → ℕ → ℂ :=
  Sum.elim
    (fun h => copyScheduleUnary χ initialCompleteGraph pivot (initialRegularUnary χ κ) n t h.val)
    (fun y => copyScheduleUnary χ initialCompleteGraph pivot (initialRegularUnary χ κ) n t y.val)

theorem scheduledRetainedUnary_norm {I : Type*} (role : I → CopyScheduleRole)
    (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p) (κ : I → ℕ → ℂ) (pivot : ℕ → I)
    (hκ : ∀ i p, ‖κ i p‖ ≤ 1) (n : ℕ) (t : FrequencyTree ℤ n)
    (i : CopyScheduleH role n ⊕ CopyScheduleY role n) (p : ℕ) :
    ‖scheduledRetainedUnary role χ κ pivot n t i p‖ ≤ 1 := by
  have hinit (i : I) (v : ℤ) (p : ℕ) : ‖initialRegularUnary χ κ i v p‖ ≤ 1 := by
    dsimp only [initialRegularUnary, regularUnary]
    rw [norm_mul]
    exact (mul_le_mul (hκ i p) (character_zpow_norm_le_one _ _ _)
      (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)
  cases i with
  | inl h => exact copyScheduleUnary_norm_le_one χ initialCompleteGraph pivot _ hinit n t h.val p
  | inr y => exact copyScheduleUnary_norm_le_one χ initialCompleteGraph pivot _ hinit n t y.val p

theorem constituentCharacterCore_common_matching {I D : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (n : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P) (M : ℕ)
    (l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P)
    (e : Equiv.Perm (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n))
    (d d' : D) :
    let ρ := fun i : Σ a, Fin (size a) => role i.1
    let σ := Equiv.sumCongr e (Equiv.refl (CopyScheduleY ρ n))
    let g := scheduledRetainedGraph ρ initialCompleteGraph pivot n
    let ν := scheduledRetainedUnary ρ (fun _ => χ) κ pivot n (hist d)
    let ω := scheduledRetainedUnary ρ (fun _ => χ) κ pivot n (hist d')
    constituentCharacterCore role size (fun _ => χ) κ pivot n P hP
        childBound pivotBound ranges leaf hist u M (l, d) *
      conj (constituentCharacterCore role size (fun _ => χ) κ pivot n P hP
        childBound pivotBound ranges leaf hist u M (l ∘ e, d')) =
    (constituentUnweightedTransferWeight role size n P childBound pivotBound ranges leaf hist u M (l, d) *
      conj (constituentUnweightedTransferWeight role size n P childBound pivotBound ranges leaf hist u M (l ∘ e, d'))) *
    finiteEdgeWeight (dirichletGraphEdge (fun _ => χ)
      (graphDifference (retainedInternalGraph g) (transportGraph σ (retainedInternalGraph g))))
      (fun i x => externalPivotUnary (fun _ => χ) g ν M i x *
        conj (externalPivotUnary (fun _ => χ) g ω M (σ.symm i) x))
      (Sum.elim (fun h => (l h : ℕ)) (fun y => (u y : ℕ))) := by
  dsimp only
  let ρ := fun i : Σ a, Fin (size a) => role i.1
  let g := scheduledRetainedGraph ρ initialCompleteGraph pivot n
  let ν := scheduledRetainedUnary ρ (fun _ => χ) κ pivot n (hist d)
  let ω := scheduledRetainedUnary ρ (fun _ => χ) κ pivot n (hist d')
  let : ∀ h, Fact (l h : ℕ).Prime := fun h => ⟨hP _ (l h).property⟩
  let : ∀ y, Fact (u y : ℕ).Prime := fun y => ⟨hP _ (u y).property⟩
  by_cases hp : Pairwise (fun i j =>
      (Sum.elim (fun h => (l h : ℕ)) (fun y => (u y : ℕ)) i).Coprime
      (Sum.elim (fun h => (l h : ℕ)) (fun y => (u y : ℕ)) j))
  · have he := retainedCharacterBranch_common_matching (fun h => (l h : ℕ))
      (fun y => (u y : ℕ)) e χ g g ν ω M hp
      (fun i => scheduledRetainedGraph_diagonal ρ pivot n (some i))
      (fun i => scheduledRetainedGraph_diagonal ρ pivot n (some i))
    unfold constituentCharacterCore
    simp only [map_mul]
    calc
      _ = (constituentUnweightedTransferWeight role size n P childBound pivotBound ranges leaf hist u M (l, d) *
            conj (constituentUnweightedTransferWeight role size n P childBound pivotBound ranges leaf hist u M (l ∘ e, d'))) *
          (retainedCharacterBranch (fun h => (l h : ℕ)) (fun y => (u y : ℕ))
            (fun _ => χ) (fun _ => χ) g (fun h => ν (.inl h) (l h)) (fun y => ν (.inr y) (u y)) M *
          conj (retainedCharacterBranch (fun h => (l (e h) : ℕ)) (fun y => (u y : ℕ))
            (fun _ => χ) (fun _ => χ) g (fun h => ω (.inl h) (l (e h))) (fun y => ω (.inr y) (u y)) M)) := by
              dsimp only [ν, ω, scheduledRetainedUnary, Sum.elim_inl, Sum.elim_inr, g, ρ, Function.comp_apply]
              ring
      _ = _ := by
        congr 1
  · have hw : constituentUnweightedTransferWeight role size n P childBound pivotBound ranges
        leaf hist u M (l, d) = 0 := by
      unfold constituentUnweightedTransferWeight
      exact ite_eq_right hp
    unfold constituentCharacterCore
    rw [hw]
    simp only [zero_mul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentInvariantCharacter.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical ComplexConjugate

noncomputable def scheduledRetainedCharacters {I : Type*} (role : I → CopyScheduleRole)
    (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p) (n : ℕ) :
    CopyScheduleH role n ⊕ CopyScheduleY role n → ∀ p : ℕ, DirichletCharacter ℂ p :=
  Sum.elim (fun h => χ (copyScheduleOrigin n h.val))
    (fun y => χ (copyScheduleOrigin n y.val))

theorem constituentCharacterCore_invariant_matching {I D : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (n : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P) (M : ℕ)
    (l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P)
    (e : Equiv.Perm (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n))
    (hχ : ∀ h, χ (copyScheduleOrigin n (e h).val) = χ (copyScheduleOrigin n h.val))
    (d d' : D) :
    let ρ := fun i : Σ a, Fin (size a) => role i.1
    let χR := scheduledRetainedCharacters ρ χ n
    let σ := Equiv.sumCongr e (Equiv.refl (CopyScheduleY ρ n))
    let g := scheduledRetainedGraph ρ initialCompleteGraph pivot n
    let ν := scheduledRetainedUnary ρ χ κ pivot n (hist d)
    let ω := scheduledRetainedUnary ρ χ κ pivot n (hist d')
    constituentCharacterCore role size χ κ pivot n P hP
        childBound pivotBound ranges leaf hist u M (l, d) *
      conj (constituentCharacterCore role size χ κ pivot n P hP
        childBound pivotBound ranges leaf hist u M (l ∘ e, d')) =
    (constituentUnweightedTransferWeight role size n P childBound pivotBound ranges leaf hist u M (l, d) *
      conj (constituentUnweightedTransferWeight role size n P childBound pivotBound ranges leaf hist u M (l ∘ e, d'))) *
    finiteEdgeWeight (dirichletGraphEdge χR
      (graphDifference (retainedInternalGraph g) (transportGraph σ (retainedInternalGraph g))))
      (fun i x => externalPivotUnary χR g ν M i x *
        conj (externalPivotUnary χR g ω M (σ.symm i) x))
      (Sum.elim (fun h => (l h : ℕ)) (fun y => (u y : ℕ))) := by
  dsimp only
  let ρ := fun i : Σ a, Fin (size a) => role i.1
  let χR := scheduledRetainedCharacters ρ χ n
  let g := scheduledRetainedGraph ρ initialCompleteGraph pivot n
  let ν := scheduledRetainedUnary ρ χ κ pivot n (hist d)
  let ω := scheduledRetainedUnary ρ χ κ pivot n (hist d')
  let : ∀ h, Fact (l h : ℕ).Prime := fun h => ⟨hP _ (l h).property⟩
  let : ∀ y, Fact (u y : ℕ).Prime := fun y => ⟨hP _ (u y).property⟩
  by_cases hp : Pairwise (fun i j =>
      (Sum.elim (fun h => (l h : ℕ)) (fun y => (u y : ℕ)) i).Coprime
      (Sum.elim (fun h => (l h : ℕ)) (fun y => (u y : ℕ)) j))
  · have he := retainedCharacterBranch_invariant_matching (fun h => (l h : ℕ))
      (fun y => (u y : ℕ)) e χR hχ g g ν ω M hp
      (fun i => scheduledRetainedGraph_diagonal ρ pivot n (some i))
      (fun i => scheduledRetainedGraph_diagonal ρ pivot n (some i))
    unfold constituentCharacterCore
    simp only [map_mul]
    calc
      _ = (constituentUnweightedTransferWeight role size n P childBound pivotBound ranges leaf hist u M (l, d) *
            conj (constituentUnweightedTransferWeight role size n P childBound pivotBound ranges leaf hist u M (l ∘ e, d'))) *
          (retainedCharacterBranch (fun h => (l h : ℕ)) (fun y => (u y : ℕ))
            (fun h => χ (copyScheduleOrigin n h.val)) (fun y => χ (copyScheduleOrigin n y.val)) g (fun h => ν (.inl h) (l h)) (fun y => ν (.inr y) (u y)) M *
          conj (retainedCharacterBranch (fun h => (l (e h) : ℕ)) (fun y => (u y : ℕ))
            (fun h => χ (copyScheduleOrigin n h.val)) (fun y => χ (copyScheduleOrigin n y.val)) g (fun h => ω (.inl h) (l (e h))) (fun y => ω (.inr y) (u y)) M)) := by
              dsimp only [ν, ω, scheduledRetainedUnary, χR, scheduledRetainedCharacters, Sum.elim_inl, Sum.elim_inr, g, ρ, Function.comp_apply]
              ring
      _ = _ := by
        congr 1
  · have hw : constituentUnweightedTransferWeight role size n P childBound pivotBound ranges
        leaf hist u M (l, d) = 0 := by
      unfold constituentUnweightedTransferWeight
      exact ite_eq_right hp
    unfold constituentCharacterCore
    rw [hw]
    simp only [zero_mul]

end Ostmann

end OAI

end
