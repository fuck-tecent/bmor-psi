import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ArithmeticSplitData
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ProgressionConstantRestriction
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteCellPrior
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LogDerivativeDiskBound
import Mathlib.Order.Interval.Set.Union
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RepeatRemovalAsymptotics
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.NormalizedFourierProfile
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LeafFrequencyBudget

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeCellPriors.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical
open MeasureTheory

noncomputable def primeSamplePrior (S : Finset ℕ) (w : ℝ → ℝ) (Z : ℝ) (p : S) : ℝ :=
  Z * (w (Real.log (p : ℕ)) * ((p : ℕ) : ℝ)⁻¹)

theorem primeSamplePrior_nonneg (S : Finset ℕ) (w : ℝ → ℝ) (Z : ℝ)
    (hZ : 0 ≤ Z) (hw : ∀ p ∈ S, 0 ≤ w (Real.log p)) (p : S) :
    0 ≤ primeSamplePrior S w Z p :=
  mul_nonneg hZ (mul_nonneg (hw p p.property) (by positivity))

theorem primeSamplePrior_mass (S : Finset ℕ) (w : ℝ → ℝ) (Z : ℝ) :
    (∑ p : S, primeSamplePrior S w Z p) =
      Z * ∑ p ∈ S, w (Real.log p) * (p : ℝ)⁻¹ := by
  simp only [primeSamplePrior, ← Finset.mul_sum]
  rw [Finset.sum_coe_sort S (fun p : ℕ => w (Real.log p) * (p : ℝ)⁻¹)]

theorem primeSamplePrior_normalized (S : Finset ℕ) (w : ℝ → ℝ)
    (hmass : (∑ p ∈ S, w (Real.log p) * (p : ℝ)⁻¹) ≠ 0) :
    (∑ p : S, primeSamplePrior S w
      (∑ p ∈ S, w (Real.log p) * (p : ℝ)⁻¹)⁻¹ p) = 1 := by
  rw [primeSamplePrior_mass, inv_mul_cancel₀ hmass]

theorem primeSamplePrior_cell {C : Type*}
    (S : Finset ℕ) (w : ℝ → ℝ) (Z : ℝ) (cell : ℕ → C) (c : C)
    (q a : ℕ) (s t : ℝ)
    (hfiber : S.filter (fun p => cell p = c) =
      (Finset.Ioc ⌊Real.exp s⌋₊ ⌊Real.exp t⌋₊).filter
        (fun p => p.Prime ∧ Nat.ModEq q p a)) :
    cellPrior (primeSamplePrior S w Z) (fun p => cell p) c =
      Z * weightedReciprocalPrimeInterval q a s t w := by
  classical
  unfold cellPrior primeSamplePrior
  change (∑ p : S, if cell (p : ℕ) = c then
    Z * (w (Real.log (p : ℕ)) * ((p : ℕ) : ℝ)⁻¹) else 0) = _
  rw [Finset.sum_coe_sort S (fun p : ℕ =>
    if cell p = c then Z * (w (Real.log p) * (p : ℝ)⁻¹) else 0)]
  rw [← Finset.sum_filter, hfiber]
  rw [Finset.sum_filter]
  unfold weightedReciprocalPrimeInterval
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : p.Prime ∧ Nat.ModEq q p a <;> simp [h]


theorem PublishedProgressionInput.primeSamplePrior_cell_error
    (P : PublishedProgressionInput) {C : Type*}
    (S : Finset ℕ) (w : ℝ → ℝ) (Z : ℝ) (hZ : 0 ≤ Z) (cell : ℕ → C) (c : C)
    {q Q a : ℕ} (hQ : 2 ≤ Q) (hq : 1 ≤ q) (hqQ : q ≤ Q) (ha : a.Coprime q)
    {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) (hshort : t ≤ s + 1)
    (hfiber : S.filter (fun p => cell p = c) =
      (Finset.Ioc ⌊Real.exp s⌋₊ ⌊Real.exp t⌋₊).filter
        (fun p => p.Prime ∧ Nat.ModEq q p a))
    (hwc : ContinuousOn w (Set.Icc s t)) (w₀ η : ℝ) (hη : 0 ≤ η)
    (hw : ∀ y ∈ Set.Ioc s t, |w y - w₀| ≤ η) :
    |cellPrior (primeSamplePrior S w Z) (fun p => cell p) c -
      Z * ∫ y in Set.Ioc s t, w y * primeLogDensity (Nat.totient q)
        (pageCoefficient (pageAtModulus q (selectedPageZero P Q)) a)
        (pageBeta (pageAtModulus q (selectedPageZero P Q))) y| ≤
      Z * ((|w₀| + η) *
        (18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt s) +
          Real.exp (-P.kappa * s / Real.log (4 * (Q : ℝ)))) + 4 * η) := by
  rw [primeSamplePrior_cell S w Z cell c q a s t hfiber, ← mul_sub,
    abs_mul, abs_of_nonneg hZ]
  apply mul_le_mul_of_nonneg_left _ hZ
  apply weighted_prime_log_interval_error q a _ _ _
    (by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q))
    (pageCoefficient_abs_le_one _ _) (pageBeta_le_one _)
    hs hst hshort w hwc w₀ η _ hη hw
  exact P.uniform_log_interval hQ hq hqQ ha hs hst hshort

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeCellIdealization.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical
open MeasureTheory

structure PrimeCellPartition (S : Finset ℕ) (C : Type*) where
  modulus : ℕ
  modulus_pos : 1 ≤ modulus
  cell : ℕ → C
  residue : C → ℕ
  lower : C → ℝ
  upper : C → ℝ
  lower_one : ∀ c, 1 ≤ lower c
  ordered : ∀ c, lower c ≤ upper c
  short : ∀ c, upper c ≤ lower c + 1
  coprime : ∀ c, (residue c).Coprime modulus
  fiber : ∀ c, S.filter (fun p => cell p = c) =
    (Finset.Ioc ⌊Real.exp (lower c)⌋₊ ⌊Real.exp (upper c)⌋₊).filter
      (fun p => p.Prime ∧ Nat.ModEq modulus p (residue c))

noncomputable def idealPrimeCellPrior (P : PublishedProgressionInput) (Q : ℕ)
    {S : Finset ℕ} {C : Type*} (D : PrimeCellPartition S C)
    (w : ℝ → ℝ) (Z : ℝ) (c : C) : ℝ :=
  Z * ∫ y in Set.Ioc (D.lower c) (D.upper c),
    w y * primeLogDensity (Nat.totient D.modulus)
      (pageCoefficient (pageAtModulus D.modulus (selectedPageZero P Q)) (D.residue c))
      (pageBeta (pageAtModulus D.modulus (selectedPageZero P Q))) y

theorem idealPrimeCellPrior_nonneg (P : PublishedProgressionInput) (Q : ℕ)
    {S : Finset ℕ} {C : Type*} (D : PrimeCellPartition S C)
    (w : ℝ → ℝ) (Z : ℝ) (hZ : 0 ≤ Z)
    (hw : ∀ c y, y ∈ Set.Ioc (D.lower c) (D.upper c) → 0 ≤ w y) (c : C) :
    0 ≤ idealPrimeCellPrior P Q D w Z c := by
  apply mul_nonneg hZ
  apply setIntegral_nonneg measurableSet_Ioc
  intro y hy
  apply mul_nonneg (hw c y hy)
  exact (primeLogDensity_bounds _ _ _ (Nat.cast_nonneg _)
    (pageCoefficient_abs_le_one _ _) (pageBeta_le_one _)
    (by linarith [D.lower_one c, hy.1])).1


theorem PublishedProgressionInput.prime_cell_idealization
    (P : PublishedProgressionInput) (Q : ℕ) (hQ : 2 ≤ Q)
    (S : Finset ℕ) {C : Type*} [Fintype C] {n : ℕ}
    (D : Fin n → PrimeCellPartition S C) (hmod : ∀ i, (D i).modulus ≤ Q)
    (w : Fin n → ℝ → ℝ) (Z : Fin n → ℝ) (hZ : ∀ i, 0 ≤ Z i)
    (hw : ∀ i p, p ∈ S → 0 ≤ w i (Real.log p))
    (hwi : ∀ i c y, y ∈ Set.Ioc ((D i).lower c) ((D i).upper c) → 0 ≤ w i y)
    (hmass : ∀ i, Z i * (∑ p ∈ S, w i (Real.log p) * (p : ℝ)⁻¹) ≤ 1)
    (hwc : ∀ i c, ContinuousOn (w i) (Set.Icc ((D i).lower c) ((D i).upper c)))
    (w₀ : Fin n → C → ℝ) (ηw δ B η : ℝ)
    (hηw : 0 ≤ ηw) (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hη : 0 ≤ η)
    (hvariation : ∀ i c y, y ∈ Set.Ioc ((D i).lower c) ((D i).upper c) →
      |w i y - w₀ i c| ≤ ηw)
    (hbudget : ∀ i c, Z i * ((|w₀ i c| + ηw) *
      (18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt ((D i).lower c)) +
        Real.exp (-P.kappa * (D i).lower c / Real.log (4 * (Q : ℝ)))) + 4 * ηw) ≤ δ)
    (hsmall : Fintype.card C * δ ≤ 1)
    (H : (Fin n → S) → ℂ) (F : (Fin n → C) → ℂ)
    (hF : ∀ y, ‖F y‖ ≤ B)
    (hfreeze : ∀ x, ‖H x - F (fun i => (D i).cell (x i))‖ ≤ η) :
    ‖(∑ x, (productPrior (fun i => primeSamplePrior S (w i) (Z i)) x : ℂ) * H x) -
      (∑ y, (productPrior (fun i => idealPrimeCellPrior P Q (D i) (w i) (Z i)) y : ℂ) * F y)‖ ≤
        η * 2 ^ n + B * n * (Fintype.card C * δ) * 2 ^ n := by
  apply finite_cell_idealization_of_probability
    (fun i => primeSamplePrior S (w i) (Z i)) (fun i p => (D i).cell p)
    (fun i => idealPrimeCellPrior P Q (D i) (w i) (Z i))
    (fun i p => primeSamplePrior_nonneg S (w i) (Z i) (hZ i) (hw i) p)
    (fun i c => idealPrimeCellPrior_nonneg P Q (D i) (w i) (Z i) (hZ i) (hwi i) c)
    (fun i => by rw [primeSamplePrior_mass]; exact hmass i)
    δ B η hδ hB hη hsmall _ H F hF hfreeze
  intro i c
  exact (P.primeSamplePrior_cell_error S (w i) (Z i) (hZ i) (D i).cell c
    hQ (D i).modulus_pos (hmod i) ((D i).coprime c)
    ((D i).lower_one c) ((D i).ordered c) ((D i).short c) ((D i).fiber c)
    (hwc i c) (w₀ i c) ηw hηw (hvariation i c)).trans (hbudget i c)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeCellPartitionConstruction.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def primeLogCellSet (q a : ℕ) (s t : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊Real.exp s⌋₊ ⌊Real.exp t⌋₊).filter
    (fun p => p.Prime ∧ Nat.ModEq q p a)

theorem primeLogCellSet_disjoint (q a b : ℕ) (s t u v : ℝ)
    (hsep : ¬Nat.ModEq q a b ∨ t ≤ u ∨ v ≤ s) :
    Disjoint (primeLogCellSet q a s t) (primeLogCellSet q b u v) := by
  apply Finset.disjoint_left.mpr
  intro p hp hp'
  obtain ⟨hpI, hpP, hpA⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpJ, _, hpB⟩ := Finset.mem_filter.mp hp'
  have hi := log_mem_of_mem_exp_interval hpI
  have hj := log_mem_of_mem_exp_interval hpJ
  rcases hsep with hres | htu | hvs
  · exact hres (hpA.symm.trans hpB)
  · linarith [hi.2, hj.1]
  · linarith [hj.2, hi.1]

noncomputable def primeCellSupport {C : Type*} [Fintype C]
    (q : ℕ) (a : C → ℕ) (s t : C → ℝ) : Finset ℕ :=
  Finset.univ.biUnion fun c => primeLogCellSet q (a c) (s c) (t c)

noncomputable def primeCellLabel {C : Type*}
    (q : ℕ) (a : C → ℕ) (s t : C → ℝ) (c₀ : C) (p : ℕ) : C :=
  if h : ∃ c, p ∈ primeLogCellSet q (a c) (s c) (t c) then h.choose else c₀

theorem primeCellLabel_mem {C : Type*} [Fintype C]
    (q : ℕ) (a : C → ℕ) (s t : C → ℝ) (c₀ : C) (p : ℕ)
    (hp : p ∈ primeCellSupport q a s t) :
    p ∈ primeLogCellSet q (a (primeCellLabel q a s t c₀ p))
      (s (primeCellLabel q a s t c₀ p)) (t (primeCellLabel q a s t c₀ p)) := by
  have hex : ∃ c, p ∈ primeLogCellSet q (a c) (s c) (t c) := by
    obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hp
    exact ⟨c, hc⟩
  unfold primeCellLabel
  rw [dite_eq_left hex]
  exact hex.choose_spec

theorem primeCellLabel_fiber {C : Type*} [Fintype C]
    (q : ℕ) (a : C → ℕ) (s t : C → ℝ) (c₀ : C)
    (hsep : ∀ c d, c ≠ d → ¬Nat.ModEq q (a c) (a d) ∨ t c ≤ s d ∨ t d ≤ s c)
    (c : C) :
    (primeCellSupport q a s t).filter (fun p => primeCellLabel q a s t c₀ p = c) =
      primeLogCellSet q (a c) (s c) (t c) := by
  ext p
  constructor
  · intro hp
    obtain ⟨hps, hlabel⟩ := Finset.mem_filter.mp hp
    simpa only [hlabel] using primeCellLabel_mem q a s t c₀ p hps
  · intro hp
    have hps : p ∈ primeCellSupport q a s t :=
      Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, hp⟩
    refine Finset.mem_filter.mpr ⟨hps, ?_⟩
    by_contra hne
    have hdisj := primeLogCellSet_disjoint q
      (a (primeCellLabel q a s t c₀ p)) (a c)
      (s (primeCellLabel q a s t c₀ p)) (t (primeCellLabel q a s t c₀ p)) (s c) (t c)
      (hsep _ _ hne)
    exact Finset.disjoint_left.mp hdisj (primeCellLabel_mem q a s t c₀ p hps) hp


noncomputable def buildPrimeCellPartition {C : Type*} [Fintype C]
    (q : ℕ) (hq : 1 ≤ q) (a : C → ℕ) (s t : C → ℝ) (c₀ : C)
    (hs : ∀ c, 1 ≤ s c) (hst : ∀ c, s c ≤ t c) (hshort : ∀ c, t c ≤ s c + 1)
    (ha : ∀ c, (a c).Coprime q)
    (hsep : ∀ c d, c ≠ d → ¬Nat.ModEq q (a c) (a d) ∨ t c ≤ s d ∨ t d ≤ s c) :
    PrimeCellPartition (primeCellSupport q a s t) C where
  modulus := q
  modulus_pos := hq
  cell := primeCellLabel q a s t c₀
  residue := a
  lower := s
  upper := t
  lower_one := hs
  ordered := hst
  short := hshort
  coprime := ha
  fiber := primeCellLabel_fiber q a s t c₀ hsep

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeLogCellUpper.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators

theorem log_unit_ratio_upper {s : ℝ} (hs : 0 < s) :
    Real.log ((s + 1) / s) ≤ 1 / s := by
  have hh := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < s + 1) hs)
  have heq : (s + 1) / s - 1 = 1 / s := by field_simp; ring
  rwa [heq] at hh

theorem PublishedProgressionInput.ordinary_interval_upper (P : PublishedProgressionInput) :
    ∀ᶠ s : ℝ in atTop,
      reciprocalPrimeInterval 1 0 (Real.exp s) (Real.exp (s + 1)) ≤ 2 / s := by
  filter_upwards [theta_log_error_small P.errorConstant P.decay P.decay_pos,
    eventually_ge_atTop (1 : ℝ)] with s herr hs
  have hmain := P.ordinary_log_interval hs (by linarith : s ≤ s + 1) le_rfl
  have hlog := log_unit_ratio_upper (by linarith : 0 < s)
  have herror : 1 / (2 * (s + 1)) ≤ 1 / s :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have h := (abs_le.mp hmain).2
  rw [show 2 / s = 1 / s + 1 / s by ring]
  linarith

theorem sum_primeLogCellSet_reciprocal (q a : ℕ) (s t : ℝ) :
    (∑ p ∈ primeLogCellSet q a s t, (p : ℝ)⁻¹) =
      reciprocalPrimeInterval q a (Real.exp s) (Real.exp t) := by
  simp only [primeLogCellSet, Finset.sum_filter, reciprocalPrimeInterval]


theorem PublishedProgressionInput.prime_log_cell_upper (P : PublishedProgressionInput) :
    ∀ᶠ s : ℝ in atTop, ∀ E : Finset ℕ,
      E ⊆ primeLogCellSet 1 0 s (s + 1) → (∑ p ∈ E, (p : ℝ)⁻¹) ≤ 2 / s := by
  filter_upwards [P.ordinary_interval_upper] with s hs E hE
  calc
    _ ≤ ∑ p ∈ primeLogCellSet 1 0 s (s + 1), (p : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hE (fun p _ _ => by positivity)
    _ ≤ 2 / s := by rw [sum_primeLogCellSet_reciprocal]; exact hs

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/HistoryFormula.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

inductive HistoryFormula (σ : Type*) where
  | prime (i : σ)
  | external (z : ℤ)
  | product (left right : HistoryFormula σ)
  | solve (left right : HistoryFormula σ) (v w s : ℤ) (hs : s ≠ 0)

namespace HistoryFormula

variable {σ : Type*}

noncomputable def cleared : HistoryFormula σ → ClearedHistoryValue σ
  | .prime i => .ofVariable i
  | .external z => .constant z
  | .product f g => .prod Finset.univ (fun b : Bool => if b then f.cleared else g.cleared)
  | .solve f g v w s hs => .pivot f.cleared g.cleared v w s hs

def cost : HistoryFormula σ → ℕ
  | .prime _ => 1
  | .external _ => 1
  | .product f g => f.cost + g.cost
  | .solve f g _ _ _ _ => f.cost + g.cost + 2

def frequencies : HistoryFormula σ → List ℤ
  | .prime _ => []
  | .external _ => []
  | .product f g => f.frequencies ++ g.frequencies
  | .solve f g _ _ s _ => s :: (f.frequencies ++ g.frequencies)

def InputsBounded (R : ℝ) : HistoryFormula σ → Prop
  | .prime _ => True
  | .external z => |(z : ℝ)| ≤ R
  | .product f g => f.InputsBounded R ∧ g.InputsBounded R
  | .solve f g v w s _ => f.InputsBounded R ∧ g.InputsBounded R ∧
      |(v : ℝ)| ≤ R ∧ |(w : ℝ)| ≤ R ∧ |(s : ℝ)| ≤ R

theorem degree_le_cost (F : HistoryFormula σ) : F.cleared.numerator.totalDegree ≤ F.cost := by
  induction F with
  | prime i => simp [cleared, cost, ClearedHistoryValue.ofVariable]
  | external z =>
    simp only [cleared, cost, ClearedHistoryValue.constant, MvPolynomial.totalDegree_C]
    omega
  | product f g ihf ihg =>
    apply (ClearedHistoryValue.degree_prod _ _).trans
    simpa only [Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true, cost] using
      Nat.add_le_add ihf ihg
  | solve f g v w s hs ihf ihg =>
    apply (ClearedHistoryValue.degree_pivot f.cleared g.cleared v w s hs).trans
    exact max_le (by dsimp only [cost]; omega) (by dsimp only [cost]; omega)

theorem denominator_eq_frequency_product (F : HistoryFormula σ) :
    F.cleared.denominator = F.frequencies.prod := by
  induction F with
  | prime i => rfl
  | external z => rfl
  | product f g ihf ihg =>
    simp only [cleared, ClearedHistoryValue.prod, Fintype.prod_bool, Bool.false_eq_true,
      ite_false, ite_true, ihf, ihg, frequencies, List.prod_append]
  | solve f g v w s hs ihf ihg =>
    simp only [cleared, ClearedHistoryValue.pivot, ihf, ihg, frequencies, List.prod_cons,
      List.prod_append]
    ring

theorem frequency_count_le_cost (F : HistoryFormula σ) : F.frequencies.length ≤ F.cost := by
  induction F with
  | prime i => simp [frequencies, cost]
  | external z => simp [frequencies, cost]
  | product f g ihf ihg => simp only [frequencies, cost, List.length_append]; omega
  | solve f g v w s hs ihf ihg =>
    simp only [frequencies, cost, List.length_cons, List.length_append]
    omega


theorem bounded (F : HistoryFormula σ) (x : σ → ℝ) (R : ℝ) (hR : 3 ≤ R)
    (hx : ∀ i, |x i| ≤ R) (hF : F.InputsBounded R) :
    F.cleared.Bounded x (R ^ F.cost) := by
  have hR0 : 0 ≤ R := by linarith
  induction F with
  | prime i =>
    simpa only [cleared, cost, pow_one] using
      ClearedHistoryValue.bounded_variable i x R (by linarith) (hx i)
  | external z =>
    simpa only [cleared, cost, pow_one] using
      ClearedHistoryValue.bounded_constant z x R (by linarith) hF
  | product f g ihf ihg =>
    have hf := ihf hF.1
    have hg := ihg hF.2
    have hh := ClearedHistoryValue.bounded_prod Finset.univ
      (fun b : Bool => if b then f.cleared else g.cleared) x
      (fun b : Bool => if b then R ^ f.cost else R ^ g.cost)
      (fun b _ => by cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> assumption)
    simpa only [cleared, cost, Fintype.prod_bool, Bool.false_eq_true, ite_false, ite_true,
      ← pow_add, Nat.add_comm] using hh
  | solve f g v w s hs ihf ihg =>
    have hh := ClearedHistoryValue.bounded_pivot f.cleared g.cleared v w s hs x
      (R ^ f.cost) (R ^ g.cost) (ihf hF.1) (ihg hF.2.1)
    have hc : |(v : ℝ)| + |(w : ℝ)| + |(s : ℝ)| ≤ R ^ 2 := by
      obtain ⟨_, _, hv, hw, hs⟩ := hF
      nlinarith
    have hb : (|(v : ℝ)| + |(w : ℝ)| + |(s : ℝ)|) * R ^ f.cost * R ^ g.cost ≤
        R ^ (f.cost + g.cost + 2) := by
      calc
        _ ≤ R ^ 2 * R ^ f.cost * R ^ g.cost := by gcongr
        _ = _ := by rw [← pow_add, ← pow_add]; congr 1; omega
    exact ⟨hh.1.trans hb, hh.2.trans hb⟩

theorem zero_variable_bound (F : HistoryFormula σ) (i : σ) (x : σ → ℤ)
    (R : ℝ) (hR : 3 ≤ R) (hx : ∀ j, |(x j : ℝ)| ≤ R) (hF : F.InputsBounded R) :
    |((MvPolynomial.eval₂Hom (RingHom.id ℤ) x
      (zeroHistoryVariable i F.cleared.numerator) : ℤ) : ℝ)| ≤ R ^ F.cost := by
  classical
  apply ClearedHistoryValue.zero_variable_value_bound F.cleared i x
  apply F.bounded _ R hR _ hF
  intro j
  by_cases hj : j = i
  · subst j
    simpa only [Function.update_self, Int.cast_zero, abs_zero] using (show 0 ≤ R by linarith)
  · simpa only [Function.update_of_ne hj] using hx j

end HistoryFormula

theorem integer_list_product_dvd_power (l : List ℤ) (M : ℤ) (h : ∀ d ∈ l, d ∣ M) :
    l.prod ∣ M ^ l.length := by
  induction l with
  | nil => simp
  | cons d l ih =>
    have hd := h d (by simp)
    have hl := ih (fun e he => h e (by simp [he]))
    simpa only [List.prod_cons, List.length_cons, pow_succ, mul_comm] using mul_dvd_mul hd hl

theorem HistoryFormula.denominator_test_period {σ : Type*} (F : HistoryFormula σ)
    (M s : ℤ) (h : ∀ d ∈ F.frequencies, d ∣ M) (hs : s ∣ M) :
    F.cleared.denominator * s ∣ M ^ (F.frequencies.length + 1) := by
  rw [F.denominator_eq_frequency_product, pow_succ]
  exact mul_dvd_mul (integer_list_product_dvd_power _ M h) hs

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/HistorySubstitution.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann.HistoryFormula

variable {σ τ : Type*}

noncomputable def value (F : HistoryFormula σ) (x : σ → ℚ) : ℚ := F.cleared.eval x

def bind (f : σ → HistoryFormula τ) : HistoryFormula σ → HistoryFormula τ
  | .prime i => f i
  | .external z => .external z
  | .product l r => .product (l.bind f) (r.bind f)
  | .solve l r v w s hs => .solve (l.bind f) (r.bind f) v w s hs

@[simp] theorem value_prime (i : σ) (x : σ → ℚ) : (prime i).value x = x i :=
  ClearedHistoryValue.eval_variable i x

@[simp] theorem value_external (z : ℤ) (x : σ → ℚ) : (external z).value x = z :=
  ClearedHistoryValue.eval_constant z x

@[simp] theorem value_product (l r : HistoryFormula σ) (x : σ → ℚ) :
    (product l r).value x = l.value x * r.value x := by
  simp only [value, cleared, ClearedHistoryValue.eval_prod, Fintype.prod_bool,
    Bool.false_eq_true, ite_false, ite_true]

@[simp] theorem value_solve (l r : HistoryFormula σ) (v w s : ℤ) (hs : s ≠ 0) (x : σ → ℚ) :
    (solve l r v w s hs).value x = (v * r.value x - w * l.value x) / s :=
  ClearedHistoryValue.eval_pivot l.cleared r.cleared v w s hs x

theorem value_bind (F : HistoryFormula σ) (f : σ → HistoryFormula τ) (x : τ → ℚ) :
    (F.bind f).value x = F.value (fun i => (f i).value x) := by
  induction F with
  | prime i => simp only [bind, value_prime]
  | external z => simp only [bind, value_external]
  | product l r hl hr => simp only [bind, value_product, hl, hr]
  | solve l r v w s hs hl hr => simp only [bind, value_solve, hl, hr]


theorem cost_bind_le (F : HistoryFormula σ) (f : σ → HistoryFormula τ)
    (C : ℕ) (hC : 1 ≤ C) (hf : ∀ i, (f i).cost ≤ C) :
    (F.bind f).cost ≤ C * F.cost := by
  induction F with
  | prime i => simpa only [bind, cost, Nat.mul_one] using hf i
  | external z => simpa only [bind, cost, Nat.mul_one] using hC
  | product l r hl hr =>
    simpa only [bind, cost, Nat.mul_add] using Nat.add_le_add hl hr
  | solve l r v w s hs hl hr =>
    simp only [bind, cost, Nat.mul_add]
    have hc2 : 2 ≤ C * 2 := by omega
    omega

theorem inputsBounded_bind (F : HistoryFormula σ) (f : σ → HistoryFormula τ) (R : ℝ)
    (hF : F.InputsBounded R) (hf : ∀ i, (f i).InputsBounded R) :
    (F.bind f).InputsBounded R := by
  induction F with
  | prime i => exact hf i
  | external z => exact hF
  | product l r hl hr => exact ⟨hl hF.1, hr hF.2⟩
  | solve l r v w s hs hl hr => exact ⟨hl hF.1, hr hF.2.1, hF.2.2⟩

noncomputable def listProduct : List (HistoryFormula σ) → HistoryFormula σ
  | [] => .external 1
  | f :: fs => .product f (listProduct fs)

theorem value_listProduct (fs : List (HistoryFormula σ)) (x : σ → ℚ) :
    (listProduct fs).value x = (fs.map (fun F => F.value x)).prod := by
  induction fs with
  | nil => simp [listProduct]
  | cons f fs ih => simp only [listProduct, value_product, List.map_cons, List.prod_cons, ih]

theorem cost_listProduct (fs : List (HistoryFormula σ)) :
    (listProduct fs).cost = (fs.map cost).sum + 1 := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [listProduct, cost, List.map_cons, List.sum_cons, ih]; omega

noncomputable def replace [DecidableEq σ] (F : HistoryFormula σ) (i : σ)
    (replacement : HistoryFormula σ) : HistoryFormula σ :=
  F.bind (fun j => if j = i then replacement else .prime j)

theorem value_replace [DecidableEq σ] (F : HistoryFormula σ) (i : σ)
    (replacement : HistoryFormula σ) (x : σ → ℚ) :
    (F.replace i replacement).value x = F.value (Function.update x i (replacement.value x)) := by
  rw [replace, value_bind]
  congr 1
  funext j
  by_cases hj : j = i
  · subst j; simp
  · simp only [hj, ite_false, value_prime, Function.update_of_ne hj]

end Ostmann.HistoryFormula

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/HistoryReplacementList.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

namespace HistoryFormula

variable {σ : Type*}

noncomputable def replayFormulas (steps : List (σ × HistoryFormula σ))
    (env : σ → HistoryFormula σ) : σ → HistoryFormula σ :=
  match steps with
  | [] => env
  | step :: rest => replayFormulas rest (Function.update env step.1 (step.2.bind env))

noncomputable def replayValues (steps : List (σ × HistoryFormula σ)) (x : σ → ℚ) : σ → ℚ :=
  match steps with
  | [] => x
  | step :: rest => replayValues rest (Function.update x step.1 (step.2.value x))

theorem replayFormulas_value (steps : List (σ × HistoryFormula σ))
    (env : σ → HistoryFormula σ) (x : σ → ℚ) (i : σ) :
    (replayFormulas steps env i).value x = replayValues steps (fun j => (env j).value x) i := by
  induction steps generalizing env with
  | nil => rfl
  | cons step rest ih =>
    simp only [replayFormulas, replayValues, ih]
    have he : (fun j => (Function.update env step.1 (step.2.bind env) j).value x) =
        Function.update (fun j => (env j).value x) step.1 (step.2.value (fun j => (env j).value x)) := by
      funext j
      by_cases hj : j = step.1
      · subst j; simp only [Function.update_self, value_bind]
      · simp only [Function.update_of_ne hj]
    rw [he]

theorem replayFormulas_cost (steps : List (σ × HistoryFormula σ)) (C B : ℕ)
    (hC : 1 ≤ C) (hB : 1 ≤ B) (env : σ → HistoryFormula σ)
    (henv : ∀ i, (env i).cost ≤ B) (hsteps : ∀ step ∈ steps, step.2.cost ≤ C) (i : σ) :
    (replayFormulas steps env i).cost ≤ C ^ steps.length * B := by
  induction steps generalizing B env with
  | nil => simpa only [replayFormulas, List.length_nil, pow_zero, one_mul] using henv i
  | cons step rest ih =>
    let env' := Function.update env step.1 (step.2.bind env)
    have hB' : 1 ≤ C * B := by nlinarith
    have henv' : ∀ j, (env' j).cost ≤ C * B := by
      intro j
      by_cases hj : j = step.1
      · subst j
        simp only [env', Function.update_self]
        exact (cost_bind_le step.2 env B hB henv).trans
          (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left B (hsteps step (by simp)))
      · have hb : B ≤ C * B := by nlinarith
        simpa only [env', Function.update_of_ne hj] using (henv j).trans hb
    have hout := ih (C * B) hB' env' henv' (fun s hs => hsteps s (by simp [hs]))
    change (replayFormulas rest env' i).cost ≤ _
    simpa only [List.length_cons, pow_succ, Nat.mul_assoc] using hout

theorem replayFormulas_inputs (steps : List (σ × HistoryFormula σ))
    (env : σ → HistoryFormula σ) (R : ℝ) (henv : ∀ i, (env i).InputsBounded R)
    (hsteps : ∀ step ∈ steps, step.2.InputsBounded R) (i : σ) :
    (replayFormulas steps env i).InputsBounded R := by
  induction steps generalizing env with
  | nil => exact henv i
  | cons step rest ih =>
    apply ih (Function.update env step.1 (step.2.bind env))
    · intro j
      by_cases hj : j = step.1
      · subst j
        simpa only [Function.update_self] using
          inputsBounded_bind step.2 env R (hsteps step (by simp)) henv
      · simpa only [Function.update_of_ne hj] using henv j
    · exact fun s hs => hsteps s (by simp [hs])

noncomputable def reconstructedFormulas (steps : List (σ × HistoryFormula σ)) : σ → HistoryFormula σ :=
  replayFormulas steps prime

theorem reconstructedFormulas_value (steps : List (σ × HistoryFormula σ)) (x : σ → ℚ) (i : σ) :
    (reconstructedFormulas steps i).value x = replayValues steps x i := by
  simpa only [reconstructedFormulas, value_prime] using replayFormulas_value steps prime x i

theorem reconstructedFormulas_cost (steps : List (σ × HistoryFormula σ)) (C : ℕ) (hC : 1 ≤ C)
    (hsteps : ∀ step ∈ steps, step.2.cost ≤ C) (i : σ) :
    (reconstructedFormulas steps i).cost ≤ C ^ steps.length := by
  simpa only [reconstructedFormulas, Nat.mul_one] using
    replayFormulas_cost steps C 1 hC (by omega) prime (fun _ => le_rfl) hsteps i

end HistoryFormula
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeLogGrid.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

noncomputable def gridLower {N q : ℕ} (s h : ℝ) (c : Fin N × (ZMod q)ˣ) : ℝ :=
  s + (c.1 : ℝ) * h

noncomputable def gridUpper {N q : ℕ} (s h : ℝ) (c : Fin N × (ZMod q)ˣ) : ℝ :=
  s + ((c.1 : ℝ) + 1) * h

noncomputable def gridResidue {N q : ℕ} (c : Fin N × (ZMod q)ˣ) : ℕ :=
  (c.2 : ZMod q).val

theorem grid_separated {N q : ℕ} [NeZero q] (s h : ℝ) (hh : 0 ≤ h)
    (c d : Fin N × (ZMod q)ˣ) (hcd : c ≠ d) :
    ¬Nat.ModEq q (gridResidue c) (gridResidue d) ∨
      gridUpper s h c ≤ gridLower s h d ∨ gridUpper s h d ≤ gridLower s h c := by
  by_cases hu : c.2 = d.2
  · have hi : c.1 ≠ d.1 := fun hi => hcd (Prod.ext hi hu)
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · right; left
      have hb : (c.1 : ℝ) + 1 ≤ d.1 := by
        exact_mod_cast (show c.1.val + 1 ≤ d.1.val from hlt)
      dsimp [gridUpper, gridLower]
      nlinarith
    · right; right
      have hb : (d.1 : ℝ) + 1 ≤ c.1 := by
        exact_mod_cast (show d.1.val + 1 ≤ c.1.val from hgt)
      dsimp [gridUpper, gridLower]
      nlinarith
  · left
    intro hr
    have heq := (ZMod.natCast_eq_natCast_iff (gridResidue c) (gridResidue d) q).mpr hr
    simp only [gridResidue, ZMod.natCast_zmod_val] at heq
    exact hu (Units.ext heq)


noncomputable def gridPrimeCellPartition (N q : ℕ) [NeZero q]
    (hN : 0 < N) (s h : ℝ) (hs : 1 ≤ s) (hh : 0 ≤ h) (hh1 : h ≤ 1) :
    PrimeCellPartition
      (primeCellSupport q (gridResidue (N := N) (q := q)) (gridLower s h) (gridUpper s h))
      (Fin N × (ZMod q)ˣ) :=
  buildPrimeCellPartition q (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
    (gridResidue (N := N) (q := q)) (gridLower s h) (gridUpper s h) (⟨0, hN⟩, 1)
    (fun c => by
      dsimp [gridLower]
      have hp : 0 ≤ (c.1 : ℝ) * h := mul_nonneg (by positivity) hh
      linarith)
    (fun c => by dsimp [gridLower, gridUpper]; nlinarith)
    (fun c => by dsimp [gridLower, gridUpper]; nlinarith)
    (fun c => ZMod.val_coe_unit_coprime c.2)
    (grid_separated s h hh)

theorem mem_primeLogCellSet_iff {q a p : ℕ} {s t : ℝ} :
    p ∈ primeLogCellSet q a s t ↔
      p.Prime ∧ Nat.ModEq q p a ∧ Real.log (p : ℝ) ∈ Set.Ioc s t := by
  constructor
  · intro hp
    obtain ⟨hI, hprime, hres⟩ := Finset.mem_filter.mp hp
    exact ⟨hprime, hres, log_mem_of_mem_exp_interval hI⟩
  · rintro ⟨hprime, hres, hlo, hhi⟩
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hprime, hres⟩
    · exact (Nat.floor_lt (Real.exp_pos s).le).mpr ((Real.lt_log_iff_exp_lt hp0).mp hlo)
    · exact (Nat.le_floor_iff (Real.exp_pos t).le).mpr ((Real.log_le_iff_le_exp hp0).mp hhi)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeGridSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

theorem mem_gridPrimeSupport_iff (N q : ℕ) [NeZero q] (s h : ℝ) (hh : 0 ≤ h) (p : ℕ) :
    p ∈ primeCellSupport q (gridResidue (N := N) (q := q)) (gridLower s h) (gridUpper s h) ↔
      p.Prime ∧ p.Coprime q ∧ Real.log (p : ℝ) ∈ Set.Ioc s (s + N * h) := by
  constructor
  · intro hp
    obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hprime, hres, hlo, hhi⟩ := mem_primeLogCellSet_iff.mp hc
    have heq := (ZMod.natCast_eq_natCast_iff p (gridResidue c) q).mpr hres
    simp only [gridResidue, ZMod.natCast_zmod_val] at heq
    have hcop : p.Coprime q := (ZMod.isUnit_iff_coprime p q).mp (by
      rw [heq]
      exact c.2.isUnit)
    have hj : (c.1 : ℝ) + 1 ≤ N := by
      exact_mod_cast (show c.1.val + 1 ≤ N from c.1.isLt)
    have hj0 : (0 : ℝ) ≤ c.1 := by positivity
    dsimp [gridLower, gridUpper] at hlo hhi
    exact ⟨hprime, hcop, by nlinarith, by nlinarith⟩
  · rintro ⟨hprime, hcop, hlog⟩
    have hmem : Real.log (p : ℝ) ∈
        Set.Ioc ((fun j : ℕ => s + j * h) 0) ((fun j : ℕ => s + j * h) N) := by
      simpa using hlog
    have hu := Ioc_subset_biUnion_Ioc N (fun j : ℕ => s + j * h) hmem
    simp only [Set.mem_iUnion] at hu
    obtain ⟨j, hj, hbound⟩ := hu
    let c : Fin N × (ZMod q)ˣ := (⟨j, Finset.mem_range.mp hj⟩, ZMod.unitOfCoprime p hcop)
    apply Finset.mem_biUnion.mpr
    refine ⟨c, Finset.mem_univ c, mem_primeLogCellSet_iff.mpr ⟨hprime, ?_, ?_⟩⟩
    · apply (ZMod.natCast_eq_natCast_iff p (gridResidue c) q).mp
      simp [c, gridResidue]
    · simpa only [c, gridLower, gridUpper, Nat.cast_add, Nat.cast_one] using hbound


theorem mem_gridPrimeSupport_iff_prime (N q : ℕ) [NeZero q] (s h : ℝ)
    (hh : 0 ≤ h) (hq : (q : ℝ) ≤ Real.exp s) (p : ℕ) :
    p ∈ primeCellSupport q (gridResidue (N := N) (q := q)) (gridLower s h) (gridUpper s h) ↔
      p.Prime ∧ Real.log (p : ℝ) ∈ Set.Ioc s (s + N * h) := by
  rw [mem_gridPrimeSupport_iff N q s h hh p]
  constructor
  · exact fun hp => ⟨hp.1, hp.2.2⟩
  · rintro ⟨hp, hlog⟩
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hqp : q < p := by
      exact_mod_cast hq.trans_lt ((Real.lt_log_iff_exp_lt hp0).mp hlog.1)
    have hcop := hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (NeZero.pos q) hqp)
    exact ⟨hp, hcop, hlog⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/UnitPrimeCellSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem mem_unitPrimeCellSupport_iff {C : Type*} [Fintype C]
    (q : ℕ) [NeZero q] (u v : C → ℝ) (p : ℕ) :
    p ∈ primeCellSupport q (fun c : C × (ZMod q)ˣ => c.2.val.val)
        (fun c => u c.1) (fun c => v c.1) ↔
      p.Prime ∧ p.Coprime q ∧ ∃ c, Real.log (p : ℝ) ∈ Set.Ioc (u c) (v c) := by
  constructor
  · intro hp
    obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hprime, hres, hlo, hhi⟩ := mem_primeLogCellSet_iff.mp hc
    have heq := (ZMod.natCast_eq_natCast_iff p c.2.val.val q).mpr hres
    simp only [ZMod.natCast_zmod_val] at heq
    have hcop : p.Coprime q := (ZMod.isUnit_iff_coprime p q).mp (by
      rw [heq]
      exact c.2.isUnit)
    exact ⟨hprime, hcop, c.1, hlo, hhi⟩
  · rintro ⟨hprime, hcop, c, hlog⟩
    let z := ZMod.unitOfCoprime p hcop
    apply Finset.mem_biUnion.mpr
    refine ⟨(c, z), Finset.mem_univ _, mem_primeLogCellSet_iff.mpr ⟨hprime, ?_, hlog⟩⟩
    apply (ZMod.natCast_eq_natCast_iff p z.val.val q).mp
    simp [z]

theorem unitPrimeCellSupport_eq {C : Type*} [Fintype C]
    (q : ℕ) [NeZero q] (u v : C → ℝ) (hq : ∀ c, (q : ℝ) ≤ Real.exp (u c)) :
    primeCellSupport q (fun c : C × (ZMod q)ˣ => c.2.val.val)
      (fun c => u c.1) (fun c => v c.1) = primeCellSupport 1 (fun _ : C => 0) u v := by
  ext p
  rw [mem_unitPrimeCellSupport_iff]
  constructor
  · rintro ⟨hp, _, c, hlog⟩
    exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _,
      mem_primeLogCellSet_iff.mpr ⟨hp, by simp only [Nat.ModEq, Nat.mod_one], hlog⟩⟩
  · intro hp
    obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hp, _, hlog⟩ := mem_primeLogCellSet_iff.mp hc
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hqp : q < p := by
      exact_mod_cast (hq c).trans_lt ((Real.lt_log_iff_exp_lt hp0).mp hlog.1)
    exact ⟨hp, hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (NeZero.pos q) hqp), c, hlog⟩

theorem unitPrimeCellLabel_lift {C : Type*} [Fintype C]
    (q : ℕ) [NeZero q] (u v : C → ℝ) (c₀ : C × (ZMod q)ˣ) (p : ℕ)
    (hp : p ∈ primeCellSupport q (fun c : C × (ZMod q)ˣ => c.2.val.val)
      (fun c => u c.1) (fun c => v c.1)) :
    (p : ZMod q) = ((primeCellLabel q (fun c : C × (ZMod q)ˣ => c.2.val.val)
      (fun c => u c.1) (fun c => v c.1) c₀ p).2 : ZMod q) := by
  have hc := primeCellLabel_mem q (fun c : C × (ZMod q)ˣ => c.2.val.val)
    (fun c => u c.1) (fun c => v c.1) c₀ p hp
  have he := (ZMod.natCast_eq_natCast_iff _ _ q).mpr (mem_primeLogCellSet_iff.mp hc).2.1
  simpa only [ZMod.natCast_zmod_val] using he


theorem unitPrimeCells_separated {C : Type*} [Fintype C]
    (q : ℕ) [NeZero q] (u v : C → ℝ)
    (hsep : ∀ c d, c ≠ d → v c ≤ u d ∨ v d ≤ u c) :
    ∀ c d : C × (ZMod q)ˣ, c ≠ d →
      ¬Nat.ModEq q c.2.val.val d.2.val.val ∨ v c.1 ≤ u d.1 ∨ v d.1 ≤ u c.1 := by
  intro c d hcd
  by_cases hfirst : c.1 = d.1
  · left
    intro hres
    apply hcd
    apply Prod.ext hfirst
    apply Units.ext
    have he := (ZMod.natCast_eq_natCast_iff _ _ q).mpr hres
    simpa only [ZMod.natCast_zmod_val] using he
  · exact Or.inr (hsep c.1 d.1 hfirst)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/HistoryFourierPolynomial.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped SchwartzMap Classical

noncomputable def historyFourierFactor {σ : Type*} (P : MvPolynomial σ ℤ)
    (a : σ → ℝ) (i : σ) (d X : ℝ) (ψ : 𝓢(ℝ, ℂ))
    (v lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) : ClippedPolynomialFactor :=
  fourierPolynomialFactor (normalizedHistoryPolynomial P a i (d * X)) ψ v lo hi hlo hhi


theorem historyFourierFactor_value {σ : Type*} (P : MvPolynomial σ ℤ)
    (a : σ → ℝ) (i : σ) (d X : ℝ) (ψ : 𝓢(ℝ, ℂ))
    (v lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (x : ℝ)
    (hd : d ≠ 0) (hX : X ≠ 0)
    (hP : MvPolynomial.eval₂ (Int.castRingHom ℝ) (Function.update a i x) P ≠ 0)
    (hrange : (MvPolynomial.eval₂ (Int.castRingHom ℝ) (Function.update a i x) P / d) / X ∈
      Set.Icc lo hi) :
    (historyFourierFactor P a i d X ψ v lo hi hlo hhi).value x =
      archimedeanLeafFactor X
        (MvPolynomial.eval₂ (Int.castRingHom ℝ) (Function.update a i x) P / d) v 1 ψ := by
  have he : (normalizedHistoryPolynomial P a i (d * X)).eval x =
      (MvPolynomial.eval₂ (Int.castRingHom ℝ) (Function.update a i x) P / d) / X := by
    rw [normalizedHistoryPolynomial_eval, div_div]
  exact fourierPolynomialFactor_original _ ψ v lo hi hlo hhi x X _ hX
    (div_ne_zero hP hd) he (he.symm ▸ hrange)

theorem historyFourierFactor_degree {σ : Type*} (P : MvPolynomial σ ℤ)
    (a : σ → ℝ) (i : σ) (d X : ℝ) (ψ : 𝓢(ℝ, ℂ))
    (v lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) :
    (historyFourierFactor P a i d X ψ v lo hi hlo hhi).polynomial.derivative.natDegree ≤
      P.totalDegree := by
  apply (Polynomial.natDegree_derivative_le _).trans
  exact (Nat.sub_le _ _).trans (normalizedHistoryPolynomial_natDegree P a i (d * X))

theorem historyFourierFactor_budget {σ : Type*} (P : MvPolynomial σ ℤ)
    (a : σ → ℝ) (i : σ) (d X : ℝ) (ψ : 𝓢(ℝ, ℂ))
    (v lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) :
    2 * (historyFourierFactor P a i d X ψ v lo hi hlo hhi).bound +
      (historyFourierFactor P a i d X ψ v lo hi hlo hhi).lip *
        ((historyFourierFactor P a i d X ψ v lo hi hlo hhi).hi -
          (historyFourierFactor P a i d X ψ v lo hi hlo hhi).lo) =
      2 * SchwartzMap.seminorm ℝ 0 0 ψ +
        (SchwartzMap.seminorm ℝ 0 0 ψ + SchwartzMap.seminorm ℝ 0 1 ψ * |v|) * (hi - lo) := rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FormulaCoprimality.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem formula_coprimality_removal {A I : Type*} [Fintype A] [Nonempty A] [Fintype I]
    {n : ℕ} (prime : A → ℕ) (hpInj : Function.Injective prime) (hprime : ∀ a, (prime a).Prime)
    (F : I → HistoryFormula (Fin (n + 1))) (coord : I → Fin (n + 1))
    (hzero : ∀ j, zeroHistoryVariable (coord j) (F j).cleared.numerator ≠ 0)
    (μ : Fin (n + 1) → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a) (hmass : ∀ i, ∑ a, μ i a = 1)
    (α V R : ℝ) (β : I → ℝ) (hα : 0 ≤ α) (hβ : ∀ j, 0 ≤ β j)
    (hV : 0 < V) (hR : 3 ≤ R)
    (hmax : ∀ i a, μ i a ≤ α) (hpmax : ∀ j a, μ (coord j) a ≤ β j)
    (hlower : ∀ a, V ≤ Real.log (prime a : ℝ)) (hupper : ∀ a, (prime a : ℝ) ≤ R)
    (hinputs : ∀ j, (F j).InputsBounded R)
    (W : (Fin (n + 1) → A) → ℂ) (B : ℝ) (hB : 0 ≤ B) (hW : ∀ x, ‖W x‖ ≤ B) :
    ‖(∑ x, (productPrior μ x : ℂ) *
        (if ∀ j, ¬prime (x (coord j)) ∣
          (integerTestValue (fun a => (prime a : ℤ)) (F j).cleared.numerator x).natAbs
          then W x else 0)) - ∑ x, (productPrior μ x : ℂ) * W x‖ ≤
      B * ∑ j, ((F j).cost : ℝ) * (α + Real.log R / V * β j) := by
  have hvalue (j : I) (x : Fin (n + 1) → A) :
      |(integerTestValue (fun a => (prime a : ℤ))
        (zeroHistoryVariable (coord j) (F j).cleared.numerator) x : ℝ)| ≤ R ^ (F j).cost := by
    apply (F j).zero_variable_bound (coord j) (fun i => (prime (x i) : ℤ)) R hR _ (hinputs j)
    intro i
    simpa only [Int.cast_natCast,
      abs_of_nonneg (show (0 : ℝ) ≤ prime (x i) from Nat.cast_nonneg _)] using hupper (x i)
  have hh := history_coprimality_removal prime hpInj hprime
    (fun j => (F j).cleared.numerator) coord hzero μ hμ hmass α V β
    (fun j => R ^ (F j).cost) hα hβ hV
    (fun j => one_le_pow₀ (by linarith : (1 : ℝ) ≤ R)) hmax hpmax hlower hvalue W B hB hW
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ hB
  apply Finset.sum_le_sum
  intro j _
  have hd : ((F j).cleared.numerator.totalDegree : ℝ) ≤ (F j).cost := by
    exact_mod_cast (F j).degree_le_cost
  rw [Real.log_pow]
  have hdeg := mul_le_mul_of_nonneg_right hd hα
  calc
    _ ≤ ((F j).cost : ℝ) * α + ((F j).cost : ℝ) * Real.log R / V * β j :=
      (add_le_add) hdeg le_rfl
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WholePrimeGrid.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical

noncomputable def wholePrimeGridCount (b : ℝ) : ℕ := ⌈Real.exp (b + 1)⌉₊ + 1

theorem wholePrimeGridCount_pos (b : ℝ) : 0 < wholePrimeGridCount b := by
  unfold wholePrimeGridCount
  omega

theorem wholePrimeGridCount_upper (b : ℝ) :
    (wholePrimeGridCount b : ℝ) ≤ Real.exp (b + 1) + 2 := by
  have h := Nat.ceil_lt_add_one (Real.exp_nonneg (b + 1))
  unfold wholePrimeGridCount
  push_cast
  linarith

theorem wholePrimeGridCount_width {a b : ℝ} (hab : a ≤ b) :
    Real.exp (a + 1) - Real.exp a ≤ (wholePrimeGridCount b : ℝ) := by
  have he : Real.exp (a + 1) ≤ Real.exp (b + 1) := Real.exp_le_exp.mpr (by linarith)
  have hc := Nat.le_ceil (Real.exp (b + 1))
  unfold wholePrimeGridCount
  push_cast
  linarith [Real.exp_pos a]

theorem interval_grid_width {N : ℕ} (hN : 0 < N) {u v : ℝ}
    (huv : u ≤ v) (hwidth : v - u ≤ (N : ℝ)) :
    0 ≤ (v - u) / (N : ℝ) ∧ (v - u) / (N : ℝ) ≤ 1 ∧
      u + (N : ℝ) * ((v - u) / (N : ℝ)) = v := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨div_nonneg (sub_nonneg.mpr huv) hp.le, ?_, ?_⟩
  · exact (div_le_one hp).mpr hwidth
  · rw [mul_div_cancel₀ _ hp.ne']
    ring


theorem whole_prime_grid_support (q : ℕ) [NeZero q] (a b : ℝ)
    (hab : a ≤ b) (hq : (q : ℝ) ≤ Real.exp (Real.exp a)) :
    let N := wholePrimeGridCount b
    let h := (Real.exp (a + 1) - Real.exp a) / (N : ℝ)
    primeCellSupport q (gridResidue (N := N) (q := q))
      (gridLower (Real.exp a) h) (gridUpper (Real.exp a) h) =
        primeLogCellSet 1 0 (Real.exp a) (Real.exp (a + 1)) := by
  intro N h
  have hp := interval_grid_width (wholePrimeGridCount_pos b)
    (Real.exp_le_exp.mpr (by linarith : a ≤ a + 1)) (wholePrimeGridCount_width hab)
  ext p
  rw [mem_gridPrimeSupport_iff_prime N q (Real.exp a) h hp.1 hq,
    mem_primeLogCellSet_iff]
  rw [show Real.exp a + N * h = Real.exp (a + 1) from hp.2.2]
  simp only [Nat.modEq_one, true_and]


theorem whole_interval_prime_grid_support (q : ℕ) [NeZero q] (a b : ℝ)
    (hab : a ≤ b) (hq : (q : ℝ) ≤ Real.exp (Real.exp a)) :
    let N := wholePrimeGridCount b
    let h := (Real.exp b - Real.exp a) / (N : ℝ)
    primeCellSupport q (gridResidue (N := N) (q := q))
      (gridLower (Real.exp a) h) (gridUpper (Real.exp a) h) =
        primeLogCellSet 1 0 (Real.exp a) (Real.exp b) := by
  intro N h
  have hwidth : Real.exp b - Real.exp a ≤ (wholePrimeGridCount b : ℝ) := by
    have hc := Nat.le_ceil (Real.exp (b + 1))
    have he : Real.exp b ≤ Real.exp (b + 1) := Real.exp_le_exp.mpr (by linarith)
    unfold wholePrimeGridCount
    push_cast
    linarith [Real.exp_pos a]
  have hp := interval_grid_width (wholePrimeGridCount_pos b)
    (Real.exp_le_exp.mpr hab) hwidth
  ext p
  rw [mem_gridPrimeSupport_iff_prime N q (Real.exp a) h hp.1 hq,
    mem_primeLogCellSet_iff]
  rw [show Real.exp a + N * h = Real.exp b from hp.2.2]
  simp only [Nat.modEq_one, true_and]


theorem wholePrimeGridCount_eventual (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ L : ℝ in atTop, ∀ b : ℝ, b ≤ K * L →
      (wholePrimeGridCount b : ℝ) ≤ Real.exp (Real.exp ((14 / 10000 : ℝ) * L)) := by
  filter_upwards [arithmetic_exponent_absorption 0 (14 / 10000) 0 (K + 3) 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    eventually_ge_atTop (1 : ℝ)] with L hrate hL
  intro b hb
  have hL0 : 0 ≤ L := by linarith
  have hCL0 : 0 ≤ K * L := mul_nonneg hK hL0
  have hscale : K * L + 3 ≤ Real.exp ((14 / 10000 : ℝ) * L) := by
    simp only [zero_mul, Real.exp_zero, mul_one, pow_one] at hrate
    nlinarith
  have hthree : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
  have hunit : 1 ≤ Real.exp (K * L + 1) := Real.one_le_exp_iff.mpr (by linarith)
  calc
    _ ≤ Real.exp (b + 1) + 2 := wholePrimeGridCount_upper b
    _ ≤ Real.exp (K * L + 1) + 2 := by
      have he : Real.exp (b + 1) ≤ Real.exp (K * L + 1) := Real.exp_le_exp.mpr (by linarith)
      linarith
    _ ≤ 3 * Real.exp (K * L + 1) := by linarith
    _ ≤ Real.exp 2 * Real.exp (K * L + 1) :=
      mul_le_mul_of_nonneg_right hthree (Real.exp_nonneg _)
    _ = Real.exp (K * L + 3) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr hscale

end Ostmann

end OAI

end
