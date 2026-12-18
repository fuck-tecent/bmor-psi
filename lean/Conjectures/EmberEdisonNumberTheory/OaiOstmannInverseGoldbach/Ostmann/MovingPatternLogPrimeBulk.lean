import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MatchedDiagonalEnergy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ConstituentUniqueRootEnergy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FrozenSpectatorAverage
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.OriginalSeparatedBulkBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternBulkKernel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOuterResidueComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternBulkIdentity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPolynomialRelabel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkWeightedErrorRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingSeparatedPageDeletion
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternNormKernel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRestoredEnergy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternLogIntegrand

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MatchedHistoryEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical ComplexConjugate

theorem permuted_root_energy_le {A R : Type*} [Fintype A] [Fintype R]
    (e : Equiv.Perm A) (μ : A → ℝ) (F : R → A → ℂ) (A₀ : ℝ)
    (hA₀ : 0 ≤ A₀) (hμ : ∀ a, 0 ≤ μ a) (hbound : ∀ a, μ a ≤ A₀) :
    ‖∑ s, ∑ a, ((μ a * μ (e a) : ℝ) : ℂ) * F s a * conj (F s (e a))‖ ≤
      A₀ * ∑ s, ∑ a, μ a * ‖F s a‖ ^ 2 := by
  have hs (s : R) := matched_diagonal_energy e μ μ (F s) (F s) (fun _ => 1) A₀
    hA₀ hμ hμ (fun _ => by simp) (fun a _ _ => ⟨hbound a, hbound (e a)⟩)
  simp only [mul_one] at hs
  calc
    _ ≤ ∑ s, ‖∑ a, ((μ a * μ (e a) : ℝ) : ℂ) * F s a * conj (F s (e a))‖ := norm_sum_le _ _
    _ ≤ ∑ s, A₀ / 2 * ((∑ a, μ a * ‖F s a‖ ^ 2) + ∑ a, μ a * ‖F s a‖ ^ 2) :=
      Finset.sum_le_sum fun s _ => hs s
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring


theorem permuted_history_energy_le {A D R : Type*}
    [Fintype A] [Fintype D] [Fintype R]
    (e : Equiv.Perm A) (μ : A → ℝ) (root : D → R) (F : D → A → ℂ) (A₀ : ℝ)
    (hA₀ : 0 ≤ A₀) (hμ : ∀ a, 0 ≤ μ a) (hbound : ∀ a, μ a ≤ A₀)
    (hunique : ∀ a d d', F d a ≠ 0 → F d' a ≠ 0 → root d = root d' → d = d') :
    ‖∑ d, ∑ d', if root d = root d' then
      ∑ a, ((μ a * μ (e a) : ℝ) : ℂ) * (F d a * conj (F d' (e a))) else 0‖ ≤
      A₀ * ∑ d, ∑ a, μ a * ‖F d a‖ ^ 2 := by
  rw [← rootFibreSum_weighted_pair root root (fun a => μ a * μ (e a)) F
    (fun d a => F d (e a))]
  have h := permuted_root_energy_le e μ (fun s a => rootFibreSum root s (fun d => F d a))
    A₀ hA₀ hμ hbound
  simp only [mul_assoc] at h
  apply h.trans_eq
  congr 1
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, rootFibreSum_energy_of_unique root _ (hunique _), Finset.mul_sum]
  exact Finset.sum_comm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/SupportedMatchedHistoryEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical ComplexConjugate

theorem permuted_root_energy_on_support {A R : Type*} [Fintype A] [Fintype R]
    (e : Equiv.Perm A) (μ : A → ℝ) (F : R → A → ℂ) (A₀ : ℝ)
    (hA₀ : 0 ≤ A₀) (hμ : ∀ a, 0 ≤ μ a) (hbound : ∀ s a, F s a ≠ 0 → μ a ≤ A₀) :
    ‖∑ s, ∑ a, ((μ a * μ (e a) : ℝ) : ℂ) * F s a * conj (F s (e a))‖ ≤
      A₀ * ∑ s, ∑ a, μ a * ‖F s a‖ ^ 2 := by
  have hs (s : R) := matched_diagonal_energy e μ μ (F s) (F s) (fun _ => 1) A₀
    hA₀ hμ hμ (fun _ => by simp) (fun a ha he => ⟨hbound s a ha, hbound s (e a) he⟩)
  simp only [mul_one] at hs
  calc
    _ ≤ ∑ s, ‖∑ a, ((μ a * μ (e a) : ℝ) : ℂ) * F s a * conj (F s (e a))‖ := norm_sum_le _ _
    _ ≤ ∑ s, A₀ / 2 * ((∑ a, μ a * ‖F s a‖ ^ 2) + ∑ a, μ a * ‖F s a‖ ^ 2) :=
      Finset.sum_le_sum fun s _ => hs s
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring


theorem permuted_history_energy_on_support {A D R : Type*}
    [Fintype A] [Fintype D] [Fintype R]
    (e : Equiv.Perm A) (μ : A → ℝ) (root : D → R) (F : D → A → ℂ) (A₀ : ℝ)
    (hA₀ : 0 ≤ A₀) (hμ : ∀ a, 0 ≤ μ a) (hbound : ∀ a d, F d a ≠ 0 → μ a ≤ A₀)
    (hunique : ∀ a d d', F d a ≠ 0 → F d' a ≠ 0 → root d = root d' → d = d') :
    ‖∑ d, ∑ d', if root d = root d' then
      ∑ a, ((μ a * μ (e a) : ℝ) : ℂ) * (F d a * conj (F d' (e a))) else 0‖ ≤
      A₀ * ∑ d, ∑ a, μ a * ‖F d a‖ ^ 2 := by
  rw [← rootFibreSum_weighted_pair root root (fun a => μ a * μ (e a)) F
    (fun d a => F d (e a))]
  have h := permuted_root_energy_on_support e μ (fun s a => rootFibreSum root s (fun d => F d a))
    A₀ hA₀ hμ (by
      intro s a ha
      by_contra hn
      have hz (d : D) : F d a = 0 := by
        by_contra hd
        exact hn (hbound a d hd)
      exact ha (by simp [rootFibreSum, hz]))
  simp only [mul_assoc] at h
  apply h.trans_eq
  congr 1
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, rootFibreSum_energy_of_unique root _ (hunique _), Finset.mul_sum]
  exact Finset.sum_comm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/FrozenSpectatorGain.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators


theorem exists_frozenSpectatorGain (n : ℕ) (C D : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ N : ℕ, 3 ≤ N ∧
      ∀ (q : ℕ) [Fact q.Prime], N ≤ q →
      ∀ (σ : Type*) (base : σ → ℕ) (m : ℕ), 0 < m →
      ∀ (t : Bool → FrequencyTree ℤ (n + 2))
        (small : Bool → TreeLeafTuple (List σ) (n + 2))
        (samples : Bool → MovingSampleSlots σ (n + 2)),
      (∀ b, movingGiantFrequencyUnits q (n + 2) (t b)) →
      (∀ b, ((treeLeafProduct (n + 2) (movingSlotValues base (n + 2) (small b)) : ℕ) :
        ZMod q) ≠ 0) →
      (∀ b, ((samples b).values base).UnitsAt q) →
      ∀ (twist : Bool → (ZMod q)ˣ) (e : Equiv.Perm (TreeLeafIndex (n + 2) × Fin m)),
      4 * Fintype.card (arrangementGraph m e).ConnectedComponent ≤
        3 * Fintype.card (TreeLeafIndex (n + 2)) →
      ∀ (S : Finset (ZMod q)), (1 / 3 : ℝ) ≤ residueDensity S →
      residueDensity S ≤ 2 / 3 → S.Nonempty → S.card < q →
      ∀ β : ℝ, 2 * β ≤ ε →
      (∀ (χ : MulChar (ZMod q) ℂ), χ ≠ 1 → ∀ a : ZMod q,
        ‖(S.card : ℂ)⁻¹ * ∑ x ∈ S, χ⁻¹ (-a - x)‖ ≤ β) →
      ‖(Fintype.card (TreeLeafIndex (n + 2) × Fin m → (ZMod q)ˣ) : ℂ)⁻¹ *
        ∑ z, frozenBulkSpectatorHaar base (n + 2) m t small samples twist e
          (normalizedResidueTransform S) z‖ ≤ signedBulkGainTarget (n + 2) C D := by
  obtain ⟨ε, hε, hε1, N, hN, hnum⟩ := exists_signedBulkGain_parameters n C D
  refine ⟨ε, hε, hε1, N, hN, ?_⟩
  intro q hq hqN σ base m hm t small samples hfreq hsmall hsamples twist e hgood S hlo hhi hS hSq β hβ hbias
  exact frozenBulkSpectatorHaar_mean_le (hN.trans hqN) base n m hm t small samples
    hfreq hsmall hsamples twist e hgood S hlo hhi hS hSq β ε hε.le hε1
    (hnum q hqN).1 hβ hbias (signedBulkGainTarget (n + 2) C D)
    (signedBulkGainTarget_pos _ _ _).le (hnum q hqN).2

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternSpectatorUnits.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem movingSlotValues_unit {σ : Type*} {q : ℕ} [Fact q.Prime]
    (value : σ → ℕ) (n : ℕ) (small : TreeLeafTuple (List σ) n)
    (h : ∀ i ∈ flattenMovingSlots n small, (value i : ZMod q) ≠ 0) :
    ((treeLeafProduct n (movingSlotValues value n small) : ℕ) : ZMod q) ≠ 0 := by
  rw [← movingSlotValues_flatten, MovingSlotReversal.naturalProduct, Nat.cast_list_prod, List.map_map]
  apply List.prod_ne_zero
  intro hz
  obtain ⟨i, hi, he⟩ := List.mem_map.mp hz
  exact h i hi he

theorem MovingSampleSlots.values_units_of_coordinates {σ : Type*} {q : ℕ} [Fact q.Prime]
    (value : σ → ℕ) {n : ℕ} (samples : MovingSampleSlots σ n)
    (h : ∀ i, (value (movingSampleCoordinates σ n samples i) : ZMod q) ≠ 0) :
    (samples.values value).UnitsAt q := by
  induction samples with
  | leaf => trivial
  | @node n u l r ihL ihR =>
    refine ⟨?_, ihL (fun i => h (.inr (true, i))), ihR (fun i => h (.inr (false, i)))⟩
    rw [← movingCompensationValues_product]
    apply movingSlotValues_unit
    apply movingCompensationSlots_forall
    intro a j
    exact h (.inl (a, j))

theorem movingPatternFiniteSamples_units {B C : Type*} {N n q : ℕ} [Fact q.Prime]
    (e : Fin (N + 1) ≃ B ⊕ C) (value : Fin (N + 1) → ℕ)
    (pattern : Bool × MovingSampleIndex n → C)
    (h : ∀ c, (value (e.symm (.inr c)) : ZMod q) ≠ 0) (b : Bool) :
    ((movingPatternFiniteSamples e n pattern b).values value).UnitsAt q := by
  apply MovingSampleSlots.values_units_of_coordinates
  intro i
  simpa only [movingPatternFiniteSamples, movingPatternSamples, Equiv.apply_symm_apply,
    Function.comp_apply] using h (pattern (b, i))

theorem movingPatternFiniteSmall_unit {B C : Type*} {N n q : ℕ} [Fact q.Prime]
    (e : Fin (N + 1) ≃ B ⊕ C) (value : Fin (N + 1) → ℕ)
    (small : TreeLeafTuple (List B) n)
    (h : ∀ b ∈ flattenMovingSlots n small, (value (e.symm (.inl b)) : ZMod q) ≠ 0) :
    ((treeLeafProduct n (movingSlotValues value n (movingPatternFiniteSmall e n small)) : ℕ) : ZMod q) ≠ 0 := by
  apply movingSlotValues_unit
  intro i hi
  rw [movingPatternFiniteSmall, flattenMovingSlots_map] at hi
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hi
  exact h b hb

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternSpectatorGain.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingPatternSpectatorHaar_mean_le {B C : Type*} {N q n m : ℕ} [Fact q.Prime]
    (e : Fin (N + 1) ≃ B ⊕ C) (base : Fin (N + 1) → ℕ)
    (t : Bool → FrequencyTree ℤ (n + 2))
    (small : Bool → TreeLeafTuple (List B) (n + 2))
    (pattern : Bool × MovingSampleIndex (n + 2) → C)
    (hq : 3 ≤ q) (hm : 0 < m)
    (hfreq : ∀ b, ∀ s ∈ allFrequencyList (n + 2) (t b), s ≠ 0 ∧ s.natAbs < q)
    (hsmall : ∀ b, ∀ i ∈ flattenMovingSlots (n + 2) (small b),
      (base (e.symm (.inl i)) : ZMod q) ≠ 0)
    (hsamples : ∀ c, (base (e.symm (.inr c)) : ZMod q) ≠ 0)
    (twist : Bool → (ZMod q)ˣ) (perm : Equiv.Perm (TreeLeafIndex (n + 2) × Fin m))
    (hgood : 4 * Fintype.card (arrangementGraph m perm).ConnectedComponent ≤
      3 * Fintype.card (TreeLeafIndex (n + 2)))
    (S : Finset (ZMod q)) (hlo : (1 / 3 : ℝ) ≤ residueDensity S)
    (hhi : residueDensity S ≤ 2 / 3) (hS : S.Nonempty) (hSq : S.card < q)
    (β ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hprincipal : 3 / Real.sqrt (q : ℝ) ≤ ε) (hβ : 2 * β ≤ ε)
    (hbias : ∀ (χ : MulChar (ZMod q) ℂ), χ ≠ 1 → ∀ a : ZMod q,
      ‖(S.card : ℂ)⁻¹ * ∑ x ∈ S, χ⁻¹ (-a - x)‖ ≤ β)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hnum : quartetTreeConstant n * (ε ^ 2 + Real.sqrt (3 / (q : ℝ))) ≤ δ ^ 2) :
    ‖(Fintype.card (TreeLeafIndex (n + 2) × Fin m → (ZMod q)ˣ) : ℂ)⁻¹ *
      ∑ z, frozenBulkSpectatorHaar base (n + 2) m t
        (fun b => movingPatternFiniteSmall e (n + 2) (small b))
        (movingPatternFiniteSamples e (n + 2) pattern) twist perm (normalizedResidueTransform S) z‖ ≤ δ := by
  exact frozenBulkSpectatorHaar_mean_le hq base n m hm t _ _
    (fun b => movingGiantFrequencyUnits_of_bounds (t b) (hfreq b))
    (fun b => movingPatternFiniteSmall_unit e base (small b) (hsmall b))
    (movingPatternFiniteSamples_units e base pattern hsamples)
    twist perm hgood S hlo hhi hS hSq β ε hε hε1 hprincipal hβ hbias δ hδ hnum

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSpectatorCost.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem normalizedResidueTransform_norm_le_sqrt {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) (hS : S.Nonempty) (hSp : S.card < p) (x : ZMod p) :
    ‖normalizedResidueTransform S x‖ ≤ Real.sqrt (p : ℝ) := by
  have hx : ‖normalizedResidueTransform S x‖ ^ 2 ≤
      ∑ y : ZMod p, ‖normalizedResidueTransform S y‖ ^ 2 :=
    Finset.single_le_sum (f := fun y : ZMod p => ‖normalizedResidueTransform S y‖ ^ 2)
      (fun y _ => sq_nonneg _) (Finset.mem_univ x)
  rw [normalizedResidueTransform_energy S hS hSp] at hx
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg p : (0 : ℝ) ≤ p),
    Real.sqrt_nonneg (p : ℝ), norm_nonneg (normalizedResidueTransform S x)]

theorem normalizedResidueTransform_norm_le_prime {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) (hS : S.Nonempty) (hSp : S.card < p) (x : ZMod p) :
    ‖normalizedResidueTransform S x‖ ≤ p := by
  apply (normalizedResidueTransform_norm_le_sqrt S hS hSp x).trans
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg p : (0 : ℝ) ≤ p), Real.sqrt_nonneg (p : ℝ)]


theorem moving_spectator_product_cost (n m : ℕ) (p : Fin m → ℕ)
    (V : ℝ) (hp : ∀ i, (p i : ℝ) ≤ Real.exp V) :
    (∏ i, (p i : ℝ) ^ (2 ^ (n + 1))) ≤
      Real.exp ((2 ^ (n + 1) : ℕ) * (m : ℝ) * V) := by
  calc
    _ ≤ ∏ _i : Fin m, (Real.exp V) ^ (2 ^ (n + 1)) := by
      apply Finset.prod_le_prod₀
      · intro i _
        positivity
      · intro i _
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hp i) _
    _ = _ := by
      simp only [← Real.exp_nat_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      ring

theorem moving_spectator_linear_cost (n m : ℕ) (p : Fin m → ℕ)
    (K L A : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L) (_hA : 0 ≤ A)
    (hm : (m : ℝ) ≤ K * L) (hamp : A ≤ Real.exp (K * L))
    (hp : ∀ i, (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) :
    A * (∏ i, (p i : ℝ) ^ (2 ^ (n + 1))) ≤
      Real.exp ((((2 ^ (n + 1) : ℕ) : ℝ) + 1) * K * L *
        Real.exp ((1 / 1000 : ℝ) * L)) := by
  have hE : 1 ≤ Real.exp ((1 / 1000 : ℝ) * L) :=
    Real.one_le_exp_iff.mpr (by positivity)
  calc
    _ ≤ Real.exp (K * L) *
        Real.exp ((2 ^ (n + 1) : ℕ) * (m : ℝ) * Real.exp ((1 / 1000 : ℝ) * L)) :=
      mul_le_mul hamp (moving_spectator_product_cost n m p _ hp)
        (Finset.prod_nonneg fun i _ => by positivity) (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hm' := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (2 ^ (n + 1))))
        (Real.exp_nonneg ((1 / 1000 : ℝ) * L))
      have hKL := mul_le_mul_of_nonneg_left hE (mul_nonneg hK hL)
      nlinarith

theorem moving_frozen_residue_coefficient_norm {σ J : Type*}
    (base : σ → ℕ) (slot : J ↪ σ) (outside : List ℕ)
    (F : Bool → {k : ℕ} → MovingSlotData σ k → ℤ → ℂ)
    (E : Bool → {k : ℕ} → MovingSlotData σ k → ℤ → ℤ → ℤ → ℝ)
    (n m : ℕ) (data : Bool → MovingSlotData σ n) (childBound : ℕ → ℕ)
    (R : ℤ) (r : ℕ) [NeZero r] (P : PublishedProgressionInput) (Q : ℕ)
    (y : ℝ) (hy : 0 ≤ y) (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
    (S : ∀ i, Finset (ZMod (p i))) (hS : ∀ i, (S i).Nonempty)
    (hSp : ∀ i, (S i).card < p i)
    (t : Bool → FrequencyTree ℤ n) (small : Bool → TreeLeafTuple (List σ) n)
    (samples : Bool → MovingSampleSlots σ n)
    (twist : ∀ i, Bool → (ZMod (p i))ˣ)
    (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
    (a : J → (ZMod r)ˣ) (z : ∀ i, TreeLeafIndex n × Fin m → (ZMod (p i))ˣ) :
    ‖frozenBulkFrequencyFactor base slot outside F E data childBound R r P Q y a *
      ∏ i, frozenBulkSpectatorHaar base n m t small samples (twist i) perm
        (normalizedResidueTransform (S i)) (z i)‖ ≤
      (2 * (‖movingDataWeight (F false) (E false) (data false)‖ *
        ‖movingDataWeight (F true) (E true) (data true)‖)) *
          ∏ i, (p i : ℝ) ^ (2 ^ (n + 1)) := by
  rw [norm_mul, norm_prod]
  apply mul_le_mul
    (frozenBulkFrequencyFactor_norm_le base slot outside F E data childBound R r P Q y hy a)
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ =>
      frozenBulkSpectatorHaar_norm_le base n m t small samples (twist i) perm
        (normalizedResidueTransform (S i)) (p i) (Nat.cast_nonneg _)
        (normalizedResidueTransform_norm_le_prime (S i) (hS i) (hSp i)) (z i)))
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternCellError.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators SchwartzMap


theorem PublishedProgressionInput.movingPattern_cell_error_rate
    (P : PublishedProgressionInput) (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ)
    (A lo hi B D F Cnorm : ℝ) (hA : 0 ≤ A) (hhi : lo ≤ hi) (hF : 0 ≤ F) :
    ∃ C : ℝ, 1 ≤ C ∧ Cnorm ≤ C ∧ ∀ᶠ L : ℝ in atTop,
      let m := spectatorBulkCount k L
      ∀ (Cell : Type) [Fintype Cell] (M Q : ℕ) [NeZero M], 2 ≤ Q →
      Real.log (4 * (Q : ℝ)) ≤ 2 * Real.exp ((12 / 10000 : ℝ) * L) →
      ∀ (p : Fin m → ℕ) (Z : (TreeLeafIndex n × Fin m) → ℝ)
        (a : ((TreeLeafIndex n × Fin m) → (ZMod M)ˣ) → ℂ) (amp T : ℝ),
      (∀ i, (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      (∀ j, 0 ≤ Z j) → (∀ j, Z j ≤ Real.exp (C * L)) →
      (Fintype.card Cell : ℝ) ≤ Real.exp (Real.exp ((14 / 10000 : ℝ) * L)) →
      (Fintype.card (ZMod M)ˣ : ℝ) ≤ Real.exp (Real.exp ((12 / 10000 : ℝ) * L)) →
      0 ≤ amp → amp ≤ Real.exp (F * m) →
      (∀ z, ‖a z‖ ≤ amp * ∏ i, (p i : ℝ) ^ (2 ^ (n + 1))) →
      Real.exp ((39 / 10000 : ℝ) * L) ≤ T →
      ∀ u : (TreeLeafIndex n × Fin m) → Cell → ℝ, (∀ j c, T ≤ u j c) →
      (∏ j, Z j) * ∑ c : (TreeLeafIndex n × Fin m) → Cell,
        ∑ z : (TreeLeafIndex n × Fin m) → (ZMod M)ˣ, ‖a z‖ *
          (2 ^ Fintype.card (TreeLeafIndex n × Fin m) * ∑ j,
            bulkKernelPairComparisonBudget ψ (Real.exp (A * m)) lo hi n
              (2 ^ n * (r₀ + m + 4 * n + 4)) (2 ^ n * (r₀ + m + 4 * n)) 0 B D *
              bulkPrimeErrorFactor P Q (u j (c j))) ≤
        Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)) := by
  obtain ⟨C₀, hC₀, hkernel⟩ := movingPatternKernelBudget_spectatorScale ψ n r₀ k A lo hi B D hA hhi
  let K := (F + 1) * ((k : ℝ) ^ 4 + 1)
  let C := max C₀ ((((2 ^ (n + 1) : ℕ) : ℝ) + 1) * K)

  let C' := max (max C (((2 ^ n : ℕ) : ℝ) * (k : ℝ) ^ 4)) Cnorm
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hC₀C : C₀ ≤ C' := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hC' : 1 ≤ C' := hC₀.trans hC₀C
  refine ⟨C', hC', le_max_right _ _, ?_⟩
  filter_upwards [P.bulk_weighted_error_rate C' hC', eventually_ge_atTop (1 : ℝ)] with L hrate hL
  dsimp only
  intro Cell _ M Q _ hQ hQlog p Z a amp T hp hZ0 hZ hcell hunit hamp0 hamp ha hT u hu
  let m := spectatorBulkCount k L
  have hL0 : 0 ≤ L := by linarith
  have hm := spectatorBulkCount_upper k L hL0
  have hFK : F * (k : ℝ) ^ 4 ≤ K := by
    dsimp only [K]
    nlinarith [pow_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) 4]
  have hKk : (k : ℝ) ^ 4 ≤ K := by
    dsimp only [K]
    nlinarith [mul_nonneg hF (pow_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) 4)]
  have hmK : (m : ℝ) ≤ K * L := hm.trans (mul_le_mul_of_nonneg_right hKk hL0)
  have hampK : amp ≤ Real.exp (K * L) := hamp.trans (Real.exp_le_exp.mpr (by
    exact (mul_le_mul_of_nonneg_left hm hF).trans (by nlinarith [mul_le_mul_of_nonneg_right hFK hL0])))
  let bound := amp * ∏ i, (p i : ℝ) ^ (2 ^ (n + 1))
  have hbound0 : 0 ≤ bound := mul_nonneg hamp0 (Finset.prod_nonneg fun i _ => by positivity)
  have hbound : bound ≤ Real.exp (C' * L * Real.exp ((1 / 1000 : ℝ) * L)) := by
    apply (moving_spectator_linear_cost n m p K L amp hK hL0 hamp0 hmK hampK hp).trans
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    apply mul_le_mul_of_nonneg_right _ hL0
    exact (le_max_right C₀ _).trans ((le_max_left C _).trans (le_max_left _ _))
  have hdim : (Fintype.card (TreeLeafIndex n × Fin m) : ℝ) ≤ C' * L := by
    simp only [Fintype.card_prod, card_treeLeafIndex, Fintype.card_fin, Nat.cast_mul]
    calc
      _ ≤ (2 ^ n : ℕ) * ((k : ℝ) ^ 4 * L) :=
        mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
      _ ≤ C' * L := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hL0
  have hbudget := hkernel L hL
  have hbudget' : bulkKernelPairComparisonBudget ψ (Real.exp (A * m)) lo hi n
      (2 ^ n * (r₀ + m + 4 * n + 4)) (2 ^ n * (r₀ + m + 4 * n)) 0 B D ≤
      Real.exp (C' * L ^ 2) :=
    hbudget.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC₀C (sq_nonneg L)))
  have hb := @hrate (TreeLeafIndex n × Fin m) Cell inferInstance inferInstance M Q
    inferInstance hQ hQlog Z a bound
    (bulkKernelPairComparisonBudget ψ (Real.exp (A * m)) lo hi n
      (2 ^ n * (r₀ + m + 4 * n + 4)) (2 ^ n * (r₀ + m + 4 * n)) 0 B D)
    T hZ0 hbound0 (bulkKernelPairComparisonBudget_nonneg _ _ _ _ _ _ _ _ _ _)
    hdim hZ hcell hunit hbound hbudget' ha hT u hu
  simpa only [finite_univ_canonical] using hb

theorem PublishedProgressionInput.movingPattern_cell_error_rate_window
    (P : PublishedProgressionInput) (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ)
    (A H B D F Cnorm : ℝ) (hA : 0 ≤ A) (hH : 0 ≤ H) (hF : 0 ≤ F) :
    ∃ C : ℝ, 1 ≤ C ∧ Cnorm ≤ C ∧ ∀ᶠ L : ℝ in atTop,
      let m := spectatorBulkCount k L
      ∀ lo hi : ℝ, lo ≤ hi → hi - lo ≤ Real.exp (H * m) →
      ∀ (Cell : Type) [Fintype Cell] (M Q : ℕ) [NeZero M], 2 ≤ Q →
      Real.log (4 * (Q : ℝ)) ≤ 2 * Real.exp ((12 / 10000 : ℝ) * L) →
      ∀ (p : Fin m → ℕ) (Z : (TreeLeafIndex n × Fin m) → ℝ)
        (a : ((TreeLeafIndex n × Fin m) → (ZMod M)ˣ) → ℂ) (amp T : ℝ),
      (∀ i, (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      (∀ j, 0 ≤ Z j) → (∀ j, Z j ≤ Real.exp (C * L)) →
      (Fintype.card Cell : ℝ) ≤ Real.exp (Real.exp ((14 / 10000 : ℝ) * L)) →
      (Fintype.card (ZMod M)ˣ : ℝ) ≤ Real.exp (Real.exp ((12 / 10000 : ℝ) * L)) →
      0 ≤ amp → amp ≤ Real.exp (F * m) →
      (∀ z, ‖a z‖ ≤ amp * ∏ i, (p i : ℝ) ^ (2 ^ (n + 1))) →
      Real.exp ((39 / 10000 : ℝ) * L) ≤ T →
      ∀ u : (TreeLeafIndex n × Fin m) → Cell → ℝ, (∀ j c, T ≤ u j c) →
      (∏ j, Z j) * ∑ c : (TreeLeafIndex n × Fin m) → Cell,
        ∑ z : (TreeLeafIndex n × Fin m) → (ZMod M)ˣ, ‖a z‖ *
          (2 ^ Fintype.card (TreeLeafIndex n × Fin m) * ∑ j,
            bulkKernelPairComparisonBudget ψ (Real.exp (A * m)) lo hi n
              (2 ^ n * (r₀ + m + 4 * n + 4)) (2 ^ n * (r₀ + m + 4 * n)) 0 B D *
              bulkPrimeErrorFactor P Q (u j (c j))) ≤
        Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)) := by
  obtain ⟨C₀, hC₀, hkernel⟩ := movingPatternKernelBudget_spectatorScale_window ψ n r₀ k A H B D hA hH
  let K := (F + 1) * ((k : ℝ) ^ 4 + 1)
  let C := max C₀ ((((2 ^ (n + 1) : ℕ) : ℝ) + 1) * K)

  let C' := max (max C (((2 ^ n : ℕ) : ℝ) * (k : ℝ) ^ 4)) Cnorm
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hC₀C : C₀ ≤ C' := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hC' : 1 ≤ C' := hC₀.trans hC₀C
  refine ⟨C', hC', le_max_right _ _, ?_⟩
  filter_upwards [P.bulk_weighted_error_rate C' hC', eventually_ge_atTop (1 : ℝ)] with L hrate hL
  dsimp only
  intro lo hi hhi hwidth Cell _ M Q _ hQ hQlog p Z a amp T hp hZ0 hZ hcell hunit hamp0 hamp ha hT u hu
  let m := spectatorBulkCount k L
  have hL0 : 0 ≤ L := by linarith
  have hm := spectatorBulkCount_upper k L hL0
  have hFK : F * (k : ℝ) ^ 4 ≤ K := by
    dsimp only [K]
    nlinarith [pow_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) 4]
  have hKk : (k : ℝ) ^ 4 ≤ K := by
    dsimp only [K]
    nlinarith [mul_nonneg hF (pow_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) 4)]
  have hmK : (m : ℝ) ≤ K * L := hm.trans (mul_le_mul_of_nonneg_right hKk hL0)
  have hampK : amp ≤ Real.exp (K * L) := hamp.trans (Real.exp_le_exp.mpr (by
    exact (mul_le_mul_of_nonneg_left hm hF).trans (by nlinarith [mul_le_mul_of_nonneg_right hFK hL0])))
  let bound := amp * ∏ i, (p i : ℝ) ^ (2 ^ (n + 1))
  have hbound0 : 0 ≤ bound := mul_nonneg hamp0 (Finset.prod_nonneg fun i _ => by positivity)
  have hbound : bound ≤ Real.exp (C' * L * Real.exp ((1 / 1000 : ℝ) * L)) := by
    apply (moving_spectator_linear_cost n m p K L amp hK hL0 hamp0 hmK hampK hp).trans
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    apply mul_le_mul_of_nonneg_right _ hL0
    exact (le_max_right C₀ _).trans ((le_max_left C _).trans (le_max_left _ _))
  have hdim : (Fintype.card (TreeLeafIndex n × Fin m) : ℝ) ≤ C' * L := by
    simp only [Fintype.card_prod, card_treeLeafIndex, Fintype.card_fin, Nat.cast_mul]
    calc
      _ ≤ (2 ^ n : ℕ) * ((k : ℝ) ^ 4 * L) :=
        mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
      _ ≤ C' * L := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hL0
  have hbudget := hkernel L hL lo hi hhi hwidth
  have hbudget' : bulkKernelPairComparisonBudget ψ (Real.exp (A * m)) lo hi n
      (2 ^ n * (r₀ + m + 4 * n + 4)) (2 ^ n * (r₀ + m + 4 * n)) 0 B D ≤
      Real.exp (C' * L ^ 2) :=
    hbudget.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC₀C (sq_nonneg L)))
  have hb := @hrate (TreeLeafIndex n × Fin m) Cell inferInstance inferInstance M Q
    inferInstance hQ hQlog Z a bound
    (bulkKernelPairComparisonBudget ψ (Real.exp (A * m)) lo hi n
      (2 ^ n * (r₀ + m + 4 * n + 4)) (2 ^ n * (r₀ + m + 4 * n)) 0 B D)
    T hZ0 hbound0 (bulkKernelPairComparisonBudget_nonneg _ _ _ _ _ _ _ _ _ _)
    hdim hZ hcell hunit hbound hbudget' ha hT u hu
  simpa only [finite_univ_canonical] using hb

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternKernelGain.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped SchwartzMap

theorem bulkKernelPair_smooth_le_budget (ψ : 𝓢(ℝ, ℂ)) (V lo hi : ℝ)
    (n d r e : ℕ) (B D : ℝ) :
    (movingFourierVariationBudget ψ V lo hi n *
      (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2 ≤
    bulkKernelPairComparisonBudget ψ V lo hi n d r e B D := by
  let c := 2 * (((2 ^ n + (2 ^ n - 1)) * (2 * (n * d + e) + r)) +
    ((3 * (2 ^ n - 1) + 2 * 2 ^ n) * (2 * (n * d + e) + r)))
  have hc : (1 : ℝ) ≤ ((c + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 c
  exact le_mul_of_one_le_left (sq_nonneg _) hc


theorem exists_movingPatternKernelGain (ψ : 𝓢(ℝ, ℂ)) (n r₀ : ℕ)
    (A lo hi B D F gain : ℝ) (hA : 0 ≤ A) (hhi : lo ≤ hi) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ∀ amp δ : ℝ,
      0 ≤ amp → amp ≤ Real.exp (F * m) → 0 ≤ δ →
      δ ≤ signedBulkGainTarget n (C + F) gain →
      let W := (movingFourierVariationBudget ψ (Real.exp (A * m)) lo hi n *
        (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2
      (W * amp) * 4 ^ Fintype.card (TreeLeafIndex n × Fin m) * δ ^ m ≤
        Real.exp (-gain * m) := by
  obtain ⟨C, hC, hcost⟩ := movingPatternKernelBudget_exp ψ n r₀ A lo hi B D hA hhi
  refine ⟨2 * C, by positivity, ?_⟩
  intro m hm amp δ hamp hampBound hδ hgain
  dsimp only
  let W := (movingFourierVariationBudget ψ (Real.exp (A * m)) lo hi n *
    (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2
  have hW : 0 ≤ W := sq_nonneg _
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hWbound : W ≤ Real.exp (2 * C * m) := by
    apply (bulkKernelPair_smooth_le_budget ψ (Real.exp (A * m)) lo hi n
      (2 ^ n * (r₀ + m + 4 * n + 4)) (2 ^ n * (r₀ + m + 4 * n)) 0 B D).trans
    apply (hcost m).trans
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hamp' : W * amp ≤ Real.exp ((2 * C + F) * m) := by
    apply (mul_le_mul hWbound hampBound hamp (Real.exp_nonneg _)).trans_eq
    rw [← Real.exp_add]
    congr 1
    ring
  have h := signedBulkGainTarget_bound n m (2 * C + F) gain 1 (W * amp) δ
    (by norm_num) (mul_nonneg hW hamp) hδ hamp' hgain
  simpa only [one_mul] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternWindowGain.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped SchwartzMap


theorem exists_movingPatternKernelGain_window (ψ : 𝓢(ℝ, ℂ)) (n r₀ : ℕ)
    (A H B D F gain : ℝ) (hA : 0 ≤ A) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ∀ lo hi : ℝ, lo ≤ hi →
      hi - lo ≤ Real.exp (H * m) → ∀ amp δ : ℝ,
      0 ≤ amp → amp ≤ Real.exp (F * m) → 0 ≤ δ →
      δ ≤ signedBulkGainTarget n (C + F) gain →
      let W := (movingFourierVariationBudget ψ (Real.exp (A * m)) lo hi n *
        (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2
      (W * amp) * 4 ^ Fintype.card (TreeLeafIndex n × Fin m) * δ ^ m ≤
        Real.exp (-gain * m) := by
  obtain ⟨C, hC, hcost⟩ := movingPatternKernelBudget_exp_window ψ n r₀ A H B D hA hH
  refine ⟨2 * C, by positivity, ?_⟩
  intro m hm lo hi hhi hwidth amp δ hamp hampBound hδ hgain
  dsimp only
  let W := (movingFourierVariationBudget ψ (Real.exp (A * m)) lo hi n *
    (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2
  have hW : 0 ≤ W := sq_nonneg _
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hWbound : W ≤ Real.exp (2 * C * m) := by
    apply (bulkKernelPair_smooth_le_budget ψ (Real.exp (A * m)) lo hi n
      (2 ^ n * (r₀ + m + 4 * n + 4)) (2 ^ n * (r₀ + m + 4 * n)) 0 B D).trans
    apply (hcost m lo hi hhi hwidth).trans
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hamp' : W * amp ≤ Real.exp ((2 * C + F) * m) := by
    apply (mul_le_mul hWbound hampBound hamp (Real.exp_nonneg _)).trans_eq
    rw [← Real.exp_add]
    congr 1
    ring
  have h := signedBulkGainTarget_bound n m (2 * C + F) gain 1 (W * amp) δ
    (by norm_num) (mul_nonneg hW hamp) hδ hamp' hgain
  simpa only [one_mul] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternWindowPrimeGain.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap


theorem exists_movingPatternPrimeGain_window (ψ : 𝓢(ℝ, ℂ)) (n r₀ : ℕ)
    (A H B D F gain : ℝ) (hA : 0 ≤ A) (hH : 0 ≤ H) :
    ∃ ε δ : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < δ ∧ ∃ cutoff : ℕ, 3 ≤ cutoff ∧
      ∀ (m : ℕ), 1 ≤ m → ∀ lo hi : ℝ, lo ≤ hi →
      hi - lo ≤ Real.exp (H * m) → ∀ (Bidx Cidx : Type) (N : ℕ)
        (e : Fin (N + 1) ≃ Bidx ⊕ Cidx) (base : Fin (N + 1) → ℕ)
        (t : Bool → FrequencyTree ℤ (n + 2))
        (small : Bool → TreeLeafTuple (List Bidx) (n + 2))
        (pattern : Bool × MovingSampleIndex (n + 2) → Cidx)
        (p : Fin m → ℕ) [∀ i, Fact (p i).Prime],
      (∀ i, cutoff ≤ p i) →
      (∀ i b, ∀ s ∈ allFrequencyList (n + 2) (t b), s ≠ 0 ∧ s.natAbs < p i) →
      (∀ i b, ∀ j ∈ flattenMovingSlots (n + 2) (small b),
        (base (e.symm (.inl j)) : ZMod (p i)) ≠ 0) →
      (∀ i c, (base (e.symm (.inr c)) : ZMod (p i)) ≠ 0) →
      ∀ (twist : ∀ i, Bool → (ZMod (p i))ˣ)
        (perm : Equiv.Perm (TreeLeafIndex (n + 2) × Fin m)),
      4 * Fintype.card (arrangementGraph m perm).ConnectedComponent ≤
        3 * Fintype.card (TreeLeafIndex (n + 2)) →
      ∀ S : ∀ i, Finset (ZMod (p i)),
      (∀ i, (1 / 3 : ℝ) ≤ residueDensity (S i)) →
      (∀ i, residueDensity (S i) ≤ 2 / 3) →
      (∀ i, (S i).Nonempty) → (∀ i, (S i).card < p i) →
      ∀ β : Fin m → ℝ, (∀ i, 2 * β i ≤ ε) →
      (∀ i (χ : MulChar (ZMod (p i)) ℂ), χ ≠ 1 → ∀ a : ZMod (p i),
        ‖((S i).card : ℂ)⁻¹ * ∑ x ∈ S i, χ⁻¹ (-a - x)‖ ≤ β i) →
      ∀ amp : ℝ, 0 ≤ amp → amp ≤ Real.exp (F * m) →
      let W := (movingFourierVariationBudget ψ (Real.exp (A * m)) lo hi (n + 2) *
        (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ (n + 2) - 1)) ^ 2
      (∀ i, ‖(Fintype.card (TreeLeafIndex (n + 2) × Fin m → (ZMod (p i))ˣ) : ℂ)⁻¹ *
          ∑ z, frozenBulkSpectatorHaar base (n + 2) m t
            (fun b => movingPatternFiniteSmall e (n + 2) (small b))
            (movingPatternFiniteSamples e (n + 2) pattern) (twist i) perm
            (normalizedResidueTransform (S i)) z‖ ≤ δ) ∧
        (W * amp) * 4 ^ Fintype.card (TreeLeafIndex (n + 2) × Fin m) *
          δ ^ m ≤ Real.exp (-gain * m) := by
  obtain ⟨C, _, hkernel⟩ := exists_movingPatternKernelGain_window ψ (n + 2) r₀
    A H B D F gain hA hH
  obtain ⟨ε, hε, hε1, cutoff, hcutoff, hlocal⟩ := exists_frozenSpectatorGain n (C + F) gain
  let δ := signedBulkGainTarget (n + 2) (C + F) gain
  refine ⟨ε, δ, hε, hε1, signedBulkGainTarget_pos _ _ _, cutoff, hcutoff, ?_⟩
  intro m hm lo hi hhi hwidth Bidx Cidx N e base t small pattern p _ hp hfreq hsmall hsamples twist perm hgood
    S hlo hupper hS hSp β hβ hbias amp hamp hampBound
  dsimp only
  have hlocalBound (i : Fin m) :
      ‖(Fintype.card (TreeLeafIndex (n + 2) × Fin m → (ZMod (p i))ˣ) : ℂ)⁻¹ *
        ∑ z, frozenBulkSpectatorHaar base (n + 2) m t
          (fun b => movingPatternFiniteSmall e (n + 2) (small b))
          (movingPatternFiniteSamples e (n + 2) pattern) (twist i) perm
          (normalizedResidueTransform (S i)) z‖ ≤ δ :=
    hlocal (p i) (hp i) (Fin (N + 1)) base m (by omega) t _ _
      (fun b => movingGiantFrequencyUnits_of_bounds (t b) (hfreq i b))
      (fun b => movingPatternFiniteSmall_unit e base (small b) (hsmall i b))
      (movingPatternFiniteSamples_units e base pattern (hsamples i))
      (twist i) perm hgood (S i) (hlo i) (hupper i) (hS i) (hSp i) (β i) (hβ i) (hbias i)
  exact ⟨hlocalBound, hkernel m hm lo hi hhi hwidth amp δ hamp hampBound
    (signedBulkGainTarget_pos _ _ _).le le_rfl⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPrimeAverages.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingInternalPrimeAverage {σ : Type*} {n : ℕ}
    (value : σ → ℕ) (T : Bool → MovingSlotData σ n) (p : ℕ) [Fact p.Prime] : ℂ :=
  (Fintype.card ((ZMod (p ^ 2))ˣ × (ZMod (p ^ 2))ˣ) : ℂ)⁻¹ *
    ∑ z : (ZMod (p ^ 2))ˣ × (ZMod (p ^ 2))ˣ,
      movingInternalPairFactor value T p z.1 z.2

noncomputable def movingSpectatorPrimeAverage {σ : Type*} (value : σ → ℕ)
    (p : ℕ) [Fact p.Prime] (g : ZMod p → ℂ) (D : Bool → (ZMod p)ˣ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) : ℂ :=
  (Fintype.card ((ZMod p)ˣ × (ZMod p)ˣ) : ℂ)⁻¹ *
    ∑ z : (ZMod p)ˣ × (ZMod p)ˣ, movingSpectatorPairFactor value p g D T z.1 z.2

noncomputable def frozenBulkSpectatorPrime {σ : Type*} {p : ℕ} [Fact p.Prime]
    (base : σ → ℕ) (n m : ℕ) (t : Bool → FrequencyTree ℤ n)
    (small : Bool → TreeLeafTuple (List σ) n) (samples : Bool → MovingSampleSlots σ n)
    (D : Bool → (ZMod p)ˣ) (e : Equiv.Perm (TreeLeafIndex n × Fin m)) (g : ZMod p → ℂ)
    (z : TreeLeafIndex n × Fin m → (ZMod p)ˣ) : ℂ :=
  (Fintype.card ((ZMod p)ˣ × (ZMod p)ˣ) : ℂ)⁻¹ *
    ∑ a, frozenBulkSpectatorPair base n m t small samples D e g a z

theorem movingArithmeticPrimePageFactor_averages {σ I : Type*}
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (value : σ → ℕ) (outside : List ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (D : Bool → ∀ i, (ZMod (q i))ˣ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (nodes : Bool → List MovingFormulaNode)
    (R : ℤ) (r : ℕ) [NeZero r] (P : Finset ℕ) (S : Finset I)
    [∀ p : P, Fact p.val.Prime] [∀ b, NeZero (movingArithmeticModuli r q P S b)]
    (input : PublishedProgressionInput) (Q : ℕ) (x y : ℝ) :
    (∏ b, (Fintype.card ((ZMod (movingArithmeticModuli r q P S b))ˣ ×
      (ZMod (movingArithmeticModuli r q P S b))ˣ) : ℂ)⁻¹ *
      ∑ z, movingArithmeticPrimePageFactor r q P S input Q x y
        (movingArithmeticLocalFactor q value outside F E g D T nodes R r P S) b z) =
      movingFrequencyPrimeAverage value outside F E T nodes R r input Q x y *
        (∏ p : P, movingInternalPrimeAverage value T p.val) *
        ∏ i : S, movingSpectatorPrimeAverage value (q i.val) (g i.val)
          (fun side => D side i.val) T := by
  simp only [Fintype.prod_sum_type, Fintype.prod_unique, movingArithmeticPrimePageFactor,
    movingArithmeticLocalFactor, movingArithmeticModuli, movingFrequencyPrimeAverage,
    correctedPrimePairAverage, movingInternalPrimeAverage, movingSpectatorPrimeAverage]
  rw [← mul_assoc]
  congr 4


theorem movingSeparatedPairResidueCoefficient_prime_page_factorization {σ I : Type*}
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (value : σ → ℕ) (outside : List ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (D : Bool → ∀ i, (ZMod (q i))ˣ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (nodes : Bool → List MovingFormulaNode)
    (R : ℤ) (r : ℕ) [NeZero r] (P : Finset ℕ) (S : Finset I)
    [∀ p : P, Fact p.val.Prime] [∀ b, NeZero (movingArithmeticModuli r q P S b)]
    [NeZero (∏ b, movingArithmeticModuli r q P S b)]
    (hf : ∀ side, (T side).Frequencies (· ≠ 0))
    (hR : ∀ side, (T side).frequencyProduct ∣ R)
    (hfrequency : R ^ (n + 1) ∣ (r : ℤ))
    (hcover : ∀ side, ∀ o ∈ (T side).occurrences,
      ∀ i ∈ o.current.compensationSlots, value i ∈ P)
    (hc : Pairwise (fun b c => (movingArithmeticModuli r q P S b).Coprime
      (movingArithmeticModuli r q P S c)))
    (input : PublishedProgressionInput) (Q : ℕ)
    (hpage : pageAtModulus (∏ b, movingArithmeticModuli r q P S b) (selectedPageZero input Q) =
      pageAtModulus r (selectedPageZero input Q)) (x y : ℝ) :
    correctedPrimePairAverage input Q (∏ b, movingArithmeticModuli r q P S b)
      (movingSeparatedPairResidueCoefficient q value outside F E g D S T nodes R) x y =
      movingFrequencyPrimeAverage value outside F E T nodes R r input Q x y *
        (∏ p : P, movingInternalPrimeAverage value T p.val) *
        ∏ i : S, movingSpectatorPrimeAverage value (q i.val) (g i.val)
          (fun side => D side i.val) T := by
  rw [movingSeparatedPairResidueCoefficient_prime_page_average q value outside F E g D T nodes
    R r P S hf hR hfrequency hcover hc input Q hpage]
  exact movingArithmeticPrimePageFactor_averages q value outside F E g D T nodes R r P S input Q x y

theorem frozenBulkSpectatorPrime_actual {σ : Type*} {q : ℕ} [Fact q.Prime]
    (base : σ → ℕ) (n m : ℕ) (t : Bool → FrequencyTree ℤ n)
    (small : Bool → TreeLeafTuple (List σ) n) (samples : Bool → MovingSampleSlots σ n)
    (D : Bool → (ZMod q)ˣ) (e : Equiv.Perm (TreeLeafIndex n × Fin m))
    (value : σ → ℕ)
    (hv : ∀ b, movingSlotValues value n (small b) = movingSlotValues base n (small b))
    (hs : ∀ b, (samples b).values value = (samples b).values base)
    (slot : TreeLeafIndex n × Fin m → σ) (g : ZMod q → ℂ)
    (z : TreeLeafIndex n × Fin m → (ZMod q)ˣ)
    (hz : ∀ j, (value (slot j) : ZMod q) = (z j : ZMod q)) :
    movingSpectatorPrimeAverage value q g D
      (fun b => buildMovingSlotData n (t b) (small b)
        (if b then bulkSlotLeaves n m (slot ∘ e.symm) else bulkSlotLeaves n m slot)
        (samples b)) = frozenBulkSpectatorPrime base n m t small samples D e g z := by
  unfold movingSpectatorPrimeAverage frozenBulkSpectatorPrime
  apply congrArg ((Fintype.card ((ZMod q)ˣ × (ZMod q)ˣ) : ℂ)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro a _
  exact frozenBulkSpectatorPair_actual base n m t small samples D e value hv hs slot g a z hz


theorem frozenBulkSpectatorPrime_absolute_mean_le {σ : Type*} {q : ℕ} [Fact q.Prime]
    (hq : 3 ≤ q) (base : σ → ℕ) (n m : ℕ) (hm : 0 < m)
    (t : Bool → FrequencyTree ℤ n)
    (small : Bool → TreeLeafTuple (List σ) n) (samples : Bool → MovingSampleSlots σ n)
    (hfreq : ∀ b, movingGiantFrequencyUnits q n (t b))
    (hsmall : ∀ b, ((treeLeafProduct n (movingSlotValues base n (small b)) : ℕ) : ZMod q) ≠ 0)
    (hsamples : ∀ b, ((samples b).values base).UnitsAt q)
    (D : Bool → (ZMod q)ˣ) (e : Equiv.Perm (TreeLeafIndex n × Fin m))
    (g : ZMod q → ℂ) (hg : g 0 = 0) (henergy : ∑ x : ZMod q, ‖g x‖ ^ 2 ≤ (q : ℝ)) :
    (Fintype.card (TreeLeafIndex n × Fin m → (ZMod q)ˣ) : ℝ)⁻¹ *
      (∑ z : TreeLeafIndex n × Fin m → (ZMod q)ˣ,
        ‖frozenBulkSpectatorPrime base n m t small samples D e g z‖) ≤ (3 : ℝ) ^ (2 ^ n) := by
  have h := uniform_average_norm_average_mul_le
    (A := TreeLeafIndex n × Fin m → (ZMod q)ˣ)
    (B := (ZMod q)ˣ × (ZMod q)ˣ)
    (fun z a => frozenBulkSpectatorPair base n m t small samples D e g a z)
    (fun _ => 1) 1 ((3 : ℝ) ^ (2 ^ n)) (by norm_num) (fun _ => by simp)
    (fun a => frozenBulkSpectatorPair_absolute_mean_le hq base n m hm t small samples
      hfreq hsmall hsamples D e g hg henergy a)
  simpa only [mul_one, one_mul, frozenBulkSpectatorPrime] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/FrozenPrimeArithmeticNorm.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def frozenBulkFrequencyPrime {σ J : Type*}
    (base : σ → ℕ) (slot : J ↪ σ) (outside : List ℕ)
    (F : Bool → {k : ℕ} → MovingSlotData σ k → ℤ → ℂ)
    (E : Bool → {k : ℕ} → MovingSlotData σ k → ℤ → ℤ → ℤ → ℝ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (childBound : ℕ → ℕ)
    (R : ℤ) (r : ℕ) [NeZero r] (input : PublishedProgressionInput)
    (Q : ℕ) (x y : ℝ) (a : J → (ZMod r)ˣ) : ℂ :=
  (if ∀ b, movingNonbulkOutsidePairwise base (bulkIndexPredicate slot) outside (T b) ∧
      (T b).FrequencyBounds childBound then (1 : ℂ) else 0) *
    movingFrequencyCorePrimeAverage (Function.extend slot (fun j => (a j).val.val) base)
      F E T R r input Q x y

section
variable {σ : Type*} (base : σ → ℕ) (tier : σ → ℕ) (S : Finset ℤ) (n m R : ℕ)
  [NeZero (R ^ (n - 1 + 2))] (t : FrequencyTree (S × S) n)
  (hS : ∀ s ∈ S, s ≠ 0) (hR : ∀ b (j : Fin (2 ^ n - 1)),
    (singleTreeNodeFrequencies S n (frequencyPairProjection S n b t) j.val).root.natAbs ∣ R)
  (slot : (TreeLeafIndex n × Fin m) ↪ σ)
  (small : Bool → TreeLeafTuple (List σ) n) (a : Bool → MovingSampleSlots σ n)
  (hslot : ∀ j, n ≤ tier (slot j))
  (hsmall : ∀ b i, i ∈ flattenMovingSlots n (small b) → i ∉ Set.range slot)
  (ha : ∀ b, (a b).Levels tier)
  (hbase : ∀ i ∉ Set.range slot, IsCoprime (base i : ℤ) (R : ℤ))
  (F : Bool → {k : ℕ} → MovingSlotData σ k → ℤ → ℂ)
  (E : Bool → {k : ℕ} → MovingSlotData σ k → ℤ → ℤ → ℤ → ℝ)
  (N : ℕ) (D : ℝ) (hD : 0 ≤ D) (hN : ∀ s ∈ S, s.natAbs ≤ N)
  (hdiv : ∀ q : ℕ, q ≠ 0 → q ≤ N ^ 2 → (q.divisors.card : ℝ) ≤ D)
  (hm : 0 < m)

include hslot hsmall ha hbase hS hR hD hN hdiv hm in

theorem frozenBulkFrequencyPrime_mean_le
    (outside : List ℕ) (childBound : ℕ → ℕ) (input : PublishedProgressionInput)
    (Q : ℕ) (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    let T := fun b => buildMovingSlotData n
      (frequencyTreeMap Subtype.val n (frequencyPairProjection S n b t))
      (small b) (bulkSlotLeaves n m slot) (a b)
    (Fintype.card (TreeLeafIndex n × Fin m → (ZMod (R ^ (n - 1 + 2)))ˣ) : ℝ)⁻¹ *
        (∑ z : TreeLeafIndex n × Fin m → (ZMod (R ^ (n - 1 + 2)))ˣ,
          ‖frozenBulkFrequencyPrime base slot outside F E T childBound R
            (R ^ (n - 1 + 2)) input Q X Y z‖) ≤
      4 * ((‖movingDataWeight (F false) (E false) (T false)‖ *
        ‖movingDataWeight (F true) (E true) (T true)‖) *
      ((frequencySplitList S n t).map (pairFrequencySupportBound D)).prod) := by
  intro T
  apply le_trans _ (frequencyModelBulkPrime_mean_le base tier S n m R t hS hR slot small a
    hslot hsmall ha hbase F E N D hD hN hdiv hm input Q X Y hX hY)
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  apply Finset.sum_le_sum
  intro z _
  unfold frozenBulkFrequencyPrime
  split_ifs
  · rw [one_mul]
  · simpa only [zero_mul, norm_zero] using norm_nonneg
      (movingFrequencyCorePrimeAverage (Function.extend slot (fun j => (z j).val.val) base)
        F E T R (R ^ (n - 1 + 2)) input Q X Y)

end

section
variable {σ I : Type*} [Fintype I] (base : σ → ℕ) (tier : σ → ℕ) (S : Finset ℤ) (n m R : ℕ)
  [NeZero (R ^ (n - 1 + 2))] (t : FrequencyTree (S × S) n)
  (hS : ∀ s ∈ S, s ≠ 0) (hR : ∀ b (j : Fin (2 ^ n - 1)),
    (singleTreeNodeFrequencies S n (frequencyPairProjection S n b t) j.val).root.natAbs ∣ R)
  (slot : (TreeLeafIndex n × Fin m) ↪ σ)
  (small : Bool → TreeLeafTuple (List σ) n) (a : Bool → MovingSampleSlots σ n)
  (hslot : ∀ j, n ≤ tier (slot j))
  (hsmall : ∀ b i, i ∈ flattenMovingSlots n (small b) → i ∉ Set.range slot)
  (ha : ∀ b, (a b).Levels tier)
  (hbase : ∀ i ∉ Set.range slot, IsCoprime (base i : ℤ) (R : ℤ))
  (F : Bool → {k : ℕ} → MovingSlotData σ k → ℤ → ℂ)
  (E : Bool → {k : ℕ} → MovingSlotData σ k → ℤ → ℤ → ℤ → ℝ)
  (N : ℕ) (D : ℝ) (hD : 0 ≤ D) (hN : ∀ s ∈ S, s.natAbs ≤ N)
  (hdiv : ∀ q : ℕ, q ≠ 0 → q ≤ N ^ 2 → (q.divisors.card : ℝ) ≤ D)
  (hm : 0 < m)

include hslot hsmall ha hbase hS hR hD hN hdiv hm in

theorem frozenArithmetic_same_assignment_prime_norm
    (p : I → ℕ) [∀ i, Fact (p i).Prime]
    [NeZero (∏ i, bulkResidueModuli (R ^ (n - 1 + 2)) p i)]
    (hc : Pairwise (fun i j => (bulkResidueModuli (R ^ (n - 1 + 2)) p i).Coprime
      (bulkResidueModuli (R ^ (n - 1 + 2)) p j)))
    (hp : ∀ i, 3 ≤ p i)
    (hfreq : ∀ i b, movingGiantFrequencyUnits (p i) n
      (frequencyTreeMap Subtype.val n (frequencyPairProjection S n b t)))
    (hsmallp : ∀ i b, ((treeLeafProduct n (movingSlotValues base n (small b)) : ℕ) : ZMod (p i)) ≠ 0)
    (hasamples : ∀ i b, ((a b).values base).UnitsAt (p i))
    (g : ∀ i, ZMod (p i) → ℂ) (hg : ∀ i, g i 0 = 0)
    (henergy : ∀ i, ∑ x : ZMod (p i), ‖g i x‖ ^ 2 ≤ (p i : ℝ))
    (twist : ∀ i, Bool → (ZMod (p i))ˣ)
    (outside : List ℕ) (childBound : ℕ → ℕ) (input : PublishedProgressionInput) (Qfreq Qbulk : ℕ)
    (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) (Ybulk : TreeLeafIndex n × Fin m → ℝ) (hYbulk : ∀ j, 0 ≤ Ybulk j) :
    let ts := fun b => frequencyTreeMap Subtype.val n (frequencyPairProjection S n b t)
    let T := fun b => buildMovingSlotData n (ts b) (small b) (bulkSlotLeaves n m slot) (a b)
    let Freq := frozenBulkFrequencyPrime base slot outside F E T childBound R
      (R ^ (n - 1 + 2)) input Qfreq X Y
    let Spec := fun i => frozenBulkSpectatorPrime base n m ts small a (twist i) (Equiv.refl _) (g i)
    (Fintype.card (TreeLeafIndex n × Fin m →
      (ZMod (∏ i, bulkResidueModuli (R ^ (n - 1 + 2)) p i))ˣ) : ℝ)⁻¹ *
      (∑ x : TreeLeafIndex n × Fin m →
          (ZMod (∏ i, bulkResidueModuli (R ^ (n - 1 + 2)) p i))ˣ,
        ‖(Freq (bulkResidueEquiv (R ^ (n - 1 + 2)) p hc x).1 *
          ∏ j, pageGiantWeight input Qbulk (∏ i, bulkResidueModuli (R ^ (n - 1 + 2)) p i)
            (x j).val.val (Ybulk j)) *
          ∏ i, Spec i ((bulkResidueEquiv (R ^ (n - 1 + 2)) p hc x).2 i)‖) ≤
      (2 : ℝ) ^ (2 ^ n * m) *
        ((4 * ((‖movingDataWeight (F false) (E false) (T false)‖ *
          ‖movingDataWeight (F true) (E true) (T true)‖) *
          ((frequencySplitList S n t).map (pairFrequencySupportBound D)).prod)) *
        (3 : ℝ) ^ (2 ^ n * Fintype.card I)) := by
  intro ts T Freq Spec
  let B := 4 * ((‖movingDataWeight (F false) (E false) (T false)‖ *
    ‖movingDataWeight (F true) (E true) (T true)‖) *
    ((frequencySplitList S n t).map (pairFrequencySupportBound D)).prod)
  have hprob : 0 ≤ ((frequencySplitList S n t).map (pairFrequencySupportBound D)).prod := by
    apply List.prod_nonneg
    intro c hc
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hc
    exact pairFrequencySupportBound_nonneg D f
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hFreq : (Fintype.card (TreeLeafIndex n × Fin m → (ZMod (R ^ (n - 1 + 2)))ˣ) : ℝ)⁻¹ *
      ∑ z, ‖Freq z‖ ≤ B :=
    frozenBulkFrequencyPrime_mean_le base tier S n m R t hS hR slot small a hslot hsmall ha
      hbase F E N D hD hN hdiv hm outside childBound input Qfreq X Y hX hY
  have hSpec (i : I) : (Fintype.card (TreeLeafIndex n × Fin m → (ZMod (p i))ˣ) : ℝ)⁻¹ *
      ∑ z, ‖Spec i z‖ ≤ (3 : ℝ) ^ (2 ^ n) :=
    frozenBulkSpectatorPrime_absolute_mean_le (hp i) base n m hm ts small a
      (hfreq i) (hsmallp i) (hasamples i) (twist i) (Equiv.refl _) (g i) (hg i) (henergy i)
  have h := bulk_residue_absolute_mean_le (I := I) (J := TreeLeafIndex n × Fin m)
    (R ^ (n - 1 + 2)) p hc input Qbulk Ybulk hYbulk
    Freq Spec B hB (fun _ => (3 : ℝ) ^ (2 ^ n))
    (by
      simp only [finite_univ_canonical, Fintype.card_eq_nat_card] at hFreq ⊢
      exact hFreq)
    (by
      intro i
      have hi := hSpec i
      simp only [finite_univ_canonical, Fintype.card_eq_nat_card] at hi ⊢
      exact hi)
  simp only [Fintype.card_prod, card_treeLeafIndex, Fintype.card_fin, Finset.prod_const,
    Finset.card_univ, ← pow_mul, B] at h
  simp only [finite_univ_canonical, Fintype.card_eq_nat_card] at h ⊢
  exact h

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingMaskedMultiplierReindex.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem naturalRegularMultiplier_equiv {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (p : J → ℕ) (hp : ∀ j, (p j).Prime) (active : J → Bool)
    (g : ∀ q : ℕ, ZMod q → ℂ) (D XL XR : ℕ) (s : ℤ) :
    let _ : ∀ j, Fact (p j).Prime := fun j => ⟨hp j⟩
    let _ : ∀ i, Fact (p (e i)).Prime := fun i => ⟨hp (e i)⟩
    naturalRegularMultiplier (fun i => p (e i)) (fun i => active (e i)) s
      (fun i => ((D * tupleCofactor (fun j => p (e j)) i : ℕ) : ZMod (p (e i))))
      (fun i => g (p (e i))) XL XR =
    naturalRegularMultiplier p active s
      (fun i => ((D * tupleCofactor p i : ℕ) : ZMod (p i)))
      (fun i => g (p i)) XL XR := by
  dsimp only
  let _ : ∀ j, Fact (p j).Prime := fun j => ⟨hp j⟩
  let _ : ∀ i, Fact (p (e i)).Prime := fun i => ⟨hp (e i)⟩
  rw [naturalRegularMultiplier_eq_transform_norm, naturalRegularMultiplier_eq_transform_norm]
  exact congrArg (fun z : ℂ => ‖z‖ ^ 2)
    (movingRegularTransform_equiv e p (fun j z => if active j then g (p j) z else 1)
      (D * XL * XR) s)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingTemplatePatternMultiplier.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingTemplate_pattern_multiplier {C : Type*} {N : ℕ} (n r m : ℕ)
    (e : Fin (N + 1) ≃ MovingRegularSlot n r m ⊕ C)
    (value : Fin (N + 1) → ℕ) (hprime : ∀ i, (value i).Prime)
    (active : MovingRegularSlot n r m → Bool) (outside : List ℕ)
    (g : ∀ q : ℕ, ZMod q → ℂ) (XL XR : ℕ) (s : ℤ) :
    let L := movingPatternRegularSlots e n m (movingTemplateSmall n r m) (movingTemplateBulk n r m)
    let p := fun i : Fin L.length => value (L.get i)
    let q := fun i => value (e.symm (.inl i))
    let _ : ∀ i, Fact (p i).Prime := fun _ => ⟨hprime _⟩
    let _ : ∀ i, Fact (q i).Prime := fun _ => ⟨hprime _⟩
    naturalRegularMultiplier p (fun i => active (movingPatternTemplateEquiv n r m e i)) s
      (fun i => (movingRegularOther value outside L i : ZMod (p i)))
      (fun i => g (p i)) XL XR =
    naturalRegularMultiplier q active s
      (fun i => ((outside.prod * tupleCofactor q i : ℕ) : ZMod (q i)))
      (fun i => g (q i)) XL XR := by
  intro L p q ip iq
  simp only [movingRegularOther_eq_cofactor, Int.cast_natCast]
  let E := movingPatternTemplateEquiv n r m e
  have hp : p = fun i => q (E i) := by
    funext i
    exact congrArg value (movingPatternTemplateEquiv_label n r m e i)
  let M (v : Fin L.length → ℕ) : ℝ :=
    ∏ i, if active (E i) then
      ‖g (v i) ((s : ZMod (v i)) *
        (((outside.prod * tupleCofactor v i : ℕ) : ZMod (v i)) *
          (XL : ZMod (v i)) * (XR : ZMod (v i)))⁻¹)‖ ^ 2 else 1
  simp only [naturalRegularMultiplier, div_eq_mul_inv]
  change M p = _
  rw [hp]
  have h := naturalRegularMultiplier_equiv E q (fun i => hprime _) active g outside.prod XL XR s
  simpa only [naturalRegularMultiplier, div_eq_mul_inv, M] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingOuterNormBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical ComplexConjugate SchwartzMap

theorem movingOuterKernel_norm_variation {σ : Type*} (value : σ → ℕ) {n : ℕ}
    (T : Bool → MovingSlotData σ n) (nodes : Bool → List MovingFormulaNode)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi V : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (hV : ∀ b, (T b).Frequencies (fun s => |(s : ℝ)| ≤ V))
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (Jleft Jright B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (diagonal : Bool) (L R : ℝ) :
    ‖movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal L R‖ ≤
      giantOuterScalar diagonal * movingOuterVariationBudget ψ V lo hi n B D diagonal := by
  have hs : 0 ≤ giantOuterScalar diagonal := by cases diagonal <;> simp [giantOuterScalar, (Real.exp_pos _).le]
  let W := movingOuterPolynomialFactors value T (movingCoordinateLeft false R) (movingCoordinateRight false R)
    ψ X lo hi hlo hhi φ G Jleft Jright B D hB hD hφ hlip diagonal
  let g := movingRealGateWeight value (T false) (nodes false) X lo hi (movingRealPair false R L) *
    conj (movingRealGateWeight value (T true) (nodes true) X lo hi (movingRealPair false R L))
  have hg : ‖g‖ ≤ 1 := by
    dsimp only [g]
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_mul (movingRealGateWeight_norm value (T false) (nodes false) X lo hi _)
      (movingRealGateWeight_norm value (T true) (nodes true) X lo hi _) (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)
  have he := movingOuterKernel_slice_polynomial value T nodes ψ X lo hi hlo hhi φ G
    Jleft Jright B D hB hD hφ hlip hout diagonal false R L
  simp only [movingRealPair, Bool.false_eq_true, ite_false, topGiantReal, ite_true] at he
  have he' : movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal L R =
      ((giantOuterScalar diagonal : ℂ) * g) * smoothPolynomialWeight W L := he
  rw [he', norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs]
  calc
    _ ≤ (giantOuterScalar diagonal * 1) * smoothPolynomialBudget W :=
      mul_le_mul (mul_le_mul_of_nonneg_left hg hs) (smoothPolynomialWeight_norm W L)
        (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left
        (movingOuterPolynomialFactors_budget value T _ _ ψ X lo hi V hlo hhi hV φ G Jleft Jright B D hB hD hφ hlip diagonal) hs

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternLogPrimeBulk.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

section
variable {B C Cell I : Type*} [Fintype Cell] [Fintype I] {N n m : ℕ}
  (e : Fin (N + 1) ≃ B ⊕ C) (tierB : B → ℕ) (tierC : C → ℕ)
  (t : Bool → FrequencyTree ℤ n) (small : Bool → TreeLeafTuple (List B) n)
  (slot : (TreeLeafIndex n × Fin m) ↪ B) (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
  (pattern : Bool × MovingSampleIndex n → C)
  (hsmall : ∀ b, ∀ i ∈ flattenMovingSlots n (small b), i ∉ Set.range slot)
  (hB : ∀ i, n ≤ tierB i) (htier : ∀ i, tierC (pattern i) = movingSampleTier i.2)
  (base : Fin (N + 1) → ℕ) (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime)
  (hbase : ∀ i ∉ Set.range (movingPatternBulkEmbedding e slot), (base i).Prime)
  (childBound pivotBound : ℕ → ℕ)
  (hfreq : ∀ b, ∀ s ∈ allFrequencyList n (t b), s ≠ 0)
  (F : Bool → {k : ℕ} → MovingSlotData (Fin (N + 1)) k → ℤ → ℂ)
  (E : Bool → {k : ℕ} → MovingSlotData (Fin (N + 1)) k → ℤ → ℤ → ℤ → ℝ)
  (outside : List ℕ) (R : ℤ) (r : ℕ) [NeZero r]
  (hR : ∀ b, (movingPatternFinBulkData e n m t small slot perm pattern b).frequencyProduct ∣ R)
  (hr : R ^ (n + 1) ∣ (r : ℤ))
  (p : I → ℕ) [∀ i, Fact (p i).Prime]
  (hc : Pairwise (fun i j => (bulkResidueModuli r p i).Coprime (bulkResidueModuli r p j)))
  (g : ∀ i, ZMod (p i) → ℂ) (hg : ∀ i, g i 0 = 0)
  (twist : ∀ i, Bool → (ZMod (p i))ˣ)
  (P : PublishedProgressionInput) (Q : ℕ) (y : ℝ)
  (j₀ : TreeLeafIndex n × Fin m) (ψ : 𝓢(ℝ, ℂ)) (X lo hi V : ℝ)
  (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
  (hV : ∀ b, ∀ s ∈ allFrequencyList n (t b), |(s : ℝ)| ≤ V)
  (φ : ℝ → ℝ) (G : ℕ → ℝ) (Bφ Dφ : ℝ) (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ)
  (hφ : ∀ x, |φ x| ≤ Bφ) (hlip : ∀ x y, |φ x - φ y| ≤ Dφ * |x - y|)
  (hφout : ∀ x, 1 ≤ |x| → φ x = 0) (L U : ℝ)
  {tlog : ℕ} (logSlots : Fin tlog → List (Fin (N + 1))) (cb : ℝ)


noncomputable def movingPatternLogPrimeBulkHaar (x : (TreeLeafIndex n × Fin m) → primes) : ℂ :=
  let value := primeBulkValues base (movingPatternBulkEmbedding e slot) x
  let hp := primeBulkValues_prime base (movingPatternBulkEmbedding e slot) x hprimes hbase
  let data := movingPatternFinBulkData e n m t small slot perm pattern
  let nodes := fun b => (data b).formulaNodes value (fun i => (hp i).ne_zero)
    childBound pivotBound
    (movingPatternFinBulkData_frequencies e t small slot perm pattern (· ≠ 0) hfreq b)
    (.prime false) (.prime true)
  ((∏ j, bulkLogCutoffWeight (fun i => (value i : ℝ)) cb (logSlots j) : ℝ) : ℂ) *
    (movingRealKernelPair value data nodes ψ X lo hi hlo hhi φ G L U *
    (movingFrequencyPageAverage value outside F E data nodes R r P Q y *
      ∏ i, movingSpectatorHaarAverage value (p i) (g i) (twist i) data))

include hsmall hR hr hg in

theorem movingPatternLogPrimeBulkHaar_mean
    [NeZero (∏ i, bulkResidueModuli r p i)]
    (u v : (TreeLeafIndex n × Fin m) → Cell → ℝ)
    (c₀ : Cell × (ZMod (∏ i, bulkResidueModuli r p i))ˣ)
    (S deleted : (TreeLeafIndex n × Fin m) → Finset ℕ)
    (hS : ∀ j, S j ⊆ primeCellSupport (∏ i, bulkResidueModuli r p i)
      (fun c : Cell × (ZMod (∏ i, bulkResidueModuli r p i))ˣ => c.2.val.val)
      (fun c => u j c.1) (fun c => v j c.1))
    (hdeleted : ∀ j i, i ∉ Set.range (movingPatternBulkEmbedding e slot) → base i ∈ deleted j)
    (hout : ∀ q ∈ outside, q.Prime)
    (hdeletedOut : ∀ j q, q ∈ outside → q ∈ deleted j) :
    let M := ∏ i, bulkResidueModuli r p i
    let label := fun (x : (TreeLeafIndex n × Fin m) → primes) j => primeCellLabel M
      (fun c : Cell × (ZMod M)ˣ => c.2.val.val) (fun c => u j c.1) (fun c => v j c.1) c₀ (x j)
    let K := movingPatternLogIntegrand e tierB tierC t small slot perm pattern hB htier
      (fun i => (base i : ℝ)) childBound pivotBound j₀ ψ X lo hi V hlo hhi hV
      φ G Bφ Dφ hBφ hDφ hφ hlip hφout L U logSlots cb
    let a := fun z => frozenBulkFrequencyFactor base (movingPatternBulkEmbedding e slot) outside
      F E (movingPatternFinBulkData e n m t small slot perm pattern) childBound R r P Q y
        (bulkResidueEquiv r p hc z).1 *
      ∏ i, frozenBulkSpectatorHaar base n m t (fun b => movingPatternFiniteSmall e n (small b))
        (movingPatternFiniteSamples e n pattern) (twist i) perm (g i) ((bulkResidueEquiv r p hc z).2 i)
    (∑ x : (TreeLeafIndex n × Fin m) → primes,
      ((∏ j, primeSubsetPrior primes (S j \ deleted j) (x j) : ℝ) : ℂ) *
        movingPatternLogPrimeBulkHaar e t small slot perm pattern base primes hprimes hbase
          childBound pivotBound hfreq F E outside R r p g twist P Q y ψ X lo hi hlo hhi φ G L U logSlots cb x) =
    ∑ x : (TreeLeafIndex n × Fin m) → primes,
      ((∏ j, primeSubsetPrior primes (S j \ deleted j) (x j) : ℝ) : ℂ) *
        (if Function.Injective x then a (fun j => (label x j).2) *
          K (fun j => Real.log (x j : ℕ)) else 0) := by
  intro M label K a
  apply Finset.sum_congr rfl
  intro x _
  by_cases hw : (∏ j, primeSubsetPrior primes (S j \ deleted j) (x j)) = 0
  · simp only [hw, Complex.ofReal_zero, zero_mul]
  · have hx (j) : (x j : ℕ) ∈ S j \ deleted j :=
      primeSubsetPrior_support primes _ _ (Finset.prod_ne_zero_iff.mp hw j (Finset.mem_univ j))
    have hxcell (j) : (x j : ℕ) ∈ primeCellSupport M
        (fun c : Cell × (ZMod M)ˣ => c.2.val.val) (fun c => u j c.1) (fun c => v j c.1) \ deleted j :=
      Finset.mem_sdiff.mpr ⟨hS j (Finset.mem_sdiff.mp (hx j)).1, (Finset.mem_sdiff.mp (hx j)).2⟩
    let value := primeBulkValues base (movingPatternBulkEmbedding e slot) x
    have hp := primeBulkValues_prime base (movingPatternBulkEmbedding e slot) x hprimes hbase
    have hv (i) (hi : i ∉ Set.range (movingPatternBulkEmbedding e slot)) : value i = base i :=
      primeBulkValues_off base (movingPatternBulkEmbedding e slot) x i hi
    have hz (j) : (value (movingPatternBulkEmbedding e slot j) : ZMod M) =
        ((label x j).2 : ZMod M) :=
      primeBulkValues_cell_label base (movingPatternBulkEmbedding e slot) x M u v c₀ deleted hxcell j
    have hid := movingPattern_bulk_supported_identity e tierB tierC t small slot perm pattern
      hsmall hB htier base value hv hp childBound pivotBound hfreq F E outside
      (primeBulkValues_cross_of_deleted base (movingPatternBulkEmbedding e slot) x S deleted hx hdeleted)
      (primeBulkValues_outside_coprime base (movingPatternBulkEmbedding e slot) x S deleted
        hprimes hx outside hout hdeletedOut)
      R r hR hr p hc g hg twist (fun j => (label x j).2) hz P Q y
      j₀ ψ X lo hi V hlo hhi hV φ G Bφ Dφ hBφ hDφ hφ hlip hφout L U
    dsimp only at hid
    have hinj : Function.Injective (value ∘ movingPatternBulkEmbedding e slot) ↔
        Function.Injective x := primeBulkValues_injective_iff base (movingPatternBulkEmbedding e slot) x
    simp only [hinj] at hid
    apply congrArg (fun z : ℂ => ((∏ j, primeSubsetPrior primes (S j \ deleted j) (x j) : ℝ) : ℂ) * z)
    have hK : K (fun j => Real.log (x j : ℕ)) =
        ((∏ j, bulkLogCutoffWeight (fun i => (value i : ℝ)) cb (logSlots j) : ℝ) : ℂ) *
          movingPatternBulkIntegrand e tierB tierC t small slot perm pattern hB htier
            (fun i => (base i : ℝ)) childBound pivotBound j₀ ψ X lo hi V hlo hhi hV
            φ G Bφ Dφ hBφ hDφ hφ hlip hφout L U (fun j => Real.log (x j : ℕ)) := by
      have hnat := movingPatternLogIntegrand_nat e tierB tierC t small slot perm pattern hB htier
        childBound pivotBound j₀ ψ X lo hi V hlo hhi hV φ G Bφ Dφ hBφ hDφ hφ hlip hφout L U
        logSlots cb base value hv (fun i => (hp i).ne_zero) hfreq
      have hbaseNat := movingPatternBulkIntegrand_nat e tierB tierC t small slot perm pattern hB htier
        childBound pivotBound j₀ ψ X lo hi V hlo hhi hV φ G Bφ Dφ hBφ hDφ hφ hlip hφout L U
        base value hv (fun i => (hp i).ne_zero) hfreq
      simp only [value, primeBulkValues_at] at hnat hbaseNat
      simpa only [K, hbaseNat] using hnat
    unfold movingPatternLogPrimeBulkHaar
    dsimp only
    rw [hid, hK]
    split_ifs <;> simp only [primeBulkValues_at, a, value, mul_zero]
    ring

end
end Ostmann

end OAI

end
