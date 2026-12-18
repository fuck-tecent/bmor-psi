import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOuterResidueComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RangedComplexityBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotRatioPair
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotTwoCoordinates
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ScaledWordLeaves
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotTopSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialGapRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteMatchedWindow
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRegularTemplate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicInitialAmplitude

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/BadPrimeLogCells.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem finiteCellMass_sum_le (P I : Finset ℕ) (label : ℕ → ℕ) (μ : ℕ → ℝ)
    (hμ : ∀ p ∈ P, 0 ≤ μ p) :
    (∑ h ∈ I, finiteCellMass P label μ h) ≤ ∑ p ∈ P, μ p := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (show I ⊆ I ∪ P.image label from Finset.subset_union_left)
    (fun h _ _ => finiteCellMass_nonneg P label μ hμ h)
  exact h.trans_eq (finiteCellMass_sum P (I ∪ P.image label) label μ
    (fun p hp => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)))

noncomputable def badPrimeLogCells (I badPrimes : Finset ℕ) : Finset ℕ :=
  I.filter (fun h => 1 ≤ h ∧ 1 / (8 * ((h : ℝ) + 1)) ≤
    finiteCellMass badPrimes primeLogIndex (fun p => (p : ℝ)⁻¹) h)

theorem badPrimeLogCells_card (I badPrimes : Finset ℕ)
    (hprime : ∀ p ∈ badPrimes, p.Prime) :
    (badPrimeLogCells I badPrimes).card / (16 : ℝ) ≤
      ∑ p ∈ badPrimes, Real.log (p : ℝ) / p := by
  have hcell (h : ℕ) (hh : h ∈ badPrimeLogCells I badPrimes) :
      (1 / 16 : ℝ) ≤ finiteCellMass badPrimes primeLogIndex
        (fun p => Real.log (p : ℝ) / p) h := by
    obtain ⟨_, hh1, hmass⟩ := Finset.mem_filter.mp hh
    have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh1
    have hmul := mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg h (α := ℝ))
    have hlog : (h : ℝ) * finiteCellMass badPrimes primeLogIndex
        (fun p => (p : ℝ)⁻¹) h ≤
        finiteCellMass badPrimes primeLogIndex (fun p => Real.log (p : ℝ) / p) h := by
      unfold finiteCellMass
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpB, hph⟩ := Finset.mem_filter.mp hp
      have hbound := (primeLogIndex_bounds p (hprime p hpB)).1
      rw [hph] at hbound
      simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_right hbound.le
        (inv_nonneg.mpr (Nat.cast_nonneg p))
    have hn : (1 / 16 : ℝ) ≤ (h : ℝ) * (1 / (8 * ((h : ℝ) + 1))) := by
      rw [mul_one_div]
      apply (le_div_iff₀ (by positivity : 0 < 8 * ((h : ℝ) + 1))).mpr
      linarith
    exact hn.trans (hmul.trans hlog)
  have hs := Finset.sum_le_sum hcell
  simp only [Finset.sum_const, nsmul_eq_mul] at hs
  have hsum := finiteCellMass_sum_le badPrimes (badPrimeLogCells I badPrimes)
    primeLogIndex (fun p => Real.log (p : ℝ) / p) (fun p hp => by
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast (hprime p hp).one_le))
        (Nat.cast_nonneg p))
  calc
    _ = (badPrimeLogCells I badPrimes).card * (1 / 16 : ℝ) := by ring
    _ ≤ _ := hs.trans hsum

theorem badPrimeLogCells_card_budget (I badPrimes : Finset ℕ) (C L : ℝ)
    (hprime : ∀ p ∈ badPrimes, p.Prime)
    (hbudget : (∑ p ∈ badPrimes, Real.log (p : ℝ) / p) ≤ C * L) :
    ((badPrimeLogCells I badPrimes).card : ℝ) ≤ 16 * C * L := by
  have h := (badPrimeLogCells_card I badPrimes hprime).trans hbudget
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/GoodPrimeLogCells.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem prime_log_cell_good_mass (I badPrimes : Finset ℕ) (h : ℕ)
    (hhI : h ∈ I) (hh1 : 1 ≤ h) (hgood : h ∉ badPrimeLogCells I badPrimes)
    (hfull : 1 / (2 * ((h : ℝ) + 1)) ≤
      ∑ p ∈ primeLogCellSet 1 0 h ((h : ℝ) + 1), (p : ℝ)⁻¹) :
    1 / (4 * ((h : ℝ) + 1)) ≤
      ∑ p ∈ primeLogCellSet 1 0 h ((h : ℝ) + 1) \ badPrimes, (p : ℝ)⁻¹ := by
  let Q := primeLogCellSet 1 0 h ((h : ℝ) + 1)
  have hsmall : finiteCellMass badPrimes primeLogIndex (fun p => (p : ℝ)⁻¹) h <
      1 / (8 * ((h : ℝ) + 1)) := by
    by_contra! hn
    exact hgood (Finset.mem_filter.mpr ⟨hhI, hh1, hn⟩)
  have hsub : Q.filter (fun p => p ∈ badPrimes) ⊆
      badPrimes.filter (fun p => primeLogIndex p = h) := by
    intro p hp
    obtain ⟨hpQ, hpB⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpP, _, hpL⟩ := mem_primeLogCellSet_iff.mp hpQ
    exact Finset.mem_filter.mpr ⟨hpB, (primeLogIndex_eq_iff p h hpP).mpr hpL⟩
  have hbad : (∑ p ∈ Q.filter (fun p => p ∈ badPrimes), (p : ℝ)⁻¹) <
      1 / (8 * ((h : ℝ) + 1)) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)).trans_lt hsmall
  have hsplit : (∑ p ∈ Q, (p : ℝ)⁻¹) =
      (∑ p ∈ Q \ badPrimes, (p : ℝ)⁻¹) +
        ∑ p ∈ Q.filter (fun p => p ∈ badPrimes), (p : ℝ)⁻¹ := by
    simp only [Finset.sdiff_eq_filter, Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p ∈ badPrimes <;> simp [hp]
  have hidentity : 1 / (2 * ((h : ℝ) + 1)) =
      2 * (1 / (4 * ((h : ℝ) + 1))) ∧
      1 / (8 * ((h : ℝ) + 1)) = (1 / (4 * ((h : ℝ) + 1))) / 2 := by
    constructor <;> field_simp <;> ring
  have hpos : 0 ≤ 1 / (4 * ((h : ℝ) + 1)) := by positivity
  change 1 / (4 * ((h : ℝ) + 1)) ≤ ∑ p ∈ Q \ badPrimes, (p : ℝ)⁻¹
  change 1 / (2 * ((h : ℝ) + 1)) ≤ ∑ p ∈ Q, (p : ℝ)⁻¹ at hfull
  rw [hidentity.1] at hfull
  rw [hidentity.2] at hbad
  linarith

theorem PublishedProgressionInput.good_prime_log_cell_mass (P : PublishedProgressionInput) :
    ∃ H : ℝ, ∀ (h : ℕ), H ≤ h → ∀ I badPrimes : Finset ℕ,
      h ∈ I → h ∉ badPrimeLogCells I badPrimes →
      1 / (4 * ((h : ℝ) + 1)) ≤
        ∑ p ∈ primeLogCellSet 1 0 h ((h : ℝ) + 1) \ badPrimes, (p : ℝ)⁻¹ := by
  obtain ⟨H, hH⟩ := eventually_atTop.mp P.ordinary_interval_lower
  refine ⟨max H 1, ?_⟩
  intro h hh I badPrimes hhI hgood
  have hh1 : 1 ≤ h := by exact_mod_cast (le_max_right H 1).trans hh
  apply prime_log_cell_good_mass I badPrimes h hhI hh1 hgood
  rw [sum_primeLogCellSet_reciprocal]
  exact hH h ((le_max_left H 1).trans hh)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedCellMassRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem eventual_cell_harmonic_floor :
    ∀ᶠ L : ℝ in atTop, ∀ h : ℕ, (h : ℝ) ≤ Real.exp (L / 2) →
      Real.exp (-L) ≤ 1 / (4 * ((h : ℝ) + 1)) := by
  filter_upwards [eventually_ge_atTop (max 0 (2 * Real.log 8))] with L hL h hh
  have hL0 : 0 ≤ L := (le_max_left _ _).trans hL
  have he1 : 1 ≤ Real.exp (L / 2) := Real.one_le_exp (by positivity)
  have he8 : 8 ≤ Real.exp (L / 2) := by
    have hh := Real.exp_le_exp.mpr (show Real.log 8 ≤ L / 2 by
      have := (le_max_right (0 : ℝ) (2 * Real.log 8)).trans hL
      linarith)
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 8)] at hh
  have hden : 4 * ((h : ℝ) + 1) ≤ Real.exp L := by
    have he : Real.exp (L / 2) * Real.exp (L / 2) = Real.exp L := by
      rw [← Real.exp_add]; congr 1; ring
    have hm := mul_le_mul_of_nonneg_right he8 (Real.exp_nonneg (L / 2))
    nlinarith only [hh, he1, hm, he]
  have hi := one_div_le_one_div_of_le
    (by positivity : (0 : ℝ) < 4 * ((h : ℝ) + 1)) hden
  simpa only [one_div, ← Real.exp_neg] using hi

theorem selected_cell_after_finite_deletion :
    ∀ᶠ L : ℝ in atTop, ∀ (h : ℕ) (Q D : Finset ℕ),
      Real.exp ((39 / 10000 : ℝ) * L) ≤ h → (h : ℝ) ≤ Real.exp (L / 2) →
      Q ⊆ primeLogCellSet 1 0 h ((h : ℝ) + 1) →
      1 / (4 * ((h : ℝ) + 1)) ≤ ∑ p ∈ Q, (p : ℝ)⁻¹ →
      (D.card : ℝ) ≤ Real.exp L →
      Real.exp (-(2 * L)) ≤ ∑ p ∈ Q \ D, (p : ℝ)⁻¹ ∧
      0 < (∑ p ∈ Q \ D, (p : ℝ)⁻¹) ∧
      (∑ p ∈ Q \ D, (p : ℝ)⁻¹)⁻¹ ≤ Real.exp (2 * L) := by
  filter_upwards [eventual_cell_harmonic_floor,
    retained_prime_normalizer_rate 1 (by norm_num)] with L hfloor hnormal
  intro h Q D hhlo hhhi hQ hmass hD
  have hn := hnormal Q D h (by simpa using (hfloor h hhhi).trans hmass)
    (by simpa only [one_mul] using hD) hhlo (fun p hp => by
      obtain ⟨hpprime, _, hlog, _⟩ := mem_primeLogCellSet_iff.mp (hQ hp)
      exact ((Real.lt_log_iff_exp_lt (by exact_mod_cast hpprime.pos)).mp hlog).le)
  have hinv : (∑ p ∈ Q \ D, (p : ℝ)⁻¹)⁻¹ ≤ Real.exp (2 * L) := by
    simpa only [show (1 + 1 : ℝ) = 2 by norm_num] using hn.2
  have hlo := inv_anti₀ (inv_pos.mpr hn.1) hinv
  refine ⟨?_, hn.1, hinv⟩
  simpa only [inv_inv, ← Real.exp_neg] using hlo

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledSampleQuotient.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical ComplexConjugate

noncomputable def scheduledSurvivorGraph {I : Type*} (role : I → CopyScheduleRole)
    (pivot : ℕ → I) (n : ℕ) (i j : CopyScheduleAtoms role n) : ℤ :=
  copyScheduleGraph initialCompleteGraph pivot n i.val j.val

noncomputable def scheduledSurvivorUnary {I : Type*}
    (role : I → CopyScheduleRole) (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : I → ℕ → ℂ) (pivot : ℕ → I) (n : ℕ) (t : FrequencyTree ℤ n)
    (i : CopyScheduleAtoms role n) (p : ℕ) : ℂ :=
  copyScheduleUnary χ initialCompleteGraph pivot (initialRegularUnary χ κ) n t i.val p

theorem scheduledSamplePhase_invariant_pair {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : I → ℕ → ℂ) (pivot : ℕ → I) (n : ℕ) (t t' : FrequencyTree ℤ n)
    (hroot : frequencyRoot n t = frequencyRoot n t')
    (e : Equiv.Perm (CopyScheduleAtoms role n))
    (hχ : ∀ i, χ (copyScheduleOrigin n (e i).val) = χ (copyScheduleOrigin n i.val))
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (q : CopyScheduleAtoms role n → P)
    (hq : Pairwise (fun i j => (q i : ℕ).Coprime (q j : ℕ)))
    (center : ∀ p : ℕ, ZMod p) :
    scheduledSamplePhase role χ κ pivot n t P hP q center *
      conj (scheduledSamplePhase role χ κ pivot n t' P hP (fun i => q (e i)) center) =
      finiteEdgeWeight
        (dirichletGraphEdge (fun i => χ (copyScheduleOrigin n i.val))
          (graphDifference (scheduledSurvivorGraph role pivot n)
            (transportGraph e (scheduledSurvivorGraph role pivot n))))
        (fun i p => scheduledSurvivorUnary role χ κ pivot n t i p *
          conj (scheduledSurvivorUnary role χ κ pivot n t' (e.symm i) p))
        (fun i => (q i : ℕ)) := by
  unfold scheduledSamplePhase scheduledPrimePhase
  dsimp only
  rw [← hroot]
  exact directedPrimePhase_invariant_pair (fun i => (q i : ℕ))
    (fun i => (hP _ (q i).property).ne_zero) e
    (fun i => χ (copyScheduleOrigin n i.val)) hχ center
    (scheduledSurvivorUnary role χ κ pivot n t)
    (scheduledSurvivorUnary role χ κ pivot n t')
    (scheduledSurvivorGraph role pivot n) (scheduledSurvivorGraph role pivot n)
    (frequencyRoot n t) hq
    (fun i => copyScheduleGraph_diagonal initialCompleteGraph pivot initialCompleteGraph_self n i.val)
    (fun i => copyScheduleGraph_diagonal initialCompleteGraph pivot initialCompleteGraph_self n i.val)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledFullMatchingGraph.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

noncomputable def scheduledHMatching {I : Type*} (role : I → CopyScheduleRole) (n : ℕ)
    (e : Equiv.Perm (CopyScheduleH role n)) : Equiv.Perm (CopyScheduleAtoms role n) :=
  ((scheduleHSurvivorEquiv role n).permCongr e).subtypeCongr (Equiv.refl _)

noncomputable def scheduledRetainedEmbedding {I : Type*} (role : I → CopyScheduleRole) (n : ℕ) :
    (CopyScheduleH role n ⊕ CopyScheduleY role n) ↪ CopyScheduleAtoms role n :=
  ⟨fun z => scheduledPartitionEquiv role n (.inr z), by
    intro x y h
    exact Sum.inr.inj ((scheduledPartitionEquiv role n).injective h)⟩

theorem scheduledHMatching_active {I : Type*} (role : I → CopyScheduleRole) (n : ℕ)
    (e : Equiv.Perm (CopyScheduleH role n)) (h : CopyScheduleH role n) :
    scheduledHMatching role n e ⟨h.val, h.property.1⟩ = ⟨(e h).val, (e h).property.1⟩ := by
  exact Equiv.Perm.subtypeCongr.left_apply_subtype
    ((scheduleHSurvivorEquiv role n).permCongr e) (Equiv.refl _)
    (scheduleHSurvivorEquiv role n h)

theorem scheduledHMatching_inactive {I : Type*} (role : I → CopyScheduleRole) (n : ℕ)
    (e : Equiv.Perm (CopyScheduleH role n)) (q : CopyScheduleAtoms role n)
    (hq : (copyScheduleRole role n q.val).copiedAt n ≠ true) :
    scheduledHMatching role n e q = q := by
  unfold scheduledHMatching
  simp only [Equiv.Perm.subtypeCongr.apply, dite_eq_right hq, Equiv.refl_apply]

theorem scheduledHMatching_retained {I : Type*} (role : I → CopyScheduleRole) (n : ℕ)
    (e : Equiv.Perm (CopyScheduleH role n)) (z : CopyScheduleH role n ⊕ CopyScheduleY role n) :
    scheduledHMatching role n e (scheduledRetainedEmbedding role n z) =
      scheduledRetainedEmbedding role n (Equiv.sumCongr e (Equiv.refl _) z) := by
  cases z with
  | inl h => exact scheduledHMatching_active role n e h
  | inr y =>
    apply scheduledHMatching_inactive
    change (copyScheduleRole role n y.val).copiedAt n ≠ true
    rw [y.property.2.1]
    decide

theorem scheduledHMatching_symm_retained {I : Type*} (role : I → CopyScheduleRole) (n : ℕ)
    (e : Equiv.Perm (CopyScheduleH role n)) (z : CopyScheduleH role n ⊕ CopyScheduleY role n) :
    (scheduledHMatching role n e).symm (scheduledRetainedEmbedding role n z) =
      scheduledRetainedEmbedding role n ((Equiv.sumCongr e (Equiv.refl _)).symm z) := by
  apply (scheduledHMatching role n e).injective
  rw [Equiv.apply_symm_apply, scheduledHMatching_retained, Equiv.apply_symm_apply]

theorem scheduledHMatching_graph {I : Type*} (role : I → CopyScheduleRole)
    (pivot : ℕ → I) (n : ℕ) (e : Equiv.Perm (CopyScheduleH role n))
    (z w : CopyScheduleH role n ⊕ CopyScheduleY role n) :
    graphDifference (scheduledSurvivorGraph role pivot n)
      (transportGraph (scheduledHMatching role n e) (scheduledSurvivorGraph role pivot n))
      (scheduledRetainedEmbedding role n z) (scheduledRetainedEmbedding role n w) =
        scheduledMatchedGraph role pivot n e z w := by
  have hb (u v : CopyScheduleH role n ⊕ CopyScheduleY role n) :
      scheduledSurvivorGraph role pivot n (scheduledRetainedEmbedding role n u)
        (scheduledRetainedEmbedding role n v) =
      retainedInternalGraph (scheduledRetainedGraph role initialCompleteGraph pivot n) u v := by
    cases u <;> cases v <;> rfl
  change scheduledSurvivorGraph role pivot n (scheduledRetainedEmbedding role n z)
      (scheduledRetainedEmbedding role n w) -
    scheduledSurvivorGraph role pivot n
      ((scheduledHMatching role n e).symm (scheduledRetainedEmbedding role n z))
      ((scheduledHMatching role n e).symm (scheduledRetainedEmbedding role n w)) = _
  rw [scheduledHMatching_symm_retained, scheduledHMatching_symm_retained, hb, hb]
  rfl

theorem scheduledHMatching_symm {I : Type*} (role : I → CopyScheduleRole) (n : ℕ)
    (e : Equiv.Perm (CopyScheduleH role n)) :
    (scheduledHMatching role n e).symm = scheduledHMatching role n e.symm := rfl

theorem scheduledHMatching_trans {I : Type*} (role : I → CopyScheduleRole) (n : ℕ)
    (e f : Equiv.Perm (CopyScheduleH role n)) :
    (scheduledHMatching role n e).trans (scheduledHMatching role n f) =
      scheduledHMatching role n (e.trans f) := by
  unfold scheduledHMatching
  rw [Equiv.Perm.subtypeCongr.trans, Equiv.permCongr_trans]
  rfl

theorem paritySlotPerm_inv {n m : ℕ} (e : FinalParityReassignments n m) :
    paritySlotPerm (e⁻¹) = (paritySlotPerm e).symm := by
  apply Equiv.ext
  rintro ⟨path, i⟩
  cases path <;> rfl

theorem scheduledFinalPerm_inv {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word})
    (e : FinalParityReassignments n m) :
    scheduledFinalPerm role n m word (e⁻¹) = (scheduledFinalPerm role n m word e).symm := by
  unfold scheduledFinalPerm
  rw [paritySlotPerm_inv]
  rfl

theorem scheduledFullFinalPerm_matching {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word})
    (e f : FinalParityReassignments n m) :
    (scheduledFullFinalPerm role n m word f).trans (scheduledFullFinalPerm role n m word e).symm =
      scheduledHMatching role (n + 1) (scheduledPairMatching role n m word (e⁻¹) (f⁻¹)) := by
  change (scheduledHMatching role (n + 1) (scheduledFinalPerm role n m word f)).trans
    (scheduledHMatching role (n + 1) (scheduledFinalPerm role n m word e)).symm = _
  rw [scheduledHMatching_symm, scheduledHMatching_trans]
  unfold scheduledPairMatching
  rw [scheduledFinalPerm_inv, scheduledFinalPerm_inv, Equiv.symm_symm]

theorem scheduled_full_matching_one_sided {I : Type*} (role : I → CopyScheduleRole)
    (pivot : ℕ → I) (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word})
    (anchor : Fin (n + 1) → I) (ha : ∀ j, role (anchor j) = .anchor j)
    (hp : ∀ k < n + 1, role (pivot k) = .pivot k)
    (e f : FinalParityReassignments n m) (hef : e ≠ f) :
    ∃ a b : CopyScheduleAtoms role (n + 1), a ≠ b ∧
      (let G := graphDifference (scheduledSurvivorGraph role pivot (n + 1))
        (transportGraph (scheduledHMatching role (n + 1) (scheduledPairMatching role n m word e f))
          (scheduledSurvivorGraph role pivot (n + 1)))
       (G a b = 2 ∨ G a b = -2) ∧ G b a = 0) := by
  obtain ⟨h, j, sign, hfwd, hrev⟩ :=
    scheduled_final_pair_interaction role pivot n m word anchor ha hp e f hef
  let a := scheduledPastAnchor role n (anchor j) j (ha j) sign
  refine ⟨scheduledRetainedEmbedding role (n + 1) (.inr a),
    scheduledRetainedEmbedding role (n + 1) (.inl h), ?_, ?_⟩
  · exact (scheduledRetainedEmbedding role (n + 1)).injective.ne (by simp)
  · dsimp only
    rw [scheduledHMatching_graph, scheduledHMatching_graph]
    exact ⟨hfwd, hrev⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledFinalPairReindex.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical ComplexConjugate

noncomputable def scheduledFinalRelativePerm {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word})
    (e f : FinalParityReassignments n m) : Equiv.Perm (CopyScheduleAtoms role (n + 1)) :=
  (scheduledFullFinalPerm role n m word f).trans (scheduledFullFinalPerm role n m word e).symm

theorem scheduledFinalRelativePerm_matching {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word}) (e f : FinalParityReassignments n m) :
    scheduledFinalRelativePerm role n m word e f =
      scheduledHMatching role (n + 1) (scheduledPairMatching role n m word (e⁻¹) (f⁻¹)) :=
  scheduledFullFinalPerm_matching role n m word e f

theorem scheduledFinalRelativePerm_origin {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word}) (e f : FinalParityReassignments n m)
    (i : CopyScheduleAtoms role (n + 1)) :
    copyScheduleOrigin (n + 1) (scheduledFinalRelativePerm role n m word e f i).val =
      copyScheduleOrigin (n + 1) i.val := by
  have hi := scheduledFullFinalPerm_origin role n m word e
    ((scheduledFullFinalPerm role n m word e).symm (scheduledFullFinalPerm role n m word f i))
  rw [Equiv.apply_symm_apply] at hi
  exact hi.symm.trans (scheduledFullFinalPerm_origin role n m word f i)

theorem scheduled_final_relative_interaction {I : Type*} (role : I → CopyScheduleRole)
    (pivot : ℕ → I) (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word})
    (anchor : Fin (n + 1) → I) (ha : ∀ j, role (anchor j) = .anchor j)
    (hp : ∀ k < n + 1, role (pivot k) = .pivot k)
    (e f : FinalParityReassignments n m) (hef : e ≠ f) :
    ∃ (h : CopyScheduleH role (n + 1)) (j : Fin (n + 1)) (sign : Bool),
      let a := scheduledRetainedEmbedding role (n + 1)
        (.inr (scheduledPastAnchor role n (anchor j) j (ha j) sign))
      let b := scheduledRetainedEmbedding role (n + 1) (.inl h)
      let G := graphDifference (scheduledSurvivorGraph role pivot (n + 1))
        (transportGraph (scheduledFinalRelativePerm role n m word e f)
          (scheduledSurvivorGraph role pivot (n + 1)))
      a ≠ b ∧ (G a b = 2 ∨ G a b = -2) ∧ G b a = 0 := by
  have hinv : e⁻¹ ≠ f⁻¹ := fun h => hef (inv_injective h)
  obtain ⟨h, j, sign, hfwd, hrev⟩ :=
    scheduled_final_pair_interaction role pivot n m word anchor ha hp (e⁻¹) (f⁻¹) hinv
  refine ⟨h, j, sign, ?_, ?_, ?_⟩
  · exact (scheduledRetainedEmbedding role (n + 1)).injective.ne (by simp)
  · rw [scheduledFinalRelativePerm_matching, scheduledHMatching_graph]
    exact hfwd
  · rw [scheduledFinalRelativePerm_matching, scheduledHMatching_graph]
    exact hrev

theorem scheduled_final_relative_nonprincipal {I : Type*} (role : I → CopyScheduleRole)
    (pivot : ℕ → I) (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word})
    (anchor : Fin (n + 1) → I) (ha : ∀ j, role (anchor j) = .anchor j)
    (hp : ∀ k < n + 1, role (pivot k) = .pivot k)
    (χ : CopyScheduleAtoms role (n + 1) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (Q : CopyScheduleAtoms role (n + 1) → Finset ℕ)
    (hsquare : ∀ j sign q, q ∈ Q (scheduledRetainedEmbedding role (n + 1)
      (.inr (scheduledPastAnchor role n (anchor j) j (ha j) sign))) →
      χ (scheduledRetainedEmbedding role (n + 1)
        (.inr (scheduledPastAnchor role n (anchor j) j (ha j) sign))) q ^ 2 ≠ 1)
    (e f : FinalParityReassignments n m) (hef : e ≠ f) :
    ∃ a b : CopyScheduleAtoms role (n + 1), a ≠ b ∧
      (∀ q ∈ Q a, χ a q ^ graphDifference (scheduledSurvivorGraph role pivot (n + 1))
        (transportGraph (scheduledFinalRelativePerm role n m word e f)
          (scheduledSurvivorGraph role pivot (n + 1))) a b ≠ 1) ∧
      graphDifference (scheduledSurvivorGraph role pivot (n + 1))
        (transportGraph (scheduledFinalRelativePerm role n m word e f)
          (scheduledSurvivorGraph role pivot (n + 1))) b a = 0 := by
  obtain ⟨h, j, sign, hab, hfwd, hrev⟩ :=
    scheduled_final_relative_interaction role pivot n m word anchor ha hp e f hef
  exact ⟨_, _, hab, (fun q hq => signed_square_nonprincipal _
    (hsquare j sign q hq) _ hfwd), hrev⟩

theorem scheduled_final_pair_reindex {I A : Type*} [Fintype I] [Fintype A]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (word : Fin m ≃ {i : I // role i = .word}) (e f : FinalParityReassignments n m)
    (μ : I → A → ℝ) (F G : (CopyScheduleAtoms role (n + 1) → A) → ℂ) :
    (∑ q, (scheduledPrimePrior role (n + 1) μ q : ℂ) *
      (F (scheduledFullSamplePerm role n m word e q) *
        conj (G (scheduledFullSamplePerm role n m word f q)))) =
    ∑ q, (scheduledPrimePrior role (n + 1) μ q : ℂ) *
      (F q * conj (G (fun i => q (scheduledFinalRelativePerm role n m word e f i)))) := by
  have h := scheduledFullSamplePerm_mean role n m word e μ
    (fun q => F q * conj (G (fun i => q (scheduledFinalRelativePerm role n m word e f i))))
  apply Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  congr 1
  apply congrArg conj
  apply congrArg G
  funext i
  change q (scheduledFullFinalPerm role n m word f i) =
    q (scheduledFullFinalPerm role n m word e
      ((scheduledFullFinalPerm role n m word e).symm (scheduledFullFinalPerm role n m word f i)))
  rw [Equiv.apply_symm_apply]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledFinalPrimeRanges.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical

@[simp] theorem copyScheduleOrigin_outside {I : Type*} (n : ℕ) (i : I) :
    copyScheduleOrigin n (copyScheduleOutside n i) = i := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

@[simp] theorem copyScheduleOrigin_anchor {I : Type*} (n j : ℕ) (b : Bool) (i : I) :
    copyScheduleOrigin n (copyScheduleAnchor n j b i) = i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hj : j = n
    · subst j
      rw [copyScheduleAnchor_new]
      exact copyScheduleOrigin_outside n i
    · rw [copyScheduleAnchor_old n j b i hj]
      exact ih

theorem scheduled_final_pair_interaction_word {I : Type*} (role : I → CopyScheduleRole)
    (pivot : ℕ → I) (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word})
    (anchor : Fin (n + 1) → I) (ha : ∀ j, role (anchor j) = .anchor j)
    (hp : ∀ k < n + 1, role (pivot k) = .pivot k)
    (e f : FinalParityReassignments n m) (hef : e ≠ f) :
    ∃ (h : CopyScheduleH role (n + 1)) (j : Fin (n + 1)) (b : Bool),
      let a := scheduledPastAnchor role n (anchor j) j (ha j) b
      let G := scheduledMatchedGraph role pivot (n + 1) (scheduledPairMatching role n m word e f)
      role (copyScheduleOrigin (n + 1) h.val) = .word ∧
      (G (.inr a) (.inl h) = 2 ∨ G (.inr a) (.inl h) = -2) ∧
        G (.inl h) (.inr a) = 0 := by
  obtain ⟨x, hx⟩ := distinct_reassignments_change_code (fun _ => 1)
    (fun _ => Or.inl rfl) e f hef
  let h := scheduledWordH role (n + 1) (parityPathValue (paritySlotPerm e x).1)
    (word (paritySlotPerm e x).2)
  have he : scheduledFinalPerm role n m word e
      (scheduledWordH role (n + 1) (parityPathValue x.1) (word x.2)) = h :=
    scheduledFinalPerm_word role n m word e x
  have hf : (scheduledPairMatching role n m word e f).symm h =
      scheduledWordH role (n + 1) (parityPathValue (paritySlotPerm f x).1)
        (word (paritySlotPerm f x).2) := by
    change scheduledFinalPerm role n m word f ((scheduledFinalPerm role n m word e).symm h) = _
    rw [← he, Equiv.symm_apply_apply]
    exact scheduledFinalPerm_word role n m word f x
  have hpath : ((scheduledPairMatching role n m word e f).symm h).val =
      copySchedulePath (n + 1) (parityPathValue (paritySlotPerm f x).1)
        (word (paritySlotPerm f x).2).val := by
    rw [hf]
    rfl
  have hparity := (paritySlotPerm_preserves_parity e x).trans
    (paritySlotPerm_preserves_parity f x).symm
  obtain ⟨j, b, hj⟩ := scheduledMatchedGraph_changed_code role pivot n
    (scheduledPairMatching role n m word e f) anchor ha hp
    (word (paritySlotPerm e x).2).val (word (paritySlotPerm f x).2).val
    (word (paritySlotPerm e x).2).property (word (paritySlotPerm f x).2).property
    (parityPathValue (paritySlotPerm e x).1) (parityPathValue (paritySlotPerm f x).1)
    h rfl hpath hparity hx
  refine ⟨h, j, b, ?_, hj⟩
  change role (copyScheduleOrigin (n + 1)
    (copySchedulePath (n + 1) (parityPathValue (paritySlotPerm e x).1)
      (word (paritySlotPerm e x).2).val)) = .word
  rw [copyScheduleOrigin_path]
  exact (word (paritySlotPerm e x).2).property

theorem scheduled_final_relative_origins {I : Type*} (role : I → CopyScheduleRole)
    (pivot : ℕ → I) (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word})
    (anchor : Fin (n + 1) → I) (ha : ∀ j, role (anchor j) = .anchor j)
    (hp : ∀ k < n + 1, role (pivot k) = .pivot k)
    (e f : FinalParityReassignments n m) (hef : e ≠ f) :
    ∃ (a b : CopyScheduleAtoms role (n + 1)) (j : Fin (n + 1)),
      a ≠ b ∧ copyScheduleOrigin (n + 1) a.val = anchor j ∧
      role (copyScheduleOrigin (n + 1) b.val) = .word ∧
      (let G := graphDifference (scheduledSurvivorGraph role pivot (n + 1))
        (transportGraph (scheduledFinalRelativePerm role n m word e f)
          (scheduledSurvivorGraph role pivot (n + 1)))
       (G a b = 2 ∨ G a b = -2) ∧ G b a = 0) := by
  have hinv : e⁻¹ ≠ f⁻¹ := fun h => hef (inv_injective h)
  obtain ⟨h, j, sign, hword, hfwd, hrev⟩ :=
    scheduled_final_pair_interaction_word role pivot n m word anchor ha hp (e⁻¹) (f⁻¹) hinv
  refine ⟨scheduledRetainedEmbedding role (n + 1)
    (.inr (scheduledPastAnchor role n (anchor j) j (ha j) sign)),
    scheduledRetainedEmbedding role (n + 1) (.inl h), j,
    (scheduledRetainedEmbedding role (n + 1)).injective.ne (by simp), ?_, hword, ?_, ?_⟩
  · exact copyScheduleOrigin_anchor (n + 1) j sign (anchor j)
  · rw [scheduledFinalRelativePerm_matching, scheduledHMatching_graph]
    exact hfwd
  · rw [scheduledFinalRelativePerm_matching, scheduledHMatching_graph]
    exact hrev


theorem scheduled_final_relative_prime_ranges {I : Type*} (role : I → CopyScheduleRole)
    (pivot : ℕ → I) (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word})
    (anchor : Fin (n + 1) → I) (ha : ∀ j, role (anchor j) = .anchor j)
    (hp : ∀ k < n + 1, role (pivot k) = .pivot k)
    (Q : I → Finset ℕ) (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (lower : ℝ) (Bq A E : ℕ)
    (hsquare : ∀ j q, q ∈ Q (anchor j) → χ (anchor j) q ^ 2 ≠ 1)
    (hanchor : ∀ j q, q ∈ Q (anchor j) → lower ≤ (q : ℝ) ∧ q ≤ Bq)
    (hword : ∀ i, role i = .word → ∀ p ∈ Q i, 2 * A ≤ p ∧ p ≤ E)
    (e f : FinalParityReassignments n m) (hef : e ≠ f) :
    ∃ a b : CopyScheduleAtoms role (n + 1), a ≠ b ∧
      (∀ q ∈ Q (copyScheduleOrigin (n + 1) a.val), lower ≤ (q : ℝ) ∧ q ≤ Bq) ∧
      (∀ p ∈ Q (copyScheduleOrigin (n + 1) b.val), 2 * A ≤ p ∧ p ≤ E) ∧
      (let G := graphDifference (scheduledSurvivorGraph role pivot (n + 1))
        (transportGraph (scheduledFinalRelativePerm role n m word e f)
          (scheduledSurvivorGraph role pivot (n + 1)))
       (∀ q ∈ Q (copyScheduleOrigin (n + 1) a.val),
         χ (copyScheduleOrigin (n + 1) a.val) q ^ G a b ≠ 1) ∧ G b a = 0) := by
  obtain ⟨a, b, j, hab, haorig, hbword, hfwd, hrev⟩ :=
    scheduled_final_relative_origins role pivot n m word anchor ha hp e f hef
  refine ⟨a, b, hab, ?_, hword _ hbword, ?_, hrev⟩
  · rw [haorig]
    exact hanchor j
  · intro q hq
    apply signed_square_nonprincipal _ _ _ hfwd
    rw [haorig] at hq ⊢
    exact hsquare j q hq

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledMatchedPrimeRanges.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical

theorem scheduled_matched_code_prime_ranges {I : Type*} (role : I → CopyScheduleRole)
    (pivot : ℕ → I) (n : ℕ) (e : Equiv.Perm (CopyScheduleH role (n + 1)))
    (small large : Fin (n + 1) → I)
    (hsmall : ∀ j, role (small j) = .anchor j) (hlarge : ∀ j, role (large j) = .anchor j)
    (hp : ∀ k < n + 1, role (pivot k) = .pivot k)
    (i i' : I) (hi : role i = .word) (hi' : role i' = .word)
    (t t' : Fin (n + 1) → Bool) (h : CopyScheduleH role (n + 1))
    (hh : h.val = copySchedulePath (n + 1) t i)
    (hh' : (e.symm h).val = copySchedulePath (n + 1) t' i')
    (hcode : finiteAnchorCode (fun _ => 1) t ≠ finiteAnchorCode (fun _ => 1) t')
    (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p) (Q₀ : I → Finset ℕ)
    (hχsmall : ∀ j q, q ∈ Q₀ (small j) → χ (small j) q ^ 2 ≠ 1)
    (hχword : ∀ v, role v = .word → ∀ q ∈ Q₀ v, χ v q ^ 2 ≠ 1)
    (ℓs ℓw : ℝ) (Bs Bw Aw Ew Aa Ea : ℕ)
    (hsmallrange : ∀ j q, q ∈ Q₀ (small j) → ℓs ≤ (q : ℝ) ∧ q ≤ Bs)
    (hwordrange : ∀ v, role v = .word → ∀ p ∈ Q₀ v,
      (ℓw ≤ (p : ℝ) ∧ p ≤ Bw) ∧ (2 * Aw ≤ p ∧ p ≤ Ew))
    (hlargerange : ∀ j p, p ∈ Q₀ (large j) → 2 * Aa ≤ p ∧ p ≤ Ea) :
    let χR := scheduledRetainedCharacters role χ (n + 1)
    let Q := Sum.elim (fun h : CopyScheduleH role (n + 1) => Q₀ (copyScheduleOrigin (n + 1) h.val))
      (fun y : CopyScheduleY role (n + 1) => Q₀ (copyScheduleOrigin (n + 1) y.val))
    let G := scheduledMatchedGraph role pivot (n + 1) e
    ∃ a b : CopyScheduleH role (n + 1) ⊕ CopyScheduleY role (n + 1),
      a ≠ b ∧ (G a a = 0 ∧ G b b = 0) ∧ G b a = 0 ∧
      (∀ q ∈ Q a, χR a q ^ G a b ≠ 1) ∧
      (((∀ q ∈ Q a, ℓs ≤ (q : ℝ) ∧ q ≤ Bs) ∧ (∀ p ∈ Q b, 2 * Aw ≤ p ∧ p ≤ Ew)) ∨
       ((∀ q ∈ Q a, ℓw ≤ (q : ℝ) ∧ q ≤ Bw) ∧ (∀ p ∈ Q b, 2 * Aa ≤ p ∧ p ≤ Ea))) := by
  intro χR Q G
  obtain ⟨j, sign, hedge⟩ := scheduledMatchedGraph_changed_code_split role pivot n e small large
    hsmall hlarge hp i i' hi hi' t t' h hh hh' hcode
  let a := scheduledPastAnchor role n (small j) j (hsmall j) sign
  let a' := scheduledPastAnchor role n (large j) j (hlarge j) sign
  have hwo : copyScheduleOrigin (n + 1) h.val = i := by rw [hh, copyScheduleOrigin_path]
  have hQs : Q (.inr a) = Q₀ (small j) := by
    change Q₀ (copyScheduleOrigin (n + 1) (copyScheduleAnchor (n + 1) j sign (small j))) = _
    rw [copyScheduleOrigin_anchor]
  have hQa : Q (.inr a') = Q₀ (large j) := by
    change Q₀ (copyScheduleOrigin (n + 1) (copyScheduleAnchor (n + 1) j sign (large j))) = _
    rw [copyScheduleOrigin_anchor]
  have hQw : Q (.inl h) = Q₀ i := by change Q₀ (copyScheduleOrigin (n + 1) h.val) = _; rw [hwo]
  have hχs : χR (.inr a) = χ (small j) := by
    change χ (copyScheduleOrigin (n + 1) (copyScheduleAnchor (n + 1) j sign (small j))) = _
    rw [copyScheduleOrigin_anchor]
  have hχw : χR (.inl h) = χ i := by change χ (copyScheduleOrigin (n + 1) h.val) = _; rw [hwo]
  rcases hedge with hedge | hedge
  · refine ⟨.inr a, .inl h, by simp, ⟨scheduledMatchedGraph_self _ _ _ _ _,
        scheduledMatchedGraph_self _ _ _ _ _⟩, hedge.2, ?_, Or.inl ?_⟩
    · intro q hq
      rw [hχs]
      exact signed_square_nonprincipal _ (hχsmall j q (hQs ▸ hq)) _ hedge.1
    · constructor
      · rw [hQs]
        exact hsmallrange j
      · rw [hQw]
        exact fun p hp => (hwordrange i hi p hp).2
  · refine ⟨.inl h, .inr a', by simp, ⟨scheduledMatchedGraph_self _ _ _ _ _,
        scheduledMatchedGraph_self _ _ _ _ _⟩, hedge.2, ?_, Or.inr ?_⟩
    · intro q hq
      rw [hχw]
      exact signed_square_nonprincipal _ (hχword i hi q (hQw ▸ hq)) _ hedge.1
    · constructor
      · rw [hQw]
        exact fun p hp => (hwordrange i hi p hp).1
      · rw [hQa]
        exact hlargerange j

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentRootCoefficient.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical SchwartzMap FourierTransform

section
variable {I D R : Type*} [Fintype I] [Fintype D] [Fintype R]
variable (role : I → CopyScheduleRole) (size : I → ℕ)
variable (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
variable (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
variable (n : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
variable (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
variable (leaf : ScheduleAtomState role → ℤ → ℂ)
variable (center : ∀ p : ℕ, ZMod p)

noncomputable def constituentPrimeTerm (t : FrequencyTree ℤ n)
    (q : SurvivingConstituent role size n → P) : ℂ :=
  fullAtomTransferWeight role childBound pivotBound ranges leaf n
    (fun v => ((scheduleConstituentWord role size n v).map (fun i => (q i : ℕ))).prod) t *
    (if Pairwise (fun i j => (q i : ℕ).Coprime (q j : ℕ)) then
      scheduledSamplePhase (fun i : Σ a, Fin (size a) => role i.1)
        χ κ pivot n t P hP q center else 0)

noncomputable def constituentPrimeRootCoefficient (hist : D → FrequencyTree ℤ n)
    (root : D → R) (s : R) (q : SurvivingConstituent role size n → P) : ℂ :=
  rootFibreSum root s (fun d => constituentPrimeTerm role size χ κ pivot n P hP
    childBound pivotBound ranges leaf center (hist d) q)

theorem constituentPrimeRootCoefficient_sum (hist : D → FrequencyTree ℤ n)
    (root : D → R) (q : SurvivingConstituent role size n → P) :
    (∑ s, constituentPrimeRootCoefficient role size χ κ pivot n P hP childBound pivotBound
      ranges leaf center hist root s q) =
    constituentPrimeCoefficient role size χ κ pivot n P hP childBound pivotBound ranges leaf hist center q := by
  exact sum_rootFibreSum root _

omit [Fintype D] [Fintype R] in
theorem constituentPrimeTerm_energy
    (hκ : ∀ i p, ‖κ i p‖ ≤ 1) (ψ : 𝓢(ℝ, ℂ)) (X lo hi Δ C K : ℝ)
    (hX : 0 < X) (hlo : Real.exp (Δ - C) ≤ lo)
    (hψ : SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)) ≤ Real.exp K)
    (t : FrequencyTree ℤ n) (q : SurvivingConstituent role size n → P) :
    ‖constituentPrimeTerm role size χ κ pivot n P hP childBound pivotBound ranges
      (scheduleFourierLeaf role ψ X lo hi) center t q‖ ^ 2 ≤
      Real.exp (-(2 ^ n : ℕ) * Δ + (2 ^ n : ℕ) * (C + 2 * K)) := by
  have hw := fullAtomFourierWeight_square_exp_le role childBound pivotBound ranges ψ
    X lo hi Δ C K hX hlo hψ n
    (fun v => ((scheduleConstituentWord role size n v).map (fun i => (q i : ℕ))).prod) t
  unfold constituentPrimeTerm
  by_cases hq : Pairwise (fun i j => (q i : ℕ).Coprime (q j : ℕ))
  · rw [ite_eq_left hq, norm_mul, mul_pow]
    have hp := scheduledSamplePhase_norm_le_one (fun i : Σ a, Fin (size a) => role i.1)
      χ κ hκ pivot n t P hP q center
    exact (mul_le_of_le_one_right (sq_nonneg _)
      (pow_le_one₀ (norm_nonneg _) hp)).trans hw
  · rw [ite_eq_right hq, mul_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact (Real.exp_pos _).le

theorem constituentPrimeRootCoefficient_energy
    (hκ : ∀ i p, ‖κ i p‖ ≤ 1) (ψ : 𝓢(ℝ, ℂ)) (X lo hi Δ C K : ℝ)
    (hX : 0 < X) (hlo : Real.exp (Δ - C) ≤ lo)
    (hψ : SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)) ≤ Real.exp K)
    (hist : D → FrequencyTree ℤ n) (root : D → R)
    (q : SurvivingConstituent role size n → P) :
    (∑ s, ‖constituentPrimeRootCoefficient role size χ κ pivot n P hP childBound pivotBound
      ranges (scheduleFourierLeaf role ψ X lo hi) center hist root s q‖ ^ 2) ≤
      (Fintype.card D : ℝ) ^ 2 * Real.exp (-(2 ^ n : ℕ) * Δ + (2 ^ n : ℕ) * (C + 2 * K)) := by
  apply rootFibreSum_energy _ _ _ (Real.exp_pos _).le
  intro d
  exact constituentPrimeTerm_energy role size χ κ pivot n P hP childBound pivotBound ranges
    center hκ ψ X lo hi Δ C K hX hlo hψ (hist d) q

theorem constituentPrimeRootCoefficient_mean
    (Q : (Σ i, Fin (size i)) → Finset ℕ) (hist : D → FrequencyTree ℤ n) (root : D → R) :
    (∑ s, ∑ q : SurvivingConstituent role size n → P,
      ((∏ i, primeSubsetPrior P (Q (copyScheduleOrigin n i.val)) (q i) : ℝ) : ℂ) *
        constituentPrimeRootCoefficient role size χ κ pivot n P hP childBound pivotBound
          ranges leaf center hist root s q) =
      constituentPrimeGuardedAmplitude role size χ κ pivot n P hP Q
        childBound pivotBound ranges leaf hist center := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, constituentPrimeRootCoefficient_sum]
  rfl

theorem constituentPrimeRootCoefficient_mean_energy
    (Q : (Σ i, Fin (size i)) → Finset ℕ) (hQP : ∀ i, Q i ⊆ P)
    (hQ : ∀ i, (∑ p ∈ Q i, (p : ℝ)⁻¹) ≠ 0)
    (hκ : ∀ i p, ‖κ i p‖ ≤ 1) (ψ : 𝓢(ℝ, ℂ)) (X lo hi Δ C K : ℝ)
    (hX : 0 < X) (hlo : Real.exp (Δ - C) ≤ lo)
    (hψ : SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)) ≤ Real.exp K)
    (hist : D → FrequencyTree ℤ n) (root : D → R) :
    (∑ s, ∑ q : SurvivingConstituent role size n → P,
      (∏ i, primeSubsetPrior P (Q (copyScheduleOrigin n i.val)) (q i)) *
        ‖constituentPrimeRootCoefficient role size χ κ pivot n P hP childBound pivotBound
          ranges (scheduleFourierLeaf role ψ X lo hi) center hist root s q‖ ^ 2) ≤
      (Fintype.card D : ℝ) ^ 2 * Real.exp (-(2 ^ n : ℕ) * Δ + (2 ^ n : ℕ) * (C + 2 * K)) := by
  have hmass : (∑ q : SurvivingConstituent role size n → P,
      ∏ i, primeSubsetPrior P (Q (copyScheduleOrigin n i.val)) (q i)) = 1 := by
    rw [← Fintype.prod_sum]
    have hi (i : SurvivingConstituent role size n) :
        (∑ p : P, primeSubsetPrior P (Q (copyScheduleOrigin n i.val)) p) = 1 :=
      primeSubsetPrior_mass P _ (hQP _) (hQ _)
    simp only [hi, Finset.prod_const_one]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  calc
    _ ≤ ∑ q : SurvivingConstituent role size n → P,
        (∏ i, primeSubsetPrior P (Q (copyScheduleOrigin n i.val)) (q i)) *
          ((Fintype.card D : ℝ) ^ 2 *
            Real.exp (-(2 ^ n : ℕ) * Δ + (2 ^ n : ℕ) * (C + 2 * K))) := by
      apply Finset.sum_le_sum
      intro q _
      exact mul_le_mul_of_nonneg_left
        (constituentPrimeRootCoefficient_energy role size χ κ pivot n P hP childBound pivotBound
          ranges center hκ ψ X lo hi Δ C K hX hlo hψ hist root q)
        (Finset.prod_nonneg (fun i _ => primeSubsetPrior_nonneg _ _ _))
    _ = _ := by rw [← Finset.sum_mul, hmass, one_mul]

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentFinalPair.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical ComplexConjugate SchwartzMap FourierTransform

theorem constituentPrimeTerm_pair {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (n : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (t t' : FrequencyTree ℤ n)
    (hroot : frequencyRoot n t = frequencyRoot n t')
    (e : Equiv.Perm (SurvivingConstituent role size n))
    (hχ : ∀ i, χ (copyScheduleOrigin n (e i).val) = χ (copyScheduleOrigin n i.val))
    (q : SurvivingConstituent role size n → P) (center : ∀ p : ℕ, ZMod p) :
    constituentPrimeTerm role size χ κ pivot n P hP childBound pivotBound ranges
        (scheduleFourierLeaf role ψ X lo hi) center t q *
      conj (constituentPrimeTerm role size χ κ pivot n P hP childBound pivotBound ranges
        (scheduleFourierLeaf role ψ X lo hi) center t' (fun i => q (e i))) =
      if Pairwise (fun i j => (q i : ℕ).Coprime (q j : ℕ)) then
        finiteEdgeWeight
          (dirichletGraphEdge (fun i => χ (copyScheduleOrigin n i.val))
            (graphDifference
              (scheduledSurvivorGraph (fun i : Σ a, Fin (size a) => role i.1) pivot n)
              (transportGraph e (scheduledSurvivorGraph
                (fun i : Σ a, Fin (size a) => role i.1) pivot n))))
          (fun i p => scheduledSurvivorUnary (fun i : Σ a, Fin (size a) => role i.1)
              χ κ pivot n t i p *
            conj (scheduledSurvivorUnary (fun i : Σ a, Fin (size a) => role i.1)
              χ κ pivot n t' (e.symm i) p)) (fun i => (q i : ℕ)) *
        (groupedFullCoprimeFourierWeight role n (scheduleConstituentWord role size n)
          childBound pivotBound ranges ψ X lo hi t (fun i => (q i : ℕ)) *
        conj (groupedFullCoprimeFourierWeight role n
          (fun v => (scheduleConstituentWord role size n v).map e)
          childBound pivotBound ranges ψ X lo hi t' (fun i => (q i : ℕ))))
      else 0 := by
  have hpair : Pairwise (fun i j => (q (e i) : ℕ).Coprime (q (e j) : ℕ)) ↔
      Pairwise (fun i j => (q i : ℕ).Coprime (q j : ℕ)) := by
    constructor
    · intro h i j hij
      simpa only [e.apply_symm_apply] using
        h (show e.symm i ≠ e.symm j from fun hh => hij (e.symm.injective hh))
    · intro h i j hij
      exact h (fun hh => hij (e.injective hh))
  have hleft := groupedFullCoprimeFourierWeight_atom role n (scheduleConstituentWord role size n)
    childBound pivotBound ranges ψ X lo hi t (fun i => (q i : ℕ))
  have hright := groupedFullCoprimeFourierWeight_atom role n
    (fun v => (scheduleConstituentWord role size n v).map e)
    childBound pivotBound ranges ψ X lo hi t' (fun i => (q i : ℕ))
  simp only [List.map_map, Function.comp_def] at hright
  change groupedFullCoprimeFourierWeight role n (scheduleConstituentWord role size n)
    childBound pivotBound ranges ψ X lo hi t (fun i => (q i : ℕ)) =
    fullAtomTransferWeight role childBound pivotBound ranges (scheduleFourierLeaf role ψ X lo hi)
      n (fun v => ((scheduleConstituentWord role size n v).map (fun i => (q i : ℕ))).prod) t at hleft
  change groupedFullCoprimeFourierWeight role n
    (fun v => (scheduleConstituentWord role size n v).map e)
    childBound pivotBound ranges ψ X lo hi t' (fun i => (q i : ℕ)) =
    fullAtomTransferWeight role childBound pivotBound ranges (scheduleFourierLeaf role ψ X lo hi)
      n (fun v => ((scheduleConstituentWord role size n v).map (fun i => (q (e i) : ℕ))).prod) t' at hright
  unfold constituentPrimeTerm
  rw [hpair]
  by_cases hp : Pairwise (fun i j => (q i : ℕ).Coprime (q j : ℕ))
  · rw [ite_eq_left hp, map_mul, ite_eq_left hp, ite_eq_left hp, ← hleft, ← hright]
    have hh := scheduledSamplePhase_invariant_pair
      (fun i : Σ a, Fin (size a) => role i.1) χ κ pivot n t t' hroot e hχ P hP q hp center
    calc
      _ = (groupedFullCoprimeFourierWeight role n (scheduleConstituentWord role size n)
          childBound pivotBound ranges ψ X lo hi t (fun i => (q i : ℕ)) *
        conj (groupedFullCoprimeFourierWeight role n
          (fun v => (scheduleConstituentWord role size n v).map e)
          childBound pivotBound ranges ψ X lo hi t' (fun i => (q i : ℕ)))) *
        (scheduledSamplePhase (fun i : Σ a, Fin (size a) => role i.1) χ κ pivot n t P hP q center *
          conj (scheduledSamplePhase (fun i : Σ a, Fin (size a) => role i.1)
            χ κ pivot n t' P hP (fun i => q (e i)) center)) := by ring_nf; rfl
      _ = _ := by rw [hh]; ring
  · simp only [hp, ite_false, mul_zero, map_zero]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentFinalComplexity.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical

section
variable {I : Type*} [Fintype I]
variable (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ)
variable (e : Equiv.Perm (SurvivingConstituent role size n))

theorem constituent_final_word_bounds
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (S A : ℕ) (hS : 1 ≤ S) (hsize : ∀ i, size i ≤ S)
    (hA : ∀ j ≤ n, ∀ r ∈ ranges j, r.atoms.length ≤ A) :
    let B := 2 * 3 ^ n * Fintype.card I * S + A * S + 4
    (expandedRootTemplate role n (primeWordEmbedding (scheduleConstituentWord role size n)) childBound pivotBound).WordsBounded B ∧
    (expandedRootTemplate role n (primeWordEmbedding (fun v => List.map e (scheduleConstituentWord role size n v))) childBound pivotBound).WordsBounded B ∧
    (expandedRootRanges role n (primeWordEmbedding (scheduleConstituentWord role size n)) ranges).WordsBounded B ∧
    (expandedRootRanges role n (primeWordEmbedding (fun v => List.map e (scheduleConstituentWord role size n v))) ranges).WordsBounded B ∧
    (expandedRootRanges role n (primeWordEmbedding (scheduleConstituentWord role size n)) (totalAtomUnitRanges role)).WordsBounded B ∧
    (expandedRootRanges role n (primeWordEmbedding (fun v => List.map e (scheduleConstituentWord role size n v))) (totalAtomUnitRanges role)).WordsBounded B := by
  dsimp only
  have hw (i) : ((primeWordEmbedding (scheduleConstituentWord role size n)) i).length ≤ S := by
    simp only [primeWordEmbedding, List.length_map, scheduleConstituentWord_length]
    exact hsize _
  have hw' (i) : ((primeWordEmbedding (fun v => List.map e (scheduleConstituentWord role size n v))) i).length ≤ S := by
    simpa only [primeWordEmbedding, List.length_map] using hw i
  have ht : 2 * 3 ^ n * Fintype.card I * S + 4 ≤
      2 * 3 ^ n * Fintype.card I * S + A * S + 4 := by omega
  have hr : A * S + 1 ≤ 2 * 3 ^ n * Fintype.card I * S + A * S + 4 := by omega
  have hd (words : CopyScheduleAtoms role n → List (Option (SurvivingConstituent role size n)))
      (hwords : ∀ i, (words i).length ≤ S) :
      (expandedRootRanges role n words ranges).WordsBounded
        (2 * 3 ^ n * Fintype.card I * S + A * S + 4) := by
    apply WordRangeDecoration.wordsBounded_mono _ _ hr
    exact expandedScheduleRanges_words_bounded role _ ranges n A S hS hA [] _
      (fun i => by simpa only [List.length_map] using hwords i)
  exact ⟨WordTransferTemplate.wordsBounded_mono _
      (expandedRootTemplate_size role n (primeWordEmbedding (scheduleConstituentWord role size n)) childBound pivotBound S hS hw) ht,
    WordTransferTemplate.wordsBounded_mono _
      (expandedRootTemplate_size role n (primeWordEmbedding (fun v => List.map e (scheduleConstituentWord role size n v))) childBound pivotBound S hS hw') ht,
    hd (primeWordEmbedding (scheduleConstituentWord role size n)) hw, hd (primeWordEmbedding (fun v => List.map e (scheduleConstituentWord role size n v))) hw',
    WordRangeDecoration.wordsBounded_mono _ (totalAtomUnits_words_bounded role n (primeWordEmbedding (scheduleConstituentWord role size n)) S hS hw) ht,
    WordRangeDecoration.wordsBounded_mono _ (totalAtomUnits_words_bounded role n (primeWordEmbedding (fun v => List.map e (scheduleConstituentWord role size n v))) S hS hw') ht⟩

theorem constituent_final_prime_count (S : ℕ) (hS : 1 ≤ S) (hsize : ∀ i, size i ≤ S) :
    (expandedSchedulePrimes role n n [] (fun i => ((primeWordEmbedding (scheduleConstituentWord role size n)) i).map Sum.inl)).count +
    (expandedSchedulePrimes role n n [] (fun i => ((primeWordEmbedding (fun v => List.map e (scheduleConstituentWord role size n v))) i).map Sum.inl)).count ≤
      2 * ((3 ^ n * Fintype.card I * S) * (2 ^ n - 1)) := by
  have hw (i) : ((primeWordEmbedding (scheduleConstituentWord role size n)) i).length ≤ S := by
    simp only [primeWordEmbedding, List.length_map, scheduleConstituentWord_length]
    exact hsize _
  have hw' (i) : ((primeWordEmbedding (fun v => List.map e (scheduleConstituentWord role size n v))) i).length ≤ S := by
    simpa only [primeWordEmbedding, List.length_map] using hw i
  have hL := expandedRootPrimes_count role n S hS (primeWordEmbedding (scheduleConstituentWord role size n)) hw
  have hR := expandedRootPrimes_count role n S hS (primeWordEmbedding (fun v => List.map e (scheduleConstituentWord role size n v))) hw'
  omega

theorem constituent_final_top_count (S : ℕ) (hsize : ∀ i, size i ≤ S) :
    (constituentPrimePairChecks (SurvivingConstituent role size n) ++
      atomPairChecks (primeWordEmbedding (scheduleConstituentWord role size n)) ++ atomPairChecks (primeWordEmbedding (fun v => List.map e (scheduleConstituentWord role size n v)))).length ≤
        3 * (3 ^ n * Fintype.card I * S) ^ 2 := by
  have hw (i) : ((primeWordEmbedding (scheduleConstituentWord role size n)) i).length ≤ S := by
    simp only [primeWordEmbedding, List.length_map, scheduleConstituentWord_length]
    exact hsize _
  have hw' (i) : ((primeWordEmbedding (fun v => List.map e (scheduleConstituentWord role size n v))) i).length ≤ S := by
    simpa only [primeWordEmbedding, List.length_map] using hw i
  have hcard : Fintype.card (Σ i, Fin (size i)) ≤ Fintype.card I * S := by
    rw [Fintype.card_sigma]
    simpa only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) (f := size) (g := fun _ => S)
        (fun i _ => hsize i))
  have hK : Fintype.card (SurvivingConstituent role size n) ≤
      3 ^ n * Fintype.card I * S := by
    have hh := copyScheduleAtoms_card_le (fun i : Σ a, Fin (size a) => role i.1) n
    exact hh.trans (by simpa only [mul_assoc] using Nat.mul_le_mul_left (3 ^ n) hcard)
  have hchecks := atomPairChecks_length (fun i : SurvivingConstituent role size n => [some i])
    1 (by intro i; rfl)
  simp only [Nat.mul_one] at hchecks
  have hL := atomPairChecks_length (primeWordEmbedding (scheduleConstituentWord role size n)) S hw
  have hR := atomPairChecks_length (primeWordEmbedding (fun v => List.map e (scheduleConstituentWord role size n v))) S hw'
  have ha := Nat.pow_le_pow_left hK 2
  have hb := Nat.pow_le_pow_left
    (Nat.mul_le_mul_right S (copyScheduleAtoms_card_le role n)) 2
  simp only [List.length_append, constituentPrimePairChecks]
  omega

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentFinalCostData.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical


noncomputable def constituentFinalCountRate (N n : ℕ) (s : ℝ) : ℝ :=
  2 * (3 ^ n * N : ℕ) * s * (2 ^ n - 1 : ℕ) + 3 * ((3 ^ n * N : ℕ) * s) ^ 2

theorem constituentFinalCountRate_nonneg (N n : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    0 ≤ constituentFinalCountRate N n s := by
  unfold constituentFinalCountRate
  positivity

theorem constituent_final_linear_counts {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ)
    (e : Equiv.Perm (SurvivingConstituent role size n))
    (S : ℕ) (s m : ℝ) (hS : 1 ≤ S) (hsize : ∀ i, size i ≤ S)
    (hs : 0 ≤ s) (hm : 0 ≤ m) (hSm : (S : ℝ) ≤ s * (1 + m)) :
    let W := primeWordEmbedding (scheduleConstituentWord role size n)
    let W' := primeWordEmbedding (fun v => List.map e (scheduleConstituentWord role size n v))
    let a := constituentFinalCountRate (Fintype.card I) n s
    (((expandedSchedulePrimes role n n [] (fun i => (W i).map Sum.inl)).count +
      (expandedSchedulePrimes role n n [] (fun i => (W' i).map Sum.inl)).count : ℕ) : ℝ) ≤
        a * (1 + m) ∧
    ((constituentPrimePairChecks (SurvivingConstituent role size n) ++
      atomPairChecks W ++ atomPairChecks W').length : ℝ) ≤ a * (1 + m) ^ 2 := by
  intro W W' a
  have hp := constituent_final_prime_count role size n e S hS hsize
  have hc := constituent_final_top_count role size n e S hsize
  have hrealp : (((expandedSchedulePrimes role n n [] (fun i => (W i).map Sum.inl)).count +
      (expandedSchedulePrimes role n n [] (fun i => (W' i).map Sum.inl)).count : ℕ) : ℝ) ≤
      2 * (((3 ^ n * Fintype.card I : ℕ) : ℝ) : ℝ) * S * (2 ^ n - 1 : ℕ) := by
    calc
      _ ≤ 2 * (((3 ^ n * Fintype.card I : ℕ) : ℝ) * S * (2 ^ n - 1 : ℕ)) := by
        exact_mod_cast hp
      _ = _ := by ring
  have hrealc : ((constituentPrimePairChecks (SurvivingConstituent role size n) ++
      atomPairChecks W ++ atomPairChecks W').length : ℝ) ≤
      3 * ((((3 ^ n * Fintype.card I : ℕ) : ℝ) : ℝ) * S) ^ 2 := by
    exact_mod_cast hc
  have ha1 : 2 * ((3 ^ n * Fintype.card I : ℕ) : ℝ) * s * (2 ^ n - 1 : ℕ) ≤ a := by
    dsimp [a, constituentFinalCountRate]
    linarith [sq_nonneg ((((3 ^ n * Fintype.card I : ℕ) : ℝ) : ℝ) * s)]
  have ha2 : 3 * (((3 ^ n * Fintype.card I : ℕ) : ℝ) * s) ^ 2 ≤ a := by
    dsimp [a, constituentFinalCountRate]
    have hh : 0 ≤ 2 * ((3 ^ n * Fintype.card I : ℕ) : ℝ) * s * (2 ^ n - 1 : ℕ) := by positivity
    linarith
  constructor
  · calc
      _ ≤ 2 * ((3 ^ n * Fintype.card I : ℕ) : ℝ) * S * (2 ^ n - 1 : ℕ) := hrealp
      _ ≤ 2 * ((3 ^ n * Fintype.card I : ℕ) : ℝ) * (s * (1 + m)) * (2 ^ n - 1 : ℕ) := by gcongr
      _ = (2 * ((3 ^ n * Fintype.card I : ℕ) : ℝ) * s * (2 ^ n - 1 : ℕ)) * (1 + m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ha1 (by linarith)
  · calc
      _ ≤ 3 * (((3 ^ n * Fintype.card I : ℕ) : ℝ) * S) ^ 2 := hrealc
      _ ≤ 3 * (((3 ^ n * Fintype.card I : ℕ) : ℝ) * (s * (1 + m))) ^ 2 := by gcongr
      _ = (3 * (((3 ^ n * Fintype.card I : ℕ) : ℝ) * s) ^ 2) * (1 + m) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ha2 (sq_nonneg _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentMatchedCostData.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical

theorem constituent_retained_card_le {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n S : ℕ)
    (hsize : ∀ i, size i ≤ S) :
    Fintype.card (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n ⊕
      CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n) ≤
        3 ^ n * Fintype.card I * S := by
  have hcard : Fintype.card (Σ i, Fin (size i)) ≤ Fintype.card I * S := by
    rw [Fintype.card_sigma]
    simpa only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) (f := size) (g := fun _ => S)
        (fun i _ => hsize i))
  apply (Fintype.card_le_of_injective _
    (scheduledRetainedEmbedding (fun i : Σ a, Fin (size a) => role i.1) n).injective).trans
  apply (copyScheduleAtoms_card_le _ n).trans
  simpa only [mul_assoc] using Nat.mul_le_mul_left (3 ^ n) hcard

theorem constituent_retained_word_bound {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n S A : ℕ)
    (hsize : ∀ i, size i ≤ S) :
    Fintype.card (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n) + 1 ≤
      2 * 3 ^ n * Fintype.card I * S + A * S + 4 := by
  have hc := constituent_retained_card_le role size n S hsize
  rw [Fintype.card_sum] at hc
  have he : 2 * 3 ^ n * Fintype.card I * S = 2 * (3 ^ n * Fintype.card I * S) := by ring
  rw [he]
  omega

theorem constituent_matched_top_count {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ)
    (e : Equiv.Perm (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n))
    (S : ℕ) (hS : 1 ≤ S) (hsize : ∀ i, size i ≤ S) :
    let ρ := fun i : Σ a, Fin (size a) => role i.1
    let W := insertedConstituentWord role size n
    let W' := fun v => List.map (insertedConstituentPerm role size n e) (W v)
    (constituentPrimePairChecks (CopyScheduleH ρ n ⊕ CopyScheduleY ρ n) ++
      atomPairChecks W ++ atomPairChecks W').length ≤ 3 * (3 ^ n * Fintype.card I * S) ^ 2 := by
  intro ρ W W'
  have hcard : Fintype.card (Σ i, Fin (size i)) ≤ Fintype.card I * S := by
    rw [Fintype.card_sigma]
    simpa only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) (f := size) (g := fun _ => S)
        (fun i _ => hsize i))
  have hK : Fintype.card (CopyScheduleH ρ n ⊕ CopyScheduleY ρ n) ≤
      3 ^ n * Fintype.card I * S := by
    apply (Fintype.card_le_of_injective _ (scheduledRetainedEmbedding ρ n).injective).trans
    apply (copyScheduleAtoms_card_le ρ n).trans
    simpa only [mul_assoc] using Nat.mul_le_mul_left (3 ^ n) hcard
  have hc := constituent_pair_top_count role size n e S hS hsize
  have hp := Nat.pow_le_pow_left hK 2
  dsimp only [ρ] at hp
  exact hc.trans (by omega)

theorem constituent_matched_linear_counts {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ)
    (e : Equiv.Perm (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n))
    (S : ℕ) (s m : ℝ) (hS : 1 ≤ S) (hsize : ∀ i, size i ≤ S)
    (hs : 0 ≤ s) (hm : 0 ≤ m) (hSm : (S : ℝ) ≤ s * (1 + m)) :
    let W := insertedConstituentWord role size n
    let W' := fun v => List.map (insertedConstituentPerm role size n e) (W v)
    let a := constituentFinalCountRate (Fintype.card I) n s
    (((expandedSchedulePrimes role n n [] (fun i => (W i).map Sum.inl)).count +
      (expandedSchedulePrimes role n n [] (fun i => (W' i).map Sum.inl)).count : ℕ) : ℝ) ≤
        a * (1 + m) ∧
    ((constituentPrimePairChecks (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n ⊕
      CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n) ++
      atomPairChecks W ++ atomPairChecks W').length : ℝ) ≤ a * (1 + m) ^ 2 := by
  intro W W' a
  have hp := constituent_pair_prime_count role size n e S hS hsize
  have hc := constituent_matched_top_count role size n e S hS hsize
  have hrealp : (((expandedSchedulePrimes role n n [] (fun i => (W i).map Sum.inl)).count +
      (expandedSchedulePrimes role n n [] (fun i => (W' i).map Sum.inl)).count : ℕ) : ℝ) ≤
      2 * (((3 ^ n * Fintype.card I : ℕ) : ℝ) : ℝ) * S * (2 ^ n - 1 : ℕ) := by
    calc
      _ ≤ 2 * (((3 ^ n * Fintype.card I : ℕ) : ℝ) * S * (2 ^ n - 1 : ℕ)) := by
        exact_mod_cast hp
      _ = _ := by ring
  have hrealc : ((constituentPrimePairChecks (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n ⊕
      CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n) ++
      atomPairChecks W ++ atomPairChecks W').length : ℝ) ≤
      3 * ((((3 ^ n * Fintype.card I : ℕ) : ℝ) : ℝ) * S) ^ 2 := by
    exact_mod_cast hc
  have ha1 : 2 * ((3 ^ n * Fintype.card I : ℕ) : ℝ) * s * (2 ^ n - 1 : ℕ) ≤ a := by
    dsimp [a, constituentFinalCountRate]
    linarith [sq_nonneg ((((3 ^ n * Fintype.card I : ℕ) : ℝ) : ℝ) * s)]
  have ha2 : 3 * (((3 ^ n * Fintype.card I : ℕ) : ℝ) * s) ^ 2 ≤ a := by
    dsimp [a, constituentFinalCountRate]
    have hh : 0 ≤ 2 * ((3 ^ n * Fintype.card I : ℕ) : ℝ) * s * (2 ^ n - 1 : ℕ) := by positivity
    linarith
  constructor
  · calc
      _ ≤ 2 * ((3 ^ n * Fintype.card I : ℕ) : ℝ) * S * (2 ^ n - 1 : ℕ) := hrealp
      _ ≤ 2 * ((3 ^ n * Fintype.card I : ℕ) : ℝ) * (s * (1 + m)) * (2 ^ n - 1 : ℕ) := by gcongr
      _ = (2 * ((3 ^ n * Fintype.card I : ℕ) : ℝ) * s * (2 ^ n - 1 : ℕ)) * (1 + m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ha1 (by linarith)
  · calc
      _ ≤ 3 * (((3 ^ n * Fintype.card I : ℕ) : ℝ) * S) ^ 2 := hrealc
      _ ≤ 3 * (((3 ^ n * Fintype.card I : ℕ) : ℝ) * (s * (1 + m))) ^ 2 := by gcongr
      _ = (3 * (((3 ^ n * Fintype.card I : ℕ) : ℝ) * s) ^ 2) * (1 + m) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ha2 (sq_nonneg _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialWordAtomIntervals.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped BigOperators Classical

noncomputable def initialWordAtomLower {C : Type*} (j : ℕ) (lo : C → ℕ)
    (v : Bool × Option C) : ℕ :=
  v.2.elim ⌈Real.exp (j : ℝ)⌉₊ lo

noncomputable def initialWordAtomUpper {C : Type*} (j : ℕ) (hi : C → ℕ)
    (v : Bool × Option C) : ℕ :=
  v.2.elim (⌈Real.exp ((j : ℝ) + 1)⌉₊ - 1) hi

theorem initialWordBinRange_values {C : Type*}
    (role : Bool × Option C → CopyScheduleRole) (b : Bool) (j : ℕ)
    (x : CopyScheduleAtoms role 0 → ℕ) :
    (initialWordBinRange role b j).Holds x ↔
      ⌈Real.exp (j : ℝ)⌉₊ ≤ x ⟨(b, none), trivial⟩ ∧
      x ⟨(b, none), trivial⟩ ≤ ⌈Real.exp ((j : ℝ) + 1)⌉₊ - 1 := by
  simp only [initialWordBinRange, ScheduleAtomRange.Holds, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, Set.mem_Icc, Nat.cast_le]

theorem initialWordBinRanges_values {C : Type*}
    (role : Bool × Option C → CopyScheduleRole) (j : ℕ)
    (x : CopyScheduleAtoms role 0 → ℕ) :
    (∀ r ∈ initialWordBinRanges role j, r.Holds x) ↔
      ∀ b : Bool, ⌈Real.exp (j : ℝ)⌉₊ ≤ x ⟨(b, none), trivial⟩ ∧
        x ⟨(b, none), trivial⟩ ≤ ⌈Real.exp ((j : ℝ) + 1)⌉₊ - 1 := by
  simp only [initialWordBinRanges, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, initialWordBinRange_values]
  constructor
  · rintro ⟨ht, hf⟩ b
    cases b
    · exact hf
    · exact ht
  · intro h
    exact ⟨h true, h false⟩


theorem initialWordAtomIntervals_equiv {C : Type*} [Fintype C]
    (role : Bool × Option C → CopyScheduleRole) (j : ℕ) (lo hi : C → ℕ)
    (x : CopyScheduleAtoms role 0 → ℕ)
    (hcell : ∀ (b : Bool) (c : C), lo c ≤ x ⟨(b, some c), trivial⟩ ∧
      x ⟨(b, some c), trivial⟩ ≤ hi c) :
    (∀ r ∈ atomIntervalRanges role (initialWordAtomLower j lo)
      (initialWordAtomUpper j hi) 0, r.Holds x) ↔
    ∀ r ∈ initialWordBinRanges role j, r.Holds x := by
  rw [atomIntervalRanges_holds_iff, initialWordBinRanges_values]
  constructor
  · intro h b
    exact h ⟨(b, none), trivial⟩
  · intro h v
    rcases v with ⟨⟨b, c⟩, hv⟩
    cases c with
    | none => exact h b
    | some c => exact hcell b c

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialWordPriorIntervals.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem initialWordTuple_cell_set {C : Type*} (k m : ℕ) (s : C → ℕ)
    (cell : (Σ c, Fin (s c)) ≃ Fin m)
    (Q : Fin k → Finset ℕ) (R : Fin m → Finset ℕ)
    (b : Bool) (c : C) (i : Fin (s c)) :
    Fin.append (Fin.append Q R) (Fin.append Q R)
      (initialWordTupleEquiv k m s cell ⟨(b, some c), i⟩) = R (cell ⟨c, i⟩) := by
  cases b with
  | false =>
    change Fin.append (Fin.append Q R) (Fin.append Q R)
      ((cell ⟨c, i⟩).natAdd k |>.natAdd (k + m)) = _
    simp only [Fin.append_right]
  | true =>
    change Fin.append (Fin.append Q R) (Fin.append Q R)
      ((cell ⟨c, i⟩).natAdd k |>.castAdd (k + m)) = _
    simp only [Fin.append_left, Fin.append_right]

theorem initialWordPrior_cell_product_bounds {C : Type*} [Fintype C]
    (k m : ℕ) (s : C → ℕ) (cell : (Σ c, Fin (s c)) ≃ Fin m)
    (P : Finset ℕ) (Q : Fin k → Finset ℕ) (R : Fin m → Finset ℕ)
    (lo hi : (Σ c, Fin (s c)) → ℕ)
    (hcell : ∀ i q, q ∈ R (cell i) → lo i ≤ q ∧ q ≤ hi i)
    (x : (Σ v : Bool × Option C, Fin (initialWordSize k s v.2)) → P)
    (hx : (∏ i, primeSubsetPrior P
      (Fin.append (Fin.append Q R) (Fin.append Q R)
        (initialWordTupleEquiv k m s cell i)) (x i)) ≠ 0) :
    ∀ (b : Bool) (c : C),
      (∏ i, lo ⟨c, i⟩) ≤ ∏ i, (x ⟨(b, some c), i⟩ : ℕ) ∧
      (∏ i, (x ⟨(b, some c), i⟩ : ℕ)) ≤ ∏ i, hi ⟨c, i⟩ := by
  intro b c
  have hs (i : Fin (s c)) : lo ⟨c, i⟩ ≤ (x ⟨(b, some c), i⟩ : ℕ) ∧
      (x ⟨(b, some c), i⟩ : ℕ) ≤ hi ⟨c, i⟩ := by
    apply hcell
    have hp := primeSubsetPrior_support P _ (x ⟨(b, some c), i⟩)
      ((Finset.prod_ne_zero_iff.mp hx) ⟨(b, some c), i⟩ (Finset.mem_univ _))
    simpa only [initialWordTuple_cell_set] using hp
  exact ⟨Finset.prod_le_prod (fun i _ => (hs i).1),
    Finset.prod_le_prod (fun i _ => (hs i).2)⟩

theorem initialWordPrior_atomIntervals_equiv {C : Type*} [Fintype C]
    (role : Bool × Option C → CopyScheduleRole)
    (k m j : ℕ) (s : C → ℕ) (cell : (Σ c, Fin (s c)) ≃ Fin m)
    (P : Finset ℕ) (Q : Fin k → Finset ℕ) (R : Fin m → Finset ℕ)
    (lo hi : (Σ c, Fin (s c)) → ℕ)
    (hcell : ∀ i q, q ∈ R (cell i) → lo i ≤ q ∧ q ≤ hi i)
    (x : (Σ v : Bool × Option C, Fin (initialWordSize k s v.2)) → P)
    (hx : (∏ i, primeSubsetPrior P
      (Fin.append (Fin.append Q R) (Fin.append Q R)
        (initialWordTupleEquiv k m s cell i)) (x i)) ≠ 0) :
    (∀ r ∈ atomIntervalRanges role
      (initialWordAtomLower j (fun c => ∏ i, lo ⟨c, i⟩))
      (initialWordAtomUpper j (fun c => ∏ i, hi ⟨c, i⟩)) 0,
      r.Holds (fun v => ∏ i, (x ⟨v.val, i⟩ : ℕ))) ↔
    ∀ r ∈ initialWordBinRanges role j,
      r.Holds (fun v => ∏ i, (x ⟨v.val, i⟩ : ℕ)) :=
  initialWordAtomIntervals_equiv role j _ _ _
    (initialWordPrior_cell_product_bounds k m s cell P Q R lo hi hcell x hx)

end Ostmann

end OAI

end
