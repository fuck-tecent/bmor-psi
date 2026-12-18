import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityDetectorDyadicCover
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterFullPrimeCells
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PivotLossBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicInitialAmplitude
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedFinalComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicRepeatedMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialGapRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothGiantLiveSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CosecantRowSum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RichSubintervals
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ScaledWordLeaves
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RepeatRemovalAsymptotics
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ScheduledHistoryEmbedding
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeProductParameterBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialWordPriorIntervals
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ConstituentInvariantCharacter
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MixedExternalSupportedEnergy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedBulkCoordinates

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TailSieveMasks.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical

theorem tailDensityMask_nonempty {A : Set ℕ} (hA : A.Infinite) (N p : ℕ) (hp : 0 < p) :
    (tailDensityMask A N p).Nonempty :=
  (tailSupport_nonempty hA N p hp).image _

theorem tailDensityMask_eq_tailResidues (A : Set ℕ) (N p : ℕ) [NeZero p] (_hp : 0 < p) :
    (tailDensityMask A N p : Set (ZMod p)) = tailResidues A N p := by
  ext x
  constructor
  · intro hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hr).2
  · intro hx
    apply Finset.mem_image.mpr
    exact ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt x), by simpa⟩,
      ZMod.natCast_zmod_val x⟩

theorem negativeSummandTail_mem_mask_complement {A B : Set ℕ} (N lo hi p : ℕ) [NeZero p]
    (hp : 0 < p) (hdis : Disjoint (tailResidues A N p) (negTailResidues B N p))
    (hlo : N + p ≤ lo) {x : ℤ} (hx : x ∈ negativeSummandTail B lo hi) :
    (x : ZMod p) ∈ Finset.univ \ tailDensityMask A N p := by
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hbB, hblo, _⟩ := (mem_summandTail B lo hi b).mp hb
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro hm
  have hh : (-(b : ZMod p)) ∈ tailResidues A N p := by
    have he := tailDensityMask_eq_tailResidues A N p hp
    simp only [Int.cast_neg, Int.cast_natCast] at hm
    exact he ▸ hm
  exact Set.disjoint_left.mp hdis hh ⟨b, ⟨hbB, by omega⟩, rfl⟩

theorem tailDensityMask_complement_nonempty {A B : Set ℕ} (hB : B.Infinite)
    (N p : ℕ) [NeZero p] (hp : 0 < p)
    (hdis : Disjoint (tailResidues A N p) (negTailResidues B N p)) :
    (Finset.univ \ tailDensityMask A N p).Nonempty := by
  obtain ⟨x, hx, hlarge⟩ := hB.exists_gt (N + p)
  refine ⟨-(x : ZMod p), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  intro hm
  have hh : -(x : ZMod p) ∈ tailResidues A N p :=
    (tailDensityMask_eq_tailResidues A N p hp) ▸ hm
  exact Set.disjoint_left.mp hdis hh ⟨x, ⟨hx, hlarge⟩, rfl⟩

theorem tailDensityMask_card_lt {A B : Set ℕ} (hB : B.Infinite)
    (N p : ℕ) [NeZero p] (hp : 0 < p)
    (hdis : Disjoint (tailResidues A N p) (negTailResidues B N p)) :
    (tailDensityMask A N p).card < p := by
  have ht := Finset.card_pos.mpr (tailDensityMask_complement_nonempty hB N p hp hdis)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card] at ht
  omega

theorem tailDensityMask_ratio {A : Set ℕ} (hA : A.Infinite) (N p : ℕ) (hp : 0 < p) :
    (p : ℝ) / (tailDensityMask A N p).card - 1 =
      ((Finset.range p \ tailSupport A N p).card : ℝ) / (tailSupport A N p).card := by
  rw [tailDensityMask_card]
  have hs : (tailSupport A N p).card ≠ 0 :=
    (Finset.card_pos.mpr (tailSupport_nonempty hA N p hp)).ne'
  have hsum := tailSupport_card_add_complement A N p
  have hsum' : ((tailSupport A N p).card : ℝ) +
      (Finset.range p \ tailSupport A N p).card = p := by exact_mod_cast hsum
  apply (eq_div_iff (by exact_mod_cast hs)).mpr
  field_simp
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TailFourierMass.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

noncomputable def tailFourierMass (A : Set ℕ) (N p : ℕ) : ℝ :=
  if h : p = 0 then 0 else
    letI : NeZero p := ⟨h⟩
    (p : ℝ)⁻¹ * ∑ b, ‖normalizedResidueTransform (tailDensityMask A N p) b‖

theorem tailFourierMass_eq (A : Set ℕ) (N p : ℕ) [NeZero p] :
    tailFourierMass A N p =
      (p : ℝ)⁻¹ * ∑ b, ‖normalizedResidueTransform (tailDensityMask A N p) b‖ := by
  simp only [tailFourierMass, dite_eq_right (NeZero.ne p)]

theorem tailDensityMask_balanced_iff (A : Set ℕ) (N p : ℕ) (hp : 0 < p) :
    ((1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A N p) ∧
      residueDensity (tailDensityMask A N p) ≤ 2 / 3) ↔
    ((p : ℝ) / 3 ≤ (tailSupport A N p).card ∧
      ((tailSupport A N p).card : ℝ) ≤ 2 * p / 3) := by
  unfold residueDensity
  rw [tailDensityMask_card]
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  constructor
  · rintro ⟨hl, hu⟩
    rw [le_div_iff₀ hp'] at hl
    rw [div_le_iff₀ hp'] at hu
    constructor <;> linarith
  · rintro ⟨hl, hu⟩
    constructor
    · apply (le_div_iff₀ hp').mpr
      linarith
    · apply (div_le_iff₀ hp').mpr
      linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedInitialCells.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem EventuallyPrimeSumset.selected_initial_cells_at
    (P0 : PublishedProgressionInput) (hsize : PublishedSummandSizeBound)
    {A B : Set ℕ} (h : EventuallyPrimeSumset A B) (hA : A.Infinite) (hB : B.Infinite)
    (N : ℕ) (hN : ∀ p, p.Prime → Disjoint (tailResidues A N p) (negTailResidues B N p))
    (C : ℝ) (hM : MertensLowerBound C) :
    ∃ a : ℝ, 0 < a ∧ ∀ k : ℕ, 2 ≤ k →
      ∀ Bs BD Bz : ℝ, 0 ≤ Bs → 0 ≤ BD → 0 ≤ Bz →
      ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ,
      Real.exp ((4 / 100 : ℝ) * L) ≤ Y → Y ≤ Real.exp L →
      ∀ hi : ℕ, (hi : ℝ) = Real.exp Y →
      ∀ lo G : ℝ,
      2 * lo + 2 ^ (k + 1) * (12 * Real.exp ((1 / 100 : ℝ) * L)) ≤ Y →
      Y ≤ 2 * lo + 2 ^ (k + 1) * (12 * Real.exp ((1 / 100 : ℝ) * L)) + 1 →
      lo - 2 ≤ G → G ≤ lo - 2 + 12 * Real.exp ((1 / 100 : ℝ) * L) →
      ∀ cb cd : ℤ,
      cb ∈ Finset.Icc (0 : ℤ)
        ⌈(spectatorBulkCount k L / 2 : ℕ) * Real.exp ((6 / 1000 : ℝ) * L)⌉₊ →
      cd ∈ Finset.Icc (0 : ℤ)
        ⌈(spectatorBulkCount k L / 2 : ℕ) * Real.exp ((6 / 10000 : ℝ) * L)⌉₊ →
      ∀ D : Finset ℕ, (D.card : ℝ) ≤ Real.exp L →
      let J := movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD Bz L)
      ∃ top : ℕ, ∃ centers : List ℕ,
        SelectedSmallTailCell A B N a C L Y hi D ((J - 2 * cb) / 6) top ∧
        List.Forall₂ (fun j w => SelectedSmallTailCell A B N a C L Y hi D (w / 4) j)
          centers (movingCompensationTargets J (movingCompensationGaps k BD Bz L)) ∧
        centers.length = k ∧
        |2 * (G + cb + cd + 3 * top +
            2 * (centers.map (fun j : ℕ => (j : ℝ))).sum) -
              (Y + spectatorBaseGap Bs ((k : ℝ) ^ 4) (spectatorBulkCount k L))| ≤
          (6 + 4 * k) * (64 * tailDefectBudget a C Y + 1) := by
  obtain ⟨a, ha, hcells⟩ := h.selected_compensation_cells_at P0 hsize hA hB N hN C hM
  refine ⟨a, ha, ?_⟩
  intro k hk Bs BD Bz hBs hBD hBz
  filter_upwards [hcells k (by omega) BD Bz hBD hBz,
    eventual_initial_protected_target k hk Bs BD Bz hBs hBD hBz] with L hcells htarget
  intro Y hYlo hYhi hi hhi lo G hYlo' hYhi' hGlo hGhi cb cd hcb hcd D hD J
  obtain ⟨hJlo, hJhi, hcb0, hcbJ⟩ := htarget cb cd hcb hcd lo G Y hYlo' hYhi' hGlo hGhi
  obtain ⟨top, centers, htop, hcenters⟩ :=
    hcells Y hYlo hYhi hi hhi J (2 * cb) hJlo hJhi hcb0 hcbJ D hD
  refine ⟨top, centers, htop, hcenters, ?_, ?_⟩
  · simpa only [movingCompensationTargets_length, movingCompensationGaps_length]
      using hcenters.length_eq
  · exact selected_initial_total_error k htop hcenters

theorem SelectedSmallTailCell.prior_data
    {A B : Set ℕ} {N hi j : ℕ} {a C L Y target : ℝ} {D : Finset ℕ}
    (h : SelectedSmallTailCell A B N a C L Y hi D target j)
    (P : Finset ℕ) (hQP : selectedTailCellPrimes A B N Y hi D j ⊆ P) :
    let Q := selectedTailCellPrimes A B N Y hi D j
    (∑ p : P, primeSubsetPrior P Q p) = 1 ∧
    (∀ p : P, 0 ≤ primeSubsetPrior P Q p ∧
      (p : ℝ) * primeSubsetPrior P Q p ≤ Real.exp (2 * L)) ∧
    (∀ p : P, primeSubsetPrior P Q p ≠ 0 →
      (1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A N p) ∧
        residueDensity (tailDensityMask A N p) ≤ 2 / 3) := by
  intro Q
  obtain ⟨_, _, _, _, hpos, hinv, hsupport⟩ := h
  refine ⟨primeSubsetPrior_mass P Q hQP hpos.ne', ?_, ?_⟩
  · intro p
    refine ⟨primeSubsetPrior_nonneg P Q p, ?_⟩
    by_cases hp : (p : ℕ) ∈ Q
    · have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hsupport p hp).1.ne_zero
      calc
        _ ≤ (p : ℝ) * ((∑ q ∈ Q, (q : ℝ)⁻¹)⁻¹ * (p : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left (primeSubsetPrior_atom P Q p) (Nat.cast_nonneg _)
        _ = (∑ q ∈ Q, (q : ℝ)⁻¹)⁻¹ := by field_simp
        _ ≤ _ := hinv
    · simp only [primeSubsetPrior, hp, ite_false, mul_zero]
      positivity
  · intro p hp
    have hs := hsupport p (primeSubsetPrior_support P Q p hp)
    exact (tailDensityMask_balanced_iff A N p hs.1.pos).mpr ⟨hs.2.2.2.1, hs.2.2.2.2⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialCellPriors.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

noncomputable def initialRegularPrimeRange (L : ℝ) : Finset ℕ :=
  Nat.primesLE ⌊Real.exp (Real.exp ((11 / 1000 : ℝ) * L))⌋₊

theorem initialRegularPrimeRange_prime (L : ℝ) (p : ℕ)
    (hp : p ∈ initialRegularPrimeRange L) : p.Prime := Nat.prime_of_mem_primesLE hp

theorem mem_initialRegularPrimeRange (L : ℝ) (p : ℕ) (hp : p.Prime)
    (hbound : (p : ℝ) ≤ Real.exp (Real.exp ((11 / 1000 : ℝ) * L))) :
    p ∈ initialRegularPrimeRange L := Nat.mem_primesLE.mpr ⟨Nat.le_floor hbound, hp⟩

theorem initial_broad_cell_subset (L α β : ℝ) (hL : 0 ≤ L) (hβ : β ≤ 11 / 1000)
    (D : Finset ℕ) :
    primeLogCellSet 1 0 (Real.exp (α * L)) (Real.exp (β * L)) \ D ⊆
      initialRegularPrimeRange L := by
  intro p hp
  obtain ⟨hprime, _, _, hlog⟩ := mem_primeLogCellSet_iff.mp (Finset.mem_sdiff.mp hp).1
  apply mem_initialRegularPrimeRange L p hprime
  apply ((Real.log_le_iff_le_exp (by exact_mod_cast hprime.pos)).mp hlog).trans
  exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hβ hL))

theorem SelectedSmallTailCell.subset_initialRegularPrimeRange
    {A B : Set ℕ} {N hi j : ℕ} {a C L Y target : ℝ} {D : Finset ℕ}
    (h : SelectedSmallTailCell A B N a C L Y hi D target j) :
    selectedTailCellPrimes A B N Y hi D j ⊆ initialRegularPrimeRange L := by
  intro p hp
  obtain ⟨_, _, hindex, _, _, _, hsupport⟩ := h
  have hs := hsupport p hp
  apply mem_initialRegularPrimeRange L p hs.1
  exact hs.2.2.1.trans (Real.exp_le_exp.mpr hindex)

theorem initialSmallCellList_property (top : ℕ) (centers : List ℕ) (P : ℕ → Prop)
    (htop : P top) (hcenters : ∀ j ∈ centers, P j) :
    ∀ j ∈ initialSmallCellList top centers, P j := by
  intro j hj
  simp only [initialSmallCellList, List.mem_append, List.mem_replicate, List.mem_flatMap] at hj
  rcases hj with ⟨_, rfl⟩ | ⟨w, hw, hjw⟩
  · exact htop
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hjw
    rcases hjw with rfl | rfl <;> exact hcenters _ hw

theorem initial_selected_cells_valid
    {A B : Set ℕ} {N hi top : ℕ} {a C L Y target : ℝ} {D : Finset ℕ}
    {centers : List ℕ} {targets : List ℝ}
    (htop : SelectedSmallTailCell A B N a C L Y hi D target top)
    (hcenters : List.Forall₂
      (fun j w => SelectedSmallTailCell A B N a C L Y hi D (w / 4) j) centers targets) :
    ∀ j ∈ initialSmallCellList top centers,
      ∃ t, SelectedSmallTailCell A B N a C L Y hi D t j := by
  refine initialSmallCellList_property top centers
    (fun j => ∃ t, SelectedSmallTailCell A B N a C L Y hi D t j) ⟨target, htop⟩ ?_
  induction hcenters with
  | nil => simp
  | @cons j w js ws hj hrest ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨w / 4, hj⟩
    · exact ih i hi


theorem initial_selected_cells_balanced_mass
    {A B : Set ℕ} {N hi top : ℕ} {a C L Y target : ℝ} {D : Finset ℕ}
    {centers : List ℕ} {targets : List ℝ}
    (htop : SelectedSmallTailCell A B N a C L Y hi D target top)
    (hcenters : List.Forall₂
      (fun j w => SelectedSmallTailCell A B N a C L Y hi D (w / 4) j) centers targets)
    (P : Finset ℕ) (hsmallP : initialRegularPrimeRange L ⊆ P)
    (b d m : ℕ) (Qb Qd : Finset ℕ) (cb cd : ℝ)
    (hb : Real.exp (-(Real.log 2 + 2) * m) ≤
      ∑ x ∈ balancedTupleSet b (fun _ (p : P) =>
        (1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A N p) ∧
          residueDensity (tailDensityMask A N p) ≤ 2 / 3),
        productPrior (fun _ => primeSubsetPrior P Qb) x *
          initialLogSumWeight (fun p : P => (p : ℕ)) cb x)
    (hd : Real.exp (-(Real.log 2 + 2) * m) ≤
      ∑ x ∈ balancedTupleSet d (fun _ (p : P) =>
        (1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A N p) ∧
          residueDensity (tailDensityMask A N p) ≤ 2 / 3),
        productPrior (fun _ => primeSubsetPrior P Qd) x *
          initialLogSumWeight (fun p : P => (p : ℕ)) cd x) :
    let cells := initialSmallCellList top centers
    let μc := fun i : Fin cells.length => primeSubsetPrior P
      (selectedTailCellPrimes A B N Y hi D (cells.get i))
    let good := fun p : P => (1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A N p) ∧
      residueDensity (tailDensityMask A N p) ≤ 2 / 3
    Real.exp (-(2 * (Real.log 2 + 2)) * m) ≤
      ∑ x ∈ balancedTupleSet (b + (d + cells.length)) (fun _ p => good p),
        productPrior (Fin.append (fun _ : Fin b => primeSubsetPrior P Qb)
          (Fin.append (fun _ : Fin d => primeSubsetPrior P Qd) μc)) x *
            (initialLogSumWeight (fun p : P => (p : ℕ)) cb (fun i => x (i.castAdd (d + cells.length)))) *
              initialLogSumWeight (fun p : P => (p : ℕ)) cd
                (fun i => x ((i.castAdd cells.length).natAdd b)) := by
  intro cells μc good
  have hc (i : Fin cells.length) :=
    initial_selected_cells_valid htop hcenters _ (List.get_mem cells i)
  have hdata (i : Fin cells.length) :=
    (hc i).choose_spec.prior_data P ((hc i).choose_spec.subset_initialRegularPrimeRange.trans hsmallP)
  have he : Fin.append (fun _ : Fin b => good) (Fin.append (fun _ : Fin d => good)
      (fun _ : Fin cells.length => good)) = (fun _ => good) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
    · refine Fin.addCases (fun t => ?_) (fun t => ?_) j
      · simp only [Fin.append_right, Fin.append_left]
      · simp only [Fin.append_right]
  have hh := initial_balanced_cell_mass_at P b d cells.length m
    (fun _ => primeSubsetPrior P Qb) (fun _ => primeSubsetPrior P Qd) μc
    (fun _ p => good p) (fun _ p => good p) (fun _ p => good p) cb cd hb hd
    (fun i => (hdata i).1) (fun i p hp => (hdata i).2.2 p hp)
  simpa only [he, mul_assoc] using hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedInitialPriorBounds.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

noncomputable def selectedInitialHalfPrior (P : Finset ℕ) (A B : Set ℕ)
    (N hi : ℕ) (Y G : ℝ) (D Qb Qd : Finset ℕ) (b d top : ℕ)
    (centers : List ℕ) : Fin ((b + (d + (initialSmallCellList top centers).length)) + 1) → P → ℝ :=
  Fin.cons (smoothGiantPrior P logCellProfile G)
    (Fin.append (fun _ : Fin b => primeSubsetPrior P Qb)
      (Fin.append (fun _ : Fin d => primeSubsetPrior P Qd)
        (fun i => primeSubsetPrior P (selectedTailCellPrimes A B N Y hi D
          ((initialSmallCellList top centers).get i)))))

theorem selected_initial_prior_bounds
    {A B : Set ℕ} {N hi top : ℕ} {a C L Y G target g a₀ : ℝ}
    {D Qb Qd : Finset ℕ} {centers : List ℕ} {targets : List ℝ}
    (htop : SelectedSmallTailCell A B N a C L Y hi D target top)
    (hcenters : List.Forall₂
      (fun j w => SelectedSmallTailCell A B N a C L Y hi D (w / 4) j) centers targets)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hsmall : initialRegularPrimeRange L ⊆ P) (hgiant : smoothGiantPrimeRange G ⊆ P)
    (hmass : 0 < smoothGiantMass (smoothGiantPrimeRange G) logCellProfile G)
    (hnorm : smoothGiantLogNormalizer (smoothGiantPrimeRange G) logCellProfile G ≤ g * L)
    (hbmass : ∑ p : P, primeSubsetPrior P Qb p = 1)
    (hdmass : ∑ p : P, primeSubsetPrior P Qd p = 1)
    (hpoint : ∀ p : P, (p : ℝ) * primeSubsetPrior P Qb p ≤ (a₀ * L)⁻¹ ∧
      (p : ℝ) * primeSubsetPrior P Qd p ≤ (a₀ * L)⁻¹)
    (b d : ℕ) :
    let ν := selectedInitialHalfPrior P A B N hi Y G D Qb Qd b d top centers
    (∀ i p, 0 ≤ ν i p) ∧ (∀ i, ∑ p : P, ν i p = 1) ∧
    (∀ i (p : P), (p : ℝ) * ν i p ≤
      initialHalfNormalizer b d (initialSmallCellList top centers).length a₀ L g i) := by
  intro ν
  have hc (i : Fin (initialSmallCellList top centers).length) :=
    initial_selected_cells_valid htop hcenters _
      (List.get_mem (initialSmallCellList top centers) i)
  have hdata (i : Fin (initialSmallCellList top centers).length) :=
    (hc i).choose_spec.prior_data P
      ((hc i).choose_spec.subset_initialRegularPrimeRange.trans hsmall)
  have he := smoothGiantMass_ambient P hP logCellProfile G logCellProfile_zero_outside hgiant
  have hgmass : ∑ p : P, smoothGiantPrior P logCellProfile G p = 1 :=
    smoothGiantPrior_mass P logCellProfile G (he.symm ▸ hmass)
  have hgnorm : smoothGiantLogNormalizer P logCellProfile G ≤ g * L := by
    simpa only [smoothGiantLogNormalizer, he] using hnorm
  refine ⟨?_, ?_, ?_⟩
  · intro i p
    refine Fin.cases (smoothGiantPrior_nonneg P logCellProfile G logCellProfile_nonneg p)
      (fun j => ?_) i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa only [ν, selectedInitialHalfPrior, Fin.cons_succ, Fin.append_left] using
        primeSubsetPrior_nonneg P Qb p
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simpa only [ν, selectedInitialHalfPrior, Fin.cons_succ, Fin.append_right,
          Fin.append_left] using primeSubsetPrior_nonneg P Qd p
      · simpa only [ν, selectedInitialHalfPrior, Fin.cons_succ, Fin.append_right] using
          ((hdata j).2.1 p).1
  · intro i
    refine Fin.cases hgmass (fun j => ?_) i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa only [ν, selectedInitialHalfPrior, Fin.cons_succ, Fin.append_left] using hbmass
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simpa only [ν, selectedInitialHalfPrior, Fin.cons_succ, Fin.append_right,
          Fin.append_left] using hdmass
      · simpa only [ν, selectedInitialHalfPrior, Fin.cons_succ, Fin.append_right] using
          (hdata j).1
  · apply initialHalfNormalizer_prime_bound
    · intro p
      rw [smoothGiantPrior_cancel_prime P hP]
      exact (mul_le_of_le_one_right (Real.exp_nonneg _) (logCellProfile_le_one _)).trans
        (Real.exp_le_exp.mpr hgnorm)
    · intro _ p
      exact (hpoint p).1
    · intro _ p
      exact (hpoint p).2
    · intro i p
      exact (hdata i).2.1 p |>.2

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedInitialPrimeLower.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical

theorem initial_selected_centers_lower
    {A B : Set ℕ} {N hi top : ℕ} {a C L Y target H : ℝ}
    {D : Finset ℕ} {centers : List ℕ} {targets : List ℝ}
    (htop : SelectedSmallTailCell A B N a C L Y hi D target top)
    (hcenters : List.Forall₂
      (fun j w => SelectedSmallTailCell A B N a C L Y hi D (w / 4) j) centers targets)
    (hHtop : H ≤ target) (hHcenters : ∀ w ∈ targets, H ≤ w / 4) :
    ∀ j ∈ initialSmallCellList top centers, H ≤ (j : ℝ) := by
  apply initialSmallCellList_property top centers (fun j => H ≤ (j : ℝ))
    (hHtop.trans htop.1)
  induction hcenters with
  | nil => simp
  | @cons j w js ws hj hrest ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact (hHcenters w (by simp)).trans hj.1
    · exact ih (fun v hv => hHcenters v (by simp [hv])) i hi

theorem selected_initial_prior_lower
    {A B : Set ℕ} {N hi top : ℕ} {a C L Y G target H : ℝ}
    {D Qb Qd : Finset ℕ} {centers : List ℕ} {targets : List ℝ}
    (htop : SelectedSmallTailCell A B N a C L Y hi D target top)
    (hcenters : List.Forall₂
      (fun j w => SelectedSmallTailCell A B N a C L Y hi D (w / 4) j) centers targets)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (b d : ℕ)
    (hG : H + 1 ≤ G) (hb : ∀ p ∈ Qb, Real.exp H ≤ (p : ℝ))
    (hd : ∀ p ∈ Qd, Real.exp H ≤ (p : ℝ))
    (hc : ∀ j ∈ initialSmallCellList top centers, H ≤ (j : ℝ)) :
    ∀ i (p : P), selectedInitialHalfPrior P A B N hi Y G D Qb Qd b d top centers i p ≠ 0 →
      Real.exp H ≤ (p : ℝ) := by
  have hcell (i : Fin (initialSmallCellList top centers).length) (p : P)
      (hp : primeSubsetPrior P (selectedTailCellPrimes A B N Y hi D
        ((initialSmallCellList top centers).get i)) p ≠ 0) : Real.exp H ≤ (p : ℝ) := by
    obtain ⟨t, ht⟩ := initial_selected_cells_valid htop hcenters _
      (List.get_mem (initialSmallCellList top centers) i)
    have hs := ht.2.2.2.2.2.2 p (primeSubsetPrior_support P _ p hp)
    exact (Real.exp_le_exp.mpr (hc _ (List.get_mem _ i))).trans hs.2.1.le
  intro i p
  refine Fin.cases ?_ (fun j => ?_) i
  · intro hp
    have hs := smoothGiantPrior_active_bounds P hP logCellProfile G
      logCellProfile_zero_outside p hp
    exact (Real.exp_le_exp.mpr (by linarith : H ≤ G - 1)).trans hs.1.le
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [selectedInitialHalfPrior, Fin.cons_succ, Fin.append_left]
      exact fun hp => hb p (primeSubsetPrior_support P Qb p hp)
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp only [selectedInitialHalfPrior, Fin.cons_succ, Fin.append_right, Fin.append_left]
        exact fun hp => hd p (primeSubsetPrior_support P Qd p hp)
      · simpa only [selectedInitialHalfPrior, Fin.cons_succ, Fin.append_right] using hcell j p

theorem eventual_initial_selected_centers_lower (k : ℕ) (hk : 2 ≤ k)
    (Bs BD Bz : ℝ) (hBs : 0 ≤ Bs) (hBD : 0 ≤ BD) (hBz : 0 ≤ Bz) :
    ∀ᶠ L : ℝ in atTop, ∀ {A B : Set ℕ} {N hi top : ℕ} {a C Y G lo : ℝ}
      {D : Finset ℕ} {centers : List ℕ} (cb cd : ℤ),
      cb ∈ Finset.Icc (0 : ℤ)
        ⌈(spectatorBulkCount k L / 2 : ℕ) * Real.exp ((6 / 1000 : ℝ) * L)⌉₊ →
      cd ∈ Finset.Icc (0 : ℤ)
        ⌈(spectatorBulkCount k L / 2 : ℕ) * Real.exp ((6 / 10000 : ℝ) * L)⌉₊ →
      2 * lo + 2 ^ (k + 1) * (12 * Real.exp ((1 / 100 : ℝ) * L)) ≤ Y →
      Y ≤ 2 * lo + 2 ^ (k + 1) * (12 * Real.exp ((1 / 100 : ℝ) * L)) + 1 →
      lo - 2 ≤ G → G ≤ lo - 2 + 12 * Real.exp ((1 / 100 : ℝ) * L) →
      SelectedSmallTailCell A B N a C L Y hi D
        ((movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD Bz L) - 2 * cb) / 6) top →
      List.Forall₂ (fun j w => SelectedSmallTailCell A B N a C L Y hi D (w / 4) j)
        centers (movingCompensationTargets
          (movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD Bz L))
          (movingCompensationGaps k BD Bz L)) →
      ∀ j ∈ initialSmallCellList top centers, Real.exp ((1 / 100 : ℝ) * L) ≤ (j : ℝ) := by
  filter_upwards [eventual_initial_protected_target k hk Bs BD Bz hBs hBD hBz,
    eventual_protected_cell_target_range,
    eventual_prescribed_compensation_range k (by omega) BD Bz hBD hBz]
    with L hprotected htopRange hcompRange
  intro A B N hi top a C Y G lo D centers cb cd hcb hcd hYlo hYhi hGlo hGhi htop hcenters
  obtain ⟨hJlo, hJhi, hcb0, hcbJ⟩ := hprotected cb cd hcb hcd lo G Y hYlo hYhi hGlo hGhi
  apply initial_selected_centers_lower htop hcenters
    (htopRange _ _ hJlo hJhi hcb0 hcbJ).1
  intro w hw
  exact (hcompRange _ hJlo hJhi w hw).1

theorem eventual_selected_initial_prime_lower (k : ℕ) (hk : 2 ≤ k)
    (Bs BD Bz : ℝ) (hBs : 0 ≤ Bs) (hBD : 0 ≤ BD) (hBz : 0 ≤ Bz) :
    ∀ᶠ L : ℝ in atTop, ∀ {A B : Set ℕ} {N hi top : ℕ} {a C Y G lo : ℝ}
      {D Qd : Finset ℕ} {centers : List ℕ} (cb cd : ℤ),
      cb ∈ Finset.Icc (0 : ℤ)
        ⌈(spectatorBulkCount k L / 2 : ℕ) * Real.exp ((6 / 1000 : ℝ) * L)⌉₊ →
      cd ∈ Finset.Icc (0 : ℤ)
        ⌈(spectatorBulkCount k L / 2 : ℕ) * Real.exp ((6 / 10000 : ℝ) * L)⌉₊ →
      2 * lo + 2 ^ (k + 1) * (12 * Real.exp ((1 / 100 : ℝ) * L)) ≤ Y →
      Y ≤ 2 * lo + 2 ^ (k + 1) * (12 * Real.exp ((1 / 100 : ℝ) * L)) + 1 →
      Real.exp ((1 / 20 : ℝ) * L) ≤ lo →
      lo - 2 ≤ G → G ≤ lo - 2 + 12 * Real.exp ((1 / 100 : ℝ) * L) →
      Qd ⊆ primeLogCellSet 1 0 (Real.exp ((4 / 10000 : ℝ) * L))
        (Real.exp ((6 / 10000 : ℝ) * L)) \ D →
      SelectedSmallTailCell A B N a C L Y hi D
        ((movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD Bz L) - 2 * cb) / 6) top →
      List.Forall₂ (fun j w => SelectedSmallTailCell A B N a C L Y hi D (w / 4) j)
        centers (movingCompensationTargets
          (movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD Bz L))
          (movingCompensationGaps k BD Bz L)) →
      ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) → ∀ b d : ℕ,
      let Qb := primeLogCellSet 1 0 (Real.exp ((4 / 1000 : ℝ) * L))
        (Real.exp ((6 / 1000 : ℝ) * L)) \ D
      ∀ i (p : P), selectedInitialHalfPrior P A B N hi Y G D Qb Qd b d top centers i p ≠ 0 →
        Real.exp (Real.exp ((4 / 10000 : ℝ) * L)) ≤ (p : ℝ) := by
  have ht : Tendsto (fun L : ℝ => Real.exp (((1 / 20 : ℝ) - 4 / 10000) * L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))
  filter_upwards [eventual_initial_selected_centers_lower k hk Bs BD Bz hBs hBD hBz,
    ht.eventually (eventually_ge_atTop (4 : ℝ)), eventually_ge_atTop (0 : ℝ)]
    with L hcentersLower hratio hL
  intro A B N hi top a C Y G lo D Qd centers cb cd hcb hcd hYlo hYhi hlo hGlo hGhi
    hQd htop hcenters P hP b d Qb
  have hr := mul_le_mul_of_nonneg_right hratio
    (Real.exp_nonneg ((4 / 10000 : ℝ) * L))
  rw [← Real.exp_add] at hr
  have he : ((1 / 20 : ℝ) - 4 / 10000) * L + (4 / 10000) * L = (1 / 20) * L := by ring
  rw [he] at hr
  have hsmall : 1 ≤ Real.exp ((4 / 10000 : ℝ) * L) := Real.one_le_exp (by positivity)
  have hG : Real.exp ((4 / 10000 : ℝ) * L) + 1 ≤ G := by linarith
  apply selected_initial_prior_lower htop hcenters P hP b d hG
  · intro p hp
    have hs := mem_primeLogCellSet_iff.mp (Finset.mem_sdiff.mp hp).1
    have hh := (Real.lt_log_iff_exp_lt (by exact_mod_cast hs.1.pos)).mp hs.2.2.1
    exact (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by linarith))).trans hh.le
  · intro p hp
    have hs := mem_primeLogCellSet_iff.mp (Finset.mem_sdiff.mp (hQd hp)).1
    exact ((Real.lt_log_iff_exp_lt (by exact_mod_cast hs.1.pos)).mp hs.2.2.1).le
  · intro j hj
    exact (Real.exp_le_exp.mpr (by linarith : (4 / 10000 : ℝ) * L ≤ (1 / 100) * L)).trans
      (hcentersLower cb cd hcb hcd hYlo hYhi hGlo hGhi htop hcenters j hj)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeLogLogIntervalMass.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem prime_loglog_unit_mass_upper {C : ℝ} (hM : MertensEstimate C)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (a : ℝ) (ha : max C 0 ≤ a) :
    weightedIntervalMass P (fun p => Real.log (Real.log p)) (fun p => (p : ℝ)⁻¹)
      a (a + 1) ≤ Real.exp 1 + 1 := by
  let S := P.filter (fun p : ℕ => a < Real.log (Real.log (p : ℝ)) ∧
    Real.log (Real.log (p : ℝ)) ≤ a + 1)
  let Q := ⌊Real.exp (Real.exp (a + 1))⌋₊
  have hQ : 1 ≤ Q := (Nat.one_le_floor_iff _).mpr (Real.one_le_exp (Real.exp_nonneg _))
  have hsub : S ⊆ Nat.primesLE Q := by
    intro p hp
    obtain ⟨hp, hlo, hhi⟩ := Finset.mem_filter.mp hp
    have hprime := hP p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hprime.one_lt)
    have hlogup : Real.log p ≤ Real.exp (a + 1) := (Real.log_le_iff_le_exp hlog).mp hhi
    have hpup : (p : ℝ) ≤ Real.exp (Real.exp (a + 1)) :=
      (Real.log_le_iff_le_exp hp0).mp hlogup
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hpup, hprime⟩
  have hlogQ : Real.log (Q : ℝ) ≤ Real.exp (a + 1) := by
    have hQpos : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
    have h := Real.log_le_log hQpos (Nat.floor_le (Real.exp_nonneg (Real.exp (a + 1))))
    simpa only [Real.log_exp] using h
  have hweight : (∑ p ∈ S, Real.log (p : ℝ) / p) ≤ Real.exp (a + 1) + C := by
    apply le_trans _ ((hM.upper Q hQ).trans (by linarith : Real.log Q + C ≤ Real.exp (a + 1) + C))
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p _ _
    exact div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  have hmul : Real.exp a * (∑ p ∈ S, (p : ℝ)⁻¹) ≤
      ∑ p ∈ S, Real.log (p : ℝ) / p := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hp, hlo, _⟩ := Finset.mem_filter.mp hp
    have hprime := hP p hp
    have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hprime.one_lt)
    have he : Real.exp a ≤ Real.log (p : ℝ) :=
      ((Real.lt_log_iff_exp_lt hlog).mp hlo).le
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (p : ℝ)⁻¹)
  have hC : C ≤ Real.exp a := by
    have hc := (le_max_left C 0).trans ha
    linarith [Real.add_one_le_exp a]
  change (∑ p ∈ S, (p : ℝ)⁻¹) ≤ _
  rw [Real.exp_add] at hweight
  nlinarith [Real.exp_pos a]

theorem prime_loglog_interval_mass_upper {C : ℝ} (hM : MertensEstimate C)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (a b : ℝ) (ha : max C 0 ≤ a) (hab : a ≤ b) :
    weightedIntervalMass P (fun p => Real.log (Real.log p)) (fun p => (p : ℝ)⁻¹)
      a b ≤ (Real.exp 1 + 1) * (b - a + 1) := by
  let φ := weightedCDF P (fun p => Real.log (Real.log p)) (fun p => (p : ℝ)⁻¹)
  have hmono : Monotone φ := weightedCDF_mono _ _ _ (by intros; positivity)
  have h := cdf_interval_upper φ hmono (max C 0) (Real.exp 1 + 1) (by positivity)
    (by
      intro u hu
      rw [weightedCDF_sub _ _ _ u (u + 1) (by linarith)]
      exact prime_loglog_unit_mass_upper hM P hP u hu) a b ha hab
  rwa [weightedCDF_sub _ _ _ a b hab] at h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeRichBlock.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators


theorem exists_prime_rich_block {C : ℝ} (hMertens : MertensEstimate C)
    (M : ℕ) (hM : 0 < M) (d : ℝ) (hd : 0 < d) :
    ∃ H : ℕ, ∀ (K : ℕ), 1 ≤ K → ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
      ∀ a : ℝ, max C 0 ≤ a →
      d * (5 * K * (M : ℝ) ^ H) ≤
        weightedIntervalMass P (fun p => Real.log (Real.log p)) (fun p => (p : ℝ)⁻¹)
          a (a + 5 * K * (M : ℝ) ^ H) →
      ∃ (j : ℕ) (U : ℝ), j ≤ H ∧ a ≤ U ∧
        U + 5 * K * (M : ℝ) ^ j ≤ a + 5 * K * (M : ℝ) ^ H ∧
        ∀ u v : ℝ, U ≤ u → u ≤ v → v ≤ U + 5 * K * (M : ℝ) ^ j →
          4 * (5 * K * (M : ℝ) ^ j / M) ≤ v - u →
          (d / 4) * (v - u) ≤
            weightedIntervalMass P (fun p => Real.log (Real.log p))
              (fun p => (p : ℝ)⁻¹) u v := by
  let A := Real.exp 1 + 1
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hstep : 0 < d / (4 * M) := by positivity
  obtain ⟨H, hH⟩ := exists_nat_gt ((2 * A - d) / (d / (4 * M)))
  have hdepth : 2 * A < d + H * (d / (4 * M)) := by
    have h := (div_lt_iff₀ hstep).mp hH
    linarith
  refine ⟨H, ?_⟩
  intro K hK P hP a ha hroot
  let L := 5 * (K : ℝ) * (M : ℝ) ^ H
  let φ := weightedCDF P (fun p => Real.log (Real.log p)) (fun p => (p : ℝ)⁻¹)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hL : 0 < L := by dsimp [L]; positivity
  have hmono : Monotone φ := weightedCDF_mono _ _ _ (by intros; positivity)
  have hroot' : d ≤ (φ (a + L) - φ a) / L := by
    apply (le_div_iff₀ hL).mpr
    rw [weightedCDF_sub _ _ _ a (a + L) (by linarith)]
    exact hroot
  have hupper : ∀ w : List (Fin M), w.length ≤ H → intervalNodeDensity φ a L w ≤ 2 * A := by
    intro w hw
    have hwidth := intervalNode_width_pos hM a L hL w
    have hbound := intervalNode_bounds hM a L hL.le w
    have hwl := intervalNode_width_lower hM a L hL.le H w hw
    have he : L / (M : ℝ) ^ H = 5 * K := by dsimp [L]; field_simp
    rw [he] at hwl
    have hW1 : 1 ≤ (intervalNode a L w).2 := by
      have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
      linarith
    have hm := prime_loglog_interval_mass_upper hMertens P hP
      (intervalNode a L w).1 ((intervalNode a L w).1 + (intervalNode a L w).2)
      (ha.trans hbound.1) (by linarith)
    rw [intervalNodeDensity_weightedCDF hM P _ _ a L hL w]
    apply (div_le_iff₀ hwidth).mpr
    dsimp [A] at *
    nlinarith [Real.exp_pos 1]
  obtain ⟨w, hw, hgood⟩ := exists_rich_interval_node hM H φ a L d (2 * A)
    hL hd hroot' hupper hdepth
  let j := H - w.length
  have hpow : (M : ℝ) ^ H = (M : ℝ) ^ j * (M : ℝ) ^ w.length := by
    rw [← pow_add]
    congr 1
    dsimp [j]
    omega
  have hwidth : (intervalNode a L w).2 = 5 * K * (M : ℝ) ^ j := by
    rw [intervalNode_width hM]
    dsimp [L]
    rw [hpow]
    field_simp
  have hbound := intervalNode_bounds hM a L hL.le w
  refine ⟨j, (intervalNode a L w).1, Nat.sub_le _ _, hbound.1, ?_, ?_⟩
  · simpa only [hwidth] using hbound.2
  · intro u v hu huv hv hlong
    have hh := rich_interval_node_subinterval hM φ hmono a L (d / 2) hL (by positivity)
      w hgood u v hu huv (by rwa [hwidth]) (by rwa [hwidth])
    rw [weightedCDF_sub _ _ _ u v huv] at hh
    convert hh using 1; ring


theorem exists_rich_prime_subblock {C : ℝ} (hMertens : MertensEstimate C)
    (M : ℕ) (hM : 0 < M) (d : ℝ) (hd : 0 < d) :
    ∃ H : ℕ, ∀ (K : ℕ), 1 ≤ K → ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
      ∀ a L : ℝ, max C 0 ≤ a → 0 ≤ L →
      2 * (Real.exp 1 + 1) * (5 * K * (M : ℝ) ^ H + 1) < d * L →
      d * L ≤ weightedIntervalMass P (fun p => Real.log (Real.log p))
        (fun p => (p : ℝ)⁻¹) a (a + L) →
      ∃ (j : ℕ) (U : ℝ), j ≤ H ∧ a ≤ U ∧
        U + 5 * K * (M : ℝ) ^ j ≤ a + L ∧
        ∀ u v : ℝ, U ≤ u → u ≤ v → v ≤ U + 5 * K * (M : ℝ) ^ j →
          4 * (5 * K * (M : ℝ) ^ j / M) ≤ v - u →
          (d / 8) * (v - u) ≤
            weightedIntervalMass P (fun p => Real.log (Real.log p))
              (fun p => (p : ℝ)⁻¹) u v := by
  obtain ⟨H, hH⟩ := exists_prime_rich_block hMertens M hM (d / 2) (by positivity)
  refine ⟨H, ?_⟩
  intro K hK P hP a L ha hL hlarge hroot
  let B := 5 * (K : ℝ) * (M : ℝ) ^ H
  let φ := weightedCDF P (fun p => Real.log (Real.log p)) (fun p => (p : ℝ)⁻¹)
  have hB : 0 < B := by
    have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    dsimp [B]
    positivity
  have hroot' : d * L ≤ φ (a + L) - φ a := by
    rwa [weightedCDF_sub _ _ _ a (a + L) (by linarith)]
  obtain ⟨b, hab, hbL, hb⟩ := exists_dense_fixed_block φ a L B d (Real.exp 1 + 1)
    hL hB hd (by positivity)
    (by
      intro u v hu huv _
      rw [weightedCDF_sub _ _ _ u v huv]
      exact prime_loglog_interval_mass_upper hMertens P hP u v (ha.trans hu) huv)
    hroot' hlarge
  rw [weightedCDF_sub _ _ _ b (b + B) (by linarith)] at hb
  obtain ⟨j, U, hj, hbU, hUb, hgood⟩ := hH K hK P hP b (ha.trans hab) hb
  refine ⟨j, U, hj, hab.trans hbU, hUb.trans hbL, ?_⟩
  intro u v hu huv hv hlen
  have h := hgood u v hu huv hv hlen
  convert h using 1; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/RichGridShell.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem exists_rich_grid_shell (φ : ℝ → ℝ) (hmono : Monotone φ)
    (U A d u v : ℝ) (hA : 0 < A) (hd : 0 ≤ d) (hUu : U ≤ u)
    (hlen : 4 ≤ v - u) (hlarge : 8 * A ≤ d * (v - u))
    (hunit : ∀ a, U ≤ a → φ (a + 1) - φ a ≤ A)
    (hmass : d * (v - u) ≤ φ v - φ u) :
    ∃ n : ℕ, u ≤ U + n ∧ U + n + 1 ≤ v ∧
      d / 2 ≤ φ (U + n + 1) - φ (U + n) := by
  let j := ⌈u - U⌉₊
  let l := ⌊v - U⌋₊
  have huv : u ≤ v := by linarith
  have huj : u ≤ U + (j : ℝ) := by have := Nat.le_ceil (u - U); linarith
  have hju : U + (j : ℝ) < u + 1 := by
    have := Nat.ceil_lt_add_one (sub_nonneg.mpr hUu)
    change (j : ℝ) < u - U + 1 at this
    linarith
  have hlv : U + (l : ℝ) ≤ v := by
    have := Nat.floor_le (show 0 ≤ v - U by linarith)
    change (l : ℝ) ≤ v - U at this
    linarith
  have hvl : v < U + (l : ℝ) + 1 := by
    have := Nat.lt_floor_add_one (v - U)
    change v - U < (l : ℝ) + 1 at this
    linarith
  have hjl : j ≤ l := by
    by_contra! hbad
    have hbad' : (l : ℝ) + 1 ≤ j := by exact_mod_cast (Nat.succ_le_iff.mpr hbad)
    linarith
  have hleft : φ (U + j) - φ u ≤ A := by
    have h := hunit u hUu
    have hm := hmono hju.le
    linarith
  have hright : φ v - φ (U + l) ≤ A := by
    have h := hunit (U + l) (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have hm := hmono hvl.le
    linarith
  have hN : ((l - j : ℕ) : ℝ) ≤ v - u := by rw [Nat.cast_sub hjl]; linarith
  by_contra! hn
  have hsmall (i : ℕ) (hi : i ∈ Finset.range (l - j)) :
      φ (U + ((j + i : ℕ) : ℝ) + 1) - φ (U + ((j + i : ℕ) : ℝ)) ≤ d / 2 := by
    have hi' := Finset.mem_range.mp hi
    have hij : (j : ℝ) ≤ (j + i : ℕ) := by exact_mod_cast (Nat.le_add_right j i)
    have hil : ((j + i : ℕ) : ℝ) + 1 ≤ l := by
      exact_mod_cast (show j + i + 1 ≤ l by omega)
    exact (hn (j + i) (by linarith) (by linarith)).le
  have hsum := Finset.sum_le_sum hsmall
  have he : (∑ i ∈ Finset.range (l - j),
      (φ (U + ((j + i : ℕ) : ℝ) + 1) - φ (U + ((j + i : ℕ) : ℝ)))) =
        φ (U + l) - φ (U + j) := by
    have ht := Finset.sum_range_sub (fun i : ℕ => φ (U + ((j + i : ℕ) : ℝ))) (l - j)
    simpa only [Nat.add_sub_of_le hjl, Nat.add_zero, Nat.cast_add,
      Nat.cast_one, ← add_assoc] using ht
  rw [he] at hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  nlinarith


theorem exists_rich_prime_grid_block {C : ℝ} (hMertens : MertensEstimate C)
    (M : ℕ) (hM : 0 < M) (d ε : ℝ) (hd : 0 < d) (hε : 0 < ε)
    (hmesh : 20 ≤ ε * M) :
    ∃ H : ℕ, ∀ (K : ℕ), 1 ≤ K → 4 ≤ ε * K →
      64 * (Real.exp 1 + 1) ≤ d * ε * K →
      ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
      ∀ a L : ℝ, max C 0 ≤ a → 0 ≤ L →
      2 * (Real.exp 1 + 1) * (5 * K * (M : ℝ) ^ H + 1) < d * L →
      d * L ≤ weightedIntervalMass P (fun p => Real.log (Real.log p))
        (fun p => (p : ℝ)⁻¹) a (a + L) →
      ∃ (j : ℕ) (U : ℝ), j ≤ H ∧ a ≤ U ∧
        U + 5 * K * (M : ℝ) ^ j ≤ a + L ∧
        ∀ u v : ℝ, U ≤ u → v ≤ U + 5 * K * (M : ℝ) ^ j →
          ε * (K * (M : ℝ) ^ j) ≤ v - u →
          ∃ n : ℕ, u ≤ U + n ∧ U + n + 1 ≤ v ∧
            d / 16 ≤ weightedIntervalMass P (fun p => Real.log (Real.log p))
              (fun p => (p : ℝ)⁻¹) (U + n) (U + n + 1) := by
  obtain ⟨H, hH⟩ := exists_rich_prime_subblock hMertens M hM d hd
  refine ⟨H, ?_⟩
  intro K hK hKε hKA P hP a L ha hL hlarge hroot
  obtain ⟨j, U, hj, haU, hUL, hrich⟩ := hH K hK P hP a L ha hL hlarge hroot
  refine ⟨j, U, hj, haU, hUL, ?_⟩
  intro u v hUu hv hlen
  let k := (K : ℝ) * (M : ℝ) ^ j
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hk : (K : ℝ) ≤ k := by
    dsimp [k]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hM1)
  have hkpos : 0 < k := lt_of_lt_of_le (by exact_mod_cast (show 0 < K by omega)) hk
  have hlen4 : 4 ≤ v - u := hKε.trans ((mul_le_mul_of_nonneg_left hk hε.le).trans hlen)
  have hgrid : 4 * (5 * K * (M : ℝ) ^ j / M) ≤ v - u := by
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have h := mul_le_mul_of_nonneg_right hmesh hkpos.le
    have hdiv : 4 * (5 * k / M) ≤ ε * k := by
      rw [show 4 * (5 * k / M) = 20 * k / M by ring]
      apply (div_le_iff₀ hMr).mpr
      nlinarith only [h]
    convert hdiv.trans hlen using 1; dsimp [k]; ring
  have hm := hrich u v hUu (by linarith) hv hgrid
  let φ := weightedCDF P (fun p => Real.log (Real.log p)) (fun p => (p : ℝ)⁻¹)
  have hmono : Monotone φ := weightedCDF_mono _ _ _ (by intros; positivity)
  have hmass : (d / 8) * (v - u) ≤ φ v - φ u := by
    rwa [weightedCDF_sub _ _ _ u v (by linarith)]
  have hlarge' : 8 * (Real.exp 1 + 1) ≤ (d / 8) * (v - u) := by
    have h := mul_le_mul_of_nonneg_left hk (mul_nonneg hd.le hε.le)
    have h' := mul_le_mul_of_nonneg_left hlen hd.le
    nlinarith
  obtain ⟨n, hn, hnv, hnmass⟩ := exists_rich_grid_shell φ hmono U (Real.exp 1 + 1)
    (d / 8) u v (by positivity) (by positivity) hUu hlen4 hlarge'
    (by
      intro b hb
      rw [weightedCDF_sub _ _ _ b (b + 1) (by linarith)]
      exact prime_loglog_unit_mass_upper hMertens P hP b (ha.trans (haU.trans hb))) hmass
  refine ⟨n, hn, hnv, ?_⟩
  rw [weightedCDF_sub _ _ _ (U + n) (U + n + 1) (by linarith)] at hnmass
  convert hnmass using 1; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TargetPrimeWords.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators Classical

noncomputable def loglogShell (P : Finset ℕ) (u : ℝ) : Finset ℕ :=
  P.filter (fun p => u < Real.log (Real.log (p : ℝ)) ∧
    Real.log (Real.log (p : ℝ)) ≤ u + 1)

theorem loglogShell_mass (P : Finset ℕ) (u : ℝ) :
    (∑ p ∈ loglogShell P u, (p : ℝ)⁻¹) =
      weightedIntervalMass P (fun p => Real.log (Real.log (p : ℝ)))
        (fun p => (p : ℝ)⁻¹) u (u + 1) := rfl


theorem PublishedProgressionInput.target_prime_word
    (P0 : PublishedProgressionInput) (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ U : ℝ in atTop,
      ∀ (k : ℕ), 20000 ≤ k → C ≤ Real.exp ((k : ℝ) / 10000) →
      ∀ (τ : ℝ), 0 < τ → U ≤ Real.log τ →
      Real.log τ ≤ U + 2 * (k : ℝ) / 10000 →
      ∀ (P : Finset ℕ) (F : ℕ → ℂ), (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, ‖F p‖ ≤ 1) →
      (∀ u v : ℝ, U ≤ u → v ≤ U + 5 * k → (k : ℝ) / 10000 ≤ v - u →
        ∃ j : ℕ, u ≤ U + j ∧ U + j + 1 ≤ v ∧
          c ≤ ∑ p ∈ loglogShell P (U + j), (p : ℝ)⁻¹) →
      (∀ j : ℕ, j ≤ 5 * k → c ≤ ∑ p ∈ loglogShell P (U + j), (p : ℝ)⁻¹ →
        (∀ p ∈ loglogShell P (U + j),
          Real.log (p : ℝ) ≤ (1000 * (4 : ℝ) ^ k * τ) / 4) →
        δ * (∑ p ∈ loglogShell P (U + j), (p : ℝ)⁻¹) ≤
          ∑ p ∈ loglogShell P (U + j), (p : ℝ)⁻¹ * (F p).re) →
      ∀ T : ℝ, (2 : ℝ) ^ (k - 1) * τ / 4 ≤ T → T ≤ 600 * (4 : ℝ) ^ k * τ →
      ∃ (j n : ℕ) (w : List ℕ),
        j ≤ 5 * k ∧ c ≤ ∑ p ∈ loglogShell P (U + j), (p : ℝ)⁻¹ ∧
        Real.log T - 2 * (k : ℝ) / 10000 ≤ U + j ∧
        U + j + 1 ≤ Real.log T - (k : ℝ) / 10000 ∧
        w.length = n ∧
        (∀ h ∈ w,
          δ * c / (32 * Real.exp (U + j)) ≤
            finiteCellMass (loglogShell P (U + j)) primeLogIndex (fun p => (p : ℝ)⁻¹) h ∧
          (∑ p : loglogShell P (U + j), primeCellWordPrior _ h p) = 1 ∧
          δ / 2 ≤ (∑ p : loglogShell P (U + j),
            (primeCellWordPrior _ h p : ℂ) * F p).re) ∧
        |(w.sum : ℝ) - T| < 64 / (δ * c) ∧
        (n : ℝ) ≤ 256 / (δ * c) * Real.exp (2 * (k : ℝ) / 10000) := by
  obtain ⟨C, hC, hwords⟩ := P0.rich_shell_word_priors c δ hc hδ
  obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp hwords
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop U₀] with U hU k hk hCk τ hτ hτlo hτhi P F hP hF hrich htest T hTlo hThi
  have hT : 0 < T := (by positivity : 0 < (2 : ℝ) ^ (k - 1) * τ / 4).trans_le hTlo
  obtain ⟨hwlo, hwhi⟩ := target_window_in_late_block k hk U τ T hτ hτlo hτhi hTlo hThi
  obtain ⟨j, hjlo, hjhi, hjmass⟩ := hrich
    (Real.log T - 2 * (k : ℝ) / 10000) (Real.log T - (k : ℝ) / 10000)
    hwlo hwhi (by linarith)
  have hloc : U₀ ≤ U + j := hU.trans (le_add_of_nonneg_right (Nat.cast_nonneg j))
  have hs := target_shell_scale (1 / 10000) k T (U + j) hT
    (by convert hjlo using 1; ring) (by convert hjhi using 1; ring)
  have hslo : Real.exp ((k : ℝ) / 10000) * Real.exp (U + j) ≤ T := by
    simpa only [show (1 / 10000 : ℝ) * k = (k : ℝ) / 10000 by ring] using hs.1
  have hshi : T ≤ Real.exp (2 * (k : ℝ) / 10000) * Real.exp (U + j) := by
    simpa only [show 2 * (1 / 10000 : ℝ) * k = 2 * (k : ℝ) / 10000 by ring] using hs.2
  have hsmall : ∀ p ∈ loglogShell P (U + j),
      Real.log (p : ℝ) ≤ (1000 * (4 : ℝ) ^ k * τ) / 4 := by
    intro p hp
    obtain ⟨hpP, hpL, hpU⟩ := Finset.mem_filter.mp hp
    have hupper : Real.log (p : ℝ) ≤ T * Real.exp (-(k : ℝ) / 10000) := by
      have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (hP p hpP).one_lt)
      have he := Real.exp_le_exp.mpr (hpU.trans hjhi)
      rw [Real.exp_log hlogp, Real.exp_sub, Real.exp_log hT] at he
      rw [show -(k : ℝ) / 10000 = -((k : ℝ) / 10000) by ring, Real.exp_neg]
      simpa only [div_eq_mul_inv] using he
    exact hupper.trans (target_window_below_cutoff k hk τ T hτ hThi).le
  have hjbound : j ≤ 5 * k := by
    have hcast : (j : ℝ) ≤ 5 * k := by linarith
    exact_mod_cast hcast
  obtain ⟨n, w, hlen, hcells, herr, hn⟩ := hU₀ (U + j) hloc (loglogShell P (U + j)) F
    (fun p hp => hP p (Finset.mem_filter.mp hp).1)
    (fun p hp => (Finset.mem_filter.mp hp).2)
    (fun p hp => hF p (Finset.mem_filter.mp hp).1) hjmass (htest j hjbound hjmass hsmall) T
    ((mul_le_mul_of_nonneg_right hCk (Real.exp_pos _).le).trans hslo)
  refine ⟨j, n, w, hjbound, hjmass, hjlo, hjhi, hlen, hcells, herr, ?_⟩
  have hcost : 0 ≤ 256 / (δ * c) := by positivity
  have hbound := hn.trans (mul_le_mul_of_nonneg_left hshi hcost)
  exact (mul_le_mul_iff_left₀ (Real.exp_pos (U + j))).mp (by
    simpa only [mul_assoc] using hbound)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/OriginalMomentBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators

theorem eventual_two_pow_moment_budget :
    ∀ᶠ T : ℝ in atTop, ∀ (k : ℕ) (K : ℝ),
      1 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ K →
      (2 : ℝ) ^ k ≤ Real.exp (K / 10) := by
  filter_upwards [eventual_repeat_power_budget 1 (1 / 10) (by norm_num) (by norm_num),
    eventually_ge_atTop (1 : ℝ)] with T hb hT k K hk hkU hK
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hbase : (2 : ℝ) ≤ 16 * 1 * T * (k : ℝ) ^ 3 := by
    have hpow : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk1
    nlinarith
  have hh := hb k K hkU hK
  norm_num only [one_pow, mul_one] at hh
  exact (pow_le_pow_left₀ (by norm_num) hbase k).trans (by simpa only [one_mul, mul_one, div_eq_mul_inv, mul_comm] using hh)

theorem original_outer_moment_budget (T K : ℝ) (k : ℕ)
    (hK : 3000 ≤ K) (hKT : K ≤ T) (hpow : (2 : ℝ) ^ k ≤ Real.exp (K / 10)) :
    (2 : ℝ) ^ k * (Real.exp ((-799 / 1000 : ℝ) * K) +
      Real.exp (-10 * T) + Real.exp (-113 * T)) ≤ 1 := by
  have hK0 : 0 ≤ K := by linarith
  have h₁ : Real.exp (K / 10) * Real.exp ((-799 / 1000 : ℝ) * K) ≤ Real.exp (-K / 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have h₂ : Real.exp (K / 10) * Real.exp (-10 * T) ≤ Real.exp (-K / 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have h₃ : Real.exp (K / 10) * Real.exp (-113 * T) ≤ Real.exp (-K / 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have he : 3 * Real.exp (-K / 2) ≤ 1 := by
    have hh : (3 : ℝ) ≤ Real.exp (K / 2) := by linarith [Real.add_one_le_exp (K / 2)]
    rw [show -K / 2 = -(K / 2) by ring, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
    simpa using hh
  calc
    _ ≤ Real.exp (K / 10) * (Real.exp ((-799 / 1000 : ℝ) * K) +
        Real.exp (-10 * T) + Real.exp (-113 * T)) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ ≤ 3 * Real.exp (-K / 2) := by nlinarith only [h₁, h₂, h₃]
    _ ≤ 1 := he


theorem original_moment_witness_probability {ι : Type*} (S : Finset ι) (E : ι → Prop)
    [DecidablePred E] (F f g o : ι → ℝ) (T K : ℝ)
    (hK : 3000 ≤ K) (hKT : K ≤ T)
    (hpoint : ∀ i ∈ S, F i ≤ f i + g i + o i)
    (hfirst : Real.exp ((3 / 200 : ℝ) * K) ≤ (S.card : ℝ)⁻¹ * (∑ i ∈ S, F i))
    (hsecond : (S.card : ℝ)⁻¹ * (∑ i ∈ S, f i ^ 2) ≤
      (Real.exp ((103 / 1000 : ℝ) * K) + Real.exp (-10 * T) + Real.exp (-113 * T)) ^ 2)
    (hlarge : (S.card : ℝ)⁻¹ * (∑ i ∈ S, g i) ≤
      Real.exp ((9 / 1000 : ℝ) * K) + Real.exp (-10 * T) + Real.exp (-113 * T))
    (houter : (S.card : ℝ)⁻¹ * (∑ i ∈ S, o i) ≤ 1)
    (hfail : (S.card : ℝ)⁻¹ * (∑ i ∈ S.filter (fun i => ¬E i), f i) ≤
      Real.exp ((-797 / 1000 : ℝ) * K) + Real.exp (-10 * T) + Real.exp (-113 * T)) :
    Real.exp (-K / 5) ≤ (S.card : ℝ)⁻¹ * (S.filter E).card := by
  have hK0 : 0 ≤ K := by linarith
  have hT0 : 0 ≤ T := hK0.trans hKT
  have he10 : Real.exp (-10 * T) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he113 : Real.exp (-113 * T) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hef : Real.exp ((-797 / 1000 : ℝ) * K) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hA : 24 ≤ Real.exp ((3 / 200 : ℝ) * K) := by
    linarith [Real.add_one_le_exp ((3 / 200 : ℝ) * K)]
  have hratio : Real.exp ((9 / 1000 : ℝ) * K) ≤ Real.exp ((3 / 200 : ℝ) * K) / 4 := by
    have he : (4 : ℝ) ≤ Real.exp ((3 / 500 : ℝ) * K) := by
      linarith [Real.add_one_le_exp ((3 / 500 : ℝ) * K)]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    calc
      _ ≤ Real.exp ((9 / 1000 : ℝ) * K) * Real.exp ((3 / 500 : ℝ) * K) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpoint)
    (inv_nonneg.mpr (Nat.cast_nonneg S.card) : 0 ≤ (S.card : ℝ)⁻¹)
  simp only [Finset.sum_add_distrib, mul_add] at hsum
  have hsplit := Finset.sum_filter_add_sum_filter_not S E f
  have hsplit' := congrArg (fun x : ℝ => (S.card : ℝ)⁻¹ * x) hsplit
  rw [mul_add] at hsplit'
  apply finite_witness_probability S (S.filter E) (Finset.filter_subset _ _) f K (by linarith)
  · linarith
  · have hB : 2 ≤ Real.exp ((103 / 1000 : ℝ) * K) := by
      linarith [Real.add_one_le_exp ((103 / 1000 : ℝ) * K)]
    apply hsecond.trans
    apply pow_le_pow_left₀ (by positivity)
    linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledHistoryError.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter

theorem eventual_scheduled_history_error (n : ℕ) (C H z α c : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hz : 0 ≤ z) (hα : 0 < α) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (m : ℝ) (V : ℕ → ℕ), Monotone V →
      0 ≤ m → m ≤ z * L →
      ((transferFrequencyRange (V n)).card : ℝ) ≤ Real.exp (C * m) →
      (Fintype.card (ScheduledFrequencyIndex V n) : ℝ) ^ 2 *
        Real.exp (-c * Real.exp (α * L)) ≤ Real.exp (-H * (2 ^ n : ℕ) * m) := by
  let A : ℝ := ((2 * (2 ^ (n + 1) - 1) : ℕ) : ℝ) * C
  have hA : 0 ≤ A := mul_nonneg (by positivity) hC
  have htotal : 0 ≤ A + H * (2 ^ n : ℕ) := by positivity
  filter_upwards [eventual_polynomial_log_budget (A + H * (2 ^ n : ℕ)) z α c 1
    htotal hz hα hc] with L hL
  intro m V hV hm hmL hS
  have hpoly := hL m hm hmL
  simp only [pow_one] at hpoly
  have hcard := scheduledFrequencyIndex_pair_card_bound V hV n C m hS
  have hcard' : (Fintype.card (ScheduledFrequencyIndex V n) : ℝ) ^ 2 ≤ Real.exp (A * m) := by
    simpa only [A, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hcard
  calc
    _ ≤ Real.exp (A * m) * Real.exp (-c * Real.exp (α * L)) :=
      mul_le_mul_of_nonneg_right hcard' (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledMatchingError.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem factorial_le_exp_square (n : ℕ) :
    (n.factorial : ℝ) ≤ Real.exp ((n : ℝ) ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · apply (factorial_exp_upper hn).trans
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg n)) (Nat.cast_nonneg n)]

theorem eventual_scheduled_matching_error (n : ℕ) (a C H T z α c : ℝ)
    (ha : 0 ≤ a) (hC : 0 ≤ C) (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hz : 0 ≤ z) (hα : 0 < α) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (J : Type*) [Fintype J] (M : ℝ)
      (V : ℕ → ℕ) (S : Finset (Equiv.Perm J)) (mass : J → ℝ),
      0 ≤ M → M ≤ z * L → (Fintype.card J : ℝ) ≤ a * (1 + M) →
      Monotone V → ((transferFrequencyRange (V n)).card : ℝ) ≤ Real.exp (C * (1 + M)) →
      (∀ j, 0 ≤ mass j) → (∀ j, mass j ≤ Real.exp (H * (1 + M))) →
      (S.card : ℝ) * (Fintype.card (ScheduledFrequencyIndex V n) : ℝ) ^ 2 *
        (∏ j, mass j) * Real.exp (-c * Real.exp (α * L)) ≤ Real.exp (-T * M) := by
  let D : ℝ := 2 * ((2 ^ (n + 1) - 1 : ℕ) : ℝ)
  let B := a ^ 2 + a * H + D * C
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  filter_upwards [eventual_polynomial_log_budget (B + T) z α c 2 (by positivity) hz hα hc]
    with L hL
  intro J _ M V S mass hM hML hcard hV hfreq hmass hmassupper
  have hp : 0 ≤ 1 + M := by linarith
  have hfact : (S.card : ℝ) ≤ Real.exp (a ^ 2 * (1 + M) ^ 2) := by
    have hcount : S.card ≤ (Fintype.card J).factorial := by
      simpa only [Fintype.card_perm] using Finset.card_le_univ S
    apply (Nat.cast_le.mpr hcount).trans
    apply (factorial_le_exp_square _).trans
    apply Real.exp_le_exp.mpr
    calc
      (Fintype.card J : ℝ) ^ 2 ≤ (a * (1 + M)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
      _ = _ := by ring
  have hhist : (Fintype.card (ScheduledFrequencyIndex V n) : ℝ) ^ 2 ≤
      Real.exp (D * C * (1 + M) ^ 2) := by
    apply (scheduledFrequencyIndex_pair_card_bound V hV n C (1 + M) hfreq).trans
    apply Real.exp_le_exp.mpr
    change D * C * (1 + M) ≤ D * C * (1 + M) ^ 2
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hD hC)
    nlinarith [sq_nonneg M]
  have hprod : (∏ j, mass j) ≤ Real.exp (a * H * (1 + M) ^ 2) := by
    calc
      _ ≤ ∏ _j : J, Real.exp (H * (1 + M)) :=
        Finset.prod_le_prod₀ (fun j _ => hmass j) (fun j _ => hmassupper j)
      _ = Real.exp ((Fintype.card J : ℝ) * (H * (1 + M))) := by
        rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        calc
          _ ≤ (a * (1 + M)) * (H * (1 + M)) :=
            mul_le_mul_of_nonneg_right hcard (mul_nonneg hH hp)
          _ = _ := by ring
  have htotal : (S.card : ℝ) * (Fintype.card (ScheduledFrequencyIndex V n) : ℝ) ^ 2 *
      (∏ j, mass j) ≤ Real.exp (B * (1 + M) ^ 2) := by
    apply (mul_le_mul (mul_le_mul hfact hhist (sq_nonneg _) (Real.exp_nonneg _)) hprod
      (Finset.prod_nonneg fun j _ => hmass j) (by positivity)).trans_eq
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp [B]
    ring
  calc
    _ ≤ Real.exp (B * (1 + M) ^ 2) * Real.exp (-c * Real.exp (α * L)) :=
      mul_le_mul_of_nonneg_right htotal (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hh := hL M hM hML
      have ht : T * M ≤ T * (1 + M) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hT
        nlinarith [sq_nonneg M]
      nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentMatchingError.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem transferFrequencyRange_card_exp_bound (V : ℕ) (C M : ℝ)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hV : (V : ℝ) ≤ Real.exp (C * (1 + M))) :
    ((transferFrequencyRange V).card : ℝ) ≤ Real.exp ((C + Real.log 3) * (1 + M)) := by
  have hlog : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have he : 1 ≤ Real.exp (C * (1 + M)) := Real.one_le_exp (by positivity)
  calc
    _ = 2 * (V : ℝ) + 1 := by rw [card_transferFrequencyRange]; push_cast; rfl
    _ ≤ 3 * Real.exp (C * (1 + M)) := by linarith
    _ = Real.exp (Real.log 3 + C * (1 + M)) := by
      rw [Real.exp_add, Real.exp_log (by norm_num)]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)

theorem eventual_constituent_matching_error {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n : ℕ) (s C H T z α c : ℝ)
    (hs : 0 ≤ s) (hC : 0 ≤ C) (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hz : 0 ≤ z) (hα : 0 < α) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (size : I → ℕ) (Smax : ℕ) (_hsize : ∀ i, size i ≤ Smax)
      (M : ℝ) (_hM : 0 ≤ M) (_hML : M ≤ z * L) (_hSM : (Smax : ℝ) ≤ s * (1 + M))
      (V : ℕ → ℕ) (_hV : Monotone V) (_hVn : (V n : ℝ) ≤ Real.exp (C * (1 + M)))
      (Sbad : Finset (Equiv.Perm (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n)))
      (Q : (Σ a, Fin (size a)) → Finset ℕ)
      (_hQinv : ∀ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹ ≤ Real.exp (H * (1 + M))),
      (Sbad.card : ℝ) * (Fintype.card (ScheduledFrequencyIndex V n) : ℝ) ^ 2 *
        (∏ h : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n,
          (∑ p ∈ Q (copyScheduleOrigin n h.val), (p : ℝ)⁻¹)⁻¹) *
        Real.exp (-c * Real.exp (α * L)) ≤ Real.exp (-T * M) := by
  let a : ℝ := (3 ^ n * Fintype.card I : ℕ) * s
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hCr : 0 ≤ C + Real.log 3 := add_nonneg hC (Real.log_nonneg (by norm_num))
  filter_upwards [eventual_scheduled_matching_error n a (C + Real.log 3) H T z α c
    ha hCr hH hT hz hα hc] with L hL
  intro size Smax hsize M hM hML hSM V hV hVn Sbad Q hQinv
  let J := CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n
  have hcard : (Fintype.card J : ℝ) ≤ a * (1 + M) := by
    have hh := constituent_retained_card_le role size n Smax hsize
    rw [Fintype.card_sum] at hh
    have hh' : Fintype.card J ≤ 3 ^ n * Fintype.card I * Smax := by dsimp [J]; omega
    calc
      _ ≤ ((3 ^ n * Fintype.card I : ℕ) : ℝ) * (Smax : ℝ) := by exact_mod_cast hh'
      _ ≤ ((3 ^ n * Fintype.card I : ℕ) : ℝ) * (s * (1 + M)) :=
        mul_le_mul_of_nonneg_left hSM (by positivity)
      _ = _ := by dsimp [a]; ring
  exact hL J M V Sbad
    (fun h => (∑ p ∈ Q (copyScheduleOrigin n h.val), (p : ℝ)⁻¹)⁻¹)
    hM hML hcard hV (transferFrequencyRange_card_exp_bound _ C M hC hM hVn)
    (fun _ => by positivity) (fun _ => hQinv _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledRootIndex.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

noncomputable def scheduledRootIndex (V : ℕ → ℕ) (n : ℕ)
    (d : ScheduledFrequencyIndex V n) : transferFrequencyRange (V n) :=
  ⟨frequencyRoot n (scheduledFrequencyHistory V n d),
    (mem_transferFrequencyRange _ _).mpr (scheduledFrequencyHistory_root_bound V n d)⟩

theorem scheduledRootIndex_eq_iff (V : ℕ → ℕ) (n : ℕ) (d d' : ScheduledFrequencyIndex V n) :
    scheduledRootIndex V n d = scheduledRootIndex V n d' ↔
      frequencyRoot n (scheduledFrequencyHistory V n d) =
        frequencyRoot n (scheduledFrequencyHistory V n d') := Subtype.ext_iff

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedAnchorBudget.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem eventual_selected_anchor_nonbulk_cost (n B : ℕ) (c ε z : ℝ)
    (hc : 0 ≤ c) (hε : 0 < ε) (hz : 0 < z)
    (hbudget : 4 * c * B ≤ ε * z) :
    ∀ᶠ L : ℝ in atTop, ∀ {I : Type*} [Fintype I]
      (role : I → CopyScheduleRole) (m : ℕ) (bulk : Fin m ↪ I)
      (hbulk : ∀ i, role (bulk i) = .word),
      z * L / 2 ≤ (m : ℝ) →
      Fintype.card {i : I // i ∉ Set.range bulk ∧ role i ≠ .outside} ≤ B →
      ∀ mass : CopyScheduleH role n → ℝ,
      (∀ h : SelectedNonbulkH role n m bulk hbulk, Real.exp (-c * L) ≤ mass h.val) →
      (Fintype.card (SelectedNonbulkH role n m bulk hbulk)).factorial *
        (∏ h : SelectedNonbulkH role n m bulk hbulk, (mass h.val)⁻¹) ≤
          Real.exp (ε * (2 ^ n : ℕ) * (m : ℝ)) := by
  filter_upwards [eventual_anchor_nonbulk_cost n B c ε z hc hε hz hbudget,
    eventually_ge_atTop (0 : ℝ)] with L hL hL0
  intro I instI role m bulk hbulk hm hB mass hmass
  have hN : Fintype.card (SelectedNonbulkH role n m bulk hbulk) ≤ 2 ^ n * B :=
    (selectedNonbulkH_card_active role n m bulk hbulk).trans (Nat.mul_le_mul_left _ hB)
  have hf : ((Fintype.card (SelectedNonbulkH role n m bulk hbulk)).factorial : ℝ) ≤
      nonbulkCombinatorialCost n B := by
    have hfac : ((Fintype.card (SelectedNonbulkH role n m bulk hbulk)).factorial : ℝ) ≤
        (2 ^ n * B).factorial := by exact_mod_cast Nat.factorial_le hN
    have hA : (1 : ℝ) ≤ (((2 ^ n + 1) * (2 ^ n) ^ (2 * 2 ^ n) : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ (2 ^ n + 1) * (2 ^ n) ^ (2 * 2 ^ n) from
        Nat.one_le_iff_ne_zero.mpr (by positivity))
    unfold nonbulkCombinatorialCost
    exact hfac.trans (le_mul_of_one_le_left (by positivity) hA)
  have hp : (∏ h : SelectedNonbulkH role n m bulk hbulk, (mass h.val)⁻¹) ≤
      Real.exp (c * L * (2 ^ n * B : ℕ)) := by
    calc
      _ ≤ ∏ _h : SelectedNonbulkH role n m bulk hbulk, Real.exp (c * L) := by
        apply Finset.prod_le_prod₀
        · intro h _
          exact inv_nonneg.mpr ((Real.exp_pos _).le.trans (hmass h))
        · intro h _
          have he := one_div_le_one_div_of_le (Real.exp_pos (-c * L)) (hmass h)
          simpa only [one_div, show -c * L = -(c * L) by ring, Real.exp_neg,
            inv_inv] using he
      _ = Real.exp (c * L * Fintype.card (SelectedNonbulkH role n m bulk hbulk)) := by
        simp only [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hN)
        (mul_nonneg hc hL0))
  exact (mul_le_mul hf hp
    (Finset.prod_nonneg (fun h _ => inv_nonneg.mpr ((Real.exp_pos _).le.trans (hmass h))))
    (nonbulkCombinatorialCost_pos n B).le).trans (hL m hm)

end Ostmann

end OAI

end
