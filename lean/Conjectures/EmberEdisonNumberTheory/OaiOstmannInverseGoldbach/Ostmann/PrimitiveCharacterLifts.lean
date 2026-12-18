import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterLeftGrowth
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.OriginalSeparatedBulkBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CellGroupExponentialCost
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicInitialAmplitude
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparsePrimeIdentity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DiagonalTransfer
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialSampledProductWindow
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ComplexCharacterConjugation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.NormalizedCharacterPoisson
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicInitialStatistic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterFullPrimeCells

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterTargetCellData.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

noncomputable def CharacterTargetWord.cell {P : Finset ℕ} {F : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T : ℝ} (w : CharacterTargetWord P F c δ U k T) (h : ℕ) :
    Finset ℕ := (loglogShell P (U + w.shell)).filter (fun p => primeLogIndex p = h)

theorem CharacterTargetWord.cell_subset {P : Finset ℕ} {F : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T : ℝ} (w : CharacterTargetWord P F c δ U k T) (h : ℕ) :
    w.cell h ⊆ P :=
  (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)

theorem CharacterTargetWord.cell_mass {P : Finset ℕ} {F : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T : ℝ} (w : CharacterTargetWord P F c δ U k T)
    (h : ℕ) (hh : h ∈ w.indices) :
    δ * c / (32 * Real.exp (U + w.shell)) ≤ ∑ p ∈ w.cell h, (p : ℝ)⁻¹ :=
  (w.cells h hh).1

theorem CharacterTargetWord.cell_mean {P : Finset ℕ} {F : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T : ℝ} (w : CharacterTargetWord P F c δ U k T)
    (h : ℕ) (hh : h ∈ w.indices) :
    δ / 2 ≤ (∑ p : P, (primeSubsetPrior P (w.cell h) p : ℂ) * F p).re := by
  rw [CharacterTargetWord.cell, primeSubsetPrior_cell_mean P (loglogShell P (U + w.shell)) (Finset.filter_subset _ _) h F]
  exact (w.cells h hh).2.2

theorem CharacterTargetWord.cell_prime_bounds {P : Finset ℕ} {F : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T : ℝ} (w : CharacterTargetWord P F c δ U k T)
    (hP : ∀ p ∈ P, p.Prime) (h p : ℕ) (hp : p ∈ w.cell h) :
    primeCellLower h ≤ p ∧ p ≤ primeCellUpper h :=
  primeCell_interval p h (hP p (w.cell_subset h hp)) (Finset.mem_filter.mp hp).2

theorem CharacterTargetWord.cell_mass_exponential {P : Finset ℕ} {F : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T : ℝ} (w : CharacterTargetWord P F c δ U k T)
    (hc : 0 < c) (hδ : 0 < δ) (β L : ℝ)
    (hU : U ≤ β * L) (hL : 5 * (k : ℝ) - Real.log (δ * c / 32) ≤ L)
    (h : ℕ) (hh : h ∈ w.indices) :
    Real.exp (-(β + 1) * L) ≤ ∑ p ∈ w.cell h, (p : ℝ)⁻¹ := by
  have hs : (w.shell : ℝ) ≤ 5 * k := by exact_mod_cast w.shell_le
  have he : Real.exp (-(β + 1) * L) ≤ δ * c / (32 * Real.exp (U + w.shell)) := by
    calc
      _ ≤ Real.exp (Real.log (δ * c / 32) - (U + w.shell)) :=
        Real.exp_le_exp.mpr (by nlinarith only [hs, hU, hL])
      _ = _ := by
        rw [Real.exp_sub, Real.exp_log (by positivity)]
        ring
  exact he.trans (w.cell_mass h hh)


theorem eventual_character_target_cell_mass (c δ β : ℝ) (k : ℕ)
    (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ (P : Finset ℕ) (F : ℕ → ℂ) (U T : ℝ),
      U ≤ β * L → ∀ (w : CharacterTargetWord P F c δ U k T) (h : ℕ),
      h ∈ w.indices → Real.exp (-(β + 1) * L) ≤ ∑ p ∈ w.cell h, (p : ℝ)⁻¹ := by
  filter_upwards [eventually_ge_atTop (5 * (k : ℝ) - Real.log (δ * c / 32))] with L hL
  intro P F U T hU w h hh
  exact w.cell_mass_exponential hc hδ β L hU hL h hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterTargetCode.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

noncomputable def CharacterTargetWord.code {P : Finset ℕ} {F : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T : ℝ} (w : CharacterTargetWord P F c δ U k T) : List ℕ :=
  w.shell :: w.indices

theorem CharacterTargetWord.index_le {P : Finset ℕ} {F : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T : ℝ} (w : CharacterTargetWord P F c δ U k T)
    (hc : 0 < c) (hδ : 0 < δ) (B : ℕ) (hP : ∀ p ∈ P, primeLogIndex p ≤ B)
    (h : ℕ) (hh : h ∈ w.indices) : h ≤ B := by
  have hm : 0 < ∑ p ∈ w.cell h, (p : ℝ)⁻¹ :=
    (by positivity : 0 < δ * c / (32 * Real.exp (U + w.shell))).trans_le (w.cell_mass h hh)
  have hs : (w.cell h).Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    simp only [he, Finset.sum_empty, lt_self_iff_false] at hm
  obtain ⟨p, hp⟩ := hs
  have hi := (Finset.mem_filter.mp hp).2
  simpa only [hi] using hP p (w.cell_subset h hp)

theorem CharacterTargetWord.cell_eq_of_code {P : Finset ℕ} {F G : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T S : ℝ}
    (w : CharacterTargetWord P F c δ U k T) (v : CharacterTargetWord P G c δ U k S)
    (hcode : w.code = v.code) (h : ℕ) : w.cell h = v.cell h := by
  have he : w.shell = v.shell := (List.cons.inj hcode).1
  simp only [CharacterTargetWord.cell, he]

noncomputable def characterTargetCodeGroups {P : Finset ℕ} {F : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T : Option (Fin k) → ℝ}
    (w : ∀ j, CharacterTargetWord P F c δ U k (T j)) : List (List ℕ) :=
  List.ofFn (fun i : Fin (k + 1) => (w (finSuccEquiv k i)).code)

theorem characterTargetCodeGroups_length {P : Finset ℕ} {F : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T : Option (Fin k) → ℝ}
    (w : ∀ j, CharacterTargetWord P F c δ U k (T j)) :
    (characterTargetCodeGroups w).length = k + 1 := by
  simp [characterTargetCodeGroups]

theorem characterTargetCodeGroups_size {P : Finset ℕ} {F : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T : Option (Fin k) → ℝ}
    (w : ∀ j, CharacterTargetWord P F c δ U k (T j)) :
    ((characterTargetCodeGroups w).map List.length).sum =
      (∑ j : Option (Fin k), (w j).indices.length) + (k + 1) := by
  simp only [characterTargetCodeGroups, List.map_ofFn, List.sum_ofFn,
    CharacterTargetWord.code, Function.comp_def, List.length_cons]
  rw [Finset.sum_add_distrib]
  have he := Equiv.sum_comp (finSuccEquiv k) (fun j => (w j).indices.length)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using
    congrArg (fun n : ℕ => n + (k + 1)) he

theorem characterTargetCodeGroups_data {P : Finset ℕ} {F G : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T S : Option (Fin k) → ℝ}
    (w : ∀ j, CharacterTargetWord P F c δ U k (T j))
    (v : ∀ j, CharacterTargetWord P G c δ U k (S j))
    (he : characterTargetCodeGroups w = characterTargetCodeGroups v) :
    ∀ j, (w j).shell = (v j).shell ∧ (w j).indices = (v j).indices := by
  change List.ofFn (fun i : Fin (k + 1) => (w (finSuccEquiv k i)).code) =
    List.ofFn (fun i : Fin (k + 1) => (v (finSuccEquiv k i)).code) at he
  have he' := List.ofFn_injective he
  intro j
  have hc := congrFun he' ((finSuccEquiv k).symm j)
  have hj := (finSuccEquiv k).apply_symm_apply j
  rw [hj] at hc
  exact List.cons.inj hc

theorem characterTargetCodeGroups_cells {P : Finset ℕ} {F G : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T S : Option (Fin k) → ℝ}
    (w : ∀ j, CharacterTargetWord P F c δ U k (T j))
    (v : ∀ j, CharacterTargetWord P G c δ U k (S j))
    (he : characterTargetCodeGroups w = characterTargetCodeGroups v) :
    ∀ j h, (w j).cell h = (v j).cell h := by
  intro j h
  have hs := (characterTargetCodeGroups_data w v he j).1
  simp only [CharacterTargetWord.cell, hs]


theorem common_character_target_cells (E : Finset ℕ) (hE : E.Nonempty)
    (P : Finset ℕ) (F : ℕ → ℕ → ℂ) (c δ U : ℝ) (k N B : ℕ)
    (T : ℕ → Option (Fin k) → ℝ)
    (w : ∀ a j, CharacterTargetWord P (F a) c δ U k (T a j))
    (hc : 0 < c) (hδ : 0 < δ) (hk : 5 * k ≤ B)
    (hP : ∀ p ∈ P, primeLogIndex p ≤ B)
    (hN : ∀ a ∈ E, (∑ j : Option (Fin k), (w a j).indices.length) ≤ N) :
    ∃ S : Finset ℕ, S ⊆ E ∧ S.Nonempty ∧
      E.card ≤ ((N + (k + 1) + (k + 1) + 1) *
        (max (N + (k + 1)) B + 1) ^ (N + (k + 1) + (k + 1))) * S.card ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ j,
        (w a j).indices = (w b j).indices ∧ ∀ h, (w a j).cell h = (w b j).cell h := by
  obtain ⟨v, S, hSE, hS, hcard, hsame⟩ := common_cell_groups E hE (k + 1) (N + (k + 1)) B
    (fun a => characterTargetCodeGroups (w a))
    (fun a _ => characterTargetCodeGroups_length (w a))
    (fun a ha => by rw [characterTargetCodeGroups_size]; exact Nat.add_le_add_right (hN a ha) _)
    (by
      intro a _ l hl h hh
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
      rcases List.mem_cons.mp hh with hs | hi
      · subst h
        exact (w a _).shell_le.trans hk
      · exact (w a _).index_le hc hδ B hP h hi)
  refine ⟨S, hSE, hS, hcard, ?_⟩
  intro a ha b hb j
  have he := (hsame a ha).trans (hsame b hb).symm
  exact ⟨(characterTargetCodeGroups_data (w a) (w b) he j).2,
    characterTargetCodeGroups_cells (w a) (w b) he j⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterTargetSelectionRate.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem eventual_common_character_target_cells (k N : ℕ) (C z : ℝ)
    (hC : 0 ≤ C) (hz : 1 ≤ z) (hsize : (N + (k + 1) + (k + 1) : ℕ) ≤ z) :
    ∀ᶠ L : ℝ in atTop, ∀ (B : ℕ) (m X A : ℝ),
      (B + 1 : ℕ) ≤ Real.exp (C * L) → z * L ≤ 2 * m →
      ∀ (E : Finset ℕ), E.Nonempty → Real.sqrt X * Real.exp (-A * m) ≤ E.card →
      ∀ (P : Finset ℕ) (F : ℕ → ℕ → ℂ) (c δ U : ℝ)
        (T : ℕ → Option (Fin k) → ℝ)
        (w : ∀ a j, CharacterTargetWord P (F a) c δ U k (T a j)),
      0 < c → 0 < δ → 5 * k ≤ B → (∀ p ∈ P, primeLogIndex p ≤ B) →
      (∀ a ∈ E, (∑ j : Option (Fin k), (w a j).indices.length) ≤ N) →
      ∃ S : Finset ℕ, S ⊆ E ∧ S.Nonempty ∧
        Real.sqrt X * Real.exp (-(A + 2 * (C + 2)) * m) ≤ S.card ∧
        ∀ a ∈ S, ∀ b ∈ S, ∀ j,
          (w a j).indices = (w b j).indices ∧ ∀ h, (w a j).cell h = (w b j).cell h := by
  filter_upwards [eventual_cell_group_cost (N + (k + 1)) (k + 1) C z hC hz hsize] with L hcost
  intro B m X A hB hm E hE hcount P F c δ U T w hc hδ hk hP hN
  obtain ⟨S, hSE, hS, hcard, hsame⟩ := common_character_target_cells E hE P F c δ U
    k N B T w hc hδ hk hP hN
  refine ⟨S, hSE, hS, ?_, hsame⟩
  apply cell_group_endpoint_rate E.card S.card _ X A (2 * (C + 2)) m
    (by exact_mod_cast hcard) (hcost B m hB hm) hcount

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterSelectionRate.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators


theorem eventual_common_character_selection (k N : ℕ) (C z : ℝ)
    (hC : 0 ≤ C) (hz : 1 ≤ z) (hsize : (N + (k + 1) + (k + 1) : ℕ) ≤ z) :
    ∀ᶠ L : ℝ in atTop, ∀ (B : ℕ) (m X A : ℝ),
      (B + 1 : ℕ) ≤ Real.exp (C * L) → z * L ≤ 2 * m →
      ∀ (E : Finset ℕ), E.Nonempty → Real.sqrt X * Real.exp (-A * m) ≤ E.card →
      ∀ (P : Finset ℕ) (F : ℕ → ℕ → ℂ) (c δ U : ℝ)
        (anchor : ℕ → (Fin k × Bool) → ℕ) (T : ℕ → Option (Fin k) → ℝ)
        (w : ∀ a j, CharacterTargetWord P (F a) c δ U k (T a j)),
      0 < c → 0 < δ → 5 * k ≤ B → (∀ p ∈ P, primeLogIndex p ≤ B) →
      (∀ a ∈ E, ∀ j, anchor a j ≤ B) →
      (∀ a ∈ E, (∑ j : Option (Fin k), (w a j).indices.length) ≤ N) →
      ∃ a₀ ∈ E, ∃ S : Finset ℕ, S ⊆ E ∧ S.Nonempty ∧
        Real.sqrt X * Real.exp (-(A + 4 * C + 4) * m) ≤ S.card ∧
        ∀ a ∈ S, anchor a = anchor a₀ ∧ ∀ j,
          (w a j).indices = (w a₀ j).indices ∧ ∀ h, (w a j).cell h = (w a₀ j).cell h := by
  filter_upwards [eventual_common_character_target_cells k N C z hC hz hsize,
    eventually_ge_atTop (0 : ℝ)] with L hselect hL
  intro B m X A hB hm E hE hEcount P F c δ U anchor T w hc hδ hk hP hanchor hN
  obtain ⟨a₁, _, E₁, hE₁E, hE₁, hcard, hsame⟩ :=
    common_bounded_anchor_cells E hE k B anchor hanchor
  have hsmallN : ((2 * k : ℕ) : ℝ) ≤ (N + (k + 1) + (k + 1) : ℕ) := by
    exact_mod_cast (show 2 * k ≤ N + (k + 1) + (k + 1) by omega)
  have hsmall : (2 * k : ℕ) ≤ z := hsmallN.trans hsize
  have hcount₁ : Real.sqrt X * Real.exp (-(A + 2 * C) * m) ≤ E₁.card :=
    cell_group_endpoint_rate E.card E₁.card _ X A (2 * C) m
      (by exact_mod_cast hcard) (anchor_cell_cost k B C L z m hC hL hsmall hB hm) hEcount
  obtain ⟨S, hSE₁, hS, hScount, hcodes⟩ := hselect B m X (A + 2 * C) hB hm E₁ hE₁ hcount₁
    P F c δ U T w hc hδ hk hP (fun a ha => hN a (hE₁E ha))
  obtain ⟨a₀, ha₀⟩ := hS
  refine ⟨a₀, hE₁E (hSE₁ ha₀), S, hSE₁.trans hE₁E, ⟨a₀, ha₀⟩, ?_, ?_⟩
  · rw [show A + 4 * C + 4 = (A + 2 * C) + 2 * (C + 2) by ring]
    exact hScount
  · intro a ha
    exact ⟨(hsame a (hSE₁ ha)).trans (hsame a₀ (hSE₁ ha₀)).symm,
      hcodes a ha a₀ ha₀⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterSelectionBudget.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

noncomputable def characterTargetLabelBound (c δ : ℝ) (k : ℕ) : ℕ :=
  ⌈cellRoleCountBound (256 / (δ * c)) k⌉₊

theorem character_target_label_bound {P : Finset ℕ} {F : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T : Option (Fin k) → ℝ}
    (w : ∀ j, CharacterTargetWord P F c δ U k (T j)) :
    (∑ j : Option (Fin k), (w j).indices.length) ≤ characterTargetLabelBound c δ k := by
  have hb : ((∑ j : Option (Fin k), (w j).indices.length) : ℝ) ≤
      cellRoleCountBound (256 / (δ * c)) k := by
    calc
      _ ≤ ∑ _j : Option (Fin k),
          256 / (δ * c) * Real.exp (2 * (k : ℝ) / 10000) :=
        Finset.sum_le_sum (fun j _ => (w j).length_le)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_add, Nat.cast_one, cellRoleCountBound, cellRoleEpsilon]
        rw [show 2 * (k : ℝ) / 10000 = 2 * (1 / 10000 : ℝ) * k by ring]
        ring
  exact_mod_cast hb.trans (Nat.le_ceil _)

theorem character_selection_code_bound (c δ : ℝ) (k : ℕ) (hc : 0 < c) (hδ : 0 < δ) :
    ((characterTargetLabelBound c δ k + (k + 1) + (k + 1) : ℕ) : ℝ) ≤
      cellRoleCountBound (256 / (δ * c) + 3) k := by
  have hpos : 0 ≤ cellRoleCountBound (256 / (δ * c)) k :=
    cellRoleCountBound_nonneg (by positivity) k
  have hceil := Nat.ceil_lt_add_one hpos
  have hp : 1 ≤ Real.exp (2 * cellRoleEpsilon * k) :=
    Real.one_le_exp_iff.mpr (by unfold cellRoleEpsilon; positivity)
  have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ 3 * ((k : ℝ) + 1) by positivity)
  have hk := Nat.cast_nonneg (α := ℝ) k
  change (characterTargetLabelBound c δ k : ℝ) < _ at hceil
  unfold cellRoleCountBound at hceil ⊢
  simp only [Nat.cast_add, Nat.cast_one]
  nlinarith only [hceil, hh, hk]


theorem character_selection_depth (c δ C b : ℝ) (hc : 0 < c) (hδ : 0 < δ)
    (hb : 0 < b) (Kmin : ℕ) :
    ∃ K : ℕ, Kmin ≤ K ∧ ∀ k : ℕ, K ≤ k →
      1 ≤ k ∧ 1 ≤ cellRoleScale k ∧
      C + 20 * Real.log (cellRoleScale k) ≤ (k : ℝ) * Real.log 2 - 1 ∧
      ((characterTargetLabelBound c δ k + (k + 1) + (k + 1) : ℕ) : ℝ) ≤ b * cellRoleScale k := by
  obtain ⟨K, hK, hdepth⟩ := character_depth_cutoff C (256 / (δ * c) + 3) b hb Kmin
  refine ⟨K, hK, ?_⟩
  intro k hk
  obtain ⟨hk1, hz, he, hcount⟩ := hdepth k hk
  exact ⟨hk1, hz, he, (character_selection_code_bound c δ k hc hδ).trans hcount⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterBackwardsWords.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators


theorem PublishedProgressionInput.character_backwards_words
    (P0 : PublishedProgressionInput) (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), 20000 ≤ k →
      C ≤ Real.exp ((k : ℝ) / 10000) → ∀ (B z α : ℝ),
      0 ≤ B → 1 ≤ z → 0 < α →
      ∀ᶠ L : ℝ in atTop, ∀ (U τ J : ℝ) (m : ℕ),
      α * L ≤ U → U ≤ Real.log τ → Real.log τ ≤ U + 2 * (k : ℝ) / 10000 →
      0 < τ → (m : ℝ) ≤ z * L → τ / 2 ≤ J → J ≤ 4 * τ →
      ∀ (a : Fin k → Bool → ℕ),
      (∀ j, (a j false : ℝ) + a j true ≤ 4 * τ) →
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
      let TP := characterPivotTarget k J (fun j => (a j false : ℝ) + a j true)
        (fun j => characterPivotGap B z m j.val)
      let TF := characterFillerTarget (1000 * (4 : ℝ) ^ k * τ)
        (characterBaseGap B z m) J TP (fun j b => (a j b : ℝ))
      ∃ w : ∀ j : Option (Fin k), CharacterTargetWord P F c δ U k (j.elim TF TP),
        (∀ j, 0 < (w j).indices.length) ∧
        (∑ j : Option (Fin k), (w j).indices.length) ≤ characterTargetLabelBound c δ k := by
  obtain ⟨C, hC, hwords⟩ := P0.character_target_words c δ hc hδ
  obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp hwords
  refine ⟨C, hC, ?_⟩
  intro k hk hCk B z α hB hz hα
  have hu : ∀ᶠ L : ℝ in atTop, U₀ ≤ α * L :=
    (tendsto_id.const_mul_atTop hα).eventually (eventually_ge_atTop U₀)
  filter_upwards [hu, eventual_character_target_gaps k B z α hB hz hα] with L hU hg
  intro U τ J m hUL hτlo hτhi hτ hm hJlo hJhi a ha P F hP hF hrich htest TP TF
  have hexp : Real.exp (α * L) ≤ τ := by
    exact (Real.exp_le_exp.mpr (hUL.trans hτlo)).trans_eq (Real.exp_log hτ)
  have hgap := hg m τ (Nat.cast_nonneg m) hm hexp
  have hranges := character_constructed_target_ranges k (by omega) J τ
    (characterBaseGap B z m) (fun j b => (a j b : ℝ))
    (fun j => characterPivotGap B z m j.val) hτ hJlo hJhi
    (fun j => ⟨by positivity, ha j⟩) (fun j => hgap.2.2 j.val j.isLt)
    ⟨hgap.1, hgap.2.1⟩
  obtain ⟨w, hw, _⟩ := hU₀ U (hU.trans hUL) k hk hCk τ hτ hτlo hτhi
    P F hP hF hrich htest (fun j : Option (Fin k) => j.elim TF TP)
    (fun j => (hranges j).1) (fun j => (hranges j).2)
  exact ⟨w, hw, character_target_label_bound w⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterConstructedTargets.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann

noncomputable def characterConstructedTargets (k : ℕ) (J logX B z m : ℝ)
    (a : Fin k × Bool → ℕ) : Option (Fin k) → ℝ :=
  let TP := characterPivotTarget k J (fun j => (a (j, false) : ℝ) + a (j, true))
    (fun j => characterPivotGap B z m j.val)
  fun j => j.elim
    (characterFillerTarget logX (characterBaseGap B z m) J TP (fun j b => (a (j, b) : ℝ))) TP

@[simp] theorem characterConstructedTargets_some (k : ℕ) (J logX B z m : ℝ)
    (a : Fin k × Bool → ℕ) (j : Fin k) :
    characterConstructedTargets k J logX B z m a (some j) =
      characterPivotTarget k J (fun j => (a (j, false) : ℝ) + a (j, true))
        (fun j => characterPivotGap B z m j.val) j := rfl

@[simp] theorem characterConstructedTargets_none (k : ℕ) (J logX B z m : ℝ)
    (a : Fin k × Bool → ℕ) :
    characterConstructedTargets k J logX B z m a none =
      characterFillerTarget logX (characterBaseGap B z m) J
        (characterPivotTarget k J (fun j => (a (j, false) : ℝ) + a (j, true))
          (fun j => characterPivotGap B z m j.val)) (fun j b => (a (j, b) : ℝ)) := rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterConstructedTargetCutoff.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators Topology

theorem eventual_exp_linear_allowance (β γ D A c : ℝ) (hgap : β < γ)
    (hβ : 0 ≤ β) (hA : 0 ≤ A) (hc : 0 ≤ c) :
    ∀ᶠ L : ℝ in atTop, ∀ τ y : ℝ, 0 < τ →
      Real.log τ ≤ β * L + D → y ≤ A * τ → y + c ≤ Real.exp (γ * L) := by
  have hlim : Tendsto (fun L : ℝ => Real.exp (-(γ - β) * L)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (sub_pos.mpr hgap))
  have hsmall := hlim.eventually_le_const (by positivity : 0 < (A * Real.exp D + c + 1)⁻¹)
  filter_upwards [hsmall, eventually_ge_atTop (0 : ℝ)] with L hsmall hL τ y hτ hlog hy
  have ht : τ ≤ Real.exp (β * L + D) := by
    simpa only [Real.exp_log hτ] using Real.exp_le_exp.mpr hlog
  have hcoef : (A * Real.exp D + c) * Real.exp (-(γ - β) * L) ≤ 1 := by
    have hp : 0 < A * Real.exp D + c + 1 := by positivity
    have hh := mul_le_mul_of_nonneg_left hsmall (le_of_lt hp)
    rw [mul_inv_cancel₀ (ne_of_gt hp)] at hh
    have he := Real.exp_nonneg (-(γ - β) * L)
    nlinarith only [hh, he]
  have he : 1 ≤ Real.exp (β * L) := Real.one_le_exp_iff.mpr (mul_nonneg hβ hL)
  have hrat : Real.exp (-(γ - β) * L) * Real.exp (γ * L) = Real.exp (β * L) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    y + c ≤ A * Real.exp (β * L + D) + c * Real.exp (β * L) := by
      exact add_le_add (hy.trans (mul_le_mul_of_nonneg_left ht hA))
        (by nlinarith only [he, hc])
    _ = (A * Real.exp D + c) * Real.exp (β * L) := by rw [Real.exp_add]; ring
    _ = (A * Real.exp D + c) *
        (Real.exp (-(γ - β) * L) * Real.exp (γ * L)) := by rw [hrat]
    _ ≤ Real.exp (γ * L) := by
      nlinarith only [mul_le_mul_of_nonneg_right hcoef (Real.exp_nonneg (γ * L))]

theorem eventual_constructed_character_target_cutoff (k : ℕ) (hk : 0 < k)
    (B z α β βg c : ℝ) (hB : 0 ≤ B) (hz : 1 ≤ z) (hα : 0 < α)
    (hβ : 0 ≤ β) (hβg : β < βg) (hc : 0 ≤ c) :
    ∀ᶠ L : ℝ in atTop, ∀ (U τ J : ℝ) (m : ℕ) (a : Fin k → Bool → ℕ),
      α * L ≤ U → U ≤ β * L → U ≤ Real.log τ →
      Real.log τ ≤ U + 2 * (k : ℝ) / 10000 → 0 < τ →
      (m : ℝ) ≤ z * L → τ / 2 ≤ J → J ≤ 4 * τ →
      (∀ j, (a j false : ℝ) + a j true ≤ 4 * τ) →
      ∀ j, characterPivotTarget k J (fun j => (a j false : ℝ) + a j true)
        (fun j => characterPivotGap B z m j.val) j + c ≤ Real.exp (βg * L) := by
  filter_upwards [eventual_character_target_gaps k B z α hB hz hα,
    eventual_exp_linear_allowance β βg (2 * (k : ℝ) / 10000)
      (600 * (4 : ℝ) ^ k) c hβg hβ (by positivity) hc] with L hgap hcut
  intro U τ J m a hUL hUβ hUτ hτU hτ hm hJlo hJhi ha j
  have hτlo : Real.exp (α * L) ≤ τ := by
    exact (Real.exp_le_exp.mpr (hUL.trans hUτ)).trans_eq (Real.exp_log hτ)
  have hg := hgap m τ (Nat.cast_nonneg _) hm hτlo
  have hr := character_constructed_target_ranges k hk J τ (characterBaseGap B z m)
    (fun j b => (a j b : ℝ)) (fun j => characterPivotGap B z m j.val)
    hτ hJlo hJhi (fun j => ⟨by positivity, ha j⟩)
    (fun j => hg.2.2 j.val j.isLt) ⟨hg.1, hg.2.1⟩ (some j)
  exact hcut τ _ hτ (by linarith only [hUβ, hτU]) hr.2

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterMeanRotation.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

def quarterTurn (q : Bool × Bool) : ℂ :=
  if q.1 then (if q.2 then 1 else -1) else (if q.2 then Complex.I else -Complex.I)

theorem quarterTurn_norm (q : Bool × Bool) : ‖quarterTurn q‖ = 1 := by
  rcases q with ⟨b, c⟩
  cases b <;> cases c <;> simp [quarterTurn]

theorem exists_positive_quarterTurn (z : ℂ) :
    ∃ q : Bool × Bool, ‖z‖ / 2 ≤ (quarterTurn q * z).re := by
  have hnorm := Complex.norm_le_abs_re_add_abs_im z
  by_cases hr : ‖z‖ / 2 ≤ |z.re|
  · by_cases hs : 0 ≤ z.re
    · refine ⟨(true, true), ?_⟩
      simpa [quarterTurn, abs_of_nonneg hs] using hr
    · refine ⟨(true, false), ?_⟩
      simpa [quarterTurn, abs_of_neg (lt_of_not_ge hs)] using hr
  · have hi : ‖z‖ / 2 ≤ |z.im| := by linarith
    by_cases hs : 0 ≤ z.im
    · refine ⟨(false, false), ?_⟩
      simpa [quarterTurn, Complex.mul_re, abs_of_nonneg hs] using hi
    · refine ⟨(false, true), ?_⟩
      simpa [quarterTurn, Complex.mul_re, abs_of_neg (lt_of_not_ge hs)] using hi


theorem common_positive_character_rotation (P : Finset ℕ) (m : ℕ → ℂ) (δ : ℝ)
    (hm : ∀ p ∈ P, δ ≤ ‖m p‖) :
    ∃ ζ : ℂ, ∃ E : Finset ℕ, ‖ζ‖ = 1 ∧ E ⊆ P ∧
      (∑ p ∈ P, (p : ℝ)⁻¹) / 4 ≤ (∑ p ∈ E, (p : ℝ)⁻¹) ∧
      ∀ p ∈ E, δ / 2 ≤ (ζ * m p).re := by
  choose q hq using (fun p : ℕ => exists_positive_quarterTurn (m p))
  let mass : (Bool × Bool) → ℝ := fun a => ∑ p ∈ P.filter (fun p => q p = a), (p : ℝ)⁻¹
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ mass Finset.univ_nonempty
  refine ⟨quarterTurn a, P.filter (fun p => q p = a), quarterTurn_norm a,
    Finset.filter_subset _ _, ?_, ?_⟩
  · have hsum : (∑ a, mass a) = ∑ p ∈ P, (p : ℝ)⁻¹ := by
      simp only [mass, Finset.sum_filter]
      rw [Finset.sum_comm]
      simp
    have hbound : (∑ a, mass a) ≤ 4 * mass a := by
      calc
        _ ≤ ∑ _a : Bool × Bool, mass a := Finset.sum_le_sum (fun b hb => ha b hb)
        _ = _ := by simp
    change (∑ p ∈ P, (p : ℝ)⁻¹) / 4 ≤ mass a
    rw [hsum] at hbound
    linarith
  · intro p hp
    obtain ⟨hpP, hpq⟩ := Finset.mem_filter.mp hp
    have hh := hq p
    rw [hpq] at hh
    linarith [hm p hpP]

theorem norm_weighted_common_rotation {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (F : ι → ℂ) (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    ‖∑ i, (w i : ℂ) * (ζ * F i)‖ = ‖∑ i, (w i : ℂ) * F i‖ := by
  have he : (∑ i, (w i : ℂ) * (ζ * F i)) = ζ * ∑ i, (w i : ℂ) * F i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he, norm_mul, hζ, one_mul]


theorem CharacterTargetWord.cell_unrotated_mean {P : Finset ℕ} {G : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T : ℝ} (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (w : CharacterTargetWord P (fun p => ζ * G p) c δ U k T)
    (h : ℕ) (hh : h ∈ w.indices) :
    δ / 2 ≤ ‖∑ p : P, (primeSubsetPrior P (w.cell h) p : ℂ) * G p‖ := by
  have hm := (w.cell_mean h hh).trans (Complex.re_le_norm _)
  rwa [norm_weighted_common_rotation _ _ ζ hζ] at hm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterAnchorCells.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

structure CharacterAnchorCell (P : Finset ℕ) (F : ℕ → ℂ) (c δ u : ℝ) where
  index : ℕ
  lower : Real.exp u / 2 ≤ index
  upper : (index : ℝ) ≤ 3 * Real.exp u
  mass : δ * c / (32 * Real.exp u) ≤
    ∑ p ∈ (loglogShell P u).filter (fun p => primeLogIndex p = index), (p : ℝ)⁻¹
  mean : δ / 2 ≤ (∑ p : P,
    (primeSubsetPrior P ((loglogShell P u).filter
      (fun p => primeLogIndex p = index)) p : ℂ) * F p).re

noncomputable def CharacterAnchorCell.cell {P : Finset ℕ} {F : ℕ → ℂ} {c δ u : ℝ}
    (a : CharacterAnchorCell P F c δ u) : Finset ℕ :=
  (loglogShell P u).filter (fun p => primeLogIndex p = a.index)

theorem CharacterAnchorCell.cell_subset {P : Finset ℕ} {F : ℕ → ℂ} {c δ u : ℝ}
    (a : CharacterAnchorCell P F c δ u) : a.cell ⊆ P :=
  (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)

theorem CharacterAnchorCell.cell_eq_of_index {P : Finset ℕ} {F G : ℕ → ℂ} {c δ u : ℝ}
    (a : CharacterAnchorCell P F c δ u) (b : CharacterAnchorCell P G c δ u)
    (h : a.index = b.index) : a.cell = b.cell := by
  simp only [CharacterAnchorCell.cell, h]

theorem CharacterAnchorCell.cell_mass_pos {P : Finset ℕ} {F : ℕ → ℂ} {c δ u : ℝ}
    (a : CharacterAnchorCell P F c δ u) (hc : 0 < c) (hδ : 0 < δ) :
    0 < ∑ p ∈ a.cell, (p : ℝ)⁻¹ :=
  (by positivity : 0 < δ * c / (32 * Real.exp u)).trans_le a.mass

theorem CharacterAnchorCell.index_le {P : Finset ℕ} {F : ℕ → ℂ} {c δ u : ℝ}
    (a : CharacterAnchorCell P F c δ u) (hc : 0 < c) (hδ : 0 < δ)
    (B : ℕ) (hP : ∀ p ∈ P, primeLogIndex p ≤ B) : a.index ≤ B := by
  have hn : a.cell.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    have hm := a.cell_mass_pos hc hδ
    rw [he, Finset.sum_empty] at hm
    exact (lt_irrefl 0) hm
  obtain ⟨p, hp⟩ := hn
  have hi : primeLogIndex p = a.index := (Finset.mem_filter.mp hp).2
  rw [← hi]
  exact hP p (a.cell_subset hp)

theorem CharacterAnchorCell.cell_probability {P : Finset ℕ} {F : ℕ → ℂ} {c δ u : ℝ}
    (a : CharacterAnchorCell P F c δ u) (hc : 0 < c) (hδ : 0 < δ) :
    ∑ p : P, primeSubsetPrior P a.cell p = 1 := by
  exact primeSubsetPrior_mass P a.cell a.cell_subset (a.cell_mass_pos hc hδ).ne'

theorem CharacterAnchorCell.cell_prime_bounds {P : Finset ℕ} {F : ℕ → ℂ} {c δ u : ℝ}
    (a : CharacterAnchorCell P F c δ u) (hP : ∀ p ∈ P, p.Prime)
    (p : ℕ) (hp : p ∈ a.cell) :
    primeCellLower a.index ≤ p ∧ p ≤ primeCellUpper a.index :=
  primeCell_interval p a.index (hP p (a.cell_subset hp)) (Finset.mem_filter.mp hp).2

theorem CharacterAnchorCell.unrotated_mean {P : Finset ℕ} {G : ℕ → ℂ} {c δ u : ℝ}
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) (a : CharacterAnchorCell P (fun p => ζ * G p) c δ u) :
    δ / 2 ≤ ‖∑ p : P, (primeSubsetPrior P a.cell p : ℂ) * G p‖ := by
  have h := a.mean.trans (Complex.re_le_norm _)
  rwa [norm_weighted_common_rotation _ _ ζ hζ] at h

theorem CharacterAnchorCell.cell_mass_exponential {P : Finset ℕ} {F : ℕ → ℂ} {c δ u : ℝ}
    (a : CharacterAnchorCell P F c δ u) (hc : 0 < c) (hδ : 0 < δ)
    (β L : ℝ) (hu : u ≤ β * L) (hL : -Real.log (δ * c / 32) ≤ L) :
    Real.exp (-(β + 1) * L) ≤ ∑ p ∈ a.cell, (p : ℝ)⁻¹ := by
  apply le_trans _ a.mass
  calc
    _ ≤ Real.exp (Real.log (δ * c / 32) - u) :=
      Real.exp_le_exp.mpr (by nlinarith only [hu, hL])
    _ = _ := by rw [Real.exp_sub, Real.exp_log (by positivity)]; ring


theorem PublishedProgressionInput.character_anchor_cell
    (P0 : PublishedProgressionInput) (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ u : ℝ in atTop, ∀ (P : Finset ℕ) (F : ℕ → ℂ),
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, ‖F p‖ ≤ 1) →
      c ≤ ∑ p ∈ loglogShell P u, (p : ℝ)⁻¹ →
      δ * (∑ p ∈ loglogShell P u, (p : ℝ)⁻¹) ≤
        ∑ p ∈ loglogShell P u, (p : ℝ)⁻¹ * (F p).re →
      Nonempty (CharacterAnchorCell P F c δ u) := by
  filter_upwards [P0.rich_anchor_cell c δ hc hδ] with u hu P F hP hF hm hmean
  obtain ⟨h, hlo, hhi, hmass, _, hbias⟩ := hu (loglogShell P u) F
    (fun p hp => hP p (Finset.mem_filter.mp hp).1)
    (fun _ hp => (Finset.mem_filter.mp hp).2)
    (fun p hp => hF p (Finset.mem_filter.mp hp).1) hm hmean
  refine ⟨⟨h, hlo, hhi, hmass, ?_⟩⟩
  rw [primeSubsetPrior_cell_mean P (loglogShell P u) (Finset.filter_subset _ _) h F]
  exact hbias

theorem character_anchor_pair_bound {P : Finset ℕ} {F : ℕ → ℂ} {c δ us ub τ : ℝ}
    (small : CharacterAnchorCell P F c δ us) (big : CharacterAnchorCell P F c δ ub)
    (hs : 3 * Real.exp us ≤ τ) (hb : Real.exp ub ≤ τ) :
    (small.index : ℝ) + big.index ≤ 4 * τ := by
  have hbig := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 3)
  linarith [small.upper, big.upper]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterCellIntervals.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

def characterCellIndex {k : ℕ} (w : Fin k → List ℕ)
    (a : Fin k → Bool → ℕ) (u : List ℕ) :
    (v : CharacterCell k) → Fin (characterCellSize (fun j => (w j).length) u.length v) → ℕ
  | .inl j, i => (w j).get i
  | .inr (.inl (j, b)), _ => a j b
  | .inr (.inr _), i => u.get i

theorem characterCellIndex_target {k : ℕ} (w : Fin k → List ℕ)
    (a : Fin k → Bool → ℕ) (u : List ℕ) (J F E : ℝ) (T : Fin k → ℝ)
    (hE : 0 ≤ E) (hw : ∀ j, |((w j).sum : ℝ) - T j| ≤ E)
    (hu : |(u.sum : ℝ) - F| ≤ E) (v : CharacterCell k) :
    |(∑ i, (characterCellIndex w a u v i : ℝ)) -
      characterLogCenter J T (fun j b => (a j b : ℝ)) F (true, some v)| ≤ E := by
  cases v with
  | inl j =>
    have he : (∑ i : Fin (w j).length, (w j).get i) = (w j).sum := by
      rw [← List.sum_ofFn, List.ofFn_get]
    change |(∑ i : Fin (w j).length, ((w j).get i : ℝ)) - T j| ≤ E
    simpa only [← Nat.cast_sum, he] using hw j
  | inr v =>
    cases v with
    | inl x =>
      rcases x with ⟨j, b⟩
      change |(∑ _i : Fin 1, (a j b : ℝ)) - (a j b : ℝ)| ≤ E
      simpa using hE
    | inr x =>
      have he : (∑ i : Fin u.length, u.get i) = u.sum := by
        rw [← List.sum_ofFn, List.ofFn_get]
      change |(∑ i : Fin u.length, (u.get i : ℝ)) - F| ≤ E
      simpa only [← Nat.cast_sum, he] using hu

theorem characterCellIndex_product_bounds {k : ℕ} (w : Fin k → List ℕ)
    (a : Fin k → Bool → ℕ) (u : List ℕ) (J F E c : ℝ) (T : Fin k → ℝ)
    (hE : 0 ≤ E) (hw : ∀ j, |((w j).sum : ℝ) - T j| ≤ E)
    (hu : |(u.sum : ℝ) - F| ≤ E)
    (hc : ∀ v, E + (characterCellSize (fun j => (w j).length) u.length v : ℝ) ≤ c) :
    ∀ v : CharacterCell k,
      Real.exp (characterLogCenter J T (fun j b => (a j b : ℝ)) F (true, some v) - c) ≤
        (∏ i, primeCellLower (characterCellIndex w a u v i) : ℕ) ∧
      (∏ i, primeCellUpper (characterCellIndex w a u v i) : ℕ) ≤
        Real.exp (characterLogCenter J T (fun j b => (a j b : ℝ)) F (true, some v) + c) := by
  intro v
  exact primeCell_target_products (characterCellIndex w a u v) _ E c
    (characterCellIndex_target w a u J F E T hE hw hu v) (hc v)

theorem characterCellIndex_prime_bounds {k : ℕ} (w : Fin k → List ℕ)
    (a : Fin k → Bool → ℕ) (u : List ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (Q : (Σ v, Fin (characterCellSize (fun j => (w j).length) u.length v)) → Finset ℕ)
    (hQ : ∀ i, Q i ⊆ P)
    (hcell : ∀ v i p, p ∈ Q ⟨v, i⟩ → primeLogIndex p = characterCellIndex w a u v i) :
    ∀ v i p, p ∈ Q ⟨v, i⟩ →
      primeCellLower (characterCellIndex w a u v i) ≤ p ∧
        p ≤ primeCellUpper (characterCellIndex w a u v i) := by
  intro v i p hp
  exact primeCell_interval p _ (hP p (hQ ⟨v, i⟩ hp)) (hcell v i p hp)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterSelfReflection.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex
open scoped ComplexConjugate Classical

theorem PrimitiveComplexCharacter.zero_self_reflection (χ : PrimitiveComplexCharacter)
    (z : ℂ) (hz : z ∈ complexCharacterZeros χ) : 1 - conj z ∈ complexCharacterZeros χ := by
  refine ⟨by simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]; linarith [hz.2.1],
    by simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]; linarith [hz.1], ?_⟩
  have hn := (χ.L_analytic z).analyticOrderAt_ne_zero.mpr hz.2.2
  rw [← χ.L_order_self_reflection z hz.1 hz.2.1] at hn
  exact (χ.L_analytic (1 - conj z)).analyticOrderAt_ne_zero.mp hn

noncomputable def characterZeroCopySelfReflection (χ : PrimitiveComplexCharacter) :
    CharacterZeroCopy χ ≃ CharacterZeroCopy χ := by
  let f : CharacterZeroCopy χ → CharacterZeroCopy χ := fun c =>
    ⟨(1 - conj c.val.1, c.val.2), χ.zero_self_reflection c.val.1 c.property.1, by
      unfold analyticOrderNatAt
      rw [χ.L_order_self_reflection _ c.property.1.1 c.property.1.2.1]
      exact c.property.2⟩
  apply Function.Involutive.toPerm (f := f)
  intro c
  apply Subtype.ext
  apply Prod.ext
  · change 1 - conj (1 - conj c.val.1) = c.val.1
    simp
  · rfl

noncomputable def characterZeroIndexSelfReflection (χ : PrimitiveComplexCharacter) : ℕ ≃ ℕ :=
  (faithfulCharacterZeroEquiv χ).trans
    ((characterZeroCopySelfReflection χ).trans (faithfulCharacterZeroEquiv χ).symm)

theorem characterZeroIndexSelfReflection_zeros (χ : PrimitiveComplexCharacter) (i : ℕ) :
    (actualCharacterZeros χ).zeros (characterZeroIndexSelfReflection χ i) =
      1 - conj ((actualCharacterZeros χ).zeros i) := by
  simp [actualCharacterZeros, characterZeroEnumeration,
    characterZeroIndexSelfReflection, characterZeroCopySelfReflection, Function.Involutive.toPerm]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/AmplifiedCharacterPoisson.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap FourierTransform ComplexConjugate

theorem bounded_schwartz_lattice_summable (b : ℤ → ℂ) (B : ℝ)
    (hb : ∀ n, ‖b n‖ ≤ B) (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (hX : 0 < X) :
    Summable (fun n : ℤ => b n * ψ ((n : ℝ) / X)) := by
  have hsn : Summable (fun n : ℤ => ‖ψ ((n : ℝ) / X)‖) := by
    simpa only [positiveDilate_apply, div_eq_mul_inv, mul_comm] using
      schwartz_int_norm_summable (positiveDilate ψ X⁻¹ (inv_pos.mpr hX))
  apply Summable.of_norm_bounded (hsn.mul_left B)
  intro n
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb n) (norm_nonneg _)

theorem norm_jacobiComplex_int_le (n : ℤ) (M : ℕ) : ‖(jacobiSym n M : ℂ)‖ ≤ 1 := by
  rcases jacobiSym.trichotomy n M with h | h | h <;> rw [h] <;> norm_num

theorem primeDivisorDensity_norm (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (U : Finset ℕ) (hU : U ⊆ Q)
    (x : ZMod U.toList.prod) : ‖primeDivisorDensity Q hQ D U x‖ ≤ 1 := by
  let : NeZero U.toList.prod := ⟨(prime_list_prod_pos _
    (primeSet_list_prime U (fun p hp => hQ p (hU hp)))).ne'⟩
  rw [primeDivisorDensity, dite_eq_left hU]
  exact (densityCRTList U.toList (primeSet_list_prime U (fun p hp => hQ p (hU hp)))
    (primeSet_list_coprime U (fun p hp => hQ p (hU hp))) D).norm_le_one x

theorem amplified_jacobi_poisson (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (M h₀ : ℕ) [NeZero M]
    (hcop : Q.toList.prod.Coprime M) (hM : Squarefree M) (hodd : Odd M)
    (t : ZMod M) (hlift : (Q.toList.prod : ℤ) ∣ (t.val : ℤ) + (M : ℤ) * h₀)
    (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (hX : 0 < X) :
    (∑' n : ℤ, (amplificationWeight Q D n : ℂ) *
        (jacobiSym (n - t.val) M : ℂ) * ψ ((n : ℝ) / X)) =
      (Real.sqrt X : ℂ) * jacobiGaussPhase M *
        originalSignedFourier Q hQ D M h₀ ((t.val : ℝ) / M) ((M : ℝ) / X) (𝓕 ψ) := by
  classical
  have hsum (U : Finset ℕ) (hU : U ∈ Q.powerset) : Summable (fun n : ℤ =>
      (1 / 16 : ℂ) ^ U.card * (primeDivisorDensity Q hQ D U (n : ZMod U.toList.prod) *
        (jacobiSym (n - t.val) M : ℂ) * ψ ((n : ℝ) / X))) := by
    apply Summable.mul_left
    apply bounded_schwartz_lattice_summable _ 1 _ ψ X hX
    intro n
    rw [norm_mul]
    exact (mul_le_mul (primeDivisorDensity_norm Q hQ D U (Finset.mem_powerset.mp hU) _)
      (norm_jacobiComplex_int_le _ M) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  calc
    _ = ∑' n : ℤ, ∑ U ∈ Q.powerset,
        (1 / 16 : ℂ) ^ U.card * (primeDivisorDensity Q hQ D U (n : ZMod U.toList.prod) *
          (jacobiSym (n - t.val) M : ℂ) * ψ ((n : ℝ) / X)) := by
      apply tsum_congr
      intro n
      rw [amplificationWeight_expansion Q hQ D n, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro U _
      ring
    _ = ∑ U ∈ Q.powerset, (1 / 16 : ℂ) ^ U.card *
        ∑' n : ℤ, primeDivisorDensity Q hQ D U (n : ZMod U.toList.prod) *
          (jacobiSym (n - t.val) M : ℂ) * ψ ((n : ℝ) / X) := by
      rw [Summable.tsum_finsetSum hsum]
      simp only [tsum_mul_left]
    _ = _ := by
      unfold originalSignedFourier
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro U hU
      have hsub := Finset.mem_powerset.mp hU
      have hd := primeSet_prod_dvd_of_subset Q U hsub
      let : NeZero U.toList.prod := ⟨(prime_list_prod_pos _
        (primeSet_list_prime U (fun p hp => hQ p (hsub hp)))).ne'⟩
      have hdu : (U.toList.prod : ℤ) ∣ (Q.toList.prod : ℤ) := by exact_mod_cast hd
      rw [normalized_jacobi_poisson (hcop.of_dvd_left hd) hM hodd
        (primeDivisorDensity Q hQ D U) t h₀ (hdu.trans hlift) ψ X hX]
      simp only [primeDivisorSignedFrequency, dite_eq_left hsub,
        quadraticSymbolCoefficient, quadraticInverseResidue]
      push_cast
      ring


theorem amplified_jacobi_positive_bound (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (M N h₀ : ℕ) [NeZero M]
    (hcop : Q.toList.prod.Coprime M) (hM : Squarefree M) (hodd : Odd M) (hM1 : 1 < M)
    (t : ZMod M) (hlift : (Q.toList.prod : ℤ) ∣ (t.val : ℤ) + (M : ℤ) * h₀)
    (ψ : 𝓢(ℝ, ℂ)) (hreal : ∀ x, conj (ψ x) = ψ x) (X H : ℝ) (hX : 0 < X)
    (hH : 0 ≤ H) (hcut : H * ((M : ℝ) / X) * Q.toList.prod ≤ N)
    (hsupp : ∀ x : ℝ, H < x → 𝓕 ψ x = 0) :
    ‖∑' n : ℤ, (amplificationWeight Q D n : ℂ) *
        (jacobiSym (n - t.val) M : ℂ) * ψ ((n : ℝ) / X)‖ ≤
      2 * Real.sqrt X *
        ‖originalPositiveFourier Q hQ D M N h₀ ((t.val : ℝ) / M) ((M : ℝ) / X) (𝓕 ψ)‖ := by
  rw [amplified_jacobi_poisson Q hQ D M h₀ hcop hM hodd t hlift ψ X hX,
    norm_mul, norm_mul, jacobiGaussPhase_norm M hM hodd,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_one]
  have hh := originalSignedFourier_norm_le Q hQ D M N h₀ ((t.val : ℝ) / M)
    ((M : ℝ) / X) H (𝓕 ψ) hM1
    (div_pos (by exact_mod_cast NeZero.pos M) hX) hH hcut
    (fourier_real_conj ψ hreal) hsupp
  nlinarith [Real.sqrt_nonneg X]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/PhysicalTuplePoisson.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap FourierTransform ComplexConjugate

theorem ofReal_re_of_conj_eq (z : ℂ) (h : conj z = z) : (z.re : ℂ) = z := by
  have hi := congrArg Complex.im h
  simp only [Complex.conj_im] at hi
  have hz : z.im = 0 := by linarith
  exact Complex.ext (by simp) (by simp [hz])

theorem physical_tuple_jacobi_norm (Q P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (ψ : 𝓢(ℝ, ℂ))
    (hreal : ∀ x, conj (ψ x) = ψ x) (X : ℝ)
    (ε : ℕ → ℝ) (hε : ∀ p ∈ P, ε p = 1 ∨ ε p = -1) (t : ℕ → ℤ)
    {k : ℕ} (e : Fin k ↪ P) (tM : ℤ)
    (ht : ∀ i, (tM : ZMod (e i).val) = (t (e i).val : ZMod (e i).val)) :
    |∑' n : ℤ, physicalWeight Q D ψ X n * ∏ i, orientedQuadraticValue ε t n (e i).val| =
      ‖∑' n : ℤ, (amplificationWeight Q D n : ℂ) *
        (jacobiSym (n - tM) (primeTupleProduct P e) : ℂ) * ψ ((n : ℝ) / X)‖ := by
  have hp (n : ℤ) : physicalWeight Q D ψ X n * ∏ i, orientedQuadraticValue ε t n (e i).val =
      (∏ i, ε (e i).val) * amplificationWeight Q D n *
        (jacobiSym (n - tM) (primeTupleProduct P e) : ℝ) * (ψ ((n : ℝ) / X)).re := by
    simp only [physicalWeight, orientedQuadraticValue, Finset.prod_mul_distrib]
    rw [← jacobi_primeTuple_translation P hP e t tM n ht]
    ring
  have he : (((∑' n : ℤ, physicalWeight Q D ψ X n *
        ∏ i, orientedQuadraticValue ε t n (e i).val) : ℝ) : ℂ) =
      (∏ i, (ε (e i).val : ℂ)) * ∑' n : ℤ, (amplificationWeight Q D n : ℂ) *
        (jacobiSym (n - tM) (primeTupleProduct P e) : ℂ) * ψ ((n : ℝ) / X) := by
    rw [Complex.ofReal_tsum, ← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [hp]
    push_cast
    rw [ofReal_re_of_conj_eq _ (hreal _)]
    ring
  have hc : ‖∏ i, (ε (e i).val : ℂ)‖ = 1 := by
    rw [norm_prod]
    have hh (i : Fin k) : ‖(ε (e i).val : ℂ)‖ = 1 := by
      rcases hε _ (e i).property with h | h <;> rw [h] <;> norm_num
    simp only [hh, Finset.prod_const_one]
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, hc, one_mul] using congrArg norm he

theorem physical_tuple_positive_bound (Q P : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, Odd p)
    (D : ∀ p : ℕ, Finset (ZMod p)) (ψ : 𝓢(ℝ, ℂ))
    (hreal : ∀ x, conj (ψ x) = ψ x) (X H : ℝ) (hX : 0 < X) (hH : 0 ≤ H)
    (ε : ℕ → ℝ) (hε : ∀ p ∈ P, ε p = 1 ∨ ε p = -1) (t : ℕ → ℤ)
    {k : ℕ} (hk : 0 < k) (e : Fin k ↪ P)
    (hcop : Q.toList.prod.Coprime (primeTupleProduct P e)) (N h₀ : ℕ)
    (hcut : H * ((primeTupleProduct P e : ℝ) / X) * Q.toList.prod ≤ N)
    (hsupp : ∀ x : ℝ, H < x → 𝓕 ψ x = 0)
    (tM : ℤ) (htM : 0 ≤ tM) (htMlt : tM < primeTupleProduct P e)
    (ht : ∀ i, (tM : ZMod (e i).val) = (t (e i).val : ZMod (e i).val))
    (hlift : (Q.toList.prod : ℤ) ∣ tM + (primeTupleProduct P e : ℤ) * h₀) :
    |∑' n : ℤ, physicalWeight Q D ψ X n * ∏ i, orientedQuadraticValue ε t n (e i).val| ≤
      2 * Real.sqrt X * ‖originalPositiveFourier Q hQ D (primeTupleProduct P e) N h₀
        ((tM : ℝ) / primeTupleProduct P e) ((primeTupleProduct P e : ℝ) / X) (𝓕 ψ)‖ := by
  let : NeZero (primeTupleProduct P e) := ⟨(primeTupleProduct_pos P hP e).ne'⟩
  have hval : ((tM : ZMod (primeTupleProduct P e)).val : ℤ) = tM := by
    rw [ZMod.val_intCast, Int.emod_eq_of_lt htM htMlt]
  have hr : (((tM : ZMod (primeTupleProduct P e)).val : ℕ) : ℝ) = tM := by
    exact_mod_cast hval
  rw [physical_tuple_jacobi_norm Q P hP D ψ hreal X ε hε t e tM ht]
  have hh := amplified_jacobi_positive_bound Q hQ D (primeTupleProduct P e) N h₀ hcop
    (primeTupleProduct_squarefree P hP e) (primeTupleProduct_odd P hodd e)
    (primeTupleProduct_one_lt P hP hk e) (tM : ZMod (primeTupleProduct P e))
    (by simpa only [hval] using hlift) ψ hreal X H hX hH hcut hsupp
  simpa only [hval, hr] using hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterPriorMass.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators


theorem eventual_full_character_mass_floor (a b C : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hC : 0 < C) :
    ∀ᶠ L : ℝ in atTop, ∀ (k m : ℕ) (r : Fin k → ℕ) (f : ℕ)
      (Q : Fin (m + 1) → Finset ℕ)
      (R : (v : CharacterCell k) → Fin (characterCellSize r f v) → Finset ℕ),
      b ≤ ∑ p ∈ Q 0, (p : ℝ)⁻¹ →
      (∀ i : Fin m, a * L ≤ ∑ p ∈ Q i.succ, (p : ℝ)⁻¹) →
      (∀ v i, Real.exp (-C * L) ≤ ∑ p ∈ R v i, (p : ℝ)⁻¹) →
      ∀ i, Real.exp (-C * L) ≤
        ∑ p ∈ characterFullPrimeCells m r f Q R i, (p : ℝ)⁻¹ := by
  have he : ∀ᶠ L : ℝ in atTop, Real.exp (-C * L) ≤ min a b :=
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hC)).eventually_le_const (lt_min ha hb)).mono (by
        intro L hL
        simpa only [Function.comp_apply, id_eq, neg_mul] using hL)
  filter_upwards [he, eventually_ge_atTop (1 : ℝ)] with L he hL
  intro k m r f Q R htop hbulk hrest
  have hword (i : Fin (m + 1)) : Real.exp (-C * L) ≤ ∑ p ∈ Q i, (p : ℝ)⁻¹ := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (he.trans (min_le_right _ _)).trans htop
    · have hh : a ≤ a * L := by nlinarith only [ha, hL]
      exact ((he.trans (min_le_left _ _)).trans hh).trans (hbulk j)
  rintro ⟨⟨sgn, v⟩, i⟩
  cases v with
  | none => exact hword i
  | some v => exact hrest v i

theorem harmonic_mass_inv_le_exp (Q : Finset ℕ) (C L : ℝ)
    (hQ : Real.exp (-C * L) ≤ ∑ p ∈ Q, (p : ℝ)⁻¹) :
    (∑ p ∈ Q, (p : ℝ)⁻¹)⁻¹ ≤ Real.exp (C * L) := by
  have h := inv_anti₀ (Real.exp_pos (-C * L)) hQ
  simpa only [← Real.exp_neg, neg_mul, neg_neg] using h

theorem harmonic_mass_inv_energy_budget (Q : Finset ℕ) (C L M : ℝ)
    (hC : 0 ≤ C) (hLM : L ≤ M)
    (hQ : Real.exp (-C * L) ≤ ∑ p ∈ Q, (p : ℝ)⁻¹) :
    (∑ p ∈ Q, (p : ℝ)⁻¹)⁻¹ ≤ Real.exp (C * (1 + M)) := by
  apply (harmonic_mass_inv_le_exp Q C L hQ).trans
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hC)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/PrimitiveCharacterLifts.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem PrimitiveComplexCharacter.eq_of_changeLevel_eq (χ ψ : PrimitiveComplexCharacter)
    {N : ℕ} [NeZero N] (hχ : χ.modulus ∣ N) (hψ : ψ.modulus ∣ N)
    (he : DirichletCharacter.changeLevel hχ χ.character =
      DirichletCharacter.changeLevel hψ ψ.character) : χ = ψ := by
  have hm : χ.modulus = ψ.modulus := by
    have hh := congrArg DirichletCharacter.conductor he
    rw [DirichletCharacter.conductor_changeLevel, DirichletCharacter.conductor_changeLevel] at hh
    exact χ.primitive.symm.trans (hh.trans ψ.primitive)
  cases χ with
  | mk q hq χ hprim hn =>
    cases ψ with
    | mk r hr ψ hprim' hn' =>
      dsimp only at hm hχ hψ he
      subst r
      have hc : χ = ψ := DirichletCharacter.changeLevel_injective hχ he
      subst ψ
      rfl

theorem PrimitiveRealCharacter.asComplex_injective :
    Function.Injective PrimitiveRealCharacter.asComplex := by
  intro χ ψ he
  have hm : χ.modulus = ψ.modulus := congrArg PrimitiveComplexCharacter.modulus he
  cases χ with
  | mk q hq χ hprim hn =>
    cases ψ with
    | mk r hr ψ hprim' hn' =>
      dsimp only at hm
      subst r
      have hc : χ = ψ := by
        let : NeZero q := ⟨hq.ne'⟩
        have hh := congrArg (fun η : PrimitiveComplexCharacter => fun n : ℕ => η.character n) he
        apply MulChar.ext
        intro x
        apply Complex.ofReal_injective
        have hv := congrFun hh (x : ZMod q).val
        change (χ (((x : ZMod q).val : ℕ) : ZMod q) : ℂ) =
          (ψ (((x : ZMod q).val : ℕ) : ZMod q) : ℂ) at hv
        simpa only [ZMod.natCast_zmod_val] using hv
      subst ψ
      rfl

theorem PrimitiveRealCharacter.lift_inverse_eq (χ : PrimitiveRealCharacter)
    {N : ℕ} (hχ : χ.modulus ∣ N) :
    (DirichletCharacter.changeLevel hχ χ.complexCharacter)⁻¹ =
      DirichletCharacter.changeLevel hχ χ.complexCharacter := by
  rw [← map_inv, χ.complex_inv_eq]

theorem distinct_real_lifts_product_nonprincipal (χ ψ : PrimitiveRealCharacter)
    (hne : χ ≠ ψ) {N : ℕ} [NeZero N] (hχ : χ.modulus ∣ N) (hψ : ψ.modulus ∣ N) :
    DirichletCharacter.changeLevel hχ χ.complexCharacter *
      DirichletCharacter.changeLevel hψ ψ.complexCharacter ≠ 1 := by
  intro he
  have heq := (eq_inv_iff_mul_eq_one.mpr he).trans (ψ.lift_inverse_eq hψ)
  have hc := χ.asComplex.eq_of_changeLevel_eq ψ.asComplex hχ hψ heq
  exact hne (PrimitiveRealCharacter.asComplex_injective hc)

end Ostmann

end OAI

end
