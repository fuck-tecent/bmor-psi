import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedNonanchorWitness
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimitiveCharacterLifts
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSmallKernelPoisson
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialGapRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternBulkMajorant

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterPrimeCells.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

noncomputable def characterPrimeCells {P : Finset ℕ} {F : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T : Option (Fin k) → ℝ}
    (w : ∀ j, CharacterTargetWord P F c δ U k (T j)) (A : Fin k × Bool → Finset ℕ) :
    (v : CharacterCell k) →
      Fin (characterCellSize (fun j => (w (some j)).indices.length) (w none).indices.length v) → Finset ℕ
  | .inl j, i => fixedTargetCells w ⟨some j, i⟩
  | .inr (.inl j), _ => A j
  | .inr (.inr _), i => fixedTargetCells w ⟨none, i⟩

theorem characterPrimeCells_subset {P : Finset ℕ} {F : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T : Option (Fin k) → ℝ}
    (w : ∀ j, CharacterTargetWord P F c δ U k (T j)) (A : Fin k × Bool → Finset ℕ)
    (hA : ∀ j, A j ⊆ P) : ∀ v i, characterPrimeCells w A v i ⊆ P := by
  rintro (j | (j | u)) i
  · exact fixedTargetCells_subset w ⟨some j, i⟩
  · exact hA j
  · exact fixedTargetCells_subset w ⟨none, i⟩

theorem characterPrimeCells_norm_mean {P : Finset ℕ} {F G : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T S : Option (Fin k) → ℝ}
    (w : ∀ j, CharacterTargetWord P F c δ U k (T j))
    (A : Fin k × Bool → Finset ℕ) (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (v : ∀ j, CharacterTargetWord P (fun p => ζ * G p) c δ U k (S j))
    (hdata : ∀ j, (v j).indices = (w j).indices ∧ ∀ h, (v j).cell h = (w j).cell h)
    (hA : ∀ j, δ / 2 ≤ ‖∑ p : P, (primeSubsetPrior P (A j) p : ℂ) * G p‖) :
    ∀ a i, δ / 2 ≤
      ‖∑ p : P, (primeSubsetPrior P (characterPrimeCells w A a i) p : ℂ) * G p‖ := by
  rintro (j | (j | u)) i
  · exact fixedTargetCells_unrotated_mean w ζ hζ v hdata ⟨some j, i⟩
  · exact hA j
  · exact fixedTargetCells_unrotated_mean w ζ hζ v hdata ⟨none, i⟩

theorem characterPrimeCells_index {P : Finset ℕ} {F : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T : Option (Fin k) → ℝ}
    (w : ∀ j, CharacterTargetWord P F c δ U k (T j))
    (A : Fin k × Bool → Finset ℕ) (a : Fin k → Bool → ℕ)
    (hA : ∀ j b p, p ∈ A (j, b) → primeLogIndex p = a j b) :
    ∀ v i p, p ∈ characterPrimeCells w A v i →
      primeLogIndex p = characterCellIndex (fun j => (w (some j)).indices) a (w none).indices v i := by
  rintro (j | (⟨j, b⟩ | u)) i p hp
  · exact (Finset.mem_filter.mp hp).2
  · exact hA j b p hp
  · exact (Finset.mem_filter.mp hp).2


theorem characterPrimeCells_product_bounds {P : Finset ℕ} {F : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T : Option (Fin k) → ℝ}
    (w : ∀ j, CharacterTargetWord P F c δ U k (T j))
    (a : Fin k → Bool → ℕ) (J E : ℝ) (hc : 0 < c) (hδ : 0 < δ)
    (hE : ∀ v, 64 / (δ * c) +
      (characterCellSize (fun j => (w (some j)).indices.length) (w none).indices.length v : ℝ) ≤ E) :
    ∀ v : CharacterCell k,
      Real.exp (characterLogCenter J (fun j => T (some j)) (fun j b => (a j b : ℝ))
        (T none) (true, some v) - E) ≤
        (∏ i, primeCellLower (characterCellIndex (fun j => (w (some j)).indices) a (w none).indices v i) : ℕ) ∧
      (∏ i, primeCellUpper (characterCellIndex (fun j => (w (some j)).indices) a (w none).indices v i) : ℕ) ≤
        Real.exp (characterLogCenter J (fun j => T (some j)) (fun j b => (a j b : ℝ))
          (T none) (true, some v) + E) := by
  exact characterCellIndex_product_bounds (fun j => (w (some j)).indices) a (w none).indices
    J (T none) (64 / (δ * c)) E (fun j => T (some j)) (by positivity)
    (fun j => (w (some j)).error.le) (w none).error.le hE

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterCellCovering.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

noncomputable def characterCellCoveringError (c δ : ℝ) (k : ℕ) : ℝ :=
  64 / (δ * c) + (characterTargetLabelBound c δ k : ℝ) + 1

theorem characterCellCoveringError_gt_one (c δ : ℝ) (k : ℕ) (hc : 0 < c) (hδ : 0 < δ) :
    1 < characterCellCoveringError c δ k := by
  unfold characterCellCoveringError
  have he : 0 < 64 / (δ * c) := by positivity
  have hn := Nat.cast_nonneg (α := ℝ) (characterTargetLabelBound c δ k)
  linarith

theorem character_selected_cell_size_le {P : Finset ℕ} {F : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T : Option (Fin k) → ℝ}
    (w : ∀ j, CharacterTargetWord P F c δ U k (T j)) (v : CharacterCell k) :
    characterCellSize (fun j => (w (some j)).indices.length) (w none).indices.length v ≤
      characterTargetLabelBound c δ k + 1 := by
  have hlen (j : Option (Fin k)) : (w j).indices.length ≤ characterTargetLabelBound c δ k :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      (character_target_label_bound w)
  rcases v with j | j | u
  · exact (hlen (some j)).trans (Nat.le_succ _)
  · exact Nat.le_add_left 1 _
  · exact (hlen none).trans (Nat.le_succ _)


theorem character_selected_product_intervals {P : Finset ℕ} {F : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T : Option (Fin k) → ℝ}
    (w : ∀ j, CharacterTargetWord P F c δ U k (T j))
    (a : Fin k → Bool → ℕ) (J : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    let E := characterCellCoveringError c δ k
    ∀ v : CharacterCell k,
      Real.exp (characterLogCenter J (fun j => T (some j)) (fun j b => (a j b : ℝ))
        (T none) (true, some v) - E) ≤
        (∏ i, primeCellLower (characterCellIndex (fun j => (w (some j)).indices) a (w none).indices v i) : ℕ) ∧
      (∏ i, primeCellUpper (characterCellIndex (fun j => (w (some j)).indices) a (w none).indices v i) : ℕ) ≤
        Real.exp (characterLogCenter J (fun j => T (some j)) (fun j b => (a j b : ℝ))
          (T none) (true, some v) + E) := by
  intro E
  apply characterPrimeCells_product_bounds w a J E hc hδ
  intro v
  have hv : (characterCellSize (fun j => (w (some j)).indices.length) (w none).indices.length v : ℝ) ≤
      (characterTargetLabelBound c δ k : ℝ) + 1 := by
    exact_mod_cast character_selected_cell_size_le w v
  change 64 / (δ * c) + _ ≤ 64 / (δ * c) + (characterTargetLabelBound c δ k : ℝ) + 1
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/FiniteKernelExclusion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem kernel_pair_filter_mem_card (S T : Finset ℤ) (f g : ℤ → ℤ) (D : Finset ℤ) :
    ((S.product T).filter fun z => f z.1 * g z.2 ∈ D).card =
      ∑ d ∈ D, ((S.product T).filter fun z => f z.1 * g z.2 = d).card := by
  let U := (S.product T).filter fun z => f z.1 * g z.2 ∈ D
  have hm : (U : Set (ℤ × ℤ)).MapsTo (fun z => f z.1 * g z.2) D :=
    fun _ hz => (Finset.mem_filter.mp hz).2
  rw [Finset.card_eq_sum_card_fiberwise hm]
  apply Finset.sum_congr rfl
  intro d hd
  congr 1
  ext z
  simp only [U, Finset.mem_filter]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · exact fun h => ⟨⟨h.1, h.2 ▸ hd⟩, h.2⟩

theorem kernel_pair_finite_exclusion_bound (S T : Finset ℤ) (f g : ℤ → ℤ)
    (D : Finset ℤ) (E : ℝ)
    (hE : ∀ d ∈ D, (((S.product T).filter fun z => f z.1 * g z.2 = d).card : ℝ) ≤ E) :
    (((S.product T).filter fun z => f z.1 * g z.2 ∈ D).card : ℝ) ≤ D.card * E := by
  rw [kernel_pair_filter_mem_card, Nat.cast_sum]
  exact (Finset.sum_le_sum hE).trans_eq (by simp)


theorem exists_populated_outside_kernel_family (S T : Finset ℤ) (f g : ℤ → ℤ)
    (D : Finset ℤ) (E K : ℝ) (hK : 0 ≤ K)
    (hbad : (((S.product T).filter fun z => f z.1 * g z.2 ∈ D).card : ℝ) ≤ E)
    (hlarge : ((S.image f).card : ℝ) * (T.image g).card * K + E <
      (S.card : ℝ) * T.card) :
    ∃ u ∈ S.image f, ∃ v ∈ T.image g, u * v ∉ D ∧
      K < ((S.filter fun x => f x = u).card : ℝ) * (T.filter fun y => g y = v).card := by
  let V := ((S.image f).product (T.image g)).filter fun q => q.1 * q.2 ∉ D
  have hsum := kernel_pair_population_sum S T f g (fun u v => u * v ∉ D)
  have hsplit := Finset.card_filter_add_card_filter_not (s := S.product T)
    (fun z : ℤ × ℤ => f z.1 * g z.2 ∈ D)
  have hsplitR : (((S.product T).filter fun z => f z.1 * g z.2 ∈ D).card : ℝ) +
      (((S.product T).filter fun z => f z.1 * g z.2 ∉ D).card : ℝ) =
      (S.card : ℝ) * T.card := by
    exact_mod_cast (hsplit.trans (Finset.card_product S T))
  have hcard : (V.card : ℝ) ≤ ((S.image f).card : ℝ) * (T.image g).card := by
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
      (Finset.card_product (S.image f) (T.image g))
  have hsumR : ∑ q ∈ V,
      ((S.filter fun x => f x = q.1).card : ℝ) * (T.filter fun y => g y = q.2).card =
      (((S.product T).filter fun z => f z.1 * g z.2 ∉ D).card : ℝ) := by
    have hh := congrArg (Nat.cast : ℕ → ℝ) hsum.symm
    push_cast at hh
    convert! hh using 1
    · apply Finset.sum_congr
      · ext q
        simp only [V, Finset.mem_filter]
      · intro q hq
        rfl
    · apply congrArg (fun U : Finset (ℤ × ℤ) => (U.card : ℝ))
      ext q
      simp only [Finset.mem_filter]
  have htotal : (V.card : ℝ) * K < ∑ q ∈ V,
      ((S.filter fun x => f x = q.1).card : ℝ) * (T.filter fun y => g y = q.2).card := by
    rw [hsumR]
    have hc := mul_le_mul_of_nonneg_right hcard hK
    linarith
  obtain ⟨q, hq, hqpop⟩ := Finset.exists_lt_of_sum_lt (s := V) (f := fun _ => K)
    (g := fun q => ((S.filter fun x => f x = q.1).card : ℝ) * (T.filter fun y => g y = q.2).card)
    (by simpa only [Finset.sum_const, nsmul_eq_mul] using htotal)
  obtain ⟨hq, hqd⟩ := Finset.mem_filter.mp hq
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp hq
  exact ⟨q.1, hu, q.2, hv, hqd, hqpop⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/FourierGridMargin.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem fourier_grid_margin_of_prime_scale (T R : ℝ) (L : ℕ)
    (hT : 1 ≤ T) (hL : (L : ℝ) ≤ Real.exp (T / 50))
    (hR : Real.exp (10 * T) ≤ R) :
    (L : ℝ) ^ 6 + Real.exp (-200 * T) ≤ R := by
  have hpow : (L : ℝ) ^ 6 ≤ Real.exp T := by
    calc
      _ ≤ Real.exp (T / 50) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hL 6
      _ = Real.exp (6 * (T / 50)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hsmall : Real.exp (-200 * T) ≤ Real.exp T := Real.exp_le_exp.mpr (by linarith)
  have hfactor : (2 : ℝ) ≤ Real.exp (9 * T) := by linarith [Real.add_one_le_exp (9 * T)]
  calc
    _ ≤ 2 * Real.exp T := by linarith
    _ ≤ Real.exp (9 * T) * Real.exp T := mul_le_mul_of_nonneg_right hfactor (Real.exp_nonneg _)
    _ = Real.exp (10 * T) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ R := hR

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterParameterChoice.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann


theorem character_gap_choice (a Ctotal Aend Bword Cdy ε : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧
      2 * ((2 * Real.log (3 / a) + 3 + 2 * Ctotal) +
        (Aend + 2 * Bword + 1) + 2) ≤ B ∧
      2 * (Aend + 2 * Bword + 3) +
        (Cdy / a + max (Real.log 3) 0 + ε) + Real.log 2 + 6 ≤ B + 20 * Real.log a := by
  let Brepeat := 2 * ((2 * Real.log (3 / a) + 3 + 2 * Ctotal) +
    (Aend + 2 * Bword + 1) + 2)
  let Banchor := 2 * (Aend + 2 * Bword + 3) +
    (Cdy / a + max (Real.log 3) 0 + ε) + Real.log 2 + 6 - 20 * Real.log a
  refine ⟨max 1 (max Brepeat Banchor), le_max_left _ _, ?_, ?_⟩
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · have hh := (le_max_right Brepeat Banchor).trans (le_max_right 1 (max Brepeat Banchor))
    dsimp only [Banchor] at hh
    linarith


theorem character_depth_and_mass_budget (c δ Cmass Cfinal B B₁ : ℝ)
    (hc : 0 < c) (hδ : 0 < δ) (_hCmass : 0 ≤ Cmass) (Kmin : ℕ) :
    ∃ K : ℕ, Kmin ≤ K ∧ ∀ k : ℕ, K ≤ k →
      1 ≤ k ∧ 1 ≤ cellRoleScale k ∧
      Cfinal + (B + 20 * Real.log (cellRoleScale k) + 1) + 2 * B₁ + 1 ≤
        ((k - 1 : ℕ) : ℝ) * Real.log 2 - 1 ∧
      4 * Cmass *
        (characterTargetLabelBound c δ k + (k + 1) + (k + 1) : ℕ) ≤ cellRoleScale k := by
  let C := Cfinal + B + 2 * B₁ + 2 + Real.log 2
  let b := (4 * max Cmass 1)⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨K, hK, hh⟩ := character_selection_depth c δ C b hc hδ hb Kmin
  refine ⟨K, hK, fun k hk => ?_⟩
  obtain ⟨hk1, hz, hentropy, hcount⟩ := hh k hk
  refine ⟨hk1, hz, ?_, ?_⟩
  · have hkcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk1, Nat.cast_one]
    rw [hkcast]
    dsimp only [C] at hentropy
    nlinarith only [hentropy]
  · have hmax : 0 < 4 * max Cmass 1 := by positivity
    have hcount' :
        (characterTargetLabelBound c δ k + (k + 1) + (k + 1) : ℕ) ≤
          cellRoleScale k / (4 * max Cmass 1) := by
      simpa only [b, div_eq_mul_inv, mul_comm] using hcount
    have hprod := (le_div_iff₀ hmax).mp hcount'
    have hcmax : 4 * Cmass ≤ 4 * max Cmass 1 := by
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
    have hnat : (0 : ℝ) ≤ (characterTargetLabelBound c δ k + (k + 1) + (k + 1) : ℕ) :=
      Nat.cast_nonneg _
    nlinarith only [hprod, mul_le_mul_of_nonneg_right hcmax hnat]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterDepthParameters.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter

theorem character_strong_gap_choice (a Ctotal Aend Bword Cdy ε : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ 2 * (Aend + 2 * Bword + 3) + 5 ≤ B ∧
      2 * ((2 * Real.log (3 / a) + 3 + 2 * Ctotal) +
        (Aend + 2 * Bword + 1) + 2) ≤ B ∧
      2 * (Aend + 2 * Bword + 3) +
        (Cdy / a + max (Real.log 3) 0 + ε) + Real.log 2 + 6 ≤ B + 20 * Real.log a := by
  obtain ⟨B, hB, hrepeat, hanchor⟩ := character_gap_choice a Ctotal Aend Bword Cdy ε
  let B' := max B (2 * (Aend + 2 * Bword + 3) + 5)
  have hBB : B ≤ B' := le_max_left _ _
  exact ⟨B', hB.trans hBB, le_max_right _ _, hrepeat.trans hBB, by linarith only [hanchor, hBB]⟩


theorem character_complete_depth_cutoff (c δ Cmass Cfinal B B₁ C₀ : ℝ)
    (hc : 0 < c) (hδ : 0 < δ) (hCmass : 0 ≤ Cmass) (hC₀ : 0 < C₀) (Kmin : ℕ) :
    ∃ K : ℕ, Kmin ≤ K ∧ 20000 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      1 < cellRoleScale k ∧ C₀ ≤ Real.exp ((k : ℝ) / 10000) ∧
      Cfinal + (B + 20 * Real.log (cellRoleScale k) + 1) + 2 * B₁ + 1 ≤
        ((k - 1 : ℕ) : ℝ) * Real.log 2 - 1 ∧
      4 * Cmass *
        (characterTargetLabelBound c δ k + (k + 1) + (k + 1) : ℕ) ≤ cellRoleScale k := by
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge (10000 * Real.log C₀)
  obtain ⟨K, hK, hdepth⟩ := character_depth_and_mass_budget c δ Cmass Cfinal B B₁ hc hδ hCmass
    (max Kmin (max 20000 K₀))
  refine ⟨K, (le_max_left _ _).trans hK,
    (le_max_left _ _).trans ((le_max_right _ _).trans hK), ?_⟩
  intro k hk
  obtain ⟨hk1, _, hentropy, hmass⟩ := hdepth k hk
  have hscale : 1 < cellRoleScale k := by
    apply Real.one_lt_exp_iff.mpr
    unfold cellRoleEpsilon
    have hkpos : (0 : ℝ) < k := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 1) hk1
    positivity
  have hK₀k : K₀ ≤ k :=
    (le_max_right 20000 K₀).trans ((le_max_right Kmin _).trans (hK.trans hk))
  have hkR : (K₀ : ℝ) ≤ k := by exact_mod_cast hK₀k
  have hlog : Real.log C₀ ≤ (k : ℝ) / 10000 := by linarith only [hK₀, hkR]
  have hC : C₀ ≤ Real.exp ((k : ℝ) / 10000) :=
    (Real.log_le_iff_le_exp hC₀).mp hlog
  exact ⟨hscale, hC, hentropy, hmass⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterFixedParameters.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann


theorem exists_character_fixed_parameters (a β c δ Ctotal C₀ : ℝ)
    (hβ : 0 < β) (hc : 0 < c) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hC₀ : 0 < C₀) (Kmin : ℕ) :
    let Aend := 8 * β + 10
    let Bword := β + 1 - 2 * Real.log δ
    let B₁ := Aend + 2 * Bword + 3
    let Cdy := β + Real.log ((Real.log 2)⁻¹ + 1)
    let Cfinal := β + 1 + Real.log ((Real.log 2)⁻¹ + 1) + max (Real.log 3) 0 + 1
    0 ≤ Bword ∧ 0 ≤ B₁ ∧ ∃ B : ℝ, 1 ≤ B ∧ 2 * B₁ + 5 ≤ B ∧
      2 * ((2 * Real.log (3 / a) + 3 + 2 * Ctotal) +
        (Aend + 2 * Bword + 1) + 2) ≤ B ∧
      2 * B₁ + (Cdy / a + max (Real.log 3) 0 + 1) + Real.log 2 + 6 ≤
        B + 20 * Real.log a ∧
      ∃ K : ℕ, Kmin ≤ K ∧ 20000 ≤ K ∧ ∀ k : ℕ, K ≤ k →
        1 < cellRoleScale k ∧ C₀ ≤ Real.exp ((k : ℝ) / 10000) ∧
        Cfinal + (B + 20 * Real.log (cellRoleScale k) + 1) + 2 * B₁ + 1 ≤
          ((k - 1 : ℕ) : ℝ) * Real.log 2 - 1 ∧
        4 * (β + 1) *
          (characterTargetLabelBound c δ k + (k + 1) + (k + 1) : ℕ) ≤ cellRoleScale k := by
  intro Aend Bword B₁ Cdy Cfinal
  have hlog : Real.log δ ≤ 0 := Real.log_nonpos hδ.le hδ1
  have hword : 0 ≤ Bword := by dsimp only [Bword]; linarith only [hβ, hlog]
  have hB₁ : 0 ≤ B₁ := by dsimp only [B₁, Aend]; linarith only [hβ, hword]
  obtain ⟨B, hB, hstrong, hrepeat, hanchor⟩ :=
    character_strong_gap_choice a Ctotal Aend Bword Cdy 1
  obtain ⟨K, hK, hKlarge, hdepth⟩ := character_complete_depth_cutoff
    c δ (β + 1) Cfinal B B₁ C₀ hc hδ (by linarith) hC₀ Kmin
  exact ⟨hword, hB₁, B, hB, hstrong, hrepeat, hanchor, K, hK, hKlarge, hdepth⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/MixedPairHaarRegularity.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem continuous_correctedMixedPairAverage (P : PublishedProgressionInput) (Q q : ℕ)
    [NeZero q] (c : ℕ → ℕ → ℂ) :
    Continuous (correctedMixedPairAverage P Q q c) := by
  unfold correctedMixedPairAverage
  apply continuous_const.mul
  apply continuous_finsetSum
  intro z _
  exact continuous_const.mul (continuous_pageGiantWeight P Q q _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/MixedPairIntegral.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators

theorem finite_mixed_pair_sum_norm {A : Type*} [Fintype A]
    (u v r s center C : ℝ) (hu : 1 ≤ u) (hr : 1 ≤ r)
    (huv : u ≤ v) (hrs : r ≤ s) (hv : v ≤ u + 1) (hs : s ≤ r + 1)
    (hcenter : v ≤ center + 1) (hC : 0 ≤ C) (w : A → ℂ)
    (F : A → ℝ → ℝ → ℂ) (hmeas : ∀ a, Measurable (Function.uncurry (F a)))
    (K : A → ℝ) (hK : ∀ a, 0 ≤ K a)
    (hbound : ∀ a x, x ∈ Set.Ioc u v → ∀ y, y ∈ Set.Ioc r s → ‖F a x y‖ ≤ K a)
    (hmean : ∀ x ∈ Set.Ioc u v, ∀ y ∈ Set.Ioc r s, ‖∑ a, w a * F a x y‖ ≤ C) :
    ‖∑ a, w a * ∫ x in Set.Ioc u v, ∫ y in Set.Ioc r s,
      F a x y * (Real.exp (x - center) : ℂ) / (y : ℂ)‖ ≤
      (2 * Real.exp 1 * C) / r := by
  let F' := fun a x y => ((x * Real.exp (x - center) : ℝ) : ℂ) * F a x y
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hv0 : 0 ≤ v := hu0.le.trans huv
  have he (x : ℝ) (hx : x ∈ Set.Ioc u v) :
      0 ≤ x * Real.exp (x - center) ∧ x * Real.exp (x - center) ≤ v * Real.exp 1 := by
    have hx0 : 0 ≤ x := hu0.le.trans hx.1.le
    refine ⟨mul_nonneg hx0 (Real.exp_nonneg _), ?_⟩
    exact mul_le_mul hx.2 (Real.exp_le_exp.mpr (by linarith [hx.2]))
      (Real.exp_nonneg _) hv0
  have hm (a : A) : Measurable (Function.uncurry (F' a)) := by
    have hscalar : Measurable (fun z : ℝ × ℝ => ((z.1 * Real.exp (z.1 - center) : ℝ) : ℂ)) := by
      fun_prop
    exact hscalar.mul (hmeas a)
  have hpoint (a : A) (x : ℝ) (hx : x ∈ Set.Ioc u v) (y : ℝ) (hy : y ∈ Set.Ioc r s) :
      ‖F' a x y‖ ≤ (v * Real.exp 1) * K a := by
    dsimp only [F']
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (he x hx).1]
    exact mul_le_mul (he x hx).2 (hbound a x hx y hy) (norm_nonneg _) (by positivity)
  have hmean' (x : ℝ) (hx : x ∈ Set.Ioc u v) (y : ℝ) (hy : y ∈ Set.Ioc r s) :
      ‖∑ a, w a * F' a x y‖ ≤ v * Real.exp 1 * C := by
    have hh : (∑ a, w a * F' a x y) =
        ((x * Real.exp (x - center) : ℝ) : ℂ) * ∑ a, w a * F a x y := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      dsimp only [F']
      ring
    rw [hh, norm_mul, Complex.norm_real, Real.norm_of_nonneg (he x hx).1]
    exact mul_le_mul (he x hx).2 (hmean x hx y hy) (norm_nonneg _) (by positivity)
  have hh := finite_harmonic_pair_sum_norm u v r s (v * Real.exp 1 * C)
    hu hr huv hrs hv hs (by positivity) w F' hm
    (fun a => (v * Real.exp 1) * K a) (fun a => mul_nonneg (by positivity) (hK a))
    hpoint hmean'
  have heq (a : A) : (∫ x in Set.Ioc u v, ∫ y in Set.Ioc r s,
      F a x y * (Real.exp (x - center) : ℂ) / (y : ℂ)) =
      ∫ x in Set.Ioc u v, ∫ y in Set.Ioc r s, F' a x y / ((x : ℂ) * (y : ℂ)) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    apply setIntegral_congr_fun measurableSet_Ioc
    intro y hy
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (hu0.trans hx.1)
    have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (hr0.trans hy.1)
    dsimp only [F']
    push_cast
    field_simp
  simp_rw [heq]
  apply hh.trans
  have hratio : v / u ≤ 2 := (div_le_iff₀ hu0).mpr (by linarith)
  calc
    v * Real.exp 1 * C / (u * r) = (v / u) * (Real.exp 1 * C / r) := by ring
    _ ≤ 2 * (Real.exp 1 * C / r) :=
      mul_le_mul_of_nonneg_right hratio (div_nonneg (mul_nonneg (Real.exp_nonneg _) hC) hr0.le)
    _ = _ := by ring

end Ostmann

end OAI

end
