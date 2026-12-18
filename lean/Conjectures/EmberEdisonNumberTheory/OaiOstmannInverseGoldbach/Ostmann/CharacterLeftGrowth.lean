import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityLocalizedPolynomial
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedAnchorBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterDepthChoice
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MixedExternalSupportedEnergy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterFullPrimeCells
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRegularTemplate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CosecantRowSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WeightedRieszRectangle
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseCoverageContradiction

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterRightLogDerivativeBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem character_logDeriv_right_uniform_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter) (s : ℂ), 2 ≤ s.re → ‖logDeriv χ.L s‖ ≤ C := by
  let f : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
  let C : ℝ := ∑' n, ‖LSeries.term f (2 : ℂ) n‖
  have hsum : LSeriesSummable f (2 : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)
  have hC : 0 ≤ C := tsum_nonneg (fun _ => norm_nonneg _)
  refine ⟨C + 1, by positivity, ?_⟩
  intro χ s hs
  have hcs : LSeriesSummable (characterMangoldtCoefficient χ) s :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ.character (by linarith)
  have hterm (n : ℕ) : ‖LSeries.term (characterMangoldtCoefficient χ) s n‖ ≤
      ‖LSeries.term f (2 : ℂ) n‖ := by
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
    rw [show (2 : ℂ).re = (2 : ℝ) by norm_num]
    split_ifs with hn
    · exact le_rfl
    · have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      apply div_le_div₀ (norm_nonneg _) _ (Real.rpow_pos_of_pos hnpos _)
        (Real.rpow_le_rpow_of_exponent_le hn1 hs)
      dsimp only [characterMangoldtCoefficient, f]
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.character.norm_le_one _)
  calc
    ‖logDeriv χ.L s‖ = ‖LSeries (characterMangoldtCoefficient χ) s‖ := by
      rw [χ.mangoldt_LSeries_eq s (by linarith), logDeriv_apply, neg_div, norm_neg]
    _ ≤ ∑' n, ‖LSeries.term (characterMangoldtCoefficient χ) s n‖ :=
      norm_tsum_le_tsum_norm hcs.norm
    _ ≤ C := hcs.norm.tsum_le_tsum hterm hsum.norm
    _ ≤ C + 1 := by linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterCompletedDivergence.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Filter Set
open scoped Topology Classical

theorem PrimitiveComplexCharacter.gammaFactor_differentiableAt_pos
    (χ : PrimitiveComplexCharacter) (s : ℂ) (hs : 0 < s.re) :
    DifferentiableAt ℂ (DirichletCharacter.gammaFactor χ.character) s := by
  have hreg (z : ℂ) (hz : 0 < z.re) : ∀ k : ℕ, z / 2 ≠ -(k : ℂ) := by
    intro k hk
    have hh := congrArg Complex.re hk
    simp only [div_ofNat_re, neg_re, natCast_re] at hh
    linarith [Nat.cast_nonneg (α := ℝ) k]
  by_cases hc : χ.character.Even
  · rw [show DirichletCharacter.gammaFactor χ.character = Complex.Gammaℝ from
      funext (fun u => by simp [DirichletCharacter.gammaFactor, hc])]
    exact gammaReal_differentiableAt s (hreg s hs)
  · rw [show DirichletCharacter.gammaFactor χ.character =
        Complex.Gammaℝ ∘ (fun u : ℂ => u + 1) from
      funext (fun u => by simp [DirichletCharacter.gammaFactor, hc])]
    exact (gammaReal_differentiableAt (s + 1)
      (hreg _ (by simpa using (show 0 < s.re + 1 by linarith)))).comp
      (f := fun u : ℂ => u + 1) s (differentiableAt_id.add_const (1 : ℂ))

theorem PrimitiveComplexCharacter.completed_logDeriv_eq_add
    (χ : PrimitiveComplexCharacter) (s : ℂ) (hs : 1 ≤ s.re) :
    logDeriv χ.completed s = logDeriv χ.L s +
      logDeriv (DirichletCharacter.gammaFactor χ.character) s := by
  have hspos : 0 < s.re := by linarith
  have hne : DirichletCharacter.gammaFactor χ.character s ≠ 0 := by
    have hh := χ.gammaInverse_ne_zero s hspos
    intro hz
    apply hh
    simp [PrimitiveComplexCharacter.gammaInverse, hz]
  have he : χ.completed =ᶠ[𝓝 s] (fun z => χ.L z * DirichletCharacter.gammaFactor χ.character z) := by
    have hopen : IsOpen {z : ℂ | (0 : ℝ) < z.re} :=
      isOpen_lt (continuous_const : Continuous (fun _ : ℂ => (0 : ℝ))) Complex.continuous_re
    have hmem : s ∈ {z : ℂ | (0 : ℝ) < z.re} := hspos
    filter_upwards [hopen.mem_nhds hmem] with z hz
    exact χ.completed_eq_L_mul_gamma z hz
  rw [(logDeriv_congr_nhds he).self_of_nhds]
  exact logDeriv_fun_mul s (χ.L_ne_zero_one_le_re s hs) hne
    (χ.L_analytic s).differentiableAt (χ.gammaFactor_differentiableAt_pos s hspos)

theorem completed_logDeriv_sample_re_tendsto (χ : PrimitiveComplexCharacter) :
    Tendsto (fun n => (logDeriv χ.completed (characterGammaSample χ n)).re) atTop atTop := by
  obtain ⟨C, hC, hbound⟩ := character_logDeriv_right_uniform_bound
  apply tendsto_atTop.2
  intro b
  have hh := (characterGamma_logDeriv_sample_re_tendsto χ).eventually_ge_atTop (b + C)
  filter_upwards [hh, eventually_ge_atTop 1] with n hn hn1
  have hs2 : 2 ≤ (characterGammaSample χ n).re := by
    have hb := characterGammaSample_re_lower χ n
    have hnreal : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith
  have hb := hbound χ (characterGammaSample χ n) hs2
  have hr := (neg_le_abs ((logDeriv χ.L (characterGammaSample χ n)).re)).trans
    (abs_re_le_norm (logDeriv χ.L (characterGammaSample χ n)))
  rw [χ.completed_logDeriv_eq_add _ (by linarith), add_re]
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterTargetWords.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

structure CharacterTargetWord (P : Finset ℕ) (F : ℕ → ℂ)
    (c δ U : ℝ) (k : ℕ) (T : ℝ) where
  shell : ℕ
  indices : List ℕ
  shell_le : shell ≤ 5 * k
  rich : c ≤ ∑ p ∈ loglogShell P (U + shell), (p : ℝ)⁻¹
  lower : Real.log T - 2 * (k : ℝ) / 10000 ≤ U + shell
  upper : U + shell + 1 ≤ Real.log T - (k : ℝ) / 10000
  cells : ∀ h ∈ indices,
    δ * c / (32 * Real.exp (U + shell)) ≤
      finiteCellMass (loglogShell P (U + shell)) primeLogIndex (fun p => (p : ℝ)⁻¹) h ∧
    (∑ p : loglogShell P (U + shell), primeCellWordPrior _ h p) = 1 ∧
    δ / 2 ≤ (∑ p : loglogShell P (U + shell), (primeCellWordPrior _ h p : ℂ) * F p).re
  error : |(indices.sum : ℝ) - T| < 64 / (δ * c)
  length_le : (indices.length : ℝ) ≤ 256 / (δ * c) * Real.exp (2 * (k : ℝ) / 10000)

theorem CharacterTargetWord.length_pos {P : Finset ℕ} {F : ℕ → ℂ} {c δ U T : ℝ} {k : ℕ}
    (w : CharacterTargetWord P F c δ U k T) (hT : 64 / (δ * c) < T) (hT0 : 0 ≤ T) :
    0 < w.indices.length := by
  by_contra! hn
  have he : w.indices = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
  have hh := w.error
  rw [he, List.sum_nil, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg hT0] at hh
  exact (not_lt_of_ge hT.le) hh


theorem PublishedProgressionInput.character_target_words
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
      ∀ T : Option (Fin k) → ℝ,
      (∀ j, (2 : ℝ) ^ (k - 1) * τ / 4 ≤ T j) →
      (∀ j, T j ≤ 600 * (4 : ℝ) ^ k * τ) →
      ∃ w : ∀ j, CharacterTargetWord P F c δ U k (T j),
        (∀ j, 0 < (w j).indices.length) ∧
        (∑ j, ((w j).indices.length : ℝ)) ≤
          (k + 1 : ℕ) * (256 / (δ * c) * Real.exp (2 * (k : ℝ) / 10000)) := by
  obtain ⟨C, hC, hwords⟩ := P0.target_prime_word c δ hc hδ
  refine ⟨C, hC, ?_⟩
  filter_upwards [hwords, Real.tendsto_exp_atTop.eventually
    (eventually_gt_atTop (4 * (64 / (δ * c))))] with U hw hU
  intro k hk hCk τ hτ hτlo hτhi P F hP hF hrich htest T hTlo hThi
  have hchoice : ∀ j, Nonempty (CharacterTargetWord P F c δ U k (T j)) := by
    intro j
    obtain ⟨s, n, w, hs, hr, hlo, hhi, hn, hcells, herr, hlength⟩ :=
      hw k hk hCk τ hτ hτlo hτhi P F hP hF hrich htest (T j) (hTlo j) (hThi j)
    exact ⟨⟨s, w, hs, hr, hlo, hhi, hcells, herr, by simpa only [hn] using hlength⟩⟩
  let w : ∀ j, CharacterTargetWord P F c δ U k (T j) := fun j => Classical.choice (hchoice j)
  refine ⟨w, ?_, ?_⟩
  · intro j
    have hτU : Real.exp U ≤ τ := by
      simpa only [Real.exp_log hτ] using Real.exp_le_exp.mpr hτlo
    have hp : (1 : ℝ) ≤ 2 ^ (k - 1) := one_le_pow₀ (by norm_num)
    have htau := mul_le_mul_of_nonneg_right hp hτ.le
    have ht : 64 / (δ * c) < T j := by nlinarith only [hU, hτU, htau, hTlo j]
    exact (w j).length_pos ht ((by positivity : 0 < 64 / (δ * c)).trans ht).le
  · calc
      _ ≤ ∑ _j : Option (Fin k),
          256 / (δ * c) * Real.exp (2 * (k : ℝ) / 10000) :=
        Finset.sum_le_sum (fun j _ => (w j).length_le)
      _ = _ := by simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterTargetCount.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem character_target_cell_count {P : Finset ℕ} {F : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T : Option (Fin k) → ℝ}
    (w : ∀ j, CharacterTargetWord P F c δ U k (T j)) :
    (((∑ j : Fin k, (w (some j)).indices.length) + (w none).indices.length + 2 * k : ℕ) : ℝ) ≤
      cellRoleCountBound (256 / (δ * c) + 2) k := by
  let p := Real.exp (2 * (k : ℝ) / 10000)
  have hp : 1 ≤ p := Real.one_le_exp_iff.mpr (by positivity)
  have ht : (∑ j : Option (Fin k), ((w j).indices.length : ℝ)) ≤
      ((k : ℝ) + 1) * (256 / (δ * c) * p) := by
    calc
      _ ≤ ∑ _j : Option (Fin k), (256 / (δ * c) * p) :=
        Finset.sum_le_sum (fun j _ => (w j).length_le)
      _ = _ := by simp
  rw [Fintype.sum_option] at ht
  have hk := Nat.cast_nonneg (α := ℝ) k
  have hh := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2 * ((k : ℝ) + 1))
  unfold cellRoleCountBound cellRoleEpsilon
  have he : 2 * (1 / 10000 : ℝ) * k = 2 * (k : ℝ) / 10000 := by ring
  rw [he]
  change _ ≤ (256 / (δ * c) + 2) * ((k : ℝ) + 1) * p
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
  nlinarith only [ht, hk, hh]


theorem character_target_active_count {P : Finset ℕ} {F : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T : Option (Fin k) → ℝ}
    (w : ∀ j, CharacterTargetWord P F c δ U k (T j)) :
    ((1 + ((∑ j : Fin k, (w (some j)).indices.length) + 2 * k) : ℕ) : ℝ) ≤
      cellRoleCountBound (256 / (δ * c) + 3) k := by
  have hc := character_target_cell_count w
  have hp : 1 ≤ Real.exp (2 * cellRoleEpsilon * k) :=
    Real.one_le_exp_iff.mpr (by unfold cellRoleEpsilon; positivity)
  have hk := Nat.cast_nonneg (α := ℝ) k
  have hf := Nat.cast_nonneg (α := ℝ) (w none).indices.length
  have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ (k : ℝ) + 1 by positivity)
  unfold cellRoleCountBound at hc ⊢
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] at hc ⊢
  nlinarith only [hc, hk, hf, hh]

theorem character_target_total_with_top {P : Finset ℕ} {F : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T : Option (Fin k) → ℝ}
    (w : ∀ j, CharacterTargetWord P F c δ U k (T j)) :
    ((1 + ((∑ j : Fin k, (w (some j)).indices.length) + (w none).indices.length + 2 * k) : ℕ) : ℝ) ≤
      cellRoleCountBound (256 / (δ * c) + 3) k := by
  have hc := character_target_cell_count w
  have hp : 1 ≤ Real.exp (2 * cellRoleEpsilon * k) :=
    Real.one_le_exp_iff.mpr (by unfold cellRoleEpsilon; positivity)
  have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ (k : ℝ) + 1 by positivity)
  have hk := Nat.cast_nonneg (α := ℝ) k
  unfold cellRoleCountBound at hc ⊢
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] at hc ⊢
  nlinarith only [hc, hh, hk]


theorem eventual_character_target_role_budget (c δ C ε : ℝ)
    (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ (P : Finset ℕ) (F : ℕ → ℂ) (U : ℝ)
      (T : Option (Fin k) → ℝ) (w : ∀ j, CharacterTargetWord P F c δ U k (T j)),
      4 * C * (1 + ((∑ j : Fin k, (w (some j)).indices.length) +
        (w none).indices.length + 2 * k) : ℕ) ≤ ε * cellRoleScale k := by
  filter_upwards [eventual_anchor_role_budget (256 / (δ * c) + 3) C ε hC hε] with k hk
  intro P F U T w
  exact hk _ (character_target_total_with_top w)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterNonbulkBudget.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

noncomputable def selectedNonbulkCost {I : Type*} [Fintype I]
    (ρ : I → CopyScheduleRole) (n m : ℕ) (bulk : Fin m ↪ I)
    (hbulk : ∀ i, ρ (bulk i) = .word) (mass : CopyScheduleH ρ n → ℝ) : ℝ :=
  (Fintype.card (SelectedNonbulkH ρ n m bulk hbulk)).factorial *
    ∏ h : SelectedNonbulkH ρ n m bulk hbulk, (mass h.val)⁻¹

theorem eventual_selected_nonbulk_cost (n B : ℕ) (c ε z : ℝ)
    (hc : 0 ≤ c) (hε : 0 < ε) (hz : 0 < z)
    (hbudget : 4 * c * B ≤ ε * z) :
    ∀ᶠ L : ℝ in atTop, ∀ {I : Type*} [Fintype I]
      (ρ : I → CopyScheduleRole) (m : ℕ) (bulk : Fin m ↪ I)
      (hbulk : ∀ i, ρ (bulk i) = .word),
      z * L / 2 ≤ (m : ℝ) →
      Nat.card {i : I // i ∉ Set.range bulk ∧ ρ i ≠ .outside} ≤ B →
      ∀ mass : CopyScheduleH ρ n → ℝ,
      (∀ h : SelectedNonbulkH ρ n m bulk hbulk, Real.exp (-c * L) ≤ mass h.val) →
      selectedNonbulkCost ρ n m bulk hbulk mass ≤
        Real.exp (ε * (2 ^ n : ℕ) * (m : ℝ)) := by
  filter_upwards [eventual_selected_anchor_nonbulk_cost n B c ε z hc hε hz hbudget] with L hL
  intro I instI ρ m bulk hbulk hm hcard mass hmass
  exact hL ρ m bulk hbulk hm (by simpa only [Nat.card_eq_fintype_card] using hcard) mass hmass

theorem eventual_character_nonbulk_cost {k : ℕ} (r : Fin k → ℕ) (f n : ℕ)
    (c ε z : ℝ) (hc : 0 ≤ c) (hε : 0 < ε) (hz : 0 < z)
    (hbudget : 4 * c * (1 + ((∑ j, r j) + 2 * k) : ℕ) ≤ ε * z) :
    ∀ᶠ L : ℝ in atTop, ∀ m : ℕ, z * L / 2 ≤ (m : ℝ) →
    let ρ := fun i : Σ v, Fin (characterSize m r f v) => characterRole k i.1
    ∀ mass : CopyScheduleH ρ n → ℝ,
    (∀ h : SelectedNonbulkH ρ n m (characterBulk m r f) (characterBulk_role m r f),
      Real.exp (-c * L) ≤ mass h.val) →
    selectedNonbulkCost ρ n m (characterBulk m r f) (characterBulk_role m r f) mass ≤
      Real.exp (ε * (2 ^ n : ℕ) * (m : ℝ)) := by
  filter_upwards [eventual_selected_nonbulk_cost n (1 + ((∑ j, r j) + 2 * k))
    c ε z hc hε hz hbudget] with L hL
  intro m hm ρ mass hmass
  have hcard := character_original_nonbulk_card m r f
  rw [← Nat.card_eq_fintype_card] at hcard
  exact hL ρ m (characterBulk m r f) (characterBulk_role m r f) hm hcard mass hmass

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterComparisonCounts.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical

theorem characterSize_le (k m N : ℕ) (r : Fin k → ℕ) (f : ℕ)
    (hr : ∀ j, r j ≤ N) (hf : f ≤ N) (v : CharacterRole k) :
    characterSize m r f v ≤ m + N + 1 := by
  rcases v with ⟨b, v⟩
  cases v with
  | none => change m + 1 ≤ _; omega
  | some v =>
    rcases v with j | (a | u)
    · exact (hr j).trans (by omega)
    · change 1 ≤ _; omega
    · exact hf.trans (by omega)

theorem characterSize_linear_bound (m N : ℕ) :
    ((m + N + 1 : ℕ) : ℝ) ≤ ((N : ℝ) + 2) * (1 + (m : ℝ)) := by
  have hm := Nat.cast_nonneg (α := ℝ) m
  have hN := Nat.cast_nonneg (α := ℝ) N
  push_cast
  nlinarith

theorem character_interval_complexity (k n : ℕ) (hn : n ≤ k)
    (lo hi : CharacterRole k → ℕ) :
    (∀ j ≤ n, ∀ r ∈ atomIntervalRanges (characterRole k) lo hi j, r.atoms.length ≤ 1) ∧
      ∀ j ≤ n, (atomIntervalRanges (characterRole k) lo hi j).length ≤
        3 ^ k * Fintype.card (CharacterRole k) := by
  refine ⟨fun j _ r hr => (atomIntervalRanges_singleton _ lo hi j r hr).le, ?_⟩
  intro j hj
  exact atomIntervalRanges_length_le _ lo hi k j (hj.trans hn)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterLiftCellBounds.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

noncomputable def characterLiftCellBound {k : ℕ} (m : ℕ) (r : Fin k → ℕ) (f d : ℕ)
    (bound : (Σ v, Fin (characterCellSize r f v)) → ℕ) :
    (Σ v, Fin (characterSize m r f v)) → ℕ
  | ⟨(_, none), _⟩ => d
  | ⟨(_, some v), i⟩ => bound ⟨v, i⟩

@[simp] theorem characterLiftCellBound_nonword {k : ℕ} (m : ℕ) (r : Fin k → ℕ)
    (f d : ℕ) (bound : (Σ v, Fin (characterCellSize r f v)) → ℕ)
    (sgn : Bool) (v : CharacterCell k) (i : Fin (characterCellSize r f v)) :
    characterLiftCellBound m r f d bound ⟨(sgn, some v), i⟩ = bound ⟨v, i⟩ := rfl

theorem characterLiftCellBound_support {k : ℕ} (m : ℕ) (r : Fin k → ℕ) (f : ℕ)
    (P : Finset ℕ) (Q : Fin (m + 1) → Finset ℕ)
    (R : (v : CharacterCell k) → Fin (characterCellSize r f v) → Finset ℕ)
    (hQP : ∀ i, Q i ⊆ P)
    (lo hi : (Σ v, Fin (characterCellSize r f v)) → ℕ)
    (hcell : ∀ v i p, p ∈ R v i → lo ⟨v, i⟩ ≤ p ∧ p ≤ hi ⟨v, i⟩) :
    ∀ i p, p ∈ characterFullPrimeCells m r f Q R i →
      characterLiftCellBound m r f 0 lo i ≤ p ∧
      p ≤ characterLiftCellBound m r f (P.sup id) hi i := by
  rintro ⟨⟨sgn, v⟩, i⟩ p hp
  cases v with
  | none => exact ⟨Nat.zero_le _, Finset.le_sup (f := id) (hQP i hp)⟩
  | some v => exact hcell v i p hp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterRoundedEndpoint.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical

noncomputable def characterEndpointFactor (k : ℕ) : ℝ := 1000 * (4 : ℝ) ^ k
noncomputable def characterRoundedEndpoint (k : ℕ) (v : ℝ) : ℕ :=
  ⌊Real.exp (characterEndpointFactor k * Real.exp v)⌋₊
noncomputable def characterRoundedTau (k : ℕ) (v : ℝ) : ℝ :=
  Real.log (characterRoundedEndpoint k v : ℝ) / characterEndpointFactor k

theorem characterEndpointFactor_pos (k : ℕ) : 0 < characterEndpointFactor k := by
  unfold characterEndpointFactor
  positivity

theorem character_rounded_endpoint_bounds (k : ℕ) (v U : ℝ) (hv : 2 ≤ v) (hUv : U + 1 ≤ v) :
    let X := characterRoundedEndpoint k v
    let τ := characterRoundedTau k v
    1 ≤ X ∧ (X : ℝ) = Real.exp (characterEndpointFactor k * τ) ∧
      2 ≤ τ ∧ (19 / 20 : ℝ) * Real.exp v ≤ τ ∧ τ ≤ Real.exp v ∧
      U ≤ Real.log τ ∧ Real.log τ ≤ v ∧
      Real.log (Real.log (X : ℝ)) ≤ v + Real.log (characterEndpointFactor k) := by
  intro X τ
  have hC := characterEndpointFactor_pos k
  have hCbig : 1000 ≤ characterEndpointFactor k := by
    have hp : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
    unfold characterEndpointFactor
    linarith
  have he : 3 ≤ Real.exp v := by linarith [Real.add_one_le_exp v]
  have hT : 1 ≤ characterEndpointFactor k * Real.exp v := by nlinarith
  have hf := floor_exp_log_bounds (characterEndpointFactor k * Real.exp v) hT
  have hXp : (0 : ℝ) < X := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 1) hf.1
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have htlo : (19 / 20 : ℝ) * Real.exp v ≤ τ := by
    apply (le_div_iff₀ hC).mpr
    have hlow := hf.2.1
    change characterEndpointFactor k * Real.exp v - Real.log 2 ≤ Real.log (X : ℝ) at hlow
    nlinarith only [hlow, hCbig, he, hlog2]
  have hthi : τ ≤ Real.exp v := by
    apply (div_le_iff₀ hC).mpr
    exact hf.2.2.trans_eq (mul_comm _ _)
  have ht2 : 2 ≤ τ := by linarith
  have hτ : 0 < τ := by linarith
  have hidentity : characterEndpointFactor k * τ = Real.log (X : ℝ) := by
    dsimp [τ, characterRoundedTau, X]
    exact mul_div_cancel₀ _ hC.ne'
  have hU : U ≤ Real.log τ := by
    apply (Real.le_log_iff_exp_le hτ).mpr
    have hexp : Real.exp U * Real.exp 1 ≤ Real.exp v := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr hUv
    have h2 : 2 * Real.exp U ≤ Real.exp U * Real.exp 1 := by
      nlinarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1 : ℝ)) (Real.exp_nonneg U)]
    nlinarith only [hexp, h2, htlo, Real.exp_nonneg v]
  refine ⟨hf.1, ?_, ht2, htlo, hthi, hU, ?_, ?_⟩
  · rw [hidentity, Real.exp_log hXp]
  · exact (Real.log_le_iff_le_exp hτ).mpr hthi
  · have hlogp : 0 < Real.log (X : ℝ) := by rw [← hidentity]; positivity
    apply (Real.log_le_iff_le_exp hlogp).mpr
    rw [Real.exp_add, Real.exp_log hC]
    exact hf.2.2.trans_eq (mul_comm _ _)


theorem character_rounded_top_shell (k : ℕ) (v U : ℝ) (hv : 2 ≤ v) (hUv : U + 1 ≤ v)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∀ p ∈ loglogShell P v, characterRoundedTau k v ≤ Real.log (p : ℝ) ∧
      Real.log (p : ℝ) ≤ 3 * characterRoundedTau k v := by
  have hb := character_rounded_endpoint_bounds k v U hv hUv
  intro p hp
  have hpp := Finset.mem_filter.mp hp
  have hr := prime_shell_log_bounds v p (hP p hpp.1) hpp.2.1 hpp.2.2
  refine ⟨hb.2.2.2.2.1.trans hr.1.le, ?_⟩
  have he : Real.exp 1 ≤ (57 / 20 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have he' := mul_le_mul_of_nonneg_right he (Real.exp_nonneg v)
  nlinarith only [hr.2, he', hb.2.2.2.1]

theorem character_rounded_anchor_pair (k : ℕ) (v U us : ℝ) (hv : 2 ≤ v)
    (hUv : U + 1 ≤ v) (hus : us + 2 ≤ v) :
    3 * Real.exp us + 3 * Real.exp v ≤ 4 * characterRoundedTau k v := by
  have hb := (character_rounded_endpoint_bounds k v U hv hUv).2.2.2.1
  have he1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he2 : 4 ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have he := Real.exp_le_exp.mpr hus
  rw [Real.exp_add] at he
  have hm := mul_le_mul_of_nonneg_left he2 (Real.exp_nonneg us)
  nlinarith only [he, hm, hb, Real.exp_nonneg v]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterIndexCutoff.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter

noncomputable def characterIndexCutoff (β L : ℝ) : ℕ := ⌈Real.exp (β * L)⌉₊

theorem primeLogIndex_le_characterIndexCutoff (β L : ℝ) (p : ℕ) (hp : p.Prime)
    (hbound : Real.log (Real.log (p : ℝ)) ≤ β * L) :
    primeLogIndex p ≤ characterIndexCutoff β L := by
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hh : Real.log (p : ℝ) ≤ Real.exp (β * L) :=
    (Real.log_le_iff_le_exp hlog).mp hbound
  have hindex : (primeLogIndex p : ℝ) ≤ characterIndexCutoff β L :=
    (primeLogIndex_bounds p hp).1.le.trans (hh.trans (Nat.le_ceil _))
  exact_mod_cast hindex

theorem eventual_character_index_cutoff (β : ℝ) (hβ : 0 < β) (k : ℕ) :
    ∀ᶠ L : ℝ in atTop, 5 * k ≤ characterIndexCutoff β L ∧
      ((characterIndexCutoff β L + 1 : ℕ) : ℝ) ≤ Real.exp ((β + 1) * L) := by
  have hlarge := (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hβ)).eventually
    (eventually_ge_atTop ((5 * k : ℕ) : ℝ))
  filter_upwards [hlarge, eventually_ge_atTop (max 0 (Real.log 3))] with L hlarge hL
  have hL0 : 0 ≤ L := (le_max_left _ _).trans hL
  have he : 1 ≤ Real.exp (β * L) := Real.one_le_exp (mul_nonneg hβ.le hL0)
  have hthree : 3 ≤ Real.exp L := by
    have hh := Real.exp_le_exp.mpr ((le_max_right _ _).trans hL)
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 3)] using hh
  constructor
  · have hh := hlarge.trans (Nat.le_ceil (Real.exp (β * L)))
    exact_mod_cast hh
  · have hceil := Nat.ceil_lt_add_one (Real.exp_nonneg (β * L))
    change (characterIndexCutoff β L : ℝ) < Real.exp (β * L) + 1 at hceil
    rw [show (β + 1) * L = β * L + L by ring, Real.exp_add]
    push_cast
    nlinarith only [hceil, he, mul_le_mul_of_nonneg_left hthree (Real.exp_nonneg (β * L))]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterLeftGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem character_L_left_growth : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter) (s : ℂ), -(3 / 4 : ℝ) ≤ s.re → s.re ≤ 1 / 2 →
      ‖χ.L s‖ ≤ C * (χ.modulus : ℝ) ^ 4 * (2 + |s.im|) * Real.exp (Real.pi * |s.im|) := by
  obtain ⟨G, hG, hGamma, hGammaInv⟩ := characterGamma_growth_bounds
  refine ⟨4 * G ^ 2, by positivity, ?_⟩
  intro χ s hs hs'
  have hq : 1 ≤ (χ.modulus : ℝ) := by exact_mod_cast χ.positive
  have hqpos : 0 < (χ.modulus : ℝ) := by exact_mod_cast χ.positive
  have hr : (1 / 2 : ℝ) ≤ (1 - s).re := by simp; linarith
  have hr' : (1 - s).re ≤ (7 / 4 : ℝ) := by simp; linarith
  have hn : ‖1 - s‖ ≤ 2 + |s.im| := by
    calc
      _ ≤ |(1 - s).re| + |(1 - s).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ _ := by
        rw [abs_of_nonneg (by linarith : 0 ≤ (1 - s).re)]
        simp only [sub_re, one_re, sub_im, one_im, zero_sub, abs_neg]
        linarith
  have hLi0 := χ.inverse.L_norm_bound_positive (1 - s) (by linarith)
  simp only [PrimitiveComplexCharacter.inverse_modulus] at hLi0
  have hLi : ‖χ.inverse.L (1 - s)‖ ≤ 4 * (χ.modulus : ℝ) * (2 + |s.im|) := by
    apply hLi0.trans
    apply (div_le_iff₀ (by linarith : 0 < (1 - s).re)).mpr
    have hmul : ‖1 - s‖ * ((χ.modulus : ℝ) + 1) ≤
        (2 + |s.im|) * (2 * (χ.modulus : ℝ)) :=
      mul_le_mul hn (by linarith) (by positivity) (by positivity)
    nlinarith [mul_nonneg (by positivity : 0 ≤ (χ.modulus : ℝ) * (2 + |s.im|))
      (sub_nonneg.mpr hr)]
  have hp : ‖(χ.modulus : ℂ) ^ (1 / 2 - s)‖ ≤ (χ.modulus : ℝ) ^ 2 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hqpos]
    calc
      _ ≤ (χ.modulus : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hq (by simp; linarith)
      _ = _ := Real.rpow_two _
  have hGa := hGamma χ.inverse (1 - s) hr hr'
  have hGi := hGammaInv χ s hs hs'
  rw [χ.L_reflection_product s (by linarith)]
  simp only [norm_mul]
  calc
    _ ≤ (χ.modulus : ℝ) ^ 2 * (χ.modulus : ℝ) *
        (4 * (χ.modulus : ℝ) * (2 + |s.im|)) * G * (G * Real.exp (Real.pi * |s.im|)) := by
      gcongr
      exact χ.rootNumber_norm_le
    _ = _ := by ring

end Ostmann

end OAI

end
