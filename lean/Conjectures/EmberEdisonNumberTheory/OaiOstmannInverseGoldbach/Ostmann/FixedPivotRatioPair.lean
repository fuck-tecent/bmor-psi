import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRegularOffDiagonal
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotTopConditions
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkWeightedErrorRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WholePrimeGrid
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MixedExternalSupportedEnergy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteTopSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicInitialStatistic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteReconstructedCoprimality
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ScheduledHistoryEmbedding
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotTopSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TopPrimeSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CosecantRowSum

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/RetainedPrimeNormalization.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem retained_prime_mass_lower (S D : Finset ℕ) (a : ℝ) (ha : 0 < a)
    (hmass : a ≤ ∑ p ∈ S, (p : ℝ)⁻¹)
    (hdeleted : (∑ p ∈ S ∩ D, (p : ℝ)⁻¹) ≤ a / 2) :
    a / 2 ≤ (∑ p ∈ S \ D, (p : ℝ)⁻¹) ∧
      0 < (∑ p ∈ S \ D, (p : ℝ)⁻¹) ∧
      (∑ p ∈ S \ D, (p : ℝ)⁻¹)⁻¹ ≤ 2 / a := by
  have hsplit := Finset.sum_inter_add_sum_sdiff S D (fun p : ℕ => (p : ℝ)⁻¹)
  have hlower : a / 2 ≤ ∑ p ∈ S \ D, (p : ℝ)⁻¹ := by linarith
  refine ⟨hlower, lt_of_lt_of_le (by positivity) hlower, ?_⟩
  have hi := inv_anti₀ (show 0 < a / 2 by positivity) hlower
  apply hi.trans_eq
  field_simp

theorem retained_prime_normalizer_rate (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (S D : Finset ℕ) (T : ℝ),
      Real.exp (-C * L) ≤ (∑ p ∈ S, (p : ℝ)⁻¹) →
      (D.card : ℝ) ≤ Real.exp (C * L) →
      Real.exp ((39 / 10000 : ℝ) * L) ≤ T →
      (∀ p ∈ S, Real.exp T ≤ (p : ℝ)) →
      0 < (∑ p ∈ S \ D, (p : ℝ)⁻¹) ∧
        (∑ p ∈ S \ D, (p : ℝ)⁻¹)⁻¹ ≤ Real.exp ((C + 1) * L) := by
  filter_upwards [arithmetic_exponent_absorption 0 (39 / 10000) 0 (2 * C) 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    eventually_ge_atTop (1 : ℝ)] with L hrate hL
  intro S D T hmass hcard hT hlow
  have hC0 : 0 ≤ C := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hsmall : 2 * C * L - T ≤ -1 := by
    simp only [zero_mul, Real.exp_zero, mul_one, pow_one] at hrate
    nlinarith [mul_nonneg hC0 hL0]
  have he : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) htwo
  have hdel : (∑ p ∈ S ∩ D, (p : ℝ)⁻¹) ≤ Real.exp (-C * L) / 2 := by
    calc
      _ ≤ (D.card : ℝ) * Real.exp (-T) := bulk_deleted_reciprocal_mass_le S D T hlow
      _ ≤ Real.exp (C * L) * Real.exp (-T) :=
        mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)
      _ = Real.exp (-C * L) * Real.exp (2 * C * L - T) := by
        simp only [← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp (-C * L) * (1 / 2) :=
        mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hsmall).trans he) (Real.exp_nonneg _)
      _ = _ := by ring
  have hm := retained_prime_mass_lower S D (Real.exp (-C * L)) (Real.exp_pos _) hmass hdel
  refine ⟨hm.2.1, hm.2.2.trans ?_⟩
  have htwo : (2 : ℝ) ≤ Real.exp L := by
    apply le_trans _ (Real.exp_le_exp.mpr hL)
    linarith [Real.add_one_le_exp 1]
  calc
    2 / Real.exp (-C * L) = 2 * Real.exp (C * L) := by
      rw [div_eq_mul_inv, ← Real.exp_neg]
      congr 2
      ring
    _ ≤ Real.exp L * Real.exp (C * L) :=
      mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)
    _ = Real.exp ((C + 1) * L) := by rw [← Real.exp_add]; congr 1; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/OriginalHarmonicMass.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators

theorem PublishedProgressionInput.primeCellSupport_harmonic_error
    (P : PublishedProgressionInput) {C : Type*} [Fintype C]
    (Q : ℕ) (hQ : 2 ≤ Q) (u v : C → ℝ)
    (hu : ∀ c, 1 ≤ u c) (huv : ∀ c, u c ≤ v c) (hshort : ∀ c, v c ≤ u c + 1)
    (hsep : ∀ c d, c ≠ d → v c ≤ u d ∨ v d ≤ u c) :
    |(∑ p ∈ primeCellSupport 1 (fun _ : C => 0) u v, (p : ℝ)⁻¹) -
      ∑ c, ∫ x in Set.Ioc (u c) (v c), (x : ℝ)⁻¹| ≤
        ∑ c, bulkPrimeErrorFactor P Q (u c) := by
  have hs : (∑ p ∈ primeCellSupport 1 (fun _ : C => 0) u v, (p : ℝ)⁻¹) =
      ∑ c, ∑ p ∈ primeLogCellSet 1 0 (u c) (v c), (p : ℝ)⁻¹ := by
    unfold primeCellSupport
    rw [Finset.sum_biUnion]
    intro c _ d _ hcd
    exact primeLogCellSet_disjoint 1 0 0 (u c) (v c) (u d) (v d) (Or.inr (hsep c d hcd))
  rw [hs, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro c _
  have he := primeLogCell_page_mass_error P hQ (by norm_num : 1 ≤ (1 : ℕ))
    (by omega : 1 ≤ Q) (by simp : Nat.Coprime 0 1) (u c) (v c) (hu c) (huv c) (hshort c)
  rw [primeLogCellMeasure_mass,
    primeGiantMeasure_one_mass P Q 0 (u c) (v c) (by linarith [hu c])] at he
  exact he


theorem deleted_harmonic_mass_le_two (S D : Finset ℕ) (a I err : ℝ)
    (ha : 0 < a) (hmass : a ≤ ∑ p ∈ S, (p : ℝ)⁻¹)
    (hdeleted : (∑ p ∈ S ∩ D, (p : ℝ)⁻¹) ≤ a / 4)
    (herror : |(∑ p ∈ S, (p : ℝ)⁻¹) - I| ≤ err) (herr : err ≤ a / 4) :
    0 < (∑ p ∈ S \ D, (p : ℝ)⁻¹) ∧
      (∑ p ∈ S \ D, (p : ℝ)⁻¹)⁻¹ * I ≤ 2 := by
  have hs := Finset.sum_inter_add_sum_sdiff S D (fun p : ℕ => (p : ℝ)⁻¹)
  have hp : 0 < ∑ p ∈ S \ D, (p : ℝ)⁻¹ := by linarith
  refine ⟨hp, ?_⟩
  rw [mul_comm, ← div_eq_mul_inv]
  apply (div_le_iff₀ hp).mpr
  have he := (abs_le.mp herror).1
  linarith

theorem PublishedProgressionInput.original_harmonic_box_mass
    (P : PublishedProgressionInput) {C : Type*} [Fintype C]
    (Q : ℕ) (hQ : 2 ≤ Q) (u v : C → ℝ)
    (hu : ∀ c, 1 ≤ u c) (huv : ∀ c, u c ≤ v c) (hshort : ∀ c, v c ≤ u c + 1)
    (hsep : ∀ c d, c ≠ d → v c ≤ u d ∨ v d ≤ u c)
    (D : Finset ℕ) (a : ℝ) (ha : 0 < a)
    (hmass : a ≤ ∑ p ∈ primeCellSupport 1 (fun _ : C => 0) u v, (p : ℝ)⁻¹)
    (hdeleted : (∑ p ∈ primeCellSupport 1 (fun _ : C => 0) u v ∩ D, (p : ℝ)⁻¹) ≤ a / 4)
    (herror : (∑ c, bulkPrimeErrorFactor P Q (u c)) ≤ a / 4) :
    (∑ p ∈ primeCellSupport 1 (fun _ : C => 0) u v \ D, (p : ℝ)⁻¹)⁻¹ *
      (∑ c, ∫ x in Set.Ioc (u c) (v c), (x : ℝ)⁻¹) ≤ 2 :=
  (deleted_harmonic_mass_le_two _ D a _ _ ha hmass hdeleted
    (P.primeCellSupport_harmonic_error Q hQ u v hu huv hshort hsep) herror).2

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeCellMassRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem double_exp_below_original_mass (b C : ℝ) (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop,
      Real.exp (-Real.exp (b * L)) ≤ Real.exp (-C * L) / 4 := by
  filter_upwards [arithmetic_exponent_absorption 0 b 0 (|C| + 4) 1 1 hb hb hb (by norm_num),
    eventually_ge_atTop (1 : ℝ)] with L hrate hL
  have hlog : Real.log 4 ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  have hC := le_abs_self C
  have hL0 : 0 ≤ L := by linarith
  simp only [zero_mul, Real.exp_zero, mul_one, pow_one] at hrate
  have hx : C * L + Real.log 4 ≤ Real.exp (b * L) := by
    nlinarith [abs_nonneg C, mul_le_mul_of_nonneg_right hC hL0]
  calc
    _ ≤ Real.exp (-C * L - Real.log 4) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 4)]

theorem PublishedProgressionInput.short_cell_mass_error_rate (P : PublishedProgressionInput) :
    ∀ᶠ L : ℝ in atTop, ∀ (Cell : Type) [Fintype Cell] (Q : ℕ), 2 ≤ Q →
      Real.log (4 * (Q : ℝ)) ≤ 2 * Real.exp ((12 / 10000 : ℝ) * L) →
      (Fintype.card Cell : ℝ) ≤ Real.exp (Real.exp ((14 / 10000 : ℝ) * L)) →
      ∀ u : Cell → ℝ, (∀ c, Real.exp ((39 / 10000 : ℝ) * L) ≤ u c) →
        (∑ c, bulkPrimeErrorFactor P Q (u c)) ≤
          Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)) := by
  filter_upwards [P.bulk_full_progression_budget_rate 1 0, eventually_ge_atTop (1 : ℝ)] with L hrate hL
  intro Cell _ Q hQ hlog hcard u hu
  have hcost : (Fintype.card Cell : ℝ) ≤ Real.exp (1 * L ^ 0 +
      1 * L * Real.exp ((14 / 10000 : ℝ) * L)) := by
    apply hcard.trans
    apply Real.exp_le_exp.mpr
    simp only [pow_zero, one_mul]
    nlinarith [Real.exp_nonneg ((14 / 10000 : ℝ) * L)]
  calc
    _ ≤ ∑ _c : Cell, bulkPrimeErrorFactor P Q (Real.exp ((39 / 10000 : ℝ) * L)) :=
      Finset.sum_le_sum fun c _ => bulkPrimeErrorFactor_antitone P hQ (hu c)
    _ = (Fintype.card Cell : ℝ) * bulkPrimeErrorFactor P Q (Real.exp ((39 / 10000 : ℝ) * L)) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := hrate Q hQ hlog _ _ le_rfl hcost

theorem PublishedProgressionInput.short_cell_mass_error_relative (P : PublishedProgressionInput)
    (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (Cell : Type) [Fintype Cell] (Q : ℕ), 2 ≤ Q →
      Real.log (4 * (Q : ℝ)) ≤ 2 * Real.exp ((12 / 10000 : ℝ) * L) →
      (Fintype.card Cell : ℝ) ≤ Real.exp (Real.exp ((14 / 10000 : ℝ) * L)) →
      ∀ u : Cell → ℝ, (∀ c, Real.exp ((39 / 10000 : ℝ) * L) ≤ u c) →
        (∑ c, bulkPrimeErrorFactor P Q (u c)) ≤ Real.exp (-C * L) / 4 := by
  filter_upwards [P.short_cell_mass_error_rate,
    double_exp_below_original_mass (125 / 100000) C (by norm_num)] with L hrate hsmall
  intro Cell _ Q hQ hlog hcard u hu
  exact (hrate Cell Q hQ hlog hcard u hu).trans hsmall

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/OriginalHarmonicRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter MeasureTheory
open scoped Classical BigOperators

theorem deleted_prime_mass_relative_rate (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (S D : Finset ℕ) (T : ℝ),
      (D.card : ℝ) ≤ Real.exp (C * L) →
      Real.exp ((39 / 10000 : ℝ) * L) ≤ T →
      (∀ p ∈ S, Real.exp T ≤ (p : ℝ)) →
        (∑ p ∈ S ∩ D, (p : ℝ)⁻¹) ≤ Real.exp (-C * L) / 4 := by
  filter_upwards [arithmetic_error_absorption 0 (39 / 10000) (2 / 1000) (C + 1) 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    double_exp_below_original_mass (2 / 1000) C (by norm_num),
    eventually_ge_atTop (1 : ℝ)] with L hrate hrelative hL
  intro S D T hD hT hlow
  apply (bulk_deleted_reciprocal_mass_le S D T hlow).trans
  apply le_trans _ (hrate.trans hrelative)
  apply mul_le_mul
  · apply hD.trans
    apply Real.exp_le_exp.mpr
    simp only [pow_one, zero_mul, Real.exp_zero, mul_one]
    have hL0 : 0 ≤ L := by linarith
    nlinarith [mul_nonneg hC hL0]
  · exact Real.exp_le_exp.mpr (by linarith)
  · exact Real.exp_nonneg _
  · exact Real.exp_nonneg _

theorem PublishedProgressionInput.short_prime_cell_mass_two (P : PublishedProgressionInput) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ q a : ℕ, ∀ u v : ℝ, T ≤ u → v ≤ u + 1 →
      (∑ p ∈ primeLogCellSet q a u v, (p : ℝ)⁻¹) ≤ 2 := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp P.prime_log_cell_upper
  refine ⟨max T 1, le_max_right _ _, ?_⟩
  intro q a u v hu hv
  have hu1 : 1 ≤ u := (le_max_right T 1).trans hu
  have hsub : primeLogCellSet q a u v ⊆ primeLogCellSet 1 0 u (u + 1) := by
    intro p hp
    obtain ⟨hpp, _, hlo, hhi⟩ := mem_primeLogCellSet_iff.mp hp
    exact mem_primeLogCellSet_iff.mpr ⟨hpp, by simp only [Nat.modEq_one], hlo, hhi.trans hv⟩
  apply (hT u ((le_max_left T 1).trans hu) _ hsub).trans
  exact (div_le_iff₀ (by linarith : 0 < u)).mpr (by linarith)


theorem PublishedProgressionInput.original_harmonic_box_rate (P : PublishedProgressionInput)
    (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (Cell : Type) [Fintype Cell] (Q : ℕ), 2 ≤ Q →
      Real.log (4 * (Q : ℝ)) ≤ 2 * Real.exp ((12 / 10000 : ℝ) * L) →
      (Fintype.card Cell : ℝ) ≤ Real.exp (Real.exp ((14 / 10000 : ℝ) * L)) →
      ∀ (u v : Cell → ℝ) (D : Finset ℕ),
      (∀ c, 1 ≤ u c) → (∀ c, Real.exp ((39 / 10000 : ℝ) * L) ≤ u c) →
      (∀ c, u c ≤ v c) → (∀ c, v c ≤ u c + 1) →
      (∀ c d, c ≠ d → v c ≤ u d ∨ v d ≤ u c) →
      (D.card : ℝ) ≤ Real.exp (C * L) →
      let S := primeCellSupport 1 (fun _ : Cell => 0) u v
      Real.exp (-C * L) ≤ (∑ p ∈ S, (p : ℝ)⁻¹) →
        0 < (∑ p ∈ S \ D, (p : ℝ)⁻¹) ∧
        (∑ p ∈ S \ D, (p : ℝ)⁻¹)⁻¹ ≤ Real.exp ((C + 1) * L) ∧
        (∑ p ∈ S \ D, (p : ℝ)⁻¹)⁻¹ *
          (∑ c, ∫ x in Set.Ioc (u c) (v c), (x : ℝ)⁻¹) ≤ 2 := by
  filter_upwards [P.short_cell_mass_error_relative C, deleted_prime_mass_relative_rate C (by linarith),
    retained_prime_normalizer_rate C hC] with L herror hdelete hnorm
  intro Cell _ Q hQ hlog hcard u v D hu hlow huv hshort hsep hD S hmass
  have hS (p) (hp : p ∈ S) : Real.exp (Real.exp ((39 / 10000 : ℝ) * L)) ≤ (p : ℝ) := by
    obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hpp, _, hplog, _⟩ := mem_primeLogCellSet_iff.mp hc
    exact (Real.le_log_iff_exp_le (by exact_mod_cast hpp.pos)).mp ((hlow c).trans hplog.le)
  have hdeleted := hdelete S D _ hD le_rfl hS
  have hm := hnorm S D _ hmass hD le_rfl hS
  refine ⟨hm.1, hm.2, ?_⟩
  exact P.original_harmonic_box_mass Q hQ u v hu huv hshort hsep D _ (Real.exp_pos _)
    hmass hdeleted (herror Cell Q hQ hlog hcard u hlow)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeExternalAverage.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def primeExternalAverage {B A : Type*} [Fintype B] [Fintype A]
    (ν : B → A → ℝ) (N : ℕ) (u v r w : ℝ)
    (F : ℤ → (B → A) → ℝ → ℝ → ℂ) : ℂ :=
  ∑ s : transferFrequencyRange N, ∑ y : B → A, ((∏ b, ν b (y b) : ℝ) : ℂ) *
    complexPrimeInterval 1 0 r w (fun z =>
      complexPrimeInterval 1 0 u v (fun x => F s.val y x z))

noncomputable def leftPrimeDensity (u x : ℝ) : ℝ :=
  if (⌊Real.exp x⌋₊).Prime ∧ Real.exp u ≤ (⌊Real.exp x⌋₊ : ℝ)
  then Real.exp u / (⌊Real.exp x⌋₊ : ℝ) else 0

theorem leftPrimeDensity_nonneg (u x : ℝ) : 0 ≤ leftPrimeDensity u x := by
  unfold leftPrimeDensity
  split_ifs <;> positivity

theorem leftPrimeDensity_le_one (u x : ℝ) : leftPrimeDensity u x ≤ 1 := by
  unfold leftPrimeDensity
  split_ifs with h
  · exact (div_le_one (Nat.cast_pos.mpr h.1.pos)).mpr h.2
  · exact zero_le_one

theorem leftPrimeDensity_norm_le_one (u x : ℝ) : ‖(leftPrimeDensity u x : ℂ)‖ ≤ 1 := by
  simpa only [Complex.norm_real, Real.norm_of_nonneg (leftPrimeDensity_nonneg u x)] using
    leftPrimeDensity_le_one u x

theorem complexPrimeInterval_as_integer (u v center : ℝ) (F : ℝ → ℂ) :
    complexPrimeInterval 1 0 u v F = (Real.exp (center - u) : ℂ) *
      complexIntegerInterval 1 0 u v center (fun x => (leftPrimeDensity u x : ℂ) * F x) := by
  unfold complexPrimeInterval complexIntegerInterval
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hp).1
  have hlow : Real.exp u ≤ (p : ℝ) := by
    exact (Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hp).1).le
  simp only [leftPrimeDensity, Real.exp_log hp0, Nat.floor_natCast,
    integerResidueAtom, Nat.modEq_one, ite_true, and_true]
  by_cases hprime : p.Prime
  · simp only [hprime, hlow, and_self, ite_true, Complex.ofReal_div]
    have he : Real.exp (center - u) * Real.exp u * Real.exp (-center) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    have heC : (Real.exp (center - u) : ℂ) * (Real.exp u : ℂ) * (Real.exp (-center) : ℂ) = 1 := by
      exact_mod_cast he
    calc
      _ = ((Real.exp (center - u) : ℂ) * (Real.exp u : ℂ) * (Real.exp (-center) : ℂ)) *
          (F (Real.log p) * ((p : ℝ) : ℂ)⁻¹) := by rw [heC]; ring
      _ = _ := by ring
  · simp only [hprime, false_and, ite_false, Complex.ofReal_zero, zero_mul, mul_zero]

theorem primeExternalAverage_as_mixed {B A : Type*} [Fintype B] [Fintype A]
    (ν : B → A → ℝ) (N : ℕ) (u v r w center : ℝ)
    (F : ℤ → (B → A) → ℝ → ℝ → ℂ) :
    primeExternalAverage ν N u v r w F = (Real.exp (center - u) : ℂ) *
      mixedExternalAverage ν N u v r w center
        (fun s y x z => (leftPrimeDensity u x : ℂ) * F s y x z) := by
  simp only [primeExternalAverage, mixedExternalAverage, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro y _
  rw [show (fun z => complexPrimeInterval 1 0 u v (fun x => F s.val y x z)) =
      (fun z => (Real.exp (center - u) : ℂ) * complexIntegerInterval 1 0 u v center
        (fun x => (leftPrimeDensity u x : ℂ) * F s.val y x z)) from
      funext (fun z => complexPrimeInterval_as_integer u v center _)]
  simp only [complexPrimeInterval, mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> ring


theorem primeExternalAverage_bounded_statistic_cauchy {B A : Type*} [Fintype B] [Fintype A]
    (n m : ℕ) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (ν : B → A → ℝ) (hν : ∀ b a, 0 ≤ ν b a)
    (hidentical : ∀ j k, ν (slot j) = ν (slot k))
    (N : ℕ) (u v r w center : ℝ)
    (F H P : ℤ → (B → A) → ℝ → ℝ → ℂ)
    (hH : ∀ e s y x z, H s (selectedBulkSample slot e y) x z = H s y x z)
    (hP : ∀ e s y x z, P s (selectedBulkSample slot e y) x z = P s y x z)
    (hPnorm : ∀ s y x z, ‖P s y x z‖ ≤ 1)
    (W : ℝ → ℝ → ℝ) (hW : ∀ x z, 0 ≤ W x z) :
    ‖primeExternalAverage ν N u v r w
      (fun s y x z => ((P s y x z * H s y x z) * F s y x z) * W x z)‖ ^ 2 ≤
    Real.exp (center - u) ^ 2 *
    (mixedExternalAverage ν N u v r w center (fun _ _ x z => (W x z : ℂ))).re *
    (mixedExternalAverage ν N u v r w center (fun s y x z =>
      (‖mixedBulkSymmetrize n m slot F s y x z‖ ^ 2 : ℂ) *
        ((W x z : ℂ) * (‖H s y x z‖ ^ 2 : ℝ)))).re := by
  let Q := fun s y x z => (leftPrimeDensity u x : ℂ) * P s y x z
  have hQ (e s y x z) : Q s (selectedBulkSample slot e y) x z = Q s y x z := by
    dsimp only [Q]
    rw [hP]
  have hQnorm (s y x z) : ‖Q s y x z‖ ≤ 1 := by
    dsimp only [Q]
    rw [norm_mul]
    exact (mul_le_mul (leftPrimeDensity_norm_le_one u x) (hPnorm s y x z)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hc := mixedBulkSymmetrize_bounded_statistic_cauchy n m slot ν hν hidentical N
    u v r w center F H Q hH hQ hQnorm W hW
  have heq : (fun s y x z => (leftPrimeDensity u x : ℂ) *
      (((P s y x z * H s y x z) * F s y x z) * W x z)) =
      (fun s y x z => ((Q s y x z * H s y x z) * F s y x z) * W x z) := by
    funext s y x z
    dsimp only [Q]
    ring
  rw [primeExternalAverage_as_mixed ν N u v r w center, heq, norm_mul, mul_pow]
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans_eq (by ring)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/RegularInitialAmplitude.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators FourierTransform SchwartzMap

noncomputable def primeTupleFourierCoefficient {n : ℕ}
    (P : Finset ℕ) [∀ q : P, NeZero (q : ℕ)]
    (F : Fin n → (q : P) → ZMod (q : ℕ) → ℂ)
    (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (N : ℕ) (x : Fin n → P) : ℂ :=
  ∑ v ∈ transferFrequencyRange N,
    normalizedFourierProfile (fun t => 𝓕 ψ t) v ((∏ i, (x i : ℕ)) / X) *
      movingRegularTransform (fun i => (x i : ℕ)) (fun i => densityFourier (F i (x i))) 1 v

noncomputable def regularInitialAmplitude {n : ℕ}
    (P : Finset ℕ) [∀ q : P, NeZero (q : ℕ)] (μ : Fin n → P → ℝ)
    (F : Fin n → (q : P) → ZMod (q : ℕ) → ℂ)
    (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (N : ℕ) (w : (Fin n → P) → ℂ) : ℂ :=
  ∑ x : Fin n → P, (productPrior μ x : ℂ) * w x *
    if Function.Injective x then primeTupleFourierCoefficient P F ψ X N x else 0


theorem initial_physical_fourier_decomposition {n : ℕ}
    (P : Finset ℕ) [∀ q : P, NeZero (q : ℕ)] (hP : ∀ q ∈ P, q.Prime)
    (μ : Fin n → P → ℝ) (F : Fin n → (q : P) → ZMod (q : ℕ) → ℂ)
    (ψ : 𝓢(ℝ, ℂ)) (X H : ℝ) (hX : 0 < X) (N : ℕ)
    (w : (Fin n → P) → ℂ)
    (hcut : ∀ x, w x ≠ 0 → H * (∏ i, (x i : ℕ)) ≤ N * X)
    (hsupp : ∀ t : ℝ, H < |t| → 𝓕 ψ t = 0) :
    (∑ x : Fin n → P, (productPrior μ x : ℂ) * w x * physicalTupleSum P x F ψ X) =
      (Real.sqrt X : ℂ) * regularInitialAmplitude P μ F ψ X N w +
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → P => ¬ Function.Injective x),
          (productPrior μ x : ℂ) * w x * physicalTupleSum P x F ψ X := by
  unfold regularInitialAmplitude
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hw : w x = 0
  · simp only [hw, mul_zero, zero_mul, ite_self, add_zero]
  by_cases hx : Function.Injective x
  · have hc : Pairwise (fun i j => (x i : ℕ).Coprime (x j : ℕ)) := by
      intro i j hij
      exact (Nat.coprime_primes (hP (x i) (x i).property)
        (hP (x j) (x j).property)).mpr (fun h => hij (hx (Subtype.ext h)))
    let : NeZero (∏ i, (x i : ℕ)) :=
      ⟨(Finset.prod_pos (fun i _ => (hP (x i) (x i).property).pos)).ne'⟩
    have hpoisson := tuple_regular_poisson_profile (fun i => (x i : ℕ)) hc
      (fun i => F i (x i)) ψ X H hX N (hcut x hw) hsupp
    change physicalTupleSum P x F ψ X / (Real.sqrt X : ℂ) =
      primeTupleFourierCoefficient P F ψ X N x at hpoisson
    have hroot : (Real.sqrt X : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hX).ne'
    have he := (div_eq_iff hroot).mp hpoisson
    simp only [hx, not_true_eq_false, ite_true, ite_false, add_zero]
    rw [he]
    ring
  · simp only [hx, not_false_eq_true, ite_false, ite_true, mul_zero, zero_add]


theorem regularInitialAmplitude_lower {n : ℕ}
    (P : Finset ℕ) [∀ q : P, NeZero (q : ℕ)] (hP : ∀ q ∈ P, q.Prime)
    (μ : Fin n → P → ℝ) (F : Fin n → (q : P) → ZMod (q : ℕ) → ℂ)
    (ψ : 𝓢(ℝ, ℂ)) (X H : ℝ) (hX : 0 < X) (N : ℕ)
    (w : (Fin n → P) → ℂ)
    (hcut : ∀ x, w x ≠ 0 → H * (∏ i, (x i : ℕ)) ≤ N * X)
    (hsupp : ∀ t : ℝ, H < |t| → 𝓕 ψ t = 0)
    (δ ε : ℝ)
    (hpositive : Real.sqrt X * (δ + ε) ≤
      ‖∑ x : Fin n → P, (productPrior μ x : ℂ) * w x * physicalTupleSum P x F ψ X‖)
    (herror : ‖∑ x ∈ Finset.univ.filter (fun x : Fin n → P => ¬ Function.Injective x),
      (productPrior μ x : ℂ) * w x * physicalTupleSum P x F ψ X‖ ≤ Real.sqrt X * ε) :
    δ ≤ ‖regularInitialAmplitude P μ F ψ X N w‖ := by
  rw [initial_physical_fourier_decomposition P hP μ F ψ X H hX N w hcut hsupp] at hpositive
  have hn := (norm_add_le ((Real.sqrt X : ℂ) * regularInitialAmplitude P μ F ψ X N w)
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → P => ¬ Function.Injective x),
      (productPrior μ x : ℂ) * w x * physicalTupleSum P x F ψ X)).trans
    (add_le_add le_rfl herror)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg X)] at hn
  have hs := Real.sqrt_pos.mpr hX
  nlinarith


theorem regularInitialAmplitude_lower_of_energy {n : ℕ}
    (P : Finset ℕ) [∀ q : P, NeZero (q : ℕ)] (hP : ∀ q ∈ P, q.Prime)
    (μ : Fin n → P → ℝ) (C : Fin n → ℝ)
    (hμ : ∀ i p, 0 ≤ μ i p) (hC : ∀ i, 0 ≤ C i)
    (hbound : ∀ i (p : P), (p : ℝ) * μ i p ≤ C i)
    (F : Fin n → (q : P) → ZMod (q : ℕ) → ℂ)
    (hzero : ∀ i q, (∑ a, F i q a) = 0)
    (henergy : ∀ i q, (∑ a, ‖F i q a‖ ^ 2) ≤ q)
    (ψ : 𝓢(ℝ, ℂ)) (X H R Δ δ : ℝ) (hX : 0 < X) (hR : 0 < R) (N : ℕ)
    (w : (Fin n → P) → ℂ) (hw : ∀ x, ‖w x‖ ≤ 1)
    (hcut : ∀ x, w x ≠ 0 → H * (∏ i, (x i : ℕ)) ≤ N * X)
    (hsupp : ∀ t : ℝ, H < |t| → 𝓕 ψ t = 0)
    (hsmall : ∀ p : P, H * R < (p : ℝ))
    (hlower : ∀ x, w x ≠ 0 → X * Real.exp Δ ≤ ∏ i, (x i : ℝ))
    (hupper : ∀ x, w x ≠ 0 → (∏ i, (x i : ℝ)) ≤ X * R)
    (hpositive : Real.sqrt X * (δ +
      ‖𝓕 ψ 0‖ * (∏ i, C i) * (n : ℝ) ^ n *
        Real.exp ((∑ p : P, (p : ℝ)⁻¹) - Δ / 2)) ≤
      ‖∑ x : Fin n → P, (productPrior μ x : ℂ) * w x * physicalTupleSum P x F ψ X‖) :
    δ ≤ ‖regularInitialAmplitude P μ F ψ X N w‖ := by
  let E := Finset.univ.filter (fun x : Fin n → P => ¬ Function.Injective x ∧ w x ≠ 0)
  have he := repeated_physical_prior_bound P hP μ C hμ hC hbound F hzero henergy
    ψ X H R Δ hX hR hsupp hsmall E
    (fun x hx => (Finset.mem_filter.mp hx).2.1)
    (fun x hx => hlower x (Finset.mem_filter.mp hx).2.2)
    (fun x hx => hupper x (Finset.mem_filter.mp hx).2.2) w (fun x _ => hw x)
  have hsum : (∑ x ∈ Finset.univ.filter (fun x : Fin n → P => ¬ Function.Injective x),
      (productPrior μ x : ℂ) * w x * physicalTupleSum P x F ψ X) =
      ∑ x ∈ E, (productPrior μ x : ℂ) * w x * physicalTupleSum P x F ψ X := by
    simp only [E, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hzero : w x = 0
    · simp only [hzero, ne_eq, not_true_eq_false, and_false, mul_zero, zero_mul, ite_self]
    · simp only [hzero, ne_eq, not_false_eq_true, and_true]
  apply regularInitialAmplitude_lower P hP μ F ψ X H hX N w hcut hsupp δ _ hpositive
  rw [hsum]
  exact he


theorem regularInitialAmplitude_lower_of_prime_tests {n : ℕ}
    (P : Finset ℕ) [∀ q : P, NeZero (q : ℕ)] (hP : ∀ q ∈ P, q.Prime)
    (μ : Fin n → P → ℝ) (C : Fin n → ℝ)
    (hμ : ∀ i p, 0 ≤ μ i p) (hC : ∀ i, 0 ≤ C i)
    (hbound : ∀ i (p : P), (p : ℝ) * μ i p ≤ C i)
    (S : (q : P) → Finset (ZMod (q : ℕ))) (giant : Fin n → Bool) (favorable : P → Bool)
    (ψ : 𝓢(ℝ, ℂ)) (X H R Δ δ : ℝ) (hX : 0 < X) (hR : 0 < R) (N : ℕ)
    (w : (Fin n → P) → ℂ) (hw : ∀ x, ‖w x‖ ≤ 1)
    (hcut : ∀ x, w x ≠ 0 → H * (∏ i, (x i : ℕ)) ≤ N * X)
    (hsupp : ∀ t : ℝ, H < |t| → 𝓕 ψ t = 0)
    (hsmall : ∀ p : P, H * R < (p : ℝ))
    (hlower : ∀ x, w x ≠ 0 → X * Real.exp Δ ≤ ∏ i, (x i : ℝ))
    (hupper : ∀ x, w x ≠ 0 → (∏ i, (x i : ℝ)) ≤ X * R)
    (hpositive : Real.sqrt X * (δ +
      ‖𝓕 ψ 0‖ * (∏ i, C i) * (n : ℝ) ^ n *
        Real.exp ((∑ p : P, (p : ℝ)⁻¹) - Δ / 2)) ≤
      ‖∑ x : Fin n → P, (productPrior μ x : ℂ) * w x *
        physicalTupleSum P x (fun i q => primePhysicalTest (S q) (giant i) (favorable q)) ψ X‖) :
    δ ≤ ‖regularInitialAmplitude P μ
      (fun i q => primePhysicalTest (S q) (giant i) (favorable q)) ψ X N w‖ := by
  exact regularInitialAmplitude_lower_of_energy P hP μ C hμ hC hbound
    (fun i q => primePhysicalTest (S q) (giant i) (favorable q))
    (fun i q => primePhysicalTest_sum (S q) (giant i) (favorable q))
    (fun i q => primePhysicalTest_energy (S q) (giant i) (favorable q))
    ψ X H R Δ δ hX hR N w hw hcut hsupp hsmall hlower hupper hpositive

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/HalfPrimeStatistic.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap FourierTransform ComplexConjugate

theorem physicalTupleTerm_summable {I : Type*} [Fintype I]
    (P : Finset ℕ) [∀ q : P, NeZero (q : ℕ)] (p : I → P)
    (F : I → (q : P) → ZMod (q : ℕ) → ℂ)
    (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (hX : 0 < X) :
    Summable (fun a : ℤ => (∏ i, F i (p i) (a : ZMod (p i : ℕ))) * ψ ((a : ℝ) / X)) := by
  have hs : Summable (fun a : ℤ => ‖ψ ((a : ℝ) / X)‖) := by
    simpa only [positiveDilate_apply, div_eq_mul_inv, mul_comm] using
      schwartz_int_norm_summable (positiveDilate ψ X⁻¹ (inv_pos.mpr hX))
  apply Summable.of_norm_bounded (hs.mul_left (∏ i, ∑ b, ‖F i (p i) b‖))
  intro a
  rw [norm_mul, norm_prod]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ =>
    Finset.single_le_sum (fun b _ => norm_nonneg (F i (p i) b)) (Finset.mem_univ _))

noncomputable def halfPrimeMean {n : ℕ}
    (P : Finset ℕ) (μ : Fin n → P → ℝ)
    (F : Fin n → (q : P) → ZMod (q : ℕ) → ℂ)
    (w : (Fin n → P) → ℂ) (a : ℤ) : ℂ :=
  ∑ x : Fin n → P, (productPrior μ x : ℂ) * w x * ∏ i, F i (x i) (a : ZMod (x i : ℕ))

noncomputable def doubledHalfWeight {n : ℕ} {A : Type*}
    (w : (Fin n → A) → ℂ) (x : Fin (n + n) → A) : ℂ :=
  w (fun i => x (i.castAdd n)) * w (fun i => x (i.natAdd n))


theorem halfPrimeMean_square {n : ℕ} (P : Finset ℕ) (μ : Fin n → P → ℝ)
    (F : Fin n → (q : P) → ZMod (q : ℕ) → ℂ)
    (w : (Fin n → P) → ℂ) (a : ℤ) :
    halfPrimeMean P μ F w a ^ 2 =
      ∑ x : Fin (n + n) → P, (productPrior (Fin.append μ μ) x : ℂ) * doubledHalfWeight w x *
        ∏ i, Fin.append F F i (x i) (a : ZMod (x i : ℕ)) := by
  let e : ((Fin n → P) × (Fin n → P)) ≃ (Fin (n + n) → P) := Fin.appendEquiv n n
  rw [← e.sum_comp, Fintype.sum_prod_type]
  unfold halfPrimeMean
  rw [pow_two, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  change _ = (productPrior (Fin.append μ μ) (Fin.append x y) : ℂ) *
    doubledHalfWeight w (Fin.append x y) *
      ∏ i, Fin.append F F i (Fin.append x y i)
        (a : ZMod ((Fin.append x y : Fin (n + n) → P) i : ℕ))
  simp only [productPrior_append, doubledHalfWeight, Fin.prod_univ_add,
    Fin.append_left, Fin.append_right, Complex.ofReal_mul]
  have hxF : (∏ i : Fin n, F i (Fin.append x y (i.castAdd n))
      (a : ZMod ((Fin.append x y : Fin (n + n) → P) (i.castAdd n) : ℕ))) =
      ∏ i, F i (x i) (a : ZMod (x i : ℕ)) := by
    apply Finset.prod_congr rfl
    intro i _
    exact congrArg (fun q : P => F i q (a : ZMod (q : ℕ))) (Fin.append_left x y i)
  have hyF : (∏ i : Fin n, F i (Fin.append x y (i.natAdd n))
      (a : ZMod ((Fin.append x y : Fin (n + n) → P) (i.natAdd n) : ℕ))) =
      ∏ i, F i (y i) (a : ZMod (y i : ℕ)) := by
    apply Finset.prod_congr rfl
    intro i _
    exact congrArg (fun q : P => F i q (a : ZMod (q : ℕ))) (Fin.append_right x y i)
  rw [hxF, hyF]
  ring


theorem halfPrimeMean_statistic {n : ℕ}
    (P : Finset ℕ) [∀ q : P, NeZero (q : ℕ)] (μ : Fin n → P → ℝ)
    (F : Fin n → (q : P) → ZMod (q : ℕ) → ℂ)
    (w : (Fin n → P) → ℂ) (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (hX : 0 < X) :
    (∑' a : ℤ, halfPrimeMean P μ F w a ^ 2 * ψ ((a : ℝ) / X)) =
      ∑ x : Fin (n + n) → P, (productPrior (Fin.append μ μ) x : ℂ) * doubledHalfWeight w x *
        physicalTupleSum P x (Fin.append F F) ψ X := by
  simp_rw [halfPrimeMean_square, Finset.sum_mul]
  have hs (x : Fin (n + n) → P) : Summable (fun a : ℤ =>
      ((productPrior (Fin.append μ μ) x : ℂ) * doubledHalfWeight w x *
        ∏ i, Fin.append F F i (x i) (a : ZMod (x i : ℕ))) * ψ ((a : ℝ) / X)) := by
    simpa only [mul_assoc] using
      (physicalTupleTerm_summable P x (Fin.append F F) ψ X hX).mul_left
        ((productPrior (Fin.append μ μ) x : ℂ) * doubledHalfWeight w x)
  rw [Summable.tsum_finsetSum (fun x _ => hs x)]
  apply Finset.sum_congr rfl
  intro x _
  rw [physicalTupleSum, ← tsum_mul_left]
  apply tsum_congr
  intro a
  ring

noncomputable def halfPrimeBound {n : ℕ}
    (P : Finset ℕ) [∀ q : P, NeZero (q : ℕ)] (μ : Fin n → P → ℝ)
    (F : Fin n → (q : P) → ZMod (q : ℕ) → ℂ) (w : (Fin n → P) → ℂ) : ℝ :=
  ∑ x : Fin n → P, |productPrior μ x| * ‖w x‖ * ∏ i, ∑ b, ‖F i (x i) b‖

theorem halfPrimeMean_bound {n : ℕ}
    (P : Finset ℕ) [∀ q : P, NeZero (q : ℕ)] (μ : Fin n → P → ℝ)
    (F : Fin n → (q : P) → ZMod (q : ℕ) → ℂ)
    (w : (Fin n → P) → ℂ) (a : ℤ) :
    ‖halfPrimeMean P μ F w a‖ ≤ halfPrimeBound P μ F w := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro x _
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ =>
    Finset.single_le_sum (fun b _ => norm_nonneg (F i (x i) b)) (Finset.mem_univ _))

theorem halfPrimeMean_real {n : ℕ} (P : Finset ℕ) (μ : Fin n → P → ℝ)
    (F : Fin n → (q : P) → ZMod (q : ℕ) → ℂ) (w : (Fin n → P) → ℂ)
    (hF : ∀ i q x, (F i q x).im = 0) (hw : ∀ x, (w x).im = 0) (a : ℤ) :
    (halfPrimeMean P μ F w a).im = 0 := by
  have hFc : ∀ i q x, conj (F i q x) = F i q x := by
    intro i q x
    apply Complex.ext <;> simp only [Complex.conj_re, Complex.conj_im, hF, neg_zero]
  have hwc : ∀ x, conj (w x) = w x := by
    intro x
    apply Complex.ext <;> simp only [Complex.conj_re, Complex.conj_im, hw, neg_zero]
  have h : conj (halfPrimeMean P μ F w a) = halfPrimeMean P μ F w a := by
    simp only [halfPrimeMean, map_sum, map_mul, map_prod, Complex.conj_ofReal, hFc, hwc]
  have hi := congrArg Complex.im h
  simp only [Complex.conj_im] at hi
  linarith

theorem halfPrimeMean_statistic_re {n : ℕ}
    (P : Finset ℕ) [∀ q : P, NeZero (q : ℕ)] (μ : Fin n → P → ℝ)
    (F : Fin n → (q : P) → ZMod (q : ℕ) → ℂ)
    (w : (Fin n → P) → ℂ) (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (hX : 0 < X)
    (hreal : ∀ a, (halfPrimeMean P μ F w a).im = 0) :
    (∑ x : Fin (n + n) → P, (productPrior (Fin.append μ μ) x : ℂ) * doubledHalfWeight w x *
      physicalTupleSum P x (Fin.append F F) ψ X).re =
      ∑' a : ℤ, (ψ ((a : ℝ) / X)).re * ‖halfPrimeMean P μ F w a‖ ^ 2 := by
  let T := halfPrimeMean P μ F w
  have hs : Summable (fun a : ℤ => ‖ψ ((a : ℝ) / X)‖) := by
    simpa only [positiveDilate_apply, div_eq_mul_inv, mul_comm] using
      schwartz_int_norm_summable (positiveDilate ψ X⁻¹ (inv_pos.mpr hX))
  have hc : Summable (fun a : ℤ => T a ^ 2 * ψ ((a : ℝ) / X)) := by
    apply Summable.of_norm_bounded (hs.mul_left (halfPrimeBound P μ F w ^ 2))
    intro a
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (halfPrimeMean_bound P μ F w a) 2) (norm_nonneg _)
  rw [← halfPrimeMean_statistic P μ F w ψ X hX]
  change (∑' a : ℤ, T a ^ 2 * ψ ((a : ℝ) / X)).re = _
  rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hc]
  apply tsum_congr
  intro a
  have hi : (T a).im = 0 := hreal a
  have hn : ‖T a‖ ^ 2 = (T a).re ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hi]
    ring
  change (T a ^ 2 * ψ ((a : ℝ) / X)).re = (ψ ((a : ℝ) / X)).re * ‖T a‖ ^ 2
  rw [hn]
  simp only [pow_two, Complex.mul_re, Complex.mul_im, hi,
    mul_zero, zero_mul, add_zero, sub_zero]
  ring


theorem halfPrimeMean_endpoint_lower {n : ℕ}
    (P : Finset ℕ) [∀ q : P, NeZero (q : ℕ)] (μ : Fin n → P → ℝ)
    (F : Fin n → (q : P) → ZMod (q : ℕ) → ℂ)
    (w : (Fin n → P) → ℂ) (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (hX : 0 < X)
    (hreal : ∀ a, (halfPrimeMean P μ F w a).im = 0)
    (E : Finset ℤ) (c δ : ℝ) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hψ : ∀ x, 0 ≤ (ψ x).re) (hcE : ∀ a ∈ E, c ≤ (ψ ((a : ℝ) / X)).re)
    (hmean : (E.card : ℝ) * δ ≤ ∑ a ∈ E, (halfPrimeMean P μ F w a).re) :
    (E.card : ℝ) * (c * δ ^ 2) ≤
      ‖∑ x : Fin (n + n) → P, (productPrior (Fin.append μ μ) x : ℂ) * doubledHalfWeight w x *
        physicalTupleSum P x (Fin.append F F) ψ X‖ := by
  have hb := wordStatistic_lower_of_endpoint_mean (m := 0) ψ X hX (halfPrimeMean P μ F w)
    (fun i => Fin.elim0 i) E (halfPrimeBound P μ F w) (fun i => Fin.elim0 i)
    hψ (halfPrimeMean_bound P μ F w) (fun i => Fin.elim0 i)
    c δ 1 hc hδ zero_le_one hcE hmean (fun _ _ i => Fin.elim0 i)
  have hb' : (E.card : ℝ) * (c * δ ^ 2) ≤
      ∑' a : ℤ, (ψ ((a : ℝ) / X)).re * ‖halfPrimeMean P μ F w a‖ ^ 2 := by
    simpa only [wordStatisticTerm, Nat.mul_zero, pow_zero, mul_one, Finset.univ_eq_empty,
      Finset.prod_empty] using hb
  rw [← halfPrimeMean_statistic_re P μ F w ψ X hX hreal] at hb'
  exact hb'.trans (Complex.re_le_norm _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/HalfPrimeFactorization.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem weighted_tuple_mean_cons {A : Type*} [Fintype A] {n : ℕ}
    (μ₀ : A → ℝ) (μ : Fin n → A → ℝ) (f₀ : A → ℂ) (f : Fin n → A → ℂ)
    (w : (Fin n → A) → ℂ) :
    (∑ y : Fin (n + 1) → A, (productPrior (Fin.cons μ₀ μ) y : ℂ) *
      w (Fin.tail y) * ∏ i, Fin.cons (α := fun _ => A → ℂ) f₀ f i (y i)) =
      (∑ p : A, (μ₀ p : ℂ) * f₀ p) *
        ∑ x : Fin n → A, (productPrior μ x : ℂ) * w x * ∏ i, f i (x i) := by
  let e : A × (Fin n → A) ≃ (Fin (n + 1) → A) := Fin.consEquiv (fun _ => A)
  rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro x _
  change (productPrior (Fin.cons μ₀ μ) (Fin.cons (α := fun _ => A) p x) : ℂ) *
    w (Fin.tail (Fin.cons (α := fun _ => A) p x)) * ∏ i, Fin.cons (α := fun _ => A → ℂ) f₀ f i (Fin.cons (α := fun _ => A) p x i) = _
  simp only [productPrior_cons, Fin.cons_zero, Fin.cons_succ, Fin.tail_cons,
    Fin.prod_univ_succ, Complex.ofReal_mul]
  ring

noncomputable def halfPrimeScalar {n : ℕ} (P : Finset ℕ)
    (μ : Fin n → P → ℝ) (w : (Fin n → P) → ℝ) (c : Fin n → P → ℝ) : ℝ :=
  ∑ x : Fin n → P, productPrior μ x * w x * ∏ i, c i (x i)


theorem halfPrimeMean_cons_scalar {n : ℕ} (P : Finset ℕ)
    (μ₀ : P → ℝ) (μ : Fin n → P → ℝ)
    (F₀ : (q : P) → ZMod (q : ℕ) → ℂ)
    (F : Fin n → (q : P) → ZMod (q : ℕ) → ℂ)
    (w : (Fin n → P) → ℝ) (c : Fin n → P → ℝ) (a : ℤ)
    (hc : ∀ i q, F i q (a : ZMod (q : ℕ)) = (c i q : ℂ)) :
    halfPrimeMean P (Fin.cons μ₀ μ) (Fin.cons F₀ F)
      (fun y => (w (Fin.tail y) : ℂ)) a =
      (halfPrimeScalar P μ w c : ℂ) * ∑ q : P, (μ₀ q : ℂ) * F₀ q (a : ZMod (q : ℕ)) := by
  let f₀ := fun q : P => F₀ q (a : ZMod (q : ℕ))
  let f := fun i q => F i q (a : ZMod (q : ℕ))
  have hfun (y : Fin (n + 1) → P) (i : Fin (n + 1)) :
      Fin.cons (α := fun _ => (q : P) → ZMod (q : ℕ) → ℂ) F₀ F i (y i) (a : ZMod (y i : ℕ)) = Fin.cons (α := fun _ => P → ℂ) f₀ f i (y i) := by
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  unfold halfPrimeMean
  simp_rw [hfun]
  rw [weighted_tuple_mean_cons μ₀ μ f₀ f (fun x => (w x : ℂ))]
  have hscalar : (∑ x : Fin n → P, (productPrior μ x : ℂ) * (w x : ℂ) * ∏ i, f i (x i)) =
      (halfPrimeScalar P μ w c : ℂ) := by
    dsimp only [f]
    simp_rw [hc]
    simp only [halfPrimeScalar, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod]
  rw [hscalar, mul_comm]


theorem halfPrimeScalar_lower {n : ℕ} (P : Finset ℕ)
    (μ : Fin n → P → ℝ) (w : (Fin n → P) → ℝ) (c : Fin n → P → ℝ)
    (hμ : ∀ i p, 0 ≤ μ i p) (hw : ∀ x, 0 ≤ w x) (hc : ∀ i p, 0 ≤ c i p)
    (S : Finset (Fin n → P)) (β γ : ℝ) (hγ : 0 ≤ γ)
    (hmass : β ≤ ∑ x ∈ S, productPrior μ x * w x)
    (hgood : ∀ x ∈ S, ∀ i, γ ≤ c i (x i)) :
    β * γ ^ n ≤ halfPrimeScalar P μ w c := by
  have hpoint (x : Fin n → P) (hx : x ∈ S) : γ ^ n ≤ ∏ i, c i (x i) := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => hγ) (fun i _ => hgood x hx i)
  calc
    _ ≤ (∑ x ∈ S, productPrior μ x * w x) * γ ^ n :=
      mul_le_mul_of_nonneg_right hmass (pow_nonneg hγ n)
    _ = ∑ x ∈ S, productPrior μ x * w x * γ ^ n := Finset.sum_mul ..
    _ ≤ ∑ x ∈ S, productPrior μ x * w x * ∏ i, c i (x i) :=
      Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hpoint x hx)
        (mul_nonneg (productPrior_nonneg μ hμ x) (hw x)))
    _ ≤ halfPrimeScalar P μ w c := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ S) (fun x _ _ => mul_nonneg
        (mul_nonneg (productPrior_nonneg μ hμ x) (hw x))
        (Finset.prod_nonneg (fun i _ => hc i (x i))))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/HalfPrimeEndpoint.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

noncomputable def endpointResidueValue {p : ℕ} (S : Finset (ZMod p)) : ℝ :=
  (1 - residueDensity S) / Real.sqrt (residueVariance S)

theorem normalizedResidueIndicator_endpoint {p : ℕ} (S : Finset (ZMod p))
    (a : ZMod p) (ha : a ∈ S) :
    normalizedResidueIndicator S a = (endpointResidueValue S : ℂ) := by
  simp only [normalizedResidueIndicator, endpointResidueValue, centeredDensity,
    ite_eq_left ha, residueDensity]

theorem endpointResidueValue_nonneg {p : ℕ} [NeZero p] (S : Finset (ZMod p)) :
    0 ≤ endpointResidueValue S := by
  have hcard : S.card ≤ p := by simpa only [ZMod.card] using S.card_le_univ
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hd : residueDensity S ≤ 1 := by
    rw [residueDensity, div_le_one hp]
    exact_mod_cast hcard
  exact div_nonneg (sub_nonneg.mpr hd) (Real.sqrt_nonneg _)

theorem endpointResidueValue_balanced {p : ℕ} (S : Finset (ZMod p))
    (hlo : (1 / 3 : ℝ) ≤ residueDensity S) (hhi : residueDensity S ≤ 2 / 3) :
    (1 / 2 : ℝ) ≤ endpointResidueValue S := by
  have hv : 0 < residueVariance S := by
    unfold residueVariance
    nlinarith
  have hs : 0 < Real.sqrt (residueVariance S) := Real.sqrt_pos.mpr hv
  have hsq := Real.sq_sqrt hv.le
  have hbound : Real.sqrt (residueVariance S) ≤ 2 * (1 - residueDensity S) := by
    have hvar : residueVariance S ≤ (2 * (1 - residueDensity S)) ^ 2 := by
      unfold residueVariance
      nlinarith
    nlinarith [Real.sqrt_nonneg (residueVariance S)]
  rw [endpointResidueValue, le_div_iff₀ hs]
  linarith

theorem halfPrimeScalar_nonneg {n : ℕ} (P : Finset ℕ)
    (μ : Fin n → P → ℝ) (w : (Fin n → P) → ℝ) (c : Fin n → P → ℝ)
    (hμ : ∀ i p, 0 ≤ μ i p) (hw : ∀ x, 0 ≤ w x) (hc : ∀ i p, 0 ≤ c i p) :
    0 ≤ halfPrimeScalar P μ w c :=
  Finset.sum_nonneg (fun x _ => mul_nonneg
    (mul_nonneg (productPrior_nonneg μ hμ x) (hw x))
    (Finset.prod_nonneg (fun i _ => hc i (x i))))


theorem halfPrimeMean_giant_endpoint_lower {n : ℕ}
    (P : Finset ℕ) [∀ q : P, NeZero (q : ℕ)]
    (μ₀ : P → ℝ) (μ : Fin n → P → ℝ)
    (F₀ : (q : P) → ZMod (q : ℕ) → ℂ)
    (F : Fin n → (q : P) → ZMod (q : ℕ) → ℂ)
    (w : (Fin n → P) → ℝ) (cval : Fin n → P → ℝ)
    (hμ : ∀ i q, 0 ≤ μ i q) (hw : ∀ x, 0 ≤ w x)
    (hcval : ∀ i q, 0 ≤ cval i q)
    (hF₀ : ∀ q a, (F₀ q a).im = 0) (hF : ∀ i q a, (F i q a).im = 0)
    (E : Finset ℤ) (S : Finset (Fin n → P)) (β γ δ c : ℝ)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hc : 0 ≤ c)
    (hmass : β ≤ ∑ x ∈ S, productPrior μ x * w x)
    (hgood : ∀ x ∈ S, ∀ i, γ ≤ cval i (x i))
    (hendpoint : ∀ a ∈ E, ∀ i q, F i q (a : ZMod (q : ℕ)) = (cval i q : ℂ))
    (hmean : (E.card : ℝ) * δ ≤
      ∑ a ∈ E, (∑ q : P, (μ₀ q : ℂ) * F₀ q (a : ZMod (q : ℕ))).re)
    (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (hX : 0 < X)
    (hψ : ∀ x, 0 ≤ (ψ x).re) (hcE : ∀ a ∈ E, c ≤ (ψ ((a : ℝ) / X)).re) :
    let ν := Fin.cons μ₀ μ
    let H := Fin.cons F₀ F
    let W := fun y : Fin (n + 1) → P => (w (Fin.tail y) : ℂ)
    (E.card : ℝ) * (c * (β * γ ^ n * δ) ^ 2) ≤
      ‖∑ x : Fin ((n + 1) + (n + 1)) → P,
        (productPrior (Fin.append ν ν) x : ℂ) * doubledHalfWeight W x *
          physicalTupleSum P x (Fin.append H H) ψ X‖ := by
  dsimp only
  let κ := halfPrimeScalar P μ w cval
  have hk : 0 ≤ κ := halfPrimeScalar_nonneg P μ w cval hμ hw hcval
  have hkl : β * γ ^ n ≤ κ := halfPrimeScalar_lower P μ w cval hμ hw hcval
    S β γ hγ hmass hgood
  apply halfPrimeMean_endpoint_lower P (Fin.cons μ₀ μ) (Fin.cons F₀ F)
    (fun y => (w (Fin.tail y) : ℂ)) ψ X hX
    (fun a => halfPrimeMean_real P _ _ _
      (fun i q b => Fin.cases (hF₀ q b) (fun j => hF j q b) i)
      (fun _ => Complex.ofReal_im _) a)
    E c (β * γ ^ n * δ) hc (by positivity) hψ hcE
  have heq : (∑ a ∈ E, (halfPrimeMean P (Fin.cons μ₀ μ) (Fin.cons F₀ F)
      (fun y => (w (Fin.tail y) : ℂ)) a).re) =
      κ * ∑ a ∈ E, (∑ q : P, (μ₀ q : ℂ) * F₀ q (a : ZMod (q : ℕ))).re := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [halfPrimeMean_cons_scalar P μ₀ μ F₀ F w cval a (hendpoint a ha)]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, κ]
  rw [heq]
  calc
    _ ≤ κ * ((E.card : ℝ) * δ) := by
      have h := mul_le_mul_of_nonneg_right hkl
        (mul_nonneg (Nat.cast_nonneg E.card) hδ)
      nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hmean hk

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/HalfPrimeInitialAmplitude.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap FourierTransform

noncomputable def primeHalfTests {n : ℕ} (P : Finset ℕ) [∀ q : P, NeZero (q : ℕ)]
    (S : (q : P) → Finset (ZMod (q : ℕ))) (favorable : P → Bool) :
    Fin (n + 1) → (q : P) → ZMod (q : ℕ) → ℂ :=
  Fin.cons (fun q => primePhysicalTest (S q) true (favorable q))
    (fun _ q => normalizedResidueIndicator (S q))

theorem primeHalfTests_sum {n : ℕ} (P : Finset ℕ) [∀ q : P, NeZero (q : ℕ)]
    (S : (q : P) → Finset (ZMod (q : ℕ))) (favorable : P → Bool)
    (i : Fin (n + 1)) (q : P) : (∑ a, primeHalfTests P S favorable i q a) = 0 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact primePhysicalTest_sum (S q) true (favorable q)
  · exact normalizedResidueIndicator_sum (S q)

theorem primeHalfTests_energy {n : ℕ} (P : Finset ℕ) [∀ q : P, NeZero (q : ℕ)]
    (S : (q : P) → Finset (ZMod (q : ℕ))) (favorable : P → Bool)
    (i : Fin (n + 1)) (q : P) : (∑ a, ‖primeHalfTests P S favorable i q a‖ ^ 2) ≤ q := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact primePhysicalTest_energy (S q) true (favorable q)
  · exact normalizedResidueIndicator_energy_le (S q)


theorem primeHalfTests_statistic_lower {n : ℕ}
    (P : Finset ℕ) [∀ q : P, NeZero (q : ℕ)] (hP : ∀ q ∈ P, q.Prime)
    (S : (q : P) → Finset (ZMod (q : ℕ))) (favorable : P → Bool)
    (μ₀ : P → ℝ) (μ : Fin n → P → ℝ) (w : (Fin n → P) → ℝ)
    (hμ : ∀ i q, 0 ≤ μ i q) (hw : ∀ x, 0 ≤ w x)
    (E : Finset ℤ) (B : Finset (Fin n → P)) (β δ c : ℝ)
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hc : 0 ≤ c)
    (hmass : β ≤ ∑ x ∈ B, productPrior μ x * w x)
    (hbalance : ∀ x ∈ B, ∀ i, (1 / 3 : ℝ) ≤ residueDensity (S (x i)) ∧
      residueDensity (S (x i)) ≤ 2 / 3)
    (hendpoint : ∀ a ∈ E, ∀ q : P, (a : ZMod (q : ℕ)) ∈ S q)
    (hmean : (E.card : ℝ) * δ ≤ ∑ a ∈ E,
      (∑ q : P, (μ₀ q : ℂ) * primePhysicalTest (S q) true (favorable q)
        (a : ZMod (q : ℕ))).re)
    (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (hX : 0 < X)
    (hψ : ∀ x, 0 ≤ (ψ x).re) (hcE : ∀ a ∈ E, c ≤ (ψ ((a : ℝ) / X)).re) :
    let ν := Fin.cons μ₀ μ
    let F : Fin (n + 1) → (q : P) → ZMod (q : ℕ) → ℂ := primeHalfTests P S favorable
    let W := fun y : Fin (n + 1) → P => (w (Fin.tail y) : ℂ)
    (E.card : ℝ) * (c * (β * (1 / 2 : ℝ) ^ n * δ) ^ 2) ≤
      ‖∑ x : Fin ((n + 1) + (n + 1)) → P,
        (productPrior (Fin.append ν ν) x : ℂ) * doubledHalfWeight W x *
          physicalTupleSum P x (Fin.append F F) ψ X‖ := by
  let : ∀ q : P, Fact (q : ℕ).Prime := fun q => ⟨hP q q.property⟩
  exact halfPrimeMean_giant_endpoint_lower P μ₀ μ
    (fun q => primePhysicalTest (S q) true (favorable q))
    (fun _ q => normalizedResidueIndicator (S q)) w
    (fun _ q => endpointResidueValue (S q)) hμ hw
    (fun _ q => endpointResidueValue_nonneg (S q))
    (fun q a => primePhysicalTest_real (S q) true (favorable q) a)
    (fun _ _ _ => Complex.ofReal_im _) E B β (1 / 2) δ c hβ (by norm_num) hδ hc
    hmass (fun x hx i => endpointResidueValue_balanced (S (x i))
      (hbalance x hx i).1 (hbalance x hx i).2)
    (fun a ha _ q => normalizedResidueIndicator_endpoint (S q) _ (hendpoint a ha q))
    hmean ψ X hX hψ hcE


theorem primeHalfTests_initialAmplitude_lower {n : ℕ}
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
    (∀ x, W x ≠ 0 → H * (∏ i, (x i : ℕ)) ≤ N * X) →
    (∀ t : ℝ, H < |t| → 𝓕 ψ t = 0) →
    (∀ p : P, H * R < (p : ℝ)) →
    (∀ x, W x ≠ 0 → X * Real.exp Δ ≤ ∏ i, (x i : ℝ)) →
    (∀ x, W x ≠ 0 → (∏ i, (x i : ℝ)) ≤ X * R) →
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
  exact regularInitialAmplitude_lower_of_energy P hP (Fin.append ν ν) (Fin.append C C)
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
    ψ X H R Δ η hX hR N W hW hcut hsupp hsmall hlower hupper (hscale.trans hpositive)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/RoundedScheduleRanges.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped Topology BigOperators


theorem eventually_rounded_schedule_ranges (C : ℝ) :
    ∀ᶠ m : ℝ in atTop, ∀ Δ : ℝ, 0 ≤ Δ → ∀ j : ℕ, ∀ T : ℝ,
      ∀ M B L K : ℕ,
      Real.exp (T - C) ≤ M → B ≤ naturalProductCap (T + C) →
      Real.exp (T + transferNextGap Δ m j - C) ≤ L →
      K ≤ naturalProductCap (T + transferNextGap Δ m j + C) →
      2 * B * naturalTransferCutoff Δ m j < L ∧
      2 * naturalTransferCutoff Δ m j * K ≤ naturalTransferCutoff Δ m (j + 1) * M := by
  filter_upwards [eventually_transfer_integer_ranges C] with m hm
  intro Δ hΔ j T M B L K hM hB hL hK
  obtain ⟨hg, hs⟩ := hm Δ hΔ j T M L hM hL
  exact ⟨(Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hB)).trans_lt hg,
    (Nat.mul_le_mul_left _ hK).trans hs⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FixedPivotFullPair.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate Classical SchwartzMap

theorem fixed_pivot_full_original_pair_bound {J : Type*} [Fintype J] {K : Type*} [Fintype K] [Nonempty K] {n : ℕ}
    (a b : K) (hab : a ≠ b)
    (template template' : WordTransferTemplate (ExpandedScheduledVariable (Option (K)) n) n)
    (C C' : WordPrimeDecoration (Option (K)) n)
    (U U' D D' : WordRangeDecoration (ExpandedScheduledVariable (Option (K)) n) n)
    (t t' : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (ht' : NonzeroInternalFrequencies n t')
    (hC : C.Coordinates (· ≠ none)) (hC' : C'.Coordinates (· ≠ none))
    (B : ℕ) (hB : 1 ≤ B) (hwords : template.WordsBounded B) (hwords' : template'.WordsBounded B)
    (hD : D.WordsBounded B) (hD' : D'.WordsBounded B)
    (hU : U.WordsBounded B) (hU' : U'.WordsBounded B)
    (f f' : WordFourierParameters n)
    (χ : Option (K) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (graph : Option (K) → Option (K) → ℤ)
    (unary : Option (K) → ℕ → ℂ) (hunary : ∀ i x, ‖unary i x‖ ≤ 1)
    (hself : graph (some a) (some a) = 0 ∧ graph (some b) (some b) = 0) (hreverse : graph (some b) (some a) = 0)
    (P : Finset ℕ) (hP : P.Nonempty) (hprime : ∀ p ∈ P, p.Prime)
    (Q : K → Finset ℕ) (hQP : ∀ i, Q i ⊆ P)
    (hQmass : ∀ i, 0 < ∑ q ∈ Q i, (q : ℝ)⁻¹)
    (hnonprincipal : ∀ q ∈ Q a, χ (some a) q ^ graph (some a) (some b) ≠ 1)
    (A E : ℕ) (hA : 0 < A)
    (hMA : wordTransferFullPeriod n t B * wordTransferFullPeriod n t' B ≤ A)
    (hsmall : ∀ p ∈ P, ∀ s ∈ allFrequencyList n t, 0 < s.natAbs ∧ s.natAbs < p)
    (hsmall' : ∀ p ∈ P, ∀ s ∈ allFrequencyList n t', 0 < s.natAbs ∧ s.natAbs < p)
    (hlow : ∀ p ∈ Q b, 2 * A ≤ p) (hhigh : ∀ p ∈ Q b, p ≤ E)
    (lower : ℝ) (hlower : 0 < lower) (hlowerQ : ∀ q ∈ Q a, lower ≤ (q : ℝ))
    (Bq : ℕ) (hBq : ∀ q : Q a, (q : ℕ) ≤ Bq)
    (α V R : ℝ) (hα : 0 ≤ α) (hV : 0 < V) (hR : 3 ≤ R)
    (M : ℕ) (hM : (M : ℝ) ≤ R)
    (hmax : ∀ i p, primeSubsetPrior P (Q i) p ≤ α)
    (hlowerP : ∀ p ∈ P, V ≤ Real.log (p : ℝ)) (hupperP : ∀ p ∈ P, (p : ℝ) ≤ R)
    (checks : J → TopPrimeCondition (K))
    (hchecks : ∀ j, (checks j).Bounded R)
    (hfreq : ∀ s ∈ allFrequencyList n t, |(s : ℝ)| ≤ R)
    (hfreq' : ∀ s ∈ allFrequencyList n t', |(s : ℝ)| ≤ R)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hnum : rangedWordTransferPairBound template template' D D' t t' ht ht' B f f'
      A E (Q b) (Q a) lower Bq ≤ δ ^ 2) :
    ‖∑ x : K → P, ((∏ i, primeSubsetPrior P (Q i) (x i) : ℝ) : ℂ) *
      (if ∀ j, (checks j).Holds (fun i => (x i : ℕ)) then
        finiteEdgeWeight (dirichletGraphEdge χ graph) unary (fixedPivotPrimeValues M (fun i => (x i : ℕ))) *
        (f.primeUnitRangedCoefficient C U D template t ht (fixedPivotPrimeValues M (fun i => (x i : ℕ))) *
          conj (f'.primeUnitRangedCoefficient C' U' D' template' t' ht' (fixedPivotPrimeValues M (fun i => (x i : ℕ))))) else 0)‖ ≤
      δ + ((SchwartzMap.seminorm ℝ 0 0 f.profile) ^ (2 ^ n) *
        (SchwartzMap.seminorm ℝ 0 0 f'.profile) ^ (2 ^ n)) *
        (((C.count + C'.count : ℕ) : ℝ) * (B ^ (n + 1) : ℕ) + Fintype.card J) *
        (α + Real.log R / V * α) := by
  let : Nonempty P := hP.to_subtype
  let N := (SchwartzMap.seminorm ℝ 0 0 f.profile) ^ (2 ^ n) *
    (SchwartzMap.seminorm ℝ 0 0 f'.profile) ^ (2 ^ n)
  let cost := ((C.count + C'.count : ℕ) : ℝ) * (B ^ (n + 1) : ℕ)
  let atom := α + Real.log R / V * α
  have hatom : 0 ≤ atom := by
    dsimp [atom]
    have hr : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
    positivity
  have hN : 0 ≤ N := by
    dsimp [N]
    exact mul_nonneg (pow_nonneg (apply_nonneg _ _) _) (pow_nonneg (apply_nonneg _ _) _)
  have hbase := fixed_pivot_prime_original_pair_bound a b hab template template'
    C C' U U' D D' t t' ht ht' hC hC' B hB hwords hwords' hD hD' hU hU' f f'
    χ graph unary hunary hself hreverse P hP hprime Q hQP hQmass hnonprincipal
    A E hA hMA hsmall hsmall' hlow hhigh lower hlower hlowerQ Bq hBq
    α V R hα hV hR M hM hmax hlowerP hupperP hfreq hfreq' δ hδ hnum
  have hh := fixed_pivot_top_prime_coefficient_pair_bound (fun p : P => (p : ℕ)) Subtype.val_injective
    (fun p => hprime p p.property) checks C C' U U' D D' template template' t t' ht ht'
    f f' (fun i => primeSubsetPrior P (Q i))
    (fun i p => primeSubsetPrior_nonneg P (Q i) p)
    (fun i => primeSubsetPrior_mass P (Q i) (hQP i) (hQmass i).ne')
    α V R hα hV hR hmax (fun p => hlowerP p p.property)
    (fun p => hupperP p p.property) hchecks M
    (finiteEdgeWeight (dirichletGraphEdge χ graph) unary)
    (fun x => finiteEdgeWeight_norm _ _ x (dirichletGraphEdge_norm χ graph) hunary)
    (δ + N * cost * atom) (add_nonneg hδ (mul_nonneg (mul_nonneg hN (by positivity)) hatom))
    (by
      simp only [finiteProductPrior]
      convert hbase using 1
      dsimp [N, cost, atom]
      ring)
  change _ ≤ δ + N * (cost + Fintype.card J) * atom
  simp only [finiteProductPrior] at hh
  convert hh using 1
  dsimp [N, cost, atom]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FixedPivotGraphEmbedding.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

def fixedPivotGraph {V : Type*} (g : V → V → ℤ) : Option V → Option V → ℤ
  | some i, some j => g i j
  | _, _ => 0

noncomputable def fixedPivotCharacters {V : Type*}
    (χ : V → ∀ p : ℕ, DirichletCharacter ℂ p) : Option V → ∀ p : ℕ, DirichletCharacter ℂ p
  | none, _ => 1
  | some i, p => χ i p

def fixedPivotUnary {V : Type*} (ν : V → ℕ → ℂ) : Option V → ℕ → ℂ
  | none, _ => 1
  | some i, p => ν i p

theorem fixedPivotUnary_norm {V : Type*} (ν : V → ℕ → ℂ)
    (hν : ∀ i p, ‖ν i p‖ ≤ 1) (i : Option V) (p : ℕ) :
    ‖fixedPivotUnary ν i p‖ ≤ 1 := by
  cases i
  · simp only [fixedPivotUnary, norm_one, le_refl]
  · exact hν _ _

theorem fixedPivotGraph_phase {V : Type*} [Fintype V]
    (χ : V → ∀ p : ℕ, DirichletCharacter ℂ p) (g : V → V → ℤ)
    (ν : V → ℕ → ℂ) (M : ℕ) (p : V → ℕ) :
    finiteEdgeWeight (dirichletGraphEdge (fixedPivotCharacters χ) (fixedPivotGraph g))
      (fixedPivotUnary ν) (fixedPivotPrimeValues M p) =
      finiteEdgeWeight (dirichletGraphEdge χ g) ν p := by
  simp only [finiteEdgeWeight, Fintype.prod_option, fixedPivotUnary, fixedPivotGraph,
    fixedPivotCharacters, dirichletGraphEdge, fixedPivotPrimeValues,
    zpow_zero, one_mul, mul_one, Finset.prod_const_one]
  congr 1

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FixedPivotRatioPair.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate Classical SchwartzMap

theorem fixed_pivot_full_original_pair_ratio_bound {J : Type*} [Fintype J] {K : Type*} [Fintype K] [Nonempty K] {n : ℕ}
    (a b : K) (hab : a ≠ b)
    (template template' : WordTransferTemplate (ExpandedScheduledVariable (Option (K)) n) n)
    (C C' : WordPrimeDecoration (Option (K)) n)
    (U U' D D' : WordRangeDecoration (ExpandedScheduledVariable (Option (K)) n) n)
    (t t' : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (ht' : NonzeroInternalFrequencies n t')
    (hC : C.Coordinates (· ≠ none)) (hC' : C'.Coordinates (· ≠ none))
    (B : ℕ) (hB : 1 ≤ B) (hwords : template.WordsBounded B) (hwords' : template'.WordsBounded B)
    (hD : D.WordsBounded B) (hD' : D'.WordsBounded B)
    (hU : U.WordsBounded B) (hU' : U'.WordsBounded B)
    (f f' : WordFourierParameters n)
    (χ : Option (K) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (graph : Option (K) → Option (K) → ℤ)
    (unary : Option (K) → ℕ → ℂ) (hunary : ∀ i x, ‖unary i x‖ ≤ 1)
    (hself : graph (some a) (some a) = 0 ∧ graph (some b) (some b) = 0) (hreverse : graph (some b) (some a) = 0)
    (P : Finset ℕ) (hP : P.Nonempty) (hprime : ∀ p ∈ P, p.Prime)
    (Q : K → Finset ℕ) (hQP : ∀ i, Q i ⊆ P)
    (hQmass : ∀ i, 0 < ∑ q ∈ Q i, (q : ℝ)⁻¹)
    (hnonprincipal : ∀ q ∈ Q a, χ (some a) q ^ graph (some a) (some b) ≠ 1)
    (A E : ℕ) (hA : 0 < A)
    (hMA : wordTransferFullPeriod n t B * wordTransferFullPeriod n t' B ≤ A)
    (hsmall : ∀ p ∈ P, ∀ s ∈ allFrequencyList n t, 0 < s.natAbs ∧ s.natAbs < p)
    (hsmall' : ∀ p ∈ P, ∀ s ∈ allFrequencyList n t', 0 < s.natAbs ∧ s.natAbs < p)
    (hlow : ∀ p ∈ Q b, 2 * A ≤ p) (hhigh : ∀ p ∈ Q b, p ≤ E)
    (lower : ℝ) (hlower : 0 < lower) (hlowerQ : ∀ q ∈ Q a, lower ≤ (q : ℝ))
    (Bq : ℕ) (hBq : ∀ q : Q a, (q : ℕ) ≤ Bq)
    (α V R : ℝ) (hα : 0 ≤ α) (hV : 0 < V) (hR : 3 ≤ R)
    (M : ℕ) (hM : (M : ℝ) ≤ R)
    (hmax : ∀ i p, primeSubsetPrior P (Q i) p ≤ α)
    (hlowerP : ∀ p ∈ P, V ≤ Real.log (p : ℝ)) (hupperP : ∀ p ∈ P, (p : ℝ) ≤ R)
    (checks : J → TopPrimeCondition (K))
    (hchecks : ∀ j, (checks j).Bounded R)
    (hfreq : ∀ s ∈ allFrequencyList n t, |(s : ℝ)| ≤ R)
    (hfreq' : ∀ s ∈ allFrequencyList n t', |(s : ℝ)| ≤ R)
    (word : List (K)) (hword : word.length + 1 ≤ B)
    (X : ℝ) (hX : 0 < X)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hnum : rangedWordTransferPairBound template template' (D.prependRoot (originalProductRange (word.map some) n X 0)) D' t t' ht ht' B f f'
      A E (Q b) (Q a) lower Bq ≤ δ ^ 2) :
    let F : (K → P) → ℂ := fun x =>
      ((∏ i, primeSubsetPrior P (Q i) (x i) : ℝ) : ℂ) *
        (if ∀ j, (checks j).Holds (fun i => (x i : ℕ)) then
          finiteEdgeWeight (dirichletGraphEdge χ graph) unary (fixedPivotPrimeValues M (fun i => (x i : ℕ))) *
          (f.primeUnitRangedCoefficient C U D template t ht (fixedPivotPrimeValues M (fun i => (x i : ℕ))) *
            conj (f'.primeUnitRangedCoefficient C' U' D' template' t' ht' (fixedPivotPrimeValues M (fun i => (x i : ℕ))))) else 0)
    ‖∑ x, ((X / ((word.map (fun i => (x i : ℕ))).prod : ℝ) : ℝ) : ℂ) *
      (if X ≤ ((word.map (fun i => (x i : ℕ))).prod : ℝ) then F x else 0)‖ ≤
      δ + ((SchwartzMap.seminorm ℝ 0 0 f.profile) ^ (2 ^ n) *
        (SchwartzMap.seminorm ℝ 0 0 f'.profile) ^ (2 ^ n)) *
        (((C.count + C'.count : ℕ) : ℝ) * (B ^ (n + 1) : ℕ) + Fintype.card J) *
        (α + Real.log R / V * α) := by
  let F : (K → P) → ℂ := fun x =>
    ((∏ i, primeSubsetPrior P (Q i) (x i) : ℝ) : ℂ) *
      (if ∀ j, (checks j).Holds (fun i => (x i : ℕ)) then
        finiteEdgeWeight (dirichletGraphEdge χ graph) unary (fixedPivotPrimeValues M (fun i => (x i : ℕ))) *
        (f.primeUnitRangedCoefficient C U D template t ht (fixedPivotPrimeValues M (fun i => (x i : ℕ))) *
          conj (f'.primeUnitRangedCoefficient C' U' D' template' t' ht' (fixedPivotPrimeValues M (fun i => (x i : ℕ))))) else 0)
  let H : (K → P) → ℝ := fun x => ((word.map (fun i => (x i : ℕ))).prod : ℝ)
  let E0 := δ + ((SchwartzMap.seminorm ℝ 0 0 f.profile) ^ (2 ^ n) *
    (SchwartzMap.seminorm ℝ 0 0 f'.profile) ^ (2 ^ n)) *
    (((C.count + C'.count : ℕ) : ℝ) * (B ^ (n + 1) : ℕ) + Fintype.card J) *
    (α + Real.log R / V * α)
  have hE : 0 ≤ E0 := by
    have hf := pow_nonneg (show 0 ≤ SchwartzMap.seminorm ℝ 0 0 f.profile from apply_nonneg _ _) (2 ^ n)
    have hf' := pow_nonneg (show 0 ≤ SchwartzMap.seminorm ℝ 0 0 f'.profile from apply_nonneg _ _) (2 ^ n)
    have hlog : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
    dsimp [E0]
    positivity
  have hc (R0 : ℝ) : ‖∑ x, if H x ≤ R0 then (if X ≤ H x then F x else 0) else 0‖ ≤ E0 := by
    have hDR := D.prependRoot_bounded (originalProductRange (word.map some) n X R0)
      (by simpa only [originalProductRange, List.length_map] using hword) hD
    have hnR : rangedWordTransferPairBound template template'
        (D.prependRoot (originalProductRange (word.map some) n X R0)) D' t t' ht ht' B f f'
        A E (Q b) (Q a) lower Bq ≤ δ ^ 2 := by
      rw [rangedWordTransferPairBound_root_endpoints template template' D D'
        (originalProductRange (word.map some) n X R0) (originalProductRange (word.map some) n X 0)]
      exact hnum
    have hh := fixed_pivot_full_original_pair_bound a b hab template template' C C' U U'
      (D.prependRoot (originalProductRange (word.map some) n X R0)) D' t t' ht ht' hC hC' B hB hwords hwords'
      hDR hD' hU hU' f f' χ graph unary hunary hself hreverse P hP hprime Q hQP hQmass
      hnonprincipal A E hA hMA hsmall hsmall' hlow hhigh lower hlower hlowerQ Bq hBq
      α V R hα hV hR M hM hmax hlowerP hupperP checks hchecks hfreq hfreq' δ hδ hnR
    convert hh using 1
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [primeUnitRangedCoefficient_originalProductRange]
    simp only [List.map_map, Function.comp_def, fixedPivotPrimeValues]
    dsimp only [F, H]
    split_ifs <;> simp_all <;> linarith
  exact finite_product_ratio_norm_bound_on_support Finset.univ H
    (fun x => if X ≤ H x then F x else 0) X E0 hX hE
    (by intro x _ hx; by_contra hn; simp only [hn, ite_false, ne_eq, not_true_eq_false] at hx)
    hc

end Ostmann

end OAI

end
