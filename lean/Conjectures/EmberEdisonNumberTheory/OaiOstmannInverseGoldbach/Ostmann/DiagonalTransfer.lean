import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LogDerivativeDiskBound
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.BooleanAlgebra
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HermitianEigenvector
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Prime.Basic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LeafFrequencyBudget
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/IntegerIntervalDistribution.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical
open MeasureTheory

theorem integer_interval_residue_error (lo hi q a : ℕ) (hlo : lo ≤ hi) (hq : 0 < q) :
    |(((Finset.Ioc lo hi).filter fun n => Nat.ModEq q n a).card : ℝ) -
      ((hi : ℝ) - lo) / q| ≤ 1 := by
  let A : ℚ := ((lo : ℚ) - a) / q
  let B : ℚ := ((hi : ℚ) - a) / q
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hAB : A ≤ B := by
    dsimp [A, B]
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (by exact_mod_cast hlo : (lo : ℚ) ≤ hi) a) hq'.le
  have hf := Int.floor_mono hAB
  have hcard := Nat.Ioc_filter_modEq_card lo hi hq a
  have hcast : (((Finset.Ioc lo hi).filter fun n => Nat.ModEq q n a).card : ℚ) =
      ((⌊B⌋ : ℤ) : ℚ) - ((⌊A⌋ : ℤ) : ℚ) := by
    rw [max_eq_left (sub_nonneg.mpr hf)] at hcard
    exact_mod_cast hcard
  have hA := Int.floor_le A
  have hA' := Int.lt_floor_add_one A
  have hB := Int.floor_le B
  have hB' := Int.lt_floor_add_one B
  have hrat : |(((Finset.Ioc lo hi).filter fun n => Nat.ModEq q n a).card : ℚ) -
      ((hi : ℚ) - lo) / q| ≤ 1 := by
    rw [hcast]
    have hid : ((hi : ℚ) - lo) / q = B - A := by dsimp [A, B]; ring
    rw [hid, abs_le]
    constructor <;> linarith
  have hr : ((|(((Finset.Ioc lo hi).filter fun n => Nat.ModEq q n a).card : ℚ) -
      ((hi : ℚ) - lo) / q| : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) := Rat.cast_le.mpr hrat
  simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_one] using hr

theorem real_interval_residue_error (q a : ℕ) (hq : 0 < q) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) :
    |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter fun n => Nat.ModEq q n a).card : ℝ) -
      (v - u) / q| ≤ 2 := by
  have h := integer_interval_residue_error ⌊u⌋₊ ⌊v⌋₊ q a (Nat.floor_mono huv) hq
  have hv : 0 ≤ v := hu.trans huv
  have hu0 := Nat.floor_le hu
  have hu1 := Nat.lt_floor_add_one u
  have hv0 := Nat.floor_le hv
  have hv1 := Nat.lt_floor_add_one v
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hd : |(((⌊v⌋₊ : ℕ) : ℝ) - ⌊u⌋₊) / q - (v - u) / q| ≤ 1 := by
    rw [← sub_div, abs_div, abs_of_pos hq0, div_le_one hq0, abs_le]
    constructor <;> linarith
  have ht := norm_sub_le_norm_sub_add_norm_sub
    (((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter fun n => Nat.ModEq q n a).card : ℝ)
    ((((⌊v⌋₊ : ℕ) : ℝ) - ⌊u⌋₊) / q) ((v - u) / q)
  simp only [Real.norm_eq_abs] at ht
  linarith


theorem integer_log_interval_residue_error (q a : ℕ) (hq : 0 < q)
    (s t G : ℝ) (hst : s ≤ t) :
    |Real.exp (-G) *
      (((Finset.Ioc ⌊Real.exp s⌋₊ ⌊Real.exp t⌋₊).filter fun n => Nat.ModEq q n a).card : ℝ) -
      Real.exp (-G) * ((Real.exp t - Real.exp s) / q)| ≤ 2 * Real.exp (-G) := by
  rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left
    (real_interval_residue_error q a hq (Real.exp_pos s).le (Real.exp_le_exp.mpr hst))
    (Real.exp_pos (-G)).le).trans_eq (mul_comm _ _)

noncomputable def integerLogDensity (q : ℕ) (G y : ℝ) : ℝ :=
  Real.exp (y - G) / q

theorem integerLogDensity_integral (q : ℕ) (s t G : ℝ) (hst : s ≤ t) :
    (∫ y in Set.Ioc s t, integerLogDensity q G y) =
      Real.exp (-G) * ((Real.exp t - Real.exp s) / q) := by
  calc
    _ = ∫ y in Set.Ioc s t, (Real.exp (-G) / q) * Real.exp y := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro y _
      dsimp [integerLogDensity]
      rw [Real.exp_sub, Real.exp_neg]
      ring
    _ = (Real.exp (-G) / q) * (∫ y in Set.Ioc s t, Real.exp y) := integral_const_mul _ _
    _ = _ := by
      rw [← intervalIntegral.integral_of_le hst, integral_exp]
      ring


theorem integer_log_density_error (q a : ℕ) (hq : 0 < q)
    (s t G : ℝ) (hst : s ≤ t) :
    |Real.exp (-G) *
      (((Finset.Ioc ⌊Real.exp s⌋₊ ⌊Real.exp t⌋₊).filter fun n => Nat.ModEq q n a).card : ℝ) -
      ∫ y in Set.Ioc s t, integerLogDensity q G y| ≤ 2 * Real.exp (-G) := by
  rw [integerLogDensity_integral q s t G hst]
  exact integer_log_interval_residue_error q a hq s t G hst

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FiniteProductPrior.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def productPrior {A : Type*} {n : ℕ}
    (μ : Fin n → A → ℝ) (x : Fin n → A) : ℝ := ∏ i, μ i (x i)

theorem productPrior_nonneg {A : Type*} {n : ℕ}
    (μ : Fin n → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a) (x : Fin n → A) :
    0 ≤ productPrior μ x := Finset.prod_nonneg fun i _ => hμ i (x i)

theorem productPrior_mass {A : Type*} [Fintype A] {n : ℕ}
    (μ : Fin n → A → ℝ) (hμ : ∀ i, ∑ a, μ i a = 1) :
    (∑ x : Fin n → A, productPrior μ x) = 1 := by
  unfold productPrior
  rw [← Fintype.prod_sum]
  simp only [hμ, Finset.prod_const_one]

theorem productPrior_cons {A : Type*} {n : ℕ}
    (μ : Fin (n + 1) → A → ℝ) (a : A) (x : Fin n → A) :
    productPrior μ (Fin.cons a x) = μ 0 a * productPrior (fun i => μ i.succ) x := by
  simp only [productPrior, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem sum_productPrior_cons {A : Type*} [Fintype A] {n : ℕ}
    (μ : Fin (n + 1) → A → ℝ) (f : (Fin (n + 1) → A) → ℝ) :
    (∑ v, productPrior μ v * f v) =
      ∑ x : Fin n → A, productPrior (fun i => μ i.succ) x *
        ∑ a : A, μ 0 a * f (Fin.cons a x) := by
  have h := (Fin.consEquiv (fun _ : Fin (n + 1) => A)).sum_comp
    (fun v => productPrior μ v * f v)
  rw [← h, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change productPrior μ (Fin.cons a x) * f (Fin.cons a x) = _
  rw [productPrior_cons]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PositiveWordBins.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def binnedWordAverage {A B : Type*} [Fintype A] {n : ℕ}
    (μ : Fin n → A → ℝ) (F : Fin n → A → ℂ) (bin : (Fin n → A) → B) (b : B) : ℂ :=
  ∑ x, if bin x = b then (productPrior μ x : ℂ) * ∏ i, F i (x i) else 0

theorem binnedWordAverage_sum {A B : Type*} [Fintype A] [Fintype B] {n : ℕ}
    (μ : Fin n → A → ℝ) (F : Fin n → A → ℂ) (bin : (Fin n → A) → B) :
    (∑ b, binnedWordAverage μ F bin b) = ∏ i, ∑ a, (μ i a : ℂ) * F i a := by
  unfold binnedWordAverage
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [productPrior, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : Fin n) (a : A) => (μ i a : ℂ) * F i a)).symm


theorem binnedWordAverage_total_lower {A B : Type*} [Fintype A] [Fintype B] {n : ℕ}
    (μ : Fin n → A → ℝ) (F : Fin n → A → ℂ) (bin : (Fin n → A) → B)
    (δ : ℝ) (hδ : 0 ≤ δ) (hmean : ∀ i, δ ≤ (∑ a, (μ i a : ℂ) * F i a).re) :
    δ ^ n ≤ ‖∑ b, binnedWordAverage μ F bin b‖ := by
  rw [binnedWordAverage_sum, norm_prod]
  calc
    δ ^ n = ∏ _i : Fin n, δ := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hδ)
      (fun i _ => (hmean i).trans (Complex.re_le_norm _))


theorem exists_large_complex_bin {B : Type*} [Fintype B] [Nonempty B]
    (v : B → ℂ) : ∃ b, ‖∑ j, v j‖ ≤ (Fintype.card B : ℝ) * ‖v b‖ := by
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖) Finset.univ_nonempty
  refine ⟨b, (norm_sum_le _ _).trans ?_⟩
  calc
    (∑ j, ‖v j‖) ≤ ∑ _j : B, ‖v b‖ := Finset.sum_le_sum (fun j hj => hb j hj)
    _ = _ := by simp

theorem exists_large_word_bin {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] {n : ℕ}
    (μ : Fin n → A → ℝ) (F : Fin n → A → ℂ) (bin : (Fin n → A) → B)
    (δ : ℝ) (hδ : 0 ≤ δ) (hmean : ∀ i, δ ≤ (∑ a, (μ i a : ℂ) * F i a).re) :
    ∃ b, δ ^ n ≤ (Fintype.card B : ℝ) * ‖binnedWordAverage μ F bin b‖ := by
  obtain ⟨b, hb⟩ := exists_large_complex_bin (binnedWordAverage μ F bin)
  exact ⟨b, (binnedWordAverage_total_lower μ F bin δ hδ hmean).trans hb⟩

theorem common_large_bin {B : Type*} [Fintype B] [Nonempty B]
    (E : Finset ℕ) (v : ℕ → B → ℂ) (η : ℝ)
    (hE : ∀ a ∈ E, η ≤ ‖∑ b, v a b‖) :
    ∃ b, ∃ S : Finset ℕ, S ⊆ E ∧ E.card ≤ Fintype.card B * S.card ∧
      ∀ a ∈ S, η ≤ (Fintype.card B : ℝ) * ‖v a b‖ := by
  have hex : ∀ a : ℕ, ∃ b, ‖∑ j, v a j‖ ≤ (Fintype.card B : ℝ) * ‖v a b‖ :=
    fun a => exists_large_complex_bin (v a)
  choose b hb using hex
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
    (fun j => (E.filter (fun a => b a = j)).card) Finset.univ_nonempty
  refine ⟨j, E.filter (fun a => b a = j), Finset.filter_subset _ _, ?_, ?_⟩
  · calc
      E.card = ∑ j : B, (E.filter (fun a => b a = j)).card := by
        simpa using (Finset.card_eq_sum_card_fiberwise (s := E) (t := Finset.univ) (fun a _ => Finset.mem_univ (b a)))
      _ ≤ ∑ _j : B, (E.filter (fun a => b a = j)).card :=
        Finset.sum_le_sum (fun k hk => hj k hk)
      _ = _ := by simp
  · intro a ha
    obtain ⟨haE, haj⟩ := Finset.mem_filter.mp ha
    exact (hE a haE).trans (by simpa [haj] using hb a)


theorem binnedWordAverage_norm_le_one {A B : Type*} [Fintype A] {n : ℕ}
    (μ : Fin n → A → ℝ) (F : Fin n → A → ℂ) (bin : (Fin n → A) → B) (b : B)
    (hμ : ∀ i a, 0 ≤ μ i a) (hmass : ∀ i, ∑ a, μ i a = 1)
    (hF : ∀ i a, ‖F i a‖ ≤ 1) : ‖binnedWordAverage μ F bin b‖ ≤ 1 := by
  unfold binnedWordAverage
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ x, productPrior μ x := by
      apply Finset.sum_le_sum
      intro x _
      have hx := productPrior_nonneg μ hμ x
      split_ifs
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
        apply mul_le_of_le_one_right hx
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => hF i (x i))
      · simpa using hx
    _ = 1 := productPrior_mass μ hmass

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/BinnedWordNorm.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem binnedWordAverage_total_norm_lower {A B : Type*} [Fintype A] [Fintype B] {n : ℕ}
    (μ : Fin n → A → ℝ) (F : Fin n → A → ℂ) (bin : (Fin n → A) → B)
    (δ : ℝ) (hδ : 0 ≤ δ) (hmean : ∀ i, δ ≤ ‖∑ a, (μ i a : ℂ) * F i a‖) :
    δ ^ n ≤ ‖∑ b, binnedWordAverage μ F bin b‖ := by
  rw [binnedWordAverage_sum, norm_prod]
  calc
    δ ^ n = ∏ _i : Fin n, δ := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hδ) (fun i _ => hmean i)

theorem common_large_word_bin_of_norm {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    {n : ℕ} (E : Finset ℕ) (μ : Fin n → A → ℝ) (F : ℕ → Fin n → A → ℂ)
    (bin : (Fin n → A) → B) (δ : ℝ) (hδ : 0 ≤ δ)
    (hmean : ∀ a ∈ E, ∀ i, δ ≤ ‖∑ p, (μ i p : ℂ) * F a i p‖) :
    ∃ b, ∃ S : Finset ℕ, S ⊆ E ∧ E.card ≤ Fintype.card B * S.card ∧
      ∀ a ∈ S, δ ^ n ≤ (Fintype.card B : ℝ) * ‖binnedWordAverage μ (F a) bin b‖ := by
  exact common_large_bin E (fun a => binnedWordAverage μ (F a) bin) (δ ^ n)
    (fun a ha => binnedWordAverage_total_norm_lower μ (F a) bin δ hδ (hmean a ha))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/OppositeBiasTransfer.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def residueTestMean {ι : Type*} (S : Finset ι) (f : ι → ℝ) : ℝ :=
  (∑ x ∈ S, f x) / S.card

theorem complementary_test_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (f : ι → ℝ) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hsum : ∑ x, f x = 0) :
    residueTestMean Sᶜ f = -((S.card : ℝ) / Sᶜ.card) * residueTestMean S f := by
  have hsum' := Finset.sum_add_sum_compl S f
  rw [hsum] at hsum'
  have hs0 : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  have hsc0 : (Sᶜ.card : ℝ) ≠ 0 := by exact_mod_cast hSc.card_ne_zero
  unfold residueTestMean
  field_simp
  nlinarith only [hsum']

theorem paired_test_means (S T : Finset ℕ) (f : ℕ → ℝ)
    (hS : S.Nonempty) (hT : T.Nonempty)
    (hsum : (∑ r ∈ S, f r) + (∑ r ∈ T, f r) = 0) :
    residueTestMean T f = -((S.card : ℝ) / T.card) * residueTestMean S f := by
  have hs0 : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  have ht0 : (T.card : ℝ) ≠ 0 := by exact_mod_cast hT.card_ne_zero
  unfold residueTestMean
  field_simp
  nlinarith only [hsum]

theorem complementary_support_ratio {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (hSc : Sᶜ.Nonempty)
    (hthird : (Fintype.card ι : ℝ) / 3 ≤ S.card) :
    (1 / 2 : ℝ) ≤ (S.card : ℝ) / Sᶜ.card := by
  have hc : (0 : ℝ) < Sᶜ.card := by exact_mod_cast hSc.card_pos
  have hsplit : (S.card : ℝ) + Sᶜ.card = Fintype.card ι := by
    exact_mod_cast Finset.card_add_card_compl S
  apply (le_div_iff₀ hc).mpr
  linarith


theorem exists_opposite_bias_orientation (u v x y r δ : ℝ)
    (hδ : 0 < δ) (hr : 1 / 2 ≤ r) (hu : δ ≤ |u|) (hv : v = -r * u)
    (hx : |x - u| ≤ δ / 8) (hy : |y - v| ≤ δ / 8) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ δ / 4 ≤ ε * x ∧ δ / 4 ≤ -ε * y := by
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  by_cases hu0 : 0 ≤ u
  · have hud : δ ≤ u := by simpa only [abs_of_nonneg hu0] using hu
    have hru : δ / 2 ≤ r * u := by
      have hh := mul_le_mul_of_nonneg_right hr hu0
      linarith
    refine ⟨1, Or.inl rfl, ?_, ?_⟩
    · nlinarith
    · rw [hv] at hy'
      nlinarith
  · have hud : u ≤ -δ := by
      rw [abs_of_neg (lt_of_not_ge hu0)] at hu
      linarith
    have hru : r * u ≤ -δ / 2 := by
      have hh := mul_le_mul_of_nonpos_right hr (le_of_lt (lt_of_not_ge hu0))
      linarith
    refine ⟨-1, Or.inr rfl, ?_, ?_⟩
    · nlinarith
    · rw [hv] at hy'
      nlinarith

theorem complementary_empirical_bias {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (f : ι → ℝ) (x y δ : ℝ) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hsum : ∑ r, f r = 0) (hthird : (Fintype.card ι : ℝ) / 3 ≤ S.card)
    (hδ : 0 < δ) (hbias : δ ≤ |residueTestMean S f|)
    (hx : |x - residueTestMean S f| ≤ δ / 8)
    (hy : |y - residueTestMean Sᶜ f| ≤ δ / 8) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ δ / 4 ≤ ε * x ∧ δ / 4 ≤ -ε * y := by
  exact exists_opposite_bias_orientation _ _ _ _ _ _ hδ
    (complementary_support_ratio S hSc hthird) hbias (complementary_test_mean S f hS hSc hsum) hx hy

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WeightedPrimeSelection.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem weighted_square_exception_bound (P : Finset ℕ) (w e : ℕ → ℝ) (δ : ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) (hδ : 0 ≤ δ) :
    δ ^ 2 * (∑ p ∈ P.filter (fun p => δ < |e p|), w p) ≤ ∑ p ∈ P, w p * e p ^ 2 := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ p ∈ P.filter (fun p => δ < |e p|), w p * e p ^ 2 := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpP, he⟩ := Finset.mem_filter.mp hp
      have hs : δ ^ 2 ≤ e p ^ 2 := by nlinarith [sq_abs (e p)]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hs (hw p hpP)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun p hp _ => mul_nonneg (hw p hp) (sq_nonneg _))

theorem weighted_good_mass (P : Finset ℕ) (w : ℕ → ℝ) (good : ℕ → Prop)
    [DecidablePred good] (M E : ℝ)
    (htotal : M ≤ ∑ p ∈ P, w p)
    (hbad : (∑ p ∈ P.filter (fun p => ¬good p), w p) ≤ E) :
    M - E ≤ ∑ p ∈ P.filter good, w p := by
  have hsum := Finset.sum_filter_add_sum_filter_not P good w
  linarith

theorem weighted_bias_superlevel (P : Finset ℕ) (w b : ℕ → ℝ) (δ : ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) (hδ : 0 ≤ δ) (hb : ∀ p ∈ P, b p ≤ 1)
    (hbias : δ * (∑ p ∈ P, w p) ≤ ∑ p ∈ P, w p * b p) :
    (δ / 2) * (∑ p ∈ P, w p) ≤ ∑ p ∈ P.filter (fun p => δ / 2 ≤ b p), w p := by
  have hpoint (p : ℕ) (hp : p ∈ P) :
      w p * b p ≤ (δ / 2) * w p + if δ / 2 ≤ b p then w p else 0 := by
    split_ifs with h
    · have hh := mul_le_mul_of_nonneg_left (hb p hp) (hw p hp)
      nlinarith [mul_nonneg hδ (hw p hp)]
    · have hh := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge h)) (hw p hp)
      nlinarith
  have hsum := Finset.sum_le_sum hpoint
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter] at hsum
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/DistinctTupleProducts.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

def tupleImage {A : Type*} [DecidableEq A] {k : ℕ} (e : Fin k ↪ A) : Finset A :=
  Finset.univ.image e

noncomputable def tupleImageFiberEquiv {A : Type*} [Fintype A] [DecidableEq A]
    (k : ℕ) (Q : Finset A) :
    {e : Fin k ↪ A // tupleImage e = Q} ≃ (Fin k ≃ Q) where
  toFun z := Equiv.ofBijective (fun i => ⟨z.1 i, by
    exact Eq.mp (congrArg (fun S : Finset A => z.1 i ∈ S) z.2)
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩)
    ⟨fun i j h => z.1.injective (congrArg Subtype.val h), by
      intro a
      have ha : a.val ∈ tupleImage z.1 := by rw [z.2]; exact a.property
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha
      exact ⟨i, Subtype.ext hi⟩⟩
  invFun e := ⟨e.toEmbedding.trans (Function.Embedding.subtype _), by
    ext a
    constructor
    · intro ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact (e i).property
    · intro ha
      obtain ⟨i, hi⟩ := e.surjective ⟨a, ha⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩⟩
  left_inv z := by apply Subtype.ext; ext i; rfl
  right_inv e := by ext i; rfl

theorem card_tupleImage_fiber {A : Type*} [Fintype A] [DecidableEq A]
    (k : ℕ) (Q : Finset A) (hQ : Q.card = k) :
    Fintype.card {e : Fin k ↪ A // tupleImage e = Q} = k.factorial := by
  rw [Fintype.card_congr (tupleImageFiberEquiv k Q)]
  let E : Fin k ≃ Q := Fintype.equivOfCardEq (by simpa using hQ.symm)
  simpa using Fintype.card_equiv E

theorem distinct_tuple_sum {A R : Type*} [Fintype A] [DecidableEq A]
    [CommSemiring R] (k : ℕ) (y : A → R) :
    (∑ e : Fin k ↪ A, ∏ i, y (e i)) =
      (k.factorial : R) * ∑ Q ∈ (Finset.univ : Finset A).powersetCard k, ∏ a ∈ Q, y a := by
  have hmaps (e : Fin k ↪ A) (_ : e ∈ (Finset.univ : Finset (Fin k ↪ A))) :
      tupleImage e ∈ (Finset.univ : Finset A).powersetCard k := by
    apply Finset.mem_powersetCard.mpr
    refine ⟨Finset.subset_univ _, ?_⟩
    have hc : (Finset.univ.image e).card = (Finset.univ : Finset (Fin k)).card :=
      Finset.card_image_iff.mpr e.injective.injOn
    simpa only [tupleImage, Finset.card_univ, Fintype.card_fin] using hc
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro Q hQ
  have hcard := (Finset.mem_powersetCard.mp hQ).2
  have hprod (e : Fin k ↪ A) (he : tupleImage e = Q) :
      (∏ i, y (e i)) = ∏ a ∈ Q, y a := by
    rw [← he, tupleImage, Finset.prod_image e.injective.injOn]
  calc
    _ = ∑ _e ∈ (Finset.univ : Finset (Fin k ↪ A)).filter (fun e => tupleImage e = Q),
        ∏ a ∈ Q, y a := by
      apply Finset.sum_congr rfl
      intro e he
      exact hprod e (Finset.mem_filter.mp he).2
    _ = _ := by
      rw [Finset.sum_const]
      have hf : ((Finset.univ : Finset (Fin k ↪ A)).filter (fun e => tupleImage e = Q)).card =
          k.factorial := by
        simpa only [Fintype.card_subtype] using card_tupleImage_fiber k Q hcard
      rw [hf]
      simp only [nsmul_eq_mul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/HistorySmoothFactor.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def archimedeanLeafFactor (X M s cutoff : ℝ) (ψhat : ℝ → ℂ) : ℂ :=
  (Real.sqrt (X / M) * cutoff : ℝ) * ψhat (-s * X / M)

theorem archimedeanLeafFactor_norm_le (X M s cutoff B A : ℝ) (ψhat : ℝ → ℂ)
    (hcut : |cutoff| ≤ 1) (hψ : ∀ t, ‖ψhat t‖ ≤ B) (_hB : 0 ≤ B)
    (hratio : Real.sqrt (X / M) * B ≤ A) :
    ‖archimedeanLeafFactor X M s cutoff ψhat‖ ≤ A := by
  unfold archimedeanLeafFactor
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ (Real.sqrt (X / M) * 1) * B := mul_le_mul
      (mul_le_mul_of_nonneg_left hcut (Real.sqrt_nonneg _)) (hψ _)
      (norm_nonneg _) (by positivity)
    _ ≤ A := by simpa only [mul_one] using hratio

inductive HistorySmoothData : ℕ → Type
  | leaf (modulus frequency cutoff : ℝ) : HistorySmoothData 0
  | node {n : ℕ} (cutoff : ℝ) (left right : HistorySmoothData n) : HistorySmoothData (n + 1)

noncomputable def HistorySmoothData.value (X : ℝ) (ψhat : ℝ → ℂ) :
    {n : ℕ} → HistorySmoothData n → ℂ
  | _, .leaf M s cutoff => archimedeanLeafFactor X M s cutoff ψhat
  | _, .node cutoff left right =>
    (cutoff : ℂ) * left.value X ψhat * star (right.value X ψhat)

def HistorySmoothData.Bounded (X B A : ℝ) : {n : ℕ} → HistorySmoothData n → Prop
  | _, .leaf M _ cutoff => |cutoff| ≤ 1 ∧ Real.sqrt (X / M) * B ≤ A
  | _, .node cutoff left right => |cutoff| ≤ 1 ∧ left.Bounded X B A ∧ right.Bounded X B A

theorem HistorySmoothData.norm_value_le {n : ℕ} (h : HistorySmoothData n)
    (X B A : ℝ) (ψhat : ℝ → ℂ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hψ : ∀ t, ‖ψhat t‖ ≤ B) (hh : h.Bounded X B A) :
    ‖h.value X ψhat‖ ≤ A ^ (2 ^ n) := by
  induction h with
  | leaf M s cutoff =>
      simpa only [HistorySmoothData.value, pow_zero, pow_one] using
        archimedeanLeafFactor_norm_le X M s cutoff B A ψhat hh.1 hψ hB hh.2
  | @node n cutoff left right ihL ihR =>
      change ‖(cutoff : ℂ) * left.value X ψhat * star (right.value X ψhat)‖ ≤ _
      rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
      calc
        _ ≤ (1 * A ^ (2 ^ n)) * A ^ (2 ^ n) := mul_le_mul
          (mul_le_mul hh.1 (ihL hh.2.1) (norm_nonneg _) (by norm_num))
          (ihR hh.2.2) (norm_nonneg _) (by positivity)
        _ = A ^ (2 ^ (n + 1)) := by rw [one_mul, ← pow_add, pow_succ]; congr 1; omega


theorem smooth_history_pair_norm_le {n : ℕ} (h₁ h₂ : HistorySmoothData n)
    (X B A : ℝ) (ψhat : ℝ → ℂ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hψ : ∀ t, ‖ψhat t‖ ≤ B) (hh₁ : h₁.Bounded X B A) (hh₂ : h₂.Bounded X B A) :
    ‖h₁.value X ψhat * star (h₂.value X ψhat)‖ ≤ A ^ (2 * 2 ^ n) := by
  rw [norm_mul, norm_star]
  calc
    _ ≤ A ^ (2 ^ n) * A ^ (2 ^ n) := mul_le_mul
      (h₁.norm_value_le X B A ψhat hB hA hψ hh₁)
      (h₂.norm_value_le X B A ψhat hB hA hψ hh₂) (norm_nonneg _) (by positivity)
    _ = _ := by rw [← pow_add]; congr 1; omega

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/HistorySmoothBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem sqrt_ratio_le_exp (X M Δ C : ℝ) (hM : 0 < M)
    (hbound : X * Real.exp (Δ - C) ≤ M) :
    Real.sqrt (X / M) ≤ Real.exp ((C - Δ) / 2) := by
  have hexp : Real.exp (C - Δ) * Real.exp (Δ - C) = 1 := by
    rw [← Real.exp_add, show C - Δ + (Δ - C) = 0 by ring, Real.exp_zero]
  have hX : X ≤ Real.exp (C - Δ) * M := by
    calc
      X = Real.exp (C - Δ) * (X * Real.exp (Δ - C)) := by
        calc
          _ = X * (Real.exp (C - Δ) * Real.exp (Δ - C)) := by rw [hexp, mul_one]
          _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
  apply Real.sqrt_le_iff.mpr
  refine ⟨(Real.exp_pos _).le, ?_⟩
  have hsquare : Real.exp ((C - Δ) / 2) ^ 2 = Real.exp (C - Δ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hsquare]
  exact (div_le_iff₀ hM).mpr hX


def HistorySmoothData.ModuliBound (X Δ C : ℝ) : {n : ℕ} → HistorySmoothData n → Prop
  | _, .leaf M _ cutoff => 0 < M ∧ X * Real.exp (Δ - C) ≤ M ∧ |cutoff| ≤ 1
  | _, .node cutoff left right =>
    |cutoff| ≤ 1 ∧ left.ModuliBound X Δ C ∧ right.ModuliBound X Δ C

theorem HistorySmoothData.bounded_of_moduli {n : ℕ} (h : HistorySmoothData n)
    (X Δ C K : ℝ) (hh : h.ModuliBound X Δ C) :
    h.Bounded X (Real.exp K) (Real.exp (K + (C - Δ) / 2)) := by
  induction h with
  | leaf M s cutoff =>
      refine ⟨hh.2.2, ?_⟩
      calc
        _ ≤ Real.exp ((C - Δ) / 2) * Real.exp K := mul_le_mul_of_nonneg_right
          (sqrt_ratio_le_exp X M Δ C hh.1 hh.2.1) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
  | node cutoff left right ihL ihR => exact ⟨hh.1, ihL hh.2.1, ihR hh.2.2⟩

theorem smooth_history_pair_exp_le {n : ℕ} (h₁ h₂ : HistorySmoothData n)
    (X Δ C K : ℝ) (ψhat : ℝ → ℂ)
    (hψ : ∀ t, ‖ψhat t‖ ≤ Real.exp K)
    (hh₁ : h₁.ModuliBound X Δ C) (hh₂ : h₂.ModuliBound X Δ C) :
    ‖h₁.value X ψhat * star (h₂.value X ψhat)‖ ≤
      Real.exp (-(2 ^ n : ℕ) * Δ + (2 ^ n : ℕ) * (C + 2 * K)) := by
  have h := smooth_history_pair_norm_le h₁ h₂ X (Real.exp K)
    (Real.exp (K + (C - Δ) / 2)) ψhat (Real.exp_pos _).le (Real.exp_pos _).le hψ
    (h₁.bounded_of_moduli X Δ C K hh₁) (h₂.bounded_of_moduli X Δ C K hh₂)
  apply h.trans_eq
  rw [← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat]
  congr 1
  ring


theorem full_smooth_factor_exp_le {n : ℕ} (h₁ h₂ : HistorySmoothData n)
    (X Δ C K κ : ℝ) (ψhat : ℝ → ℂ) (A : ℂ)
    (hψ : ∀ t, ‖ψhat t‖ ≤ Real.exp K) (hA : ‖A‖ ≤ Real.exp κ)
    (hh₁ : h₁.ModuliBound X Δ C) (hh₂ : h₂.ModuliBound X Δ C) :
    ‖A * (h₁.value X ψhat * star (h₂.value X ψhat))‖ ≤
      Real.exp (-(2 ^ n : ℕ) * Δ + ((2 ^ n : ℕ) * (C + 2 * K) + κ)) := by
  rw [norm_mul]
  calc
    _ ≤ Real.exp κ * Real.exp (-(2 ^ n : ℕ) * Δ + (2 ^ n : ℕ) * (C + 2 * K)) :=
      mul_le_mul hA (smooth_history_pair_exp_le h₁ h₂ X Δ C K ψhat hψ hh₁ hh₂)
        (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TransferArithmetic.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann


theorem transferred_products_coprime (HL HR : ℕ) (v w s P : ℤ) (hs : s ≠ 0)
    (hrel : v * HR - w * HL = s * P)
    (hsmall : ∀ q, q.Prime → q ∣ HL → q ∣ HR → s.natAbs < q)
    (hunit : ∀ q, q.Prime → q ∣ HL → q ∣ HR → IsCoprime (q : ℤ) P) :
    HL.Coprime HR := by
  apply Nat.coprime_of_dvd
  intro q hq hqL hqR
  have hL : (q : ℤ) ∣ (HL : ℤ) := Int.natCast_dvd_natCast.mpr hqL
  have hR : (q : ℤ) ∣ (HR : ℤ) := Int.natCast_dvd_natCast.mpr hqR
  have hN : (q : ℤ) ∣ v * HR - w * HL :=
    dvd_sub (dvd_mul_of_dvd_right hR v) (dvd_mul_of_dvd_right hL w)
  rw [hrel] at hN
  have hqs : (q : ℤ) ∣ s := (hunit q hq hqL hqR).dvd_of_dvd_mul_right hN
  have hle := Int.natAbs_le_of_dvd_ne_zero hqs hs
  simp only [Int.natAbs_natCast] at hle
  exact (not_le_of_gt (hsmall q hq hqL hqR)) hle

theorem large_prime_factors_coprime_frequency (H : ℕ) (v : ℤ) (hv : v ≠ 0)
    (hlarge : ∀ q, q.Prime → q ∣ H → v.natAbs < q) : H.Coprime v.natAbs := by
  apply Nat.coprime_of_dvd
  intro q hq hqH hqv
  exact (not_le_of_gt (hlarge q hq hqH))
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hv) hqv)


theorem diagonal_products_equal (HL HR : ℕ) (hHL : 0 < HL) (v w : ℤ)
    (hv : v ≠ 0) (hw : w ≠ 0) (hrel : v * HR = w * HL)
    (hL : ∀ q, q.Prime → q ∣ HL → v.natAbs < q)
    (hR : ∀ q, q.Prime → q ∣ HR → w.natAbs < q) : HL = HR ∧ v = w := by
  have hvH := large_prime_factors_coprime_frequency HL v hv hL
  have hwH := large_prime_factors_coprime_frequency HR w hw hR
  have habs := congrArg Int.natAbs hrel
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs
  have hdL : HL ∣ HR := hvH.dvd_of_dvd_mul_left (by
    rw [habs]
    exact dvd_mul_left HL w.natAbs)
  have hdR : HR ∣ HL := hwH.dvd_of_dvd_mul_left (by
    rw [← habs]
    exact dvd_mul_left HR v.natAbs)
  have heq : HL = HR := Nat.dvd_antisymm hdL hdR
  refine ⟨heq, ?_⟩
  rw [← heq] at hrel
  exact mul_right_cancel₀ (by exact_mod_cast (Nat.ne_of_gt hHL) : (HL : ℤ) ≠ 0) hrel


theorem unique_transferred_frequency (N P : ℤ) (hN : N ≠ 0) (hP : P ≠ 0)
    (hdiv : P ∣ N) : ∃! s : ℤ, s ≠ 0 ∧ N = s * P := by
  obtain ⟨s, hs⟩ := hdiv
  refine ⟨s, ⟨?_, by simpa only [mul_comm] using hs⟩, ?_⟩
  · intro hz
    simp only [hz, mul_zero] at hs
    exact hN hs
  · intro t ht
    apply mul_right_cancel₀ hP
    rw [← ht.2, hs, mul_comm]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TransferFrequencyRange.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical


def transferFrequencyRange (V : ℕ) : Finset ℤ := Finset.Icc (-(V : ℤ)) V

theorem mem_transferFrequencyRange (V : ℕ) (s : ℤ) :
    s ∈ transferFrequencyRange V ↔ s.natAbs ≤ V := by
  simp only [transferFrequencyRange, Finset.mem_Icc]
  rw [← abs_le, ← Int.natCast_natAbs]
  exact_mod_cast (Iff.rfl : s.natAbs ≤ V ↔ s.natAbs ≤ V)


theorem transferred_frequency_bound (M L R B H V : ℕ) (s v w : ℤ)
    (hM : 0 < M) (hv : v.natAbs ≤ B) (hw : w.natAbs ≤ B)
    (hL : L ≤ H) (hR : R ≤ H)
    (hscale : 2 * B * H ≤ V * M)
    (hrel : v * R - w * L = s * M) : s.natAbs ≤ V := by
  have he : s.natAbs * M = (v * R - w * L).natAbs := by
    rw [hrel, Int.natAbs_mul, Int.natAbs_natCast]
  have hnum : (v * R - w * L).natAbs ≤ 2 * B * H := by
    calc
      _ ≤ (v * R).natAbs + (w * L).natAbs := Int.natAbs_sub_le _ _
      _ = v.natAbs * R + w.natAbs * L := by
        simp only [Int.natAbs_mul, Int.natAbs_natCast]
      _ ≤ B * H + B * H := Nat.add_le_add (Nat.mul_le_mul hv hR) (Nat.mul_le_mul hw hL)
      _ = 2 * B * H := by ring
  exact Nat.le_of_mul_le_mul_right ((he.trans_le hnum).trans hscale) hM

theorem transferred_frequency_sum (M : ℕ) (hM : 0 < M) (N : ℤ)
    (S : Finset ℤ) (hS : ∀ s : ℤ, s ≠ 0 → N = s * M → s ∈ S) (z : ℂ) :
    (if N ≠ 0 ∧ (M : ℤ) ∣ N then z else 0) =
      ∑ s ∈ S, if s ≠ 0 ∧ N = s * M then z else 0 := by
  have hM0 : (M : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hM
  by_cases h : N ≠ 0 ∧ (M : ℤ) ∣ N
  · obtain ⟨s, hs, huniq⟩ := unique_transferred_frequency N M h.1 hM0 h.2
    rw [ite_eq_left h, Finset.sum_eq_single s]
    · rw [ite_eq_left hs]
    · intro t _ hts
      rw [ite_eq_right]
      intro ht
      exact hts (huniq t ht)
    · exact fun hnot => (hnot (hS s hs.1 hs.2)).elim
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro s _
    rw [ite_eq_right]
    rintro ⟨hs, he⟩
    apply h
    refine ⟨?_, ?_⟩
    · rw [he]
      exact mul_ne_zero hs hM0
    · rw [he]
      exact dvd_mul_left (M : ℤ) s


theorem transferred_frequency_sum_bounded (M L R B H V : ℕ)
    (hM : 0 < M) (v w : ℤ) (hv : v.natAbs ≤ B) (hw : w.natAbs ≤ B)
    (hL : L ≤ H) (hR : R ≤ H) (hscale : 2 * B * H ≤ V * M) (z : ℂ) :
    (if v * R - w * L ≠ 0 ∧ (M : ℤ) ∣ v * R - w * L then z else 0) =
      ∑ s ∈ transferFrequencyRange V,
        if s ≠ 0 ∧ v * R - w * L = s * M then z else 0 := by
  apply transferred_frequency_sum M hM
  intro s _ hs
  exact (mem_transferFrequencyRange V s).mpr
    (transferred_frequency_bound M L R B H V s v w hM hv hw hL hR hscale hs)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TransferFrequencyRigidity.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann


theorem transfer_frequency_determinant_zero (L R P Q B K : ℕ) (s v w v' w' : ℤ)
    (hs : s ≠ 0) (hunit : IsCoprime s (R : ℤ))
    (hrel : v * R - w * L = s * P) (hrel' : v' * R - w' * L = s * Q)
    (hP : P ≤ K) (hQ : Q ≤ K) (hw : w.natAbs ≤ B) (hw' : w'.natAbs ≤ B)
    (hgap : 2 * K * B < R) : v * w' - v' * w = 0 := by
  let d := v * w' - v' * w
  let e := (P : ℤ) * w' - (Q : ℤ) * w
  have heq : (R : ℤ) * d = s * e := by
    dsimp [d, e]
    linear_combination w' * hrel - w * hrel'
  have hdiv : s ∣ d := hunit.dvd_of_dvd_mul_left ⟨e, heq⟩
  have heb : e.natAbs < R := by
    calc
      _ ≤ ((P : ℤ) * w').natAbs + ((Q : ℤ) * w).natAbs := Int.natAbs_sub_le _ _
      _ = P * w'.natAbs + Q * w.natAbs := by
        simp only [Int.natAbs_mul, Int.natAbs_natCast]
      _ ≤ K * B + K * B := Nat.add_le_add (Nat.mul_le_mul hP hw') (Nat.mul_le_mul hQ hw)
      _ = 2 * K * B := by ring
      _ < R := hgap
  by_contra hd
  have hd' : d ≠ 0 := hd
  have hle : s.natAbs ≤ d.natAbs := Int.natAbs_le_of_dvd_ne_zero hdiv hd'
  have ha := congrArg Int.natAbs heq
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at ha
  have hlt := Nat.mul_lt_mul_of_pos_left heb (Int.natAbs_pos.mpr hs)
  have hle' := Nat.mul_le_mul_left R hle
  nlinarith


theorem transfer_substitution_unique (L R P Q B K : ℕ) (s v w v' w' : ℤ)
    (hs : s ≠ 0) (hunit : IsCoprime s (R : ℤ))
    (hrel : v * R - w * L = s * P) (hrel' : v' * R - w' * L = s * Q)
    (hPpos : 0 < P) (hP : P ≤ K) (hQ : Q ≤ K)
    (hw : w.natAbs ≤ B) (hw' : w'.natAbs ≤ B)
    (hgap : 2 * K * B < R)
    (hPw : P.Coprime w.natAbs) (hQw : Q.Coprime w'.natAbs) :
    v = v' ∧ w = w' ∧ P = Q := by
  have hd := transfer_frequency_determinant_zero L R P Q B K s v w v' w'
    hs hunit hrel hrel' hP hQ hw hw' hgap
  have hcross : (P : ℤ) * w' = (Q : ℤ) * w := by
    have he : s * ((P : ℤ) * w' - (Q : ℤ) * w) = 0 := by
      calc
        _ = (R : ℤ) * (v * w' - v' * w) := by
          linear_combination -(w' * hrel - w * hrel')
        _ = 0 := by rw [hd, mul_zero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hs)
  have hcrossNat := congrArg Int.natAbs hcross
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at hcrossNat
  have hdPQ : P ∣ Q := hPw.dvd_of_dvd_mul_left (by
    rw [mul_comm w.natAbs Q, ← hcrossNat]
    exact dvd_mul_right P w'.natAbs)
  have hdQP : Q ∣ P := hQw.dvd_of_dvd_mul_left (by
    rw [mul_comm w'.natAbs P, hcrossNat]
    exact dvd_mul_right Q w.natAbs)
  have hPQ : P = Q := Nat.dvd_antisymm hdPQ hdQP
  have hwEq : w = w' := by
    rw [← hPQ] at hcross
    exact (mul_left_cancel₀ (by exact_mod_cast Nat.ne_of_gt hPpos) hcross).symm
  have hRpos : 0 < R := lt_of_le_of_lt (Nat.zero_le _) hgap
  have hvEq : v = v' := by
    have he : v * (R : ℤ) = v' * (R : ℤ) := by
      rw [← hwEq, ← hPQ] at hrel'
      linear_combination hrel - hrel'
    exact mul_right_cancel₀ (by exact_mod_cast Nat.ne_of_gt hRpos) he
  exact ⟨hvEq, hwEq, hPQ⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TransferHistoryUniqueness.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann


structure TransferHistorySystem (State : Type*) where
  leftProduct : State → ℕ
  rightProduct : State → ℕ
  childBound : State → ℕ
  pivotBound : State → ℕ
  leftState : State → ℕ → State
  rightState : State → ℕ → State


structure ValidTransferNode {State : Type*} (sys : TransferHistorySystem State)
    (σ : State) (s v w : ℤ) (P : ℕ) : Prop where
  root_ne_zero : s ≠ 0
  root_unit : IsCoprime s (sys.rightProduct σ : ℤ)
  relation : v * sys.rightProduct σ - w * sys.leftProduct σ = s * P
  pivot_pos : 0 < P
  pivot_bound : P ≤ sys.pivotBound σ
  left_bound : v.natAbs ≤ sys.childBound σ
  right_bound : w.natAbs ≤ sys.childBound σ
  range_gap : 2 * sys.pivotBound σ * sys.childBound σ < sys.rightProduct σ
  pivot_unit : P.Coprime w.natAbs

def ValidTransferHistory {State : Type*} (sys : TransferHistorySystem State) :
    (n : ℕ) → State → FrequencyTree ℤ n → Prop
  | 0, _, _ => True
  | n + 1, σ, x => ∃ P : ℕ,
      ValidTransferNode sys σ x.1 (frequencyRoot n x.2.1) (frequencyRoot n x.2.2) P ∧
      ValidTransferHistory sys n (sys.leftState σ P) x.2.1 ∧
      ValidTransferHistory sys n (sys.rightState σ P) x.2.2


theorem validTransferHistory_unique {State : Type*} (sys : TransferHistorySystem State)
    (n : ℕ) (σ : State) (x y : FrequencyTree ℤ n)
    (hx : ValidTransferHistory sys n σ x) (hy : ValidTransferHistory sys n σ y)
    (hroot : frequencyRoot n x = frequencyRoot n y) : x = y := by
  induction n generalizing σ with
  | zero => exact hroot
  | succ n ih =>
    obtain ⟨P, hP, hxL, hxR⟩ := hx
    obtain ⟨Q, hQ, hyL, hyR⟩ := hy
    have hr : x.1 = y.1 := hroot
    have hrelQ : frequencyRoot n y.2.1 * sys.rightProduct σ -
        frequencyRoot n y.2.2 * sys.leftProduct σ = x.1 * Q := by
      rw [hr]
      exact hQ.relation
    obtain ⟨hv, hw, hPQ⟩ := transfer_substitution_unique
      (sys.leftProduct σ) (sys.rightProduct σ) P Q (sys.childBound σ) (sys.pivotBound σ)
      x.1 (frequencyRoot n x.2.1) (frequencyRoot n x.2.2)
      (frequencyRoot n y.2.1) (frequencyRoot n y.2.2)
      hP.root_ne_zero hP.root_unit hP.relation hrelQ hP.pivot_pos hP.pivot_bound hQ.pivot_bound
      hP.right_bound hQ.right_bound hP.range_gap hP.pivot_unit hQ.pivot_unit
    subst Q
    have heL := ih (sys.leftState σ P) x.2.1 y.2.1 hxL hyL hv
    have heR := ih (sys.rightState σ P) x.2.2 y.2.2 hxR hyR hw
    exact Prod.ext hr (Prod.ext heL heR)

theorem validTransferHistory_root_injective {State : Type*}
    (sys : TransferHistorySystem State) (n : ℕ) (σ : State) :
    Set.InjOn (frequencyRoot n) {x | ValidTransferHistory sys n σ x} := by
  intro x hx y hy hroot
  exact validTransferHistory_unique sys n σ x y hx hy hroot

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TransferHistorySquare.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def historiesAtRoot {State : Type*} (sys : TransferHistorySystem State)
    (n : ℕ) (σ : State) (T : Finset (FrequencyTree ℤ n)) (s : ℤ) :
    Finset (FrequencyTree ℤ n) :=
  T.filter fun x => ValidTransferHistory sys n σ x ∧ frequencyRoot n x = s

theorem historiesAtRoot_card_le_one {State : Type*} (sys : TransferHistorySystem State)
    (n : ℕ) (σ : State) (T : Finset (FrequencyTree ℤ n)) (s : ℤ) :
    (historiesAtRoot sys n σ T s).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have hx' := (Finset.mem_filter.mp hx).2
  have hy' := (Finset.mem_filter.mp hy).2
  exact validTransferHistory_unique sys n σ x y hx'.1 hy'.1 (hx'.2.trans hy'.2.symm)


theorem history_root_square_eq {State : Type*} (sys : TransferHistorySystem State)
    (n : ℕ) (σ : State) (T : Finset (FrequencyTree ℤ n)) (s : ℤ)
    (c : FrequencyTree ℤ n → ℂ) :
    ‖∑ x ∈ historiesAtRoot sys n σ T s, c x‖ ^ 2 =
      ∑ x ∈ historiesAtRoot sys n σ T s, ‖c x‖ ^ 2 := by
  let F := historiesAtRoot sys n σ T s
  change ‖∑ x ∈ F, c x‖ ^ 2 = ∑ x ∈ F, ‖c x‖ ^ 2
  have hcard : F.card ≤ 1 := historiesAtRoot_card_le_one sys n σ T s
  obtain hF | ⟨x, hx⟩ := F.eq_empty_or_nonempty
  · rw [hF]
    simp
  · have hFx : F = {x} := by
      ext y
      constructor
      · intro hy
        exact Finset.mem_singleton.mpr (Finset.card_le_one.mp hcard y hy x hx)
      · intro hy
        simpa only [Finset.mem_singleton.mp hy] using hx
    rw [hFx]
    simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TransferHistoryEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical


theorem transfer_history_energy_eq {State : Type*} (sys : TransferHistorySystem State)
    (n : ℕ) (σ : State) (T : Finset (FrequencyTree ℤ n)) (S : Finset ℤ)
    (hS : ∀ x ∈ T, ValidTransferHistory sys n σ x → frequencyRoot n x ∈ S)
    (c : FrequencyTree ℤ n → ℂ) :
    (∑ s ∈ S, ‖∑ x ∈ historiesAtRoot sys n σ T s, c x‖ ^ 2) =
      ∑ x ∈ T, if ValidTransferHistory sys n σ x then ‖c x‖ ^ 2 else 0 := by
  simp_rw [history_root_square_eq]
  simp only [historiesAtRoot, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hv : ValidTransferHistory sys n σ x
  · simp only [hv, true_and, ite_true]
    rw [Finset.sum_ite_eq S (frequencyRoot n x)]
    simp only [hS x hx hv, ite_true]
  · simp only [hv, false_and, ite_false, Finset.sum_const_zero]


theorem transfer_history_phase_energy_le {State : Type*} (sys : TransferHistorySystem State)
    (n : ℕ) (σ : State) (T : Finset (FrequencyTree ℤ n)) (S : Finset ℤ)
    (hS : ∀ x ∈ T, ValidTransferHistory sys n σ x → frequencyRoot n x ∈ S)
    (W Θ : FrequencyTree ℤ n → ℂ)
    (hΘ : ∀ x ∈ T, ValidTransferHistory sys n σ x → ‖Θ x‖ ≤ 1) :
    (∑ s ∈ S, ‖∑ x ∈ historiesAtRoot sys n σ T s, W x * Θ x‖ ^ 2) ≤
      ∑ x ∈ T, if ValidTransferHistory sys n σ x then ‖W x‖ ^ 2 else 0 := by
  rw [transfer_history_energy_eq sys n σ T S hS]
  apply Finset.sum_le_sum
  intro x hx
  by_cases hv : ValidTransferHistory sys n σ x
  · simp only [hv, ite_true, norm_mul]
    apply pow_le_pow_left₀ (by positivity)
    calc
      ‖W x‖ * ‖Θ x‖ ≤ ‖W x‖ * 1 := mul_le_mul_of_nonneg_left (hΘ x hx hv) (norm_nonneg _)
      _ = ‖W x‖ := mul_one _
  · simp only [hv, ite_false, le_refl]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/DiagonalTransfer.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def groupedCoefficient {A K : Type*} [Fintype A]
    (key : A → K) (z : A → ℂ) (k : K) : ℂ :=
  ∑ a, if key a = k then z a else 0


theorem diagonal_grouped_identity {A K : Type*} [Fintype A] [Fintype K]
    (key : A → K) (z : A → ℂ) (w : K → ℂ) :
    (∑ a : A, ∑ b : A, if key a = key b then w (key a) * z a * star (z b) else 0) =
      ∑ k : K, w k * groupedCoefficient key z k * star (groupedCoefficient key z k) := by
  rw [Finset.sum_comm]
  symm
  unfold groupedCoefficient
  simp only [star_sum, Finset.sum_mul, Finset.mul_sum, apply_ite, star_zero,
    ite_mul, mul_zero, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : key b = key a <;> simp [h]

theorem diagonal_real_eq_sum_sq {A K : Type*} [Fintype A] [Fintype K]
    (key : A → K) (z : A → ℂ) (w : K → ℝ) :
    (∑ a : A, ∑ b : A,
      if key a = key b then (w (key a) : ℂ) * z a * star (z b) else 0).re =
      ∑ k : K, w k * ‖groupedCoefficient key z k‖ ^ 2 := by
  rw [diagonal_grouped_identity key z (fun k => (w k : ℂ))]
  simp only [mul_assoc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.re_sum, Complex.ofReal_re]

theorem diagonal_real_nonneg {A K : Type*} [Fintype A] [Fintype K]
    (key : A → K) (z : A → ℂ) (w : K → ℝ) (hw : ∀ k, 0 ≤ w k) :
    0 ≤ (∑ a : A, ∑ b : A,
      if key a = key b then (w (key a) : ℂ) * z a * star (z b) else 0).re := by
  rw [diagonal_real_eq_sum_sq]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (sq_nonneg _)

end Ostmann

end OAI

end
