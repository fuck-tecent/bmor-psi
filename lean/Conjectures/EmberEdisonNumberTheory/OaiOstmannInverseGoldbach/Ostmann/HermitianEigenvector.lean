import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Round
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RealQuadraticPhase
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseCoverageContradiction
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Dist
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.ZMod.Basic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannFiniteSummands.Ostmann.Basic
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Matrix.Spectrum

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/Collision.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators


theorem inverse_card_le_collision {α : Type*} (s : Finset α) (μ : α → ℝ)
    (hs : s.Nonempty) (hmass : ∑ x ∈ s, μ x = 1) :
    1 / (s.card : ℝ) ≤ ∑ x ∈ s, μ x ^ 2 := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  apply (div_le_iff₀ hc).mpr
  have h := sq_sum_le_card_mul_sum_sq (s := s) (f := μ)
  rw [hmass, one_pow] at h
  simpa only [mul_comm] using h

theorem collision_sub_uniform {α : Type*} (s : Finset α) (μ : α → ℝ)
    (hs : s.Nonempty) (hmass : ∑ x ∈ s, μ x = 1) :
    ∑ x ∈ s, (μ x - 1 / (s.card : ℝ)) ^ 2 =
      (∑ x ∈ s, μ x ^ 2) - 1 / (s.card : ℝ) := by
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  calc
    ∑ x ∈ s, (μ x - 1 / (s.card : ℝ)) ^ 2 =
        ∑ x ∈ s, (μ x ^ 2 - (2 / (s.card : ℝ)) * μ x +
          (1 / (s.card : ℝ)) ^ 2) := by
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = (∑ x ∈ s, μ x ^ 2) -
          2 * (∑ x ∈ s, μ x) / (s.card : ℝ) +
          (s.card : ℝ) * (1 / (s.card : ℝ)) ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    _ = _ := by rw [hmass]; field_simp; ring


theorem four_div_le_inverse_add_inverse {a b p : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b ≤ p) :
    4 / p ≤ 1 / a + 1 / b := by
  have hp : 0 < p := lt_of_lt_of_le (add_pos ha hb) hab
  have habpos : 0 < a * b := mul_pos ha hb
  have hnum : 4 * (a * b) ≤ p * (a + b) := by
    nlinarith [sq_nonneg (a - b), mul_nonneg (le_of_lt (add_pos ha hb)) (sub_nonneg.mpr hab)]
  apply (div_le_iff₀ hp).mpr
  have hratio : 4 ≤ (p * (a + b)) / (a * b) := (le_div_iff₀ habpos).mpr hnum
  calc
    4 ≤ p * (a + b) / (a * b) := hratio
    _ = (1 / a + 1 / b) * p := by field_simp; ring


theorem collision_lower_bound_disjoint {α : Type*} [Fintype α]
    (s t : Finset α) (μ ν : α → ℝ)
    (hs : s.Nonempty) (ht : t.Nonempty) (hst : Disjoint s t)
    (hμ : ∑ x ∈ s, μ x = 1) (hν : ∑ x ∈ t, ν x = 1) :
    4 / (Fintype.card α : ℝ) ≤
      (∑ x ∈ s, μ x ^ 2) + ∑ x ∈ t, ν x ^ 2 := by
  classical
  have hcard : s.card + t.card ≤ Fintype.card α := by
    rw [← Finset.card_union_of_disjoint hst]
    exact Finset.card_le_univ _
  have hspos : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have htpos : (0 : ℝ) < t.card := by exact_mod_cast ht.card_pos
  have hcard' : (s.card : ℝ) + t.card ≤ Fintype.card α := by exact_mod_cast hcard
  exact (four_div_le_inverse_add_inverse hspos htpos hcard').trans
    (add_le_add (inverse_card_le_collision s μ hs hμ) (inverse_card_le_collision t ν ht hν))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/TestFunctions.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem complex_weighted_sum_sq {α : Type*} (s : Finset α)
    (w : α → ℝ) (f : α → ℂ) :
    ‖∑ r ∈ s, (w r : ℂ) * f r‖ ^ 2 ≤
      (∑ r ∈ s, w r ^ 2) * ∑ r ∈ s, ‖f r‖ ^ 2 := by
  have hnorm : ‖∑ r ∈ s, (w r : ℂ) * f r‖ ≤ ∑ r ∈ s, |w r| * ‖f r‖ := by
    calc
      _ ≤ ∑ r ∈ s, ‖(w r : ℂ) * f r‖ := norm_sum_le _ _
      _ = _ := by simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hnonneg : 0 ≤ ∑ r ∈ s, |w r| * ‖f r‖ :=
    Finset.sum_nonneg (fun r _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq s (fun r => |w r|) (fun r => ‖f r‖)
  simp only [sq_abs] at hCS
  nlinarith [norm_nonneg (∑ r ∈ s, (w r : ℂ) * f r)]


theorem centered_test_bound {α : Type*} (s : Finset α) (μ : α → ℝ)
    (f : α → ℂ) (p : ℝ) (hf : (∑ r ∈ s, ‖f r‖ ^ 2) ≤ p) :
    ‖∑ r ∈ s, ((μ r - 1 / (s.card : ℝ) : ℝ) : ℂ) * f r‖ ^ 2 ≤
      p * ∑ r ∈ s, (μ r - 1 / (s.card : ℝ)) ^ 2 := by
  calc
    _ ≤ (∑ r ∈ s, (μ r - 1 / (s.card : ℝ)) ^ 2) * ∑ r ∈ s, ‖f r‖ ^ 2 :=
      complex_weighted_sum_sq s (fun r => μ r - 1 / (s.card : ℝ)) f
    _ ≤ (∑ r ∈ s, (μ r - 1 / (s.card : ℝ)) ^ 2) * p :=
      mul_le_mul_of_nonneg_left hf (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    _ = _ := mul_comm _ _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/TransferCauchy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem complex_pairing_sq_le {A : Type*} [Fintype A] (F G : A → ℂ) :
    ‖∑ a, F a * G a‖ ^ 2 ≤ (∑ a, ‖F a‖ ^ 2) * ∑ a, ‖G a‖ ^ 2 := by
  have hnorm : ‖∑ a, F a * G a‖ ≤ ∑ a, ‖F a‖ * ‖G a‖ := by
    simpa only [norm_mul] using norm_sum_le (Finset.univ : Finset A) (fun a => F a * G a)
  have hnonneg : 0 ≤ ∑ a, ‖F a‖ * ‖G a‖ :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset A)
    (fun a => ‖F a‖) (fun a => ‖G a‖)
  nlinarith [norm_nonneg (∑ a, F a * G a)]

theorem probability_weighted_norm_sq_le {A : Type*} [Fintype A]
    (μ : A → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hmass : ∑ a, μ a = 1) (F : A → ℂ) :
    ‖∑ a, (μ a : ℂ) * F a‖ ^ 2 ≤ ∑ a, μ a * ‖F a‖ ^ 2 := by
  have hnorm : ‖∑ a, (μ a : ℂ) * F a‖ ≤ ∑ a, μ a * ‖F a‖ := by
    calc
      _ ≤ ∑ a, ‖(μ a : ℂ) * F a‖ := norm_sum_le _ _
      _ = _ := by simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ _)]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset A)
    (fun a => Real.sqrt (μ a)) (fun a => Real.sqrt (μ a) * ‖F a‖)
  have hsq (a : A) : Real.sqrt (μ a) ^ 2 = μ a := Real.sq_sqrt (hμ a)
  simp only [mul_pow, hsq] at hCS
  have hprod (a : A) : Real.sqrt (μ a) * (Real.sqrt (μ a) * ‖F a‖) = μ a * ‖F a‖ := by
    rw [← mul_assoc, ← pow_two, hsq]
  simp only [hprod, hmass, one_mul] at hCS
  have hnonneg : 0 ≤ ∑ a, μ a * ‖F a‖ :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hμ a) (norm_nonneg _)
  nlinarith [norm_nonneg (∑ a, (μ a : ℂ) * F a)]


theorem finite_transfer_row_bound {A : Type*} [Fintype A] {T : A → Type*}
    [∀ a, Fintype (T a)] (μ : A → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hmass : ∑ a, μ a = 1)
    (row coefficient : ∀ a, T a → ℂ) (M : A → ℝ)
    (hrow : ∀ a, (∑ t, ‖row a t‖ ^ 2) ≤ M a) :
    ‖∑ a, (μ a : ℂ) * ∑ t, row a t * coefficient a t‖ ^ 2 ≤
      ∑ a, μ a * (M a * ∑ t, ‖coefficient a t‖ ^ 2) := by
  apply (probability_weighted_norm_sq_le μ hμ hmass _).trans
  apply Finset.sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (hμ a)
  exact (complex_pairing_sq_le (row a) (coefficient a)).trans
    (mul_le_mul_of_nonneg_right (hrow a) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/SubprobabilityTransfer.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem subprobability_weighted_norm_sq_le {A : Type*} [Fintype A]
    (μ : A → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hmass : ∑ a, μ a ≤ 1) (F : A → ℂ) :
    ‖∑ a, (μ a : ℂ) * F a‖ ^ 2 ≤ ∑ a, μ a * ‖F a‖ ^ 2 := by
  have hnorm : ‖∑ a, (μ a : ℂ) * F a‖ ≤ ∑ a, μ a * ‖F a‖ := by
    calc
      _ ≤ ∑ a, ‖(μ a : ℂ) * F a‖ := norm_sum_le _ _
      _ = _ := by simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ _)]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset A)
    (fun a => Real.sqrt (μ a)) (fun a => Real.sqrt (μ a) * ‖F a‖)
  have hsq (a : A) : Real.sqrt (μ a) ^ 2 = μ a := Real.sq_sqrt (hμ a)
  have hprod (a : A) : Real.sqrt (μ a) * (Real.sqrt (μ a) * ‖F a‖) = μ a * ‖F a‖ := by
    rw [← mul_assoc, ← pow_two, hsq]
  simp only [mul_pow, hsq, hprod] at hCS
  have hpos : 0 ≤ ∑ a, μ a * ‖F a‖ ^ 2 :=
    Finset.sum_nonneg (fun a _ => mul_nonneg (hμ a) (sq_nonneg _))
  have hbound := hCS.trans (mul_le_of_le_one_left hpos hmass)
  have hn : 0 ≤ ∑ a, μ a * ‖F a‖ :=
    Finset.sum_nonneg (fun a _ => mul_nonneg (hμ a) (norm_nonneg _))
  nlinarith [norm_nonneg (∑ a, (μ a : ℂ) * F a)]

theorem subprobability_transfer_row_bound {A : Type*} [Fintype A] {T : A → Type*}
    [∀ a, Fintype (T a)] (μ : A → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hmass : ∑ a, μ a ≤ 1)
    (row coefficient : ∀ a, T a → ℂ) (M : A → ℝ)
    (hrow : ∀ a, (∑ t, ‖row a t‖ ^ 2) ≤ M a) :
    ‖∑ a, (μ a : ℂ) * ∑ t, row a t * coefficient a t‖ ^ 2 ≤
      ∑ a, μ a * (M a * ∑ t, ‖coefficient a t‖ ^ 2) := by
  apply (subprobability_weighted_norm_sq_le μ hμ hmass _).trans
  apply Finset.sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (hμ a)
  exact (complex_pairing_sq_le (row a) (coefficient a)).trans
    (mul_le_mul_of_nonneg_right (hrow a) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/PhaseDistance.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

@[simp] theorem realAdditivePhase_intCast (k : ℤ) : realAdditivePhase k = 1 := by
  unfold realAdditivePhase
  convert Complex.exp_int_mul_two_pi_mul_I k using 1
  congr 1
  push_cast
  ring

theorem realAdditivePhase_sub_int (x : ℝ) (k : ℤ) :
    realAdditivePhase (x - k) = realAdditivePhase x := by
  rw [realAdditivePhase_sub, realAdditivePhase_intCast]
  simp

theorem norm_realAdditivePhase_sub_one (x : ℝ) :
    ‖realAdditivePhase x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  unfold realAdditivePhase
  rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (2 * Real.pi * x) / 2 = Real.pi * x by ring]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem round_distance_le_phase_norm (x : ℝ) :
    4 * |x - (round x : ℤ)| ≤ ‖realAdditivePhase x - 1‖ := by
  rw [← realAdditivePhase_sub_int x (round x), norm_realAdditivePhase_sub_one]
  have hx := abs_sub_round x
  have hpi := Real.pi_pos
  have harg : |Real.pi * (x - (round x : ℤ))| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hpi]
    nlinarith
  have hsin := Real.mul_abs_le_abs_sin harg
  rw [abs_mul, abs_of_pos hpi] at hsin
  have heq : 2 / Real.pi * (Real.pi * |x - (round x : ℤ)|) =
      2 * |x - (round x : ℤ)| := by field_simp
  rw [heq] at hsin
  linarith

theorem linear_phase_sum_bound (x : ℝ) (N : ℕ)
    (hx : 0 < |x - (round x : ℤ)|) :
    ‖∑ j ∈ Finset.range N, realAdditivePhase x ^ j‖ ≤
      min (N : ℝ) (1 / (2 * |x - (round x : ℤ)|)) := by
  have hnorm := round_distance_le_phase_norm x
  have hz : realAdditivePhase x ≠ 1 := by
    intro heq
    rw [heq, sub_self, norm_zero] at hnorm
    linarith
  have hb := norm_geometric_sum_le (realAdditivePhase x) N (norm_realAdditivePhase x) hz
  apply hb.trans
  apply min_le_min_left
  have hd : 0 < 4 * |x - (round x : ℤ)| := by positivity
  calc
    2 / ‖realAdditivePhase x - 1‖ ≤ 2 / (4 * |x - (round x : ℤ)|) :=
      div_le_div_of_nonneg_left (by norm_num) hd hnorm
    _ = 1 / (2 * |x - (round x : ℤ)|) := by ring


theorem linear_phase_sum_distance_bound (x : ℝ) (N : ℕ) :
    ‖∑ j ∈ Finset.range N, realAdditivePhase x ^ j‖ ≤ N ∧
      2 * |x - (round x : ℤ)| *
        ‖∑ j ∈ Finset.range N, realAdditivePhase x ^ j‖ ≤ 1 := by
  have hz := norm_realAdditivePhase x
  constructor
  · calc
      _ ≤ ∑ j ∈ Finset.range N, ‖realAdditivePhase x ^ j‖ := norm_sum_le _ _
      _ = N := by simp [hz]
  · have hgeom := geom_sum_mul (realAdditivePhase x) N
    have heq : ‖∑ j ∈ Finset.range N, realAdditivePhase x ^ j‖ *
        ‖realAdditivePhase x - 1‖ = ‖realAdditivePhase x ^ N - 1‖ := by
      rw [← Complex.norm_mul, hgeom]
    have hb : ‖realAdditivePhase x ^ N - 1‖ ≤ 2 := by
      calc
        _ ≤ ‖realAdditivePhase x ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by norm_num [hz]
    have hm := mul_le_mul_of_nonneg_right (round_distance_le_phase_norm x)
      (norm_nonneg (∑ j ∈ Finset.range N, realAdditivePhase x ^ j))
    nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/Autocorrelation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

noncomputable def additiveConvolution {p : ℕ} [NeZero p]
    (f g : ZMod p → ℂ) (x : ZMod p) : ℂ :=
  (p : ℂ)⁻¹ * ∑ y : ZMod p, f y * g (x - y)

theorem additiveFourier_translation_sum {p : ℕ} [NeZero p]
    (g : ZMod p → ℂ) (a y : ZMod p) :
    (∑ x : ZMod p, g (x - y) * ZMod.stdAddChar (-(x * a))) =
      ZMod.stdAddChar (-(y * a)) * ∑ z : ZMod p, g z * ZMod.stdAddChar (-(z * a)) := by
  calc
    _ = ∑ z : ZMod p, g ((z + y) - y) * ZMod.stdAddChar (-((z + y) * a)) :=
      ((Equiv.addRight y).bijective.sum_comp
        (fun x : ZMod p => g (x - y) * ZMod.stdAddChar (-(x * a)))).symm
    _ = _ := by
      simp only [add_sub_cancel_right, add_mul, neg_add, AddChar.map_add_eq_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring

theorem additiveFourier_convolution {p : ℕ} [NeZero p]
    (f g : ZMod p → ℂ) (a : ZMod p) :
    additiveFourier (additiveConvolution f g) a =
      additiveFourier f a * additiveFourier g a := by
  simp only [additiveFourier_apply, additiveConvolution]
  calc
    _ = (p : ℂ)⁻¹ * (p : ℂ)⁻¹ *
        ∑ y : ZMod p, f y * ∑ x : ZMod p, g (x - y) * ZMod.stdAddChar (-(x * a)) := by
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    _ = _ := by
      simp_rw [additiveFourier_translation_sum]
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      ring

theorem additiveFourier_reflected_conj {p : ℕ} [NeZero p]
    (f : ZMod p → ℂ) (a : ZMod p) :
    additiveFourier (fun x => conj (f (-x))) a = conj (additiveFourier f a) := by
  rw [additiveFourier_apply, additiveFourier_apply]
  simp only [map_mul, map_inv₀, map_natCast, map_sum, stdAddChar_conj, neg_neg]
  apply congrArg (fun z : ℂ => (p : ℂ)⁻¹ * z)
  calc
    _ = ∑ y : ZMod p, conj (f (-(-y))) * ZMod.stdAddChar (-((-y) * a)) :=
      ((Equiv.neg (ZMod p)).bijective.sum_comp
        (fun x : ZMod p => conj (f (-x)) * ZMod.stdAddChar (-(x * a)))).symm
    _ = _ := by simp only [neg_neg, neg_mul]

noncomputable def additiveAutocorrelation {p : ℕ} [NeZero p]
    (f : ZMod p → ℂ) (d : ZMod p) : ℂ :=
  (p : ℂ)⁻¹ * ∑ x : ZMod p, f x * conj (f (x - d))

theorem additiveAutocorrelation_eq_convolution {p : ℕ} [NeZero p]
    (f : ZMod p → ℂ) :
    additiveAutocorrelation f = additiveConvolution f (fun x => conj (f (-x))) := by
  funext d
  simp only [additiveAutocorrelation, additiveConvolution, neg_sub]

theorem additiveFourier_autocorrelation {p : ℕ} [NeZero p]
    (f : ZMod p → ℂ) (a : ZMod p) :
    additiveFourier (additiveAutocorrelation f) a = (‖additiveFourier f a‖ ^ 2 : ℝ) := by
  rw [additiveAutocorrelation_eq_convolution, additiveFourier_convolution,
    additiveFourier_reflected_conj, Complex.mul_conj']
  norm_cast

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/PrimeDivisors.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators


theorem sum_log_prime_divisors_le (P : Finset ℕ) {n : ℕ} (hn : 0 < n)
    (hprime : ∀ p ∈ P, p.Prime) (hdiv : ∀ p ∈ P, p ∣ n) :
    ∑ p ∈ P, Real.log (p : ℝ) ≤ Real.log (n : ℝ) := by
  have hsub : P ⊆ n.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨hprime p hp, hdiv p hp, Nat.ne_of_gt hn⟩
  have hprod_dvd : (∏ p ∈ P, p) ∣ n :=
    (Finset.prod_dvd_prod_of_subset P n.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd n)
  have hprod_pos : 0 < ∏ p ∈ P, p := Finset.prod_pos (fun p hp => (hprime p hp).pos)
  have hprod_le : (∏ p ∈ P, p) ≤ n := Nat.le_of_dvd hn hprod_dvd
  rw [← Real.log_prod (fun p hp => by exact_mod_cast (hprime p hp).ne_zero),
    ← Nat.cast_prod]
  exact Real.log_le_log (by exact_mod_cast hprod_pos) (by exact_mod_cast hprod_le)

theorem sum_log_congruent_primes_le_of_sub_le (P : Finset ℕ) {x y X : ℕ}
    (hxy : x < y) (hdiff : y - x ≤ X) (hprime : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ P.filter (fun p => x ≡ y [MOD p]), Real.log (p : ℝ) ≤
      Real.log (X : ℝ) := by
  have hpos : 0 < y - x := Nat.sub_pos_of_lt hxy
  have hbudget := sum_log_prime_divisors_le (P.filter (fun p => x ≡ y [MOD p])) hpos
    (fun p hp => hprime p (Finset.mem_filter.mp hp).1)
    (fun p hp => (Finset.mem_filter.mp hp).2.dvd')
  exact hbudget.trans (Real.log_le_log (by exact_mod_cast hpos)
    (by exact_mod_cast hdiff))

theorem sum_log_congruent_primes_le (P : Finset ℕ) {x y X : ℕ}
    (hxy : x < y) (hy : y ≤ X) (hprime : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ P.filter (fun p => x ≡ y [MOD p]), Real.log (p : ℝ) ≤
      Real.log (X : ℝ) :=
  sum_log_congruent_primes_le_of_sub_le P hxy ((Nat.sub_le y x).trans hy) hprime

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/WeightedCollision.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def primeCollisionWeight (P : Finset ℕ) (a b : ℕ) : ℝ :=
  ∑ p ∈ P.filter (fun p => a ≡ b [MOD p]), Real.log (p : ℝ)

theorem primeCollisionWeight_self (P : Finset ℕ) (a : ℕ) :
    primeCollisionWeight P a a = ∑ p ∈ P, Real.log (p : ℝ) := by
  simp [primeCollisionWeight, Nat.ModEq.refl]

theorem primeCollisionWeight_symm (P : Finset ℕ) (a b : ℕ) :
    primeCollisionWeight P a b = primeCollisionWeight P b a := by
  unfold primeCollisionWeight
  congr 1
  ext p
  simp only [Finset.mem_filter]
  exact and_congr_right (fun _ => ⟨fun h => h.symm, fun h => h.symm⟩)

theorem primeCollisionWeight_le_log {P : Finset ℕ} {a b X : ℕ}
    (hab : a ≠ b) (ha : a ≤ X) (hb : b ≤ X) (hP : ∀ p ∈ P, p.Prime) :
    primeCollisionWeight P a b ≤ Real.log (X : ℝ) := by
  rcases lt_or_gt_of_ne hab with hab | hba
  · exact sum_log_congruent_primes_le P hab hb hP
  · rw [primeCollisionWeight_symm]
    exact sum_log_congruent_primes_le P hba ha hP

theorem weighted_prime_collision_bound_of_budget (P S : Finset ℕ) (μ : ℕ → ℝ) (L m : ℝ)
    (hL : 0 ≤ L) (hP : ∀ p ∈ P, p.Prime) (hμ : ∀ a ∈ S, 0 ≤ μ a)
    (hmass : ∑ a ∈ S, μ a = 1) (hatom : ∀ a ∈ S, μ a ≤ m)
    (hbudget : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → primeCollisionWeight P a b ≤ L) :
    (∑ a ∈ S, ∑ b ∈ S, μ a * μ b * primeCollisionWeight P a b) ≤
      L + m * ∑ p ∈ P, Real.log (p : ℝ) := by
  classical
  let W : ℝ := ∑ p ∈ P, Real.log (p : ℝ)
  have hW : 0 ≤ W := Finset.sum_nonneg (fun p hp => Real.log_nonneg (by exact_mod_cast (hP p hp).one_le))
  have hpair : ∀ a ∈ S, ∀ b ∈ S,
      primeCollisionWeight P a b ≤ L + if a = b then W else 0 := by
    intro a ha b hb
    by_cases hab : a = b
    · subst b
      simp only [primeCollisionWeight_self, ite_true]
      dsimp [W] at *
      linarith
    · simpa [hab] using hbudget a ha b hb hab
  have hsquares : (∑ a ∈ S, μ a ^ 2) ≤ m := by
    calc
      (∑ a ∈ S, μ a ^ 2) ≤ ∑ a ∈ S, m * μ a := by
        apply Finset.sum_le_sum
        intro a ha
        nlinarith [hμ a ha, hatom a ha]
      _ = m := by rw [← Finset.mul_sum, hmass, mul_one]
  calc
    _ ≤ ∑ a ∈ S, ∑ b ∈ S, μ a * μ b * (L + if a = b then W else 0) := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      exact mul_le_mul_of_nonneg_left (hpair a ha b hb) (mul_nonneg (hμ a ha) (hμ b hb))
    _ = L + W * ∑ a ∈ S, μ a ^ 2 := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hconstant : (∑ a ∈ S, ∑ b ∈ S, μ a * μ b * L) = L := by
        calc
          _ = ∑ a ∈ S, μ a * (∑ b ∈ S, μ b) * L := by
            apply Finset.sum_congr rfl
            intro a _
            rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ = L := by
            rw [hmass]
            simp only [mul_one]
            rw [← Finset.sum_mul, hmass, one_mul]
      rw [hconstant]
      congr 1
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq]
      calc
        (∑ a ∈ S, if a ∈ S then μ a * μ a * W else 0) =
            ∑ a ∈ S, W * μ a ^ 2 := by
          apply Finset.sum_congr rfl
          intro a ha
          simp only [ha, ite_true]
          ring
        _ = W * ∑ a ∈ S, μ a ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ L + W * m := add_le_add_right (mul_le_mul_of_nonneg_left hsquares hW) L
    _ = _ := by dsimp [W]; ring

theorem weighted_prime_collision_bound (P S : Finset ℕ) (μ : ℕ → ℝ) (X : ℕ) (m : ℝ)
    (hX : 1 ≤ X) (hP : ∀ p ∈ P, p.Prime)
    (hS : ∀ a ∈ S, a ≤ X) (hμ : ∀ a ∈ S, 0 ≤ μ a)
    (hmass : ∑ a ∈ S, μ a = 1) (hatom : ∀ a ∈ S, μ a ≤ m) :
    (∑ a ∈ S, ∑ b ∈ S, μ a * μ b * primeCollisionWeight P a b) ≤
      Real.log (X : ℝ) + m * ∑ p ∈ P, Real.log (p : ℝ) :=
  weighted_prime_collision_bound_of_budget P S μ (Real.log X) m
    (Real.log_nonneg (by exact_mod_cast hX)) hP hμ hmass hatom
    (fun a ha b hb hab => primeCollisionWeight_le_log hab (hS a ha) (hS b hb) hP)


theorem primeCollisionWeight_le_log_of_dist {P : Finset ℕ} {a b X : ℕ}
    (hab : a ≠ b) (hD : Nat.dist a b ≤ X) (hP : ∀ p ∈ P, p.Prime) :
    primeCollisionWeight P a b ≤ Real.log (X : ℝ) := by
  rcases lt_or_gt_of_ne hab with hab | hba
  · apply sum_log_congruent_primes_le_of_sub_le P hab _ hP
    rwa [Nat.dist_eq_sub_of_le hab.le] at hD
  · rw [primeCollisionWeight_symm]
    apply sum_log_congruent_primes_le_of_sub_le P hba _ hP
    rwa [Nat.dist_eq_sub_of_le_right hba.le] at hD

theorem weighted_prime_collision_bound_of_diameter (P S : Finset ℕ) (μ : ℕ → ℝ)
    (X : ℕ) (m : ℝ) (hX : 1 ≤ X) (hP : ∀ p ∈ P, p.Prime)
    (hD : ∀ a ∈ S, ∀ b ∈ S, Nat.dist a b ≤ X) (hμ : ∀ a ∈ S, 0 ≤ μ a)
    (hmass : ∑ a ∈ S, μ a = 1) (hatom : ∀ a ∈ S, μ a ≤ m) :
    (∑ a ∈ S, ∑ b ∈ S, μ a * μ b * primeCollisionWeight P a b) ≤
      Real.log (X : ℝ) + m * ∑ p ∈ P, Real.log (p : ℝ) :=
  weighted_prime_collision_bound_of_budget P S μ (Real.log X) m
    (Real.log_nonneg (by exact_mod_cast hX)) hP hμ hmass hatom
    (fun a ha b hb hab => primeCollisionWeight_le_log_of_dist hab (hD a ha b hb) hP)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/Projection.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def fiberMass {α β : Type*} [DecidableEq β]
    (s : Finset α) (μ : α → ℝ) (f : α → β) (y : β) : ℝ :=
  ∑ a ∈ s with f a = y, μ a

theorem sum_fiberMass_mul {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (μ : α → ℝ) (f : α → β) (F : β → ℝ)
    (hf : ∀ a ∈ s, f a ∈ t) :
    ∑ y ∈ t, fiberMass s μ f y * F y = ∑ a ∈ s, μ a * F (f a) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to hf (fun a => μ a * F (f a))]
  apply Finset.sum_congr rfl
  intro y _
  unfold fiberMass
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [(Finset.mem_filter.mp ha).2]

theorem sum_fiberMass {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (μ : α → ℝ) (f : α → β)
    (hf : ∀ a ∈ s, f a ∈ t) :
    ∑ y ∈ t, fiberMass s μ f y = ∑ a ∈ s, μ a := by
  simpa only [mul_one] using sum_fiberMass_mul s t μ f (fun _ => 1) hf

theorem sum_fiberMass_sq {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (μ : α → ℝ) (f : α → β)
    (hf : ∀ a ∈ s, f a ∈ t) :
    ∑ y ∈ t, (fiberMass s μ f y) ^ 2 =
      ∑ a ∈ s, ∑ b ∈ s, if f a = f b then μ a * μ b else 0 := by
  classical
  simp only [pow_two]
  rw [sum_fiberMass_mul s t μ f (fiberMass s μ f) hf]
  apply Finset.sum_congr rfl
  intro a _
  simp only [fiberMass, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  apply Finset.sum_congr rfl
  intro b _
  simp only [eq_comm]

noncomputable def residueMass (s : Finset ℕ) (μ : ℕ → ℝ) (p r : ℕ) : ℝ :=
  fiberMass s μ (fun a => a % p) r

theorem residueMass_total (s : Finset ℕ) (μ : ℕ → ℝ) {p : ℕ}
    (hp : 0 < p) :
    ∑ r ∈ Finset.range p, residueMass s μ p r = ∑ a ∈ s, μ a :=
  sum_fiberMass s (Finset.range p) μ (fun a => a % p)
    (fun a _ => Finset.mem_range.mpr (Nat.mod_lt a hp))

theorem residueMass_sq (s : Finset ℕ) (μ : ℕ → ℝ) {p : ℕ}
    (hp : 0 < p) :
    ∑ r ∈ Finset.range p, (residueMass s μ p r) ^ 2 =
      ∑ a ∈ s, ∑ b ∈ s, if a ≡ b [MOD p] then μ a * μ b else 0 :=
  sum_fiberMass_sq s (Finset.range p) μ (fun a => a % p)
    (fun a _ => Finset.mem_range.mpr (Nat.mod_lt a hp))

theorem weighted_residueMass_sq (P s : Finset ℕ) (μ : ℕ → ℝ)
    (hP : ∀ p ∈ P, p.Prime) :
    (∑ p ∈ P, Real.log (p : ℝ) *
      ∑ r ∈ Finset.range p, (residueMass s μ p r) ^ 2) =
    ∑ a ∈ s, ∑ b ∈ s, μ a * μ b * primeCollisionWeight P a b := by
  classical
  calc
    _ = ∑ p ∈ P, ∑ a ∈ s, ∑ b ∈ s,
        Real.log (p : ℝ) * (if a ≡ b [MOD p] then μ a * μ b else 0) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [residueMass_sq s μ (hP p hp).pos]
      simp only [Finset.mul_sum]
    _ = ∑ a ∈ s, ∑ b ∈ s, ∑ p ∈ P,
        Real.log (p : ℝ) * (if a ≡ b [MOD p] then μ a * μ b else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      simp only [primeCollisionWeight, Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      split_ifs <;> ring

theorem residue_collision_bound (P s : Finset ℕ) (μ : ℕ → ℝ) (X : ℕ) (m : ℝ)
    (hX : 1 ≤ X) (hP : ∀ p ∈ P, p.Prime)
    (hs : ∀ a ∈ s, a ≤ X) (hμ : ∀ a ∈ s, 0 ≤ μ a)
    (hmass : ∑ a ∈ s, μ a = 1) (hatom : ∀ a ∈ s, μ a ≤ m) :
    (∑ p ∈ P, Real.log (p : ℝ) *
      ∑ r ∈ Finset.range p, (residueMass s μ p r) ^ 2) ≤
      Real.log (X : ℝ) + m * ∑ p ∈ P, Real.log (p : ℝ) := by
  rw [weighted_residueMass_sq P s μ hP]
  exact weighted_prime_collision_bound P s μ X m hX hP hs hμ hmass hatom

theorem residue_collision_bound_of_diameter (P s : Finset ℕ) (μ : ℕ → ℝ)
    (X : ℕ) (m : ℝ) (hX : 1 ≤ X) (hP : ∀ p ∈ P, p.Prime)
    (hD : ∀ a ∈ s, ∀ b ∈ s, Nat.dist a b ≤ X) (hμ : ∀ a ∈ s, 0 ≤ μ a)
    (hmass : ∑ a ∈ s, μ a = 1) (hatom : ∀ a ∈ s, μ a ≤ m) :
    (∑ p ∈ P, Real.log (p : ℝ) *
      ∑ r ∈ Finset.range p, (residueMass s μ p r) ^ 2) ≤
      Real.log (X : ℝ) + m * ∑ p ∈ P, Real.log (p : ℝ) := by
  rw [weighted_residueMass_sq P s μ hP]
  exact weighted_prime_collision_bound_of_diameter P s μ X m hX hP hD hμ hmass hatom


theorem fiberMass_sq_eq_residueMass_sq (s t : Finset ℕ) (μ : ℕ → ℝ)
    (f : ℕ → ℕ) {p : ℕ} (hp : 0 < p)
    (hf : ∀ a ∈ s, f a ∈ t)
    (hcongr : ∀ a ∈ s, ∀ b ∈ s, f a = f b ↔ a ≡ b [MOD p]) :
    (∑ r ∈ t, (fiberMass s μ f r) ^ 2) =
      ∑ r ∈ Finset.range p, (residueMass s μ p r) ^ 2 := by
  rw [sum_fiberMass_sq s t μ f hf, residueMass_sq s μ hp]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  simp only [hcongr a ha b hb]


theorem fiber_collision_bound (P s : Finset ℕ) (μ : ℕ → ℝ)
    (t : ℕ → Finset ℕ) (f : ℕ → ℕ → ℕ) (X : ℕ) (m : ℝ)
    (hX : 1 ≤ X) (hP : ∀ p ∈ P, p.Prime)
    (hs : ∀ a ∈ s, a ≤ X) (hμ : ∀ a ∈ s, 0 ≤ μ a)
    (hmass : ∑ a ∈ s, μ a = 1) (hatom : ∀ a ∈ s, μ a ≤ m)
    (hf : ∀ p ∈ P, ∀ a ∈ s, f p a ∈ t p)
    (hcongr : ∀ p ∈ P, ∀ a ∈ s, ∀ b ∈ s, f p a = f p b ↔ a ≡ b [MOD p]) :
    (∑ p ∈ P, Real.log (p : ℝ) *
      ∑ r ∈ t p, (fiberMass s μ (f p) r) ^ 2) ≤
      Real.log (X : ℝ) + m * ∑ p ∈ P, Real.log (p : ℝ) := by
  convert residue_collision_bound P s μ X m hX hP hs hμ hmass hatom using 1
  apply Finset.sum_congr rfl
  intro p hp
  rw [fiberMass_sq_eq_residueMass_sq s (t p) μ (f p) (hP p hp).pos
    (hf p hp) (hcongr p hp)]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/Stability.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def collisionDefect (p : ℕ) (s t : Finset ℕ) (μ ν : ℕ → ℝ) : ℝ :=
  (∑ r ∈ s, (μ r - 1 / (s.card : ℝ)) ^ 2) +
  (∑ r ∈ t, (ν r - 1 / (t.card : ℝ)) ^ 2) +
  (1 / (s.card : ℝ) + 1 / (t.card : ℝ) - 4 / (p : ℝ))

theorem collisionDefect_nonneg {p : ℕ} (s t : Finset ℕ) (μ ν : ℕ → ℝ)
    (hs : s.Nonempty) (ht : t.Nonempty) (hcard : s.card + t.card ≤ p) :
    0 ≤ collisionDefect p s t μ ν := by
  have hspos : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have htpos : (0 : ℝ) < t.card := by exact_mod_cast ht.card_pos
  have hcard' : (s.card : ℝ) + t.card ≤ p := by exact_mod_cast hcard
  have hgap := four_div_le_inverse_add_inverse hspos htpos hcard'
  have hμ : 0 ≤ ∑ r ∈ s, (μ r - 1 / (s.card : ℝ)) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hν : 0 ≤ ∑ r ∈ t, (ν r - 1 / (t.card : ℝ)) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  unfold collisionDefect
  linarith

theorem collisionDefect_eq (p : ℕ) (s t : Finset ℕ) (μ ν : ℕ → ℝ)
    (hs : s.Nonempty) (ht : t.Nonempty)
    (hμ : ∑ r ∈ s, μ r = 1) (hν : ∑ r ∈ t, ν r = 1) :
    collisionDefect p s t μ ν =
      (∑ r ∈ s, μ r ^ 2) + (∑ r ∈ t, ν r ^ 2) - 4 / (p : ℝ) := by
  unfold collisionDefect
  rw [collision_sub_uniform s μ hs hμ, collision_sub_uniform t ν ht hν]
  ring


theorem weighted_collisionDefect_eq (P : Finset ℕ) (s t : ℕ → Finset ℕ)
    (μ ν : ℕ → ℕ → ℝ)
    (hs : ∀ p ∈ P, (s p).Nonempty) (ht : ∀ p ∈ P, (t p).Nonempty)
    (hμ : ∀ p ∈ P, ∑ r ∈ s p, μ p r = 1)
    (hν : ∀ p ∈ P, ∑ r ∈ t p, ν p r = 1) :
    (∑ p ∈ P, Real.log (p : ℝ) * collisionDefect p (s p) (t p) (μ p) (ν p)) =
      (∑ p ∈ P, Real.log (p : ℝ) * ∑ r ∈ s p, μ p r ^ 2) +
      (∑ p ∈ P, Real.log (p : ℝ) * ∑ r ∈ t p, ν p r ^ 2) -
      4 * ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) := by
  calc
    _ = ∑ p ∈ P,
        ((Real.log (p : ℝ) * ∑ r ∈ s p, μ p r ^ 2) +
        (Real.log (p : ℝ) * ∑ r ∈ t p, ν p r ^ 2) -
        4 * (Real.log (p : ℝ) / (p : ℝ))) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [collisionDefect_eq p (s p) (t p) (μ p) (ν p)
        (hs p hp) (ht p hp) (hμ p hp) (hν p hp)]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]


theorem collision_stability_of_prime_sums (P : Finset ℕ)
    (s t : ℕ → Finset ℕ) (μ ν : ℕ → ℕ → ℝ)
    (X Q : ℕ) (m K C : ℝ)
    (hs : ∀ p ∈ P, (s p).Nonempty) (ht : ∀ p ∈ P, (t p).Nonempty)
    (hμ : ∀ p ∈ P, ∑ r ∈ s p, μ p r = 1)
    (hν : ∀ p ∈ P, ∑ r ∈ t p, ν p r = 1)
    (hm : 0 ≤ m)
    (henergyμ : (∑ p ∈ P, Real.log (p : ℝ) * ∑ r ∈ s p, μ p r ^ 2) ≤
      Real.log (X : ℝ) + m * ∑ p ∈ P, Real.log (p : ℝ))
    (henergyν : (∑ p ∈ P, Real.log (p : ℝ) * ∑ r ∈ t p, ν p r ^ 2) ≤
      Real.log (X : ℝ) + m * ∑ p ∈ P, Real.log (p : ℝ))
    (hchebyshev : (∑ p ∈ P, Real.log (p : ℝ)) ≤ K * Q)
    (hmertens : Real.log (Q : ℝ) - C ≤
      ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) :
    (∑ p ∈ P, Real.log (p : ℝ) * collisionDefect p (s p) (t p) (μ p) (ν p)) ≤
      2 * Real.log (X : ℝ) - 4 * Real.log (Q : ℝ) + 4 * C + 2 * m * K * Q := by
  rw [weighted_collisionDefect_eq P s t μ ν hs ht hμ hν]
  have hweight := mul_le_mul_of_nonneg_left hchebyshev hm
  nlinarith


theorem finite_measure_collision_stability (P A B : Finset ℕ)
    (μ ν : ℕ → ℝ) (s t : ℕ → Finset ℕ) (f g : ℕ → ℕ → ℕ)
    (X Q : ℕ) (m K C : ℝ)
    (hX : 1 ≤ X) (hP : ∀ p ∈ P, p.Prime)
    (hA : ∀ a ∈ A, a ≤ X) (hB : ∀ b ∈ B, b ≤ X)
    (hμ : ∀ a ∈ A, 0 ≤ μ a) (hν : ∀ b ∈ B, 0 ≤ ν b)
    (hmassμ : ∑ a ∈ A, μ a = 1) (hmassν : ∑ b ∈ B, ν b = 1)
    (hatomμ : ∀ a ∈ A, μ a ≤ m) (hatomν : ∀ b ∈ B, ν b ≤ m)
    (hs : ∀ p ∈ P, (s p).Nonempty) (ht : ∀ p ∈ P, (t p).Nonempty)
    (hf : ∀ p ∈ P, ∀ a ∈ A, f p a ∈ s p)
    (hg : ∀ p ∈ P, ∀ b ∈ B, g p b ∈ t p)
    (hcongrf : ∀ p ∈ P, ∀ a ∈ A, ∀ b ∈ A, f p a = f p b ↔ a ≡ b [MOD p])
    (hcongrg : ∀ p ∈ P, ∀ a ∈ B, ∀ b ∈ B, g p a = g p b ↔ a ≡ b [MOD p])
    (hm : 0 ≤ m)
    (hchebyshev : (∑ p ∈ P, Real.log (p : ℝ)) ≤ K * Q)
    (hmertens : Real.log (Q : ℝ) - C ≤
      ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) :
    (∑ p ∈ P, Real.log (p : ℝ) *
      collisionDefect p (s p) (t p) (fiberMass A μ (f p)) (fiberMass B ν (g p))) ≤
      2 * Real.log (X : ℝ) - 4 * Real.log (Q : ℝ) + 4 * C + 2 * m * K * Q := by
  apply collision_stability_of_prime_sums P s t
    (fun p => fiberMass A μ (f p)) (fun p => fiberMass B ν (g p))
    X Q m K C hs ht
  · intro p hp
    rw [sum_fiberMass A (s p) μ (f p) (hf p hp)]
    exact hmassμ
  · intro p hp
    rw [sum_fiberMass B (t p) ν (g p) (hg p hp)]
    exact hmassν
  · exact hm
  · exact fiber_collision_bound P A μ s f X m hX hP hA hμ hmassμ hatomμ hf hcongrf
  · exact fiber_collision_bound P B ν t g X m hX hP hB hν hmassν hatomν hg hcongrg
  · exact hchebyshev
  · exact hmertens

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/WeightedMomentShift.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators


theorem weighted_moment_shift {ι : Type*} (w f : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ f i) (b : ℝ) (hb : 0 ≤ b)
    (k : ℕ) (hk : 0 < k) (hws : Summable w)
    (hfs : Summable (fun i => w i * f i ^ k)) :
    Summable (fun i => w i * (f i + b) ^ k) ∧
      (∑' i, w i * (f i + b) ^ k) ≤
        ((∑' i, w i * f i ^ k) ^ (1 / (k : ℝ)) +
          b * (∑' i, w i) ^ (1 / (k : ℝ))) ^ k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let u : ι → ℝ := fun i => w i ^ (1 / (k : ℝ))
  have hu (i : ι) : 0 ≤ u i := Real.rpow_nonneg (hw i) _
  have hup (i : ι) : u i ^ k = w i := by
    simpa only [u, one_div] using Real.rpow_inv_natCast_pow (hw i) hk.ne'
  have hfa (i : ι) : (u i * f i) ^ (k : ℝ) = w i * f i ^ k := by
    rw [Real.rpow_natCast, mul_pow, hup]
  have hba (i : ι) : (u i * b) ^ (k : ℝ) = w i * b ^ k := by
    rw [Real.rpow_natCast, mul_pow, hup]
  have hsa (i : ι) : (u i * f i + u i * b) ^ (k : ℝ) = w i * (f i + b) ^ k := by
    rw [← mul_add, Real.rpow_natCast, mul_pow, hup]
  have hsumf : Summable (fun i => (u i * f i) ^ (k : ℝ)) := by simpa only [hfa] using hfs
  have hsumb : Summable (fun i => (u i * b) ^ (k : ℝ)) := by
    simpa only [hba] using hws.mul_right (b ^ k)
  obtain ⟨hs, hi⟩ := Real.Lp_add_le_tsum_of_nonneg hk1
    (fun i => mul_nonneg (hu i) (hf i)) (fun i => mul_nonneg (hu i) hb) hsumf hsumb
  simp only [hsa, hfa, hba] at hs hi
  have hI : 0 ≤ ∑' i, w i * (f i + b) ^ k :=
    tsum_nonneg (fun i => mul_nonneg (hw i) (pow_nonneg (add_nonneg (hf i) hb) _))
  have hconst : (∑' i, w i * b ^ k) ^ (1 / (k : ℝ)) =
      b * (∑' i, w i) ^ (1 / (k : ℝ)) := by
    rw [tsum_mul_right, Real.mul_rpow (tsum_nonneg hw) (pow_nonneg hb k),
      one_div, Real.pow_rpow_inv_natCast hb hk.ne', mul_comm]
  rw [hconst] at hi
  refine ⟨hs, ?_⟩
  have hh := pow_le_pow_left₀ (Real.rpow_nonneg hI _) hi k
  rw [one_div, Real.rpow_inv_natCast_pow hI hk.ne'] at hh
  simpa only [one_div] using hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/FiniteMean.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def fieldMean {p : ℕ} [NeZero p] (F : ZMod p → ℂ) : ℂ :=
  additiveFourier F 0

noncomputable def fieldCentered {p : ℕ} [NeZero p] (F : ZMod p → ℂ) (x : ZMod p) : ℂ :=
  F x - fieldMean F

theorem fieldCentered_fourier {p : ℕ} [NeZero p]
    (F : ZMod p → ℂ) (a : ZMod p) :
    additiveFourier (fieldCentered F) a =
      additiveFourier F a - if a = 0 then fieldMean F else 0 := by
  unfold fieldCentered
  rw [additiveFourier_sub, additiveFourier_const]

theorem fieldCentered_fourier_zero {p : ℕ} [NeZero p] (F : ZMod p → ℂ) :
    additiveFourier (fieldCentered F) 0 = 0 := by
  simp only [fieldCentered_fourier, fieldMean, ite_true, sub_self]

theorem fieldCentered_energy_identity {p : ℕ} [NeZero p] (F : ZMod p → ℂ) :
    (∑ x : ZMod p, ‖F x‖ ^ 2) =
      (∑ x : ZMod p, ‖fieldCentered F x‖ ^ 2) + (p : ℝ) * ‖fieldMean F‖ ^ 2 := by
  classical
  have hterm (a : ZMod p) : ‖additiveFourier F a‖ ^ 2 =
      ‖additiveFourier (fieldCentered F) a‖ ^ 2 +
        if a = 0 then ‖fieldMean F‖ ^ 2 else 0 := by
    by_cases ha : a = 0
    · subst a
      simp [fieldCentered_fourier_zero, fieldMean]
    · simp only [fieldCentered_fourier, ha, ite_false, sub_zero, add_zero]
  calc
    _ = (p : ℝ) * ∑ a : ZMod p, ‖additiveFourier F a‖ ^ 2 := additiveFourier_energy F
    _ = (p : ℝ) * ((∑ a : ZMod p, ‖additiveFourier (fieldCentered F) a‖ ^ 2) +
        ‖fieldMean F‖ ^ 2) := by
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = _ := by rw [additiveFourier_energy (fieldCentered F)]; ring

theorem fieldCentered_energy_le {p : ℕ} [NeZero p] (F : ZMod p → ℂ) :
    (∑ x : ZMod p, ‖fieldCentered F x‖ ^ 2) ≤ ∑ x : ZMod p, ‖F x‖ ^ 2 := by
  rw [fieldCentered_energy_identity F]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg p) (sq_nonneg _))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/Residues.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

def tailResidues (A : Set ℕ) (N p : ℕ) : Set (ZMod p) :=
  (fun a : ℕ => (a : ZMod p)) '' {a | a ∈ A ∧ N + p < a}

def negTailResidues (B : Set ℕ) (N p : ℕ) : Set (ZMod p) :=
  (fun b : ℕ => -(b : ZMod p)) '' {b | b ∈ B ∧ N + p < b}

theorem EventuallyPrimeSumset.prime_not_dvd_large_sum {A B : Set ℕ}
    (h : EventuallyPrimeSumset A B) :
    ∃ N, ∀ p, p.Prime → ∀ a ∈ A, ∀ b ∈ B,
      N ≤ a + b → p < a + b → ¬ p ∣ a + b := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, ?_⟩
  intro p hp a ha b hb hn hlt hdvd
  have hab : (a + b).Prime := (hN _ hn).mp ⟨a, ha, b, hb, rfl⟩
  have heq : a + b = p := (hab.dvd_iff_eq (ne_of_gt hp.one_lt)).mp hdvd
  omega

theorem EventuallyPrimeSumset.disjoint_tail_residues {A B : Set ℕ}
    (h : EventuallyPrimeSumset A B) :
    ∃ N, ∀ p, p.Prime → Disjoint (tailResidues A N p) (negTailResidues B N p) := by
  obtain ⟨N, hN⟩ := h.prime_not_dvd_large_sum
  refine ⟨N, ?_⟩
  intro p hp
  apply Set.disjoint_left.mpr
  rintro z ⟨a, ⟨ha, hna⟩, rfl⟩ ⟨b, ⟨hb, hnb⟩, hz⟩
  apply hN p hp a ha b hb (by omega) (by omega)
  apply (ZMod.natCast_eq_zero_iff (a + b) p).mp
  change -(b : ZMod p) = (a : ZMod p) at hz
  rw [Nat.cast_add, ← hz]
  simp

theorem tailResidues_nonempty {A : Set ℕ} (hA : A.Infinite) (N p : ℕ) :
    (tailResidues A N p).Nonempty := by
  have hnot : ¬ BddAbove A := fun h => hA (Set.finite_iff_bddAbove.mpr h)
  obtain ⟨a, ha, hlarge⟩ := (not_bddAbove_iff.mp hnot) (N + p)
  exact ⟨(a : ZMod p), a, ⟨ha, hlarge⟩, rfl⟩

theorem negTailResidues_nonempty {B : Set ℕ} (hB : B.Infinite) (N p : ℕ) :
    (negTailResidues B N p).Nonempty := by
  have hnot : ¬ BddAbove B := fun h => hB (Set.finite_iff_bddAbove.mpr h)
  obtain ⟨b, hb, hlarge⟩ := (not_bddAbove_iff.mp hnot) (N + p)
  exact ⟨-(b : ZMod p), b, ⟨hb, hlarge⟩, rfl⟩

theorem EventuallyPrimeSumset.complementary_supports {A B : Set ℕ}
    (h : EventuallyPrimeSumset A B) (hA : A.Infinite) (hB : B.Infinite) :
    ∃ N, ∀ p, p.Prime → ∃ S : Set (ZMod p),
      S.Nonempty ∧ Sᶜ.Nonempty ∧ tailResidues A N p ⊆ S ∧ negTailResidues B N p ⊆ Sᶜ := by
  obtain ⟨N, hN⟩ := h.disjoint_tail_residues
  refine ⟨N, ?_⟩
  intro p hp
  refine ⟨tailResidues A N p, tailResidues_nonempty hA N p, ?_, Set.Subset.rfl, ?_⟩
  · obtain ⟨b, hb⟩ := negTailResidues_nonempty hB N p
    exact ⟨b, fun ha => Set.disjoint_left.mp (hN p hp) ha hb⟩
  · intro b hb ha
    exact Set.disjoint_left.mp (hN p hp) ha hb

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/TailStability.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

def negativeResidue (p a : ℕ) : ℕ := (-(a : ZMod p)).val

theorem negativeResidue_eq_iff {p a b : ℕ} (hp : 0 < p) :
    negativeResidue p a = negativeResidue p b ↔ a ≡ b [MOD p] := by
  let : NeZero p := ⟨Nat.ne_of_gt hp⟩
  unfold negativeResidue
  rw [(ZMod.val_injective p).eq_iff, neg_inj, ZMod.natCast_eq_natCast_iff]

noncomputable def tailSupport (A : Set ℕ) (N p : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range p).filter (fun r => (r : ZMod p) ∈ tailResidues A N p)

theorem tailSupport_subset (A : Set ℕ) (N p : ℕ) :
    tailSupport A N p ⊆ Finset.range p := by
  classical
  exact Finset.filter_subset _ _

theorem mod_mem_tailSupport {A : Set ℕ} {N p a : ℕ} (hp : 0 < p)
    (ha : a ∈ A) (hlarge : N + p < a) : a % p ∈ tailSupport A N p := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr (Nat.mod_lt a hp), ?_⟩
  have heq : ((a % p : ℕ) : ZMod p) = (a : ZMod p) := by simp
  rw [heq]
  exact ⟨a, ⟨ha, hlarge⟩, rfl⟩

theorem tailSupport_nonempty {A : Set ℕ} (hA : A.Infinite) (N p : ℕ)
    (hp : 0 < p) : (tailSupport A N p).Nonempty := by
  obtain ⟨_, a, ⟨ha, hlarge⟩, rfl⟩ := tailResidues_nonempty hA N p
  exact ⟨a % p, mod_mem_tailSupport hp ha hlarge⟩

theorem negativeResidue_mem_complement {A B : Set ℕ} {N p b : ℕ}
    (hp : 0 < p) (hdisjoint : Disjoint (tailResidues A N p) (negTailResidues B N p))
    (hb : b ∈ B) (hlarge : N + p < b) :
    negativeResidue p b ∈ Finset.range p \ tailSupport A N p := by
  classical
  let : NeZero p := ⟨Nat.ne_of_gt hp⟩
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
  intro hmem
  have ha := (Finset.mem_filter.mp hmem).2
  change ((-(b : ZMod p)).val : ZMod p) ∈ tailResidues A N p at ha
  rw [ZMod.natCast_zmod_val] at ha
  exact Set.disjoint_left.mp hdisjoint ha ⟨b, ⟨hb, hlarge⟩, rfl⟩

theorem tailSupport_complement_nonempty {A B : Set ℕ} (hB : B.Infinite)
    {N p : ℕ} (hp : 0 < p)
    (hdisjoint : Disjoint (tailResidues A N p) (negTailResidues B N p)) :
    (Finset.range p \ tailSupport A N p).Nonempty := by
  obtain ⟨_, b, ⟨hb, hlarge⟩, rfl⟩ := negTailResidues_nonempty hB N p
  exact ⟨negativeResidue p b, negativeResidue_mem_complement hp hdisjoint hb hlarge⟩

theorem tailSupport_card_add_complement (A : Set ℕ) (N p : ℕ) :
    (tailSupport A N p).card + (Finset.range p \ tailSupport A N p).card = p := by
  rw [Nat.add_comm, Finset.card_sdiff_add_card_eq_card (tailSupport_subset A N p)]
  exact Finset.card_range p

noncomputable def tailCollisionDefect (A : Set ℕ) (N p : ℕ) (A₀ B₀ : Finset ℕ)
    (μ ν : ℕ → ℝ) : ℝ :=
  collisionDefect p (tailSupport A N p) (Finset.range p \ tailSupport A N p)
    (residueMass A₀ μ p) (fiberMass B₀ ν (negativeResidue p))


theorem EventuallyPrimeSumset.tail_collision_stability {A B : Set ℕ}
    (h : EventuallyPrimeSumset A B) (hA : A.Infinite) (hB : B.Infinite) :
    ∃ N, ∀ (P A₀ B₀ : Finset ℕ) (μ ν : ℕ → ℝ) (X Q : ℕ) (m K C : ℝ),
      1 ≤ X →
      (∀ p ∈ P, p.Prime ∧ p ≤ Q) →
      (∀ a ∈ A₀, a ∈ A ∧ N + Q < a ∧ a ≤ X) →
      (∀ b ∈ B₀, b ∈ B ∧ N + Q < b ∧ b ≤ X) →
      (∀ a ∈ A₀, 0 ≤ μ a) → (∀ b ∈ B₀, 0 ≤ ν b) →
      (∑ a ∈ A₀, μ a) = 1 → (∑ b ∈ B₀, ν b) = 1 →
      (∀ a ∈ A₀, μ a ≤ m) → (∀ b ∈ B₀, ν b ≤ m) →
      0 ≤ m →
      (∑ p ∈ P, Real.log (p : ℝ)) ≤ K * Q →
      Real.log (Q : ℝ) - C ≤ (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) →
      0 ≤ (∑ p ∈ P, Real.log (p : ℝ) * tailCollisionDefect A N p A₀ B₀ μ ν) ∧
      (∑ p ∈ P, Real.log (p : ℝ) * tailCollisionDefect A N p A₀ B₀ μ ν) ≤
        2 * Real.log (X : ℝ) - 4 * Real.log (Q : ℝ) + 4 * C + 2 * m * K * Q := by
  classical
  obtain ⟨N, hN⟩ := h.disjoint_tail_residues
  refine ⟨N, ?_⟩
  intro P A₀ B₀ μ ν X Q m K C hX hP hAtail hBtail hμ hν hmassμ hmassν hatomμ hatomν hm hθ hM
  have hs : ∀ p ∈ P, (tailSupport A N p).Nonempty :=
    fun p hp => tailSupport_nonempty hA N p (hP p hp).1.pos
  have ht : ∀ p ∈ P, (Finset.range p \ tailSupport A N p).Nonempty :=
    fun p hp => tailSupport_complement_nonempty hB (hP p hp).1.pos (hN p (hP p hp).1)
  constructor
  · apply Finset.sum_nonneg
    intro p hp
    apply mul_nonneg
    · exact Real.log_nonneg (by exact_mod_cast (hP p hp).1.one_le)
    · apply collisionDefect_nonneg _ _ _ _ (hs p hp) (ht p hp)
      exact (tailSupport_card_add_complement A N p).le
  · apply finite_measure_collision_stability P A₀ B₀ μ ν
      (tailSupport A N) (fun p => Finset.range p \ tailSupport A N p)
      (fun p a => a % p) negativeResidue X Q m K C hX
      (fun p hp => (hP p hp).1)
      (fun a ha => (hAtail a ha).2.2) (fun b hb => (hBtail b hb).2.2)
      hμ hν hmassμ hmassν hatomμ hatomν hs ht
    · intro p hp a ha
      apply mod_mem_tailSupport (hP p hp).1.pos (hAtail a ha).1
      have := (hP p hp).2
      have := (hAtail a ha).2.1
      omega
    · intro p hp b hb
      apply negativeResidue_mem_complement (hP p hp).1.pos (hN p (hP p hp).1) (hBtail b hb).1
      have := (hP p hp).2
      have := (hBtail b hb).2.1
      omega
    · intro p hp a ha b hb
      rfl
    · intro p hp a ha b hb
      exact negativeResidue_eq_iff (hP p hp).1.pos
    · exact hm
    · exact hθ
    · exact hM

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/UniformHomAverage.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem uniform_hom_average {A B : Type*} [Group A] [Group B] [Fintype A] [Fintype B]
    (f : A →* B) (hf : Function.Surjective f) (F : B → ℂ) :
    (Fintype.card A : ℂ)⁻¹ * (∑ a, F (f a)) =
      (Fintype.card B : ℂ)⁻¹ * ∑ b, F b := by
  have hcard (b : B) : Fintype.card {a : A // f a = b} = Fintype.card f.ker :=
    Fintype.card_congr (f.fiberEquivKerOfSurjective hf b)
  have htotal : Fintype.card A = Fintype.card B * Fintype.card f.ker := by
    calc
      _ = Fintype.card (Σ b : B, {a : A // f a = b}) :=
        (Fintype.card_congr (Equiv.sigmaFiberEquiv f)).symm
      _ = _ := by simp only [Fintype.card_sigma, hcard, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Nat.cast_id]
  have hsum : (∑ a, F (f a)) = (Fintype.card f.ker : ℂ) * ∑ b, F b := by
    rw [← Fintype.sum_fiberwise f (fun a => F (f a))]
    simp only [show ∀ b (a : {a : A // f a = b}), F (f a.val) = F b from
      fun _ a => congrArg F a.property, Finset.sum_const, Finset.card_univ,
      hcard, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hsum, htotal, Nat.cast_mul]
  have hK : (Fintype.card f.ker : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hB : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/HermitianEigenvector.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Matrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

theorem hermitian_eigenvector_left {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (u : ι → ℂ) (μ : ℝ) (heig : A *ᵥ u = (μ : ℂ) • u) (v : ι → ℂ) :
    star u ⬝ᵥ (A *ᵥ v) = (μ : ℂ) * (star u ⬝ᵥ v) := by
  have h := hA.star_dotProduct_mulVec_comm u v
  rw [heig, dotProduct_smul] at h
  apply star_injective
  rw [h]
  simp [dotProduct, mul_comm]

theorem hermitian_eigenvector_commutator {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (D : Matrix ι ι ℂ) (u : ι → ℂ) (μ : ℝ) (heig : A *ᵥ u = (μ : ℂ) • u) :
    star u ⬝ᵥ ((D * A - A * D) *ᵥ u) = 0 := by
  rw [sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec,
    heig, mulVec_smul, dotProduct_smul, hermitian_eigenvector_left hA u μ heig]
  simp only [smul_eq_mul, sub_self]

end Ostmann

end OAI

end
