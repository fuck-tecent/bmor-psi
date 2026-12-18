import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Algebra.BigOperators.Module
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RealQuadraticPhase
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Data.Fintype.Powerset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Order.Lemmas
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LeafFrequencyBudget
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannDirichletZeroCount.Ostmann.Characters.CharacterFunctionalEquation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/AdditiveFourier.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

theorem stdAddChar_conj {p : ℕ} [NeZero p] (x : ZMod p) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have hn : ‖ZMod.stdAddChar x‖ = 1 := by simp [ZMod.stdAddChar_apply]
  rw [← Complex.inv_eq_conj hn, AddChar.map_neg_eq_inv]

noncomputable def additiveFourier {p : ℕ} [NeZero p]
    (f : ZMod p → ℂ) (a : ZMod p) : ℂ :=
  (p : ℂ)⁻¹ * ZMod.dft f a

theorem additiveFourier_apply {p : ℕ} [NeZero p] (f : ZMod p → ℂ) (a : ZMod p) :
    additiveFourier f a = (p : ℂ)⁻¹ *
      ∑ x : ZMod p, f x * ZMod.stdAddChar (-(x * a)) := by
  simp only [additiveFourier, ZMod.dft_apply, smul_eq_mul, mul_comm]

theorem additiveFourier_inversion {p : ℕ} [NeZero p]
    (f : ZMod p → ℂ) (x : ZMod p) :
    f x = ∑ a : ZMod p, additiveFourier f a * ZMod.stdAddChar (a * x) := by
  have hinv := congrFun (ZMod.dft.symm_apply_apply f) x
  rw [ZMod.invDFT_apply] at hinv
  calc
    f x = (p : ℂ)⁻¹ * ∑ a : ZMod p, ZMod.stdAddChar (a * x) * ZMod.dft f a := by
      simpa only [smul_eq_mul] using hinv.symm
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp only [additiveFourier]
      ring

theorem additiveFourier_conjugate_coefficient {p : ℕ} [NeZero p]
    (f : ZMod p → ℂ) (a : ZMod p) :
    (∑ x : ZMod p, ZMod.stdAddChar (x * a) * conj (f x)) =
      (p : ℂ) * conj (additiveFourier f a) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [additiveFourier_apply]
  simp only [map_mul, map_inv₀, map_natCast, map_sum, stdAddChar_conj, neg_neg]
  rw [← mul_assoc, mul_inv_cancel₀ hp, one_mul]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem additiveFourier_energy {p : ℕ} [NeZero p] (f : ZMod p → ℂ) :
    (∑ x : ZMod p, ‖f x‖ ^ 2) =
      (p : ℝ) * ∑ a : ZMod p, ‖additiveFourier f a‖ ^ 2 := by
  have heq : (∑ x : ZMod p, f x * conj (f x)) =
      (p : ℂ) * ∑ a : ZMod p, additiveFourier f a * conj (additiveFourier f a) := by
    calc
      _ = ∑ x : ZMod p, ∑ a : ZMod p,
          additiveFourier f a * ZMod.stdAddChar (a * x) * conj (f x) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.sum_mul, ← additiveFourier_inversion]
      _ = ∑ a : ZMod p, additiveFourier f a *
          ∑ x : ZMod p, ZMod.stdAddChar (x * a) * conj (f x) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [mul_comm x a]
        ring
      _ = _ := by
        simp_rw [additiveFourier_conjugate_coefficient]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
  simp_rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_sum] at heq
  exact_mod_cast heq

theorem additiveFourier_parseval {p : ℕ} [NeZero p] (f : ZMod p → ℂ) :
    (∑ a : ZMod p, ‖additiveFourier f a‖ ^ 2) =
      (p : ℝ)⁻¹ * ∑ x : ZMod p, ‖f x‖ ^ 2 := by
  rw [additiveFourier_energy f]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [← mul_assoc, inv_mul_cancel₀ hp, one_mul]

theorem additiveFourier_sub {p : ℕ} [NeZero p]
    (f g : ZMod p → ℂ) (a : ZMod p) :
    additiveFourier (fun x => f x - g x) a = additiveFourier f a - additiveFourier g a := by
  simp only [additiveFourier_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

theorem additiveFourier_const {p : ℕ} [NeZero p] (c : ℂ) (a : ZMod p) :
    additiveFourier (fun _ : ZMod p => c) a = if a = 0 then c else 0 := by
  classical
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [additiveFourier_apply]
  simp only [← mul_neg, ← Finset.mul_sum]
  rw [AddChar.sum_mulShift (-a) (ZMod.isPrimitive_stdAddChar p)]
  simp only [ZMod.card, neg_eq_zero]
  by_cases ha : a = 0
  · simp only [ha, ite_true]
    field_simp
  · simp only [ha, ite_false, Nat.cast_zero, mul_zero]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/PrimitiveGaussFourier.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

theorem primitive_character_fourier {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) (a : ZMod N) :
    additiveFourier χ a = (N : ℂ)⁻¹ * χ⁻¹ (-a) * gaussSum χ ZMod.stdAddChar := by
  rw [additiveFourier_apply]
  have heq : (∑ x : ZMod N, χ x * ZMod.stdAddChar (-(x * a))) =
      gaussSum χ ((ZMod.stdAddChar (N := N)).mulShift (-a)) := by
    simp only [gaussSum, AddChar.mulShift_apply]
    congr 1
    funext x
    rw [neg_mul, mul_comm a x]
  rw [heq, gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ (-a)]
  ring


theorem primitive_gauss_norm_sq {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) :
    ‖gaussSum χ (ZMod.stdAddChar (N := N))‖ ^ 2 = (N : ℝ) := by
  let E : ℝ := ∑ a : ZMod N, ‖χ a‖ ^ 2
  have hE : 0 < E := by
    have hh := Finset.single_le_sum (s := (Finset.univ : Finset (ZMod N)))
      (f := fun a => ‖χ a‖ ^ 2) (fun a _ => sq_nonneg ‖χ a‖) (Finset.mem_univ (1 : ZMod N))
    have h1 : (1 : ℝ) ≤ E := by simpa [E] using hh
    linarith
  have hinv : (∑ a : ZMod N, ‖χ⁻¹ (-a)‖ ^ 2) = E := by
    simp_rw [← MulChar.star_apply', norm_star]
    exact (Equiv.neg (ZMod N)).bijective.sum_comp (fun a => ‖χ a‖ ^ 2)
  have hfourier : (∑ a : ZMod N, ‖additiveFourier χ a‖ ^ 2) =
      (N : ℝ)⁻¹ ^ 2 * ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 * E := by
    rw [← hinv, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [primitive_character_fourier χ hχ a]
    simp only [Complex.norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
    ring
  have heq := additiveFourier_energy χ
  rw [hfourier] at heq
  change E = (N : ℝ) * ((N : ℝ)⁻¹ ^ 2 * ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 * E) at heq
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  apply mul_right_cancel₀ hE.ne'
  field_simp [hN] at heq
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/WeightedPhaseExtraction.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def discreteVariation (w : ℕ → ℂ) (N : ℕ) : ℝ :=
  ‖w (N - 1)‖ + ∑ j ∈ Finset.range (N - 1), ‖w (j + 1) - w j‖


theorem weighted_sum_le_variation (w f : ℕ → ℂ) (N : ℕ) (M : ℝ)
    (hprefix : ∀ n ≤ N, ‖∑ j ∈ Finset.range n, f j‖ ≤ M) :
    ‖∑ j ∈ Finset.range N, w j * f j‖ ≤ discreteVariation w N * M := by
  have hab := Finset.sum_range_by_parts w f N
  simp only [smul_eq_mul] at hab
  rw [hab]
  calc
    _ ≤ ‖w (N - 1) * ∑ j ∈ Finset.range N, f j‖ +
        ‖∑ j ∈ Finset.range (N - 1), (w (j + 1) - w j) * ∑ i ∈ Finset.range (j + 1), f i‖ :=
      norm_sub_le _ _
    _ ≤ ‖w (N - 1)‖ * M +
        ∑ j ∈ Finset.range (N - 1), ‖w (j + 1) - w j‖ * M := by
      apply add_le_add
      · rw [Complex.norm_mul]
        exact mul_le_mul_of_nonneg_left (hprefix N le_rfl) (norm_nonneg _)
      · apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro j hj
        rw [Complex.norm_mul]
        apply mul_le_mul_of_nonneg_left (hprefix (j + 1) (by
          have hh := Finset.mem_range.mp hj
          omega)) (norm_nonneg _)
    _ = _ := by rw [discreteVariation, ← Finset.sum_mul]; ring


theorem exists_large_prefix_of_weighted_sum (w f : ℕ → ℂ) (N : ℕ) (R : ℝ)
    (hR : 0 < R)
    (hlarge : discreteVariation w N * R < ‖∑ j ∈ Finset.range N, w j * f j‖) :
    ∃ n : ℕ, 0 < n ∧ n ≤ N ∧ R < ‖∑ j ∈ Finset.range n, f j‖ := by
  by_contra hex
  have hprefix : ∀ n ≤ N, ‖∑ j ∈ Finset.range n, f j‖ ≤ R := by
    intro n hn
    by_cases hn0 : n = 0
    · subst n
      simpa only [Finset.range_zero, Finset.sum_empty, norm_zero] using hR.le
    · apply le_of_not_gt
      intro hh
      exact hex ⟨n, Nat.pos_of_ne_zero hn0, hn, hh⟩
  have hb := weighted_sum_le_variation w f N R hprefix
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/MonotoneWeightVariation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem discreteVariation_comp_monotone (Φ : ℝ → ℂ) (u : ℕ → ℝ)
    (lo hi B D : ℝ) (N : ℕ) (hD : 0 ≤ D)
    (hbound : ∀ x, ‖Φ x‖ ≤ B)
    (hlip : ∀ x y, ‖Φ x - Φ y‖ ≤ D * |x - y|)
    (hrange : ∀ j ≤ N - 1, lo ≤ u j ∧ u j ≤ hi)
    (hmono : ∀ j < N - 1, u j ≤ u (j + 1)) :
    discreteVariation (fun j => Φ (u j)) N ≤ B + D * (hi - lo) := by
  have hs : (∑ j ∈ Finset.range (N - 1), ‖Φ (u (j + 1)) - Φ (u j)‖) ≤
      D * (u (N - 1) - u 0) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (N - 1), D * (u (j + 1) - u j) := by
        apply Finset.sum_le_sum
        intro j hj
        simpa only [abs_of_nonneg (sub_nonneg.mpr (hmono j (Finset.mem_range.mp hj)))] using
          hlip (u (j + 1)) (u j)
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_range_sub]
  have hwidth : u (N - 1) - u 0 ≤ hi - lo := by
    have h1 := (hrange (N - 1) le_rfl).2
    have h0 := (hrange 0 (Nat.zero_le _)).1
    linarith
  unfold discreteVariation
  exact add_le_add (hbound _) (hs.trans (mul_le_mul_of_nonneg_left hwidth hD))

def clipRealInterval (lo hi x : ℝ) : ℝ := max lo (min hi x)

theorem clipRealInterval_bounds (lo hi x : ℝ) (h : lo ≤ hi) :
    lo ≤ clipRealInterval lo hi x ∧ clipRealInterval lo hi x ≤ hi := by
  exact ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

theorem clipRealInterval_monotone (lo hi : ℝ) : Monotone (clipRealInterval lo hi) := by
  intro x y hxy
  exact max_le_max le_rfl (min_le_min le_rfl hxy)


theorem compact_weight_clip (Φ : ℝ → ℂ) (lo hi : ℝ) (h : lo ≤ hi)
    (hlo : Φ lo = 0) (hhi : Φ hi = 0)
    (hout : ∀ x, x < lo ∨ hi < x → Φ x = 0) (x : ℝ) :
    Φ (clipRealInterval lo hi x) = Φ x := by
  by_cases hx : x < lo
  · have hclip : clipRealInterval lo hi x = lo := by
      unfold clipRealInterval
      exact max_eq_left ((min_le_right _ _).trans hx.le)
    rw [hclip, hlo, hout x (Or.inl hx)]
  · by_cases hy : hi < x
    · have hclip : clipRealInterval lo hi x = hi := by
        simp only [clipRealInterval, min_eq_left hy.le, max_eq_right h]
      rw [hclip, hhi, hout x (Or.inr hy)]
    · simp only [clipRealInterval, min_eq_right (le_of_not_gt hy),
        max_eq_right (le_of_not_gt hx)]

theorem discreteVariation_comp_compact_monotone (Φ : ℝ → ℂ) (u : ℕ → ℝ)
    (lo hi B D : ℝ) (N : ℕ) (hlohi : lo ≤ hi) (hD : 0 ≤ D)
    (hbound : ∀ x, ‖Φ x‖ ≤ B)
    (hlip : ∀ x y, ‖Φ x - Φ y‖ ≤ D * |x - y|)
    (hlo : Φ lo = 0) (hhi : Φ hi = 0)
    (hout : ∀ x, x < lo ∨ hi < x → Φ x = 0)
    (hmono : ∀ j < N - 1, u j ≤ u (j + 1)) :
    discreteVariation (fun j => Φ (u j)) N ≤ B + D * (hi - lo) := by
  have he : (fun j => Φ (clipRealInterval lo hi (u j))) = fun j => Φ (u j) := by
    funext j
    exact compact_weight_clip Φ lo hi hlohi hlo hhi hout (u j)
  rw [← he]
  apply discreteVariation_comp_monotone Φ _ lo hi B D N hD hbound hlip
  · intro j _
    exact clipRealInterval_bounds lo hi (u j) hlohi
  · intro j hj
    exact clipRealInterval_monotone lo hi (hmono j hj)

theorem discreteVariation_comp_compact_antitone (Φ : ℝ → ℂ) (u : ℕ → ℝ)
    (lo hi B D : ℝ) (N : ℕ) (hlohi : lo ≤ hi) (hD : 0 ≤ D)
    (hbound : ∀ x, ‖Φ x‖ ≤ B)
    (hlip : ∀ x y, ‖Φ x - Φ y‖ ≤ D * |x - y|)
    (hlo : Φ lo = 0) (hhi : Φ hi = 0)
    (hout : ∀ x, x < lo ∨ hi < x → Φ x = 0)
    (hanti : ∀ j < N - 1, u (j + 1) ≤ u j) :
    discreteVariation (fun j => Φ (u j)) N ≤ B + D * (hi - lo) := by
  have hb := discreteVariation_comp_compact_monotone (fun x => Φ (-x)) (fun j => -u j)
    (-hi) (-lo) B D N (neg_le_neg hlohi) hD (fun x => hbound (-x))
    (fun x y => by simpa only [neg_sub_neg, abs_sub_comm] using hlip (-x) (-y))
    (by simpa using hhi) (by simpa using hlo)
    (fun x hx => hout (-x) (by
      rcases hx with hx | hx
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)))
    (fun j hj => neg_le_neg (hanti j hj))
  simpa only [neg_neg, neg_sub_neg] using hb

theorem discreteVariation_comp_monotoneOn (Φ : ℝ → ℂ) (u : ℕ → ℝ)
    (lo hi B D : ℝ) (N : ℕ) (hD : 0 ≤ D)
    (hbound : ∀ x ∈ Set.Icc lo hi, ‖Φ x‖ ≤ B)
    (hlip : ∀ x ∈ Set.Icc lo hi, ∀ y ∈ Set.Icc lo hi,
      ‖Φ x - Φ y‖ ≤ D * |x - y|)
    (hrange : ∀ j ≤ N - 1, u j ∈ Set.Icc lo hi)
    (hmono : ∀ j < N - 1, u j ≤ u (j + 1)) :
    discreteVariation (fun j => Φ (u j)) N ≤ B + D * (hi - lo) := by
  have hs : (∑ j ∈ Finset.range (N - 1), ‖Φ (u (j + 1)) - Φ (u j)‖) ≤
      D * (u (N - 1) - u 0) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (N - 1), D * (u (j + 1) - u j) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        simpa only [abs_of_nonneg (sub_nonneg.mpr (hmono j hj'))] using
          hlip (u (j + 1)) (hrange (j + 1) (by omega)) (u j) (hrange j (by omega))
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_range_sub]
  have hw : u (N - 1) - u 0 ≤ hi - lo := by
    have h1 := (hrange (N - 1) le_rfl).2
    have h0 := (hrange 0 (Nat.zero_le _)).1
    linarith
  exact add_le_add (hbound _ (hrange _ le_rfl))
    (hs.trans (mul_le_mul_of_nonneg_left hw hD))

theorem discreteVariation_comp_antitoneOn (Φ : ℝ → ℂ) (u : ℕ → ℝ)
    (lo hi B D : ℝ) (N : ℕ) (hD : 0 ≤ D)
    (hbound : ∀ x ∈ Set.Icc lo hi, ‖Φ x‖ ≤ B)
    (hlip : ∀ x ∈ Set.Icc lo hi, ∀ y ∈ Set.Icc lo hi,
      ‖Φ x - Φ y‖ ≤ D * |x - y|)
    (hrange : ∀ j ≤ N - 1, u j ∈ Set.Icc lo hi)
    (hanti : ∀ j < N - 1, u (j + 1) ≤ u j) :
    discreteVariation (fun j => Φ (u j)) N ≤ B + D * (hi - lo) := by
  have hs : (∑ j ∈ Finset.range (N - 1), ‖Φ (u (j + 1)) - Φ (u j)‖) ≤
      D * (u 0 - u (N - 1)) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (N - 1), D * (u j - u (j + 1)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have hh := hlip (u (j + 1)) (hrange (j + 1) (by omega)) (u j) (hrange j (by omega))
        rw [abs_of_nonpos (sub_nonpos.mpr (hanti j hj'))] at hh
        convert hh using 1
        ring
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_range_sub']
  have hw : u 0 - u (N - 1) ≤ hi - lo := by
    have h1 := (hrange (N - 1) le_rfl).1
    have h0 := (hrange 0 (Nat.zero_le _)).2
    linarith
  exact add_le_add (hbound _ (hrange _ le_rfl))
    (hs.trans (mul_le_mul_of_nonneg_left hw hD))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/PolynomialRootCells.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def rootCellCode (S : Finset ℝ) (x : ℝ) : S → Ordering :=
  fun r => compare x r.val

theorem rootCellCode_convex (S : Finset ℝ) {x y z : ℝ}
    (hxy : x ≤ y) (hyz : y ≤ z) (hcode : rootCellCode S x = rootCellCode S z) :
    rootCellCode S y = rootCellCode S x := by
  funext r
  have he := congrFun hcode r
  change compare x r.val = compare z r.val at he
  change compare y r.val = compare x r.val
  rcases lt_trichotomy x r.val with hx | hx | hx
  · have hz : z < r.val := compare_lt_iff_lt.mp (he.symm.trans (compare_lt_iff_lt.mpr hx))
    rw [compare_lt_iff_lt.mpr (hyz.trans_lt hz), compare_lt_iff_lt.mpr hx]
  · have hz : z = r.val := compare_eq_iff_eq.mp (he.symm.trans (compare_eq_iff_eq.mpr hx))
    have hy : y = r.val := le_antisymm (hyz.trans_eq hz) (hx ▸ hxy)
    rw [compare_eq_iff_eq.mpr hy, compare_eq_iff_eq.mpr hx]
  · have hy : r.val < y := hx.trans_le hxy
    rw [compare_gt_iff_gt.mpr hy, compare_gt_iff_gt.mpr hx]

theorem rootCellCode_no_root_between (S : Finset ℝ) {x y : ℝ}
    (hxy : x < y) (hcode : rootCellCode S x = rootCellCode S y) :
    ∀ r ∈ S, r ∉ Set.Icc x y := by
  intro r hr hrange
  have he := congrFun hcode ⟨r, hr⟩
  change compare x r = compare y r at he
  rcases lt_or_eq_of_le hrange.1 with hxr | hxr
  · have hyr : y < r := compare_lt_iff_lt.mp (he.symm.trans (compare_lt_iff_lt.mpr hxr))
    linarith [hrange.2]
  · have hyr : y = r := compare_eq_iff_eq.mp (he.symm.trans (compare_eq_iff_eq.mpr hxr))
    linarith

theorem continuous_sign_on_interval (f : ℝ → ℝ) (a b : ℝ)
    (hf : ContinuousOn f (Set.Ioo a b)) (hn : ∀ x ∈ Set.Ioo a b, f x ≠ 0) :
    (∀ x ∈ Set.Ioo a b, 0 ≤ f x) ∨ (∀ x ∈ Set.Ioo a b, f x ≤ 0) := by
  by_cases hpos : ∀ x ∈ Set.Ioo a b, 0 ≤ f x
  · exact Or.inl hpos
  · right
    push Not at hpos
    obtain ⟨x, hx, hfx⟩ := hpos
    intro y hy
    by_contra hfy
    have hfy' : 0 < f y := lt_of_not_ge hfy
    obtain ⟨z, hz, hfz⟩ := isPreconnected_Ioo.intermediate_value hx hy hf
      (show (0 : ℝ) ∈ Set.Icc (f x) (f y) from ⟨hfx.le, hfy'.le⟩)
    exact hn z hz hfz

theorem polynomial_monotoneOn_of_root_cell (P : Polynomial ℝ) (S : Finset ℝ)
    (hroots : ∀ r ∈ P.derivative.roots, r ∈ S) {a b : ℝ}
    (hcode : rootCellCode S a = rootCellCode S b) :
    MonotoneOn P.eval (Set.Icc a b) ∨ AntitoneOn P.eval (Set.Icc a b) := by
  by_cases hd : P.derivative = 0
  · left
    have hp := Polynomial.eq_C_of_derivative_eq_zero hd
    intro x hx y hy hxy
    have hv (t : ℝ) : P.eval t = P.coeff 0 := by
      have hh := congrArg (fun Q : Polynomial ℝ => Q.eval t) hp
      simpa only [Polynomial.eval_C] using hh
    change P.eval x ≤ P.eval y
    rw [hv x, hv y]
  · have hn : ∀ x ∈ Set.Ioo a b, P.derivative.eval x ≠ 0 := by
      intro x hx hz
      have hm : x ∈ P.derivative.roots := (Polynomial.mem_roots hd).mpr hz
      exact rootCellCode_no_root_between S (hx.1.trans hx.2) hcode x (hroots x hm)
        ⟨hx.1.le, hx.2.le⟩
    rcases continuous_sign_on_interval P.derivative.eval a b
        P.derivative.continuous.continuousOn hn with hpos | hneg
    · left
      apply monotoneOn_of_deriv_nonneg (convex_Icc a b) P.continuous.continuousOn
        P.differentiable.differentiableOn
      intro x hx
      rw [interior_Icc] at hx
      simpa only [P.deriv] using hpos x hx
    · right
      apply antitoneOn_of_deriv_nonpos (convex_Icc a b) P.continuous.continuousOn
        P.differentiable.differentiableOn
      intro x hx
      rw [interior_Icc] at hx
      simpa only [P.deriv] using hneg x hx


theorem rootCellCode_card (S : Finset ℝ) :
    Fintype.card (S → Ordering) = 3 ^ S.card := by
  have ho : Fintype.card Ordering = 3 := by decide
  simp [ho]

noncomputable def polynomialRootCuts {I : Type*} [Fintype I]
    (P : I → Polynomial ℝ) : Finset ℝ :=
  Finset.univ.biUnion (fun i => (P i).roots.toFinset)

theorem polynomialRootCuts_card {I : Type*} [Fintype I] (P : I → Polynomial ℝ) :
    (polynomialRootCuts P).card ≤ ∑ i, (P i).natDegree := by
  apply (Finset.card_biUnion_le).trans
  apply Finset.sum_le_sum
  intro i _
  exact (P i).roots.toFinset_card_le.trans (P i).card_roots'

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/PublishedBonami.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def rademacherMonomial {P : Finset ℕ} (Q : Finset P) (ε : P → Bool) : ℝ :=
  ∏ p ∈ Q, if ε p then 1 else -1

def PublishedBonamiBound : Prop :=
  ∀ (P : Finset ℕ) (l : ℕ), 0 < l → ∀ a : Finset P → ℝ,
    (Fintype.card (P → Bool) : ℝ)⁻¹ *
      ∑ ε : P → Bool, |∑ Q : Finset P, a Q * rademacherMonomial Q ε| ^ (2 * l) ≤
      (∑ Q : Finset P, ((2 * l - 1 : ℕ) : ℝ) ^ Q.card * (a Q) ^ 2) ^ l

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/ProductWeightVariation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem discreteVariation_mul (f g : ℕ → ℂ) (B D : ℝ) (N : ℕ)
    (hD : 0 ≤ D) (hf : ∀ j, ‖f j‖ ≤ B) (hg : ∀ j, ‖g j‖ ≤ D) :
    discreteVariation (fun j => f j * g j) N ≤
      B * discreteVariation g N + D * discreteVariation f N := by
  have hend : ‖f (N - 1) * g (N - 1)‖ ≤ B * ‖g (N - 1)‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hf _) (norm_nonneg _)
  have hstep (j : ℕ) : ‖f (j + 1) * g (j + 1) - f j * g j‖ ≤
      B * ‖g (j + 1) - g j‖ + D * ‖f (j + 1) - f j‖ := by
    rw [show f (j + 1) * g (j + 1) - f j * g j =
      f (j + 1) * (g (j + 1) - g j) + (f (j + 1) - f j) * g j by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right (hf _) (norm_nonneg _)
    · simpa only [mul_comm D] using mul_le_mul_of_nonneg_left (hg _) (norm_nonneg _)
  have hs := Finset.sum_le_sum (s := Finset.range (N - 1)) (fun j _ => hstep j)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  unfold discreteVariation
  nlinarith [mul_nonneg hD (norm_nonneg (f (N - 1)))]

theorem discreteVariation_prod (n : ℕ) (f : Fin n → ℕ → ℂ) (B V : Fin n → ℝ) (N : ℕ)
    (hB : ∀ i, 0 ≤ B i) (hV : ∀ i, 0 ≤ V i)
    (hf : ∀ i j, ‖f i j‖ ≤ B i) (hv : ∀ i, discreteVariation (f i) N ≤ V i) :
    discreteVariation (fun j => ∏ i, f i j) N ≤ ∏ i, (B i + V i) := by
  induction n with
  | zero => simp [discreteVariation]
  | succ n ih =>
    let g : ℕ → ℂ := fun j => ∏ i : Fin n, f i.succ j
    let C : ℝ := ∏ i : Fin n, B i.succ
    let E : ℝ := ∏ i : Fin n, (B i.succ + V i.succ)
    have hC : 0 ≤ C := Finset.prod_nonneg fun i _ => hB i.succ
    have hg (j : ℕ) : ‖g j‖ ≤ C := by
      change ‖∏ i : Fin n, f i.succ j‖ ≤ C
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hf i.succ j)
    have hCE : C ≤ E := Finset.prod_le_prod₀ (fun i _ => hB i.succ)
      (fun i _ => le_add_of_nonneg_right (hV i.succ))
    have hvg : discreteVariation g N ≤ E := ih (fun i => f i.succ) (fun i => B i.succ)
      (fun i => V i.succ) (fun i => hB i.succ) (fun i => hV i.succ)
      (fun i => hf i.succ) (fun i => hv i.succ)
    have hp : (fun j => ∏ i, f i j) = fun j => f 0 j * g j := by
      funext j
      exact Fin.prod_univ_succ _
    rw [hp, Fin.prod_univ_succ]
    apply (discreteVariation_mul (f 0) g (B 0) C N hC (hf 0) hg).trans
    calc
      _ ≤ B 0 * E + C * V 0 := add_le_add
        (mul_le_mul_of_nonneg_left hvg (hB 0)) (mul_le_mul_of_nonneg_left (hv 0) hC)
      _ ≤ B 0 * E + E * V 0 := add_le_add le_rfl (mul_le_mul_of_nonneg_right hCE (hV 0))
      _ = _ := by change B 0 * E + E * V 0 = (B 0 + V 0) * E; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SignedFrequencySum.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem natAbs_fiber_card_le_two (S : Finset ℤ) (a : ℕ) :
    (S.filter fun s => s.natAbs = a).card ≤ 2 := by
  have hsub : (S.filter fun s => s.natAbs = a) ⊆ {(a : ℤ), -(a : ℤ)} := by
    intro s hs
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (Int.natAbs_eq_iff.mp (Finset.mem_filter.mp hs).2)
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_insert_le _ _).trans_eq (by simp))

theorem sum_signed_magnitudes_le (S : Finset ℤ) (N : ℕ)
    (hS : ∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ N)
    (F : ℕ → ℝ) (hF : ∀ a ∈ Finset.Icc 1 N, 0 ≤ F a) :
    (∑ s ∈ S, F s.natAbs) ≤ 2 * ∑ a ∈ Finset.Icc 1 N, F a := by
  have hmem (s : ℤ) (hs : s ∈ S) : s.natAbs ∈ Finset.Icc 1 N :=
    Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr
      (Int.natAbs_ne_zero.mpr (hS s hs).1), (hS s hs).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmem (fun s => F s.natAbs)]
  calc
    _ ≤ ∑ a ∈ Finset.Icc 1 N, 2 * F a := by
      apply Finset.sum_le_sum
      intro a ha
      have heq : (∑ s ∈ S.filter (fun s => s.natAbs = a), F s.natAbs) =
          ((S.filter (fun s => s.natAbs = a)).card : ℝ) * F a := by
        calc
          _ = ∑ _s ∈ S.filter (fun s => s.natAbs = a), F a :=
            Finset.sum_congr rfl fun _ hs => congrArg F (Finset.mem_filter.mp hs).2
          _ = _ := by simp
      rw [heq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast natAbs_fiber_card_le_two S a) (hF a ha)
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem signed_reducedFrequency_lcm_sum_le (S T : Finset ℤ) (N g h : ℕ)
    (hS : ∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ N)
    (hT : ∀ t ∈ T, t ≠ 0 ∧ t.natAbs ≤ N) (hg : g ≠ 0) (hh : h ≠ 0) :
    (∑ s ∈ S, ∑ t ∈ T,
      (((reducedFrequency g s.natAbs).lcm (reducedFrequency h t.natAbs) : ℕ) : ℝ)⁻¹) ≤
      4 * (g.divisors.card : ℝ) * h.divisors.card * (1 + Real.log N) ^ 3 := by
  calc
    _ ≤ 2 * ∑ a ∈ Finset.Icc 1 N, ∑ t ∈ T,
        (((reducedFrequency g a).lcm (reducedFrequency h t.natAbs) : ℕ) : ℝ)⁻¹ :=
      sum_signed_magnitudes_le S N hS _ (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
    _ ≤ 2 * ∑ a ∈ Finset.Icc 1 N, 2 * ∑ b ∈ Finset.Icc 1 N,
        (((reducedFrequency g a).lcm (reducedFrequency h b) : ℕ) : ℝ)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro a _
      exact sum_signed_magnitudes_le T N hT
        (fun b => (((reducedFrequency g a).lcm (reducedFrequency h b) : ℕ) : ℝ)⁻¹)
        (fun _ _ => by positivity)
    _ = 4 * (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
        (((reducedFrequency g a).lcm (reducedFrequency h b) : ℕ) : ℝ)⁻¹) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ _ := by
      have hbound := mul_le_mul_of_nonneg_left (reducedFrequency_lcm_sum_le N g h hg hh)
        (show (0 : ℝ) ≤ 4 by norm_num)
      convert hbound using 1
      ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CycleCoefficient.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem cycleCoefficient_sum_le {G I : Type*} [CommGroup G] [Fintype G] [Fintype I]
    [DecidableEq G] [DecidableEq I]
    (b₀ : G → ℝ) (b : I → G → ℝ) (S : ℝ)
    (h₀ : ∀ a, b₀ a ≤ S) (hb : ∀ i a, 0 ≤ b i a) :
    (∑ f : I → G, ∑ a : G,
      if a * (∏ i, f i) = 1 then b₀ a * (∏ i, b i (f i)) else 0) ≤
        S * ∏ i, ∑ a : G, b i a := by
  classical
  have hinner (f : I → G) :
      (∑ a : G, if a * (∏ i, f i) = 1 then b₀ a * (∏ i, b i (f i)) else 0) =
        b₀ (∏ i, f i)⁻¹ * (∏ i, b i (f i)) := by
    simp only [mul_eq_one_iff_eq_inv]
    simp
  simp_rw [hinner]
  calc
    _ ≤ ∑ f : I → G, S * (∏ i, b i (f i)) := by
      apply Finset.sum_le_sum
      intro f _
      exact mul_le_mul_of_nonneg_right (h₀ _) (Finset.prod_nonneg (fun i _ => hb i _))
    _ = S * ∏ i, ∑ a : G, b i a := by
      rw [← Finset.mul_sum, Fintype.prod_sum]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SkewKernelSquare.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

section
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]

 theorem skew_kernel_square_entry (h k : ι → ι → K)
    (hdiag : ∀ i, h i i = 0) (kdiag : ∀ i, k i i = 0)
    (kskew : ∀ i j, k i j = -k j i)
    (htriple : ∀ r s t, r ≠ s → r ≠ t → s ≠ t →
      h r s * h r t = h s t * (k r s - k r t)) (s t : ι) :
    (∑ r, h r s * h r t) =
      (if s = t then ∑ r, h r s ^ 2 else 0) +
        h s t * ((∑ r, k r s) - ∑ r, k r t) + 2 * h s t * k s t := by
  by_cases hst : s = t
  · subst t
    simp [hdiag, sq]
  · have he (r : ι) : h r s * h r t = h s t * (k r s - k r t) +
        (if r = s then h s t * k s t else 0) +
        (if r = t then h s t * k s t else 0) := by
      by_cases hrs : r = s
      · subst r
        simp [hdiag, kdiag, hst]
      · by_cases hrt : r = t
        · subst r
          rw [hdiag, kdiag, kskew t s]
          simp only [hrs, ↓reduceIte]
          ring
        · simp only [hrs, hrt, ↓reduceIte, add_zero]
          exact htriple r s t hrs hrt hst
    simp_rw [he]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [hst, ↓reduceIte, zero_add, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring

end

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseKernelNumerics.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann


theorem sparse_kernel_numeric_margin (p ε s U : ℝ) (hp : 100 ≤ p)
    (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 1000000)
    (hs : s ≤ 1 - (17 / 10) * (1 - ε ^ 2) / p + (289 / 100) * ε / p)
    (hU : 1 - 4 * ε / p ≤ U) :
    s + 20 * (6 * ε / Real.sqrt p) ^ 2 ≤ U * (1 - (8 / 5) / p) := by
  have hp0 : 0 < p := by linarith
  have hsq : ε ^ 2 ≤ ε := by nlinarith
  have hbudget : (17 / 10 + 720) * ε ^ 2 + (289 / 100) * ε ≤ (1 / 100 : ℝ) := by
    nlinarith
  have hscale : 20 * (6 * ε / Real.sqrt p) ^ 2 = 720 * ε ^ 2 / p := by
    rw [div_pow, Real.sq_sqrt hp0.le]
    ring
  have hleft : s + 720 * ε ^ 2 / p ≤ 1 - (169 / 100) / p := by
    have hm := mul_le_mul_of_nonneg_right hs hp0.le
    simp only [add_mul, sub_mul, one_mul, div_mul_cancel₀ _ hp0.ne'] at hm
    apply (mul_le_mul_iff_of_pos_right hp0).mp
    simp only [add_mul, sub_mul, one_mul, div_mul_cancel₀ _ hp0.ne']
    nlinarith
  have hf : 0 ≤ 1 - (8 / 5) / p := by
    have hh : (8 / 5 : ℝ) / p ≤ 1 := (div_le_one hp0).mpr (by linarith)
    linarith
  rw [hscale]
  apply hleft.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hU hf)
  have hsmall : 4 * ε ≤ (1 / 100 : ℝ) := by linarith
  have hmain : 1 - (169 / 100) / p ≤ 1 - ((8 / 5) + 4 * ε) / p := by
    have hn : (8 / 5) + 4 * ε ≤ (169 / 100 : ℝ) := by linarith
    exact sub_le_sub_left ((div_le_div_iff_of_pos_right hp0).mpr hn) 1
  apply hmain.trans
  have hpos : 0 ≤ (4 * ε / p) * ((8 / 5) / p) := by positivity
  calc
    _ = (1 - 4 * ε / p) * (1 - (8 / 5) / p) -
        (4 * ε / p) * ((8 / 5) / p) := by rw [add_div]; ring
    _ ≤ _ := sub_le_self _ hpos

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseScalarNorm.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem sparse_scalar_norm_bounds (p ε a : ℝ) (b : ℂ) (hp : 100 ≤ p)
    (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 1000000)
    (ha0 : -(17 / 20) / p ≤ a)
    (ha1 : a ≤ -(17 / 20) * (1 - ε ^ 2) / p)
    (hb : ‖b‖ ≤ (289 / 100) * ε / p) :
    (19 / 20 : ℝ) ≤ ‖((1 + 2 * a : ℝ) : ℂ) + b‖ ∧
      ‖((1 + 2 * a : ℝ) : ℂ) + b‖ ≤
        1 - (17 / 10) * (1 - ε ^ 2) / p + (289 / 100) * ε / p := by
  have hp0 : 0 < p := by linarith
  have hsmall : ((17 / 10) + (289 / 100) * ε) / p ≤ (1 / 20 : ℝ) := by
    apply (div_le_iff₀ hp0).mpr
    linarith
  have hbase : 0 ≤ 1 + 2 * a := by
    have he : 2 * (-(17 / 20) / p) = -(17 / 10) / p := by ring
    have hdiv : (17 / 10) / p ≤ (1 / 20 : ℝ) := by
      apply le_trans _ hsmall
      apply (div_le_div_iff_of_pos_right hp0).mpr
      linarith
    have hh := mul_le_mul_of_nonneg_left ha0 (by norm_num : (0 : ℝ) ≤ 2)
    rw [he] at hh
    simp only [neg_div] at hh
    linarith
  have hnorm : ‖((1 + 2 * a : ℝ) : ℂ)‖ = 1 + 2 * a := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hbase]
  constructor
  · have hh := norm_add_le (((1 + 2 * a : ℝ) : ℂ) + b) (-b)
    simp only [add_neg_cancel_right, norm_neg, hnorm] at hh
    have he : 2 * (-(17 / 20) / p) = -(17 / 10) / p := by ring
    have hx := mul_le_mul_of_nonneg_left ha0 (by norm_num : (0 : ℝ) ≤ 2)
    rw [he] at hx
    simp only [neg_div] at hx
    rw [add_div] at hsmall
    linarith
  · have hh := norm_add_le (((1 + 2 * a : ℝ) : ℂ)) b
    rw [hnorm] at hh
    have he : 2 * (-(17 / 20) * (1 - ε ^ 2) / p) =
        -(17 / 10) * (1 - ε ^ 2) / p := by ring
    have hx := mul_le_mul_of_nonneg_left ha1 (by norm_num : (0 : ℝ) ≤ 2)
    rw [he] at hx
    simp only [neg_mul, neg_div] at hx
    linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/RepeatedPrimePeriod.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def sampledPrimeSet {I : Type*} [Fintype I] (p : I → ℕ) : Finset ℕ :=
  Finset.univ.image p

noncomputable def primeSlotCount {I : Type*} [Fintype I] (p : I → ℕ) (q : ℕ) : ℕ :=
  (Finset.univ.filter (fun i => p i = q)).card

theorem primeSlotCount_pos {I : Type*} [Fintype I] (p : I → ℕ) {q : ℕ}
    (hq : q ∈ sampledPrimeSet p) : 0 < primeSlotCount p q := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hq
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

theorem primeSlotCount_sum {I : Type*} [Fintype I] (p : I → ℕ) :
    (∑ q ∈ sampledPrimeSet p, primeSlotCount p q) = Fintype.card I := by
  simpa only [primeSlotCount, Finset.card_univ] using
    (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := sampledPrimeSet p)
      (f := p) (fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩)).symm

theorem formal_prime_product {I : Type*} [Fintype I] (p : I → ℕ) :
    (∏ i, p i) = ∏ q ∈ sampledPrimeSet p, q ^ primeSlotCount p q := by
  simpa only [primeSlotCount, Finset.prod_const] using
    (Finset.prod_fiberwise_of_maps_to' (s := Finset.univ) (t := sampledPrimeSet p)
      (g := p) (fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩) (fun q => q)).symm

theorem all_multiple_prime_count {I : Type*} [Fintype I] (p : I → ℕ)
    (hm : ∀ q ∈ sampledPrimeSet p, 2 ≤ primeSlotCount p q) :
    2 * (sampledPrimeSet p).card ≤ Fintype.card I := by
  have h := Finset.sum_le_sum hm
  simpa only [Finset.sum_const, smul_eq_mul, primeSlotCount_sum, mul_comm] using h


theorem repeated_prime_period_bound {I : Type*} [Fintype I] (p : I → ℕ)
    (hp : ∀ i, 1 ≤ p i) {q : ℕ} (hq : q ∈ sampledPrimeSet p)
    (hm : 2 ≤ primeSlotCount p q) :
    q * (∏ r ∈ sampledPrimeSet p, r) ≤ ∏ i, p i := by
  have hr1 (r : ℕ) (hr : r ∈ sampledPrimeSet p) : 1 ≤ r := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
    exact hp i
  have hbase (r : ℕ) (hr : r ∈ (sampledPrimeSet p).erase q) :
      r ≤ r ^ primeSlotCount p r := by
    simpa only [pow_one] using Nat.pow_le_pow_right (hr1 r (Finset.mem_of_mem_erase hr))
      (primeSlotCount_pos p (Finset.mem_of_mem_erase hr))
  rw [formal_prime_product, ← Finset.mul_prod_erase (sampledPrimeSet p) (fun r => r) hq,
    ← Finset.mul_prod_erase (sampledPrimeSet p) (fun r => r ^ primeSlotCount p r) hq]
  calc
    q * (q * ∏ r ∈ (sampledPrimeSet p).erase q, r) =
        q ^ 2 * ∏ r ∈ (sampledPrimeSet p).erase q, r := by ring
    _ ≤ q ^ primeSlotCount p q * ∏ r ∈ (sampledPrimeSet p).erase q, r ^ primeSlotCount p r :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (hr1 q hq) hm) (Finset.prod_le_prod hbase)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterRootNumberBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex
open scoped BigOperators Classical


theorem PrimitiveComplexCharacter.rootNumber_norm_le (χ : PrimitiveComplexCharacter) :
    ‖@DirichletCharacter.rootNumber χ.modulus ⟨χ.positive.ne'⟩ χ.character‖ ≤ χ.modulus := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  have hG : ‖gaussSum χ.character ZMod.stdAddChar‖ ≤ (χ.modulus : ℝ) := by
    unfold gaussSum
    calc
      _ ≤ ∑ x : ZMod χ.modulus, ‖χ.character x * ZMod.stdAddChar x‖ := norm_sum_le _ _
      _ ≤ ∑ _x : ZMod χ.modulus, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro x _
        have hnorm : ‖ZMod.stdAddChar x‖ = 1 := by simp [ZMod.stdAddChar_apply]
        rw [norm_mul, hnorm, mul_one]
        exact χ.character.norm_le_one x
      _ = _ := by simp
  have hq : 1 ≤ (χ.modulus : ℝ) := by exact_mod_cast χ.positive
  have hp : 1 ≤ ‖(χ.modulus : ℂ) ^ (1 / 2 : ℂ)‖ := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    apply Real.one_le_rpow hq
    norm_num
  simp only [DirichletCharacter.rootNumber, norm_div, norm_pow, norm_I, one_pow, div_one]
  apply (div_le_iff₀ (by linarith : 0 < ‖(χ.modulus : ℂ) ^ (1 / 2 : ℂ)‖)).mpr
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterRootNumberUnit.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex
open scoped Classical

 theorem PrimitiveComplexCharacter.rootNumber_norm_eq_one (χ : PrimitiveComplexCharacter) :
    ‖@DirichletCharacter.rootNumber χ.modulus ⟨χ.positive.ne'⟩ χ.character‖ = 1 := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  have hq : (0 : ℝ) < χ.modulus := by exact_mod_cast χ.positive
  have hn : ‖(χ.modulus : ℂ) ^ (1 / 2 : ℂ)‖ = Real.sqrt χ.modulus := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq]
    norm_num only [div_ofNat_re, one_re]
    exact (Real.sqrt_eq_rpow _).symm
  have hG : ‖gaussSum χ.character ZMod.stdAddChar‖ = Real.sqrt χ.modulus := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [primitive_gauss_norm_sq χ.character χ.primitive, Real.sq_sqrt hq.le]
  simp only [DirichletCharacter.rootNumber, norm_div, norm_pow, norm_I, one_pow, div_one, hn, hG]
  exact div_self (Real.sqrt_pos.mpr hq).ne'

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseCoverageContradiction.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann

 theorem coverage_energy_size_bound (S c U X α T r D m : ℝ)
    (_hS : 0 ≤ S) (hc : 0 ≤ c) (hU : 0 ≤ U) (hX : 0 ≤ X) (_hα : 0 ≤ α)
    (hT : 0 ≤ T) (hr : 0 ≤ r) (_hD : 0 ≤ D)
    (hcover : c * U * X ≤ T * S)
    (henergy : α ^ 2 * S ^ 2 ≤ r ^ 2 * D ^ 2 * m)
    (hsize : α ^ 2 * m ≤ D ^ 2) :
    c * U * X * α ^ 2 ≤ T * r * D ^ 2 := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  calc
    (c * U * X * α ^ 2) ^ 2 ≤ (T * S * α ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right hcover (sq_nonneg _)) 2
    _ = T ^ 2 * α ^ 2 * (α ^ 2 * S ^ 2) := by ring
    _ ≤ T ^ 2 * α ^ 2 * (r ^ 2 * D ^ 2 * m) :=
      mul_le_mul_of_nonneg_left henergy (by positivity)
    _ = T ^ 2 * r ^ 2 * D ^ 2 * (α ^ 2 * m) := by ring
    _ ≤ T ^ 2 * r ^ 2 * D ^ 2 * D ^ 2 :=
      mul_le_mul_of_nonneg_left hsize (by positivity)
    _ = (T * r * D ^ 2) ^ 2 := by ring

open Filter

theorem eventual_sparse_coverage_margin (c : ℝ) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop,
      18432 * Real.exp (L - (8 / 5 : ℝ) * ((17 / 25 : ℝ) * L) +
        2 * L ^ (3 / 4 : ℝ)) < c := by
  have hs := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).eventually_le_const
    (show (0 : ℝ) < 11 / 500 by norm_num)
  have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (show (0 : ℝ) < 11 / 250 by norm_num))).eventually_lt_const
      (show 0 < c / 18432 by positivity)
  filter_upwards [hs, he, eventually_ge_atTop (1 : ℝ)] with L hsmall hexp hL
  have hLp : 0 < L := by linarith
  have hpow : L ^ (3 / 4 : ℝ) = L * L ^ (-(1 / 4 : ℝ)) := by
    nth_rw 2 [← Real.rpow_one L]
    rw [← Real.rpow_add hLp]
    norm_num
  have hm := mul_le_mul_of_nonneg_left hsmall hLp.le
  have hbound : L - (8 / 5 : ℝ) * ((17 / 25 : ℝ) * L) + 2 * L ^ (3 / 4 : ℝ) ≤
      -(11 / 250 : ℝ) * L := by
    rw [hpow]
    linarith
  calc
    _ ≤ 18432 * Real.exp (-(11 / 250 : ℝ) * L) := by
      gcongr
    _ < c := by
      have hh := mul_lt_mul_of_pos_left hexp (show (0 : ℝ) < 18432 by norm_num)
      simpa only [Function.comp_apply, id_eq, neg_mul, mul_div_cancel₀ _ (by norm_num : (18432 : ℝ) ≠ 0)] using hh

end Ostmann

end OAI

end
