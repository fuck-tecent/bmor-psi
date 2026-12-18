import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterInstances
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DiagonalTransfer
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SquareCharacterMass
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Group
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.Coset.Card
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteSeparatedHeight
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Perm
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Logic.Equiv.Prod
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LeafFrequencyBudget
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.Setoid.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/IndependentCoordinate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem productPrior_insertNth {A : Type*} {n : ℕ}
    (μ : Fin (n + 1) → A → ℝ) (i : Fin (n + 1)) (a : A) (x : Fin n → A) :
    productPrior μ (i.insertNth a x) = μ i a * productPrior (fun j => μ (i.succAbove j)) x := by
  unfold productPrior
  rw [Fin.prod_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

theorem sum_productPrior_insertNth {A : Type*} [Fintype A] {n : ℕ}
    (μ : Fin (n + 1) → A → ℝ) (i : Fin (n + 1)) (f : (Fin (n + 1) → A) → ℝ) :
    (∑ v, productPrior μ v * f v) =
      ∑ x : Fin n → A, productPrior (fun j => μ (i.succAbove j)) x *
        ∑ a : A, μ i a * f (i.insertNth a x) := by
  have h := (Fin.insertNthEquiv (fun _ : Fin (n + 1) => A) i).sum_comp
    (fun v => productPrior μ v * f v)
  rw [← h, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change productPrior μ (i.insertNth a x) * f (i.insertNth a x) = _
  rw [productPrior_insertNth]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/BottomPairCoordinates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

variable {K : Type*} [Field K]

def ValidPairCoordinates (K : Type*) [Field K] :=
  {dt : K × K // dt.1 ≠ 0 ∧ dt.2 ≠ 0 ∧ dt.2 ≠ 1}

def DistinctNonzeroPair (K : Type*) [Field K] :=
  {xz : K × K // xz.1 ≠ 0 ∧ xz.2 ≠ 0 ∧ xz.1 ≠ xz.2}

theorem pair_coordinate_difference (d t : K) (ht : t ≠ 1) :
    d * t / (t - 1) - d / (t - 1) = d := by
  have hden : t - 1 ≠ 0 := sub_ne_zero.mpr ht
  field_simp

theorem pair_coordinate_ratio (d t : K) (hd : d ≠ 0) (ht : t ≠ 1) :
    (d * t / (t - 1)) / (d / (t - 1)) = t := by
  have hden : t - 1 ≠ 0 := sub_ne_zero.mpr ht
  field_simp

theorem pair_coordinates_reconstruct (x z : K) (hz : z ≠ 0) (hxz : x ≠ z) :
    ((x - z) * (x / z) / (x / z - 1), (x - z) / (x / z - 1)) = (x, z) := by
  have hden : x / z - 1 ≠ 0 := by
    intro h
    have : x / z = 1 := sub_eq_zero.mp h
    exact hxz ((div_eq_one_iff_eq hz).mp this)
  have hsub : x - z ≠ 0 := sub_ne_zero.mpr hxz
  apply Prod.ext <;> dsimp
  · field_simp [hsub]
  · field_simp [hsub]


noncomputable def pairCoordinatesEquiv (K : Type*) [Field K] :
    ValidPairCoordinates K ≃ DistinctNonzeroPair K where
  toFun dt := ⟨(dt.1.1 * dt.1.2 / (dt.1.2 - 1), dt.1.1 / (dt.1.2 - 1)), by
    have hd := dt.2.1
    have ht := dt.2.2.1
    have hden := sub_ne_zero.mpr dt.2.2.2
    refine ⟨div_ne_zero (mul_ne_zero hd ht) hden, div_ne_zero hd hden, ?_⟩
    intro heq
    dsimp only at heq
    have hdifference := pair_coordinate_difference dt.1.1 dt.1.2 dt.2.2.2
    rw [heq, sub_self] at hdifference
    exact hd hdifference.symm⟩
  invFun xz := ⟨(xz.1.1 - xz.1.2, xz.1.1 / xz.1.2), by
    refine ⟨sub_ne_zero.mpr xz.2.2.2, div_ne_zero xz.2.1 xz.2.2.1, ?_⟩
    intro heq
    exact xz.2.2.2 ((div_eq_one_iff_eq xz.2.2.1).mp heq)⟩
  left_inv dt := by
    apply Subtype.ext
    exact Prod.ext (pair_coordinate_difference dt.1.1 dt.1.2 dt.2.2.2)
      (pair_coordinate_ratio dt.1.1 dt.1.2 dt.2.1 dt.2.2.2)
  right_inv xz := by
    apply Subtype.ext
    exact pair_coordinates_reconstruct xz.1.1 xz.1.2 xz.2.2.1 xz.2.2.2

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/ReciprocalCoordinates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

variable {K : Type*} [Field K]

def reciprocalCoordinates (lam : K) : K ≃ K where
  toFun d := lam - d⁻¹
  invFun r := (lam - r)⁻¹
  left_inv d := by simp
  right_inv r := by simp

theorem reciprocal_right_argument (lam d : K) (hd : d ≠ 0) :
    (d / (lam * d - 1))⁻¹ = lam - d⁻¹ := by
  rw [inv_div]
  field_simp

theorem reciprocal_left_argument (lam d : K) (hlam : lam ≠ 0) (hd : d ≠ 0) :
    (d * (lam * d) / (lam * d - 1))⁻¹ =
      (lam - d⁻¹) - (lam - d⁻¹) ^ 2 / lam := by
  rw [inv_div]
  field_simp
  ring

theorem reciprocal_coordinate_eq_zero (lam d : K) (hd : d ≠ 0) :
    lam - d⁻¹ = 0 ↔ lam * d = 1 := by
  rw [sub_eq_zero]
  constructor
  · intro h
    rw [h, inv_mul_cancel₀ hd]
  · intro h
    exact mul_right_cancel₀ hd (by simpa only [inv_mul_cancel₀ hd] using h)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/ReciprocalPair.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

noncomputable def fieldBottomPair {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (d t : ZMod p) : ℂ :=
  g (d * t / (t - 1)) * conj (g (d / (t - 1)))

theorem reciprocalTwist_pair_identity {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (η : MulChar (ZMod p) ℂ) (a : ZMod p)
    (lam : (ZMod p)ˣ) (d x z : ZMod p) (hz : z ≠ 0)
    (hx : x = (lam : ZMod p) * d * z) (hdiff : x - z = d) :
    conj (η lam) * (conj (reciprocalTwist g η a z⁻¹) * reciprocalTwist g η a x⁻¹) =
      g x * conj (g z) * η d * ZMod.stdAddChar (-(a * d)) := by
  have hchar : η x = η lam * η d * η z := by rw [hx, map_mul, map_mul]
  have hphase : ZMod.stdAddChar (-(a * x)) =
      ZMod.stdAddChar (-(a * d)) * ZMod.stdAddChar (-(a * z)) := by
    rw [show -(a * x) = -(a * d) + -(a * z) by rw [← hdiff]; ring,
      AddChar.map_add_eq_mul]
  have hnlam : ‖η lam‖ = 1 := norm_mulChar_unit η lam
  have hnz : ‖η z‖ = 1 := norm_mulChar_unit η (Units.mk0 z hz)
  have hne : ‖ZMod.stdAddChar (-(a * z))‖ = 1 := by simp [ZMod.stdAddChar_apply]
  calc
    _ = (g x * conj (g z) * η d * ZMod.stdAddChar (-(a * d))) *
        (conj (η lam) * η lam) * (conj (η z) * η z) *
        (conj (ZMod.stdAddChar (-(a * z))) * ZMod.stdAddChar (-(a * z))) := by
      simp only [reciprocalTwist, inv_inv, hchar, hphase, map_mul]
      ring
    _ = _ := by rw [Complex.conj_mul', Complex.conj_mul', Complex.conj_mul', hnlam, hnz, hne]; norm_num

theorem reciprocal_diagonal_pair {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (hg : g 0 = 0) (η : MulChar (ZMod p) ℂ)
    (a : ZMod p) (lam : (ZMod p)ˣ) (d : ZMod p) :
    fieldBottomPair g d ((lam : ZMod p) * d) * η d * ZMod.stdAddChar (-(a * d)) =
      conj (η lam) *
        (conj (reciprocalTwist g η a ((lam : ZMod p) - d⁻¹)) *
          reciprocalTwist g η a
            (((lam : ZMod p) - d⁻¹) - ((lam : ZMod p) - d⁻¹) ^ 2 / (lam : ZMod p))) := by
  by_cases hd : d = 0
  · subst d
    have hgen : (lam : ZMod p) - (lam : ZMod p) ^ 2 / (lam : ZMod p) = 0 := by
      field_simp
      ring
    simp only [fieldBottomPair, mul_zero, zero_sub, zero_div, hg, zero_mul, inv_zero,
      sub_zero, hgen, reciprocalTwist_zero g hg, mul_zero]
  · by_cases hsing : (lam : ZMod p) * d = 1
    · have hr : (lam : ZMod p) - d⁻¹ = 0 := (reciprocal_coordinate_eq_zero _ _ hd).mpr hsing
      simp only [fieldBottomPair, hsing, sub_self, div_zero, hg, zero_mul, hr,
        reciprocalTwist_zero g hg, map_zero, mul_zero]
    · let x := d * ((lam : ZMod p) * d) / ((lam : ZMod p) * d - 1)
      let z := d / ((lam : ZMod p) * d - 1)
      have hz : z ≠ 0 := div_ne_zero hd (sub_ne_zero.mpr hsing)
      have hx : x = (lam : ZMod p) * d * z := by dsimp [x, z]; ring
      have hdiff : x - z = d := pair_coordinate_difference d ((lam : ZMod p) * d) hsing
      have hr : z⁻¹ = (lam : ZMod p) - d⁻¹ := reciprocal_right_argument _ _ hd
      have hq : x⁻¹ = ((lam : ZMod p) - d⁻¹) -
          ((lam : ZMod p) - d⁻¹) ^ 2 / (lam : ZMod p) :=
        reciprocal_left_argument _ _ (Units.ne_zero lam) hd
      simpa only [fieldBottomPair, x, z, hr, hq] using
        (reciprocalTwist_pair_identity g η a lam d x z hz hx hdiff).symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/QuartetPairMajorant.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

open scoped OAI.Ostmann.CharacterInstances

noncomputable def differenceMajorant {p : ℕ} [Fact p.Prime]
    (f g : ZMod p → ℝ) (y : ZMod p) : ℝ :=
  (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * differenceMoment f g y

theorem mean_differenceMajorant_le {p : ℕ} [Fact p.Prime]
    (f g : ZMod p → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    (∑ y : (ZMod p)ˣ, differenceMajorant f g y) / (Fintype.card (ZMod p)ˣ : ℝ) ≤
      ((∑ x : ZMod p, f x) / (Fintype.card (ZMod p)ˣ : ℝ)) *
        ((∑ x : ZMod p, g x) / (Fintype.card (ZMod p)ˣ : ℝ)) := by
  have hU : (Fintype.card (ZMod p)ˣ : ℝ) = (p : ℝ) - 1 := by
    rw [ZMod.card_units, Nat.cast_sub (Fact.out : p.Prime).one_lt.le, Nat.cast_one]
  have h := mean_units_differenceMoment_le f g hf hg
  simp only [differenceMajorant, ← Finset.mul_sum, hU]
  convert h using 1
  ring

noncomputable def samePairMajorant {p : ℕ} [Fact p.Prime]
    (F : MulChar (ZMod p) ℂ → ZMod p → ℝ) (R : ZMod p → ℝ)
    (ρ : MulChar (ZMod p) ℂ) (y : ZMod p) : ℝ :=
  differenceMajorant (fun d => squareCharacterMass (fun χ => F χ d) ρ) R y

theorem samePairMajorant_nonneg {p : ℕ} [Fact p.Prime]
    (F : MulChar (ZMod p) ℂ → ZMod p → ℝ) (R : ZMod p → ℝ)
    (hF : ∀ χ d, 0 ≤ F χ d) (hR : ∀ d, 0 ≤ R d)
    (ρ : MulChar (ZMod p) ℂ) (y : ZMod p) : 0 ≤ samePairMajorant F R ρ y := by
  exact mul_nonneg (by positivity) (differenceMoment_nonneg _ _
    (fun d => squareCharacterMass_nonneg _ (fun χ => hF χ d) ρ) hR y)

theorem squareCharacterMass_normalized_sum {p : ℕ} [Fact p.Prime]
    (F : MulChar (ZMod p) ℂ → ZMod p → ℝ) (ρ : MulChar (ZMod p) ℂ) :
    (∑ d : ZMod p, squareCharacterMass (fun χ => F χ d) ρ) /
      (Fintype.card (ZMod p)ˣ : ℝ) =
      squareCharacterMass (fun χ => (∑ d : ZMod p, F χ d) /
        (Fintype.card (ZMod p)ˣ : ℝ)) ρ := by
  unfold squareCharacterMass
  rw [Finset.sum_comm, Finset.sum_div]

theorem samePairMajorant_mean_le {p : ℕ} [Fact p.Prime]
    (F : MulChar (ZMod p) ℂ → ZMod p → ℝ) (R : ZMod p → ℝ)
    (hF : ∀ χ d, 0 ≤ F χ d) (hR : ∀ d, 0 ≤ R d)
    (M H : ℝ) (hM : 0 ≤ M)
    (hFm : ∀ χ, (∑ d : ZMod p, F χ d) / (Fintype.card (ZMod p)ˣ : ℝ) ≤ M)
    (hRm : (∑ d : ZMod p, R d) / (Fintype.card (ZMod p)ˣ : ℝ) ≤ H)
    (ρ : MulChar (ZMod p) ℂ) :
    (∑ y : (ZMod p)ˣ, samePairMajorant F R ρ y) /
      (Fintype.card (ZMod p)ˣ : ℝ) ≤ 2 * M * H := by
  have h := mean_differenceMajorant_le (fun d => squareCharacterMass (fun χ => F χ d) ρ) R
    (fun d => squareCharacterMass_nonneg _ (fun χ => hF χ d) ρ) hR
  rw [squareCharacterMass_normalized_sum] at h
  apply h.trans
  apply mul_le_mul (squareCharacterMass_le_twice _ M hM hFm ρ) hRm
  · exact div_nonneg (Finset.sum_nonneg fun d _ => hR d) (Nat.cast_nonneg _)
  · positivity

theorem samePairMajorant_total_mean_le {p : ℕ} [Fact p.Prime]
    (F : MulChar (ZMod p) ℂ → ZMod p → ℝ) (R : ZMod p → ℝ)
    (hF : ∀ χ d, 0 ≤ F χ d) (hR : ∀ d, 0 ≤ R d)
    (S H : ℝ) (hS : 0 ≤ S)
    (hFs : (∑ χ : MulChar (ZMod p) ℂ,
      (∑ d : ZMod p, F χ d) / (Fintype.card (ZMod p)ˣ : ℝ)) ≤ S)
    (hRm : (∑ d : ZMod p, R d) / (Fintype.card (ZMod p)ˣ : ℝ) ≤ H) :
    (∑ ρ : MulChar (ZMod p) ℂ, (∑ y : (ZMod p)ˣ, samePairMajorant F R ρ y) /
      (Fintype.card (ZMod p)ˣ : ℝ)) ≤ S * H := by
  calc
    _ ≤ ∑ ρ : MulChar (ZMod p) ℂ,
        squareCharacterMass (fun χ => (∑ d : ZMod p, F χ d) /
          (Fintype.card (ZMod p)ˣ : ℝ)) ρ *
        ((∑ d : ZMod p, R d) / (Fintype.card (ZMod p)ˣ : ℝ)) := by
      apply Finset.sum_le_sum
      intro ρ _
      have h := mean_differenceMajorant_le (fun d => squareCharacterMass (fun χ => F χ d) ρ) R
        (fun d => squareCharacterMass_nonneg _ (fun χ => hF χ d) ρ) hR
      rwa [squareCharacterMass_normalized_sum] at h
    _ = (∑ χ : MulChar (ZMod p) ℂ, (∑ d : ZMod p, F χ d) /
        (Fintype.card (ZMod p)ˣ : ℝ)) *
        ((∑ d : ZMod p, R d) / (Fintype.card (ZMod p)ˣ : ℝ)) := by
      rw [← Finset.sum_mul, sum_squareCharacterMass]
    _ ≤ S * H := mul_le_mul hFs hRm
      (div_nonneg (Finset.sum_nonneg fun d _ => hR d) (Nat.cast_nonneg _)) hS

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/ProductFibers.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

def fixedProductPairEquiv {G : Type*} [CommGroup G] (P : G) :
    {xy : G × G // xy.1 * xy.2 = P} ≃ G where
  toFun xy := xy.1.1
  invFun x := ⟨(x, P / x), by simp⟩
  left_inv xy := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change P / xy.1.1 = xy.1.2
      calc
        _ = (xy.1.1 * xy.1.2) / xy.1.1 := congrArg (fun t => t / xy.1.1) xy.property.symm
        _ = _ := mul_div_cancel_left _ _
  right_inv x := rfl

def fixedProductQuartetEquiv {G : Type*} [CommGroup G] (P : G) :
    {m : G × (G × (G × G)) // m.1 * m.2.1 * m.2.2.1 * m.2.2.2 = P} ≃ G × (G × G) where
  toFun m := (m.1.1, m.1.2.1, m.1.2.2.1)
  invFun xyz := ⟨(xyz.1, xyz.2.1, xyz.2.2, P / (xyz.1 * xyz.2.1 * xyz.2.2)), by
    dsimp
    exact mul_div_cancel _ _⟩
  left_inv m := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · apply Prod.ext
        · rfl
        · change P / (m.1.1 * m.1.2.1 * m.1.2.2.1) = m.1.2.2.2
          calc
            _ = (m.1.1 * m.1.2.1 * m.1.2.2.1 * m.1.2.2.2) /
                (m.1.1 * m.1.2.1 * m.1.2.2.1) :=
              congrArg (fun t => t / (m.1.1 * m.1.2.1 * m.1.2.2.1)) m.property.symm
            _ = _ := mul_div_cancel_left _ _
  right_inv xyz := rfl

theorem card_fixedProductPair {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] (P : G) :
    Fintype.card {xy : G × G // xy.1 * xy.2 = P} = Fintype.card G :=
  Fintype.card_congr (fixedProductPairEquiv P)

theorem card_fixedProductQuartet {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] (P : G) :
    Fintype.card {m : G × (G × (G × G)) // m.1 * m.2.1 * m.2.2.1 * m.2.2.2 = P} =
      (Fintype.card G) ^ 3 := by
  rw [Fintype.card_congr (fixedProductQuartetEquiv P), Fintype.card_prod, Fintype.card_prod]
  ring

theorem sum_fixedProductPair {G R : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    [AddCommMonoid R] (P : G) (f : G × G → R) :
    (∑ xy : {xy : G × G // xy.1 * xy.2 = P}, f xy.1) = ∑ x : G, f (x, P / x) := by
  exact ((fixedProductPairEquiv P).symm.bijective.sum_comp (fun xy => f xy.1)).symm

theorem sum_fixedProductQuartet {G R : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    [AddCommMonoid R] (P : G) (f : G × (G × (G × G)) → R) :
    (∑ m : {m : G × (G × (G × G)) // m.1 * m.2.1 * m.2.2.1 * m.2.2.2 = P}, f m.1) =
      ∑ x : G, ∑ y : G, ∑ z : G, f (x, y, z, P / (x * y * z)) := by
  have h := (fixedProductQuartetEquiv P).symm.bijective.sum_comp (fun m => f m.1)
  change (∑ xyz : G × (G × G), f (xyz.1, xyz.2.1, xyz.2.2,
    P / (xyz.1 * xyz.2.1 * xyz.2.2))) = _ at h
  simpa only [Fintype.sum_prod_type] using h.symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/ComponentFibers.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def completeComponentProduct {I G : Type*} [Fintype I] [DecidableEq I]
    [CommGroup G] (i₀ : I) (P : G) (v : {i : I // i ≠ i₀} → G) (i : I) : G :=
  if h : i = i₀ then P / ∏ j, v j else v ⟨i, h⟩

theorem completeComponentProduct_pivot {I G : Type*} [Fintype I] [DecidableEq I]
    [CommGroup G] (i₀ : I) (P : G) (v : {i : I // i ≠ i₀} → G) :
    completeComponentProduct i₀ P v i₀ = P / ∏ j, v j := by
  simp [completeComponentProduct]

theorem completeComponentProduct_other {I G : Type*} [Fintype I] [DecidableEq I]
    [CommGroup G] (i₀ : I) (P : G) (v : {i : I // i ≠ i₀} → G)
    (j : {i : I // i ≠ i₀}) : completeComponentProduct i₀ P v j = v j := by
  simp [completeComponentProduct, j.property]

theorem completeComponentProduct_total {I G : Type*} [Fintype I] [DecidableEq I]
    [CommGroup G] (i₀ : I) (P : G) (v : {i : I // i ≠ i₀} → G) :
    (∏ i : I, completeComponentProduct i₀ P v i) = P := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i₀]
  simp only [completeComponentProduct_pivot, completeComponentProduct_other, div_mul_cancel]

noncomputable def componentProductEquiv {I G : Type*} [Fintype I] [DecidableEq I]
    [CommGroup G] (i₀ : I) (P : G) :
    {m : I → G // ∏ i, m i = P} ≃ ({i : I // i ≠ i₀} → G) where
  toFun m j := m.1 j
  invFun v := ⟨completeComponentProduct i₀ P v, completeComponentProduct_total i₀ P v⟩
  left_inv m := by
    apply Subtype.ext
    funext i
    change completeComponentProduct i₀ P (fun j => m.1 j) i = m.1 i
    by_cases hi : i = i₀
    · subst i
      rw [completeComponentProduct_pivot]
      have h := m.property
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ i₀] at h
      calc
        _ = (m.1 i₀ * ∏ j : {i : I // i ≠ i₀}, m.1 j) /
            (∏ j : {i : I // i ≠ i₀}, m.1 j) :=
          congrArg (fun x => x / (∏ j : {i : I // i ≠ i₀}, m.1 j)) h.symm
        _ = _ := by simp
    · exact completeComponentProduct_other i₀ P (fun j => m.1 j) ⟨i, hi⟩
  right_inv v := by
    funext j
    exact completeComponentProduct_other i₀ P v j

theorem card_componentProduct {I G : Type*} [Fintype I] [DecidableEq I]
    [CommGroup G] [Fintype G] [DecidableEq G] (i₀ : I) (P : G) :
    Fintype.card {m : I → G // ∏ i, m i = P} =
      (Fintype.card G) ^ Fintype.card {i : I // i ≠ i₀} := by
  rw [Fintype.card_congr (componentProductEquiv i₀ P), Fintype.card_fun]

theorem sum_componentProduct {I G R : Type*} [Fintype I] [DecidableEq I]
    [CommGroup G] [Fintype G] [DecidableEq G] [AddCommMonoid R]
    (i₀ : I) (P : G) (f : (I → G) → R) :
    (∑ m : {m : I → G // ∏ i, m i = P}, f m.1) =
      ∑ v : {i : I // i ≠ i₀} → G, f (completeComponentProduct i₀ P v) := by
  exact ((componentProductEquiv i₀ P).symm.bijective.sum_comp (fun m => f m.1)).symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/PartitionProducts.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def partitionProduct {L C G : Type*} [Fintype L] [DecidableEq C]
    [CommGroup G] (component : L → C) (m : L → G) (c : C) : G :=
  ∏ i : {i : L // component i = c}, m i.1

noncomputable def partitionCoordinates {L C G : Type*}
    (component : L → C) : (L → G) ≃ (∀ c : C, {i : L // component i = c} → G) :=
  Equiv.piCongrFiberwise (fun _ => Equiv.refl _)

noncomputable def partitionProductFiberEquiv {L C G : Type*}
    [Fintype L] [DecidableEq C] [CommGroup G]
    (component : L → C) (P : C → G) :
    {m : L → G // partitionProduct component m = P} ≃
      (∀ c : C, {v : ({i : L // component i = c} → G) // ∏ i, v i = P c}) where
  toFun m c := ⟨fun i => m.1 i.1, congrFun m.property c⟩
  invFun v := ⟨(partitionCoordinates component).symm (fun c => (v c).1), by
    funext c
    change (∏ i : {i : L // component i = c},
      ((partitionCoordinates component).symm (fun d => (v d).1)) i.1) = P c
    have h := congrFun ((partitionCoordinates component).apply_symm_apply
      (fun d => (v d).1)) c
    change (fun i : {i : L // component i = c} =>
      ((partitionCoordinates component).symm (fun d => (v d).1)) i.1) = (v c).1 at h
    rw [h]
    exact (v c).property⟩
  left_inv m := by
    apply Subtype.ext
    exact (partitionCoordinates component).symm_apply_apply m.1
  right_inv v := by
    funext c
    apply Subtype.ext
    exact congrFun ((partitionCoordinates component).apply_symm_apply
      (fun d => (v d).1)) c

theorem sum_card_partition {L C : Type*} [Fintype L] [Fintype C]
    [DecidableEq C] (component : L → C) :
    (∑ c : C, Fintype.card {i : L // component i = c}) = Fintype.card L := by
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv component)

theorem card_partitionProductFiber {L C G : Type*}
    [Fintype L] [Fintype C] [DecidableEq L] [DecidableEq C]
    [CommGroup G] [Fintype G] [DecidableEq G]
    (component : L → C) (pivot : ∀ c, {i : L // component i = c}) (P : C → G) :
    Fintype.card {m : L → G // partitionProduct component m = P} =
      Fintype.card G ^ (Fintype.card L - Fintype.card C) := by
  classical
  rw [Fintype.card_congr (partitionProductFiberEquiv component P), Fintype.card_pi]
  have hcard (c : C) :
      Fintype.card {i : {i : L // component i = c} // i ≠ pivot c} =
        Fintype.card {i : L // component i = c} - 1 := by
    simp only [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  simp_rw [card_componentProduct (pivot _), hcard]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [Finset.sum_tsub_distrib]
  · simp only [sum_card_partition, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, Nat.cast_id]
  · intro c _
    exact Fintype.card_pos_iff.mpr ⟨pivot c⟩

theorem card_partitionProduct_filter {L C G : Type*}
    [Fintype L] [Fintype C] [DecidableEq L] [DecidableEq C]
    [CommGroup G] [Fintype G] [DecidableEq G]
    (component : L → C) (pivot : ∀ c, {i : L // component i = c}) (P : C → G) :
    (Finset.univ.filter fun m : L → G => partitionProduct component m = P).card =
      Fintype.card G ^ (Fintype.card L - Fintype.card C) := by
  rw [← Fintype.card_subtype]
  exact card_partitionProductFiber component pivot P

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/UniformGroupReduction.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem surjective_group_sum {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] (f : G →* H) (hf : Function.Surjective f) (F : H → ℝ) :
    (∑ x : G, F (f x)) = (Fintype.card f.ker : ℝ) * ∑ y : H, F y := by
  have hcard (y : H) : (Finset.univ.filter (fun x : G => f x = y)).card =
      Fintype.card f.ker := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (MonoidHom.fiberEquivKerOfSurjective hf y)
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) (fun x => F (f x))]
  calc
    _ = ∑ y : H, (Fintype.card f.ker : ℝ) * F y := by
      apply Finset.sum_congr rfl
      intro y _
      calc
        _ = ∑ _x ∈ Finset.univ.filter (fun x : G => f x = y), F y :=
          Finset.sum_congr rfl fun _ hx => congrArg F (Finset.mem_filter.mp hx).2
        _ = _ := by simp [hcard]
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem surjective_group_average {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] (f : G →* H) (hf : Function.Surjective f) (F : H → ℝ) :
    (Fintype.card G : ℝ)⁻¹ * (∑ x : G, F (f x)) =
      (Fintype.card H : ℝ)⁻¹ * ∑ y : H, F y := by
  have hc : (Fintype.card G : ℝ) =
      (Fintype.card f.ker : ℝ) * Fintype.card H := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      using surjective_group_sum f hf (fun _ => (1 : ℝ))
  have hk : (Fintype.card f.ker : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [surjective_group_sum f hf F, hc, mul_inv_rev]
  field_simp

theorem unit_reduction_average {q Q : ℕ} [NeZero q] [NeZero Q] (h : q ∣ Q)
    (F : (ZMod q)ˣ → ℝ) :
    (Fintype.card (ZMod Q)ˣ : ℝ)⁻¹ *
        (∑ x : (ZMod Q)ˣ, F (ZMod.unitsMap h x)) =
      (Fintype.card (ZMod q)ˣ : ℝ)⁻¹ * ∑ y : (ZMod q)ˣ, F y :=
  surjective_group_average (ZMod.unitsMap h) (ZMod.unitsMap_surjective h) F

theorem unit_reduction_square_probability_le {q Q : ℕ} [NeZero q] [NeZero Q]
    (h : q ∣ Q) (a : (ZMod q)ˣ) :
    (Fintype.card (ZMod Q)ˣ : ℝ)⁻¹ *
        (∑ x : (ZMod Q)ˣ, if (ZMod.unitsMap h x) ^ 2 = a then (1 : ℝ) else 0) ≤
      2 * (q.divisors.card : ℝ) ^ 2 / q := by
  rw [unit_reduction_average h (fun x => if x ^ 2 = a then (1 : ℝ) else 0)]
  have hs : (∑ x : (ZMod q)ˣ, if x ^ 2 = a then (1 : ℝ) else 0) =
      (Nat.card {x : (ZMod q)ˣ // x ^ 2 = a} : ℝ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hs, mul_comm, ← div_eq_mul_inv]
  exact unit_square_probability_le q a

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/IncidenceCycle.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem forest_card_edges_lt {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (hG : G.IsAcyclic) :
    G.edgeFinset.card < Fintype.card V := by
  classical
  obtain ⟨T, hGT, _, hT⟩ :=
    (SimpleGraph.connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic
      (show G ≤ ⊤ from le_top) hG
  have hcard := hT.card_edgeFinset
  have hle := Finset.card_le_card (SimpleGraph.edgeFinset_mono hGT)
  omega

theorem exists_cycle_of_card_edges_ge {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [Fintype G.edgeSet]
    (hcard : Fintype.card V ≤ G.edgeFinset.card) :
    ∃ v : V, ∃ c : G.Walk v v, c.IsCycle := by
  classical
  have h : ¬G.IsAcyclic := fun hG => (not_lt_of_ge hcard) (forest_card_edges_lt G hG)
  unfold SimpleGraph.IsAcyclic at h
  push Not at h
  exact h

def incidenceGraph {L C Q : Type*} (component : L → C) (quartet : L → Q) :
    SimpleGraph (C ⊕ Q) where
  Adj x y := match x, y with
    | .inl c, .inr q => ∃ i, component i = c ∧ quartet i = q
    | .inr q, .inl c => ∃ i, component i = c ∧ quartet i = q
    | _, _ => False
  symm := ⟨by intro x y; cases x <;> cases y <;> exact id⟩
  loopless := ⟨by intro x; cases x <;> exact not_false⟩

theorem incidence_parallel_or_cycle {L C Q : Type*} [Fintype L] [Fintype C] [Fintype Q]
    [Nonempty L] (component : L → C) (quartet : L → Q)
    (hcard : Fintype.card C + Fintype.card Q ≤ Fintype.card L) :
    (∃ i j : L, i ≠ j ∧ component i = component j ∧ quartet i = quartet j) ∨
      ∃ v : C ⊕ Q, ∃ c : (incidenceGraph component quartet).Walk v v, c.IsCycle := by
  classical
  by_cases hinj : Function.Injective (fun i => (component i, quartet i))
  · right
    let : Nonempty (C ⊕ Q) := ⟨.inl (component (Classical.choice ‹Nonempty L›))⟩
    let G := incidenceGraph component quartet
    let edge : L → G.edgeFinset := fun i =>
      ⟨s(Sum.inl (component i), Sum.inr (quartet i)), by
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact ⟨i, rfl, rfl⟩⟩
    have hedge : Function.Injective edge := by
      intro i j hij
      have he := congrArg (fun e : G.edgeFinset => e.1) hij
      rcases Sym2.eq_iff.mp he with h | h
      · apply hinj
        exact Prod.ext (Sum.inl.inj h.1) (Sum.inr.inj h.2)
      · cases h.1
    have hle := Fintype.card_le_of_injective edge hedge
    have hV : Fintype.card (C ⊕ Q) ≤ G.edgeFinset.card := by
      simpa only [Fintype.card_sum, Fintype.card_coe] using hcard.trans hle
    exact exists_cycle_of_card_edges_ge G hV
  · left
    simp only [Function.Injective, Prod.mk.injEq, not_forall] at hinj
    obtain ⟨i, j, ⟨hc, hq⟩, hne⟩ := hinj
    exact ⟨i, j, hne, hc, hq⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/PartitionMatching.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

def PartitionMatching {A B C : Type*} (f : A → C) (g : B → C) :=
  {e : A ≃ B // ∀ a, g (e a) = f a}

noncomputable instance {A B C : Type*} [Fintype A] [Fintype B]
    (f : A → C) (g : B → C) : Fintype (PartitionMatching f g) :=
  inferInstanceAs (Fintype {e : A ≃ B // ∀ a, g (e a) = f a})

def PartitionMatching.restrict {A B C : Type*} {f : A → C} {g : B → C}
    (e : PartitionMatching f g) (c : C) :
    {a : A // f a = c} ≃ {b : B // g b = c} where
  toFun a := ⟨e.1 a, (e.2 a).trans a.2⟩
  invFun b := ⟨e.1.symm b, by rw [← e.2]; simpa using b.2⟩
  left_inv a := Subtype.ext (e.1.symm_apply_apply a)
  right_inv b := Subtype.ext (e.1.apply_symm_apply b)

theorem PartitionMatching.restrict_injective {A B C : Type*}
    {f : A → C} {g : B → C} :
    Function.Injective (fun e : PartitionMatching f g => e.restrict) := by
  intro e e' h
  apply Subtype.ext
  apply Equiv.ext
  intro a
  exact congrArg Subtype.val (Equiv.congr_fun (congrFun h (f a)) ⟨a, rfl⟩)


theorem card_partitionMatching_le {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] (f : A → C) (g : B → C)
    (hcard : ∀ c, Fintype.card {a : A // f a = c} =
      Fintype.card {b : B // g b = c}) :
    Fintype.card (PartitionMatching f g) ≤
      ∏ c, (Fintype.card {a : A // f a = c}).factorial := by
  classical
  calc
    _ ≤ Fintype.card (∀ c, {a : A // f a = c} ≃ {b : B // g b = c}) :=
      Fintype.card_le_of_injective _ PartitionMatching.restrict_injective
    _ = _ := by
      rw [Fintype.card_pi]
      apply Finset.prod_congr rfl
      intro c _
      exact Fintype.card_equiv (Fintype.equivOfCardEq (hcard c))

def slotFiberEquiv {L C : Type*} (f : L → C) (m : ℕ) (c : C) :
    {x : L × Fin m // f x.1 = c} ≃ ({l : L // f l = c} × Fin m) where
  toFun x := (⟨x.1.1, x.2⟩, x.1.2)
  invFun x := ⟨(x.1.1, x.2), x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_slotFiber {L C : Type*} [Fintype L]
    (f : L → C) (m : ℕ) (c : C) :
    Fintype.card {x : L × Fin m // f x.1 = c} =
      Fintype.card {l : L // f l = c} * m := by
  classical
  rw [Fintype.card_congr (slotFiberEquiv f m c), Fintype.card_prod, Fintype.card_fin]


theorem card_slotMatching_le {L C : Type*} [Fintype L] [Fintype C]
    (f g : L → C) (m : ℕ)
    (hcard : ∀ c, Fintype.card {l : L // f l = c} =
      Fintype.card {l : L // g l = c}) :
    Fintype.card (PartitionMatching (fun x : L × Fin m => f x.1)
      (fun x : L × Fin m => g x.1)) ≤
      ∏ c, (Fintype.card {l : L // f l = c} * m).factorial := by
  simpa only [card_slotFiber] using
    card_partitionMatching_le (fun x : L × Fin m => f x.1)
      (fun x : L × Fin m => g x.1)
      (fun c => by rw [card_slotFiber, card_slotFiber, hcard c])

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/ArrangementGraph.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

def arrangementGraph {L : Type*} (m : ℕ) (e : Equiv.Perm (L × Fin m)) :
    SimpleGraph (L ⊕ L) where
  Adj x y := match x, y with
    | .inl a, .inr b => ∃ i j, e (a, i) = (b, j)
    | .inr b, .inl a => ∃ i j, e (a, i) = (b, j)
    | _, _ => False
  symm := ⟨by intro x y; cases x <;> cases y <;> exact id⟩
  loopless := ⟨by intro x; cases x <;> exact not_false⟩

noncomputable instance {L : Type*} [Fintype L] (m : ℕ)
    (e : Equiv.Perm (L × Fin m)) : Fintype (arrangementGraph m e).ConnectedComponent :=
  Fintype.ofFinite _

def arrangementLeft {L : Type*} {m : ℕ} (e : Equiv.Perm (L × Fin m))
    (l : L) : (arrangementGraph m e).ConnectedComponent :=
  (arrangementGraph m e).connectedComponentMk (.inl l)

def arrangementRight {L : Type*} {m : ℕ} (e : Equiv.Perm (L × Fin m))
    (l : L) : (arrangementGraph m e).ConnectedComponent :=
  (arrangementGraph m e).connectedComponentMk (.inr l)

theorem arrangement_components_match {L : Type*} {m : ℕ}
    (e : Equiv.Perm (L × Fin m)) (x : L × Fin m) :
    arrangementRight e (e x).1 = arrangementLeft e x.1 := by
  apply Eq.symm
  apply SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
  exact ⟨x.2, (e x).2, rfl⟩

def arrangementMatching {L : Type*} {m : ℕ}
    (e : Equiv.Perm (L × Fin m)) :
    PartitionMatching (fun x : L × Fin m => arrangementLeft e x.1)
      (fun x : L × Fin m => arrangementRight e x.1) :=
  ⟨e, arrangement_components_match e⟩

theorem arrangementLeft_surjective {L : Type*} {m : ℕ} (hm : 0 < m)
    (e : Equiv.Perm (L × Fin m)) : Function.Surjective (arrangementLeft e) := by
  intro c
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h v =>
    cases v with
    | inl l => exact ⟨l, rfl⟩
    | inr l =>
      let x := e.symm (l, ⟨0, hm⟩)
      refine ⟨x.1, ?_⟩
      have h := arrangement_components_match e x
      simpa only [x, Equiv.apply_symm_apply, arrangementRight] using h.symm

theorem arrangementRight_surjective {L : Type*} {m : ℕ} (hm : 0 < m)
    (e : Equiv.Perm (L × Fin m)) : Function.Surjective (arrangementRight e) := by
  intro c
  obtain ⟨l, rfl⟩ := arrangementLeft_surjective hm e c
  exact ⟨(e (l, ⟨0, hm⟩)).1, arrangement_components_match e (l, ⟨0, hm⟩)⟩


theorem arrangement_component_balance {L : Type*} [Fintype L] {m : ℕ}
    (hm : 0 < m) (e : Equiv.Perm (L × Fin m))
    (c : (arrangementGraph m e).ConnectedComponent) :
    Fintype.card {l : L // arrangementLeft e l = c} =
      Fintype.card {l : L // arrangementRight e l = c} := by
  have h := Fintype.card_congr ((arrangementMatching e).restrict c)
  simp only [card_slotFiber] at h
  exact Nat.eq_of_mul_eq_mul_right hm h

theorem arrangement_component_count_le {L : Type*} [Fintype L] {m : ℕ}
    (hm : 0 < m) (e : Equiv.Perm (L × Fin m)) :
    Fintype.card (arrangementGraph m e).ConnectedComponent ≤ Fintype.card L :=
  Fintype.card_le_of_surjective _ (arrangementLeft_surjective hm e)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/ArrangementReindex.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

noncomputable def reindexArrangement {L L' : Type*} (f : L ≃ L') {m : ℕ}
    (e : Equiv.Perm (L × Fin m)) : Equiv.Perm (L' × Fin m) :=
  ((f.symm.prodCongr (Equiv.refl _)).trans e).trans (f.prodCongr (Equiv.refl _))

@[simp] theorem reindexArrangement_eq_iff {L L' : Type*} (f : L ≃ L') {m : ℕ}
    (e : Equiv.Perm (L × Fin m)) (a b : L) (i j : Fin m) :
    reindexArrangement f e (f a, i) = (f b, j) ↔ e (a, i) = (b, j) := by
  change (f.prodCongr (Equiv.refl _)) (e (f.symm (f a), i)) =
    (f.prodCongr (Equiv.refl _)) (b, j) ↔ _
  rw [f.symm_apply_apply, Equiv.apply_eq_iff_eq]

noncomputable def arrangementGraphReindex {L L' : Type*} (f : L ≃ L') {m : ℕ}
    (e : Equiv.Perm (L × Fin m)) :
    arrangementGraph m e ≃g arrangementGraph m (reindexArrangement f e) where
  toEquiv := f.sumCongr f
  map_rel_iff' := by
    intro x y
    cases x with
    | inl a =>
      cases y with
      | inl b => rfl
      | inr b =>
        change (∃ i j, reindexArrangement f e (f a, i) = (f b, j)) ↔
          ∃ i j, e (a, i) = (b, j)
        simp only [reindexArrangement_eq_iff]
    | inr b =>
      cases y with
      | inl a =>
        change (∃ i j, reindexArrangement f e (f a, i) = (f b, j)) ↔
          ∃ i j, e (a, i) = (b, j)
        simp only [reindexArrangement_eq_iff]
      | inr a => rfl

theorem arrangement_component_count_reindex {L L' : Type*} [Fintype L] [Fintype L']
    (f : L ≃ L') {m : ℕ} (e : Equiv.Perm (L × Fin m)) :
    Fintype.card (arrangementGraph m (reindexArrangement f e)).ConnectedComponent =
      Fintype.card (arrangementGraph m e).ConnectedComponent :=
  (Fintype.card_congr (arrangementGraphReindex f e).connectedComponentEquiv).symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/UniformCoordinateAverage.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

theorem uniform_pi_coordinate_average {I : Type*} [Fintype I] [DecidableEq I]
    (X : I → Type*) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] (i : I)
    (f : X i → ℝ) :
    (Fintype.card (∀ j, X j) : ℝ)⁻¹ * (∑ x : ∀ j, X j, f (x i)) =
      (Fintype.card (X i) : ℝ)⁻¹ * ∑ x : X i, f x := by
  let e := Equiv.piSplitAt i X
  have hs := e.symm.sum_comp (fun x : ∀ j, X j => f (x i))
  have hc := Fintype.card_congr e
  have hn : (Fintype.card (∀ j : {j // j ≠ i}, X j) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [← hs, hc, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  simp only [e, Equiv.piSplitAt, Equiv.coe_fn_mk, Equiv.symm_mk]
  simp only [dite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  field_simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/CoordinateAverages.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BoundedContinuousFunction

noncomputable def coordinateSlice {σ : Type*} [Fintype σ] (f : (σ → ℝ) →ᵇ ℂ)
    (i : σ) (x : σ → ℝ) : ℝ →ᵇ ℂ :=
  f.compContinuous ⟨fun t => Function.update x i t,
    continuous_const.update i continuous_id⟩

noncomputable def coordinateAverage {σ : Type*} [Fintype σ] (μ : Measure ℝ) [IsFiniteMeasure μ]
    (i : σ) (f : (σ → ℝ) →ᵇ ℂ) : (σ → ℝ) →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => ∫ t, f (Function.update x i t) ∂μ)
    (continuous_of_dominated
      (fun x => (coordinateSlice f i x).continuous.aestronglyMeasurable)
      (fun _x => Filter.Eventually.of_forall fun _t => f.norm_coe_le_norm _)
      (integrable_const ‖f‖)
      (Filter.Eventually.of_forall fun _t =>
        f.continuous.comp (continuous_id.update i continuous_const)))
    (μ.real Set.univ * ‖f‖)
    (fun x => (coordinateSlice f i x).norm_integral_le_mul_norm μ |>.trans
      (mul_le_mul_of_nonneg_left
        (BoundedContinuousFunction.norm_compContinuous_le _ _) (measureReal_nonneg)))

@[simp] theorem coordinateAverage_apply {σ : Type*} [Fintype σ] (μ : Measure ℝ) [IsFiniteMeasure μ]
    (i : σ) (f : (σ → ℝ) →ᵇ ℂ) (x : σ → ℝ) :
    coordinateAverage μ i f x = ∫ t, f (Function.update x i t) ∂μ := rfl

theorem coordinateAverage_norm {σ : Type*} [Fintype σ] (μ : Measure ℝ) [IsFiniteMeasure μ]
    (i : σ) (f : (σ → ℝ) →ᵇ ℂ) :
    ‖coordinateAverage μ i f‖ ≤ μ.real Set.univ * ‖f‖ :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
    (mul_nonneg measureReal_nonneg (norm_nonneg _)) _

theorem coordinateAverage_sub {σ : Type*} [Fintype σ] (μ : Measure ℝ) [IsFiniteMeasure μ]
    (i : σ) (f g : (σ → ℝ) →ᵇ ℂ) :
    coordinateAverage μ i (f - g) = coordinateAverage μ i f - coordinateAverage μ i g := by
  ext x
  exact integral_sub ((coordinateSlice f i x).integrable μ)
    ((coordinateSlice g i x).integrable μ)

theorem coordinateAverage_commute {σ : Type*} [Fintype σ] (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (i j : σ) (hij : i ≠ j)
    (f : (σ → ℝ) →ᵇ ℂ) :
    coordinateAverage μ i (coordinateAverage ν j f) =
      coordinateAverage ν j (coordinateAverage μ i f) := by
  ext x
  simp only [coordinateAverage_apply]
  let g : (ℝ × ℝ) →ᵇ ℂ := f.compContinuous
    ⟨fun z => Function.update (Function.update x i z.1) j z.2,
      ((show Continuous (fun _ : ℝ × ℝ => x) from continuous_const).update i continuous_fst).update j continuous_snd⟩
  have h := integral_integral_swap (μ := μ) (ν := ν)
    (f := fun t s => f (Function.update (Function.update x i t) j s)) (g.integrable (μ.prod ν))
  change (∫ t, ∫ s, f (Function.update (Function.update x i t) j s) ∂ν ∂μ) = _ at h
  rw [h]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun s => integral_congr_ae
    (Filter.Eventually.of_forall fun t => by dsimp only; rw [Function.update_comm hij])

noncomputable def coordinateAverages {σ : Type*} [Fintype σ] (μ : σ → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] : List σ → ((σ → ℝ) →ᵇ ℂ) → ((σ → ℝ) →ᵇ ℂ)
  | [], f => f
  | i :: l, f => coordinateAverage (μ i) i (coordinateAverages μ l f)

theorem coordinateAverages_sub {σ : Type*} [Fintype σ] (μ : σ → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] (l : List σ) (f g : (σ → ℝ) →ᵇ ℂ) :
    coordinateAverages μ l (f - g) = coordinateAverages μ l f - coordinateAverages μ l g := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [coordinateAverages, ih, coordinateAverage_sub]

theorem coordinateAverages_norm {σ : Type*} [Fintype σ] (μ : σ → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] (l : List σ)
    (hμ : ∀ i ∈ l, (μ i).real Set.univ ≤ 2) (f : (σ → ℝ) →ᵇ ℂ) :
    ‖coordinateAverages μ l f‖ ≤ 2 ^ l.length * ‖f‖ := by
  induction l with
  | nil => simp [coordinateAverages]
  | cons i l ih =>
    calc
      _ ≤ (μ i).real Set.univ * ‖coordinateAverages μ l f‖ := coordinateAverage_norm _ _ _
      _ ≤ 2 * (2 ^ l.length * ‖f‖) := mul_le_mul (hμ i (by simp))
        (ih (fun j hj => hμ j (by simp [hj]))) (norm_nonneg _) (by norm_num)
      _ = _ := by simp only [List.length_cons, pow_succ]; ring

theorem coordinateAverages_commute {σ : Type*} [Fintype σ] (μ : σ → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] (ν : Measure ℝ) [IsFiniteMeasure ν]
    (l : List σ) (i : σ) (hi : i ∉ l) (f : (σ → ℝ) →ᵇ ℂ) :
    coordinateAverage ν i (coordinateAverages μ l f) =
      coordinateAverages μ l (coordinateAverage ν i f) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hij : i ≠ j := fun h => hi (by simp [h])
    have hil : i ∉ l := fun h => hi (by simp [h])
    simp only [coordinateAverages, coordinateAverage_commute ν (μ j) i j hij, ih hil]


theorem coordinateAverages_comparison {σ : Type*} [Fintype σ] (μ ν : σ → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
    (l : List σ) (hl : l.Nodup)
    (hμ : ∀ i ∈ l, (μ i).real Set.univ ≤ 2)
    (hν : ∀ i ∈ l, (ν i).real Set.univ ≤ 2)
    (f : (σ → ℝ) →ᵇ ℂ) (ε : σ → ℝ) (hε : ∀ i ∈ l, 0 ≤ ε i)
    (herr : ∀ i ∈ l, ‖coordinateAverage (μ i) i f - coordinateAverage (ν i) i f‖ ≤ ε i) :
    ‖coordinateAverages μ l f - coordinateAverages ν l f‖ ≤
      2 ^ l.length * (l.map ε).sum := by
  induction l with
  | nil => simp [coordinateAverages]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    have hμl : ∀ j ∈ l, (μ j).real Set.univ ≤ 2 := fun j hj => hμ j (by simp [hj])
    have hνl : ∀ j ∈ l, (ν j).real Set.univ ≤ 2 := fun j hj => hν j (by simp [hj])
    have he0 := hε i (by simp)
    have heSum : 0 ≤ (l.map ε).sum := List.sum_nonneg (by
      intro a ha
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
      exact hε j (by simp [hj]))
    have htail := ih hl hμl hνl (fun j hj => hε j (by simp [hj]))
      (fun j hj => herr j (by simp [hj]))
    have hfirst :
        ‖coordinateAverage (μ i) i (coordinateAverages ν l f) -
          coordinateAverage (ν i) i (coordinateAverages ν l f)‖ ≤ 2 ^ l.length * ε i := by
      rw [coordinateAverages_commute ν (μ i) l i hi,
        coordinateAverages_commute ν (ν i) l i hi, ← coordinateAverages_sub]
      exact (coordinateAverages_norm ν l hνl _).trans
        (mul_le_mul_of_nonneg_left (herr i (by simp)) (by positivity))
    change ‖coordinateAverage (μ i) i (coordinateAverages μ l f) -
      coordinateAverage (ν i) i (coordinateAverages ν l f)‖ ≤ _
    calc
      _ ≤ ‖coordinateAverage (μ i) i (coordinateAverages μ l f) -
            coordinateAverage (μ i) i (coordinateAverages ν l f)‖ +
          ‖coordinateAverage (μ i) i (coordinateAverages ν l f) -
            coordinateAverage (ν i) i (coordinateAverages ν l f)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * (2 ^ l.length * (l.map ε).sum) + 2 ^ l.length * ε i := by
        apply add_le_add _ hfirst
        rw [← coordinateAverage_sub]
        exact (coordinateAverage_norm _ _ _).trans
          (mul_le_mul (hμ i (by simp)) htail (norm_nonneg _) (by norm_num))
      _ ≤ 2 ^ (i :: l).length * ((i :: l).map ε).sum := by
        simp only [List.length_cons, List.map_cons, List.sum_cons, pow_succ]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) l.length]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/SampleEqualityPatterns.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


abbrev SampleEqualityPattern (I A : Type*) :=
  Σ s : Setoid I, {x : Quotient s → A // Function.Injective x}

def SampleEqualityPattern.evaluate {I A : Type*} (p : SampleEqualityPattern I A) : I → A :=
  fun i => p.2.val (Quotient.mk'' i)

theorem SampleEqualityPattern.kernel_evaluate {I A : Type*}
    (p : SampleEqualityPattern I A) : Setoid.ker p.evaluate = p.1 := by
  ext i j
  exact ⟨fun h => Quotient.exact (p.2.property h), fun h => congrArg p.2.val (Quotient.sound h)⟩


noncomputable def sampleEqualityPatternEquiv (I A : Type*) :
    SampleEqualityPattern I A ≃ (I → A) :=
  Equiv.ofBijective SampleEqualityPattern.evaluate ⟨by
    rintro ⟨s, x⟩ ⟨t, y⟩ h
    have hs : s = t := (SampleEqualityPattern.kernel_evaluate ⟨s, x⟩).symm.trans
      ((congrArg Setoid.ker h).trans (SampleEqualityPattern.kernel_evaluate ⟨t, y⟩))
    cases hs
    congr 1
    apply Subtype.ext
    funext q
    induction q using Quotient.inductionOn with
    | _ i => exact congrFun h i,
    fun x => ⟨⟨Setoid.ker x, ⟨Setoid.kerLift x, Setoid.kerLift_injective x⟩⟩, rfl⟩⟩

noncomputable abbrev sampleSetoidFintype (I : Type*) [Fintype I] : Fintype (Setoid I) :=
  Fintype.ofInjective (fun s : Setoid I => {p : I × I | s p.1 p.2}) (by
    intro s t h
    ext i j
    exact Set.ext_iff.mp h (i, j))

theorem sum_sample_equality_patterns {I A : Type*} [Fintype I] [Fintype A]
    {M : Type*} [AddCommMonoid M] (f : (I → A) → M) :
    letI := sampleSetoidFintype I
    (∑ x : I → A, f x) =
      ∑ s : Setoid I, ∑ x : {x : Quotient s → A // Function.Injective x},
        f (fun i => x.val (Quotient.mk'' i)) := by
  let _ := sampleSetoidFintype I
  calc
    _ = ∑ p : SampleEqualityPattern I A, f p.evaluate :=
      (Equiv.sum_comp (sampleEqualityPatternEquiv I A) f).symm
    _ = _ := Fintype.sum_sigma _

end Ostmann

end OAI

end
