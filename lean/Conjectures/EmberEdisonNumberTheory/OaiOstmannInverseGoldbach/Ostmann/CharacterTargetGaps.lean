import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PolynomialGiantRows
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkSymmetrization
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeProductParameterBudget
import Mathlib.Data.List.OfFn
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/PolynomialGiantTests.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

noncomputable section

structure PolynomialGiantLine (σ : Type*) where
  a : MvPolynomial σ ℤ
  b : MvPolynomial σ ℤ
  denominator : MvPolynomial σ ℤ


def PolynomialGiantRows.numeratorLine {σ : Type*} (T : PolynomialGiantRows σ)
    (v w : MvPolynomial σ ℤ) : PolynomialGiantLine σ :=
  ⟨v * T.rows.c - w * T.rows.a, v * T.rows.d - w * T.rows.b, T.denominator⟩

namespace PolynomialGiantLine

variable {σ : Type*}

def normalized {K : Type*} [Field K] (L : PolynomialGiantLine σ)
    (φ : MvPolynomial σ ℤ →+* K) : K × K :=
  (φ L.a / φ L.denominator, φ L.b / φ L.denominator)

def minor (L M : PolynomialGiantLine σ) : MvPolynomial σ ℤ := L.a * M.b - L.b * M.a

theorem normalized_zero_iff {K : Type*} [Field K] (L : PolynomialGiantLine σ)
    (φ : MvPolynomial σ ℤ →+* K) (hden : φ L.denominator ≠ 0) :
    ((L.normalized φ).1 = 0 ↔ φ L.a = 0) ∧
      ((L.normalized φ).2 = 0 ↔ φ L.b = 0) := by
  simp only [normalized, div_eq_zero_iff, hden, or_false, and_self]

theorem normalized_minor {K : Type*} [Field K] (L M : PolynomialGiantLine σ)
    (φ : MvPolynomial σ ℤ →+* K)
    (hL : φ L.denominator ≠ 0) (hM : φ M.denominator ≠ 0) :
    (L.normalized φ).1 * (M.normalized φ).2 -
      (L.normalized φ).2 * (M.normalized φ).1 =
      φ (L.minor M) / (φ L.denominator * φ M.denominator) := by
  simp only [normalized, minor, map_sub, map_mul]
  field_simp

theorem normalized_minor_zero_iff {K : Type*} [Field K] (L M : PolynomialGiantLine σ)
    (φ : MvPolynomial σ ℤ →+* K)
    (hL : φ L.denominator ≠ 0) (hM : φ M.denominator ≠ 0) :
    ((L.normalized φ).1 * (M.normalized φ).2 -
      (L.normalized φ).2 * (M.normalized φ).1 = 0) ↔ φ (L.minor M) = 0 := by
  rw [normalized_minor L M φ hL hM]
  simp only [div_eq_zero_iff, mul_ne_zero hL hM, or_false]

end PolynomialGiantLine

theorem PolynomialGiantRows.normalized_numeratorLine {σ K : Type*} [Field K]
    (T : PolynomialGiantRows σ) (v w : MvPolynomial σ ℤ)
    (φ : MvPolynomial σ ℤ →+* K) (hd : φ T.denominator ≠ 0) :
    (T.numeratorLine v w).normalized φ =
      (φ v * (T.normalized φ).c - φ w * (T.normalized φ).a,
        φ v * (T.normalized φ).d - φ w * (T.normalized φ).b) := by
  apply Prod.ext <;>
    simp only [PolynomialGiantLine.normalized, PolynomialGiantRows.numeratorLine,
      PolynomialGiantRows.normalized, map_sub, map_mul] <;> field_simp


theorem integerPolynomial_cast_eval {σ : Type*} (x : σ → ℤ) (F : MvPolynomial σ ℤ) (p : ℕ) :
    ((MvPolynomial.eval₂Hom (RingHom.id ℤ) x F : ℤ) : ZMod p) =
      MvPolynomial.eval₂Hom (Int.castRingHom (ZMod p)) (fun i => (x i : ZMod p)) F := by
  simpa [Int.castRingHom] using
    (MvPolynomial.map_eval₂Hom (RingHom.id ℤ) x (Int.castRingHom (ZMod p)) F)


theorem integerPolynomial_mod_zero_iff {σ : Type*} (x : σ → ℤ)
    (F : MvPolynomial σ ℤ) (p : ℕ) :
    MvPolynomial.eval₂Hom (Int.castRingHom (ZMod p)) (fun i => (x i : ZMod p)) F = 0 ↔
      (p : ℤ) ∣ MvPolynomial.eval₂Hom (RingHom.id ℤ) x F := by
  rw [← integerPolynomial_cast_eval, ZMod.intCast_zmod_eq_zero_iff_dvd]

end

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/PolynomialAncestorNonvanishing.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem polynomialAncestorRows_denominator_ne_zero {σ K : Type*} [Field K]
    (steps : List (PolynomialReversal σ)) (φ : MvPolynomial σ ℤ →+* K)
    (h : ∀ s ∈ steps, φ s.u ≠ 0) :
    φ (polynomialAncestorRows steps).denominator ≠ 0 := by
  induction steps with
  | nil => simp [polynomialAncestorRows, PolynomialGiantRows.identity]
  | cons s steps ih =>
    have ht := ih (fun t ht => h t (by simp [ht]))
    have hs := h s (by simp)
    have he : ((polynomialAncestorRows steps).reverse s.left s.v s.w s.u).denominator =
        (polynomialAncestorRows steps).denominator * s.u := by
      cases h : s.left <;> rfl
    change φ ((polynomialAncestorRows steps).reverse s.left s.v s.w s.u).denominator ≠ 0
    rw [he, map_mul]
    exact mul_ne_zero ht hs

theorem polynomialAncestorRows_normalized_isUnit_det {σ K : Type*} [Field K]
    (steps : List (PolynomialReversal σ)) (φ : MvPolynomial σ ℤ →+* K)
    (h : ∀ s ∈ steps, φ s.v ≠ 0 ∧ φ s.w ≠ 0 ∧ φ s.u ≠ 0) :
    IsUnit ((polynomialAncestorRows steps).normalized φ).det := by
  induction steps with
  | nil =>
    simp [polynomialAncestorRows, PolynomialGiantRows.identity,
      PolynomialGiantRows.normalized, GiantRows.identity, GiantRows.det]
  | cons s steps ih =>
    have ht := ih (fun t ht => h t (by simp [ht]))
    have hs := h s (by simp)
    have hd := polynomialAncestorRows_denominator_ne_zero steps φ
      (fun t ht => (h t (by simp [ht])).2.2)
    change IsUnit (((polynomialAncestorRows steps).reverse s.left s.v s.w s.u).normalized φ).det
    rw [PolynomialGiantRows.normalized_reverse _ φ s.left s.v s.w s.u hd hs.1 hs.2.1 hs.2.2]
    exact GiantRows.isUnit_det_reverse _ ht _ _ _ _


theorem polynomialAncestorRows_numeratorLine_nonzero {σ K : Type*} [Field K]
    (steps : List (PolynomialReversal σ)) (φ : MvPolynomial σ ℤ →+* K)
    (h : ∀ s ∈ steps, φ s.v ≠ 0 ∧ φ s.w ≠ 0 ∧ φ s.u ≠ 0)
    (v w : MvPolynomial σ ℤ) (hv : φ v ≠ 0) (hw : φ w ≠ 0) :
    (((polynomialAncestorRows steps).numeratorLine v w).normalized φ).1 ≠ 0 ∨
      (((polynomialAncestorRows steps).numeratorLine v w).normalized φ).2 ≠ 0 := by
  have hd := polynomialAncestorRows_denominator_ne_zero steps φ (fun s hs => (h s hs).2.2)
  rw [PolynomialGiantRows.normalized_numeratorLine _ v w φ hd]
  have hdet := (polynomialAncestorRows_normalized_isUnit_det steps φ h).ne_zero
  simpa only [Units.val_mk0] using GiantRows.numerator_nonzero
    ((polynomialAncestorRows steps).normalized φ) hdet (Units.mk0 (φ v) hv) (Units.mk0 (φ w) hw)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/PolynomialValueBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

namespace PolynomialGiantRows

variable {σ : Type*}

def ValueLE (T : PolynomialGiantRows σ) (φ : MvPolynomial σ ℤ →+* ℝ) (H : ℝ) : Prop :=
  |φ T.rows.a| ≤ H ∧ |φ T.rows.b| ≤ H ∧ |φ T.rows.c| ≤ H ∧
    |φ T.rows.d| ≤ H ∧ |φ T.denominator| ≤ H

theorem valueLE_identity (φ : MvPolynomial σ ℤ →+* ℝ) :
    (identity : PolynomialGiantRows σ).ValueLE φ 1 := by
  simp [ValueLE, identity, GiantRows.identity]

theorem valueLE_reverse (T : PolynomialGiantRows σ) (φ : MvPolynomial σ ℤ →+* ℝ)
    (left : Bool) (v w u : MvPolynomial σ ℤ) (H L : ℝ)
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hT : T.ValueLE φ H)
    (hv : |φ v| ≤ L) (hw : |φ w| ≤ L) (hu : |φ u| ≤ L) :
    (T.reverse left v w u).ValueLE φ (2 * L * H) := by
  obtain ⟨ha, hb, hc, hd, hden⟩ := hT
  have hm (f g : MvPolynomial σ ℤ) (hf : |φ f| ≤ L) (hg : |φ g| ≤ H) :
      |φ (f * g)| ≤ L * H := by
    rw [map_mul, abs_mul]
    exact mul_le_mul hf hg (abs_nonneg _) hL
  have hs (f g : MvPolynomial σ ℤ) (hf : |φ f| ≤ L * H) (hg : |φ g| ≤ L * H) :
      |φ (f - g)| ≤ 2 * L * H := by
    rw [map_sub]
    exact (abs_sub _ _).trans (by linarith)
  have htwice : L * H ≤ 2 * L * H := by nlinarith
  have hden' : |φ (T.denominator * u)| ≤ 2 * L * H := by
    rw [mul_comm T.denominator u]
    exact (hm u T.denominator hu hden).trans htwice
  cases left <;> simp only [reverse, Bool.false_eq_true, ite_false, ite_true, ValueLE]
  · exact ⟨hs _ _ (hm v T.rows.c hv hc) (hm w T.rows.a hw ha),
      hs _ _ (hm v T.rows.d hv hd) (hm w T.rows.b hw hb),
      (hm _ _ hu hc).trans htwice, (hm _ _ hu hd).trans htwice, hden'⟩
  · exact ⟨(hm _ _ hu ha).trans htwice, (hm _ _ hu hb).trans htwice,
      hs _ _ (hm v T.rows.c hv hc) (hm w T.rows.a hw ha),
      hs _ _ (hm v T.rows.d hv hd) (hm w T.rows.b hw hb), hden'⟩

theorem minor_value_le (φ : MvPolynomial σ ℤ →+* ℝ) (a b c d : MvPolynomial σ ℤ)
    (H : ℝ) (hH : 0 ≤ H) (ha : |φ a| ≤ H) (hb : |φ b| ≤ H)
    (hc : |φ c| ≤ H) (hd : |φ d| ≤ H) : |φ (a * d - b * c)| ≤ 2 * H ^ 2 := by
  have h₁ : |φ a * φ d| ≤ H * H := by
    rw [abs_mul]
    exact mul_le_mul ha hd (abs_nonneg _) hH
  have h₂ : |φ b * φ c| ≤ H * H := by
    rw [abs_mul]
    exact mul_le_mul hb hc (abs_nonneg _) hH
  simp only [map_sub, map_mul]
  exact (abs_sub _ _).trans (by nlinarith)

end PolynomialGiantRows

theorem polynomialAncestorRows_value {σ : Type*} (steps : List (PolynomialReversal σ))
    (φ : MvPolynomial σ ℤ →+* ℝ) (L : ℝ) (hL : 0 ≤ L)
    (h : ∀ s ∈ steps, |φ s.v| ≤ L ∧ |φ s.w| ≤ L ∧ |φ s.u| ≤ L) :
    (polynomialAncestorRows steps).ValueLE φ ((2 * L) ^ steps.length) := by
  induction steps with
  | nil => simpa only [polynomialAncestorRows, List.length_nil, pow_zero] using
      PolynomialGiantRows.valueLE_identity φ
  | cons s steps ih =>
    have hs := h s (by simp)
    have ht := ih (fun t ht => h t (by simp [ht]))
    have he : 2 * L * (2 * L) ^ steps.length = (2 * L) ^ (s :: steps).length := by
      rw [List.length_cons, pow_succ]
      ring
    rw [← he]
    exact PolynomialGiantRows.valueLE_reverse _ φ s.left s.v s.w s.u _ L
      (pow_nonneg (by positivity) _) hL ht hs.1 hs.2.1 hs.2.2


theorem log_abs_le_of_power_bound (x H : ℝ) (n : ℕ) (hx : x ≠ 0)
    (hbound : |x| ≤ H ^ n) : Real.log |x| ≤ (n : ℝ) * Real.log H := by
  have h := Real.log_le_log (abs_pos.mpr hx) hbound
  rwa [Real.log_pow] at h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/IntegerPolynomialBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem integerPolynomial_rational_eval {σ : Type*} (x : σ → ℤ)
    (F : MvPolynomial σ ℤ) :
    MvPolynomial.eval (fun i => (x i : ℚ)) (MvPolynomial.map (Int.castRingHom ℚ) F) =
      ((MvPolynomial.eval₂Hom (RingHom.id ℤ) x F : ℤ) : ℚ) := by
  rw [MvPolynomial.eval_map]
  symm
  simpa [Int.castRingHom] using
    (MvPolynomial.map_eval₂Hom (RingHom.id ℤ) x (Int.castRingHom ℚ) F)

theorem integerPolynomial_rational_zero_iff {σ : Type*} (F : MvPolynomial σ ℤ) :
    MvPolynomial.map (Int.castRingHom ℚ) F = 0 ↔ F = 0 := by
  have hi : Function.Injective (MvPolynomial.map (Int.castRingHom ℚ) :
      MvPolynomial σ ℤ → MvPolynomial σ ℚ) := MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  constructor
  · intro h
    apply hi
    simpa using h
  · intro h
    simp [h]

theorem integerPolynomial_rational_degree {σ : Type*} (F : MvPolynomial σ ℤ) :
    (MvPolynomial.map (Int.castRingHom ℚ) F).totalDegree = F.totalDegree := by
  simp only [MvPolynomial.totalDegree,
    MvPolynomial.support_map_of_injective F (show Function.Injective (Int.castRingHom ℚ) from
      Int.cast_injective)]


theorem int_prime_divisor_card_le (P : Finset ℕ) (z : ℤ) (hz : z ≠ 0)
    (hprime : ∀ p ∈ P, p.Prime) (B H : ℝ) (hB : 0 < B)
    (hsize : ∀ p ∈ P, B ≤ Real.log (p : ℝ)) (hvalue : |(z : ℝ)| ≤ H) :
    ((P.filter fun p => p ∣ z.natAbs).card : ℝ) ≤ Real.log H / B := by
  have hzpos : 0 < z.natAbs := Int.natAbs_pos.mpr hz
  have hcast : (z.natAbs : ℝ) = |(z : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hlog : Real.log (z.natAbs : ℝ) ≤ Real.log H :=
    Real.log_le_log (by exact_mod_cast hzpos) (hcast ▸ hvalue)
  apply prime_divisor_card_le P hzpos hprime B (Real.log H / B) hB hsize
  simpa only [div_mul_cancel₀ _ hB.ne'] using hlog


theorem int_prime_divisor_card_le_power (P : Finset ℕ) (z : ℤ) (hz : z ≠ 0)
    (hprime : ∀ p ∈ P, p.Prime) (B H : ℝ) (n : ℕ) (hB : 0 < B)
    (hsize : ∀ p ∈ P, B ≤ Real.log (p : ℝ)) (hvalue : |(z : ℝ)| ≤ H ^ n) :
    ((P.filter fun p => p ∣ z.natAbs).card : ℝ) ≤ (n : ℝ) * Real.log H / B := by
  have h := int_prime_divisor_card_le P z hz hprime B (H ^ n) hB hsize hvalue
  simpa only [Real.log_pow] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/AnchorPairCode.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

def anchorSignPair (α ε : ℤ) (t : Bool) : ℤ × ℤ :=
  if t then (1, -α * ε) else (-α * ε, 1)

theorem transferCopySign_sq (t : Bool) : transferCopySign t ^ 2 = 1 := by
  cases t <;> rfl

theorem transferCopySign_injective : Function.Injective transferCopySign := by
  intro a b h
  cases a <;> cases b <;> simp_all [transferCopySign]


theorem transferred_anchor_pair {H Y : Type*}
    (b : Option (H ⊕ Y) → Option (H ⊕ Y) → ℤ) (a i : H) (α ε : ℤ)
    (hε : ε = 1 ∨ ε = -1)
    (hincoming : b (some (.inl a)) (some (.inl i)) = ε)
    (hpivot : b (some (.inl a)) none = α) (t : Bool) :
    (transferCopySign t * ε * transferredGraph b (.inl (true, a)) (.inl (t, i)),
      transferCopySign t * ε * transferredGraph b (.inl (false, a)) (.inl (t, i))) =
      anchorSignPair α ε t := by
  rcases hε with rfl | rfl <;> cases t <;>
    simp [anchorSignPair, transferredGraph, transferCopySign, hincoming, hpivot]


theorem transferred_anchor_code_preserved {H Y : Type*}
    (b : Option (H ⊕ Y) → Option (H ⊕ Y) → ℤ) (y : Y) (i : H)
    (ε : ℤ) (t : Bool) :
    (transferCopySign t * ε) * transferredGraph b (.inr y) (.inl (t, i)) =
      ε * b (some (.inr y)) (some (.inl i)) := by
  cases t <;> simp [transferredGraph, transferCopySign]

theorem anchorSignPair_determines_parity (α ε ε' : ℤ) (t t' : Bool)
    (hα : α = 1 ∨ α = -1)
    (h : anchorSignPair α ε t = anchorSignPair α ε' t') : ε = ε' := by
  rcases hα with rfl | rfl <;> cases t <;> cases t' <;>
    simp only [anchorSignPair, Bool.false_eq_true, ite_false, ite_true,
      Prod.mk.injEq, neg_one_mul, neg_neg, one_mul] at h <;> omega

def copyPathParity (t : ℕ → Bool) : ℕ → ℤ
  | 0 => 1
  | j + 1 => transferCopySign (t j) * copyPathParity t j

theorem copyPathParity_sign (t : ℕ → Bool) (j : ℕ) :
    copyPathParity t j = 1 ∨ copyPathParity t j = -1 := by
  induction j with
  | zero => exact Or.inl rfl
  | succ j ih =>
    rcases ih with h | h <;> cases ht : t j <;>
      simp [copyPathParity, ht, transferCopySign, h]

def finiteCopyPath {n : ℕ} (t : Fin n → Bool) (j : ℕ) : Bool :=
  if h : j < n then t ⟨j, h⟩ else false

def finiteAnchorCode {n : ℕ} (α : Fin n → ℤ) (t : Fin n → Bool) : Fin n → ℤ × ℤ :=
  fun j => anchorSignPair (α j) (copyPathParity (finiteCopyPath t) j) (t j)

def finalCopyParity {n : ℕ} (t : Fin n → Bool) : ℤ := copyPathParity (finiteCopyPath t) n

theorem finiteAnchorCode_prefix_parity {n : ℕ} (α : Fin n → ℤ)
    (hα : ∀ j, α j = 1 ∨ α j = -1) (t t' : Fin n → Bool)
    (hcode : finiteAnchorCode α t = finiteAnchorCode α t') (j : Fin n) :
    copyPathParity (finiteCopyPath t) j = copyPathParity (finiteCopyPath t') j := by
  exact anchorSignPair_determines_parity _ _ _ _ _ (hα j) (congrFun hcode j)


theorem finiteAnchorCode_final_injective {n : ℕ} (α : Fin n → ℤ)
    (hα : ∀ j, α j = 1 ∨ α j = -1) :
    Function.Injective (fun t : Fin n → Bool => (finiteAnchorCode α t, finalCopyParity t)) := by
  intro t t' he
  have hcode := congrArg Prod.fst he
  have hfinal := congrArg Prod.snd he
  funext j
  have hbefore := finiteAnchorCode_prefix_parity α hα t t' hcode j
  have hafter : copyPathParity (finiteCopyPath t) (j.val + 1) =
      copyPathParity (finiteCopyPath t') (j.val + 1) := by
    by_cases hj : j.val + 1 < n
    · exact finiteAnchorCode_prefix_parity α hα t t' hcode ⟨j.val + 1, hj⟩
    · have hjn : j.val + 1 = n := by omega
      simpa only [hjn, finalCopyParity] using hfinal
  simp only [copyPathParity, finiteCopyPath, j.isLt, dite_true, Fin.eta] at hafter
  rw [hbefore] at hafter
  apply transferCopySign_injective
  exact mul_right_cancel₀ (by rcases copyPathParity_sign (finiteCopyPath t') j with h | h <;> omega) hafter

theorem card_anchorCode_fiber_le_two {n : ℕ} (α : Fin n → ℤ)
    (hα : ∀ j, α j = 1 ∨ α j = -1) (code : Fin n → ℤ × ℤ) :
    Fintype.card {t : Fin n → Bool // finiteAnchorCode α t = code} ≤ 2 := by
  classical
  let f : {t : Fin n → Bool // finiteAnchorCode α t = code} → Bool :=
    fun t => decide (finalCopyParity t.val = 1)
  have hf : Function.Injective f := by
    intro t t' he
    apply Subtype.ext
    apply finiteAnchorCode_final_injective α hα
    apply Prod.ext
    · exact t.property.trans t'.property.symm
    · have ht := copyPathParity_sign (finiteCopyPath t.val) n
      have ht' := copyPathParity_sign (finiteCopyPath t'.val) n
      change decide (finalCopyParity t.val = 1) = decide (finalCopyParity t'.val = 1) at he
      rcases ht with ht | ht <;> rcases ht' with ht' | ht' <;>
        simp only [finalCopyParity] at he ⊢ <;> simp_all
  simpa only [Fintype.card_bool] using Fintype.card_le_of_injective f hf

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/PivotTargetScale.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

def pivotCoefficients (k : ℕ) (J : ℝ) (a Δ : Fin k → ℝ) : List ℝ :=
  List.ofFn (fun i => (2 : ℝ) ^ i.val * J + a i - Δ i)

def pivotTargets (k : ℕ) (J : ℝ) (a Δ : Fin k → ℝ) : List ℝ :=
  backwardTargets (pivotCoefficients k J a Δ)

theorem pivotTargets_recurrence (k : ℕ) (J : ℝ) (a Δ : Fin k → ℝ) (i : Fin k) :
    (pivotTargets k J a Δ)[i.val]'(by
      simpa only [pivotTargets, backwardTargets_length, pivotCoefficients,
        List.length_ofFn] using i.isLt) =
      (2 : ℝ) ^ i.val * J + a i - Δ i +
        ((pivotTargets k J a Δ).drop (i.val + 1)).sum := by
  have hi : i.val < (pivotCoefficients k J a Δ).length := by
    simpa only [pivotCoefficients, List.length_ofFn] using i.isLt
  simpa [pivotTargets, pivotCoefficients] using
    backwardTargets_get (pivotCoefficients k J a Δ) i.val hi

theorem pivotCoefficient_bounds (k : ℕ) (J τ : ℝ) (a Δ : Fin k → ℝ)
    (hτ : 0 < τ) (hJlo : τ / 2 ≤ J) (hJhi : J ≤ 4 * τ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 4 * τ)
    (hΔ : ∀ i, 0 ≤ Δ i ∧ Δ i ≤ (2 : ℝ) ^ i.val * τ / 4) (i : Fin k) :
    (2 : ℝ) ^ i.val * τ / 4 ≤ (2 : ℝ) ^ i.val * J + a i - Δ i ∧
      (2 : ℝ) ^ i.val * J + a i - Δ i ≤ 8 * (2 : ℝ) ^ k * τ := by
  have hpow : (0 : ℝ) < 2 ^ i.val := by positivity
  have hpow1 : (1 : ℝ) ≤ 2 ^ i.val := one_le_pow₀ (by norm_num)
  have hpowk : (2 : ℝ) ^ i.val ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) i.isLt.le
  have hjl := mul_le_mul_of_nonneg_left hJlo hpow.le
  have hjh := mul_le_mul_of_nonneg_left hJhi hpow.le
  have hτpow := mul_le_mul_of_nonneg_right hpow1 hτ.le
  have hτpowk := mul_le_mul_of_nonneg_right hpowk hτ.le
  constructor <;> nlinarith [ha i, hΔ i]

theorem pivotTargets_bounds (k : ℕ) (hk : 0 < k) (J τ : ℝ) (a Δ : Fin k → ℝ)
    (hτ : 0 < τ) (hJlo : τ / 2 ≤ J) (hJhi : J ≤ 4 * τ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 4 * τ)
    (hΔ : ∀ i, 0 ≤ Δ i ∧ Δ i ≤ (2 : ℝ) ^ i.val * τ / 4) :
    (pivotTargets k J a Δ).length = k ∧
      (pivotTargets k J a Δ).sum ≤ 8 * (4 : ℝ) ^ k * τ ∧
      ∀ T ∈ pivotTargets k J a Δ,
        (2 : ℝ) ^ (k - 1) * τ / 4 ≤ T ∧ T ≤ 8 * (4 : ℝ) ^ k * τ := by
  let cs := pivotCoefficients k J a Δ
  have hcslen : cs.length = k := by simp [cs, pivotCoefficients]
  have hcsne : cs ≠ [] := by intro h; have := congrArg List.length h; simp [hcslen] at this; omega
  have hcs : ∀ c ∈ cs, 0 ≤ c ∧ c ≤ 8 * (2 : ℝ) ^ k * τ := by
    dsimp [cs, pivotCoefficients]
    rw [List.forall_mem_ofFn_iff]
    intro i
    have h := pivotCoefficient_bounds k J τ a Δ hτ hJlo hJhi ha hΔ i
    exact ⟨(by positivity : 0 ≤ (2 : ℝ) ^ i.val * τ / 4).trans h.1, h.2⟩
  have he : (2 : ℝ) ^ k * 2 ^ k = (4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  have hmaxpos : 0 ≤ 8 * (2 : ℝ) ^ k * τ := by positivity
  have hsum : (backwardTargets cs).sum ≤ 8 * (4 : ℝ) ^ k * τ := by
    have h := backwardTargets_sum_upper cs (8 * (2 : ℝ) ^ k * τ) (fun c hc => (hcs c hc).2)
    rw [hcslen] at h
    have heq : (8 * (2 : ℝ) ^ k * τ) * (2 : ℝ) ^ k = 8 * (4 : ℝ) ^ k * τ := by
      calc
        _ = 8 * ((2 : ℝ) ^ k * 2 ^ k) * τ := by ring
        _ = _ := by rw [he]
    rw [← heq]
    nlinarith
  have hlast : (2 : ℝ) ^ (k - 1) * τ / 4 ≤ cs.getLast hcsne := by
    have heq := List.getLast_ofFn (f := fun i : Fin k => (2 : ℝ) ^ i.val * J + a i - Δ i)
      (show List.ofFn (fun i : Fin k => (2 : ℝ) ^ i.val * J + a i - Δ i) ≠ [] from hcsne)
    have hb := (pivotCoefficient_bounds k J τ a Δ hτ hJlo hJhi ha hΔ
      ⟨k - 1, by omega⟩).1
    exact hb.trans_eq heq.symm
  refine ⟨(backwardTargets_length cs).trans hcslen, hsum, ?_⟩
  intro T hT
  have hT' : T ∈ backwardTargets cs := hT
  refine ⟨hlast.trans (backwardTargets_lower_last cs hcsne (fun c hc => (hcs c hc).1) T hT'), ?_⟩
  exact (List.single_le_sum (backwardTargets_nonneg cs (fun c hc => (hcs c hc).1)) T hT').trans hsum

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterTargetGaps.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter

noncomputable def characterBaseGap (B z m : ℝ) : ℝ := (B + 20 * Real.log z) * m

noncomputable def characterPivotGap (B z m : ℝ) (i : ℕ) : ℝ :=
  (2 : ℝ) ^ i * characterBaseGap B z m + (4 : ℝ) ^ (i + 1) * Real.sqrt m

theorem eventual_character_target_gaps (k : ℕ) (B z α : ℝ)
    (hB : 0 ≤ B) (hz : 1 ≤ z) (hα : 0 < α) :
    ∀ᶠ L : ℝ in atTop, ∀ m τ : ℝ, 0 ≤ m → m ≤ z * L → Real.exp (α * L) ≤ τ →
      0 ≤ characterBaseGap B z m ∧ characterBaseGap B z m ≤ τ / 4 ∧
      ∀ i < k, 0 ≤ characterPivotGap B z m i ∧
        characterPivotGap B z m i ≤ (2 : ℝ) ^ i * τ / 4 := by
  let D := B + 20 * Real.log z
  let C := (2 : ℝ) ^ k * D + (4 : ℝ) ^ (k + 1)
  have hlog : 0 ≤ Real.log z := Real.log_nonneg hz
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hDC : D ≤ C := by
    have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have h4 : (0 : ℝ) ≤ 4 ^ (k + 1) := by positivity
    have h := mul_le_mul_of_nonneg_right h2 hD
    dsimp [C]
    linarith
  have hp := (isLittleO_pow_exp_pos_mul_atTop 1 hα).const_mul_left (4 * C * z)
  have hc := (isLittleO_pow_exp_pos_mul_atTop 0 hα).const_mul_left (4 * C)
  have hb := (hp.add hc).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hb, eventually_ge_atTop (0 : ℝ)] with L hlarge hL m τ hm hmL hτ
  have hlarge' : 4 * C * (z * L + 1) ≤ τ := by
    have hbound := (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), pow_one, pow_zero, mul_one, one_mul]
        using hlarge)
    nlinarith only [hbound, hτ]
  have hbase : characterBaseGap B z m ≤ C * (z * L + 1) := by
    change D * m ≤ _
    have h1 := mul_le_mul_of_nonneg_right hDC hm
    have h2 := mul_le_mul_of_nonneg_left hmL hC
    nlinarith
  have hτpos : 0 < τ := (Real.exp_pos _).trans_le hτ
  refine ⟨mul_nonneg hD hm, by linarith, ?_⟩
  intro i hi
  have hi2 : (2 : ℝ) ^ i ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hi.le
  have hi4 : (4 : ℝ) ^ (i + 1) ≤ 4 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hsqrt : Real.sqrt m ≤ m + 1 := by
    have hs := Real.sq_sqrt hm
    have hn := Real.sqrt_nonneg m
    nlinarith [sq_nonneg (Real.sqrt m - 1)]
  have hgap : characterPivotGap B z m i ≤ C * (m + 1) := by
    have h1 := mul_le_mul_of_nonneg_right hi2 (mul_nonneg hD hm)
    have h2 := mul_le_mul hi4 hsqrt (Real.sqrt_nonneg m) (by positivity : (0 : ℝ) ≤ 4 ^ (k + 1))
    change (2 : ℝ) ^ i * (D * m) + (4 : ℝ) ^ (i + 1) * Real.sqrt m ≤
      ((2 : ℝ) ^ k * D + (4 : ℝ) ^ (k + 1)) * (m + 1)
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 ^ k by positivity) hD]
  have hgap' : characterPivotGap B z m i ≤ τ / 4 := by
    have h := mul_le_mul_of_nonneg_left hmL hC
    linarith
  have hpow : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have hscale := mul_le_mul_of_nonneg_right hpow hτpos.le
  refine ⟨by dsimp [characterPivotGap, characterBaseGap]; positivity, ?_⟩
  nlinarith

end Ostmann

end OAI

end
