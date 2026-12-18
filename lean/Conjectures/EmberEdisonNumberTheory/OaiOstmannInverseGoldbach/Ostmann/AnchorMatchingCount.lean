import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RepeatRemovalAsymptotics
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ProgressionCharacterCancellation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterDepthChoice
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PolynomialVariableSupport
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SampleEqualityPatterns
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Equiv.Prod
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LeafFrequencyBudget
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterTargetGaps

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/OneSidedCharacterBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate Classical


noncomputable def progressionCorrelationWeight {A I B : Type*} (N : I → ℕ)
    (e : A ≃ Σ i, Fin (N i)) (η : A → ℝ) (W : B → A → ℂ)
    (q r : B) (i : I) (j : ℕ) : ℂ :=
  if hj : j < N i then
    let x := e.symm ⟨i, ⟨j, hj⟩⟩
    (η x : ℂ) * (W q x * conj (W r x))
  else 0

theorem partitioned_character_correlation {A I : Type*} [Fintype A] [Fintype I]
    (N a M : I → ℕ) (e : A ≃ Σ i, Fin (N i)) (value : A → ℕ)
    (hvalue : ∀ i (j : Fin (N i)), value (e.symm ⟨i, j⟩) = a i + M i * j.val)
    (η : A → ℝ) (W₁ W₂ : A → ℂ)
    {q r : ℕ} [NeZero q] [NeZero r] (hqr : q.Coprime r)
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hχ : χ ≠ 1)
    (hM : ∀ i, (M i).Coprime (q * r)) (V : ℝ)
    (hvar : ∑ i, discreteVariation
      (progressionCorrelationWeight N e η (fun b : Bool => if b then W₁ else W₂) true false i)
      (N i) ≤ V) :
    ‖∑ x, (η x : ℂ) * ((χ (value x : ZMod q) * W₁ x) *
      conj (ψ (value x : ZMod r) * W₂ x))‖ ≤ V * (q * r) := by
  let w := progressionCorrelationWeight N e η (fun b : Bool => if b then W₁ else W₂) true false
  have he : (∑ x, (η x : ℂ) * ((χ (value x : ZMod q) * W₁ x) *
        conj (ψ (value x : ZMod r) * W₂ x))) =
      ∑ i, ∑ j ∈ Finset.range (N i), w i j *
        (χ ((a i + M i * j : ℕ) : ZMod q) * conj (ψ ((a i + M i * j : ℕ) : ZMod r))) := by
    rw [← e.symm.sum_comp (fun x => (η x : ℂ) * ((χ (value x : ZMod q) * W₁ x) *
      conj (ψ (value x : ZMod r) * W₂ x))), Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    have hp (j : Fin (N i)) :
        (η (e.symm ⟨i, j⟩) : ℂ) *
          ((χ (value (e.symm ⟨i, j⟩) : ZMod q) * W₁ (e.symm ⟨i, j⟩)) *
            conj (ψ (value (e.symm ⟨i, j⟩) : ZMod r) * W₂ (e.symm ⟨i, j⟩))) =
        w i j.val * (χ ((a i + M i * j.val : ℕ) : ZMod q) *
          conj (ψ ((a i + M i * j.val : ℕ) : ZMod r))) := by
      simp only [w, progressionCorrelationWeight, dite_eq_left j.isLt,
        ite_true, Bool.false_eq_true, ite_false, hvalue, map_mul]
      ring
    simp_rw [hp]
    exact Fin.sum_univ_eq_sum_range
      (fun j => w i j * (χ ((a i + M i * j : ℕ) : ZMod q) *
        conj (ψ ((a i + M i * j : ℕ) : ZMod r)))) (N i)
  rw [he]
  exact character_interval_pieces_bound hqr χ ψ hχ a M N hM w V hvar


theorem one_sided_character_bound {A I : Type*} [Fintype A] [Fintype I]
    (Q : Finset ℕ) (hprime : ∀ q ∈ Q, q.Prime)
    (χ : ∀ q : Q, DirichletCharacter ℂ (q : ℕ)) (hnonprincipal : ∀ q, χ q ≠ 1)
    (N a M : I → ℕ) (e : A ≃ Σ i, Fin (N i)) (value : A → ℕ)
    (hvalue : ∀ i (j : Fin (N i)), value (e.symm ⟨i, j⟩) = a i + M i * j.val)
    (hM : ∀ i (q : Q), (M i).Coprime (q : ℕ))
    (μ η : A → ℝ) (ν : Q → ℝ) (U : A → ℂ) (V : Q → ℂ) (W : Q → A → ℂ)
    (C α H B Z : ℝ) (Bq : ℕ) (hC : 0 ≤ C) (hα : 0 ≤ α) (hH : 0 ≤ H) (hZ : 0 ≤ Z)
    (hμ : ∀ p, 0 ≤ μ p) (hmassμ : ∑ p, μ p ≤ 1)
    (hdom : ∀ p, μ p ≤ C * η p) (hη : ∀ p, 0 ≤ η p) (hmassη : ∑ p, η p ≤ H)
    (hν : ∀ q, 0 ≤ ν q) (hmassν : ∑ q, ν q ≤ 1) (hatom : ∀ q, ν q ≤ α)
    (hU : ∀ p, ‖U p‖ ≤ 1) (hV : ∀ q, ‖V q‖ ≤ 1)
    (hW : ∀ q p, ‖W q p‖ ≤ B) (hBq : ∀ q : Q, (q : ℕ) ≤ Bq)
    (hvar : ∀ q r : Q, q ≠ r → ∑ i, discreteVariation
      (progressionCorrelationWeight N e η W q r i) (N i) ≤ Z) :
    ‖∑ p, (μ p : ℂ) * (U p * ∑ q : Q, (ν q : ℂ) * V q *
      (χ q (value p : ZMod (q : ℕ)) * W q p))‖ ^ 2 ≤
      C * (α * (H * B ^ 2) + Z * (Bq : ℝ) ^ 2) := by
  let F : Q → A → ℂ := fun q p => χ q (value p : ZMod (q : ℕ)) * W q p
  have hF (q : Q) (p : A) : ‖F q p‖ ≤ B := by
    change ‖χ q (value p : ZMod (q : ℕ)) * W q p‖ ≤ B
    rw [norm_mul]
    exact (mul_le_mul ((χ q).norm_le_one _) (hW q p) (norm_nonneg _) (by norm_num)).trans_eq (one_mul B)
  apply one_sided_cauchy_of_offdiagonal μ η ν U V F C α H B (Z * (Bq : ℝ) ^ 2)
    hC hα hH (mul_nonneg hZ (sq_nonneg _)) hμ hmassμ hdom hη hmassη hν hmassν hatom hU hV hF
  intro q r hqr
  have : NeZero (q : ℕ) := ⟨(hprime q q.property).ne_zero⟩
  have : NeZero (r : ℕ) := ⟨(hprime r r.property).ne_zero⟩
  have hcop : (q : ℕ).Coprime (r : ℕ) :=
    (Nat.coprime_primes (hprime q q.property) (hprime r r.property)).mpr
      (fun he => hqr (Subtype.ext he))
  have hv : ∑ i, discreteVariation
      (progressionCorrelationWeight N e η (fun b : Bool => if b then W q else W r) true false i)
      (N i) ≤ Z := by
        have hw : progressionCorrelationWeight N e η
            (fun b : Bool => if b then W q else W r) true false =
            progressionCorrelationWeight N e η W q r := by
          funext i j
          unfold progressionCorrelationWeight
          split_ifs <;> rfl
        rw [hw]
        exact hvar q r hqr
  have hb := partitioned_character_correlation N a M e value hvalue η (W q) (W r) hcop
    (χ q) (χ r) (hnonprincipal q) (fun i => (hM i q).mul_right (hM i r)) Z hv
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ hZ
  have hq : (q : ℝ) ≤ Bq := by exact_mod_cast hBq q
  have hr : (r : ℝ) ≤ Bq := by exact_mod_cast hBq r
  simpa only [pow_two] using mul_le_mul hq hr (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/PolynomialLineBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

namespace PolynomialGiantRows

theorem numeratorLine_degree_le {σ : Type*} (T : PolynomialGiantRows σ)
    (v w : MvPolynomial σ ℤ) (D d : ℕ) (hT : T.DegreeLE D)
    (hv : v.totalDegree ≤ d) (hw : w.totalDegree ≤ d) :
    (T.numeratorLine v w).a.totalDegree ≤ D + d ∧
      (T.numeratorLine v w).b.totalDegree ≤ D + d := by
  obtain ⟨ha, hb, hc, hd, _⟩ := hT
  constructor <;> apply (MvPolynomial.totalDegree_sub _ _).trans <;> apply max_le
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)

theorem numeratorLine_value_le {σ : Type*} (T : PolynomialGiantRows σ)
    (v w : MvPolynomial σ ℤ) (φ : MvPolynomial σ ℤ →+* ℝ)
    (H U : ℝ) (hU : 0 ≤ U) (hT : T.ValueLE φ H)
    (hv : |φ v| ≤ U) (hw : |φ w| ≤ U) :
    |φ (T.numeratorLine v w).a| ≤ 2 * U * H ∧
      |φ (T.numeratorLine v w).b| ≤ 2 * U * H := by
  obtain ⟨ha, hb, hc, hd, _⟩ := hT
  have hm (f g : MvPolynomial σ ℤ) (hf : |φ f| ≤ U) (hg : |φ g| ≤ H) :
      |φ (f * g)| ≤ U * H := by
    rw [map_mul, abs_mul]
    exact mul_le_mul hf hg (abs_nonneg _) hU
  constructor
  · change |φ (v * T.rows.c - w * T.rows.a)| ≤ _
    rw [map_sub]
    exact (abs_sub _ _).trans (by linarith [hm v T.rows.c hv hc, hm w T.rows.a hw ha])
  · change |φ (v * T.rows.d - w * T.rows.b)| ≤ _
    rw [map_sub]
    exact (abs_sub _ _).trans (by linarith [hm v T.rows.d hv hd, hm w T.rows.b hw hb])

theorem numeratorLine_vars_subset {σ : Type*} [DecidableEq σ]
    (T : PolynomialGiantRows σ) (v w : MvPolynomial σ ℤ) (S : Finset σ)
    (hT : T.UsesOnly S) (hv : v.vars ⊆ S) (hw : w.vars ⊆ S) :
    (T.numeratorLine v w).a.vars ⊆ S ∧ (T.numeratorLine v w).b.vars ⊆ S := by
  have hm (f g : MvPolynomial σ ℤ) (hf : f.vars ⊆ S) (hg : g.vars ⊆ S) :
      (f * g).vars ⊆ S := (MvPolynomial.vars_mul f g).trans (Finset.union_subset hf hg)
  obtain ⟨ha, hb, hc, hd, _⟩ := hT
  constructor
  · exact (MvPolynomial.vars_sub_subset (p := v * T.rows.c) (q := w * T.rows.a)).trans
      (Finset.union_subset (hm v T.rows.c hv hc) (hm w T.rows.a hw ha))
  · exact (MvPolynomial.vars_sub_subset (p := v * T.rows.d) (q := w * T.rows.b)).trans
      (Finset.union_subset (hm v T.rows.d hv hd) (hm w T.rows.b hw hb))

end PolynomialGiantRows

theorem lineTestPolynomials_degree_le {σ J : Type*} (L : J → PolynomialGiantLine σ)
    (i : J) (D : ℕ) (hL : ∀ j, (L j).a.totalDegree ≤ D ∧ (L j).b.totalDegree ≤ D)
    (s : Bool ⊕ J) : (lineTestPolynomials L i s).totalDegree ≤ 2 * D := by
  rcases s with b | j
  · cases b
    · exact (hL i).1.trans (by omega)
    · exact (hL i).2.trans (by omega)
  · exact PolynomialGiantRows.minor_degree_le D (hL i).1 (hL i).2 (hL j).1 (hL j).2

theorem lineTestPolynomials_value_le {σ J : Type*} (L : J → PolynomialGiantLine σ)
    (i : J) (φ : MvPolynomial σ ℤ →+* ℝ) (H : ℝ) (hH : 1 ≤ H)
    (hL : ∀ j, |φ (L j).a| ≤ H ∧ |φ (L j).b| ≤ H)
    (s : Bool ⊕ J) : |φ (lineTestPolynomials L i s)| ≤ 2 * H ^ 2 := by
  have hH0 : 0 ≤ H := by linarith
  have hh : H ≤ 2 * H ^ 2 := by nlinarith
  rcases s with b | j
  · cases b
    · exact (hL i).1.trans hh
    · exact (hL i).2.trans hh
  · exact PolynomialGiantRows.minor_value_le φ _ _ _ _ H hH0
      (hL i).1 (hL i).2 (hL j).1 (hL j).2

theorem lineTestPolynomials_vars_subset {σ J : Type*} [DecidableEq σ]
    (L : J → PolynomialGiantLine σ) (i : J) (S : Finset σ)
    (hL : ∀ j, (L j).a.vars ⊆ S ∧ (L j).b.vars ⊆ S) (s : Bool ⊕ J) :
    (lineTestPolynomials L i s).vars ⊆ S := by
  rcases s with b | j
  · cases b
    · exact (hL i).1
    · exact (hL i).2
  · exact PolynomialGiantRows.minor_usesOnly (hL i).1 (hL i).2 (hL j).1 (hL j).2

theorem integerTestValue_real_cast {A : Type*} {n : ℕ} (value : A → ℤ)
    (F : MvPolynomial (Fin n) ℤ) (x : Fin n → A) :
    (integerTestValue value F x : ℝ) =
      MvPolynomial.eval₂Hom (Int.castRingHom ℝ) (fun j => (value (x j) : ℝ)) F := by
  simpa [integerTestValue, Int.castRingHom] using
    MvPolynomial.map_eval₂Hom (RingHom.id ℤ) (fun j => value (x j)) (Int.castRingHom ℝ) F

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/TreeCoordinates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

def reconstructedEntry {K : Type*} [Field K] (s sL sR u HL HR : K) : K :=
  (sL * HR - sR * HL) / (s * u)

def parentArgument {K : Type*} [Field K] (s D HL HR : K) : K := s / (D * HL * HR)

def childArgument {K : Type*} [Field K] (s D u H P : K) : K := s / (D * P * u * H)

theorem reconstructedEntry_relation {K : Type*} [Field K]
    (s sL sR u HL HR : K) (hs : s ≠ 0) (hu : u ≠ 0) :
    reconstructedEntry s sL sR u HL HR * (s * u) = sL * HR - sR * HL := by
  exact div_mul_cancel₀ _ (mul_ne_zero hs hu)

theorem tree_child_difference {K : Type*} [Field K]
    (s sL sR D u HL HR P : K)
    (hD : D ≠ 0) (hu : u ≠ 0) (hL : HL ≠ 0) (hR : HR ≠ 0) (hP : P ≠ 0)
    (hrel : P * (s * u) = sL * HR - sR * HL) :
    childArgument sL D u HL P - childArgument sR D u HR P = parentArgument s D HL HR := by
  unfold childArgument parentArgument
  field_simp
  linear_combination -hrel

theorem tree_child_ratio {K : Type*} [Field K]
    (sL sR D u HL HR P : K)
    (hsR : sR ≠ 0) (hD : D ≠ 0) (hu : u ≠ 0)
    (hL : HL ≠ 0) (hR : HR ≠ 0) (hP : P ≠ 0) :
    childArgument sL D u HL P / childArgument sR D u HR P = (sL / sR) * (HR / HL) := by
  unfold childArgument
  field_simp

theorem tree_reconstructed_square {K : Type*} [Field K]
    (s sL sR D u HL HR P : K)
    (hs : s ≠ 0) (hsL : sL ≠ 0) (hsR : sR ≠ 0)
    (hD : D ≠ 0) (hu : u ≠ 0) (hL : HL ≠ 0) (hR : HR ≠ 0) (hP : P ≠ 0) :
    P ^ 2 = (sL * sR / (s * D * u ^ 2)) *
      parentArgument s D HL HR /
        (childArgument sL D u HL P * childArgument sR D u HR P) := by
  unfold parentArgument childArgument
  field_simp

theorem tree_held_square {K : Type*} [Field K]
    (sPair sFree sHeld D u HFree HHeld P : K)
    (hsPair : sPair ≠ 0) (hsHeld : sHeld ≠ 0) (hD : D ≠ 0)
    (hu : u ≠ 0) (hFree : HFree ≠ 0) (hHeld : HHeld ≠ 0) (hP : P ≠ 0) :
    (childArgument sFree D u HFree P / childArgument sHeld D u HHeld P) /
        parentArgument sPair D HFree HHeld =
      (D * sFree / (sHeld * sPair)) * HHeld ^ 2 := by
  unfold childArgument parentArgument
  field_simp

theorem tree_product_ratio {G : Type*} [CommGroup G]
    (sL sR XL XR CL CR P m : G) :
    (sL / sR) * ((XR * CR * (P / m)) / (XL * CL * m)) =
      ((sL / sR) * (XR * CR * P / (XL * CL))) * (m⁻¹) ^ 2 := by
  simp [div_eq_mul_inv, pow_two, mul_assoc, mul_left_comm, mul_comm]

theorem children_eq_pair_coordinates {K : Type*} [Field K]
    (x z d t : K) (hz : z ≠ 0) (hd : d ≠ 0)
    (hdiff : x - z = d) (hratio : x / z = t) :
    (x, z) = (d * t / (t - 1), d / (t - 1)) := by
  have hxz : x ≠ z := by intro h; apply hd; rw [← hdiff, h, sub_self]
  rw [← hdiff, ← hratio]
  exact (pair_coordinates_reconstruct x z hz hxz).symm

theorem tree_children_eq_pair_coordinates {K : Type*} [Field K]
    (s sL sR D u HL HR P : K)
    (hs : s ≠ 0) (hsR : sR ≠ 0) (hD : D ≠ 0) (hu : u ≠ 0)
    (hL : HL ≠ 0) (hR : HR ≠ 0) (hP : P ≠ 0)
    (hrel : P * (s * u) = sL * HR - sR * HL) :
    (childArgument sL D u HL P, childArgument sR D u HR P) =
      (parentArgument s D HL HR * ((sL / sR) * (HR / HL)) /
        ((sL / sR) * (HR / HL) - 1),
       parentArgument s D HL HR / ((sL / sR) * (HR / HL) - 1)) := by
  apply children_eq_pair_coordinates
  · exact div_ne_zero hsR (by simp only [ne_eq, mul_eq_zero, hD, hP, hu, hR, or_self, not_false_eq_true])
  · exact div_ne_zero hs (mul_ne_zero (mul_ne_zero hD hL) hR)
  · exact tree_child_difference s sL sR D u HL HR P hD hu hL hR hP hrel
  · exact tree_child_ratio sL sR D u HL HR P hsR hD hu hL hR hP

theorem reconstructedEntry_zero_iff_ratio_one {K : Type*} [Field K]
    (s sL sR u HL HR : K) (hs : s ≠ 0) (hsR : sR ≠ 0)
    (hu : u ≠ 0) (hL : HL ≠ 0) :
    reconstructedEntry s sL sR u HL HR = 0 ↔ (sL / sR) * (HR / HL) = 1 := by
  have hden : sR * HL ≠ 0 := mul_ne_zero hsR hL
  have heq : (sL / sR) * (HR / HL) = (sL * HR) / (sR * HL) := by ring
  rw [heq, div_eq_one_iff_eq hden]
  unfold reconstructedEntry
  rw [div_eq_zero_iff, or_iff_left (mul_ne_zero hs hu), sub_eq_zero]

theorem tree_parent_fixed_product {K : Type*} [Field K]
    (s D XL XR CL CR P m : K) (hm : m ≠ 0) :
    parentArgument s D (XL * CL * m) (XR * CR * (P / m)) =
      s / (D * XL * CL * XR * CR * P) := by
  unfold parentArgument
  congr 1
  field_simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/TreeLeafProducts.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

abbrev TreeLeafTuple (U : Type*) : ℕ → Type _
  | 0 => U
  | n + 1 => TreeLeafTuple U n × TreeLeafTuple U n

instance treeLeafTupleFintype (U : Type*) [Fintype U] (n : ℕ) : Fintype (TreeLeafTuple U n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype U)
  | succ n ih => exact @instFintypeProd _ _ ih ih

abbrev treeLeafProduct {U : Type*} [CommMonoid U] : (n : ℕ) → TreeLeafTuple U n → U
  | 0, x => x
  | n + 1, xy => treeLeafProduct n xy.1 * treeLeafProduct n xy.2

def TreeLeafFiber (U : Type*) [CommGroup U] (n : ℕ) (P : U) :=
  {x : TreeLeafTuple U n // treeLeafProduct n x = P}

noncomputable instance treeLeafFiberFintype (U : Type*) [CommGroup U] [Fintype U]
    (n : ℕ) (P : U) : Fintype (TreeLeafFiber U n P) := by
  classical
  unfold TreeLeafFiber
  infer_instance

def treeLeafFiberZeroEquiv {U : Type*} [CommGroup U] (P : U) :
    TreeLeafFiber U 0 P ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨P, rfl⟩
  left_inv x := Subtype.ext x.property.symm
  right_inv x := by cases x; rfl

def treeLeafFiberSuccEquiv {U : Type*} [CommGroup U] (n : ℕ) (P : U) :
    TreeLeafFiber U (n + 1) P ≃
      Σ m : U, TreeLeafFiber U n m × TreeLeafFiber U n (P / m) where
  toFun x := ⟨treeLeafProduct n x.1.1, ⟨x.1.1, rfl⟩, ⟨x.1.2, by
    calc
      _ = (treeLeafProduct n x.1.1 * treeLeafProduct n x.1.2) /
          treeLeafProduct n x.1.1 := (mul_div_cancel_left _ _).symm
      _ = _ := congrArg (fun t => t / treeLeafProduct n x.1.1) x.property⟩⟩
  invFun x := ⟨(x.2.1.1, x.2.2.1), by
    change treeLeafProduct n x.2.1.1 * treeLeafProduct n x.2.2.1 = P
    rw [x.2.1.property, x.2.2.property]
    exact mul_div_cancel _ _⟩
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨m, ⟨a, ha⟩, ⟨b, hb⟩⟩
    dsimp at ha hb ⊢
    subst m
    rfl

theorem card_treeLeafTuple {U : Type*} [Fintype U] (n : ℕ) :
    Fintype.card (TreeLeafTuple U n) = Fintype.card U ^ (2 ^ n) := by
  induction n with
  | zero =>
    change Fintype.card U = Fintype.card U ^ (2 ^ 0)
    simp
  | succ n ih =>
    change Fintype.card (TreeLeafTuple U n × TreeLeafTuple U n) = _
    rw [Fintype.card_prod, ih, pow_succ (2 : ℕ), pow_mul, pow_two]

theorem card_treeLeafFiber {U : Type*} [CommGroup U] [Fintype U] (n : ℕ) (P : U) :
    Fintype.card (TreeLeafFiber U n P) = Fintype.card U ^ (2 ^ n - 1) := by
  induction n generalizing P with
  | zero => rw [Fintype.card_congr (treeLeafFiberZeroEquiv P)]; simp
  | succ n ih =>
    rw [Fintype.card_congr (treeLeafFiberSuccEquiv n P), Fintype.card_sigma]
    simp only [Fintype.card_prod, ih, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.cast_id]
    rw [← pow_add, ← pow_succ']
    congr 1
    have h : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    rw [pow_succ]
    omega

theorem sum_treeLeafFiber_succ {U R : Type*} [CommGroup U] [Fintype U]
    [AddCommMonoid R] (n : ℕ) (P : U) (f : TreeLeafTuple U (n + 1) → R) :
    (∑ x : TreeLeafFiber U (n + 1) P, f x.1) =
      ∑ m : U, ∑ a : TreeLeafFiber U n m, ∑ b : TreeLeafFiber U n (P / m),
        f (a.1, b.1) := by
  have h := (treeLeafFiberSuccEquiv n P).symm.sum_comp (fun x => f x.1)
  change (∑ x : (Σ m : U, TreeLeafFiber U n m × TreeLeafFiber U n (P / m)),
    f (x.2.1.1, x.2.2.1)) = _ at h
  simpa only [Fintype.sum_sigma, Fintype.sum_prod_type] using h.symm

theorem sum_treeLeafTuple_by_product {U R : Type*} [CommGroup U] [Fintype U]
    [AddCommMonoid R] (n : ℕ) (f : TreeLeafTuple U n → R) :
    (∑ x : TreeLeafTuple U n, f x) = ∑ P : U, ∑ x : TreeLeafFiber U n P, f x.1 := by
  classical
  have h := (Equiv.sigmaFiberEquiv (treeLeafProduct (U := U) n)).sum_comp f
  change (∑ x : (Σ P : U, TreeLeafFiber U n P), f x.2.1) = _ at h
  simpa only [Fintype.sum_sigma] using h.symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/TreeSplitCoordinates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

def splitSamplesAppendEquiv (A : Type) : (m n : ℕ) →
    SplitSamples A (m + n) ≃ SplitSamples A m × SplitSamples A n
  | 0, n => by
      let e : SplitSamples A n ≃ Unit × SplitSamples A n :=
        { toFun := fun x => ((), x)
          invFun := Prod.snd
          left_inv := fun _ => rfl
          right_inv := fun x => by rcases x with ⟨u, x⟩; cases u; rfl }
      simpa only [Nat.zero_add, SplitSamples] using e
  | m + 1, n => by
      have e := (Equiv.prodCongr (Equiv.refl A) (splitSamplesAppendEquiv A m n)).trans
        (Equiv.prodAssoc A (SplitSamples A m) (SplitSamples A n)).symm
      simpa only [Nat.succ_add, SplitSamples] using e


noncomputable def treeLeafSplitEquiv {G : Type} [CommGroup G] : (n : ℕ) → (P : G) →
    TreeLeafFiber G n P ≃ SplitSamples G (2 ^ n - 1)
  | 0, P => treeLeafFiberZeroEquiv P
  | n + 1, P => by
      let k := 2 ^ n - 1
      let e : TreeLeafFiber G (n + 1) P ≃ G × (SplitSamples G k × SplitSamples G k) :=
        (treeLeafFiberSuccEquiv n P).trans
          ((Equiv.sigmaCongrRight fun m =>
            Equiv.prodCongr (treeLeafSplitEquiv n m) (treeLeafSplitEquiv n (P / m))).trans
              (Equiv.sigmaEquivProd G (SplitSamples G k × SplitSamples G k)))
      have hcount : 2 ^ (n + 1) - 1 = k + k + 1 := by
        have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        dsimp [k]
        rw [pow_succ]
        omega
      have e' := e.trans (Equiv.prodCongr (Equiv.refl G) (splitSamplesAppendEquiv G k k).symm)
      simpa only [hcount, SplitSamples] using e'

theorem treeLeafSplit_average {G : Type} [CommGroup G] [Fintype G]
    (n : ℕ) (P : G) (F : SplitSamples G (2 ^ n - 1) → ℝ) :
    (Fintype.card (TreeLeafFiber G n P) : ℝ)⁻¹ *
        (∑ x : TreeLeafFiber G n P, F (treeLeafSplitEquiv n P x)) =
      (Fintype.card G : ℝ)⁻¹ ^ (2 ^ n - 1) * ∑ y, F y := by
  rw [(treeLeafSplitEquiv n P).sum_comp, card_treeLeafFiber, Nat.cast_pow, inv_pow]


theorem treeLeaf_sequentialSupport_le {G : Type} [CommGroup G] [Fintype G]
    (test : List G → G → Prop) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (htest : ∀ past, (Fintype.card G : ℝ)⁻¹ *
      (∑ x : G, if test past x then (1 : ℝ) else 0) ≤ ρ)
    (past : List G) (n : ℕ) (P : G) :
    (Fintype.card (TreeLeafFiber G n P) : ℝ)⁻¹ *
        (∑ x : TreeLeafFiber G n P,
          sequentialSupport test past (2 ^ n - 1) (treeLeafSplitEquiv n P x)) ≤
      ρ ^ (2 ^ n - 1) := by
  rw [treeLeafSplit_average]
  exact sequentialSupport_average_le test ρ hρ htest past (2 ^ n - 1)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/TreeProductDisintegration.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem sum_treeLeafTuple_dependent {G : Type} [CommGroup G] [Fintype G]
    (n : ℕ) (F : (P : G) → TreeLeafFiber G n P → ℝ) :
    (∑ x : TreeLeafTuple G n, F (treeLeafProduct n x) ⟨x, rfl⟩) =
      ∑ P : G, ∑ x : TreeLeafFiber G n P, F P x := by
  rw [sum_treeLeafTuple_by_product]
  apply Finset.sum_congr rfl
  intro P _
  apply Finset.sum_congr rfl
  rintro ⟨x, hx⟩ _
  cases hx
  rfl

theorem treeLeaf_average_by_product {G : Type} [CommGroup G] [Fintype G]
    (n : ℕ) (F : (P : G) → TreeLeafFiber G n P → ℝ) :
    (Fintype.card (TreeLeafTuple G n) : ℝ)⁻¹ *
        (∑ x : TreeLeafTuple G n, F (treeLeafProduct n x) ⟨x, rfl⟩) =
      (Fintype.card G : ℝ)⁻¹ * ∑ P : G,
        (Fintype.card (TreeLeafFiber G n P) : ℝ)⁻¹ * ∑ x, F P x := by
  rw [sum_treeLeafTuple_dependent]
  simp only [card_treeLeafTuple, card_treeLeafFiber, Nat.cast_pow]
  rw [← Finset.mul_sum, ← mul_assoc, ← mul_inv, ← pow_succ']
  have hcount : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel Nat.one_le_two_pow
  rw [hcount]


theorem treeLeaf_average_le {G : Type} [CommGroup G] [Fintype G]
    (n : ℕ) (F : (P : G) → TreeLeafFiber G n P → ℝ) (B : ℝ)
    (hF : ∀ P, (Fintype.card (TreeLeafFiber G n P) : ℝ)⁻¹ * ∑ x, F P x ≤ B) :
    (Fintype.card (TreeLeafTuple G n) : ℝ)⁻¹ *
        (∑ x : TreeLeafTuple G n, F (treeLeafProduct n x) ⟨x, rfl⟩) ≤ B := by
  rw [treeLeaf_average_by_product]
  calc
    _ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ _P : G, B :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun P _ => hF P) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = B := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/AnchorMatchingCount.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem card_anchor_slot_fiber_le {n m : ℕ} (α : Fin n → ℤ)
    (hα : ∀ j, α j = 1 ∨ α j = -1) (code : Fin n → ℤ × ℤ) :
    Fintype.card {x : (Fin n → Bool) × Fin m // finiteAnchorCode α x.1 = code} ≤ 2 * m := by
  calc
    _ = Fintype.card ({t : Fin n → Bool // finiteAnchorCode α t = code} × Fin m) :=
      Fintype.card_congr (slotFiberEquiv (finiteAnchorCode α) m code)
    _ = Fintype.card {t : Fin n → Bool // finiteAnchorCode α t = code} * m := by
      rw [Fintype.card_prod, Fintype.card_fin]
    _ ≤ _ := Nat.mul_le_mul_right m (card_anchorCode_fiber_le_two α hα code)


theorem card_anchor_matching_le {n m : ℕ} (α : Fin n → ℤ)
    (hα : ∀ j, α j = 1 ∨ α j = -1) :
    Fintype.card (PartitionMatching
      (fun x : (Fin n → Bool) × Fin m => finiteAnchorCode α x.1)
      (fun x : (Fin n → Bool) × Fin m => finiteAnchorCode α x.1)) ≤
      (2 * m) ^ (2 ^ n * m) := by
  let D := (Fin n → Bool) × Fin m
  let code : D → (Fin n → ℤ × ℤ) := fun x => finiteAnchorCode α x.1
  let f : PartitionMatching code code → ∀ x : D, {y : D // code y = code x} :=
    fun e x => ⟨e.val x, e.property x⟩
  have hf : Function.Injective f := by
    intro e e' he
    apply Subtype.ext
    apply Equiv.ext
    intro x
    exact congrArg Subtype.val (congrFun he x)
  calc
    _ ≤ Fintype.card (∀ x : D, {y : D // code y = code x}) :=
      Fintype.card_le_of_injective f hf
    _ = ∏ x : D, Fintype.card {y : D // code y = code x} := Fintype.card_pi
    _ ≤ ∏ _x : D, 2 * m := Finset.prod_le_prod fun x _ =>
      card_anchor_slot_fiber_le α hα (code x)
    _ = _ := by simp [D]

end Ostmann

end OAI

end
