import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterInstances
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SquareRatioCoefficient
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PairedFrequencyProjection
import Mathlib.Data.Fintype.Sum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.GroupedPhaseFactorization

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/CrossPairHeldAverage.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

open scoped OAI.Ostmann.CharacterInstances

theorem sum_square_coset_pair_le_four {p : ℕ} [Fact p.Prime]
    (K L : (ZMod p)ˣ) (f : (ZMod p)ˣ → (ZMod p)ˣ → ℝ)
    (hf : ∀ z t, 0 ≤ f z t) :
    (∑ a : (ZMod p)ˣ, ∑ b : (ZMod p)ˣ, f (K * a ^ 2) (L * b ^ 2)) ≤
      4 * ∑ z : (ZMod p)ˣ, ∑ t : (ZMod p)ˣ, f z t := by
  calc
    _ ≤ ∑ a : (ZMod p)ˣ, 2 * ∑ t : (ZMod p)ˣ, f (K * a ^ 2) t :=
      Finset.sum_le_sum fun a _ => sum_square_coset_le_twice L _ (hf _)
    _ = 2 * ∑ a : (ZMod p)ˣ, ∑ t : (ZMod p)ˣ, f (K * a ^ 2) t := by
      rw [Finset.mul_sum]
    _ ≤ 2 * (2 * ∑ z : (ZMod p)ˣ, ∑ t : (ZMod p)ˣ, f z t) :=
      mul_le_mul_of_nonneg_left
        (sum_square_coset_le_twice K _ (fun z => Finset.sum_nonneg fun t _ => hf z t))
        (by norm_num)
    _ = _ := by ring

theorem crossPairMajorant_parameter_average {p : ℕ} [Fact p.Prime]
    (g h : ZMod p → ℂ) (left right : Bool) (y : ZMod p) (ρ : MulChar (ZMod p) ℂ) :
    (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * (∑ z : (ZMod p)ˣ,
      (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * ∑ t : (ZMod p)ˣ,
        squareCharacterMass (fun ν => ‖quartetParameterValue g h left right ν y z t‖ ^ 2) ρ) =
      crossPairMajorant g h left right ρ y := by
  classical
  unfold crossPairMajorant squareCharacterMass quartetParameterMoment
  simp only [Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (ZMod p)ˣ))
    (t := Finset.univ.filter (fun ν : MulChar (ZMod p) ℂ => ν ^ 2 = ρ))]


theorem crossPair_held_coefficient_le {p : ℕ} [Fact p.Prime]
    (g h : ZMod p → ℂ) (left right : Bool) (y : (ZMod p)ˣ)
    (K L : (ZMod p)ˣ) (M : (ZMod p)ˣ → (ZMod p)ˣ → (ZMod p)ˣ)
    (ρ : MulChar (ZMod p) ℂ) :
    (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * (∑ a : (ZMod p)ˣ,
      (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * ∑ b : (ZMod p)ˣ,
        ‖mellinCoefficient (fun r => quartetRatioValue g h left right y
          (K * a ^ 2) (L * b ^ 2) (M a b * r ^ 2)) ρ‖ ^ 2) ≤
      8 * ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 2 *
        crossPairMajorant g h left right ρ⁻¹ y := by
  let U : ℝ := Fintype.card (ZMod p)ˣ
  let C : ℝ := 2 * ((p : ℝ) / U) ^ 2
  let f (z t : (ZMod p)ˣ) :=
    squareCharacterMass (fun ν => ‖quartetParameterValue g h left right ν y z t‖ ^ 2) ρ⁻¹
  have hC : 0 ≤ C := by positivity
  have hU : 0 ≤ U⁻¹ := by positivity
  have hf (z t : (ZMod p)ˣ) : 0 ≤ f z t :=
    squareCharacterMass_nonneg _ (fun ν => sq_nonneg _) _
  have hpoint (a b : (ZMod p)ˣ) :
      ‖mellinCoefficient (fun r => quartetRatioValue g h left right y
        (K * a ^ 2) (L * b ^ 2) (M a b * r ^ 2)) ρ‖ ^ 2 ≤ C * f (K * a ^ 2) (L * b ^ 2) :=
    quartetRatioValue_square_mellin_bound g h left right y _ _ _ ρ
  calc
    _ ≤ U⁻¹ * (∑ a : (ZMod p)ˣ, U⁻¹ * ∑ b : (ZMod p)ˣ,
        C * f (K * a ^ 2) (L * b ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ hU
      apply Finset.sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hpoint a b) hU
    _ = U⁻¹ * U⁻¹ * C * (∑ a : (ZMod p)ˣ, ∑ b : (ZMod p)ˣ,
        f (K * a ^ 2) (L * b ^ 2)) := by
      simp only [← Finset.mul_sum]
      ring
    _ ≤ U⁻¹ * U⁻¹ * C * (4 * ∑ z : (ZMod p)ˣ, ∑ t : (ZMod p)ˣ, f z t) :=
      mul_le_mul_of_nonneg_left (sum_square_coset_pair_le_four K L f hf)
        (mul_nonneg (mul_nonneg hU hU) hC)
    _ = 8 * ((p : ℝ) / U) ^ 2 *
        (U⁻¹ * ∑ z : (ZMod p)ˣ, U⁻¹ * ∑ t : (ZMod p)ˣ, f z t) := by
      simp only [← Finset.mul_sum, C]
      ring
    _ = _ := by rw [crossPairMajorant_parameter_average]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/SamePairHeldAverage.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem quartetRatioValue_samePair_coordinates {p : ℕ} [Fact p.Prime]
    (g h : ZMod p → ℂ) (y K L q b r : (ZMod p)ˣ) :
    quartetRatioValue g h true true y (K * r ^ 2) (L * b ^ 2) q =
      if q = 1 then 0 else
        let d := (y : ZMod p) * (q : ZMod p) / ((q : ZMod p) - 1)
        fieldBottomPairValue g d ((K : ZMod p) * d * (r : ZMod p) ^ 2) *
          fieldBottomPairValue h (d - y)
            ((L : ZMod p) * (d - y) * (b : ZMod p) ^ 2) := by
  unfold quartetRatioValue ratioTest
  split_ifs
  · rfl
  · simp only [quartetLeftRatio, quartetRightRatio, ite_true, Units.val_mul,
      Units.val_pow_eq_pow_val]
    congr 2 <;> ring


theorem samePair_held_coefficient_le {p : ℕ} [Fact p.Prime]
    (g h : ZMod p → ℂ) (y J K L : (ZMod p)ˣ) (ρ : MulChar (ZMod p) ℂ) :
    (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * (∑ a : (ZMod p)ˣ,
      (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * ∑ b : (ZMod p)ˣ,
        ‖mellinCoefficient (fun r : (ZMod p)ˣ =>
          quartetRatioValue g h true true y (K * r ^ 2) (L * b ^ 2) (J * a ^ 2)) ρ‖ ^ 2) ≤
      8 * samePairMajorant (fieldPairCoefficientMoment g) (fieldPairMoment h) ρ y := by
  let A (d : ZMod p) := squareCharacterMass (fun χ => fieldPairCoefficientMoment g χ d) ρ
  let H (q : (ZMod p)ˣ) := if q = 1 then 0 else
    let d := (y : ZMod p) * (q : ZMod p) / ((q : ZMod p) - 1)
    A d * fieldPairMoment h (d - y)
  have hA (d : ZMod p) : 0 ≤ A d :=
    squareCharacterMass_nonneg _ (fun _ => sq_nonneg _) _
  have hH (q : (ZMod p)ˣ) : 0 ≤ H q := by
    dsimp [H]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hA _) (fieldPairMoment_nonneg h _)
  have hp (q : (ZMod p)ˣ) :
      (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * (∑ b : (ZMod p)ˣ,
        ‖mellinCoefficient (fun r : (ZMod p)ˣ =>
          quartetRatioValue g h true true y (K * r ^ 2) (L * b ^ 2) q) ρ‖ ^ 2) ≤
        4 * H q := by
    simp_rw [quartetRatioValue_samePair_coordinates]
    by_cases hq : q = 1
    · simp [hq, H, mellinCoefficient]
    · simp only [hq, ite_false, H]
      simpa only [A, mul_assoc] using samePair_fixed_arguments_le g h
        ((y : ZMod p) * (q : ZMod p) / ((q : ZMod p) - 1))
        ((y : ZMod p) * (q : ZMod p) / ((q : ZMod p) - 1) - y) K L ρ
  have hsum : (∑ q : (ZMod p)ˣ, H q) =
      differenceMoment A (fieldPairMoment h) y := by
    have hzero : A 0 = 0 := by simp [A, squareCharacterMass]
    have hs := pair_ratio_sum_eq y A (fieldPairMoment h) hzero (fieldPairMoment_zero h)
    change (∑ q : (ZMod p)ˣ, H q) = ∑ x : ZMod p, A x * fieldPairMoment h (x - y)
    rw [← hs]
    apply Finset.sum_congr rfl
    intro q _
    dsimp [H]
    split_ifs with hq
    · rfl
    · have hq' : (q : ZMod p) ≠ 1 := fun h => hq (Units.ext h)
      have hd := pair_coordinate_difference (y : ZMod p) (q : ZMod p) hq'
      congr 2
      linear_combination hd
  calc
    _ ≤ (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * ∑ a : (ZMod p)ˣ, 4 * H (J * a ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun a _ => hp (J * a ^ 2)
    _ = 4 * (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * ∑ a : (ZMod p)ˣ, H (J * a ^ 2) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ 4 * (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * (2 * ∑ q : (ZMod p)ˣ, H q) :=
      mul_le_mul_of_nonneg_left (sum_square_coset_le_twice J H hH) (by positivity)
    _ = _ := by
      rw [hsum]
      change 4 * (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ *
        (2 * differenceMoment A (fieldPairMoment h) y) =
        8 * ((Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * differenceMoment A (fieldPairMoment h) y)
      ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/TwoVertexReindex.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

abbrev OtherVertices {V : Type*} (a b : V) := {v : V // v ≠ a ∧ v ≠ b}

noncomputable def twoVertexEquiv {V : Type*} (a b : V) (hab : a ≠ b) :
    (Bool ⊕ OtherVertices a b) ≃ V where
  toFun v := match v with
    | .inl true => a
    | .inl false => b
    | .inr v => v.val
  invFun v := if ha : v = a then .inl true else
    if hb : v = b then .inl false else .inr ⟨v, ha, hb⟩
  left_inv v := by
    cases v with
    | inl t => cases t <;> simp [hab.symm]
    | inr v => simp [v.property.1, v.property.2]
  right_inv v := by
    dsimp only
    split_ifs with ha hb
    · exact ha.symm
    · exact hb.symm
    · rfl

@[simp] theorem twoVertexEquiv_short {V : Type*} (a b : V) (hab : a ≠ b) :
    twoVertexEquiv a b hab (.inl true) = a := rfl

@[simp] theorem twoVertexEquiv_long {V : Type*} (a b : V) (hab : a ≠ b) :
    twoVertexEquiv a b hab (.inl false) = b := rfl

@[simp] theorem twoVertexEquiv_other {V : Type*} (a b : V) (hab : a ≠ b)
    (v : OtherVertices a b) : twoVertexEquiv a b hab (.inr v) = v := rfl


theorem finiteEdgeWeight_two_vertices {V : Type*} [Fintype V] (a b : V) (hab : a ≠ b)
    (χ : V → ∀ p : ℕ, DirichletCharacter ℂ p) (graph : V → V → ℤ)
    (ν : V → ℕ → ℂ) (p : Bool ⊕ OtherVertices a b → ℕ) :
    finiteEdgeWeight (dirichletGraphEdge (fun i => χ (twoVertexEquiv a b hab i))
        (fun i j => graph (twoVertexEquiv a b hab i) (twoVertexEquiv a b hab j)))
      (fun i => ν (twoVertexEquiv a b hab i)) p =
    finiteEdgeWeight (dirichletGraphEdge χ graph) ν (fun v => p ((twoVertexEquiv a b hab).symm v)) := by
  classical
  have h := finiteEdgeWeight_equiv (twoVertexEquiv a b hab)
    (dirichletGraphEdge χ graph) ν (fun v => p ((twoVertexEquiv a b hab).symm v))
  have hp : (fun i => p ((twoVertexEquiv a b hab).symm (twoVertexEquiv a b hab i))) = p := by
    funext i
    rw [Equiv.symm_apply_apply]
  change finiteEdgeWeight
    (fun i j => dirichletGraphEdge χ graph (twoVertexEquiv a b hab i) (twoVertexEquiv a b hab j))
    (fun i => ν (twoVertexEquiv a b hab i))
    (fun i => p ((twoVertexEquiv a b hab).symm (twoVertexEquiv a b hab i))) = _ at h
  rw [hp] at h
  exact h

theorem reindexed_one_sided_conditions {V : Type*} (a b : V) (hab : a ≠ b)
    (graph : V → V → ℤ) (hself : graph a a = 0 ∧ graph b b = 0)
    (hreverse : graph b a = 0) :
    let e := twoVertexEquiv a b hab
    (graph (e (.inl true)) (e (.inl true)) = 0 ∧
      graph (e (.inl false)) (e (.inl false)) = 0) ∧
      graph (e (.inl false)) (e (.inl true)) = 0 := ⟨hself, hreverse⟩


theorem selected_graph_factorization {V : Type*} [Fintype V] (a b : V) (hab : a ≠ b)
    (χ : V → ∀ p : ℕ, DirichletCharacter ℂ p) (graph : V → V → ℤ)
    (ν : V → ℕ → ℂ) (outside : OtherVertices a b → ℕ)
    (hν : ∀ v x, ‖ν v x‖ ≤ 1) (hself : graph a a = 0 ∧ graph b b = 0)
    (hreverse : graph b a = 0) (hforward : graph a b ≠ 0) :
    ∃ U W : ℕ → ℂ, (∀ p, ‖U p‖ ≤ 1) ∧ (∀ q, ‖W q‖ ≤ 1) ∧
      ∀ q p, finiteEdgeWeight (dirichletGraphEdge χ graph) ν
        (fun v => twoVertexLabels outside q p ((twoVertexEquiv a b hab).symm v)) =
          U p * W q * (χ a q ^ graph a b) (p : ZMod q) := by
  let e := twoVertexEquiv a b hab
  obtain ⟨U, W, hU, hW, hfactor⟩ := dirichlet_one_sided_graph_factorization
    (fun v => χ (e v)) (fun v w => graph (e v) (e w)) (fun v => ν (e v)) outside
    (fun v x => hν (e v) x) hself hreverse hforward
  refine ⟨U, W, hU, hW, ?_⟩
  intro q p
  rw [← finiteEdgeWeight_two_vertices a b hab χ graph ν (twoVertexLabels outside q p)]
  exact hfactor q p

end Ostmann

end OAI

end
