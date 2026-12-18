import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SquareCharacterMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BottomPairMellin
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.AnchorMatchingCount
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.OneSidedGraphFactor
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WholeShellGeometry
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ProgressionConstantRestriction
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeSetDivisorSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CosecantRowSum

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/PairDensity.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem pair_ratio_sum_eq {p : ℕ} [Fact p.Prime]
    (d : (ZMod p)ˣ) (f g : ZMod p → ℝ) (hf : f 0 = 0) (hg : g 0 = 0) :
    (∑ t : (ZMod p)ˣ, if t = 1 then 0 else
      f ((d : ZMod p) * (t : ZMod p) / ((t : ZMod p) - 1)) *
        g ((d : ZMod p) / ((t : ZMod p) - 1))) =
      ∑ x : ZMod p, f x * g (x - d) := by
  classical
  let H : ZMod p → ℝ := fun t => if t = 1 then 0 else
    f ((d : ZMod p) * t / (t - 1)) * g ((d : ZMod p) / (t - 1))
  have hH0 : H 0 = 0 := by simp [H, hf]
  have hunit (t : (ZMod p)ˣ) : (if t = 1 then 0 else
      f ((d : ZMod p) * (t : ZMod p) / ((t : ZMod p) - 1)) *
        g ((d : ZMod p) / ((t : ZMod p) - 1))) = H t := by
    have ht : (t : ZMod p) = 1 ↔ t = 1 := by
      constructor
      · intro h; exact Units.ext h
      · intro h; simp [h]
    simp only [H, ht]
  let e : ZMod p ≃ ZMod p :=
    (Function.Involutive.toPerm _ ratioInvolution_involutive).trans
      (Equiv.mulLeft₀ (d : ZMod p) (Units.ne_zero d))
  have he (t : ZMod p) : H t = f (e t) * g (e t - d) := by
    change H t = f ((d : ZMod p) * ratioInvolution t) *
      g ((d : ZMod p) * ratioInvolution t - d)
    by_cases ht : t = 1
    · simp [H, ratioInvolution, ht, hg]
    · have hdif : (d : ZMod p) * t / (t - 1) - d =
          (d : ZMod p) / (t - 1) := by
        have h := pair_coordinate_difference (d : ZMod p) t ht
        linear_combination h
      simp only [H, ht, ite_false, ratioInvolution, ← mul_div_assoc, hdif]
  simp_rw [hunit]
  rw [sum_units_eq_sum_of_zero H hH0]
  simp_rw [he]
  exact e.bijective.sum_comp (fun x => f x * g (x - d))

theorem pair_inverse_square_density {p : ℕ} [Fact p.Prime]
    (d K : (ZMod p)ˣ) (f g : ZMod p → ℝ)
    (hf : f 0 = 0) (hg : g 0 = 0)
    (hfn : ∀ x, 0 ≤ f x) (hgn : ∀ x, 0 ≤ g x) :
    (∑ m : (ZMod p)ˣ,
      let t := K * (m⁻¹) ^ 2
      if t = 1 then 0 else
        f ((d : ZMod p) * (t : ZMod p) / ((t : ZMod p) - 1)) *
          g ((d : ZMod p) / ((t : ZMod p) - 1))) ≤
      2 * ∑ x : ZMod p, f x * g (x - d) := by
  let H : (ZMod p)ˣ → ℝ := fun t => if t = 1 then 0 else
    f ((d : ZMod p) * (t : ZMod p) / ((t : ZMod p) - 1)) *
      g ((d : ZMod p) / ((t : ZMod p) - 1))
  have hn (t : (ZMod p)ˣ) : 0 ≤ H t := by
    dsimp [H]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hfn _) (hgn _)
  have h := sum_inverse_square_coset_le_twice K H hn
  rw [show (∑ t : (ZMod p)ˣ, H t) = ∑ x : ZMod p, f x * g (x - d) from
    pair_ratio_sum_eq d f g hf hg] at h
  exact h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RationalNodeDensity.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def rationalNodeArgument {p : ℕ} [Fact p.Prime]
    (s D XL XR CL CR P : (ZMod p)ˣ) : (ZMod p)ˣ :=
  s / (D * XL * CL * XR * CR * P)

noncomputable def rationalNodeRatioConstant {p : ℕ} [Fact p.Prime]
    (sL sR XL XR CL CR P : (ZMod p)ˣ) : (ZMod p)ˣ :=
  (sL / sR) * (XR * CR * P / (XL * CL))

noncomputable def rationalNodeValue {p : ℕ} [Fact p.Prime]
    (s sL sR D u XL XR CL CR P : (ZMod p)ˣ)
    (f g : ZMod p → ℝ) (m : (ZMod p)ˣ) : ℝ :=
  let HL : (ZMod p)ˣ := XL * CL * m
  let HR : (ZMod p)ˣ := XR * CR * (P / m)
  let v := reconstructedEntry (s : ZMod p) sL sR u HL HR
  if v = 0 then 0 else
    f (childArgument sL D u HL v) * g (childArgument sR D u HR v)

theorem rationalNodeValue_eq_ratio {p : ℕ} [Fact p.Prime]
    (s sL sR D u XL XR CL CR P : (ZMod p)ˣ)
    (f g : ZMod p → ℝ) (m : (ZMod p)ˣ) :
    rationalNodeValue s sL sR D u XL XR CL CR P f g m =
      let d := rationalNodeArgument s D XL XR CL CR P
      let t := rationalNodeRatioConstant sL sR XL XR CL CR P * (m⁻¹) ^ 2
      if t = 1 then 0 else
        f ((d : ZMod p) * (t : ZMod p) / ((t : ZMod p) - 1)) *
          g ((d : ZMod p) / ((t : ZMod p) - 1)) := by
  classical
  let HL : (ZMod p)ˣ := XL * CL * m
  let HR : (ZMod p)ˣ := XR * CR * (P / m)
  let v := reconstructedEntry (s : ZMod p) sL sR u HL HR
  let d := rationalNodeArgument s D XL XR CL CR P
  let t := rationalNodeRatioConstant sL sR XL XR CL CR P * (m⁻¹) ^ 2
  have ht : (sL : ZMod p) / sR * ((HR : ZMod p) / HL) = (t : ZMod p) := by
    have h : (sL / sR) * (HR / HL) = t :=
      tree_product_ratio sL sR XL XR CL CR P m
    exact_mod_cast h
  have hd : parentArgument (s : ZMod p) D HL HR = (d : ZMod p) := by
    dsimp [HL, HR, d, rationalNodeArgument]
    simp only [Units.val_mul, Units.val_div_eq_div_val]
    exact tree_parent_fixed_product (s : ZMod p) D XL XR CL CR P m (Units.ne_zero m)
  have hv : v = 0 ↔ t = 1 := by
    have h := reconstructedEntry_zero_iff_ratio_one (s : ZMod p) sL sR u HL HR
      (Units.ne_zero s) (Units.ne_zero sR) (Units.ne_zero u) (Units.ne_zero HL)
    rw [ht] at h
    constructor
    · intro hz
      exact Units.ext (h.mp hz)
    · intro h1
      apply h.mpr
      simp only [h1, Units.val_one]
  change (if v = 0 then 0 else
    f (childArgument sL D u HL v) * g (childArgument sR D u HR v)) =
      if t = 1 then 0 else
        f ((d : ZMod p) * (t : ZMod p) / ((t : ZMod p) - 1)) *
          g ((d : ZMod p) / ((t : ZMod p) - 1))
  by_cases hv0 : v = 0
  · simp only [hv0, hv.mp hv0, ite_true]
  · have ht1 : t ≠ 1 := fun h => hv0 (hv.mpr h)
    simp only [hv0, ht1, ite_false]
    have hpair := tree_children_eq_pair_coordinates (s : ZMod p) sL sR D u HL HR v
      (Units.ne_zero s) (Units.ne_zero sR) (Units.ne_zero D) (Units.ne_zero u)
      (Units.ne_zero HL) (Units.ne_zero HR) hv0
      (reconstructedEntry_relation (s : ZMod p) sL sR u HL HR (Units.ne_zero s) (Units.ne_zero u))
    rw [ht, hd] at hpair
    exact congrArg (fun xz : ZMod p × ZMod p => f xz.1 * g xz.2) hpair

theorem rationalNodeValue_sum_le {p : ℕ} [Fact p.Prime]
    (s sL sR D u XL XR CL CR P : (ZMod p)ˣ)
    (f g : ZMod p → ℝ) (hf : f 0 = 0) (hg : g 0 = 0)
    (hfn : ∀ x, 0 ≤ f x) (hgn : ∀ x, 0 ≤ g x) :
    (∑ m : (ZMod p)ˣ, rationalNodeValue s sL sR D u XL XR CL CR P f g m) ≤
      2 * ∑ x : ZMod p, f x * g (x - rationalNodeArgument s D XL XR CL CR P) := by
  simp_rw [rationalNodeValue_eq_ratio]
  exact pair_inverse_square_density _ _ f g hf hg hfn hgn

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DirichletGraphFactor.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators


theorem dirichlet_zpow_apply_nonzero {p : ℕ} (χ : DirichletCharacter ℂ p)
    (e : ℤ) (he : e ≠ 0) (x : ZMod p) : (χ ^ e) x = χ x ^ e := by
  cases e with
  | ofNat n =>
    have hn : n ≠ 0 := by intro hn; subst n; exact he rfl
    change (χ ^ (n : ℤ)) x = χ x ^ (n : ℤ)
    simp only [zpow_natCast]
    exact χ.pow_apply' hn x
  | negSucc n =>
    simp only [zpow_negSucc, MulChar.inv_apply_eq_inv',
      χ.pow_apply' (Nat.succ_ne_zero n)]

noncomputable def dirichletGraphEdge {I : Type*}
    (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p) (b : I → I → ℤ)
    (i j : I) (x y : ℕ) : ℂ := χ i x (y : ZMod x) ^ b i j

theorem dirichletGraphEdge_norm {I : Type*}
    (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p) (b : I → I → ℤ)
    (i j : I) (x y : ℕ) : ‖dirichletGraphEdge χ b i j x y‖ ≤ 1 :=
  character_zpow_norm_le_one (χ i x) _ _


theorem dirichlet_one_sided_graph_factorization {J : Type*} [Fintype J]
    (χ : (Bool ⊕ J) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (b : (Bool ⊕ J) → (Bool ⊕ J) → ℤ)
    (ν : (Bool ⊕ J) → ℕ → ℂ) (fixed : J → ℕ)
    (hν : ∀ i x, ‖ν i x‖ ≤ 1)
    (hself : b (.inl true) (.inl true) = 0 ∧ b (.inl false) (.inl false) = 0)
    (hreverse : b (.inl false) (.inl true) = 0)
    (hforward : b (.inl true) (.inl false) ≠ 0) :
    ∃ U V : ℕ → ℂ, (∀ p, ‖U p‖ ≤ 1) ∧ (∀ q, ‖V q‖ ≤ 1) ∧
      ∀ q p, finiteEdgeWeight (dirichletGraphEdge χ b) ν (twoVertexLabels fixed q p) =
        U p * V q * (χ (.inl true) q ^ b (.inl true) (.inl false)) (p : ZMod q) := by
  refine ⟨longGraphFactor (dirichletGraphEdge χ b) ν fixed,
    shortGraphFactor (dirichletGraphEdge χ b) ν fixed,
    longGraphFactor_norm _ ν fixed (dirichletGraphEdge_norm χ b) hν,
    shortGraphFactor_norm _ ν fixed (dirichletGraphEdge_norm χ b) hν, ?_⟩
  intro q p
  rw [one_sided_graph_factorization _ ν fixed q p
    (by simp only [dirichletGraphEdge, hself.1, hself.2, zpow_zero, and_self])
    (by simp only [dirichletGraphEdge, hreverse, zpow_zero])]
  rw [dirichlet_zpow_apply_nonzero _ _ hforward]
  rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/TreeDensity.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

def BinarySplitPlan (U : Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => U × (U → BinarySplitPlan U n) × (U → BinarySplitPlan U n)

noncomputable def splitTreeMoment {p : ℕ} [Fact p.Prime] (w : ZMod p → ℝ) :
    (n : ℕ) → BinarySplitPlan (ZMod p)ˣ n → ZMod p → ℝ
  | 0, _, d => if d = 0 then 0 else w d
  | n + 1, plan, d => if d = 0 then 0 else
      (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * ∑ m : (ZMod p)ˣ,
        let t := plan.1 * (m⁻¹) ^ 2
        if t = 1 then 0 else
          splitTreeMoment w n (plan.2.1 m)
            (d * (t : ZMod p) / ((t : ZMod p) - 1)) *
          splitTreeMoment w n (plan.2.2 m)
            (d / ((t : ZMod p) - 1))

noncomputable def treeDensityMajorant {p : ℕ} [Fact p.Prime] (w : ZMod p → ℝ) :
    ℕ → ZMod p → ℝ
  | 0, d => if d = 0 then 0 else w d
  | n + 1, d => if d = 0 then 0 else
      (2 / (Fintype.card (ZMod p)ˣ : ℝ)) *
        differenceMoment (treeDensityMajorant w n) (treeDensityMajorant w n) d

def binaryMomentBound (E : ℝ) : ℕ → ℝ
  | 0 => E
  | n + 1 => 2 * binaryMomentBound E n ^ 2

theorem treeDensityMajorant_zero {p : ℕ} [Fact p.Prime] (w : ZMod p → ℝ) (n : ℕ) :
    treeDensityMajorant w n 0 = 0 := by
  cases n <;> simp [treeDensityMajorant]

theorem treeDensityMajorant_nonneg {p : ℕ} [Fact p.Prime]
    (w : ZMod p → ℝ) (hw : ∀ x, 0 ≤ w x) (n : ℕ) (d : ZMod p) :
    0 ≤ treeDensityMajorant w n d := by
  induction n generalizing d with
  | zero => simp only [treeDensityMajorant]; split_ifs; exact le_rfl; exact hw d
  | succ n ih =>
    simp only [treeDensityMajorant]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity) (differenceMoment_nonneg _ _ ih ih d)

theorem splitTreeMoment_nonneg {p : ℕ} [Fact p.Prime]
    (w : ZMod p → ℝ) (hw : ∀ x, 0 ≤ w x) (n : ℕ)
    (plan : BinarySplitPlan (ZMod p)ˣ n) (d : ZMod p) :
    0 ≤ splitTreeMoment w n plan d := by
  induction n generalizing d with
  | zero => simp only [splitTreeMoment]; split_ifs; exact le_rfl; exact hw d
  | succ n ih =>
    simp only [splitTreeMoment]
    split_ifs
    · exact le_rfl
    · apply mul_nonneg (by positivity)
      apply Finset.sum_nonneg
      intro m _
      dsimp
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (ih _ _) (ih _ _)

theorem splitTreeMoment_le_majorant {p : ℕ} [Fact p.Prime]
    (w : ZMod p → ℝ) (hw : ∀ x, 0 ≤ w x) (n : ℕ)
    (plan : BinarySplitPlan (ZMod p)ˣ n) (d : ZMod p) :
    splitTreeMoment w n plan d ≤ treeDensityMajorant w n d := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    by_cases hd : d = 0
    · simp [hd, splitTreeMoment, treeDensityMajorant]
    · simp only [splitTreeMoment, treeDensityMajorant, hd, ite_false]
      have h := pair_inverse_square_density (Units.mk0 d hd) plan.1
        (treeDensityMajorant w n) (treeDensityMajorant w n)
        (treeDensityMajorant_zero w n) (treeDensityMajorant_zero w n)
        (treeDensityMajorant_nonneg w hw n) (treeDensityMajorant_nonneg w hw n)
      calc
        _ ≤ (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * ∑ m : (ZMod p)ˣ,
            let t := plan.1 * (m⁻¹) ^ 2
            if t = 1 then 0 else
              treeDensityMajorant w n (d * (t : ZMod p) / ((t : ZMod p) - 1)) *
                treeDensityMajorant w n (d / ((t : ZMod p) - 1)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum
          intro m _
          dsimp
          split_ifs
          · exact le_rfl
          · exact mul_le_mul (ih _ _) (ih _ _)
              (splitTreeMoment_nonneg w hw n _ _) (treeDensityMajorant_nonneg w hw n _)
        _ ≤ (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ *
            (2 * differenceMoment (treeDensityMajorant w n) (treeDensityMajorant w n) d) :=
          mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by ring

theorem treeDensityMajorant_mean_le {p : ℕ} [Fact p.Prime]
    (w : ZMod p → ℝ) (hw : ∀ x, 0 ≤ w x) (E : ℝ)
    (hE : (∑ d : (ZMod p)ˣ, w d) / (Fintype.card (ZMod p)ˣ : ℝ) ≤ E) (n : ℕ) :
    (∑ d : (ZMod p)ˣ, treeDensityMajorant w n d) /
      (Fintype.card (ZMod p)ˣ : ℝ) ≤ binaryMomentBound E n := by
  have hU : 0 < (Fintype.card (ZMod p)ˣ : ℝ) := by exact_mod_cast Fintype.card_pos
  induction n with
  | zero =>
    simpa only [treeDensityMajorant, Units.ne_zero, ite_false, binaryMomentBound] using hE
  | succ n ih =>
    have hzero := treeDensityMajorant_zero w n
    have hsum := sum_units_eq_sum_of_zero (treeDensityMajorant w n) hzero
    have hnn : 0 ≤ (∑ d : (ZMod p)ˣ, treeDensityMajorant w n d) /
        (Fintype.card (ZMod p)ˣ : ℝ) := by
      apply div_nonneg _ hU.le
      exact Finset.sum_nonneg fun d _ => treeDensityMajorant_nonneg w hw n d
    calc
      _ = (2 / (Fintype.card (ZMod p)ˣ : ℝ)) *
          (∑ d : (ZMod p)ˣ,
            differenceMoment (treeDensityMajorant w n) (treeDensityMajorant w n) d) /
            (Fintype.card (ZMod p)ˣ : ℝ) := by
        simp only [treeDensityMajorant, Units.ne_zero, ite_false, ← Finset.mul_sum]
      _ ≤ (2 / (Fintype.card (ZMod p)ˣ : ℝ)) *
          ((∑ x : ZMod p, treeDensityMajorant w n x) ^ 2) /
            (Fintype.card (ZMod p)ˣ : ℝ) := by
        apply div_le_div_of_nonneg_right _ hU.le
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [pow_two] using sum_units_differenceMoment_le
          (treeDensityMajorant w n) (treeDensityMajorant w n)
          (treeDensityMajorant_nonneg w hw n) (treeDensityMajorant_nonneg w hw n)
      _ = 2 * ((∑ d : (ZMod p)ˣ, treeDensityMajorant w n d) /
          (Fintype.card (ZMod p)ˣ : ℝ)) ^ 2 := by rw [← hsum]; ring
      _ ≤ 2 * binaryMomentBound E n ^ 2 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn ih 2) (by norm_num)
      _ = _ := rfl

theorem splitTreeMoment_mean_le {p : ℕ} [Fact p.Prime]
    (w : ZMod p → ℝ) (hw : ∀ x, 0 ≤ w x) (E : ℝ)
    (hE : (∑ d : (ZMod p)ˣ, w d) / (Fintype.card (ZMod p)ˣ : ℝ) ≤ E)
    (n : ℕ) (plans : (ZMod p)ˣ → BinarySplitPlan (ZMod p)ˣ n) :
    (∑ d : (ZMod p)ˣ, splitTreeMoment w n (plans d) d) /
      (Fintype.card (ZMod p)ˣ : ℝ) ≤ binaryMomentBound E n := by
  apply le_trans _ (treeDensityMajorant_mean_le w hw E hE n)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun d _ => splitTreeMoment_le_majorant w hw n (plans d) d

theorem binaryMomentBound_eq (E : ℝ) (n : ℕ) :
    binaryMomentBound E n = (2 * E) ^ (2 ^ n) / 2 := by
  induction n with
  | zero => simp [binaryMomentBound]
  | succ n ih =>
    rw [binaryMomentBound, ih, pow_succ (2 : ℕ), pow_mul]
    ring

theorem splitTreeMoment_l2_bound {p : ℕ} [Fact p.Prime]
    (hp : 3 ≤ p) (g : ZMod p → ℂ) (hg : g 0 = 0)
    (henergy : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ))
    (n : ℕ) (plans : (ZMod p)ˣ → BinarySplitPlan (ZMod p)ˣ n) :
    (∑ d : (ZMod p)ˣ, splitTreeMoment (fun x => ‖g x‖ ^ 2) n (plans d) d) /
      (Fintype.card (ZMod p)ˣ : ℝ) ≤ (3 : ℝ) ^ (2 ^ n) := by
  have hpr : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hU : (Fintype.card (ZMod p)ˣ : ℝ) = (p : ℝ) - 1 := by
    rw [ZMod.card_units, Nat.cast_sub (Fact.out : p.Prime).one_lt.le, Nat.cast_one]
  have hsum := sum_units_eq_sum_of_zero (fun x => ‖g x‖ ^ 2) (by simp [hg])
  have hE : (∑ d : (ZMod p)ˣ, ‖g d‖ ^ 2) /
      (Fintype.card (ZMod p)ˣ : ℝ) ≤ 3 / 2 := by
    rw [hU, hsum]
    apply (div_le_iff₀ (by linarith : (0 : ℝ) < p - 1)).mpr
    linarith
  have h := splitTreeMoment_mean_le (fun x => ‖g x‖ ^ 2) (fun _ => sq_nonneg _)
    (3 / 2) hE n plans
  rw [binaryMomentBound_eq] at h
  norm_num only [show (2 : ℝ) * (3 / 2) = 3 by norm_num] at h
  exact h.trans (by have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (2 ^ n); linarith)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RootFreeSmoothWeight.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators

theorem polynomial_monotoneOn_no_roots (P : Polynomial ℝ) (a b : ℝ)
    (hroots : ∀ r ∈ P.derivative.roots, r ∉ Set.Ioo a b) :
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
      exact hroots x ((Polynomial.mem_roots hd).mpr hz) hx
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

theorem ClippedPolynomialFactor.variation_no_roots (f : ClippedPolynomialFactor)
    (u : ℕ → ℝ) (hu : Monotone u) (N : ℕ)
    (hroots : ∀ r ∈ f.polynomial.derivative.roots, r ∉ Set.Ioo (u 0) (u (N - 1))) :
    discreteVariation (fun j => f.value (u j)) N ≤ f.bound + f.lip * (f.hi - f.lo) := by
  let v : ℕ → ℝ := fun j => clipRealInterval f.lo f.hi (f.polynomial.eval (u j))
  have hr (j : ℕ) (_hj : j ≤ N - 1) : v j ∈ Set.Icc f.lo f.hi :=
    clipRealInterval_bounds f.lo f.hi _ f.lo_le_hi
  have hu' (j : ℕ) (hj : j ≤ N - 1) : u j ∈ Set.Icc (u 0) (u (N - 1)) :=
    ⟨hu (Nat.zero_le _), hu hj⟩
  change discreteVariation (fun j => f.profile (v j)) N ≤ _
  rcases polynomial_monotoneOn_no_roots f.polynomial (u 0) (u (N - 1)) hroots with hm | hm
  · apply discreteVariation_comp_monotoneOn f.profile v f.lo f.hi f.bound f.lip N
      f.lip_nonneg f.norm_le f.lipschitz hr
    intro j hj
    exact clipRealInterval_monotone f.lo f.hi
      (hm (hu' j hj.le) (hu' (j + 1) (by omega)) (hu (by omega)))
  · apply discreteVariation_comp_antitoneOn f.profile v f.lo f.hi f.bound f.lip N
      f.lip_nonneg f.norm_le f.lipschitz hr
    intro j hj
    exact clipRealInterval_monotone f.lo f.hi
      (hm (hu' j hj.le) (hu' (j + 1) (by omega)) (hu (by omega)))

theorem smoothPolynomialWeight_variation_no_roots {n : ℕ} (F : Fin n → ClippedPolynomialFactor)
    (u : ℕ → ℝ) (hu : Monotone u) (N : ℕ)
    (hroots : ∀ i r, r ∈ (F i).polynomial.derivative.roots →
      r ∉ Set.Ioo (u 0) (u (N - 1))) :
    discreteVariation (fun j => smoothPolynomialWeight F (u j)) N ≤ smoothPolynomialBudget F := by
  have hV (i : Fin n) : 0 ≤ (F i).bound + (F i).lip * ((F i).hi - (F i).lo) :=
    (add_nonneg) (F i).bound_nonneg
      (mul_nonneg (F i).lip_nonneg (sub_nonneg.mpr (F i).lo_le_hi))
  have ht := discreteVariation_prod n (fun i j => (F i).value (u j))
    (fun i => (F i).bound) (fun i => (F i).bound + (F i).lip * ((F i).hi - (F i).lo)) N
    (fun i => (F i).bound_nonneg) hV (fun i j => (F i).norm_value (u j))
    (fun i => (F i).variation_no_roots u hu N (hroots i))
  change discreteVariation (fun j => ∏ i, (F i).value (u j)) N ≤ _
  apply ht.trans_eq
  apply Finset.prod_congr rfl
  intro i _
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/WeightedProgressionRates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter


theorem PublishedProgressionInput.log_interval_budget_rate (P : PublishedProgressionInput)
    (a₀ μ δ : ℝ) (hδa : δ < a₀ / 2) (hδμ : δ < a₀ - μ)
    (ha : 0 < a₀) (haμ : 0 < a₀ - μ) :
    ∀ᶠ L : ℝ in atTop, ∀ Q : ℕ, 2 ≤ Q →
      Real.log (4 * (Q : ℝ)) ≤ 2 * Real.exp (μ * L) →
      ∀ u : ℝ, Real.exp (a₀ * L) ≤ u →
      18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt u) +
        Real.exp (-P.kappa * u / Real.log (4 * (Q : ℝ))) ≤
          2 * Real.exp (-Real.exp (δ * L)) := by
  filter_upwards [constant_mul_double_exp_le (18 * P.errorConstant) P.decay (a₀ / 2) δ
      (mul_nonneg (by norm_num) P.errorConstant_nonneg) P.decay_pos (by positivity) hδa,
    constant_mul_double_exp_le 1 (P.kappa / 2) (a₀ - μ) δ (by norm_num)
      (div_pos P.kappa_pos (by norm_num)) haμ hδμ] with L htheta hpage
  intro Q hQ hH u hu
  have hlog : 0 < Real.log (4 * (Q : ℝ)) := by
    apply Real.log_pos
    have : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
    linarith
  have ht : 18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt u) ≤
      Real.exp (-Real.exp (δ * L)) := by
    apply le_trans _ htheta
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) P.errorConstant_nonneg)
    apply Real.exp_le_exp.mpr
    nlinarith [sqrt_ge_log_scale hu, P.decay_pos]
  have hp : Real.exp (-P.kappa * u / Real.log (4 * (Q : ℝ))) ≤
      Real.exp (-Real.exp (δ * L)) := by
    apply le_trans _ (by simpa only [one_mul] using hpage)
    apply Real.exp_le_exp.mpr
    have hg := page_gap_ge_log_scale P.kappa a₀ μ L (Real.log (4 * (Q : ℝ))) u
      P.kappa_pos.le hlog hH hu
    simpa only [neg_mul, neg_div] using neg_le_neg hg
  linarith


theorem PublishedProgressionInput.weighted_giant_budget_rate (P : PublishedProgressionInput)
    (C : ℝ) (d : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ Q : ℕ, 2 ≤ Q →
      Real.log (4 * (Q : ℝ)) ≤ 2 * Real.exp ((12 / 1000 : ℝ) * L) →
      ∀ u V : ℝ, Real.exp ((49 / 1000 : ℝ) * L) ≤ u →
      V ≤ Real.exp (C * L ^ d + C * L * Real.exp ((12 / 1000 : ℝ) * L)) →
      V * (18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt u) +
        Real.exp (-P.kappa * u / Real.log (4 * (Q : ℝ)))) ≤
          Real.exp (-Real.exp ((13 / 1000 : ℝ) * L)) := by
  filter_upwards [P.log_interval_budget_rate (49 / 1000) (12 / 1000) (18 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    arithmetic_error_absorption (12 / 1000) (18 / 1000) (14 / 1000) C 1 d
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    constant_mul_double_exp_le 2 1 (14 / 1000) (13 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)] with L hE hcost htwo
  intro Q hQ hlog u V hu hV
  have hnonneg : 0 ≤ 18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt u) +
      Real.exp (-P.kappa * u / Real.log (4 * (Q : ℝ))) :=
    (add_nonneg) (mul_nonneg (mul_nonneg (by norm_num) P.errorConstant_nonneg)
      (Real.exp_pos _).le) (Real.exp_pos _).le
  calc
    _ ≤ Real.exp (C * L ^ d + C * L * Real.exp ((12 / 1000 : ℝ) * L)) *
        (2 * Real.exp (-Real.exp ((18 / 1000 : ℝ) * L))) :=
      mul_le_mul hV (hE Q hQ hlog u hu) hnonneg (Real.exp_pos _).le
    _ = 2 * (Real.exp (C * L ^ d + C * L * Real.exp ((12 / 1000 : ℝ) * L)) *
        Real.exp (-Real.exp ((18 / 1000 : ℝ) * L))) := by ring
    _ ≤ 2 * Real.exp (-Real.exp ((14 / 1000 : ℝ) * L)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa only [neg_mul, one_mul] using hcost
    _ ≤ _ := by simpa only [neg_mul, one_mul] using htwo

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/BulkProgressionRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter


theorem PublishedProgressionInput.bulk_full_progression_budget_rate (P : PublishedProgressionInput)
    (C : ℝ) (d : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ Q : ℕ, 2 ≤ Q →
      Real.log (4 * (Q : ℝ)) ≤ 2 * Real.exp ((12 / 10000 : ℝ) * L) →
      ∀ u V : ℝ, Real.exp ((39 / 10000 : ℝ) * L) ≤ u →
      V ≤ Real.exp (C * L ^ d + C * L * Real.exp ((14 / 10000 : ℝ) * L)) →
      V * (18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt u) +
        Real.exp (-P.kappa * u / Real.log (4 * (Q : ℝ))) + 2 * Real.exp (-u)) ≤
          Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)) := by
  filter_upwards [P.log_interval_budget_rate (39 / 10000) (12 / 10000) (18 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    arithmetic_error_absorption (14 / 10000) (18 / 10000) (13 / 10000) C 1 d
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    constant_mul_double_exp_le 4 1 (13 / 10000) (125 / 100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    eventually_ge_atTop (0 : ℝ)] with L hP hcost hfour hL
  intro Q hQ hlog u V hu hV
  have hsmall : Real.exp (-u) ≤ Real.exp (-Real.exp ((18 / 10000 : ℝ) * L)) := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    exact (Real.exp_le_exp.mpr (by nlinarith)).trans hu
  have he := hP Q hQ hlog u hu
  have hC := P.errorConstant_nonneg
  have hn : 0 ≤ 18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt u) +
      Real.exp (-P.kappa * u / Real.log (4 * (Q : ℝ))) + 2 * Real.exp (-u) := by positivity
  have htotal : 18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt u) +
      Real.exp (-P.kappa * u / Real.log (4 * (Q : ℝ))) + 2 * Real.exp (-u) ≤
      4 * Real.exp (-Real.exp ((18 / 10000 : ℝ) * L)) := by linarith
  calc
    _ ≤ Real.exp (C * L ^ d + C * L * Real.exp ((14 / 10000 : ℝ) * L)) *
        (4 * Real.exp (-Real.exp ((18 / 10000 : ℝ) * L))) :=
      mul_le_mul hV htotal hn (Real.exp_pos _).le
    _ = 4 * (Real.exp (C * L ^ d + C * L * Real.exp ((14 / 10000 : ℝ) * L)) *
        Real.exp (-Real.exp ((18 / 10000 : ℝ) * L))) := by ring
    _ ≤ 4 * Real.exp (-Real.exp ((13 / 10000 : ℝ) * L)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa only [one_mul, neg_mul] using hcost
    _ ≤ _ := by simpa only [one_mul, neg_mul] using hfour

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityCorrelationMass.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

theorem norm_sum_le_of_energy {q : ℕ} [NeZero q] (f : ZMod q → ℂ)
    (hf : (∑ x : ZMod q, ‖f x‖ ^ 2) ≤ q) :
    (∑ x : ZMod q, ‖f x‖) ≤ q := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod q))
    (fun x => ‖f x‖) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul] at hc
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hh := mul_le_mul_of_nonneg_right hf hq
  have hs : 0 ≤ ∑ x : ZMod q, ‖f x‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  nlinarith

theorem norm_product_sum_le_of_energy {q : ℕ} [NeZero q] (f g : ZMod q → ℂ)
    (hf : (∑ x : ZMod q, ‖f x‖ ^ 2) ≤ q)
    (hg : (∑ x : ZMod q, ‖g x‖ ^ 2) ≤ q) :
    (∑ x : ZMod q, ‖f x * conj (g x)‖) ≤ q := by
  simp only [norm_mul, Complex.norm_conj]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod q))
    (fun x => ‖f x‖) (fun x => ‖g x‖)
  have hh := mul_le_mul hf hg (by positivity) (Nat.cast_nonneg q)
  have hs : 0 ≤ ∑ x : ZMod q, ‖f x‖ * ‖g x‖ := Finset.sum_nonneg (fun _ _ => by positivity)
  nlinarith

theorem correlationPrimeFactor_mass (p : ℕ) [NeZero p]
    (f : ∀ p : ℕ, ZMod p → ℂ) (hf : ∀ x, ‖f p x‖ ≤ 1)
    (side : ℕ → CorrelationSide) (a b : ∀ p : ℕ, (ZMod p)ˣ) :
    (∑ x : ZMod p, ‖correlationPrimeFactor f side a b p x‖) ≤ p := by
  have ha : (∑ x : ZMod p, ‖densityFourier (f p) ((a p : ZMod p) * x)‖ ^ 2) ≤ p := by
    rw [unit_dilation_energy]
    exact densityFourier_energy_le _ hf
  have hb : (∑ x : ZMod p, ‖densityFourier (f p) ((b p : ZMod p) * x)‖ ^ 2) ≤ p := by
    rw [unit_dilation_energy]
    exact densityFourier_energy_le _ hf
  simp only [correlationPrimeFactor, primeDensityFourier_eq]
  cases side p with
  | left => exact norm_sum_le_of_energy _ ha
  | right => simpa only [Complex.norm_conj] using norm_sum_le_of_energy _ hb
  | both => exact norm_product_sum_le_of_energy _ _ ha hb

theorem primeCRTFunction_mass (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime)
    (hc : ps.Pairwise Nat.Coprime) (F : ∀ p : ℕ, ZMod p → ℂ)
    (hF : ∀ p (h : p ∈ ps), let : NeZero p := ⟨(hp p h).ne_zero⟩;
      (∑ x : ZMod p, ‖F p x‖) ≤ p) :
    let : NeZero ps.prod := ⟨(prime_list_prod_pos ps hp).ne'⟩
    (∑ x : ZMod ps.prod, ‖primeCRTFunction ps hp hc F x‖) ≤ ps.prod := by
  induction ps with
  | nil =>
    intro _
    simp only [primeCRTFunction, norm_one, Finset.sum_const, nsmul_eq_mul,
      mul_one, List.prod_nil, Nat.cast_one]
    have hcard : (Finset.univ : Finset (ZMod ([] : List ℕ).prod)).card = 1 := by
      rw [Finset.card_univ, ZMod.card, List.prod_nil]
    exact_mod_cast hcard.le
  | cons p ps ih =>
    have hp' : ∀ q ∈ ps, q.Prime := fun q hq => hp q (List.mem_cons_of_mem p hq)
    have hcp := List.pairwise_cons.mp hc
    let : NeZero p := ⟨(hp p List.mem_cons_self).ne_zero⟩
    let : NeZero ps.prod := ⟨(prime_list_prod_pos ps hp').ne'⟩
    intro _
    let e := ZMod.chineseRemainder (Nat.coprime_list_prod_right_iff.mpr hcp.1)
    change (∑ x : ZMod (p * ps.prod), ‖F p (e x).1 * primeCRTFunction ps hp' hcp.2 F (e x).2‖) ≤ _
    rw [← e.symm.bijective.sum_comp (fun x =>
      ‖F p (e x).1 * primeCRTFunction ps hp' hcp.2 F (e x).2‖)]
    simp only [e.apply_symm_apply]
    simp only [Fintype.sum_prod_type, norm_mul]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
    have ht := ih hp' hcp.2 (fun q hq => hF q (List.mem_cons_of_mem p hq))
    simpa only [List.prod_cons, Nat.cast_mul] using
      mul_le_mul (hF p List.mem_cons_self) ht (by positivity) (Nat.cast_nonneg p)


theorem primeSet_density_correlation_mass_model (U V : Finset ℕ)
    (hpU : ∀ p ∈ U, p.Prime) (hpV : ∀ p ∈ V, p.Prime)
    (S : ∀ p : ℕ, Finset (ZMod p))
    (vp : (ZMod U.toList.prod)ˣ) (vq : (ZMod V.toList.prod)ˣ) :
    let : NeZero U.toList.prod := ⟨(prime_list_prod_pos _ (primeSet_list_prime U hpU)).ne'⟩
    let : NeZero V.toList.prod := ⟨(prime_list_prod_pos _ (primeSet_list_prime V hpV)).ne'⟩
    ∃ F : ZMod (U ∪ V).toList.prod → ℂ,
      (∀ n : ℤ,
        densityFourier (densityCRTList U.toList (primeSet_list_prime U hpU) (primeSet_list_coprime U hpU) S).value
          ((vp : ZMod U.toList.prod) * (n : ZMod U.toList.prod)) *
        conj (densityFourier (densityCRTList V.toList (primeSet_list_prime V hpV) (primeSet_list_coprime V hpV) S).value
          ((vq : ZMod V.toList.prod) * (n : ZMod V.toList.prod))) = F (n : ZMod (U ∪ V).toList.prod)) ∧
      (let : NeZero (U ∪ V).toList.prod := ⟨(prime_list_prod_pos _
        (primeSet_list_prime (U ∪ V) (fun p hp => (Finset.mem_union.mp hp).elim (hpU p) (hpV p)))).ne'⟩
       (∑ x : ZMod (U ∪ V).toList.prod, ‖F x‖) ≤ (U ∪ V).toList.prod) := by
  intro _ _
  let hpUV : ∀ p ∈ U ∪ V, p.Prime := fun p hp =>
    (Finset.mem_union.mp hp).elim (hpU p) (hpV p)
  let : NeZero (U ∪ V).toList.prod := ⟨(prime_list_prod_pos _ (primeSet_list_prime _ hpUV)).ne'⟩
  let f : ∀ p : ℕ, ZMod p → ℂ := fun p x => (centeredDensity (S p) x : ℂ)
  obtain ⟨a, ha⟩ := densityFourier_centered_unit_product U.toList
    (primeSet_list_prime U hpU) (primeSet_list_coprime U hpU) S vp
  obtain ⟨b, hb⟩ := densityFourier_centered_unit_product V.toList
    (primeSet_list_prime V hpV) (primeSet_list_coprime V hpV) S vq
  refine ⟨primeCRTFunction (U ∪ V).toList (primeSet_list_prime _ hpUV)
    (primeSet_list_coprime _ hpUV) (correlationPrimeFactor f (supportCorrelationSide U V) a b), ?_, ?_⟩
  · intro n
    rw [ha, hb, primeCRTFunction_intCast,
      ← List.prod_toFinset _ U.nodup_toList,
      ← List.prod_toFinset _ V.nodup_toList,
      ← List.prod_toFinset _ (U ∪ V).nodup_toList]
    simp only [Finset.toList_toFinset]
    exact (local_correlation_product U V (U ∪ V) rfl f a b n).symm
  · apply primeCRTFunction_mass
    intro p hp
    let : NeZero p := ⟨(primeSet_list_prime _ hpUV p hp).ne_zero⟩
    apply correlationPrimeFactor_mass
    intro x
    simpa only [f, Complex.norm_real, Real.norm_eq_abs] using centeredDensity_abs_le (S p) x

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityKernelPacking.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def densityCubicWeight (u : ℝ) : ℝ := 1 / (1 + |u|) ^ 3

 theorem densityCubicWeight_nonneg (u : ℝ) : 0 ≤ densityCubicWeight u := by
  unfold densityCubicWeight
  positivity

 theorem densityCubicWeight_le_one (u : ℝ) : densityCubicWeight u ≤ 1 := by
  unfold densityCubicWeight
  apply (div_le_one (by positivity)).mpr
  nlinarith [abs_nonneg u, sq_nonneg |u|]

 theorem densityCubicWeight_le_inverse_square (u : ℝ) (hu : u ≠ 0) :
    densityCubicWeight u ≤ 1 / u ^ 2 := by
  unfold densityCubicWeight
  apply one_div_le_one_div_of_le (sq_pos_of_ne_zero hu)
  have he : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
  rw [he]
  nlinarith [abs_nonneg u, sq_nonneg |u|]

 theorem densityCubicWeight_rpow (u : ℝ) :
    densityCubicWeight u = (1 + |u|) ^ (-(3 : ℝ)) := by
  rw [Real.rpow_neg (by positivity), Real.rpow_ofNat]
  simp [densityCubicWeight]

 theorem densityCubicWeight_separated_sum (S : Finset ℝ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|) (v : ℝ) :
    (∑ x ∈ S, densityCubicWeight (v - x)) ≤ 1 + 4 * Real.pi ^ 2 / 3 := by
  classical
  let A := S.filter (fun x => |v - x| < 1 / 2)
  let B := S.filter (fun x => ¬ |v - x| < 1 / 2)
  have hA : A.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra hxy
    have hx' := Finset.mem_filter.mp hx
    have hy' := Finset.mem_filter.mp hy
    have hd := hsep x hx'.1 y hy'.1 hxy
    have ht : |x - y| ≤ |v - x| + |v - y| := by
      calc
        _ = |(v - y) - (v - x)| := by congr 1; ring
        _ ≤ |v - y| + |v - x| := by
          simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (v - y) (-(v - x))
        _ = _ := by ring
    linarith
  have hnear : (∑ x ∈ A, densityCubicWeight (v - x)) ≤ 1 := by
    calc
      _ ≤ ∑ _x ∈ A, (1 : ℝ) := Finset.sum_le_sum (fun x _ => densityCubicWeight_le_one (v - x))
      _ = (A.card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast hA
  let R := B.image (fun x => v - x)
  have hinj : Function.Injective (fun x : ℝ => v - x) := by
    intro x y h
    linarith
  have hRfirst : ∀ x ∈ R, (1 / 2 : ℝ) ≤ |x| := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact le_of_not_gt (Finset.mem_filter.mp hy).2
  have hRsep : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → (1 / 2 : ℝ) ≤ |x - y| := by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have hab : a ≠ b := fun h => hxy (congrArg (fun z => v - z) h)
    have h := hsep a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
    have he : |(v - a) - (v - b)| = |a - b| := by
      rw [show (v - a) - (v - b) = -(a - b) by ring, abs_neg]
    rw [he]
    linarith
  have hfar := separated_set_inverse_squares R (1 / 2) (by norm_num) hRfirst hRsep
  have hsumR : (∑ x ∈ B, 1 / (v - x) ^ 2) = ∑ x ∈ R, 1 / x ^ 2 := by
    rw [Finset.sum_image]
    exact fun x _ y _ h => hinj h
  have hB : (∑ x ∈ B, densityCubicWeight (v - x)) ≤ 4 * Real.pi ^ 2 / 3 := by
    calc
      _ ≤ ∑ x ∈ B, 1 / (v - x) ^ 2 := by
        apply Finset.sum_le_sum
        intro x hx
        apply densityCubicWeight_le_inverse_square
        intro he
        have h := (Finset.mem_filter.mp hx).2
        simp only [he, abs_zero] at h
        norm_num at h
      _ = ∑ x ∈ R, 1 / x ^ 2 := hsumR
      _ ≤ Real.pi ^ 2 / (3 * (1 / 2) ^ 2) := hfar
      _ = _ := by ring
  have hsplit := Finset.sum_filter_add_sum_filter_not S
    (fun x => |v - x| < 1 / 2) (fun x => densityCubicWeight (v - x))
  change (∑ x ∈ A, densityCubicWeight (v - x)) +
    (∑ x ∈ B, densityCubicWeight (v - x)) = _ at hsplit
  linarith

end Ostmann

end OAI

end
