import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingTemplateTransferSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRestoredEnergy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothGiantLiveSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternLogIntegrand
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPrimeHaarError
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkProductDensity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingSeparatedAverageNorm
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternBulkMean

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingTemplateWeightedSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingTemplateTransferWeight {σ A : Type} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ)
    (v : A → ℤ) (α : A → ℂ) (X : A → ℕ)
    (y : A → MovingRegularSlot n r m → σ)
    (u : TreeLeafIndex n × Fin 4 → σ) (p : ℕ) (a : A) : ℂ :=
  α a * movingTemplateCoefficient value outside μ childBound pivotBound V F φ G n (4 + r) m
    (v a) (movingRestoreSample n r m u (y a)) p (X a)

theorem movingTemplateTransferWeight_support {σ A : Type} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ)
    (v : A → ℤ) (α : A → ℂ) (X : A → ℕ)
    (y : A → MovingRegularSlot n r m → σ)
    (u : TreeLeafIndex n × Fin 4 → σ) (p : ℕ) (a : A)
    (h : movingTemplateTransferWeight value outside μ childBound pivotBound V F φ G n r m
      v α X y u p a ≠ 0) :
    let Q := Sum.elim (fun _ : Unit => p) (value ∘ u)
    let L := Sum.elim (fun _ : Unit => X a) (value ∘ y a)
    Pairwise (fun i j => (Q i).Coprime (Q j)) ∧
      (∀ i, outside.prod.Coprime (Q i)) ∧
      Pairwise (fun i j => (L i).Coprime (L j)) ∧
      (∏ i, L i).Coprime (∏ i, Q i) ∧
      (∀ i, outside.prod.Coprime (L i)) :=
  movingTemplateCoefficient_restored_support value outside μ childBound pivotBound V F φ G
    n r m (v a) u (y a) p (X a) (right_ne_zero_of_mul h)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingTemplateDiagonal.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem movingTemplate_restored_diagonal_le {σ A : Type} [Fintype σ] [Fintype A]
    (value : σ → ℕ) (hvalue : ∀ a, (value a).Prime) (outside : List ℕ)
    (μ : ℕ → σ → ℝ) (childBound pivotBound V : ℕ → ℕ)
    (F : MovingSlotState σ → ℤ → ℂ) (hF : ∀ x, F x 0 = 0)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ)
    (u : TreeLeafIndex n × Fin 4 → σ) (p : ℕ)
    (X : A → ℕ) (hX : ∀ a, (X a).Prime)
    (y : A → MovingRegularSlot n r m → σ) (v : A → ℤ)
    (α : A → ℝ) (hα : ∀ a, 0 ≤ α a) (θ : ℕ × ℕ × ℤ → ℝ)
    (hv : ∀ a, (v a).natAbs ≤ V n)
    (hvg : ∀ a, V n < X a) (hvr : ∀ a i, V n < value (y a i))
    (hsep : ∀ a b i, X a ≠ value (y b i))
    (hmass : ∀ k, (∑ a, if (X a, (∏ i, value (y a i)), v a) = k then α a else 0) ≤ θ k)
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool) :
    let _ : ∀ a, Fact (X a).Prime := fun a => ⟨hX a⟩
    let _ : ∀ a i, Fact (((value ∘ y a) i)).Prime := fun a i => ⟨hvalue (y a i)⟩
    let C := fun a => movingTemplateCoefficient value outside μ childBound pivotBound V F φ G
      n (4 + r) m (v a) (movingRestoreSample n r m u (y a)) p (X a)
    let D := p * (∏ i, value (u i)) * outside.prod
    (pivotDiagonal (fun a => X a * ∏ i, value (y a i)) v
      (fun a => (α a : ℂ) * C a *
        movingRegularTransform (movingOneGiantModuli (X a) (value ∘ y a))
          (movingOneGiantFactors (X a) (value ∘ y a) greg ggiant favorable) D (v a))).re ≤
    ∑ a, α a * θ (X a, (∏ i, value (y a i)), v a) *
      ‖C a * primeProductTransform greg (D * X a) (∏ i, value (y a i)) (v a)‖ ^ 2 := by
  let : ∀ a, Fact (X a).Prime := fun a => ⟨hX a⟩
  let : ∀ a i, Fact (((value ∘ y a) i)).Prime := fun a i => ⟨hvalue (y a i)⟩
  let C := fun a => movingTemplateCoefficient value outside μ childBound pivotBound V F φ G
    n (4 + r) m (v a) (movingRestoreSample n r m u (y a)) p (X a)
  have hc a (ha : (α a : ℂ) * C a ≠ 0) : C a ≠ 0 := right_ne_zero_of_mul ha
  have hi a (ha : (α a : ℂ) * C a ≠ 0) : Function.Injective (value ∘ y a) := by
    have hs := movingTemplateCoefficient_restored_support value outside μ childBound pivotBound V F
      φ G n r m (v a) u (y a) p (X a) (hc a ha)
    intro i j hij
    by_contra hne
    have hh := hs.2.2.1 (show (Sum.inr i : Unit ⊕ MovingRegularSlot n r m) ≠ .inr j from
      fun he => hne (Sum.inr.inj he))
    change (value (y a i)).Coprime (value (y a j)) at hh
    change value (y a i) = value (y a j) at hij
    rw [hij] at hh
    exact (hvalue (y a j)).ne_one (by simpa only [Nat.coprime_self] using hh)
  have hz a (ha : (α a : ℂ) * C a ≠ 0) : v a ≠ 0 := by
    intro he
    apply hc a ha
    simpa only [C, movingTemplateCoefficient, he] using
      movingFrequencyCoefficient_zero value outside μ childBound pivotBound V F hF φ G n
        (treeLeafMap (List.map (movingRestoreSample n r m u (y a))) n
          (movingTemplateSmall n (4 + r) m))
        (treeLeafMap (List.map (movingRestoreSample n r m u (y a))) n
          (bulkSlotLeaves n m (movingTemplateBulk n (4 + r) m))) p (X a)
  exact movingOneGiant_weighted_pivot_diagonal_le X (fun a => value ∘ y a) greg ggiant favorable
    (p * (∏ i, value (u i)) * outside.prod) v α C θ hα hi hz
    (fun a _ => (hv a).trans_lt (hvg a)) (fun a _ i => (hv a).trans_lt (hvr a i))
    (fun a b _ _ i => hsep a b i) hmass

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingTemplateHarmonicDiagonal.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem movingTemplate_harmonic_diagonal_le
    (P Pg : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hPg : ∀ p ∈ Pg, p.Prime)
    (outside : List ℕ) (μ : ℕ → P → ℝ) (childBound pivotBound V : ℕ → ℕ)
    (F : MovingSlotState P → ℤ → ℂ) (hF : ∀ x, F x 0 = 0)
    (φ : ℝ → ℝ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) (G : ℕ → ℝ)
    (cg : ℝ)
    (n r m : ℕ) (Q : MovingRegularSlot n r m → Finset ℕ)
    (u : TreeLeafIndex n × Fin 4 → P) (p : ℕ)
    (hvg : ∀ q : Pg, V n < (q : ℕ)) (hvr : ∀ q : P, V n < (q : ℕ))
    (hsep : ∀ q : Pg, ∀ a : P, (q : ℕ) ≠ (a : ℕ))
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool) :
    let A := Pg × ((MovingRegularSlot n r m → P) × transferFrequencyRange (V n))
    let X := fun a : A => (a.1 : ℕ)
    let y := fun a : A => a.2.1
    let v := fun a : A => (a.2.2 : ℤ)
    let _ : ∀ a, Fact (X a).Prime := fun a => ⟨hPg _ a.1.property⟩
    let _ : ∀ a i, Fact (y a i : ℕ).Prime := fun a i => ⟨hP _ (y a i).property⟩
    let α := fun a : A => smoothGiantPrior Pg φ cg a.1 *
      ∏ i, primeSubsetPrior P (Q i) (y a i)
    let C := fun a : A => movingTemplateCoefficient (fun q : P => (q : ℕ)) outside μ
      childBound pivotBound V F φ G n (4 + r) m (v a)
        (movingRestoreSample n r m u (y a)) p (X a)
    let θ := fun a : A => (Real.exp (smoothGiantLogNormalizer Pg φ cg) / X a) *
      ((Fintype.card (MovingRegularSlot n r m)).factorial : ℝ) *
        (∏ i, (∑ q ∈ Q i, (q : ℝ)⁻¹)⁻¹) * ((∏ i, (y a i : ℕ)) : ℝ)⁻¹
    let D := p * (∏ i, (u i : ℕ)) * outside.prod
    (pivotDiagonal (fun a => X a * ∏ i, (y a i : ℕ)) v
      (fun a => (α a : ℂ) * C a *
        movingRegularTransform (movingOneGiantModuli (X a) (fun i => (y a i : ℕ)))
          (movingOneGiantFactors (X a) (fun i => (y a i : ℕ)) greg ggiant favorable) D (v a))).re ≤
      ∑ a, α a * θ a *
        ‖C a * primeProductTransform greg (D * X a) (∏ i, (y a i : ℕ)) (v a)‖ ^ 2 := by
  intro A X y v instX instY α C θ D
  let g := fun q : ℕ => Real.exp (smoothGiantLogNormalizer Pg φ cg) / q
  have hg q : 0 ≤ g q := div_nonneg (Real.exp_nonneg _) (Nat.cast_nonneg _)
  have hα a : 0 ≤ α a :=
    mul_nonneg (smoothGiantPrior_nonneg Pg φ cg hφ0 a.1)
      (Finset.prod_nonneg (fun i _ => primeSubsetPrior_nonneg P (Q i) (y a i)))
  have hpoint a : α a ≤ g (X a) * ∏ i, primeSubsetPrior P (Q i) (y a i) := by
    apply mul_le_mul_of_nonneg_right _
      (Finset.prod_nonneg (fun i _ => primeSubsetPrior_nonneg P (Q i) (y a i)))
    change Real.exp (smoothGiantLogNormalizer Pg φ cg) * φ (Real.log (a.1 : ℕ) - cg) /
      (a.1 : ℕ) ≤ Real.exp (smoothGiantLogNormalizer Pg φ cg) / (a.1 : ℕ)
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (Real.exp_nonneg _) (hφ1 _)) (Nat.cast_nonneg _)
  have hrow (a b : A) (hx : X a = X b) (hy : y a = y b) (hv : v a = v b) : a = b :=
    Prod.ext (Subtype.ext hx) (Prod.ext hy (Subtype.ext hv))
  have hc a (ha : (α a : ℂ) * C a ≠ 0) : C a ≠ 0 := right_ne_zero_of_mul ha
  have hinj a (ha : (α a : ℂ) * C a ≠ 0) : Function.Injective (y a) := by
    have hs := movingTemplateCoefficient_restored_support (fun q : P => (q : ℕ)) outside μ
      childBound pivotBound V F φ G n r m (v a) u (y a) p (X a) (hc a ha)
    intro i j hij
    by_contra hne
    have hh := hs.2.2.1 (show (Sum.inr i : Unit ⊕ MovingRegularSlot n r m) ≠ .inr j from
      fun he => hne (Sum.inr.inj he))
    change (y a i : ℕ).Coprime (y a j : ℕ) at hh
    rw [hij] at hh
    exact (hP _ (y a j).property).ne_one (by simpa only [Nat.coprime_self] using hh)
  have hz a (ha : (α a : ℂ) * C a ≠ 0) : v a ≠ 0 := by
    intro he
    apply hc a ha
    simpa only [C, movingTemplateCoefficient, he] using
      movingFrequencyCoefficient_zero (fun q : P => (q : ℕ)) outside μ
        childBound pivotBound V F hF φ G n
        (treeLeafMap (List.map (movingRestoreSample n r m u (y a))) n
          (movingTemplateSmall n (4 + r) m))
        (treeLeafMap (List.map (movingRestoreSample n r m u (y a))) n
          (bulkSlotLeaves n m (movingTemplateBulk n (4 + r) m))) p (X a)
  have h := movingOneGiant_harmonic_diagonal_le P hP Q X
    (fun a => hPg _ a.1.property) y v α C hα g hg hrow hpoint hinj hz
    (fun a _ => ((mem_transferFrequencyRange _ _).mp a.2.2.property).trans_lt (hvg a.1))
    (fun a _ i => ((mem_transferFrequencyRange _ _).mp a.2.2.property).trans_lt (hvr (y a i)))
    (fun a b _ _ i => hsep a.1 (y b i)) greg ggiant favorable D
  simpa only [g, θ, Nat.cast_prod] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingHarmonicCounterpart.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem moving_harmonic_counterpart_le (n r m : ℕ)
    (Q : MovingRegularSlot n r m → Finset ℕ) (cg Gmin cb : ℝ)
    (X : ℕ) (y : MovingRegularSlot n r m → ℕ)
    (hX : Real.exp Gmin ≤ (X : ℝ))
    (hy : Real.exp ((2 ^ n : ℕ) * (cb - 1)) ≤ ((∏ i, y i : ℕ) : ℝ)) :
    (Real.exp cg / X) * ((Fintype.card (MovingRegularSlot n r m)).factorial : ℝ) *
        (∏ i, (∑ q ∈ Q i, (q : ℝ)⁻¹)⁻¹) * ((∏ i, y i : ℕ) : ℝ)⁻¹ ≤
      Real.exp (cg - Gmin - (2 ^ n : ℕ) * (cb - 1)) *
        ((Fintype.card (MovingRegularSlot n r m)).factorial : ℝ) *
          (∏ i, (∑ q ∈ Q i, (q : ℝ)⁻¹)⁻¹) := by
  let K := ((Fintype.card (MovingRegularSlot n r m)).factorial : ℝ) *
    (∏ i, (∑ q ∈ Q i, (q : ℝ)⁻¹)⁻¹)
  have hK : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _)
    (Finset.prod_nonneg (fun i _ => inv_nonneg.mpr
      (Finset.sum_nonneg (fun q _ => inv_nonneg.mpr (Nat.cast_nonneg q)))))
  have hp : 0 < Real.exp Gmin * Real.exp ((2 ^ n : ℕ) * (cb - 1)) := by positivity
  have hden : Real.exp Gmin * Real.exp ((2 ^ n : ℕ) * (cb - 1)) ≤
      (X : ℝ) * ((∏ i, y i : ℕ) : ℝ) :=
    mul_le_mul hX hy (Real.exp_nonneg _) (Nat.cast_nonneg _)
  calc
    _ = (Real.exp cg / ((X : ℝ) * ((∏ i, y i : ℕ) : ℝ))) * K := by
      dsimp only [K]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ (Real.exp cg / (Real.exp Gmin * Real.exp ((2 ^ n : ℕ) * (cb - 1)))) * K :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (Real.exp_nonneg _) hp hden) hK
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_sub]
      rw [show cg - (Gmin + (2 ^ n : ℕ) * (cb - 1)) =
        cg - Gmin - (2 ^ n : ℕ) * (cb - 1) by ring]
      dsimp only [K]
      ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingRestoredHarmonicCost.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingTemplate_restored_harmonic_cost_le {σ : Type} [Fintype σ]
    (value tier : σ → ℕ) (hvalue : ∀ a, 0 < value a) (k : ℕ)
    (outside : List ℕ) (cb cd : ℝ) (μ : ℕ → σ → ℝ)
    (hμ : ∀ j a, μ j a ≠ 0 → tier a = j)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ) (s : ℤ)
    (u : TreeLeafIndex n × Fin 4 → σ) (hu : (∏ i, μ n (u i)) ≠ 0)
    (y : MovingRegularSlot n r m → σ) (hn : n < k)
    (hsmall : ∀ j : TreeLeafIndex n × Fin r, tier (y (j.1, .inl j.2)) ≠ k)
    (hbulk : ∀ j : TreeLeafIndex n × Fin m, tier (y (j.1, .inr j.2)) = k)
    (XL XR : ℕ) (Q : MovingRegularSlot n r m → Finset ℕ) (cg Gmin : ℝ)
    (hX : Real.exp Gmin ≤ (XR : ℝ))
    (h : movingTemplateCoefficient value outside μ childBound pivotBound V
      (fun x s => (movingBulkLeafLogWeight value tier k outside cb cd x.data : ℂ) * F x s)
      φ G n (4 + r) m s (movingRestoreSample n r m u y) XL XR ≠ 0) :
    (Real.exp cg / XR) * ((Fintype.card (MovingRegularSlot n r m)).factorial : ℝ) *
        (∏ i, (∑ q ∈ Q i, (q : ℝ)⁻¹)⁻¹) * ((∏ i, value (y i) : ℕ) : ℝ)⁻¹ ≤
      Real.exp (cg - Gmin - (2 ^ n : ℕ) * (cb - 1)) *
        ((Fintype.card (MovingRegularSlot n r m)).factorial : ℝ) *
          (∏ i, (∑ q ∈ Q i, (q : ℝ)⁻¹)⁻¹) := by
  exact moving_harmonic_counterpart_le n r m Q cg Gmin cb XR (value ∘ y) hX
    (movingTemplateCoefficient_restored_log_product_lower value tier hvalue k outside cb cd μ hμ
      childBound pivotBound V F φ G n r m s u hu y hn hsmall hbulk XL XR h)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingTemplateTransferRaw.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

local instance transferTemplateSum_prime {J I : Type*} (q : J → ℕ) (p : I → ℕ)
    [∀ j, Fact (q j).Prime] [∀ i, Fact (p i).Prime] (i : J ⊕ I) :
    Fact (Sum.elim q p i).Prime := by
  cases i <;> dsimp only [Sum.elim] <;> infer_instance

local instance transferTemplateSum_neZero {J I : Type*} (q : J → ℕ) (p : I → ℕ)
    [∀ j, NeZero (q j)] [∀ i, NeZero (p i)] (i : J ⊕ I) :
    NeZero (Sum.elim q p i) := by
  cases i <;> dsimp only [Sum.elim] <;> infer_instance


theorem movingTemplate_prior_transfer_raw {σ A : Type} [Fintype σ] [Fintype A]
    (value : σ → ℕ) (hvalue : ∀ a, (value a).Prime)
    (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ)
    (P I : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hPI : P ⊆ I)
    (hI : ∀ p ∈ I, 0 < p) (hφ : ∀ x, 0 ≤ φ x)
    (hpos : 0 < smoothGiantMass P φ (G (n + 1)))
    (hμ : ∀ a, 0 ≤ μ n a) (hμmass : ∑ a, μ n a = 1)
    (X : A → ℕ) (hX : ∀ a, (X a).Prime)
    (y : A → MovingRegularSlot n r m → σ) (v : A → ℤ) (α : A → ℂ)
    (sets : ∀ q : ℕ, Finset (ZMod q))
    (hsets : ∀ a, (sets (value a)).Nonempty)
    (hcard : ∀ a, (sets (value a)).card < value a)
    (ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool)
    (hgiant : ∀ a x, ggiant (X a) (-x) = conj (ggiant (X a) x))
    (N H T : ℕ) (hv : ∀ a, (v a).natAbs ≤ N)
    (hH : ∀ a, X a * (∏ i, value (y a i)) ≤ H)
    (hscale : ∀ (u : TreeLeafIndex n × Fin 4 → σ), (∏ i, μ n (u i)) ≠ 0 → ∀ p, p ∈ I →
      2 * N * H ≤ T * (p * ∏ i, value (u i)))
    (hlarge : ∀ a q, q.Prime → q ∣ X a * (∏ i, value (y a i)) → T < q) :
    let _ : ∀ a, Fact (X a).Prime := fun a => ⟨hX a⟩
    let _ : ∀ a i, Fact (((value ∘ y a) i)).Prime := fun a i => ⟨hvalue (y a i)⟩
    let greg := normalizedResidueFamily sets
    let U := fun u : TreeLeafIndex n × Fin 4 → σ => ∏ i, value (u i)
    let L := fun a => movingOneGiantModuli (X a) (value ∘ y a)
    let _ : ∀ a i, NeZero (L a i) := fun a i => by
      cases i with
      | inl _ => exact ⟨(hX a).ne_zero⟩
      | inr j => exact ⟨(hvalue (y a j)).ne_zero⟩
    let gL := fun a => movingOneGiantFactors (X a) (value ∘ y a) greg ggiant favorable
    let Q := fun (u : TreeLeafIndex n × Fin 4 → σ) (p : P) =>
      movingOneGiantModuli (p : ℕ) (value ∘ u)
    let _ : ∀ u p i, NeZero (Q u p i) := fun u p i => by
      cases i with
      | inl _ => exact ⟨(hP p p.property).ne_zero⟩
      | inr j => exact ⟨(hvalue (u j)).ne_zero⟩
    let gQ := fun (u : TreeLeafIndex n × Fin 4 → σ) (p : P) =>
      movingOneGiantFactors (p : ℕ) (value ∘ u) greg ggiant favorable
    let W := movingTemplateTransferWeight value outside μ childBound pivotBound V F φ G n r m v α X y
    Real.exp (-smoothGiantLogNormalizer P φ (G (n + 1))) *
      ‖∑ u : TreeLeafIndex n × Fin 4 → σ, ((∏ i, μ n (u i) : ℝ) : ℂ) *
        ∑ p : P, (smoothGiantPrior P φ (G (n + 1)) p : ℂ) *
          ∑ a, W u p a * movingRegularTransform (Sum.elim (Q u p) (L a))
            (movingSumFactors (Q u p) (L a) (gQ u p) (gL a)) outside.prod (v a)‖ ^ 2 ≤
      (∑ u : TreeLeafIndex n × Fin 4 → σ, (∏ i, μ n (u i)) * (U u : ℝ) *
        ∑ p ∈ I, φ (Real.log p - G (n + 1)) *
          (pivotDiagonal (fun a => ∏ i, L a i) v
            (movingRegularCoefficient L gL outside.prod (U u) v (W u) p)).re) +
      ‖∑ u : TreeLeafIndex n × Fin 4 → σ, (((∏ i, μ n (u i)) * (U u : ℝ) : ℝ) : ℂ) *
        ∑ s ∈ transferFrequencyRange T, ∑ a, ∑ b,
          if validTransferredPivot I
              (v a * (∏ i, L b i) - v b * (∏ i, L a i)) (s * U u) then
            let p := reconstructedPivot
              (v a * (∏ i, L b i) - v b * (∏ i, L a i)) (s * U u)
            (φ (Real.log p - G (n + 1)) : ℂ) * W u p a * conj (W u p b) *
              movingRegularTransform (Sum.elim (L a) (L b))
                (movingSumFactors (L a) (L b) (gL a) (gL b)) outside.prod s
          else 0‖ := by
  let : ∀ a, Fact (X a).Prime := fun a => ⟨hX a⟩
  let : ∀ a, Fact (value a).Prime := fun a => ⟨hvalue a⟩
  let : ∀ a i, Fact (((value ∘ y a) i)).Prime := fun a i => ⟨hvalue (y a i)⟩
  let greg := normalizedResidueFamily sets
  let U := fun u : TreeLeafIndex n × Fin 4 → σ => ∏ i, value (u i)
  let Q := fun (u : TreeLeafIndex n × Fin 4 → σ) (p : P) =>
    movingOneGiantModuli (p : ℕ) (value ∘ u)
  let L := fun a => movingOneGiantModuli (X a) (value ∘ y a)
  let : ∀ (u : TreeLeafIndex n × Fin 4 → σ) (p : P) i, Fact (Q u p i).Prime := by
    intro u p i
    cases i with
    | inl _ => exact ⟨hP p p.property⟩
    | inr j => exact ⟨hvalue (u j)⟩
  let gQ := fun (u : TreeLeafIndex n × Fin 4 → σ) (p : P) =>
    movingOneGiantFactors (p : ℕ) (value ∘ u) greg ggiant favorable
  let : ∀ a i, Fact (L a i).Prime := fun a i => by
    cases i <;> dsimp only [L, movingOneGiantModuli, Sum.elim, Function.comp_apply] <;> infer_instance
  let : ∀ a i, NeZero (L a i) := fun a i => by infer_instance
  let gL := fun a => movingOneGiantFactors (X a) (value ∘ y a) greg ggiant favorable
  let W := movingTemplateTransferWeight value outside μ childBound pivotBound V F φ G n r m v α X y
  have hprod (a : A) : (∏ i, L a i) = X a * ∏ i, value (y a i) :=
    movingOneGiantModuli_product (X a) (value ∘ y a)
  have hQprod u p : (∏ i, Q u p i) = (p : ℕ) * U u :=
    movingOneGiantModuli_product (p : ℕ) (value ∘ u)
  have hs u p a (h : W u p a ≠ 0) :=
    movingTemplateTransferWeight_support value outside μ childBound pivotBound V F φ G
      n r m v α X y u p a h
  have hgL a i x : gL a i (-x) = conj (gL a i x) :=
    movingOneGiantFactors_neg (X a) (value ∘ y a) greg ggiant favorable
      (hgiant a) (fun j x => by
        dsimp only [greg]
        rw [normalizedResidueFamily_eq]
        exact normalizedResidueTransform_neg _ x) i x
  have ht := smoothGiantPrior_full_transform_transfer
    (Y := TreeLeafIndex n × Fin 4 → σ) (A := A)
    (J := Unit ⊕ (TreeLeafIndex n × Fin 4)) (H := Unit ⊕ MovingRegularSlot n r m) P I hP hPI hI φ (G (n + 1)) hφ hpos
    (fun u : TreeLeafIndex n × Fin 4 → σ => ∏ i, μ n (u i))
    (fun u => Finset.prod_nonneg (fun i _ => hμ (u i)))
    (by rw [← Fintype.prod_sum]; simp only [hμmass, Finset.prod_const_one]) U
    (fun u => Finset.prod_pos (fun i _ => (hvalue (u i)).pos)) Q gQ hQprod (.inl ())
    (fun u p i => match i with | .inl _ => ∅ | .inr j => sets (value (u j)))
    (fun u p x => by
      change ‖if favorable (p : ℕ) then complexUnitPhase (ggiant p x) else 0‖ ≤ 1
      split_ifs
      · exact complexUnitPhase_norm_le _
      · simp)
    (fun u p i hi => by
      cases i with
      | inl i => cases i; exact (hi rfl).elim
      | inr j => exact normalizedResidueFamily_eq sets (value (u j)))
    (fun u p i hi => by
      cases i with
      | inl i => cases i; exact (hi rfl).elim
      | inr j => exact hsets (u j))
    (fun u p i hi => by
      cases i with
      | inl i => cases i; exact (hi rfl).elim
      | inr j => exact hcard (u j)) (fun _ => L) (fun _ => gL) (fun _ => hgL) (fun _ => outside.prod) (fun _ => v) W
    (fun u p a hw => ⟨(hs u p a hw).1, (hs u p a hw).2.1⟩)
    (fun u p _ a hw => by
      have h := hs u p a hw
      refine ⟨h.2.2.1, ?_, h.2.2.2.2⟩
      have hc := h.2.2.2.1
      change (∏ i, L a i).Coprime (∏ i, movingOneGiantModuli p (value ∘ u) i) at hc
      simpa only [L, U, movingOneGiantModuli_product, Function.comp_apply] using hc)
    N H T (fun _ _ _ a _ => hv a) (fun _ _ _ a _ => (hprod a).trans_le (hH a))
    hscale (fun _ a q hq hd => hlarge a q hq ((hprod a) ▸ hd))
  with_reducible exact ht

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingTemplateTransfer.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

local instance transferFinalSum_prime {J I : Type*} (q : J → ℕ) (p : I → ℕ)
    [∀ j, Fact (q j).Prime] [∀ i, Fact (p i).Prime] (i : J ⊕ I) :
    Fact (Sum.elim q p i).Prime := by
  cases i <;> dsimp only [Sum.elim] <;> infer_instance

local instance transferFinalSum_neZero {J I : Type*} (q : J → ℕ) (p : I → ℕ)
    [∀ j, NeZero (q j)] [∀ i, NeZero (p i)] (i : J ⊕ I) :
    NeZero (Sum.elim q p i) := by
  cases i <;> dsimp only [Sum.elim] <;> infer_instance


theorem movingTemplate_prior_transfer {σ A : Type} [Fintype σ] [Fintype A]
    (value : σ → ℕ) (hvalue : ∀ a, (value a).Prime)
    (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ)
    (P I : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hPI : P ⊆ I)
    (hI : ∀ p ∈ I, 0 < p) (hφ : ∀ x, 0 ≤ φ x)
    (hpos : 0 < smoothGiantMass P φ (G (n + 1)))
    (hμ : ∀ a, 0 ≤ μ n a) (hμmass : ∑ a, μ n a = 1)
    (X : A → ℕ) (hX : ∀ a, (X a).Prime)
    (y : A → MovingRegularSlot n r m → σ) (v : A → ℤ) (α : A → ℂ)
    (sets : ∀ q : ℕ, Finset (ZMod q))
    (hsets : ∀ a, (sets (value a)).Nonempty)
    (hcard : ∀ a, (sets (value a)).card < value a)
    (ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool)
    (hgiant : ∀ a x, ggiant (X a) (-x) = conj (ggiant (X a) x))
    (N H T : ℕ) (hv : ∀ a, (v a).natAbs ≤ N)
    (hH : ∀ a, X a * (∏ i, value (y a i)) ≤ H)
    (hscale : ∀ (u : TreeLeafIndex n × Fin 4 → σ), (∏ i, μ n (u i)) ≠ 0 → ∀ p, p ∈ I →
      2 * N * H ≤ T * (p * ∏ i, value (u i)))
    (hlarge : ∀ a q, q.Prime → q ∣ X a * (∏ i, value (y a i)) → T < q) :
    let _ : ∀ a, Fact (X a).Prime := fun a => ⟨hX a⟩
    let _ : ∀ a i, Fact (((value ∘ y a) i)).Prime := fun a i => ⟨hvalue (y a i)⟩
    let greg := normalizedResidueFamily sets
    let U := fun u : TreeLeafIndex n × Fin 4 → σ => ∏ i, value (u i)
    let L := fun a => movingOneGiantModuli (X a) (value ∘ y a)
    let _ : ∀ a i, NeZero (L a i) := fun a i => by
      cases i with
      | inl _ => exact ⟨(hX a).ne_zero⟩
      | inr j => exact ⟨(hvalue (y a j)).ne_zero⟩
    let gL := fun a => movingOneGiantFactors (X a) (value ∘ y a) greg ggiant favorable
    let W := movingTemplateTransferWeight value outside μ childBound pivotBound V F φ G n r m v α X y
    Real.exp (-smoothGiantLogNormalizer P φ (G (n + 1))) *
      ‖∑ u : TreeLeafIndex n × Fin 4 → σ, ((∏ i, μ n (u i) : ℝ) : ℂ) *
        ∑ p : P, (smoothGiantPrior P φ (G (n + 1)) p : ℂ) *
          ∑ a, W u p a * movingTaggedTransform
            (Sum.elim (fun b : Bool => if b then (p : ℕ) else X a)
              (value ∘ movingRestoreSample n r m u (y a)))
            (Sum.elim (fun _ => true) (fun _ => false)) greg ggiant favorable outside.prod (v a)‖ ^ 2 ≤
      (∑ u : TreeLeafIndex n × Fin 4 → σ, (∏ i, μ n (u i)) * (U u : ℝ) *
        ∑ p ∈ I, φ (Real.log p - G (n + 1)) *
          (pivotDiagonal (fun a => ∏ i, L a i) v
            (movingRegularCoefficient L gL outside.prod (U u) v (W u) p)).re) +
      ‖∑ u : TreeLeafIndex n × Fin 4 → σ, (((∏ i, μ n (u i)) * (U u : ℝ) : ℝ) : ℂ) *
        ∑ s ∈ transferFrequencyRange T, ∑ a, ∑ b,
          if validTransferredPivot I
              (v a * (∏ i, L b i) - v b * (∏ i, L a i)) (s * U u) then
            let p := reconstructedPivot
              (v a * (∏ i, L b i) - v b * (∏ i, L a i)) (s * U u)
            (φ (Real.log p - G (n + 1)) : ℂ) * W u p a * conj (W u p b) *
              movingRegularTransform (Sum.elim (L a) (L b))
                (movingSumFactors (L a) (L b) (gL a) (gL b)) outside.prod s
          else 0‖ := by
  let greg := normalizedResidueFamily sets
  let W := movingTemplateTransferWeight value outside μ childBound pivotBound V F φ G n r m v α X y
  have ht := movingTemplate_prior_transfer_raw value hvalue outside μ childBound pivotBound V F
    φ G n r m P I hP hPI hI hφ hpos hμ hμmass X hX y v α sets hsets hcard ggiant favorable
    hgiant N H T hv hH hscale hlarge
  have hsum := movingOneGiant_restored_average value (fun z => (hvalue z).ne_zero) n r m
    P (fun p => (hP p p.property).ne_zero) X (fun a => (hX a).ne_zero) y v outside.prod
    greg ggiant favorable (fun u => ((∏ i, μ n (u i) : ℝ) : ℂ))
    (fun p => (smoothGiantPrior P φ (G (n + 1)) p : ℂ)) (fun u p a => W u p a)
  exact (congrArg (fun z : ℂ =>
    Real.exp (-smoothGiantLogNormalizer P φ (G (n + 1))) * ‖z‖ ^ 2) hsum).le.trans ht

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingAmplitudeIndex.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

abbrev MovingAmplitudeIndex (σ : Type) (Pg : Finset ℕ) (n r m : ℕ) (V : ℕ → ℕ) :=
  Pg × ((MovingRegularSlot n r m → σ) × transferFrequencyRange (V n))

noncomputable def movingAmplitudePrior {σ : Type} (Pg : Finset ℕ) (n r m : ℕ)
    (V : ℕ → ℕ) (ρ : Pg → ℝ) (ν : MovingRegularSlot n r m → σ → ℝ)
    (a : MovingAmplitudeIndex σ Pg n r m V) : ℝ :=
  ρ a.1 * ∏ i, ν i (a.2.1 i)


theorem movingTemplatePrimeAmplitude_index {σ : Type} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ)
    (Pg : Finset ℕ) (ρ : Pg → ℝ) (ν : MovingRegularSlot n r m → σ → ℝ)
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool) :
    movingTemplatePrimeAmplitude value outside μ childBound pivotBound V F φ G n (4 + r) m
      Pg ρ (movingTemplateRestoredPrior n r m (μ n) ν) greg ggiant favorable =
    ∑ u : TreeLeafIndex n × Fin 4 → σ, ((∏ i, μ n (u i) : ℝ) : ℂ) *
      ∑ p : Pg, (ρ p : ℂ) * ∑ a : MovingAmplitudeIndex σ Pg n r m V,
        movingTemplateTransferWeight value outside μ childBound pivotBound V F φ G n r m
          (fun a => a.2.2.val) (fun a => (movingAmplitudePrior Pg n r m V ρ ν a : ℂ))
          (fun a => (a.1 : ℕ)) (fun a => a.2.1) u p a *
          movingTaggedTransform
            (Sum.elim (fun b : Bool => if b then (p : ℕ) else (a.1 : ℕ))
              (value ∘ movingRestoreSample n r m u a.2.1))
            (Sum.elim (fun _ => true) (fun _ => false)) greg ggiant favorable outside.prod a.2.2.val := by
  rw [movingTemplatePrimeAmplitude_restore]
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  simp only [MovingAmplitudeIndex, Fintype.sum_prod_type, movingTemplateTransferWeight,
    movingAmplitudePrior, Complex.ofReal_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro X _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro y _
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingAmplitudeTerms.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

theorem movingOneGiant_transform_tagged {I : Type*} [Fintype I]
    (X : ℕ) (p : I → ℕ) [NeZero X] [∀ i, NeZero (p i)]
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool) (D : ℕ) (s : ℤ) :
    movingRegularTransform (movingOneGiantModuli X p)
      (movingOneGiantFactors X p greg ggiant favorable) D s =
    movingTaggedTransform (movingOneGiantModuli X p)
      (Sum.elim (fun _ => true) (fun _ => false)) greg ggiant favorable D s := by
  unfold movingRegularTransform movingTaggedTransform
  apply Finset.prod_congr rfl
  intro i _
  cases i <;> rfl

local instance amplitudeSum_neZero {J I : Type*} (q : J → ℕ) (p : I → ℕ)
    [∀ j, NeZero (q j)] [∀ i, NeZero (p i)] (i : J ⊕ I) :
    NeZero (Sum.elim q p i) := by
  cases i <;> dsimp only [Sum.elim] <;> infer_instance

theorem movingOneGiant_pair_transform_tagged {I : Type*} [Fintype I]
    (X Y : ℕ) (p q : I → ℕ) [NeZero X] [NeZero Y]
    [∀ i, NeZero (p i)] [∀ i, NeZero (q i)]
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool) (D : ℕ) (s : ℤ) :
    movingRegularTransform (Sum.elim (movingOneGiantModuli X p) (movingOneGiantModuli Y q))
      (movingSumFactors (movingOneGiantModuli X p) (movingOneGiantModuli Y q)
        (movingOneGiantFactors X p greg ggiant favorable)
        (movingOneGiantFactors Y q greg ggiant favorable)) D s =
    movingTaggedTransform (Sum.elim (movingOneGiantModuli X p) (movingOneGiantModuli Y q))
      (Sum.elim (Sum.elim (fun _ : Unit => true) (fun _ => false))
        (Sum.elim (fun _ : Unit => true) (fun _ => false))) greg ggiant favorable D s := by
  unfold movingRegularTransform movingTaggedTransform
  apply Finset.prod_congr rfl
  intro i _
  rcases i with (i | i) <;> cases i <;> rfl

noncomputable def movingAmplitudeDiagonal {σ : Type} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ) (Pg I : Finset ℕ)
    (ρ : Pg → ℝ) (ν : MovingRegularSlot n r m → σ → ℝ)
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool) : ℝ :=
  let A := MovingAmplitudeIndex σ Pg n r m V
  let X := fun a : A => (a.1 : ℕ)
  let y := fun a : A => a.2.1
  let v := fun a : A => a.2.2.val
  let α := fun a : A => (movingAmplitudePrior Pg n r m V ρ ν a : ℂ)
  let W := movingTemplateTransferWeight value outside μ childBound pivotBound V F φ G
    n r m v α X y
  ∑ u : TreeLeafIndex n × Fin 4 → σ, (∏ i, μ n (u i)) * (∏ i, value (u i) : ℕ) *
    ∑ p ∈ I, φ (Real.log p - G (n + 1)) *
      (pivotDiagonal (fun a => X a * ∏ i, value (y a i)) v
        (fun a => W u p a * movingTaggedTransform (movingOneGiantModuli (X a) (value ∘ y a))
          (Sum.elim (fun _ => true) (fun _ => false)) greg ggiant favorable
          (p * (∏ i, value (u i)) * outside.prod) (v a))).re

noncomputable def movingAmplitudeOffDiagonal {σ : Type} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ) (Pg I : Finset ℕ)
    (ρ : Pg → ℝ) (ν : MovingRegularSlot n r m → σ → ℝ)
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool) : ℂ :=
  ∑ u : TreeLeafIndex n × Fin 4 → σ,
    (((∏ i, μ n (u i)) * (∏ i, value (u i) : ℕ) : ℝ) : ℂ) *
      ∑ s : transferFrequencyRange (V (n + 1)),
        ∑ a : MovingAmplitudeIndex σ Pg n r m V,
          ∑ b : MovingAmplitudeIndex σ Pg n r m V,
            (movingAmplitudePrior Pg n r m V ρ ν a : ℂ) *
              (movingAmplitudePrior Pg n r m V ρ ν b : ℂ) *
                movingTemplateIntegerFourierTerm value outside μ childBound pivotBound V F φ G
                  n r m I a.1 b.1 s.val a.2.1 b.2.1 greg ggiant favorable u a.2.2.val b.2.2.val

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingAmplitudeHarmonicDiagonal.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingAmplitude_harmonic_diagonal_le
    (P Pg I : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hPg : ∀ p ∈ Pg, p.Prime)
    (outside : List ℕ) (μ : ℕ → P → ℝ) (hμ : ∀ j a, 0 ≤ μ j a)
    (childBound pivotBound V : ℕ → ℕ)
    (F : MovingSlotState P → ℤ → ℂ) (hF : ∀ x, F x 0 = 0)
    (φ : ℝ → ℝ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) (G : ℕ → ℝ)
    (n r m : ℕ) (Q : MovingRegularSlot n r m → Finset ℕ)
    (hvg : ∀ q : Pg, V n < (q : ℕ)) (hvr : ∀ q : P, V n < (q : ℕ))
    (hsep : ∀ q : Pg, ∀ a : P, (q : ℕ) ≠ (a : ℕ))
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool) :
    let ρ := smoothGiantPrior Pg φ (G (n + 1))
    let ν := fun i => primeSubsetPrior P (Q i)
    let A := MovingAmplitudeIndex P Pg n r m V
    let α := fun a : A => movingAmplitudePrior Pg n r m V ρ ν a
    let θ := fun a : A =>
      (Real.exp (smoothGiantLogNormalizer Pg φ (G (n + 1))) / (a.1 : ℕ)) *
      ((Fintype.card (MovingRegularSlot n r m)).factorial : ℝ) *
        (∏ i, (∑ q ∈ Q i, (q : ℝ)⁻¹)⁻¹) * ((∏ i, (a.2.1 i : ℕ)) : ℝ)⁻¹
    movingAmplitudeDiagonal Subtype.val outside μ childBound pivotBound V F φ G n r m Pg I
      ρ ν greg ggiant favorable ≤
    ∑ u : TreeLeafIndex n × Fin 4 → P, (∏ i, μ n (u i)) * (∏ i, (u i : ℕ) : ℕ) *
      ∑ p ∈ I, φ (Real.log p - G (n + 1)) * ∑ a : A, α a * θ a *
        ‖movingTemplateCoefficient Subtype.val outside μ childBound pivotBound V F φ G
          n (4 + r) m a.2.2.val (movingRestoreSample n r m u a.2.1) p a.1 *
          primeProductTransform greg (p * (∏ i, (u i : ℕ)) * outside.prod * (a.1 : ℕ))
            (∏ i, (a.2.1 i : ℕ)) a.2.2.val‖ ^ 2 := by
  intro ρ ν A α θ
  unfold movingAmplitudeDiagonal
  dsimp only
  apply Finset.sum_le_sum
  intro u _
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (Finset.prod_nonneg (fun i _ => hμ n (u i))) (Nat.cast_nonneg _))
  apply Finset.sum_le_sum
  intro p _
  apply mul_le_mul_of_nonneg_left _ (hφ0 _)
  have hd := movingTemplate_harmonic_diagonal_le P Pg hP hPg outside μ childBound pivotBound V
    F hF φ hφ0 hφ1 G (G (n + 1)) n r m Q u p hvg hvr hsep greg ggiant favorable
  dsimp only at hd
  let : ∀ a : A, Fact (a.1 : ℕ).Prime := fun a => ⟨hPg _ a.1.property⟩
  let : ∀ a : A, ∀ i, Fact (a.2.1 i : ℕ).Prime := fun a i => ⟨hP _ (a.2.1 i).property⟩
  simpa only [movingTemplateTransferWeight, movingAmplitudePrior, movingOneGiant_transform_tagged,
    ρ, ν, α, θ, Nat.cast_prod, Function.comp_def]
    using hd

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingAmplitudeHarmonicCost.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingAmplitudeRegularEnergy
    (P Pg I : Finset ℕ) (outside : List ℕ) (μ : ℕ → P → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState P → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ)
    (Q : MovingRegularSlot n r m → Finset ℕ)
    (greg : ∀ q : ℕ, ZMod q → ℂ) : ℝ :=
  let ρ := smoothGiantPrior Pg φ (G (n + 1))
  let ν := fun i => primeSubsetPrior P (Q i)
  ∑ u : TreeLeafIndex n × Fin 4 → P, (∏ i, μ n (u i)) * (∏ i, (u i : ℕ) : ℕ) *
    ∑ p ∈ I, φ (Real.log p - G (n + 1)) *
      ∑ a : MovingAmplitudeIndex P Pg n r m V,
        movingAmplitudePrior Pg n r m V ρ ν a *
          ‖movingTemplateCoefficient Subtype.val outside μ childBound pivotBound V F φ G
            n (4 + r) m a.2.2.val (movingRestoreSample n r m u a.2.1) p a.1 *
            primeProductTransform greg (p * (∏ i, (u i : ℕ)) * outside.prod * (a.1 : ℕ))
              (∏ i, (a.2.1 i : ℕ)) a.2.2.val‖ ^ 2

theorem movingAmplitude_harmonic_cost_le
    (P Pg I : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hPg : ∀ p ∈ Pg, p.Prime)
    (tier : P → ℕ) (k : ℕ) (outside : List ℕ) (cb cd : ℝ)
    (μ : ℕ → P → ℝ) (hμ0 : ∀ j a, 0 ≤ μ j a)
    (hμ : ∀ j a, μ j a ≠ 0 → tier a = j)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState P → ℤ → ℂ)
    (hF : ∀ x, F x 0 = 0)
    (φ : ℝ → ℝ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) (G : ℕ → ℝ)
    (n r m : ℕ) (hn : n < k) (Q : MovingRegularSlot n r m → Finset ℕ)
    (hsmall : ∀ j : TreeLeafIndex n × Fin r, ∀ q : P,
      primeSubsetPrior P (Q (j.1, .inl j.2)) q ≠ 0 → tier q ≠ k)
    (hbulk : ∀ j : TreeLeafIndex n × Fin m, ∀ q : P,
      primeSubsetPrior P (Q (j.1, .inr j.2)) q ≠ 0 → tier q = k)
    (hvg : ∀ q : Pg, V n < (q : ℕ)) (hvr : ∀ q : P, V n < (q : ℕ))
    (hsep : ∀ q : Pg, ∀ a : P, (q : ℕ) ≠ (a : ℕ))
    (Gmin : ℝ) (hX : ∀ q : Pg, Real.exp Gmin ≤ (q : ℝ))
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool) :
    let Fw := fun x s =>
      (movingBulkLeafLogWeight Subtype.val tier k outside cb cd x.data : ℂ) * F x s
    let K := Real.exp (smoothGiantLogNormalizer Pg φ (G (n + 1)) - Gmin -
      (2 ^ n : ℕ) * (cb - 1)) * ((Fintype.card (MovingRegularSlot n r m)).factorial : ℝ) *
        (∏ i, (∑ q ∈ Q i, (q : ℝ)⁻¹)⁻¹)
    movingAmplitudeDiagonal Subtype.val outside μ childBound pivotBound V Fw φ G n r m Pg I
      (smoothGiantPrior Pg φ (G (n + 1))) (fun i => primeSubsetPrior P (Q i)) greg ggiant favorable ≤
      K * movingAmplitudeRegularEnergy P Pg I outside μ childBound pivotBound V Fw φ G n r m Q greg := by
  intro Fw K
  have hFw x : Fw x 0 = 0 := by simp only [Fw, hF, mul_zero]
  have hdiag := movingAmplitude_harmonic_diagonal_le P Pg I hP hPg outside μ hμ0
    childBound pivotBound V Fw hFw φ hφ0 hφ1 G n r m Q hvg hvr hsep greg ggiant favorable
  apply hdiag.trans
  dsimp only at hdiag ⊢
  unfold movingAmplitudeRegularEnergy
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  by_cases hu : (∏ i, μ n (u i)) = 0
  · simp only [hu, zero_mul, mul_zero, Finset.sum_const_zero, le_refl]
  have hU : 0 ≤ (∏ i, μ n (u i)) * (∏ i, (u i : ℕ) : ℕ) :=
    mul_nonneg (Finset.prod_nonneg (fun i _ => hμ0 n (u i))) (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro p hp
  apply Finset.sum_le_sum
  intro a _
  let α := movingAmplitudePrior Pg n r m V (smoothGiantPrior Pg φ (G (n + 1)))
    (fun i => primeSubsetPrior P (Q i)) a
  have hα : 0 ≤ α := mul_nonneg (smoothGiantPrior_nonneg Pg φ (G (n + 1)) hφ0 a.1)
    (Finset.prod_nonneg (fun i _ => primeSubsetPrior_nonneg P (Q i) (a.2.1 i)))
  by_cases ha : α = 0
  · simp only [show movingAmplitudePrior Pg n r m V (smoothGiantPrior Pg φ (G (n + 1)))
      (fun i => primeSubsetPrior P (Q i)) a = 0 from ha, zero_mul, mul_zero, le_refl]
  have hν i : primeSubsetPrior P (Q i) (a.2.1 i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha) i (Finset.mem_univ i)
  by_cases hc : movingTemplateCoefficient Subtype.val outside μ childBound pivotBound V Fw φ G
      n (4 + r) m a.2.2.val (movingRestoreSample n r m u a.2.1) p a.1 = 0
  · simp only [hc, zero_mul, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, le_refl]
  have hcost := movingTemplate_restored_harmonic_cost_le Subtype.val tier
    (fun q => (hP q q.property).pos) k outside cb cd μ hμ childBound pivotBound V F φ G
    n r m a.2.2.val u hu a.2.1 hn (fun j => hsmall j _ (hν _))
    (fun j => hbulk j _ (hν _)) p a.1 Q (smoothGiantLogNormalizer Pg φ (G (n + 1)))
    Gmin (hX a.1) hc
  have hpos := mul_nonneg hU (hφ0 (Real.log p - G (n + 1)))
  have hcost' := mul_le_mul_of_nonneg_left hcost
    (mul_nonneg (mul_nonneg hpos hα) (sq_nonneg
      ‖movingTemplateCoefficient Subtype.val outside μ childBound pivotBound V Fw φ G
        n (4 + r) m a.2.2.val (movingRestoreSample n r m u a.2.1) p a.1 *
        primeProductTransform greg (p * (∏ i, (u i : ℕ)) * outside.prod * (a.1 : ℕ))
          (∏ i, (a.2.1 i : ℕ)) a.2.2.val‖))
  dsimp only [α] at hcost'
  simp only [Nat.cast_prod] at hcost'
  dsimp only [K]
  simp only [Nat.cast_prod]
  convert hcost' using 1 <;> ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingMaskedTemplateEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingRestoredCompensationProduct {A : Type*} (value : A → ℕ)
    (n r m : ℕ) (x : MovingRegularSlot n (4 + r) m → A) : ℕ :=
  ∏ i : TreeLeafIndex n × Fin 4, value (x (movingReverseTemplate n r m (.inl i)))

@[simp] theorem movingRestoredCompensationProduct_restore {A : Type*} (value : A → ℕ)
    (n r m : ℕ) (u : TreeLeafIndex n × Fin 4 → A) (y : MovingRegularSlot n r m → A) :
    movingRestoredCompensationProduct value n r m (movingRestoreSample n r m u y) =
      ∏ i, value (u i) := by
  simp only [movingRestoredCompensationProduct, movingRestoreSample,
    Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]

noncomputable def movingMaskedTemplateKernel
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (outside : List ℕ) (μ : ℕ → P → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState P → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ)
    (greg : ∀ q : ℕ, ZMod q → ℂ)
    (x : MovingRegularSlot n (4 + r) m → P) (p X : ℕ) (s : ℤ) : ℝ :=
  let q := fun i => (x i : ℕ)
  let _ : ∀ i, Fact (q i).Prime := fun i => ⟨hP _ (x i).property⟩
  ‖movingTemplateCoefficient Subtype.val outside μ childBound pivotBound V F φ G
      n (4 + r) m s x p X‖ ^ 2 *
    naturalRegularMultiplier q (movingRestoredActive n r m) s
      (fun i => ((outside.prod * tupleCofactor q i : ℕ) : ZMod (q i)))
      (fun i => greg (q i)) p X

theorem movingMaskedTemplateKernel_restore
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (outside : List ℕ) (μ : ℕ → P → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState P → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ)
    (greg : ∀ q : ℕ, ZMod q → ℂ)
    (u : TreeLeafIndex n × Fin 4 → P) (y : MovingRegularSlot n r m → P)
    (p X : ℕ) (s : ℤ) :
    movingMaskedTemplateKernel P hP outside μ childBound pivotBound V F φ G n r m greg
      (movingRestoreSample n r m u y) p X s =
    ‖movingTemplateCoefficient Subtype.val outside μ childBound pivotBound V F φ G
        n (4 + r) m s (movingRestoreSample n r m u y) p X *
      primeProductTransform greg (p * (∏ i, (u i : ℕ)) * outside.prod * X)
        (∏ i, (y i : ℕ)) s‖ ^ 2 := by
  have he := movingTemplateCoefficient_restored_multiplier Subtype.val
    (fun a : P => hP _ a.property) outside μ childBound pivotBound V F φ G n r m s u y p X greg
  dsimp only at he
  unfold movingMaskedTemplateKernel
  dsimp only
  convert he using 1
  congr 3
  ac_rfl

noncomputable def movingMaskedTemplateEnergy
    (P Pg I : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (outside : List ℕ) (μ : ℕ → P → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState P → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ)
    (Q : MovingRegularSlot n r m → Finset ℕ) (greg : ∀ q : ℕ, ZMod q → ℂ)
    (weight : (MovingRegularSlot n (4 + r) m → P) → ℝ) : ℝ :=
  ∑ x : MovingRegularSlot n (4 + r) m → P,
    (∏ i, movingTemplateRestoredPrior n r m (μ n) (fun i => primeSubsetPrior P (Q i)) i (x i)) *
      (weight x * ∑ p ∈ I, φ (Real.log p - G (n + 1)) *
        ∑ X : Pg, smoothGiantPrior Pg φ (G (n + 1)) X *
          ∑ s : transferFrequencyRange (V n),
            movingMaskedTemplateKernel P hP outside μ childBound pivotBound V F φ G n r m
              greg x p X s.val)

theorem movingMaskedTemplateKernel_nonneg
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (outside : List ℕ) (μ : ℕ → P → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState P → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ)
    (greg : ∀ q : ℕ, ZMod q → ℂ)
    (x : MovingRegularSlot n (4 + r) m → P) (p X : ℕ) (s : ℤ) :
    0 ≤ movingMaskedTemplateKernel P hP outside μ childBound pivotBound V F φ G n r m greg x p X s := by
  unfold movingMaskedTemplateKernel
  dsimp only
  apply mul_nonneg (sq_nonneg _)
  unfold naturalRegularMultiplier
  apply Finset.prod_nonneg
  intro i _
  split <;> positivity


theorem movingMaskedTemplateEnergy_weight_le
    (P Pg I : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (outside : List ℕ) (μ : ℕ → P → ℝ)
    (hμ : ∀ j a, 0 ≤ μ j a)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState P → ℤ → ℂ)
    (φ : ℝ → ℝ) (hφ : ∀ t, 0 ≤ φ t) (G : ℕ → ℝ) (n r m : ℕ)
    (Q : MovingRegularSlot n r m → Finset ℕ) (greg : ∀ q : ℕ, ZMod q → ℂ)
    (weight : (MovingRegularSlot n (4 + r) m → P) → ℝ) (B : ℝ)
    (hweight : ∀ x, (∏ i, movingTemplateRestoredPrior n r m (μ n)
      (fun i => primeSubsetPrior P (Q i)) i (x i)) ≠ 0 → weight x ≤ B) :
    movingMaskedTemplateEnergy P Pg I hP outside μ childBound pivotBound V F φ G n r m Q greg weight ≤
      B * movingMaskedTemplateEnergy P Pg I hP outside μ childBound pivotBound V F φ G n r m Q greg (fun _ => 1) := by
  unfold movingMaskedTemplateEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  let mass := ∏ i, movingTemplateRestoredPrior n r m (μ n) (fun i => primeSubsetPrior P (Q i)) i (x i)
  have hm : 0 ≤ mass := by
    apply Finset.prod_nonneg
    intro i _
    unfold movingTemplateRestoredPrior
    cases he : (movingReverseTemplate n r m).symm i with
    | inl j => exact hμ n (x i)
    | inr j => exact primeSubsetPrior_nonneg P (Q j) (x i)
  by_cases hz : mass = 0
  · change mass * _ ≤ B * (mass * _)
    simp only [hz, zero_mul, mul_zero, le_refl]
  have hE : 0 ≤ ∑ p ∈ I, φ (Real.log p - G (n + 1)) *
      ∑ X : Pg, smoothGiantPrior Pg φ (G (n + 1)) X *
        ∑ s : transferFrequencyRange (V n),
          movingMaskedTemplateKernel P hP outside μ childBound pivotBound V F φ G n r m greg x p X s.val := by
    apply Finset.sum_nonneg
    intro p _
    apply mul_nonneg (hφ _)
    apply Finset.sum_nonneg
    intro X _
    apply mul_nonneg (smoothGiantPrior_nonneg Pg φ (G (n + 1)) hφ X)
    exact Finset.sum_nonneg (fun s _ => movingMaskedTemplateKernel_nonneg P hP outside μ
      childBound pivotBound V F φ G n r m greg x p X s.val)
  have ht := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hweight x hz) hE) hm
  convert ht using 1
  ring


theorem movingRestoredCompensationProduct_le_exp
    (P : Finset ℕ) (μ : P → ℝ) (n r m : ℕ)
    (ν : MovingRegularSlot n r m → P → ℝ) (b : ℝ)
    (hb : ∀ a, μ a ≠ 0 → (a : ℝ) ≤ Real.exp b)
    (x : MovingRegularSlot n (4 + r) m → P)
    (hx : (∏ i, movingTemplateRestoredPrior n r m μ ν i (x i)) ≠ 0) :
    (movingRestoredCompensationProduct Subtype.val n r m x : ℝ) ≤
      Real.exp (((2 ^ n * 4 : ℕ) : ℝ) * b) := by
  have hm (i : TreeLeafIndex n × Fin 4) :
      μ (x (movingReverseTemplate n r m (.inl i))) ≠ 0 := by
    have h := Finset.prod_ne_zero_iff.mp hx (movingReverseTemplate n r m (.inl i))
      (Finset.mem_univ _)
    simpa only [movingTemplateRestoredPrior, Equiv.symm_apply_apply, Sum.elim_inl] using h
  calc
    (movingRestoredCompensationProduct Subtype.val n r m x : ℝ) =
        ∏ i : TreeLeafIndex n × Fin 4, (x (movingReverseTemplate n r m (.inl i)) : ℝ) := by
      simp only [movingRestoredCompensationProduct, Nat.cast_prod]
    _ ≤ ∏ _i : TreeLeafIndex n × Fin 4, Real.exp b := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact Nat.cast_nonneg _
      · intro i _
        exact hb _ (hm i)
    _ = Real.exp (((2 ^ n * 4 : ℕ) : ℝ) * b) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, card_treeLeafIndex,
        Fintype.card_fin, ← Real.exp_nat_mul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingFullHarmonicCost.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem moving_harmonic_full_counterpart_le (n r m : ℕ)
    (Q : MovingRegularSlot n r m → Finset ℕ) (cg Gmin totalLower : ℝ)
    (X : ℕ) (y : MovingRegularSlot n r m → ℕ)
    (hX : Real.exp Gmin ≤ (X : ℝ))
    (hy : Real.exp (totalLower) ≤ ((∏ i, y i : ℕ) : ℝ)) :
    (Real.exp cg / X) * ((Fintype.card (MovingRegularSlot n r m)).factorial : ℝ) *
        (∏ i, (∑ q ∈ Q i, (q : ℝ)⁻¹)⁻¹) * ((∏ i, y i : ℕ) : ℝ)⁻¹ ≤
      Real.exp (cg - Gmin - totalLower) *
        ((Fintype.card (MovingRegularSlot n r m)).factorial : ℝ) *
          (∏ i, (∑ q ∈ Q i, (q : ℝ)⁻¹)⁻¹) := by
  let K := ((Fintype.card (MovingRegularSlot n r m)).factorial : ℝ) *
    (∏ i, (∑ q ∈ Q i, (q : ℝ)⁻¹)⁻¹)
  have hK : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _)
    (Finset.prod_nonneg (fun i _ => inv_nonneg.mpr
      (Finset.sum_nonneg (fun q _ => inv_nonneg.mpr (Nat.cast_nonneg q)))))
  have hp : 0 < Real.exp Gmin * Real.exp (totalLower) := by positivity
  have hden : Real.exp Gmin * Real.exp (totalLower) ≤
      (X : ℝ) * ((∏ i, y i : ℕ) : ℝ) :=
    mul_le_mul hX hy (Real.exp_nonneg _) (Nat.cast_nonneg _)
  calc
    _ = (Real.exp cg / ((X : ℝ) * ((∏ i, y i : ℕ) : ℝ))) * K := by
      dsimp only [K]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ (Real.exp cg / (Real.exp Gmin * Real.exp (totalLower))) * K :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (Real.exp_nonneg _) hp hden) hK
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_sub]
      rw [show cg - (Gmin + totalLower) =
        cg - Gmin - totalLower by ring]
      dsimp only [K]
      ring


theorem movingTemplate_restored_full_harmonic_cost_le {σ : Type} [Fintype σ]
    (value tier : σ → ℕ) (hvalue : ∀ a, 0 < value a) (k : ℕ)
    (outside : List ℕ) (cb cd : ℝ) (μ : ℕ → σ → ℝ)
    (hμ : ∀ j a, μ j a ≠ 0 → tier a = j)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ) (s : ℤ)
    (u : TreeLeafIndex n × Fin 4 → σ) (hu : (∏ i, μ n (u i)) ≠ 0)
    (y : MovingRegularSlot n r m → σ) (hn : n < k)
    (hsmall : ∀ j : TreeLeafIndex n × Fin r, tier (y (j.1, .inl j.2)) ≠ k)
    (hbulk : ∀ j : TreeLeafIndex n × Fin m, tier (y (j.1, .inr j.2)) = k)
    (lower : TreeLeafIndex n × Fin r → ℝ)
    (hlower : ∀ j, Real.exp (lower j) ≤ (value (y (j.1, .inl j.2)) : ℝ))
    (XL XR : ℕ) (Q : MovingRegularSlot n r m → Finset ℕ) (cg Gmin : ℝ)
    (hX : Real.exp Gmin ≤ (XR : ℝ))
    (h : movingTemplateCoefficient value outside μ childBound pivotBound V
      (fun x s => (movingBulkLeafLogWeight value tier k outside cb cd x.data : ℂ) * F x s)
      φ G n (4 + r) m s (movingRestoreSample n r m u y) XL XR ≠ 0) :
    (Real.exp cg / XR) * ((Fintype.card (MovingRegularSlot n r m)).factorial : ℝ) *
        (∏ i, (∑ q ∈ Q i, (q : ℝ)⁻¹)⁻¹) * ((∏ i, value (y i) : ℕ) : ℝ)⁻¹ ≤
      Real.exp (cg - Gmin - ((∑ j, lower j) + (2 ^ n : ℕ) * (cb - 1))) *
        ((Fintype.card (MovingRegularSlot n r m)).factorial : ℝ) *
          (∏ i, (∑ q ∈ Q i, (q : ℝ)⁻¹)⁻¹) := by
  exact moving_harmonic_full_counterpart_le n r m Q cg Gmin
    ((∑ j, lower j) + (2 ^ n : ℕ) * (cb - 1)) XR (value ∘ y) hX
    (movingTemplateCoefficient_restored_full_product_lower value tier hvalue k outside cb cd μ hμ
      childBound pivotBound V F φ G n r m s u hu y hn hsmall hbulk lower hlower XL XR h)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/HarmonicPairIntegral.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators

theorem norm_harmonic_pair_integral_le (u v r s C : ℝ) (hu : 1 ≤ u) (hr : 1 ≤ r)
    (huv : u ≤ v) (hrs : r ≤ s) (hv : v ≤ u + 1) (hs : s ≤ r + 1)
    (hC : 0 ≤ C) (F : ℝ → ℝ → ℂ)
    (hF : ∀ x ∈ Set.Ioc u v, ∀ y ∈ Set.Ioc r s, ‖F x y‖ ≤ C) :
    ‖∫ x in Set.Ioc u v, ∫ y in Set.Ioc r s,
      F x y / ((x : ℂ) * (y : ℂ))‖ ≤ C / (u * r) := by
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hpoint (x : ℝ) (hx : x ∈ Set.Ioc u v) (y : ℝ) (hy : y ∈ Set.Ioc r s) :
      ‖F x y / ((x : ℂ) * (y : ℂ))‖ ≤ C / (u * r) := by
    have hx0 := hu0.trans hx.1
    have hy0 := hr0.trans hy.1
    simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hx0, abs_of_pos hy0]
    exact (div_le_div_of_nonneg_right (hF x hx y hy) (mul_nonneg hx0.le hy0.le)).trans
      (div_le_div_of_nonneg_left hC (mul_pos hu0 hr0)
        (mul_le_mul hx.1.le hy.1.le hr0.le hx0.le))
  have hin (x : ℝ) (hx : x ∈ Set.Ioc u v) :=
    norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioc_lt_top (hpoint x hx)
  simp only [Real.volume_real_Ioc_of_le hrs] at hin
  have hout := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioc_lt_top hin
  rw [Real.volume_real_Ioc_of_le huv] at hout
  calc
    _ ≤ (C / (u * r) * (s - r)) * (v - u) := hout
    _ ≤ C / (u * r) * 1 * 1 := by gcongr <;> linarith
    _ = _ := by ring


theorem finite_harmonic_pair_sum_norm {A : Type*} [Fintype A]
    (u v r s C : ℝ) (hu : 1 ≤ u) (hr : 1 ≤ r)
    (huv : u ≤ v) (hrs : r ≤ s) (hv : v ≤ u + 1) (hs : s ≤ r + 1)
    (hC : 0 ≤ C) (w : A → ℂ) (F : A → ℝ → ℝ → ℂ)
    (hmeas : ∀ a, Measurable (Function.uncurry (F a)))
    (K : A → ℝ) (hK : ∀ a, 0 ≤ K a)
    (hbound : ∀ a x, x ∈ Set.Ioc u v → ∀ y, y ∈ Set.Ioc r s → ‖F a x y‖ ≤ K a)
    (hmean : ∀ x ∈ Set.Ioc u v, ∀ y ∈ Set.Ioc r s, ‖∑ a, w a * F a x y‖ ≤ C) :
    ‖∑ a, w a * ∫ x in Set.Ioc u v, ∫ y in Set.Ioc r s,
      F a x y / ((x : ℂ) * (y : ℂ))‖ ≤ C / (u * r) := by
  let box := Set.Ioc u v ×ˢ Set.Ioc r s
  let H := fun a (z : ℝ × ℝ) => box.indicator
    (fun z => w a * F a z.1 z.2 / ((z.1 : ℂ) * (z.2 : ℂ))) z
  have hH (a : A) : Measurable (H a) := by
    apply Measurable.indicator _ (measurableSet_Ioc.prod measurableSet_Ioc)
    exact (measurable_const.mul (hmeas a)).div
      ((Complex.continuous_ofReal.measurable.comp measurable_fst).mul
        (Complex.continuous_ofReal.measurable.comp measurable_snd))
  have hnorm (a : A) (z : ℝ × ℝ) : ‖H a z‖ ≤ ‖w a‖ * K a / (u * r) := by
    by_cases hz : z ∈ box
    · obtain ⟨hx, hy⟩ := hz
      have hx0 : 0 < z.1 := (lt_of_lt_of_le zero_lt_one hu).trans hx.1
      have hy0 : 0 < z.2 := (lt_of_lt_of_le zero_lt_one hr).trans hy.1
      simp only [H, Set.indicator_of_mem (show z ∈ box from ⟨hx, hy⟩), norm_div,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0, abs_of_pos hy0]
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hbound a z.1 hx z.2 hy) (norm_nonneg _))
        (mul_nonneg hx0.le hy0.le)).trans
        (div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (hK a)) (by positivity)
          (mul_le_mul hx.1.le hy.1.le (by linarith) hx0.le))
    · rw [show H a z = 0 from Set.indicator_of_notMem hz _]
      simp only [norm_zero]
      exact div_nonneg (mul_nonneg (norm_nonneg _) (hK a)) (by linarith [mul_pos (lt_of_lt_of_le zero_lt_one hu) (lt_of_lt_of_le zero_lt_one hr)])
  let μ := volume.restrict (Set.Ioc u v)
  let ν := volume.restrict (Set.Ioc r s)
  have hp (a : A) : Integrable (H a) (μ.prod ν) :=
    ⟨(hH a).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall (hnorm a))⟩
  have hi (a : A) (x : ℝ) : Integrable (fun y => H a (x, y)) ν :=
    ⟨((hH a).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall (fun y => hnorm a (x, y)))⟩
  have hswap := double_integral_finset_sum (Finset.univ : Finset A) μ ν
    (fun a x y => H a (x, y)) (fun a _ => hi a) (fun a _ => (hp a).integral_prod_left)
  have heq (a : A) : (∫ x, ∫ y, H a (x, y) ∂ν ∂μ) =
      w a * ∫ x in Set.Ioc u v, ∫ y in Set.Ioc r s,
        F a x y / ((x : ℂ) * (y : ℂ)) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    dsimp only
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro y hy
    simp only [H, box, Set.indicator_of_mem (show (x, y) ∈ box from ⟨hx, hy⟩)]
    ring
  have hinside : (∫ x, ∫ y, ∑ a, H a (x, y) ∂ν ∂μ) =
      ∫ x in Set.Ioc u v, ∫ y in Set.Ioc r s,
        (∑ a, w a * F a x y) / ((x : ℂ) * (y : ℂ)) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    apply setIntegral_congr_fun measurableSet_Ioc
    intro y hy
    simp only [H, box, Set.indicator_of_mem (show (x, y) ∈ box from ⟨hx, hy⟩),
      Finset.sum_div]
  simp only [heq] at hswap
  rw [← hswap, hinside]
  exact norm_harmonic_pair_integral_le u v r s C hu hr huv hrs hv hs hC _ hmean

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/PrimePairHaarRegularity.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators

theorem continuous_pageGiantWeight (P : PublishedProgressionInput) (Q q a : ℕ) :
    Continuous (pageGiantWeight P Q q a) := by
  unfold pageGiantWeight pageMultiplier
  fun_prop

theorem continuous_correctedPrimePairAverage (P : PublishedProgressionInput) (Q q : ℕ)
    [NeZero q] (c : ℕ → ℕ → ℂ) :
    Continuous (Function.uncurry (correctedPrimePairAverage P Q q c)) := by
  unfold correctedPrimePairAverage Function.uncurry
  apply continuous_const.mul
  apply continuous_finsetSum
  intro z _
  exact ((continuous_const.mul ((continuous_pageGiantWeight P Q q _).comp continuous_fst)).mul
    ((continuous_pageGiantWeight P Q q _).comp continuous_snd))

theorem correctedPrimePairAverage_norm_le (P : PublishedProgressionInput) (Q q : ℕ)
    [NeZero q] (c : ℕ → ℕ → ℂ) (A : ℝ) (hA : 0 ≤ A)
    (hc : ∀ a : (ZMod q)ˣ, ∀ b : (ZMod q)ˣ,
      ‖c (a : ZMod q).val (b : ZMod q).val‖ ≤ A)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖correctedPrimePairAverage P Q q c x y‖ ≤ 4 * A := by
  have hcard : (Fintype.card ((ZMod q)ˣ × (ZMod q)ˣ) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hpoint (z : (ZMod q)ˣ × (ZMod q)ˣ) :
      ‖c (z.1 : ZMod q).val (z.2 : ZMod q).val *
        pageGiantWeight P Q q (z.1 : ZMod q).val x *
        pageGiantWeight P Q q (z.2 : ZMod q).val y‖ ≤ 4 * A := by
    simp only [norm_mul]
    calc
      _ ≤ A * 2 * 2 :=
        mul_le_mul (mul_le_mul (hc z.1 z.2) (pageGiantWeight_norm_le_two P Q q _ x hx)
          (norm_nonneg _) hA) (pageGiantWeight_norm_le_two P Q q _ y hy)
          (norm_nonneg _) (by positivity)
      _ = _ := by ring
  unfold correctedPrimePairAverage
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (Fintype.card ((ZMod q)ˣ × (ZMod q)ˣ) : ℝ)⁻¹ * ∑ _z : (ZMod q)ˣ × (ZMod q)ˣ, 4 * A :=
      mul_le_mul_of_nonneg_left
        ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun z _ => hpoint z))) (by positivity)
    _ = 4 * A := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]


theorem prime_pair_haar_sum_norm {A : Type*} [Fintype A]
    (P : PublishedProgressionInput) (Q : ℕ) (q : A → ℕ) [∀ a, NeZero (q a)]
    (c : A → ℕ → ℕ → ℂ) (H : A → ℝ → ℝ → ℂ)
    (hH : ∀ a, Measurable (Function.uncurry (H a)))
    (K B : A → ℝ) (hK : ∀ a, 0 ≤ K a) (hB : ∀ a, 0 ≤ B a)
    (hbound : ∀ a x y, ‖H a x y‖ ≤ K a)
    (hc : ∀ a, ∀ z : (ZMod (q a))ˣ, ∀ w : (ZMod (q a))ˣ,
      ‖c a (z : ZMod (q a)).val (w : ZMod (q a)).val‖ ≤ B a)
    (u v r s C : ℝ) (hu : 1 ≤ u) (hr : 1 ≤ r)
    (huv : u ≤ v) (hrs : r ≤ s) (hv : v ≤ u + 1) (hs : s ≤ r + 1)
    (hC : 0 ≤ C) (w : A → ℂ)
    (hmean : ∀ x ∈ Set.Ioc u v, ∀ y ∈ Set.Ioc r s,
      ‖∑ a, w a * (H a x y * correctedPrimePairAverage P Q (q a) (c a) x y)‖ ≤ C) :
    ‖∑ a, w a * ∫ x in Set.Ioc u v, ∫ y in Set.Ioc r s,
      H a x y * correctedPrimePairAverage P Q (q a) (c a) x y / ((x : ℂ) * (y : ℂ))‖ ≤
      C / (u * r) := by
  apply finite_harmonic_pair_sum_norm u v r s C hu hr huv hrs hv hs hC w
    (fun a x y => H a x y * correctedPrimePairAverage P Q (q a) (c a) x y)
    (fun a => (hH a).mul (continuous_correctedPrimePairAverage P Q (q a) (c a)).measurable)
    (fun a => K a * (4 * B a)) (fun a => mul_nonneg (hK a) (mul_nonneg (by norm_num) (hB a))) _ hmean
  intro a x hx y hy
  rw [norm_mul]
  exact mul_le_mul (hbound a x y)
    (correctedPrimePairAverage_norm_le P Q (q a) (c a) (B a) (hB a) (hc a) x y
      (by linarith [hx.1]) (by linarith [hy.1])) (norm_nonneg _) (hK a)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternBulkMajorant.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingPattern_flagged_pointwise_bound {A B C : Type*}
    [Fintype B] [Fintype C] {N : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (μ : ℕ → A → ℝ) (ν : B → A → ℝ) (prime : A → ℕ)
    (n : ℕ) (t : Bool → FrequencyTree ℤ n) (small bulk : Bool → TreeLeafTuple (List B) n)
    (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c}) (E : ℝ)
    (hprime : ∀ a, (prime a).Prime) (hμ : ∀ j a, 0 ≤ μ j a) (hν : ∀ j a, 0 ≤ ν j a)
    (hbound : ∀ j a, (prime a : ℝ) * μ j a ≤ E)
    (G : (Fin (N + 1) → A) → ℂ) (x : Fin (N + 1) → A) :
    ‖movingOriginalPatternWeight e μ ν prime n pattern G x *
      movingPatternFlagProduct e prime n t small bulk pattern rep x‖ ≤
      (‖G x‖ * ((2 : ℝ) ^ Fintype.card C * E ^ (4 * n * 2 ^ n - Fintype.card C))) *
        productPrior (fun i => Sum.elim ν (fun c => μ (movingSampleTier (rep c).val.2)) (e i)) x := by
  have h := movingPattern_flagged_weight_bound e μ ν prime n t small bulk pattern rep E hprime hμ hν hbound
    (fun _ => G x) ‖G x‖ (norm_nonneg _) (fun _ => le_rfl) x
  by_cases hi : Function.Injective (fun c => x (e.symm (.inr c))) <;>
    simpa only [movingOriginalPatternWeight, movingPatternInjectionGuard, hi, ite_true, ite_false] using h


theorem movingPattern_signed_bulk_majorant {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (μ : ℕ → A → ℝ) (ν : B → A → ℝ) (prime : A → ℕ)
    (t : Bool → FrequencyTree ℤ n) (small : Bool → TreeLeafTuple (List B) n)
    (slot : (TreeLeafIndex n × Fin m) ↪ B) (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
    (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c}) (E : ℝ) (hE : 0 ≤ E)
    (hprime : ∀ a, (prime a).Prime) (hμ : ∀ j a, 0 ≤ μ j a) (hν : ∀ j a, 0 ≤ ν j a)
    (hnmass : ∀ j, ∑ a, ν j a = 1)
    (hbound : ∀ j a, (prime a : ℝ) * μ j a ≤ E)
    (G : (Fin (N + 1) → A) → ℂ) (D : (Fin (N + 1) → A) → ℝ)
    (hG : ∀ x, ‖movingPatternBulkMean e ν slot G x‖ ≤ D x)
    (seed : TreeLeafIndex n × Fin m → A) :
    let law := fun i => Sum.elim ν (fun c => μ (movingSampleTier (rep c).val.2)) (e i)
    ‖∑ x, movingOriginalPatternWeight e μ ν prime n pattern G x *
      movingPatternFlagProduct e prime n t small (movingPatternBulkLeaves n m slot perm) pattern rep x‖ ≤
      ((2 : ℝ) ^ Fintype.card C * E ^ (4 * n * 2 ^ n - Fintype.card C)) *
        ∑ x, productPrior law x * D x := by
  intro law
  let κ := (2 : ℝ) ^ Fintype.card C * E ^ (4 * n * 2 ^ n - Fintype.card C)
  have hκ : 0 ≤ κ := mul_nonneg (by positivity) (pow_nonneg hE _)
  have hlaw (i : Fin (N + 1)) (a : A) : 0 ≤ law i a := by
    dsimp only [law]
    cases e i with
    | inl b => exact hν b a
    | inr c => exact hμ _ a
  rw [movingPattern_original_bulk_mean_eq e μ ν prime hnmass t small slot perm pattern rep G seed]
  calc
    _ ≤ ∑ x, (D x * κ) * productPrior law x := norm_sum_le_of_le _ (fun x _ =>
      (movingPattern_flagged_pointwise_bound e μ ν prime n t small
        (movingPatternBulkLeaves n m slot perm) pattern rep E hprime hμ hν hbound
        (movingPatternBulkMean e ν slot G) x).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hG x) hκ)
          (productPrior_nonneg law hlaw x)))
    _ = κ * ∑ x, productPrior law x * D x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring

end Ostmann

end OAI

end
