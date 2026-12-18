import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterInstances
import Mathlib.Logic.Equiv.Prod
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuartetCycleCoordinates
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseCoverageContradiction
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SampleEqualityPatterns
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiberProjection
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuartetTreeData

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/SignedCycleBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem sum_funSplitAt {I G R : Type*} [Fintype I] [DecidableEq I] [Fintype G]
    [AddCommMonoid R] (i : I) (f : G → ({j : I // j ≠ i} → G) → R) :
    (∑ ρ : I → G, f (ρ i) (fun j => ρ j.1)) =
      ∑ a : G, ∑ τ : {j : I // j ≠ i} → G, f a τ := by
  have h := (Equiv.funSplitAt i G).sum_comp (fun x => f x.1 x.2)
  change (∑ ρ : I → G, f (ρ i) (fun j => ρ j.1)) = _ at h
  simpa only [Fintype.sum_prod_type] using h

theorem signedCycleCoefficient_sum_le {I G : Type*} [Fintype I] [DecidableEq I]
    [CommGroup G] [Fintype G] [DecidableEq G]
    (b : I → G → ℝ) (sign : I → ℤ) (i : I)
    (hi : sign i = 1 ∨ sign i = -1) (S : ℝ)
    (hb : ∀ j a, 0 ≤ b j a) (hS : ∀ a, b i a ≤ S) :
    (∑ ρ : I → G, if (∏ j : I, (ρ j) ^ sign j) = 1 then ∏ j : I, b j (ρ j) else 0) ≤
      S * ∏ j : {j : I // j ≠ i}, ∑ a : G, b j.1 a := by
  classical
  have hproduct (ρ : I → G) :
      (∏ j : I, (ρ j) ^ sign j) = (ρ i) ^ sign i *
        ∏ j : {j : I // j ≠ i}, (ρ j.1) ^ sign j.1 :=
    Fintype.prod_eq_mul_prod_subtype_ne _ i
  have hweight (ρ : I → G) :
      (∏ j : I, b j (ρ j)) = b i (ρ i) * ∏ j : {j : I // j ≠ i}, b j.1 (ρ j.1) :=
    Fintype.prod_eq_mul_prod_subtype_ne _ i
  simp_rw [hproduct, hweight]
  rw [sum_funSplitAt i (fun a τ =>
    if a ^ sign i * (∏ j : {j : I // j ≠ i}, (τ j) ^ sign j.1) = 1 then
      b i a * (∏ j : {j : I // j ≠ i}, b j.1 (τ j)) else 0), Finset.sum_comm]
  have hinner (τ : {j : I // j ≠ i} → G) :
      (∑ a : G, if a ^ sign i * (∏ j, (τ j) ^ sign j.1) = 1 then
        b i a * (∏ j, b j.1 (τ j)) else 0) ≤ S * ∏ j, b j.1 (τ j) := by
    rcases hi with hi | hi
    · simp only [hi, zpow_one, mul_eq_one_iff_eq_inv]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact mul_le_mul_of_nonneg_right (hS _) (Finset.prod_nonneg fun j _ => hb j.1 _)
    · simp only [hi, zpow_neg_one, inv_mul_eq_one]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact mul_le_mul_of_nonneg_right (hS _) (Finset.prod_nonneg fun j _ => hb j.1 _)
  calc
    _ ≤ ∑ τ : {j : I // j ≠ i} → G, S * ∏ j, b j.1 (τ j) :=
      Finset.sum_le_sum fun τ _ => hinner τ
    _ = _ := by rw [← Finset.mul_sum, Fintype.prod_sum]

open scoped OAI.Ostmann.CharacterInstances

theorem cycleAverage_product_energy_le {p : ℕ} [Fact p.Prime]
    {I : Type*} [Fintype I] [DecidableEq I]
    (f : I → (ZMod p)ˣ → ℂ) (sign : I → ℤ) (i : I)
    (hi : sign i = 1 ∨ sign i = -1) (S : ℝ)
    (hS : ∀ χ : MulChar (ZMod p) ℂ, ‖mellinCoefficient (f i) χ‖ ^ 2 ≤ S) :
    ((Fintype.card (ZMod p)ˣ : ℝ) ^ Fintype.card I)⁻¹ *
      (∑ m : I → (ZMod p)ˣ, ‖cycleAverage sign (fun m => ∏ j : I, f j (m j)) m‖ ^ 2) ≤
      S * ∏ j : {j : I // j ≠ i},
        (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * ∑ t : (ZMod p)ˣ, ‖f j.1 t‖ ^ 2 := by
  classical
  rw [cycleAverage_product_energy]
  have h := signedCycleCoefficient_sum_le (fun j χ => ‖mellinCoefficient (f j) χ‖ ^ 2)
    sign i hi S (fun _ _ => sq_nonneg _) hS
  convert h using 1
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  exact (mellin_parseval (f j.1)).symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/PairedPartitions.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

theorem card_pairedMaps {Ω₁ Ω₂ T : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [DecidableEq T]
    (τ₁ : Ω₁ → T) (τ₂ : Ω₂ → T) (N : ℕ)
    (hN : ∀ t, (Finset.univ.filter (fun y => τ₂ y = t)).card = N) :
    (Finset.univ.filter fun xy : Ω₁ × Ω₂ => τ₁ xy.1 = τ₂ xy.2).card =
      Fintype.card Ω₁ * N := by
  classical
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  have hy (x : Ω₁) : (∑ y : Ω₂, if τ₁ x = τ₂ y then 1 else 0) = N := by
    simpa only [Finset.card_eq_sum_ones, Finset.sum_filter, eq_comm] using hN (τ₁ x)
  simp only [hy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]

theorem pairedMaps_correlation_eq {Ω₁ Ω₂ T : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype T] [DecidableEq T]
    (τ₁ : Ω₁ → T) (τ₂ : Ω₂ → T) (f : Ω₁ → ℂ) (g : Ω₂ → ℂ) :
    (∑ t : T, fiberSum τ₁ f t * conj (fiberSum τ₂ g t)) =
      ∑ x : Ω₁, ∑ y : Ω₂, if τ₁ x = τ₂ y then f x * conj (g y) else 0 := by
  unfold fiberSum
  simp only [Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [map_sum, apply_ite, map_zero, Finset.mul_sum, mul_zero]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases hxy : τ₁ x = τ₂ y
  · simp [hxy]
  · simp [hxy, Ne.symm hxy]

theorem pairedMaps_correlation_sq_le {G Ω₁ Ω₂ T : Type*}
    [Group G] [Fintype G] [Fintype Ω₁] [Fintype Ω₂] [Fintype T]
    [DecidableEq T] [MulAction G Ω₁]
    (τ₁ : Ω₁ → T) (τ₂ : Ω₂ → T) (hτ : ∀ (z : G) x, τ₁ (z • x) = τ₁ x)
    (f : Ω₁ → ℂ) (g : Ω₂ → ℂ) (N : ℕ)
    (hN₁ : ∀ t, (Finset.univ.filter (fun x => τ₁ x = t)).card ≤ N)
    (hN₂ : ∀ t, (Finset.univ.filter (fun x => τ₂ x = t)).card ≤ N) :
    ‖∑ x : Ω₁, ∑ y : Ω₂, if τ₁ x = τ₂ y then f x * conj (g y) else 0‖ ^ 2 ≤
      (N : ℝ) ^ 2 * (∑ x : Ω₁, ‖finiteActionAverage (G := G) f x‖ ^ 2) *
        ∑ y : Ω₂, ‖g y‖ ^ 2 := by
  rw [← pairedMaps_correlation_eq]
  have hF := fiberSum_energy_le τ₁ (finiteActionAverage (G := G) f) N hN₁
  have hG := fiberSum_energy_le τ₂ g N hN₂
  have h := complex_correlation_sq_le
    (fiberSum τ₁ (finiteActionAverage (G := G) f)) (fiberSum τ₂ g)
  simp_rw [fiberSum_actionAverage τ₁ hτ f] at h hF
  apply h.trans
  have hb := mul_le_mul hF hG (by positivity) (by positivity)
  convert hb using 1
  ring

theorem partitionProduct_cycleMultiply {L C G : Type*}
    [Fintype L] [DecidableEq C] [CommGroup G]
    (component : L → C) (sign : L → ℤ)
    (hs : ∀ c, ∑ i ∈ Finset.univ.filter (fun i => component i = c), sign i = 0)
    (z : G) (m : L → G) :
    partitionProduct component (cycleMultiply sign z m) = partitionProduct component m := by
  classical
  funext c
  unfold partitionProduct
  have hprod (f : L → G) : (∏ i : {i : L // component i = c}, f i.1) =
      ∏ i ∈ Finset.univ.filter (fun i => component i = c), f i :=
    (Finset.prod_subtype _ (by simp) f).symm
  rw [hprod, hprod]
  exact cycleMultiply_preserves_product _ sign (hs c) z m

theorem pairedPartitions_projection {L C G : Type*}
    [Fintype L] [Fintype C] [DecidableEq L] [DecidableEq C]
    [CommGroup G] [Fintype G] [DecidableEq G]
    (component₁ component₂ : L → C)
    (pivot₁ : ∀ c, {i : L // component₁ i = c})
    (pivot₂ : ∀ c, {i : L // component₂ i = c})
    (sign : L → ℤ)
    (hs : ∀ c, ∑ i ∈ Finset.univ.filter (fun i => component₁ i = c), sign i = 0)
    (f g : (L → G) → ℂ) :
    ‖((Fintype.card (L → G) : ℂ) *
        (Fintype.card G ^ (Fintype.card L - Fintype.card C) : ℕ))⁻¹ *
      (∑ x : L → G, ∑ y : L → G,
        if partitionProduct component₁ x = partitionProduct component₂ y
        then f x * conj (g y) else 0)‖ ^ 2 ≤
      ((∑ x : L → G, ‖cycleAverage sign f x‖ ^ 2) / (Fintype.card (L → G) : ℝ)) *
        ((∑ y : L → G, ‖g y‖ ^ 2) / (Fintype.card (L → G) : ℝ)) := by
  let := leafCycleAction (G := G) sign
  let N := Fintype.card G ^ (Fintype.card L - Fintype.card C)
  have hN : 0 < N := pow_pos Fintype.card_pos _
  have hL : (Fintype.card (L → G) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  have h := pairedMaps_correlation_sq_le (G := G)
    (partitionProduct component₁) (partitionProduct component₂)
    (partitionProduct_cycleMultiply component₁ sign hs) f g N
    (fun P => (card_partitionProduct_filter component₁ pivot₁ P).le)
    (fun P => (card_partitionProduct_filter component₂ pivot₂ P).le)
  change ‖((Fintype.card (L → G) : ℂ) * (N : ℂ))⁻¹ * _‖ ^ 2 ≤ _
  rw [norm_mul, norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_natCast, mul_pow]
  have hscaled := mul_le_mul_of_nonneg_left h
    (sq_nonneg (((Fintype.card (L → G) : ℝ) * (N : ℝ))⁻¹))
  change _ ≤ _ * ((↑N ^ 2 * ∑ x, ‖cycleAverage sign f x‖ ^ 2) * ∑ y, ‖g y‖ ^ 2) at hscaled
  convert hscaled using 1
  field_simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/PairedRationalReduction.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

noncomputable def pairedPartitionCorrelation {L C G : Type*}
    [Fintype L] [Fintype C] [DecidableEq L] [DecidableEq C]
    [CommGroup G] [Fintype G] [DecidableEq G]
    (component₁ component₂ : L → C) (f g : (L → G) → ℂ) : ℂ :=
  ((Fintype.card (L → G) : ℂ) *
      (Fintype.card G ^ (Fintype.card L - Fintype.card C) : ℕ))⁻¹ *
    ∑ x : L → G, ∑ y : L → G,
      if partitionProduct component₁ x = partitionProduct component₂ y
      then f x * conj (g y) else 0

theorem card_pairedPartitions {L C G : Type*}
    [Fintype L] [Fintype C] [DecidableEq L] [DecidableEq C]
    [CommGroup G] [Fintype G] [DecidableEq G]
    (component₁ component₂ : L → C)
    (pivot₂ : ∀ c, {i : L // component₂ i = c}) :
    (Finset.univ.filter fun xy : (L → G) × (L → G) =>
      partitionProduct component₁ xy.1 = partitionProduct component₂ xy.2).card =
        Fintype.card (L → G) * Fintype.card G ^ (Fintype.card L - Fintype.card C) :=
  card_pairedMaps _ _ _ (card_partitionProduct_filter component₂ pivot₂)

theorem pairedRationalTree_projection {p : ℕ} [Fact p.Prime]
    (hp : 3 ≤ p) (g : ZMod p → ℂ) (hg : g 0 = 0)
    (henergy : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ))
    (n : ℕ) {C : Type*} [Fintype C] [DecidableEq C]
    (component₁ component₂ : TreeLeafIndex (n + 2) → C)
    (pivot₁ : ∀ c, {i : TreeLeafIndex (n + 2) // component₁ i = c})
    (pivot₂ : ∀ c, {i : TreeLeafIndex (n + 2) // component₂ i = c})
    (hc : Fintype.card C ≤ 3 * 2 ^ n)
    (D₁ D₂ : (ZMod p)ˣ) {K₁ K₂ : (ZMod p)ˣ}
    (T₁ : RationalTreeData (ZMod p)ˣ (n + 2) K₁)
    (T₂ : RationalTreeData (ZMod p)ˣ (n + 2) K₂)
    (XL₁ XR₁ XL₂ XR₂ : (ZMod p)ˣ) (c₁ c₂ : TreeLeafTuple Bool (n + 2)) :
    let W₁ := indexedRationalAmplitude g D₁ T₁ XL₁ XR₁ c₁
    let W₂ := indexedRationalAmplitude g D₂ T₂ XL₂ XR₂ c₂
    ∃ cycle : BalancedIncidenceCycle component₁ (bottomQuartet n),
      ‖pairedPartitionCorrelation component₁ component₂ W₁ W₂‖ ^ 2 ≤
        (3 : ℝ) ^ (2 ^ (n + 2)) *
          ((∑ m : TreeLeafIndex (n + 2) → (ZMod p)ˣ,
            ‖cycleAverage cycle.sign W₁ m‖ ^ 2) /
              (Fintype.card (TreeLeafIndex (n + 2) → (ZMod p)ˣ) : ℝ)) := by
  dsimp only
  have hcard : Fintype.card C + Fintype.card (TreeLeafIndex n) ≤
      Fintype.card (TreeLeafIndex (n + 2)) := by
    rw [card_treeLeafIndex, card_treeLeafIndex, pow_add]
    norm_num
    omega
  obtain ⟨cycle⟩ := exists_balancedIncidenceCycle component₁ (bottomQuartet n) hcard
  refine ⟨cycle, ?_⟩
  have h := pairedPartitions_projection component₁ component₂ pivot₁ pivot₂ cycle.sign
    cycle.component_balanced (indexedRationalAmplitude g D₁ T₁ XL₁ XR₁ c₁)
      (indexedRationalAmplitude g D₂ T₂ XL₂ XR₂ c₂)
  apply h.trans
  have hsecond := indexedRationalAmplitude_l2_bound hp g hg henergy D₂ T₂ XL₂ XR₂ c₂
  have hfirst : 0 ≤
      (∑ m : TreeLeafIndex (n + 2) → (ZMod p)ˣ,
        ‖cycleAverage cycle.sign (indexedRationalAmplitude g D₁ T₁ XL₁ XR₁ c₁) m‖ ^ 2) /
          (Fintype.card (TreeLeafIndex (n + 2) → (ZMod p)ˣ) : ℝ) := by positivity
  exact (mul_le_mul_of_nonneg_left hsecond hfirst).trans_eq (mul_comm _ _)

end Ostmann

end OAI

end
