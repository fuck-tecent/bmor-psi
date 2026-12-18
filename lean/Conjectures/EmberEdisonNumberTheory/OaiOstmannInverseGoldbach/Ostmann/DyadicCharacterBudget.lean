import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PivotProductPrior
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HermitianEigenvector
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DiagonalTransfer
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SquareCharacterMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RepeatRemovalAsymptotics
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ModularCompensatedPrecision

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/PivotIntegerTransfer.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical


theorem pivot_integer_transfer (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {n : ℕ} (Q : Fin n → Finset ℕ) (hQP : ∀ i, Q i ⊆ P)
    (hQ : ∀ i, (∑ p ∈ Q i, (p : ℝ)⁻¹) ≠ 0)
    (S : Finset (Fin n → P)) (hS : ∀ x ∈ S, Function.Injective x)
    (T : Finset ℕ) (hT : ∀ x ∈ S, (∏ i, (x i : ℕ)) ∈ T)
    (row : ∀ x : Fin n → P, Fin (∏ i, (x i : ℕ)) → ℂ)
    (hrow : ∀ x ∈ S, ∀ u, ‖row x u‖ ≤ 1)
    (B : ∀ M : ℕ, Fin M → ℂ) :
    ‖∑ x ∈ S, (productPrior (fun i => primeSubsetPrior P (Q i)) x : ℂ) *
        ∑ u, row x u * B (∏ i, (x i : ℕ)) u‖ ^ 2 ≤
      ((n.factorial : ℝ) * ∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) *
        ∑ M ∈ T, ∑ u, ‖B M u‖ ^ 2 := by
  let μ := fun x : Fin n → P => productPrior (fun i => primeSubsetPrior P (Q i)) x
  let F := fun M : ℕ => ∑ u, ‖B M u‖ ^ 2
  let K := (n.factorial : ℝ) * ∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹
  have hμ : ∀ x, 0 ≤ μ x := fun x => productPrior_nonneg _ (fun i p => primeSubsetPrior_nonneg _ _ p) x
  have hF : ∀ M, 0 ≤ F M := fun M => Finset.sum_nonneg (fun u _ => sq_nonneg _)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hmass : (∑ x : S, μ x) ≤ 1 := by
    rw [Finset.sum_coe_sort S μ]
    calc
      _ ≤ ∑ x, μ x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun x _ _ => hμ x)
      _ = 1 := productPrior_mass _ (fun i => primeSubsetPrior_mass P (Q i) (hQP i) (hQ i))
  have hr : ∀ x : S, (∑ u, ‖row x u‖ ^ 2) ≤ (∏ i, (x.val i : ℕ)) := by
    intro x
    calc
      _ ≤ ∑ _u : Fin (∏ i, (x.val i : ℕ)), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro u _
        have hh := hrow x x.property u
        nlinarith [norm_nonneg (row x u)]
      _ = _ := by simp
  have hcs := subprobability_transfer_row_bound (fun x : S => μ x) (fun x => hμ x) hmass
    (fun x : S => row x) (fun x : S => B (∏ i, (x.val i : ℕ)))
    (fun x : S => ((∏ i, (x.val i : ℕ)) : ℝ))
    (by simpa only [Nat.cast_prod] using hr)
  have hext : (∑ x ∈ S, μ x * ((∏ i, (x i : ℕ)) * F (∏ i, (x i : ℕ)))) ≤
      K * ∑ M ∈ T, F M := by
    rw [← Finset.sum_fiberwise_of_maps_to hT, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro M hMT
    calc
      _ = (∑ x ∈ S.filter (fun x => (∏ i, (x i : ℕ)) = M), μ x) * ((M : ℝ) * F M) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x hx
        rw [(Finset.mem_filter.mp hx).2]
      _ ≤ (K * (M : ℝ)⁻¹) * ((M : ℝ) * F M) := by
        exact mul_le_mul_of_nonneg_right (harmonic_distinct_product_mass P hP Q S hS M)
          (mul_nonneg (Nat.cast_nonneg M) (hF M))
      _ ≤ K * F M := by
        by_cases hM : M = 0
        · simp only [hM, Nat.cast_zero, inv_zero, mul_zero, zero_mul]
          exact mul_nonneg hK (hF 0)
        · have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM
          exact le_of_eq (by field_simp)
  have hcs' : ‖∑ x ∈ S, (μ x : ℂ) * ∑ u, row x u * B (∏ i, (x i : ℕ)) u‖ ^ 2 ≤
      ∑ x ∈ S, μ x * ((∏ i, (x i : ℕ)) * F (∏ i, (x i : ℕ))) := by
    have hs₁ := Finset.sum_coe_sort S (fun x : Fin n → P =>
      (μ x : ℂ) * ∑ u, row x u * B (∏ i, (x i : ℕ)) u)
    have hs₂ := Finset.sum_coe_sort S (fun x : Fin n → P =>
      μ x * ((∏ i, (x i : ℕ)) * F (∏ i, (x i : ℕ))))
    rw [← hs₁, ← hs₂]
    simpa only [Nat.cast_prod, F] using hcs
  exact hcs'.trans hext

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/PivotResidueGrouping.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem pivot_residue_grouping {A U : Type*} [Fintype A] [Fintype U]
    (key : A → U) (row : U → ℂ) (c : A → ℂ) :
    (∑ a, row (key a) * c a) = ∑ u, row u * groupedCoefficient key c u := by
  symm
  unfold groupedCoefficient
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem pivot_grouped_integer_transfer {A : ℕ → Type*} [∀ M, Fintype (A M)]
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {n : ℕ} (Q : Fin n → Finset ℕ) (hQP : ∀ i, Q i ⊆ P)
    (hQ : ∀ i, (∑ p ∈ Q i, (p : ℝ)⁻¹) ≠ 0)
    (S : Finset (Fin n → P)) (hS : ∀ x ∈ S, Function.Injective x)
    (T : Finset ℕ) (hT : ∀ x ∈ S, (∏ i, (x i : ℕ)) ∈ T)
    (row : ∀ x : Fin n → P, Fin (∏ i, (x i : ℕ)) → ℂ)
    (hrow : ∀ x ∈ S, ∀ u, ‖row x u‖ ≤ 1)
    (key : ∀ M : ℕ, A M → Fin M) (c : ∀ M, A M → ℂ) :
    ‖∑ x ∈ S, (productPrior (fun i => primeSubsetPrior P (Q i)) x : ℂ) *
        ∑ a, row x (key (∏ i, (x i : ℕ)) a) * c (∏ i, (x i : ℕ)) a‖ ^ 2 ≤
      ((n.factorial : ℝ) * ∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) *
        ∑ M ∈ T, ∑ u, ‖groupedCoefficient (key M) (c M) u‖ ^ 2 := by
  have he : (∑ x ∈ S, (productPrior (fun i => primeSubsetPrior P (Q i)) x : ℂ) *
      ∑ a, row x (key (∏ i, (x i : ℕ)) a) * c (∏ i, (x i : ℕ)) a) =
      ∑ x ∈ S, (productPrior (fun i => primeSubsetPrior P (Q i)) x : ℂ) *
        ∑ u, row x u * groupedCoefficient (key (∏ i, (x i : ℕ))) (c (∏ i, (x i : ℕ))) u := by
    apply Finset.sum_congr rfl
    intro x _
    rw [pivot_residue_grouping (key (∏ i, (x i : ℕ))) (row x) (c (∏ i, (x i : ℕ)))]
  rw [he]
  exact pivot_integer_transfer P hP Q hQP hQ S hS T hT row hrow
    (fun M => groupedCoefficient (key M) (c M))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/PivotSquareExpansion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate Classical

noncomputable def pivotResidueKey (M : ℕ) [NeZero M] (L : ℕ) (v : ℤ) : Fin M :=
  (ZMod.finEquiv M).symm ((v : ZMod M) * (L : ZMod M)⁻¹)

theorem pivotResidueKey_eq_iff (M : ℕ) [NeZero M] (L R : ℕ)
    (hL : L.Coprime M) (hR : R.Coprime M) (v w : ℤ) :
    pivotResidueKey M L v = pivotResidueKey M R w ↔ (M : ℤ) ∣ v * R - w * L := by
  unfold pivotResidueKey
  rw [(ZMod.finEquiv M).symm.injective.eq_iff, pivot_residue_eq_iff M L R hL hR]


theorem pivot_square_expansion {A : Type*} [Fintype A]
    (M : ℕ) [NeZero M] (L : A → ℕ) (v : A → ℤ)
    (hL : ∀ a, (L a).Coprime M) (c : A → ℂ) :
    (∑ u : Fin M, ‖groupedCoefficient (fun a => pivotResidueKey M (L a) (v a)) c u‖ ^ 2) =
      (∑ a, ∑ b, if (M : ℤ) ∣ v a * L b - v b * L a then c a * conj (c b) else 0).re := by
  have h := diagonal_real_eq_sum_sq (fun a => pivotResidueKey M (L a) (v a)) c (fun _ => 1)
  simp only [Complex.ofReal_one, one_mul] at h
  rw [← h]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [pivotResidueKey_eq_iff M (L a) (L b) (hL a) (hL b)]
  rfl

theorem pivot_zero_numerator_iff (L R : ℕ) (hLpos : 0 < L) (v w : ℤ)
    (hv : v ≠ 0) (hw : w ≠ 0)
    (hL : ∀ q, q.Prime → q ∣ L → v.natAbs < q)
    (hR : ∀ q, q.Prime → q ∣ R → w.natAbs < q) :
    v * R - w * L = 0 ↔ L = R ∧ v = w := by
  constructor
  · intro h
    exact diagonal_products_equal L R hLpos v w hv hw (sub_eq_zero.mp h) hL hR
  · rintro ⟨rfl, rfl⟩
    simp


theorem pivot_diagonal_expansion {A : Type*} [Fintype A]
    (L : A → ℕ) (v : A → ℤ) (c : A → ℂ)
    (hLpos : ∀ a, 0 < L a) (hv : ∀ a, v a ≠ 0)
    (hlarge : ∀ a q, q.Prime → q ∣ L a → (v a).natAbs < q) :
    (∑ a, ∑ b, if v a * L b - v b * L a = 0 then c a * conj (c b) else 0) =
      ∑ a, ∑ b, if (L a, v a) = (L b, v b) then c a * conj (c b) else 0 := by
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [pivot_zero_numerator_iff (L a) (L b) (hLpos a) (v a) (v b) (hv a) (hv b)
    (hlarge a) (hlarge b), Prod.mk.injEq]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/PivotSquareSplit.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate Classical


theorem finite_key_square_nonneg {A K : Type*} [Fintype A]
    (key : A → K) (c : A → ℂ) :
    0 ≤ (∑ a, ∑ b, if key a = key b then c a * conj (c b) else 0).re := by
  classical
  let T : Finset K := Finset.univ.image key
  let k : A → T := fun a => ⟨key a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩
  have h := diagonal_real_nonneg k c (fun _ => 1) (fun _ => by norm_num)
  simpa only [Complex.ofReal_one, one_mul, k, Subtype.mk.injEq, Complex.star_def] using h

noncomputable def pivotDiagonal {A : Type*} [Fintype A]
    (L : A → ℕ) (v : A → ℤ) (c : A → ℂ) : ℂ :=
  ∑ a, ∑ b, if v a * L b - v b * L a = 0 then c a * conj (c b) else 0

noncomputable def pivotOffDiagonal {A : Type*} [Fintype A]
    (M : ℕ) (L : A → ℕ) (v : A → ℤ) (c : A → ℂ) : ℂ :=
  ∑ a, ∑ b, if v a * L b - v b * L a ≠ 0 ∧ (M : ℤ) ∣ v a * L b - v b * L a
    then c a * conj (c b) else 0

theorem pivot_square_split {A : Type*} [Fintype A]
    (M : ℕ) [NeZero M] (L : A → ℕ) (v : A → ℤ)
    (hL : ∀ a, (L a).Coprime M) (c : A → ℂ) :
    (∑ u : Fin M, ‖groupedCoefficient (fun a => pivotResidueKey M (L a) (v a)) c u‖ ^ 2) =
      (pivotDiagonal L v c).re + (pivotOffDiagonal M L v c).re := by
  rw [pivot_square_expansion M L v hL c, ← Complex.add_re]
  congr 1
  unfold pivotDiagonal pivotOffDiagonal
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hzero : v a * L b - v b * L a = 0
  · simp only [hzero, ne_eq, not_true_eq_false, false_and, ite_false, add_zero,
      dvd_zero, ite_true]
  · by_cases hd : (M : ℤ) ∣ v a * L b - v b * L a <;> simp [hzero, hd]

theorem pivotDiagonal_nonneg {A : Type*} [Fintype A]
    (L : A → ℕ) (v : A → ℤ) (c : A → ℂ)
    (hLpos : ∀ a, 0 < L a) (hv : ∀ a, v a ≠ 0)
    (hlarge : ∀ a q, q.Prime → q ∣ L a → (v a).natAbs < q) :
    0 ≤ (pivotDiagonal L v c).re := by
  rw [pivotDiagonal, pivot_diagonal_expansion L v c hLpos hv hlarge]
  convert finite_key_square_nonneg (fun a => (L a, v a)) c using 1
  congr 2
  funext a
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : (L a, v a) = (L b, v b) <;> simp only [h, ite_true, ite_false]


theorem pivotOffDiagonal_eq_frequency_sum {A : Type*} [Fintype A]
    (M B H V : ℕ) (hM : 0 < M) (L : A → ℕ) (v : A → ℤ) (c : A → ℂ)
    (hv : ∀ a, (v a).natAbs ≤ B) (hL : ∀ a, L a ≤ H)
    (hscale : 2 * B * H ≤ V * M) :
    pivotOffDiagonal M L v c = ∑ s ∈ transferFrequencyRange V,
      ∑ a, ∑ b, if s ≠ 0 ∧ v a * L b - v b * L a = s * M
        then c a * conj (c b) else 0 := by
  unfold pivotOffDiagonal
  simp_rw [transferred_frequency_sum_bounded M _ _ B H V hM _ _
    (hv _) (hv _) (hL _) (hL _) hscale]
  calc
    _ = ∑ a, ∑ s ∈ transferFrequencyRange V, ∑ b,
        if s ≠ 0 ∧ v a * L b - v b * L a = s * M then c a * conj (c b) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_comm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/PivotArithmeticTransfer.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate Classical


noncomputable def positivePivotKey {A : ℕ → Type*}
    (hpos : ∀ M, A M → 0 < M) (L : ∀ M, A M → ℕ) (v : ∀ M, A M → ℤ)
    (M : ℕ) (a : A M) : Fin M := by
  letI : NeZero M := ⟨Nat.ne_of_gt (hpos M a)⟩
  exact pivotResidueKey M (L M a) (v M a)

theorem positivePivotKey_eq_iff {A : ℕ → Type*}
    (hpos : ∀ M, A M → 0 < M) (L : ∀ M, A M → ℕ) (v : ∀ M, A M → ℤ)
    (M : ℕ) (a b : A M) (hL : (L M a).Coprime M) (hR : (L M b).Coprime M) :
    positivePivotKey hpos L v M a = positivePivotKey hpos L v M b ↔
      (M : ℤ) ∣ v M a * L M b - v M b * L M a := by
  let : NeZero M := ⟨Nat.ne_of_gt (hpos M a)⟩
  exact pivotResidueKey_eq_iff M (L M a) (L M b) hL hR (v M a) (v M b)

theorem pivot_square_split_of_key {A : Type*} [Fintype A]
    (M : ℕ) (key : A → Fin M) (L : A → ℕ) (v : A → ℤ) (c : A → ℂ)
    (hkey : ∀ a b, key a = key b ↔ (M : ℤ) ∣ v a * L b - v b * L a) :
    (∑ u, ‖groupedCoefficient key c u‖ ^ 2) =
      (pivotDiagonal L v c).re + (pivotOffDiagonal M L v c).re := by
  have he : (∑ u, ‖groupedCoefficient key c u‖ ^ 2) =
      (∑ a, ∑ b, if (M : ℤ) ∣ v a * L b - v b * L a then c a * conj (c b) else 0).re := by
    have hh := diagonal_real_eq_sum_sq key c (fun _ => 1)
    simp only [Complex.ofReal_one, one_mul] at hh
    rw [← hh]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    simp only [hkey a b, Complex.star_def]
  rw [he, ← Complex.add_re]
  congr 1
  unfold pivotDiagonal pivotOffDiagonal
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hz : v a * L b - v b * L a = 0
  · simp only [hz, ne_eq, not_true_eq_false, false_and, ite_false, add_zero,
      dvd_zero, ite_true]
  · by_cases hd : (M : ℤ) ∣ v a * L b - v b * L a <;> simp [hz, hd]


theorem pivot_arithmetic_transfer_real {A : ℕ → Type*} [∀ M, Fintype (A M)]
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {n : ℕ} (Q : Fin n → Finset ℕ) (hQP : ∀ i, Q i ⊆ P)
    (hQ : ∀ i, (∑ p ∈ Q i, (p : ℝ)⁻¹) ≠ 0)
    (S : Finset (Fin n → P)) (hS : ∀ x ∈ S, Function.Injective x)
    (T : Finset ℕ) (hT : ∀ x ∈ S, (∏ i, (x i : ℕ)) ∈ T)
    (row : ∀ x : Fin n → P, Fin (∏ i, (x i : ℕ)) → ℂ)
    (hrow : ∀ x ∈ S, ∀ u, ‖row x u‖ ≤ 1)
    (hpos : ∀ M, A M → 0 < M) (L : ∀ M, A M → ℕ) (v : ∀ M, A M → ℤ)
    (hL : ∀ M, ∀ a : A M, (L M a).Coprime M) (c : ∀ M, A M → ℂ) :
    ‖∑ x ∈ S, (productPrior (fun i => primeSubsetPrior P (Q i)) x : ℂ) *
      ∑ a, row x (positivePivotKey hpos L v (∏ i, (x i : ℕ)) a) *
        c (∏ i, (x i : ℕ)) a‖ ^ 2 ≤
    ((n.factorial : ℝ) * ∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) *
      ((∑ M ∈ T, (pivotDiagonal (L M) (v M) (c M)).re) +
        (∑ M ∈ T, pivotOffDiagonal M (L M) (v M) (c M)).re) := by
  have ht := pivot_grouped_integer_transfer P hP Q hQP hQ S hS T hT row hrow
    (positivePivotKey hpos L v) c
  have he (M : ℕ) : (∑ u, ‖groupedCoefficient (positivePivotKey hpos L v M) (c M) u‖ ^ 2) =
      (pivotDiagonal (L M) (v M) (c M)).re + (pivotOffDiagonal M (L M) (v M) (c M)).re :=
    pivot_square_split_of_key M _ _ _ _
      (fun a b => positivePivotKey_eq_iff hpos L v M a b (hL M a) (hL M b))
  simp_rw [he] at ht
  rw [Finset.sum_add_distrib] at ht
  simpa only [Complex.re_sum] using ht


theorem pivot_arithmetic_transfer {A : ℕ → Type*} [∀ M, Fintype (A M)]
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {n : ℕ} (Q : Fin n → Finset ℕ) (hQP : ∀ i, Q i ⊆ P)
    (hQ : ∀ i, (∑ p ∈ Q i, (p : ℝ)⁻¹) ≠ 0)
    (S : Finset (Fin n → P)) (hS : ∀ x ∈ S, Function.Injective x)
    (T : Finset ℕ) (hT : ∀ x ∈ S, (∏ i, (x i : ℕ)) ∈ T)
    (row : ∀ x : Fin n → P, Fin (∏ i, (x i : ℕ)) → ℂ)
    (hrow : ∀ x ∈ S, ∀ u, ‖row x u‖ ≤ 1)
    (hpos : ∀ M, A M → 0 < M) (L : ∀ M, A M → ℕ) (v : ∀ M, A M → ℤ)
    (hL : ∀ M, ∀ a : A M, (L M a).Coprime M) (c : ∀ M, A M → ℂ) :
    ‖∑ x ∈ S, (productPrior (fun i => primeSubsetPrior P (Q i)) x : ℂ) *
      ∑ a, row x (positivePivotKey hpos L v (∏ i, (x i : ℕ)) a) *
        c (∏ i, (x i : ℕ)) a‖ ^ 2 ≤
    ((n.factorial : ℝ) * ∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) *
      ((∑ M ∈ T, (pivotDiagonal (L M) (v M) (c M)).re) +
        ‖∑ M ∈ T, pivotOffDiagonal M (L M) (v M) (c M)‖) := by
  have ht := pivot_arithmetic_transfer_real P hP Q hQP hQ S hS T hT row hrow hpos L v hL c
  apply ht.trans
  apply mul_le_mul_of_nonneg_left
  · apply add_le_add le_rfl
    simpa only [Complex.re_sum] using
      (Complex.re_le_norm (∑ M ∈ T, pivotOffDiagonal M (L M) (v M) (c M)))
  · exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ =>
      inv_nonneg.mpr (Finset.sum_nonneg fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p)))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/DyadicCharacterBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter

theorem dyadic_character_numeric_bound (N CP CQ M R B a b q K α β γ c L : ℝ)
    (hN : 0 ≤ N) (hCP : 0 ≤ CP) (hCQ : 0 ≤ CQ) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hb : Real.exp (c * Real.exp (α * L)) ≤ b)
    (ha : Real.exp (Real.exp (β * L)) ≤ a)
    (hq : 0 ≤ q) (hqupper : q ≤ Real.exp (Real.exp (γ * L)))
    (hcost₁ : 2 * N * CP * CQ * B ^ 2 ≤ K)
    (hcost₂ : 2 * N * CP * M * R * B ^ 2 ≤ K) :
    N * CP * (CQ * b⁻¹ * (2 * B ^ 2) + M * (R * (2 * a⁻¹ * B ^ 2)) * q ^ 2) ≤
      K * (Real.exp (-c * Real.exp (α * L)) +
        Real.exp (2 * Real.exp (γ * L) - Real.exp (β * L))) := by
  have hb' : b⁻¹ ≤ Real.exp (-c * Real.exp (α * L)) := by
    simpa only [← Real.exp_neg, neg_mul] using inv_anti₀ (Real.exp_pos _) hb
  have ha' : a⁻¹ * q ^ 2 ≤
      Real.exp (2 * Real.exp (γ * L) - Real.exp (β * L)) := by
    calc
      _ ≤ (Real.exp (Real.exp (β * L)))⁻¹ * (Real.exp (Real.exp (γ * L))) ^ 2 :=
        mul_le_mul (inv_anti₀ (Real.exp_pos _) ha)
          (pow_le_pow_left₀ hq hqupper 2) (sq_nonneg q) (by positivity)
      _ = _ := by rw [← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have h₁ := mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ 2 * N * CP * CQ * B ^ 2)
  have h₂ := mul_le_mul_of_nonneg_left ha' (by positivity : 0 ≤ 2 * N * CP * M * R * B ^ 2)
  calc
    _ = (2 * N * CP * CQ * B ^ 2) * b⁻¹ +
        (2 * N * CP * M * R * B ^ 2) * (a⁻¹ * q ^ 2) := by ring
    _ ≤ (2 * N * CP * CQ * B ^ 2) * Real.exp (-c * Real.exp (α * L)) +
        (2 * N * CP * M * R * B ^ 2) *
          Real.exp (2 * Real.exp (γ * L) - Real.exp (β * L)) := add_le_add h₁ h₂
    _ ≤ K * Real.exp (-c * Real.exp (α * L)) +
        K * Real.exp (2 * Real.exp (γ * L) - Real.exp (β * L)) :=
      (add_le_add) (mul_le_mul_of_nonneg_right hcost₁ (Real.exp_pos _).le)
        (mul_le_mul_of_nonneg_right hcost₂ (Real.exp_pos _).le)
    _ = _ := by ring


theorem dyadic_character_cost (N CP CQ M R B P : ℝ)
    (_hN : 0 ≤ N) (hCP : 0 ≤ CP) (hCQ : 0 ≤ CQ) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hB : 0 ≤ B) (hP : 0 ≤ P)
    (bN : N ≤ Real.exp P) (bCP : CP ≤ Real.exp P) (bCQ : CQ ≤ Real.exp P)
    (bM : M ≤ Real.exp P) (bR : R ≤ Real.exp P) (bB : B ≤ Real.exp P) :
    2 * N * CP * CQ * B ^ 2 ≤ Real.exp (Real.log 2 + 6 * P) ∧
      2 * N * CP * M * R * B ^ 2 ≤ Real.exp (Real.log 2 + 6 * P) := by
  have he : 1 ≤ Real.exp P := Real.one_le_exp hP
  have hpow : (Real.exp P) ^ 5 ≤ (Real.exp P) ^ 6 := pow_le_pow_right₀ he (by omega)
  have hexact : 2 * (Real.exp P) ^ 6 = Real.exp (Real.log 2 + 6 * P) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul]
    norm_num
  constructor
  · calc
      _ ≤ 2 * Real.exp P * Real.exp P * Real.exp P * (Real.exp P) ^ 2 := by gcongr
      _ = 2 * (Real.exp P) ^ 5 := by ring
      _ ≤ 2 * (Real.exp P) ^ 6 := by gcongr
      _ = _ := hexact
  · calc
      _ ≤ 2 * Real.exp P * Real.exp P * Real.exp P * Real.exp P * (Real.exp P) ^ 2 := by gcongr
      _ = _ := by rw [← hexact]; ring


theorem eventual_dyadic_character_decay (C z α β γ c : ℝ) (d : ℕ)
    (hC : 0 ≤ C) (hz : 0 ≤ z) (hα : 0 < α) (hαβ : α < β)
    (hγβ : γ < β) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (m N CP CQ M R B a b q : ℝ) (w : ℂ),
      0 ≤ m → m ≤ z * L → 0 ≤ N → 0 ≤ CP → 0 ≤ CQ → 0 ≤ M → 0 ≤ R →
      Real.exp (c * Real.exp (α * L)) ≤ b → Real.exp (Real.exp (β * L)) ≤ a →
      0 ≤ q → q ≤ Real.exp (Real.exp (γ * L)) →
      2 * N * CP * CQ * B ^ 2 ≤ Real.exp (C * (1 + m) ^ d) →
      2 * N * CP * M * R * B ^ 2 ≤ Real.exp (C * (1 + m) ^ d) →
      ‖w‖ ^ 2 ≤ N * CP *
        (CQ * b⁻¹ * (2 * B ^ 2) + M * (R * (2 * a⁻¹ * B ^ 2)) * q ^ 2) →
      ‖w‖ ≤ Real.exp (-(c / 4) * Real.exp (α * L)) := by
  filter_upwards [eventual_one_sided_amplitude_budget C z α β γ c d hC hz hα hαβ hγβ hc]
    with L hL m N CP CQ M R B a b q w hm hmL hN hCP hCQ hM hR hb ha hq hqupper h₁ h₂ hw
  apply hL m w hm hmL
  exact hw.trans (dyadic_character_numeric_bound N CP CQ M R B a b q _ α β γ c L
    hN hCP hCQ hM hR hb ha hq hqupper h₁ h₂)

end Ostmann

end OAI

end
