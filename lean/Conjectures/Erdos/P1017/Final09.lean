import Conjectures.Erdos.P1017.Final08
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Fintype.EquivFin
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- ResidualAllocationExpectation
section
noncomputable section
namespace Erdos1017.MultipartiteAllocation
open scoped BigOperators
variable {ℓ C : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
theorem typeMass_pair_mass (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (hparts : ∀ i (a b : A), ¬G.Adj (i, a) (i, b))
    (w : Finset (Fin ℓ × A) → ℝ)
    (hsupport : ∀ S, w S ≠ 0 → G.IsClique (S : Set (Fin ℓ × A)))
    (hbalance : ∀ v z, G.Adj v z → pairLoad w v z = 1) :
    (∑ K, (K.card.choose 2 : ℝ) * typeMass w K) = (TransversalClique.graphEdges G).card := by
  have hpoint (K : Finset (Fin ℓ)) := sum_profile_pairs K (typeMass w K)
  simp_rw [← hpoint]
  rw [Finset.sum_comm, graphEdges_card]
  apply Finset.sum_congr rfl
  intro e he
  exact typeMass_pair_balance G hparts w hsupport hbalance e.1 e.2 (Finset.mem_filter.mp he).2.ne
theorem sum_layer_pair_mass (mass : Finset (Fin ℓ) → ℝ) (hC : 0 < C) :
    (∑ s : Finset (Fin ℓ) × Fin C, (s.1.card.choose 2 : ℝ) * mass s.1 / C) =
      ∑ K, (K.card.choose 2 : ℝ) * mass K := by
  have hCp : (C : ℝ) ≠ 0 := by exact_mod_cast hC.ne'
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro K _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
theorem residualAllocatedEdges_expectation
    (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (hparts : ∀ i (a b : A), ¬G.Adj (i, a) (i, b))
    (w : Finset (Fin ℓ × A) → ℝ)
    (hsupport : ∀ S, w S ≠ 0 → G.IsClique (S : Set (Fin ℓ × A)))
    (hbalance : ∀ v z, G.Adj v z → pairLoad w v z = 1)
    (hC : 0 < C) (L : Finset (Finset (Fin ℓ) × Fin C)) :
    (∑ X, CategoricalSampling.weight (allocationProbability G (typeMass w) C) X *
      ((residualAllocatedEdges G X (fun i : L => some i.val)).card : ℝ)) =
      ∑ s : Finset (Fin ℓ) × Fin C,
        if s ∈ L then 0 else (s.1.card.choose 2 : ℝ) * typeMass w s.1 / C := by
  classical
  let q := allocationProbability G (typeMass w) C
  have htotal := CategoricalSampling.total q (typeMass_allocationProbability_total G hparts w hsupport hbalance C hC)
  have hinj : Function.Injective (fun i : L => (some i.val : AllocationLabel ℓ C)) := by
    intro i j h
    exact Subtype.ext (Option.some.inj h)
  have hdecomp (X : TransversalThinning.Coordinate ℓ A → AllocationLabel ℓ C) :=
    allocatedEdges_card_decomposition G X (fun i : L => some i.val) hinj
  have hmeans :
      (∑ X, CategoricalSampling.weight q X * ((residualAllocatedEdges G X (fun i : L => some i.val)).card : ℝ)) +
        (∑ i : L, (i.val.1.card.choose 2 : ℝ) * typeMass w i.val.1 / C) =
          (TransversalClique.graphEdges G).card := by
    have h := congrArg (fun f => ∑ X, CategoricalSampling.weight q X * f X) (funext hdecomp)
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_mul, htotal, one_mul] at h
    rw [Finset.sum_comm] at h
    simpa only [q, allocated_profile_expectation G hparts w hsupport hbalance C hC] using h
  have hsplit :
      (∑ s : Finset (Fin ℓ) × Fin C, if s ∈ L then 0 else (s.1.card.choose 2 : ℝ) * typeMass w s.1 / C) +
        (∑ i : L, (i.val.1.card.choose 2 : ℝ) * typeMass w i.val.1 / C) =
          (TransversalClique.graphEdges G).card := by
    rw [Finset.sum_coe_sort L (fun s => (s.1.card.choose 2 : ℝ) * typeMass w s.1 / C)]
    have hLsum : (∑ s ∈ L, (s.1.card.choose 2 : ℝ) * typeMass w s.1 / C) =
        ∑ s : Finset (Fin ℓ) × Fin C, if s ∈ L then (s.1.card.choose 2 : ℝ) * typeMass w s.1 / C else 0 := by
      simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hLsum, ← Finset.sum_add_distrib]
    have hpoint (s : Finset (Fin ℓ) × Fin C) :
        (if s ∈ L then 0 else (s.1.card.choose 2 : ℝ) * typeMass w s.1 / C) +
          (if s ∈ L then (s.1.card.choose 2 : ℝ) * typeMass w s.1 / C else 0) =
            (s.1.card.choose 2 : ℝ) * typeMass w s.1 / C := by split_ifs <;> simp
    simp only [hpoint]
    rw [sum_layer_pair_mass (typeMass w) hC, typeMass_pair_mass G hparts w hsupport hbalance]
  linarith only [hmeans, hsplit]
end Erdos1017.MultipartiteAllocation
end
end
-- ProfileMassBudget
section
noncomputable section
namespace Erdos1017.MultipartiteAllocation
open scoped BigOperators
variable {ℓ C b n : ℕ}
def largeLayers (n C : ℕ) (mass : Finset (Fin ℓ) → ℝ) (α₀ : ℝ) :
    Finset (Finset (Fin ℓ) × Fin C) :=
  Finset.univ.filter (fun s => 3 ≤ s.1.card ∧ α₀ ≤ allocationDensity n C (mass s.1))
def pairProfileMass (mass : Finset (Fin ℓ) → ℝ) : ℝ :=
  ∑ K, if K.card = 2 then mass K else 0
theorem sum_layers (f : Finset (Fin ℓ) → ℝ) (hC : 0 < C) :
    (∑ s : Finset (Fin ℓ) × Fin C, f s.1 / C) = ∑ K, f K := by
  have hCp : (C : ℝ) ≠ 0 := by exact_mod_cast hC.ne'
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro K _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
theorem largeLayers_mem (mass : Finset (Fin ℓ) → ℝ) (α₀ : ℝ)
    (s : Finset (Fin ℓ) × Fin C) :
    s ∈ largeLayers n C mass α₀ ↔ 3 ≤ s.1.card ∧ α₀ ≤ allocationDensity n C (mass s.1) := by
  simp only [largeLayers, Finset.mem_filter, Finset.mem_univ, true_and]
theorem largeLayers_card_bounds (mass : Finset (Fin ℓ) → ℝ)
    (hcard : ∀ K, mass K ≠ 0 → 2 ≤ K.card ∧ K.card ≤ b)
    (α₀ : ℝ) (hα₀ : 0 < α₀) (hn : 0 < n) (hC : 0 < C)
    (s : Finset (Fin ℓ) × Fin C) (hs : s ∈ largeLayers n C mass α₀) :
    3 ≤ s.1.card ∧ s.1.card ≤ b := by
  have hs := (largeLayers_mem mass α₀ s).mp hs
  have hden : 0 < (C : ℝ) * (n : ℝ) ^ 2 :=
    mul_pos (by exact_mod_cast hC) (sq_pos_of_pos (by exact_mod_cast hn))
  have hmass : 0 < mass s.1 := (div_pos_iff_of_pos_right hden).mp (hα₀.trans_le hs.2)
  exact ⟨hs.1, (hcard s.1 hmass.ne').2⟩
theorem pair_add_large_mass_le (mass : Finset (Fin ℓ) → ℝ) (hmass : ∀ K, 0 ≤ mass K)
    (α₀ : ℝ) (hC : 0 < C) :
    pairProfileMass mass +
      (∑ i : largeLayers n C mass α₀, mass i.val.1 / C) ≤ ∑ K, mass K := by
  classical
  have htwo : pairProfileMass mass = ∑ s : Finset (Fin ℓ) × Fin C,
      if s.1.card = 2 then mass s.1 / C else 0 := by
    have h := sum_layers (ℓ := ℓ) (C := C) (fun K => if K.card = 2 then mass K else 0) hC
    simpa only [ite_div, zero_div, pairProfileMass] using h.symm
  have hlarge : (∑ i : largeLayers n C mass α₀, mass i.val.1 / C) =
      ∑ s : Finset (Fin ℓ) × Fin C, if s ∈ largeLayers n C mass α₀ then mass s.1 / C else 0 := by
    rw [Finset.sum_coe_sort (largeLayers n C mass α₀) (fun s => mass s.1 / C)]
    simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [htwo, hlarge, ← Finset.sum_add_distrib, ← sum_layers mass hC]
  apply Finset.sum_le_sum
  intro s _
  have hnonneg : 0 ≤ mass s.1 / C := div_nonneg (hmass _) (Nat.cast_nonneg C)
  by_cases hs : s ∈ largeLayers n C mass α₀
  · have hnot : s.1.card ≠ 2 := by have := ((largeLayers_mem mass α₀ s).mp hs).1; omega
    simp only [hnot, ite_false, hs, ite_true, zero_add, le_refl]
  · simp only [hs, ite_false, add_zero]
    split_ifs
    · exact le_rfl
    · exact hnonneg
theorem unselected_layer_mass_le (mass : Finset (Fin ℓ) → ℝ)
    (hmass : ∀ K, 0 ≤ mass K)
    (hcard : ∀ K, mass K ≠ 0 → 2 ≤ K.card ∧ K.card ≤ b)
    (α₀ : ℝ) (hα₀ : 0 < α₀) (hn : 0 < n) (hC : 0 < C) :
    (∑ s : Finset (Fin ℓ) × Fin C,
      if s ∈ largeLayers n C mass α₀ then 0 else (s.1.card.choose 2 : ℝ) * mass s.1 / C) ≤
        pairProfileMass mass + (2 ^ ℓ * C : ℕ) * (b.choose 2 : ℝ) * α₀ * (n : ℝ) ^ 2 := by
  have hCp : (0 : ℝ) < C := by exact_mod_cast hC
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have hpoint (s : Finset (Fin ℓ) × Fin C) :
      (if s ∈ largeLayers n C mass α₀ then 0 else (s.1.card.choose 2 : ℝ) * mass s.1 / C) ≤
        (if s.1.card = 2 then mass s.1 / C else 0) + (b.choose 2 : ℝ) * α₀ * (n : ℝ) ^ 2 := by
    by_cases hs : s ∈ largeLayers n C mass α₀
    · rw [ite_eq_left hs]
      exact add_nonneg (by split_ifs; exact div_nonneg (hmass _) hCp.le; exact le_rfl) (by positivity)
    rw [ite_eq_right hs]
    by_cases hz : mass s.1 = 0
    · simp only [hz, mul_zero, zero_div, ite_self, zero_add]
      positivity
    have hbounds := hcard s.1 hz
    by_cases htwo : s.1.card = 2
    · simp only [htwo, Nat.choose_self, Nat.cast_one, one_mul, ite_true]
      exact le_add_of_nonneg_right (by positivity)
    have hthree : 3 ≤ s.1.card := by omega
    have hsmall : allocationDensity n C (mass s.1) < α₀ := by
      exact lt_of_not_ge (fun h => hs ((largeLayers_mem mass α₀ s).mpr ⟨hthree, h⟩))
    have hsmall' : mass s.1 / C ≤ α₀ * (n : ℝ) ^ 2 := by
      have h := (div_lt_iff₀ (mul_pos hCp (sq_pos_of_pos hnp))).mp hsmall
      apply (div_le_iff₀ hCp).mpr
      nlinarith only [h.le]
    have hr : (s.1.card.choose 2 : ℝ) ≤ b.choose 2 := by exact_mod_cast Nat.choose_le_choose 2 hbounds.2
    rw [ite_eq_right htwo]
    calc
      _ = (s.1.card.choose 2 : ℝ) * (mass s.1 / C) := by ring
      _ ≤ (b.choose 2 : ℝ) * (α₀ * (n : ℝ) ^ 2) :=
        mul_le_mul hr hsmall' (div_nonneg (hmass _) hCp.le) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ s : Finset (Fin ℓ) × Fin C,
        ((if s.1.card = 2 then mass s.1 / C else 0) + (b.choose 2 : ℝ) * α₀ * (n : ℝ) ^ 2) :=
      Finset.sum_le_sum (fun s _ => hpoint s)
    _ = _ := by
      rw [Finset.sum_add_distrib, Fintype.sum_prod_type]
      have hinner (K : Finset (Fin ℓ)) :
          (∑ _ : Fin C, if K.card = 2 then mass K / C else 0) = if K.card = 2 then mass K else 0 := by
        by_cases hK : K.card = 2 <;> simp only [hK, ite_true, ite_false, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero]
        field_simp
      simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, pairProfileMass, Nat.cast_mul]
      ring
end Erdos1017.MultipartiteAllocation
end
end
-- FractionalProfileBounds
section
noncomputable section
namespace Erdos1017.MultipartiteAllocation
open scoped BigOperators
variable {ℓ b : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
theorem typeMass_card_bounds (G : SimpleGraph (Fin ℓ × A))
    (hparts : ∀ i (a z : A), ¬G.Adj (i, a) (i, z))
    (w : Finset (Fin ℓ × A) → ℝ)
    (hsupport : ∀ S, w S ≠ 0 → 2 ≤ S.card ∧ S.card ≤ b ∧ G.IsClique (S : Set (Fin ℓ × A)))
    (K : Finset (Fin ℓ)) (hK : typeMass w K ≠ 0) : 2 ≤ K.card ∧ K.card ≤ b := by
  obtain ⟨S, hprofile, hw⟩ := typeMass_witness w K hK
  have hS := hsupport S hw
  have hcard := profile_card S (profile_injOn G hparts S hS.2.2)
  rw [hprofile] at hcard
  exact hcard ▸ ⟨hS.1, hS.2.1⟩
theorem typeMass_total_le_square (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (hparts : ∀ i (a z : A), ¬G.Adj (i, a) (i, z))
    (w : Finset (Fin ℓ × A) → ℝ) (hw : ∀ S, 0 ≤ w S)
    (hsupport : ∀ S, w S ≠ 0 → 2 ≤ S.card ∧ G.IsClique (S : Set (Fin ℓ × A)))
    (hbalance : ∀ v z, G.Adj v z → pairLoad w v z = 1) :
    (∑ K, typeMass w K) ≤ (ℓ * Fintype.card A : ℕ) ^ 2 := by
  have hmass := typeMass_nonneg w hw
  have hbound : (∑ K, typeMass w K) ≤ ∑ K, (K.card.choose 2 : ℝ) * typeMass w K := by
    apply Finset.sum_le_sum
    intro K _
    by_cases hz : typeMass w K = 0
    · simp only [hz, mul_zero, le_refl]
    obtain ⟨S, hprofile, hS⟩ := typeMass_witness w K hz
    have hcard : 2 ≤ K.card := by
      rw [← hprofile, profile_card S (profile_injOn G hparts S (hsupport S hS).2)]
      exact (hsupport S hS).1
    have hchoose : (1 : ℝ) ≤ K.card.choose 2 := by exact_mod_cast Nat.choose_pos hcard
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hchoose (hmass K)
  rw [typeMass_pair_mass G hparts w (fun S hS => (hsupport S hS).2) hbalance] at hbound
  have hcount : ((TransversalClique.graphEdges G).card : ℝ) ≤ (ℓ * Fintype.card A : ℕ) ^ 2 := by
    have h := Finset.card_le_univ (TransversalClique.graphEdges G)
    simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, pow_two] using
      (show ((TransversalClique.graphEdges G).card : ℝ) ≤ Fintype.card (TransversalThinning.Coordinate ℓ A) by exact_mod_cast h)
  exact hbound.trans hcount
end Erdos1017.MultipartiteAllocation
end
end
-- RoundingCostBudget
section
noncomputable section
namespace Erdos1017.MultipartiteAllocation
theorem normalized_residual_budget {B P Q τ ρ : ℝ}
    (hP : 0 ≤ P) (hPQ : P ≤ Q) (hQ : 0 < Q)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hρ : 0 < ρ) (hρτ : ρ ≤ τ / 16)
    (hB : B ≤ P + τ * Q / 16) :
    B / (P + τ * Q / 4) ≤ 1 - min ρ (1 / 2) := by
  have hden : 0 < P + τ * Q / 4 := by positivity
  have hθ : 0 ≤ min ρ (1 / 2) := le_min hρ.le (by norm_num)
  have hθτ : min ρ (1 / 2) ≤ τ / 16 := (min_le_left _ _).trans hρτ
  have hdenbound : P + τ * Q / 4 ≤ 5 * Q / 4 := by
    have hmul := mul_le_mul_of_nonneg_right hτ1 hQ.le
    nlinarith only [hPQ, hmul]
  have hprod := mul_le_mul hθτ hdenbound hden.le (by positivity : (0 : ℝ) ≤ τ / 16)
  apply (div_le_iff₀ hden).mpr
  nlinarith only [hB, hprod, mul_pos hτ hQ]
theorem matching_inflation_le {R τ : ℝ} (hR : 0 ≤ R) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    let ρ := τ / (16 * (R + 1))
    (1 + ρ * R) * (1 + ρ) ≤ 1 + τ / 8 := by
  dsimp only
  have hden : 0 < 16 * (R + 1) := by positivity
  have hρ : 0 ≤ τ / (16 * (R + 1)) := div_nonneg hτ.le hden.le
  have hρ1 : τ / (16 * (R + 1)) ≤ 1 := by
    apply (div_le_iff₀ hden).mpr
    linarith
  have hidentity : τ / (16 * (R + 1)) * (R + 1) = τ / 16 := by field_simp
  have hprod := mul_le_mul_of_nonneg_right hρ1 (mul_nonneg hρ hR)
  nlinarith only [hidentity, hprod, hρ]
end Erdos1017.MultipartiteAllocation
end
end
-- CleanedGraphRounding
section
noncomputable section
namespace Erdos1017.MultipartiteAllocation
open scoped BigOperators
open TransversalThinning TransversalClique
theorem exists_cleaned_rounding_tolerance (b : ℕ) (hb : 3 ≤ b) (δ τ : ℝ)
    (hδ : 0 < δ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (p C : ℕ), 0 < C → 1 ≤ (C : ℝ) * δ →
      ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ ℓ : ℕ, 0 < ℓ → ℓ ≤ p →
        ∀ (G : SimpleGraph (Fin ℓ × Fin n)) [DecidableRel G.Adj],
          (∀ i (a z : Fin n), ¬G.Adj (i, a) (i, z)) →
          ∀ (w : Finset (Fin ℓ × Fin n) → ℝ), (∀ S, 0 ≤ w S) →
          (∀ S, w S ≠ 0 → 2 ≤ S.card ∧ S.card ≤ b ∧ G.IsClique (S : Set (Fin ℓ × Fin n))) →
          (∀ v z, G.Adj v z → pairLoad w v z = 1) →
          ∀ ε : ℝ, 0 ≤ ε → ε < ε₀ →
          (∀ i j : Fin ℓ, i < j → (∀ a z : Fin n, ¬G.Adj (i, a) (j, z)) ∨
            (G.IsUniform ε (MultipartiteCounting.part i) (MultipartiteCounting.part j) ∧
              δ ≤ G.edgeDensity (MultipartiteCounting.part i) (MultipartiteCounting.part j))) →
          ∀ (N : ℕ) (f : (Fin ℓ × Fin n) ↪ Fin N),
            (cliquePartitionNumber (G.map f) : ℝ) ≤ (∑ S, w S) + τ * (ℓ * n : ℕ) ^ 2 := by
  classical
  let R : ℝ := b.choose 2
  have hR : 0 < R := by
    dsimp only [R]
    exact_mod_cast Nat.choose_pos (show 2 ≤ b by omega)
  let ρ := τ / (16 * (R + 1))
  have hρ : 0 < ρ := div_pos hτ (by dsimp only [R]; positivity)
  have hρτ : ρ ≤ τ / 16 := by
    dsimp only [ρ]
    exact div_le_div_of_nonneg_left hτ.le (by norm_num) (by linarith)
  obtain ⟨ε₀, hε₀, hprofile⟩ := exists_coupled_profile_matchings b hb δ ρ hδ hρ
  refine ⟨ε₀, hε₀, ?_⟩
  intro p C hC hscale
  let M := 2 ^ p * C
  have hM : 0 < M := Nat.mul_pos (pow_pos (by omega) _) hC
  let α₀ := τ / (16 * (M : ℝ) * R)
  have hα₀ : 0 < α₀ := by
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    dsimp only [α₀]
    positivity
  obtain ⟨n₀, hn₀, hsize⟩ := hprofile M α₀ hα₀
  refine ⟨n₀, hn₀, ?_⟩
  intro n hn ℓ hℓ hℓp G _ hparts w hw hsupport hbalance ε hε hsmall hclean N f
  have hnpos : 0 < n := hn₀.trans_le hn
  have hnp : (0 : ℝ) < n := by exact_mod_cast hnpos
  let mass := typeMass w
  let Q : ℝ := (ℓ * n : ℕ) ^ 2
  let P := pairProfileMass mass
  let L := largeLayers n C mass α₀
  have hmass : ∀ K, 0 ≤ mass K := typeMass_nonneg w hw
  have hcard : ∀ K, mass K ≠ 0 → 2 ≤ K.card ∧ K.card ≤ b :=
    typeMass_card_bounds G hparts w hsupport
  have hL : ∀ s ∈ L, 3 ≤ s.1.card ∧ s.1.card ≤ b :=
    largeLayers_card_bounds mass hcard α₀ hα₀ hnpos hC
  have hLM : L.card ≤ M := by
    have h := Finset.card_le_univ L
    have hpow : 2 ^ ℓ ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hℓp
    apply h.trans
    simpa only [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, M] using Nat.mul_le_mul_right C hpow
  have hfloor : ∀ s ∈ L, α₀ ≤ allocationDensity n C (mass s.1) :=
    fun s hs => ((largeLayers_mem mass α₀ s).mp hs).2
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  have hP : 0 ≤ P := by
    apply Finset.sum_nonneg
    intro K _
    split_ifs
    · exact hmass K
    · exact le_rfl
  have htotal : (∑ K, mass K) ≤ Q := by
    simpa only [Q, Fintype.card_fin] using typeMass_total_le_square G hparts w hw
      (fun S hS => ⟨(hsupport S hS).1, (hsupport S hS).2.2⟩) hbalance
  have hbig : 0 ≤ ∑ i : L, mass i.val.1 / C :=
    Finset.sum_nonneg (fun i _ => div_nonneg (hmass _) (Nat.cast_nonneg C))
  have hsplit : P + (∑ i : L, mass i.val.1 / C) ≤ ∑ K, mass K :=
    pair_add_large_mass_le mass hmass α₀ hC
  have hPQ : P ≤ Q := by linarith only [hsplit, htotal, hbig]
  have hden : 0 < P + τ * Q / 4 := by positivity
  let Z (X : Coordinate ℓ (Fin n) → AllocationLabel ℓ C) :=
    ((residualAllocatedEdges G X (fun i : L => some i.val)).card : ℝ) / (P + τ * Q / 4)
  have hZ : ∀ X, 0 ≤ Z X := fun X => div_nonneg (Nat.cast_nonneg _) hden.le
  have hmean : (∑ X, CategoricalSampling.weight (allocationProbability G mass C) X * Z X) ≤
      1 - min ρ (1 / 2) := by
    have hres := residualAllocatedEdges_expectation G hparts w
      (fun S hS => (hsupport S hS).2.2) hbalance hC L
    have hbudget := unselected_layer_mass_le mass hmass hcard α₀ hα₀ hnpos hC
    have hMbound : ((2 ^ ℓ * C : ℕ) : ℝ) ≤ M := by
      exact_mod_cast Nat.mul_le_mul_right C (Nat.pow_le_pow_right (by omega) hℓp)
    have hcoeff : (M : ℝ) * R * α₀ = τ / 16 := by dsimp only [α₀]; field_simp
    have hsizeQ : (n : ℝ) ^ 2 ≤ Q := by
      have hmul : n ≤ ℓ * n := by nlinarith only [hℓ]
      have hmul' : (n : ℝ) ≤ (ℓ * n : ℕ) := by exact_mod_cast hmul
      exact pow_le_pow_left₀ hnp.le hmul' 2
    have hsmallcost : (2 ^ ℓ * C : ℕ) * (b.choose 2 : ℝ) * α₀ * (n : ℝ) ^ 2 ≤ τ * Q / 16 := by
      have h1 := mul_le_mul_of_nonneg_right hMbound
        (show 0 ≤ R * α₀ * (n : ℝ) ^ 2 by positivity)
      have h2 := mul_le_mul_of_nonneg_left hsizeQ (div_nonneg hτ.le (by norm_num : (0 : ℝ) ≤ 16))
      dsimp only [R] at hcoeff h1
      nlinarith only [hcoeff, h1, h2]
    have hB : (∑ X, CategoricalSampling.weight (allocationProbability G mass C) X *
        ((residualAllocatedEdges G X (fun i : L => some i.val)).card : ℝ)) ≤ P + τ * Q / 16 := by
      rw [hres]
      exact hbudget.trans (add_le_add_right hsmallcost P)
    simp only [Z, ← mul_div_assoc, ← Finset.sum_div]
    exact normalized_residual_budget hP hPQ hQ hτ hτ1 hρ hρτ hB
  obtain ⟨X, hX, hZX, T, hsub, hdisjoint, hmatching, horder⟩ :=
    hsize n hn ℓ C hC hscale G hparts w hw (fun S hS => (hsupport S hS).2.2) hbalance
      ε hε hsmall hclean L hL hLM hfloor Z hZ hmean
  have hcost := cliquePartitionNumber_map_le_profile_cost G hparts f mass hmass L hL X ρ hρ.le T hsub hdisjoint hmatching horder
  have hrescost : ((residualAllocatedEdges G X (fun i : L => some i.val)).card : ℝ) < P + τ * Q / 4 :=
    (div_lt_one hden).mp hZX
  have hinflate : (1 + ρ * (b.choose 2 : ℝ)) * (1 + ρ) ≤ 1 + τ / 8 :=
    matching_inflation_le hR.le hτ hτ1
  have htotalcost := mul_le_mul_of_nonneg_right hinflate hbig
  have hbigQ : (∑ i : L, mass i.val.1 / C) ≤ Q := by linarith only [hsplit, hP, htotal]
  have herror := mul_le_mul_of_nonneg_left hbigQ (div_nonneg hτ.le (by norm_num : (0 : ℝ) ≤ 8))
  rw [← sum_typeMass_eq w]
  change (cliquePartitionNumber (G.map f) : ℝ) ≤ (∑ K, mass K) + τ * Q
  nlinarith only [hcost, hrescost, hsplit, htotalcost, herror, mul_pos hτ hQ]
end Erdos1017.MultipartiteAllocation
end
end
-- LabelledFractionalTruncation
section
noncomputable section
namespace Erdos1017.MultipartiteAllocation
open scoped BigOperators
variable {ℓ n N : ℕ}
theorem sum_subsetWeights_equiv {V : Type*} [Fintype V]
    (e : V ≃ Fin N) (w : Finset (Fin N) → ℝ) :
    (∑ S : Finset V, w (S.map e.toEmbedding)) = ∑ S, w S := by
  classical
  exact Fintype.sum_equiv (Equiv.finsetCongr e) _ _ (fun _ => rfl)
theorem pairLoad_subsetWeights_equiv (e : (Fin ℓ × Fin n) ≃ Fin N)
    (w : Finset (Fin N) → ℝ) (v z : Fin ℓ × Fin n) :
    pairLoad (fun S => w (S.map e.toEmbedding)) v z = FractionalGraph.pairLoad w (e v) (e z) := by
  classical
  unfold pairLoad FractionalGraph.pairLoad
  apply Fintype.sum_equiv (Equiv.finsetCongr e)
  intro S
  simp only [Equiv.finsetCongr_apply, Finset.mem_map, Equiv.toEmbedding_apply,
    e.injective.eq_iff, exists_eq_right]
theorem exists_uniform_bounded_labelled_partition (τ : ℝ) (hτ : 0 < τ) :
    ∃ b : ℕ, 3 ≤ b ∧ ∀ ℓ n N : ℕ,
      ∀ (G : SimpleGraph (Fin ℓ × Fin n)) (f : (Fin ℓ × Fin n) ↪ Fin N),
        ∃ w : Finset (Fin ℓ × Fin n) → ℝ,
          (∀ S, 0 ≤ w S) ∧
          (∀ S, w S ≠ 0 → 2 ≤ S.card ∧ S.card ≤ b ∧ G.IsClique (S : Set (Fin ℓ × Fin n))) ∧
          (∀ v z, G.Adj v z → pairLoad w v z = 1) ∧
          (∑ S, w S) ≤ FractionalGraph.value (G.map f) + τ * (ℓ * n : ℕ) ^ 2 := by
  classical
  obtain ⟨r, hr, htrunc⟩ := FractionalGraph.exists_uniform_bounded_clique_partition τ hτ
  refine ⟨max 3 r, le_max_left _ _, ?_⟩
  intro ℓ n N G f
  let e := Fintype.equivFin (Fin ℓ × Fin n)
  let H := G.map e.toEmbedding
  obtain ⟨w, hw, hsupport, hcost⟩ := htrunc (Fintype.card (Fin ℓ × Fin n)) H
  let v (S : Finset (Fin ℓ × Fin n)) := w (S.map e.toEmbedding)
  have hclique (S : Finset (Fin ℓ × Fin n)) (hS : v S ≠ 0) : G.IsClique (S : Set (Fin ℓ × Fin n)) := by
    intro a ha z hz haz
    apply SimpleGraph.map_adj_apply.mp
    exact (hw.2.1 _ hS).2 (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
      (Finset.mem_map.mpr ⟨z, hz, rfl⟩) (e.injective.ne haz)
  let f' := e.symm.toEmbedding.trans f
  have hmap : H.map f' = G.map f := by
    dsimp only [H]
    rw [SimpleGraph.map_map]
    congr 1
    funext a
    exact congrArg f (e.symm_apply_apply a)
  have hvalue : FractionalGraph.value H = FractionalGraph.value (G.map f) := by
    rw [← FractionalGraph.value_map H f', hmap]
  refine ⟨v, (fun S => hw.1 _), ?_, ?_, ?_⟩
  · intro S hS
    have hsize := (hw.2.1 _ hS).1
    have hcap := hsupport _ hS
    simp only [Finset.card_map] at hsize hcap
    exact ⟨hsize, hcap.trans (le_max_right _ _), hclique S hS⟩
  · intro a z haz
    change pairLoad (fun S => w (S.map e.toEmbedding)) a z = 1
    rw [pairLoad_subsetWeights_equiv]
    exact hw.2.2 _ _ (SimpleGraph.map_adj_apply.mpr haz)
  · rw [sum_subsetWeights_equiv, ← hvalue]
    simpa only [Fintype.card_prod, Fintype.card_fin] using hcost
end Erdos1017.MultipartiteAllocation
end
end
-- CleanedValueRounding
section
noncomputable section
namespace Erdos1017.MultipartiteAllocation
theorem exists_cleaned_value_rounding_tolerance (δ τ : ℝ)
    (hδ : 0 < δ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (p C : ℕ), 0 < C → 1 ≤ (C : ℝ) * δ →
      ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ ℓ : ℕ, 0 < ℓ → ℓ ≤ p →
        ∀ (G : SimpleGraph (Fin ℓ × Fin n)) [DecidableRel G.Adj],
          (∀ i (a z : Fin n), ¬G.Adj (i, a) (i, z)) →
          ∀ ε : ℝ, 0 ≤ ε → ε < ε₀ →
          (∀ i j : Fin ℓ, i < j → (∀ a z : Fin n, ¬G.Adj (i, a) (j, z)) ∨
            (G.IsUniform ε (MultipartiteCounting.part i) (MultipartiteCounting.part j) ∧
              δ ≤ G.edgeDensity (MultipartiteCounting.part i) (MultipartiteCounting.part j))) →
          ∀ (N : ℕ) (f : (Fin ℓ × Fin n) ↪ Fin N),
            (cliquePartitionNumber (G.map f) : ℝ) ≤ FractionalGraph.value (G.map f) + τ * (ℓ * n : ℕ) ^ 2 := by
  have hhalf : 0 < τ / 2 := by linarith
  obtain ⟨b, hb, hweights⟩ := exists_uniform_bounded_labelled_partition (τ / 2) hhalf
  obtain ⟨ε₀, hε₀, hround⟩ := exists_cleaned_rounding_tolerance b hb δ (τ / 2) hδ hhalf (by linarith)
  refine ⟨ε₀, hε₀, ?_⟩
  intro p C hC hscale
  obtain ⟨n₀, hn₀, hsize⟩ := hround p C hC hscale
  refine ⟨n₀, hn₀, ?_⟩
  intro n hn ℓ hℓ hℓp G _ hparts ε hε hsmall hclean N f
  obtain ⟨w, hw, hsupport, hbalance, hcost⟩ := hweights ℓ n N G f
  have h := hsize n hn ℓ hℓ hℓp G hparts w hw hsupport hbalance ε hε hsmall hclean N f
  linarith only [h, hcost]
end Erdos1017.MultipartiteAllocation
end
end
-- IntegerSubgraphRepair
section
noncomputable section
namespace Erdos1017
variable {n : ℕ}
theorem partition_isPacking_of_le (G H : SimpleGraph (Fin n)) (hHG : H ≤ G)
    (P : Finset (Finset (Fin n))) (hP : H.IsCliqueEdgePartition P) : IsCliqueEdgePacking G P := by
  constructor
  · intro S hS
    exact ⟨(hP.1 S hS).1, ((hP.1 S hS).2).mono hHG⟩
  · intro u v huv S hS hu hv T hT hu' hv'
    have hadj := (hP.1 S hS).2 hu hv huv
    obtain ⟨U, _, huniq⟩ := hP.2 u v hadj
    exact (huniq S ⟨hS, hu, hv⟩).trans (huniq T ⟨hT, hu', hv'⟩).symm
theorem cliquePartitionNumber_le_subgraph_add_edges (G H : SimpleGraph (Fin n)) (hHG : H ≤ G) :
    cliquePartitionNumber G ≤ cliquePartitionNumber H +
      (FractionalGraph.finiteEdges G \ FractionalGraph.finiteEdges H).card := by
  classical
  obtain ⟨P, hP, hcard⟩ := partition_card_le_cliquePartitionNumber H
  have hpacking := partition_isPacking_of_le G H hHG P hP
  have hres : (packingResidual G P).edgeFinset =
      FractionalGraph.finiteEdges G \ FractionalGraph.finiteEdges H := by
    ext e
    induction e using Sym2.ind with
    | h u v =>
      rw [Finset.mem_sdiff, FractionalGraph.mem_finiteEdges, FractionalGraph.mem_finiteEdges]
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, packingResidual_adj]
      constructor
      · rintro ⟨hG, hnot⟩
        refine ⟨hG, ?_⟩
        intro hH
        obtain ⟨S, hS, _⟩ := hP.2 u v hH
        exact hnot ⟨S, hS⟩
      · rintro ⟨hG, hnot⟩
        refine ⟨hG, ?_⟩
        rintro ⟨S, hS, hu, hv⟩
        exact hnot ((hP.1 S hS).2 hu hv hG.ne)
  have hcount : (packingResidual G P).edgeSet.ncard =
      (FractionalGraph.finiteEdges G \ FractionalGraph.finiteEdges H).card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, hres]
  have h := cliquePartitionNumber_le_packing_cost G P hpacking
  rw [hcount] at h
  exact h.trans (Nat.add_le_add_right hcard _)
theorem subgraph_removed_edges_card (G H : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G) :
    ((FractionalGraph.finiteEdges G \ FractionalGraph.finiteEdges H).card : ℝ) =
      (G.edgeFinset.card : ℝ) - H.edgeFinset.card := by
  have hsub : FractionalGraph.finiteEdges H ⊆ FractionalGraph.finiteEdges G :=
    by
      intro e he
      induction e using Sym2.ind with
      | h u v => exact (FractionalGraph.mem_finiteEdges G u v).mpr (hHG ((FractionalGraph.mem_finiteEdges H u v).mp he))
  rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  have hG : FractionalGraph.finiteEdges G = G.edgeFinset := by
    ext e
    simp only [FractionalGraph.finiteEdges, SimpleGraph.mem_edgeFinset]
  have hH : FractionalGraph.finiteEdges H = H.edgeFinset := by
    ext e
    simp only [FractionalGraph.finiteEdges, SimpleGraph.mem_edgeFinset]
  rw [hG, hH]
theorem cliquePartitionNumber_le_value_of_subgraph_rounding
    (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G) (E : ℝ)
    (hround : (cliquePartitionNumber H : ℝ) ≤ FractionalGraph.value H + E) :
    (cliquePartitionNumber G : ℝ) ≤ FractionalGraph.value G + E +
      4 * ((G.edgeFinset.card : ℝ) - H.edgeFinset.card) := by
  have hcost := FractionalGraph.value_le_edit_cost G H
  have hsub : FractionalGraph.finiteEdges H ⊆ FractionalGraph.finiteEdges G :=
    by
      intro e he
      induction e using Sym2.ind with
      | h u v => exact (FractionalGraph.mem_finiteEdges G u v).mpr (hHG ((FractionalGraph.mem_finiteEdges H u v).mp he))
  rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.card_empty, Nat.cast_zero, add_zero,
    subgraph_removed_edges_card G H hHG] at hcost
  have hrepair : (cliquePartitionNumber G : ℝ) ≤ cliquePartitionNumber H +
      ((FractionalGraph.finiteEdges G \ FractionalGraph.finiteEdges H).card : ℝ) := by
    exact_mod_cast cliquePartitionNumber_le_subgraph_add_edges G H hHG
  rw [subgraph_removed_edges_card G H hHG] at hrepair
  linarith only [hround, hcost, hrepair]
end Erdos1017
end
end
-- RegularityCleaning
section
noncomputable section
namespace Erdos1017.RegularityCleaning
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
theorem reduced_adj_iff (P : Finpartition (univ : Finset V)) (ε d : ℝ)
    {s t : Finset V} (hs : s ∈ P.parts) (ht : t ∈ P.parts)
    {x y : V} (hx : x ∈ s) (hy : y ∈ t) :
    (G.regularityReduced P ε d).Adj x y ↔
      G.Adj x y ∧ s ≠ t ∧ G.IsUniform ε s t ∧ d ≤ G.edgeDensity s t := by
  constructor
  · rintro ⟨hxy, a, ha, b, hb, hxa, hyb, hab, hreg, hden⟩
    have has := P.eq_of_mem_parts ha hs hxa hx
    have hbt := P.eq_of_mem_parts hb ht hyb hy
    subst a
    subst b
    exact ⟨hxy, hab, hreg, hden⟩
  · rintro ⟨hxy, hst, hreg, hden⟩
    exact ⟨hxy, s, hs, t, ht, hx, hy, hst, hreg, hden⟩
theorem reduced_interedges (P : Finpartition (univ : Finset V)) (ε d : ℝ)
    {s t : Finset V} (hs : s ∈ P.parts) (ht : t ∈ P.parts)
    (hst : s ≠ t) (hreg : G.IsUniform ε s t) (hden : d ≤ G.edgeDensity s t)
    {a b : Finset V} (ha : a ⊆ s) (hb : b ⊆ t) :
    (G.regularityReduced P ε d).interedges a b = G.interedges a b := by
  ext ⟨x, y⟩
  simp only [SimpleGraph.mem_interedges_iff]
  constructor
  · rintro ⟨hx, hy, hxy⟩
    exact ⟨hx, hy, SimpleGraph.regularityReduced_le hxy⟩
  · rintro ⟨hx, hy, hxy⟩
    exact ⟨hx, hy, (reduced_adj_iff G P ε d hs ht (ha hx) (hb hy)).mpr
      ⟨hxy, hst, hreg, hden⟩⟩
theorem reduced_pair (P : Finpartition (univ : Finset V)) (ε d : ℝ)
    {s t : Finset V} (hs : s ∈ P.parts) (ht : t ∈ P.parts) :
    (∀ x ∈ s, ∀ y ∈ t, ¬ (G.regularityReduced P ε d).Adj x y) ∨
      ((G.regularityReduced P ε d).IsUniform ε s t ∧
        d ≤ (G.regularityReduced P ε d).edgeDensity s t) := by
  by_cases hgood : s ≠ t ∧ G.IsUniform ε s t ∧ d ≤ G.edgeDensity s t
  · have heq : ∀ a ⊆ s, ∀ b ⊆ t,
        (G.regularityReduced P ε d).edgeDensity a b = G.edgeDensity a b := by
      intro a ha b hb
      simp only [SimpleGraph.edgeDensity_def,
        reduced_interedges G P ε d hs ht hgood.1 hgood.2.1 hgood.2.2 ha hb]
    refine Or.inr ⟨?_, ?_⟩
    · intro a ha b hb hca hcb
      rw [heq a ha b hb, heq s Subset.rfl t Subset.rfl]
      exact hgood.2.1 ha hb hca hcb
    · rw [heq s Subset.rfl t Subset.rfl]
      exact hgood.2.2
  · refine Or.inl ?_
    intro x hx y hy hxy
    exact hgood ((reduced_adj_iff G P ε d hs ht hx hy).mp hxy).2
theorem reduced_independent (P : Finpartition (univ : Finset V)) (ε d : ℝ)
    {s : Finset V} (hs : s ∈ P.parts) :
    ∀ x ∈ s, ∀ y ∈ s, ¬ (G.regularityReduced P ε d).Adj x y := by
  intro x hx y hy hxy
  exact ((reduced_adj_iff G P ε d hs hs hx hy).mp hxy).2.1 rfl
theorem exists_cleaning [Nonempty V] (ε : ℝ) (l : ℕ)
    (hε : 0 < ε) (hl : 4 / ε ≤ (l : ℝ)) (hn : l ≤ Fintype.card V) :
    ∃ P : Finpartition (univ : Finset V),
      P.IsEquipartition ∧ l ≤ P.parts.card ∧
      P.parts.card ≤ SzemerediRegularity.bound (ε / 8) l ∧
      P.IsUniform G (ε / 8) ∧
      G.regularityReduced P (ε / 8) (ε / 4) ≤ G ∧
      (G.edgeFinset.card : ℝ) -
        (G.regularityReduced P (ε / 8) (ε / 4)).edgeFinset.card <
          ε * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨P, hPeq, hlP, hPbound, hPuniform⟩ :=
    szemeredi_regularity G (show 0 < ε / 8 by positivity) hn
  refine ⟨P, hPeq, hlP, hPbound, hPuniform, SimpleGraph.regularityReduced_le, ?_⟩
  have hparts : 4 / ε ≤ (P.parts.card : ℝ) := hl.trans (by exact_mod_cast hlP)
  have h := SimpleGraph.regularityReduced_edges_card_aux hε hPeq hPuniform hparts
  push_cast at h
  linarith
end Erdos1017.RegularityCleaning
end
end
-- FixedDensityCleaning
section
noncomputable section
namespace Erdos1017.RegularityCleaning
open Finset Fintype
variable {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
theorem unreduced_edges_subset (P : Finpartition (univ : Finset V)) (η d : ℝ) :
    (univ ×ˢ univ).filter (fun (x, y) =>
      G.Adj x y ∧ ¬(G.regularityReduced P η d).Adj x y) ⊆
      (P.nonUniforms G η).biUnion (fun (U, W) => U ×ˢ W) ∪ P.parts.biUnion offDiag ∪
        (P.sparsePairs G d).biUnion fun (U, W) => G.interedges U W := by
  rintro ⟨x, y⟩
  simp only [mem_filter, SimpleGraph.regularityReduced_adj, not_and, not_exists,
    not_le, mem_biUnion, mem_union, mem_product, Prod.exists, mem_offDiag, and_imp,
    or_assoc, and_assoc, P.mk_mem_nonUniforms, Finpartition.mk_mem_sparsePairs,
    SimpleGraph.mem_interedges_iff]
  intro hx hy h h'
  replace h' := h' h
  obtain ⟨U, hU, hx⟩ := P.exists_mem hx
  obtain ⟨W, hW, hy⟩ := P.exists_mem hy
  obtain rfl | hUW := eq_or_ne U W
  · exact Or.inr (Or.inl ⟨U, hU, hx, hy, G.ne_of_adj h⟩)
  by_cases hreg : G.IsUniform η U W
  · exact Or.inr <| Or.inr ⟨U, W, hU, hW, hUW,
      h' _ hU _ hW hx hy hUW hreg, hx, hy, h⟩
  · exact Or.inl ⟨U, W, hU, hW, hUW, hreg, hx, hy⟩
theorem reduced_edge_loss [Nonempty V] (P : Finpartition (univ : Finset V))
    {η d τ : ℝ} (hη : 0 < η) (hd : 0 < d) (hτ : 0 < τ)
    (hP : P.IsEquipartition) (hPreg : P.IsUniform G η)
    (hparts : 4 / τ ≤ (P.parts.card : ℝ)) :
    (G.edgeFinset.card : ℝ) - (G.regularityReduced P η d).edgeFinset.card <
      (2 * η + 2 * d + τ / 4) * (Fintype.card V : ℝ) ^ 2 := by
  let A := (P.nonUniforms G η).biUnion fun (U, W) => U ×ˢ W
  let B := P.parts.biUnion offDiag
  let C := (P.sparsePairs G d).biUnion fun (U, W) => G.interedges U W
  have hcount :
      2 * ((G.edgeFinset.card : ℝ) - (G.regularityReduced P η d).edgeFinset.card) <
        (4 * η + τ / 2 + 4 * d) * (Fintype.card V : ℝ) ^ 2 := by
    calc
      _ = (((univ ×ˢ univ).filter fun (x, y) =>
          G.Adj x y ∧ ¬(G.regularityReduced P η d).Adj x y).card : ℝ) := by
        rw [univ_product_univ, mul_sub, filter_and_not, cast_card_sdiff]
        · norm_cast
          rw [SimpleGraph.two_mul_card_edgeFinset, SimpleGraph.two_mul_card_edgeFinset]
        · gcongr with xy _
          exact fun hxy => SimpleGraph.regularityReduced_le hxy
      _ ≤ (A ∪ B ∪ C).card := by
        gcongr
        exact unreduced_edges_subset G P η d
      _ ≤ (A ∪ B).card + C.card := by exact_mod_cast card_union_le (A ∪ B) C
      _ ≤ (A.card : ℝ) + B.card + C.card := by
        gcongr
        exact_mod_cast card_union_le A B
      _ < 4 * η * Fintype.card V ^ 2 + B.card + C.card := by
        gcongr
        exact hP.sum_nonUniforms_lt univ_nonempty hη hPreg
      _ ≤ 4 * η * Fintype.card V ^ 2 + τ / 2 * Fintype.card V ^ 2 +
          4 * d * Fintype.card V ^ 2 := by
        gcongr
        · exact hP.card_biUnion_offDiag_le hτ hparts
        · exact hP.card_interedges_sparsePairs_le (G := G) hd.le
      _ = _ := by ring
  nlinarith
theorem exists_fixed_density_cleaning [Nonempty V] (η d τ : ℝ) (l : ℕ)
    (hη : 0 < η) (hd : 0 < d) (hτ : 0 < τ)
    (hl : 4 / τ ≤ (l : ℝ)) (hn : l ≤ Fintype.card V) :
    ∃ P : Finpartition (univ : Finset V),
      P.IsEquipartition ∧ l ≤ P.parts.card ∧
      P.parts.card ≤ SzemerediRegularity.bound η l ∧ P.IsUniform G η ∧
      G.regularityReduced P η d ≤ G ∧
      (G.edgeFinset.card : ℝ) - (G.regularityReduced P η d).edgeFinset.card <
        (2 * η + 2 * d + τ / 4) * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨P, hPeq, hlP, hPbound, hPuniform⟩ := szemeredi_regularity G hη hn
  refine ⟨P, hPeq, hlP, hPbound, hPuniform, SimpleGraph.regularityReduced_le, ?_⟩
  exact reduced_edge_loss G P hη hd hτ hPeq hPuniform
    (hl.trans (by exact_mod_cast hlP))
theorem trimmed_reduced_pair (P : Finpartition (univ : Finset V)) {η d : ℝ}
    (hη : η ≤ 1 / 4) {s t s' t' : Finset V}
    (hs : s ∈ P.parts) (ht : t ∈ P.parts) (hs' : s' ⊆ s) (ht' : t' ⊆ t)
    (hscard : (s.card : ℝ) * Real.sqrt η ≤ s'.card)
    (htcard : (t.card : ℝ) * Real.sqrt η ≤ t'.card) :
    (∀ x ∈ s', ∀ y ∈ t', ¬(G.regularityReduced P η d).Adj x y) ∨
      ((G.regularityReduced P η d).IsUniform (Real.sqrt η) s' t' ∧
        d - η ≤ (G.regularityReduced P η d).edgeDensity s' t') := by
  obtain hempty | ⟨hreg, hden⟩ := reduced_pair G P η d hs ht
  · exact Or.inl (fun x hx y hy => hempty x (hs' hx) y (ht' hy))
  · obtain ⟨hreg', hclose⟩ := RegularPair.slice_sqrt
      (G.regularityReduced P η d) hreg hη hs' ht' hscard htcard
    exact Or.inr ⟨hreg', by have := (abs_sub_lt_iff.mp hclose).2; linarith⟩
end Erdos1017.RegularityCleaning
end
end
-- InducedEdgeLoss
section
noncomputable section
namespace Erdos1017.GraphEmbedding
open Finset
variable {A V : Type*} [Fintype A] [DecidableEq V] [Fintype V]
omit [DecidableEq V] [Fintype V] in
theorem map_comap_adj_iff (G : SimpleGraph V) (e : A ↪ V) (x y : V) :
    ((G.comap e).map e).Adj x y ↔ G.Adj x y ∧ x ∈ univ.map e ∧ y ∈ univ.map e := by
  classical
  constructor
  · rintro ⟨_, a, b, hab, rfl, rfl⟩
    exact ⟨hab, mem_map.mpr ⟨a, mem_univ _, rfl⟩, mem_map.mpr ⟨b, mem_univ _, rfl⟩⟩
  · rintro ⟨hxy, hx, hy⟩
    obtain ⟨a, _, rfl⟩ := mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := mem_map.mp hy
    exact ⟨hxy.ne, a, b, hxy, rfl, rfl⟩
theorem induced_edge_loss (G : SimpleGraph V) [DecidableRel G.Adj] (e : A ↪ V) :
    (G.edgeFinset.card : ℝ) - ((G.comap e).map e).edgeFinset.card ≤
      ((univ \ univ.map e).card : ℝ) * Fintype.card V := by
  classical
  let H := (G.comap e).map e
  let D := univ \ univ.map e
  have hsub : H ≤ G := SimpleGraph.map_comap_le e G
  have hmissing : (univ ×ˢ univ).filter (fun (x, y) => G.Adj x y ∧ ¬H.Adj x y) ⊆
      D ×ˢ univ ∪ univ ×ˢ D := by
    rintro ⟨x, y⟩ hxy
    obtain ⟨_, hxy, hnot⟩ := mem_filter.mp hxy
    by_cases hx : x ∈ univ.map e
    · have hy : y ∉ univ.map e := fun hy => hnot ((map_comap_adj_iff G e x y).mpr ⟨hxy, hx, hy⟩)
      exact mem_union.mpr (Or.inr (mem_product.mpr
        ⟨mem_univ _, mem_sdiff.mpr ⟨mem_univ _, hy⟩⟩))
    · exact mem_union.mpr (Or.inl (mem_product.mpr
        ⟨mem_sdiff.mpr ⟨mem_univ _, hx⟩, mem_univ _⟩))
  have hcount :
      2 * ((G.edgeFinset.card : ℝ) - H.edgeFinset.card) ≤
        2 * (D.card : ℝ) * Fintype.card V := by
    calc
      _ = (((univ ×ˢ univ).filter fun (x, y) => G.Adj x y ∧ ¬H.Adj x y).card : ℝ) := by
        rw [univ_product_univ, mul_sub, filter_and_not, cast_card_sdiff]
        · norm_cast
          rw [SimpleGraph.two_mul_card_edgeFinset, SimpleGraph.two_mul_card_edgeFinset]
        · gcongr with xy _
          exact fun hxy => hsub hxy
      _ ≤ (D ×ˢ univ ∪ univ ×ˢ D).card := by exact_mod_cast card_le_card hmissing
      _ ≤ ((D ×ˢ univ).card : ℝ) + (univ ×ˢ D).card := by
        exact_mod_cast card_union_le (D ×ˢ univ) (univ ×ˢ D)
      _ = _ := by simp only [card_product, card_univ, Nat.cast_mul]; ring
  change (G.edgeFinset.card : ℝ) - H.edgeFinset.card ≤ (D.card : ℝ) * Fintype.card V
  linarith
end Erdos1017.GraphEmbedding
end
end
-- EquitableEqualization
section
noncomputable section
namespace Erdos1017.RegularityCleaning
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V]
theorem exists_equal_parts_embedding (P : Finpartition (univ : Finset V))
    (hP : P.IsEquipartition) :
    ∃ e : (Fin P.parts.card × Fin (Fintype.card V / P.parts.card)) ↪ V,
      ∀ i j, e (i, j) ∈ (P.parts.equivFin.symm i).val := by
  let a := P.parts.equivFin.symm
  have hcard (i : Fin P.parts.card) :
      Fintype.card (Fin (Fintype.card V / P.parts.card)) ≤
        Fintype.card (a i).val := by
    simpa only [Fintype.card_fin, Fintype.card_coe, card_univ] using
      hP.average_le_card_part (a i).property
  let b (i : Fin P.parts.card) : Fin (Fintype.card V / P.parts.card) ↪ (a i).val :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (hcard i))
  refine ⟨⟨fun v => (b v.1 v.2).val, ?_⟩, ?_⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩ h
    change (b i x).val = (b j y).val at h
    have hij : i = j := by
      apply a.injective
      apply Subtype.ext
      exact P.eq_of_mem_parts (a i).property (a j).property
        (b i x).property (h.symm ▸ (b j y).property)
    subst j
    exact Prod.ext rfl ((b i).injective (Subtype.ext h))
  · intro i j
    exact (b i j).property
theorem equal_parts_remainder [Nonempty V] (P : Finpartition (univ : Finset V)) :
    0 < P.parts.card ∧ 0 < Fintype.card V / P.parts.card ∧
      Fintype.card V - P.parts.card * (Fintype.card V / P.parts.card) < P.parts.card := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨s, hs, _⟩ := P.exists_mem (mem_univ v)
  have hq : 0 < P.parts.card := Finset.card_pos.mpr ⟨s, hs⟩
  have hqn : P.parts.card ≤ Fintype.card V := by
    simpa only [card_univ] using P.card_parts_le_card
  have hN : 0 < Fintype.card V / P.parts.card := Nat.div_pos hqn hq
  have hmod := Nat.mod_lt (Fintype.card V) hq
  have hdiv := Nat.mod_add_div (Fintype.card V) P.parts.card
  exact ⟨hq, hN, by omega⟩
theorem equal_parts_half [Nonempty V] (P : Finpartition (univ : Finset V))
    (hP : P.IsEquipartition) {s : Finset V} (hs : s ∈ P.parts) :
    (s.card : ℝ) / 2 ≤ ((Fintype.card V / P.parts.card : ℕ) : ℝ) := by
  have hN := (equal_parts_remainder P).2.1
  have hcard := hP.card_part_le_average_add_one hs
  simp only [card_univ] at hcard
  have htwice : s.card ≤ 2 * (Fintype.card V / P.parts.card) := by omega
  have hcast : (s.card : ℝ) ≤ 2 * ((Fintype.card V / P.parts.card : ℕ) : ℝ) := by
    exact_mod_cast htwice
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
theorem mapped_equal_part_subset (P : Finpartition (univ : Finset V))
    (e : (Fin P.parts.card × Fin (Fintype.card V / P.parts.card)) ↪ V)
    (he : ∀ i j, e (i, j) ∈ (P.parts.equivFin.symm i).val) (i : Fin P.parts.card) :
    (MultipartiteCounting.part i).map e ⊆ (P.parts.equivFin.symm i).val := by
  intro x hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
  exact he i j
theorem omitted_vertices_card [Nonempty V] (P : Finpartition (univ : Finset V))
    (e : (Fin P.parts.card × Fin (Fintype.card V / P.parts.card)) ↪ V) :
    (univ \ univ.map e).card < P.parts.card := by
  simpa only [card_sdiff_of_subset (subset_univ _), card_univ, card_map,
    Fintype.card_prod, Fintype.card_fin] using (equal_parts_remainder P).2.2
theorem equalized_independent (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (univ : Finset V))
    (e : (Fin P.parts.card × Fin (Fintype.card V / P.parts.card)) ↪ V)
    (he : ∀ i j, e (i, j) ∈ (P.parts.equivFin.symm i).val)
    (η d : ℝ) (i : Fin P.parts.card) (a b : Fin (Fintype.card V / P.parts.card)) :
    ¬((G.regularityReduced P η d).comap e).Adj (i, a) (i, b) :=
  reduced_independent G P η d (P.parts.equivFin.symm i).property
    (e (i, a)) (he i a) (e (i, b)) (he i b)
theorem equalized_map_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (univ : Finset V))
    (e : (Fin P.parts.card × Fin (Fintype.card V / P.parts.card)) ↪ V) (η d : ℝ) :
    ((G.regularityReduced P η d).comap e).map e ≤ G :=
  (SimpleGraph.map_comap_le e _).trans SimpleGraph.regularityReduced_le
theorem equalized_pair [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (univ : Finset V)) (hP : P.IsEquipartition)
    (e : (Fin P.parts.card × Fin (Fintype.card V / P.parts.card)) ↪ V)
    (he : ∀ i j, e (i, j) ∈ (P.parts.equivFin.symm i).val)
    {η d : ℝ} (hη : η ≤ 1 / 4) (i j : Fin P.parts.card) :
    (∀ x ∈ MultipartiteCounting.part i, ∀ y ∈ MultipartiteCounting.part j,
      ¬((G.regularityReduced P η d).comap e).Adj x y) ∨
      (((G.regularityReduced P η d).comap e).IsUniform (Real.sqrt η)
          (MultipartiteCounting.part i) (MultipartiteCounting.part j) ∧
        d - η ≤ ((G.regularityReduced P η d).comap e).edgeDensity
          (MultipartiteCounting.part i) (MultipartiteCounting.part j)) := by
  have hroot : Real.sqrt η ≤ 1 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have hsize (k : Fin P.parts.card) :
      (((P.parts.equivFin.symm k).val.card : ℝ) * Real.sqrt η) ≤
        ((MultipartiteCounting.part k).map e).card := by
    calc
      _ ≤ (P.parts.equivFin.symm k).val.card * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hroot (Nat.cast_nonneg _)
      _ = ((P.parts.equivFin.symm k).val.card : ℝ) / 2 := by ring
      _ ≤ ((Fintype.card V / P.parts.card : ℕ) : ℝ) :=
        equal_parts_half P hP (P.parts.equivFin.symm k).property
      _ = _ := by simp only [Finset.card_map, MultipartiteCounting.part, Finset.card_univ,
          Fintype.card_fin]
  obtain hempty | ⟨hreg, hden⟩ := trimmed_reduced_pair G P hη
    (P.parts.equivFin.symm i).property (P.parts.equivFin.symm j).property
    (mapped_equal_part_subset P e he i) (mapped_equal_part_subset P e he j)
    (hsize i) (hsize j)
  · refine Or.inl ?_
    intro x hx y hy hxy
    exact hempty (e x) (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
      (e y) (Finset.mem_map.mpr ⟨y, hy, rfl⟩) hxy
  · refine Or.inr ⟨GraphEmbedding.isUniform_comap _ e _ _ _ hreg, ?_⟩
    rw [GraphEmbedding.edgeDensity_comap]
    exact hden
theorem equalized_edge_loss [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (univ : Finset V)) (hP : P.IsEquipartition)
    (e : (Fin P.parts.card × Fin (Fintype.card V / P.parts.card)) ↪ V)
    {η d τ : ℝ} (hη : 0 < η) (hd : 0 < d) (hτ : 0 < τ)
    (hPreg : P.IsUniform G η) (hparts : 4 / τ ≤ (P.parts.card : ℝ)) :
    (G.edgeFinset.card : ℝ) - (((G.regularityReduced P η d).comap e).map e).edgeFinset.card <
      (2 * η + 2 * d + τ / 4) * (Fintype.card V : ℝ) ^ 2 +
        P.parts.card * (Fintype.card V : ℝ) := by
  have hclean := reduced_edge_loss G P hη hd hτ hP hPreg hparts
  have htrim := GraphEmbedding.induced_edge_loss (G.regularityReduced P η d) e
  have hD : ((univ \ univ.map e).card : ℝ) < P.parts.card := by
    exact_mod_cast omitted_vertices_card P e
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  have hsmall := mul_lt_mul_of_pos_right hD hn
  linarith
end Erdos1017.RegularityCleaning
end
end
-- SameGraphIntegerTransfer
section
noncomputable section
namespace Erdos1017
open RegularityCleaning MultipartiteAllocation
theorem exists_same_graph_integer_upper_transfer (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ G : SimpleGraph (Fin n),
      (cliquePartitionNumber G : ℝ) ≤ FractionalGraph.value G + ε * (n : ℝ) ^ 2 := by
  classical
  let σ := min ε 1
  have hσ : 0 < σ := lt_min hε (by norm_num)
  have hσε : σ ≤ ε := min_le_left _ _
  have hσ1 : σ ≤ 1 := min_le_right _ _
  let d := σ / 128
  let δ := d / 2
  have hd : 0 < d := div_pos hσ (by norm_num)
  have hδ : 0 < δ := div_pos hd (by norm_num)
  obtain ⟨ε₀, hε₀, hround⟩ := exists_cleaned_value_rounding_tolerance δ (σ / 4) hδ
    (div_pos hσ (by norm_num)) (by linarith)
  let η := min ((ε₀ / 2) ^ 2) (min (d / 2) (1 / 4))
  have hη : 0 < η := lt_min (sq_pos_of_pos (div_pos hε₀ (by norm_num)))
    (lt_min (div_pos hd (by norm_num)) (by norm_num))
  have hηroot : η ≤ (ε₀ / 2) ^ 2 := min_le_left _ _
  have hηd : η ≤ d / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηquarter : η ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hsqrt : Real.sqrt η < ε₀ := by
    have h := (Real.sqrt_le_iff).mpr ⟨by linarith, hηroot⟩
    linarith
  let ξ := σ / 16
  have hξ : 0 < ξ := div_pos hσ (by norm_num)
  obtain ⟨l, hl⟩ := exists_nat_gt (4 / ξ)
  have hlpos : 0 < l := by
    exact_mod_cast (lt_trans (div_pos (by norm_num) hξ) hl)
  let p := SzemerediRegularity.bound η l
  obtain ⟨C, hC'⟩ := exists_nat_gt (1 / δ)
  have hC : 0 < C := by exact_mod_cast ((one_div_pos.mpr hδ).trans hC')
  have hscale : 1 ≤ (C : ℝ) * δ := by
    have h := (div_lt_iff₀ hδ).mp hC'
    linarith
  obtain ⟨N₀, hN₀, hroundsize⟩ := hround p C hC hscale
  obtain ⟨m, hm⟩ := exists_nat_gt (64 * (p : ℝ) / σ)
  let n₀ := max 1 (l + p * N₀ + m)
  refine ⟨n₀, by dsimp only [n₀]; omega, ?_⟩
  intro n hn G
  have hnpos : 0 < n := by dsimp only [n₀] at hn; omega
  let : NeZero n := ⟨by omega⟩
  have hnp : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hln : l ≤ n := by dsimp only [n₀] at hn; omega
  have hpn : p * N₀ ≤ n := by dsimp only [n₀] at hn; omega
  have hmn : m ≤ n := by dsimp only [n₀] at hn; omega
  obtain ⟨P, hPeq, hlP, hPbound, hPuniform, _, _⟩ :=
    exists_fixed_density_cleaning G η d ξ l hη hd hξ hl.le (by simpa only [Fintype.card_fin] using hln)
  let q := P.parts.card
  let N := Fintype.card (Fin n) / q
  obtain ⟨e, he⟩ := exists_equal_parts_embedding P hPeq
  have hq : 0 < q := (equal_parts_remainder P).1
  have hqp : q ≤ p := hPbound
  have hN : N₀ ≤ N := by
    dsimp only [N]
    rw [Fintype.card_fin]
    apply (Nat.le_div_iff_mul_le hq).mpr
    simpa only [Nat.mul_comm N₀ q] using (Nat.mul_le_mul_right N₀ hqp).trans hpn
  let H := (G.regularityReduced P η d).comap e
  have hHparts (i : Fin q) (a z : Fin N) : ¬H.Adj (i, a) (i, z) :=
    equalized_independent G P e he η d i a z
  have hHclean (i j : Fin q) (_hij : i < j) :
      (∀ a z : Fin N, ¬H.Adj (i, a) (j, z)) ∨
        (H.IsUniform (Real.sqrt η) (MultipartiteCounting.part i) (MultipartiteCounting.part j) ∧
          δ ≤ H.edgeDensity (MultipartiteCounting.part i) (MultipartiteCounting.part j)) := by
    rcases equalized_pair G P hPeq e he hηquarter i j with hempty | ⟨hreg, hden⟩
    · refine Or.inl ?_
      intro a z
      exact hempty (i, a) ((TransversalThinning.mem_part_iff i _).mpr rfl)
        (j, z) ((TransversalThinning.mem_part_iff j _).mpr rfl)
    · have hdensity : δ ≤ d - η := by dsimp only [δ]; linarith only [hηd]
      exact Or.inr ⟨hreg, hdensity.trans hden⟩
  have hHround := hroundsize N hN q hq hqp H hHparts (Real.sqrt η) (Real.sqrt_nonneg _) hsqrt hHclean n e
  have hle : H.map e ≤ G := equalized_map_le G P e η d
  have hlower : 4 / ξ ≤ (P.parts.card : ℝ) := hl.le.trans (by exact_mod_cast hlP)
  have hloss := equalized_edge_loss G P hPeq e hη hd hξ hPuniform hlower
  simp only [Fintype.card_fin] at hloss
  have hqn : (q : ℝ) * n < σ * (n : ℝ) ^ 2 / 64 := by
    have hlarge : 64 * (p : ℝ) / σ < n := hm.trans_le (by exact_mod_cast hmn)
    have hmul := (div_lt_iff₀ hσ).mp hlarge
    have hqcast : (q : ℝ) ≤ p := by exact_mod_cast hqp
    have hqmul := mul_le_mul_of_nonneg_right hqcast hnp.le
    have hmul' := mul_lt_mul_of_pos_right hmul hnp
    nlinarith only [hqmul, hmul']
  have hloss' : (G.edgeFinset.card : ℝ) - (H.map e).edgeFinset.card < σ * (n : ℝ) ^ 2 / 16 := by
    have hηbound : 2 * η + 2 * d + ξ / 4 ≤ 3 * σ / 64 := by
      dsimp only [d, ξ] at hηd ⊢
      linarith only [hηd, hσ.le]
    have hcoef := mul_le_mul_of_nonneg_right hηbound (sq_nonneg (n : ℝ))
    dsimp only [q, H] at hqn ⊢
    nlinarith only [hloss, hqn, hcoef]
  have hproduct : q * N ≤ n := by simpa only [N, Fintype.card_fin] using Nat.mul_div_le (Fintype.card (Fin n)) q
  have hproduct' : (q * N : ℕ) ^ 2 ≤ (n : ℝ) ^ 2 := by
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hproduct) 2
  have hroundbound : (σ / 4) * (q * N : ℕ) ^ 2 ≤ σ / 4 * (n : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hproduct' (by positivity)
  have hfinal := cliquePartitionNumber_le_value_of_subgraph_rounding G (H.map e) hle _ hHround
  have hεbound := mul_le_mul_of_nonneg_right hσε (sq_nonneg (n : ℝ))
  nlinarith only [hfinal, hloss', hroundbound, hεbound, mul_pos hσ (sq_pos_of_pos hnp)]
end Erdos1017
end
end
-- IntegerBenchmarkLower
section
noncomputable section
namespace Erdos1017
open scoped Topology
open Filter
open FractionalGraph
theorem fractional_extremal_le_f (n k : ℕ) (hk : k ≤ n.choose 2) :
    extremal n k ≤ (f n k : ℝ) := by
  obtain ⟨G, hG, hvG⟩ := extremal_attained n k hk
  have hcp : cliquePartitionNumber G ≤ f n k :=
    (f_le_iff_cliquePartitionNumber n k (f n k)).mp le_rfl G hG
  rw [← hvG]
  exact (value_le_cliquePartitionNumber G).trans (by exact_mod_cast hcp)
theorem normalized_edge_count_mem_density_interval (n k : ℕ) (hk : k ≤ n.choose 2) :
    (k : ℝ) / (n : ℝ) ^ 2 ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) (sq_nonneg _), ?_⟩
  by_cases hn : n = 0
  · simp [hn]
  · have hden : 0 < (n : ℝ) ^ 2 := pow_pos (by exact_mod_cast (Nat.pos_of_ne_zero hn)) _
    have hcard : (k : ℝ) ≤ (n.choose 2 : ℝ) := by exact_mod_cast hk
    have hbound : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
      simpa using (Nat.choose_le_pow_div 2 n : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / (2 : ℕ).factorial)
    rw [div_le_iff₀ hden]
    linarith
theorem benchmark_uniform_integer_lower (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, k ≤ n.choose 2 →
      benchmark ((k : ℝ) / (n : ℝ) ^ 2) - ε < (f n k : ℝ) / (n : ℝ) ^ 2 := by
  obtain ⟨N, hN⟩ := extremal_uniform_convergence ε hε
  refine ⟨N, ?_⟩
  intro n hn k hk
  have herr := (abs_lt.mp (hN n hn k hk)).1
  have hbench := WeightedGraph.benchmark_le_densityLimit _
    (normalized_edge_count_mem_density_interval n k hk)
  have hfrac := div_le_div_of_nonneg_right (fractional_extremal_le_f n k hk) (sq_nonneg (n : ℝ))
  linarith
end Erdos1017
end
end
-- Target
section
namespace Erdos1017
def UniformAsymptotic : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, k ≤ n.choose 2 →
    |(f n k : ℝ) / (n : ℝ) ^ 2 - benchmark ((k : ℝ) / (n : ℝ) ^ 2)| < ε
end Erdos1017
end
-- IntegerBenchmarkTransfer
section
noncomputable section
namespace Erdos1017
open FractionalGraph
theorem exists_integer_extremal_upper_transfer (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ k : ℕ,
      (f n k : ℝ) ≤ extremal n k + ε * (n : ℝ) ^ 2 := by
  obtain ⟨n₀, hn₀, htransfer⟩ := exists_same_graph_integer_upper_transfer ε hε
  refine ⟨n₀, hn₀, ?_⟩
  intro n hn k
  let B := extremal n k + ε * (n : ℝ) ^ 2
  have hB : 0 ≤ B := add_nonneg (extremal_nonneg n k) (mul_nonneg hε.le (sq_nonneg _))
  have hfloor : f n k ≤ ⌊B⌋₊ := by
    apply (f_le_iff_cliquePartitionNumber n k ⌊B⌋₊).mpr
    intro G hG
    apply Nat.le_floor
    have hvalue : value G ≤ extremal n k := by simpa only [hG] using value_le_extremal G
    dsimp only [B]
    linarith only [htransfer n hn G, hvalue]
  exact (show (f n k : ℝ) ≤ (⌊B⌋₊ : ℝ) by exact_mod_cast hfloor).trans (Nat.floor_le hB)
theorem finalUniformAsymptotic
    (hupper : ∀ d : ℝ, d ∈ Set.Icc (0 : ℝ) (1 / 2) → densityLimit d ≤ benchmark d) :
    UniformAsymptotic := by
  intro ε hε
  have hthird : 0 < ε / 3 := div_pos hε (by norm_num)
  obtain ⟨N₁, hN₁, htransfer⟩ := exists_integer_extremal_upper_transfer (ε / 3) hthird
  obtain ⟨N₂, hfrac⟩ := extremal_uniform_convergence (ε / 3) hthird
  obtain ⟨N₃, hlower⟩ := benchmark_uniform_integer_lower ε hε
  refine ⟨max N₁ (max N₂ N₃), ?_⟩
  intro n hn k hk
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn₃ : N₃ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hnpos : 0 < n := hN₁.trans_le hn₁
  have hden : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos (by exact_mod_cast hnpos)
  have hnorm := div_le_div_of_nonneg_right (htransfer n hn₁ k) hden.le
  simp only [add_div, mul_div_cancel_right₀ _ hden.ne'] at hnorm
  have hlimit := (abs_lt.mp (hfrac n hn₂ k hk)).2
  have hsharp := hupper _ (normalized_edge_count_mem_density_interval n k hk)
  have hlow := hlower n hn₃ k hk
  apply abs_lt.mpr
  constructor <;> linarith only [hnorm, hlimit, hsharp, hlow, hε]
end Erdos1017
end
end
-- FullBenchmarkUpper
section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Erdos1017
theorem densityLimit_le_benchmark_of_cover
    (hcover : MiddleE2LargeUniversal.FixedPoint.cover 80
      MiddleE2LargeUniversal.FixedPoint.IBox.root = true)
    (d : ℝ) (hd : d ∈ Icc (0 : ℝ) (1 / 2)) :
    FractionalGraph.densityLimit d ≤ benchmark d := by
  have : Fact ((2 : ENNReal) ≠ ∞) := ⟨by norm_num⟩
  by_contra hfailure
  have hfailure : ∃ d ∈ Icc (0 : ℝ) (1 / 2),
      benchmark d < FractionalGraph.densityLimit d :=
    ⟨d, hd, lt_of_not_ge hfailure⟩
  obtain ⟨d, W, m, hd, hW, hgap, hglobal, S, hcontact⟩ :=
    CappedModel.exists_selected_remaining_contact (Ω := unitInterval) (μ := volume) hfailure
  rcases hcontact with hE2 | hcorner | hcusp
  · obtain ⟨q, hq, _, _, hdq, hvalue, hderiv, _⟩ := hE2
    by_cases hlower : q ≤ 1 / 10
    · exact S.no_lowerE2_contact hW ⟨hq.1, hlower⟩ hdq hgap hglobal
    · by_cases hupper : 1 / 5 ≤ q
      · exact S.no_upperE2_contact hW ⟨hupper, hq.2.le⟩ hdq hvalue hderiv hgap hglobal
      · exact S.no_middle_e2_contact_of_cover hcover hW
          ⟨lt_of_not_ge hlower, lt_of_not_ge hupper⟩ hdq hvalue hderiv hgap hglobal
  · obtain ⟨he, heq⟩ := hcorner
    exact S.no_corner_global_excess hW hd hgap ⟨he.1.le, he.2.le⟩ heq hglobal
  · obtain ⟨k, hk, _, hdk⟩ := hcusp
    exact S.no_cusp_contact k hk hdk hW hgap hglobal
theorem uniformAsymptotic_of_cover
    (hcover : MiddleE2LargeUniversal.FixedPoint.cover 80
      MiddleE2LargeUniversal.FixedPoint.IBox.root = true) :
    UniformAsymptotic :=
  finalUniformAsymptotic (densityLimit_le_benchmark_of_cover hcover)
end Erdos1017
end
end
