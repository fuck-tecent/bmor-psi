import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.CombinedAffineAndLogComparison
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.HeightArakelov
import Mathlib.NumberTheory.Height.MvPolynomial
import Mathlib.NumberTheory.Height.Basic

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from ArithmeticHeights.LinearForm
section

open Finset Function Height AdmissibleAbsValues Real

theorem Height.finiteSupportNonarchSup {K ι : Type*} [Field K]
    [AdmissibleAbsValues K] [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    (fun v : nonarchAbsVal ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  fun_prop (disch := assumption)

namespace AbsoluteValue

variable {K : Type*} [Field K] {α ι κ : Type*}

theorem iSup_abv_sum_comp_le' [Nonempty ι] [Finite κ] (v : AbsoluteValue K ℝ) {n : ℕ}
    {s : ι → Finset α} (hs : ∀ i, #(s i) ≤ n) (f : α → ι → κ) (w : κ → K) :
    ⨆ i, v (∑ a ∈ s i, w (f a i)) ≤ n * ⨆ k, v (w k) := by
  have hw : (0 : ℝ) ≤ ⨆ k, v (w k) := Real.iSup_nonneg_of_nonnegHomClass v _
  refine ciSup_le fun i ↦ ?_
  calc v (∑ a ∈ s i, w (f a i))
      ≤ ∑ a ∈ s i, v (w (f a i)) := v.sum_le _ _
    _ ≤ ∑ _a ∈ s i, ⨆ k, v (w k) :=
        Finset.sum_le_sum fun a _ ↦ Finite.le_ciSup_of_le (f a i) le_rfl
    _ = #(s i) * ⨆ k, v (w k) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ n * ⨆ k, v (w k) := by gcongr; exact_mod_cast hs i

theorem iSup_abv_sum_comp_le [Nonempty ι] [Finite κ] (v : AbsoluteValue K ℝ) (s : Finset α)
    (f : α → ι → κ) (w : κ → K) :
    ⨆ i, v (∑ a ∈ s, w (f a i)) ≤ #s * ⨆ k, v (w k) :=
  v.iSup_abv_sum_comp_le' (s := fun _ ↦ s) (fun _ ↦ le_rfl) f w

end AbsoluteValue

namespace IsNonarchimedean

variable {K : Type*} [Field K] {α ι κ : Type*}

theorem iSup_abv_sum_comp_le' [Nonempty ι] [Finite κ] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (s : ι → Finset α) (f : α → ι → κ) (w : κ → K) :
    ⨆ i, v (∑ a ∈ s i, w (f a i)) ≤ ⨆ k, v (w k) := by
  have hw : (0 : ℝ) ≤ ⨆ k, v (w k) := Real.iSup_nonneg_of_nonnegHomClass v _
  refine ciSup_le fun i ↦ (hv.apply_sum_le).trans ?_
  rcases isEmpty_or_nonempty (s i : Type _) with h | h
  · simpa using hw
  exact ciSup_le fun a ↦ Finite.le_ciSup_of_le (f a.val i) le_rfl

theorem iSup_abv_sum_comp_le [Nonempty ι] [Finite κ] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (s : Finset α) (f : α → ι → κ) (w : κ → K) :
    ⨆ i, v (∑ a ∈ s, w (f a i)) ≤ ⨆ k, v (w k) :=
  hv.iSup_abv_sum_comp_le' (fun _ ↦ s) f w

end IsNonarchimedean

namespace Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {α ι κ : Type*}

theorem mulHeight_sum_comp_le' [Finite ι] [Finite κ] {n : ℕ} (hn : 0 < n) {s : ι → Finset α}
    (hs : ∀ i, #(s i) ≤ n) (f : α → ι → κ) (w : κ → K) :
    mulHeight (fun i ↦ ∑ a ∈ s i, w (f a i)) ≤ (n : ℝ) ^ totalWeight K * mulHeight w := by
  have hcard : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs1 : (1 : ℝ) ≤ (n : ℝ) ^ totalWeight K := one_le_pow₀ hcard
  rcases eq_or_ne (fun i ↦ ∑ a ∈ s i, w (f a i)) (0 : ι → K) with h0 | h0
  · rw [h0, mulHeight_zero]
    exact hs1.trans <| le_mul_of_one_le_right (by positivity) (one_le_mulHeight w)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp h0
  have hι : Nonempty ι := ⟨i₀⟩
  have hw : w ≠ 0 := by
    rintro rfl
    exact hi₀ (by simp)
  rw [mulHeight_eq h0, mulHeight_eq hw]
  have hconst : ((n : ℝ)) ^ totalWeight K
      = (Multiset.map (fun _ : AbsoluteValue K ℝ ↦ (n : ℝ)) archAbsVal).prod := by
    rw [Multiset.map_const', Multiset.prod_replicate]
    rfl
  rw [hconst, ← mul_assoc, ← Multiset.prod_map_mul]
  refine mul_le_mul ?_ ?_ ?_ ?_
  · exact Multiset.prod_map_le_prod_map₀ _ _
      (fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _) fun v _ ↦ v.iSup_abv_sum_comp_le' hs f w
  · exact finprod_le_finprod₀ (finiteSupportNonarchSup h0)
      (fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _)
      (finiteSupportNonarchSup hw) fun v ↦
        (isNonarchimedean _ v.prop).iSup_abv_sum_comp_le' s f w
  · exact finprod_nonneg fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _
  · exact Multiset.prod_map_nonneg fun v _ ↦
      mul_nonneg (by positivity) (Real.iSup_nonneg_of_nonnegHomClass v _)

theorem mulHeight_sum_comp_le [Finite ι] [Finite κ] {s : Finset α} (hs : s.Nonempty)
    (f : α → ι → κ) (w : κ → K) :
    mulHeight (fun i ↦ ∑ a ∈ s, w (f a i)) ≤ (#s : ℝ) ^ totalWeight K * mulHeight w :=
  mulHeight_sum_comp_le' hs.card_pos (s := fun _ ↦ s) (fun _ ↦ le_rfl) f w

theorem logHeight_sum_comp_le [Finite ι] [Finite κ] {s : Finset α} (hs : s.Nonempty)
    (f : α → ι → κ) (w : κ → K) :
    logHeight (fun i ↦ ∑ a ∈ s, w (f a i)) ≤ totalWeight K * log #s + logHeight w := by
  have hcard : (0 : ℝ) < (#s : ℝ) := by exact_mod_cast hs.card_pos
  simp only [logHeight_eq_log_mulHeight]
  refine (log_le_log (mulHeight_pos _) (mulHeight_sum_comp_le hs f w)).trans_eq ?_
  rw [log_mul (by positivity) (mulHeight_ne_zero w), log_pow]

theorem mulHeight₁_sum_mul_le [Fintype ι] [Nonempty ι] (a x : ι → K) :
    mulHeight₁ (∑ i, a i * x i)
      ≤ (Nat.card ι : ℝ) ^ totalWeight K * (mulHeightAff a * mulHeightAff x) := by
  classical
  have hpos : 0 < Nat.card ι := Nat.card_pos
  set A : Option ι → K := fun o ↦ o.elim 1 a with hA
  set X : Option ι → K := fun o ↦ o.elim 1 x with hX
  set w : Option ι × Option ι → K := fun p ↦ A p.1 * X p.2 with hw
  set s : Fin 2 → Finset (Option ι) :=
    ![(Finset.univ : Finset ι).image some, {none}] with hs
  have hcard : ∀ j, #(s j) ≤ Nat.card ι := by
    intro j
    fin_cases j
    · simp [hs, Finset.card_image_of_injective _ (Option.some_injective ι),
        Nat.card_eq_fintype_card]
    · simpa [hs] using hpos.nat_succ_le
  have key : (fun j : Fin 2 ↦ ∑ o ∈ s j, w (o, o)) = ![∑ i, a i * x i, 1] := by
    ext j
    fin_cases j
    · simp [hs, hw, hA, hX, Finset.sum_image, Option.some_injective ι]
    · simp [hs, hw, hA, hX]
  have hbound := mulHeight_sum_comp_le' (K := K) hpos hcard (fun o (_ : Fin 2) ↦ (o, o)) w
  rw [key] at hbound
  rw [mulHeight₁_eq_mulHeight]
  refine hbound.trans ?_
  gcongr
  exact le_of_eq (mulHeight_fun_mul_eq (optionElim_one_ne_zero a) (optionElim_one_ne_zero x))

theorem logHeight₁_sum_mul_le [Fintype ι] [Nonempty ι] (a x : ι → K) :
    logHeight₁ (∑ i, a i * x i)
      ≤ totalWeight K * log (Nat.card ι) + (logHeightAff a + logHeightAff x) := by
  have hpos : (0 : ℝ) < Nat.card ι := by exact_mod_cast Nat.card_pos (α := ι)
  simp only [logHeight₁_eq_log_mulHeight₁, logHeightAff_eq_log_mulHeightAff]
  refine (log_le_log (mulHeight₁_pos _) (mulHeight₁_sum_mul_le a x)).trans_eq ?_
  rw [log_mul (pow_ne_zero _ hpos.ne') (mul_ne_zero (mulHeightAff_ne_zero a)
      (mulHeightAff_ne_zero x)),
    log_mul (mulHeightAff_ne_zero a) (mulHeightAff_ne_zero x), log_pow]

theorem not_mulHeight_add_le_of_lt_mulHeight₁ {x : K}
    (hx : (2 : ℝ) ^ totalWeight K < mulHeight₁ x) :
    ¬ mulHeight ((![x, 0] : Fin 2 → K) + (![0, 1] : Fin 2 → K))
        ≤ (2 : ℝ) ^ totalWeight K
            * (mulHeight (![x, 0] : Fin 2 → K) * mulHeight (![0, 1] : Fin 2 → K)) := by
  have h1 : (![x, 0] : Fin 2 → K) + (![0, 1] : Fin 2 → K) = ![x, 1] := by
    ext i
    fin_cases i <;> simp
  rw [h1, ← mulHeight₁_eq_mulHeight]
  simpa using not_le.2 hx

theorem exists_not_mulHeight_add_le :
    ∃ x : ℚ, ¬ mulHeight ((![x, 0] : Fin 2 → ℚ) + (![0, 1] : Fin 2 → ℚ))
      ≤ (2 : ℝ) ^ totalWeight ℚ
          * (mulHeight (![x, 0] : Fin 2 → ℚ) * mulHeight (![0, 1] : Fin 2 → ℚ)) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 : ℝ) ^ totalWeight ℚ)
  have hpos : (0 : ℝ) ≤ 2 ^ totalWeight ℚ := by positivity
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero] at hn
    exact hpos.not_gt hn
  have : NeZero n := ⟨hn0⟩
  exact ⟨(n : ℚ), not_mulHeight_add_le_of_lt_mulHeight₁ (by rwa [Rat.mulHeight₁_natCast])⟩

end Height

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι ι' : Type*} [Fintype ι] [Fintype ι']

omit [NumberField K] in

private lemma sum_sq_apply_linearMap_le (v : InfinitePlace K) (A : ι' × ι → K) (x : ι → K) :
    ∑ j, v (∑ i, A (j, i) * x i) ^ 2 ≤ (∑ p, v (A p) ^ 2) * ∑ i, v (x i) ^ 2 := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc v (∑ i, A (j, i) * x i) ^ 2
      ≤ (∑ i, v (A (j, i)) * v (x i)) ^ 2 := by
        gcongr ?_ ^ 2
        refine (v.1.sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
        exact map_mul ..
    _ ≤ (∑ i, v (A (j, i)) ^ 2) * ∑ i, v (x i) ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem arakelovMulHeight_linearMap_apply_le (A : ι' × ι → K) (x : ι → K) :
    arakelovMulHeight (fun j ↦ ∑ i, A (j, i) * x i)
      ≤ arakelovMulHeight A * arakelovMulHeight x := by
  rcases eq_or_ne (fun j ↦ ∑ i, A (j, i) * x i) (0 : ι' → K) with h0 | h0
  · rw [h0, arakelovMulHeight_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_arakelovMulHeight A) (one_le_arakelovMulHeight x)
  have hA : A ≠ 0 := by
    rintro rfl
    exact h0 (by ext j; simp)
  have hx : x ≠ 0 := by
    rintro rfl
    exact h0 (by ext j; simp)
  have hfinA : (fun v : FinitePlace K ↦ ⨆ p, v (A p)).HasFiniteMulSupport :=
    Height.finiteSupportNonarchSup hA
  have hfinx : (fun v : FinitePlace K ↦ ⨆ i, v (x i)).HasFiniteMulSupport :=
    Height.finiteSupportNonarchSup hx
  have hfin0 : (fun v : FinitePlace K ↦ ⨆ j, v (∑ i, A (j, i) * x i)).HasFiniteMulSupport :=
    Height.finiteSupportNonarchSup h0
  have hnonarch (v : FinitePlace K) :
      ⨆ j, v (∑ i, A (j, i) * x i) ≤ (⨆ p, v (A p)) * ⨆ i, v (x i) :=
    IsNonarchimedean.iSup_abv_linearMap_apply_le (v := v.1) (FinitePlace.add_le v) A x
  rw [arakelovMulHeight_eq h0, arakelovMulHeight_eq hA, arakelovMulHeight_eq hx, mul_mul_mul_comm]
  refine mul_le_mul ?_ ?_ ?_ ?_
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun v _ ↦ by positivity) fun v _ ↦ ?_
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (sum_sq_apply_linearMap_le v A x) (by positivity)
  · rw [← finprod_mul_distrib hfinA hfinx]
    exact finprod_le_finprod₀ hfin0 (fun v ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)
      (hfinA.mul hfinx) hnonarch
  · exact finprod_nonneg fun v ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _
  · positivity

theorem arakelovLogHeight_linearMap_apply_le (A : ι' × ι → K) (x : ι → K) :
    arakelovLogHeight (fun j ↦ ∑ i, A (j, i) * x i)
      ≤ arakelovLogHeight A + arakelovLogHeight x := by
  simp only [arakelovLogHeight_eq_log_arakelovMulHeight]
  refine (log_le_log (arakelovMulHeight_pos _)
    (arakelovMulHeight_linearMap_apply_le A x)).trans_eq ?_
  rw [log_mul (arakelovMulHeight_ne_zero A) (arakelovMulHeight_ne_zero x)]

end NumberField

section Examples

open Height NumberField

example :
    mulHeight (fun i : Fin 2 ↦ ∑ a ∈ (Finset.univ : Finset (Fin 2)),
        (![1, 0] : Fin 2 → ℚ) (![![0, 0], ![0, 1]] a i)) = 2
      ∧ mulHeight (![1, 0] : Fin 2 → ℚ) = 1
      ∧ ((#(Finset.univ : Finset (Fin 2)) : ℝ)) ^ totalWeight ℚ = 2 := by
  have hw : totalWeight ℚ = 1 := by
    rw [NumberField.totalWeight_eq_finrank, Module.finrank_self]
  have h1 : (fun i : Fin 2 ↦ ∑ a ∈ (Finset.univ : Finset (Fin 2)),
      (![1, 0] : Fin 2 → ℚ) (![![0, 0], ![0, 1]] a i))
      = ((↑) : ℤ → ℚ) ∘ (![2, 1] : Fin 2 → ℤ) := by
    ext i
    fin_cases i <;> norm_num [Fin.sum_univ_two]
  have h2 : (![1, 0] : Fin 2 → ℚ) = ((↑) : ℤ → ℚ) ∘ (![1, 0] : Fin 2 → ℤ) := by
    ext i
    fin_cases i <;> simp
  refine ⟨?_, ?_, by rw [hw]; norm_num⟩
  · rw [h1, Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide)]
    norm_num [show (⨆ i : Fin 2, |(![2, 1] : Fin 2 → ℤ) i|) = 2 from
      le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> decide)
        (Finite.le_ciSup_of_le 0 (by decide))]
  · rw [h2, Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide)]
    norm_num [show (⨆ i : Fin 2, |(![1, 0] : Fin 2 → ℤ) i|) = 1 from
      le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> decide)
        (Finite.le_ciSup_of_le 0 (by decide))]

example :
    mulHeight₁ (∑ i, (![1, 1] : Fin 2 → ℚ) i * (![1, 1] : Fin 2 → ℚ) i) = 2
      ∧ mulHeightAff (![1, 1] : Fin 2 → ℚ) = 1
      ∧ (Nat.card (Fin 2) : ℝ) ^ totalWeight ℚ = 2 := by
  have hw : totalWeight ℚ = 1 := by
    rw [NumberField.totalWeight_eq_finrank, Module.finrank_self]
  have haff : (fun o : Option (Fin 2) ↦ o.elim 1 (![1, 1] : Fin 2 → ℚ)) = 1 := by
    ext o
    rcases o with _ | i
    · rfl
    · fin_cases i <;> rfl
  refine ⟨?_, by rw [mulHeightAff, haff, mulHeight_one],
    by rw [hw, Nat.card_eq_fintype_card, Fintype.card_fin]; norm_num⟩
  rw [show (∑ i, (![1, 1] : Fin 2 → ℚ) i * (![1, 1] : Fin 2 → ℚ) i) = ((2 : ℕ) : ℚ) by
    norm_num [Fin.sum_univ_two]]
  rw [Rat.mulHeight₁_natCast]
  norm_num

example {K : Type*} [Field K] [NumberField K] {ι' : Type*} [Fintype ι'] (A : ι' × Fin 1 → K) :
    arakelovMulHeight (fun j ↦ ∑ i, A (j, i) * (1 : Fin 1 → K) i)
      = arakelovMulHeight A * arakelovMulHeight (1 : Fin 1 → K) := by
  have he : (fun j ↦ ∑ i, A (j, i) * (1 : Fin 1 → K) i)
      = A ∘ (Equiv.prodUnique ι' (Fin 1)).symm := by
    ext j
    simp
  rw [he, arakelovMulHeight_comp_equiv (Equiv.prodUnique ι' (Fin 1)).symm,
    arakelovMulHeight_eq_one_of_subsingleton (1 : Fin 1 → K), mul_one]

end Examples
