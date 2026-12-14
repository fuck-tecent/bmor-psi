import Mathlib.NumberTheory.Height.NumberField

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from DiophantineApproximation.LinearFormValue
section

noncomputable section

open Finset Real Height

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

section FiniteSupport

variable {ι : Type*} [Finite ι]

theorem FinitePlace.hasFiniteMulSupport_iSup {x : ι → K} (hx : x ≠ 0) :
    (fun v : FinitePlace K ↦ ⨆ i, v (x i)).HasFiniteMulSupport := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i₀⟩
  have hsub : Function.mulSupport (fun v : FinitePlace K ↦ ⨆ i, v (x i))
      ⊆ ⋃ i ∈ {i : ι | x i ≠ 0}, Function.mulSupport (fun v : FinitePlace K ↦ v (x i)) := by
    intro v hv
    by_contra hc
    refine hv ?_
    simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not,
      Set.mem_ofPred_eq] at hc
    have hall : ∀ i, v (x i) ≤ 1 := by
      intro i
      rcases eq_or_ne (x i) 0 with h | h
      · rw [h, map_zero]; exact zero_le_one
      · exact le_of_eq (hc i h)
    have h1 : v (x i₀) = 1 := hc i₀ hi₀
    refine le_antisymm (Real.iSup_le hall zero_le_one) ?_
    rw [← h1]
    exact Finite.le_ciSup_of_le i₀ le_rfl
  exact Set.Finite.subset
    (Set.Finite.biUnion (Set.toFinite _) fun i hi ↦ FinitePlace.hasFiniteMulSupport hi) hsub

theorem prod_le_finprod_of_one_le {α : Type*} {f : α → ℝ} (s : Finset α) (hf : ∀ a, 1 ≤ f a)
    (hfin : Function.HasFiniteMulSupport f) : ∏ a ∈ s, f a ≤ ∏ᶠ a, f a := by
  have h1 : Function.HasFiniteMulSupport ((s : Set α).mulIndicator f) := by
    refine Set.Finite.subset s.finite_toSet fun a ha ↦ ?_
    simp only [Function.mem_mulSupport, Set.mulIndicator_apply_ne_one] at ha
    exact ha.1
  have h2 : (∏ᶠ a, (s : Set α).mulIndicator f a) = ∏ a ∈ s, f a := by
    rw [← finprod_mem_def, finprod_mem_coe_finset]
  rw [← h2]
  exact finprod_le_finprod₀ h1
    (fun a ↦ le_trans zero_le_one (Set.one_le_mulIndicator (fun b _ ↦ hf b) a)) hfin
    (Set.mulIndicator_le_self' fun b _ ↦ hf b)

theorem finprod_le_prod_of_le_one_outside {α : Type*} {f : α → ℝ} (s : Finset α)
    (hf0 : ∀ a, 0 ≤ f a) (hf : ∀ a ∉ s, f a ≤ 1) (hfin : Function.HasFiniteMulSupport f) :
    ∏ᶠ a, f a ≤ ∏ a ∈ s, f a := by
  have h1 : Function.HasFiniteMulSupport ((s : Set α).mulIndicator f) := by
    refine Set.Finite.subset s.finite_toSet fun a ha ↦ ?_
    simp only [Function.mem_mulSupport, Set.mulIndicator_apply_ne_one] at ha
    exact ha.1
  have h2 : (∏ᶠ a, (s : Set α).mulIndicator f a) = ∏ a ∈ s, f a := by
    rw [← finprod_mem_def, finprod_mem_coe_finset]
  rw [← h2]
  refine finprod_le_finprod₀ hfin hf0 h1 fun a ↦ ?_
  by_cases ha : a ∈ s
  · rw [Set.mulIndicator_of_mem (by exact_mod_cast ha)]
  · rw [Set.mulIndicator_of_notMem (by exact_mod_cast ha)]
    exact hf a ha

end FiniteSupport

section LinearForm

variable {ρ : Type*} [Finite ρ] [Nonempty ρ]

omit [Nonempty ρ] in

private theorem inv_card_le_iSup_infinite (w : InfinitePlace K) {b : ρ → K} {t : Finset ρ}
    (ht : ∑ p ∈ t, b p = 1) : ((#t : ℝ))⁻¹ ≤ ⨆ p, w (b p) := by
  have hb : ∀ p, w (b p) ≤ ⨆ q, w (b q) := fun p ↦ Finite.le_ciSup_of_le p le_rfl
  have h1 : (1 : ℝ) ≤ ∑ p ∈ t, w (b p) := by
    calc (1 : ℝ) = w (∑ p ∈ t, b p) := by rw [ht, map_one]
      _ ≤ ∑ p ∈ t, w (b p) := w.1.sum_le _ _
  have h2 : ∑ p ∈ t, w (b p) ≤ (#t : ℝ) * ⨆ q, w (b q) := by
    calc ∑ p ∈ t, w (b p) ≤ ∑ _p ∈ t, ⨆ q, w (b q) := Finset.sum_le_sum fun p _ ↦ hb p
      _ = (#t : ℝ) * ⨆ q, w (b q) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : 0 < (#t : ℝ) := by
    rcases Finset.eq_empty_or_nonempty t with rfl | hne
    · simp at ht
    · exact_mod_cast Finset.card_pos.mpr hne
  rw [inv_le_iff_one_le_mul₀ hcard]
  linarith

private theorem one_le_iSup_finite (w : FinitePlace K) {b : ρ → K} {t : Finset ρ}
    (ht : ∑ p ∈ t, b p = 1) : (1 : ℝ) ≤ ⨆ p, w (b p) := by
  have hb : ∀ p, w (b p) ≤ ⨆ q, w (b q) := fun p ↦ Finite.le_ciSup_of_le p le_rfl
  have key : w (∑ p ∈ t, b p) ≤ ⨆ q, w (b q) := by
    refine Finset.sum_induction b (fun y ↦ w y ≤ ⨆ q, w (b q))
      (fun a c ha hc ↦ (w.add_le a c).trans (max_le ha hc)) ?_ (fun p _ ↦ hb p)
    have : (0 : ℝ) ≤ ⨆ q, w (b q) := le_trans (w.1.nonneg _) (hb Classical.ofNonempty)
    simpa using this
  rw [ht, map_one] at key
  exact key

private theorem normalization {b : ρ → K} {t : Finset ρ} (hD : ∑ p ∈ t, b p ≠ 0) :
    (1 : ℝ) ≤ (#t : ℝ) ∧ ((∑ p ∈ t, b p)⁻¹ • b) ≠ 0 ∧
      (∑ p ∈ t, ((∑ p ∈ t, b p)⁻¹ • b) p) = 1 ∧
      Height.mulHeight ((∑ p ∈ t, b p)⁻¹ • b) = Height.mulHeight b ∧
      (∀ u : InfinitePlace K, ((#t : ℝ))⁻¹ ≤ ⨆ p, u (((∑ p ∈ t, b p)⁻¹ • b) p)) ∧
      (∀ u : FinitePlace K, (1 : ℝ) ≤ ⨆ p, u (((∑ p ∈ t, b p)⁻¹ • b) p)) ∧
      (∀ u : InfinitePlace K, (⨆ p, u (((∑ p ∈ t, b p)⁻¹ • b) p))
        = (u (∑ p ∈ t, b p))⁻¹ * ⨆ p, u (b p)) ∧
      ∀ u : FinitePlace K, (⨆ p, u (((∑ p ∈ t, b p)⁻¹ • b) p))
        = (u (∑ p ∈ t, b p))⁻¹ * ⨆ p, u (b p) := by
  have hb : b ≠ 0 := fun h ↦ hD (by simp [h])
  have hz : ((∑ p ∈ t, b p)⁻¹ • b) ≠ 0 := smul_ne_zero (inv_ne_zero hD) hb
  have hsum : (∑ p ∈ t, ((∑ p ∈ t, b p)⁻¹ • b) p) = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hD
  have hcard : (1 : ℝ) ≤ (#t : ℝ) := by
    rcases Finset.eq_empty_or_nonempty t with rfl | hne
    · simp at hsum
    · exact_mod_cast Finset.card_pos.mpr hne
  refine ⟨hcard, hz, hsum, Height.mulHeight_smul_eq_mulHeight b (inv_ne_zero hD),
    fun u ↦ inv_card_le_iSup_infinite u hsum, fun u ↦ one_le_iSup_finite u hsum,
    fun u ↦ ?_, fun u ↦ ?_⟩
  · have hp : ∀ p, u (((∑ p ∈ t, b p)⁻¹ • b) p) = (u (∑ p ∈ t, b p))⁻¹ * u (b p) := fun p ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    simp only [hp]
    exact (Real.mul_iSup_of_nonneg (by positivity) _).symm
  · have hp : ∀ p, u (((∑ p ∈ t, b p)⁻¹ • b) p) = (u (∑ p ∈ t, b p))⁻¹ * u (b p) := fun p ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    simp only [hp]
    exact (Real.mul_iSup_of_nonneg (by positivity) _).symm

omit [Nonempty ρ] in

private theorem bound_of_local_lower {z : ρ → K} (hz : z ≠ 0) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hinf : ∀ u : InfinitePlace K, c ≤ ⨆ p, u (z p))
    (hfin : ∀ u : FinitePlace K, (1 : ℝ) ≤ ⨆ p, u (z p)) :
    (∀ w : InfinitePlace K,
        (⨆ p, w (z p)) ^ w.mult ≤ (c⁻¹) ^ Height.totalWeight K * Height.mulHeight z) ∧
      ∀ w : FinitePlace K,
        (⨆ p, w (z p)) ≤ (c⁻¹) ^ Height.totalWeight K * Height.mulHeight z := by
  classical
  have hHeq : Height.mulHeight z
      = (∏ u : InfinitePlace K, (⨆ p, u (z p)) ^ u.mult) * ∏ᶠ u : FinitePlace K, ⨆ p, u (z p) :=
    NumberField.mulHeight_eq hz
  have hfinC : Function.HasFiniteMulSupport (fun u : FinitePlace K ↦ ⨆ p, u (z p)) :=
    FinitePlace.hasFiniteMulSupport_iSup hz
  have hcpow : (0 : ℝ) < c ^ Height.totalWeight K := pow_pos hc0 _
  have hprodC : (1 : ℝ) ≤ ∏ᶠ u : FinitePlace K, ⨆ p, u (z p) := one_le_finprod hfin
  have hsum : ∀ s : Finset (InfinitePlace K),
      c ^ (∑ u ∈ s, u.mult) ≤ ∏ u ∈ s, (⨆ p, u (z p)) ^ u.mult := by
    intro s
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun u _ ↦ pow_nonneg hc0.le _)
      fun u _ ↦ pow_le_pow_left₀ hc0.le (hinf u) _
  have htw : Height.totalWeight K = ∑ u : InfinitePlace K, u.mult :=
    NumberField.totalWeight_eq_sum_mult K
  constructor
  · intro w
    have herase : ∑ u ∈ univ.erase w, u.mult ≤ Height.totalWeight K := by
      rw [htw]
      exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    have hsplit : (∏ u : InfinitePlace K, (⨆ p, u (z p)) ^ u.mult)
        = (⨆ p, w (z p)) ^ w.mult * ∏ u ∈ univ.erase w, (⨆ p, u (z p)) ^ u.mult :=
      (Finset.mul_prod_erase _ _ (mem_univ w)).symm
    have hlow : c ^ Height.totalWeight K * (⨆ p, w (z p)) ^ w.mult
        ≤ ∏ u : InfinitePlace K, (⨆ p, u (z p)) ^ u.mult := by
      rw [hsplit]
      have h1 : c ^ Height.totalWeight K ≤ c ^ (∑ u ∈ univ.erase w, u.mult) :=
        pow_le_pow_of_le_one hc0.le hc1 herase
      have h2 := hsum (univ.erase w)
      have h3 : (0 : ℝ) ≤ (⨆ p, w (z p)) ^ w.mult :=
        pow_nonneg (le_trans hc0.le (hinf w)) _
      nlinarith [hcpow, h1.trans h2]
    have hfinal : c ^ Height.totalWeight K * (⨆ p, w (z p)) ^ w.mult ≤ Height.mulHeight z := by
      rw [hHeq]
      have hnn := Finset.prod_nonneg
        (fun u (_ : u ∈ (univ : Finset (InfinitePlace K))) ↦
          pow_nonneg (le_trans hc0.le (hinf u)) u.mult)
      nlinarith [hlow, hprodC, hnn]
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ hcpow, mul_comm]
    exact hfinal
  · intro w
    have hlow : c ^ Height.totalWeight K ≤ ∏ u : InfinitePlace K, (⨆ p, u (z p)) ^ u.mult := by
      have := hsum univ
      rwa [← htw] at this
    have hCw : (⨆ p, w (z p)) ≤ ∏ᶠ u : FinitePlace K, ⨆ p, u (z p) := by
      have := prod_le_finprod_of_one_le (f := fun u : FinitePlace K ↦ ⨆ p, u (z p)) {w} hfin hfinC
      simpa using this
    have hfinal : c ^ Height.totalWeight K * (⨆ p, w (z p)) ≤ Height.mulHeight z := by
      rw [hHeq]
      nlinarith [hlow, hCw, hcpow, le_trans zero_le_one (hfin w)]
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ hcpow, mul_comm]
    exact hfinal

theorem InfinitePlace.iSup_pow_mult_le_of_sum_ne_zero (w : InfinitePlace K) (b : ρ → K)
    (t : Finset ρ) (hD : ∑ p ∈ t, b p ≠ 0) :
    (⨆ p, w (b p)) ^ w.mult
      ≤ (#t : ℝ) ^ Height.totalWeight K * Height.mulHeight b * w (∑ p ∈ t, b p) ^ w.mult := by
  obtain ⟨hcard, hz, hsum, hHeq, hinf, hfin, hscaleI, hscaleF⟩ := normalization hD
  obtain ⟨key, -⟩ := bound_of_local_lower hz (c := ((#t : ℝ))⁻¹)
    (by positivity) ((inv_le_one₀ (lt_of_lt_of_le zero_lt_one hcard)).mpr hcard) hinf hfin
  have hw : (0 : ℝ) < w (∑ p ∈ t, b p) := by
    simpa using (InfinitePlace.pos_iff (w := w)).mpr hD
  have hk := key w
  rw [hscaleI w, hHeq, inv_inv, mul_pow] at hk
  calc (⨆ p, w (b p)) ^ w.mult
      = ((w (∑ p ∈ t, b p))⁻¹ ^ w.mult * (⨆ p, w (b p)) ^ w.mult)
          * w (∑ p ∈ t, b p) ^ w.mult := by
        rw [mul_comm _ ((⨆ p, w (b p)) ^ w.mult), mul_assoc, ← mul_pow,
          inv_mul_cancel₀ hw.ne', one_pow, mul_one]
    _ ≤ ((#t : ℝ) ^ Height.totalWeight K * Height.mulHeight b) * w (∑ p ∈ t, b p) ^ w.mult :=
        mul_le_mul_of_nonneg_right hk (pow_nonneg hw.le _)
    _ = (#t : ℝ) ^ Height.totalWeight K * Height.mulHeight b * w (∑ p ∈ t, b p) ^ w.mult := rfl

theorem FinitePlace.iSup_le_of_sum_ne_zero (w : FinitePlace K) (b : ρ → K)
    (t : Finset ρ) (hD : ∑ p ∈ t, b p ≠ 0) :
    (⨆ p, w (b p)) ≤ (#t : ℝ) ^ Height.totalWeight K * Height.mulHeight b * w (∑ p ∈ t, b p) := by
  obtain ⟨hcard, hz, hsum, hHeq, hinf, hfin, hscaleI, hscaleF⟩ := normalization hD
  obtain ⟨-, key⟩ := bound_of_local_lower hz (c := ((#t : ℝ))⁻¹)
    (by positivity) ((inv_le_one₀ (lt_of_lt_of_le zero_lt_one hcard)).mpr hcard) hinf hfin
  have hw : (0 : ℝ) < w (∑ p ∈ t, b p) := FinitePlace.pos_iff.mpr hD
  have hk := key w
  rw [hscaleF w, hHeq, inv_inv] at hk
  calc (⨆ p, w (b p))
      = ((w (∑ p ∈ t, b p))⁻¹ * ⨆ p, w (b p)) * w (∑ p ∈ t, b p) := by
        rw [mul_comm _ (⨆ p, w (b p)), mul_assoc, inv_mul_cancel₀ hw.ne', mul_one]
    _ ≤ ((#t : ℝ) ^ Height.totalWeight K * Height.mulHeight b) * w (∑ p ∈ t, b p) :=
        mul_le_mul_of_nonneg_right hk hw.le
    _ = (#t : ℝ) ^ Height.totalWeight K * Height.mulHeight b * w (∑ p ∈ t, b p) := rfl

section DotProduct

variable {σ : Type*} [Fintype σ] [Nonempty σ]

omit [Nonempty σ] in

private theorem diagonal_data (a z : σ → K) (hD : ∑ s, a s * z s ≠ 0) :
    ∃ t : Finset (σ × σ), #t = Fintype.card σ ∧
      (∑ p ∈ t, (fun p : σ × σ ↦ a p.1 * z p.2) p) = ∑ s, a s * z s ∧
      Height.mulHeight (fun p : σ × σ ↦ a p.1 * z p.2)
        = Height.mulHeight a * Height.mulHeight z := by
  classical
  have ha : a ≠ 0 := fun h ↦ hD (by simp [h])
  have hz : z ≠ 0 := fun h ↦ hD (by simp [h])
  refine ⟨Finset.univ.image fun s ↦ (s, s), ?_, ?_, Height.mulHeight_fun_mul_eq ha hz⟩
  · rw [Finset.card_image_of_injective _ (fun s t h ↦ (Prod.mk.injEq .. ▸ h).1),
      Finset.card_univ]
  · rw [Finset.sum_image (fun s _ t _ h ↦ (Prod.mk.injEq .. ▸ h).1)]

theorem InfinitePlace.iSup_mul_iSup_pow_mult_le (w : InfinitePlace K) (a z : σ → K)
    (hD : ∑ s, a s * z s ≠ 0) :
    ((⨆ s, w (a s)) * ⨆ s, w (z s)) ^ w.mult
      ≤ (Fintype.card σ : ℝ) ^ Height.totalWeight K
        * (Height.mulHeight a * Height.mulHeight z) * w (∑ s, a s * z s) ^ w.mult := by
  obtain ⟨t, hcard, hsum, hH⟩ := diagonal_data a z hD
  have key := InfinitePlace.iSup_pow_mult_le_of_sum_ne_zero w
    (fun p : σ × σ ↦ a p.1 * z p.2) t (by rw [hsum]; exact hD)
  rwa [hsum, hcard, hH, Real.iSup_fun_mul_eq_iSup_mul_iSup_of_nonneg w a z] at key

theorem FinitePlace.iSup_mul_iSup_le (w : FinitePlace K) (a z : σ → K)
    (hD : ∑ s, a s * z s ≠ 0) :
    ((⨆ s, w (a s)) * ⨆ s, w (z s))
      ≤ (Fintype.card σ : ℝ) ^ Height.totalWeight K
        * (Height.mulHeight a * Height.mulHeight z) * w (∑ s, a s * z s) := by
  obtain ⟨t, hcard, hsum, hH⟩ := diagonal_data a z hD
  have key := FinitePlace.iSup_le_of_sum_ne_zero w
    (fun p : σ × σ ↦ a p.1 * z p.2) t (by rw [hsum]; exact hD)
  rwa [hsum, hcard, hH, Real.iSup_fun_mul_eq_iSup_mul_iSup_of_nonneg w a z] at key

end DotProduct

end LinearForm

end NumberField

section Examples

example (N : ℤ) (hN : N ≠ 0) :
    (∑ s, (![(1 : ℚ), 0]) s * (![(N : ℚ), 0]) s) = (N : ℚ) ∧
      Height.mulHeight (![(N : ℚ), 0]) = 1 ∧
      Height.mulHeight₁ ((N : ℚ)) = (N.natAbs : ℝ) := by
  refine ⟨by simp [Fin.sum_univ_two], ?_, ?_⟩
  · have h1 : (![(N : ℚ), 0]) = (N : ℚ) • (![(1 : ℚ), 0]) := by
      funext i
      fin_cases i <;> simp
    rw [h1, Height.mulHeight_smul_eq_mulHeight _ (by exact_mod_cast hN)]
    have hgcd : (Finset.univ.gcd (![(1 : ℤ), 0])) = 1 := by decide
    have key := Rat.mulHeight_eq_max_abs_of_gcd_eq_one hgcd
    have hcast : ((↑) : ℤ → ℚ) ∘ (![(1 : ℤ), 0]) = ![(1 : ℚ), 0] := by
      funext i
      fin_cases i <;> simp
    rw [hcast] at key
    rw [key]
    have hone : (⨆ i, |(![(1 : ℤ), 0]) i|) = 1 := by
      refine le_antisymm (ciSup_le fun i ↦ ?_) (Finite.le_ciSup_of_le 0 (by simp))
      fin_cases i <;> simp
    rw [hone]
    norm_num
  · rw [Rat.mulHeight₁_eq_max]
    simp [Int.natAbs_eq_zero.not.mpr hN, Nat.one_le_iff_ne_zero]

end Examples
