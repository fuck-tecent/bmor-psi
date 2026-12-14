import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionCleanDiagFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersion2DPoissonCoreFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionS01CRTFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionS01CoreFI

/-!
# Type II Dispersion Single-Subset S0 Bound and S1 Line Integral Helpers (FI 1998)

Exports `abs_subPairS0_sub_subMainS0_le`, `smoothLineIntS1`, `integral_smoothLineIntS1_eq_2d`,
and `smoothLineIntS1_lipschitz`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-! ### Section 1: Single-Subset `S₀` Main-Term Error Bound -/

/-- Exact rewrite of the `subPairS0` discrete sum over congruence classes `(u₀, v₀) ∈ validWModQ`
sandwiched between the 2D lattice sums of `smoothKernel false` and `smoothKernel true`. -/
private lemma subPairS0_sandwich_lattice {P₀ r k : ℕ} {S : Finset ℕ} (hS : S ∈ bonfSubsets P₀ r)
    {η δ_ang : ℝ} (hδ : 0 < δ_ang) (hδ4 : δ_ang ≤ 1 / 4) (hη : 0 < η) (hη4 : η ≤ δ_ang / 4)
    {M₀ M₁ D₀ : ℕ} (hM₀ : 4 ≤ M₀) (hM₀₁ : M₀ ≤ M₁) (hD₀ : 1 ≤ D₀)
    {z₁ z₂ : GaussianInt} (hz₁ : (D₀ : ℤ) ≤ z₁.norm) (hz₂ : (D₀ : ℤ) ≤ z₂.norm)
    (h1_le : 1 ≤ δ_ang * Real.sqrt (((M₀ / 2 : ℕ) : ℝ) * (D₀ : ℝ))) :
    let Q := fullModS0 P₀ k S z₁ z₂
    let R := Real.sqrt (2 * (M₁ : ℝ))
    (4 * (4 ^ k : ℝ)) *
      (∑ uv ∈ validWModQ P₀ k S z₁ z₂,
        ∑ u ∈ Finset.Icc (-⌈R⌉ : ℤ) ⌈R⌉, ∑ v ∈ Finset.Icc (-⌈R⌉ : ℤ) ⌈R⌉,
          if (Q : ℤ) ∣ (u - (uv.1 : ℤ)) ∧ (Q : ℤ) ∣ (v - (uv.2 : ℤ)) then
            smoothKernel false η δ_ang M₀ M₁ z₁ z₂ ((u : ℝ), (v : ℝ))
          else 0) ≤ subPairS0 P₀ k δ_ang M₀ M₁ S z₁ z₂ ∧
    subPairS0 P₀ k δ_ang M₀ M₁ S z₁ z₂ ≤
      (4 * (4 ^ k : ℝ)) *
        (∑ uv ∈ validWModQ P₀ k S z₁ z₂,
          ∑ u ∈ Finset.Icc (-⌈R⌉ : ℤ) ⌈R⌉, ∑ v ∈ Finset.Icc (-⌈R⌉ : ℤ) ⌈R⌉,
            if (Q : ℤ) ∣ (u - (uv.1 : ℤ)) ∧ (Q : ℤ) ∣ (v - (uv.2 : ℤ)) then
              smoothKernel true η δ_ang M₀ M₁ z₁ z₂ ((u : ℝ), (v : ℝ))
            else 0) := by
  intro Q R
  have hQ_pos : 0 < Q := fullModS0_pos hS z₁ z₂
  have hQZ_pos : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ_pos
  have hz₁_ne : z₁.norm ≠ 0 := by omega
  have hz₂_ne : z₂.norm ≠ 0 := by omega
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  set box := Finset.Icc (-⌈R⌉ : ℤ) ⌈R⌉ ×ˢ Finset.Icc (-⌈R⌉ : ℤ) ⌈R⌉
  -- Helper: any Gaussian integer `w` with `w.norm ≤ 2 * M₁` has `(w.re, w.im) ∈ box`
  have hmem_box : ∀ w : GaussianInt, w.norm ≤ ((2 * M₁ : ℕ) : ℤ) → (w.re, w.im) ∈ box := by
    intro w hw
    have hre2 : (w.re : ℝ) ^ 2 ≤ R ^ 2 := by
      rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * (M₁ : ℝ))]
      have h1 : (w.re : ℝ) ^ 2 + (w.im : ℝ) ^ 2 ≤ 2 * (M₁ : ℝ) := by
        have : (w.norm : ℝ) ≤ ((2 * M₁ : ℕ) : ℝ) := by exact_mod_cast hw
        rw [gnorm_eq] at this; push_cast at this; linarith
      linarith [sq_nonneg (w.im : ℝ)]
    have him2 : (w.im : ℝ) ^ 2 ≤ R ^ 2 := by
      rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * (M₁ : ℝ))]
      have h1 : (w.re : ℝ) ^ 2 + (w.im : ℝ) ^ 2 ≤ 2 * (M₁ : ℝ) := by
        have : (w.norm : ℝ) ≤ ((2 * M₁ : ℕ) : ℝ) := by exact_mod_cast hw
        rw [gnorm_eq] at this; push_cast at this; linarith
      linarith [sq_nonneg (w.re : ℝ)]
    have hre_abs : |(w.re : ℝ)| ≤ R := by
      rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt hre2).trans (by rw [Real.sqrt_sq hR_nn])
    have him_abs : |(w.im : ℝ)| ≤ R := by
      rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt him2).trans (by rw [Real.sqrt_sq hR_nn])
    have hceil : R ≤ (⌈R⌉ : ℝ) := Int.le_ceil R
    have hre_le : -(⌈R⌉ : ℤ) ≤ w.re ∧ w.re ≤ ⌈R⌉ := by
      rcases abs_le.mp (hre_abs.trans hceil) with ⟨hl, hr⟩
      exact ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩
    have him_le : -(⌈R⌉ : ℤ) ≤ w.im ∧ w.im ≤ ⌈R⌉ := by
      rcases abs_le.mp (him_abs.trans hceil) with ⟨hl, hr⟩
      exact ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hre_le, Finset.mem_Icc.mpr him_le⟩
  -- For any `f : ℝ × ℝ → ℝ`, summing over `uv ∈ validWModQ` and `(u, v) ∈ box` equals summing over
  -- `p ∈ box` with `((p.1 % Q).toNat, (p.2 % Q).toNat) ∈ validWModQ`!
  have hcollapse : ∀ f : ℝ × ℝ → ℝ,
      (∑ uv ∈ validWModQ P₀ k S z₁ z₂,
        ∑ u ∈ Finset.Icc (-⌈R⌉ : ℤ) ⌈R⌉, ∑ v ∈ Finset.Icc (-⌈R⌉ : ℤ) ⌈R⌉,
          if (Q : ℤ) ∣ (u - (uv.1 : ℤ)) ∧ (Q : ℤ) ∣ (v - (uv.2 : ℤ)) then f ((u : ℝ), (v : ℝ)) else 0) =
      ∑ p ∈ box,
        if ((p.1 % (Q : ℤ)).toNat, (p.2 % (Q : ℤ)).toNat) ∈ validWModQ P₀ k S z₁ z₂ then
          f ((p.1 : ℝ), (p.2 : ℝ))
        else 0 := by
    intro f
    have hprod_sum : ∀ uv : ℕ × ℕ,
        (∑ u ∈ Finset.Icc (-⌈R⌉ : ℤ) ⌈R⌉, ∑ v ∈ Finset.Icc (-⌈R⌉ : ℤ) ⌈R⌉,
          if (Q : ℤ) ∣ (u - (uv.1 : ℤ)) ∧ (Q : ℤ) ∣ (v - (uv.2 : ℤ)) then f ((u : ℝ), (v : ℝ)) else 0) =
        ∑ p ∈ box,
          if (Q : ℤ) ∣ (p.1 - (uv.1 : ℤ)) ∧ (Q : ℤ) ∣ (p.2 - (uv.2 : ℤ)) then f ((p.1 : ℝ), (p.2 : ℝ)) else 0 :=
      fun uv => (Finset.sum_product (Finset.Icc (-⌈R⌉ : ℤ) ⌈R⌉) (Finset.Icc (-⌈R⌉ : ℤ) ⌈R⌉)
        (fun p : ℤ × ℤ => if (Q : ℤ) ∣ (p.1 - (uv.1 : ℤ)) ∧ (Q : ℤ) ∣ (p.2 - (uv.2 : ℤ)) then f ((p.1 : ℝ), (p.2 : ℝ)) else 0)).symm
    simp_rw [hprod_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    set r₀ : ℕ × ℕ := ((p.1 % (Q : ℤ)).toNat, (p.2 % (Q : ℤ)).toNat)
    have hr1 : (r₀.1 : ℤ) = p.1 % (Q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hQZ_pos.ne')
    have hr2 : (r₀.2 : ℤ) = p.2 % (Q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hQZ_pos.ne')
    have hiff : ∀ uv ∈ validWModQ P₀ k S z₁ z₂,
        ((Q : ℤ) ∣ (p.1 - (uv.1 : ℤ)) ∧ (Q : ℤ) ∣ (p.2 - (uv.2 : ℤ))) ↔ uv = r₀ := by
      intro uv huv
      have hlt : uv.1 < Q ∧ uv.2 < Q := by
        unfold validWModQ at huv
        rcases Finset.mem_product.mp (Finset.mem_filter.mp huv).1 with ⟨h1, h2⟩
        exact ⟨Finset.mem_range.mp h1, Finset.mem_range.mp h2⟩
      have hmod1 : (uv.1 : ℤ) % (Q : ℤ) = (uv.1 : ℤ) :=
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hlt.1)
      have hmod2 : (uv.2 : ℤ) % (Q : ℤ) = (uv.2 : ℤ) :=
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hlt.2)
      constructor
      · rintro ⟨hd1, hd2⟩
        have he1 : p.1 % (Q : ℤ) = (uv.1 : ℤ) := by
          have := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd1)
          rwa [hmod1] at this
        have he2 : p.2 % (Q : ℤ) = (uv.2 : ℤ) := by
          have := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd2)
          rwa [hmod2] at this
        have h1 : uv.1 = r₀.1 := by
          have : (uv.1 : ℤ) = (r₀.1 : ℤ) := by rw [hr1, he1]
          exact_mod_cast this
        have h2 : uv.2 = r₀.2 := by
          have : (uv.2 : ℤ) = (r₀.2 : ℤ) := by rw [hr2, he2]
          exact_mod_cast this
        exact Prod.ext h1 h2
      · rintro rfl
        rw [hr1, hr2]
        exact ⟨Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (Int.emod_emod p.1 _).symm),
               Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (Int.emod_emod p.2 _).symm)⟩
    have hsum_eq : (∑ uv ∈ validWModQ P₀ k S z₁ z₂,
        if (Q : ℤ) ∣ (p.1 - (uv.1 : ℤ)) ∧ (Q : ℤ) ∣ (p.2 - (uv.2 : ℤ)) then f ((p.1 : ℝ), (p.2 : ℝ)) else 0) =
        ∑ uv ∈ validWModQ P₀ k S z₁ z₂, if uv = r₀ then f ((p.1 : ℝ), (p.2 : ℝ)) else 0 :=
      Finset.sum_congr rfl (fun uv huv => by simp only [hiff uv huv])
    rw [hsum_eq, Finset.sum_ite_eq']
  -- Rewrite `subPairS0` as `(4 * 4 ^ k)` times a sum over `box`!
  have hS0_eq : subPairS0 P₀ k δ_ang M₀ M₁ S z₁ z₂ =
      (4 * (4 ^ k : ℝ)) *
        ∑ p ∈ box,
          if ((p.1 % (Q : ℤ)).toNat, (p.2 % (Q : ℤ)).toNat) ∈ validWModQ P₀ k S z₁ z₂ then
            let w : GaussianInt := ⟨p.1, p.2⟩
            if ((M₀ / 2 : ℕ) : ℤ) ≤ w.norm ∧ w.norm ≤ ((2 * M₁ : ℕ) : ℤ) ∧
               (1 ≤ (w * z₁).re ∧ 1 ≤ (w * z₁).im ∧ δ_ang * Real.sqrt ((w * z₁).norm : ℝ) ≤ ((w * z₁).im : ℝ)) ∧
               (1 ≤ (w * z₂).re ∧ 1 ≤ (w * z₂).im ∧ δ_ang * Real.sqrt ((w * z₂).norm : ℝ) ≤ ((w * z₂).im : ℝ)) then
              radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) / Real.sqrt (((w * z₁).im : ℝ) * ((w * z₂).im : ℝ))
            else 0
          else 0 := by
    unfold subPairS0
    rw [Finset.mul_sum]
    have hbij : (∑ w ∈ (gDiskPrimary (M₀ / 2) (2 * M₁)).filter (fun w => bonfDvd S w),
        radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) *
          if IsCompPairKClean P₀ k δ_ang w z₁ ∧ IsCompPairKClean P₀ k δ_ang w z₂ then
            (4 * (4 ^ k : ℝ)) / Real.sqrt (((w * z₁).im : ℝ) * ((w * z₂).im : ℝ))
          else 0) =
      ∑ p ∈ box,
        let w : GaussianInt := ⟨p.1, p.2⟩
        if w ∈ (gDiskPrimary (M₀ / 2) (2 * M₁)).filter (fun w => bonfDvd S w) then
          radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) *
            if IsCompPairKClean P₀ k δ_ang w z₁ ∧ IsCompPairKClean P₀ k δ_ang w z₂ then
              (4 * (4 ^ k : ℝ)) / Real.sqrt (((w * z₁).im : ℝ) * ((w * z₂).im : ℝ))
            else 0
        else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun w _ => (w.re, w.im)) ?_ ?_ ?_ ?_
      · intro w hw
        rw [Finset.mem_filter]
        have hhi : w.norm ≤ ((2 * M₁ : ℕ) : ℤ) := (mem_gDiskPrimary_iff.mp (Finset.mem_filter.mp hw).1).2.2
        exact ⟨hmem_box w hhi, by simpa using hw⟩
      · intro w₁ _ w₂ _ heq
        exact Zsqrtd.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨_, hw⟩
        exact ⟨⟨p.1, p.2⟩, hw, rfl⟩
      · intro w _; rfl
    rw [hbij]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    set w : GaussianInt := ⟨p.1, p.2⟩
    have hiff_full : (w ∈ (gDiskPrimary (M₀ / 2) (2 * M₁)).filter (fun w => bonfDvd S w) ∧
        IsCompPairKClean P₀ k δ_ang w z₁ ∧ IsCompPairKClean P₀ k δ_ang w z₂) ↔
        (((p.1 % (Q : ℤ)).toNat, (p.2 % (Q : ℤ)).toNat) ∈ validWModQ P₀ k S z₁ z₂ ∧
         ((M₀ / 2 : ℕ) : ℤ) ≤ w.norm ∧ w.norm ≤ ((2 * M₁ : ℕ) : ℤ) ∧
         (1 ≤ (w * z₁).re ∧ 1 ≤ (w * z₁).im ∧ δ_ang * Real.sqrt ((w * z₁).norm : ℝ) ≤ ((w * z₁).im : ℝ)) ∧
         (1 ≤ (w * z₂).re ∧ 1 ≤ (w * z₂).im ∧ δ_ang * Real.sqrt ((w * z₂).norm : ℝ) ≤ ((w * z₂).im : ℝ))) := by
      rw [Finset.mem_filter, mem_gDiskPrimary_iff, ← mem_validWModQ_iff hS hz₁_ne hz₂_ne w]
      unfold IsCompPairKClean
      tauto
    by_cases hfull : w ∈ (gDiskPrimary (M₀ / 2) (2 * M₁)).filter (fun w => bonfDvd S w) ∧
        IsCompPairKClean P₀ k δ_ang w z₁ ∧ IsCompPairKClean P₀ k δ_ang w z₂
    · have hrhs := hiff_full.mp hfull
      rw [ite_eq_left_iff.mpr (fun h => (h hfull.1).elim),
          ite_eq_left_iff.mpr (fun h => (h hfull.2).elim),
          ite_eq_left_iff.mpr (fun h => (h hrhs.1).elim),
          ite_eq_left_iff.mpr (fun h => (h hrhs.2).elim)]
      ring
    · have hnrhs : ¬ (((p.1 % (Q : ℤ)).toNat, (p.2 % (Q : ℤ)).toNat) ∈ validWModQ P₀ k S z₁ z₂ ∧
         ((M₀ / 2 : ℕ) : ℤ) ≤ w.norm ∧ w.norm ≤ ((2 * M₁ : ℕ) : ℤ) ∧
         (1 ≤ (w * z₁).re ∧ 1 ≤ (w * z₁).im ∧ δ_ang * Real.sqrt ((w * z₁).norm : ℝ) ≤ ((w * z₁).im : ℝ)) ∧
         (1 ≤ (w * z₂).re ∧ 1 ≤ (w * z₂).im ∧ δ_ang * Real.sqrt ((w * z₂).norm : ℝ) ≤ ((w * z₂).im : ℝ))) :=
        fun h => hfull (hiff_full.mpr h)
      have hlhs0 : (if w ∈ (gDiskPrimary (M₀ / 2) (2 * M₁)).filter (fun w => bonfDvd S w) then
          radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) *
            if IsCompPairKClean P₀ k δ_ang w z₁ ∧ IsCompPairKClean P₀ k δ_ang w z₂ then
              (4 * (4 ^ k : ℝ)) / Real.sqrt (((w * z₁).im : ℝ) * ((w * z₂).im : ℝ))
            else 0
        else 0) = 0 := by
        split_ifs with h1 h2
        · exact absurd ⟨h1, h2⟩ hfull
        · ring
        · rfl
      have hrhs0 : (if ((p.1 % (Q : ℤ)).toNat, (p.2 % (Q : ℤ)).toNat) ∈ validWModQ P₀ k S z₁ z₂ then
          if ((M₀ / 2 : ℕ) : ℤ) ≤ w.norm ∧ w.norm ≤ ((2 * M₁ : ℕ) : ℤ) ∧
             (1 ≤ (w * z₁).re ∧ 1 ≤ (w * z₁).im ∧ δ_ang * Real.sqrt ((w * z₁).norm : ℝ) ≤ ((w * z₁).im : ℝ)) ∧
             (1 ≤ (w * z₂).re ∧ 1 ≤ (w * z₂).im ∧ δ_ang * Real.sqrt ((w * z₂).norm : ℝ) ≤ ((w * z₂).im : ℝ)) then
            radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) / Real.sqrt (((w * z₁).im : ℝ) * ((w * z₂).im : ℝ))
          else 0
        else 0) = 0 := by
        split_ifs with h1 h2
        · exact absurd ⟨h1, h2⟩ hnrhs
        · rfl
        · rfl
      rw [hlhs0, hrhs0, mul_zero]
  rw [hcollapse, hcollapse, hS0_eq]
  -- Pointwise comparison on `p ∈ box`!
  have hpt : ∀ p ∈ box,
      let w : GaussianInt := ⟨p.1, p.2⟩
      smoothKernel false η δ_ang M₀ M₁ z₁ z₂ ((p.1 : ℝ), (p.2 : ℝ)) ≤
        (if ((M₀ / 2 : ℕ) : ℤ) ≤ w.norm ∧ w.norm ≤ ((2 * M₁ : ℕ) : ℤ) ∧
            (1 ≤ (w * z₁).re ∧ 1 ≤ (w * z₁).im ∧ δ_ang * Real.sqrt ((w * z₁).norm : ℝ) ≤ ((w * z₁).im : ℝ)) ∧
            (1 ≤ (w * z₂).re ∧ 1 ≤ (w * z₂).im ∧ δ_ang * Real.sqrt ((w * z₂).norm : ℝ) ≤ ((w * z₂).im : ℝ)) then
          radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) / Real.sqrt (((w * z₁).im : ℝ) * ((w * z₂).im : ℝ))
        else 0) ∧
      (if ((M₀ / 2 : ℕ) : ℤ) ≤ w.norm ∧ w.norm ≤ ((2 * M₁ : ℕ) : ℤ) ∧
          (1 ≤ (w * z₁).re ∧ 1 ≤ (w * z₁).im ∧ δ_ang * Real.sqrt ((w * z₁).norm : ℝ) ≤ ((w * z₁).im : ℝ)) ∧
          (1 ≤ (w * z₂).re ∧ 1 ≤ (w * z₂).im ∧ δ_ang * Real.sqrt ((w * z₂).norm : ℝ) ≤ ((w * z₂).im : ℝ)) then
        radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) / Real.sqrt (((w * z₁).im : ℝ) * ((w * z₂).im : ℝ))
      else 0) ≤
        smoothKernel true η δ_ang M₀ M₁ z₁ z₂ ((p.1 : ℝ), (p.2 : ℝ)) := by
    intro p _
    set w : GaussianInt := ⟨p.1, p.2⟩
    by_cases hlo : ((M₀ / 2 : ℕ) : ℤ) ≤ w.norm
    · by_cases hhi : w.norm ≤ ((2 * M₁ : ℕ) : ℤ)
      · have hsand := smoothKernel_sandwich hδ hδ4 hη hη4 hM₀ (M₁ := M₁) hD₀ hz₁ hz₂ h1_le hlo
        have hiff : (((M₀ / 2 : ℕ) : ℤ) ≤ w.norm ∧ w.norm ≤ ((2 * M₁ : ℕ) : ℤ) ∧
            (1 ≤ (w * z₁).re ∧ 1 ≤ (w * z₁).im ∧ δ_ang * Real.sqrt ((w * z₁).norm : ℝ) ≤ ((w * z₁).im : ℝ)) ∧
            (1 ≤ (w * z₂).re ∧ 1 ≤ (w * z₂).im ∧ δ_ang * Real.sqrt ((w * z₂).norm : ℝ) ≤ ((w * z₂).im : ℝ))) ↔
            ((1 ≤ (w * z₁).re ∧ 1 ≤ (w * z₁).im ∧ δ_ang * Real.sqrt ((w * z₁).norm : ℝ) ≤ ((w * z₁).im : ℝ)) ∧
             (1 ≤ (w * z₂).re ∧ 1 ≤ (w * z₂).im ∧ δ_ang * Real.sqrt ((w * z₂).norm : ℝ) ≤ ((w * z₂).im : ℝ))) :=
          ⟨fun h => h.2.2, fun h => ⟨hlo, hhi, h⟩⟩
        simp only [hiff]
        exact hsand
      · have hgt : 2 * (M₁ : ℝ) < (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
          have : ((2 * M₁ : ℕ) : ℤ) < w.norm := lt_of_not_ge hhi
          have hR : ((2 * M₁ : ℕ) : ℝ) < (w.norm : ℝ) := by exact_mod_cast this
          rw [gnorm_eq] at hR; push_cast at hR; linarith
        dsimp only
        rw [smoothKernel_eq_zero_of_norm_gt (by omega) hM₀₁ z₁ z₂ hgt,
            smoothKernel_eq_zero_of_norm_gt (by omega) hM₀₁ z₁ z₂ hgt,
            ite_eq_right_iff.mpr (fun h => (hhi h.2.1).elim)]
        exact ⟨le_rfl, le_rfl⟩
    · have hle : (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ (M₀ : ℝ) / 2 := by
        have hlt : w.norm < ((M₀ / 2 : ℕ) : ℤ) := lt_of_not_ge hlo
        have hR : (w.norm : ℝ) ≤ ((M₀ / 2 : ℕ) : ℝ) := by
          have h1 : (w.norm : ℝ) ≤ (((M₀ / 2 : ℕ) : ℤ) : ℝ) := Int.cast_le.mpr hlt.le
          rwa [Int.cast_natCast] at h1
        have hdiv : ((M₀ / 2 : ℕ) : ℝ) ≤ (M₀ : ℝ) / 2 := by
          have : 2 * (M₀ / 2) ≤ M₀ := Nat.mul_div_le M₀ 2
          have : 2 * ((M₀ / 2 : ℕ) : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast this
          linarith
        rw [gnorm_eq] at hR; push_cast at hR; linarith
      have hrb0 : radBump (M₀ : ℝ) (M₁ : ℝ) ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) = 0 :=
        radBump_eq_zero_of_le hle
      have hsk0 : ∀ isHi : Bool, smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂ ((p.1 : ℝ), (p.2 : ℝ)) = 0 :=
        fun isHi => by unfold smoothKernel; dsimp only; rw [hrb0]; simp
      dsimp only
      rw [hsk0 false, hsk0 true, ite_eq_right_iff.mpr (fun h => (hlo h.1).elim)]
      exact ⟨le_rfl, le_rfl⟩
  constructor
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun p hp => ?_)) (by positivity)
    split_ifs
    · exact (hpt p hp).1
    · exact le_rfl
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun p hp => ?_)) (by positivity)
    split_ifs
    · exact (hpt p hp).2
    · exact le_rfl

/-- Single-subset `S₀` main-term error bound for `(S, z₁, z₂)`. -/
theorem abs_subPairS0_sub_subMainS0_le {P₀ r k : ℕ} {S : Finset ℕ} (hS : S ∈ bonfSubsets P₀ r)
    {η δ_ang : ℝ} (hδ : 0 < δ_ang) (hδ4 : δ_ang ≤ 1 / 4) (hη : 0 < η) (hη4 : η ≤ δ_ang / 4)
    {M₀ M₁ D₀ D₁ : ℕ} (hM₀ : 4 ≤ M₀) (hM₀₁ : M₀ ≤ M₁) (hM₁2 : M₁ ≤ 2 * M₀)
    (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (hD₁2 : D₁ ≤ 2 * D₀)
    {z₁ z₂ : GaussianInt}
    (hz₁_lo : (D₀ : ℤ) ≤ z₁.norm) (hz₁_hi : z₁.norm ≤ (D₁ : ℤ))
    (hz₂_lo : (D₀ : ℤ) ≤ z₂.norm) (hz₂_hi : z₂.norm ≤ (D₁ : ℤ))
    (h1_le : 1 ≤ δ_ang * Real.sqrt (((M₀ / 2 : ℕ) : ℝ) * (D₀ : ℝ)))
    (hQ_le_R : (fullModS0 P₀ k S z₁ z₂ : ℝ) ≤ Real.sqrt (2 * (M₁ : ℝ))) :
    |subPairS0 P₀ k δ_ang M₀ M₁ S z₁ z₂ - subMainS0 P₀ k δ_ang M₀ M₁ S z₁ z₂| ≤
      4096000 * (4 ^ k : ℝ) * (fullModS0 P₀ k S z₁ z₂ : ℝ) / (η * δ_ang ^ 2 * Real.sqrt (D₀ : ℝ)) +
      256 * (4 ^ k : ℝ) * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by
  set Q := fullModS0 P₀ k S z₁ z₂
  set R := Real.sqrt (2 * (M₁ : ℝ))
  set L_K := 4000 / (η * δ_ang ^ 2 * (M₀ : ℝ) * Real.sqrt (D₀ : ℝ))
  have hQ_pos : 1 ≤ Q := fullModS0_pos hS z₁ z₂
  have hQR_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  have hM₀p : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast (by omega : 0 < M₀)
  have hM₁p : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hD₀p : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
  have hR_ge1 : 1 ≤ R := by
    dsimp only [R]; rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ M₁)
    linarith
  have hz₁_pos : (0 : ℤ) < z₁.norm := by omega
  have hz₂_pos : (0 : ℤ) < z₂.norm := by omega
  have hcard_le : ((validWModQ P₀ k S z₁ z₂).card : ℝ) ≤ (Q : ℝ) ^ 2 := by
    have h1 : (validWModQ P₀ k S z₁ z₂).card ≤ (Finset.range Q ×ˢ Finset.range Q).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_product, Finset.card_range] at h1
    have hR : ((validWModQ P₀ k S z₁ z₂).card : ℝ) ≤ ((Q * Q : ℕ) : ℝ) := by exact_mod_cast h1
    simpa [sq] using hR
  -- Lattice sum approximation for both `isHi = false` and `isHi = true`
  have hlat_err : ∀ isHi : Bool,
      let S_lat := (4 * (4 ^ k : ℝ)) *
        ∑ uv ∈ validWModQ P₀ k S z₁ z₂,
          ∑ u ∈ Finset.Icc (-⌈R⌉ : ℤ) ⌈R⌉, ∑ v ∈ Finset.Icc (-⌈R⌉ : ℤ) ⌈R⌉,
            if (Q : ℤ) ∣ (u - (uv.1 : ℤ)) ∧ (Q : ℤ) ∣ (v - (uv.2 : ℤ)) then
              smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂ ((u : ℝ), (v : ℝ))
            else 0
      let I_pol := radIntegral M₀ M₁ *
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          smoothAngWeight isHi η δ_ang (φ + Complex.arg (gToComplex z₁)) *
          smoothAngWeight isHi η δ_ang (φ + Complex.arg (gToComplex z₂))) /
        Real.sqrt (Real.sqrt (z₁.norm : ℝ) * Real.sqrt (z₂.norm : ℝ))
      |S_lat - (4 * (4 ^ k : ℝ)) * (((validWModQ P₀ k S z₁ z₂).card : ℝ) / (Q : ℝ) ^ 2) * I_pol| ≤
        4096000 * (4 ^ k : ℝ) * (Q : ℝ) / (η * δ_ang ^ 2 * Real.sqrt (D₀ : ℝ)) := by
    intro isHi S_lat I_pol
    have hInt_eq : (∫ x in (-(R + (Q : ℝ)))..(R + (Q : ℝ)),
        ∫ y in (-(R + (Q : ℝ)))..(R + (Q : ℝ)), smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂ (x, y)) = I_pol :=
      integral_smoothKernel_eq_polar isHi hδ hδ4 hη hη4 hM₀ hM₀₁ (by linarith) hz₁_pos hz₂_pos
    have hsupp : ∀ p : ℝ × ℝ, R ^ 2 < p.1 ^ 2 + p.2 ^ 2 →
        smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂ p = 0 := fun p hp => by
      rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * (M₁ : ℝ))] at hp
      exact smoothKernel_eq_zero_of_norm_gt (by omega) hM₀₁ z₁ z₂ hp
    have hcont : Continuous (smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂) :=
      smoothKernel_continuous isHi hη hδ (by omega) hM₀₁ hz₁_pos hz₂_pos
    have hlip : ∀ p q : ℝ × ℝ,
        |smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂ p - smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂ q| ≤
          L_K * (|p.1 - q.1| + |p.2 - q.2|) :=
      smoothKernel_lipschitz isHi hδ hδ4 hη hη4 hM₀ hM₀₁ hM₁2 hD₀ hD₀₁ hD₁2 hz₁_lo hz₁_hi hz₂_lo hz₂_hi
    have hper_uv : ∀ uv ∈ validWModQ P₀ k S z₁ z₂,
        |(∑ u ∈ Finset.Icc (-⌈R⌉ : ℤ) ⌈R⌉, ∑ v ∈ Finset.Icc (-⌈R⌉ : ℤ) ⌈R⌉,
            if (Q : ℤ) ∣ (u - (uv.1 : ℤ)) ∧ (Q : ℤ) ∣ (v - (uv.2 : ℤ)) then
              smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂ ((u : ℝ), (v : ℝ))
            else 0) - (1 / ((Q : ℝ) ^ 2)) * I_pol| ≤
        16 * L_K * (R + (Q : ℝ)) ^ 2 / (Q : ℝ) := fun uv _ => by
      rw [← hInt_eq]
      exact riemann_sum_2d_lipschitz_err hQ_pos (uv.1 : ℤ) (uv.2 : ℤ) hR_ge1 (by positivity)
        (smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂) hcont hsupp hlip
    have hsum_err : |(∑ uv ∈ validWModQ P₀ k S z₁ z₂,
        ∑ u ∈ Finset.Icc (-⌈R⌉ : ℤ) ⌈R⌉, ∑ v ∈ Finset.Icc (-⌈R⌉ : ℤ) ⌈R⌉,
          if (Q : ℤ) ∣ (u - (uv.1 : ℤ)) ∧ (Q : ℤ) ∣ (v - (uv.2 : ℤ)) then
            smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂ ((u : ℝ), (v : ℝ))
          else 0) - (((validWModQ P₀ k S z₁ z₂).card : ℝ) / (Q : ℝ) ^ 2) * I_pol| ≤
        ((validWModQ P₀ k S z₁ z₂).card : ℝ) * (16 * L_K * (R + (Q : ℝ)) ^ 2 / (Q : ℝ)) := by
      have hconst : (((validWModQ P₀ k S z₁ z₂).card : ℝ) / (Q : ℝ) ^ 2) * I_pol =
          ∑ _uv ∈ validWModQ P₀ k S z₁ z₂, (1 / ((Q : ℝ) ^ 2)) * I_pol := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      rw [hconst, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact (Finset.sum_le_sum hper_uv).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have hRQ2 : (R + (Q : ℝ)) ^ 2 ≤ 16 * (M₀ : ℝ) := by
      have h1 : R + (Q : ℝ) ≤ 2 * R := by linarith
      have h2 : (R + (Q : ℝ)) ^ 2 ≤ (2 * R) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have h3 : (2 * R) ^ 2 = 8 * (M₁ : ℝ) := by
        dsimp only [R]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have h4 : (M₁ : ℝ) ≤ 2 * (M₀ : ℝ) := by exact_mod_cast hM₁2
      linarith
    have hbound_inner : ((validWModQ P₀ k S z₁ z₂).card : ℝ) * (16 * L_K * (R + (Q : ℝ)) ^ 2 / (Q : ℝ)) ≤
        1024000 * (Q : ℝ) / (η * δ_ang ^ 2 * Real.sqrt (D₀ : ℝ)) := by
      calc ((validWModQ P₀ k S z₁ z₂).card : ℝ) * (16 * L_K * (R + (Q : ℝ)) ^ 2 / (Q : ℝ))
          ≤ (Q : ℝ) ^ 2 * (16 * L_K * (16 * (M₀ : ℝ)) / (Q : ℝ)) := by
            refine mul_le_mul hcard_le ?_ (by positivity) (by positivity)
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRQ2 (by positivity)) hQR_pos.le
        _ = 1024000 * (Q : ℝ) / (η * δ_ang ^ 2 * Real.sqrt (D₀ : ℝ)) := by
            dsimp only [L_K]; field_simp [hQR_pos.ne', hη.ne', hδ.ne', hM₀p.ne', (Real.sqrt_pos.mpr hD₀p).ne']; ring
    dsimp only [S_lat]
    rw [show (4 * (4 ^ k : ℝ)) * (((validWModQ P₀ k S z₁ z₂).card : ℝ) / (Q : ℝ) ^ 2) * I_pol =
        (4 * (4 ^ k : ℝ)) * ((((validWModQ P₀ k S z₁ z₂).card : ℝ) / (Q : ℝ) ^ 2) * I_pol) by ring,
      ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * (4 ^ k : ℝ))]
    calc _ ≤ (4 * (4 ^ k : ℝ)) * (1024000 * (Q : ℝ) / (η * δ_ang ^ 2 * Real.sqrt (D₀ : ℝ))) :=
          mul_le_mul_of_nonneg_left (hsum_err.trans hbound_inner) (by positivity)
      _ = 4096000 * (4 ^ k : ℝ) * (Q : ℝ) / (η * δ_ang ^ 2 * Real.sqrt (D₀ : ℝ)) := by ring
  obtain ⟨hS0_lo, hS0_hi⟩ := subPairS0_sandwich_lattice hS hδ hδ4 hη hη4 hM₀ hM₀₁ hD₀ hz₁_lo hz₂_lo h1_le
  obtain ⟨hI_lo, hI_hi, hI_gap⟩ := polar_sandwich_gap_le hδ hδ4 hη hη4 hM₀ hM₀₁ hD₀ hz₁_lo hz₂_lo
  have hmain_eq : subMainS0 P₀ k δ_ang M₀ M₁ S z₁ z₂ =
      (4 * (4 ^ k : ℝ)) * (((validWModQ P₀ k S z₁ z₂).card : ℝ) / (Q : ℝ) ^ 2) *
        (radIntegral M₀ M₁ * polarDispKernel δ_ang z₁ z₂) := by
    unfold subMainS0 archMain
    rw [card_validWModQ_eq hS]
    ring
  have hratio_le1 : ((validWModQ P₀ k S z₁ z₂).card : ℝ) / (Q : ℝ) ^ 2 ≤ 1 :=
    (div_le_one (sq_pos_of_pos hQR_pos)).mpr hcard_le
  have hratio_nn : 0 ≤ ((validWModQ P₀ k S z₁ z₂).card : ℝ) / (Q : ℝ) ^ 2 :=
    div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hlat_lo := abs_le.mp (hlat_err false)
  have hlat_hi := abs_le.mp (hlat_err true)
  set C := (4 * (4 ^ k : ℝ)) * (((validWModQ P₀ k S z₁ z₂).card : ℝ) / (Q : ℝ) ^ 2)
  have hC_nn : 0 ≤ C := mul_nonneg (by positivity) hratio_nn
  have hC_le : C ≤ 4 * (4 ^ k : ℝ) := by
    dsimp only [C]; nlinarith [show (0 : ℝ) ≤ 4 * (4 ^ k : ℝ) by positivity]
  have hgap_C : C * ((radIntegral M₀ M₁ * (∫ φ in (0 : ℝ)..(2 * Real.pi),
      smoothAngWeight true η δ_ang (φ + Complex.arg (gToComplex z₁)) *
      smoothAngWeight true η δ_ang (φ + Complex.arg (gToComplex z₂))) /
      Real.sqrt (Real.sqrt (z₁.norm : ℝ) * Real.sqrt (z₂.norm : ℝ))) -
      (radIntegral M₀ M₁ * (∫ φ in (0 : ℝ)..(2 * Real.pi),
      smoothAngWeight false η δ_ang (φ + Complex.arg (gToComplex z₁)) *
      smoothAngWeight false η δ_ang (φ + Complex.arg (gToComplex z₂))) /
      Real.sqrt (Real.sqrt (z₁.norm : ℝ) * Real.sqrt (z₂.norm : ℝ)))) ≤
      256 * (4 ^ k : ℝ) * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by
    calc _ ≤ (4 * (4 ^ k : ℝ)) * (64 * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) :=
          mul_le_mul hC_le hI_gap (by linarith) (by positivity)
      _ = 256 * (4 ^ k : ℝ) * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by ring
  rw [hmain_eq, abs_le]
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hI_hi hC_nn
    linarith [hS0_lo, hlat_lo.1, hgap_C]
  · have h1 := mul_le_mul_of_nonneg_left hI_lo hC_nn
    linarith [hS0_hi, hlat_hi.2, hgap_C]

/-! ### Section 2: 2D Orthogonal Change of Variables and Single-Subset `S₁` Error Bound -/

/-- Orthogonal 2D change of variables `(s, y₁) ↦ ((s a + y₁ b) / N, (-s b + y₁ a) / N)` where `N = a^2 + b^2 > 0`:
`(1 / N) * ∫ p : ℝ × ℝ, F (φ p) = ∫ q : ℝ × ℝ, F q`. -/
private lemma integral_2d_ortho_cov {a b : ℝ} (h : 0 < a ^ 2 + b ^ 2) (F : ℝ × ℝ → ℝ) :
    let N := a ^ 2 + b ^ 2
    (1 / N) * ∫ p : ℝ × ℝ, F ((p.1 * a + p.2 * b) / N, (-p.1 * b + p.2 * a) / N) =
      ∫ q : ℝ × ℝ, F q := by
  intro N
  let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => ((p.1 * a + p.2 * b) / N, (-p.1 * b + p.2 * a) / N)
      map_add' := fun p q => by
        ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
      map_smul' := fun c p => by
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring }
  let Lc : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := L.toContinuousLinearMap
  have hdet : LinearMap.det L = 1 / N := by
    let B : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
      Module.Basis.ofEquivFun (LinearEquiv.finTwoArrow ℝ ℝ).symm
    have hB0 : B 0 = (1, 0) := by
      apply B.repr.injective; ext i; fin_cases i <;>
        simp [B, LinearEquiv.finTwoArrow, finTwoArrowEquiv]
    have hB1 : B 1 = (0, 1) := by
      apply B.repr.injective; ext i; fin_cases i <;>
        simp [B, LinearEquiv.finTwoArrow, finTwoArrowEquiv]
    have hrepr : ∀ p : ℝ × ℝ, B.repr p 0 = p.1 ∧ B.repr p 1 = p.2 := fun p => by
      simp [B, LinearEquiv.finTwoArrow, finTwoArrowEquiv]
    rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, hB0, hB1, L, LinearMap.coe_mk, AddHom.coe_mk, hrepr]
    dsimp only [N]
    field_simp [h.ne']
    ring
  have hsurj : Function.Surjective Lc := fun q =>
    ⟨(q.1 * a - q.2 * b, q.1 * b + q.2 * a), by
      ext <;> dsimp only [Lc, L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, N] <;>
        (field_simp [h.ne']; ring)⟩
  have hinj : Function.Injective Lc := by
    intro p₁ p₂ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only [Lc, L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk] at h1 h2
    have h1' : p₁.1 * a + p₁.2 * b = p₂.1 * a + p₂.2 * b := by
      have := congrArg (· * N) h1; rwa [div_mul_cancel₀ _ h.ne', div_mul_cancel₀ _ h.ne'] at this
    have h2' : -p₁.1 * b + p₁.2 * a = -p₂.1 * b + p₂.2 * a := by
      have := congrArg (· * N) h2; rwa [div_mul_cancel₀ _ h.ne', div_mul_cancel₀ _ h.ne'] at this
    ext
    · have : (p₁.1 - p₂.1) * N = 0 := by dsimp only [N]; linear_combination a * h1' - b * h2'
      linarith [(mul_eq_zero.mp this).resolve_right h.ne']
    · have : (p₁.2 - p₂.2) * N = 0 := by dsimp only [N]; linear_combination b * h1' + a * h2'
      linarith [(mul_eq_zero.mp this).resolve_right h.ne']
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (μ := MeasureTheory.volume) (s := Set.univ) (f := Lc) (f' := fun _ => Lc)
    MeasurableSet.univ (fun x _ => Lc.hasFDerivAt.hasFDerivWithinAt) hinj.injOn F
  rw [Set.image_univ_of_surjective hsurj, MeasureTheory.setIntegral_univ,
      MeasureTheory.setIntegral_univ] at hcov
  have hdet_c : Lc.det = 1 / N := hdet
  rw [hdet_c, abs_of_pos (div_pos one_pos h)] at hcov
  simp only [smul_eq_mul, MeasureTheory.integral_const_mul] at hcov
  exact hcov.symm

/-- `S₁` integrated line kernel `J(b₁)` in intrinsic `(s, y₁)` coordinates (independent of Bézout `(r₁, s₁)`). -/
noncomputable def smoothLineIntS1 (isHi : Bool) (η δ_ang : ℝ) (k M₀ M₁ : ℕ)
    (z₁ z₂ : GaussianInt) (b₁ : ℝ) : ℝ :=
  let N := (z₁.norm : ℝ)
  let S_max := Real.sqrt (2 * (M₁ : ℝ) * N)
  let y₁ := (4 ^ k : ℝ) * (max 0 b₁) ^ 2
  (1 / N) * ∫ s in (-S_max)..S_max,
    smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂
      ((s * (z₁.re : ℝ) + y₁ * (z₁.im : ℝ)) / N, (-s * (z₁.im : ℝ) + y₁ * (z₁.re : ℝ)) / N) *
      (2 * (4 ^ k : ℝ) * max 0 b₁)

/-- Exact equality of `∫ b₁ in 0..B_max, smoothLineIntS1 ... b₁` and the 2D integral `∫∫ smoothKernel`. -/
lemma integral_smoothLineIntS1_eq_2d (isHi : Bool) {η δ_ang : ℝ}
    (hδ : 0 < δ_ang) (_hδ4 : δ_ang ≤ 1 / 4) (hη : 0 < η) (hη4 : η ≤ δ_ang / 4)
    {k M₀ M₁ : ℕ} (hM₀ : 4 ≤ M₀) (hM₀₁ : M₀ ≤ M₁)
    {z₁ z₂ : GaussianInt} (hz₁ : 0 < z₁.norm) (hz₂ : 0 < z₂.norm) :
    let R := Real.sqrt (2 * (M₁ : ℝ))
    let B_max := Real.sqrt (Real.sqrt (2 * (M₁ : ℝ) * (z₁.norm : ℝ)) / (4 ^ k : ℝ))
    (∫ b₁ in (0 : ℝ)..B_max, smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ b₁) =
      ∫ x in (-R)..R, ∫ y in (-R)..R, smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂ (x, y) := by
  intro R B_max
  set F := smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂
  set N := (z₁.norm : ℝ)
  set S_max := Real.sqrt (2 * (M₁ : ℝ) * N)
  have hN_pos : 0 < N := by dsimp only [N]; exact_mod_cast hz₁
  have hM₁p : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hS_pos : 0 < S_max := Real.sqrt_pos.mpr (by positivity)
  have hB_nn : 0 ≤ B_max := Real.sqrt_nonneg _
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hF_cont : Continuous F := smoothKernel_continuous isHi hη hδ (by omega) hM₀₁ hz₁ hz₂
  have hN_eq : (z₁.re : ℝ) ^ 2 + (z₁.im : ℝ) ^ 2 = N := by
    dsimp only [N]; rw [gnorm_eq]; push_cast; rfl
  let φ : ℝ × ℝ → ℝ × ℝ := fun p =>
    ((p.1 * (z₁.re : ℝ) + p.2 * (z₁.im : ℝ)) / N, (-p.1 * (z₁.im : ℝ) + p.2 * (z₁.re : ℝ)) / N)
  have hφ_cont : Continuous φ :=
    (((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)).div_const _).prodMk
      ((((continuous_fst.neg).mul continuous_const).add (continuous_snd.mul continuous_const)).div_const _)
  -- Step 1: On `b₁ ∈ [0, B_max]`, `max 0 b₁ = b₁`; pull `1 / N` out and swap `b₁` and `s`
  have hcongr_b : (∫ b₁ in (0 : ℝ)..B_max, smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ b₁) =
      (1 / N) * ∫ b₁ in (0 : ℝ)..B_max, ∫ s in (-S_max)..S_max,
        F (φ (s, (4 ^ k : ℝ) * b₁ ^ 2)) * (2 * (4 ^ k : ℝ) * b₁) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun b₁ hb₁ => ?_)
    have hb_nn : 0 ≤ b₁ := (Set.uIcc_of_le hB_nn ▸ hb₁).1
    unfold smoothLineIntS1
    dsimp only [N, S_max, φ]
    rw [max_eq_right hb_nn]
  rw [hcongr_b]
  have hcont_bs : Continuous (fun p : ℝ × ℝ => F (φ (p.2, (4 ^ k : ℝ) * p.1 ^ 2)) * (2 * (4 ^ k : ℝ) * p.1)) :=
    (hF_cont.comp (hφ_cont.comp (continuous_snd.prodMk (continuous_const.mul (continuous_fst.pow 2))))).mul
      (continuous_const.mul continuous_fst)
  have hint_rect : MeasureTheory.IntegrableOn
      (fun p : ℝ × ℝ => F (φ (p.2, (4 ^ k : ℝ) * p.1 ^ 2)) * (2 * (4 ^ k : ℝ) * p.1))
      (Set.Ioc 0 B_max ×ˢ Set.Ioc (-S_max) S_max) (MeasureTheory.volume.prod MeasureTheory.volume) :=
    (hcont_bs.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hswap : (∫ b₁ in (0 : ℝ)..B_max, ∫ s in (-S_max)..S_max,
        F (φ (s, (4 ^ k : ℝ) * b₁ ^ 2)) * (2 * (4 ^ k : ℝ) * b₁)) =
      ∫ s in (-S_max)..S_max, ∫ b₁ in (0 : ℝ)..B_max,
        F (φ (s, (4 ^ k : ℝ) * b₁ ^ 2)) * (2 * (4 ^ k : ℝ) * b₁) := by
    simp_rw [intervalIntegral.integral_of_le hB_nn,
      intervalIntegral.integral_of_le (by linarith : -S_max ≤ S_max)]
    exact MeasureTheory.integral_integral_swap (by
      rwa [MeasureTheory.Measure.prod_restrict] :
        MeasureTheory.Integrable (fun p : ℝ × ℝ => F (φ (p.2, (4 ^ k : ℝ) * p.1 ^ 2)) * (2 * (4 ^ k : ℝ) * p.1))
          ((MeasureTheory.volume.restrict (Set.Ioc 0 B_max)).prod (MeasureTheory.volume.restrict (Set.Ioc (-S_max) S_max))))
  rw [hswap]
  -- Step 2: Inner substitution `y₁ = 4 ^ k * b₁ ^ 2` maps `[0, B_max]` to `[0, S_max]`!
  have hinner_sub : ∀ s : ℝ,
      (∫ b₁ in (0 : ℝ)..B_max, F (φ (s, (4 ^ k : ℝ) * b₁ ^ 2)) * (2 * (4 ^ k : ℝ) * b₁)) =
      ∫ y₁ in (0 : ℝ)..S_max, F (φ (s, y₁)) := by
    intro s
    let g : ℝ → ℝ := fun b₁ => (4 ^ k : ℝ) * b₁ ^ 2
    let g' : ℝ → ℝ := fun b₁ => 2 * (4 ^ k : ℝ) * b₁
    have hderiv : ∀ b₁ ∈ Set.uIcc (0 : ℝ) B_max, HasDerivAt g (g' b₁) b₁ := fun b₁ _ => by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * b₁ ^ 1) b₁ := hasDerivAt_pow 2 b₁
      convert h1.const_mul (4 ^ k : ℝ) using 1; dsimp only [g']; ring
    have hg'_cont : ContinuousOn g' (Set.uIcc (0 : ℝ) B_max) :=
      (continuous_const.mul continuous_id).continuousOn
    have hf_cont : Continuous (fun y₁ : ℝ => F (φ (s, y₁))) :=
      hF_cont.comp (hφ_cont.comp (continuous_const.prodMk continuous_id))
    have hsub := intervalIntegral.integral_comp_mul_deriv hderiv hg'_cont hf_cont
    have hg0 : g 0 = 0 := by dsimp only [g]; ring
    have hgB : g B_max = S_max := by
      dsimp only [g, B_max]
      rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]
    simpa only [Function.comp_apply, g, g', hg0, hgB] using hsub
  simp_rw [hinner_sub]
  -- Step 3: `F (φ (s, y₁)) = 0` for all `y₁ ≤ 0`, so extend `[0, S_max]` to `[-S_max, S_max]`!
  have hzero_neg : ∀ (s y₁ : ℝ), y₁ ≤ 0 → F (φ (s, y₁)) = 0 := by
    intro s y₁ hy₁
    dsimp only [F]; unfold smoothKernel; dsimp only [φ]
    have him1 : ((s * (z₁.re : ℝ) + y₁ * (z₁.im : ℝ)) / N) * (z₁.im : ℝ) +
        ((-s * (z₁.im : ℝ) + y₁ * (z₁.re : ℝ)) / N) * (z₁.re : ℝ) = y₁ := by
      have : ((s * (z₁.re : ℝ) + y₁ * (z₁.im : ℝ)) * (z₁.im : ℝ) +
              (-s * (z₁.im : ℝ) + y₁ * (z₁.re : ℝ)) * (z₁.re : ℝ)) =
              y₁ * ((z₁.re : ℝ) ^ 2 + (z₁.im : ℝ) ^ 2) := by ring
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, this, hN_eq, mul_div_cancel_right₀ _ hN_pos.ne']
    rw [him1]
    have hs1_nonpos : y₁ / (Real.sqrt (max ((M₀ : ℝ) / 4) (((s * (z₁.re : ℝ) + y₁ * (z₁.im : ℝ)) / N) ^ 2 +
        ((-s * (z₁.im : ℝ) + y₁ * (z₁.re : ℝ)) / N) ^ 2)) * Real.sqrt (z₁.norm : ℝ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hy₁ (by positivity)
    have hang0 : angBumpCS isHi η δ_ang
        (((s * (z₁.re : ℝ) + y₁ * (z₁.im : ℝ)) / N * (z₁.re : ℝ) -
          (-s * (z₁.im : ℝ) + y₁ * (z₁.re : ℝ)) / N * (z₁.im : ℝ)) /
          (Real.sqrt (max ((M₀ : ℝ) / 4) (((s * (z₁.re : ℝ) + y₁ * (z₁.im : ℝ)) / N) ^ 2 +
            ((-s * (z₁.im : ℝ) + y₁ * (z₁.re : ℝ)) / N) ^ 2)) * Real.sqrt (z₁.norm : ℝ)))
        (y₁ / (Real.sqrt (max ((M₀ : ℝ) / 4) (((s * (z₁.re : ℝ) + y₁ * (z₁.im : ℝ)) / N) ^ 2 +
            ((-s * (z₁.im : ℝ) + y₁ * (z₁.re : ℝ)) / N) ^ 2)) * Real.sqrt (z₁.norm : ℝ))) = 0 := by
      unfold angBumpCS
      cases isHi
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hs0 : smoothStep ((y₁ / (Real.sqrt (max ((M₀ : ℝ) / 4) (((s * (z₁.re : ℝ) + y₁ * (z₁.im : ℝ)) / N) ^ 2 +
            ((-s * (z₁.im : ℝ) + y₁ * (z₁.re : ℝ)) / N) ^ 2)) * Real.sqrt (z₁.norm : ℝ)) - δ_ang) / η) = 0 :=
          smoothStep_eq_zero_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith [hs1_nonpos, hδ]) hη.le)
        rw [hs0, mul_zero]
      · simp only [↓reduceIte]
        have hs0 : smoothStep ((y₁ / (Real.sqrt (max ((M₀ : ℝ) / 4) (((s * (z₁.re : ℝ) + y₁ * (z₁.im : ℝ)) / N) ^ 2 +
            ((-s * (z₁.im : ℝ) + y₁ * (z₁.re : ℝ)) / N) ^ 2)) * Real.sqrt (z₁.norm : ℝ)) - (δ_ang - η)) / η) = 0 :=
          smoothStep_eq_zero_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith [hs1_nonpos, hδ, hη4]) hη.le)
        rw [hs0, mul_zero]
    rw [hang0]; simp
  have hext_y : ∀ s : ℝ, (∫ y₁ in (0 : ℝ)..S_max, F (φ (s, y₁))) =
      ∫ y₁ in (-S_max)..S_max, F (φ (s, y₁)) := by
    intro s
    have hcont_y : Continuous (fun y₁ => F (φ (s, y₁))) :=
      hF_cont.comp (hφ_cont.comp (continuous_const.prodMk continuous_id))
    have hzero_int : (∫ y₁ in (-S_max)..(0 : ℝ), F (φ (s, y₁))) = 0 := by
      have h1 : (∫ y₁ in (-S_max)..(0 : ℝ), F (φ (s, y₁))) = ∫ _y₁ in (-S_max)..(0 : ℝ), (0 : ℝ) :=
        intervalIntegral.integral_congr (fun y₁ hy₁ =>
          hzero_neg s y₁ (Set.uIcc_of_le (by linarith [hS_pos] : -S_max ≤ 0) ▸ hy₁).2)
      rw [h1, intervalIntegral.integral_zero]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hcont_y.intervalIntegrable (μ := MeasureTheory.volume) (-S_max) 0)
      (hcont_y.intervalIntegrable (μ := MeasureTheory.volume) 0 S_max)
    linarith
  simp_rw [hext_y]
  -- Step 4: Extend `[-S_max, S_max]^2` to `ℝ × ℝ`, apply `integral_2d_ortho_cov`, and restrict to `[-R, R]^2`!
  have hφ_norm : ∀ p : ℝ × ℝ, (φ p).1 ^ 2 + (φ p).2 ^ 2 = (p.1 ^ 2 + p.2 ^ 2) / N := fun p => by
    dsimp only [φ]
    have hnum : (p.1 * (z₁.re : ℝ) + p.2 * (z₁.im : ℝ)) ^ 2 +
        (-p.1 * (z₁.im : ℝ) + p.2 * (z₁.re : ℝ)) ^ 2 =
        (p.1 ^ 2 + p.2 ^ 2) * ((z₁.re : ℝ) ^ 2 + (z₁.im : ℝ) ^ 2) := by ring
    rw [div_pow, div_pow, ← add_div, hnum, hN_eq]; field_simp [hN_pos.ne']
  have hsupp_φ : ∀ p : ℝ × ℝ, S_max ^ 2 < p.1 ^ 2 + p.2 ^ 2 → F (φ p) = 0 := fun p hp => by
    refine smoothKernel_eq_zero_of_norm_gt (by omega) hM₀₁ z₁ z₂ ?_
    rw [hφ_norm p, lt_div_iff₀ hN_pos]
    rwa [Real.sq_sqrt (by positivity : 0 ≤ 2 * (M₁ : ℝ) * N)] at hp
  have hFφ_int : MeasureTheory.Integrable (fun p : ℝ × ℝ => F (φ p))
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
    refine (hF_cont.comp hφ_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (-S_max) S_max ×ˢ Set.Icc (-S_max) S_max))
        (fun p hp => ?_))
    by_contra hnot
    have hgt : S_max < |p.1| ∨ S_max < |p.2| := by
      by_contra hle; push Not at hle; exact hnot ⟨abs_le.mp hle.1, abs_le.mp hle.2⟩
    have hnorm : S_max ^ 2 < p.1 ^ 2 + p.2 ^ 2 := by
      rcases hgt with h1 | h2
      · have : S_max ^ 2 < p.1 ^ 2 := by rw [← sq_abs p.1]; exact pow_lt_pow_left₀ h1 hS_pos.le (by norm_num)
        nlinarith [sq_nonneg p.2]
      · have : S_max ^ 2 < p.2 ^ 2 := by rw [← sq_abs p.2]; exact pow_lt_pow_left₀ h2 hS_pos.le (by norm_num)
        nlinarith [sq_nonneg p.1]
    exact hp (hsupp_φ p hnorm)
  have hbox_φ : (∫ s in (-S_max)..S_max, ∫ y₁ in (-S_max)..S_max, F (φ (s, y₁))) =
      ∫ p : ℝ × ℝ, F (φ p) := by
    have hin : ∀ s : ℝ, (∫ y₁ in (-S_max)..S_max, F (φ (s, y₁))) = ∫ y₁ : ℝ, F (φ (s, y₁)) := fun s => by
      rw [intervalIntegral.integral_of_le (by linarith : -S_max ≤ S_max), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (fun y₁ hy₁ => by
        have hgt : S_max < |y₁| := by by_contra hle; push Not at hle; exact hy₁ (abs_le.mp hle)
        have : S_max ^ 2 < y₁ ^ 2 := by rw [← sq_abs y₁]; exact pow_lt_pow_left₀ hgt hS_pos.le (by norm_num)
        exact hsupp_φ (s, y₁) (by nlinarith [sq_nonneg s]))
    simp_rw [hin]
    rw [intervalIntegral.integral_of_le (by linarith : -S_max ≤ S_max), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hout : (∫ s in Set.Icc (-S_max) S_max, ∫ y₁ : ℝ, F (φ (s, y₁))) =
        ∫ s : ℝ, ∫ y₁ : ℝ, F (φ (s, y₁)) :=
      MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hs => by
        have hgt : S_max < |s| := by by_contra hle; push Not at hle; exact hs (abs_le.mp hle)
        have : S_max ^ 2 < s ^ 2 := by rw [← sq_abs s]; exact pow_lt_pow_left₀ hgt hS_pos.le (by norm_num)
        exact MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall (fun y₁ =>
          hsupp_φ (s, y₁) (by nlinarith [sq_nonneg y₁]))))
    rw [hout, MeasureTheory.Measure.volume_eq_prod ℝ ℝ, MeasureTheory.integral_prod (fun p => F (φ p)) hFφ_int]
  have hF_int : MeasureTheory.Integrable F (MeasureTheory.volume.prod MeasureTheory.volume) := by
    refine hF_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)) (fun p hp => ?_))
    by_contra hnot
    have hgt : R < |p.1| ∨ R < |p.2| := by
      by_contra hle; push Not at hle; exact hnot ⟨abs_le.mp hle.1, abs_le.mp hle.2⟩
    have hnorm : 2 * (M₁ : ℝ) < p.1 ^ 2 + p.2 ^ 2 := by
      have hR2 : R ^ 2 = 2 * (M₁ : ℝ) := Real.sq_sqrt (by positivity)
      rcases hgt with h1 | h2
      · have : R ^ 2 < p.1 ^ 2 := by rw [← sq_abs p.1]; exact pow_lt_pow_left₀ h1 hR_pos.le (by norm_num)
        nlinarith [sq_nonneg p.2]
      · have : R ^ 2 < p.2 ^ 2 := by rw [← sq_abs p.2]; exact pow_lt_pow_left₀ h2 hR_pos.le (by norm_num)
        nlinarith [sq_nonneg p.1]
    exact hp (smoothKernel_eq_zero_of_norm_gt (by omega) hM₀₁ z₁ z₂ hnorm)
  have hbox_F : (∫ x in (-R)..R, ∫ y in (-R)..R, F (x, y)) = ∫ q : ℝ × ℝ, F q := by
    have hin : ∀ x : ℝ, (∫ y in (-R)..R, F (x, y)) = ∫ y : ℝ, F (x, y) := fun x => by
      rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
        have hgt : R < |y| := by by_contra hle; push Not at hle; exact hy (abs_le.mp hle)
        have hR2 : R ^ 2 = 2 * (M₁ : ℝ) := Real.sq_sqrt (by positivity)
        have : R ^ 2 < y ^ 2 := by rw [← sq_abs y]; exact pow_lt_pow_left₀ hgt hR_pos.le (by norm_num)
        exact smoothKernel_eq_zero_of_norm_gt (by omega) hM₀₁ z₁ z₂ (by nlinarith [sq_nonneg x]))
    simp_rw [hin]
    rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hout : (∫ x in Set.Icc (-R) R, ∫ y : ℝ, F (x, y)) = ∫ x : ℝ, ∫ y : ℝ, F (x, y) :=
      MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        have hgt : R < |x| := by by_contra hle; push Not at hle; exact hx (abs_le.mp hle)
        have hR2 : R ^ 2 = 2 * (M₁ : ℝ) := Real.sq_sqrt (by positivity)
        have : R ^ 2 < x ^ 2 := by rw [← sq_abs x]; exact pow_lt_pow_left₀ hgt hR_pos.le (by norm_num)
        exact MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall (fun y =>
          smoothKernel_eq_zero_of_norm_gt (by omega) hM₀₁ z₁ z₂ (by nlinarith [sq_nonneg y]))))
    rw [hout, MeasureTheory.Measure.volume_eq_prod ℝ ℝ, MeasureTheory.integral_prod F hF_int]
  rw [hbox_φ, hbox_F]
  have hcov := integral_2d_ortho_cov (a := (z₁.re : ℝ)) (b := (z₁.im : ℝ)) (by linarith) F
  dsimp only [φ]
  simpa only [hN_eq] using hcov

/-- Global Lipschitz bound on `smoothLineIntS1`:
`|J b₁ - J b₂| ≤ (1000000 * 4 ^ k / (η * δ_ang ^ 2 * D₀)) * |b₁ - b₂|`. -/
lemma smoothLineIntS1_lipschitz (isHi : Bool) {η δ_ang : ℝ}
    (hδ : 0 < δ_ang) (hδ4 : δ_ang ≤ 1 / 4) (hη : 0 < η) (hη4 : η ≤ δ_ang / 4)
    {k M₀ M₁ D₀ D₁ : ℕ} (hM₀ : 4 ≤ M₀) (hM₀₁ : M₀ ≤ M₁) (hM₁2 : M₁ ≤ 2 * M₀)
    (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (hD₁2 : D₁ ≤ 2 * D₀)
    {z₁ z₂ : GaussianInt}
    (hz₁_lo : (D₀ : ℤ) ≤ z₁.norm) (hz₁_hi : z₁.norm ≤ (D₁ : ℤ))
    (hz₂_lo : (D₀ : ℤ) ≤ z₂.norm) (hz₂_hi : z₂.norm ≤ (D₁ : ℤ))
    (b₁ b₂ : ℝ) :
    |smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ b₁ -
      smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ b₂| ≤
      (1000000 * (4 ^ k : ℝ) / (η * δ_ang ^ 2 * (D₀ : ℝ))) * |b₁ - b₂| := by
  set F := smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂
  set N := (z₁.norm : ℝ)
  set S_max := Real.sqrt (2 * (M₁ : ℝ) * N)
  set B_max := Real.sqrt (S_max / (4 ^ k : ℝ))
  set L_b := 1000000 * (4 ^ k : ℝ) / (η * δ_ang ^ 2 * (D₀ : ℝ))
  have hM₀p : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast (by omega : 0 < M₀)
  have hM₁p : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hD₀p : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
  have hN_ge : (D₀ : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hz₁_lo
  have hN_le : N ≤ 2 * (D₀ : ℝ) := by
    have h1 : N ≤ (D₁ : ℝ) := by dsimp only [N]; exact_mod_cast hz₁_hi
    have h2 : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hD₁2
    linarith
  have hN_pos : 0 < N := lt_of_lt_of_le hD₀p hN_ge
  have hS_pos : 0 < S_max := Real.sqrt_pos.mpr (by positivity)
  have hB_pos : 0 < B_max := Real.sqrt_pos.mpr (by positivity)
  have h4kB2 : (4 ^ k : ℝ) * B_max ^ 2 = S_max := by
    dsimp only [B_max]; rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]
  have hF_cont : Continuous F := smoothKernel_continuous isHi hη hδ (by omega) hM₀₁ (by omega) (by omega)
  have hN_eq : (z₁.re : ℝ) ^ 2 + (z₁.im : ℝ) ^ 2 = N := by
    dsimp only [N]; rw [gnorm_eq]; push_cast; rfl
  let φ : ℝ × ℝ → ℝ × ℝ := fun p =>
    ((p.1 * (z₁.re : ℝ) + p.2 * (z₁.im : ℝ)) / N, (-p.1 * (z₁.im : ℝ) + p.2 * (z₁.re : ℝ)) / N)
  have hφ_cont : Continuous φ :=
    (((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)).div_const _).prodMk
      ((((continuous_fst.neg).mul continuous_const).add (continuous_snd.mul continuous_const)).div_const _)
  have hJ_zero_le : ∀ b : ℝ, b ≤ 0 → smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ b = 0 := fun b hb => by
    unfold smoothLineIntS1; rw [max_eq_left hb]; simp
  have hJ_zero_gt : ∀ b : ℝ, B_max < b → smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ b = 0 := fun b hb => by
    unfold smoothLineIntS1
    have hb_pos : 0 < b := lt_trans hB_pos hb
    rw [max_eq_right hb_pos.le]
    have hzero : ∀ s : ℝ, F (φ (s, (4 ^ k : ℝ) * b ^ 2)) = 0 := fun s => by
      refine smoothKernel_eq_zero_of_norm_gt (by omega) hM₀₁ z₁ z₂ ?_
      have hnorm : (φ (s, (4 ^ k : ℝ) * b ^ 2)).1 ^ 2 + (φ (s, (4 ^ k : ℝ) * b ^ 2)).2 ^ 2 =
          (s ^ 2 + ((4 ^ k : ℝ) * b ^ 2) ^ 2) / N := by
        dsimp only [φ]
        have hnum : (s * (z₁.re : ℝ) + (4 ^ k : ℝ) * b ^ 2 * (z₁.im : ℝ)) ^ 2 +
            (-s * (z₁.im : ℝ) + (4 ^ k : ℝ) * b ^ 2 * (z₁.re : ℝ)) ^ 2 =
            (s ^ 2 + ((4 ^ k : ℝ) * b ^ 2) ^ 2) * ((z₁.re : ℝ) ^ 2 + (z₁.im : ℝ) ^ 2) := by ring
        rw [div_pow, div_pow, ← add_div, hnum, hN_eq]; field_simp [hN_pos.ne']
      rw [hnorm, lt_div_iff₀ hN_pos]
      have hlt : S_max < (4 ^ k : ℝ) * b ^ 2 := by
        have h1 : B_max ^ 2 < b ^ 2 := pow_lt_pow_left₀ hb hB_pos.le (by norm_num)
        rw [← h4kB2]; exact mul_lt_mul_of_pos_left h1 (by positivity)
      have hlt2 : S_max ^ 2 < ((4 ^ k : ℝ) * b ^ 2) ^ 2 := pow_lt_pow_left₀ hlt hS_pos.le (by norm_num)
      rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * (M₁ : ℝ) * N)] at hlt2
      linarith [sq_nonneg s]
    dsimp only [F, φ, N, S_max] at hzero ⊢
    simp_rw [hzero, zero_mul, intervalIntegral.integral_zero, mul_zero]
  have hS_over_N : (1 / N) * (2 * S_max) ≤ 4 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by
    have h1 : S_max / N = Real.sqrt (2 * (M₁ : ℝ) / N) := by
      dsimp only [S_max]
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
      have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN_pos.le
      have hne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
      field_simp [hN_pos.ne', hne]; rw [Real.sq_sqrt hN_pos.le]
    have h2 : Real.sqrt (2 * (M₁ : ℝ) / N) ≤ 2 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by
      have ha : 2 * (M₁ : ℝ) / N ≤ 4 * ((M₁ : ℝ) / (D₀ : ℝ)) := by
        have hle : (M₁ : ℝ) / N ≤ (M₁ : ℝ) / (D₀ : ℝ) := div_le_div_of_nonneg_left hM₁p.le hD₀p hN_ge
        linarith [show 2 * (M₁ : ℝ) / N = 2 * ((M₁ : ℝ) / N) by ring, show (0 : ℝ) ≤ (M₁ : ℝ) / (D₀ : ℝ) by positivity]
      exact (Real.sqrt_le_sqrt ha).trans (by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num])
    linarith [show (1 / N) * (2 * S_max) = 2 * (S_max / N) by ring]
  have hηδ2 : η * δ_ang ^ 2 ≤ δ_ang := by
    have h1 : η * δ_ang ≤ 1 :=
      (mul_le_mul hη4 hδ4 hδ.le (by linarith)).trans (by linarith)
    calc η * δ_ang ^ 2 = (η * δ_ang) * δ_ang := by ring
      _ ≤ 1 * δ_ang := mul_le_mul_of_nonneg_right h1 hδ.le
      _ = δ_ang := one_mul _
  have hsqrt_M : Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) / Real.sqrt ((M₀ : ℝ) * (D₀ : ℝ)) ≤ 2 / (D₀ : ℝ) := by
    rw [Real.sqrt_div hM₁p.le, Real.sqrt_mul hM₀p.le]
    have hM12 : Real.sqrt (M₁ : ℝ) ≤ 2 * Real.sqrt (M₀ : ℝ) := by
      have : (M₁ : ℝ) ≤ 4 * (M₀ : ℝ) := by
        have h12 : (M₁ : ℝ) ≤ 2 * (M₀ : ℝ) := by exact_mod_cast hM₁2
        linarith
      exact (Real.sqrt_le_sqrt this).trans (by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num])
    have hneM : Real.sqrt (M₀ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM₀p).ne'
    have hneD : Real.sqrt (D₀ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hD₀p).ne'
    calc Real.sqrt (M₁ : ℝ) / Real.sqrt (D₀ : ℝ) / (Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ))
        ≤ (2 * Real.sqrt (M₀ : ℝ)) / Real.sqrt (D₀ : ℝ) / (Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ)) :=
          div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hM12 (Real.sqrt_nonneg _)) (by positivity)
      _ = 2 / (D₀ : ℝ) := by field_simp [hneM, hneD, hD₀p.ne']; rw [Real.sq_sqrt hD₀p.le]
  have hJ_bd' : ∀ b : ℝ, 0 ≤ smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ b ∧
      smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ b ≤
        128 * (4 ^ k : ℝ) * B_max / (δ_ang * (D₀ : ℝ)) := by
    intro b
    by_cases hle0 : b ≤ 0
    · rw [hJ_zero_le b hle0]; exact ⟨le_rfl, by positivity⟩
    · by_cases hgtB : B_max < b
      · rw [hJ_zero_gt b hgtB]; exact ⟨le_rfl, by positivity⟩
      · push Not at hle0 hgtB
        unfold smoothLineIntS1
        have hnn : 0 ≤ (1 / N) * ∫ s in (-S_max)..S_max,
            F (φ (s, (4 ^ k : ℝ) * (max 0 b) ^ 2)) * (2 * (4 ^ k : ℝ) * max 0 b) :=
          mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith) (fun s _ =>
            mul_nonneg (smoothKernel_nonneg _ _ _ _ _ _ _ _) (by positivity)))
        refine ⟨hnn, ?_⟩
        have hpt_le : ∀ s ∈ Set.Icc (-S_max) S_max,
            F (φ (s, (4 ^ k : ℝ) * (max 0 b) ^ 2)) * (2 * (4 ^ k : ℝ) * max 0 b) ≤
            (8 / (δ_ang * Real.sqrt ((M₀ : ℝ) * (D₀ : ℝ)))) * (2 * (4 ^ k : ℝ) * B_max) := fun s _ => by
          have h1 := smoothKernel_le (isHi := isHi) (η := η) (M₀ := M₀) (M₁ := M₁) (D₀ := D₀) hδ (by omega) hD₀ hz₁_lo hz₂_lo (φ (s, (4 ^ k : ℝ) * (max 0 b) ^ 2))
          have h2 : max 0 b ≤ B_max := max_le hB_pos.le hgtB
          exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity) (by positivity)
        have hcont_s : Continuous (fun s : ℝ => F (φ (s, (4 ^ k : ℝ) * (max 0 b) ^ 2)) * (2 * (4 ^ k : ℝ) * max 0 b)) :=
          (hF_cont.comp (hφ_cont.comp (continuous_id.prodMk continuous_const))).mul continuous_const
        have hint_le := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith : -S_max ≤ S_max)
          (hcont_s.intervalIntegrable (-S_max) S_max) intervalIntegrable_const hpt_le
        rw [intervalIntegral.integral_const, smul_eq_mul, show S_max - -S_max = 2 * S_max by ring] at hint_le
        calc (1 / N) * ∫ s in (-S_max)..S_max, F (φ (s, (4 ^ k : ℝ) * (max 0 b) ^ 2)) * (2 * (4 ^ k : ℝ) * max 0 b)
            ≤ (1 / N) * (2 * S_max * ((8 / (δ_ang * Real.sqrt ((M₀ : ℝ) * (D₀ : ℝ)))) * (2 * (4 ^ k : ℝ) * B_max))) :=
              mul_le_mul_of_nonneg_left hint_le (by positivity)
          _ = ((1 / N) * (2 * S_max)) * ((8 / (δ_ang * Real.sqrt ((M₀ : ℝ) * (D₀ : ℝ)))) * (2 * (4 ^ k : ℝ) * B_max)) := by ring
          _ ≤ (4 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) * ((8 / (δ_ang * Real.sqrt ((M₀ : ℝ) * (D₀ : ℝ)))) * (2 * (4 ^ k : ℝ) * B_max)) :=
              mul_le_mul_of_nonneg_right hS_over_N (by positivity)
          _ = (64 * (4 ^ k : ℝ) * B_max / δ_ang) * (Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) / Real.sqrt ((M₀ : ℝ) * (D₀ : ℝ))) := by ring
          _ ≤ (64 * (4 ^ k : ℝ) * B_max / δ_ang) * (2 / (D₀ : ℝ)) :=
              mul_le_mul_of_nonneg_left hsqrt_M (by positivity)
          _ = 128 * (4 ^ k : ℝ) * B_max / (δ_ang * (D₀ : ℝ)) := by ring
  have hsym : ∀ u v : ℝ, 0 ≤ u → u ≤ B_max →
      |smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ u -
        smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ v| ≤ L_b * |u - v| := by
    intro u v hu0 huB
    by_cases hfar : B_max ≤ |u - v|
    · have h1 := hJ_bd' u
      have h2 := hJ_bd' v
      have hdiff : |smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ u -
          smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ v| ≤
          128 * (4 ^ k : ℝ) * B_max / (δ_ang * (D₀ : ℝ)) := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      have hle : 128 * (4 ^ k : ℝ) * B_max / (δ_ang * (D₀ : ℝ)) ≤ L_b * B_max := by
        dsimp only [L_b]
        rw [div_mul_eq_mul_div]
        refine div_le_div₀ (by positivity)
          (by
            have hp : 0 ≤ (4 ^ k : ℝ) * B_max := by positivity
            linarith [show 128 * (4 ^ k : ℝ) * B_max = 128 * ((4 ^ k : ℝ) * B_max) by ring,
                      show 1000000 * (4 ^ k : ℝ) * B_max = 1000000 * ((4 ^ k : ℝ) * B_max) by ring])
          (by positivity) (mul_le_mul_of_nonneg_right hηδ2 hD₀p.le)
      exact hdiff.trans (hle.trans (mul_le_mul_of_nonneg_left hfar (by positivity)))
    · push Not at hfar
      have hmu : max 0 u = u := max_eq_right hu0
      have hmv_le : max 0 v ≤ 2 * B_max := max_le (by positivity) (by
        have := abs_sub_le_iff.mp hfar.le; linarith)
      have hmdiff : |max 0 u - max 0 v| ≤ |u - v| := by
        rcases le_total 0 v with hv | hv
        · rw [hmu, max_eq_right hv]
        · rw [hmu, max_eq_left hv, sub_zero, abs_of_nonneg hu0]
          exact (by linarith : u ≤ u - v).trans (le_abs_self _)
      have hsq_diff : |(max 0 u) ^ 2 - (max 0 v) ^ 2| ≤ 3 * B_max * |u - v| := by
        rw [show (max 0 u) ^ 2 - (max 0 v) ^ 2 = (max 0 u + max 0 v) * (max 0 u - max 0 v) by ring,
          abs_mul, abs_of_nonneg (add_nonneg (le_max_left _ _) (le_max_left _ _))]
        exact mul_le_mul (by linarith) hmdiff (abs_nonneg _) (by positivity)
      have hφ_diff : ∀ s : ℝ,
          |(φ (s, (4 ^ k : ℝ) * (max 0 u) ^ 2)).1 - (φ (s, (4 ^ k : ℝ) * (max 0 v) ^ 2)).1| +
          |(φ (s, (4 ^ k : ℝ) * (max 0 u) ^ 2)).2 - (φ (s, (4 ^ k : ℝ) * (max 0 v) ^ 2)).2| ≤
          (6 * (4 ^ k : ℝ) * B_max / Real.sqrt (D₀ : ℝ)) * |u - v| := fun s => by
        dsimp only [φ]
        set dy := (4 ^ k : ℝ) * (max 0 u) ^ 2 - (4 ^ k : ℝ) * (max 0 v) ^ 2
        have hd1 : (s * (z₁.re : ℝ) + (4 ^ k : ℝ) * (max 0 u) ^ 2 * (z₁.im : ℝ)) / N -
            (s * (z₁.re : ℝ) + (4 ^ k : ℝ) * (max 0 v) ^ 2 * (z₁.im : ℝ)) / N =
            dy * ((z₁.im : ℝ) / N) := by dsimp only [dy]; ring
        have hd2 : (-s * (z₁.im : ℝ) + (4 ^ k : ℝ) * (max 0 u) ^ 2 * (z₁.re : ℝ)) / N -
            (-s * (z₁.im : ℝ) + (4 ^ k : ℝ) * (max 0 v) ^ 2 * (z₁.re : ℝ)) / N =
            dy * ((z₁.re : ℝ) / N) := by dsimp only [dy]; ring
        rw [hd1, hd2, abs_mul, abs_mul, abs_div, abs_div, abs_of_pos hN_pos]
        have hre : |(z₁.re : ℝ)| ≤ Real.sqrt N := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by rw [← hN_eq]; linarith [sq_nonneg (z₁.im : ℝ)])
        have him : |(z₁.im : ℝ)| ≤ Real.sqrt N := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by rw [← hN_eq]; linarith [sq_nonneg (z₁.re : ℝ)])
        have hsum_z : |(z₁.im : ℝ)| / N + |(z₁.re : ℝ)| / N ≤ 2 / Real.sqrt (D₀ : ℝ) := by
          have h1 : (|(z₁.im : ℝ)| + |(z₁.re : ℝ)|) / N ≤ (2 * Real.sqrt N) / N :=
            div_le_div_of_nonneg_right (by linarith) hN_pos.le
          have h2 : (2 * Real.sqrt N) / N = 2 / Real.sqrt N := by
            have hne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
            field_simp [hN_pos.ne', hne]; rw [Real.sq_sqrt hN_pos.le]
          have h3 : 2 / Real.sqrt N ≤ 2 / Real.sqrt (D₀ : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hD₀p) (Real.sqrt_le_sqrt hN_ge)
          linarith [add_div |(z₁.im : ℝ)| |(z₁.re : ℝ)| N]
        have hdy_le : |dy| ≤ 3 * (4 ^ k : ℝ) * B_max * |u - v| := by
          have : dy = (4 ^ k : ℝ) * ((max 0 u) ^ 2 - (max 0 v) ^ 2) := by dsimp only [dy]; ring
          rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ k)]
          calc _ ≤ (4 ^ k : ℝ) * (3 * B_max * |u - v|) := mul_le_mul_of_nonneg_left hsq_diff (by positivity)
            _ = _ := by ring
        calc |dy| * (|(z₁.im : ℝ)| / N) + |dy| * (|(z₁.re : ℝ)| / N)
            = |dy| * (|(z₁.im : ℝ)| / N + |(z₁.re : ℝ)| / N) := by ring
          _ ≤ (3 * (4 ^ k : ℝ) * B_max * |u - v|) * (2 / Real.sqrt (D₀ : ℝ)) :=
              mul_le_mul hdy_le hsum_z (by positivity) (by positivity)
          _ = (6 * (4 ^ k : ℝ) * B_max / Real.sqrt (D₀ : ℝ)) * |u - v| := by ring
      have hint_diff_pt : ∀ s : ℝ,
          |F (φ (s, (4 ^ k : ℝ) * (max 0 u) ^ 2)) * (2 * (4 ^ k : ℝ) * max 0 u) -
           F (φ (s, (4 ^ k : ℝ) * (max 0 v) ^ 2)) * (2 * (4 ^ k : ℝ) * max 0 v)| ≤
          ((48000 * (4 ^ k : ℝ) * S_max / (η * δ_ang ^ 2 * (M₀ : ℝ) * (D₀ : ℝ))) +
           (16 * (4 ^ k : ℝ) / (δ_ang * Real.sqrt ((M₀ : ℝ) * (D₀ : ℝ))))) * |u - v| := fun s => by
        set Fu := F (φ (s, (4 ^ k : ℝ) * (max 0 u) ^ 2))
        set Fv := F (φ (s, (4 ^ k : ℝ) * (max 0 v) ^ 2))
        have hsp : Fu * (2 * (4 ^ k : ℝ) * max 0 u) - Fv * (2 * (4 ^ k : ℝ) * max 0 v) =
            (Fu - Fv) * (2 * (4 ^ k : ℝ) * max 0 u) + Fv * (2 * (4 ^ k : ℝ) * (max 0 u - max 0 v)) := by ring
        rw [hsp]
        have h1 : |(Fu - Fv) * (2 * (4 ^ k : ℝ) * max 0 u)| ≤
            (48000 * (4 ^ k : ℝ) * S_max / (η * δ_ang ^ 2 * (M₀ : ℝ) * (D₀ : ℝ))) * |u - v| := by
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (4 ^ k : ℝ) * max 0 u)]
          have hlipF := smoothKernel_lipschitz isHi hδ hδ4 hη hη4 hM₀ hM₀₁ hM₁2 hD₀ hD₀₁ hD₁2
            hz₁_lo hz₁_hi hz₂_lo hz₂_hi
            (φ (s, (4 ^ k : ℝ) * (max 0 u) ^ 2)) (φ (s, (4 ^ k : ℝ) * (max 0 v) ^ 2))
          have hFuFv : |Fu - Fv| ≤
              (4000 / (η * δ_ang ^ 2 * (M₀ : ℝ) * Real.sqrt (D₀ : ℝ))) *
              ((6 * (4 ^ k : ℝ) * B_max / Real.sqrt (D₀ : ℝ)) * |u - v|) :=
            hlipF.trans (mul_le_mul_of_nonneg_left (hφ_diff s) (by positivity))
          have hmu_le : 2 * (4 ^ k : ℝ) * max 0 u ≤ 2 * (4 ^ k : ℝ) * B_max := by
            rw [hmu]; exact mul_le_mul_of_nonneg_left huB (by positivity)
          calc |Fu - Fv| * (2 * (4 ^ k : ℝ) * max 0 u)
              ≤ ((4000 / (η * δ_ang ^ 2 * (M₀ : ℝ) * Real.sqrt (D₀ : ℝ))) *
                  ((6 * (4 ^ k : ℝ) * B_max / Real.sqrt (D₀ : ℝ)) * |u - v|)) *
                (2 * (4 ^ k : ℝ) * B_max) :=
                mul_le_mul hFuFv hmu_le (by positivity) (by positivity)
            _ = (48000 * (4 ^ k : ℝ) * ((4 ^ k : ℝ) * B_max ^ 2) / (η * δ_ang ^ 2 * (M₀ : ℝ) * (Real.sqrt (D₀ : ℝ) ^ 2))) * |u - v| := by ring
            _ = (48000 * (4 ^ k : ℝ) * S_max / (η * δ_ang ^ 2 * (M₀ : ℝ) * (D₀ : ℝ))) * |u - v| := by
                rw [h4kB2, Real.sq_sqrt hD₀p.le]
        have h2 : |Fv * (2 * (4 ^ k : ℝ) * (max 0 u - max 0 v))| ≤
            (16 * (4 ^ k : ℝ) / (δ_ang * Real.sqrt ((M₀ : ℝ) * (D₀ : ℝ)))) * |u - v| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (smoothKernel_nonneg _ _ _ _ _ _ _ _),
            abs_of_pos (by positivity : (0 : ℝ) < 2 * (4 ^ k : ℝ))]
          have hFv_le := smoothKernel_le (isHi := isHi) (η := η) (M₀ := M₀) (M₁ := M₁) (D₀ := D₀) hδ (by omega) hD₀ hz₁_lo hz₂_lo (φ (s, (4 ^ k : ℝ) * (max 0 v) ^ 2))
          calc Fv * (2 * (4 ^ k : ℝ) * |max 0 u - max 0 v|)
              ≤ (8 / (δ_ang * Real.sqrt ((M₀ : ℝ) * (D₀ : ℝ)))) * (2 * (4 ^ k : ℝ) * |u - v|) :=
                mul_le_mul hFv_le (mul_le_mul_of_nonneg_left hmdiff (by positivity)) (by positivity) (by positivity)
            _ = _ := by ring
        calc _ ≤ |(Fu - Fv) * (2 * (4 ^ k : ℝ) * max 0 u)| + |Fv * (2 * (4 ^ k : ℝ) * (max 0 u - max 0 v))| := abs_add_le _ _
          _ ≤ _ := by linarith
      unfold smoothLineIntS1
      dsimp only [N, S_max, F, φ] at hint_diff_pt ⊢
      have hcont_u : Continuous (fun s : ℝ => F (φ (s, (4 ^ k : ℝ) * (max 0 u) ^ 2)) * (2 * (4 ^ k : ℝ) * max 0 u)) :=
        (hF_cont.comp (hφ_cont.comp (continuous_id.prodMk continuous_const))).mul continuous_const
      have hcont_v : Continuous (fun s : ℝ => F (φ (s, (4 ^ k : ℝ) * (max 0 v) ^ 2)) * (2 * (4 ^ k : ℝ) * max 0 v)) :=
        (hF_cont.comp (hφ_cont.comp (continuous_id.prodMk continuous_const))).mul continuous_const
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / N),
          ← intervalIntegral.integral_sub (hcont_u.intervalIntegrable (-S_max) S_max)
            (hcont_v.intervalIntegrable (-S_max) S_max)]
      have hint_abs := intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume) (a := -S_max) (b := S_max) (by linarith)
        (f := fun s => F (φ (s, (4 ^ k : ℝ) * (max 0 u) ^ 2)) * (2 * (4 ^ k : ℝ) * max 0 u) -
                       F (φ (s, (4 ^ k : ℝ) * (max 0 v) ^ 2)) * (2 * (4 ^ k : ℝ) * max 0 v))
      have hint_bd := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith : -S_max ≤ S_max)
        ((hcont_u.sub hcont_v).abs.intervalIntegrable (-S_max) S_max) intervalIntegrable_const
        (fun s _ => hint_diff_pt s)
      rw [intervalIntegral.integral_const, smul_eq_mul, show S_max - -S_max = 2 * S_max by ring] at hint_bd
      have hS2_div : (1 / N) * (2 * S_max) * S_max ≤ 8 * (M₀ : ℝ) := by
        have hsq : S_max * S_max = 2 * (M₁ : ℝ) * N := Real.mul_self_sqrt (by positivity)
        have hrew : (1 / N) * (2 * S_max) * S_max = 4 * (M₁ : ℝ) := by
          calc (1 / N) * (2 * S_max) * S_max = 2 * (S_max * S_max) / N := by ring
            _ = 2 * (2 * (M₁ : ℝ) * N) / N := by rw [hsq]
            _ = 4 * (M₁ : ℝ) := by field_simp [hN_pos.ne']; ring
        have hM12R : (M₁ : ℝ) ≤ 2 * (M₀ : ℝ) := by exact_mod_cast hM₁2
        linarith
      have hterm1 : (1 / N) * (2 * S_max) * (48000 * (4 ^ k : ℝ) * S_max / (η * δ_ang ^ 2 * (M₀ : ℝ) * (D₀ : ℝ))) ≤
          384000 * (4 ^ k : ℝ) / (η * δ_ang ^ 2 * (D₀ : ℝ)) := by
        calc (1 / N) * (2 * S_max) * (48000 * (4 ^ k : ℝ) * S_max / (η * δ_ang ^ 2 * (M₀ : ℝ) * (D₀ : ℝ)))
            = ((1 / N) * (2 * S_max) * S_max) * (48000 * (4 ^ k : ℝ) / (η * δ_ang ^ 2 * (M₀ : ℝ) * (D₀ : ℝ))) := by ring
          _ ≤ (8 * (M₀ : ℝ)) * (48000 * (4 ^ k : ℝ) / (η * δ_ang ^ 2 * (M₀ : ℝ) * (D₀ : ℝ))) :=
              mul_le_mul_of_nonneg_right hS2_div (by positivity)
          _ = 384000 * (4 ^ k : ℝ) / (η * δ_ang ^ 2 * (D₀ : ℝ)) := by
              field_simp [hη.ne', hδ.ne', hM₀p.ne', hD₀p.ne']; ring
      have hterm2 : (1 / N) * (2 * S_max) * (16 * (4 ^ k : ℝ) / (δ_ang * Real.sqrt ((M₀ : ℝ) * (D₀ : ℝ)))) ≤
          128 * (4 ^ k : ℝ) / (η * δ_ang ^ 2 * (D₀ : ℝ)) := by
        calc (1 / N) * (2 * S_max) * (16 * (4 ^ k : ℝ) / (δ_ang * Real.sqrt ((M₀ : ℝ) * (D₀ : ℝ))))
            ≤ (4 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) * (16 * (4 ^ k : ℝ) / (δ_ang * Real.sqrt ((M₀ : ℝ) * (D₀ : ℝ)))) :=
              mul_le_mul_of_nonneg_right hS_over_N (by positivity)
          _ = (64 * (4 ^ k : ℝ) / δ_ang) * (Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) / Real.sqrt ((M₀ : ℝ) * (D₀ : ℝ))) := by ring
          _ ≤ (64 * (4 ^ k : ℝ) / δ_ang) * (2 / (D₀ : ℝ)) := mul_le_mul_of_nonneg_left hsqrt_M (by positivity)
          _ = 128 * (4 ^ k : ℝ) / (δ_ang * (D₀ : ℝ)) := by ring
          _ ≤ 128 * (4 ^ k : ℝ) / (η * δ_ang ^ 2 * (D₀ : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_right hηδ2 hD₀p.le)
      have hcomb : (1 / N) * (2 * S_max * ((48000 * (4 ^ k : ℝ) * S_max / (η * δ_ang ^ 2 * (M₀ : ℝ) * (D₀ : ℝ)) +
          16 * (4 ^ k : ℝ) / (δ_ang * Real.sqrt ((M₀ : ℝ) * (D₀ : ℝ)))) * |u - v|)) ≤ L_b * |u - v| := by
        have hrew : (1 / N) * (2 * S_max * ((48000 * (4 ^ k : ℝ) * S_max / (η * δ_ang ^ 2 * (M₀ : ℝ) * (D₀ : ℝ)) +
            16 * (4 ^ k : ℝ) / (δ_ang * Real.sqrt ((M₀ : ℝ) * (D₀ : ℝ)))) * |u - v|)) =
            ((1 / N) * (2 * S_max) * (48000 * (4 ^ k : ℝ) * S_max / (η * δ_ang ^ 2 * (M₀ : ℝ) * (D₀ : ℝ))) +
             (1 / N) * (2 * S_max) * (16 * (4 ^ k : ℝ) / (δ_ang * Real.sqrt ((M₀ : ℝ) * (D₀ : ℝ))))) * |u - v| := by ring
        rw [hrew]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        dsimp only [L_b]
        have hsum : 384000 * (4 ^ k : ℝ) / (η * δ_ang ^ 2 * (D₀ : ℝ)) +
            128 * (4 ^ k : ℝ) / (η * δ_ang ^ 2 * (D₀ : ℝ)) =
            384128 * (4 ^ k : ℝ) / (η * δ_ang ^ 2 * (D₀ : ℝ)) := by ring
        have hpos : 0 ≤ (4 ^ k : ℝ) / (η * δ_ang ^ 2 * (D₀ : ℝ)) := by positivity
        linarith [show 384128 * (4 ^ k : ℝ) / (η * δ_ang ^ 2 * (D₀ : ℝ)) =
            384128 * ((4 ^ k : ℝ) / (η * δ_ang ^ 2 * (D₀ : ℝ))) by ring,
          show 1000000 * (4 ^ k : ℝ) / (η * δ_ang ^ 2 * (D₀ : ℝ)) =
            1000000 * ((4 ^ k : ℝ) / (η * δ_ang ^ 2 * (D₀ : ℝ))) by ring]
      exact (mul_le_mul_of_nonneg_left (hint_abs.trans hint_bd) (by positivity)).trans hcomb
  by_cases h1 : 0 ≤ b₁ ∧ b₁ ≤ B_max
  · exact hsym b₁ b₂ h1.1 h1.2
  · by_cases h2 : 0 ≤ b₂ ∧ b₂ ≤ B_max
    · rw [abs_sub_comm, abs_sub_comm b₁ b₂]
      exact hsym b₂ b₁ h2.1 h2.2
    · have hz1 : smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ b₁ = 0 := by
        rcases not_and_or.mp h1 with h | h
        · exact hJ_zero_le b₁ (le_of_not_ge h)
        · exact hJ_zero_gt b₁ (lt_of_not_ge h)
      have hz2 : smoothLineIntS1 isHi η δ_ang k M₀ M₁ z₁ z₂ b₂ = 0 := by
        rcases not_and_or.mp h2 with h | h
        · exact hJ_zero_le b₂ (le_of_not_ge h)
        · exact hJ_zero_gt b₂ (lt_of_not_ge h)
      rw [hz1, hz2, sub_self, abs_zero]; positivity


end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
