import Mathlib

namespace F3ChowlaRetainedMatrix

open Finset BigOperators

/-- Conjunct 1a: Complex Schur 2→2 operator norm test. -/
theorem schur_test (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℂ) (R₁ R₂ : ℝ)
    (hR₁_nonneg : 0 ≤ R₁) (_hR₂_nonneg : 0 ≤ R₂)
    (hrow : ∀ r : Fin m, (Finset.univ : Finset (Fin n)).sum (fun s => ‖A r s‖) ≤ R₁)
    (hcol : ∀ s : Fin n, (Finset.univ : Finset (Fin m)).sum (fun r => ‖A r s‖) ≤ R₂)
    (v : Fin n → ℂ) :
    (Finset.univ : Finset (Fin m)).sum
      (fun r => ‖(Finset.univ : Finset (Fin n)).sum (fun s => A r s * v s)‖ ^ 2) ≤
    R₁ * R₂ * (Finset.univ : Finset (Fin n)).sum (fun s => ‖v s‖ ^ 2) := by
  have hrow_step : ∀ r : Fin m,
      ‖∑ s : Fin n, A r s * v s‖ ^ 2 ≤ R₁ * ∑ s : Fin n, ‖A r s‖ * ‖v s‖ ^ 2 := by
    intro r
    have htri : ‖∑ s : Fin n, A r s * v s‖ ≤
        ∑ s : Fin n, Real.sqrt ‖A r s‖ * (Real.sqrt ‖A r s‖ * ‖v s‖) := by
      calc ‖∑ s : Fin n, A r s * v s‖
          ≤ ∑ s : Fin n, ‖A r s * v s‖ := norm_sum_le _ _
        _ = ∑ s : Fin n, ‖A r s‖ * ‖v s‖ := by
            refine Finset.sum_congr rfl fun s _ => norm_mul _ _
        _ = ∑ s : Fin n, Real.sqrt ‖A r s‖ * (Real.sqrt ‖A r s‖ * ‖v s‖) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
    have hsq : ‖∑ s : Fin n, A r s * v s‖ ^ 2 ≤
        (∑ s : Fin n, Real.sqrt ‖A r s‖ * (Real.sqrt ‖A r s‖ * ‖v s‖)) ^ 2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun s => Real.sqrt ‖A r s‖) (fun s => Real.sqrt ‖A r s‖ * ‖v s‖)
    have h1 : ∑ s : Fin n, (Real.sqrt ‖A r s‖) ^ 2 = ∑ s : Fin n, ‖A r s‖ :=
      Finset.sum_congr rfl fun s _ => Real.sq_sqrt (norm_nonneg _)
    have h2 : ∑ s : Fin n, (Real.sqrt ‖A r s‖ * ‖v s‖) ^ 2 =
        ∑ s : Fin n, ‖A r s‖ * ‖v s‖ ^ 2 :=
      Finset.sum_congr rfl fun s _ => by rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
    have hsum_nonneg : 0 ≤ ∑ s : Fin n, ‖A r s‖ * ‖v s‖ ^ 2 :=
      Finset.sum_nonneg fun s _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)
    calc ‖∑ s : Fin n, A r s * v s‖ ^ 2
        ≤ (∑ s : Fin n, Real.sqrt ‖A r s‖ * (Real.sqrt ‖A r s‖ * ‖v s‖)) ^ 2 := hsq
      _ ≤ (∑ s : Fin n, (Real.sqrt ‖A r s‖) ^ 2) *
            (∑ s : Fin n, (Real.sqrt ‖A r s‖ * ‖v s‖) ^ 2) := hcs
      _ = (∑ s : Fin n, ‖A r s‖) * (∑ s : Fin n, ‖A r s‖ * ‖v s‖ ^ 2) := by rw [h1, h2]
      _ ≤ R₁ * ∑ s : Fin n, ‖A r s‖ * ‖v s‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (hrow r) hsum_nonneg
  calc ∑ r : Fin m, ‖∑ s : Fin n, A r s * v s‖ ^ 2
      ≤ ∑ r : Fin m, R₁ * ∑ s : Fin n, ‖A r s‖ * ‖v s‖ ^ 2 :=
          Finset.sum_le_sum fun r _ => hrow_step r
    _ = R₁ * ∑ r : Fin m, ∑ s : Fin n, ‖A r s‖ * ‖v s‖ ^ 2 := by rw [← Finset.mul_sum]
    _ = R₁ * ∑ s : Fin n, ∑ r : Fin m, ‖A r s‖ * ‖v s‖ ^ 2 := by rw [Finset.sum_comm]
    _ = R₁ * ∑ s : Fin n, (∑ r : Fin m, ‖A r s‖) * ‖v s‖ ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun s _ => by rw [← Finset.sum_mul]
    _ ≤ R₁ * ∑ s : Fin n, R₂ * ‖v s‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ hR₁_nonneg
          exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hcol s) (sq_nonneg _)
    _ = R₁ * R₂ * ∑ s : Fin n, ‖v s‖ ^ 2 := by rw [← Finset.mul_sum, mul_assoc]

/-- Finset-indexed corollary of the Schur 2→2 test. -/
theorem schur_test_finset {α : Type*} [DecidableEq α] (S : Finset α)
    (A : α → α → ℂ) (R₁ R₂ : ℝ)
    (hR₁_nonneg : 0 ≤ R₁) (hR₂_nonneg : 0 ≤ R₂)
    (hrow : ∀ r ∈ S, S.sum (fun s => ‖A r s‖) ≤ R₁)
    (hcol : ∀ s ∈ S, S.sum (fun r => ‖A r s‖) ≤ R₂)
    (v : α → ℂ) :
    S.sum (fun r => ‖S.sum (fun s => A r s * v s)‖ ^ 2) ≤
      R₁ * R₂ * S.sum (fun s => ‖v s‖ ^ 2) := by
  let e : Fin S.card ≃ {x // x ∈ S} := S.equivFin.symm
  let M : Matrix (Fin S.card) (Fin S.card) ℂ := fun i j => A (e i).1 (e j).1
  let w : Fin S.card → ℂ := fun j => v (e j).1
  have hsum_eqR : ∀ (f : α → ℝ), S.sum f = ∑ i : Fin S.card, f (e i).1 := fun f => by
    rw [← Finset.sum_attach S f]
    exact (Equiv.sum_comp e (fun x : {x // x ∈ S} => f x.1)).symm
  have hsum_eqC : ∀ (f : α → ℂ), S.sum f = ∑ i : Fin S.card, f (e i).1 := fun f => by
    rw [← Finset.sum_attach S f]
    exact (Equiv.sum_comp e (fun x : {x // x ∈ S} => f x.1)).symm
  have hrow' : ∀ i : Fin S.card, ∑ j : Fin S.card, ‖M i j‖ ≤ R₁ := by
    intro i
    simpa only [M, ← hsum_eqR (fun s => ‖A (e i).1 s‖)] using hrow (e i).1 (e i).2
  have hcol' : ∀ j : Fin S.card, ∑ i : Fin S.card, ‖M i j‖ ≤ R₂ := by
    intro j
    simpa only [M, ← hsum_eqR (fun r => ‖A r (e j).1‖)] using hcol (e j).1 (e j).2
  have hschur := schur_test S.card S.card M R₁ R₂ hR₁_nonneg hR₂_nonneg hrow' hcol' w
  have hlhs : S.sum (fun r => ‖S.sum (fun s => A r s * v s)‖ ^ 2) =
      ∑ i : Fin S.card, ‖∑ j : Fin S.card, M i j * w j‖ ^ 2 := by
    rw [hsum_eqR (fun r => ‖S.sum (fun s => A r s * v s)‖ ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsum_eqC (fun s => A (e i).1 s * v s)]
  have hrhs : S.sum (fun s => ‖v s‖ ^ 2) = ∑ j : Fin S.card, ‖w j‖ ^ 2 :=
    hsum_eqR (fun s => ‖v s‖ ^ 2)
  rw [hlhs, hrhs]
  exact hschur

/-- Conjunct 1b: Retained-stratum exponent budget. -/
theorem exponent_budget (l I_max : ℕ) (δ' η : ℝ)
    (hδ'0 : 0 < δ') (_hδ'1 : δ' < 1) (_hη0 : 0 ≤ η)
    (hη : (1 + δ') * η ≤ δ' / 2)
    (hI : (I_max : ℝ) ≤ η * (l : ℝ)) :
    ∀ i ∈ Finset.range (I_max + 1),
      2 * (i : ℝ) + (1 - δ') * ((l : ℝ) - (i : ℝ)) ≤ (1 - δ' / 2) * (l : ℝ) := by
  intro i hi
  have hi_le : i ≤ I_max := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hi_real : (i : ℝ) ≤ η * (l : ℝ) := le_trans (by exact_mod_cast hi_le) hI
  have hl_nonneg : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
  nlinarith

/-- Conjunct 2: Gram and dual Bessel inequalities for almost-orthogonal vectors. -/
theorem gram_bessel (N_pts K : ℕ) (u : Fin K → Fin N_pts → ℂ) (v : Fin N_pts → ℂ)
    (z : Fin K → ℂ) (ε_off : ℝ)
    (hN : 1 ≤ N_pts) (hK : 1 ≤ K) (hε : 0 ≤ ε_off) :
    let ip : (Fin N_pts → ℂ) → (Fin N_pts → ℂ) → ℂ :=
      fun f g => ((N_pts : ℂ)⁻¹) *
        (Finset.univ : Finset (Fin N_pts)).sum (fun x => starRingEnd ℂ (f x) * g x)
    let normSq : (Fin N_pts → ℂ) → ℝ :=
      fun f => ((N_pts : ℝ)⁻¹) *
        (Finset.univ : Finset (Fin N_pts)).sum (fun x => ‖f x‖ ^ 2)
    (∀ j : Fin K, normSq (u j) ≤ 1) →
    (∀ i j : Fin K, i ≠ j → ‖ip (u i) (u j)‖ ≤ ε_off) →
    normSq (fun x => (Finset.univ : Finset (Fin K)).sum (fun j => z j * u j x)) ≤
      (1 + ((K : ℝ) - 1) * ε_off) *
        (Finset.univ : Finset (Fin K)).sum (fun j => ‖z j‖ ^ 2) ∧
    ((K : ℝ)⁻¹) * (Finset.univ : Finset (Fin K)).sum (fun j => ‖ip v (u j)‖ ^ 2) ≤
      (((K : ℝ)⁻¹) + ε_off) * normSq v := by
  intro ip normSq hdiag hoff
  have hN_pos : (0 : ℝ) < (N_pts : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  have h_star_mul : ∀ a : ℂ, starRingEnd ℂ a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    intro a
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h_ip_self : ∀ f : Fin N_pts → ℂ, ip f f = ((normSq f : ℝ) : ℂ) := by
    intro f
    simp only [ip, normSq, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => h_star_mul (f x)
  have h_normSq_nonneg : ∀ f : Fin N_pts → ℂ, 0 ≤ normSq f := by
    intro f
    exact mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun x _ => sq_nonneg _)
  -- General Gram bound for any coefficient vector c : Fin K → ℂ
  have hgram : ∀ c : Fin K → ℂ,
      normSq (fun x => ∑ j : Fin K, c j * u j x) ≤
        (1 + ((K : ℝ) - 1) * ε_off) * ∑ j : Fin K, ‖c j‖ ^ 2 := by
    intro c
    let w : Fin N_pts → ℂ := fun x => ∑ j : Fin K, c j * u j x
    have hexpand : ip w w =
        ∑ i : Fin K, ∑ j : Fin K, starRingEnd ℂ (c i) * c j * ip (u i) (u j) := by
      simp only [ip, w]
      calc ((N_pts : ℂ)⁻¹) * ∑ x : Fin N_pts,
            starRingEnd ℂ (∑ i : Fin K, c i * u i x) * (∑ j : Fin K, c j * u j x)
          = ((N_pts : ℂ)⁻¹) * ∑ x : Fin N_pts,
              ∑ i : Fin K, ∑ j : Fin K,
                (starRingEnd ℂ (c i) * c j) * (starRingEnd ℂ (u i x) * u j x) := by
            congr 1
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_mul]
            ring
        _ = ∑ i : Fin K, ∑ j : Fin K,
              starRingEnd ℂ (c i) * c j *
                (((N_pts : ℂ)⁻¹) * ∑ x : Fin N_pts, starRingEnd ℂ (u i x) * u j x) := by
            rw [Finset.sum_comm]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.mul_sum]
            ring
    have hre : normSq w =
        ∑ i : Fin K, ∑ j : Fin K, (starRingEnd ℂ (c i) * c j * ip (u i) (u j)).re := by
      have h1 : (ip w w).re = normSq w := by rw [h_ip_self w, Complex.ofReal_re]
      rw [← h1, hexpand]
      simp only [Complex.re_sum]
    have hsplit : normSq w =
        (∑ i : Fin K, (starRingEnd ℂ (c i) * c i * ip (u i) (u i)).re) +
        (∑ i : Fin K, ∑ j ∈ (Finset.univ : Finset (Fin K)).erase i,
          (starRingEnd ℂ (c i) * c j * ip (u i) (u j)).re) := by
      rw [hre, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hdiag_part : ∑ i : Fin K, (starRingEnd ℂ (c i) * c i * ip (u i) (u i)).re ≤
        ∑ i : Fin K, ‖c i‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [h_star_mul (c i), h_ip_self (u i), ← Complex.ofReal_mul, Complex.ofReal_re]
      calc ‖c i‖ ^ 2 * normSq (u i) ≤ ‖c i‖ ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left (hdiag i) (sq_nonneg _)
        _ = ‖c i‖ ^ 2 := mul_one _
    have hoff_part : ∑ i : Fin K, ∑ j ∈ (Finset.univ : Finset (Fin K)).erase i,
        (starRingEnd ℂ (c i) * c j * ip (u i) (u j)).re ≤
        ((K : ℝ) - 1) * ε_off * ∑ i : Fin K, ‖c i‖ ^ 2 := by
      have hstep1 : ∑ i : Fin K, ∑ j ∈ (Finset.univ : Finset (Fin K)).erase i,
          (starRingEnd ℂ (c i) * c j * ip (u i) (u j)).re ≤
          ∑ i : Fin K, ∑ j ∈ (Finset.univ : Finset (Fin K)).erase i,
            ε_off * ((‖c i‖ ^ 2 + ‖c j‖ ^ 2) / 2) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
        have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        have hre_le : (starRingEnd ℂ (c i) * c j * ip (u i) (u j)).re ≤
            ‖starRingEnd ℂ (c i) * c j * ip (u i) (u j)‖ := Complex.re_le_norm _
        have hnorm_eq : ‖starRingEnd ℂ (c i) * c j * ip (u i) (u j)‖ =
            ‖c i‖ * ‖c j‖ * ‖ip (u i) (u j)‖ := by
          rw [norm_mul, norm_mul, Complex.norm_conj]
        have hamgm : ‖c i‖ * ‖c j‖ ≤ (‖c i‖ ^ 2 + ‖c j‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖c i‖ - ‖c j‖)]
        calc (starRingEnd ℂ (c i) * c j * ip (u i) (u j)).re
            ≤ ‖c i‖ * ‖c j‖ * ‖ip (u i) (u j)‖ := by rw [← hnorm_eq]; exact hre_le
          _ ≤ ‖c i‖ * ‖c j‖ * ε_off :=
                mul_le_mul_of_nonneg_left (hoff i j hne) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = ε_off * (‖c i‖ * ‖c j‖) := mul_comm _ _
          _ ≤ ε_off * ((‖c i‖ ^ 2 + ‖c j‖ ^ 2) / 2) := mul_le_mul_of_nonneg_left hamgm hε
      have hcard : ∀ i : Fin K,
          (((Finset.univ : Finset (Fin K)).erase i).card : ℝ) = (K : ℝ) - 1 := by
        intro i
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        rw [Nat.cast_sub hK, Nat.cast_one]
      have hsum_symm : ∑ i : Fin K, ∑ j ∈ (Finset.univ : Finset (Fin K)).erase i, ‖c j‖ ^ 2 =
          ∑ i : Fin K, ∑ j ∈ (Finset.univ : Finset (Fin K)).erase i, ‖c i‖ ^ 2 := by
        have hite : ∀ f : Fin K → Fin K → ℝ,
            ∑ i : Fin K, ∑ j ∈ (Finset.univ : Finset (Fin K)).erase i, f i j =
            ∑ i : Fin K, ∑ j : Fin K, if j = i then 0 else f i j := by
          intro f
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.add_sum_erase Finset.univ (fun j => if j = i then (0 : ℝ) else f i j)
            (Finset.mem_univ i)]
          simp only [ite_true, zero_add]
          refine Finset.sum_congr rfl fun j hj => ?_
          simp [Finset.ne_of_mem_erase hj]
        rw [hite (fun _ j => ‖c j‖ ^ 2), hite (fun i _ => ‖c i‖ ^ 2), Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i = j
        · subst h; simp
        · simp [h, Ne.symm h]
      have hsum_ci : ∑ i : Fin K, ∑ j ∈ (Finset.univ : Finset (Fin K)).erase i, ‖c i‖ ^ 2 =
          ((K : ℝ) - 1) * ∑ i : Fin K, ‖c i‖ ^ 2 := by
        calc ∑ i : Fin K, ∑ j ∈ (Finset.univ : Finset (Fin K)).erase i, ‖c i‖ ^ 2
            = ∑ i : Fin K, (((Finset.univ : Finset (Fin K)).erase i).card : ℝ) * ‖c i‖ ^ 2 := by
                refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_const, nsmul_eq_mul]
          _ = ∑ i : Fin K, ((K : ℝ) - 1) * ‖c i‖ ^ 2 :=
                Finset.sum_congr rfl fun i _ => by rw [hcard i]
          _ = ((K : ℝ) - 1) * ∑ i : Fin K, ‖c i‖ ^ 2 := by rw [← Finset.mul_sum]
      calc ∑ i : Fin K, ∑ j ∈ (Finset.univ : Finset (Fin K)).erase i,
            (starRingEnd ℂ (c i) * c j * ip (u i) (u j)).re
          ≤ ∑ i : Fin K, ∑ j ∈ (Finset.univ : Finset (Fin K)).erase i,
              ε_off * ((‖c i‖ ^ 2 + ‖c j‖ ^ 2) / 2) := hstep1
        _ = (ε_off / 2) *
              ((∑ i : Fin K, ∑ j ∈ (Finset.univ : Finset (Fin K)).erase i, ‖c i‖ ^ 2) +
               (∑ i : Fin K, ∑ j ∈ (Finset.univ : Finset (Fin K)).erase i, ‖c j‖ ^ 2)) := by
              rw [← Finset.sum_add_distrib, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_add_distrib, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = ((K : ℝ) - 1) * ε_off * ∑ i : Fin K, ‖c i‖ ^ 2 := by
              rw [hsum_symm, hsum_ci]
              ring
    rw [hsplit]
    linarith
  refine ⟨hgram z, ?_⟩
  -- Part 2b: Dual Bessel bound by choosing c j := starRingEnd ℂ (ip v (u j))
  let c : Fin K → ℂ := fun j => starRingEnd ℂ (ip v (u j))
  let w : Fin N_pts → ℂ := fun x => ∑ j : Fin K, c j * u j x
  let S : ℝ := ∑ j : Fin K, ‖ip v (u j)‖ ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hc_sq : ∑ j : Fin K, ‖c j‖ ^ 2 = S := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [c]
  have hip_vw : ip v w = (S : ℂ) := by
    simp only [ip, w]
    calc ((N_pts : ℂ)⁻¹) * ∑ x : Fin N_pts,
          starRingEnd ℂ (v x) * ∑ j : Fin K, c j * u j x
        = ((N_pts : ℂ)⁻¹) * ∑ x : Fin N_pts,
            ∑ j : Fin K, c j * (starRingEnd ℂ (v x) * u j x) := by
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin K, c j *
            (((N_pts : ℂ)⁻¹) * ∑ x : Fin N_pts, starRingEnd ℂ (v x) * u j x) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]; ring
      _ = ∑ j : Fin K, ((‖ip v (u j)‖ ^ 2 : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun j _ => h_star_mul (ip v (u j))
      _ = (S : ℂ) := by simp [S]
  -- Cauchy-Schwarz for ip: ‖ip v w‖ ^ 2 ≤ normSq v * normSq w
  have hcs_ip : ‖ip v w‖ ^ 2 ≤ normSq v * normSq w := by
    have hnorm_ip : ‖ip v w‖ ≤ ((N_pts : ℝ)⁻¹) * ∑ x : Fin N_pts, ‖v x‖ * ‖w x‖ := by
      simp only [ip]
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN_pos.le)
      calc ‖∑ x : Fin N_pts, starRingEnd ℂ (v x) * w x‖
          ≤ ∑ x : Fin N_pts, ‖starRingEnd ℂ (v x) * w x‖ := norm_sum_le _ _
        _ = ∑ x : Fin N_pts, ‖v x‖ * ‖w x‖ :=
              Finset.sum_congr rfl fun x _ => by rw [norm_mul, Complex.norm_conj]
    have hsq1 : ‖ip v w‖ ^ 2 ≤ (((N_pts : ℝ)⁻¹) * ∑ x : Fin N_pts, ‖v x‖ * ‖w x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_ip 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N_pts))
      (fun x => ‖v x‖) (fun x => ‖w x‖)
    calc ‖ip v w‖ ^ 2
        ≤ (((N_pts : ℝ)⁻¹) * ∑ x : Fin N_pts, ‖v x‖ * ‖w x‖) ^ 2 := hsq1
      _ = ((N_pts : ℝ)⁻¹) ^ 2 * (∑ x : Fin N_pts, ‖v x‖ * ‖w x‖) ^ 2 := mul_pow _ _ 2
      _ ≤ ((N_pts : ℝ)⁻¹) ^ 2 *
            ((∑ x : Fin N_pts, ‖v x‖ ^ 2) * (∑ x : Fin N_pts, ‖w x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = normSq v * normSq w := by simp only [normSq]; ring
  have hS_sq : S ^ 2 ≤ normSq v * ((1 + ((K : ℝ) - 1) * ε_off) * S) := by
    have h1 : ‖ip v w‖ ^ 2 = S ^ 2 := by
      rw [hip_vw, Complex.norm_real, Real.norm_of_nonneg hS_nonneg]
    have h2 : normSq w ≤ (1 + ((K : ℝ) - 1) * ε_off) * S := by
      simpa only [hc_sq] using hgram c
    calc S ^ 2 = ‖ip v w‖ ^ 2 := h1.symm
      _ ≤ normSq v * normSq w := hcs_ip
      _ ≤ normSq v * ((1 + ((K : ℝ) - 1) * ε_off) * S) :=
            mul_le_mul_of_nonneg_left h2 (h_normSq_nonneg v)
  have hS_le : S ≤ (1 + ((K : ℝ) - 1) * ε_off) * normSq v := by
    by_cases hS0 : S = 0
    · rw [hS0]
      have hK1 : (0 : ℝ) ≤ (K : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        linarith
      exact mul_nonneg (by nlinarith) (h_normSq_nonneg v)
    · have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
      nlinarith
  have hKinv_pos : 0 < (K : ℝ)⁻¹ := inv_pos.mpr hK_pos
  have h1 : ((K : ℝ)⁻¹) * S ≤ ((K : ℝ)⁻¹) * ((1 + ((K : ℝ) - 1) * ε_off) * normSq v) :=
    mul_le_mul_of_nonneg_left hS_le hKinv_pos.le
  have h2 : ((K : ℝ)⁻¹) * (1 + ((K : ℝ) - 1) * ε_off) ≤ (K : ℝ)⁻¹ + ε_off := by
    have hne : (K : ℝ) ≠ 0 := hK_pos.ne'
    have heq : ((K : ℝ)⁻¹) * (1 + ((K : ℝ) - 1) * ε_off) =
        (K : ℝ)⁻¹ + ε_off - (K : ℝ)⁻¹ * ε_off := by
      field_simp [hne]
      ring
    rw [heq]
    nlinarith
  calc ((K : ℝ)⁻¹) * S
      ≤ ((K : ℝ)⁻¹) * ((1 + ((K : ℝ) - 1) * ε_off) * normSq v) := h1
    _ = (((K : ℝ)⁻¹) * (1 + ((K : ℝ) - 1) * ε_off)) * normSq v := by ring
    _ ≤ (((K : ℝ)⁻¹) + ε_off) * normSq v :=
          mul_le_mul_of_nonneg_right h2 (h_normSq_nonneg v)

end F3ChowlaRetainedMatrix
