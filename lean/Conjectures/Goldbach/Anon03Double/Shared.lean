import Conjectures.Goldbach.Anon03Double.Pair

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, ChowlaTypicalLiouvilleCancellation.
The determinant here is b(mn+h) minus a(rs+h). We identify the positive
energy with the plus-sign operator in MoebiusShiftedPrimesLargeShift.
-/

open Finset Complex
open scoped BigOperators Classical
noncomputable section
namespace ADouble.Min

/-- Non-coprime `(a, b)` pair count in `prodSet P` (pool-generalized `qis`). -/
lemma noncop_pair_count {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    (hV_eq : ∀ i : Fin k, P.V i = ∑ p ∈ P.pool i, (1 : ℝ) / (p : ℝ))
    (j : ℤ) {pMin Vmin : ℝ} (hpMin : 0 < pMin) (hVmin : 0 < Vmin)
    (hp_ge : ∀ i : Fin k, ∀ p ∈ P.pool i, pMin ≤ (p : ℝ))
    (hV_ge : ∀ i : Fin k, Vmin ≤ P.V i) :
    (∏ i : Fin k, P.V i) ^ (-2 : ℝ) *
      (∑ a ∈ prodSet P, ∑ b ∈ prodSet P,
        if ¬ a.Coprime b ∧ GoldbachVaughan.jv j a ≠ 0 ∧ GoldbachVaughan.jv j b ≠ 0 then (1 : ℝ) else 0) ≤
      16 * ((2 : ℝ) ^ j) ^ 2 * ((k : ℝ) / (pMin * Vmin)) := by
  set Y : ℝ := (2 : ℝ) ^ j
  set V : ℝ := ∏ i : Fin k, P.V i
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hV : 0 < V := Finset.prod_pos fun i _ => P.V_pos i
  have hinj := GoldbachMod8b.q8a P
  have h1 : (∑ a ∈ prodSet P, ∑ b ∈ prodSet P,
        if ¬ a.Coprime b ∧ GoldbachVaughan.jv j a ≠ 0 ∧ GoldbachVaughan.jv j b ≠ 0 then (1 : ℝ) else 0) ≤
      16 * Y ^ 2 * ∑ t1 : (i : Fin k) → GoldbachQuasiRh.q01 P i, ∑ t2 : (i : Fin k) → GoldbachQuasiRh.q01 P i,
        if ∃ i0 : Fin k, t1 i0 = t2 i0 then
          (∏ i : Fin k, (1 / ((t1 i).1 : ℝ))) * (∏ i : Fin k, (1 / ((t2 i).1 : ℝ)))
        else 0 := by
    rw [prodSet_eq_image_q01, Finset.sum_image (fun x _ y _ h => hinj h), Finset.mul_sum]
    refine sum_le_sum fun t1 _ => ?_
    rw [Finset.sum_image (fun x _ y _ h => hinj h), Finset.mul_sum]
    refine sum_le_sum fun t2 _ => ?_
    by_cases hc : ¬ (∏ i : Fin k, (t1 i).1).Coprime (∏ i : Fin k, (t2 i).1) ∧
        GoldbachVaughan.jv j (∏ i : Fin k, (t1 i).1) ≠ 0 ∧
        GoldbachVaughan.jv j (∏ i : Fin k, (t2 i).1) ≠ 0
    · rw [if_pos hc]
      have hex : ∃ i0 : Fin k, t1 i0 = t2 i0 := by
        have hne : Nat.gcd (∏ i : Fin k, (t1 i).1) (∏ i : Fin k, (t2 i).1) ≠ 1 := hc.1
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
        obtain ⟨i1, _, hi1⟩ := nat_prime_dvd_finset_prod_minor hp (hpd.trans (Nat.gcd_dvd_left _ _))
        obtain ⟨i2, _, hi2⟩ := nat_prime_dvd_finset_prod_minor hp (hpd.trans (Nat.gcd_dvd_right _ _))
        have he1 : p = (t1 i1).1 := (Nat.prime_dvd_prime_iff_eq hp (P.prime_mem i1 _ (t1 i1).2)).mp hi1
        have he2 : p = (t2 i2).1 := (Nat.prime_dvd_prime_iff_eq hp (P.prime_mem i2 _ (t2 i2).2)).mp hi2
        have hii : i1 = i2 := by
          by_contra hne_i
          exact Finset.disjoint_left.mp (P.disjoint_pools i1 i2 hne_i) (t1 i1).2 ((he1.symm.trans he2) ▸ (t2 i2).2)
        subst hii; exact ⟨i1, Subtype.ext (he1.symm.trans he2)⟩
      rw [if_pos hex]
      have hb1 := GoldbachVaughan.q0v hc.2.1
      have hb2 := GoldbachVaughan.q0v hc.2.2
      have hpos1 : (0 : ℝ) < ((∏ i : Fin k, (t1 i).1 : ℕ) : ℝ) := Nat.cast_pos.mpr hb1.1
      have hpos2 : (0 : ℝ) < ((∏ i : Fin k, (t2 i).1 : ℕ) : ℝ) := Nat.cast_pos.mpr hb2.1
      have hle1 : (1 : ℝ) ≤ (4 * Y) / ((∏ i : Fin k, (t1 i).1 : ℕ) : ℝ) := (one_le_div hpos1).mpr hb1.2.2.le
      have hle2 : (1 : ℝ) ≤ (4 * Y) / ((∏ i : Fin k, (t2 i).1 : ℕ) : ℝ) := (one_le_div hpos2).mpr hb2.2.2.le
      have hm := mul_le_mul hle1 hle2 zero_le_one (by positivity)
      rw [one_mul] at hm
      refine hm.trans_eq ?_
      simp only [Nat.cast_prod, one_div, Finset.prod_inv_distrib]
      ring
    · rw [if_neg hc]; positivity
  have h2 : (∑ t1 : (i : Fin k) → GoldbachQuasiRh.q01 P i, ∑ t2 : (i : Fin k) → GoldbachQuasiRh.q01 P i,
        if ∃ i0 : Fin k, t1 i0 = t2 i0 then
          (∏ i : Fin k, (1 / ((t1 i).1 : ℝ))) * (∏ i : Fin k, (1 / ((t2 i).1 : ℝ)))
        else 0) ≤ V ^ 2 * ((k : ℝ) / (pMin * Vmin)) := by
    have hsum_i0 : (∑ t1 : (i : Fin k) → GoldbachQuasiRh.q01 P i, ∑ t2 : (i : Fin k) → GoldbachQuasiRh.q01 P i,
          if ∃ i0 : Fin k, t1 i0 = t2 i0 then
            (∏ i : Fin k, (1 / ((t1 i).1 : ℝ))) * (∏ i : Fin k, (1 / ((t2 i).1 : ℝ)))
          else 0) ≤
        ∑ i0 : Fin k, ∑ t1 : (i : Fin k) → GoldbachQuasiRh.q01 P i, ∑ t2 : (i : Fin k) → GoldbachQuasiRh.q01 P i,
          if t1 i0 = t2 i0 then
            (∏ i : Fin k, (1 / ((t1 i).1 : ℝ))) * (∏ i : Fin k, (1 / ((t2 i).1 : ℝ)))
          else 0 := by
      conv_rhs => rw [Finset.sum_comm]
      have hsw : ∀ t1 : (i : Fin k) → GoldbachQuasiRh.q01 P i,
          (∑ i0 : Fin k, ∑ t2 : (i : Fin k) → GoldbachQuasiRh.q01 P i,
            if t1 i0 = t2 i0 then (∏ i : Fin k, (1 / ((t1 i).1 : ℝ))) * (∏ i : Fin k, (1 / ((t2 i).1 : ℝ))) else 0) =
          ∑ t2 : (i : Fin k) → GoldbachQuasiRh.q01 P i, ∑ i0 : Fin k,
            if t1 i0 = t2 i0 then (∏ i : Fin k, (1 / ((t1 i).1 : ℝ))) * (∏ i : Fin k, (1 / ((t2 i).1 : ℝ))) else 0 :=
        fun _ => Finset.sum_comm
      simp_rw [hsw]
      refine sum_le_sum fun t1 _ => sum_le_sum fun t2 _ => ?_
      by_cases hex : ∃ i0 : Fin k, t1 i0 = t2 i0
      · rw [if_pos hex]; obtain ⟨i0, hi0⟩ := hex
        have hle := Finset.single_le_sum
          (f := fun i : Fin k => if t1 i = t2 i then (∏ j : Fin k, (1 / ((t1 j).1 : ℝ))) * (∏ j : Fin k, (1 / ((t2 j).1 : ℝ))) else 0)
          (fun _ _ => by split_ifs <;> positivity) (mem_univ i0)
        rwa [if_pos hi0] at hle
      · rw [if_neg hex]; exact sum_nonneg fun _ _ => by split_ifs <;> positivity
    refine hsum_i0.trans ?_
    have hper : ∀ i0 : Fin k,
        (∑ t1 : (i : Fin k) → GoldbachQuasiRh.q01 P i, ∑ t2 : (i : Fin k) → GoldbachQuasiRh.q01 P i,
          if t1 i0 = t2 i0 then
            (∏ i : Fin k, (1 / ((t1 i).1 : ℝ))) * (∏ i : Fin k, (1 / ((t2 i).1 : ℝ)))
          else 0) ≤ V ^ 2 * (1 / (pMin * Vmin)) := by
      intro i0
      have hfac : (∑ t1 : (i : Fin k) → GoldbachQuasiRh.q01 P i, ∑ t2 : (i : Fin k) → GoldbachQuasiRh.q01 P i,
            if t1 i0 = t2 i0 then
              (∏ i : Fin k, (1 / ((t1 i).1 : ℝ))) * (∏ i : Fin k, (1 / ((t2 i).1 : ℝ)))
            else 0) =
          ∏ i : Fin k, if i = i0 then ∑ p : GoldbachQuasiRh.q01 P i, (1 / ((p.1 : ℝ) ^ 2)) else (P.V i) ^ 2 := by
        have hpair : ∀ i : Fin k,
            (if i = i0 then ∑ p : GoldbachQuasiRh.q01 P i, (1 / ((p.1 : ℝ) ^ 2)) else (P.V i) ^ 2) =
            ∑ pq : GoldbachQuasiRh.q01 P i × GoldbachQuasiRh.q01 P i,
              if i = i0 then (if pq.1 = pq.2 then (1 / (pq.1.1 : ℝ)) * (1 / (pq.2.1 : ℝ)) else 0)
              else (1 / (pq.1.1 : ℝ)) * (1 / (pq.2.1 : ℝ)) := by
          intro i
          by_cases h : i = i0
          · rw [if_pos h]; simp_rw [if_pos h, Fintype.sum_prod_type]
            refine sum_congr rfl fun p _ => ?_
            rw [Finset.sum_ite_eq]; simp [sq]
          · rw [if_neg h]; simp_rw [if_neg h, Fintype.sum_prod_type]
            have hVi : P.V i = ∑ p : GoldbachQuasiRh.q01 P i, (1 / (p.1 : ℝ)) := by
              rw [Finset.sum_coe_sort (P.pool i) (fun p => 1 / (p : ℝ))]; exact hV_eq i
            rw [hVi, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
        simp_rw [hpair]; rw [Fintype.prod_sum]
        let e : (((i : Fin k) → GoldbachQuasiRh.q01 P i) × ((i : Fin k) → GoldbachQuasiRh.q01 P i)) ≃
            ((i : Fin k) → GoldbachQuasiRh.q01 P i × GoldbachQuasiRh.q01 P i) :=
          { toFun := fun t i => (t.1 i, t.2 i)
            invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun _ => rfl }
        rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
        refine sum_congr rfl fun t _ => ?_
        by_cases heq : t.1 i0 = t.2 i0
        · rw [if_pos heq, ← Finset.prod_mul_distrib]
          refine prod_congr rfl fun i _ => ?_
          by_cases hi : i = i0
          · subst hi; simp [e, heq]
          · simp [e, hi]
        · rw [if_neg heq]; symm; exact Finset.prod_eq_zero (mem_univ i0) (by simp [e, heq])
      rw [hfac]
      have hdiag : (∑ p : GoldbachQuasiRh.q01 P i0, (1 / ((p.1 : ℝ) ^ 2))) ≤ (1 / pMin) * P.V i0 := by
        have hVi0 : P.V i0 = ∑ p : GoldbachQuasiRh.q01 P i0, (1 / (p.1 : ℝ)) := by
          rw [Finset.sum_coe_sort (P.pool i0) (fun p => 1 / (p : ℝ))]; exact hV_eq i0
        rw [hVi0, Finset.mul_sum]
        refine sum_le_sum fun p _ => ?_
        have hle := hp_ge i0 p.1 p.2
        rw [sq, ← one_div_mul_one_div]
        exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hpMin hle) (by positivity)
      have hsplit : (∏ i : Fin k, if i = i0 then ∑ p : GoldbachQuasiRh.q01 P i, (1 / ((p.1 : ℝ) ^ 2)) else (P.V i) ^ 2) =
          (∑ p : GoldbachQuasiRh.q01 P i0, (1 / ((p.1 : ℝ) ^ 2))) * ∏ i ∈ univ.erase i0, (P.V i) ^ 2 := by
        rw [← Finset.mul_prod_erase univ _ (mem_univ i0), if_pos rfl]
        congr 1; refine prod_congr rfl fun i hi => by rw [if_neg (mem_erase.mp hi).1]
      have hV2 : V ^ 2 = (P.V i0) ^ 2 * ∏ i ∈ univ.erase i0, (P.V i) ^ 2 := by
        dsimp [V]; rw [← Finset.prod_pow, ← Finset.mul_prod_erase univ _ (mem_univ i0)]
      have hrest_nn : 0 ≤ ∏ i ∈ univ.erase i0, (P.V i) ^ 2 := prod_nonneg fun _ _ => sq_nonneg _
      rw [hsplit, hV2]
      have hstep : (1 / pMin) * P.V i0 ≤ (P.V i0) ^ 2 * (1 / (pMin * Vmin)) := by
        have h1 : (1 : ℝ) / pMin ≤ P.V i0 * (1 / (pMin * Vmin)) := by
          have : (1 : ℝ) ≤ P.V i0 / Vmin := (one_le_div hVmin).mpr (hV_ge i0)
          calc (1 : ℝ) / pMin = (1 / pMin) * 1 := (mul_one _).symm
            _ ≤ (1 / pMin) * (P.V i0 / Vmin) := mul_le_mul_of_nonneg_left this (by positivity)
            _ = P.V i0 * (1 / (pMin * Vmin)) := by ring
        calc (1 / pMin) * P.V i0 ≤ (P.V i0 * (1 / (pMin * Vmin))) * P.V i0 :=
              mul_le_mul_of_nonneg_right h1 (P.V_pos i0).le
          _ = (P.V i0) ^ 2 * (1 / (pMin * Vmin)) := by ring
      calc (∑ p : GoldbachQuasiRh.q01 P i0, (1 / ((p.1 : ℝ) ^ 2))) * ∏ i ∈ univ.erase i0, (P.V i) ^ 2
          ≤ ((1 / pMin) * P.V i0) * ∏ i ∈ univ.erase i0, (P.V i) ^ 2 := mul_le_mul_of_nonneg_right hdiag hrest_nn
        _ ≤ ((P.V i0) ^ 2 * (1 / (pMin * Vmin))) * ∏ i ∈ univ.erase i0, (P.V i) ^ 2 :=
            mul_le_mul_of_nonneg_right hstep hrest_nn
        _ = _ := by ring
    calc ∑ i0 : Fin k, _ ≤ ∑ _i0 : Fin k, V ^ 2 * (1 / (pMin * Vmin)) := sum_le_sum fun i0 _ => hper i0
      _ = V ^ 2 * ((k : ℝ) / (pMin * Vmin)) := by simp; ring
  calc V ^ (-2 : ℝ) * _
      ≤ V ^ (-2 : ℝ) * (16 * Y ^ 2 * (V ^ 2 * ((k : ℝ) / (pMin * Vmin)))) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) (by positivity)
    _ = 16 * Y ^ 2 * ((k : ℝ) / (pMin * Vmin)) := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hV.le, Real.rpow_natCast]
        field_simp [hV.ne']

/-- Bound on `‖noncopEnergy‖` using `qbp_comp` + Cauchy-Schwarz + `noncop_pair_count`. -/
lemma shared_energy_bound {k h M N : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    (hh : 1 ≤ h) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hV_eq : ∀ i : Fin k, P.V i = ∑ p ∈ P.pool i, (1 : ℝ) / (p : ℝ))
    (hPoolCopH : ∀ i : Fin k, ∀ p ∈ P.pool i, p.Coprime h)
    (α β : ℕ → ℂ) (j : ℤ) {Cα Cβ pMin Vmin : ℝ}
    (hCα : 0 ≤ Cα) (hCβ : 0 ≤ Cβ) (hpMin : 0 < pMin) (hVmin : 0 < Vmin)
    (hp_ge : ∀ i : Fin k, ∀ p ∈ P.pool i, pMin ≤ (p : ℝ))
    (hV_ge : ∀ i : Fin k, Vmin ≤ P.V i)
    (hα_bd : ∀ m ∈ Ioc M (2 * M), ‖α m‖ ≤ Cα)
    (hβ_bd : ∀ n ∈ Ioc N (2 * N), ‖β n‖ ≤ Cβ)
    (hα_cop : ∀ m ∈ Ioc M (2 * M), α m ≠ 0 → m.Coprime h)
    (hβ_cop : ∀ n ∈ Ioc N (2 * N), β n ≠ 0 → n.Coprime h) :
    let Y : ℝ := (2 : ℝ) ^ j
    ‖noncopEnergy P h M N α β j‖ ≤
      16 * Y ^ 2 * ((k : ℝ) / (pMin * Vmin)) *
        (Cα ^ 2 * Cβ ^ 2 *
          (4 * ((4 * ((M * N : ℕ) : ℝ) / Y) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3 +
            ((4 * (M * N) : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 2))) := by
  intro Y
  set V : ℝ := ∏ i : Fin k, P.V i
  set Qtop : ℕ := ⌊((4 * M * N + h : ℕ) : ℝ) / Y⌋₊ + 1
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hV : 0 < V := Finset.prod_pos fun i _ => P.V_pos i
  let Bdiv : ℝ :=
    4 * ((4 * ((M * N : ℕ) : ℝ) / Y) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3 +
      ((4 * (M * N) : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 2)
  have hBdiv_nn : 0 ≤ Bdiv := by
    have h1 : (1 : ℝ) ≤ ((4 * (M * N) : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 1 ≤ 4 * (M * N))
    have := Real.log_nonneg h1; dsimp [Bdiv]; positivity
  let cnt (ℓ : ℕ) (q : ℤ) : ℝ :=
    ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
      if (h : ℤ) + (m * n : ℤ) = (ℓ : ℤ) * q then ‖α m‖ * ‖β n‖ else 0
  have hcnt_sq : ∀ ℓ : ℕ, 1 ≤ ℓ → Y ≤ (ℓ : ℝ) → ℓ.Coprime h →
      (∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), (cnt ℓ q) ^ 2) ≤ (Cα * Cβ) ^ 2 * Bdiv := by
    intro ℓ hℓ1 hℓY hℓcop
    let Qgood := (Icc (-(Qtop : ℤ)) (Qtop : ℤ)).filter fun q =>
      0 < (ℓ : ℤ) * q - (h : ℤ) ∧ (ℓ : ℤ) * q - (h : ℤ) ≤ (4 * (M * N) : ℕ) ∧
      (((ℓ : ℤ) * q - (h : ℤ)).natAbs).Coprime h
    have hq_le : ∀ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ),
        (cnt ℓ q) ^ 2 ≤ if q ∈ Qgood then (Cα * Cβ) ^ 2 * ((((ℓ : ℤ) * q - (h : ℤ)).natAbs.divisors.card : ℝ)) ^ 2 else 0 := by
      intro q hq
      by_cases hqg : q ∈ Qgood
      · rw [if_pos hqg, ← mul_pow]
        have hcnt_le : cnt ℓ q ≤ Cα * Cβ * ((((ℓ : ℤ) * q - (h : ℤ)).natAbs.divisors.card : ℝ)) := by
          let Pairs := ((Ioc M (2 * M)) ×ˢ (Ioc N (2 * N))).filter fun mn => (h : ℤ) + (mn.1 * mn.2 : ℤ) = (ℓ : ℤ) * q
          have hup : cnt ℓ q = ∑ mn ∈ Pairs, ‖α mn.1‖ * ‖β mn.2‖ := by
            dsimp [cnt, Pairs]; rw [Finset.sum_filter, Finset.sum_product]
          have hcard : Pairs.card ≤ ((ℓ : ℤ) * q - (h : ℤ)).natAbs.divisors.card := by
            refine Finset.card_le_card_of_injOn (fun mn : ℕ × ℕ => mn.1) ?_ ?_
            · intro mn hmn
              have h1 := mem_filter.mp (Finset.mem_coe.mp hmn)
              have hqg2 := (mem_filter.mp hqg).2
              have hnat : ((ℓ : ℤ) * q - (h : ℤ)).natAbs = mn.1 * mn.2 := by
                have hc : (((ℓ : ℤ) * q - (h : ℤ)).natAbs : ℤ) = (ℓ : ℤ) * q - (h : ℤ) :=
                  Int.natAbs_of_nonneg (by omega)
                exact_mod_cast hc.trans (by linarith [h1.2] : (ℓ : ℤ) * q - (h : ℤ) = (mn.1 * mn.2 : ℤ))
              exact Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨⟨mn.2, hnat⟩, by omega⟩)
            · intro p1 h1 p2 h2 heq
              dsimp only at heq
              have hu1 := (mem_filter.mp (Finset.mem_coe.mp h1)).2
              have hu2 := (mem_filter.mp (Finset.mem_coe.mp h2)).2
              have hp1 : 0 < p1.1 := by have := (mem_Ioc.mp (mem_product.mp (mem_filter.mp (Finset.mem_coe.mp h1)).1).1).1; omega
              have hmul : p1.1 * p1.2 = p2.1 * p2.2 := by
                exact_mod_cast (by linarith : (p1.1 * p1.2 : ℤ) = (p2.1 * p2.2 : ℤ))
              rw [heq] at hmul
              exact Prod.ext heq (mul_left_cancel₀ (heq ▸ hp1).ne' hmul)
          rw [hup]
          calc ∑ mn ∈ Pairs, ‖α mn.1‖ * ‖β mn.2‖
              ≤ ∑ _mn ∈ Pairs, (Cα * Cβ) := sum_le_sum fun mn hmn => by
                have hm := mem_product.mp (mem_filter.mp hmn).1
                exact mul_le_mul (hα_bd mn.1 hm.1) (hβ_bd mn.2 hm.2) (norm_nonneg _) hCα
            _ = (Pairs.card : ℝ) * (Cα * Cβ) := by simp
            _ ≤ ((((ℓ : ℤ) * q - (h : ℤ)).natAbs.divisors.card : ℝ)) * (Cα * Cβ) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg hCα hCβ)
            _ = _ := by ring
        have hcnt_nn : 0 ≤ cnt ℓ q := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity
        exact pow_le_pow_left₀ hcnt_nn hcnt_le 2
      · rw [if_neg hqg]
        have h0 : cnt ℓ q = 0 := sum_eq_zero fun m hm => sum_eq_zero fun n hn => by
          split_ifs with heq
          · by_cases hZ : α m = 0 ∨ β n = 0
            · rcases hZ with h0 | h0 <;> simp [h0]
            · push Not at hZ; exfalso; apply hqg
              have hmB := mem_Ioc.mp hm; have hnB := mem_Ioc.mp hn
              have hpos : 0 < (ℓ : ℤ) * q - (h : ℤ) := by
                have h1 : (1 : ℤ) ≤ (m * n : ℤ) := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
                linarith
              have hle4 : (ℓ : ℤ) * q - (h : ℤ) ≤ (4 * (M * N) : ℕ) := by
                have h1 : (m * n : ℤ) ≤ (4 * (M * N) : ℕ) := by exact_mod_cast (by nlinarith [hmB.2, hnB.2] : m * n ≤ 4 * (M * N))
                linarith
              have hnat : ((ℓ : ℤ) * q - (h : ℤ)).natAbs = m * n := by
                have hc : (((ℓ : ℤ) * q - (h : ℤ)).natAbs : ℤ) = (ℓ : ℤ) * q - (h : ℤ) :=
                  Int.natAbs_of_nonneg (by omega)
                exact_mod_cast hc.trans (by linarith : (ℓ : ℤ) * q - (h : ℤ) = (m * n : ℤ))
              exact mem_filter.mpr ⟨hq, hpos, hle4, hnat ▸ (hα_cop m hm hZ.1).mul_left (hβ_cop n hn hZ.2)⟩
          · rfl
        rw [h0]; norm_num
    calc ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), (cnt ℓ q) ^ 2
        ≤ ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ),
            if q ∈ Qgood then (Cα * Cβ) ^ 2 * ((((ℓ : ℤ) * q - (h : ℤ)).natAbs.divisors.card : ℝ)) ^ 2 else 0 :=
          sum_le_sum hq_le
      _ = (Cα * Cβ) ^ 2 * ∑ q ∈ Qgood, ((((ℓ : ℤ) * q - (h : ℤ)).natAbs.divisors.card : ℝ)) ^ 2 := by
          rw [← Finset.sum_filter, ← Finset.mul_sum]; congr 2
          ext q; simp only [Qgood, mem_filter]; tauto
      _ ≤ (Cα * Cβ) ^ 2 * Bdiv :=
          mul_le_mul_of_nonneg_left (divisor_bound hℓ1 hh (Nat.mul_pos hM hN) hY hℓY hℓcop Qtop) (sq_nonneg _)
  unfold noncopEnergy; dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hV.le _)]
  have hsum :
      ‖∑ a ∈ prodSet P, ∑ b ∈ prodSet P,
        if ¬ a.Coprime b then
          (GoldbachVaughan.jv j a : ℂ) * (GoldbachVaughan.jv j b : ℂ) *
          ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ),
            ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
              if (h : ℤ) + (m * n : ℤ) = (a : ℤ) * q ∧ (h : ℤ) + (r * s : ℤ) = (b : ℤ) * q then
                α m * star (α r) * β n * star (β s)
              else 0
        else 0‖ ≤
      (∑ a ∈ prodSet P, ∑ b ∈ prodSet P,
        if ¬ a.Coprime b ∧ GoldbachVaughan.jv j a ≠ 0 ∧ GoldbachVaughan.jv j b ≠ 0 then (1 : ℝ) else 0) *
      (Cα ^ 2 * Cβ ^ 2 * Bdiv) := by
    rw [Finset.sum_mul]; simp_rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => (norm_sum_le _ _).trans (sum_le_sum fun b hb => ?_))
    by_cases hnc : ¬ a.Coprime b
    · rw [if_pos hnc]
      by_cases hjv : GoldbachVaughan.jv j a ≠ 0 ∧ GoldbachVaughan.jv j b ≠ 0
      · rw [if_pos ⟨hnc, hjv.1, hjv.2⟩, one_mul]
        have ha_v := GoldbachVaughan.q0v hjv.1
        have hb_v := GoldbachVaughan.q0v hjv.2
        have ha_cop := (prodSet_mem_coprime P hPoolCopH ha).2
        have hb_cop := (prodSet_mem_coprime P hPoolCopH hb).2
        have h1 : ‖(GoldbachVaughan.jv j a : ℂ) * (GoldbachVaughan.jv j b : ℂ)‖ ≤ 1 := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (GoldbachVaughan.q1g j a),
            Real.norm_of_nonneg (GoldbachVaughan.q1g j b)]
          exact mul_le_one₀ (GoldbachVaughan.q2s j a) (GoldbachVaughan.q1g j b) (GoldbachVaughan.q2s j b)
        have h2 : ‖∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ),
              ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
                if (h : ℤ) + (m * n : ℤ) = (a : ℤ) * q ∧ (h : ℤ) + (r * s : ℤ) = (b : ℤ) * q then
                  α m * star (α r) * β n * star (β s) else 0‖ ≤
            ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), cnt a q * cnt b q := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
          have hfac : (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
                if (h : ℤ) + (m * n : ℤ) = (a : ℤ) * q ∧ (h : ℤ) + (r * s : ℤ) = (b : ℤ) * q then
                  ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ else 0) = cnt a q * cnt b q := by
            dsimp [cnt]; rw [Finset.sum_mul]; refine sum_congr rfl fun m _ => ?_
            rw [Finset.sum_mul]; refine sum_congr rfl fun n _ => ?_
            rw [Finset.mul_sum]; refine sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]; refine sum_congr rfl fun s _ => ?_
            by_cases h1 : (h : ℤ) + (m * n : ℤ) = (a : ℤ) * q <;> by_cases h2 : (h : ℤ) + (r * s : ℤ) = (b : ℤ) * q <;>
              simp [h1, h2] <;> ring
          rw [← hfac]
          refine (norm_sum_le _ _).trans (sum_le_sum fun m _ =>
            (norm_sum_le _ _).trans (sum_le_sum fun n _ =>
              (norm_sum_le _ _).trans (sum_le_sum fun r _ =>
                (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_))))
          split_ifs
          · simp only [norm_mul, norm_star]; rfl
          · simp
        have hcs : (∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), cnt a q * cnt b q) ≤ Cα ^ 2 * Cβ ^ 2 * Bdiv := by
          have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Icc (-(Qtop : ℤ)) (Qtop : ℤ)) (cnt a) (cnt b)
          have ha2 := hcnt_sq a ha_v.1 ha_v.2.1.le ha_cop
          have hb2 := hcnt_sq b hb_v.1 hb_v.2.1.le hb_cop
          have hnn : 0 ≤ ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), cnt a q * cnt b q :=
            sum_nonneg fun _ _ => mul_nonneg
              (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity)
              (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity)
          have hsq' : (∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), cnt a q * cnt b q) ^ 2 ≤ (Cα ^ 2 * Cβ ^ 2 * Bdiv) ^ 2 :=
            calc _ ≤ _ := hsq
              _ ≤ ((Cα * Cβ) ^ 2 * Bdiv) * ((Cα * Cβ) ^ 2 * Bdiv) :=
                  mul_le_mul ha2 hb2 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
              _ = (Cα ^ 2 * Cβ ^ 2 * Bdiv) ^ 2 := by ring
          exact (sq_le_sq₀ hnn (by positivity)).mp hsq'
        rw [norm_mul]
        calc _ ≤ 1 * (Cα ^ 2 * Cβ ^ 2 * Bdiv) := mul_le_mul h1 (h2.trans hcs) (norm_nonneg _) zero_le_one
          _ = _ := one_mul _
      · rw [if_neg (fun h' => hjv ⟨h'.2.1, h'.2.2⟩), zero_mul]
        have h0 : GoldbachVaughan.jv j a = 0 ∨ GoldbachVaughan.jv j b = 0 := by tauto
        rcases h0 with h0 | h0 <;> simp [h0]
    · rw [if_neg hnc, if_neg (fun h' => hnc h'.1), norm_zero, zero_mul]
  have hcnt := noncop_pair_count P hV_eq j hpMin hVmin hp_ge hV_ge
  calc V ^ (-2 : ℝ) * ‖_‖
      ≤ V ^ (-2 : ℝ) * ((∑ a ∈ prodSet P, ∑ b ∈ prodSet P,
          if ¬ a.Coprime b ∧ GoldbachVaughan.jv j a ≠ 0 ∧ GoldbachVaughan.jv j b ≠ 0 then (1 : ℝ) else 0) *
          (Cα ^ 2 * Cβ ^ 2 * Bdiv)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (V ^ (-2 : ℝ) * (∑ a ∈ prodSet P, ∑ b ∈ prodSet P,
          if ¬ a.Coprime b ∧ GoldbachVaughan.jv j a ≠ 0 ∧ GoldbachVaughan.jv j b ≠ 0 then (1 : ℝ) else 0)) *
          (Cα ^ 2 * Cβ ^ 2 * Bdiv) := by ring
    _ ≤ (16 * Y ^ 2 * ((k : ℝ) / (pMin * Vmin))) * (Cα ^ 2 * Cβ ^ 2 * Bdiv) :=
        mul_le_mul_of_nonneg_right hcnt (by positivity)

/-- Bound on `‖noncopMaj‖` (pool-generalized `qm2`). -/
lemma shared_maj_bound {k h M N : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    (hh : 1 ≤ h) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hV_eq : ∀ i : Fin k, P.V i = ∑ p ∈ P.pool i, (1 : ℝ) / (p : ℝ))
    (hPoolCopH : ∀ i : Fin k, ∀ p ∈ P.pool i, p.Coprime h)
    (α β : ℕ → ℂ) (j : ℤ) {A0 L Cα Cβ pMin Vmin : ℝ}
    (hLA0 : 1 ≤ L ^ A0) (hCα : 0 ≤ Cα) (hCβ : 0 ≤ Cβ) (hpMin : 0 < pMin) (hVmin : 0 < Vmin)
    (hp_ge : ∀ i : Fin k, ∀ p ∈ P.pool i, pMin ≤ (p : ℝ))
    (hV_ge : ∀ i : Fin k, Vmin ≤ P.V i)
    (hα_bd : ∀ m ∈ Ioc M (2 * M), ‖α m‖ ≤ Cα)
    (hβ_bd : ∀ n ∈ Ioc N (2 * N), ‖β n‖ ≤ Cβ) :
    let Y : ℝ := (2 : ℝ) ^ j
    ‖noncopMaj P h M N α β j A0 L‖ ≤
      11264 * ((k : ℝ) / (pMin * Vmin)) * ((M * N : ℕ) : ℝ) * Y * Cα ^ 2 * Cβ ^ 2 *
        ((L ^ A0) ^ 2 * L ^ A0) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3 := by
  intro Y
  set V : ℝ := ∏ i : Fin k, P.V i
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hV : 0 < V := Finset.prod_pos fun i _ => P.V_pos i
  have hlog_nn : 0 ≤ 1 + Real.log ((4 * (M * N) : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((4 * (M * N) : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 1 ≤ 4 * (M * N))
    linarith [Real.log_nonneg h1]
  have hper : ∀ a ∈ prodSet P, ∀ b ∈ prodSet P, GoldbachVaughan.jv j a ≠ 0 → GoldbachVaughan.jv j b ≠ 0 →
      ‖∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
        (GoldbachVaughan.jv j a : ℂ) * (GoldbachVaughan.jv j b : ℂ) *
        α m * star (α r) * β n * star (β s) *
        GoldbachMod8a.q5f h A0 L Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ)‖ ≤
      Cα ^ 2 * Cβ ^ 2 * (8 * (L ^ A0) ^ 2 * L ^ A0 / Y) *
        (22 * (4 * ((M * N : ℕ) : ℝ)) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3) := by
    intro a ha b hb hja hjb
    have ha_v := GoldbachVaughan.q0v hja; have hb_v := GoldbachVaughan.q0v hjb
    have ha_cop := (prodSet_mem_coprime P hPoolCopH ha).2
    have hb_cop := (prodSet_mem_coprime P hPoolCopH hb).2
    have h1 : ‖∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
          (GoldbachVaughan.jv j a : ℂ) * (GoldbachVaughan.jv j b : ℂ) *
          α m * star (α r) * β n * star (β s) *
          GoldbachMod8a.q5f h A0 L Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ)‖ ≤
        (Cα ^ 2 * Cβ ^ 2 * (8 * (L ^ A0) ^ 2 * L ^ A0 / Y)) *
          ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
            if (1 : ℕ) ∣ r * s ∧ (h : ℤ) ∣ ((b * m * n : ℤ) - (a * r * s : ℤ)) ∧
                |((b * m * n : ℤ) - (a * r * s : ℤ) : ℝ)| ≤ 5 * (h : ℝ) * Y then (1 : ℝ) else 0 := by
      simp_rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun m hm =>
        (norm_sum_le _ _).trans (sum_le_sum fun n hn =>
          (norm_sum_le _ _).trans (sum_le_sum fun r hr =>
            (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_))))
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
      have hpre : |GoldbachVaughan.jv j a| * |GoldbachVaughan.jv j b| * ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ ≤ Cα ^ 2 * Cβ ^ 2 := by
        have hj1 : |GoldbachVaughan.jv j a| * |GoldbachVaughan.jv j b| ≤ 1 := by
          rw [abs_of_nonneg (GoldbachVaughan.q1g j a), abs_of_nonneg (GoldbachVaughan.q1g j b)]
          exact mul_le_one₀ (GoldbachVaughan.q2s j a) (GoldbachVaughan.q1g j b) (GoldbachVaughan.q2s j b)
        have hα2 : ‖α m‖ * ‖α r‖ ≤ Cα ^ 2 := by rw [sq]; exact mul_le_mul (hα_bd m hm) (hα_bd r hr) (norm_nonneg _) hCα
        have hβ2 : ‖β n‖ * ‖β s‖ ≤ Cβ ^ 2 := by rw [sq]; exact mul_le_mul (hβ_bd n hn) (hβ_bd s hs) (norm_nonneg _) hCβ
        have hm := mul_le_mul (mul_le_mul hj1 hα2 (by positivity) zero_le_one) hβ2 (by positivity) (by positivity)
        linarith
      have hH := GoldbachMod8b.qj9 GoldbachMod8b.q4y hh hLA0 hY
        ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ)
      rw [GoldbachMod8b.qgk] at hH
      have hcast : ((((b * m * n : ℤ) - (a * r * s : ℤ) : ℤ) : ℝ)) =
          ((b * m * n : ℤ) - (a * r * s : ℤ) : ℝ) := by push_cast; rfl
      rw [hcast] at hH
      have hH' : ‖GoldbachMod8a.q5f h A0 L Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ)‖ ≤
          (8 * (L ^ A0) ^ 2 * L ^ A0 / Y) *
          (if (1 : ℕ) ∣ r * s ∧ (h : ℤ) ∣ ((b * m * n : ℤ) - (a * r * s : ℤ)) ∧
              |((b * m * n : ℤ) - (a * r * s : ℤ) : ℝ)| ≤ 5 * (h : ℝ) * Y then (1 : ℝ) else 0) := by
        simpa only [one_dvd, true_and, mul_ite, mul_one, mul_zero] using hH
      exact (mul_le_mul hpre hH' (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hqaz := GoldbachMod8b.qaz (a := a) (b := b) (h := h) (M := M) (N := N) (pDiv := 1)
      hh hM hN hY ha_v.2.1.le hb_v.2.1.le ha_cop hb_cop le_rfl
    simp only [Nat.divisors_one, card_singleton, Nat.cast_one, Real.sqrt_one, one_mul, div_one] at hqaz
    have hMNc : (M : ℝ) * (N : ℝ) = ((M * N : ℕ) : ℝ) := by push_cast; rfl
    rw [hMNc] at hqaz
    exact h1.trans (mul_le_mul_of_nonneg_left hqaz (by positivity))
  unfold noncopMaj; dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hV.le _)]
  have hsum :
      ‖∑ a ∈ prodSet P, ∑ b ∈ prodSet P,
        if ¬ a.Coprime b then
          ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
            (GoldbachVaughan.jv j a : ℂ) * (GoldbachVaughan.jv j b : ℂ) *
            α m * star (α r) * β n * star (β s) *
            GoldbachMod8a.q5f h A0 L Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ)
        else 0‖ ≤
      (∑ a ∈ prodSet P, ∑ b ∈ prodSet P,
        if ¬ a.Coprime b ∧ GoldbachVaughan.jv j a ≠ 0 ∧ GoldbachVaughan.jv j b ≠ 0 then (1 : ℝ) else 0) *
      (Cα ^ 2 * Cβ ^ 2 * (8 * (L ^ A0) ^ 2 * L ^ A0 / Y) *
        (22 * (4 * ((M * N : ℕ) : ℝ)) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3)) := by
    rw [Finset.sum_mul]; simp_rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => (norm_sum_le _ _).trans (sum_le_sum fun b hb => ?_))
    by_cases hnc : ¬ a.Coprime b
    · rw [if_pos hnc]
      by_cases hjv : GoldbachVaughan.jv j a ≠ 0 ∧ GoldbachVaughan.jv j b ≠ 0
      · rw [if_pos ⟨hnc, hjv.1, hjv.2⟩, one_mul]; exact hper a ha b hb hjv.1 hjv.2
      · rw [if_neg (fun h' => hjv ⟨h'.2.1, h'.2.2⟩), zero_mul]
        have h0 : GoldbachVaughan.jv j a = 0 ∨ GoldbachVaughan.jv j b = 0 := by tauto
        have hz : (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
            (GoldbachVaughan.jv j a : ℂ) * (GoldbachVaughan.jv j b : ℂ) *
            α m * star (α r) * β n * star (β s) *
            GoldbachMod8a.q5f h A0 L Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ)) = 0 :=
          sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by
            rcases h0 with h0 | h0 <;> simp [h0]
        rw [hz, norm_zero]
    · rw [if_neg hnc, if_neg (fun h' => hnc h'.1), norm_zero, zero_mul]
  have hcnt := noncop_pair_count P hV_eq j hpMin hVmin hp_ge hV_ge
  calc V ^ (-2 : ℝ) * ‖_‖
      ≤ (V ^ (-2 : ℝ) * (∑ a ∈ prodSet P, ∑ b ∈ prodSet P,
          if ¬ a.Coprime b ∧ GoldbachVaughan.jv j a ≠ 0 ∧ GoldbachVaughan.jv j b ≠ 0 then (1 : ℝ) else 0)) *
          (Cα ^ 2 * Cβ ^ 2 * (8 * (L ^ A0) ^ 2 * L ^ A0 / Y) *
            (22 * (4 * ((M * N : ℕ) : ℝ)) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3)) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (16 * Y ^ 2 * ((k : ℝ) / (pMin * Vmin))) *
          (Cα ^ 2 * Cβ ^ 2 * (8 * (L ^ A0) ^ 2 * L ^ A0 / Y) *
            (22 * (4 * ((M * N : ℕ) : ℝ)) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3)) :=
        mul_le_mul_of_nonneg_right hcnt (by positivity)
    _ = 11264 * ((k : ℝ) / (pMin * Vmin)) * ((M * N : ℕ) : ℝ) * Y * Cα ^ 2 * Cβ ^ 2 *
          ((L ^ A0) ^ 2 * L ^ A0) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3 := by
        field_simp [hY.ne']; ring

end ADouble.Min
end
