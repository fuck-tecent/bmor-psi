import Mathlib
import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.BasicCore
import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.Lemniscate

section

/-
Copyright (C) Dave Goel 2026–now.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Adapted from v1.11, lean/DualSmale/Proofs/Section3Macro.lean.
This version selects dependencies, reorganizes declarations and updates them for version 4.36.
-/

noncomputable section

namespace DualSmale.Proofs
open DualSmale Polynomial Filter Set
open scoped Topology BigOperators Classical

private def chebT : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => C 2 * X * chebT (n + 1) - chebT n

private lemma chebT_eval_cos : ∀ (n : ℕ) (θ : ℝ),
    (chebT n).eval (Real.cos θ) = Real.cos ((n : ℝ) * θ)
  | 0, θ => by simp [chebT]
  | 1, θ => by simp [chebT]
  | n + 2, θ => by
    simp only [chebT, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, chebT_eval_cos (n + 1) θ, chebT_eval_cos n θ]
    have h1 : (((n + 2 : ℕ) : ℝ) * θ) = ((n + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    have h2 : ((n : ℝ) * θ) = ((n + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    ring

private lemma chebT_deg_and_lead : ∀ n : ℕ, 1 ≤ n →
    (chebT n).natDegree = n ∧ (chebT n).leadingCoeff = (2 : ℝ) ^ (n - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 =>
      simp [chebT]
    | 2 =>
      have h2 : chebT 2 = C 2 * X ^ 2 - 1 := by
        simp only [chebT]
        ring
      rw [h2]
      have hlt : (1 : ℝ[X]).natDegree < (C 2 * X ^ 2 : ℝ[X]).natDegree := by
        rw [Polynomial.natDegree_one, Polynomial.natDegree_C_mul (by norm_num : (2 : ℝ) ≠ 0),
          Polynomial.natDegree_X_pow]
        omega
      have hdeg : (C 2 * X ^ 2 - 1 : ℝ[X]).natDegree = 2 := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt,
          Polynomial.natDegree_C_mul (by norm_num : (2 : ℝ) ≠ 0), Polynomial.natDegree_X_pow]
      have hlead : (C 2 * X ^ 2 - 1 : ℝ[X]).leadingCoeff = 2 := by
        rw [Polynomial.leadingCoeff_sub_of_degree_lt (Polynomial.degree_lt_degree hlt),
          Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X_pow,
          mul_one]
      exact ⟨hdeg, by simpa using hlead⟩
    | m + 3 =>
      have ih1 := ih (m + 2) (by omega) (by omega)
      have ih0 := ih (m + 1) (by omega) (by omega)
      have hne1 : chebT (m + 2) ≠ 0 := by
        intro h0
        have := ih1.1
        rw [h0, Polynomial.natDegree_zero] at this
        omega
      have h2X_ne : (C 2 * X : ℝ[X]) ≠ 0 := by
        intro h0
        have := congr_arg (fun p : ℝ[X] => p.coeff 1) h0
        simp at this
      have hmul_deg : (C 2 * X * chebT (m + 2)).natDegree = m + 3 := by
        rw [Polynomial.natDegree_mul h2X_ne hne1,
          Polynomial.natDegree_C_mul_X (2 : ℝ) (by norm_num), ih1.1]
        omega
      have hlt : (chebT (m + 1)).natDegree < (C 2 * X * chebT (m + 2)).natDegree := by
        rw [ih0.1, hmul_deg]
        omega
      have hrec : chebT (m + 3) = C 2 * X * chebT (m + 2) - chebT (m + 1) := rfl
      have hdeg : (chebT (m + 3)).natDegree = m + 3 := by
        rw [hrec, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hmul_deg]
      have hlead : (chebT (m + 3)).leadingCoeff = (2 : ℝ) ^ (m + 2) := by
        rw [hrec, Polynomial.leadingCoeff_sub_of_degree_lt (Polynomial.degree_lt_degree hlt),
          Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          Polynomial.leadingCoeff_X, mul_one, ih1.2]
        have : m + 2 - 1 = m + 1 := by omega
        rw [this, ← pow_succ']
      exact ⟨hdeg, hlead⟩

theorem prop_3_1_chebyshev_minimal_deviation (d : ℕ) (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R)
    (Q : ℝ[X]) (hmonic : Q.Monic) (hdeg : Q.natDegree = d) :
    ∃ x ∈ Set.Icc 0 R, 2 * (R / 4) ^ d ≤ |Q.eval x| := by
  by_contra hall
  push Not at hall
  set c : ℝ := 2 * (R / 4) ^ d
  have hc_pos : 0 < c := by dsimp [c]; positivity
  set L : ℝ[X] := C (2 / R) * X - 1
  have h2R_ne : (2 / R : ℝ) ≠ 0 := by positivity
  have hL_deg : L.natDegree = 1 := by
    dsimp [L]
    have hlt : (1 : ℝ[X]).natDegree < (C (2 / R) * X : ℝ[X]).natDegree := by
      rw [Polynomial.natDegree_one, Polynomial.natDegree_C_mul_X _ h2R_ne]
      omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt,
      Polynomial.natDegree_C_mul_X _ h2R_ne]
  have hL_lead : L.leadingCoeff = 2 / R := by
    dsimp [L]
    have hlt : (1 : ℝ[X]).natDegree < (C (2 / R) * X : ℝ[X]).natDegree := by
      rw [Polynomial.natDegree_one, Polynomial.natDegree_C_mul_X _ h2R_ne]
      omega
    rw [Polynomial.leadingCoeff_sub_of_degree_lt (Polynomial.degree_lt_degree hlt),
      Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X, mul_one]
  set Pcheb : ℝ[X] := C c * (chebT d).comp L
  obtain ⟨hTd_deg, hTd_lead⟩ := chebT_deg_and_lead d hd
  have hcomp_deg : ((chebT d).comp L).natDegree = d := by
    rw [Polynomial.natDegree_comp, hTd_deg, hL_deg, mul_one]
  have hPcheb_deg : Pcheb.natDegree = d := by
    dsimp [Pcheb]
    rw [Polynomial.natDegree_C_mul (ne_of_gt hc_pos), hcomp_deg]
  have hPcheb_lead : Pcheb.leadingCoeff = 1 := by
    dsimp [Pcheb]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff_comp (by rw [hL_deg]; omega),
      hTd_lead, hTd_deg, hL_lead]
    dsimp [c]
    have h4pow : (4 : ℝ) ^ d = (2 : ℝ) ^ d * (2 : ℝ) ^ d := by
      rw [← mul_pow]; norm_num
    have h2pow : (2 : ℝ) * (2 : ℝ) ^ (d - 1) = (2 : ℝ) ^ d := by
      conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    have hRne : R ^ d ≠ 0 := pow_ne_zero d (ne_of_gt hR)
    have h2ne : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
    rw [div_pow, div_pow, h4pow]
    calc
      2 * (R ^ d / (2 ^ d * 2 ^ d)) * (2 ^ (d - 1) * (2 ^ d / R ^ d))
          = (2 * 2 ^ (d - 1)) * (R ^ d / R ^ d) * (2 ^ d / (2 ^ d * 2 ^ d)) := by ring
      _ = 2 ^ d * 1 * (2 ^ d / (2 ^ d * 2 ^ d)) := by rw [h2pow, div_self hRne]
      _ = 1 := by field_simp [h2ne]
  -- D = Pcheb - Q has degree < d
  set D : ℝ[X] := Pcheb - Q
  have hD_deg_lt : D.natDegree < d ∨ D = 0 := by
    by_cases hD0 : D = 0
    · exact Or.inr hD0
    · left
      have hle : D.natDegree ≤ d :=
        le_trans (Polynomial.natDegree_sub_le _ _) (max_le (le_of_eq hPcheb_deg) (le_of_eq hdeg))
      have hne_d : D.natDegree ≠ d := by
        intro heq
        have htop : D.coeff d = 0 := by
          change (Pcheb - Q).coeff d = 0
          rw [Polynomial.coeff_sub]
          have h1 : Pcheb.coeff d = 1 := by rw [← hPcheb_deg]; exact hPcheb_lead
          have h2 : Q.coeff d = 1 := by rw [← hdeg]; exact hmonic.leadingCoeff
          rw [h1, h2, sub_self]
        have hlead_ne : D.coeff d ≠ 0 := by
          rw [← heq]
          exact Polynomial.leadingCoeff_ne_zero.mpr hD0
        exact hlead_ne htop
      omega
  -- Equioscillation nodes y_j = R * (1 + cos((d - j) * π / d)) / 2, strictly increasing in j
  set y : Fin (d + 1) → ℝ := fun j =>
    R * (1 + Real.cos (((d - j.1 : ℕ) : ℝ) * Real.pi / (d : ℝ))) / 2
  have hdR_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hy_strict : StrictMono y := by
    intro i j hij
    dsimp [y]
    have hlt_nat : d - j.1 < d - i.1 := by omega
    have harg_lt :
        ((d - j.1 : ℕ) : ℝ) * Real.pi / (d : ℝ) < ((d - i.1 : ℕ) : ℝ) * Real.pi / (d : ℝ) := by
      apply div_lt_div_of_pos_right _ hdR_pos
      exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt_nat) Real.pi_pos
    have h0 : 0 ≤ ((d - j.1 : ℕ) : ℝ) * Real.pi / (d : ℝ) := by positivity
    have hpi : ((d - i.1 : ℕ) : ℝ) * Real.pi / (d : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hdR_pos]
      have : ((d - i.1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.sub_le d i.1)
      nlinarith [Real.pi_pos]
    have hcos := Real.strictAntiOn_cos ⟨h0, le_trans (le_of_lt harg_lt) hpi⟩
      ⟨le_trans h0 (le_of_lt harg_lt), hpi⟩ harg_lt
    nlinarith
  have hy_mem : ∀ j : Fin (d + 1), y j ∈ Set.Icc 0 R := by
    intro j
    dsimp [y]
    have h1 := Real.neg_one_le_cos (((d - j.1 : ℕ) : ℝ) * Real.pi / (d : ℝ))
    have h2 := Real.cos_le_one (((d - j.1 : ℕ) : ℝ) * Real.pi / (d : ℝ))
    constructor <;> nlinarith
  have hPcheb_y : ∀ j : Fin (d + 1), Pcheb.eval (y j) = c * (-1 : ℝ) ^ (d - j.1) := by
    intro j
    dsimp [Pcheb, L]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    have harg : 2 / R * y j - 1 = Real.cos (((d - j.1 : ℕ) : ℝ) * Real.pi / (d : ℝ)) := by
      dsimp [y]
      field_simp [ne_of_gt hR]
      ring
    rw [harg, chebT_eval_cos]
    have hmul : (d : ℝ) * (((d - j.1 : ℕ) : ℝ) * Real.pi / (d : ℝ)) =
        ((d - j.1 : ℕ) : ℝ) * Real.pi := by
      field_simp [ne_of_gt hdR_pos]
    rw [hmul, Real.cos_nat_mul_pi]
  have hD_sign : ∀ j : Fin (d + 1),
      (Even (d - j.1) → 0 < D.eval (y j)) ∧ (Odd (d - j.1) → D.eval (y j) < 0) := by
    intro j
    have hQj : |Q.eval (y j)| < c := hall (y j) (hy_mem j)
    have hQbounds := abs_lt.mp hQj
    have hDj : D.eval (y j) = c * (-1 : ℝ) ^ (d - j.1) - Q.eval (y j) := by
      dsimp [D]
      rw [Polynomial.eval_sub, hPcheb_y j]
    constructor
    · intro hev
      rw [hDj, hev.neg_one_pow, mul_one]
      linarith
    · intro hodd
      rw [hDj, hodd.neg_one_pow, mul_neg_one]
      linarith
  have hD_ne0 : D ≠ 0 := by
    intro h0
    have hval := congr_arg (fun p : ℝ[X] => p.eval (y ⟨0, by omega⟩)) h0
    rw [Polynomial.eval_zero] at hval
    rcases Nat.even_or_odd (d - 0) with hev | hodd
    · linarith [(hD_sign ⟨0, by omega⟩).1 hev]
    · linarith [(hD_sign ⟨0, by omega⟩).2 hodd]
  -- IVT gives a root r_k ∈ (y_k, y_{k+1}) for each k : Fin d
  have hex_root : ∀ k : Fin d,
      ∃ r ∈ Set.Ioo (y ⟨k.1, by omega⟩) (y ⟨k.1 + 1, by omega⟩), D.eval r = 0 := by
    intro k
    set a := y ⟨k.1, by omega⟩
    set b := y ⟨k.1 + 1, by omega⟩
    have hab : a < b := hy_strict (show (⟨k.1, by omega⟩ : Fin (d + 1)) < ⟨k.1 + 1, by omega⟩ from
      by simp [Fin.lt_def])
    have hcont : ContinuousOn (fun x => D.eval x) (Set.Icc a b) := D.continuous.continuousOn
    have hsub : d - k.1 = (d - (k.1 + 1)) + 1 := by omega
    rcases Nat.even_or_odd (d - k.1) with hev | hodd
    · have ha_pos : 0 < D.eval a := (hD_sign ⟨k.1, by omega⟩).1 hev
      have hodd' : Odd (d - (k.1 + 1)) := by
        rw [hsub] at hev
        exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev)
      have hb_neg : D.eval b < 0 := (hD_sign ⟨k.1 + 1, by omega⟩).2 hodd'
      exact intermediate_value_Ioo' (le_of_lt hab) hcont ⟨hb_neg, ha_pos⟩
    · have ha_neg : D.eval a < 0 := (hD_sign ⟨k.1, by omega⟩).2 hodd
      have hev' : Even (d - (k.1 + 1)) := by
        rw [hsub] at hodd
        exact Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
      have hb_pos : 0 < D.eval b := (hD_sign ⟨k.1 + 1, by omega⟩).1 hev'
      exact intermediate_value_Ioo (le_of_lt hab) hcont ⟨ha_neg, hb_pos⟩
  choose r hr_mem hr_zero using hex_root
  have hr_inj : Function.Injective r := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : r i < y ⟨i.1 + 1, by omega⟩ := (hr_mem i).2
      have h2 : y ⟨i.1 + 1, by omega⟩ ≤ y ⟨j.1, by omega⟩ :=
        hy_strict.monotone (show (⟨i.1 + 1, by omega⟩ : Fin (d + 1)) ≤ ⟨j.1, by omega⟩ from
          by simp [Fin.le_def]; omega)
      have h3 : y ⟨j.1, by omega⟩ < r j := (hr_mem j).1
      linarith
    · have h1 : r j < y ⟨j.1 + 1, by omega⟩ := (hr_mem j).2
      have h2 : y ⟨j.1 + 1, by omega⟩ ≤ y ⟨i.1, by omega⟩ :=
        hy_strict.monotone (show (⟨j.1 + 1, by omega⟩ : Fin (d + 1)) ≤ ⟨i.1, by omega⟩ from
          by simp [Fin.le_def]; omega)
      have h3 : y ⟨i.1, by omega⟩ < r i := (hr_mem i).1
      linarith
  have hsub_roots : Finset.image r Finset.univ ⊆ D.roots.toFinset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hD_ne0, Polynomial.IsRoot.def]
    exact hr_zero k
  have hcard1 : (Finset.image r Finset.univ).card = d := by
    rw [Finset.card_image_of_injective _ hr_inj, Finset.card_fin]
  have hcard_le : d ≤ D.natDegree := by
    calc
      d = (Finset.image r Finset.univ).card := hcard1.symm
      _ ≤ D.roots.toFinset.card := Finset.card_le_card hsub_roots
      _ ≤ D.roots.card := Multiset.toFinset_card_le _
      _ ≤ D.natDegree := Polynomial.card_roots' _
  rcases hD_deg_lt with hlt | h0
  · omega
  · exact hD_ne0 h0

private lemma norm_multiset_prod_complex (s : Multiset ℂ) : ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [ih]

private lemma norm_leadingCoeff_eq_critGeomMean {d : ℕ} (hd : 2 ≤ d)
    {P : ℂ[X]} (hP : IsNormalized d P) :
    ‖P.leadingCoeff‖ = critGeomMean P ^ (d - 1) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP'_ne : P.derivative ≠ 0 := derivative_ne_zero_of_natDegree hd hP.1
  have hP'_deg : P.derivative.natDegree = d - 1 := natDegree_derivative_eq_sub_one hd hP.1
  have hP'_lead : P.derivative.leadingCoeff = (d : ℂ) * P.leadingCoeff := by
    rw [Polynomial.leadingCoeff, hP'_deg, Polynomial.coeff_derivative]
    have hsub : d - 1 + 1 = d := by omega
    rw [hsub, ← hP.1, ← Polynomial.leadingCoeff, hP.1]
    have hdcast : (((d - 1 : ℕ) : ℂ) + 1) = (d : ℂ) := by
      exact_mod_cast (by omega : d - 1 + 1 = d)
    rw [hdcast, mul_comm]
  have hsp : P.derivative.Splits := IsAlgClosed.splits P.derivative
  have hfac := congr_arg (fun q : ℂ[X] => q.eval 0) hsp.eq_prod_roots
  rw [hP.2.2, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod] at hfac
  have hnorm1 := congr_arg norm hfac
  rw [norm_one, norm_mul, norm_multiset_prod_complex] at hnorm1
  have hmap_norm :
      ((P.derivative.roots.map (fun r => X - C r)).map (fun q => q.eval 0)).map norm =
        (criticalCopies P).map (fun c : ℂ => ‖c‖) := by
    unfold criticalCopies
    rw [Multiset.map_map, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro c _
    simp
  rw [hmap_norm] at hnorm1
  have hcrit_pos : ∀ c ∈ criticalCopies P, 0 < ‖c‖ := by
    intro c hc
    have h0 : c ≠ 0 := by
      intro hc0
      subst hc0
      have hroot : P.derivative.eval 0 = 0 := (Polynomial.mem_roots hP'_ne).mp hc
      rw [hP.2.2] at hroot
      exact one_ne_zero hroot
    exact norm_pos_iff.mpr h0
  have hprod_pos : 0 < ((criticalCopies P).map (fun c : ℂ => ‖c‖)).prod := by
    apply Multiset.prod_pos
    intro r hr
    rcases Multiset.mem_map.mp hr with ⟨c, hc, rfl⟩
    exact hcrit_pos c hc
  have hprod_inv :
      ((criticalCopies P).map (fun c : ℂ => ‖c‖⁻¹)).prod =
        (((criticalCopies P).map (fun c : ℂ => ‖c‖)).prod)⁻¹ := by
    have hcomp :
        (criticalCopies P).map (fun c : ℂ => ‖c‖⁻¹) =
          ((criticalCopies P).map (fun c : ℂ => ‖c‖)).map Inv.inv := by
      rw [Multiset.map_map]; rfl
    rw [hcomp, Multiset.prod_map_inv]
    simp
  have hGpow : critGeomMean P ^ (d - 1) = ((criticalCopies P).map (fun c : ℂ => ‖c‖⁻¹)).prod := by
    unfold critGeomMean
    rw [hP.1, one_div]
    have hnn : 0 ≤ ((criticalCopies P).map (fun c : ℂ => ‖c‖⁻¹)).prod := by
      rw [hprod_inv]
      exact inv_nonneg.mpr (le_of_lt hprod_pos)
    exact Real.rpow_inv_natCast_pow hnn (by omega)
  rw [hGpow, hprod_inv]
  rw [hP'_lead, norm_mul, Complex.norm_natCast] at hnorm1
  have hprod_ne : ((criticalCopies P).map (fun c : ℂ => ‖c‖)).prod ≠ 0 := ne_of_gt hprod_pos
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  field_simp [hd_ne, hprod_ne]
  linarith [hnorm1]

private lemma maxCritRadius_attained_sec3 {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P) :
    (∃ c ∈ criticalPoints P, maxCritRadius P = ‖c‖) ∧
    (∀ c ∈ criticalPoints P, ‖c‖ ≤ maxCritRadius P) ∧
    0 < maxCritRadius P := by
  have hset := criticalPoints_eq_coe_finset hd hP.1
  have hne : (criticalPointFinset P).Nonempty := criticalPointFinset_nonempty hd hP.1
  obtain ⟨c₀, hc₀_mem, hc₀_max⟩ :=
    Finset.exists_max_image (criticalPointFinset P) (fun c : ℂ => ‖c‖) hne
  have hc₀S : c₀ ∈ criticalPoints P := by rw [hset]; exact hc₀_mem
  have hgr : IsGreatest ((fun c : ℂ => ‖c‖) '' criticalPoints P) ‖c₀‖ :=
    ⟨⟨c₀, hc₀S, rfl⟩, by rintro _ ⟨c, hc, rfl⟩; rw [hset] at hc; exact hc₀_max c hc⟩
  have hsup : maxCritRadius P = ‖c₀‖ := hgr.csSup_eq
  have hc₀_ne0 : c₀ ≠ 0 := by
    intro h0; subst h0; exact one_ne_zero (by rw [← hP.2.2]; exact hc₀S)
  exact ⟨⟨c₀, hc₀S, hsup⟩, fun c hc => by rw [hsup]; rw [hset] at hc; exact hc₀_max c hc,
    by rw [hsup]; exact norm_pos_iff.mpr hc₀_ne0⟩

private lemma maxCritValue_le_D_mul_R {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P) :
    0 ≤ maxCritValue P ∧
    (∀ c ∈ criticalPoints P, ‖P.eval c‖ ≤ maxCritValue P) ∧
    maxCritValue P ≤ dualSmaleD0 P * maxCritRadius P := by
  have hset := criticalPoints_eq_coe_finset hd hP.1
  have hne : (criticalPointFinset P).Nonempty := criticalPointFinset_nonempty hd hP.1
  obtain ⟨c₀, hc₀_mem, hc₀_max⟩ :=
    Finset.exists_max_image (criticalPointFinset P) (fun c : ℂ => ‖P.eval c‖) hne
  have hc₀S : c₀ ∈ criticalPoints P := by rw [hset]; exact hc₀_mem
  have hgr : IsGreatest ((fun c : ℂ => ‖P.eval c‖) '' criticalPoints P) ‖P.eval c₀‖ :=
    ⟨⟨c₀, hc₀S, rfl⟩, by rintro _ ⟨c, hc, rfl⟩; rw [hset] at hc; exact hc₀_max c hc⟩
  have hsup : maxCritValue P = ‖P.eval c₀‖ := hgr.csSup_eq
  obtain ⟨_, hR_ge, _⟩ := maxCritRadius_attained_sec3 hd hP
  have ha0 : P.derivative.eval 0 ≠ 0 := by rw [hP.2.2]; exact one_ne_zero
  obtain ⟨_, _, hne0, _, hD_ge⟩ := dualSmaleD_attained d hd P hP.1 0 ha0
  have hle_DR : maxCritValue P ≤ dualSmaleD0 P * maxCritRadius P := by
    rw [hsup]
    have hc₀_pos : 0 < ‖c₀‖ := norm_pos_iff.mpr (hne0 c₀ hc₀S)
    have hsec : secantRatio P 0 c₀ = ‖P.eval c₀‖ / ‖c₀‖ := by
      unfold secantRatio
      rw [hP.2.1, hP.2.2, sub_zero, sub_zero, mul_one, norm_div]
    have h1 : ‖P.eval c₀‖ / ‖c₀‖ ≤ dualSmaleD0 P := by rw [← hsec]; exact hD_ge c₀ hc₀S
    have h2 : ‖P.eval c₀‖ ≤ dualSmaleD0 P * ‖c₀‖ := (div_le_iff₀ hc₀_pos).mp h1
    have hD_nn : 0 ≤ dualSmaleD0 P := le_trans (div_nonneg (norm_nonneg _) (le_of_lt hc₀_pos)) h1
    exact le_trans h2 (mul_le_mul_of_nonneg_left (hR_ge c₀ hc₀S) hD_nn)
  exact ⟨by rw [hsup]; exact norm_nonneg _,
    fun c hc => by rw [hsup]; rw [hset] at hc; exact hc₀_max c hc, hle_DR⟩

theorem prop_3_1_chebyshev_first_display
    (d : ℕ) (hd : 2 ≤ d) (P : ℂ[X]) (hP : IsNormalized d P) :
    ((maxCritRadius P * critGeomMean P) / 4) ^ (d - 1) / 2 ≤ (d : ℝ) * dualSmaleD0 P := by
  have hConn := fun d' hd' P' hdeg' T' hT' => lemniscate_connected d' hd' P' hdeg' T' hT'
  set R : ℝ := maxCritRadius P
  set G : ℝ := critGeomMean P
  set M : ℝ := maxCritValue P
  obtain ⟨⟨cR, hcR_crit, hcR_eq⟩, _, hR_pos⟩ := maxCritRadius_attained_sec3 hd hP
  obtain ⟨hM_nn, hM_ge, hM_le_DR⟩ := maxCritValue_le_D_mul_R hd hP
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlead_eq : ‖P.leadingCoeff‖ = G ^ (d - 1) / (d : ℝ) :=
    norm_leadingCoeff_eq_critGeomMean hd hP
  have hP_ne0 : P ≠ 0 := by
    intro h0; have := hP.1; rw [h0, Polynomial.natDegree_zero] at this; omega
  have hG_pos : 0 < G := by
    have hlead_pos : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP_ne0)
    have hpow_pos : 0 < G ^ (d - 1) := by
      have : 0 < G ^ (d - 1) / (d : ℝ) := hlead_eq ▸ hlead_pos
      exact (div_pos_iff_of_pos_right hd_pos).mp this
    by_contra hle
    have hGnn : 0 ≤ G := by
      dsimp [G, critGeomMean]
      apply Real.rpow_nonneg
      apply Multiset.prod_nonneg
      intro r hr
      rcases Multiset.mem_map.mp hr with ⟨c, _, rfl⟩
      exact inv_nonneg.mpr (norm_nonneg c)
    have hG0 : G = 0 := le_antisymm (not_lt.mp hle) hGnn
    rw [hG0, zero_pow (by omega)] at hpow_pos
    exact lt_irrefl 0 hpow_pos
  -- Rotate by u = cR / R so that u * R = cR
  set u : ℂ := cR / (R : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_div, ← hcR_eq, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR_pos),
      div_self (ne_of_gt hR_pos)]
  have hu_ne : u ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
  set Prot : ℂ[X] := P.comp (C u * X)
  have hProt_deg : Prot.natDegree = d := by
    dsimp [Prot]
    rw [Polynomial.natDegree_comp, hP.1, Polynomial.natDegree_C_mul_X _ hu_ne, mul_one]
  have hProt_lead : ‖Prot.leadingCoeff‖ = G ^ (d - 1) / (d : ℝ) := by
    dsimp [Prot]
    rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_C_mul_X _ hu_ne]; omega),
      hP.1, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X,
      mul_one, norm_mul, norm_pow, hu_norm, one_pow, mul_one, hlead_eq]
  have hProt_sp : Prot.Splits := IsAlgClosed.splits Prot
  have hProt_roots_card : Prot.roots.card = d := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hProt_sp, hProt_deg]
  -- Define monic real projection polynomial Q(x) = ∏_{ζ ∈ Prot.roots} (X - C ζ.re)
  set Q : ℝ[X] := (Prot.roots.map (fun ζ : ℂ => X - C ζ.re)).prod
  have hQ_monic : Q.Monic := by
    dsimp [Q]
    apply Polynomial.monic_multiset_prod_of_monic
    intro ζ _
    exact Polynomial.monic_X_sub_C ζ.re
  have hQ_deg : Q.natDegree = d := by
    dsimp [Q]
    have hrew : (Prot.roots.map (fun ζ : ℂ => X - C ζ.re)) =
        (Prot.roots.map Complex.re).map (fun r : ℝ => X - C r) := by
      rw [Multiset.map_map]; rfl
    rw [hrew, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map, hProt_roots_card]
  obtain ⟨x₀, hx₀_mem, hx₀_ge⟩ :=
    prop_3_1_chebyshev_minimal_deviation d (by omega) R hR_pos Q hQ_monic hQ_deg
  -- For every T > M, connectedness of {|P| < T} yields a point z with Re(z * star u) = x₀
  have hbound_T : ∀ T : ℝ, M < T → 2 * (R / 4) ^ d ≤ ((d : ℝ) / G ^ (d - 1)) * T := by
    intro T hT
    have hconn := hConn d hd P hP.1 T hT
    have h0_in : (0 : ℂ) ∈ {z : ℂ | ‖P.eval z‖ < T} := by
      show ‖P.eval 0‖ < T
      rw [hP.2.1, norm_zero]
      linarith
    have hcR_in : cR ∈ {z : ℂ | ‖P.eval z‖ < T} := by
      show ‖P.eval cR‖ < T
      exact lt_of_le_of_lt (hM_ge cR hcR_crit) hT
    have hproj_cont : ContinuousOn (fun z : ℂ => (z * star u).re) {z : ℂ | ‖P.eval z‖ < T} :=
      (Complex.continuous_re.comp (continuous_id.mul continuous_const)).continuousOn
    have himg_conn : IsPreconnected ((fun z : ℂ => (z * star u).re) '' {z : ℂ | ‖P.eval z‖ < T}) :=
      hconn.isPreconnected.image _ hproj_cont
    have h0_img : (0 : ℝ) ∈ (fun z : ℂ => (z * star u).re) '' {z : ℂ | ‖P.eval z‖ < T} :=
      ⟨0, h0_in, by simp⟩
    have hR_img : R ∈ (fun z : ℂ => (z * star u).re) '' {z : ℂ | ‖P.eval z‖ < T} := by
      refine ⟨cR, hcR_in, ?_⟩
      have hcR_eq_uR : cR = u * (R : ℂ) := by
        dsimp [u]
        have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR_pos)
        field_simp [hRne]
      have hu_star : u * star u = 1 := by
        have h1 := Complex.mul_conj u
        rw [Complex.normSq_eq_norm_sq, hu_norm, one_pow, Complex.ofReal_one] at h1
        exact h1
      dsimp only
      rw [hcR_eq_uR]
      have : u * (R : ℂ) * star u = (R : ℂ) := by
        calc
          u * (R : ℂ) * star u = (u * star u) * (R : ℂ) := by ring
          _ = 1 * (R : ℂ) := by rw [hu_star]
          _ = (R : ℂ) := one_mul _
      rw [this, Complex.ofReal_re]
    obtain ⟨z, hz_in, hz_re⟩ := himg_conn.Icc_subset h0_img hR_img hx₀_mem
    set w : ℂ := z * star u
    have hw_re : w.re = x₀ := hz_re
    have huw : u * w = z := by
      dsimp [w]
      have hu_star : u * star u = 1 := by
        have h1 := Complex.mul_conj u
        rw [Complex.normSq_eq_norm_sq, hu_norm, one_pow, Complex.ofReal_one] at h1
        exact h1
      calc
        u * (z * star u) = (u * star u) * z := by ring
        _ = 1 * z := by rw [hu_star]
        _ = z := one_mul z
    have hProt_w : ‖Prot.eval w‖ < T := by
      dsimp [Prot]
      rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, huw]
      exact hz_in
    -- Compare |Q.eval x₀| ≤ ∏ |w - ζ| = ‖Prot.eval w‖ / ‖Prot.leadingCoeff‖
    have hQ_le_prod : |Q.eval x₀| ≤ (Prot.roots.map (fun ζ : ℂ => ‖w - ζ‖)).prod := by
      dsimp [Q]
      rw [Polynomial.eval_multiset_prod]
      have hind : ∀ s : Multiset ℂ,
          |((s.map (fun ζ : ℂ => X - C ζ.re)).map (fun p => p.eval x₀)).prod| ≤
            (s.map (fun ζ : ℂ => ‖w - ζ‖)).prod := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | @cons ζ t ih =>
          simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C, abs_mul]
          have hstep : |x₀ - ζ.re| ≤ ‖w - ζ‖ := by
            rw [← hw_re, ← Complex.sub_re]
            exact Complex.abs_re_le_norm (w - ζ)
          exact mul_le_mul hstep ih (abs_nonneg _) (norm_nonneg _)
      exact hind Prot.roots
    have hProt_fac : ‖Prot.eval w‖ = ‖Prot.leadingCoeff‖ * (Prot.roots.map (fun ζ : ℂ => ‖w - ζ‖)).prod := by
      have hf := congr_arg (fun p : ℂ[X] => p.eval w) hProt_sp.eq_prod_roots
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod] at hf
      have hn := congr_arg norm hf
      rw [norm_mul, norm_multiset_prod_complex] at hn
      have hmap :
          ((Prot.roots.map (fun ζ : ℂ => X - C ζ)).map (fun p => p.eval w)).map norm =
            Prot.roots.map (fun ζ : ℂ => ‖w - ζ‖) := by
        rw [Multiset.map_map, Multiset.map_map]
        apply Multiset.map_congr rfl
        intro ζ _
        simp
      rw [hmap] at hn
      exact hn
    have hQ_lt : |Q.eval x₀| < ((d : ℝ) / G ^ (d - 1)) * T := by
      have hprod_eq : (Prot.roots.map (fun ζ : ℂ => ‖w - ζ‖)).prod =
          ((d : ℝ) / G ^ (d - 1)) * ‖Prot.eval w‖ := by
        rw [hProt_fac, hProt_lead]
        have hGn : G ^ (d - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hG_pos)
        field_simp [ne_of_gt hd_pos, hGn]
      have hmul_lt : ((d : ℝ) / G ^ (d - 1)) * ‖Prot.eval w‖ < ((d : ℝ) / G ^ (d - 1)) * T :=
        mul_lt_mul_of_pos_left hProt_w (by positivity)
      linarith
    exact le_of_lt (lt_of_le_of_lt hx₀_ge hQ_lt)
  -- Let T ↓ M
  have hbound_M : 2 * (R / 4) ^ d ≤ ((d : ℝ) / G ^ (d - 1)) * M := by
    by_contra hlt
    push Not at hlt
    set coeff : ℝ := (d : ℝ) / G ^ (d - 1)
    have hcoeff_pos : 0 < coeff := by dsimp [coeff]; positivity
    set ε : ℝ := (2 * (R / 4) ^ d - coeff * M) / (2 * coeff)
    have hε_pos : 0 < ε := by dsimp [ε]; exact div_pos (by linarith) (by positivity)
    have h1 := hbound_T (M + ε) (by linarith)
    have h2 : coeff * (M + ε) = (2 * (R / 4) ^ d + coeff * M) / 2 := by
      dsimp [ε]
      field_simp [ne_of_gt hcoeff_pos]
      ring
    linarith
  have hbound_DR : 2 * (R / 4) ^ d ≤ ((d : ℝ) / G ^ (d - 1)) * (dualSmaleD0 P * R) :=
    le_trans hbound_M (mul_le_mul_of_nonneg_left hM_le_DR (by positivity))
  -- Rearrange 2 * (R/4)^d ≤ (d / G^(d-1)) * D * R into ((R*G)/4)^(d-1) / 2 ≤ d * D
  have hpow_split : (R / 4) ^ d = (R / 4) ^ (d - 1) * (R / 4) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
  rw [hpow_split] at hbound_DR
  have hGpow_pos : 0 < G ^ (d - 1) := pow_pos hG_pos _
  have h1 := mul_le_mul_of_nonneg_left hbound_DR (le_of_lt hGpow_pos)
  have hLHS : G ^ (d - 1) * (2 * ((R / 4) ^ (d - 1) * (R / 4))) =
      (((R * G) / 4) ^ (d - 1) / 2) * R := by
    rw [div_pow, div_pow, mul_pow]
    ring
  have hRHS : G ^ (d - 1) * ((d : ℝ) / G ^ (d - 1) * (dualSmaleD0 P * R)) =
      ((d : ℝ) * dualSmaleD0 P) * R := by
    field_simp [ne_of_gt hGpow_pos]
  rw [hLHS, hRHS] at h1
  exact le_of_mul_le_mul_right h1 hR_pos

private lemma one_add_sq_div_two_le_cosh_sec3 (t : ℝ) (ht : 0 ≤ t) :
    1 + t ^ 2 / 2 ≤ Real.cosh t := by
  set u : ℝ := t / 2
  have hu : 0 ≤ u := by positivity
  set A : ℝ := 1 + u + u ^ 2 / 2
  have hA_ge1 : 1 ≤ A := by dsimp [A]; nlinarith only [hu]
  have hA_pos : 0 < A := by linarith only [hA_ge1]
  set E : ℝ := Real.exp u
  have hE_pos : 0 < E := Real.exp_pos u
  have hA_le_E : A ≤ E := by
    have hsum := Real.sum_le_exp_of_nonneg hu 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    dsimp only [A, E]
    linarith only [hsum]
  have hA_diff : t ≤ A - A⁻¹ := by
    have hid : (A - A⁻¹) - t = u ^ 4 / (4 * A) := by
      dsimp only [A, u]; field_simp [ne_of_gt hA_pos]; ring
    have hnn : 0 ≤ u ^ 4 / (4 * A) := by positivity
    linarith only [hid, hnn]
  have hE_diff : A - A⁻¹ ≤ E - E⁻¹ := by
    have hinv : E⁻¹ ≤ A⁻¹ := inv_anti₀ hA_pos hA_le_E
    linarith only [hA_le_E, hinv]
  have hsq : t ^ 2 ≤ (E - E⁻¹) ^ 2 := pow_le_pow_left₀ ht (le_trans hA_diff hE_diff) 2
  have hE_sq : (E - E⁻¹) ^ 2 = Real.exp t - 2 + Real.exp (-t) := by
    have h1 : E ^ 2 = Real.exp t := by
      dsimp only [E, u]; rw [sq, ← Real.exp_add]; congr 1; ring
    have h2 : (E⁻¹) ^ 2 = Real.exp (-t) := by rw [inv_pow, h1, Real.exp_neg]
    have h3 : E * E⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hE_pos)
    calc
      (E - E⁻¹) ^ 2 = E ^ 2 - 2 * (E * E⁻¹) + (E⁻¹) ^ 2 := by ring
      _ = Real.exp t - 2 + Real.exp (-t) := by rw [h1, h2, h3]; ring
  rw [hE_sq] at hsq
  rw [Real.cosh_eq]
  linarith only [hsq]

private lemma arcosh_le_of_le_cosh {u y : ℝ} (hu : 1 ≤ u) (hy : 0 ≤ y)
    (hle : u ≤ Real.cosh y) : Real.arcosh u ≤ y := by
  by_contra hgt
  push Not at hgt
  have _ha0 : 0 ≤ Real.arcosh u := Real.arcosh_nonneg hu
  have hea : 1 ≤ Real.exp y := Real.one_le_exp hy
  have heb : Real.exp y < Real.exp (Real.arcosh u) := Real.exp_lt_exp.mpr hgt
  have hea_pos : 0 < Real.exp y := Real.exp_pos y
  have heb_pos : 0 < Real.exp (Real.arcosh u) := Real.exp_pos _
  have hdiff :
      Real.cosh (Real.arcosh u) - Real.cosh y =
        (Real.exp (Real.arcosh u) - Real.exp y) *
          (Real.exp y * Real.exp (Real.arcosh u) - 1) /
          (2 * Real.exp y * Real.exp (Real.arcosh u)) := by
    rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg]
    field_simp [ne_of_gt hea_pos, ne_of_gt heb_pos]
    ring
  have hpos : 0 < Real.cosh (Real.arcosh u) - Real.cosh y := by
    rw [hdiff]
    exact div_pos (mul_pos (by linarith) (by nlinarith)) (by positivity)
  rw [Real.cosh_arcosh hu] at hpos
  linarith

theorem prop_3_2_arcosh_and_chebyshev_bounds :
    (∀ s : ℝ, 0 ≤ s → Real.arcosh (1 + 4 * s) ≤ Real.sqrt (8 * s)) ∧
    (∀ d : ℕ, 1 ≤ d → Real.arcosh (1 + 2 / (d : ℝ) ^ 2) ≤ 2 / (d : ℝ)) ∧
    (∀ (d : ℕ) (x : ℝ), 1 ≤ x →
      Real.cosh ((d : ℝ) * Real.arcosh x) ≤ Real.exp ((d : ℝ) * Real.arcosh x)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    apply arcosh_le_of_le_cosh (by linarith) (Real.sqrt_nonneg _)
    have h1 := one_add_sq_div_two_le_cosh_sec3 (Real.sqrt (8 * s)) (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)] at h1
    linarith
  · intro d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hge1 : (1 : ℝ) ≤ 1 + 2 / (d : ℝ) ^ 2 := by
      have : (0 : ℝ) ≤ 2 / (d : ℝ) ^ 2 := by positivity
      linarith
    apply arcosh_le_of_le_cosh hge1 (by positivity)
    have h1 := one_add_sq_div_two_le_cosh_sec3 (2 / (d : ℝ)) (by positivity)
    have hsq : (2 / (d : ℝ)) ^ 2 / 2 = 2 / (d : ℝ) ^ 2 := by ring
    rw [hsq] at h1
    exact h1
  · intro d x hx
    set t : ℝ := (d : ℝ) * Real.arcosh x
    have ht : 0 ≤ t := mul_nonneg (Nat.cast_nonneg d) (Real.arcosh_nonneg hx)
    rw [Real.cosh_eq]
    have hle : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
    linarith

end DualSmale.Proofs
end
end


section

/-
Copyright (C) Dave Goel 2026–now.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Adapted from v1.11, lean/DualSmale/Proofs/Section2And3Deep.lean.
This version selects dependencies, reorganizes declarations and updates them for version 4.36.
-/

noncomputable section

namespace DualSmale.Proofs
open DualSmale Polynomial Filter Set
open scoped Topology BigOperators Classical

theorem lemma_2_3_blaschke_schwarz_pick_lower (g : ℂ → ℂ)
    (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg_maps : MapsTo g (Metric.ball 0 1) (Metric.closedBall 0 1))
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hb : 2 * r / (1 + r ^ 2) < ‖g 0‖) :
    (∀ z ∈ Metric.closedBall (0 : ℂ) r, (‖g 0‖ - r) / (1 - ‖g 0‖ * r) ≤ ‖g z‖ ∧ g z ≠ 0) ∧
    (∀ z ∈ Metric.sphere (0 : ℂ) r, r ^ 2 < ‖z * g z‖) := by
  set w₀ : ℂ := g 0
  set b : ℝ := ‖w₀‖
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have hb_le1 : b ≤ 1 := by
    simpa [b, w₀, Metric.mem_closedBall, dist_zero_right] using hg_maps h0_mem
  have hr_lt_frac : r < 2 * r / (1 + r ^ 2) := by
    rw [lt_div_iff₀ (by positivity : 0 < 1 + r ^ 2)]
    have : 0 < r * (1 - r ^ 2) := mul_pos hr0 (by nlinarith)
    linarith
  have hr_lt_b : r < b := lt_trans hr_lt_frac hb
  have h1m_pos : 0 < 1 - b * r := by nlinarith
  have hfrac_pos : 0 < (b - r) / (1 - b * r) := div_pos (by linarith) h1m_pos
  have hlower_all : ∀ z ∈ Metric.closedBall (0 : ℂ) r, (b - r) / (1 - b * r) ≤ ‖g z‖ := by
    intro z hz
    have hz_norm : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    rcases eq_or_lt_of_le hb_le1 with hb1 | hb_lt1
    · -- Maximum modulus case: `‖g 0‖ = 1` forces `g` constant on `ball 0 1`
      have hmax : IsMaxOn (norm ∘ g) (Metric.ball (0 : ℂ) 1) 0 := by
        intro u hu
        simp only [Function.comp_apply]
        have hu_le : ‖g u‖ ≤ 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hg_maps hu
        rw [show ‖g 0‖ = 1 from hb1]
        exact hu_le
      have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
        (convex_ball (0 : ℂ) 1).isPreconnected Metric.isOpen_ball hg_diff h0_mem hmax
      have hgz : g z = w₀ := hconst hz_ball
      rw [hgz, show ‖w₀‖ = 1 from hb1, hb1]
      have h1mr : 1 - 1 * r ≠ 0 := by linarith
      field_simp [h1mr]
      exact le_rfl
    · -- Interior case: `b < 1`, apply Schwarz lemma to Möbius composition `h`
      set h : ℂ → ℂ := fun u => (g u - w₀) / (1 - star w₀ * g u)
      have hden_ne : ∀ u ∈ Metric.ball (0 : ℂ) 1, 1 - star w₀ * g u ≠ 0 := by
        intro u hu
        have hgu : ‖g u‖ ≤ 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hg_maps hu
        have hmul_lt : ‖star w₀ * g u‖ < 1 := by
          rw [norm_mul, norm_star]
          calc
            b * ‖g u‖ ≤ b * 1 := mul_le_mul_of_nonneg_left hgu (norm_nonneg _)
            _ = b := mul_one b
            _ < 1 := hb_lt1
        intro h0
        have h1 : star w₀ * g u = 1 := sub_eq_zero.mp h0 |>.symm
        rw [h1, norm_one] at hmul_lt
        exact lt_irrefl 1 hmul_lt
      have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) := by
        dsimp [h]
        exact (hg_diff.sub (differentiableOn_const w₀)).div
          ((differentiableOn_const (1 : ℂ)).sub ((differentiableOn_const (star w₀)).mul hg_diff))
          hden_ne
      have hh_maps : MapsTo h (Metric.ball 0 1) (Metric.closedBall 0 1) := by
        intro u hu
        rw [Metric.mem_closedBall, dist_zero_right]
        dsimp [h]
        rw [norm_div]
        have hden_pos : 0 < ‖1 - star w₀ * g u‖ := norm_pos_iff.mpr (hden_ne u hu)
        refine (div_le_one hden_pos).mpr ?_
        have hgu : ‖g u‖ ≤ 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hg_maps hu
        have hsq_diff : ‖1 - star w₀ * g u‖ ^ 2 - ‖g u - w₀‖ ^ 2 =
            (1 - ‖w₀‖ ^ 2) * (1 - ‖g u‖ ^ 2) := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
            ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
          simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
            Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
            Complex.conj_re, Complex.conj_im]
          ring
        have hnn : 0 ≤ (1 - ‖w₀‖ ^ 2) * (1 - ‖g u‖ ^ 2) := by
          have h1 : 0 ≤ 1 - ‖w₀‖ ^ 2 := by nlinarith [norm_nonneg w₀]
          have h2 : 0 ≤ 1 - ‖g u‖ ^ 2 := by nlinarith [norm_nonneg (g u)]
          exact mul_nonneg h1 h2
        have hsq_le : ‖g u - w₀‖ ^ 2 ≤ ‖1 - star w₀ * g u‖ ^ 2 := by linarith
        nlinarith [norm_nonneg (g u - w₀), norm_nonneg (1 - star w₀ * g u)]
      have hh0 : h 0 = 0 := by
        dsimp [h, w₀]
        simp
      have hschwarz : ‖h z‖ ≤ ‖z‖ :=
        Complex.norm_le_norm_of_mapsTo_ball hh_diff hh_maps hh0
          (by simpa [Metric.mem_ball, dist_zero_right] using hz_ball)
      have hhz_le : ‖h z‖ ≤ r := le_trans hschwarz hz_norm
      have hden_pos : 0 < ‖1 - star w₀ * g z‖ := norm_pos_iff.mpr (hden_ne z hz_ball)
      have hratio : ‖g z - w₀‖ ≤ r * ‖1 - star w₀ * g z‖ := by
        have hdiv : ‖g z - w₀‖ / ‖1 - star w₀ * g z‖ ≤ r := by
          simpa [h, norm_div] using hhz_le
        exact (div_le_iff₀ hden_pos).mp hdiv
      have hsq : ‖g z - w₀‖ ^ 2 ≤ r ^ 2 * ‖1 - star w₀ * g z‖ ^ 2 := by
        have h1 : ‖g z - w₀‖ ^ 2 ≤ (r * ‖1 - star w₀ * g z‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hratio 2
        simpa [mul_pow] using h1
      set x : ℝ := ‖g z‖
      have hre_le : (star w₀ * g z).re ≤ b * x := by
        calc
          (star w₀ * g z).re ≤ ‖star w₀ * g z‖ := Complex.re_le_norm _
          _ = b * x := by rw [norm_mul, norm_star]
      have hexp1 : ‖g z - w₀‖ ^ 2 = x ^ 2 - 2 * (star w₀ * g z).re + b ^ 2 := by
        dsimp [x, b]
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.conj_re, Complex.conj_im]
        ring
      have hexp2 : ‖1 - star w₀ * g z‖ ^ 2 = 1 - 2 * (star w₀ * g z).re + b ^ 2 * x ^ 2 := by
        dsimp [x, b]
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
          Complex.one_im, Complex.mul_re, Complex.mul_im,
          Complex.conj_re, Complex.conj_im]
        ring
      rw [hexp1, hexp2] at hsq
      have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
      have hquad : ((1 - b * r) * x - (b - r)) * ((1 + b * r) * x - (b + r)) ≤ 0 := by
        have hid :
            ((1 - b * r) * x - (b - r)) * ((1 + b * r) * x - (b + r)) =
              (x ^ 2 - 2 * (star w₀ * g z).re + b ^ 2 -
                r ^ 2 * (1 - 2 * (star w₀ * g z).re + b ^ 2 * x ^ 2)) -
              2 * (1 - r ^ 2) * (b * x - (star w₀ * g z).re) := by
          ring
        rw [hid]
        nlinarith
      by_contra hlt
      push Not at hlt
      have hf1 : (1 - b * r) * x - (b - r) < 0 := by
        have := (lt_div_iff₀ h1m_pos).mp hlt
        linarith
      have hbr_pos : 0 < 1 + b * r := by positivity
      have hlt2 : x < (b + r) / (1 + b * r) := by
        have hcomp : (b - r) / (1 - b * r) < (b + r) / (1 + b * r) := by
          rw [div_lt_div_iff₀ h1m_pos hbr_pos]
          have : 0 < 2 * r * (1 - b ^ 2) := mul_pos (by positivity) (by nlinarith [norm_nonneg w₀])
          linarith
        exact lt_trans hlt hcomp
      have hf2 : (1 + b * r) * x - (b + r) < 0 := by
        have := (lt_div_iff₀ hbr_pos).mp hlt2
        linarith
      have hprod_pos : 0 < ((1 - b * r) * x - (b - r)) * ((1 + b * r) * x - (b + r)) :=
        mul_pos_of_neg_of_neg hf1 hf2
      linarith
  refine ⟨?_, ?_⟩
  · intro z hz
    have hle := hlower_all z hz
    refine ⟨hle, ?_⟩
    exact norm_pos_iff.mp (lt_of_lt_of_le hfrac_pos hle)
  · intro z hz
    have hz_norm : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hz_cb : z ∈ Metric.closedBall (0 : ℂ) r := by
      rw [Metric.mem_closedBall, dist_zero_right, hz_norm]
    have hle := hlower_all z hz_cb
    have hstrict : r < (b - r) / (1 - b * r) := by
      rw [lt_div_iff₀ h1m_pos]
      have h1 : 2 * r < b * (1 + r ^ 2) := (div_lt_iff₀ (by positivity : 0 < 1 + r ^ 2)).mp hb
      linarith
    rw [norm_mul, hz_norm]
    calc
      r ^ 2 = r * r := sq r
      _ < r * ((b - r) / (1 - b * r)) := mul_lt_mul_of_pos_left hstrict hr0
      _ ≤ r * ‖g z‖ := mul_le_mul_of_nonneg_left hle (le_of_lt hr0)

private def chebPolyDeep : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => 2 * X * chebPolyDeep (n + 1) - chebPolyDeep n

private lemma chebPolyDeep_natDegree_le : ∀ n : ℕ, (chebPolyDeep n).natDegree ≤ n
  | 0 => by simp [chebPolyDeep]
  | 1 => by simp [chebPolyDeep]
  | n + 2 => by
    simp only [chebPolyDeep]
    have h1 := chebPolyDeep_natDegree_le (n + 1)
    have h2 := chebPolyDeep_natDegree_le n
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by omega))
    refine le_trans Polynomial.natDegree_mul_le ?_
    have h2X : (2 * X : ℝ[X]).natDegree ≤ 1 :=
      le_trans Polynomial.natDegree_mul_le (by simp)
    omega

private lemma chebPolyDeep_eval_cos : ∀ (n : ℕ) (θ : ℝ),
    (chebPolyDeep n).eval (Real.cos θ) = Real.cos ((n : ℝ) * θ)
  | 0, θ => by simp [chebPolyDeep]
  | 1, θ => by simp [chebPolyDeep]
  | n + 2, θ => by
    simp only [chebPolyDeep, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, chebPolyDeep_eval_cos (n + 1) θ, chebPolyDeep_eval_cos n θ]
    have h1 : (((n + 2 : ℕ) : ℝ) * θ) = ((n + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    have h2 : ((n : ℝ) * θ) = ((n + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    ring

private lemma chebPolyDeep_eval_cosh : ∀ (n : ℕ) (η : ℝ),
    (chebPolyDeep n).eval (Real.cosh η) = Real.cosh ((n : ℝ) * η)
  | 0, η => by simp [chebPolyDeep]
  | 1, η => by simp [chebPolyDeep]
  | n + 2, η => by
    simp only [chebPolyDeep, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, chebPolyDeep_eval_cosh (n + 1) η, chebPolyDeep_eval_cosh n η]
    have h1 : (((n + 2 : ℕ) : ℝ) * η) = ((n + 1 : ℕ) : ℝ) * η + η := by push_cast; ring
    have h2 : ((n : ℝ) * η) = ((n + 1 : ℕ) : ℝ) * η - η := by push_cast; ring
    rw [h1, h2, Real.cosh_add, Real.cosh_sub]
    ring

private lemma lagrange_interpolation_deep {F : Type*} [Field F] {d : ℕ}
    (P : F[X]) (hdeg : P.natDegree ≤ d) (w : Fin (d + 1) → F) (hinj : Function.Injective w) :
    P = ∑ j : Fin (d + 1),
      C (P.eval (w j)) * ∏ k ∈ Finset.univ.erase j, (C (w j - w k)⁻¹ * (X - C (w k))) := by
  set L : F[X] := ∑ j : Fin (d + 1),
    C (P.eval (w j)) * ∏ k ∈ Finset.univ.erase j, (C (w j - w k)⁻¹ * (X - C (w k)))
  have hL_deg : L.natDegree ≤ d := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le d, ?_⟩
    intro j _
    simp only [Function.comp_apply]
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    have hterm : ∀ k ∈ Finset.univ.erase j,
        (C (w j - w k)⁻¹ * (X - C (w k))).natDegree ≤ 1 := by
      intro k _
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_sub_C]
    calc
      ∑ k ∈ Finset.univ.erase j, (C (w j - w k)⁻¹ * (X - C (w k))).natDegree
          ≤ ∑ _k ∈ Finset.univ.erase j, (1 : ℕ) :=
            Finset.sum_le_sum (f := fun k => (C (w j - w k)⁻¹ * (X - C (w k))).natDegree)
              (g := fun _ => (1 : ℕ)) hterm
      _ = (Finset.univ.erase j).card := by simp
      _ = d := by simp [Finset.card_erase_of_mem]
  have hLeval : ∀ i : Fin (d + 1), L.eval (w i) = P.eval (w i) := by
    intro i
    dsimp [L]
    rw [Polynomial.eval_finsetSum, Finset.sum_eq_single i]
    · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hprod1 : ∏ k ∈ Finset.univ.erase i,
          (C (w i - w k)⁻¹ * (X - C (w k))).eval (w i) = 1 := by
        apply Finset.prod_eq_one
        intro k hk
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        have hne : w i - w k ≠ 0 := sub_ne_zero.mpr (fun h => hki (hinj h.symm))
        simp [inv_mul_cancel₀ hne]
      rw [hprod1, mul_one]
    · intro j _ hji
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩
      have hzero : ∏ k ∈ Finset.univ.erase j,
          (C (w j - w k)⁻¹ * (X - C (w k))).eval (w i) = 0 :=
        Finset.prod_eq_zero hi_mem (by simp)
      rw [hzero, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  by_contra hne
  have hdiff_ne : P - L ≠ 0 := sub_ne_zero.mpr hne
  have hdiff_deg : (P - L).natDegree ≤ d :=
    le_trans (Polynomial.natDegree_sub_le P L) (max_le hdeg hL_deg)
  have hroots_sub : Finset.image w Finset.univ ⊆ (P - L).roots.toFinset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hdiff_ne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, hLeval i, sub_self]
  have hcard1 : (Finset.image w Finset.univ).card = d + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hcard2 : (P - L).roots.toFinset.card ≤ (P - L).roots.card := Multiset.toFinset_card_le _
  have hcard3 : (P - L).roots.card ≤ (P - L).natDegree := Polynomial.card_roots' _
  have hcard_le : (Finset.image w Finset.univ).card ≤ (P - L).roots.toFinset.card :=
    Finset.card_le_card hroots_sub
  omega

private lemma poly_deriv_zero_le_div_radius_deep {d : ℕ} (hd : 1 ≤ d)
    (P : ℂ[X]) (hdeg : P.natDegree ≤ d) {r M : ℝ} (hr : 0 < r)
    (hbound : ∀ z : ℂ, ‖z‖ = r → ‖P.eval z‖ ≤ M) :
    ‖P.derivative.eval 0‖ ≤ M / r := by
  set N : ℕ := d + 1
  have hN_pos : 0 < N := by omega
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hNC_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp [ζ]
    have hre : (2 * Real.pi * Complex.I / (N : ℂ)).re = 0 := by
      have : (2 * Real.pi * Complex.I / (N : ℂ)) =
          (((2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this]; simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hζ_pow_N : ζ ^ N = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have : (N : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [hNC_ne]
    rw [this, Complex.exp_two_pi_mul_I]
  have hζ_pow_ne1 : ∀ k : ℕ, 0 < k → k < N → ζ ^ k ≠ 1 := by
    intro k hk0 hkN h1
    dsimp [ζ] at h1
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨n, hn⟩
    have hmul : (k : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) =
        (((2 * Real.pi * (k : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : (n : ℂ) * (2 * Real.pi * Complex.I) =
        ((((n : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hmul, h2] at hn
    have him := congr_arg Complex.im hn
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero] at him
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hkn : (k : ℝ) / (N : ℝ) = (n : ℝ) := by
      have : 2 * Real.pi * ((k : ℝ) / (N : ℝ)) = 2 * Real.pi * (n : ℝ) := by
        rw [← mul_div_assoc, him]; ring
      exact mul_left_cancel₀ (ne_of_gt hpi) this
    have hlt1 : (k : ℝ) / (N : ℝ) < 1 := (div_lt_one hNR_pos).mpr (Nat.cast_lt.mpr hkN)
    have hgt0 : 0 < (k : ℝ) / (N : ℝ) := div_pos (Nat.cast_pos.mpr hk0) hNR_pos
    have hn_gt : (0 : ℤ) < n := by exact_mod_cast (hkn ▸ hgt0)
    have hn_lt : n < (1 : ℤ) := by exact_mod_cast (hkn ▸ hlt1)
    omega
  have hgeom : ∀ j : ℕ, j ≤ d →
      ∑ m ∈ Finset.range N, (ζ ^ j) ^ m * (ζ⁻¹) ^ m = if j = 1 then (N : ℂ) else 0 := by
    intro j hj
    have hprod_eq : ∀ m : ℕ, (ζ ^ j) ^ m * (ζ⁻¹) ^ m = (ζ ^ j * ζ⁻¹) ^ m := fun m =>
      (mul_pow _ _ m).symm
    simp_rw [hprod_eq]
    by_cases hj1 : j = 1
    · subst hj1
      have hζne : ζ ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hζ_norm; norm_num at hζ_norm
      simp [pow_one, mul_inv_cancel₀ hζne]
    · simp only [hj1, ↓reduceIte]
      set q : ℂ := ζ ^ j * ζ⁻¹
      have hqN : q ^ N = 1 := by
        dsimp [q]
        rw [mul_pow, ← pow_mul, mul_comm j N, pow_mul, hζ_pow_N, one_pow, one_mul,
          inv_pow, hζ_pow_N, inv_one]
      have hq_ne1 : q ≠ 1 := by
        intro h1
        have hζne : ζ ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hζ_norm; norm_num at hζ_norm
        by_cases hj0 : j = 0
        · subst hj0
          dsimp [q] at h1
          rw [pow_zero, one_mul, inv_eq_one] at h1
          exact hζ_pow_ne1 1 (by omega) (by omega) (by simpa using h1)
        · have hq_eq : q = ζ ^ (j - 1) := by
            dsimp [q]
            have hsplit : j = (j - 1) + 1 := by omega
            conv_lhs => rw [hsplit, pow_succ]
            rw [mul_assoc, mul_inv_cancel₀ hζne, mul_one]
          rw [hq_eq] at h1
          exact hζ_pow_ne1 (j - 1) (by omega) (by omega) h1
      have hsum := geom_sum_mul q N
      rw [hqN, sub_self] at hsum
      exact (mul_eq_zero.mp hsum).resolve_right (sub_ne_zero.mpr hq_ne1)
  have havg :
      ∑ m ∈ Finset.range N, P.eval ((r : ℂ) * ζ ^ m) * (ζ⁻¹) ^ m =
        (N : ℂ) * (P.coeff 1 * (r : ℂ)) := by
    have hPsum : ∀ z : ℂ, P.eval z = ∑ j ∈ Finset.range (d + 1), P.coeff j * z ^ j := by
      intro z
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    simp_rw [hPsum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ j ∈ Finset.range (d + 1),
        ∑ m ∈ Finset.range N, P.coeff j * ((r : ℂ) * ζ ^ m) ^ j * (ζ⁻¹) ^ m =
          if j = 1 then (N : ℂ) * (P.coeff 1 * (r : ℂ)) else 0 := by
      intro j hj
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hrew : ∀ m : ℕ,
          P.coeff j * ((r : ℂ) * ζ ^ m) ^ j * (ζ⁻¹) ^ m =
            (P.coeff j * (r : ℂ) ^ j) * ((ζ ^ j) ^ m * (ζ⁻¹) ^ m) := by
        intro m
        rw [mul_pow, ← pow_mul, mul_comm m j, pow_mul]
        ring
      simp_rw [hrew, ← Finset.mul_sum, hgeom j hjd]
      split_ifs with hj1
      · subst hj1; ring
      · ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range (d + 1)) 1]
    have h1mem : 1 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
    simp [h1mem]
  have hderiv0 : P.derivative.eval 0 = P.coeff 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp
  rw [hderiv0, le_div_iff₀ hr]
  have hnorm_eq :
      ‖∑ m ∈ Finset.range N, P.eval ((r : ℂ) * ζ ^ m) * (ζ⁻¹) ^ m‖ =
        (N : ℝ) * (‖P.coeff 1‖ * r) := by
    rw [havg, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hr)]
  have hnorm_le :
      ‖∑ m ∈ Finset.range N, P.eval ((r : ℂ) * ζ ^ m) * (ζ⁻¹) ^ m‖ ≤ (N : ℝ) * M := by
    calc
      ‖∑ m ∈ Finset.range N, P.eval ((r : ℂ) * ζ ^ m) * (ζ⁻¹) ^ m‖
          ≤ ∑ m ∈ Finset.range N, ‖P.eval ((r : ℂ) * ζ ^ m) * (ζ⁻¹) ^ m‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.range N, M := by
          apply Finset.sum_le_sum
          intro m _
          rw [norm_mul, norm_pow, norm_inv, hζ_norm, inv_one, one_pow, mul_one]
          apply hbound
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr),
            norm_pow, hζ_norm, one_pow, mul_one]
      _ = (N : ℝ) * M := by simp
  rw [hnorm_eq] at hnorm_le
  nlinarith

private lemma circleAverage_log_norm_sub_eq_logPos {a : ℂ} (ha : a ≠ 0) {r : ℝ} (hr : 0 < r) :
    Real.circleAverage (fun z => Real.log ‖z - a‖) 0 r - Real.log ‖a‖ = logPos (r / ‖a‖) := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog (ne_of_gt hr)]
  simp only [zero_sub, norm_neg, Real.posLog_def, Pi.sup_apply, Pi.zero_apply]
  change Real.log r + max 0 (Real.log (r⁻¹ * ‖a‖)) - Real.log ‖a‖ = logPos (r / ‖a‖)
  have hlog_inv : Real.log (r⁻¹ * ‖a‖) = Real.log ‖a‖ - Real.log r := by
    rw [Real.log_mul (ne_of_gt (inv_pos.mpr hr)) (ne_of_gt ha_pos), Real.log_inv]
    ring
  have hlog_div : Real.log (r / ‖a‖) = Real.log r - Real.log ‖a‖ :=
    Real.log_div (ne_of_gt hr) (ne_of_gt ha_pos)
  unfold logPos
  rw [hlog_inv, hlog_div]
  rcases le_or_gt ‖a‖ r with hle | hgt
  · have h1 : Real.log ‖a‖ - Real.log r ≤ 0 := by
      have := Real.log_le_log ha_pos hle; linarith
    have h2 : 0 ≤ Real.log r - Real.log ‖a‖ := by linarith
    rw [max_eq_left h1, max_eq_right h2]
    ring
  · have h1 : 0 ≤ Real.log ‖a‖ - Real.log r := by
      have := Real.log_le_log hr (le_of_lt hgt); linarith
    have h2 : Real.log r - Real.log ‖a‖ ≤ 0 := by linarith
    rw [max_eq_right h1, max_eq_left h2]
    ring

private lemma poly_jensen_le (Q : ℂ[X]) (hQ0 : Q.eval 0 = 1)
    {r B : ℝ} (hr : 0 < r) (_hB : 0 < B)
    (hbound : ∀ z : ℂ, ‖z‖ = r → ‖Q.eval z‖ ≤ B) :
    (Q.roots.map (fun c => logPos (r / ‖c‖))).sum ≤ Real.log B := by
  have hQ_ne : Q ≠ 0 := by
    intro h0; rw [h0, Polynomial.eval_zero] at hQ0; exact zero_ne_one hQ0
  have hroots_ne0 : ∀ c ∈ Q.roots, c ≠ 0 := by
    intro c hc hc0
    subst hc0
    have hr0 : Q.eval 0 = 0 := (Polynomial.mem_roots hQ_ne).mp hc
    rw [hQ0] at hr0
    exact one_ne_zero hr0
  -- Enumerate Q.roots via a Fin list
  set L : List ℂ := Q.roots.toList
  have hL_coe : (L : Multiset ℂ) = Q.roots := Multiset.coe_toList Q.roots
  set m : ℕ := L.length
  set cs : Fin m → ℂ := fun i => L.get i
  have hcs_eq : ((List.ofFn cs : List ℂ) : Multiset ℂ) = Q.roots := by
    have : List.ofFn cs = L := List.ofFn_get L
    rw [this, hL_coe]
  have hcs_ne0 : ∀ i : Fin m, cs i ≠ 0 := by
    intro i
    apply hroots_ne0
    rw [← hcs_eq]
    exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
  -- Exact factorization Q(z) = ∏ i, (z - cs i) / (-cs i)
  have hQ_fac : ∀ z : ℂ, Q.eval z = ∏ i : Fin m, ((z - cs i) / (-cs i)) := by
    have hsp : Q.Splits := IsAlgClosed.splits Q
    have hprod_eval : ∀ z : ℂ, Q.eval z = Q.leadingCoeff * ∏ i : Fin m, (z - cs i) := by
      intro z
      have hf := congr_arg (fun p : ℂ[X] => p.eval z) hsp.eq_prod_roots
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, ← hcs_eq] at hf
      have hmap : (((List.ofFn cs : List ℂ) : Multiset ℂ).map (fun r => X - C r)).map
          (fun p => p.eval z) = ((List.ofFn (fun i : Fin m => z - cs i) : List ℂ) : Multiset ℂ) := by
        rw [Multiset.map_map, Multiset.map_coe, List.map_ofFn]
        congr 1
        ext i
        simp
      rw [hmap, Multiset.prod_coe, List.prod_ofFn] at hf
      exact hf
    have h0 := hprod_eval 0
    rw [hQ0] at h0
    simp only [zero_sub] at h0
    have hden_ne : (∏ i : Fin m, (-cs i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => neg_ne_zero.mpr (hcs_ne0 i))
    have hlead : Q.leadingCoeff = (∏ i : Fin m, (-cs i))⁻¹ := by
      have := congr_arg (fun w : ℂ => w * (∏ i : Fin m, (-cs i))⁻¹) h0
      simp only [one_mul, mul_assoc, mul_inv_cancel₀ hden_ne, mul_one] at this
      exact this.symm
    intro z
    rw [hprod_eval z, hlead, Finset.prod_div_distrib, div_eq_inv_mul]
  -- Pointwise equality outside the finite set of roots
  set F : ℂ → ℝ := fun z => ∑ i : Fin m, (Real.log ‖z - cs i‖ - Real.log ‖cs i‖)
  set G : ℂ → ℝ := fun z => if Q.eval z = 0 then Real.log B else Real.log ‖Q.eval z‖
  have hS_fin : ({z : ℂ | Q.eval z = 0}).Finite := by
    have hsub : {z : ℂ | Q.eval z = 0} ⊆ (Q.roots.toFinset : Set ℂ) := by
      intro z hz
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr hz)
    exact (Q.roots.toFinset.finite_toSet).subset hsub
  have hFG_codisc : F =ᶠ[codiscreteWithin (Metric.sphere (0 : ℂ) |r|)] G := by
    have hcompl : ({z : ℂ | Q.eval z = 0})ᶜ ∈ codiscreteWithin (Metric.sphere (0 : ℂ) |r|) := by
      rw [mem_codiscreteWithin]
      intro x _
      rw [Filter.disjoint_principal_right]
      have hfin : ({z : ℂ | Q.eval z = 0} \ {x}).Finite := hS_fin.sdiff
      have hopen : IsOpen ({z : ℂ | Q.eval z = 0} \ {x})ᶜ := hfin.isClosed.isOpen_compl
      have hx_in : x ∈ ({z : ℂ | Q.eval z = 0} \ {x})ᶜ := by simp
      have hmem : ({z : ℂ | Q.eval z = 0} \ {x})ᶜ ∩ {x}ᶜ ∈ 𝓝[≠] x :=
        inter_mem (mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hx_in)) self_mem_nhdsWithin
      refine Filter.mem_of_superset hmem ?_
      intro y hy
      simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_inter_iff,
        not_and, not_not] at hy ⊢
      intro _ hQy
      exact hy.2 (hy.1 hQy)
    filter_upwards [hcompl] with z hz
    have hQz_ne : Q.eval z ≠ 0 := hz
    dsimp [F, G]
    simp only [hQz_ne, ↓reduceIte]
    rw [hQ_fac z, norm_prod]
    have hterm_ne : ∀ i : Fin m, ‖(z - cs i) / (-cs i)‖ ≠ 0 := by
      intro i
      apply norm_ne_zero_iff.mpr
      intro h0
      apply hQz_ne
      rw [hQ_fac z]
      exact Finset.prod_eq_zero (Finset.mem_univ i) h0
    rw [Real.log_prod (fun i _ => hterm_ne i)]
    apply Finset.sum_congr rfl
    intro i _
    have hnum_ne : ‖z - cs i‖ ≠ 0 := by
      intro h0
      apply hterm_ne i
      rw [norm_div, h0, zero_div]
    have hden_ne : ‖cs i‖ ≠ 0 := norm_ne_zero_iff.mpr (hcs_ne0 i)
    rw [norm_div, norm_neg, Real.log_div hnum_ne hden_ne]
  -- Circle integrability of each term `fun z => log ‖z - cs i‖ - log ‖cs i‖`
  have hint_term : ∀ i : Fin m, CircleIntegrable (fun z => Real.log ‖z - cs i‖ - Real.log ‖cs i‖) 0 r := by
    intro i
    have h1 : CircleIntegrable (fun z => Real.log ‖z - cs i‖) 0 r :=
      (analyticOnNhd_id.sub analyticOnNhd_const).meromorphicOn.circleIntegrable_log_norm
    exact h1.sub (circleIntegrable_const _ _ _)
  have hint_F : CircleIntegrable F 0 r := by
    have hsum := CircleIntegrable.sum Finset.univ (fun i _ => hint_term i)
    have hfun : (∑ i : Fin m, fun z => Real.log ‖z - cs i‖ - Real.log ‖cs i‖) = F := by
      ext z; simp [F]
    rwa [hfun] at hsum
  have hint_G : CircleIntegrable G 0 r := by
    unfold CircleIntegrable at hint_F ⊢
    apply hint_F.congr_ae
    have hcod := circleMap_preimage_codiscrete (ne_of_gt hr) hFG_codisc
    exact ae_restrict_le_codiscreteWithin measurableSet_uIoc
      (codiscreteWithin_mono (by tauto) hcod)
  -- Evaluate circleAverage F 0 r = ∑ logPos(r / ‖cs i‖)
  have havg_F : Real.circleAverage F 0 r = (Q.roots.map (fun c => logPos (r / ‖c‖))).sum := by
    dsimp [F]
    rw [Real.circleAverage_fun_sum (fun i _ => hint_term i)]
    have hterm_eq : ∀ i : Fin m,
        Real.circleAverage (fun z => Real.log ‖z - cs i‖ - Real.log ‖cs i‖) 0 r =
          logPos (r / ‖cs i‖) := by
      intro i
      have h1 : CircleIntegrable (fun z => Real.log ‖z - cs i‖) 0 r :=
        (analyticOnNhd_id.sub analyticOnNhd_const).meromorphicOn.circleIntegrable_log_norm
      have hsub_eq : (fun z => Real.log ‖z - cs i‖ - Real.log ‖cs i‖) =
          (fun z => Real.log ‖z - cs i‖) - (fun _ => Real.log ‖cs i‖) := rfl
      rw [hsub_eq, Real.circleAverage_sub h1 (circleIntegrable_const _ _ _), Real.circleAverage_const,
        circleAverage_log_norm_sub_eq_logPos (hcs_ne0 i) hr]
    simp_rw [hterm_eq]
    rw [← hcs_eq, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
    rfl
  -- Bound circleAverage G 0 r ≤ Real.log B
  have havg_G_le : Real.circleAverage G 0 r ≤ Real.log B := by
    apply Real.circleAverage_mono_on_of_le_circle hint_G
    intro z hz
    have hz_norm : ‖z‖ = r := by
      simpa [Metric.mem_sphere, dist_zero_right, abs_of_pos hr] using hz
    dsimp [G]
    split_ifs with h0
    · exact le_rfl
    · exact Real.log_le_log (norm_pos_iff.mpr h0) (hbound z hz_norm)
  rw [← havg_F, Real.circleAverage_congr_codiscreteWithin hFG_codisc (ne_of_gt hr)]
  exact havg_G_le

theorem prop_3_2_radial_tail
    (d : ℕ) (hd : 2 ≤ d) (P : ℂ[X]) (hP : IsNormalized d P)
    (s : ℝ) (hs : 0 < s) :
    let R := maxCritRadius P
    let X := (d : ℝ) * dualSmaleD0 P
    ((criticalCopies P).map (fun c => logPos (s / (‖c‖ / R)))).sum ≤
      Real.log (X / ((d : ℝ) * s)) + (d : ℝ) * Real.arcosh (1 + 4 * s) ∧
    Real.log (X / ((d : ℝ) * s)) + (d : ℝ) * Real.arcosh (1 + 4 * s) ≤
      Real.log (X / ((d : ℝ) * s)) + (d : ℝ) * Real.sqrt (8 * s) := by
  have hConn := fun d' hd' P' hdeg' T' hT' => lemniscate_connected d' hd' P' hdeg' T' hT'
  dsimp only
  set R : ℝ := maxCritRadius P
  set Xv : ℝ := (d : ℝ) * dualSmaleD0 P
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Second conjunct immediately from `prop_3_2_arcosh_and_chebyshev_bounds`
  have hsecond :
      Real.log (Xv / ((d : ℝ) * s)) + (d : ℝ) * Real.arcosh (1 + 4 * s) ≤
        Real.log (Xv / ((d : ℝ) * s)) + (d : ℝ) * Real.sqrt (8 * s) := by
    have har := prop_3_2_arcosh_and_chebyshev_bounds.1 s (le_of_lt hs)
    nlinarith
  -- Attain maxCritRadius and maxCritValue
  have hset := criticalPoints_eq_coe_finset hd hP.1
  have hne : (criticalPointFinset P).Nonempty := criticalPointFinset_nonempty hd hP.1
  obtain ⟨cR, hcR_mem, hcR_max⟩ :=
    Finset.exists_max_image (criticalPointFinset P) (fun c : ℂ => ‖c‖) hne
  have hcR_crit : cR ∈ criticalPoints P := by rw [hset]; exact hcR_mem
  have hR_eq : R = ‖cR‖ := by
    have hgr : IsGreatest ((fun c : ℂ => ‖c‖) '' criticalPoints P) ‖cR‖ :=
      ⟨⟨cR, hcR_crit, rfl⟩, by rintro _ ⟨c, hc, rfl⟩; rw [hset] at hc; exact hcR_max c hc⟩
    exact hgr.csSup_eq
  have ha0 : P.derivative.eval 0 ≠ 0 := by rw [hP.2.2]; exact one_ne_zero
  obtain ⟨_, _, hne0, _, hD_ge⟩ := dualSmaleD_attained d hd P hP.1 0 ha0
  have hR_pos : 0 < R := by rw [hR_eq]; exact norm_pos_iff.mpr (hne0 cR hcR_crit)
  obtain ⟨cM, hcM_mem, hcM_max⟩ :=
    Finset.exists_max_image (criticalPointFinset P) (fun c : ℂ => ‖P.eval c‖) hne
  have hcM_crit : cM ∈ criticalPoints P := by rw [hset]; exact hcM_mem
  set M : ℝ := maxCritValue P
  have hM_eq : M = ‖P.eval cM‖ := by
    have hgr : IsGreatest ((fun c : ℂ => ‖P.eval c‖) '' criticalPoints P) ‖P.eval cM‖ :=
      ⟨⟨cM, hcM_crit, rfl⟩, by rintro _ ⟨c, hc, rfl⟩; rw [hset] at hc; exact hcM_max c hc⟩
    exact hgr.csSup_eq
  have hM_nn : 0 ≤ M := by rw [hM_eq]; exact norm_nonneg _
  have hM_ge : ∀ c ∈ criticalPoints P, ‖P.eval c‖ ≤ M := by
    intro c hc; rw [hM_eq]; rw [hset] at hc; exact hcM_max c hc
  have hM_le_DR : M ≤ dualSmaleD0 P * R := by
    rw [hM_eq]
    have hcM_pos : 0 < ‖cM‖ := norm_pos_iff.mpr (hne0 cM hcM_crit)
    have hsec : secantRatio P 0 cM = ‖P.eval cM‖ / ‖cM‖ := by
      unfold secantRatio
      rw [hP.2.1, hP.2.2, sub_zero, sub_zero, mul_one, norm_div]
    have h1 : ‖P.eval cM‖ / ‖cM‖ ≤ dualSmaleD0 P := by rw [← hsec]; exact hD_ge cM hcM_crit
    have h2 : ‖P.eval cM‖ ≤ dualSmaleD0 P * ‖cM‖ := (div_le_iff₀ hcM_pos).mp h1
    have hD_nn : 0 ≤ dualSmaleD0 P := le_trans (div_nonneg (norm_nonneg _) (le_of_lt hcM_pos)) h1
    have hcM_leR : ‖cM‖ ≤ R := by rw [hR_eq]; exact hcR_max cM hcM_mem
    exact le_trans h2 (mul_le_mul_of_nonneg_left hcM_leR hD_nn)
  -- Show 0 < Xv via Proposition 3.1 first display
  have hX_pos : 0 < Xv := by
    have hcheb := prop_3_1_chebyshev_first_display d hd P hP
    have hG_pos : 0 < critGeomMean P := by
      unfold critGeomMean
      rw [hP.1]
      apply Real.rpow_pos_of_pos
      apply Multiset.prod_pos
      intro y hy
      rcases Multiset.mem_map.mp hy with ⟨c, hc, rfl⟩
      have hne' := derivative_ne_zero_of_natDegree hd hP.1
      exact inv_pos.mpr (norm_pos_iff.mpr (hne0 c ((Polynomial.mem_roots hne').mp hc)))
    have hpos : 0 < ((R * critGeomMean P) / 4) ^ (d - 1) / 2 := by positivity
    exact lt_of_lt_of_le hpos hcheb
  -- Step 1: Radial Lagrange bound: for any T > M and any ζ with ‖ζ‖ ≤ 2 * s * R,
  -- ‖P.eval ζ‖ ≤ T * Real.exp (d * Real.arcosh (1 + 4 * s))
  set t : Fin (d + 1) → ℝ := fun j => R * (1 - Real.cos ((j : ℝ) * Real.pi / (d : ℝ))) / 2
  have ht_strictMono : StrictMono t := by
    intro i j hij
    dsimp [t]
    have h1 : (i : ℝ) * Real.pi / (d : ℝ) < (j : ℝ) * Real.pi / (d : ℝ) :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) Real.pi_pos) hd_pos
    have hi0 : 0 ≤ (i : ℝ) * Real.pi / (d : ℝ) := by positivity
    have hj_le : (j : ℝ) * Real.pi / (d : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hd_pos]
      have hj_le_d : (j : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)
      nlinarith [Real.pi_pos]
    have hcos_lt := Real.strictAntiOn_cos ⟨hi0, le_trans (le_of_lt h1) hj_le⟩
      ⟨le_trans hi0 (le_of_lt h1), hj_le⟩ h1
    nlinarith
  have ht_range : ∀ j : Fin (d + 1), t j ∈ Set.Icc 0 R := by
    intro j
    dsimp [t]
    have h1 := Real.neg_one_le_cos ((j : ℝ) * Real.pi / (d : ℝ))
    have h2 := Real.cos_le_one ((j : ℝ) * Real.pi / (d : ℝ))
    constructor <;> nlinarith
  have hcheb_lagrange : ∀ u : ℝ, 0 ≤ u →
      ∑ j : Fin (d + 1), ∏ k ∈ Finset.univ.erase j, (u + t k) / |t j - t k| =
        (chebPolyDeep d).eval (1 + 2 * u / R) := by
    intro u hu
    set F : ℝ[X] := (chebPolyDeep d).comp (1 - C (2 / R) * X)
    have hF_deg : F.natDegree ≤ d := by
      dsimp [F]
      refine le_trans Polynomial.natDegree_comp_le ?_
      have hlin : (1 - C (2 / R) * X : ℝ[X]).natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
        exact le_trans Polynomial.natDegree_mul_le (by simp)
      have hc := chebPolyDeep_natDegree_le d
      nlinarith
    have hF_eval : ∀ x : ℝ, F.eval x = (chebPolyDeep d).eval (1 - 2 * x / R) := by
      intro x
      dsimp [F]
      rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      ring_nf
    have hF_node : ∀ j : Fin (d + 1), F.eval (t j) = (-1 : ℝ) ^ (j : ℕ) := by
      intro j
      rw [hF_eval (t j)]
      have harg : 1 - 2 * t j / R = Real.cos ((j : ℝ) * Real.pi / (d : ℝ)) := by
        dsimp [t]; field_simp [ne_of_gt hR_pos]; ring
      rw [harg, chebPolyDeep_eval_cos]
      have hmul : (d : ℝ) * ((j : ℝ) * Real.pi / (d : ℝ)) = (j : ℝ) * Real.pi := by
        field_simp [ne_of_gt hd_pos]
      rw [hmul, Real.cos_nat_mul_pi]
    have hlag := congr_arg (fun p : ℝ[X] => p.eval (-u))
      (lagrange_interpolation_deep F hF_deg t ht_strictMono.injective)
    rw [hF_eval (-u)] at hlag
    have harg_u : 1 - 2 * (-u) / R = 1 + 2 * u / R := by ring
    rw [harg_u] at hlag
    rw [hlag, Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Polynomial.eval_mul, Polynomial.eval_C, hF_node j, Polynomial.eval_prod]
    have hfactor : ∀ k ∈ Finset.univ.erase j,
        (C (t j - t k)⁻¹ * (X - C (t k))).eval (-u) =
          (if k < j then (1 : ℝ) else -1) * (-1 : ℝ) * ((u + t k) / |t j - t k|) := by
      intro k hk
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
      split_ifs with hlt
      · have hpos : 0 < t j - t k := sub_pos.mpr (ht_strictMono hlt)
        rw [abs_of_pos hpos]; field_simp [ne_of_gt hpos]; ring
      · have hgt : j < k := lt_of_le_of_ne (not_lt.mp hlt) hkj.symm
        have hneg : t j - t k < 0 := sub_neg.mpr (ht_strictMono hgt)
        rw [abs_of_neg hneg]; field_simp [ne_of_lt hneg]; ring
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have hcard_erase : (Finset.univ.erase j).card = d := by simp [Finset.card_erase_of_mem]
    have hprod_m1 : ∏ _k ∈ Finset.univ.erase j, (-1 : ℝ) = (-1 : ℝ) ^ d := by
      rw [Finset.prod_const, hcard_erase]
    have hprod_sgn :
        ∏ k ∈ Finset.univ.erase j, (if k < j then (1 : ℝ) else -1) = (-1 : ℝ) ^ (d - (j : ℕ)) := by
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
      congr 1
      have hbij :
          ((Finset.univ.erase j).filter (fun k : Fin (d + 1) => ¬ k < j)) = Finset.Ioi j := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_Ioi]
        constructor
        · rintro ⟨hne', hnot⟩; exact lt_of_le_of_ne (not_lt.mp hnot) hne'.symm
        · intro hlt; exact ⟨ne_of_gt hlt, not_lt.mpr (le_of_lt hlt)⟩
      rw [hbij, Fin.card_Ioi]
      omega
    rw [hprod_m1, hprod_sgn]
    have hsign_eq : (-1 : ℝ) ^ (j : ℕ) * ((-1 : ℝ) ^ (d - (j : ℕ)) * (-1 : ℝ) ^ d) = 1 := by
      have hj_le : (j : ℕ) ≤ d := Nat.lt_succ_iff.mp j.isLt
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hj_le, ← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [← mul_assoc, hsign_eq, one_mul]
  have hP_rad_bound : ∀ T : ℝ, M < T → ∀ ζ : ℂ, ‖ζ‖ ≤ 2 * s * R →
      ‖P.eval ζ‖ ≤ T * Real.exp ((d : ℝ) * Real.arcosh (1 + 4 * s)) := by
    intro T hT ζ hζ
    have hT_pos : 0 < T := lt_of_le_of_lt hM_nn hT
    have hconn := hConn d hd P hP.1 T hT
    have h0_in : (0 : ℂ) ∈ {z : ℂ | ‖P.eval z‖ < T} := by
      show ‖P.eval 0‖ < T; rw [hP.2.1, norm_zero]; exact hT_pos
    have hcR_in : cR ∈ {z : ℂ | ‖P.eval z‖ < T} := by
      show ‖P.eval cR‖ < T; exact lt_of_le_of_lt (hM_ge cR hcR_crit) hT
    have himg_conn : IsPreconnected ((fun z : ℂ => ‖z‖) '' {z : ℂ | ‖P.eval z‖ < T}) :=
      hconn.isPreconnected.image _ continuous_norm.continuousOn
    have h0_img : (0 : ℝ) ∈ (fun z : ℂ => ‖z‖) '' {z : ℂ | ‖P.eval z‖ < T} :=
      ⟨0, h0_in, norm_zero⟩
    have hR_img : R ∈ (fun z : ℂ => ‖z‖) '' {z : ℂ | ‖P.eval z‖ < T} :=
      ⟨cR, hcR_in, hR_eq.symm⟩
    have hex_w : ∀ j : Fin (d + 1), ∃ w ∈ {z : ℂ | ‖P.eval z‖ < T}, ‖w‖ = t j :=
      fun j => himg_conn.Icc_subset h0_img hR_img (ht_range j)
    choose w hw_in hw_norm using hex_w
    have hw_inj : Function.Injective w := by
      intro i j hij
      apply ht_strictMono.injective
      rw [← hw_norm i, ← hw_norm j, hij]
    have hlag := congr_arg (fun p : ℂ[X] => p.eval ζ)
      (lagrange_interpolation_deep P (le_of_eq hP.1) w hw_inj)
    rw [Polynomial.eval_finsetSum] at hlag
    set u : ℝ := 2 * s * R
    have hu_nn : 0 ≤ u := by positivity
    have hnorm_le :
        ‖P.eval ζ‖ ≤ T * ∑ j : Fin (d + 1), ∏ k ∈ Finset.univ.erase j, (u + t k) / |t j - t k| := by
      rw [hlag, Finset.mul_sum]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum ?_)
      intro j _
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, norm_mul, norm_prod]
      have hPj : ‖P.eval (w j)‖ ≤ T := le_of_lt (hw_in j)
      have hEach : ∀ k ∈ Finset.univ.erase j,
          ‖(C (w j - w k)⁻¹ * (X - C (w k))).eval ζ‖ ≤ (u + t k) / |t j - t k| := by
        intro k hk
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hne_t : t j - t k ≠ 0 := sub_ne_zero.mpr (fun h => hkj (ht_strictMono.injective h.symm))
        have habs_pos : 0 < |t j - t k| := abs_pos.mpr hne_t
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
          norm_mul, norm_inv]
        rw [inv_mul_eq_div]
        have hnum : ‖ζ - w k‖ ≤ u + t k := by
          calc
            ‖ζ - w k‖ ≤ ‖ζ‖ + ‖w k‖ := norm_sub_le _ _
            _ ≤ u + t k := by rw [hw_norm k]; linarith
        have hden : |t j - t k| ≤ ‖w j - w k‖ := by
          rw [← hw_norm j, ← hw_norm k]
          exact abs_norm_sub_norm_le (w j) (w k)
        have hw_pos : 0 < ‖w j - w k‖ := lt_of_lt_of_le habs_pos hden
        calc
          ‖ζ - w k‖ / ‖w j - w k‖ ≤ (u + t k) / ‖w j - w k‖ :=
            div_le_div_of_nonneg_right hnum (le_of_lt hw_pos)
          _ ≤ (u + t k) / |t j - t k| :=
            div_le_div_of_nonneg_left (by have := (ht_range k).1; linarith) habs_pos hden
      have hprod_le :
          ∏ k ∈ Finset.univ.erase j, ‖(C (w j - w k)⁻¹ * (X - C (w k))).eval ζ‖ ≤
            ∏ k ∈ Finset.univ.erase j, (u + t k) / |t j - t k| := by
        have hprod_aux : ∀ (S : Finset (Fin (d + 1))) (f g : Fin (d + 1) → ℝ),
            (∀ k ∈ S, 0 ≤ f k) → (∀ k ∈ S, f k ≤ g k) → ∏ k ∈ S, f k ≤ ∏ k ∈ S, g k := by
          intro S f g hf hfg
          induction S using Finset.induction_on with
          | empty => simp
          | @insert a S' haS ih =>
            rw [Finset.prod_insert haS, Finset.prod_insert haS]
            have hfa := hf a (Finset.mem_insert_self a S')
            have hfga := hfg a (Finset.mem_insert_self a S')
            have hft : ∀ k ∈ S', 0 ≤ f k := fun k hk => hf k (Finset.mem_insert_of_mem hk)
            have hfgt : ∀ k ∈ S', f k ≤ g k := fun k hk => hfg k (Finset.mem_insert_of_mem hk)
            exact mul_le_mul hfga (ih hft hfgt) (Finset.prod_nonneg hft) (le_trans hfa hfga)
        exact hprod_aux (Finset.univ.erase j) _ _ (fun k _ => norm_nonneg _) hEach
      exact mul_le_mul hPj hprod_le (Finset.prod_nonneg (fun k _ => norm_nonneg _)) (le_of_lt hT_pos)
    rw [hcheb_lagrange u hu_nn] at hnorm_le
    have harg : 1 + 2 * u / R = 1 + 4 * s := by
      dsimp [u]; field_simp [ne_of_gt hR_pos]; ring
    rw [harg] at hnorm_le
    have hge1 : (1 : ℝ) ≤ 1 + 4 * s := by linarith
    have hcheb_eq : (chebPolyDeep d).eval (1 + 4 * s) = Real.cosh ((d : ℝ) * Real.arcosh (1 + 4 * s)) := by
      conv_lhs => rw [← Real.cosh_arcosh hge1]
      exact chebPolyDeep_eval_cosh d _
    have hcosh_le := prop_3_2_arcosh_and_chebyshev_bounds.2.2 d (1 + 4 * s) hge1
    rw [hcheb_eq] at hnorm_le
    exact le_trans hnorm_le (mul_le_mul_of_nonneg_left hcosh_le (le_of_lt hT_pos))
  -- Step 2: Cauchy derivative bound on ‖z‖ = s * R, then let T ↓ M
  set r : ℝ := s * R
  have hr_pos : 0 < r := mul_pos hs hR_pos
  set B : ℝ := (Xv / ((d : ℝ) * s)) * Real.exp ((d : ℝ) * Real.arcosh (1 + 4 * s))
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hP'_bound : ∀ z : ℂ, ‖z‖ = r → ‖P.derivative.eval z‖ ≤ B := by
    intro z hz
    have hbound_T : ∀ T : ℝ, M < T →
        ‖P.derivative.eval z‖ ≤ T * Real.exp ((d : ℝ) * Real.arcosh (1 + 4 * s)) / r := by
      intro T hT
      set Qz : ℂ[X] := P.comp (X + C z)
      have hQz_deg : Qz.natDegree ≤ d := by
        dsimp [Qz]; rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one, hP.1]
      have hQz_deriv : Qz.derivative.eval 0 = P.derivative.eval z := by
        dsimp [Qz]
        rw [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X,
          Polynomial.derivative_C, add_zero, one_mul]
        simp
      rw [← hQz_deriv]
      apply poly_deriv_zero_le_div_radius_deep (by omega) Qz hQz_deg hr_pos
      intro ζ hζ
      dsimp [Qz]
      rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      apply hP_rad_bound T hT (ζ + z)
      calc
        ‖ζ + z‖ ≤ ‖ζ‖ + ‖z‖ := norm_add_le _ _
        _ = 2 * s * R := by rw [hζ, hz]; dsimp [r]; ring
    have hbound_M :
        ‖P.derivative.eval z‖ ≤ M * Real.exp ((d : ℝ) * Real.arcosh (1 + 4 * s)) / r := by
      by_contra hlt
      push Not at hlt
      set E : ℝ := Real.exp ((d : ℝ) * Real.arcosh (1 + 4 * s)) / r
      have hE_pos : 0 < E := by dsimp [E]; positivity
      set ε : ℝ := (‖P.derivative.eval z‖ - M * E) / (2 * E)
      have hε_pos : 0 < ε := by
        dsimp [ε]
        have : M * E = M * Real.exp ((d : ℝ) * Real.arcosh (1 + 4 * s)) / r := by
          dsimp [E]; ring
        exact div_pos (by linarith) (by positivity)
      have h1 := hbound_T (M + ε) (by linarith)
      have h2 : (M + ε) * Real.exp ((d : ℝ) * Real.arcosh (1 + 4 * s)) / r = (M + ε) * E := by
        dsimp [E]; ring
      rw [h2] at h1
      have h3 : (M + ε) * E = (‖P.derivative.eval z‖ + M * E) / 2 := by
        dsimp [ε]; field_simp [ne_of_gt hE_pos]; ring
      have h4 : M * E = M * Real.exp ((d : ℝ) * Real.arcosh (1 + 4 * s)) / r := by
        dsimp [E]; ring
      linarith
    have hM_to_B : M * Real.exp ((d : ℝ) * Real.arcosh (1 + 4 * s)) / r ≤ B := by
      have hstep : M * Real.exp ((d : ℝ) * Real.arcosh (1 + 4 * s)) / r ≤
          (dualSmaleD0 P * R) * Real.exp ((d : ℝ) * Real.arcosh (1 + 4 * s)) / r := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hr_pos)
        exact mul_le_mul_of_nonneg_right hM_le_DR (le_of_lt (Real.exp_pos _))
      have heq : (dualSmaleD0 P * R) * Real.exp ((d : ℝ) * Real.arcosh (1 + 4 * s)) / r = B := by
        dsimp [B, Xv, r]
        field_simp [ne_of_gt hR_pos, ne_of_gt hd_pos, ne_of_gt hs]
      linarith
    exact le_trans hbound_M hM_to_B
  -- Step 3: Apply polynomial Jensen inequality to P.derivative on ‖z‖ = r = s * R
  have hjensen := poly_jensen_le P.derivative hP.2.2 hr_pos hB_pos hP'_bound
  have hlogB : Real.log B = Real.log (Xv / ((d : ℝ) * s)) + (d : ℝ) * Real.arcosh (1 + 4 * s) := by
    dsimp [B]
    rw [Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
  rw [hlogB] at hjensen
  have hmap_eq :
      (criticalCopies P).map (fun c => logPos (s / (‖c‖ / R))) =
        P.derivative.roots.map (fun c => logPos (r / ‖c‖)) := by
    unfold criticalCopies
    apply Multiset.map_congr rfl
    intro c _
    congr 1
    dsimp [r]
    rw [div_div_eq_mul_div]
  rw [hmap_eq]
  exact ⟨hjensen, hsecond⟩

end DualSmale.Proofs
end
end
