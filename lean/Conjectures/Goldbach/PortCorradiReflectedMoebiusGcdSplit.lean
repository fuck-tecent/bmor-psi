import Mathlib

-- Adapted from Goldbach-Proofs/binary-goldbach-chowla v1.0.2, Apache-2.0.
-- https://github.com/Goldbach-Proofs/binary-goldbach-chowla/blob/631ef17a1a11c6d78557cf7d6fc6f5f2a9eeae6e/Conjectures/Goldbach/ChowlaTypicalLiouvilleCancellation.lean#L289
-- The fiber decomposition is specialized directly to the frozen statement.
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius BigOperators

set_option maxHeartbeats 1500000 in
theorem Conjectures.Goldbach.PortCorradiReflectedMoebiusGcdSplit : (by
  classical
  exact
    ∀ (H : ℕ), 1 ≤ H → ∀ (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q],
      (∀ g, g ∣ H → ∀ v, P (g * v) ↔ P v) →
      (∀ g, g ∣ H → ∀ v, Q (g * v) ↔ Q v) →
      ∑ n ∈ (Finset.Ioo 0 H).filter (fun n => P (H - n) ∧ Q n),
          (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (H - n) : ℝ) =
        ∑ g ∈ H.divisors.filter Squarefree,
          ∑ n' ∈ (Finset.Ioo 0 (H / g)).filter (fun n' =>
              n'.Coprime H ∧ (H / g - n').Coprime g ∧ P (H / g - n') ∧ Q n'),
            (ArithmeticFunction.moebius n' : ℝ) * (ArithmeticFunction.moebius (H / g - n') : ℝ)) := by
  intro H hH P Q _ _ hP_inv hQ_inv
  have hfib := (Finset.sum_fiberwise_of_maps_to
    (s := (Ioo 0 H).filter (fun n => P (H - n) ∧ Q n))
    (t := H.divisors) (g := fun n => Nat.gcd n H)
    (fun n _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n H, by omega⟩)
    (fun n => (moebius n : ℝ) * (moebius (H - n) : ℝ))).symm
  rw [hfib]
  have hdrop : ∑ g ∈ H.divisors,
        ∑ n ∈ ((Ioo 0 H).filter (fun n => P (H - n) ∧ Q n)).filter (fun n => Nat.gcd n H = g),
          (moebius n : ℝ) * (moebius (H - n) : ℝ) =
      ∑ g ∈ H.divisors.filter Squarefree,
        ∑ n ∈ ((Ioo 0 H).filter (fun n => P (H - n) ∧ Q n)).filter (fun n => Nat.gcd n H = g),
          (moebius n : ℝ) * (moebius (H - n) : ℝ) := by
    rw [← sum_filter_add_sum_filter_not H.divisors Squarefree]
    have hzero : ∑ g ∈ H.divisors.filter (fun g => ¬ Squarefree g),
        ∑ n ∈ ((Ioo 0 H).filter (fun n => P (H - n) ∧ Q n)).filter (fun n => Nat.gcd n H = g),
          (moebius n : ℝ) * (moebius (H - n) : ℝ) = 0 := by
      refine sum_eq_zero fun g hg => sum_eq_zero fun n hn => ?_
      have hnsq : ¬ Squarefree g := (mem_filter.mp hg).2
      have hgdvd : g ∣ n := (mem_filter.mp hn).2 ▸ Nat.gcd_dvd_left n H
      have hnsqn : ¬ Squarefree n := fun hsqn => hnsq (hsqn.squarefree_of_dvd hgdvd)
      rw [moebius_eq_zero_of_not_squarefree hnsqn]; simp
    rw [hzero, add_zero]
  rw [hdrop]
  refine sum_congr rfl fun g hg => ?_
  have hgH : g ∣ H := (Nat.mem_divisors.mp (mem_filter.mp hg).1).1
  have hsqg : Squarefree g := (mem_filter.mp hg).2
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hgH hH
  have hHg : g * (H / g) = H := Nat.mul_div_cancel' hgH
  have hμg_sq : (moebius g : ℝ) * (moebius g : ℝ) = 1 := by
    have habs : |(moebius g : ℤ)| = 1 := by
      rw [moebius_apply_of_squarefree hsqg]
      simp [abs_pow]
    have hsq : (moebius g : ℤ) * (moebius g : ℤ) = 1 := by
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp habs with h | h <;> simp [h]
    exact_mod_cast hsq
  have hfilter_zero :
      ∑ n ∈ ((Ioo 0 H).filter (fun n => P (H - n) ∧ Q n)).filter (fun n => Nat.gcd n H = g),
          (moebius n : ℝ) * (moebius (H - n) : ℝ) =
      ∑ n ∈ (((Ioo 0 H).filter (fun n => P (H - n) ∧ Q n)).filter (fun n => Nat.gcd n H = g)).filter
          (fun n => (n / g).Coprime g ∧ ((H - n) / g).Coprime g),
          (moebius n : ℝ) * (moebius (H - n) : ℝ) := by
    rw [← sum_filter_add_sum_filter_not _ (fun n => (n / g).Coprime g ∧ ((H - n) / g).Coprime g)]
    have hz : ∑ n ∈ (((Ioo 0 H).filter (fun n => P (H - n) ∧ Q n)).filter (fun n => Nat.gcd n H = g)).filter
        (fun n => ¬ ((n / g).Coprime g ∧ ((H - n) / g).Coprime g)),
        (moebius n : ℝ) * (moebius (H - n) : ℝ) = 0 := by
      refine sum_eq_zero fun n hn => ?_
      have hgcd : Nat.gcd n H = g := (mem_filter.mp (mem_filter.mp hn).1).2
      have hgn : g ∣ n := hgcd ▸ Nat.gcd_dvd_left n H
      have hgn' : g ∣ H - n := Nat.dvd_sub hgH hgn
      have hnot := (mem_filter.mp hn).2
      rw [not_and_or] at hnot
      rcases hnot with hnc | hnc
      · have hnsq : ¬ Squarefree n := fun hsq => by
          rw [← Nat.mul_div_cancel' hgn] at hsq
          exact hnc (Nat.coprime_comm.mp (Nat.coprime_of_squarefree_mul hsq))
        rw [moebius_eq_zero_of_not_squarefree hnsq]; simp
      · have hnsq : ¬ Squarefree (H - n) := fun hsq => by
          rw [← Nat.mul_div_cancel' hgn'] at hsq
          exact hnc (Nat.coprime_comm.mp (Nat.coprime_of_squarefree_mul hsq))
        rw [moebius_eq_zero_of_not_squarefree hnsq]; simp
    rw [hz, add_zero]
  rw [hfilter_zero]
  refine Finset.sum_nbij' (fun n => n / g) (fun n' => g * n') ?_ ?_ ?_ ?_ ?_
  · intro n hn
    rcases mem_filter.mp hn with ⟨hn1, hnc1, hnc2⟩
    rcases mem_filter.mp hn1 with ⟨hn2, hgcd⟩
    rcases mem_filter.mp hn2 with ⟨hnI, hP, hQ⟩
    rw [mem_Ioo] at hnI
    have hgn : g ∣ n := hgcd ▸ Nat.gcd_dvd_left n H
    have hgn_eq : g * (n / g) = n := Nat.mul_div_cancel' hgn
    have hsub_eq : g * (H / g - n / g) = H - n := by rw [Nat.mul_sub, hHg, hgn_eq]
    have hsub_div : (H - n) / g = H / g - n / g := by
      rw [← hsub_eq, Nat.mul_div_cancel_left _ hgpos]
    have hcopH' : (n / g).Coprime (H / g) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have h1 : g * Nat.gcd (n / g) (H / g) = g := by
        rw [← Nat.gcd_mul_left, hgn_eq, hHg, hgcd]
      exact Nat.eq_of_mul_eq_mul_left hgpos (by simpa using h1)
    have hcopH : (n / g).Coprime H := by
      rw [← hHg]; exact hnc1.mul_right hcopH'
    refine mem_filter.mpr ⟨mem_Ioo.mpr ⟨?_, ?_⟩, hcopH, hsub_div ▸ hnc2,
      (hP_inv g hgH _).mp (hsub_eq.symm ▸ hP), (hQ_inv g hgH _).mp (hgn_eq.symm ▸ hQ)⟩
    · exact Nat.div_pos (Nat.le_of_dvd hnI.1 hgn) hgpos
    · by_contra hge; push Not at hge
      have := Nat.mul_le_mul_left g hge
      rw [hHg, hgn_eq] at this; omega
  · intro n' hn'
    rcases mem_filter.mp hn' with ⟨hn'I, hcopH, hcopsub, hP, hQ⟩
    rw [mem_Ioo] at hn'I
    have hcop_g : n'.Coprime g := hcopH.coprime_dvd_right hgH
    have hcop_H' : n'.Coprime (H / g) := hcopH.coprime_dvd_right (Nat.div_dvd_of_dvd hgH)
    have hsub_eq : H - g * n' = g * (H / g - n') := by rw [Nat.mul_sub, hHg]
    have hgcd : Nat.gcd (g * n') H = g := by
      rw [← hHg, Nat.gcd_mul_left, hcop_H'.gcd_eq_one, mul_one]
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioo.mpr ⟨?_, ?_⟩, ?_, ?_⟩, hgcd⟩, ?_, ?_⟩
    · exact Nat.mul_pos hgpos hn'I.1
    · calc g * n' < g * (H / g) := Nat.mul_lt_mul_of_pos_left hn'I.2 hgpos
        _ = H := hHg
    · rw [hsub_eq]; exact (hP_inv g hgH _).mpr hP
    · exact (hQ_inv g hgH _).mpr hQ
    · rwa [Nat.mul_div_cancel_left _ hgpos]
    · rw [hsub_eq, Nat.mul_div_cancel_left _ hgpos]; exact hcopsub
  · intro n hn
    have hgcd : Nat.gcd n H = g := (mem_filter.mp (mem_filter.mp hn).1).2
    exact Nat.mul_div_cancel' (hgcd ▸ Nat.gcd_dvd_left n H)
  · intro n' _; exact Nat.mul_div_cancel_left _ hgpos
  · intro n hn
    rcases mem_filter.mp hn with ⟨hn1, hnc1, hnc2⟩
    have hgcd : Nat.gcd n H = g := (mem_filter.mp hn1).2
    have hgn : g ∣ n := hgcd ▸ Nat.gcd_dvd_left n H
    have hgn_eq : g * (n / g) = n := Nat.mul_div_cancel' hgn
    have hsub_eq : g * (H / g - n / g) = H - n := by rw [Nat.mul_sub, hHg, hgn_eq]
    have hsub_div : (H - n) / g = H / g - n / g := by
      rw [← hsub_eq, Nat.mul_div_cancel_left _ hgpos]
    have hcop2 : (H / g - n / g).Coprime g := hsub_div ▸ hnc2
    have hμn : moebius n = moebius g * moebius (n / g) := by
      conv_lhs => rw [← hgn_eq]
      exact isMultiplicative_moebius.map_mul_of_coprime hnc1.symm
    have hμsub : moebius (H - n) = moebius g * moebius (H / g - n / g) := by
      conv_lhs => rw [← hsub_eq]
      exact isMultiplicative_moebius.map_mul_of_coprime hcop2.symm
    rw [hμn, hμsub]
    push_cast
    calc ((moebius g : ℝ) * (moebius (n / g) : ℝ)) *
          ((moebius g : ℝ) * (moebius (H / g - n / g) : ℝ))
        = ((moebius g : ℝ) * (moebius g : ℝ)) *
          ((moebius (n / g) : ℝ) * (moebius (H / g - n / g) : ℝ)) := by ring
      _ = (moebius (n / g) : ℝ) * (moebius (H / g - n / g) : ℝ) := by rw [hμg_sq, one_mul]
