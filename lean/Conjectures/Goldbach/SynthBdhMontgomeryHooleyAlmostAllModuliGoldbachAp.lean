import Mathlib

/-!
# Almost-All-Moduli BDH Bad-Modulus Count at Q_max <= X^{1/2} (log X)^{-B}

Pure Markov inequality specialization of the Barban-Davenport-Halberstam variance bound.
-/

namespace Conjectures.Goldbach.SynthBdhMontgomeryHooleyAux

open Finset
open scoped BigOperators Classical

lemma main_bound :
    ∀ (X N Q_max : ℕ) (B C : ℝ) (E : ℕ → ℕ → ℝ),
      16 ≤ X → 2 ≤ N → 2 ≤ Q_max → 2 ≤ B → 0 ≤ C →
      (Q_max : ℝ) ≤ ((X : ℝ) ^ ((1 : ℝ) / 2)) * ((Real.log (X : ℝ)) ^ (-B)) →
      (∑ q ∈ Finset.Icc 1 Q_max,
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q), (E q a) ^ 2) ≤
        C * (X : ℝ) * (Q_max : ℝ) * Real.log (X : ℝ) →
      let rep : ℕ → ℕ := fun q => if N % q = 0 then q else N % q
      (((Finset.Icc 2 Q_max).filter (fun q : ℕ =>
        Nat.Coprime N q ∧
        (X : ℝ) / ((q : ℝ) * ((Real.log (X : ℝ)) ^ (B / 4))) ≤ |E q (rep q)|)).card : ℝ) ≤
        C * (Q_max : ℝ) * ((Real.log (X : ℝ)) ^ (1 - (3 : ℝ) * B / 2)) := by
  intro X N Q_max B C E hX hN hQ hB hC hQ_le hBDH rep
  set L : ℝ := Real.log (X : ℝ)
  set bad : Finset ℕ := (Finset.Icc 2 Q_max).filter (fun q : ℕ =>
    Nat.Coprime N q ∧ (X : ℝ) / ((q : ℝ) * (L ^ (B / 4))) ≤ |E q (rep q)|)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX_gt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hL_pos : 0 < L := Real.log_pos hX_gt1
  have hQ_pos : (0 : ℝ) < (Q_max : ℝ) := by exact_mod_cast (show 0 < Q_max by omega)
  have hLB4_pos : 0 < L ^ (B / 4) := Real.rpow_pos_of_pos hL_pos _
  have hthresh_pos : 0 < (X : ℝ) / ((Q_max : ℝ) * L ^ (B / 4)) := by positivity
  have hpt : ∀ q ∈ bad,
      ((X : ℝ) / ((Q_max : ℝ) * L ^ (B / 4))) ^ 2 ≤
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q), (E q a) ^ 2 := by
    intro q hq
    have hq_mem := (Finset.mem_filter.mp hq).1
    have hq_bounds := Finset.mem_Icc.mp hq_mem
    have hq_cop : Nat.Coprime N q := (Finset.mem_filter.mp hq).2.1
    have hq_err : (X : ℝ) / ((q : ℝ) * L ^ (B / 4)) ≤ |E q (rep q)| :=
      (Finset.mem_filter.mp hq).2.2
    have hmod_ne : N % q ≠ 0 := by
      intro h0
      have hdvd : q ∣ N := Nat.dvd_of_mod_eq_zero h0
      have hg : q ∣ Nat.gcd N q := Nat.dvd_gcd hdvd dvd_rfl
      rw [hq_cop.gcd_eq_one] at hg
      have : q ≤ 1 := Nat.le_of_dvd zero_lt_one hg
      omega
    have hrep_eq : rep q = N % q := by
      dsimp [rep]
      exact ite_eq_right hmod_ne
    have hrep_mem : rep q ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q) := by
      rw [hrep_eq, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, Nat.le_of_lt (Nat.mod_lt N (by omega))⟩, ?_⟩
      rw [Nat.Coprime, ← Nat.gcd_rec]
      exact hq_cop.symm.gcd_eq_one
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hq_le_Q : (q : ℝ) ≤ (Q_max : ℝ) := by exact_mod_cast hq_bounds.2
    have hdiv_le : (X : ℝ) / ((Q_max : ℝ) * L ^ (B / 4)) ≤ (X : ℝ) / ((q : ℝ) * L ^ (B / 4)) :=
      div_le_div_of_nonneg_left hX_pos.le (by positivity)
        (mul_le_mul_of_nonneg_right hq_le_Q hLB4_pos.le)
    have habs_le : (X : ℝ) / ((Q_max : ℝ) * L ^ (B / 4)) ≤ |E q (rep q)| :=
      hdiv_le.trans hq_err
    have hsq_le : ((X : ℝ) / ((Q_max : ℝ) * L ^ (B / 4))) ^ 2 ≤ (E q (rep q)) ^ 2 := by
      rw [← sq_abs (E q (rep q))]
      exact pow_le_pow_left₀ hthresh_pos.le habs_le 2
    exact hsq_le.trans (Finset.single_le_sum (fun a _ => sq_nonneg (E q a)) hrep_mem)
  have hbad_sub : bad ⊆ Finset.Icc 1 Q_max := by
    intro q hq
    have hq_bounds := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    exact Finset.mem_Icc.mpr ⟨by omega, hq_bounds.2⟩
  have hsum_le : (bad.card : ℝ) * ((X : ℝ) / ((Q_max : ℝ) * L ^ (B / 4))) ^ 2 ≤
      C * (X : ℝ) * (Q_max : ℝ) * L := by
    calc (bad.card : ℝ) * ((X : ℝ) / ((Q_max : ℝ) * L ^ (B / 4))) ^ 2
        = ∑ _q ∈ bad, ((X : ℝ) / ((Q_max : ℝ) * L ^ (B / 4))) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ bad,
            ∑ a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q), (E q a) ^ 2 :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ q ∈ Finset.Icc 1 Q_max,
            ∑ a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q), (E q a) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hbad_sub
            (fun q _ _ => Finset.sum_nonneg (fun a _ => sq_nonneg _))
      _ ≤ C * (X : ℝ) * (Q_max : ℝ) * L := hBDH
  have hQ_sq : (Q_max : ℝ) ^ 2 ≤ (X : ℝ) * L ^ (-(2 * B)) := by
    have h1 : (Q_max : ℝ) ^ 2 ≤ (((X : ℝ) ^ ((1 : ℝ) / 2)) * L ^ (-B)) ^ 2 :=
      pow_le_pow_left₀ hQ_pos.le hQ_le 2
    refine h1.trans_eq ?_
    rw [mul_pow]
    have hx2 : ((X : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (X : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
      norm_num
    have hL2 : (L ^ (-B)) ^ 2 = L ^ (-(2 * B)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]
      congr 1
      ring
    rw [hx2, hL2]
  have hLB4_sq : (L ^ (B / 4)) ^ 2 = L ^ (B / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]
    congr 1
    ring
  have hmul := mul_le_mul_of_nonneg_right hsum_le
    (show (0 : ℝ) ≤ ((Q_max : ℝ) * L ^ (B / 4)) ^ 2 / (X : ℝ) ^ 2 by positivity)
  have hlhs_eq : (bad.card : ℝ) * ((X : ℝ) / ((Q_max : ℝ) * L ^ (B / 4))) ^ 2 *
      (((Q_max : ℝ) * L ^ (B / 4)) ^ 2 / (X : ℝ) ^ 2) = (bad.card : ℝ) := by
    field_simp [hX_pos.ne', hQ_pos.ne', hLB4_pos.ne']
  have hrhs_eq : C * (X : ℝ) * (Q_max : ℝ) * L *
      (((Q_max : ℝ) * L ^ (B / 4)) ^ 2 / (X : ℝ) ^ 2) =
      C * (Q_max : ℝ) * ((Q_max : ℝ) ^ 2 / (X : ℝ)) * (L * (L ^ (B / 4)) ^ 2) := by
    field_simp [hX_pos.ne']
  rw [hlhs_eq, hrhs_eq, hLB4_sq] at hmul
  have hQdiv : (Q_max : ℝ) ^ 2 / (X : ℝ) ≤ L ^ (-(2 * B)) := by
    rw [div_le_iff₀ hX_pos]
    linarith [hQ_sq]
  have hLprod : L ^ (-(2 * B)) * (L * L ^ (B / 2)) = L ^ (1 - (3 : ℝ) * B / 2) := by
    calc L ^ (-(2 * B)) * (L * L ^ (B / 2))
        = L ^ (-(2 * B)) * (L ^ (1 : ℝ) * L ^ (B / 2)) := by rw [Real.rpow_one]
      _ = L ^ (-(2 * B)) * L ^ (1 + B / 2) := by rw [← Real.rpow_add hL_pos]
      _ = L ^ (-(2 * B) + (1 + B / 2)) := by rw [← Real.rpow_add hL_pos]
      _ = L ^ (1 - (3 : ℝ) * B / 2) := by congr 1; ring
  calc (bad.card : ℝ)
      ≤ C * (Q_max : ℝ) * ((Q_max : ℝ) ^ 2 / (X : ℝ)) * (L * L ^ (B / 2)) := hmul
    _ ≤ C * (Q_max : ℝ) * L ^ (-(2 * B)) * (L * L ^ (B / 2)) := by
        have hfac : 0 ≤ C * (Q_max : ℝ) := by positivity
        have hfac2 : 0 ≤ L * L ^ (B / 2) := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQdiv hfac) hfac2
    _ = C * (Q_max : ℝ) * (L ^ (-(2 * B)) * (L * L ^ (B / 2))) := by ring
    _ = C * (Q_max : ℝ) * L ^ (1 - (3 : ℝ) * B / 2) := by rw [hLprod]

end Conjectures.Goldbach.SynthBdhMontgomeryHooleyAux

theorem Conjectures.Goldbach.SynthBdhMontgomeryHooleyAlmostAllModuliGoldbachAp : (letI := Classical.propDecidable;
∀ (X N Q_max : ℕ) (B C : ℝ) (E : ℕ → ℕ → ℝ),
  16 ≤ X → 2 ≤ N → 2 ≤ Q_max → 2 ≤ B → 0 ≤ C →
  (Q_max : ℝ) ≤ ((X : ℝ) ^ ((1 : ℝ) / 2)) * ((Real.log (X : ℝ)) ^ (-B)) →
  (∑ q ∈ Finset.Icc 1 Q_max,
    ∑ a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q), (E q a) ^ 2) ≤
    C * (X : ℝ) * (Q_max : ℝ) * Real.log (X : ℝ) →
  let rep : ℕ → ℕ := fun q => if N % q = 0 then q else N % q;
  (((Finset.Icc 2 Q_max).filter (fun q : ℕ =>
    Nat.Coprime N q ∧
    (X : ℝ) / ((q : ℝ) * ((Real.log (X : ℝ)) ^ (B / 4))) ≤ |E q (rep q)|)).card : ℝ) ≤
    C * (Q_max : ℝ) * ((Real.log (X : ℝ)) ^ (1 - (3 : ℝ) * B / 2))) := by
  intro X N Q_max B C E hX hN hQ hB hC hQ_le hBDH rep
  have h := Conjectures.Goldbach.SynthBdhMontgomeryHooleyAux.main_bound
    X N Q_max B C E hX hN hQ hB hC hQ_le (by convert hBDH)
  convert h
  dsimp only [rep]
  split_ifs <;> rfl
