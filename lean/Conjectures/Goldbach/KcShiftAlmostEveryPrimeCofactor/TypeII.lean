import Mathlib
import Conjectures.Goldbach.KcShiftAlmostEveryPrimeCofactor.Setup
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.Wrap.PerronS
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Vaughan
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Reduce
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeII
import Conjectures.Goldbach.KcShiftLem22RoughMoebiusCharacter

/-!
# Section 10 / 15 Type II estimates (Lemmas 10.1 and 15.1)

Proves the general bilinear Type II estimate `typeII_bilinear_dyadic` (Lemma 15.1)
directly from `KcShiftSharp.Wrap.thm23hSigmaS_assemble`, `KcShiftP71.vaughanRough`,
and `KcShiftP71.TypeI.T1_sub_T2_eq`, and specializes it to `lemma_10_1` (Lemma 10.1).
-/

namespace KcShiftSec10

open scoped BigOperators
open Finset Filter Complex KcShiftP71 KcShiftP71.TypeI KcShiftP71.T2 KcShiftTII KcShiftSharp

noncomputable def varpi (n : ℕ) : ℝ :=
  if Nat.Prime n then Real.log (n : ℝ) else 0

private lemma one_div_succ_le_log_sub (k : ℕ) (hk : 1 ≤ k) :
    (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hle := Real.log_le_sub_one_of_pos (div_pos hk0 hk1)
  rw [Real.log_div hk0.ne' hk1.ne'] at hle
  have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
    push_cast; field_simp; ring
  linarith

private lemma sum_inv_prime_mark_le (Cth : ℝ) (_hCth : 0 < Cth)
    (hTh : ∀ y : ℝ, 4 ≤ y → |theta y - y| ≤ Cth * Real.sqrt y * (Real.log y) ^ 2)
    (lam : ℝ) (hlam : 4 ≤ lam)
    (hA : ∀ y : ℝ, Real.exp lam ≤ y → Cth * Real.sqrt y * (Real.log y) ^ 2 ≤ y)
    (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ Real.exp lam < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (2 * lam)) :
    ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ 4 := by
  have hM1 : 4 ≤ ⌊Real.exp lam⌋₊ := by
    have h1 : (5 : ℝ) ≤ Real.exp lam := by
      have he : (2.7 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
      have : Real.exp 2 ≤ Real.exp lam := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h2] at this; nlinarith
    have h5 : 5 ≤ ⌊Real.exp lam⌋₊ := Nat.le_floor (by exact_mod_cast h1)
    omega
  set A : ℕ := ⌊Real.exp lam⌋₊
  set B : ℕ := ⌊Real.exp (2 * lam)⌋₊
  have hAB : A ≤ B := Nat.floor_mono (Real.exp_le_exp.mpr (by linarith))
  have hsub : S ⊆ (Finset.Ioc A B).filter Nat.Prime := by
    intro p hp
    have ⟨hpr, h1, h2⟩ := hS p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨(Nat.floor_lt (Real.exp_pos _).le).mpr h1, Nat.le_floor h2⟩, hpr⟩
  have hstep1 : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤
      (1 / lam) * ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]
    calc ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ S, (1 / lam) * (Real.log (p : ℝ) / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have ⟨hpr, h1, _⟩ := hS p hp
          have hlp : lam ≤ Real.log (p : ℝ) :=
            (Real.le_log_iff_exp_le (by exact_mod_cast hpr.pos)).mpr h1.le
          have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
          have : 1 ≤ (1 / lam) * Real.log (p : ℝ) := by
            rw [one_div, inv_mul_eq_div, one_le_div (by linarith)]; exact hlp
          calc (1 : ℝ) / (p : ℝ) = 1 * ((1 : ℝ) / (p : ℝ)) := (one_mul _).symm
            _ ≤ ((1 / lam) * Real.log (p : ℝ)) * ((1 : ℝ) / (p : ℝ)) :=
              mul_le_mul_of_nonneg_right this (by positivity)
            _ = (1 / lam) * (Real.log (p : ℝ) / (p : ℝ)) := by ring
      _ ≤ ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 / lam) * (Real.log (p : ℝ) / (p : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => by
            have hpr := (Finset.mem_filter.mp hp).2
            have : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
            positivity
  have hth_nn : ∀ k : ℕ, 0 ≤ thetaNat k := fun k => Finset.sum_nonneg fun p hp =>
    Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)
  have hth_le : ∀ k : ℕ, A ≤ k → thetaNat k ≤ 3 * (k : ℝ) := by
    intro k hk
    by_cases hke : Real.exp lam ≤ (k : ℝ)
    · rw [thetaNat_eq_theta]
      have h1 := hTh (k : ℝ) (by exact_mod_cast (show 4 ≤ k by omega))
      have h2 := hA (k : ℝ) hke
      rw [abs_le] at h1; linarith
    · have hk_eq : k = A := by
        have hlt : (k : ℝ) < Real.exp lam := not_le.mp hke
        have hle : k ≤ A := Nat.le_floor hlt.le
        omega
      subst hk_eq
      have h1 : thetaNat A ≤ thetaNat (A + 1) := by
        have := thetaNat_step (A + 1) (by omega)
        simp only [Nat.add_sub_cancel] at this
        have hnn : 0 ≤ (if Nat.Prime (A + 1) then Real.log ((A + 1 : ℕ) : ℝ) else 0) := by
          split_ifs with hp
          · exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
          · exact le_rfl
        linarith
      have hA1 : Real.exp lam ≤ ((A + 1 : ℕ) : ℝ) := by
        push_cast; exact (Nat.lt_floor_add_one _).le
      have h2 := hTh ((A + 1 : ℕ) : ℝ) (by exact_mod_cast (show 4 ≤ A + 1 by omega))
      rw [← thetaNat_eq_theta] at h2
      have h3 := hA ((A + 1 : ℕ) : ℝ) hA1
      rw [abs_le] at h2
      have hA4 : (4 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hM1
      push_cast at h2 h3
      linarith
  have hsum_eq : ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) =
      ∑ k ∈ Finset.Ioc A B, ((1 : ℝ) / (k : ℝ)) * (thetaNat k - thetaNat (k - 1)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [thetaNat_step k (by rw [Finset.mem_Ioc] at hk; omega)]
    split_ifs <;> ring
  rw [hsum_eq, abel_sum_Ioc (fun k => (1 : ℝ) / (k : ℝ)) thetaNat A B hAB] at hstep1
  have hinner_le : (if A < B then
      (1 : ℝ) / (B : ℝ) * thetaNat B - (1 : ℝ) / ((A + 1 : ℕ) : ℝ) * thetaNat A -
        ∑ k ∈ Finset.Ico (A + 1) B,
          ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ)) * thetaNat k else 0) ≤
      3 + 3 * lam := by
    split_ifs with hlt
    · have hB0 : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
      have htB : (1 : ℝ) / (B : ℝ) * thetaNat B ≤ 3 := by
        calc _ ≤ (1 : ℝ) / (B : ℝ) * (3 * (B : ℝ)) :=
              mul_le_mul_of_nonneg_left (hth_le B hAB) (by positivity)
          _ = 3 := by field_simp [hB0.ne']
      have htA : 0 ≤ (1 : ℝ) / ((A + 1 : ℕ) : ℝ) * thetaNat A := by
        have := hth_nn A; positivity
      have hmid : -(∑ k ∈ Finset.Ico (A + 1) B,
          ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ)) * thetaNat k) ≤ 3 * lam := by
        rw [← Finset.sum_neg_distrib]
        have hterm : ∀ k ∈ Finset.Ico (A + 1) B,
            -(((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ)) * thetaNat k) ≤
              3 * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) := by
          intro k hk
          rw [Finset.mem_Ico] at hk
          have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
          have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have hdiff : -((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ)) =
              1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
            push_cast; field_simp; ring
          rw [← neg_mul, hdiff]
          calc 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) * thetaNat k
              ≤ 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) * (3 * (k : ℝ)) :=
                mul_le_mul_of_nonneg_left (hth_le k (by omega)) (by positivity)
            _ = 3 * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by field_simp [hk0.ne', hk1.ne']
            _ ≤ 3 * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) :=
                mul_le_mul_of_nonneg_left (one_div_succ_le_log_sub k (by omega)) (by norm_num)
        have htel : ∑ k ∈ Finset.Ico (A + 1) B,
              (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) =
            Real.log (B : ℝ) - Real.log ((A + 1 : ℕ) : ℝ) := by
          have aux : ∀ a b : ℕ, a ≤ b →
              ∑ k ∈ Finset.Ico a b, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) =
                Real.log (b : ℝ) - Real.log (a : ℝ) := by
            intro a b hab
            induction b, hab using Nat.le_induction with
            | base => simp
            | succ m hm ih =>
              have hIco : Finset.Ico a (m + 1) = insert m (Finset.Ico a m) := by
                ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
              rw [hIco, Finset.sum_insert (by simp), ih]; ring
          exact aux (A + 1) B hlt
        have hlog_le : Real.log (B : ℝ) - Real.log ((A + 1 : ℕ) : ℝ) ≤ lam := by
          have hB_le : Real.log (B : ℝ) ≤ 2 * lam := by
            have := Real.log_le_log hB0 (Nat.floor_le (Real.exp_pos _).le)
            rwa [Real.log_exp] at this
          have hA_ge : lam ≤ Real.log ((A + 1 : ℕ) : ℝ) := by
            have := Real.log_le_log (Real.exp_pos _) (Nat.lt_floor_add_one (Real.exp lam)).le
            rw [Real.log_exp] at this; push_cast; exact this
          linarith
        calc ∑ k ∈ Finset.Ico (A + 1) B,
              -(((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ)) * thetaNat k)
            ≤ ∑ k ∈ Finset.Ico (A + 1) B,
                3 * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) := Finset.sum_le_sum hterm
          _ = 3 * (Real.log (B : ℝ) - Real.log ((A + 1 : ℕ) : ℝ)) := by rw [← Finset.mul_sum, htel]
          _ ≤ 3 * lam := mul_le_mul_of_nonneg_left hlog_le (by norm_num)
      linarith
    · positivity
  calc ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
      ≤ (1 / lam) * (3 + 3 * lam) := le_trans hstep1 (mul_le_mul_of_nonneg_left hinner_le (by positivity))
    _ = 3 / lam + 3 := by field_simp [show lam ≠ 0 by linarith]
    _ ≤ 3 / 4 + 3 := by
        have : 3 / lam ≤ 3 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlam
        linarith
    _ ≤ 4 := by norm_num

private lemma Vmass_le_four_pow {k : ℕ} {D γ B : ℝ} {N : ℤ} {Q : ℝ}
    (Cth : ℝ) (hCth : 0 < Cth)
    (hTh : ∀ y : ℝ, 4 ≤ y → |theta y - y| ≤ Cth * Real.sqrt y * (Real.log y) ^ 2)
    (hB36 : 36 ≤ B) (hL : LargeQProps k D γ B N Q)
    (hA : ∀ y : ℝ, Real.exp (lamQ k B Q 1) ≤ y → Cth * Real.sqrt y * (Real.log y) ^ 2 ≤ y) :
    Vmass (xQ k B Q) N k (lamQ k B Q) ≤ (4 : ℝ) ^ k := by
  unfold Vmass
  have h1 : 4 ≤ lamQ k B Q 1 := by
    unfold lamQ; simp only [Nat.sub_self, pow_zero, one_mul]
    have := hL.logL_lo; have := hL.loglogQ_ge; nlinarith
  have hmono : ∀ i : Fin k, lamQ k B Q 1 ≤ lamQ k B Q ((i : ℕ) + 1) := by
    intro i; unfold lamQ
    simp only [Nat.sub_self, pow_zero, one_mul, Nat.add_sub_cancel]
    have h7 : (1 : ℝ) ≤ (7 : ℝ) ^ (i : ℕ) := one_le_pow₀ (by norm_num)
    have hlogL : 0 ≤ Real.log (Real.log (xQ k B Q)) := by linarith [hL.logL_lo, hL.loglogQ_ge]
    have h7B : B ≤ (7 : ℝ) ^ (i : ℕ) * B := by nlinarith only [h7, hB36]
    nlinarith only [h7B, hlogL]
  calc ∏ i : Fin k, ∑ p ∈ KcShiftTII.markSet (xQ k B Q) N k (lamQ k B Q) i, (1 : ℝ) / (p : ℝ)
      ≤ ∏ _i : Fin k, (4 : ℝ) := by
        refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun _ _ => by positivity) fun i _ => ?_
        apply sum_inv_prime_mark_le Cth hCth hTh (lamQ k B Q ((i : ℕ) + 1)) (le_trans h1 (hmono i))
          (fun y hy => hA y (le_trans (Real.exp_le_exp.mpr (hmono i)) hy))
        intro p hp
        unfold KcShiftTII.markSet at hp
        rw [Finset.mem_filter] at hp
        exact hp.2
    _ = (4 : ℝ) ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

set_option maxHeartbeats 1600000 in
-- General bilinear Type II estimate on D_Q × Qset Q (Lemma 15.1, specializing to Lemma 10.1).
theorem typeII_bilinear_dyadic {k : ℕ} (hk : 7 ≤ k) {D γ B : ℝ} (hD : 0 ≤ D) (hγ : 0 < γ)
    (hγk : γ < ((k : ℝ) - 6) / 4 - D) (hB : B1Dyadic k D γ ≤ B)
    {N : ℤ} (hN : N ≠ 0) :
    ∃ C_II : ℝ, 0 < C_II ∧ ∃ Q₀ : ℝ, 100 ≤ Q₀ ∧ ∀ Q : ℝ, Q₀ ≤ Q →
      let x := xQ k B Q
      let L := Real.log x
      let z := Real.exp (L ^ zetaPar k D γ)
      let U := x ^ (1 / 10 : ℝ)
      ∀ (u c : ℕ → ℝ), (∀ a, |u a| ≤ 1) → (∀ q, |c q| ≤ 1) → (∀ q, q ∉ Qset Q → c q = 0) →
      ∀ ς : ℝ, 0 ≤ ς →
        (∀ Y : ℝ, x ^ (1 / 2 : ℝ) ≤ Y → ∑ q ∈ Finset.Icc 1 ⌊Y⌋₊, (c q) ^ 2 ≤ ς ^ 2 * Y) →
        |∑ q ∈ Qset Q, ∑ a ∈ dset k B Q,
            c q * u a * (varpi (Int.toNat ((a : ℤ) * (q : ℤ) + N)) -
              Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N)))| ≤
          C_II * (x * L ^ (2 - CPar k D γ - EPar k D γ / 2) * Real.log L * ς + x ^ (2 / 3 : ℝ)) := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hB36 : 36 ≤ B := le_trans (B1Dyadic_ge_36 k D γ) hB
  have hB2 : 2 ≤ B := by linarith
  have hP := paramHypS_dyadic hk hD hγ hγk
  set θ₂ := theta2Par k D γ
  set ζ := zetaPar k D γ
  set ι := iotaPar k D γ
  set ϱ := rhoPar k D γ
  set Cp := CPar k D γ
  set Ep := EPar k D γ
  -- Main Theorem 2.3 (sharp, with weights h and ς(c))
  have hThm23 := KcShiftSharp.Wrap.thm23hSigmaS_assemble
    KcShiftTII.HA.squareSigma KcShiftSharp.Wrap.prop33hS KcShiftSharp.Wrap.prop34hS
  obtain ⟨C23, hC23, x23, hx23, h23⟩ := hThm23 θ₂ ζ ι ϱ (1 / 11 : ℝ) Cp Ep ζ k hP N hN
  -- Lemma 2.2 for CondMStar on nuz
  have hζ0 : 0 < ζ := lt_trans hP.1 hP.2.2.1
  have hζ1 : ζ < 1 := hP.2.2.2.1
  have hA0p : 0 < A0parS Cp Ep ζ ζ ι ϱ k := (paramHypS_facts hP).2.2.2.2.1
  have hA1p : 0 < A1parS Cp Ep ζ ζ ι ϱ k := by unfold A1parS; linarith [hP.2.2.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.2.1]
  obtain ⟨C22, hC22, x22, hx22, h22⟩ := Conjectures.Goldbach.KcShiftLem22RoughMoebiusCharacter
    (1 / 11 : ℝ) (A0parS Cp Ep ζ ζ ι ϱ k) (A1parS Cp Ep ζ ζ ι ϱ k + 1) ζ
    (by norm_num) hA0p (by linarith) hζ0 hζ1 N hN
  -- GRH theta error for Vmass bound
  obtain ⟨Cth, hCth, hTh⟩ := theta_err_grh
  have ev_th : ∀ᶠ y : ℝ in atTop, Cth * Real.sqrt y * (Real.log y) ^ 2 ≤ y := by
    have ho := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (show (0 : ℝ) < 1 / Cth by positivity)
    filter_upwards [ho, eventually_ge_atTop (4 : ℝ)] with y hy h4
    simp only [Real.norm_eq_abs, Real.rpow_two,
      abs_of_nonneg (sq_nonneg (Real.log y)),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ y) _)] at hy
    have hsq : Real.sqrt y * y ^ (1 / 2 : ℝ) = y := by
      rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt (by linarith)]
    have hmul := mul_le_mul_of_nonneg_left hy (show 0 ≤ Cth * Real.sqrt y by positivity)
    calc Cth * Real.sqrt y * (Real.log y) ^ 2
        ≤ Cth * Real.sqrt y * (1 / Cth * y ^ (1 / 2 : ℝ)) := hmul
      _ = Real.sqrt y * y ^ (1 / 2 : ℝ) := by field_simp [hCth.ne']
      _ = y := hsq
  obtain ⟨Yth, hYth⟩ := eventually_atTop.mp ev_th
  -- Asymptotic thresholds in Q
  have ev_setup := eventually_largeQProps hk hD hγ hγk hB hN
  have ev_big : ∀ᶠ Q : ℝ in atTop,
      max (max (max x23 x22) (Real.exp C22)) 10000 ≤ xQ k B Q ∧
      Yth ≤ Real.exp (lamQ k B Q 1) ∧
      2 * (xQ k B Q) ^ (1 / 11 : ℝ) ≤ (xQ k B Q) ^ (1 / 10 : ℝ) ∧
      2 * (xQ k B Q) ^ (1 / 10 : ℝ) ≤ (xQ k B Q) ^ (3 / 4 : ℝ) ∧
      Real.exp ((Real.log (xQ k B Q)) ^ ζ) < 4 * (xQ k B Q) ^ (3 / 4 : ℝ) ∧
      (8 : ℝ) ^ k * a0 k B Q * (4 * Real.sqrt (xQ k B Q) * Real.log (xQ k B Q)) ≤
        (xQ k B Q) ^ (2 / 3 : ℝ) ∧
      (N.natAbs : ℝ) < Real.exp ((Real.log (xQ k B Q)) ^ ζ) := by
    have ht_x : Tendsto (fun Q : ℝ => xQ k B Q) atTop atTop :=
      tendsto_atTop_mono' atTop (ev_setup.mono fun Q hQ => by
        dsimp only [id]
        unfold xQ
        have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have ha0 : 1 ≤ a0 k B Q := by
          unfold a0
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          have h2 : (1 : ℝ) ≤ (Real.log Q) ^ (((7 : ℝ) ^ k - 1) * B / 6) :=
            Real.one_le_rpow (by linarith [hQ.logQ_ge]) (by
              have : (1 : ℝ) ≤ (7 : ℝ) ^ k := one_le_pow₀ (by norm_num); positivity)
          nlinarith only [h1, h2]
        have h2ka0 : 1 ≤ 3 * (2 : ℝ) ^ k * a0 k B Q := by nlinarith only [h2k, ha0]
        nlinarith only [h2ka0, hQ.Q_ge]) tendsto_id
    have e1 : ∀ᶠ Q : ℝ in atTop, max (max (max x23 x22) (Real.exp C22)) 10000 ≤ xQ k B Q :=
      ht_x.eventually (eventually_ge_atTop _)
    have e2 : ∀ᶠ Q : ℝ in atTop, Yth ≤ Real.exp (lamQ k B Q 1) := by
      have ht : Tendsto (fun Q : ℝ => Real.exp (lamQ k B Q 1)) atTop atTop :=
        Real.tendsto_exp_atTop.comp <| tendsto_atTop_mono' atTop
          (ev_setup.mono fun Q hQ => by
            dsimp only [Function.comp_apply]
            unfold lamQ; simp only [Nat.sub_self, pow_zero, one_mul]
            have h1 : (1 / 2 : ℝ) * Real.log (Real.log Q) ≤ Real.log (Real.log (xQ k B Q)) := hQ.logL_lo
            have hB0 : 0 ≤ B := by linarith
            nlinarith only [h1, hB0])
          ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).const_mul_atTop (by positivity : (0 : ℝ) < B / 2))
      exact ht.eventually (eventually_ge_atTop Yth)
    have e3 : ∀ᶠ Q : ℝ in atTop, 2 * (xQ k B Q) ^ (1 / 11 : ℝ) ≤ (xQ k B Q) ^ (1 / 10 : ℝ) := by
      have ht : Tendsto (fun x : ℝ => x ^ (1 / 110 : ℝ)) atTop atTop :=
        tendsto_rpow_atTop (by norm_num)
      filter_upwards [(ht.comp ht_x).eventually (eventually_ge_atTop 2), e1] with Q hQ h1
      dsimp only [Function.comp_apply] at hQ
      have hx0 : 0 < xQ k B Q := by
        linarith [le_max_right (max (max x23 x22) (Real.exp C22)) (10000 : ℝ)]
      have hmul : (xQ k B Q) ^ (1 / 11 : ℝ) * (xQ k B Q) ^ (1 / 110 : ℝ) = (xQ k B Q) ^ (1 / 10 : ℝ) := by
        rw [← Real.rpow_add hx0]; congr 1; norm_num
      have hnn : 0 ≤ (xQ k B Q) ^ (1 / 11 : ℝ) := Real.rpow_nonneg hx0.le _
      nlinarith only [hQ, hmul, hnn]
    have e4 : ∀ᶠ Q : ℝ in atTop, 2 * (xQ k B Q) ^ (1 / 10 : ℝ) ≤ (xQ k B Q) ^ (3 / 4 : ℝ) := by
      filter_upwards [e1] with Q h1
      have hx1 : (10000 : ℝ) ≤ xQ k B Q := le_trans (le_max_right _ _) h1
      have hx0 : 0 < xQ k B Q := by linarith
      have hpow : (2 : ℝ) ≤ (xQ k B Q) ^ (13 / 20 : ℝ) := by
        calc (2 : ℝ) ≤ (10000 : ℝ) ^ (1 / 2 : ℝ) := by
              rw [← Real.sqrt_eq_rpow]; norm_num
          _ ≤ (xQ k B Q) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hx1 (by norm_num)
          _ ≤ (xQ k B Q) ^ (13 / 20 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hmul : (xQ k B Q) ^ (1 / 10 : ℝ) * (xQ k B Q) ^ (13 / 20 : ℝ) = (xQ k B Q) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add hx0]; congr 1; norm_num
      nlinarith only [hpow, hmul, Real.rpow_nonneg hx0.le (1 / 10 : ℝ)]
    have e5 : ∀ᶠ Q : ℝ in atTop,
        Real.exp ((Real.log (xQ k B Q)) ^ ζ) < 4 * (xQ k B Q) ^ (3 / 4 : ℝ) := by
      have ho := (isLittleO_log_rpow_rpow_atTop 0 (show 0 < 1 - ζ by linarith)).bound
        (by norm_num : (0 : ℝ) < 1 / 2)
      filter_upwards [(Real.tendsto_log_atTop.comp ht_x).eventually ho, e1] with Q hQ h1
      have hx1 : (10000 : ℝ) ≤ xQ k B Q := le_trans (le_max_right _ _) h1
      have hx0 : 0 < xQ k B Q := by linarith
      have hL0 : 0 < Real.log (xQ k B Q) := Real.log_pos (by linarith)
      simp only [Function.comp_apply, Real.norm_eq_abs, Real.rpow_zero, abs_one,
        abs_of_nonneg (Real.rpow_nonneg hL0.le (1 - ζ))] at hQ
      have hL_le : (Real.log (xQ k B Q)) ^ ζ ≤ (1 / 2 : ℝ) * Real.log (xQ k B Q) := by
        have hmul := mul_le_mul_of_nonneg_left hQ (Real.rpow_nonneg hL0.le ζ)
        have hsplit : (Real.log (xQ k B Q)) ^ ζ * (Real.log (xQ k B Q)) ^ (1 - ζ) = Real.log (xQ k B Q) := by
          rw [← Real.rpow_add hL0, add_sub_cancel, Real.rpow_one]
        linarith
      have hexp : Real.exp ((Real.log (xQ k B Q)) ^ ζ) ≤ (xQ k B Q) ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_def_of_pos hx0, mul_comm]; exact Real.exp_le_exp.mpr hL_le
      have hle : (xQ k B Q) ^ (1 / 2 : ℝ) ≤ (xQ k B Q) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hpos : 0 < (xQ k B Q) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
      linarith
    have e6 : ∀ᶠ Q : ℝ in atTop,
        (8 : ℝ) ^ k * a0 k B Q * (4 * Real.sqrt (xQ k B Q) * Real.log (xQ k B Q)) ≤
          (xQ k B Q) ^ (2 / 3 : ℝ) := by
      have ho := (isLittleO_log_rpow_rpow_atTop (((7 : ℝ) ^ k - 1) * B / 6 + 1)
        (by norm_num : (0 : ℝ) < 1 / 6)).bound
        (show (0 : ℝ) < 1 / (16 * (16 : ℝ) ^ k) by positivity)
      filter_upwards [ht_x.eventually ho, e1, ev_setup] with Q hQ h1 hL
      have hx1 : (10000 : ℝ) ≤ xQ k B Q := le_trans (le_max_right _ _) h1
      have hx0 : 0 < xQ k B Q := by linarith
      have hL0 : 0 < Real.log (xQ k B Q) := Real.log_pos (by linarith)
      simp only [Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hL0.le _),
        abs_of_nonneg (Real.rpow_nonneg hx0.le _)] at hQ
      have ha0_le : a0 k B Q ≤ (2 : ℝ) ^ k * (Real.log (xQ k B Q)) ^ (((7 : ℝ) ^ k - 1) * B / 6) := by
        unfold a0
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow (by linarith [hL.logQ_ge]) hL.L_ge (by
          have : (1 : ℝ) ≤ (7 : ℝ) ^ k := one_le_pow₀ (by norm_num); positivity)
      have hpow_log : (Real.log (xQ k B Q)) ^ (((7 : ℝ) ^ k - 1) * B / 6) * Real.log (xQ k B Q) =
          (Real.log (xQ k B Q)) ^ (((7 : ℝ) ^ k - 1) * B / 6 + 1) := by
        rw [Real.rpow_add hL0, Real.rpow_one]
      have h16k : (8 : ℝ) ^ k * (2 : ℝ) ^ k = (16 : ℝ) ^ k := by rw [← mul_pow]; norm_num
      have hx_split : Real.sqrt (xQ k B Q) * (xQ k B Q) ^ (1 / 6 : ℝ) = (xQ k B Q) ^ (2 / 3 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]; congr 1; norm_num
      have hfac : 0 < 16 * (16 : ℝ) ^ k := by positivity
      calc (8 : ℝ) ^ k * a0 k B Q * (4 * Real.sqrt (xQ k B Q) * Real.log (xQ k B Q))
          ≤ (8 : ℝ) ^ k * ((2 : ℝ) ^ k * (Real.log (xQ k B Q)) ^ (((7 : ℝ) ^ k - 1) * B / 6)) *
              (4 * Real.sqrt (xQ k B Q) * Real.log (xQ k B Q)) := by
            gcongr
        _ = 4 * (16 : ℝ) ^ k * Real.sqrt (xQ k B Q) *
              (Real.log (xQ k B Q)) ^ (((7 : ℝ) ^ k - 1) * B / 6 + 1) := by
            rw [← hpow_log, ← h16k]; ring
        _ ≤ 4 * (16 : ℝ) ^ k * Real.sqrt (xQ k B Q) *
              (1 / (16 * (16 : ℝ) ^ k) * (xQ k B Q) ^ (1 / 6 : ℝ)) := by
            exact mul_le_mul_of_nonneg_left hQ (by positivity)
        _ = (1 / 4 : ℝ) * (Real.sqrt (xQ k B Q) * (xQ k B Q) ^ (1 / 6 : ℝ)) := by
            field_simp [hfac.ne']; ring
        _ ≤ (xQ k B Q) ^ (2 / 3 : ℝ) := by
            rw [hx_split]; linarith [Real.rpow_nonneg hx0.le (2 / 3 : ℝ)]
    have e7 : ∀ᶠ Q : ℝ in atTop, (N.natAbs : ℝ) < Real.exp ((Real.log (xQ k B Q)) ^ ζ) := by
      have ht : Tendsto (fun Q : ℝ => Real.exp ((Real.log (xQ k B Q)) ^ ζ)) atTop atTop :=
        Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hζ0).comp (Real.tendsto_log_atTop.comp ht_x))
      exact ht.eventually (eventually_gt_atTop (N.natAbs : ℝ))
    filter_upwards [e1, e2, e3, e4, e5, e6, e7] with Q h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨Q1, hQ1⟩ := eventually_atTop.mp (ev_setup.and ev_big)
  -- Final constant
  set C_fin : ℝ := max 1 (6 * (4 : ℝ) ^ k * C23 * ((7 : ℝ) ^ k * B + 4))
  refine ⟨C_fin, by positivity, max 100 Q1, le_max_left _ _, fun Q hQ => ?_⟩
  have ⟨hL, hbig⟩ := hQ1 Q (le_trans (le_max_right _ _) hQ)
  obtain ⟨hx_big, hYth_lam, h11_10, h10_34, hz_lt, hpp_le, hN_lt_z⟩ := hbig
  set x := xQ k B Q
  set L := Real.log x
  set z := Real.exp (L ^ ζ)
  set U := x ^ (1 / 10 : ℝ)
  set lam := lamQ k B Q
  have hx10000 : (10000 : ℝ) ≤ x := le_trans (le_max_right _ _) hx_big
  have hx_inner : max (max x23 x22) (Real.exp C22) ≤ x := le_trans (le_max_left _ _) hx_big
  have hx23_le : x23 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx_inner
  have hx22_le : x22 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx_inner
  have hC22_le_L : C22 ≤ L :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (le_trans (le_max_right _ _) hx_inner)
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L := by linarith [hL.L_ge, hL.logQ_ge]
  have hL1 : 1 ≤ L := by linarith [hL.L_ge, hL.logQ_ge]
  have hU1 : 1 ≤ U := Real.one_le_rpow (by linarith) (by norm_num)
  have hV_le : Vmass x N k lam ≤ (4 : ℝ) ^ k :=
    Vmass_le_four_pow Cth hCth hTh hB36 hL (fun y hy => hYth y (le_trans hYth_lam hy))
  -- Vmass > 0 because dset k B Q is nonempty and ⊆ Aset x N k lam
  have hdset_ne : (dset k B Q).Nonempty := by
    have hpos : (0 : ℝ) < ((dset k B Q).card : ℝ) := by
      have ha0 : 0 < a0 k B Q := by
        unfold a0
        have : 0 < Real.log Q := by linarith [hL.logQ_ge]
        positivity
      have hll : 0 < Real.log L := by linarith [hL.logL_lo, hL.loglogQ_ge]
      have h1 : 0 < (1 / (4 * (7 : ℝ) ^ k * B) ^ k) * a0 k B Q / (Real.log L) ^ k := by positivity
      linarith [hL.dset_lo]
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  have hV_pos : 0 < Vmass x N k lam := by
    obtain ⟨a₀, ha₀⟩ := hdset_ne
    have haA := hL.dset_sub_ATII ha₀
    have haIn := (Finset.mem_filter.mp haA).2
    unfold Vmass
    refine Finset.prod_pos fun i _ => ?_
    have h1 : (a₀.primeFactors.filter (fun ℓ => ℓ ∈ KcShiftTII.markSet x N k lam i)).card = 1 :=
      haIn.2.2 i
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [h1]; norm_num)
    have hp_m := (Finset.mem_filter.mp hp).2
    have hp_pr := (Finset.mem_filter.mp hp_m).2.1
    exact Finset.sum_pos' (fun r _ => by positivity) ⟨p, hp_m, by
      have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
      positivity⟩
  dsimp only
  intro u c hu hc hc_supp ς hς hcς
  -- Step 1: Replace varpi by Λ * Rz at cost ≤ x^(2/3)
  have hpp : |∑ q ∈ Qset Q, ∑ a ∈ dset k B Q,
        c q * u a * (varpi (Int.toNat ((a : ℤ) * (q : ℤ) + N)) -
          ArithmeticFunction.vonMangoldt (Int.toNat ((a : ℤ) * (q : ℤ) + N)) *
            Rz z (Int.toNat ((a : ℤ) * (q : ℤ) + N)))| ≤ x ^ (2 / 3 : ℝ) := by
    have hinner : ∀ a ∈ dset k B Q,
        ∑ q ∈ Qset Q, |varpi (Int.toNat ((a : ℤ) * (q : ℤ) + N)) -
          ArithmeticFunction.vonMangoldt (Int.toNat ((a : ℤ) * (q : ℤ) + N)) *
            Rz z (Int.toNat ((a : ℤ) * (q : ℤ) + N))| ≤
        psi x - theta x := by
      intro a ha
      have ha1 : 1 ≤ a := (dset_prime_props hk1 hB2 (by linarith [hL.Q_ge]) ha).2.2.1
      -- Map q ↦ n = Int.toNat (a * q + N) injectively into (Icc 1 ⌊x⌋₊).filter (¬ Prime)
      let f : ℕ → ℕ := fun q => Int.toNat ((a : ℤ) * (q : ℤ) + N)
      have hterm_le : ∀ q ∈ Qset Q,
          |varpi (f q) - ArithmeticFunction.vonMangoldt (f q) * Rz z (f q)| ≤
          if ¬ Nat.Prime (f q) then ArithmeticFunction.vonMangoldt (f q) else 0 := by
        intro q hq
        have hlo := hL.aqN_lo a ha q hq
        have hposZ : (0 : ℤ) < (a : ℤ) * (q : ℤ) + N := by
          have : (0 : ℝ) < (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by
            push_cast; linarith [Real.rpow_pos_of_pos hx0 (3 / 4 : ℝ)]
          exact_mod_cast this
        have hfR : ((f q : ℕ) : ℝ) = (a : ℝ) * (q : ℝ) + (N : ℝ) := by
          have hZ : ((f q : ℕ) : ℤ) = (a : ℤ) * (q : ℤ) + N := Int.toNat_of_nonneg hposZ.le
          have := congrArg (Int.cast (R := ℝ)) hZ; simpa using this
        by_cases hpr : Nat.Prime (f q)
        · rw [if_neg (not_not.mpr hpr)]
          have hRz1 : Rz z (f q) = 1 := by
            unfold Rz; rw [if_pos]; right; rw [hpr.minFac_eq, hfR]; linarith
          rw [hRz1, mul_one, ArithmeticFunction.vonMangoldt_apply_prime hpr]
          unfold varpi; rw [if_pos hpr, sub_self, abs_zero]
        · rw [if_pos hpr]
          unfold varpi; rw [if_neg hpr, zero_sub, abs_neg, abs_mul,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          have hRz_bd : |Rz z (f q)| ≤ 1 := by
            unfold Rz; split_ifs <;> norm_num
          calc ArithmeticFunction.vonMangoldt (f q) * |Rz z (f q)|
              ≤ ArithmeticFunction.vonMangoldt (f q) * 1 :=
                mul_le_mul_of_nonneg_left hRz_bd ArithmeticFunction.vonMangoldt_nonneg
            _ = ArithmeticFunction.vonMangoldt (f q) := mul_one _
      have hinj : Set.InjOn f (Qset Q : Set ℕ) := by
        intro q₁ hq₁ q₂ hq₂ heq
        have h1 : (0 : ℤ) < (a : ℤ) * (q₁ : ℤ) + N := by
          have : (0 : ℝ) < (((a : ℤ) * (q₁ : ℤ) + N : ℤ) : ℝ) := by
            push_cast; linarith [hL.aqN_lo a ha q₁ hq₁, Real.rpow_pos_of_pos hx0 (3 / 4 : ℝ)]
          exact_mod_cast this
        have h2 : (0 : ℤ) < (a : ℤ) * (q₂ : ℤ) + N := by
          have : (0 : ℝ) < (((a : ℤ) * (q₂ : ℤ) + N : ℤ) : ℝ) := by
            push_cast; linarith [hL.aqN_lo a ha q₂ hq₂, Real.rpow_pos_of_pos hx0 (3 / 4 : ℝ)]
          exact_mod_cast this
        have hZ : (a : ℤ) * (q₁ : ℤ) + N = (a : ℤ) * (q₂ : ℤ) + N := by
          have := congrArg (Int.ofNat) heq
          simpa only [f, Int.ofNat_eq_natCast, Int.toNat_of_nonneg h1.le,
            Int.toNat_of_nonneg h2.le] using this
        have haZ : (a : ℤ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
        have hqZ : (q₁ : ℤ) = (q₂ : ℤ) := mul_left_cancel₀ haZ (by linarith)
        exact_mod_cast hqZ
      have himg : (Qset Q).image f ⊆ Finset.Icc 1 ⌊x⌋₊ := by
        intro n hn
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hn
        have hlo := hL.aqN_lo a ha q hq
        have hhi := hL.aqN_hi a ha q hq
        have hposZ : (0 : ℤ) < (a : ℤ) * (q : ℤ) + N := by
          have : (0 : ℝ) < (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by
            push_cast; linarith [Real.rpow_pos_of_pos hx0 (3 / 4 : ℝ)]
          exact_mod_cast this
        have hfR : ((f q : ℕ) : ℝ) = (a : ℝ) * (q : ℝ) + (N : ℝ) := by
          have hZ : ((f q : ℕ) : ℤ) = (a : ℤ) * (q : ℤ) + N := Int.toNat_of_nonneg hposZ.le
          have := congrArg (Int.cast (R := ℝ)) hZ; simpa using this
        rw [Finset.mem_Icc]
        exact ⟨by dsimp only [f]; omega, Nat.le_floor (by rw [hfR]; exact hhi)⟩
      have hpsi_sub : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (if ¬ Nat.Prime n then ArithmeticFunction.vonMangoldt n else 0) = psi x - theta x := by
        unfold psi theta
        have hs := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊x⌋₊) Nat.Prime
          (fun n => ArithmeticFunction.vonMangoldt n)).symm
        have hp : ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, ArithmeticFunction.vonMangoldt p =
            ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) :=
          Finset.sum_congr rfl fun p hp =>
            ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2
        rw [← Finset.sum_filter]
        linarith
      calc ∑ q ∈ Qset Q, |varpi (f q) - ArithmeticFunction.vonMangoldt (f q) * Rz z (f q)|
          ≤ ∑ q ∈ Qset Q, (if ¬ Nat.Prime (f q) then ArithmeticFunction.vonMangoldt (f q) else 0) :=
            Finset.sum_le_sum hterm_le
        _ = ∑ n ∈ (Qset Q).image f, (if ¬ Nat.Prime n then ArithmeticFunction.vonMangoldt n else 0) :=
            (Finset.sum_image (f := fun n => if ¬ Nat.Prime n then ArithmeticFunction.vonMangoldt n else 0)
              (fun q₁ hq₁ q₂ hq₂ h => hinj hq₁ hq₂ h)).symm
        _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (if ¬ Nat.Prime n then ArithmeticFunction.vonMangoldt n else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by
              split_ifs
              · exact le_rfl
              · exact ArithmeticFunction.vonMangoldt_nonneg
        _ = psi x - theta x := hpsi_sub
    have hgap := (theta_le_psi_sub x (by linarith)).2
    have hgap_le : psi x - theta x ≤ 4 * Real.sqrt x * L := by
      have hl4 : Real.log 4 ≤ 2 := by
        have h4 : (4 : ℝ) ≤ Real.exp 2 := by
          have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
          have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          rw [h2]; nlinarith
        exact (Real.log_le_iff_le_exp (by norm_num)).mpr h4
      have hx13 : x ^ (1 / 3 : ℝ) ≤ Real.sqrt x := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hsq0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
      nlinarith
    have hdcard : ((dset k B Q).card : ℝ) ≤ (8 : ℝ) ^ k * a0 k B Q := by
      have h1 := hL.dset_hi
      have hlogL_half : (1 / 2 : ℝ) ≤ Real.log L := by linarith [hL.logL_lo, hL.loglogQ_ge]
      have hpow_half : (1 / 2 : ℝ) ^ k ≤ (Real.log L) ^ k := pow_le_pow_left₀ (by norm_num) hlogL_half k
      have ha0_nn : 0 ≤ a0 k B Q := by
        unfold a0
        have : 0 ≤ Real.log Q := by linarith [hL.logQ_ge]
        positivity
      calc ((dset k B Q).card : ℝ)
          ≤ (4 : ℝ) ^ k * a0 k B Q / (Real.log L) ^ k := h1
        _ ≤ (4 : ℝ) ^ k * a0 k B Q / (1 / 2 : ℝ) ^ k :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_half
        _ = (8 : ℝ) ^ k * a0 k B Q := by
            rw [div_eq_mul_inv, one_div, inv_pow, inv_inv]
            have h8 : (4 : ℝ) ^ k * (2 : ℝ) ^ k = (8 : ℝ) ^ k := by rw [← mul_pow]; norm_num
            rw [← h8]; ring
    calc |∑ q ∈ Qset Q, ∑ a ∈ dset k B Q,
            c q * u a * (varpi (Int.toNat ((a : ℤ) * (q : ℤ) + N)) -
              ArithmeticFunction.vonMangoldt (Int.toNat ((a : ℤ) * (q : ℤ) + N)) *
                Rz z (Int.toNat ((a : ℤ) * (q : ℤ) + N)))|
        ≤ ∑ q ∈ Qset Q, ∑ a ∈ dset k B Q,
            |c q * u a * (varpi (Int.toNat ((a : ℤ) * (q : ℤ) + N)) -
              ArithmeticFunction.vonMangoldt (Int.toNat ((a : ℤ) * (q : ℤ) + N)) *
                Rz z (Int.toNat ((a : ℤ) * (q : ℤ) + N)))| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun q _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ q ∈ Qset Q, ∑ a ∈ dset k B Q,
            |varpi (Int.toNat ((a : ℤ) * (q : ℤ) + N)) -
              ArithmeticFunction.vonMangoldt (Int.toNat ((a : ℤ) * (q : ℤ) + N)) *
                Rz z (Int.toNat ((a : ℤ) * (q : ℤ) + N))| := by
          refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun a _ => ?_
          rw [abs_mul, abs_mul]
          have hcu : |c q| * |u a| ≤ 1 := by
            calc |c q| * |u a| ≤ 1 * 1 := mul_le_mul (hc q) (hu a) (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          calc |c q| * |u a| * |_| ≤ 1 * |_| := mul_le_mul_of_nonneg_right hcu (abs_nonneg _)
            _ = |_| := one_mul _
      _ = ∑ a ∈ dset k B Q, ∑ q ∈ Qset Q,
            |varpi (Int.toNat ((a : ℤ) * (q : ℤ) + N)) -
              ArithmeticFunction.vonMangoldt (Int.toNat ((a : ℤ) * (q : ℤ) + N)) *
                Rz z (Int.toNat ((a : ℤ) * (q : ℤ) + N))| := Finset.sum_comm
      _ ≤ ∑ _a ∈ dset k B Q, (psi x - theta x) := Finset.sum_le_sum hinner
      _ = ((dset k B Q).card : ℝ) * (psi x - theta x) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((8 : ℝ) ^ k * a0 k B Q) * (4 * Real.sqrt x * L) :=
          mul_le_mul hdcard hgap_le (theta_le_psi_sub x (by linarith)).1 (by
            have ha0_nn : 0 ≤ a0 k B Q := by
              unfold a0
              have : 0 ≤ Real.log Q := by linarith [hL.logQ_ge]
              positivity
            positivity)
      _ ≤ x ^ (2 / 3 : ℝ) := hpp_le
  -- Step 2: Identify ∑_{q ∈ Qset} ∑_{a ∈ dset} c q * u a * (Λ Rz - Phi)(aq+N) = V * T3 F
  let hC : ℕ → ℂ := fun a => if a ∈ dset k B Q then ((u a : ℝ) : ℂ) else 0
  let cC : ℕ → ℂ := fun q => ((c q : ℝ) : ℂ)
  let F : ℕ → ℝ := fun n =>
    (1 / Vmass x N k lam) *
      ∑ a ∈ dset k B Q,
        if 0 < (n : ℤ) - N ∧ a ∣ ((n : ℤ) - N).toNat
        then u a * c (((n : ℤ) - N).toNat / a) else 0
  have hF_cplx : ∀ n : ℕ, ((F n : ℝ) : ℂ) = Gh x N k lam hC cC ((n : ℤ) - N) := by
    intro n
    unfold F Gh
    by_cases hpos : 0 < (n : ℤ) - N
    · rw [if_pos hpos]
      push_cast
      congr 1
      rw [Finset.sum_filter]
      have hsub : dset k B Q ⊆ KcShiftTII.Aset x N k lam := hL.dset_sub_ATII
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun a ha => ?_
        dsimp only [hC, cC]
        rw [if_pos ha]
        by_cases hd : a ∣ ((n : ℤ) - N).toNat
        · rw [if_pos ⟨hpos, hd⟩, if_pos hd]; push_cast; rfl
        · rw [if_neg (fun hh => hd hh.2), if_neg hd]; simp
      · intro a _ hna
        dsimp only [hC]; rw [if_neg hna, zero_mul, ite_self]
    · rw [if_neg hpos]
      have hz : ∑ a ∈ dset k B Q,
          (if 0 < (n : ℤ) - N ∧ a ∣ ((n : ℤ) - N).toNat
            then u a * c (((n : ℤ) - N).toNat / a) else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => if_neg fun hh => hpos hh.1
      rw [hz, mul_zero, Complex.ofReal_zero]
  have hF_supp : ∀ n : ℕ, F n ≠ 0 → 4 * x ^ (3 / 4 : ℝ) ≤ (n : ℝ) ∧ 1 ≤ n ∧ n ≤ ⌊x⌋₊ := by
    intro n hne
    have hsum_ne : ∑ a ∈ dset k B Q,
        (if 0 < (n : ℤ) - N ∧ a ∣ ((n : ℤ) - N).toNat
          then u a * c (((n : ℤ) - N).toNat / a) else 0) ≠ 0 := by
      intro hz; apply hne; unfold F; rw [hz, mul_zero]
    obtain ⟨a, ha, hta⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    have ⟨hpos, hd⟩ : 0 < (n : ℤ) - N ∧ a ∣ ((n : ℤ) - N).toNat := by
      by_contra hc; exact hta (if_neg hc)
    rw [if_pos ⟨hpos, hd⟩] at hta
    set q := ((n : ℤ) - N).toNat / a
    have hq_mem : q ∈ Qset Q := by
      by_contra hnq; exact hta (by rw [hc_supp q hnq, mul_zero])
    have hn_eq : (n : ℤ) = (a : ℤ) * (q : ℤ) + N := by
      have hm : a * q = ((n : ℤ) - N).toNat := Nat.mul_div_cancel' hd
      have hmZ : (a : ℤ) * (q : ℤ) = (n : ℤ) - N := by
        have := congrArg (Int.ofNat) hm
        simpa only [Int.ofNat_eq_natCast, Nat.cast_mul, Int.toNat_of_nonneg hpos.le] using this
      linarith
    have hnR : (n : ℝ) = (a : ℝ) * (q : ℝ) + (N : ℝ) := by
      have := congrArg (Int.cast (R := ℝ)) hn_eq; simpa using this
    have hlo := hL.aqN_lo a ha q hq_mem
    have hhi := hL.aqN_hi a ha q hq_mem
    rw [← hnR] at hlo hhi
    have hn1 : 1 ≤ n := by
      have : (1 : ℝ) ≤ (n : ℝ) := by linarith [Real.one_le_rpow (by linarith : 1 ≤ x) (by norm_num : (0 : ℝ) ≤ 3 / 4)]
      exact_mod_cast this
    exact ⟨hlo, hn1, Nat.le_floor hhi⟩
  -- Weighted sum rewrites to Vmass * ∑_{n ∈ Icc 1 ⌊x⌋₊} F n * g n
  have hsum_F : ∀ g : ℕ → ℝ,
      ∑ q ∈ Qset Q, ∑ a ∈ dset k B Q,
        c q * u a * g (Int.toNat ((a : ℤ) * (q : ℤ) + N)) =
      Vmass x N k lam * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, F n * g n := by
    intro g
    rw [Finset.mul_sum]
    have hterm : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
        Vmass x N k lam * (F n * g n) =
        ∑ a ∈ dset k B Q,
          if 0 < (n : ℤ) - N ∧ a ∣ ((n : ℤ) - N).toNat
          then c (((n : ℤ) - N).toNat / a) * u a * g n else 0 := by
      intro n _
      unfold F
      rw [← mul_assoc, ← mul_assoc, mul_one_div_cancel hV_pos.ne', one_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm (s := Qset Q),
      Finset.sum_comm (s := Finset.Icc 1 ⌊x⌋₊)]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha1 : 1 ≤ a := (dset_prime_props hk1 hB2 (by linarith [hL.Q_ge]) ha).2.2.1
    have hfilt_eq : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (if 0 < (n : ℤ) - N ∧ a ∣ ((n : ℤ) - N).toNat
          then c (((n : ℤ) - N).toNat / a) * u a * g n else 0) =
        ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ =>
            0 < (n : ℤ) - N ∧ a ∣ ((n : ℤ) - N).toNat ∧ ((n : ℤ) - N).toNat / a ∈ Qset Q),
          c (((n : ℤ) - N).toNat / a) * u a * g n := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases h1 : 0 < (n : ℤ) - N ∧ a ∣ ((n : ℤ) - N).toNat
      · by_cases h2 : ((n : ℤ) - N).toNat / a ∈ Qset Q
        · rw [if_pos h1, if_pos ⟨h1.1, h1.2, h2⟩]
        · rw [if_pos h1, if_neg (fun hh => h2 hh.2.2), hc_supp _ h2, zero_mul, zero_mul]
      · rw [if_neg h1, if_neg (fun hh => h1 ⟨hh.1, hh.2.1⟩)]
    rw [hfilt_eq]
    refine Finset.sum_nbij'
      (fun q => Int.toNat ((a : ℤ) * (q : ℤ) + N))
      (fun n => ((n : ℤ) - N).toNat / a) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      have hlo := hL.aqN_lo a ha q hq
      have hhi := hL.aqN_hi a ha q hq
      have hposZ : (0 : ℤ) < (a : ℤ) * (q : ℤ) + N := by
        have : (0 : ℝ) < (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by
          push_cast; linarith [Real.rpow_pos_of_pos hx0 (3 / 4 : ℝ)]
        exact_mod_cast this
      have hnZ : ((Int.toNat ((a : ℤ) * (q : ℤ) + N) : ℕ) : ℤ) = (a : ℤ) * (q : ℤ) + N :=
        Int.toNat_of_nonneg hposZ.le
      have hnR : ((Int.toNat ((a : ℤ) * (q : ℤ) + N) : ℕ) : ℝ) = (a : ℝ) * (q : ℝ) + (N : ℝ) := by
        have h := congrArg (Int.cast (R := ℝ)) hnZ
        push_cast at h
        exact h
      have hsub : ((Int.toNat ((a : ℤ) * (q : ℤ) + N) : ℕ) : ℤ) - N = (a : ℤ) * (q : ℤ) := by linarith
      have hqpos : 0 < q := ((mem_Qset_iff (by linarith [hL.Q_ge])).mp hq).1.pos
      have hsub_pos : 0 < ((Int.toNat ((a : ℤ) * (q : ℤ) + N) : ℕ) : ℤ) - N := by
        rw [hsub]; positivity
      have htoNat : (((Int.toNat ((a : ℤ) * (q : ℤ) + N) : ℕ) : ℤ) - N).toNat = a * q := by
        rw [hsub]; omega
      have hdvd : a ∣ (((Int.toNat ((a : ℤ) * (q : ℤ) + N) : ℕ) : ℤ) - N).toNat := by
        rw [htoNat]; exact ⟨q, rfl⟩
      have hdiv : (((Int.toNat ((a : ℤ) * (q : ℤ) + N) : ℕ) : ℤ) - N).toNat / a = q := by
        rw [htoNat, Nat.mul_div_cancel_left q (by omega)]
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, Nat.le_floor (by rw [hnR]; exact hhi)⟩, hsub_pos, hdvd, by rw [hdiv]; exact hq⟩
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter] at hn
      exact hn.2.2.2
    · intro q hq
      have hposZ : (0 : ℤ) < (a : ℤ) * (q : ℤ) + N := by
        have : (0 : ℝ) < (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by
          push_cast; linarith [hL.aqN_lo a ha q hq, Real.rpow_pos_of_pos hx0 (3 / 4 : ℝ)]
        exact_mod_cast this
      have hnZ : ((Int.toNat ((a : ℤ) * (q : ℤ) + N) : ℕ) : ℤ) = (a : ℤ) * (q : ℤ) + N :=
        Int.toNat_of_nonneg hposZ.le
      have htoNat : (((Int.toNat ((a : ℤ) * (q : ℤ) + N) : ℕ) : ℤ) - N).toNat = a * q := by
        rw [hnZ]; omega
      rw [htoNat, Nat.mul_div_cancel_left q (by omega)]
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
      have hm : a * (((n : ℤ) - N).toNat / a) = ((n : ℤ) - N).toNat := Nat.mul_div_cancel' hn.2.2.1
      have hmZ : (a : ℤ) * ((((n : ℤ) - N).toNat / a : ℕ) : ℤ) = (n : ℤ) - N := by
        have := congrArg (Int.ofNat) hm
        simpa only [Int.ofNat_eq_natCast, Nat.cast_mul, Int.toNat_of_nonneg hn.2.1.le] using this
      have hsumZ : (a : ℤ) * ((((n : ℤ) - N).toNat / a : ℕ) : ℤ) + N = (n : ℤ) := by linarith
      rw [hsumZ]; exact Int.toNat_natCast n
    · intro q hq
      have hposZ : (0 : ℤ) < (a : ℤ) * (q : ℤ) + N := by
        have : (0 : ℝ) < (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by
          push_cast; linarith [hL.aqN_lo a ha q hq, Real.rpow_pos_of_pos hx0 (3 / 4 : ℝ)]
        exact_mod_cast this
      have hnZ : ((Int.toNat ((a : ℤ) * (q : ℤ) + N) : ℕ) : ℤ) = (a : ℤ) * (q : ℤ) + N :=
        Int.toNat_of_nonneg hposZ.le
      have htoNat : (((Int.toNat ((a : ℤ) * (q : ℤ) + N) : ℕ) : ℤ) - N).toNat = a * q := by
        rw [hnZ]; omega
      rw [htoNat, Nat.mul_div_cancel_left q (by omega)]
  -- Apply Vaughan's identity and T1 - T2 = ∑ F * Phi
  have hF_vaughan_supp : ∀ n, F n ≠ 0 → U < (n : ℝ) ∧ 1 ≤ n ∧ n ≤ ⌊x⌋₊ := by
    intro n hne
    have ⟨hlo, h1, h2⟩ := hF_supp n hne
    exact ⟨by linarith [h10_34, Real.rpow_pos_of_pos hx0 (1 / 10 : ℝ)], h1, h2⟩
  have hVaugh := KcShiftP71.vaughanRough ⌊x⌋₊ z U U hU1 hU1 F hF_vaughan_supp
  have hT12 := KcShiftP71.TypeI.T1_sub_T2_eq ⌊x⌋₊ z U U F (fun n hne => (hF_supp n hne).2)
  have hT3_ident : ∑ q ∈ Qset Q, ∑ a ∈ dset k B Q,
      c q * u a * (ArithmeticFunction.vonMangoldt (Int.toNat ((a : ℤ) * (q : ℤ) + N)) *
        Rz z (Int.toNat ((a : ℤ) * (q : ℤ) + N)) -
        Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N))) =
      Vmass x N k lam * T3 ⌊x⌋₊ z U U F := by
    have h1 := hsum_F (fun n => ArithmeticFunction.vonMangoldt n * Rz z n)
    have h2 := hsum_F (fun n => Phi z U U n)
    have hsub : ∑ q ∈ Qset Q, ∑ a ∈ dset k B Q,
        c q * u a * (ArithmeticFunction.vonMangoldt (Int.toNat ((a : ℤ) * (q : ℤ) + N)) *
          Rz z (Int.toNat ((a : ℤ) * (q : ℤ) + N)) -
          Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N))) =
        (∑ q ∈ Qset Q, ∑ a ∈ dset k B Q,
          c q * u a * (ArithmeticFunction.vonMangoldt (Int.toNat ((a : ℤ) * (q : ℤ) + N)) *
            Rz z (Int.toNat ((a : ℤ) * (q : ℤ) + N)))) -
        (∑ q ∈ Qset Q, ∑ a ∈ dset k B Q,
          c q * u a * Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hsub, h1, h2]
    have hcomm : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, F n * (ArithmeticFunction.vonMangoldt n * Rz z n) =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * Rz z n * F n :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hcomm, hVaugh, ← hT12]
    ring
  -- Step 3: Bound T3 ⌊x⌋₊ z U U F by dyadic decomposition + h23 (Theorem 2.3 sharp)
  set X : ℕ := ⌊x⌋₊
  set M0 : ℕ := ⌊U⌋₊
  have hM0_ge : x ^ (1 / 11 : ℝ) ≤ (M0 : ℝ) := by
    have h1 := Nat.lt_floor_add_one U
    have hx11 : 1 ≤ x ^ (1 / 11 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    linarith [h11_10]
  have hM01 : 1 ≤ M0 := by
    have : (1 : ℝ) ≤ (M0 : ℝ) := le_trans (Real.one_le_rpow (by linarith) (by norm_num)) hM0_ge
    exact_mod_cast this
  have hT3_dyadic : T3 X z U U F = ∑ i ∈ Finset.range X, ∑ j ∈ Finset.range X,
      ∑ d ∈ Finset.Ioc (M0 * 2 ^ i) (2 * (M0 * 2 ^ i)),
        ∑ r ∈ Finset.Ioc (M0 * 2 ^ j) (2 * (M0 * 2 ^ j)),
          nuz z d * cV U r * Rz z r * F (d * r) := by
    unfold T3
    have hsub1 : (Finset.Icc 1 X).filter (fun d : ℕ => U < (d : ℝ)) = Finset.Ioc M0 X := by
      ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · intro ⟨⟨_, hdX⟩, hUd⟩; exact ⟨(Nat.floor_lt (by positivity)).mpr hUd, hdX⟩
      · intro ⟨hMd, hdX⟩
        exact ⟨⟨by omega, hdX⟩, lt_of_lt_of_le (Nat.lt_floor_add_one U) (by exact_mod_cast hMd)⟩
    rw [hsub1]
    have hX_le : X ≤ M0 * 2 ^ X := by
      have : X < 2 ^ X := Nat.lt_two_pow_self
      nlinarith
    have h1 : ∀ f : ℕ → ℝ, (∀ d, X < d → f d = 0) →
        ∑ d ∈ Finset.Ioc M0 X, f d =
        ∑ i ∈ Finset.range X, ∑ d ∈ Finset.Ioc (M0 * 2 ^ i) (2 * (M0 * 2 ^ i)), f d := by
      intro f hf
      rw [← KcShiftP71.T2.dyadic_sum M0 f X]
      refine Finset.sum_subset (Finset.Ioc_subset_Ioc_right hX_le) fun d hd hnot => ?_
      simp only [Finset.mem_Ioc] at hd hnot
      exact hf d (by omega)
    rw [h1 (fun d => ∑ r ∈ Finset.Ioc M0 X, nuz z d * cV U r * Rz z r * F (d * r))]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hinner : ∑ d ∈ Finset.Ioc (M0 * 2 ^ i) (2 * (M0 * 2 ^ i)),
            ∑ r ∈ Finset.Ioc M0 X, nuz z d * cV U r * Rz z r * F (d * r) =
          ∑ d ∈ Finset.Ioc (M0 * 2 ^ i) (2 * (M0 * 2 ^ i)),
            ∑ j ∈ Finset.range X, ∑ r ∈ Finset.Ioc (M0 * 2 ^ j) (2 * (M0 * 2 ^ j)),
              nuz z d * cV U r * Rz z r * F (d * r) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        exact h1 (fun r => nuz z d * cV U r * Rz z r * F (d * r)) fun r hr => by
          have hF0 : F (d * r) = 0 := by
            by_contra hne
            have hle := (hF_supp (d * r) hne).2.2
            have hd1 : 1 ≤ d := by rw [Finset.mem_Ioc] at hd; omega
            have : X < d * r := by nlinarith
            omega
          rw [hF0, mul_zero]
      rw [hinner, Finset.sum_comm]
    · intro d hd
      refine Finset.sum_eq_zero fun r hr => ?_
      have hr1 : 1 ≤ r := by rw [Finset.mem_Ioc] at hr; omega
      have hF0 : F (d * r) = 0 := by
        by_contra hne
        have hle := (hF_supp (d * r) hne).2.2
        have : X < d * r := by nlinarith
        omega
      rw [hF0, mul_zero]
  set Kc : ℝ := C23 * Sbound k lam * L ^ (1 - Cp - Ep / 2) * ς with hKcdef
  have hKc0 : 0 ≤ Kc := by
    rw [hKcdef]
    have hS0 : 0 ≤ Sbound k lam := by
      unfold Sbound
      have hll0 : 0 ≤ Real.log L := by linarith [hL.logL_lo, hL.loglogQ_ge]
      have hB0 : 0 ≤ B := by linarith
      have h1 : 0 ≤ ∑ i ∈ Finset.Icc 1 k, lam i :=
        Finset.sum_nonneg fun i _ => by unfold lam lamQ; positivity
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      have : 0 ≤ (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 := div_nonneg h1 this.le
      linarith
    have hLpow0 : 0 ≤ L ^ (1 - Cp - Ep / 2) := Real.rpow_nonneg hL0.le _
    positivity
  have hblock : ∀ i j : ℕ,
      |∑ d ∈ Finset.Ioc (M0 * 2 ^ i) (2 * (M0 * 2 ^ i)),
        ∑ r ∈ Finset.Ioc (M0 * 2 ^ j) (2 * (M0 * 2 ^ j)),
          nuz z d * cV U r * Rz z r * F (d * r)| ≤
      Kc * (if ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) ≤ x
        then ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) else 0) := by
    intro i j
    set M₁ : ℕ := M0 * 2 ^ i
    set M₂ : ℕ := M0 * 2 ^ j
    have hM₁_cast : (M₁ : ℝ) = (M0 : ℝ) * 2 ^ i := by dsimp only [M₁]; push_cast; rfl
    have hM₂_cast : (M₂ : ℝ) = (M0 : ℝ) * 2 ^ j := by dsimp only [M₂]; push_cast; rfl
    rw [← hM₁_cast, ← hM₂_cast]
    by_cases hhi : (M₁ : ℝ) * (M₂ : ℝ) ≤ x
    · rw [if_pos hhi]
      by_cases hlo : x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ)
      · have hM₁δ : x ^ (1 / 11 : ℝ) ≤ (M₁ : ℝ) := by
          rw [hM₁_cast]; have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num); nlinarith
        have hM₂δ : x ^ (1 / 11 : ℝ) ≤ (M₂ : ℝ) := by
          rw [hM₂_cast]; have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num); nlinarith
        have hM₁1 : (1 : ℝ) ≤ (M₁ : ℝ) := le_trans (Real.one_le_rpow (by linarith) (by norm_num)) hM₁δ
        have hM₂1 : (1 : ℝ) ≤ (M₂ : ℝ) := le_trans (Real.one_le_rpow (by linarith) (by norm_num)) hM₂δ
        have hM₁x : (M₁ : ℝ) ≤ x := by nlinarith
        have h2M₂_le_x : (2 * M₂ : ℝ) ≤ x := by
          have h2 : (2 : ℝ) ≤ (M₁ : ℝ) := by
            have : (2 : ℝ) ≤ x ^ (1 / 11 : ℝ) := by
              have h1 : (2 : ℝ) ^ (11 : ℝ) ≤ (10000 : ℝ) := by norm_num
              have h2 : (2 : ℝ) = ((2 : ℝ) ^ (11 : ℝ)) ^ (1 / 11 : ℝ) := by
                rw [← Real.rpow_mul (by norm_num)]; norm_num
              rw [h2]
              exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
            linarith
          nlinarith
        let α : ℕ → ℂ := fun d => if M₁ < d ∧ d ≤ 2 * M₁ then ((nuz z d : ℝ) : ℂ) else 0
        let β : ℕ → ℂ := fun r =>
          if M₂ < r ∧ r ≤ 2 * M₂ ∧ Nat.Coprime r N.natAbs
          then ((L ^ (Cp - 1) * cV U r * Rz z r : ℝ) : ℂ) else 0
        have hLC1 : 1 ≤ L ^ Cp := Real.one_le_rpow hL1 hP.2.2.2.2.2.2.2.2.2.2.1.le
        have hRanges : Ranges x (1 / 11 : ℝ) M₁ M₂ M₁ (2 * M₁) M₂ (2 * M₂) :=
          ⟨hM₁δ, hM₂δ, hlo, hhi, le_rfl, le_rfl, le_rfl, le_rfl⟩
        have hCoeffs : Coeffs x N Cp ζ ζ M₁ (2 * M₁) M₂ (2 * M₂) α β := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro m; dsimp only [α]; split_ifs
            · rw [Complex.norm_real, Real.norm_eq_abs]
              have hnu : |nuz z m| ≤ 1 := by
                unfold nuz Rz; split_ifs
                · have h1 : |(ArithmeticFunction.moebius m : ℤ)| ≤ 1 := by
                    by_cases hs : Squarefree m
                    · rw [ArithmeticFunction.moebius_apply_of_squarefree hs, abs_pow, abs_neg, abs_one, one_pow]
                    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
                  rw [mul_one]; exact_mod_cast h1
                · norm_num
              linarith
            · rw [norm_zero]; linarith
          · intro n; dsimp only [β]; split_ifs with hn
            · rw [Complex.norm_real, Real.norm_eq_abs]
              have hcv0 : 0 ≤ cV U n := KcShiftP71.T2.cV_nonneg U n
              have hcv_le : cV U n ≤ L := by
                have h1 := KcShiftP71.T2.cV_le_log U n
                have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
                have hn_x : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hn.2.1) h2M₂_le_x
                exact le_trans h1 (Real.log_le_log hn_pos hn_x)
              have hrz0 : 0 ≤ Rz z n := KcShiftP71.rz_nonneg z n
              have hrz1 : Rz z n ≤ 1 := by unfold Rz; split_ifs <;> norm_num
              have hLpos' : 0 ≤ L ^ (Cp - 1) := Real.rpow_nonneg hL0.le _
              rw [abs_of_nonneg (by positivity)]
              calc L ^ (Cp - 1) * cV U n * Rz z n
                  ≤ L ^ (Cp - 1) * L * 1 := by
                    apply mul_le_mul (mul_le_mul_of_nonneg_left hcv_le hLpos') hrz1 hrz0 (by positivity)
                _ = L ^ Cp := by
                    rw [mul_one, ← Real.rpow_add_one hL0.ne']; congr 1; ring
            · rw [norm_zero]; linarith
          · intro m hm; dsimp only [α]; split_ifs with h1
            · have : Rz z m = 0 := by
                unfold Rz; rw [if_neg (fun h2 => hm ⟨h1.1, h1.2, h2⟩)]
              unfold nuz; rw [this, mul_zero, Complex.ofReal_zero]
            · rfl
          · intro n hn; dsimp only [β]; split_ifs with h1
            · have hrz : Rz z n = 0 := by
                unfold Rz; rw [if_neg (fun h2 => hn ⟨h1.1, h1.2.1, h1.2.2, Or.inr h2⟩)]
              rw [hrz, mul_zero, Complex.ofReal_zero]
            · rfl
        have hCond : CondMStar x N (A0parS Cp Ep ζ ζ ι ϱ k) (A1parS Cp Ep ζ ζ ι ϱ k) M₁ α := by
          intro q hq_nz ξ hq t ht u' v' hu' hv'
          haveI : NeZero q := hq_nz
          have key := h22 x hx22_le M₁ hM₁δ hM₁x u' v' hu' hv' 0 le_rfl zero_le_one 0
            (by rw [abs_zero]; positivity) q ξ hq t ht
          have hC_kill : C22 * (M₁ : ℝ) * L ^ (-(A1parS Cp Ep ζ ζ ι ϱ k + 1)) ≤
              (M₁ : ℝ) * L ^ (-A1parS Cp Ep ζ ζ ι ϱ k) := by
            have hpow_eq : L ^ (-(A1parS Cp Ep ζ ζ ι ϱ k + 1)) =
                L ^ (-A1parS Cp Ep ζ ζ ι ϱ k) * L ^ (-1 : ℝ) := by
              rw [← Real.rpow_add hL0]; congr 1; ring
            rw [hpow_eq, Real.rpow_neg_one]
            have hCL : C22 * L⁻¹ ≤ 1 := by
              rw [← div_eq_mul_inv, div_le_one hL0]; exact hC22_le_L
            calc C22 * (M₁ : ℝ) * (L ^ (-A1parS Cp Ep ζ ζ ι ϱ k) * L⁻¹)
                = (C22 * L⁻¹) * ((M₁ : ℝ) * L ^ (-A1parS Cp Ep ζ ζ ι ϱ k)) := by ring
              _ ≤ 1 * ((M₁ : ℝ) * L ^ (-A1parS Cp Ep ζ ζ ι ϱ k)) :=
                  mul_le_mul_of_nonneg_right hCL (by positivity)
              _ = (M₁ : ℝ) * L ^ (-A1parS Cp Ep ζ ζ ι ϱ k) := one_mul _
          refine le_trans (le_trans (le_of_eq (congrArg norm ?_)) key) hC_kill
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [Finset.mem_Ioc] at hm
          have hmM : M₁ < m ∧ m ≤ 2 * M₁ := ⟨by omega, by omega⟩
          dsimp only [α]; rw [if_pos hmM]
          have hnu_eq : ((nuz z m : ℝ) : ℂ) =
              if m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)
              then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0 := by
            unfold nuz Rz; split_ifs <;> simp
          rw [hnu_eq, Real.rpow_zero, Complex.ofReal_one, mul_one]
          have hexp : (-((0 : ℝ) : ℂ) + Complex.I * (((0 + t : ℝ) : ℂ))) = Complex.I * (t : ℂ) := by
            push_cast; ring
          rw [hexp]
        have hhC : ∀ a, ‖hC a‖ ≤ 1 := by
          intro a; dsimp only [hC]; split_ifs
          · rw [Complex.norm_real, Real.norm_eq_abs]; exact hu a
          · rw [norm_zero]; norm_num
        have hcC : ∀ q, ‖cC q‖ ≤ 1 := by
          intro q; dsimp only [cC]; rw [Complex.norm_real, Real.norm_eq_abs]; exact hc q
        have hcCς : ∀ Y : ℝ, x ^ (1 / 2 : ℝ) ≤ Y →
            ∑ q ∈ Finset.Icc 1 ⌊Y⌋₊, ‖cC q‖ ^ 2 ≤ ς ^ 2 * Y := by
          intro Y hY
          have heq : ∀ q, ‖cC q‖ ^ 2 = (c q) ^ 2 := fun q => by
            dsimp only [cC]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
          simp_rw [heq]; exact hcς Y hY
        have hbound := h23 x hx23_le lam M₁ M₂ M₁ (2 * M₁) M₂ (2 * M₂) α β
          ⟨hL.famTII, hRanges, hCoeffs⟩ hCond hC hhC cC hcC ς hς hcCς
        have hsum_eq :
            (((L ^ (Cp - 1) * ∑ d ∈ Finset.Ioc M₁ (2 * M₁), ∑ r ∈ Finset.Ioc M₂ (2 * M₂),
                nuz z d * cV U r * Rz z r * F (d * r) : ℝ) : ℂ)) =
            ∑ d ∈ Finset.Ioc M₁ (2 * M₁), ∑ r ∈ Finset.Ioc M₂ (2 * M₂),
              α d * β r * Gh x N k lam hC cC (((d * r : ℕ) : ℤ) - N) := by
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [Finset.mem_Ioc] at hd hr
          rw [← Nat.cast_mul, ← hF_cplx (d * r)]
          dsimp only [α, β]
          rw [if_pos hd]
          by_cases hcop_r : Nat.Coprime r N.natAbs
          · rw [if_pos ⟨hr.1, hr.2, hcop_r⟩]; push_cast; ring
          · rw [if_neg (fun hh => hcop_r hh.2.2)]
            have hrz0 : Rz z r = 0 := by
              unfold Rz; rw [if_neg]
              rintro (rfl | hlt)
              · exact hcop_r (Nat.coprime_one_left _)
              · apply hcop_r
                rw [Nat.coprime_iff_gcd_eq_one]
                by_contra hne
                obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
                have hpr : p ∣ r := hpd.trans (Nat.gcd_dvd_left _ _)
                have hpN : p ∣ N.natAbs := hpd.trans (Nat.gcd_dvd_right _ _)
                have hmf : r.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpr
                have hp_le : (p : ℝ) ≤ (N.natAbs : ℝ) := by
                  exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hN) hpN
                have hmf_le : (r.minFac : ℝ) ≤ (p : ℝ) := by exact_mod_cast hmf
                linarith
            rw [hrz0]; simp
        have hnorm_lhs : L ^ (Cp - 1) * |∑ d ∈ Finset.Ioc M₁ (2 * M₁), ∑ r ∈ Finset.Ioc M₂ (2 * M₂),
              nuz z d * cV U r * Rz z r * F (d * r)| ≤
            C23 * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(Ep / 2)) * ς := by
          have h1 := hbound
          rw [← hsum_eq, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_pos (Real.rpow_pos_of_pos hL0 _)] at h1
          exact h1
        have hLCpos : 0 < L ^ (Cp - 1) := Real.rpow_pos_of_pos hL0 _
        have hR : C23 * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(Ep / 2)) * ς =
            L ^ (Cp - 1) * (Kc * ((M₁ : ℝ) * (M₂ : ℝ))) := by
          rw [hKcdef]
          have hexp : L ^ (Cp - 1) * L ^ (1 - Cp - Ep / 2) = L ^ (-(Ep / 2)) := by
            rw [← Real.rpow_add hL0]; congr 1; ring
          calc C23 * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(Ep / 2)) * ς
              = C23 * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * (L ^ (Cp - 1) * L ^ (1 - Cp - Ep / 2)) * ς := by
                rw [hexp]
            _ = L ^ (Cp - 1) * (C23 * Sbound k lam * L ^ (1 - Cp - Ep / 2) * ς * ((M₁ : ℝ) * (M₂ : ℝ))) := by
                ring
        rw [hR] at hnorm_lhs
        exact le_of_mul_le_mul_left hnorm_lhs hLCpos
      · have hzero : ∑ d ∈ Finset.Ioc M₁ (2 * M₁), ∑ r ∈ Finset.Ioc M₂ (2 * M₂),
            nuz z d * cV U r * Rz z r * F (d * r) = 0 := by
          refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun r hr => ?_
          rw [Finset.mem_Ioc] at hd hr
          have hF0 : F (d * r) = 0 := by
            by_contra hne
            have hge := (hF_supp (d * r) hne).1
            have hdr : ((d * r : ℕ) : ℝ) ≤ 4 * ((M₁ : ℝ) * (M₂ : ℝ)) := by
              push_cast
              have hd' : (d : ℝ) ≤ 2 * (M₁ : ℝ) := by exact_mod_cast hd.2
              have hr' : (r : ℝ) ≤ 2 * (M₂ : ℝ) := by exact_mod_cast hr.2
              nlinarith
            linarith
          rw [hF0, mul_zero]
        rw [hzero, abs_zero]
        positivity
    · rw [if_neg hhi, mul_zero]
      have hzero : ∑ d ∈ Finset.Ioc M₁ (2 * M₁), ∑ r ∈ Finset.Ioc M₂ (2 * M₂),
          nuz z d * cV U r * Rz z r * F (d * r) = 0 := by
        refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun r hr => ?_
        rw [Finset.mem_Ioc] at hd hr
        have hF0 : F (d * r) = 0 := by
          by_contra hne
          have hle := (hF_supp (d * r) hne).2.2
          have hdr : (M₁ : ℝ) * (M₂ : ℝ) < ((d * r : ℕ) : ℝ) := by
            push_cast
            exact mul_lt_mul'' (by exact_mod_cast hd.1) (by exact_mod_cast hr.1)
              (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          have hleR : ((d * r : ℕ) : ℝ) ≤ x := le_trans (by exact_mod_cast hle) (Nat.floor_le hx0.le)
          linarith
        rw [hF0, mul_zero]
      rw [hzero, abs_zero]
  have hT3_le : |T3 X z U U F| ≤ 6 * C23 * Sbound k lam * x * L ^ (2 - Cp - Ep / 2) * ς := by
    rw [hT3_dyadic]
    have hsum := KcShiftP71.T2.double_le (M0 : ℝ) x (by exact_mod_cast hM01) (by linarith) X
    calc |∑ i ∈ Finset.range X, ∑ j ∈ Finset.range X,
            ∑ d ∈ Finset.Ioc (M0 * 2 ^ i) (2 * (M0 * 2 ^ i)),
              ∑ r ∈ Finset.Ioc (M0 * 2 ^ j) (2 * (M0 * 2 ^ j)),
                nuz z d * cV U r * Rz z r * F (d * r)|
        ≤ ∑ i ∈ Finset.range X, ∑ j ∈ Finset.range X,
            Kc * (if ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) ≤ x
              then ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) else 0) :=
          le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun i _ =>
              le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => hblock i j))
      _ = Kc * ∑ i ∈ Finset.range X, ∑ j ∈ Finset.range X,
            (if ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) ≤ x
              then ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]
      _ ≤ Kc * (2 * x * (2 * L + 1)) := mul_le_mul_of_nonneg_left hsum hKc0
      _ ≤ Kc * (6 * x * L) := by
          apply mul_le_mul_of_nonneg_left _ hKc0
          have : 2 * x * (2 * L + 1) ≤ 2 * x * (3 * L) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
      _ = 6 * C23 * Sbound k lam * x * L ^ (2 - Cp - Ep / 2) * ς := by
          rw [hKcdef]
          have hexp : L ^ (1 - Cp - Ep / 2) * L = L ^ (2 - Cp - Ep / 2) := by
            rw [← Real.rpow_add_one hL0.ne']; congr 1; ring
          calc C23 * Sbound k lam * L ^ (1 - Cp - Ep / 2) * ς * (6 * x * L)
              = 6 * C23 * Sbound k lam * x * (L ^ (1 - Cp - Ep / 2) * L) * ς := by ring
            _ = 6 * C23 * Sbound k lam * x * L ^ (2 - Cp - Ep / 2) * ς := by rw [hexp]
  have hdecomp :
      ∑ q ∈ Qset Q, ∑ a ∈ dset k B Q,
        c q * u a * (varpi (Int.toNat ((a : ℤ) * (q : ℤ) + N)) -
          Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N))) =
      (∑ q ∈ Qset Q, ∑ a ∈ dset k B Q,
        c q * u a * (varpi (Int.toNat ((a : ℤ) * (q : ℤ) + N)) -
          ArithmeticFunction.vonMangoldt (Int.toNat ((a : ℤ) * (q : ℤ) + N)) *
            Rz z (Int.toNat ((a : ℤ) * (q : ℤ) + N)))) +
      (∑ q ∈ Qset Q, ∑ a ∈ dset k B Q,
        c q * u a * (ArithmeticFunction.vonMangoldt (Int.toNat ((a : ℤ) * (q : ℤ) + N)) *
          Rz z (Int.toNat ((a : ℤ) * (q : ℤ) + N)) -
          Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hdecomp]
  have hVT3 : |Vmass x N k lam * T3 X z U U F| ≤
      C_fin * (x * L ^ (2 - Cp - Ep / 2) * Real.log L * ς) := by
    rw [abs_mul, abs_of_pos hV_pos]
    have hlogL0 : 0 ≤ Real.log L := by linarith [hL.logL_lo, hL.loglogQ_ge]
    calc Vmass x N k lam * |T3 X z U U F|
        ≤ (4 : ℝ) ^ k * (6 * C23 * Sbound k lam * x * L ^ (2 - Cp - Ep / 2) * ς) :=
          mul_le_mul hV_le hT3_le (abs_nonneg _) (by positivity)
      _ ≤ (4 : ℝ) ^ k * (6 * C23 * (((7 : ℝ) ^ k * B + 4) * Real.log L) * x * L ^ (2 - Cp - Ep / 2) * ς) := by
          have hnn : 0 ≤ (4 : ℝ) ^ k * (6 * C23) * (x * L ^ (2 - Cp - Ep / 2) * ς) := by positivity
          have := mul_le_mul_of_nonneg_right hL.Sbound_le hnn
          linarith
      _ = (6 * (4 : ℝ) ^ k * C23 * ((7 : ℝ) ^ k * B + 4)) * (x * L ^ (2 - Cp - Ep / 2) * Real.log L * ς) := by
          ring
      _ ≤ C_fin * (x * L ^ (2 - Cp - Ep / 2) * Real.log L * ς) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have h1x23 : x ^ (2 / 3 : ℝ) ≤ C_fin * x ^ (2 / 3 : ℝ) := by
    have : (1 : ℝ) ≤ C_fin := le_max_left _ _
    have hnn : 0 ≤ x ^ (2 / 3 : ℝ) := Real.rpow_nonneg hx0.le _
    nlinarith
  calc |∑ q ∈ Qset Q, ∑ a ∈ dset k B Q,
          c q * u a * (varpi (Int.toNat ((a : ℤ) * (q : ℤ) + N)) -
            ArithmeticFunction.vonMangoldt (Int.toNat ((a : ℤ) * (q : ℤ) + N)) *
              Rz z (Int.toNat ((a : ℤ) * (q : ℤ) + N))) +
        ∑ q ∈ Qset Q, ∑ a ∈ dset k B Q,
          c q * u a * (ArithmeticFunction.vonMangoldt (Int.toNat ((a : ℤ) * (q : ℤ) + N)) *
            Rz z (Int.toNat ((a : ℤ) * (q : ℤ) + N)) -
            Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N)))|
      ≤ |∑ q ∈ Qset Q, ∑ a ∈ dset k B Q,
          c q * u a * (varpi (Int.toNat ((a : ℤ) * (q : ℤ) + N)) -
            ArithmeticFunction.vonMangoldt (Int.toNat ((a : ℤ) * (q : ℤ) + N)) *
              Rz z (Int.toNat ((a : ℤ) * (q : ℤ) + N)))| +
        |Vmass x N k lam * T3 X z U U F| := by
        rw [← hT3_ident]; exact abs_add_le _ _
    _ ≤ x ^ (2 / 3 : ℝ) + C_fin * (x * L ^ (2 - Cp - Ep / 2) * Real.log L * ς) := add_le_add hpp hVT3
    _ ≤ C_fin * x ^ (2 / 3 : ℝ) + C_fin * (x * L ^ (2 - Cp - Ep / 2) * Real.log L * ς) := add_le_add h1x23 le_rfl
    _ = C_fin * (x * L ^ (2 - Cp - Ep / 2) * Real.log L * ς + x ^ (2 / 3 : ℝ)) := by ring

/-- Lemma 10.1: `∑_{q ∈ Qset Q} |∑_{a ∈ D_Q} (ϖ - H)(aq + N)| ≪ x L^(-1 - 1/8)` for `k ≥ 7`. -/
theorem lemma_10_1 {k : ℕ} (hk : 7 ≤ k) {B : ℝ} (hB : B1Dyadic k 0 (1 / 8 : ℝ) ≤ B)
    {N : ℤ} (hN : N ≠ 0) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ Q₀ : ℝ, 100 ≤ Q₀ ∧ ∀ Q : ℝ, Q₀ ≤ Q →
      let x := xQ k B Q
      let L := Real.log x
      let z := Real.exp (L ^ zetaPar k 0 (1 / 8 : ℝ))
      let U := x ^ (1 / 10 : ℝ)
      ∑ q ∈ Qset Q, |∑ a ∈ dset k B Q,
          (varpi (Int.toNat ((a : ℤ) * (q : ℤ) + N)) -
            Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N)))| ≤
        C₁ * x * L ^ (-(1 : ℝ) - 1 / 8) := by
  classical
  have hγk : (1 / 8 : ℝ) < ((k : ℝ) - 6) / 4 - 0 := by
    have hk7 : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  obtain ⟨CII, hCII, Q1, hQ1, hII⟩ :=
    typeII_bilinear_dyadic hk le_rfl (by norm_num : (0 : ℝ) < 1 / 8) hγk hB hN
  have ev_setup := eventually_largeQProps hk le_rfl (by norm_num) hγk hB hN
  set g := gPar k 0 (1 / 8 : ℝ)
  set eps := epsPar k 0 (1 / 8 : ℝ)
  have hg : 0 < g := by
    unfold g gPar
    have hk7 : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have heps : 0 < eps := lt_min (by norm_num) (div_pos hg (by positivity))
  have hexp_gap : 0 < g / 2 + eps := by linarith
  have ht_x : Tendsto (fun Q : ℝ => xQ k B Q) atTop atTop :=
    tendsto_atTop_mono' atTop (ev_setup.mono fun Q hQ => by
      dsimp only [id]
      unfold xQ
      have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have ha0 : 1 ≤ a0 k B Q := by
        unfold a0
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have h2 : (1 : ℝ) ≤ (Real.log Q) ^ (((7 : ℝ) ^ k - 1) * B / 6) :=
          Real.one_le_rpow (by linarith [hQ.logQ_ge]) (by
            have : (1 : ℝ) ≤ (7 : ℝ) ^ k := one_le_pow₀ (by norm_num)
            have : 36 ≤ B := le_trans (B1Dyadic_ge_36 _ _ _) hB; positivity)
        nlinarith only [h1, h2]
      have h2ka0 : 1 ≤ 3 * (2 : ℝ) ^ k * a0 k B Q := by nlinarith only [h2k, ha0]
      nlinarith only [h2ka0, hQ.Q_ge]) tendsto_id
  have ev_log : ∀ᶠ Q : ℝ in atTop,
      Real.log (Real.log (xQ k B Q)) ≤ (Real.log (xQ k B Q)) ^ (g / 2 + eps) := by
    have ho := (isLittleO_log_rpow_rpow_atTop 1 hexp_gap).bound one_pos
    filter_upwards [(Real.tendsto_log_atTop.comp ht_x).eventually ho, ev_setup] with Q hQ hL
    have hL1 : 1 ≤ Real.log (xQ k B Q) := by linarith [hL.L_ge, hL.logQ_ge]
    simp only [Function.comp_apply, Real.norm_eq_abs, Real.rpow_one, one_mul,
      abs_of_nonneg (Real.log_nonneg hL1),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Real.log (xQ k B Q)) _)] at hQ
    exact hQ
  have ev_x23 : ∀ᶠ Q : ℝ in atTop,
      (xQ k B Q) ^ (2 / 3 : ℝ) ≤ xQ k B Q * (Real.log (xQ k B Q)) ^ (-(1 : ℝ) - 1 / 8) := by
    have ho := (isLittleO_log_rpow_rpow_atTop ((1 : ℝ) + 1 / 8) (by norm_num : (0 : ℝ) < 1 / 3)).bound one_pos
    filter_upwards [ht_x.eventually ho, ev_setup] with Q hQ hL
    have hx0 : 0 < xQ k B Q := by linarith [hL.x_ge]
    have hL0 : 0 < Real.log (xQ k B Q) := by linarith [hL.L_ge, hL.logQ_ge]
    simp only [Real.norm_eq_abs, one_mul,
      abs_of_nonneg (Real.rpow_nonneg hL0.le _),
      abs_of_nonneg (Real.rpow_nonneg hx0.le _)] at hQ
    have hmul : (xQ k B Q) ^ (2 / 3 : ℝ) * (Real.log (xQ k B Q)) ^ ((1 : ℝ) + 1 / 8) ≤ xQ k B Q := by
      have hxsplit : (xQ k B Q) ^ (2 / 3 : ℝ) * (xQ k B Q) ^ (1 / 3 : ℝ) = xQ k B Q := by
        rw [← Real.rpow_add hx0]; norm_num
      calc _ ≤ (xQ k B Q) ^ (2 / 3 : ℝ) * (xQ k B Q) ^ (1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left hQ (Real.rpow_nonneg hx0.le _)
        _ = xQ k B Q := hxsplit
    have hinv : (Real.log (xQ k B Q)) ^ (-(1 : ℝ) - 1 / 8) =
        ((Real.log (xQ k B Q)) ^ ((1 : ℝ) + 1 / 8))⁻¹ := by
      rw [← Real.rpow_neg hL0.le]; congr 1; ring
    rw [hinv, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hL0 _)]
    exact hmul
  obtain ⟨Q2, hQ2⟩ := eventually_atTop.mp (ev_setup.and (ev_log.and ev_x23))
  refine ⟨3 * CII, by positivity, max (max 100 Q1) Q2,
    le_trans (le_max_left 100 Q1) (le_max_left _ _), fun Q hQ => ?_⟩
  have ⟨hL, hlog_le, hx23_le⟩ := hQ2 Q (le_trans (le_max_right _ _) hQ)
  have hQ1_le : Q1 ≤ Q := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hQ
  set x := xQ k B Q
  set L := Real.log x
  set z := Real.exp (L ^ zetaPar k 0 (1 / 8 : ℝ))
  set U := x ^ (1 / 10 : ℝ)
  let c : ℕ → ℝ := fun q =>
    if q ∈ Qset Q then
      if 0 ≤ ∑ a ∈ dset k B Q,
          (varpi (Int.toNat ((a : ℤ) * (q : ℤ) + N)) - Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N)))
      then 1 else -1
    else 0
  have hc_bd : ∀ q, |c q| ≤ 1 := by
    intro q; dsimp only [c]; split_ifs <;> norm_num
  have hc_supp : ∀ q, q ∉ Qset Q → c q = 0 := fun q hnq => by dsimp only [c]; rw [if_neg hnq]
  set ς : ℝ := 2 * L ^ (-(1 / 2 : ℝ))
  have hL0 : 0 < L := by linarith [hL.L_ge, hL.logQ_ge]
  have hς0 : 0 ≤ ς := by positivity
  have hcς : ∀ Y : ℝ, x ^ (1 / 2 : ℝ) ≤ Y → ∑ q ∈ Finset.Icc 1 ⌊Y⌋₊, (c q) ^ 2 ≤ ς ^ 2 * Y := by
    intro Y hY
    have hY0 : 0 ≤ Y := le_trans (Real.rpow_nonneg (by linarith [hL.x_ge]) _) hY
    by_cases hYQ : Y ≤ Q
    · have hz : ∑ q ∈ Finset.Icc 1 ⌊Y⌋₊, (c q) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun q hq => ?_
        have hqQ : q ∉ Qset Q := by
          intro hm
          have h1 := ((mem_Qset_iff (by linarith [hL.Q_ge])).mp hm).2.1
          have h2 : (q : ℝ) ≤ Y :=
            le_trans (by exact_mod_cast (Finset.mem_Icc.mp hq).2)
              (Nat.floor_le (by linarith [Real.rpow_pos_of_pos (by linarith [hL.x_ge] : 0 < x) (1 / 2 : ℝ)]))
          linarith
        rw [hc_supp q hqQ, sq, zero_mul]
      rw [hz]; positivity
    · have hQY : Q < Y := lt_of_not_ge hYQ
      have hsub : (Finset.Icc 1 ⌊Y⌋₊).filter (fun q => q ∈ Qset Q) ⊆ Qset Q :=
        fun q hq => (Finset.mem_filter.mp hq).2
      have hsum_le : ∑ q ∈ Finset.Icc 1 ⌊Y⌋₊, (c q) ^ 2 ≤ ((Qset Q).card : ℝ) := by
        have hrew : ∑ q ∈ Finset.Icc 1 ⌊Y⌋₊, (c q) ^ 2 =
            ∑ q ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun q => q ∈ Qset Q), (c q) ^ 2 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun q _ => ?_
          split_ifs with hq
          · rfl
          · rw [hc_supp q hq, sq, zero_mul]
        rw [hrew]
        calc ∑ q ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun q => q ∈ Qset Q), (c q) ^ 2
            ≤ ∑ _q ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun q => q ∈ Qset Q), (1 : ℝ) := by
              refine Finset.sum_le_sum fun q _ => ?_
              have h1 := hc_bd q; rw [← sq_abs]; nlinarith [abs_nonneg (c q)]
          _ = (((Finset.Icc 1 ⌊Y⌋₊).filter (fun q => q ∈ Qset Q)).card : ℝ) := by simp
          _ ≤ ((Qset Q).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      have hςsq : ς ^ 2 = 4 / L := by
        dsimp only [ς]
        rw [mul_pow, ← Real.rpow_natCast (L ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hL0.le]
        norm_num [Real.rpow_neg_one, div_eq_mul_inv]
      rw [hςsq]
      calc ∑ q ∈ Finset.Icc 1 ⌊Y⌋₊, (c q) ^ 2
          ≤ ((Qset Q).card : ℝ) := hsum_le
        _ ≤ 2 * Q / Real.log Q := hL.Qset_hi
        _ ≤ 4 * Q / L := by
            rw [div_le_div_iff₀ (by linarith [hL.logQ_ge]) hL0]
            have := hL.L_le; nlinarith [hL.Q_ge]
        _ ≤ (4 / L) * Y := by
            rw [div_mul_eq_mul_div]
            exact div_le_div_of_nonneg_right (by linarith) hL0.le
  have hmain := hII Q hQ1_le (fun _ => 1) c (fun _ => by norm_num) hc_bd hc_supp ς hς0 hcς
  have hlhs_eq :
      ∑ q ∈ Qset Q, |∑ a ∈ dset k B Q,
          (varpi (Int.toNat ((a : ℤ) * (q : ℤ) + N)) -
            Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N)))| =
      |∑ q ∈ Qset Q, ∑ a ∈ dset k B Q,
          c q * 1 * (varpi (Int.toNat ((a : ℤ) * (q : ℤ) + N)) -
            Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N)))| := by
    have hinner : ∑ q ∈ Qset Q, ∑ a ∈ dset k B Q,
        c q * 1 * (varpi (Int.toNat ((a : ℤ) * (q : ℤ) + N)) -
          Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N))) =
        ∑ q ∈ Qset Q, |∑ a ∈ dset k B Q,
          (varpi (Int.toNat ((a : ℤ) * (q : ℤ) + N)) -
            Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N)))| := by
      refine Finset.sum_congr rfl fun q hq => ?_
      simp only [mul_one, ← Finset.mul_sum]
      dsimp only [c]; rw [if_pos hq]
      split_ifs with hs
      · rw [one_mul, abs_of_nonneg hs]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hs)]
    rw [hinner, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  dsimp only
  rw [hlhs_eq]
  have hexp_eq : 2 - CPar k 0 (1 / 8 : ℝ) - EPar k 0 (1 / 8 : ℝ) / 2 + (-(1 / 2 : ℝ)) + (g / 2 + eps) =
      -(1 : ℝ) - 1 / 8 := by
    unfold CPar EPar g eps; ring
  have hterm1 : x * L ^ (2 - CPar k 0 (1 / 8 : ℝ) - EPar k 0 (1 / 8 : ℝ) / 2) * Real.log L * ς ≤
      2 * x * L ^ (-(1 : ℝ) - 1 / 8) := by
    dsimp only [ς]
    have hx0 : 0 < x := by linarith [hL.x_ge]
    calc x * L ^ (2 - CPar k 0 (1 / 8 : ℝ) - EPar k 0 (1 / 8 : ℝ) / 2) * Real.log L * (2 * L ^ (-(1 / 2 : ℝ)))
        ≤ x * L ^ (2 - CPar k 0 (1 / 8 : ℝ) - EPar k 0 (1 / 8 : ℝ) / 2) * L ^ (g / 2 + eps) * (2 * L ^ (-(1 / 2 : ℝ))) := by
          gcongr
      _ = 2 * x * (L ^ (2 - CPar k 0 (1 / 8 : ℝ) - EPar k 0 (1 / 8 : ℝ) / 2) * L ^ (-(1 / 2 : ℝ)) * L ^ (g / 2 + eps)) := by
          ring
      _ = 2 * x * L ^ (-(1 : ℝ) - 1 / 8) := by
          rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, hexp_eq]
  calc |∑ q ∈ Qset Q, ∑ a ∈ dset k B Q,
          c q * 1 * (varpi (Int.toNat ((a : ℤ) * (q : ℤ) + N)) -
            Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N)))|
      ≤ CII * (x * L ^ (2 - CPar k 0 (1 / 8 : ℝ) - EPar k 0 (1 / 8 : ℝ) / 2) * Real.log L * ς +
          x ^ (2 / 3 : ℝ)) := hmain
    _ ≤ CII * (2 * x * L ^ (-(1 : ℝ) - 1 / 8) + x * L ^ (-(1 : ℝ) - 1 / 8)) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hx23_le) hCII.le
    _ = 3 * CII * x * L ^ (-(1 : ℝ) - 1 / 8) := by ring

end KcShiftSec10
