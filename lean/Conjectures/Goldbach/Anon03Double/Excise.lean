import Conjectures.Goldbach.Anon03Double.Shared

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

/-- Key non-rough `β` excision: removes `¬ (b.Coprime s ∧ a.Coprime n)` from `copMinor`.
The exact-equality indicator vanishes identically by a 4-line divisibility contradiction,
and the `q5f` contribution is bounded via `qaz (pDiv := p)` giving a `1 / √pMin` saving! -/
lemma excise_noncoprime_bs_an {k h M N : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    (hh : 1 ≤ h) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hV_eq : ∀ i : Fin k, P.V i = ∑ p ∈ P.pool i, (1 : ℝ) / (p : ℝ))
    (hPoolCopH : ∀ i : Fin k, ∀ p ∈ P.pool i, p.Coprime h)
    (α β : ℕ → ℂ) (j : ℤ) {A0 L Cα Cβ pMin : ℝ}
    (hLA0 : 1 ≤ L ^ A0) (hCα : 0 ≤ Cα) (hCβ : 0 ≤ Cβ) (hpMin : 0 < pMin)
    (hp_ge : ∀ i : Fin k, ∀ p ∈ P.pool i, pMin ≤ (p : ℝ))
    (hα_bd : ∀ m ∈ Ioc M (2 * M), ‖α m‖ ≤ Cα)
    (hβ_bd : ∀ n ∈ Ioc N (2 * N), ‖β n‖ ≤ Cβ) :
    let Y : ℝ := (2 : ℝ) ^ j
    ‖copMinor P h M N α β j A0 L - copMinorGood P h M N α β j A0 L‖ ≤
      45056 * (k : ℝ) * Cα ^ 2 * Cβ ^ 2 * ((M * N : ℕ) : ℝ) * Y *
        ((L ^ A0) ^ 2 * L ^ A0) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3 / Real.sqrt pMin := by
  intro Y
  set V : ℝ := ∏ i : Fin k, P.V i
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hV : 0 < V := Finset.prod_pos fun i _ => P.V_pos i
  have hlog_nn : 0 ≤ 1 + Real.log ((4 * (M * N) : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((4 * (M * N) : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 1 ≤ 4 * (M * N))
    linarith [Real.log_nonneg h1]
  have hdiff : copMinor P h M N α β j A0 L - copMinorGood P h M N α β j A0 L =
      (((V ^ (-2 : ℝ) : ℝ) : ℂ)) *
        ∑ a ∈ prodSet P, ∑ b ∈ prodSet P,
          if a.Coprime b then
            ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
              if ¬ (b.Coprime s ∧ a.Coprime n) then
                (GoldbachVaughan.jv j a : ℂ) * (GoldbachVaughan.jv j b : ℂ) *
                α m * star (α r) * β n * star (β s) *
                GoldbachMod8a.q4z h A0 L Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ)
              else 0
          else 0 := by
    unfold copMinor copMinorGood; dsimp only; dsimp only [Y]
    rw [← mul_sub]; congr 1
    simp_rw [← Finset.sum_sub_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    by_cases hab : a.Coprime b
    · rw [if_pos hab, if_pos hab, if_pos hab]
      simp_rw [← Finset.sum_sub_distrib]
      refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
      by_cases hc : b.Coprime s ∧ a.Coprime n
      · rw [if_pos hc, if_neg (not_not.mpr hc), sub_self]
      · rw [if_neg hc, if_pos hc, sub_zero]
    · simp [hab]
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hV.le _)]
  -- Per-(a, b) bound when a.Coprime b and jv j a ≠ 0, jv j b ≠ 0
  have hper_ab : ∀ a ∈ prodSet P, ∀ b ∈ prodSet P, a.Coprime b →
      GoldbachVaughan.jv j a ≠ 0 → GoldbachVaughan.jv j b ≠ 0 →
      ‖∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
        if ¬ (b.Coprime s ∧ a.Coprime n) then
          (GoldbachVaughan.jv j a : ℂ) * (GoldbachVaughan.jv j b : ℂ) *
          α m * star (α r) * β n * star (β s) *
          GoldbachMod8a.q4z h A0 L Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ)
        else 0‖ ≤
      Cα ^ 2 * Cβ ^ 2 * (8 * (L ^ A0) ^ 2 * L ^ A0 / Y) *
        (352 * (k : ℝ) * ((M * N : ℕ) : ℝ) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3 / Real.sqrt pMin) := by
    intro a ha b hb hab hja hjb
    have ha_v := GoldbachVaughan.q0v hja; have hb_v := GoldbachVaughan.q0v hjb
    have ha_cop := (prodSet_mem_coprime P hPoolCopH ha).2
    have hb_cop := (prodSet_mem_coprime P hPoolCopH hb).2
    rw [prodSet_eq_image_q01] at ha hb
    obtain ⟨ta, _, rfl⟩ := mem_image.mp ha
    obtain ⟨tb, _, rfl⟩ := mem_image.mp hb
    set a_val := ∏ i : Fin k, (ta i).1
    set b_val := ∏ i : Fin k, (tb i).1
    -- Exact-equality term vanishes whenever ¬ (b_val.Coprime s ∧ a_val.Coprime n)
    have hno_eq : ∀ m n r s : ℕ, ¬ (b_val.Coprime s ∧ a_val.Coprime n) →
        (b_val * m * n : ℤ) - (a_val * r * s : ℤ) ≠ (h : ℤ) * ((a_val : ℤ) - (b_val : ℤ)) := by
      intro m n r s hnc heq
      rw [not_and_or] at hnc
      rcases hnc with hnb | hna
      · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hnb
        have hpb : p ∣ b_val := hpd.trans (Nat.gcd_dvd_left _ _)
        have hps : p ∣ s := hpd.trans (Nat.gcd_dvd_right _ _)
        have hph : p.Coprime h := hb_cop.coprime_dvd_left hpb
        have hp_lhs : (p : ℤ) ∣ (b_val * m * n : ℤ) - (a_val * r * s : ℤ) :=
          dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpb) _) _)
            (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hps) _)
        rw [heq] at hp_lhs
        have hp_ba : (p : ℤ) ∣ (b_val : ℤ) - (a_val : ℤ) :=
          dvd_sub_comm.mp ((Nat.isCoprime_iff_coprime.mpr hph).dvd_of_dvd_mul_left hp_lhs)
        have hp_a : (p : ℤ) ∣ (a_val : ℤ) := by
          have : (a_val : ℤ) = (b_val : ℤ) - ((b_val : ℤ) - (a_val : ℤ)) := by ring
          rw [this]; exact dvd_sub (Int.natCast_dvd_natCast.mpr hpb) hp_ba
        exact hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd (Int.natCast_dvd_natCast.mp hp_a) hpb)
      · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hna
        have hpa : p ∣ a_val := hpd.trans (Nat.gcd_dvd_left _ _)
        have hpn : p ∣ n := hpd.trans (Nat.gcd_dvd_right _ _)
        have hph : p.Coprime h := ha_cop.coprime_dvd_left hpa
        have hp_lhs : (p : ℤ) ∣ (b_val * m * n : ℤ) - (a_val * r * s : ℤ) :=
          dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpn) _)
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpa) _) _)
        rw [heq] at hp_lhs
        have hp_ba : (p : ℤ) ∣ (b_val : ℤ) - (a_val : ℤ) :=
          dvd_sub_comm.mp ((Nat.isCoprime_iff_coprime.mpr hph).dvd_of_dvd_mul_left hp_lhs)
        have hp_b : (p : ℤ) ∣ (b_val : ℤ) := by
          have : (b_val : ℤ) = ((b_val : ℤ) - (a_val : ℤ)) + (a_val : ℤ) := by ring
          rw [this]; exact dvd_add hp_ba (Int.natCast_dvd_natCast.mpr hpa)
        exact hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hpa (Int.natCast_dvd_natCast.mp hp_b))
    -- Pointwise norm bound reducing to union over i : Fin k of (tb i).1 ∣ r*s or (ta i).1 ∣ m*n
    have hstep1 :
        ‖∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
          if ¬ (b_val.Coprime s ∧ a_val.Coprime n) then
            (GoldbachVaughan.jv j a_val : ℂ) * (GoldbachVaughan.jv j b_val : ℂ) *
            α m * star (α r) * β n * star (β s) *
            GoldbachMod8a.q4z h A0 L Y ((b_val * m * n : ℤ) - (a_val * r * s : ℤ)) (a_val : ℤ) (b_val : ℤ)
          else 0‖ ≤
        (Cα ^ 2 * Cβ ^ 2 * (8 * (L ^ A0) ^ 2 * L ^ A0 / Y)) *
          ((∑ i : Fin k, ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
              if (tb i).1 ∣ r * s ∧ (h : ℤ) ∣ ((b_val * m * n : ℤ) - (a_val * r * s : ℤ)) ∧
                  |((b_val * m * n : ℤ) - (a_val * r * s : ℤ) : ℝ)| ≤ 5 * (h : ℝ) * Y then (1 : ℝ) else 0) +
           (∑ i : Fin k, ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
              if (ta i).1 ∣ m * n ∧ (h : ℤ) ∣ ((a_val * r * s : ℤ) - (b_val * m * n : ℤ)) ∧
                  |((a_val * r * s : ℤ) - (b_val * m * n : ℤ) : ℝ)| ≤ 5 * (h : ℝ) * Y then (1 : ℝ) else 0)) := by
      have hsw : ∀ (F : Fin k → ℕ → ℕ → ℕ → ℕ → ℝ),
          (∑ i : Fin k, ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N), F i m n r s) =
          ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N), ∑ i : Fin k, F i m n r s := fun F => by
        rw [Finset.sum_comm]; refine sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]; refine sum_congr rfl fun n _ => ?_
        rw [Finset.sum_comm]; refine sum_congr rfl fun r _ => Finset.sum_comm
      rw [hsw, hsw, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
      by_cases hnc : ¬ (b_val.Coprime s ∧ a_val.Coprime n)
      · rw [if_pos hnc]
        have hq89 := GoldbachMod8a.q89 hh hY (A0 := A0) (L := L)
          (t := (b_val * m * n : ℤ) - (a_val * r * s : ℤ)) (a := (a_val : ℤ)) (b := (b_val : ℤ))
          (by exact_mod_cast ha_v.2.1.le) (by exact_mod_cast ha_v.2.2.le)
          (by exact_mod_cast hb_v.2.1.le) (by exact_mod_cast hb_v.2.2.le)
        rw [if_neg (hno_eq m n r s hnc)] at hq89
        have hq4z_eq : GoldbachMod8a.q4z h A0 L Y ((b_val * m * n : ℤ) - (a_val * r * s : ℤ)) (a_val : ℤ) (b_val : ℤ) =
            -GoldbachMod8a.q5f h A0 L Y ((b_val * m * n : ℤ) - (a_val * r * s : ℤ)) (a_val : ℤ) (b_val : ℤ) :=
          eq_neg_of_add_eq_zero_right hq89.symm
        have hH := GoldbachMod8b.qj9 GoldbachMod8b.q4y hh hLA0 hY
          ((b_val * m * n : ℤ) - (a_val * r * s : ℤ)) (a_val : ℤ) (b_val : ℤ)
        rw [GoldbachMod8b.qgk] at hH
        have hcast : ((((b_val * m * n : ℤ) - (a_val * r * s : ℤ) : ℤ) : ℝ)) =
            ((b_val * m * n : ℤ) - (a_val * r * s : ℤ) : ℝ) := by push_cast; rfl
        rw [hcast] at hH
        have hpre : |GoldbachVaughan.jv j a_val| * |GoldbachVaughan.jv j b_val| * ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ ≤ Cα ^ 2 * Cβ ^ 2 := by
          have hj1 : |GoldbachVaughan.jv j a_val| * |GoldbachVaughan.jv j b_val| ≤ 1 := by
            rw [abs_of_nonneg (GoldbachVaughan.q1g j a_val), abs_of_nonneg (GoldbachVaughan.q1g j b_val)]
            exact mul_le_one₀ (GoldbachVaughan.q2s j a_val) (GoldbachVaughan.q1g j b_val) (GoldbachVaughan.q2s j b_val)
          have hα2 : ‖α m‖ * ‖α r‖ ≤ Cα ^ 2 := by rw [sq]; exact mul_le_mul (hα_bd m hm) (hα_bd r hr) (norm_nonneg _) hCα
          have hβ2 : ‖β n‖ * ‖β s‖ ≤ Cβ ^ 2 := by rw [sq]; exact mul_le_mul (hβ_bd n hn) (hβ_bd s hs) (norm_nonneg _) hCβ
          have hm := mul_le_mul (mul_le_mul hj1 hα2 (by positivity) zero_le_one) hβ2 (by positivity) (by positivity)
          linarith
        have hind : (if (h : ℤ) ∣ ((b_val * m * n : ℤ) - (a_val * r * s : ℤ)) ∧
              |((b_val * m * n : ℤ) - (a_val * r * s : ℤ) : ℝ)| ≤ 5 * (h : ℝ) * Y then (1 : ℝ) else 0) ≤
            (∑ i : Fin k, if (tb i).1 ∣ r * s ∧ (h : ℤ) ∣ ((b_val * m * n : ℤ) - (a_val * r * s : ℤ)) ∧
                |((b_val * m * n : ℤ) - (a_val * r * s : ℤ) : ℝ)| ≤ 5 * (h : ℝ) * Y then (1 : ℝ) else 0) +
            (∑ i : Fin k, if (ta i).1 ∣ m * n ∧ (h : ℤ) ∣ ((a_val * r * s : ℤ) - (b_val * m * n : ℤ)) ∧
                |((a_val * r * s : ℤ) - (b_val * m * n : ℤ) : ℝ)| ≤ 5 * (h : ℝ) * Y then (1 : ℝ) else 0) := by
          by_cases hcond : (h : ℤ) ∣ ((b_val * m * n : ℤ) - (a_val * r * s : ℤ)) ∧
              |((b_val * m * n : ℤ) - (a_val * r * s : ℤ) : ℝ)| ≤ 5 * (h : ℝ) * Y
          · rw [if_pos hcond]
            rw [not_and_or] at hnc
            rcases hnc with hnb | hna
            · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hnb
              obtain ⟨i0, _, hi0⟩ := nat_prime_dvd_finset_prod_minor hp (hpd.trans (Nat.gcd_dvd_left _ _))
              have hpeq : p = (tb i0).1 := (Nat.prime_dvd_prime_iff_eq hp (P.prime_mem i0 _ (tb i0).2)).mp hi0
              have hdvd : (tb i0).1 ∣ r * s := dvd_mul_of_dvd_right (hpeq ▸ hpd.trans (Nat.gcd_dvd_right _ _)) r
              have hle := Finset.single_le_sum
                (f := fun i : Fin k => if (tb i).1 ∣ r * s ∧ (h : ℤ) ∣ ((b_val * m * n : ℤ) - (a_val * r * s : ℤ)) ∧
                    |((b_val * m * n : ℤ) - (a_val * r * s : ℤ) : ℝ)| ≤ 5 * (h : ℝ) * Y then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) (mem_univ i0)
              rw [if_pos ⟨hdvd, hcond⟩] at hle
              have hnn2 : 0 ≤ ∑ i : Fin k, if (ta i).1 ∣ m * n ∧ (h : ℤ) ∣ ((a_val * r * s : ℤ) - (b_val * m * n : ℤ)) ∧
                  |((a_val * r * s : ℤ) - (b_val * m * n : ℤ) : ℝ)| ≤ 5 * (h : ℝ) * Y then (1 : ℝ) else 0 :=
                sum_nonneg fun _ _ => by split_ifs <;> norm_num
              linarith
            · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hna
              obtain ⟨i0, _, hi0⟩ := nat_prime_dvd_finset_prod_minor hp (hpd.trans (Nat.gcd_dvd_left _ _))
              have hpeq : p = (ta i0).1 := (Nat.prime_dvd_prime_iff_eq hp (P.prime_mem i0 _ (ta i0).2)).mp hi0
              have hdvd : (ta i0).1 ∣ m * n := dvd_mul_of_dvd_right (hpeq ▸ hpd.trans (Nat.gcd_dvd_right _ _)) m
              have hcond' : (h : ℤ) ∣ ((a_val * r * s : ℤ) - (b_val * m * n : ℤ)) ∧
                  |((a_val * r * s : ℤ) - (b_val * m * n : ℤ) : ℝ)| ≤ 5 * (h : ℝ) * Y := by
                refine ⟨?_, ?_⟩
                · have : (a_val * r * s : ℤ) - (b_val * m * n : ℤ) = -((b_val * m * n : ℤ) - (a_val * r * s : ℤ)) := by ring
                  rw [this]; exact dvd_neg.mpr hcond.1
                · have : ((a_val * r * s : ℤ) - (b_val * m * n : ℤ) : ℝ) = -((b_val * m * n : ℤ) - (a_val * r * s : ℤ) : ℝ) := by push_cast; ring
                  rw [this, abs_neg]; exact hcond.2
              have hle := Finset.single_le_sum
                (f := fun i : Fin k => if (ta i).1 ∣ m * n ∧ (h : ℤ) ∣ ((a_val * r * s : ℤ) - (b_val * m * n : ℤ)) ∧
                    |((a_val * r * s : ℤ) - (b_val * m * n : ℤ) : ℝ)| ≤ 5 * (h : ℝ) * Y then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) (mem_univ i0)
              rw [if_pos ⟨hdvd, hcond'⟩] at hle
              have hnn1 : 0 ≤ ∑ i : Fin k, if (tb i).1 ∣ r * s ∧ (h : ℤ) ∣ ((b_val * m * n : ℤ) - (a_val * r * s : ℤ)) ∧
                  |((b_val * m * n : ℤ) - (a_val * r * s : ℤ) : ℝ)| ≤ 5 * (h : ℝ) * Y then (1 : ℝ) else 0 :=
                sum_nonneg fun _ _ => by split_ifs <;> norm_num
              linarith
          · rw [if_neg hcond]
            exact add_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num)
              (sum_nonneg fun _ _ => by split_ifs <;> norm_num)
        simp only [hq4z_eq, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_star]
        have hH' : ‖GoldbachMod8a.q5f h A0 L Y ((b_val * m * n : ℤ) - (a_val * r * s : ℤ)) (a_val : ℤ) (b_val : ℤ)‖ ≤
            (8 * (L ^ A0) ^ 2 * L ^ A0 / Y) *
              (if (h : ℤ) ∣ ((b_val * m * n : ℤ) - (a_val * r * s : ℤ)) ∧
                  |((b_val * m * n : ℤ) - (a_val * r * s : ℤ) : ℝ)| ≤ 5 * (h : ℝ) * Y then (1 : ℝ) else 0) := by
          simpa only [mul_ite, mul_one, mul_zero] using hH
        calc _ ≤ (Cα ^ 2 * Cβ ^ 2) * ((8 * (L ^ A0) ^ 2 * L ^ A0 / Y) *
                (if (h : ℤ) ∣ ((b_val * m * n : ℤ) - (a_val * r * s : ℤ)) ∧
                    |((b_val * m * n : ℤ) - (a_val * r * s : ℤ) : ℝ)| ≤ 5 * (h : ℝ) * Y then (1 : ℝ) else 0)) :=
              mul_le_mul hpre hH' (norm_nonneg _) (by positivity)
          _ = (Cα ^ 2 * Cβ ^ 2 * (8 * (L ^ A0) ^ 2 * L ^ A0 / Y)) * _ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hind (by positivity)
      · rw [if_neg hnc, norm_zero]
        exact mul_nonneg (by positivity) (add_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num)
          (sum_nonneg fun _ _ => by split_ifs <;> norm_num))
    -- Apply qaz to each i : Fin k in both sums
    have hqaz1 : ∀ i : Fin k,
        (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
          if (tb i).1 ∣ r * s ∧ (h : ℤ) ∣ ((b_val * m * n : ℤ) - (a_val * r * s : ℤ)) ∧
              |((b_val * m * n : ℤ) - (a_val * r * s : ℤ) : ℝ)| ≤ 5 * (h : ℝ) * Y then (1 : ℝ) else 0) ≤
        176 * ((M * N : ℕ) : ℝ) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3 / Real.sqrt pMin := by
      intro i
      have hpr := P.prime_mem i _ (tb i).2
      have hq := GoldbachMod8b.qaz (a := a_val) (b := b_val) (h := h) (M := M) (N := N) (pDiv := (tb i).1)
        hh hM hN hY ha_v.2.1.le hb_v.2.1.le ha_cop hb_cop hpr.one_le
      have hdiv2 : ((tb i).1.divisors.card : ℝ) = 2 := by
        rw [hpr.divisors, card_pair hpr.ne_one.symm]; norm_num
      have hsqrt_le : Real.sqrt pMin ≤ Real.sqrt ((tb i).1 : ℝ) := Real.sqrt_le_sqrt (hp_ge i _ (tb i).2)
      have hMNc : (M : ℝ) * (N : ℝ) = ((M * N : ℕ) : ℝ) := by push_cast; rfl
      rw [hdiv2, hMNc] at hq
      refine hq.trans ?_
      calc 22 * (2 * (4 * ((M * N : ℕ) : ℝ)) / Real.sqrt ((tb i).1 : ℝ)) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3
          = (176 * ((M * N : ℕ) : ℝ) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3) / Real.sqrt ((tb i).1 : ℝ) := by ring
        _ ≤ (176 * ((M * N : ℕ) : ℝ) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3) / Real.sqrt pMin :=
            div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hpMin) hsqrt_le
    have hqaz2 : ∀ i : Fin k,
        (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
          if (ta i).1 ∣ m * n ∧ (h : ℤ) ∣ ((a_val * r * s : ℤ) - (b_val * m * n : ℤ)) ∧
              |((a_val * r * s : ℤ) - (b_val * m * n : ℤ) : ℝ)| ≤ 5 * (h : ℝ) * Y then (1 : ℝ) else 0) ≤
        176 * ((M * N : ℕ) : ℝ) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3 / Real.sqrt pMin := by
      intro i
      have hpr := P.prime_mem i _ (ta i).2
      -- Swap (m, n) ↔ (r, s) to match qaz(a := b_val, b := a_val, pDiv := (ta i).1)
      have hsw :
          (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
            if (ta i).1 ∣ m * n ∧ (h : ℤ) ∣ ((a_val * r * s : ℤ) - (b_val * m * n : ℤ)) ∧
                |((a_val * r * s : ℤ) - (b_val * m * n : ℤ) : ℝ)| ≤ 5 * (h : ℝ) * Y then (1 : ℝ) else 0) =
          ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N), ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
            if (ta i).1 ∣ m * n ∧ (h : ℤ) ∣ ((a_val * r * s : ℤ) - (b_val * m * n : ℤ)) ∧
                |((a_val * r * s : ℤ) - (b_val * m * n : ℤ) : ℝ)| ≤ 5 * (h : ℝ) * Y then (1 : ℝ) else 0 := by
        have w1 : ∀ m, (∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
            if (ta i).1 ∣ m * n ∧ (h : ℤ) ∣ ((a_val * r * s : ℤ) - (b_val * m * n : ℤ)) ∧
                |((a_val * r * s : ℤ) - (b_val * m * n : ℤ) : ℝ)| ≤ 5 * (h : ℝ) * Y then (1 : ℝ) else 0) =
            ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N), ∑ n ∈ Ioc N (2 * N),
            if (ta i).1 ∣ m * n ∧ (h : ℤ) ∣ ((a_val * r * s : ℤ) - (b_val * m * n : ℤ)) ∧
                |((a_val * r * s : ℤ) - (b_val * m * n : ℤ) : ℝ)| ≤ 5 * (h : ℝ) * Y then (1 : ℝ) else 0 := fun m => by
          rw [Finset.sum_comm]; refine sum_congr rfl fun r _ => Finset.sum_comm
        simp_rw [w1]; rw [Finset.sum_comm]
        refine sum_congr rfl fun r _ => Finset.sum_comm
      rw [hsw]
      have hq := GoldbachMod8b.qaz (a := b_val) (b := a_val) (h := h) (M := M) (N := N) (pDiv := (ta i).1)
        hh hM hN hY hb_v.2.1.le ha_v.2.1.le hb_cop ha_cop hpr.one_le
      have hdiv2 : ((ta i).1.divisors.card : ℝ) = 2 := by
        rw [hpr.divisors, card_pair hpr.ne_one.symm]; norm_num
      have hsqrt_le : Real.sqrt pMin ≤ Real.sqrt ((ta i).1 : ℝ) := Real.sqrt_le_sqrt (hp_ge i _ (ta i).2)
      have hMNc : (M : ℝ) * (N : ℝ) = ((M * N : ℕ) : ℝ) := by push_cast; rfl
      rw [hdiv2, hMNc] at hq
      refine hq.trans ?_
      calc 22 * (2 * (4 * ((M * N : ℕ) : ℝ)) / Real.sqrt ((ta i).1 : ℝ)) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3
          = (176 * ((M * N : ℕ) : ℝ) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3) / Real.sqrt ((ta i).1 : ℝ) := by ring
        _ ≤ (176 * ((M * N : ℕ) : ℝ) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3) / Real.sqrt pMin :=
            div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hpMin) hsqrt_le
    refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc (∑ i : Fin k, _) + (∑ i : Fin k, _)
        ≤ (∑ _i : Fin k, 176 * ((M * N : ℕ) : ℝ) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3 / Real.sqrt pMin) +
          (∑ _i : Fin k, 176 * ((M * N : ℕ) : ℝ) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3 / Real.sqrt pMin) :=
          by exact add_le_add (sum_le_sum fun i _ => hqaz1 i) (sum_le_sum fun i _ => hqaz2 i)
      _ = _ := by simp; ring
  -- Sum over a, b ∈ prodSet P using sum_prodSet_jv_ne_zero
  have hsum_ab :
      ‖∑ a ∈ prodSet P, ∑ b ∈ prodSet P,
        if a.Coprime b then
          ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
            if ¬ (b.Coprime s ∧ a.Coprime n) then
              (GoldbachVaughan.jv j a : ℂ) * (GoldbachVaughan.jv j b : ℂ) *
              α m * star (α r) * β n * star (β s) *
              GoldbachMod8a.q4z h A0 L Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ)
            else 0
        else 0‖ ≤
      ((∑ a ∈ prodSet P, if GoldbachVaughan.jv j a ≠ 0 then (1 : ℝ) else 0) *
       (∑ b ∈ prodSet P, if GoldbachVaughan.jv j b ≠ 0 then (1 : ℝ) else 0)) *
      (Cα ^ 2 * Cβ ^ 2 * (8 * (L ^ A0) ^ 2 * L ^ A0 / Y) *
        (352 * (k : ℝ) * ((M * N : ℕ) : ℝ) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3 / Real.sqrt pMin)) := by
    have hprod_ind :
        (∑ a ∈ prodSet P, if GoldbachVaughan.jv j a ≠ 0 then (1 : ℝ) else 0) *
        (∑ b ∈ prodSet P, if GoldbachVaughan.jv j b ≠ 0 then (1 : ℝ) else 0) =
        ∑ a ∈ prodSet P, ∑ b ∈ prodSet P,
          if GoldbachVaughan.jv j a ≠ 0 ∧ GoldbachVaughan.jv j b ≠ 0 then (1 : ℝ) else 0 := by
      rw [Finset.sum_mul]; refine sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine sum_congr rfl fun b _ => ?_
      by_cases h1 : GoldbachVaughan.jv j a ≠ 0 <;> by_cases h2 : GoldbachVaughan.jv j b ≠ 0 <;> simp [h1, h2]
    rw [hprod_ind, Finset.sum_mul]; simp_rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => (norm_sum_le _ _).trans (sum_le_sum fun b hb => ?_))
    by_cases hab : a.Coprime b
    · rw [if_pos hab]
      by_cases hjv : GoldbachVaughan.jv j a ≠ 0 ∧ GoldbachVaughan.jv j b ≠ 0
      · rw [if_pos hjv, one_mul]; exact hper_ab a ha b hb hab hjv.1 hjv.2
      · rw [if_neg hjv, zero_mul]
        have h0 : GoldbachVaughan.jv j a = 0 ∨ GoldbachVaughan.jv j b = 0 := by tauto
        have hz : (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
            if ¬ (b.Coprime s ∧ a.Coprime n) then
              (GoldbachVaughan.jv j a : ℂ) * (GoldbachVaughan.jv j b : ℂ) *
              α m * star (α r) * β n * star (β s) *
              GoldbachMod8a.q4z h A0 L Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ)
            else 0) = 0 :=
          sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by
            split_ifs <;> rcases h0 with h0 | h0 <;> simp [h0]
        rw [hz, norm_zero]
    · rw [if_neg hab, norm_zero]; split_ifs <;> positivity
  have hjv_bd := sum_prodSet_jv_ne_zero P hV_eq j
  have hjv_nn : 0 ≤ ∑ a ∈ prodSet P, if GoldbachVaughan.jv j a ≠ 0 then (1 : ℝ) else 0 :=
    sum_nonneg fun _ _ => by split_ifs <;> norm_num
  calc V ^ (-2 : ℝ) * ‖_‖
      ≤ V ^ (-2 : ℝ) * (((4 * Y * V) * (4 * Y * V)) *
          (Cα ^ 2 * Cβ ^ 2 * (8 * (L ^ A0) ^ 2 * L ^ A0 / Y) *
            (352 * (k : ℝ) * ((M * N : ℕ) : ℝ) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3 / Real.sqrt pMin))) :=
        mul_le_mul_of_nonneg_left
          (hsum_ab.trans (mul_le_mul_of_nonneg_right (mul_le_mul hjv_bd hjv_bd hjv_nn (by positivity)) (by positivity)))
          (by positivity)
    _ = 45056 * (k : ℝ) * Cα ^ 2 * Cβ ^ 2 * ((M * N : ℕ) : ℝ) * Y *
          ((L ^ A0) ^ 2 * L ^ A0) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3 / Real.sqrt pMin := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hV.le, Real.rpow_natCast]
        field_simp [hV.ne', hY.ne']; ring

end ADouble.Min
end
